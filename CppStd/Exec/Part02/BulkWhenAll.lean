import CppStd.Exec.Part02.ThenLet

/-!
# `bulk` / `bulk_chunked` / `bulk_unchunked` and `when_all` / `when_all_with_variant`

[exec.bulk] and [exec.when.all].
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## [exec.bulk] `execution::bulk`, `bulk_chunked`, `bulk_unchunked` -/

/-- The three bulk algorithms of [exec.bulk]/1. -/
inductive BulkAlgo where
  | bulk
  | bulkChunked
  | bulkUnchunked
  deriving Repr, DecidableEq, Inhabited

/-- `decayed-typeof<bulk-algo>`. -/
def BulkAlgo.tag : BulkAlgo → Ty
  | .bulk => tagTy ids.bulk
  | .bulkChunked => tagTy ids.bulkChunked
  | .bulkUnchunked => tagTy ids.bulkUnchunked

/-- [exec.bulk]/2: `bulk-algo(sndr, policy, shape, f)` is ill-formed if
`sndr` is not a sender, `Policy` is not an execution policy, `Shape` is not
integral, or `Func` is not `copy_constructible`. -/
def bulkWellFormed (ti : TypeInfo) (sndr policy shape f : Ty) : Bool :=
  sender ti sndr && ti.isExecutionPolicy policy.decay && ti.isIntegral shape && ti.copyConstructible f.decay

/-- [exec.bulk]/3: the first template argument of the data `product-type` is
`Policy` if `Policy` models `copy_constructible`, and `const Policy&`
otherwise. -/
def bulkPolicyArg (policy : Ty) (policyCopyable : Bool) : Ty :=
  if policyCopyable then policy.decay else .lref (.cv CV.c policy.decay)

/-- [exec.bulk]/3: `bulk-algo(sndr, policy, shape, f)` is expression-equivalent
to `make-sender(bulk-algo, product-type<..., Shape, Func>{policy, shape, f},
sndr)`. -/
def bulkExpr (a : BulkAlgo) (policyCopyable : Bool) (policy shape f sndr : Ty) : Ty :=
  makeSenderTy a.tag (productTypeTy [bulkPolicyArg policy policyCopyable, shape, f]) [sndr]

/-- [exec.bulk]/4: the `new_f` closure captures `f` and calls
`func(begin++, vs...)` while `begin != end`: one invocation per index in
`[begin, end)`, in order. -/
def newFInvocations (begin_ end_ : Nat) (vs : List Val) : Trace :=
  (List.range (end_ - begin_)).map (fun i => .invoke (.index (begin_ + i) :: vs))

theorem newFInvocations_length (begin_ end_ : Nat) (_h : begin_ ≤ end_) (vs : List Val) :
    (newFInvocations begin_ end_ vs).length = end_ - begin_ := by
  simp only [newFInvocations, List.length_map, List.length_range]

theorem newFInvocations_mem (begin_ end_ : Nat) (vs : List Val) (i : Nat) :
    .invoke (.index i :: vs) ∈ newFInvocations begin_ end_ vs ↔ begin_ ≤ i ∧ i < end_ := by
  simp only [newFInvocations, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, he⟩
    simp only [Event.invoke.injEq, List.cons.injEq, Val.index.injEq, and_true] at he
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨i - begin_, ?_, ?_⟩
    · omega
    · simp only [Event.invoke.injEq, List.cons.injEq, Val.index.injEq, and_true]
      omega

/-- [exec.bulk]/4: `bulk.transform_sender(set_value, sndr, env)` is
equivalent to `bulk_chunked(std::move(child), policy, shape, new_f)`, where
`new_f` is `newFInvocations`' closure; ill-formed if `sender-for<Sndr,
bulk_t>` is `false`. -/
def bulkTransformRequirement (ti : TypeInfo) (Sndr : Ty) : Requirement :=
  ⟨senderFor ti Sndr (BulkAlgo.tag .bulk), .illFormed⟩

def bulkNewFTy (f : Ty) : Ty := .tpl ids.lambda (.ofList [f])

def bulkTransform (policyCopyable : Bool) (policy shape f child : Ty) : Ty :=
  bulkExpr .bulkChunked policyCopyable policy shape (bulkNewFTy f) child

theorem bulkTransform_shape (policyCopyable : Bool) (policy shape f child : Ty) :
    bulkTransform policyCopyable policy shape f child =
      .productType (BulkAlgo.tag .bulkChunked)
        (productTypeTy [bulkPolicyArg policy policyCopyable, shape, bulkNewFTy f]) (.ofList [child]) := rfl

/-- The invocation `f(0, shape, args...)` of [exec.bulk]/5. -/
def chunkedCall (shapeVal : Val) (args : List Val) : Event := .invoke ([.index 0, shapeVal] ++ args)

/-- [exec.bulk]/5: `impls-for<bulk_chunked_t>::complete`: on `set_value`,
`TRY-EVAL(rcvr, [&]{ f(0, shape, args...); Tag()(rcvr, args...); }())`;
other completions are forwarded. -/
def bulkChunkedComplete (tag : CompletionTag) (shapeVal : Val) (args : List Val) (o : Outcome Unit) : Trace :=
  if tag == .setValue then tryEval o [chunkedCall shapeVal args, .completion .setValue args]
  else [.completion tag args]

theorem bulkChunkedComplete_other {tag : CompletionTag} (h : tag ≠ .setValue) (shapeVal : Val) (args : List Val)
    (o : Outcome Unit) : bulkChunkedComplete tag shapeVal args o = [.completion tag args] := by
  simp only [bulkChunkedComplete, beq_iff_eq, h, ite_false]

theorem bulkChunkedComplete_returned (shapeVal : Val) (args : List Val) :
    bulkChunkedComplete .setValue shapeVal args (.returned ()) =
      [chunkedCall shapeVal args, .completion .setValue args] := by
  simp only [bulkChunkedComplete, beq_self_eq_true, ite_true, tryEval_returned]

/-- If the invocation throws, the receiver gets an error completion with
the exception and no value completion. -/
theorem bulkChunkedComplete_threw (shapeVal : Val) (args : List Val) (e : Exn) :
    bulkChunkedComplete .setValue shapeVal args (.threw e) =
      [.completion .setError [.exn e]] := by
  simp only [bulkChunkedComplete, beq_self_eq_true, ite_true, tryEval_threw]

/-- [exec.bulk]/5: the `requires-clause` of the `complete` lambda is true
iff `Tag` is not `set_value_t` or `f(auto(shape), auto(shape), args...)` is
well-formed. -/
def bulkCompleteRequires (tag : CompletionTag) (callWF : Bool) : Bool :=
  tag != .setValue || callWF

theorem bulkCompleteRequires_other {tag : CompletionTag} (h : tag ≠ .setValue) (callWF : Bool) :
    bulkCompleteRequires tag callWF = true := by simp [bulkCompleteRequires, h]

theorem bulkCompleteRequires_value {callWF : Bool} (h : callWF = true) :
    bulkCompleteRequires .setValue callWF = true := by simp [bulkCompleteRequires, h]

/-- [exec.bulk]/5, /6 `check-types<Sndr, Env...>`: for every
`set_value(Ts...)` signature of the child, the callable stored in the data
must be invocable with the datums; otherwise `unspecified-exception` is
thrown. `inv innerFn args` is the `invocable<..., Ts&...>` check. -/
def bulkCheckTypes (ti : TypeInfo) (fuel : Nat) (Sndr : Ty) (envs : List Ty)
    (inv : Ty → List Ty → Bool) : CheckResult :=
  match completionSignaturesOf ti fuel (ti.childType Sndr 0 |>.getD .void) envs with
  | none => .throwsUnspecified
  | some cs =>
    let fnTy := (ti.dataType Sndr).getD .void
    if (cs.filter (·.1 == .setValue)).all (fun s => inv fnTy s.2) then .ok else .throwsUnspecified

theorem bulkCheckTypes_ok (ti : TypeInfo) (fuel : Nat) (Sndr child fn : Ty) (envs : List Ty)
    (inv : Ty → List Ty → Bool) (hc : ti.childType Sndr 0 = some child)
    (hf : ti.dataType Sndr = some fn) (hcs : completionSignaturesOf ti fuel child envs = some [])
    (_h : inv fn [] = true) : bulkCheckTypes ti fuel Sndr envs inv = .ok := by
  simp [bulkCheckTypes, hcs, hc, hf]

/-- [exec.bulk]/6: `impls-for<bulk_unchunked_t>::complete` invokes
`f(i, args...)` for every `i` of type `Shape` from `0` to `shape`. -/
def bulkUnchunkedInvocations (shape : Nat) (args : List Val) : Trace :=
  (List.range shape).map (fun i => .invoke (.index i :: args))

theorem bulkUnchunkedInvocations_length (shape : Nat) (args : List Val) :
    (bulkUnchunkedInvocations shape args).length = shape := by
  simp only [bulkUnchunkedInvocations, List.length_map, List.length_range]

theorem bulkUnchunkedInvocations_mem (shape : Nat) (args : List Val) (i : Nat) :
    .invoke (.index i :: args) ∈ bulkUnchunkedInvocations shape args ↔ i < shape := by
  simp only [bulkUnchunkedInvocations, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, he⟩
    simp only [Event.invoke.injEq, List.cons.injEq, Val.index.injEq, and_true] at he
    omega
  · intro h; exact ⟨i, h, rfl⟩

def bulkUnchunkedComplete (tag : CompletionTag) (shape : Nat) (args : List Val) (o : Outcome Unit) : Trace :=
  if tag == .setValue then tryEval o (bulkUnchunkedInvocations shape args ++ [.completion .setValue args])
  else [.completion tag args]

theorem bulkUnchunkedComplete_other {tag : CompletionTag} (h : tag ≠ .setValue) (shape : Nat) (args : List Val)
    (o : Outcome Unit) : bulkUnchunkedComplete tag shape args o = [.completion tag args] := by
  simp only [bulkUnchunkedComplete, beq_iff_eq, h, ite_false]

theorem bulkUnchunkedComplete_returned (shape : Nat) (args : List Val) :
    bulkUnchunkedComplete .setValue shape args (.returned ()) =
      bulkUnchunkedInvocations shape args ++ [.completion .setValue args] := by
  simp only [bulkUnchunkedComplete, beq_self_eq_true, ite_true, tryEval_returned]

/-- The indices passed to `f` in a trace. -/
def indicesInvoked (t : Trace) : List Nat :=
  t.filterMap (fun e => match e with
    | .invoke (.index i :: _) => some i
    | _ => none)

theorem indicesInvoked_unchunked (shape : Nat) (args : List Val) :
    indicesInvoked (bulkUnchunkedInvocations shape args) = List.range shape := by
  simp only [indicesInvoked, bulkUnchunkedInvocations, List.filterMap_map]
  have : (fun e => match e with
      | .invoke (.index i :: _) => some i
      | _ => none) ∘ (fun i => Event.invoke (.index i :: args)) = fun i => some i := by
    funext i; rfl
  rw [this]
  induction List.range shape with
  | nil => rfl
  | cons i l ih => simp only [List.filterMap_cons, ih]

/-- The chunks `[b, e)` passed to `f` in a trace. -/
def rangesInvoked (t : Trace) : List (Nat × Nat) :=
  t.filterMap (fun e => match e with
    | .invokeRange b e' _ => some (b, e')
    | _ => none)

/-- [exec.bulk]/7: for `bulk` and `bulk_unchunked`, on success `f(i,
args...)` is invoked for every `i` from `0` to `shape`. -/
def CoversAllIndices (shape : Nat) (invoked : List Nat) : Prop := invoked = List.range shape

/-- [exec.bulk]/7: for `bulk_chunked`, `f(b, e, args...)` is invoked with
pairs `b < e` in `[0, shape)` such that every `i` in `[0, shape)` lies in
exactly one `[b, e)`. -/
def ChunksCover (shape : Nat) (ranges : List (Nat × Nat)) : Prop :=
  (∀ r ∈ ranges, r.1 < r.2 ∧ r.2 ≤ shape) ∧
    ∀ i, i < shape → ∃ r, r ∈ ranges ∧ r.1 ≤ i ∧ i < r.2 ∧
      ∀ r', r' ∈ ranges → r'.1 ≤ i → i < r'.2 → r' = r

/-- Splitting `[0, shape)` into consecutive chunks of `chunkSize` indices
covers it. -/
def chunkRanges (shape chunkSize : Nat) : List (Nat × Nat) :=
  (List.range ((shape + chunkSize - 1) / chunkSize)).map
    (fun k => (k * chunkSize, min shape ((k + 1) * chunkSize)))

/-- With a positive chunk size, `k` indexes a chunk iff `k * chunkSize` lies
in `[0, shape)`. -/
theorem lt_div_chunk_iff {shape c k : Nat} (hc : 0 < c) :
    k < (shape + c - 1) / c ↔ k * c < shape := by
  rw [Nat.mul_comm]
  constructor
  · intro hk
    rcases Nat.lt_or_ge (c * k) shape with h | h
    · exact h
    · exfalso
      have hle : (shape + c - 1) / c ≤ k := (Nat.div_le_iff_le_mul_add_pred hc).mpr (by omega)
      exact absurd hk (Nat.not_lt.mpr hle)
  · intro hk
    rcases Nat.lt_or_ge k ((shape + c - 1) / c) with hlt | hge
    · exact hlt
    · exfalso
      have hbound := (Nat.div_le_iff_le_mul_add_pred hc).mp hge
      omega

/-- An index `i` with `k * c ≤ i < (k + 1) * c` has `i / c = k`. -/
theorem div_eq_of_bounds {c i k : Nat} (hc : 0 < c) (h1 : k * c ≤ i) (h2 : i < (k + 1) * c) :
    i / c = k := by
  rw [Nat.mul_comm] at h1 h2
  rw [← Nat.succ_eq_add_one, Nat.mul_succ] at h2
  have hle : i / c ≤ k := (Nat.div_le_iff_le_mul_add_pred hc).mpr (by omega)
  have hge : k ≤ i / c := by
    rcases Nat.lt_or_ge (i / c) k with hlt | hge
    · exfalso
      have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      have hbound := (Nat.div_le_iff_le_mul_add_pred hc).mp (Nat.le_sub_one_of_lt hlt)
      simp only [Nat.add_sub_cancel] at hbound
      rw [Nat.mul_succ] at h1 h2
      omega
    · exact hge
  exact Nat.le_antisymm hle hge

theorem chunkRanges_cover {shape chunkSize : Nat} (h : 0 < chunkSize) :
    ChunksCover shape (chunkRanges shape chunkSize) := by
  simp only [ChunksCover]
  constructor
  · intro r hr
    simp only [chunkRanges, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, hr⟩ := hr
    rw [lt_div_chunk_iff h] at hk
    subst hr
    refine ⟨?_, Nat.min_le_left _ _⟩
    rw [Nat.lt_min]
    refine ⟨hk, ?_⟩
    rw [← Nat.succ_eq_add_one, Nat.succ_mul]
    omega
  · intro i hi
    have hm1 : (i / chunkSize) * chunkSize ≤ i := Nat.div_mul_le_self i chunkSize
    have hm2 : i < (i / chunkSize + 1) * chunkSize := by
      rw [← Nat.succ_eq_add_one, Nat.succ_mul]
      exact Nat.lt_div_mul_add h
    have he2 : i < min shape ((i / chunkSize + 1) * chunkSize) :=
      (Nat.lt_min (a := i) (b := shape) (c := (i / chunkSize + 1) * chunkSize)).mpr ⟨hi, hm2⟩
    refine ⟨((i / chunkSize) * chunkSize, min shape ((i / chunkSize + 1) * chunkSize)), ?_, hm1, he2, ?_⟩
    · exact List.mem_map.mpr ⟨i / chunkSize,
        List.mem_range.mpr ((lt_div_chunk_iff h).mpr (Nat.lt_of_le_of_lt hm1 hi)), rfl⟩
    · rintro ⟨b, e⟩ hr hb he
      simp only [chunkRanges, List.mem_map, List.mem_range, Prod.mk.injEq] at hr
      obtain ⟨k, hk, rfl, rfl⟩ := hr
      rw [lt_div_chunk_iff h] at hk
      have he' : i < (k + 1) * chunkSize := Nat.lt_of_lt_of_le he (Nat.min_le_right _ _)
      rw [div_eq_of_bounds h hb he']

/-- [exec.bulk]/7: the asynchronous operation shall, on a successful
completion of `sndr`, invoke `f` for every index (`bulk`, `bulk_unchunked`)
or with covering chunks (`bulk_chunked`) and then complete with `set_value`;
on error, `eptr` is one of the permitted exceptions; on stop, a subset may
have been invoked; other completions are forwarded. -/
def BulkOperationBehaviour (op : List Trace) (a : BulkAlgo) (shape : Nat) : Prop :=
  ∀ t ∈ op,
    match t[t.length - 1]? with
    | some (.completion .setValue _) =>
        (a ≠ .bulkChunked ∧ CoversAllIndices shape (indicesInvoked t) ∨
          a = .bulkChunked ∧ ChunksCover shape (rangesInvoked t))
    | some (.completion .setError [.exn e]) =>
        (∃ n, e = .thrown n) ∨ e = .badAlloc ∨ e = .runtimeError
    | some (.completion .setStopped _) => True
    | _ => True

/-- [exec.bulk]/7: the behavior class of `connect(out_sndr, rcvr)`. -/
def bulkBehavior (ok : Bool) : BehaviorClass := if ok then .defined else .undefined

theorem bulkBehavior_defined {ok : Bool} (h : ok = true) : bulkBehavior ok = .defined := by
  simp [bulkBehavior, h]

theorem bulkBehavior_undefined {ok : Bool} (h : ok = false) : bulkBehavior ok = .undefined := by
  simp [bulkBehavior, h]

/-- [exec.bulk]/7: the policy describes how the algorithm may be
parallelized and how `f` is applied; permissions and requirements on
parallel element access functions ([algorithms.parallel.exec]) apply to
`f`. The policy is carried in the sender's data object. -/
theorem bulkExpr_shape (a : BulkAlgo) (policyCopyable : Bool) (policy shape f sndr : Ty) :
    bulkExpr a policyCopyable policy shape f sndr =
      .productType a.tag (productTypeTy [bulkPolicyArg policy policyCopyable, shape, f]) (.ofList [sndr]) := rfl

/-! ## [exec.when.all] `execution::when_all` -/

def whenAllTag : Ty := tagTy ids.whenAll
def whenAllWithVariantTag : Ty := tagTy ids.whenAllWithVariant

/-- [exec.when.all]/2: `when_all(sndrs...)` and `when_all_with_variant(sndrs...)`
are ill-formed if the pack is empty or some `Sndrs` does not satisfy
`sender`. -/
def whenAllWellFormed (ti : TypeInfo) (sndrs : List Ty) : Bool :=
  0 < sndrs.length && sndrs.all (sender ti)

theorem whenAllWellFormed_empty (ti : TypeInfo) : whenAllWellFormed ti [] = false := by
  simp [whenAllWellFormed]

/-- [exec.when.all]/3: `when_all(sndrs...)` is expression-equivalent to
`make-sender(when_all, {}, sndrs...)`. -/
def whenAllExpr (sndrs : List Ty) : Ty := makeSenderTy whenAllTag (.tuple .nil) sndrs

/-- [exec.when.all]/5: `make-when-all-env(stop_src, env)` returns a
queryable object answering `get_stop_token` with `stop_src.get_token()` and,
for a forwarding query of another type, `env.query(q)`; other queries are
ill-formed. -/
def makeWhenAllEnv (stopToken : QueryVal) (env : Env) : Env :=
  ⟨fun q =>
    match q with
    | .getStopToken => some stopToken
    | _ => if forwardingQuery q then env.query q else none⟩

theorem makeWhenAllEnv_stopToken (stopToken : QueryVal) (env : Env) :
    (makeWhenAllEnv stopToken env).query .getStopToken = some stopToken := rfl

theorem makeWhenAllEnv_forwards (stopToken : QueryVal) (env : Env) (q : Query) (hq : q ≠ .getStopToken)
    (hf : forwardingQuery q) : (makeWhenAllEnv stopToken env).query q = env.query q := by
  simp [makeWhenAllEnv, hf]

theorem makeWhenAllEnv_illFormed (stopToken : QueryVal) (env : Env) (q : Query)
    (hf : ¬ forwardingQuery q) : (makeWhenAllEnv stopToken env).query q = none := by
  simp only [makeWhenAllEnv]
  cases q <;> simp_all [forwardingQuery]

/-- `when-all-env<Env>`: the type of `make-when-all-env(declval<inplace_stop_source&>(),
declval<Env>())`. -/
def whenAllEnvTy (envTy : Ty) : Ty := .tpl ids.whenAllEnv (.ofList [.inplaceStopSource, envTy])

/-- `indices-for<Sndr>` ([exec.snd.expos]): the indices of the children. -/
def indicesFor (ti : TypeInfo) (S : Ty) : List Nat := List.range (ti.numChildren S)

theorem indicesFor_length (ti : TypeInfo) (S : Ty) : (indicesFor ti S).length = ti.numChildren S := by
  simp only [indicesFor, List.length_range]

/-- [exec.when.all]/6 `check-types<Sndr, Env...>`: for each child, the
completion signatures in `when-all-env<Env>` are computed; if `count-of(set_value)`
is `>= 2`, `unspecified-exception` is thrown; and the result datums must be
decay-copyable. -/
def whenAllCheckTypes (ti : TypeInfo) (fuel : Nat) (Sndr : Ty) (envs : List Ty) : CheckResult :=
  if (indicesFor ti Sndr).all (fun i =>
    match ti.childType Sndr i with
    | none => false
    | some c =>
      match completionSignaturesOf ti fuel c (envs.map whenAllEnvTy) with
      | some cs => countOf .setValue cs < 2 && decayCopyableResultDatums ti cs
      | none => false) then .ok else .throwsUnspecified

theorem whenAllCheckTypes_ok (ti : TypeInfo) (fuel : Nat) (Sndr c : Ty) (envs : List Ty)
    (hn : ti.numChildren Sndr = 1) (hc : ti.childType Sndr 0 = some c)
    (hcs : completionSignaturesOf ti fuel c (envs.map whenAllEnvTy) = some []) :
    whenAllCheckTypes ti fuel Sndr envs = .ok := by
  simp [whenAllCheckTypes, hn, indicesFor, hc, hcs, countOf, decayCopyableResultDatums]

/-- [exec.when.all]/9: the `state-type` of `when_all`. -/
inductive Disposition where
  | started
  | error
  | stopped
  deriving Repr, DecidableEq, Inhabited

structure WhenAllState where
  /-- `count`: the number of children not yet arrived. -/
  count : Nat
  /-- Whether stop has been requested on `stop_src`. -/
  stopRequested : Bool
  /-- `disp`. -/
  disp : Disposition
  /-- `errors`: `none` for `none-such`, else the stored error. -/
  errors : Option Val
  /-- `values`: per child, its value datums once received. -/
  values : List (Option (List Val))
  /-- Whether `on_stop` is engaged. -/
  onStop : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [exec.when.all]/9: the initial state: `count` is the number of children,
`disp` is `started`, no values, no error, no stop callback. -/
def initialWhenAllState (n : Nat) : WhenAllState where
  count := n
  stopRequested := false
  disp := .started
  errors := none
  values := List.replicate n none
  onStop := false

theorem initialWhenAllState_count (n : Nat) : (initialWhenAllState n).count = n := rfl

/-- [exec.when.all]/8: `impls-for<when_all_t>::get-env` returns
`make-when-all-env(state.stop_src, get_env(rcvr))`: the children see a stop
token from the operation's own stop source, which is stoppable once stop
has been requested. -/
def whenAllGetEnv (st : WhenAllState) (rcvrEnv : Env) : Env :=
  makeWhenAllEnv (.stopToken st.stopRequested) rcvrEnv

theorem whenAllGetEnv_stopToken (st : WhenAllState) (rcvrEnv : Env) :
    (whenAllGetEnv st rcvrEnv).query .getStopToken = some (.stopToken st.stopRequested) :=
  makeWhenAllEnv_stopToken _ _

/-- [exec.when.all]/9: `impls-for<when_all_t>::get-state` builds the
`state-type` by applying the sender to `make-state<Rcvr>()`: the count is
the number of children and the stop source is fresh. -/
def whenAllGetState (ti : TypeInfo) (outSndr : Ty) : WhenAllState :=
  initialWhenAllState (ti.numChildren outSndr)

theorem whenAllGetState_count (ti : TypeInfo) (outSndr : Ty) :
    (whenAllGetState ti outSndr).count = ti.numChildren outSndr :=
  initialWhenAllState_count _

/-- [exec.when.all]/10: `complete(rcvr)`: by `disp`, send the concatenated
values, the stored error (unless `none-such`), or, if some child sends
`set_stopped_t()`, `set_stopped`; `on_stop` is reset first. -/
def whenAllComplete (sendsStopped : Bool) (st : WhenAllState) : Trace :=
  match st.disp with
  | .started => [.completion .setValue (st.values.flatMap (·.getD []))]
  | .error => match st.errors with
    | some e => [.completion .setError [e]]
    | none => []
  | .stopped => if sendsStopped then [.completion .setStopped []] else []

/-- [exec.when.all]/10: `arrive(rcvr)`: `if (0 == --count) complete(rcvr)`. -/
def whenAllArrive (sendsStopped : Bool) (st : WhenAllState) : WhenAllState × Trace :=
  let st' := { st with count := st.count - 1 }
  if st'.count = 0 then (st', whenAllComplete sendsStopped st') else (st', [])

theorem whenAllArrive_notLast {sendsStopped : Bool} {st : WhenAllState} (h : st.count ≠ 1)
    (hpos : 0 < st.count) : whenAllArrive sendsStopped st = ({ st with count := st.count - 1 }, []) := by
  simp only [whenAllArrive]
  have : st.count - 1 ≠ 0 := by omega
  simp only [this, ite_false]

/-- When the last child arrives with all children having sent values, the
outer receiver gets one `set_value` with all the datums concatenated. -/
theorem whenAllArrive_last_allValues {sendsStopped : Bool} {st : WhenAllState} (h : st.count = 1)
    (hd : st.disp = .started) :
    whenAllArrive sendsStopped st =
      ({ st with count := 0 }, [.completion .setValue (st.values.flatMap (·.getD []))]) := by
  simp only [whenAllArrive, h]
  simp only [whenAllComplete, hd]
  rfl

/-- [exec.when.all]/11: `start(state, rcvr, ops...)` engages a stop callback
on `get_stop_token(get_env(rcvr))` and starts every child operation. -/
def whenAllStart (st : WhenAllState) (callbackConstructed : Bool) (numOps : Nat) : WhenAllState × Trace :=
  ({ st with onStop := callbackConstructed },
    (List.range numOps).map (fun i => .startOn i .current))

theorem whenAllStart_starts_all (st : WhenAllState) (callbackConstructed : Bool) (n : Nat) :
    (whenAllStart st callbackConstructed n).2.length = n := by
  simp only [whenAllStart, List.length_map, List.length_range]

/-- [exec.when.all]/12: `TRY-EMPLACE-ERROR(v, e)` stores `e`, or
`current_exception()` if constructing `decltype(auto(e))(e)` is potentially
throwing and throws. -/
def tryEmplaceError (potentiallyThrowing : Bool) (o : Outcome Val) : Option Val :=
  match o with
  | .returned e => some e
  | .threw ex => if potentiallyThrowing then some (.exn ex) else some (.exn ex)

theorem tryEmplaceError_returned (potentiallyThrowing : Bool) (e : Val) :
    tryEmplaceError potentiallyThrowing (.returned e) = some e := rfl

/-- [exec.when.all]/12: `TRY-EMPLACE-VALUE(c, o, as...)` stores the datums or,
if `decayed-tuple< decltype(as)...>{as...}` is potentially throwing and
throws, calls `c(Index(), state, rcvr, set_error, current_exception())` and
returns; modelled by `whenAllOnComplete` itself, whose value branch falls
back to the error branch when `potentiallyThrowing`. -/
def whenAllSetValues (i : Nat) (args : List Val) (st : WhenAllState) : WhenAllState :=
  { st with values := st.values.set i (some args) }

/-- The `set_error` branch of the `complete` lambda: when `disp` was not
already `error`, it becomes `error`, stop is requested and the error is
stored (`TRY-EMPLACE-ERROR`). -/
def whenAllOnError (st : WhenAllState) (stored : Option Val) : WhenAllState × Trace :=
  let fresh := st.disp != .error
  let errors' := if fresh then stored else st.errors
  let st' : WhenAllState := { st with disp := .error, stopRequested := st.stopRequested || fresh, errors := errors' }
  (st', if fresh then [.requestStop] else [])

/-- The `set_stopped` branch: when `disp` was `started`, it becomes
`stopped` and stop is requested. -/
def whenAllOnStopped (st : WhenAllState) : WhenAllState × Trace :=
  let fresh := st.disp == .started
  let disp' := if fresh then .stopped else st.disp
  let st' : WhenAllState := { st with disp := disp', stopRequested := st.stopRequested || fresh }
  (st', if fresh then [.requestStop] else [])

/-- The `set_value` branch: when there is a values tuple and `disp` is
`started`, the datums are stored at index `i` (`TRY-EMPLACE-VALUE`); if
storing throws and may throw, the error is recorded as if `set_error` had
been called with `current_exception()`. -/
def whenAllOnValue (potentiallyThrowing : Bool) (i : Nat) (st : WhenAllState)
    (o : Outcome (List Val)) : WhenAllState × Trace :=
  if st.disp == .started then
    match o with
    | .returned as => (whenAllSetValues i as st, [])
    | .threw e =>
      if potentiallyThrowing then whenAllOnError st (some (.exn e)) else (st, [])
  else (st, [])

/-- [exec.when.all]/12: the `complete` lambda: dispatches on the completion
tag and then calls `arrive(rcvr)`. -/
def whenAllOnComplete (hasValues sendsStopped potentiallyThrowing : Bool) (i : Nat)
    (st : WhenAllState) (set : CompletionTag) (_args : List Val) (o : Outcome (List Val)) :
    WhenAllState × Trace :=
  let body : WhenAllState × Trace :=
    match set with
    | .setError => whenAllOnError st (o.toOption.bind (fun as => as.head?))
    | .setStopped => whenAllOnStopped st
    | .setValue => if hasValues then whenAllOnValue potentiallyThrowing i st o else (st, [])
  let r := whenAllArrive sendsStopped body.1
  (r.1, body.2 ++ r.2)

theorem whenAllOnError_fresh (st : WhenAllState) (e : Val) (h : st.disp ≠ .error) :
    (whenAllOnError st (some e)).1.disp = .error ∧ (whenAllOnError st (some e)).2 = [.requestStop] := by
  simp only [whenAllOnError]
  have hf : (st.disp != .error) = true := by
    simpa using h
  simp only [hf, ite_true]
  constructor <;> simp

theorem whenAllOnStopped_fresh (st : WhenAllState) (h : st.disp = .started) :
    (whenAllOnStopped st).1.disp = .stopped ∧ (whenAllOnStopped st).2 = [.requestStop] := by
  simp only [whenAllOnStopped, h, beq_self_eq_true, ite_true, Bool.or_true]
  constructor <;> simp

theorem whenAllOnValue_returned {potentiallyThrowing : Bool} {i : Nat} {st : WhenAllState}
    {as : List Val} (h : st.disp = .started) :
    whenAllOnValue potentiallyThrowing i st (.returned as) = (whenAllSetValues i as st, []) := by
  simp only [whenAllOnValue, h, beq_self_eq_true, ite_true]

theorem whenAllOnValue_threw_throwing {potentiallyThrowing : Bool} (hp : potentiallyThrowing = true)
    {i : Nat} {st : WhenAllState} {e : Exn} (h : st.disp = .started) :
    (whenAllOnValue potentiallyThrowing i st (.threw e)).1.disp = .error := by
  simp only [whenAllOnValue, h, beq_self_eq_true, ite_true, hp, ite_true]
  simp [whenAllOnError, h]

/-- Two children completing with values yield a single value completion with
the datums concatenated in child order. -/
example : (whenAllOnComplete true true true 1
      (whenAllOnComplete true true true 0 (initialWhenAllState 2) .setValue [Val.unit] (.returned [Val.unit])).1
      .setValue [Val.bool true] (.returned [Val.bool true])).2 =
    [.completion .setValue [Val.unit, Val.bool true]] := by
  decide

/-- An error from the first child makes the disposition `error` and requests
stop; the second child's value is ignored and the error is forwarded. -/
example : (whenAllOnComplete true true true 1
      (whenAllOnComplete true true true 0 (initialWhenAllState 2) .setError [Val.exn .badAlloc]
        (.returned [Val.exn .badAlloc])).1
      .setValue [Val.unit] (.returned [Val.unit])).2 =
    [.completion .setError [Val.exn .badAlloc]] := by
  decide

/-- A stopped child followed by another stopped child yields `set_stopped`
when some child sends `set_stopped_t()`. -/
example : (whenAllOnComplete true true true 1
      (whenAllOnComplete true true true 0 (initialWhenAllState 2) .setStopped [] (.returned [])).1
      .setStopped [] (.returned [])).2 = [.completion .setStopped []] := by
  decide

/-- [exec.when.all]/10: `sends-stopped` is true iff some child's completion
signatures contain `set_stopped_t()`. -/
def whenAllSendsStopped (ti : TypeInfo) (fuel : Nat) (sndrs : List Ty) (envs : List Ty) : Bool :=
  sndrs.any (fun S => (completionSignaturesOf ti fuel S (envs.map whenAllEnvTy)).map (sendsStopped) |>.getD false)

theorem whenAllSendsStopped_of_mem (ti : TypeInfo) (fuel : Nat) (sndrs : List Ty) (envs : List Ty)
    (S : Ty) (hS : S ∈ sndrs) (cs : List Sig)
    (hcs : completionSignaturesOf ti fuel S (envs.map whenAllEnvTy) = some cs)
    (hs : sendsStopped cs = true) : whenAllSendsStopped ti fuel sndrs envs = true := by
  simp only [whenAllSendsStopped, List.any_eq_true]
  exact ⟨S, hS, by rw [hcs]; simp [hs]⟩

/-- [exec.when.all]/9: `copy-fail` is `exception_ptr` if decay-copying any
child's result datums can potentially throw, otherwise `none-such`. -/
def copyFail (ntc : Ty → List Ty → Bool) (cs : List Sig) : Ty :=
  if cs.all (isNothrowDecayCopySig ntc) then .noneSuch else .exceptionPtr

theorem copyFail_nothrow {ntc : Ty → List Ty → Bool} {cs : List Sig}
    (h : cs.all (isNothrowDecayCopySig ntc)) : copyFail ntc cs = .noneSuch := by simp [copyFail, h]

theorem copyFail_throwing {ntc : Ty → List Ty → Bool} {cs : List Sig}
    (h : ¬ cs.all (isNothrowDecayCopySig ntc)) : copyFail ntc cs = .exceptionPtr := by simp [copyFail, h]

/-- [exec.when.all]/8: `values_tuple` is
`tuple<value_types_of_t<Sndrs, Env, decayed-tuple, optional>...>` if
well-formed, otherwise `tuple<>`. -/
def valuesTuple (ti : TypeInfo) (fuel : Nat) (sndrs : List Ty) (envs : List Ty) : Ty :=
  let envs' := envs.map whenAllEnvTy
  ((mapMO sndrs (fun S =>
    valueTypesOf ((completionSignaturesOf ti fuel S envs').getD []) (fun ts => some (decayedTuple ts))
      (fun tls => variantOrEmpty (tls.map (fun t => Ty.optional t))))).map (fun ls => Ty.tuple (.ofList ls))).getD
    (.tuple .nil)

/-- [exec.when.all]/9: `errors_variant` is `variant<none-such, copy-fail, Es...>`
with duplicates removed, where `Es` are the decayed error datums of all
children. -/
def errorDatumsOf (ti : TypeInfo) (fuel : Nat) (sndrs envs : List Ty) : List Sig :=
  sndrs.flatMap (fun S => (completionSignaturesOf ti fuel S (envs.map whenAllEnvTy)).getD [])

def errorsAlternatives (ti : TypeInfo) (fuel : Nat) (ntc : Ty → List Ty → Bool) (sndrs envs : List Ty) :
    List Ty :=
  let allSigs := errorDatumsOf ti fuel sndrs envs
  let Es := (allSigs.filter (·.1 == .setError)).flatMap (fun s => s.2.map Ty.decay)
  (.noneSuch :: copyFail ntc allSigs :: Es).eraseDups

def errorsVariant (ti : TypeInfo) (fuel : Nat) (ntc : Ty → List Ty → Bool) (sndrs : List Ty)
    (envs : List Ty) : Ty :=
  .variant (.ofList (errorsAlternatives ti fuel ntc sndrs envs))

theorem errorsVariant_mem_copyFail (ti : TypeInfo) (fuel : Nat) (ntc : Ty → List Ty → Bool) (sndrs envs : List Ty) :
    copyFail ntc (errorDatumsOf ti fuel sndrs envs) ∈ errorsAlternatives ti fuel ntc sndrs envs := by
  simp only [errorsAlternatives, List.mem_eraseDups]
  simp

theorem errorsVariant_mem_noneSuch (ti : TypeInfo) (fuel : Nat) (ntc : Ty → List Ty → Bool) (sndrs envs : List Ty) :
    Ty.noneSuch ∈ errorsAlternatives ti fuel ntc sndrs envs := by
  simp only [errorsAlternatives, List.mem_eraseDups]
  simp

/-- [exec.when.all]/13: `when_all_with_variant(sndrs...)` is
expression-equivalent to `make-sender(when_all_with_variant, {}, sndrs...)`. -/
def whenAllWithVariantExpr (sndrs : List Ty) : Ty :=
  makeSenderTy whenAllWithVariantTag (.tuple .nil) sndrs

/-- [exec.when.all]/14: `when_all_with_variant.transform_sender(set_value, sndr, env)`
is ill-formed unless `sender-for<decltype((sndr)), when_all_with_variant_t>`;
otherwise it is `when_all(into_variant(child)...)`. -/
def whenAllWithVariantTransformRequirement (ti : TypeInfo) (Sndr : Ty) : Requirement :=
  ⟨senderFor ti Sndr whenAllWithVariantTag, .illFormed⟩

/-- The type of `into_variant(s)`, which wraps each child's result datums
into a `variant` ([exec.into.variant]). -/
def intoVariantTy (s : Ty) : Ty := .tpl (EntityId.mk 130) (.ofList [s])

/-- [exec.when.all]/14: the transformed sender. -/
def whenAllWithVariantTransform (children : List Ty) : Ty :=
  whenAllExpr (children.map intoVariantTy)

theorem whenAllWithVariantTransform_shape (children : List Ty) :
    whenAllWithVariantTransform children =
      .productType whenAllTag (.tuple .nil) (.ofList (children.map intoVariantTy)) := rfl

end CppStd.Exec.Part02
