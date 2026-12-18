import CppStd.Utilities.Part07.Bind
import CppStd.Utilities.Part07.Wrap
import CppStd.Utilities.Part07.WrapKinds

/-!
# Supplementary content for the paragraphs of [func.bind] and [func.wrap] that
are introductory text, permissions, recommended implementation practices and
examples

Each section states the paragraph as data, a predicate or a theorem over the
models of `Bind.lean`, `Wrap.lean` and `Common.lean`.
-/

namespace CppStd.Utilities.Part07

/-! ## [func.bind.general]/1: one uniform mechanism -/

/-- The function object binders of [func.bind] that "bind arguments of
callable objects": `bind_front` and `bind_back` ([func.bind.partial]) and
`bind` ([func.bind.bind]). -/
inductive Binder where
  /-- `bind_front(f, args...)`: bound arguments before the call arguments. -/
  | bindFront
  /-- `bind_back(f, args...)`: bound arguments after the call arguments. -/
  | bindBack
  /-- `bind(f, bound_args...)`: bound arguments selected by placeholders. -/
  | bindFull
  deriving Repr, DecidableEq, Inhabited

/-- The components of the mechanism named by [func.bind.general]/1: the
binder templates, the trait detecting subexpressions ([func.bind.isbind]),
the trait detecting placeholders ([func.bind.isplace]) and the placeholder
objects themselves ([func.bind.place]). -/
inductive BindComponent where
  /-- One of the three binder templates. -/
  | binder (b : Binder)
  /-- `is_bind_expression`. -/
  | isBindExpression
  /-- `is_placeholder`. -/
  | isPlaceholder
  /-- `std::placeholders::_J`. -/
  | placeholders
  deriving Repr, DecidableEq

/-- All components of the mechanism the subclause [func.bind] describes. -/
def bindComponents : List BindComponent :=
  [.binder .bindFront, .binder .bindBack, .binder .bindFull, .isBindExpression, .isPlaceholder,
    .placeholders]

/-- Every binder is a component of the subclause. -/
theorem Binder.mem_bindComponents (b : Binder) : BindComponent.binder b ∈ bindComponents := by
  cases b <;> simp [bindComponents]

/-- The trait `is_bind_expression` is a component of the subclause. -/
theorem isBindExpression_mem_bindComponents : BindComponent.isBindExpression ∈ bindComponents := by
  simp [bindComponents]

/-- The trait `is_placeholder` is a component of the subclause. -/
theorem isPlaceholder_mem_bindComponents : BindComponent.isPlaceholder ∈ bindComponents := by
  simp [bindComponents]

/-- The placeholders are a component of the subclause. -/
theorem placeholders_mem_bindComponents : BindComponent.placeholders ∈ bindComponents := by
  simp [bindComponents]

/-- The uniform shape shared by every binder of [func.bind.general]/1: a
target object `fd` and a way of composing the argument list delivered to
`INVOKE(fd, ...)` from the call arguments (the bound arguments are stored
state, so they are part of `compose`). -/
structure BinderCall (S : Semantics) where
  /-- The target object `fd`. -/
  fd : S.Val
  /-- The argument list delivered to the target for the call arguments. -/
  compose : List S.Val → Result (List S.Val)

/-- The call pattern of the uniform mechanism: `INVOKE(fd, compose(u...)...)`. -/
def BinderCall.call {S : Semantics} (b : BinderCall S) (us : List S.Val) : Result S.Val :=
  (b.compose us).seq (S.invoke b.fd)

/-- A call wrapper is a result of the uniform mechanism when its call pattern
is `INVOKE(fd, ...)` for some target and composition. -/
def IsBinderResult {S : Semantics} (g : CallWrapper S) : Prop :=
  ∃ b : BinderCall S, ∀ us, g.call us = b.call us

/-- `bind_front`/`bind_back` produce the uniform call pattern, with the bound
arguments before or after the call arguments ([func.bind.partial]/5). -/
theorem bindPartial_isBinderResult {S : Semantics} (b : Binding) (f : S.Val) (args : List S.Val)
    {g : CallWrapper S} (hg : bindPartial S b f args = .ok g) : IsBinderResult g := by
  obtain ⟨st, _, h⟩ := (Result.map_eq_ok_iff _ _ _).mp hg
  cases h
  exact ⟨⟨st.fd, fun us => .ok (b.arguments st.bound us)⟩, fun _ => rfl⟩

/-- `bind` produces the uniform call pattern, the composition being the
evaluation of the bound-argument expressions of [func.bind.bind]/6. -/
theorem bindFull_isBinderResult {S : Semantics} (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (f : S.Val) (args : List S.Val) {g : CallWrapper S}
    (hg : bindFull S E P cv f args = .ok g) : IsBinderResult g := by
  obtain ⟨st, _, h⟩ := (Result.map_eq_ok_iff _ _ _).mp hg
  cases h
  exact ⟨⟨st.fd, fun us =>
    Result.sequence (st.bound.map fun td =>
      ((classify P cv (us.map S.typeOf) (S.typeOf td)).expr td us).eval S E)⟩, fun us => rfl⟩

/-- `mem_fn` is a simple call wrapper with the same call pattern and no bound
arguments ([func.memfn]/2). -/
theorem memFn_isBinderResult {S : Semantics} (pm : S.Val) : IsBinderResult (memFn S pm) :=
  ⟨⟨pm, fun us => .ok us⟩, fun _ => rfl⟩

/-! ## [func.bind.place]/3: declaration form of the placeholders -/

/-- The two declaration forms of [func.bind.place]/3: the placeholders should
be defined as `inline constexpr unspecified _J{};`; if they are not, they
are declared as `extern unspecified _J;`. -/
inductive PlaceholderDeclForm where
  /-- `inline constexpr unspecified _J{};` (the recommended form). -/
  | inlineConstexpr
  /-- `extern unspecified _J;` with the definition elsewhere. -/
  | externDeclaration
  deriving Repr, DecidableEq, Inhabited

/-- The form the draft recommends. -/
def PlaceholderDeclForm.recommended : PlaceholderDeclForm := .inlineConstexpr

/-- Whether the declaration itself makes `_J` a `constexpr` object, usable in
constant expressions ([expr.const]). -/
def PlaceholderDeclForm.isConstexpr : PlaceholderDeclForm → Bool
  | .inlineConstexpr => true
  | .externDeclaration => false

/-- Linkage of the name `_J` in either form: a namespace-scope name of the
standard library with external linkage ([basic.link]); the `inline`
specifier does not change the linkage. -/
def PlaceholderDeclForm.linkage : PlaceholderDeclForm → CppStd.Linkage :=
  fun _ => .external

/-- `_J` has external linkage in either declaration form. -/
theorem PlaceholderDeclForm_linkage (form : PlaceholderDeclForm) :
    form.linkage = .external := by cases form <;> rfl

/-- The declared object `_J`: its type is the type of `std::placeholders::_J`
in either declaration form; the form has no effect on the type. -/
def PlaceholderDeclForm.placeholderType (_ : PlaceholderDeclForm) (J : Nat) : LType :=
  .placeholder J

/-- The declaration form is irrelevant for the type of `_J`. -/
theorem PlaceholderDeclForm.placeholderType_irrelevant (form form' : PlaceholderDeclForm) (J : Nat) :
    form.placeholderType J = form'.placeholderType J := rfl

/-- `is_placeholder_v<decltype(_J)>` is `J` in either declaration form
([func.bind.isplace]/2). -/
theorem PlaceholderDeclForm.is_placeholder (P : ProgramTraits) (form : PlaceholderDeclForm) (J : Nat) :
    (is_placeholder P (form.placeholderType J)).value = J :=
  is_placeholder_std P J

/-- The treatment of a placeholder bound argument by `bind` does not depend on
the declaration form ([func.bind.bind]/6). -/
theorem PlaceholderDeclForm.classify_irrelevant (P : ProgramTraits) (cv : CV) (us : List LType)
    (form form' : PlaceholderDeclForm) (J : Nat) :
    classify P cv us (form.placeholderType J) = classify P cv us (form'.placeholderType J) := rfl

/-! ## [func.wrap.general]/1: the wrapper classes the subclause describes -/

/-- The wrapper classes [func.wrap] describes ("polymorphic wrapper classes
that encapsulate arbitrary callable objects"), in the order of their
subclauses: `function`, `move_only_function`, `copyable_function` and
`function_ref`. -/
def wrapKinds : List WrapperKind :=
  [.function, .moveOnlyFunction, .copyableFunction, .functionRef]

/-- Every wrapper kind is described by [func.wrap]. -/
theorem WrapperKind.mem_wrapKinds (k : WrapperKind) : k ∈ wrapKinds := by
  cases k <;> simp [wrapKinds]

/-- The wrapper kinds in the order of their subclauses [func.wrap.func],
[func.wrap.move], [func.wrap.copy], [func.wrap.ref]. -/
theorem wrapKinds_subclauseOrder :
    wrapKinds = [.function, .moveOnlyFunction, .copyableFunction, .functionRef] := rfl

/-- An object `x` of type `Ty` is a callable object encapsulable by a wrapper
with call signature `w` ([func.wrap.general]/1): it is invocable as the
target of such a wrapper (`is-callable-from`). -/
def CallableObject (T : Traits) (w : WrapperSig) (Ty : LType) : Prop :=
  isCallableFrom T w Ty

/-- Every wrapper class encapsulates an arbitrary callable object through its
`F&&` constructor: if `f` is neither a null pointer value nor an empty
wrapper and `decay_t<F>` is callable with the call signature, the constructed
wrapper has a target (of type `decay_t<F>`, [func.wrap.func.con]/13) that is
a callable object. -/
theorem Wrapper.ctorF_encapsulates {S : Semantics} (T : Traits) (k : WrapperKind) (w : WrapperSig)
    (f : S.Val) {g : Wrapper S} (h : Wrapper.ctorF S k w f = .ok g) {v : S.Val}
    (hv : g.state = some v) (hc : CallableObject T w (S.typeOf f).decay) :
    CallableObject T w (S.typeOf v) := by
  rw [Wrapper.ctorF_ok_type S k w f h hv]
  exact hc

/-- A wrapper encapsulates a callable object when it has a target object that
is callable with the wrapper's call signature. -/
def Wrapper.encapsulates {S : Semantics} (T : Traits) (w : Wrapper S) : Prop :=
  ∃ v, w.state = some v ∧ CallableObject T w.sig (S.typeOf v)

/-- `t` encapsulates a callable object iff it has a target and the type of
its target object is callable with the call signature. -/
theorem Wrapper.encapsulates_iff {S : Semantics} (T : Traits) (w : Wrapper S) :
    Wrapper.encapsulates T w ↔ w.toBool = true ∧ CallableObject T w.sig (Wrapper.targetType w) := by
  constructor
  · rintro ⟨v, hv, hc⟩
    rw [Wrapper.toBool, hv, Wrapper.targetType, hv, WrapperState.targetType_some]
    exact ⟨rfl, hc⟩
  · rintro ⟨hb, hc⟩
    have hv : w.state.hasTarget = true := hb
    obtain ⟨v, hv⟩ := WrapperState.hasTarget_iff _ w.state |>.mp hv
    refine ⟨v, hv, ?_⟩
    rw [Wrapper.targetType, hv, WrapperState.targetType_some] at hc
    exact hc

/-! ## [func.wrap.general]/2: argument aliasing in nested invocations -/

/-- How an argument of the invocation of a wrapper `t` reaches the invocation
of its target `x` when `x` is itself a wrapper object ([func.wrap.general]/2):
the argument in the same position is the same object (alias) or a copy of
it. The draft leaves this unspecified, so it is a parameter. -/
inductive ArgPass where
  /-- The argument object of the outer invocation is used directly. -/
  | alias
  /-- A copy of the argument object is passed. -/
  | copy
  deriving Repr, DecidableEq, Inhabited

/-- The value passed on for `v`. -/
def ArgPass.apply (S : Semantics) : ArgPass → S.Val → Result S.Val
  | .alias, v => .ok v
  | .copy, v => S.copy v

/-- Aliasing or copying an argument preserves its type: the argument of the
invocation of `x` has the same type as the argument in the same position of
the invocation of `t`. -/
theorem ArgPass.apply_type (S : Semantics) (p : ArgPass) (v : S.Val) {v' : S.Val}
    (h : p.apply S v = .ok v') : S.typeOf v' = S.typeOf v := by
  cases p with
  | alias => cases h; rfl
  | copy => exact S.copy_type h

/-- The number of copies made along a chain of nested invocations; the example
of [func.wrap.general]/2 says it is unspecified how many copies of `T` are
made. -/
def ArgPass.copies (ps : List ArgPass) : Nat := (ps.filter (fun p => p == ArgPass.copy)).length

/-- The arguments delivered to a target through a pass list; a missing entry
means aliasing. -/
def passArgs (S : Semantics) : List ArgPass → List S.Val → Result (List S.Val)
  | _, [] => .ok []
  | [], v :: vs => (passArgs S [] vs).map (fun vs' => v :: vs')
  | p :: ps, v :: vs => (p.apply S v).seq (fun v' => (passArgs S ps vs).map (fun vs' => v' :: vs'))

/-- Passing every argument by alias delivers the argument list unchanged. -/
theorem passArgs_alias (S : Semantics) (us : List S.Val) :
    passArgs S (us.map fun _ => ArgPass.alias) us = .ok us := by
  induction us with
  | nil => rfl
  | cons v vs ih =>
      rw [List.map_cons, passArgs, ArgPass.apply, ih]
      rfl

/-- Passing arguments preserves their types and their number. -/
theorem passArgs_type (S : Semantics) : ∀ (ps : List ArgPass) (us us' : List S.Val),
    passArgs S ps us = .ok us' → us'.map S.typeOf = us.map S.typeOf := by
  intro ps us
  induction us generalizing ps with
  | nil => intro us' h; cases h; rfl
  | cons v vs ih =>
      intro us' h
      cases ps with
      | nil =>
          rw [passArgs, Result.map_eq_ok_iff _ _ _] at h
          obtain ⟨vs', h₁, h₂⟩ := h
          have h₄ : us' = v :: vs' := h₂.symm
          rw [h₄]
          simp only [List.map_cons]
          rw [ih [] vs' h₁]
      | cons p prest =>
          rw [passArgs, Result.seq_ok_iff] at h
          obtain ⟨v', h₁, h₂⟩ := h
          rw [Result.map_eq_ok_iff _ _ _] at h₂
          obtain ⟨vs', h₃, h₄⟩ := h₂
          have h₅ : us' = v' :: vs' := h₄.symm
          rw [h₅]
          simp only [List.map_cons]
          rw [ArgPass.apply_type S p v h₁, ih prest vs' h₃]

/-- The invocation of a target `x` of a wrapper `t` with call signature `w`
evaluated as part of the invocation of `t` with arguments `us`: the
arguments are passed according to `ps` and `INVOKE<R>(x, ...)` is evaluated
([func.wrap.general]/2). -/
def nestedInvoke (S : Semantics) (w : WrapperSig) (x : S.Val) (ps : List ArgPass)
    (us : List S.Val) : Result S.Val :=
  (passArgs S ps us).seq (S.invokeR w.R x)

/-- With no pass entries (every argument aliased) the argument list is
unchanged. -/
theorem passArgs_nil (S : Semantics) (us : List S.Val) : passArgs S [] us = .ok us := by
  induction us with
  | nil => rfl
  | cons v vs ih => rw [passArgs, ih, Result.map_ok]

/-- An argument in the same position may alias the argument of the outer
invocation, even when the corresponding parameter is not of reference type:
with all passes aliasing, the target is invoked with the very arguments of
the outer invocation. -/
theorem nestedInvoke_alias (S : Semantics) (w : WrapperSig) (x : S.Val) (us : List S.Val) :
    nestedInvoke S w x [] us = S.invokeR w.R x us := by
  rw [nestedInvoke, passArgs_nil S us]
  rfl

/-- An argument type passed by value (not a reference). -/
def IsByValue (T : LType) : Prop := ∀ k : RefKind, ∀ u : LType, T ≠ LType.ref k u

/-- Aliasing is permitted even when the corresponding parameter is not of a
reference type: an argument `u` of a by-value type `T` is delivered to the
target as the very same object, with its own (by-value) type. -/
theorem passArgs_nil_byValue (S : Semantics) (T : LType) (u : S.Val) (h : IsByValue T)
    (hu : S.typeOf u = T) {vs : List S.Val} (hp : passArgs S [] [u] = .ok vs) :
    ∃ u', vs = [u'] ∧ u' = u ∧ IsByValue (S.typeOf u') := by
  rw [passArgs_nil S [u]] at hp
  cases hp
  exact ⟨u, rfl, rfl, hu ▸ h⟩

/-- With aliasing everywhere the nested invocation is the invocation of the
wrapper whose target is `x` ([func.wrap.func.inv]/1). -/
theorem nestedInvoke_eq_invoke {S : Semantics} (k : WrapperKind) (w : WrapperSig) (x : S.Val)
    (us : List S.Val) :
    nestedInvoke S w x [] us = Wrapper.invoke (⟨k, w, some x⟩ : Wrapper S) us := by
  rw [nestedInvoke, Wrapper.invoke, passArgs_nil S us]
  rfl
  -- `WrapperState.call` on `some x` is `INVOKE<R>(x, us)`.

/-- The type of every argument delivered to `x` is the type of the argument
in the same position of the invocation of `t`. -/
theorem passArgs_nil_type (S : Semantics) (us : List S.Val) {vs : List S.Val}
    (h : passArgs S [] us = .ok vs) : vs.map S.typeOf = us.map S.typeOf :=
  passArgs_type S [] us vs h

/-- The example of [func.wrap.general]/2:
`move_only_function<void(T)> f{copyable_function<void(T)>{[](T) {}}}; f(t);`.
The argument `t` is passed from the invocation of `f` to the `copyable_function`
target and from there to the lambda: two passes, each an alias or a copy, so
the number of copies of `T` is unspecified (0, 1 or 2). -/
def aliasExamplePasses : List (List ArgPass) :=
  [[.alias, .alias], [.alias, .copy], [.copy, .alias], [.copy, .copy]]

/-- There are four permitted pass lists in the example. -/
theorem aliasExamplePasses_length : aliasExamplePasses.length = 4 := by
  simp [aliasExamplePasses]

/-- In the example, at most two copies of `T` are made. -/
theorem aliasExamplePasses_copies_le {ps : List ArgPass} (h : ps ∈ aliasExamplePasses) :
    ps.length = 2 ∧ ArgPass.copies ps ≤ 2 := by
  simp only [aliasExamplePasses, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · simp [ArgPass.copies]
  · simp [ArgPass.copies]
  · simp [ArgPass.copies]
  · simp [ArgPass.copies]

/-- Every number of copies from 0 to 2 is permitted by the example. -/
theorem aliasExamplePasses_copies (n : Nat) (h : n ≤ 2) :
    ∃ ps ∈ aliasExamplePasses, ArgPass.copies ps = n := by
  rcases n with _ | _ | _ | _
  · exact ⟨[.alias, .alias], by simp [aliasExamplePasses], by simp [ArgPass.copies]⟩
  · exact ⟨[.copy, .alias], by simp [aliasExamplePasses], by simp [ArgPass.copies]⟩
  · exact ⟨[.copy, .copy], by simp [aliasExamplePasses], by simp [ArgPass.copies]⟩
  · omega

/-- In every permitted case of the example the lambda's parameter has type
`T`, the type of `t`. -/
theorem aliasExample_types (S : Semantics) (T : LType) (t : S.Val) (ht : S.typeOf t = T)
    {ps : List ArgPass} (_h : ps ∈ aliasExamplePasses) {vs : List S.Val}
    (hp : passArgs S ps [t] = .ok vs) : vs.map S.typeOf = [T] := by
  rw [passArgs_type S ps [t] vs hp, List.map_cons, List.map_nil, ht]

/-! ## [func.wrap.func.con]/5, /7, /15 and [func.wrap.general]/3: recommended implementation practices -/

/-- The "small callable objects" named by the recommendations of
[func.wrap.func.con]/5, /7 and /15: a function pointer, a
`reference_wrapper<T>`, or an object holding only a pointer or reference to
an object and a member function pointer (modelled as a bind expression). -/
def SmallObjectType : LType → Bool
  | .ptr (.fun _ _ _ _) => true
  | .refWrap _ => true
  | .bindExpr _ => true
  | _ => false

#guard SmallObjectType (.ptr (.fun ⟨.fund .int, []⟩ {} none true)) = true
#guard SmallObjectType (.refWrap (.fund .int)) = true
#guard SmallObjectType (.bindExpr ⟨.fund .int, []⟩) = true
#guard SmallObjectType (.fund .int) = false
#guard SmallObjectType (.function ⟨.fund .int, []⟩) = false

/-- Where a wrapper stores its target object. -/
inductive TargetStorage where
  /-- Inside the wrapper object itself. -/
  | inlineStorage
  /-- In dynamically allocated storage ([basic.stc.dynamic]). -/
  | dynamicStorage
  deriving Repr, DecidableEq, Inhabited

/-- An implementation's small-object optimization: which target types are
stored inside the wrapper without dynamically allocated memory. -/
structure StoragePolicy where
  /-- The target types stored inline. -/
  inlineFor : LType → Bool

/-- The storage used for a target of type `Ty`. -/
def StoragePolicy.storage (p : StoragePolicy) (Ty : LType) : TargetStorage :=
  if p.inlineFor Ty then .inlineStorage else .dynamicStorage

/-- A type stored inline under the policy gets inline storage. -/
theorem StoragePolicy.storage_inline {p : StoragePolicy} {Ty : LType} (h : p.inlineFor Ty = true) :
    p.storage Ty = .inlineStorage := by simp [StoragePolicy.storage, h]

/-- A type not stored inline under the policy needs dynamic storage. -/
theorem StoragePolicy.storage_dynamic {p : StoragePolicy} {Ty : LType} (h : p.inlineFor Ty = false) :
    p.storage Ty = .dynamicStorage := by simp [StoragePolicy.storage, h]

/-- The policy recommended by [func.wrap.func.con]/5, /7 and /15: no
dynamically allocated memory for small callable objects. -/
def RecommendedStoragePolicy : StoragePolicy := ⟨SmallObjectType⟩

/-- Under the recommended policy small callable objects are stored inline. -/
theorem RecommendedStoragePolicy_small (Ty : LType) (h : SmallObjectType Ty = true) :
    RecommendedStoragePolicy.inlineFor Ty = true := h

/-- Under the recommended policy every other target type needs dynamic
storage. -/
theorem RecommendedStoragePolicy_dynamic (Ty : LType) (h : SmallObjectType Ty = false) :
    RecommendedStoragePolicy.storage Ty = .dynamicStorage :=
  StoragePolicy.storage_dynamic h

/-- The dynamic allocation a wrapper performs for a target ([basic.stc.dynamic]);
`bad_alloc` reports failure ([bad.alloc]). -/
structure AllocSemantics (S : Semantics) where
  /-- `operator new` for the storage of a target of type `Ty`. -/
  alloc : LType → Result Unit
  /-- Allocation failure throws `bad_alloc` ([bad.alloc]) and nothing else. -/
  alloc_throws (Ty : LType) {e : Exn} : alloc Ty = .throws e → e = .bad_alloc

/-- Initializing a target object of type `Ty` in a wrapper under a storage
policy: a dynamically stored target obtains its storage first, then the
object is initialized. -/
def StoragePolicy.initTarget (S : Semantics) (A : AllocSemantics S)
    (p : StoragePolicy) (Ty : LType) (init : Result S.Val) : Result S.Val :=
  if p.inlineFor Ty then init else (A.alloc Ty).seq (fun _ => init)

/-- The state of a copy under a storage policy: no target stays no target, a
target is copied and stored according to the policy. -/
def StoragePolicy.copyState (S : Semantics) (A : AllocSemantics S) (p : StoragePolicy) :
    WrapperState S → Result (WrapperState S)
  | none => .ok none
  | some v => (p.initTarget S A (S.typeOf v) (S.copy v)).map some

/-- Copying a present target under a policy copies and stores it. -/
theorem StoragePolicy.copyState_some (S : Semantics) (A : AllocSemantics S) (p : StoragePolicy)
    (v : S.Val) : p.copyState S A (some v) = (p.initTarget S A (S.typeOf v) (S.copy v)).map some := rfl

/-- For an inline-stored target the initialization is the plain initialization
of the callable object. -/
theorem StoragePolicy.initTarget_inline (S : Semantics) (A : AllocSemantics S)
    {p : StoragePolicy} {Ty : LType} (h : p.inlineFor Ty = true) (init : Result S.Val) :
    p.initTarget S A Ty init = init := by
  simp only [StoragePolicy.initTarget, h, ite_true]

/-- Initializing a target may throw `bad_alloc` (from the storage) or
whatever the initialization of the callable object throws
([func.wrap.func.con]/4, /14). -/
theorem StoragePolicy.initTarget_throws (S : Semantics) (A : AllocSemantics S)
    (p : StoragePolicy) (Ty : LType) (init : Result S.Val) {e : Exn}
    (h : p.initTarget S A Ty init = .throws e) : e = .bad_alloc ∨ init = .throws e := by
  simp only [StoragePolicy.initTarget] at h
  split at h
  · exact Or.inr h
  · rcases Result.seq_throws h with h₁ | ⟨_, h₁, h₂⟩
    · rw [← A.alloc_throws Ty h₁]; exact Or.inl rfl
    · exact Or.inr h₂

/-- For an inline-stored target `bad_alloc` can only come from the
initialization of the callable object itself. -/
theorem StoragePolicy.initTarget_noBadAlloc (S : Semantics) (A : AllocSemantics S)
    {p : StoragePolicy} {Ty : LType} (h : p.inlineFor Ty = true) (init : Result S.Val)
    (hn : ∀ e : Exn, init ≠ .throws e) {e : Exn} : p.initTarget S A Ty init ≠ .throws e := by
  rw [p.initTarget_inline S A h]
  exact hn e

/-- Copy construction of a wrapper ([func.wrap.func.con]/3–4) under a storage
policy: `!*this` if `!f`, otherwise a copy of `f`'s target object stored
according to the policy. -/
def Wrapper.copyUnder (S : Semantics) (A : AllocSemantics S) (p : StoragePolicy)
    (w : Wrapper S) : Result (Wrapper S) :=
  (p.copyState S A w.state).map (fun st => { w with state := st })

/-- Copying a wrapper with a target copies the target. -/
theorem Wrapper.copyUnder_some (S : Semantics) (A : AllocSemantics S) (p : StoragePolicy)
    (w : Wrapper S) (v : S.Val) (hv : w.state = some v) :
    Wrapper.copyUnder S A p w = (p.initTarget S A (S.typeOf v) (S.copy v)).map
      (fun v' => { w with state := some v' }) := by
  rw [Wrapper.copyUnder, hv, StoragePolicy.copyState_some, Result.map_map]

/-- Copying a wrapper without a target is `!*this` and throws nothing
([func.wrap.func.con]/3–4). -/
theorem Wrapper.copyUnder_none (S : Semantics) (A : AllocSemantics S) (p : StoragePolicy)
    (w : Wrapper S) (hv : w.state = none) : Wrapper.copyUnder S A p w = .ok w := by
  obtain ⟨k, sig, st⟩ := w
  cases st with
  | none => simp only [Wrapper.copyUnder, StoragePolicy.copyState, Result.map_ok]
  | some v => simp at hv

/-- For an inline-stored target, copying is the copy of the target object
alone: no allocation is involved. -/
theorem Wrapper.copyUnder_inline (S : Semantics) (A : AllocSemantics S)
    (p : StoragePolicy) (w : Wrapper S) {v : S.Val} (hv : w.state = some v)
    (h : p.inlineFor (S.typeOf v) = true) :
    Wrapper.copyUnder S A p w = (S.copy v).map (fun v' => { w with state := some v' }) := by
  rw [Wrapper.copyUnder_some S A p w v hv, p.initTarget_inline S A h]

/-- A `reference_wrapper<T>` target is a small callable object. -/
theorem SmallObjectType_of_isReferenceWrapper {t : LType} (h : t.isReferenceWrapper = true) :
    SmallObjectType t = true := by
  cases t <;> first
    | rfl
    | simp_all [LType.isReferenceWrapper, LType.referenceWrapperTarget?]

/-- A function pointer target is a small callable object. -/
theorem SmallObjectType_of_isFunctionPointer {t : LType} (h : t.isFunctionPointer = true) :
    SmallObjectType t = true := by
  cases t with
  | ptr p => cases p <;> first | rfl | simp [LType.isFunctionPointer, LType.isFunction] at h
  | _ => simp [LType.isFunctionPointer] at h

/-- A `reference_wrapper` or function pointer target is a small callable
object. -/
theorem SmallObjectType_of_small {t : LType}
    (h : t.isReferenceWrapper = true ∨ t.isFunctionPointer = true) : SmallObjectType t = true := by
  cases h with
  | inl h => exact SmallObjectType_of_isReferenceWrapper h
  | inr h => exact SmallObjectType_of_isFunctionPointer h

/-- For a small callable target and the recommended policy, the copy
constructor throws nothing once the copy of the target throws nothing, which
is what [func.wrap.func.con]/4 requires for a `reference_wrapper` or a
function pointer target. -/
theorem Wrapper.copyUnder_recommended_nothrow (S : Semantics) (A : AllocSemantics S)
    (w : Wrapper S) {v : S.Val} (hv : w.state = some v)
    (hsmall : (S.typeOf v).isReferenceWrapper || (S.typeOf v).isFunctionPointer = true)
    (hcopy : ∀ e : Exn, S.copy v ≠ .throws e) {e : Exn} :
    Wrapper.copyUnder S A RecommendedStoragePolicy w ≠ .throws e := by
  have hs : SmallObjectType (S.typeOf v) = true :=
    SmallObjectType_of_small (Bool.or_eq_true_iff.mp hsmall)
  rw [Wrapper.copyUnder_some S A RecommendedStoragePolicy w v hv,
    RecommendedStoragePolicy.initTarget_inline S A (RecommendedStoragePolicy_small _ hs)]
  exact fun h => hcopy e ((Result.map_eq_throws_iff _ _ e).mp h)

/-- The `F&&` constructor ([func.wrap.func.con]/12–14) under a storage policy:
the target `FD` initialized from `f` is stored according to the policy. -/
def Wrapper.ctorFUnder (S : Semantics) (A : AllocSemantics S) (p : StoragePolicy)
    (k : WrapperKind) (w : WrapperSig) (f : S.Val) : Result (Wrapper S) :=
  (S.initDecay f).seq fun v => (p.initTarget S A (S.typeOf v) (.ok v)).map (fun v' => ⟨k, w, some v'⟩)

/-- For a small callable target and the recommended policy, the `F&&`
constructor throws nothing when the initialization of the target completes,
which is what [func.wrap.func.con]/14 requires for a `reference_wrapper` or
a function pointer target. -/
theorem Wrapper.ctorFUnder_recommended_nothrow (S : Semantics) (A : AllocSemantics S)
    (k : WrapperKind) (w : WrapperSig) (f : S.Val) {v : S.Val}
    (hi : S.initDecay f = .ok v)
    (hsmall : (S.typeOf v).isReferenceWrapper || (S.typeOf v).isFunctionPointer = true)
    {e : Exn} : Wrapper.ctorFUnder S A RecommendedStoragePolicy k w f ≠ .throws e := by
  have hs : SmallObjectType (S.typeOf v) = true :=
    SmallObjectType_of_small ((Bool.or_eq_true_iff.mp hsmall))
  intro h
  rw [Wrapper.ctorFUnder, hi] at h
  simp only [Result.seq] at h
  rw [Result.map_eq_throws_iff _ _ e] at h
  rw [RecommendedStoragePolicy.initTarget_inline S A (RecommendedStoragePolicy_small _ hs)] at h
  exact absurd h (Result.ok_ne_throws v e)

/-- Access to the target object of a wrapper object of the program, for
wrapper objects that are themselves stored as targets. `innerTarget` yields
the innermost target: its own `innerTarget` is empty, and invoking the wrapper
invokes that target with the same arguments ([func.wrap.func.inv]/1). -/
structure WrapperNesting (S : Semantics) where
  /-- The innermost target object of a wrapper object, if it has one. -/
  innerTarget : S.Val → Option S.Val
  /-- Only wrapper objects have inner targets. -/
  innerTarget_type {x y : S.Val} : innerTarget x = some y → (S.typeOf x).isWrapperSpecialization = true
  /-- The innermost target is not itself a wrapper with a target. -/
  innerTarget_innermost {x y : S.Val} : innerTarget x = some y → innerTarget y = none
  /-- A wrapper object delivers a call to its target unchanged. -/
  innerTarget_call (R : LType) (x : S.Val) (us : List S.Val) : ∀ y : S.Val,
    innerTarget x = some y → S.invokeR R x us = S.invokeR R y us

/-- A wrapper is double wrapped: its target object is itself a wrapper object
that has a target. -/
def Wrapper.isDoubleWrapped {S : Semantics} (N : WrapperNesting S) (t : Wrapper S) : Prop :=
  ∃ v, t.state = some v ∧ ∃ y, N.innerTarget v = some y

/-- A construction from a program object avoids double wrapping
([func.wrap.general]/3) when no wrapper it produces from a wrapper object
`f` that has a target is double wrapped. -/
def AvoidsDoubleWrapping {S : Semantics} (N : WrapperNesting S)
    (ctor : S.Val → Result (Wrapper S)) : Prop :=
  ∀ f y, N.innerTarget f = some y → ∀ t, ctor f = .ok t → ¬ Wrapper.isDoubleWrapped N t

/-- Construction from a program object `f` that stores `f`'s innermost target
directly when `f` is a non-empty wrapper object and is the `F&&` constructor
otherwise: this is how an implementation avoids double wrapping. -/
def Wrapper.ctorUnwrapped (S : Semantics) (N : WrapperNesting S) (k : WrapperKind)
    (w : WrapperSig) (f : S.Val) : Result (Wrapper S) :=
  match N.innerTarget f with
  | some y => .ok ⟨k, w, some y⟩
  | none => Wrapper.ctorF S k w f

/-- Unwrapping avoids double wrapping: the target of the result is the
innermost target of `f`, which has no target of its own. -/
theorem Wrapper.ctorUnwrapped_not_doubleWrapped (S : Semantics)
    (N : WrapperNesting S) (k : WrapperKind) (w : WrapperSig) (f : S.Val) (y : S.Val)
    (h : N.innerTarget f = some y) : ¬ Wrapper.isDoubleWrapped N ⟨k, w, some y⟩ := by
  rintro ⟨v, hv, z, hz⟩
  cases hv
  rw [N.innerTarget_innermost h] at hz
  simp at hz

/-- When `f` is moved into the wrapper as its own target, the plain `F&&`
constructor double wraps a non-empty wrapper object `f`. -/
theorem Wrapper.ctorF_doubleWrapped (S : Semantics) (N : WrapperNesting S)
    (k : WrapperKind) (w : WrapperSig) (f : S.Val) (y : S.Val) (h : N.innerTarget f = some y)
    (hn : S.isNullPtrValue f = false) (he : S.isEmptyWrapper f = false) (hm : S.initDecay f = .ok f)
    {t : Wrapper S} (ht : Wrapper.ctorF S k w f = .ok t) : Wrapper.isDoubleWrapped N t := by
  rw [Wrapper.ctorF_other S k w f hn he, hm, Result.map_ok] at ht
  cases ht
  exact ⟨f, rfl, y, h⟩

/-- The recommendation of [func.wrap.general]/3 is satisfiable: constructing
wrappers by unwrapping avoids double wrapping. -/
theorem Wrapper.ctorUnwrapped_avoidsDoubleWrapping (S : Semantics) (N : WrapperNesting S)
    (k : WrapperKind) (w : WrapperSig) :
    AvoidsDoubleWrapping N (fun f => Wrapper.ctorUnwrapped S N k w f) := by
  intro f y h t ht
  simp only [Wrapper.ctorUnwrapped, h, Result.ok.injEq] at ht
  subst ht
  exact Wrapper.ctorUnwrapped_not_doubleWrapped S N k w f y h

/-- When the plain `F&&` constructor is used on a moved-in non-empty wrapper
object, the result is double wrapped, so that constructor does not satisfy
the recommendation. -/
theorem Wrapper.ctorF_doubleWraps (S : Semantics) (N : WrapperNesting S) (k : WrapperKind)
    (w : WrapperSig) (f : S.Val) (y : S.Val) (h : N.innerTarget f = some y)
    (hn : S.isNullPtrValue f = false) (he : S.isEmptyWrapper f = false)
    (hm : S.initDecay f = .ok f) :
    ¬ AvoidsDoubleWrapping N (fun g => Wrapper.ctorF S k w g) := by
  intro ha
  have ht : (fun g => Wrapper.ctorF S k w g) f = .ok ⟨k, w, some f⟩ := by
    show Wrapper.ctorF S k w f = .ok ⟨k, w, some f⟩
    rw [Wrapper.ctorF_other S k w f hn he, hm, Result.map_ok]
  exact ha f y h _ ht (Wrapper.ctorF_doubleWrapped S N k w f y h hn he hm ht)

/-- Avoiding double wrapping is not observable: a call of the unwrapped
wrapper is a call of the double-wrapped one, both are `INVOKE<R>(y, us...)`
where `y` is the innermost target of `f`. -/
theorem Wrapper.ctorUnwrapped_call (S : Semantics)
    (N : WrapperNesting S) (k : WrapperKind) (w : WrapperSig) (f : S.Val) (y : S.Val)
    (h : N.innerTarget f = some y) (us : List S.Val) :
    (Wrapper.ctorUnwrapped S N k w f).map (fun t => Wrapper.invoke t us) =
      .ok (S.invokeR w.R y us) := by
  rw [Wrapper.ctorUnwrapped, h, Result.map_ok]
  rw [Wrapper.invoke_some _ y rfl us, (N.innerTarget_call w.R f us y h).symm]

/-- The implementation practices recommended for the wrappers: the
small-object optimization for small callable objects
([func.wrap.func.con]/5, /7, /15) and avoiding double wrapping
([func.wrap.general]/3), over an allocation model and a nesting model. -/
structure RecommendedWrapImpl (S : Semantics) where
  /-- How targets are stored. -/
  policy : StoragePolicy
  /-- No dynamically allocated memory for small callable objects. -/
  small_inline : ∀ Ty, SmallObjectType Ty = true → policy.inlineFor Ty = true
  /-- The allocation performed for dynamically stored targets. -/
  alloc : AllocSemantics S
  /-- The target of a wrapper object, used to avoid double wrapping. -/
  nesting : WrapperNesting S

/-- The recommended policy of the structure stores every small callable
object inline. -/
theorem RecommendedWrapImpl.small_inline' (I : RecommendedWrapImpl S) (Ty : LType)
    (h : SmallObjectType Ty = true) : I.policy.storage Ty = .inlineStorage :=
  StoragePolicy.storage_inline (I.small_inline Ty h)

/-- For the recommended implementation, copying a wrapper whose target is a
small callable object never throws `bad_alloc`: the copy is the copy of the
target alone. -/
theorem RecommendedWrapImpl.copyUnder_small {S : Semantics} (I : RecommendedWrapImpl S)
    (w : Wrapper S) {v : S.Val} (hv : w.state = some v) (h : SmallObjectType (S.typeOf v) = true) :
    Wrapper.copyUnder S I.alloc I.policy w = (S.copy v).map (fun v' => { w with state := some v' }) :=
  Wrapper.copyUnder_inline S I.alloc I.policy w hv (I.small_inline _ h)

/-! ## [func.wrap.func.con]/18: the deduction example -/

/-- The example of [func.wrap.func.con]/18: `function g = [&](double) { return i; }`
with `i` an `int`. The closure's `operator()` is a non-static member function
with signature `int(double)`, so `&F::operator()` has type
`int (F::*)(double)`. -/
def LambdaExample : LType :=
  .memptr (.other 1) (.fun ⟨.fund .int, [.fund .double]⟩ CV.c none false)

/-- The constraint of the deduction guide holds for the closure:
`&F::operator()` is well-formed and a member function of the form
`R(G::*)(A...)`. -/
theorem LambdaExample_constraints : FunctionDeduction.operatorConstraints LambdaExample := by
  simp [FunctionDeduction.operatorConstraints, FunctionDeduction.operatorType, LambdaExample]

/-- The deduced type is `function<int(double)>`. -/
theorem LambdaExample_deduces :
    (FunctionDeduction.fromOperator LambdaExample).map (WrapperKind.libraryType .function) =
      some (.function ⟨.fund .int, [.fund .double]⟩) := rfl

/-- Its call signature is `int(double)`. -/
theorem LambdaExample_signature :
    (FunctionDeduction.fromOperator LambdaExample).map (fun w => w.signature) =
      some ⟨.fund .int, [.fund .double]⟩ := rfl

/-- `function<R(A...)>` deduced from the guide is the specialization with the
closure's `operator()` signature and a `const` `operator()`
([func.wrap.func.general]/1). -/
theorem FunctionDeduction.fromOperator_sig {F : LType} {s : Signature}
    (h : FunctionDeduction.operatorType F = some s) :
    FunctionDeduction.fromOperator F = some (stdFunctionSig s.ret s.args) := by
  simp [FunctionDeduction.fromOperator, h]

/-! ## [func.wrap.badcall]/2: the class `bad_function_call` and `what()` -/

/-- The exception classes [func.wrap.badcall]/1 names: `std::exception`
([exception]) and `bad_function_call`, which derives from it. -/
inductive ExceptionType where
  /-- `std::exception`. -/
  | stdException
  /-- `std::bad_function_call : public exception`. -/
  | badFunctionCall
  deriving Repr, DecidableEq

/-- The base class of an exception class of this unit. -/
def ExceptionType.base : ExceptionType → Option ExceptionType
  | .badFunctionCall => some .stdException
  | .stdException => none

/-- `bad_function_call` derives from `exception`; `exception` has no base in
this model. -/
theorem ExceptionType.base_badFunctionCall :
    ExceptionType.base .badFunctionCall = some .stdException := rfl

/-- The dynamic type of the object thrown, for the exceptions of this unit. -/
def Exn.exceptionType : Exn → Option ExceptionType
  | .bad_function_call => some .badFunctionCall
  | _ => none

/-- The exception thrown by an empty wrapper's call has type
`bad_function_call` ([func.wrap.badcall]/1). -/
theorem Wrapper.invoke_empty_type {S : Semantics} (w : Wrapper S) (h : w.toBool = false)
    (args : List S.Val) {e : Exn} (he : Wrapper.invoke w args = .throws e) :
    Exn.exceptionType e = some .badFunctionCall := by
  rw [Wrapper.invoke_empty w h args] at he
  cases he
  rfl

/-- The implementation-defined part of `bad_function_call`
([func.wrap.badcall]/2): the ntbs returned by `what()`. -/
structure BadFunctionCallImpl where
  /-- The implementation-defined return value of `bad_function_call::what()`,
  a null-terminated byte string. -/
  what : String
  /-- An ntbs contains no null character. -/
  noNul : ∀ c ∈ what.toList, c.toNat ≠ 0
  deriving Repr

/-- `const char* what() const noexcept override` on an exception object: the
ntbs for a `bad_function_call` object; `none` for an object of any other
type, which is not a member call on that object. -/
def BadFunctionCallImpl.whatOf (I : BadFunctionCallImpl) (e : Exn) : Option String :=
  match e with
  | .bad_function_call => some I.what
  | _ => none

/-- `what()` on a `bad_function_call` object returns the
implementation-defined ntbs. -/
theorem BadFunctionCallImpl.whatOf_bad_function_call (I : BadFunctionCallImpl) :
    I.whatOf .bad_function_call = some I.what := rfl

/-- `what()` never throws: for every exception object it yields the ntbs or
(no member call on that object) nothing; it yields a string exactly for a
`bad_function_call` object. -/
theorem BadFunctionCallImpl.whatOf_isSome (I : BadFunctionCallImpl) (e : Exn) :
    (I.whatOf e).isSome = true ↔ e = Exn.bad_function_call := by
  cases e <;> simp [BadFunctionCallImpl.whatOf]

/-- `what()` is `noexcept` and always returns an ntbs for the object thrown by
an empty wrapper's call; the empty wrapper's exception carries the ntbs. -/
theorem Wrapper.invoke_empty_what {S : Semantics} (I : BadFunctionCallImpl) (w : Wrapper S)
    (h : w.toBool = false) (args : List S.Val) {e : Exn}
    (he : Wrapper.invoke w args = .throws e) :
    ∃ s, I.whatOf e = some s ∧ ∀ c ∈ s.toList, c.toNat ≠ 0 := by
  rw [Wrapper.invoke_empty w h args] at he
  cases he
  exact ⟨I.what, rfl, I.noNul⟩

/-- `what()` overrides `exception::what()` ([exception]): the member is
virtual in the base class and `bad_function_call` provides the final
overrider. -/
def ExceptionType.overridesWhat : ExceptionType → Bool
  | .badFunctionCall => true
  | .stdException => false

/-- The synopsis `class bad_function_call : public exception` with
`const char* what() const noexcept override`: the object thrown by an empty
wrapper's call has dynamic type `bad_function_call`, which derives from
`exception` and provides the final overrider of `what()`. -/
theorem Wrapper.invoke_empty_overrides (I : BadFunctionCallImpl) {S : Semantics} (w : Wrapper S)
    (h : w.toBool = false) (args : List S.Val) {e : Exn}
    (he : Wrapper.invoke w args = .throws e) :
    ∃ s, Exn.exceptionType e = some .badFunctionCall ∧
      ExceptionType.base .badFunctionCall = some .stdException ∧
      ExceptionType.overridesWhat .badFunctionCall = true ∧
      I.whatOf e = some s := by
  rw [Wrapper.invoke_empty w h args] at he
  cases he
  exact ⟨I.what, rfl, rfl, rfl, rfl⟩

end CppStd.Utilities.Part07
