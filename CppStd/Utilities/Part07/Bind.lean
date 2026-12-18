import CppStd.Utilities.Part07.Common
import CppStd.Utilities.Part07.IdentityNotFn

/-!
# [func.bind]: function object binders

`bind` is an argument forwarding call wrapper whose bound arguments are
transformed according to their decayed type ([func.bind.bind]/6): a
`reference_wrapper` is unwrapped, a bind expression is invoked on the
unbound arguments, a placeholder is replaced by an unbound argument, and
any other bound argument is passed as an lvalue. The classification is a
computable function of the bound argument's type; the values it produces are
given by an evaluation structure.
-/

namespace CppStd.Utilities.Part07

/-! ## [func.bind.general] -/

/-! ## Type traits -/

/-- A unary type trait ([meta.rqmts], [meta.unary]): a class with a
`value` of type `V` (the base characteristic). -/
structure TypeTrait (V : Type) where
  /-- The base characteristic's `value`. -/
  value : V
  deriving Repr

/-- The program's specializations of `is_bind_expression` and
`is_placeholder` for program-defined types ([func.bind.isbind]/2,
[func.bind.isplace]/2). -/
structure ProgramTraits where
  /-- Program-defined types `T` for which `is_bind_expression<T>` has base
  characteristic `true_type`. -/
  bindExprTypes : LType → Bool
  /-- Program-defined types `T` for which `is_placeholder<T>` has base
  characteristic `integral_constant<int, N>`. -/
  placeholderTypes : LType → Option Nat
  /-- A program may specialize `is_placeholder` only with `N > 0`
  ([func.bind.isplace]/2). -/
  placeholderTypes_pos (t : LType) {n : Nat} : placeholderTypes t = some n → 0 < n
  /-- A program-defined type is not both a bind expression and a
  placeholder: the two specializations name disjoint types
  ([func.bind.bind]/6 lists the cases in this order). -/
  disjoint (t : LType) : bindExprTypes t = true → placeholderTypes t = none

/-- `is_bind_expression_v<T>` ([func.bind.isbind]/2): `true` if `T` is a
type returned from `bind` (the `bindExpr` types) or a program-defined type so
specialized, otherwise `false`. -/
def is_bind_expression_v (P : ProgramTraits) : LType → Bool
  | .bindExpr _ => true
  | t => P.bindExprTypes t

/-- The trait `is_bind_expression<T>` with base characteristic
`integral_constant<bool, is_bind_expression_v<T>>`. -/
def is_bind_expression (P : ProgramTraits) (T : LType) : TypeTrait Bool :=
  ⟨is_bind_expression_v P T⟩

theorem is_bind_expression_bindExpr (P : ProgramTraits) (s : Signature) :
    (is_bind_expression P (.bindExpr s)).value = true := rfl

theorem is_bind_expression_other (P : ProgramTraits) (t : LType)
    (h : ∀ s, t ≠ .bindExpr s) : (is_bind_expression P t).value = P.bindExprTypes t := by
  cases t <;> simp_all [is_bind_expression, is_bind_expression_v]

/-- `is_placeholder_v<T>` ([func.bind.isplace]/2): the `J` of
`std::placeholders::_J`, the program's `N`, otherwise `0`. -/
def is_placeholder_v (P : ProgramTraits) : LType → Nat
  | .placeholder n => n
  | t => (P.placeholderTypes t).getD 0

/-- The trait `is_placeholder<T>` with base characteristic
`integral_constant<int, is_placeholder_v<T>>`. -/
def is_placeholder (P : ProgramTraits) (T : LType) : TypeTrait Nat :=
  ⟨is_placeholder_v P T⟩

theorem is_placeholder_std (P : ProgramTraits) (j : Nat) :
    (is_placeholder P (.placeholder j)).value = j := rfl

theorem is_placeholder_zero (P : ProgramTraits) (t : LType)
    (h : ∀ n, t ≠ .placeholder n) (hP : P.placeholderTypes t = none) :
    (is_placeholder P t).value = 0 := by
  cases t <;> simp_all [is_placeholder, is_placeholder_v]

/-- [func.bind.general]/1: the binder mechanism consists of a call wrapper
`bind` ([func.bind.bind]) together with the detection traits
`is_bind_expression` and `is_placeholder`, which are defined in terms of the
decay type of a bind expression and of the placeholder types
([func.bind.isbind]/2, [func.bind.isplace]/2). -/
def isBindExpressionOrPlaceholder (P : ProgramTraits) (T : LType) : Bool :=
  is_bind_expression_v P T || 0 < is_placeholder_v P T

theorem isBindExpressionOrPlaceholder_bindExpr (P : ProgramTraits) (s : Signature) :
    isBindExpressionOrPlaceholder P (.bindExpr s) = true := by
  simp [isBindExpressionOrPlaceholder, is_bind_expression_v]

theorem isBindExpressionOrPlaceholder_placeholder (P : ProgramTraits) {n : Nat} (hn : 0 < n) :
    isBindExpressionOrPlaceholder P (.placeholder n) = true := by
  simp [isBindExpressionOrPlaceholder, is_placeholder_v, hn]

theorem isBindExpressionOrPlaceholder_other (P : ProgramTraits) (t : LType)
    (ht : ∀ s n, t ≠ .bindExpr s ∧ t ≠ .placeholder n)
    (hP : P.bindExprTypes t = false ∧ P.placeholderTypes t = none) :
    isBindExpressionOrPlaceholder P t = false := by
  cases t
  case bindExpr s => exact absurd rfl (ht s 0).1
  case placeholder n => exact absurd rfl (ht ⟨.fund .int, []⟩ n).2
  all_goals simp_all [isBindExpressionOrPlaceholder, is_bind_expression_v, is_placeholder_v]

/-- A program-defined placeholder has positive value. -/
theorem is_placeholder_program_pos (P : ProgramTraits) (t : LType) {n : Nat}
    (ht : ∀ n, t ≠ LType.placeholder n) (h : P.placeholderTypes t = some n) :
    0 < (is_placeholder P t).value := by
  cases t
  all_goals first
    | exact absurd rfl (ht _)
    | (simp only [is_placeholder, is_placeholder_v]
       rw [h, Option.getD_some]
       exact P.placeholderTypes_pos _ h)

/-- The implementation-defined number of placeholders and the further
implementation choices of [func.bind.place]. -/
structure PlaceholderImpl where
  /-- The number `M` of placeholders; implementation-defined
  ([func.bind.place]/1). -/
  M : Nat
  /-- Whether the placeholder types meet the \oldconcept{CopyAssignable}
  requirements; implementation-defined ([func.bind.place]/2). -/
  copyAssignable : Bool
  deriving Repr

/-- The placeholders `std::placeholders::_J` for `1 ≤ J ≤ M`
([func.bind.place]). -/
def PlaceholderImpl.placeholders (I : PlaceholderImpl) : List LType :=
  (List.range I.M).map (fun i => .placeholder (i + 1))

/-- `_1` to `_M` are exactly the standard placeholders. -/
theorem PlaceholderImpl.placeholders_mem (I : PlaceholderImpl) (j : Nat) :
    .placeholder j ∈ I.placeholders ↔ 1 ≤ j ∧ j ≤ I.M := by
  simp only [PlaceholderImpl.placeholders, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩; cases he; omega
  · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩

/-- The standard placeholder `_J` has `is_placeholder_v` equal to `J`. -/
theorem is_placeholder_std_mem (P : ProgramTraits) (I : PlaceholderImpl) {j : Nat}
    (_h : .placeholder j ∈ I.placeholders) : (is_placeholder P (.placeholder j)).value = j :=
  is_placeholder_std P j

/-! ## [func.bind.bind] Function template `bind` -/

/-- Mandates of `bind(F&& f, bound_args...)` ([func.bind.bind]/2):
`is_constructible_v<FD, F>` and `is_constructible_v<TD_i, T_i>` for each
bound argument, where `FD = decay_t<F>` and `TD_i = decay_t<T_i>`. -/
def BindFullMandates (T : Traits) (F : LType) (BoundArgs : List LType) : Prop :=
  T.isConstructible F.decay [F] = true ∧
    ∀ Ti ∈ BoundArgs, T.isConstructible Ti.decay [Ti] = true

/-- Preconditions of `bind` ([func.bind.bind]/3): `FD` and each `TD_i` meet
the \oldconcept{MoveConstructible} and \oldconcept{Destructible} requirements,
and `INVOKE(fd, w_1, ..., w_N)` is a valid expression for some values `w_i`
where `N = sizeof...(bound_args)`. -/
def BindFullExpects (T : Traits) (S : Semantics) (F : LType) (BoundArgs : List LType)
    (f : S.Val) : Prop :=
  T.isMoveConstructible F.decay = true ∧
    (∀ Ti ∈ BoundArgs, T.isMoveConstructible Ti.decay = true) ∧
    ∃ ws : List S.Val, ws.length = BoundArgs.length ∧ (S.invoke f ws).isOk = true

/-- The cv-qualifiers of the call wrapper `g` as used in the call pattern
([func.bind.bind]/6); invoking a `volatile`-qualified `g` is ill-formed
([func.bind.bind]/4). -/
def BindCV := CV

/-- The call wrapper's `operator()` invocation with cv-qualification `cv`.
[func.bind.bind]/4: a program that attempts to invoke a volatile-qualified
`g` is ill-formed. -/
def BindInvocationConformance (cv : BindCV) : CppStd.Conformance :=
  if cv.volatile then .illFormed else .wellFormed

theorem bind_volatile_illFormed : BindInvocationConformance CV.v = CppStd.Conformance.illFormed := by
  simp [BindInvocationConformance, CV.v]

theorem bind_nonvolatile_wellFormed {cv : BindCV} (h : cv.volatile = false) :
    BindInvocationConformance cv = CppStd.Conformance.wellFormed := by
  simp [BindInvocationConformance, h]

/-- The evaluation of the bound-argument expressions of [func.bind.bind]/6:
the unwrapping `td_i.get()` of a `reference_wrapper` and the result type of
invoking a callable ([func.require] via `invoke_result_t`). -/
structure BindEval (S : Semantics) where
  /-- `td_i.get()` for a `reference_wrapper<T>` object. -/
  get : S.Val → S.Val
  /-- `invoke_result_t<F, Args...>` ([func.invoke]). -/
  invokeResult : LType → List LType → LType

/-- The four kinds of bound argument of [func.bind.bind]/6, in the order the
draft lists them. -/
inductive BoundArgCase where
  /-- `TD_i` is `reference_wrapper<T>`: the argument is `td_i.get()` of type `T&`. -/
  | refWrap (T : LType)
  /-- `is_bind_expression_v<TD_i>`: the argument is
  `static_cast<cv TD_i&>(td_i)(forward<U_j>(u_j)...)` of type
  `invoke_result_t<cv TD_i&, U_j...>&&`. -/
  | bindExpr (cv : CV) (TD : LType)
  /-- `is_placeholder_v<TD_i>` is `j ≠ 0`: the argument is `forward<U_j>(u_j)`
  of type `U_j&&`. -/
  | placeholder (j : Nat) (U : LType)
  /-- Otherwise the argument is `td_i` of type `cv TD_i&`. -/
  | plain (cv : CV) (TD : LType)
  deriving Repr

/-- Classification of a decayed bound argument type `TD` given the types `us`
of the unbound arguments ([func.bind.bind]/6). -/
def classify (P : ProgramTraits) (cv : CV) (us : List LType) (TD : LType) : BoundArgCase :=
  match TD with
  | .refWrap T => .refWrap T
  | TD =>
      if is_bind_expression_v P TD then .bindExpr cv TD
      else
        let j := is_placeholder_v P TD
        if j > 0 then .placeholder j (us[j - 1]?.getD (LType.fund Fundamental.int) |>.decay)
        else .plain cv TD

/-- The type `V_i` of the bound argument as passed to `INVOKE`
([func.bind.bind]/6). -/
def BoundArgCase.valueType (E : BindEval S) (unbound : List LType) : BoundArgCase → LType
  | .refWrap T => LType.mkRef .lvalue T
  | .bindExpr cv TD => .ref .rvalue (E.invokeResult (LType.qualify cv (some .lvalue) TD) unbound)
  | .placeholder _ U => .ref .rvalue U
  | .plain cv TD => LType.qualify cv (some .lvalue) TD

/-- The expression denoting the bound argument. -/
inductive BoundArgExpr (S : Semantics) where
  /-- `td_i.get()` -/
  | get (td : S.Val)
  /-- `static_cast<cv TD&>(td_i)(forward<U_j>(u_j)...)` -/
  | call (cv : CV) (td : S.Val) (us : List S.Val)
  /-- `std::forward<U_j>(u_j)`; `none` when `j > sizeof...(us)`
  (the call is then ill-formed). -/
  | forward (u : Option S.Val)
  /-- `td_i` -/
  | lvalue (cv : CV) (td : S.Val)

/-- The exception used for an out-of-range unbound argument index. -/
def PlaceholderOutOfBounds : Nat := 0

/-- The expression of a classified bound argument, given the bound argument
entity `td` and the unbound arguments `us`. -/
def BoundArgCase.expr {S : Semantics} (c : BoundArgCase) (td : S.Val) (us : List S.Val) :
    BoundArgExpr S :=
  match c with
  | .refWrap _ => .get td
  | .bindExpr cv _ => .call cv td us
  | .placeholder j _ => .forward us[j - 1]?
  | .plain cv _ => .lvalue cv td

/-- Evaluation of a bound-argument expression ([func.bind.bind]/6); only
the call of a bind expression may throw. -/
def BoundArgExpr.eval (S : Semantics) (E : BindEval S) : BoundArgExpr S → Result S.Val
  | .get td => .ok (E.get td)
  | .call _ td us => S.invoke td us
  | .forward (some u) => .ok u
  | .forward none => .throws (.other PlaceholderOutOfBounds)
  | .lvalue _ td => .ok td

/-- `bind(f, bound_args...)` ([func.bind.bind]/1, /5, /6): the state entities
are `fd` and the decay-initialized `td_i`, and a call with cv-qualification
`cv` passes `INVOKE(static_cast<V_fd>(v_fd), static_cast<V_1>(v_1), ...)`,
where each `v_i` is the value of the expression selected by `classify` on
the decayed type `TD_i` of `td_i` and the unbound arguments `us`. The
`static_cast`s preserve values, so the call invokes `fd` with the `v_i`. -/
def bindFull (S : Semantics) (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (f : S.Val) (args : List S.Val) : Result (CallWrapper S) :=
  (bindInit S f args).map fun st =>
    { call := fun us =>
        (Result.sequence (st.bound.map fun td =>
          ((classify P cv (us.map S.typeOf) (S.typeOf td)).expr td us).eval S E)).seq
        (S.invoke st.fd) }

/-- The value passed for a bound argument under `bind`. -/
def bindFullArg (S : Semantics) (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (us : List S.Val) (td : S.Val) : Result S.Val :=
  ((classify P cv (us.map S.typeOf) (S.typeOf td)).expr td us).eval S E

theorem bindFull_call_eq (S : Semantics) (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (f : S.Val) (args : List S.Val) {st : BindState S} (hst : bindInit S f args = .ok st)
    {g : CallWrapper S} (hg : bindFull S E P cv f args = .ok g) (us : List S.Val) :
    g.call us = (Result.sequence (st.bound.map (bindFullArg S E P cv us))).seq (S.invoke st.fd) := by
  obtain ⟨st', hi, hc⟩ := (Result.map_eq_ok_iff _ _ _).mp hg
  have heq : st' = st := Result.ok.inj (hi.symm.trans hst)
  subst heq
  cases hc
  rfl

/-- If no bound argument is a `reference_wrapper`, bind expression or
placeholder, every `v_i` is `td_i` and the call is
`INVOKE(fd, td_1, ..., td_N)` ([func.bind.bind]/6, last case). -/
theorem bindFull_call_plain (S : Semantics) (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (f : S.Val) (args : List S.Val) {st : BindState S} (hst : bindInit S f args = .ok st)
    {g : CallWrapper S} (hg : bindFull S E P cv f args = .ok g)
    (us : List S.Val)
    (hplain : ∀ td ∈ st.bound, classify P cv (us.map S.typeOf) (S.typeOf td) = .plain cv (S.typeOf td)) :
    g.call us = S.invoke st.fd st.bound := by
  rw [bindFull_call_eq S E P cv f args hst hg us]
  have hm : st.bound.map (bindFullArg S E P cv us) = st.bound.map (fun td => Result.ok td) := by
    refine List.map_congr_left (fun td htd => ?_)
    have h := hplain td htd
    show ((classify _ _ _ _).expr td us).eval S E = Result.ok td
    rw [h]
    rfl
  rw [hm]
  have := Result.sequence_map_ok st.bound (fun td => td)
  rw [show st.bound.map (fun a => Result.ok ((fun td => td) a)) = st.bound.map (fun td => Result.ok td) from rfl] at this
  rw [this, List.map_id']
  rfl

/-- If every bound argument is the placeholder `_j` (`1 ≤ j ≤ sizeof...(us)`),
each `v_i` is `forward<U_j>(u_j)`, i.e. the `j`-th unbound argument
([func.bind.bind]/6, third case). -/
theorem bindFull_call_placeholder (S : Semantics) (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (f : S.Val) (args : List S.Val) {st : BindState S} (hst : bindInit S f args = .ok st)
    {g : CallWrapper S} (hg : bindFull S E P cv f args = .ok g) (us : List S.Val) {j : Nat}
    (hj : j - 1 < us.length)
    (hph : ∀ td ∈ st.bound, classify P cv (us.map S.typeOf) (S.typeOf td) =
      .placeholder j ((us.map S.typeOf)[j - 1]?.getD (LType.fund Fundamental.int) |>.decay)) :
    g.call us = S.invoke st.fd (st.bound.map (fun _ => us[j - 1])) := by
  rw [bindFull_call_eq S E P cv f args hst hg us]
  have hm : st.bound.map (bindFullArg S E P cv us) =
      st.bound.map (fun _ => Result.ok us[j - 1]) := by
    refine List.map_congr_left (fun td htd => ?_)
    have h := hph td htd
    show ((classify _ _ _ _).expr td us).eval S E = Result.ok us[j - 1]
    rw [h]
    simp only [BoundArgCase.expr, BoundArgExpr.eval]
    rw [List.getElem?_eq_getElem (i := j - 1) hj]
  rw [hm, Result.sequence_map_ok]
  rfl

/-- If every bound argument is a bind expression, each `v_i` is the result
of invoking it with all unbound arguments
([func.bind.bind]/6, second case). -/
theorem bindFull_call_bindExpr (S : Semantics) (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (f : S.Val) (args : List S.Val) {st : BindState S} (hst : bindInit S f args = .ok st)
    {g : CallWrapper S} (hg : bindFull S E P cv f args = .ok g)
    (us : List S.Val)
    (hbe : ∀ td ∈ st.bound, classify P cv (us.map S.typeOf) (S.typeOf td) = .bindExpr cv (S.typeOf td)) :
    g.call us = (Result.sequence (st.bound.map (fun td => S.invoke td us))).seq (S.invoke st.fd) := by
  rw [bindFull_call_eq S E P cv f args hst hg us]
  have hm : st.bound.map (bindFullArg S E P cv us) = st.bound.map (fun td => S.invoke td us) := by
    refine List.map_congr_left (fun td htd => ?_)
    have h := hbe td htd
    show ((classify _ _ _ _).expr td us).eval S E = S.invoke td us
    rw [h]
    rfl
  rw [hm]

/-- If every bound argument is a `reference_wrapper`, each `v_i` is
`td_i.get()` ([func.bind.bind]/6, first case). -/
theorem bindFull_call_refWrap (S : Semantics) (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (f : S.Val) (args : List S.Val) {st : BindState S} (hst : bindInit S f args = .ok st)
    {g : CallWrapper S} (hg : bindFull S E P cv f args = .ok g)
    (us : List S.Val)
    (hrw : ∀ td ∈ st.bound, ∃ T, classify P cv (us.map S.typeOf) (S.typeOf td) = .refWrap T) :
    g.call us = S.invoke st.fd (st.bound.map E.get) := by
  rw [bindFull_call_eq S E P cv f args hst hg us]
  have hm : st.bound.map (bindFullArg S E P cv us) = st.bound.map (fun td => Result.ok (E.get td)) := by
    refine List.map_congr_left (fun td htd => ?_)
    obtain ⟨T, hT⟩ := hrw td htd
    show ((classify _ _ _ _).expr td us).eval S E = Result.ok (E.get td)
    rw [hT]
    rfl
  rw [hm, Result.sequence_map_ok]
  rfl

/-! ## [func.bind.place] Placeholders -/

/-- The value-level model of a placeholder `_J`: default construction, copy
and move are `constexpr` and `noexcept`; copy assignment is well-formed
(and `constexpr`, `noexcept`) exactly when the implementation says the
placeholders are \oldconcept{CopyAssignable} ([func.bind.place]/2). -/
def PlaceholderImpl.default (_I : PlaceholderImpl) (J : Nat) : Result Nat := .ok J

def PlaceholderImpl.copy (_I : PlaceholderImpl) (J : Nat) : Result Nat := .ok J

/-- Copy assignment of placeholders; `none` when the placeholder types are
not \oldconcept{CopyAssignable} (the operator is deleted). -/
def PlaceholderImpl.assign (I : PlaceholderImpl) (_J : Nat) (src _dst : Nat) : Option (Result Nat) :=
  if I.copyAssignable then some (.ok src) else none

/-- Construction, copy and move of a placeholder never throw. -/
theorem PlaceholderImpl.copy_nothrow (I : PlaceholderImpl) (J : Nat) (e : Exn) :
    I.copy J ≠ .throws e := by simp [PlaceholderImpl.copy]

/-- Copy assignment of placeholders is well-formed exactly when the
implementation says so ([func.bind.place]/2), and never throws when
well-formed. -/
theorem PlaceholderImpl.assign_nothrow (I : PlaceholderImpl) (_J : Nat) (src _dst : Nat) {e : Exn} :
    (I.copyAssignable = true ↔ (I.assign J src dst).isSome) ∧
      ∀ r ∈ I.assign J src dst, r ≠ .throws e := by
  simp [PlaceholderImpl.assign]

/-! ## Throwing and copy constructibility of `bind` results -/

/-- [func.bind.bind]/6: `bind` throws exactly when the initialization of one
of the state entities throws; nothing else can throw. -/
theorem bindFull_throws (S : Semantics) (E : BindEval S) (P : ProgramTraits) (cv : CV)
    (f : S.Val) (args : List S.Val) {e : Exn}
    (h : bindFull S E P cv f args = .throws e) : bindInit S f args = .throws e :=
  (Result.map_eq_throws_iff _ _ e).mp h

/-- [func.bind.bind]/7 (type level): the return type of `bind` meets the
\oldconcept{CopyConstructible} requirements when `FD` and every `TD_i` do. -/
def BindFullCopyConstructible (T : Traits) (FD : LType) (TDs : List LType) : Prop :=
  T.isCopyConstructible FD = true ∧ ∀ TD ∈ TDs, T.isCopyConstructible TD = true

/-- Copying each bound argument entity of a `bind` wrapper. -/
def copyBoundAll (S : Semantics) : List S.Val → Result (List S.Val)
  | [] => .ok []
  | td :: rest => (S.copy td).seq fun v => (copyBoundAll S rest).map (fun vs => v :: vs)

theorem copyBoundAll_throws (S : Semantics) : ∀ (l : List S.Val) {e : Exn},
    copyBoundAll S l = .throws e → ∃ td ∈ l, S.copy td = .throws e
  | [], _, h => by simp [copyBoundAll] at h
  | td :: rest, e, h => by
      rw [copyBoundAll] at h
      rcases Result.seq_throws h with h₁ | ⟨v, h₁, h₂⟩
      · exact ⟨td, List.mem_cons_self, h₁⟩
      · obtain ⟨td', hm, hr⟩ := copyBoundAll_throws S rest ((Result.map_eq_throws_iff _ _ e).mp h₂)
        exact ⟨td', List.mem_cons_of_mem _ hm, hr⟩

/-- [func.bind.bind]/7 (value level): copying the state entities of a `bind`
wrapper copies `fd` and each bound argument entity. -/
def copyState (S : Semantics) (g : BindState S) : Result (BindState S) :=
  (S.copy g.fd).seq fun fd => (copyBoundAll S g.bound).map (fun bound => ⟨fd, bound⟩)

/-- Copying the state throws exactly when copying `fd` or one of the bound
argument entities throws. -/
theorem copyState_throws (S : Semantics) (g : BindState S) {e : Exn}
    (h : copyState S g = .throws e) :
    S.copy g.fd = .throws e ∨ ∃ td ∈ g.bound, S.copy td = .throws e := by
  rw [copyState] at h
  rcases Result.seq_throws h with h₁ | ⟨fd, h₁, h₂⟩
  · exact Or.inl h₁
  · exact Or.inr (copyBoundAll_throws S g.bound ((Result.map_eq_throws_iff _ _ e).mp h₂))

/-- [func.bind.bind]/7: if `FD` and every `TD_i` are copy-constructible and
copying a value of a copy-constructible type never throws, then copying the
state of a `bind` wrapper never throws, so the wrapper is copy-constructible. -/
theorem copyState_nothrow (T : Traits) (S : Semantics) (g : BindState S)
    (hcopy : ∀ v : S.Val, T.isCopyConstructible (S.typeOf v) = true → ∀ e : Exn, S.copy v ≠ .throws e)
    (hc : BindFullCopyConstructible T (S.typeOf g.fd) (g.bound.map S.typeOf)) {e : Exn} :
    copyState S g ≠ .throws e := by
  intro h
  rcases copyState_throws S g h with h₁ | ⟨td, hm, h₁⟩
  · exact hcopy _ hc.1 e h₁
  · exact hcopy td (hc.2 _ (List.mem_map_of_mem hm)) e h₁

/-! ## [func.memfn] `mem_fn` -/

/-- `mem_fn(pm)` ([func.memfn]/1, /2): a simple call wrapper whose call
pattern is `INVOKE(pmd, call_args...)` for `pmd` a copy of `pm`. -/
def memFn (S : Semantics) (pm : S.Val) : CallWrapper S :=
  { call := S.invoke pm }

/-- The call of the `mem_fn` wrapper is the invocation of the copy of `pm`
([func.memfn]/2). -/
theorem memFn_call (S : Semantics) (pm : S.Val) (args : List S.Val) :
    (memFn S pm).call args = S.invoke pm args := rfl

/-- A `mem_fn` wrapper is a simple call wrapper ([func.def]/4): its copy and
move operations are `constexpr` and `noexcept`, i.e. copying the stored
`pmd` (a copy of `pm`) never throws. -/
def MemFnSimple (S : Semantics) (pm : S.Val) : Prop :=
  ∀ (e : Exn), S.copy pm ≠ .throws e

end CppStd.Utilities.Part07
