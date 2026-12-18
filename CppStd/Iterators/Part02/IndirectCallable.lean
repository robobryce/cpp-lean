import CppStd.Iterators.Part02.Concepts

/-!
# [indirectcallable]: indirect callables and projections
-/

namespace CppStd.Iterators.Part02

open CppStd

/-- [indirectcallable.general]/1: several algorithms in [algorithms] accept
callables that are invoked with the result of dereferencing an iterator. The
`indirectly-*` concepts below require the call to be well-formed; this
requirement is a `Requirement` on the program, violated by ill-formed programs. -/
def indirectCallableRequirement (L : Lang) (F : QualType) (args : List QualType) : CppStd.Requirement :=
  { holds := (L.invokeResult F args).isSome, onViolation := .illFormed }

/-- The oracle's `regular_invocable` is consistent with `invoke_result`. -/
def Lang.consistentInvocable (L : Lang) : Prop :=
  ∀ F args, L.regularInvocable F args = true → (L.invokeResult F args).isSome

/-- A predicate has a boolean-testable result. -/
theorem predicate_boolean_testable {L : Lang} {F : QualType} {args : List QualType}
    (h : L.predicate F args = true) : (L.invokeResult F args).isSome ∧
      ∀ r, L.invokeResult F args = some r → L.booleanTestable r = true := by
  unfold Lang.predicate at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, hr⟩ := h
  cases hr' : L.invokeResult F args with
  | none => rw [hr'] at hr; simp at hr
  | some r => rw [hr'] at hr; exact ⟨rfl, fun r' hr'' => by cases hr''; exact hr⟩

/-- `F&` as a type (the callables are invoked as lvalues). -/
def lrefOf (F : QualType) : QualType := lref F

/-- `iter_reference_t<I>`: the reference type of a readable iterator `I`. -/
def derefRef (L : Lang) (I : QualType) : QualType := (L.iterReferenceT I).getD I

/-! ## [indirectcallable.indirectinvocable]/1: `indirect-value-t` -/

/-- The exposition-only alias `indirect-value-t<T>`: `invoke_result_t<Proj&, indirect-value-t<I>>`
if `T` names `projected<I, Proj>`, and `iter_value_t<T>&` otherwise. The depth
parameter bounds the recursion through nested projections. -/
def indirectValueT : Nat → Lang → QualType → Option QualType
  | 0, _, _ => none
  | d + 1, L, T =>
    if L.isProjected T then
      L.invokeResult (lrefOf (L.projectedProjOf T)) [(indirectValueT d L (L.projectedIteratorOf T)).getD voidType]
    else (iterValueT L T).map lref

/-- For a type that is not a `projected` specialization the alias is `iter_value_t<T>&`. -/
theorem indirectValueT_plain {L : Lang} {I : QualType} (h : L.isProjected I = false) (d : Nat) :
    indirectValueT (d + 1) L I = (iterValueT L I).map lref := by
  unfold indirectValueT; rw [h]; rfl

/-- For `projected<I, Proj>` the alias is `invoke_result_t<Proj&, indirect-value-t<I>>`. -/
theorem indirectValueT_projected {L : Lang} {I Proj : QualType} (d : Nat)
    (h : L.isProjected (L.projected I Proj) = true) :
    indirectValueT (d + 2) L (L.projected I Proj) =
      L.invokeResult (lrefOf (L.projectedProjOf (L.projected I Proj)))
        [(indirectValueT (d + 1) L (L.projectedIteratorOf (L.projected I Proj))).getD voidType] := by
  rw [indirectValueT, h]
  simp

/-! ## [indirectcallable.indirectinvocable]/1: the concepts -/

/-- `indirectly_unary_invocable<F, I>`: `indirectly_readable<I>`, `copy_constructible<F>`,
`invocable<F&, indirect-value-t<I>>`, `invocable<F&, iter_reference_t<I>>` and
`common_reference_with` of the two result types. -/
def indirectlyUnaryInvocable (L : Lang) (F I : QualType) : Bool :=
  indirectlyReadable L I && L.copyConstructible F && L.invocable (lrefOf F) [(indirectValueT 1 L I).getD I] &&
    L.invocable (lrefOf F) [derefRef L I] &&
    L.commonReferenceWith ((L.invokeResult (lrefOf F) [(indirectValueT 1 L I).getD I]).getD voidType)
      ((L.invokeResult (lrefOf F) [derefRef L I]).getD voidType)

/-- `indirectly_binary_invocable<F, I1, I2>`. -/
def indirectlyBinaryInvocable (L : Lang) (F I1 I2 : QualType) : Bool :=
  indirectlyReadable L I1 && indirectlyReadable L I2 && L.copyConstructible F &&
    L.invocable (lrefOf F) [(indirectValueT 1 L I1).getD I1, (indirectValueT 1 L I2).getD I2] &&
    L.invocable (lrefOf F) [derefRef L I1, derefRef L I2] &&
    L.commonReferenceWith ((L.invokeResult (lrefOf F) [(indirectValueT 1 L I1).getD I1, (indirectValueT 1 L I2).getD I2]).getD voidType)
      ((L.invokeResult (lrefOf F) [derefRef L I1, derefRef L I2]).getD voidType)

/-- `indirectly_regular_unary_invocable<F, I>`: as `indirectly_unary_invocable` with
`regular_invocable` in place of `invocable`. -/
def indirectlyRegularUnaryInvocable (L : Lang) (F I : QualType) : Bool :=
  indirectlyReadable L I && L.copyConstructible F && L.regularInvocable (lrefOf F) [(indirectValueT 1 L I).getD I] &&
    L.regularInvocable (lrefOf F) [derefRef L I] &&
    L.commonReferenceWith ((L.invokeResult (lrefOf F) [(indirectValueT 1 L I).getD I]).getD voidType)
      ((L.invokeResult (lrefOf F) [derefRef L I]).getD voidType)

/-- `indirectly_regular_binary_invocable<F, I1, I2>`. -/
def indirectlyRegularBinaryInvocable (L : Lang) (F I1 I2 : QualType) : Bool :=
  indirectlyReadable L I1 && indirectlyReadable L I2 && L.copyConstructible F &&
    L.regularInvocable (lrefOf F) [(indirectValueT 1 L I1).getD I1, (indirectValueT 1 L I2).getD I2] &&
    L.regularInvocable (lrefOf F) [derefRef L I1, derefRef L I2] &&
    L.commonReferenceWith ((L.invokeResult (lrefOf F) [(indirectValueT 1 L I1).getD I1, (indirectValueT 1 L I2).getD I2]).getD voidType)
      ((L.invokeResult (lrefOf F) [derefRef L I1, derefRef L I2]).getD voidType)

/-- `indirect_unary_predicate<F, I>`: `indirectly_regular_unary_invocable<F, I>`,
`predicate<F&, indirect-value-t<I>>` and `predicate<F&, iter_reference_t<I>>`. -/
def indirectUnaryPredicate (L : Lang) (F I : QualType) : Bool :=
  indirectlyRegularUnaryInvocable L F I && L.predicate (lrefOf F) [(indirectValueT 1 L I).getD I] &&
    L.predicate (lrefOf F) [derefRef L I]

/-- `indirect_binary_predicate<F, I1, I2>`. -/
def indirectBinaryPredicate (L : Lang) (F I1 I2 : QualType) : Bool :=
  indirectlyRegularBinaryInvocable L F I1 I2 &&
    L.predicate (lrefOf F) [(indirectValueT 1 L I1).getD I1, (indirectValueT 1 L I2).getD I2] &&
    L.predicate (lrefOf F) [derefRef L I1, derefRef L I2]

/-- `indirect_equivalence_relation<F, I1, I2>`. -/
def indirectEquivalenceRelation (L : Lang) (F I1 I2 : QualType) : Bool :=
  indirectlyRegularBinaryInvocable L F I1 I2 &&
    L.equivalenceRelation (lrefOf F) ((indirectValueT 1 L I1).getD I1) ((indirectValueT 1 L I2).getD I2) &&
    L.equivalenceRelation (lrefOf F) (derefRef L I1) (derefRef L I2)

/-- `indirect_strict_weak_order<F, I1, I2>`. -/
def indirectStrictWeakOrder (L : Lang) (F I1 I2 : QualType) : Bool :=
  indirectlyRegularBinaryInvocable L F I1 I2 &&
    L.strictWeakOrder (lrefOf F) ((indirectValueT 1 L I1).getD I1) ((indirectValueT 1 L I2).getD I2) &&
    L.strictWeakOrder (lrefOf F) (derefRef L I1) (derefRef L I2)

/-- A unary predicate is in particular regular-invocable on `iter_reference_t<I>`. -/
theorem indirect_unary_predicate_regular {L : Lang} {F I : QualType} (h : indirectUnaryPredicate L F I = true) :
    L.regularInvocable (lrefOf F) [derefRef L I] = true := by
  simp only [indirectUnaryPredicate, Bool.and_eq_true] at h
  obtain ⟨hr, _⟩ := h
  simp only [indirectlyRegularUnaryInvocable, Bool.and_eq_true] at hr
  exact hr.1.1.2

/-- A binary strict weak order is in particular regular-invocable on both references. -/
theorem indirect_strict_weak_order_invocable {L : Lang} {F I1 I2 : QualType} (h : indirectStrictWeakOrder L F I1 I2 = true) :
    L.regularInvocable (lrefOf F) [derefRef L I1, derefRef L I2] = true := by
  simp only [indirectStrictWeakOrder, Bool.and_eq_true] at h
  obtain ⟨hr, _⟩ := h
  simp only [indirectlyRegularBinaryInvocable, Bool.and_eq_true] at hr
  exact hr.1.1.2

/-- A unary predicate's result on `iter_reference_t<I>` is boolean-testable. -/
theorem indirect_unary_predicate_testable {L : Lang} (hc : L.consistentInvocable) {F I : QualType}
    (h : indirectUnaryPredicate L F I = true) :
    L.booleanTestable ((L.invokeResult (lrefOf F) [derefRef L I]).getD voidType) = true := by
  have hp : L.predicate (lrefOf F) [derefRef L I] = true := by
    simp only [indirectUnaryPredicate, Bool.and_eq_true] at h
    exact h.2
  have hi := hc _ _ (indirect_unary_predicate_regular h)
  obtain ⟨_, hb⟩ := predicate_boolean_testable hp
  obtain ⟨r, hx⟩ := Option.isSome_iff_exists.mp hi
  rw [hx]
  exact hb r hx

/-! ## [indirectcallable.traits]/1: the alias templates -/

/-- [indirectcallable.traits]/1.1: `indirect_result_t<F, Is...>` is
`invoke_result_t<F&, iter_reference_t<Is>...>`. -/
def indirectResultT (L : Lang) (F : QualType) (Is : List QualType) : Option QualType :=
  L.invokeResult (lrefOf F) (Is.map (derefRef L))

theorem indirectResultT_single {L : Lang} {F I : QualType} :
    indirectResultT L F [I] = L.invokeResult (lrefOf F) [derefRef L I] := by
  unfold indirectResultT derefRef; simp

/-- [indirectcallable.traits]/1.2: `indirectly_unary_invocable` implies the call
`indirect_result_t<F, I>` is well-formed. -/
theorem indirectlyUnaryInvocable_result {L : Lang} {F I : QualType} (h : indirectlyUnaryInvocable L F I = true) :
    (indirectResultT L F [I]).isSome := by
  simp only [indirectlyUnaryInvocable, Bool.and_eq_true] at h
  exact h.1.2

/-! ## [projected]: the `ranges::projected` template -/

/-- [projected]/1: `ranges::projected<I, Proj>` is an exposition-only alias template
with nested `_Proj = remove_cvref_t<Proj>`, used by algorithms to apply `Proj`
to the result of dereferencing `I` before the callable is invoked. -/
def projectedProj (L : Lang) (I Proj : QualType) : QualType := removeCVRef Proj

/-- [projected]/1: `iter_reference_t<projected<I, Proj>>` is `remove_cvref_t<Proj>&`. -/
def projectedIterReferenceT (L : Lang) (I Proj : QualType) : Option QualType :=
  some (lref (removeCVRef Proj))

/-- `projected` is only valid when `Proj` is invocable on `iter_reference_t<I>`. -/
def projectedValid (L : Lang) (I Proj : QualType) : Bool :=
  (L.invokeResult (lrefOf Proj) [derefRef L I]).isSome

/-- [projected]/1: `indirect_result_t<F, projected<I, Proj>>` is the invocation of `F`
on the reference type of the projected iterator, `remove_cvref_t<Proj>&`. -/
theorem indirectResultT_projected_ref {L : Lang} {F I Proj : QualType} :
    L.invokeResult F [(projectedIterReferenceT L I Proj).getD I] =
      L.invokeResult F [lref (removeCVRef Proj)] := rfl

/-- [projected]/2 (example): `indirect_binary_predicate<R, projected<I1, P1>, projected<I2, P2>>`
is a predicate on the two projected reference types. -/
def indirectBinaryPredicateProjected (L : Lang) (R I1 I2 P1 P2 : QualType) : Bool :=
  L.predicate (lrefOf R) [lref (removeCVRef P1), lref (removeCVRef P2)]

/-- [projected]/1: `projected` is itself `indirectly_readable`: it has a value type
`remove_cvref_t<Proj>` and the reference type above. -/
theorem projected_readable_reference (L : Lang) (I Proj : QualType) :
    (projectedIterReferenceT L I Proj).isSome := rfl

end CppStd.Iterators.Part02
