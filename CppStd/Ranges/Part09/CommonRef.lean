import CppStd.Ranges.Part09.Types
import CppStd.Ranges.Part09.TypeEq

/-!
# [coro.generator.class] `common_reference_with` for the generator's reference types

The *Mandates* of [coro.generator.class]/1 end with three
`common_reference_with` conditions, and the accompanying note says that they
ensure the *iterator* can model `indirectly_readable`
([iterator.concept.readable]). This file computes `common_reference_t`
([meta.trans.other]) and `convertible_to` ([concept.convertible]) for the
case that decides these conditions: operands that are references to one
unqualified type, so that no class-type conversion ([expr.cond], [conv],
[class.conv]) is involved. Pairs of unrelated types remain parameters of the
implementation (`TypeEnv`).
-/

namespace CppStd.Ranges.Part09

/-! ## The type-level machinery of [meta.trans.other], restricted -/

/-- [meta.trans.other]/3: `COPYCV(FROM, TO)` is `TO` with the top-level
cv-qualifiers of `FROM`. -/
def copyCV (src dst : QualType) : QualType := .mk src.cv dst.ty

/-- Whether every cv-qualifier of `a` is also in `b`. -/
def cvLeq (a b : CV) : Bool := (!a.const || b.const) && (!a.volatile || b.volatile)

/-- Two types are the same type ignoring cv-qualification ([basic.type.qualifier],
[concept.same]). -/
def sameIgnoringCV (x y : QualType) : Bool := beqQualType x.removeCV y.removeCV

theorem sameIgnoringCV_rfl (x : QualType) : sameIgnoringCV x x = true := by
  simp [sameIgnoringCV, QualType.removeCV, beqQualType_refl]

theorem sameIgnoringCV_eq {x y : QualType} (h : x.removeCV = y.removeCV) :
    sameIgnoringCV x y = true := by simp [sameIgnoringCV, h, beqQualType_refl]

theorem removeCV_eq_of_sameIgnoringCV {x y : QualType} (h : sameIgnoringCV x y = true) :
    x.removeCV = y.removeCV := beqQualType_eq x.removeCV y.removeCV h

/-- [expr.cond]/4: the conditional operator with two lvalue operands of the
same type ignoring cv-qualification has type "that type" with the
cv-qualifiers combined, and is an lvalue. This is `COND-RES(X, Y)` of
[meta.trans.other]/3 for operands of the same unqualified type. For operands
of different types the result depends on class-type conversions
([expr.cond]/5–9) and is not computed here (`none`). -/
def condResLvalues (x y : QualType) : Option QualType :=
  if sameIgnoringCV x y && x.ty.isObjectType then
    some (addLvalueRef (.mk (x.cv.union y.cv) x.ty))
  else none

/-- [concept.convertible]: `convertible_to<From, To>` is `is_convertible_v`.
The cases computed are reference bindings and copies between types with one
unqualified type ([dcl.init.ref], [dcl.init.general]): a reference binds to
an expression of the same type ignoring cv-qualification whose cv-qualifiers
it includes (an rvalue only to a reference with `const`), and a by-value
copy ignores cv-qualification. Other pairs are not convertible in this
model, and are not relied upon. -/
def converts (src to : QualType) : Bool :=
  match to.ty with
  | .reference .lvalue r =>
      match src.ty with
      | .reference .lvalue f => sameIgnoringCV f r && cvLeq f.cv r.cv
      | .reference .rvalue f => r.cv.const && sameIgnoringCV f r && cvLeq f.cv r.cv
      | _ => r.cv.const && sameIgnoringCV src r && cvLeq src.cv r.cv
  | .reference .rvalue r =>
      match src.ty with
      | .reference .rvalue f => sameIgnoringCV f r && cvLeq f.cv r.cv
      | .reference .lvalue _ => false
      | _ => sameIgnoringCV src r && cvLeq src.cv r.cv
  | _ =>
      match src.ty with
      | .reference _ f => sameIgnoringCV f to
      | _ => sameIgnoringCV src to

/-- [meta.trans.other] `COMMON-REF(A, B)` in the case that `A` and `B` are
both lvalue reference types: `COND-RES(COPYCV(X, Y)&, COPYCV(Y, X)&)`, where
`X` is `remove_reference_t<A>` and `Y` is `remove_reference_t<B>`; the
operands of the conditional operator are lvalues of the types
`COPYCV(X, Y)` and `COPYCV(Y, X)`. -/
def commonRefLvalueLvalue (a b : QualType) : Option QualType :=
  let x := removeReference a
  let y := removeReference b
  condResLvalues (copyCV x y) (copyCV y x)

/-- [meta.trans.other] `COMMON-REF(A, B)` for `A` and `B` that are not both
lvalue reference types. `C` is `remove_reference_t<COMMON-REF(X&, Y&)>&&` and
`D` is `COMMON-REF(const X&, Y&)`, with `X = remove_reference_t<A>` and
`Y = remove_reference_t<B>`. -/
def commonRefCore (a b : QualType) : Option QualType :=
  if isLvalueReference a && isLvalueReference b then commonRefLvalueLvalue a b else
  let x := removeReference a
  let y := removeReference b
  if isRvalueReference a && isRvalueReference b then
    match commonRefLvalueLvalue (addLvalueRef x) (addLvalueRef y) with
    | some cr =>
      let c := addRvalueRef (removeReference cr)
      if converts a c && converts b c then some c else none
    | none => none
  else if isRvalueReference a && isLvalueReference b then
    match commonRefLvalueLvalue (addLvalueRef (addConst x)) (addLvalueRef y) with
    | some d => if converts a d then some d else none
    | none => none
  else none

/-- [meta.trans.other]: `common_reference_t<A, B>` for two types, in the case
decided by `commonRefCore`: `COMMON-REF(A, B)` when both are reference
types and the result is well-formed, and otherwise (the fourth bullet) by
symmetry when `A` is an lvalue reference and `B` an rvalue reference. When no
computed rule applies (unrelated types, whose common reference would come
from class conversions or `basic_common_reference` specializations), the
result is `none` and the question stays a parameter. -/
def commonRef (a b : QualType) : Option QualType :=
  if isLvalueReference a && isRvalueReference b then commonRefCore b a else commonRefCore a b

/-- [concept.commonref]/1: `common_reference_with<T, U>` for a pair whose
common reference the rules above decide: `common_reference_t<T, U>` and
`common_reference_t<U, T>` are the same type `C`, and `T` and `U` are both
convertible to `C`. -/
def commonReferenceWithComputed (a b : QualType) : Prop :=
  match commonRef a b, commonRef b a with
  | some c, some c' => c = c' ∧ converts a c = true ∧ converts b c = true
  | _, _ => False

/-- [coro.generator.class]/1, fourth bullet, and [iterator.concept.readable]:
`common_reference_with<T, U>` as used by this subclause: computed from the
rules of [meta.trans.other] when they settle the pair; otherwise the
implementation's judgment, a parameter naming the owning subclause. -/
def commonReferenceWith (env : TypeEnv) (a b : QualType) : Prop :=
  match commonRef a b, commonRef b a with
  | some c, some c' => c = c' ∧ converts a c = true ∧ converts b c = true
  | _, _ => env.commonReferenceWith a b

/-- When no computed rule applies, `commonReferenceWith` is the parameter. -/
theorem commonReferenceWith_param (env : TypeEnv) (a b : QualType)
    (h : commonRef a b = none) : commonReferenceWith env a b = env.commonReferenceWith a b := by
  simp only [commonReferenceWith, h]

/-- When a computed rule applies, `commonReferenceWith` does not depend on the
implementation's judgment. -/
theorem commonReferenceWith_computed (env : TypeEnv) (a b : QualType)
    (h : commonRef a b ≠ none) (h' : commonRef b a ≠ none) :
    commonReferenceWith env a b = commonReferenceWithComputed a b := by
  simp only [commonReferenceWith, commonReferenceWithComputed]
  cases ha : commonRef a b with
  | none => exact absurd ha h
  | some c =>
    cases hb : commonRef b a with
    | none => exact absurd hb h'
    | some c' => rfl

/-! ## The three common references of the iterator -/

/-- The associated types of an iterator that [iterator.concept.readable]
(`indirectly-readable-impl`) speaks about: `iter_value_t`, `iter_reference_t`
and `iter_rvalue_reference_t`. -/
structure IterTypes where
  /-- `iter_value_t<I>` -/
  value : QualType
  /-- `iter_reference_t<I>` -/
  reference : QualType
  /-- `iter_rvalue_reference_t<I>` -/
  rref : QualType

/-- [iterator.concept.readable]/1 (`indirectly-readable-impl`), the three
`common_reference_with` conditions of an iterator with the associated types
`I`: `common_reference_with<iter_reference_t<I>&&, iter_value_t<I>&>`,
`common_reference_with<iter_reference_t<I>&&, iter_rvalue_reference_t<I>&&>`
and `common_reference_with<iter_rvalue_reference_t<I>&&, const iter_value_t<I>&>`.
The implementation's judgment of `common_reference_with` is the parameter. -/
def indirectlyReadableCommonRefs (env : TypeEnv) (I : IterTypes) : Prop :=
  env.commonReferenceWith (addRvalueRef I.reference) (addLvalueRef I.value) ∧
  env.commonReferenceWith (addRvalueRef I.reference) (addRvalueRef I.rref) ∧
  env.commonReferenceWith (addRvalueRef I.rref) (addLvalueRef (addConst I.value))

/-- [coro.generator.iterator] synopsis and [iterator.cust.move]/1: the
associated types of `generator<Ref, Val, Allocator>::iterator` are *value*
(`using value_type = value`), *reference* (`decltype(*i)`, the return type of
`operator*`) and *RRef* of [coro.generator.class]/1: `ranges::iter_move(i)`
is `iter_move(i)` only if found by ADL, which it is not (the synopsis declares
no such friend); otherwise `*i` is a prvalue of type *reference* when
*reference* is an object type, and `std::move(*i)`, of type
`remove_reference_t<reference>&&`, when *reference* is a reference type. -/
def generatorIterTypes (a : GeneratorArgs) : IterTypes := ⟨a.value, a.reference, a.rref⟩

/-- [coro.generator.class]/1 (note) "These requirements ensure the
exposition-only iterator type can model `indirectly_readable`": the fourth
bullet of the *Mandates* is, term for term, the `common_reference_with` part
of `indirectly-readable-impl` for the iterator of the specialization. -/
theorem mandatesCommonReference_iff (env : TypeEnv) (a : GeneratorArgs) :
    mandatesCommonReference env a ↔ indirectlyReadableCommonRefs env (generatorIterTypes a) :=
  Iff.rfl

/-! ### Facts about the type transformations -/

private def lref (q : QualType) : QualType := addLvalueRef q
private def rref (q : QualType) : QualType := addRvalueRef q

/-- An object type is referenceable ([defns.referenceable]). -/
theorem isReferenceable_object (x : QualType) (hx : x.ty.isObjectType = true) :
    isReferenceable x = true := by
  cases x with
  | mk cv t =>
    cases t with
    | fundamental f =>
      cases f with
      | void => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty]
      | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty, isReferenceable] <;> rfl
    | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty, isReferenceable] <;> try rfl


theorem addLvalueRef_eq_object (x : QualType) (hx : x.ty.isObjectType = true) :
    addLvalueRef x = .mk {} (.reference .lvalue x) := by
  cases x with
  | mk cv t =>
    cases t with
    | fundamental f =>
      cases f with
      | void => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty]
      | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty, addLvalueRef, isReferenceable] <;> rfl
    | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty, addLvalueRef, isReferenceable] <;> try rfl


theorem addRvalueRef_eq_object (x : QualType) (hx : x.ty.isObjectType = true) :
    addRvalueRef x = .mk {} (.reference .rvalue x) := by
  cases x with
  | mk cv t =>
    cases t with
    | fundamental f =>
      cases f with
      | void => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty]
      | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty, addRvalueRef] <;> rfl
    | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty, addRvalueRef] <;> try rfl


private theorem addConst_object (x : QualType) (hx : x.ty.isObjectType = true) :
    addConst x = .mk (x.cv.union CV.c) x.ty := by
  cases x with
  | mk cv t =>
    cases t with
    | fundamental f =>
      cases f with
      | void => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty]
      | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty, addConst, QualType.addCV] <;> try rfl
    | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty, addConst, QualType.addCV] <;> try rfl

private theorem addConst_object_cv (x : QualType) (hx : x.ty.isObjectType = true) :
    (addConst x).cv = x.cv.union CV.c := by rw [addConst_object x hx]; rfl

private theorem addConst_object_ty (x : QualType) : (addConst x).ty = x.ty := by
  simp [addConst, QualType.addCV] <;> split <;> rfl

private theorem addConst_object_cv' (x : QualType) (hx : x.ty.isObjectType = true) :
    (addConst x).cv.const = true := by rw [addConst_object_cv x hx]; simp [CV.union, CV.c]

theorem removeReference_object (x : QualType) (hx : x.ty.isObjectType = true) :
    removeReference x = x := by
  cases x with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> simp_all [removeReference, CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty]
    | _ => simp_all [removeReference, CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty]

private theorem isReference_addRvalueRef (x : QualType) (hx : x.ty.isObjectType = true) :
    isReference (addRvalueRef x) = true := by rw [addRvalueRef_eq_object x hx]; rfl

private theorem removeReference_addRvalueRef (x : QualType) (hx : x.ty.isObjectType = true) :
    removeReference (addRvalueRef x) = x := by rw [addRvalueRef_eq_object x hx]; rfl

private theorem isLvalueReference_addLvalueRef (x : QualType) (hx : x.ty.isObjectType = true) :
    isLvalueReference (addLvalueRef x) = true := by rw [addLvalueRef_eq_object x hx]; rfl

private theorem removeCV_ty (x : QualType) : x.removeCV.ty = x.ty := rfl

private theorem isLvalueReference_removeCV (x : QualType) (hx : x.ty.isObjectType = true) :
    isLvalueReference x.removeCV = false := by
  simp [isLvalueReference, QualType.removeCV]
  cases x with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty]
    | _ => simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty]

/-- Facts about the *Mandates*' types when `Ref` is an object type `x` and
`Val` is `void`: *reference* is `x&&`, *value* is `remove_cvref_t<x>` and
*RRef* is `x&&`. -/
theorem value_reference_rref_of_object (x : QualType) (hx : x.ty.isObjectType = true) :
    (GeneratorArgs.mk x voidT voidT).value = x.removeCV ∧
    (GeneratorArgs.mk x voidT voidT).reference = rref x ∧
    (GeneratorArgs.mk x voidT voidT).rref = rref x := by
  have h1 := removeReference_object x hx
  have h2 := isReference_addRvalueRef x hx
  have h3 := removeReference_addRvalueRef x hx
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [rref, GeneratorArgs.value, GeneratorArgs.reference, GeneratorArgs.rref, conditional,
      isVoid, voidT, removeCVRef, QualType.ty, CppType.isVoid, ite_true, h1, h2, h3]

/-- Facts about the *Mandates*' types when `Ref` is an lvalue reference to an
object type `x` and `Val` is `void`: *reference* is `Ref` (reference
collapsing in `Ref&&`), *value* is `remove_cvref_t<x>` and *RRef* is `x&&`. -/
theorem value_reference_rref_of_lref (x : QualType) (hx : x.ty.isObjectType = true) :
    (GeneratorArgs.mk (lref x) voidT voidT).value = x.removeCV ∧
    (GeneratorArgs.mk (lref x) voidT voidT).reference = lref x ∧
    (GeneratorArgs.mk (lref x) voidT voidT).rref = rref x := by
  have hl := addLvalueRef_eq_object x hx
  have hcv : removeReference (addLvalueRef x) = x := by rw [hl]; rfl
  have hr : addRvalueRef (addLvalueRef x) = addLvalueRef x := by rw [hl]; rfl
  have h2 : isLvalueReference (addRvalueRef (addLvalueRef x)) = true := by
    rw [hr]; exact isLvalueReference_addLvalueRef x hx
  have h3 : addRvalueRef (removeReference (addRvalueRef (addLvalueRef x))) = addRvalueRef x := by
    rw [hr, hcv]
  have h4 : isReference (addLvalueRef x) = true := by rw [hl]; rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [rref, lref, GeneratorArgs.value, GeneratorArgs.reference, GeneratorArgs.rref, conditional,
      isVoid, voidT, removeCVRef, QualType.ty, CppType.isVoid, ite_true, hcv, hr, h4]

/-! ### `converts` on the types involved -/

private theorem cvLeq_add (a b : CV) : cvLeq a (a.union b) = true := by
  cases a with
  | mk c v =>
    cases b with
    | mk c' v' => cases c <;> cases v <;> cases c' <;> cases v' <;> simp [cvLeq, CV.union]

private theorem sameIgnoringCV_addConst (x : QualType) : sameIgnoringCV x (addConst x) = true := by
  simp [sameIgnoringCV, QualType.removeCV, addConst_object_ty, beqQualType_refl]

private theorem converts_rref_lref_addConst (x : QualType) (hx : x.ty.isObjectType = true) :
    converts (rref x) (lref (addConst x)) = true := by
  cases x with
  | mk cv t =>
    have hc : addLvalueRef (.mk (cv.union CV.c) t) = .mk {} (.reference .lvalue (.mk (cv.union CV.c) t)) := by
      rw [show .mk (cv.union CV.c) t = addConst (.mk cv t) from (addConst_object (.mk cv t) hx).symm]
      exact addLvalueRef_eq_object (addConst (.mk cv t)) (by rw [addConst_object_ty]; exact hx)
    simp only [rref, lref]
    rw [addConst_object (.mk cv t) hx]
    simp only [QualType.cv, QualType.ty]
    rw [hc, addRvalueRef_eq_object (.mk cv t) hx]
    simp only [converts, QualType.ty, QualType.cv]
    simp only [sameIgnoringCV, QualType.removeCV, QualType.ty, beqQualType_refl, CV.union, CV.c]
    simp [cvLeq]

private theorem converts_lref_lref (x y : QualType) (hx : x.ty.isObjectType = true)
    (hy : y.ty.isObjectType = true) (h : x.removeCV = y.removeCV) (hcv : cvLeq x.cv y.cv = true) :
    converts (lref x) (lref y) = true := by
  cases x with
  | mk cx tx =>
    cases y with
    | mk cy ty =>
      simp only [QualType.cv] at hcv ⊢
      simp only [converts, lref, addLvalueRef_eq_object (.mk cx tx) hx, addLvalueRef_eq_object (.mk cy ty) hy, QualType.ty, QualType.cv,
        sameIgnoringCV_eq h, hcv, Bool.true_and]

private theorem converts_rref_rref (x y : QualType) (hx : x.ty.isObjectType = true)
    (hy : y.ty.isObjectType = true) (h : x.removeCV = y.removeCV) (hcv : cvLeq x.cv y.cv = true) :
    converts (rref x) (rref y) = true := by
  cases x with
  | mk cx tx =>
    cases y with
    | mk cy ty =>
      simp only [QualType.cv] at hcv ⊢
      simp only [converts, rref, addRvalueRef_eq_object (.mk cx tx) hx, addRvalueRef_eq_object (.mk cy ty) hy, QualType.ty, QualType.cv,
        sameIgnoringCV_eq h, hcv, Bool.true_and]

/-! ### The common references of the three pairs -/

private theorem isLvalueReference_of_rvalue {a : QualType} (h : isRvalueReference a = true) :
    isLvalueReference a = false := by
  cases a with
  | mk cv t =>
    cases t with
    | reference k r => cases k <;> simp_all [isRvalueReference, isLvalueReference, QualType.ty]
    | _ => simp_all [isRvalueReference, QualType.ty]

private theorem isRvalueReference_of_lvalue {a : QualType} (h : isLvalueReference a = true) :
    isRvalueReference a = false := by
  cases a with
  | mk cv t =>
    cases t with
    | reference k r => cases k <;> simp_all [isRvalueReference, isLvalueReference, QualType.ty]
    | _ => simp_all [isLvalueReference, QualType.ty]

private theorem commonRef_rvalue_lvalue {a b : QualType} (ha : isRvalueReference a = true)
    (hb : isLvalueReference b = true) :
    commonRef a b = match commonRefLvalueLvalue (addLvalueRef (addConst (removeReference a)))
        (addLvalueRef (removeReference b)) with
      | some d => if converts a d then some d else none
      | none => none := by
  simp only [commonRef, commonRefCore]
  simp only [isLvalueReference_of_rvalue ha, isRvalueReference_of_lvalue hb, ha, hb,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]

private theorem commonRef_rvalue_rvalue {a b : QualType} (ha : isRvalueReference a = true)
    (hb : isRvalueReference b = true) :
    commonRef a b = match commonRefLvalueLvalue (addLvalueRef (removeReference a))
        (addLvalueRef (removeReference b)) with
      | some cr =>
        if converts a (addRvalueRef (removeReference cr)) && converts b (addRvalueRef (removeReference cr))
        then some (addRvalueRef (removeReference cr)) else none
      | none => none := by
  simp only [commonRef, commonRefCore]
  simp only [isLvalueReference_of_rvalue ha, isLvalueReference_of_rvalue hb, ha, hb,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]

private theorem commonRef_lvalue_lvalue {a b : QualType} (ha : isLvalueReference a = true)
    (hb : isLvalueReference b = true) : commonRef a b = commonRefLvalueLvalue a b := by
  simp only [commonRef, isRvalueReference_of_lvalue hb, Bool.false_eq_true, ite_false, commonRefCore,
    ha, hb, Bool.true_and, ite_true]

/-- [meta.trans.other] `COND-RES(COPYCV(X, Y)&, COPYCV(Y, X)&)` for two lvalue
references to cv-qualified versions of one unqualified type: the common
reference of two lvalue references. -/
private theorem commonRefLvalueLvalue_lref {p q : QualType} (hp : p.ty.isObjectType = true)
    (hq : q.ty.isObjectType = true) (h : p.removeCV = q.removeCV) :
    commonRefLvalueLvalue (lref p) (lref q) = some (lref (.mk (p.cv.union q.cv) p.ty)) := by
  cases p with
  | mk cp tp =>
    cases q with
    | mk cq tq =>
      have hp' : tp.isObjectType = true := hp
      have hq' : tq.isObjectType = true := hq
      rw [lref, lref, addLvalueRef_eq_object (.mk cp tp) hp, addLvalueRef_eq_object (.mk cq tq) hq]
      simp only [commonRefLvalueLvalue, removeReference, copyCV, QualType.ty, QualType.cv,
        QualType.removeCV, QualType.mk.injEq] at h ⊢
      simp only [condResLvalues, sameIgnoringCV, QualType.removeCV, QualType.ty, QualType.cv, h.2,
        beqQualType_refl, hq', Bool.true_and, ite_true]
      simp only [lref, addLvalueRef_eq_object (x := .mk (cp.union cq) tq) (by simp only [QualType.ty]; exact hq')]

private theorem commonRef_lvalue_rvalue {a b : QualType} (ha : isLvalueReference a = true)
    (hb : isRvalueReference b = true) : commonRef a b = commonRef b a := by
  simp only [commonRef, ha, hb, Bool.true_and, ite_true, isLvalueReference_of_rvalue hb,
    ite_false, Bool.false_and, Bool.false_eq_true, ite_false]

private theorem rref_rref (x : QualType) (hx : x.ty.isObjectType = true) : rref (rref x) = rref x := by
  simp only [rref]; rw [addRvalueRef_eq_object x hx]; rfl

private theorem isRvalueReference_rref (x : QualType) (hx : x.ty.isObjectType = true) :
    isRvalueReference (rref x) = true := by simp only [rref]; rw [addRvalueRef_eq_object x hx]; rfl

private theorem isLvalueReference_lref (x : QualType) (hx : x.ty.isObjectType = true) :
    isLvalueReference (lref x) = true := by simp only [lref]; rw [addLvalueRef_eq_object x hx]; rfl

private theorem removeReference_lref (x : QualType) (hx : x.ty.isObjectType = true) :
    removeReference (lref x) = x := by simp only [lref]; rw [addLvalueRef_eq_object x hx]; rfl

private theorem removeReference_rref (x : QualType) (hx : x.ty.isObjectType = true) :
    removeReference (rref x) = x := by simp only [rref]; exact removeReference_addRvalueRef x hx

private theorem cvLeq_refl (a : CV) : cvLeq a a = true := by cases a <;> simp [cvLeq]

/-- `remove_cvref_t<x>` has no cv-qualifiers. -/
private theorem removeCV_cv (x : QualType) : x.removeCV.cv = {} := rfl

/-- Case A (`Ref` is an object type `x`): the *Mandates*' three pairs have the
common references `add_const_t<x>&` (for `<reference&&, value&>` and
`<RRef&&, const value&>`) and `x&&` (for `<reference&&, RRef&&>`), in both
argument orders. -/
theorem commonRef_object (x : QualType) (hx : x.ty.isObjectType = true) :
    commonRef (addRvalueRef (GeneratorArgs.mk x voidT voidT).reference)
      (addLvalueRef (GeneratorArgs.mk x voidT voidT).value) = some (lref (addConst x)) ∧
    commonRef (addLvalueRef (GeneratorArgs.mk x voidT voidT).value)
      (addRvalueRef (GeneratorArgs.mk x voidT voidT).reference) = some (lref (addConst x)) ∧
    commonRef (addRvalueRef (GeneratorArgs.mk x voidT voidT).reference)
      (addRvalueRef (GeneratorArgs.mk x voidT voidT).rref) = some (rref x) ∧
    commonRef (addRvalueRef (GeneratorArgs.mk x voidT voidT).rref)
      (addLvalueRef (addConst (GeneratorArgs.mk x voidT voidT).value)) = some (lref (addConst x)) ∧
    commonRef (addLvalueRef (addConst (GeneratorArgs.mk x voidT voidT).value))
      (addRvalueRef (GeneratorArgs.mk x voidT voidT).rref) = some (lref (addConst x)) := by
  have h := value_reference_rref_of_object x hx
  have e1 : addRvalueRef (rref x) = rref x := by
    rw [show addRvalueRef (rref x) = rref (rref x) from rfl]; exact rref_rref x hx
  have e2 : addLvalueRef x.removeCV = lref x.removeCV := rfl
  have e3 : addLvalueRef (addConst x.removeCV) = lref (addConst x.removeCV) := rfl
  simp only [h.1, h.2.1, h.2.2, e1, e2, e3]
  have hxo : x.removeCV.ty.isObjectType = true := by rw [removeCV_ty]; exact hx
  have hco : (addConst x).ty.isObjectType = true := by rw [addConst_object_ty]; exact hx
  have hcc : (addConst x.removeCV).ty.isObjectType = true := by rw [addConst_object_ty, removeCV_ty]; exact hx
  have hcv : (addConst x).removeCV = x.removeCV := by rw [addConst_object x hx]; rfl
  have hcvc : (addConst x).removeCV = (addConst x.removeCV).removeCV := by
    rw [addConst_object x hx, addConst_object x.removeCV hxo]; rfl
  have hres : lref (QualType.mk ((addConst x).cv.union x.removeCV.cv) (addConst x).ty) = lref (addConst x) := by
    rw [addConst_object x hx]
    simp only [QualType.cv, QualType.ty, QualType.removeCV, CV.union, CV.c, Bool.or_false, Bool.or_true]
  have hresc : lref (QualType.mk ((addConst x).cv.union (addConst x.removeCV).cv) (addConst x).ty) =
      lref (addConst x) := by
    rw [addConst_object x hx, addConst_object x.removeCV hxo]
    simp only [QualType.cv, QualType.ty, QualType.removeCV, CV.union, CV.c, Bool.or_self,
      Bool.or_false, Bool.or_true]
  have hidem : lref (QualType.mk (x.cv.union x.cv) x.ty) = lref x := by
    cases x with
    | mk cv t => simp only [lref, QualType.cv, QualType.ty, CV.union, Bool.or_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref _ hxo),
      removeReference_rref x hx, removeReference_lref _ hxo]
    rw [show addLvalueRef (addConst x) = lref (addConst x) from rfl,
      show addLvalueRef x.removeCV = lref x.removeCV from rfl, commonRefLvalueLvalue_lref hco hxo hcv]
    rw [hres]
    simp only [converts_rref_lref_addConst x hx, ite_true]
  · rw [commonRef_lvalue_rvalue (isLvalueReference_lref _ hxo) (isRvalueReference_rref x hx),
      commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref _ hxo),
      removeReference_rref x hx, removeReference_lref _ hxo]
    rw [show addLvalueRef (addConst x) = lref (addConst x) from rfl,
      show addLvalueRef x.removeCV = lref x.removeCV from rfl, commonRefLvalueLvalue_lref hco hxo hcv]
    rw [hres]
    simp only [converts_rref_lref_addConst x hx, ite_true]
  · rw [commonRef_rvalue_rvalue (isRvalueReference_rref x hx) (isRvalueReference_rref x hx),
      removeReference_rref x hx]
    rw [show addLvalueRef x = lref x from rfl, commonRefLvalueLvalue_lref hx hx (by rfl)]
    have hc : converts (addRvalueRef x) (addRvalueRef x) = true :=
      converts_rref_rref x x hx hx (by rfl) (cvLeq_refl x.cv)
    simp only [hidem, removeReference_lref _ hx, rref, hc, Bool.true_and, ite_true]
  · rw [commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref _ hcc),
      removeReference_rref x hx, removeReference_lref _ hcc]
    rw [show addLvalueRef (addConst x) = lref (addConst x) from rfl, e3,
      commonRefLvalueLvalue_lref hco hcc hcvc]
    rw [hresc]
    simp only [converts_rref_lref_addConst x hx, ite_true]
  · rw [commonRef_lvalue_rvalue (isLvalueReference_lref _ hcc) (isRvalueReference_rref x hx),
      commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref _ hcc),
      removeReference_rref x hx, removeReference_lref _ hcc]
    rw [show addLvalueRef (addConst x) = lref (addConst x) from rfl, e3,
      commonRefLvalueLvalue_lref hco hcc hcvc]
    rw [hresc]
    simp only [converts_rref_lref_addConst x hx, ite_true]

private theorem lref_union_removeCV (x : QualType) :
    lref (QualType.mk (x.cv.union x.removeCV.cv) x.ty) = lref x := by
  cases x with
  | mk cv t => cases cv <;> simp [lref, CV.union, QualType.removeCV, QualType.cv, QualType.ty]

private theorem lref_union_addConst_self (x : QualType) (hx : x.ty.isObjectType = true) :
    lref (QualType.mk ((addConst x).cv.union x.cv) (addConst x).ty) = lref (addConst x) := by
  rw [addConst_object x hx]
  cases x with
  | mk cv t => cases cv <;> simp [lref, CV.union, CV.c, QualType.cv, QualType.ty]

private theorem lref_addConst_union_removeCV' (x : QualType) (hx : x.ty.isObjectType = true) :
    lref (QualType.mk ((addConst x).cv.union x.removeCV.cv) (addConst x).ty) = lref (addConst x) := by
  rw [addConst_object x hx]
  cases x with
  | mk cv t => cases cv <;> simp [lref, CV.union, CV.c, QualType.removeCV, QualType.cv, QualType.ty]

private theorem lref_union_addConst_removeCV (x : QualType) (hx : x.ty.isObjectType = true) :
    lref (QualType.mk (x.cv.union (addConst x.removeCV).cv) x.ty) = lref (addConst x) := by
  rw [addConst_object x hx, addConst_object x.removeCV (by rw [removeCV_ty]; exact hx)]
  cases x with
  | mk cv t => cases cv <;> simp [lref, CV.union, CV.c, QualType.removeCV, QualType.cv, QualType.ty]

private theorem lref_addConst_union_removeCV (x : QualType) (hx : x.ty.isObjectType = true) :
    lref (QualType.mk ((addConst x).cv.union (addConst x.removeCV).cv) (addConst x).ty) =
      lref (addConst x) := by
  rw [addConst_object x hx, addConst_object x.removeCV (by rw [removeCV_ty]; exact hx)]
  cases x with
  | mk cv t => cases cv <;> simp [lref, CV.union, CV.c, QualType.removeCV, QualType.cv, QualType.ty]

private theorem lref_removeCV_union (x : QualType) :
    lref (QualType.mk (x.removeCV.cv.union x.cv) x.removeCV.ty) = lref x := by
  cases x with
  | mk cv t => simp [lref, CV.union, QualType.removeCV, QualType.cv, QualType.ty]

/-- Case B, the three pairs of the *Mandates* in the swapped argument
order: `common_ref<value&, reference&&>` is `x&`,
`common_ref<RRef&&, reference&&>` and `common_ref<const value&, RRef&&>` are
`add_const_t<x>&`. -/
theorem commonRef_lref_sym (x : QualType) (hx : x.ty.isObjectType = true) :
    commonRef (addLvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value)
      (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).reference) = some (lref x) ∧
    commonRef (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref)
      (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).reference) = some (lref (addConst x)) ∧
    commonRef (addLvalueRef (addConst (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value))
      (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref) = some (lref (addConst x)) := by
  have h' := value_reference_rref_of_lref x hx
  have e0 : addRvalueRef (lref x) = lref x := by simp only [lref]; rw [addLvalueRef_eq_object x hx]; rfl
  have e1 : addRvalueRef (rref x) = rref x := by
    rw [show addRvalueRef (rref x) = rref (rref x) from rfl]; exact rref_rref x hx
  have e2 : addLvalueRef x.removeCV = lref x.removeCV := rfl
  have e3 : addLvalueRef (addConst x.removeCV) = lref (addConst x.removeCV) := rfl
  simp only [show addLvalueRef x = lref x from rfl, h'.1, h'.2.1, h'.2.2, e0, e1]
  have hxo : x.removeCV.ty.isObjectType = true := by rw [removeCV_ty]; exact hx
  have hco : (addConst x).ty.isObjectType = true := by rw [addConst_object_ty]; exact hx
  have hcc : (addConst x.removeCV).ty.isObjectType = true := by rw [addConst_object_ty, removeCV_ty]; exact hx
  have hcv : (addConst x).removeCV = x.removeCV := by rw [addConst_object x hx]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, commonRef_lvalue_lvalue (isLvalueReference_lref _ hxo) (isLvalueReference_lref x hx),
      commonRefLvalueLvalue_lref hxo hx (by rfl), lref_removeCV_union]
  · rw [commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref x hx),
      removeReference_rref x hx, removeReference_lref x hx]
    rw [show addLvalueRef (addConst x) = lref (addConst x) from rfl, show addLvalueRef x = lref x from rfl,
      commonRefLvalueLvalue_lref hco hx hcv, lref_union_addConst_self x hx]
    simp only [converts_rref_lref_addConst x hx, ite_true]
  · rw [e3, commonRef_lvalue_rvalue (isLvalueReference_lref _ hcc) (isRvalueReference_rref x hx),
      commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref _ hcc),
      removeReference_rref x hx, removeReference_lref _ hcc]
    rw [e3, show addLvalueRef (addConst x) = lref (addConst x) from rfl, commonRefLvalueLvalue_lref hco hcc
      (by rw [addConst_object x hx, addConst_object x.removeCV hxo]; rfl), lref_addConst_union_removeCV x hx]
    simp only [converts_rref_lref_addConst x hx, ite_true]

/-- Case B (`Ref` is an lvalue reference `x&` to an object type `x`, `Val` is
`void`): *reference* is `x&`, so `reference&&` collapses to `x&`; the three
pairs of the *Mandates* have the common references `x&`
(`<reference&&, value&>`), `add_const_t<x>&` (`<reference&&, RRef&&>` and
`<RRef&&, const value&>`), in both argument orders. -/
theorem commonRef_lref (x : QualType) (hx : x.ty.isObjectType = true) :
    commonRef (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).reference)
      (addLvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value) = some (lref x) ∧
    commonRef (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).reference)
      (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref) = some (lref (addConst x)) ∧
    commonRef (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref)
      (addLvalueRef (addConst (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value)) =
        some (lref (addConst x)) ∧
    commonRef (addLvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value)
      (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref) = some (lref (addConst x)) :=
  by
  have h := value_reference_rref_of_lref x hx
  have e0 : addRvalueRef (lref x) = lref x := by simp only [lref]; rw [addLvalueRef_eq_object x hx]; rfl
  have e1 : addRvalueRef (rref x) = rref x := by
    rw [show addRvalueRef (rref x) = rref (rref x) from rfl]; exact rref_rref x hx
  have e2 : addLvalueRef x.removeCV = lref x.removeCV := rfl
  have e3 : addLvalueRef (addConst x.removeCV) = lref (addConst x.removeCV) := rfl
  simp only [show addLvalueRef x = lref x from rfl, h.1, h.2.1, h.2.2,
    e0, e1]
  have hxo : x.removeCV.ty.isObjectType = true := by rw [removeCV_ty]; exact hx
  have hco : (addConst x).ty.isObjectType = true := by rw [addConst_object_ty]; exact hx
  have hcc : (addConst x.removeCV).ty.isObjectType = true := by rw [addConst_object_ty, removeCV_ty]; exact hx
  have hcv : (addConst x).removeCV = x.removeCV := by rw [addConst_object x hx]; rfl
  have hcvc : (addConst x).removeCV = (addConst x.removeCV).removeCV := by
    rw [addConst_object x hx, addConst_object x.removeCV hxo]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2, commonRef_lvalue_lvalue (isLvalueReference_lref x hx) (isLvalueReference_lref _ hxo),
      commonRefLvalueLvalue_lref hx hxo (by rfl), lref_union_removeCV]
  · rw [commonRef_lvalue_rvalue (isLvalueReference_lref x hx) (isRvalueReference_rref x hx),
      commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref x hx),
      removeReference_rref x hx, removeReference_lref x hx]
    rw [show addLvalueRef (addConst x) = lref (addConst x) from rfl, show addLvalueRef x = lref x from rfl,
      commonRefLvalueLvalue_lref hco hx hcv, lref_union_addConst_self x hx]
    simp only [converts_rref_lref_addConst x hx, ite_true]
  · rw [e3, commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref _ hcc),
      removeReference_rref x hx, removeReference_lref _ hcc]
    rw [e3, show addLvalueRef (addConst x) = lref (addConst x) from rfl,
      commonRefLvalueLvalue_lref hco hcc hcvc, lref_addConst_union_removeCV x hx]
    simp only [converts_rref_lref_addConst x hx, ite_true]
  · rw [e2, commonRef_lvalue_rvalue (isLvalueReference_lref _ hxo) (isRvalueReference_rref x hx),
      commonRef_rvalue_lvalue (isRvalueReference_rref x hx) (isLvalueReference_lref _ hxo),
      removeReference_rref x hx, removeReference_lref _ hxo]
    rw [e2, show addLvalueRef (addConst x) = lref (addConst x) from rfl, commonRefLvalueLvalue_lref hco hxo hcv,
      lref_addConst_union_removeCV' x hx]
    simp only [converts_rref_lref_addConst x hx, ite_true]

/-! ### The *Mandates*' conditions for a concrete `Ref`, as `common_reference_with` -/

/-- `reference&&` for an rvalue reference *reference* is *reference*
(reference collapsing). -/
theorem addRvalueRef_rref_eq (x : QualType) (hx : x.ty.isObjectType = true) :
    addRvalueRef (addRvalueRef x) = addRvalueRef x := by
  rw [show addRvalueRef (addRvalueRef x) = rref (rref x) from rfl]; exact rref_rref x hx

/-- `RRef&&` for an lvalue reference *reference* is *reference* (reference
collapsing). -/
theorem addRvalueRef_lref_eq (x : QualType) (hx : x.ty.isObjectType = true) :
    addRvalueRef (addLvalueRef x) = addLvalueRef x := by
  rw [addLvalueRef_eq_object x hx]; rfl

/-- [meta.trans.other], case A (`Ref` is an object type `x`, `Val` is `void`):
the common references of the three pairs of the *Mandates* exist (the pairs
are not among those [meta.trans.other] leaves undecided). -/
theorem commonRef_object_ne_none (x : QualType) (hx : x.ty.isObjectType = true) :
    commonRef (addRvalueRef (GeneratorArgs.mk x voidT voidT).reference)
      (addLvalueRef (GeneratorArgs.mk x voidT voidT).value) ≠ none ∧
    commonRef (addRvalueRef (GeneratorArgs.mk x voidT voidT).reference)
      (addRvalueRef (GeneratorArgs.mk x voidT voidT).rref) ≠ none ∧
    commonRef (addRvalueRef (GeneratorArgs.mk x voidT voidT).rref)
      (addLvalueRef (addConst (GeneratorArgs.mk x voidT voidT).value)) ≠ none := by
  have h := commonRef_object x hx
  simp only [value_reference_rref_of_object x hx |>.2.1, value_reference_rref_of_object x hx |>.1,
    value_reference_rref_of_object x hx |>.2.2, rref, addRvalueRef_rref_eq x hx] at h ⊢
  simp only [h.1, h.2.2.1, h.2.2.2.1, Option.ne_none_iff_exists'] -- hmm
  exact ⟨by simp, by simp, by simp⟩

/-- [meta.trans.other], case B (`Ref` is an lvalue reference `x&` to an object
type `x`, `Val` is `void`): the common references of the three pairs of the
*Mandates* exist. -/
theorem commonRef_lref_ne_none (x : QualType) (hx : x.ty.isObjectType = true) :
    commonRef (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).reference)
      (addLvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value) ≠ none ∧
    commonRef (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).reference)
      (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref) ≠ none ∧
    commonRef (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref)
      (addLvalueRef (addConst (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value)) ≠ none := by
  have h := commonRef_lref x hx
  simp only [h.1, h.2.1, h.2.2.1]
  exact ⟨by simp, by simp, by simp⟩

/-- Case A (`Ref` is an object type `x`, `Val` is `void`): the three
`common_reference_with` conditions of [coro.generator.class]/1 are decided by
[meta.trans.other] and hold, with common references `add_const_t<x>&`,
`x&&` and `add_const_t<x>&`. -/
theorem commonReferenceWith_object (env : TypeEnv) (x : QualType) (hx : x.ty.isObjectType = true) :
    commonReferenceWith env (addRvalueRef (GeneratorArgs.mk x voidT voidT).reference)
      (addLvalueRef (GeneratorArgs.mk x voidT voidT).value) ∧
    commonReferenceWith env (addRvalueRef (GeneratorArgs.mk x voidT voidT).reference)
      (addRvalueRef (GeneratorArgs.mk x voidT voidT).rref) ∧
    commonReferenceWith env (addRvalueRef (GeneratorArgs.mk x voidT voidT).rref)
      (addLvalueRef (addConst (GeneratorArgs.mk x voidT voidT).value)) := by
  have h := commonRef_object x hx
  have h' := value_reference_rref_of_object x hx
  have e1 : addRvalueRef (rref x) = rref x := by
    rw [show addRvalueRef (rref x) = rref (rref x) from rfl]; exact rref_rref x hx
  have e2 : addLvalueRef x.removeCV = lref x.removeCV := rfl
  have e3 : addLvalueRef (addConst x.removeCV) = lref (addConst x.removeCV) := rfl
  simp only [h'.1, h'.2.1, h'.2.2, e1, e2, e3] at h ⊢
  have hxo : x.removeCV.ty.isObjectType = true := by rw [removeCV_ty]; exact hx
  have hco : (addConst x).ty.isObjectType = true := by rw [addConst_object_ty]; exact hx
  have hcc : (addConst x.removeCV).ty.isObjectType = true := by rw [addConst_object_ty, removeCV_ty]; exact hx
  have hcvc : (addConst x.removeCV).removeCV = (addConst x).removeCV := by
    rw [addConst_object x hx, addConst_object x.removeCV hxo]; rfl
  have hcvcv : cvLeq (addConst x.removeCV).cv (addConst x).cv = true := by
    rw [addConst_object x.removeCV hxo, addConst_object x hx]
    cases x with
    | mk cv t => simp [cvLeq, QualType.cv, QualType.ty, QualType.removeCV, CV.union, CV.c]
  have hcl' : converts (lref (addConst x.removeCV)) (lref (addConst x)) = true :=
    converts_lref_lref (addConst x.removeCV) (addConst x) hcc hco hcvc hcvcv
  have hcl2 : converts (lref x.removeCV) (lref (addConst x)) = true :=
    converts_lref_lref x.removeCV (addConst x) hxo hco (by rw [addConst_object x hx]; rfl) (by
      cases x with
      | mk cv t => simp [cvLeq, QualType.cv, QualType.ty, QualType.removeCV])
  simp only [commonReferenceWith, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    converts_rref_lref_addConst x hx, converts_rref_rref x x hx hx (by rfl) (cvLeq_refl x.cv), hcl', hcl2]
  exact ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩

/-- Case B (`Ref` is an lvalue reference `x&` to an object type `x`, `Val` is
`void`): the three `common_reference_with` conditions of [coro.generator.class]/1
are decided by [meta.trans.other] and hold, with common references `x&`,
`add_const_t<x>&` and `add_const_t<x>&`. -/
theorem commonReferenceWith_lref (env : TypeEnv) (x : QualType) (hx : x.ty.isObjectType = true) :
    commonReferenceWith env (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).reference)
      (addLvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value) ∧
    commonReferenceWith env (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).reference)
      (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref) ∧
    commonReferenceWith env (addRvalueRef (GeneratorArgs.mk (addLvalueRef x) voidT voidT).rref)
      (addLvalueRef (addConst (GeneratorArgs.mk (addLvalueRef x) voidT voidT).value)) := by
  have h := commonRef_lref x hx
  have h2 := commonRef_lref_sym x hx
  have h' := value_reference_rref_of_lref x hx
  have e0 : addRvalueRef (lref x) = lref x := by simp only [lref]; rw [addLvalueRef_eq_object x hx]; rfl
  have e1 : addRvalueRef (rref x) = rref x := by
    rw [show addRvalueRef (rref x) = rref (rref x) from rfl]; exact rref_rref x hx
  have e2 : addLvalueRef x.removeCV = lref x.removeCV := rfl
  have e3 : addLvalueRef (addConst x.removeCV) = lref (addConst x.removeCV) := rfl
  simp only [show addLvalueRef x = lref x from rfl, h'.1, h'.2.1, h'.2.2, e0, e1, e2, e3] at h h2 ⊢
  have hxo : x.removeCV.ty.isObjectType = true := by rw [removeCV_ty]; exact hx
  have hco : (addConst x).ty.isObjectType = true := by rw [addConst_object_ty]; exact hx
  have hcc : (addConst x.removeCV).ty.isObjectType = true := by rw [addConst_object_ty, removeCV_ty]; exact hx
  have hcvc : (addConst x.removeCV).removeCV = (addConst x).removeCV := by
    rw [addConst_object x hx, addConst_object x.removeCV hxo]; rfl
  have hcvcv : cvLeq (addConst x.removeCV).cv (addConst x).cv = true := by
    rw [addConst_object x.removeCV hxo, addConst_object x hx]
    cases x with
    | mk cv t => simp [cvLeq, QualType.cv, QualType.ty, QualType.removeCV, CV.union, CV.c]
  have hcl : converts (lref x) (lref (addConst x)) = true :=
    converts_lref_lref x (addConst x) hx hco (by rw [addConst_object x hx]; rfl)
      (by rw [addConst_object x hx]; exact cvLeq_add x.cv CV.c)
  have hcl' : converts (lref (addConst x.removeCV)) (lref (addConst x)) = true :=
    converts_lref_lref (addConst x.removeCV) (addConst x) hcc hco hcvc hcvcv
  have hcl2 : converts (lref x.removeCV) (lref x) = true :=
    converts_lref_lref x.removeCV x hxo hx (by rfl) (by
      cases x with
      | mk cv t => simp [cvLeq, QualType.cv, QualType.ty, QualType.removeCV])
  have hcl3 : converts (lref x) (lref x) = true := converts_lref_lref x x hx hx (by rfl) (cvLeq_refl x.cv)
  have hc1 : converts (rref x) (lref (addConst x)) = true := converts_rref_lref_addConst x hx
  simp only [commonReferenceWith, h.1, h.2.1, h.2.2.1, h2.1, h2.2.1, h2.2.2, hc1, hcl, hcl', hcl2, hcl3]
  exact ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩

end CppStd.Ranges.Part09
