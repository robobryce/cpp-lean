import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.TraitCategories

/-!
# [meta.reflection.traits] Type transformations ([meta.trans])

The `consteval info` functions `remove_const` … `unwrap_ref_decay` return a
reflection of `std::X<T>::type` ([meta.reflection.traits]/4, Table). This file
derives those types from `CppType`: cv-modifications ([meta.trans.cv]),
reference modifications ([meta.trans.ref]), sign modifications
([meta.trans.sign]), array and pointer modifications ([meta.trans.arr],
[meta.trans.ptr]) and the structural part of the other transformations
([meta.trans.other]).
-/

namespace CppStd.Meta.Part04

open Info

/-! ## cv-qualification of arrays ([basic.type.qualifier]) -/

/-- [basic.type.qualifier]/3: an array type whose elements are cv-qualified is
considered cv-qualified. `is_const_type(^^T)` ([meta.unary.prop] `is_const`). -/
def isConstType : QualType → Bool
  | .mk cv (.array e _) => cv.const || isConstType e
  | .mk cv _ => cv.const

/-- `is_volatile_type(^^T)`. -/
def isVolatileType : QualType → Bool
  | .mk cv (.array e _) => cv.volatile || isVolatileType e
  | .mk cv _ => cv.volatile

/-- `T` is cv-qualified ([basic.type.qualifier]). -/
def isConstVolatileType (T : QualType) : Bool := isConstType T || isVolatileType T

/-! ## Const-volatile modifications ([meta.trans.cv]) -/

/-- `remove_const_t<T>`: the type formed by removing any top-level
const-qualifier; for an array the qualifier is that of its elements
([basic.type.qualifier]/3), so the element type is stripped recursively. -/
def removeConst : QualType → QualType
  | .mk cv (.array e n) => .mk { cv with const := false } (.array (removeConst e) n)
  | .mk cv t => .mk { cv with const := false } t

/-- `remove_volatile_t<T>`. -/
def removeVolatile : QualType → QualType
  | .mk cv (.array e n) => .mk { cv with volatile := false } (.array (removeVolatile e) n)
  | .mk cv t => .mk { cv with volatile := false } t

/-- `remove_cv_t<T>`: the type formed by removing any top-level
cv-qualifiers. -/
def removeCv : QualType → QualType
  | .mk _ (.array e n) => .mk {} (.array (removeCv e) n)
  | .mk _ t => .mk {} t

/-- `add_const_t<T>` denotes `const T`; `const` has no effect when `T` is a
reference, a function, or a top-level const-qualified type. -/
def addConst : QualType → QualType
  | .mk cv (.reference k u) => .mk cv (.reference k u)
  | .mk cv (.function r ps v cv' rq n) => .mk cv (.function r ps v cv' rq n)
  | .mk cv t => .mk { cv with const := true } t

/-- `add_volatile_t<T>` denotes `volatile T`; `volatile` has no effect when
`T` is a reference, a function, or a top-level volatile-qualified type. -/
def addVolatile : QualType → QualType
  | .mk cv (.reference k u) => .mk cv (.reference k u)
  | .mk cv (.function r ps v cv' rq n) => .mk cv (.function r ps v cv' rq n)
  | .mk cv t => .mk { cv with volatile := true } t

/-- `add_cv_t<T>` denotes `add_const_t<add_volatile_t<T>>`. -/
def addCv (T : QualType) : QualType := addConst (addVolatile T)

/-- `add_cv_t<T>` denotes `const volatile T` unless `T` is a reference or a
function type. -/
theorem addCv_eq (T : QualType) (h : ¬ T.ty.isReference ∧ ¬ T.ty.isFunction) :
    addCv T = .mk { T.cv with const := true, volatile := true } T.ty := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => exact absurd rfl h.1
    | function r ps v cv' rq n => exact absurd rfl h.2
    | _ => cases cv with
      | mk c v => cases c <;> cases v <;> rfl

/-- `remove_const_t<T>` is not const-qualified (by induction on a fuel
bounding the rank of `T`). -/
theorem removeConst_not_const_fuel : ∀ (fuel : Nat) (T : QualType), rankQual T ≤ fuel →
    isConstType (removeConst T) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro T h
    cases T with
    | mk cv t =>
      cases t with
      | array e n =>
        have : rankQual (QualType.mk cv (CppType.array e n)) = rankQual e + 1 := by simp only [rankQual]
        omega
      | _ =>
        cases cv with
        | mk c v => cases c <;> simp [removeConst, isConstType]
  | succ fuel ih =>
    intro T h
    cases T with
    | mk cv t =>
      cases t with
      | array e n =>
        have he : rankQual e ≤ fuel := by
          have : rankQual (QualType.mk cv (CppType.array e n)) = rankQual e + 1 := by simp only [rankQual]
          omega
        simp only [removeConst, isConstType]
        cases cv with
        | mk c v => cases c <;> exact ih e he
      | _ =>
        cases cv with
        | mk c v => cases c <;> simp [removeConst, isConstType]

/-- `remove_const_t<T>` is not const-qualified. -/
theorem removeConst_not_const (T : QualType) : isConstType (removeConst T) = false :=
  removeConst_not_const_fuel (rankQual T) T (Nat.le_refl _)

/-- `remove_volatile_t<T>` is not volatile-qualified. -/
theorem removeVolatile_not_volatile (T : QualType) : isVolatileType (removeVolatile T) = false := by
  cases T with
  | mk cv t =>
    cases t with
    | array e n =>
      simp only [removeVolatile, isVolatileType]
      cases cv with
      | mk c v => cases v <;> exact removeVolatile_not_volatile e
    | _ =>
      cases cv with
      | mk c v => cases v <;> simp [removeVolatile, isVolatileType]

/-- `remove_cv_t<T>` is unqualified. -/
theorem removeCv_unqualified (T : QualType) :
    isConstType (removeCv T) = false ∧ isVolatileType (removeCv T) = false := by
  cases T with
  | mk cv t =>
    cases t with
    | array e n =>
      simp only [removeCv, isConstType, isVolatileType, Bool.false_or]
      exact removeCv_unqualified e
    | _ =>
      cases cv with
      | mk c v => cases c <;> cases v <;> simp [removeCv, isConstType, isVolatileType]

/-- `remove_cv_t<T>` is `remove_const_t<remove_volatile_t<T>>` and
`remove_volatile_t<remove_const_t<T>>`. -/
theorem removeCv_eq_removeConst_removeVolatile (T : QualType) :
    removeCv T = removeConst (removeVolatile T) ∧ removeCv T = removeVolatile (removeConst T) := by
  cases T with
  | mk cv t =>
    cases t with
    | array e n =>
      have ih := removeCv_eq_removeConst_removeVolatile e
      cases cv with
      | mk c v =>
        cases c <;> cases v <;> simp [removeCv, removeConst, removeVolatile] <;>
          first
          | exact ⟨rfl, rfl⟩
          | (rw [← ih.1, ← ih.2]; exact ⟨rfl, rfl⟩)
    | _ =>
      cases cv with
      | mk c v => cases c <;> cases v <;> simp [removeCv, removeConst, removeVolatile]

/-- [meta.trans.cv] `remove_const_t<add_const_t<T>>` is `remove_const_t<T>`. -/
theorem removeConst_addConst (T : QualType) : removeConst (addConst T) = removeConst T := by
  cases T with
  | mk cv t =>
    cases cv with
    | mk c v => cases c <;> cases t <;> simp [addConst, removeConst]

/-- `add_const` is idempotent. -/
theorem addConst_idem (T : QualType) : addConst (addConst T) = addConst T := by
  cases T with
  | mk cv t =>
    cases cv with
    | mk c v => cases c <;> cases t <;> rfl

/-- `add_volatile` is idempotent. -/
theorem addVolatile_idem (T : QualType) : addVolatile (addVolatile T) = addVolatile T := by
  cases T with
  | mk cv t =>
    cases cv with
    | mk c v => cases v <;> cases t <;> rfl

/-- `add_const_t<T>` is const-qualified unless `T` is a reference or function
type. -/
theorem isConstType_addConst (T : QualType) (h : ¬ T.ty.isReference ∧ ¬ T.ty.isFunction) :
    isConstType (addConst T) = true := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => exact absurd rfl h.1
    | function r ps v cv' rq n => exact absurd rfl h.2
    | _ =>
      rename_i t
      cases cv with
      | mk c v => cases c <;> cases t <;> simp [addConst, isConstType]

/-- `add_const` has no effect on a reference type or a function type. -/
theorem addConst_reference (k : RefKind) (u : QualType) (cv : CV) : addConst (.mk cv (.reference k u)) = .mk cv (.reference k u) := rfl
theorem addConst_function (r : QualType) (ps : List QualType) (v : Bool) (cv : CV) (rq : RefQualifier) (n : Bool) :
    addConst (.mk cv (.function r ps v cv rq n)) = .mk cv (.function r ps v cv rq n) := rfl

/-- `remove_cv` on an unqualified non-array type is the identity. -/
theorem removeCv_id (cv : CV) (t : CppType) (h : ¬ cv.const ∧ ¬ cv.volatile) (ha : ¬ t.isArray) :
    removeCv (.mk cv t) = .mk cv t := by
  cases t with
  | array e n => exact absurd rfl ha
  | _ => cases cv with
    | mk c v => cases c <;> cases v <;> simp_all [removeCv]

/-! ### The examples of [meta.unary.prop]/6–7 -/

#guard isConstType (.mk CV.cv (.fundamental .int)) = true
#guard isConstType (.unqual (.pointer (.mk CV.c (.fundamental .int)))) = false
#guard isConstType (.mk {} (.reference .lvalue (.mk CV.c (.fundamental .int)))) = false
#guard isConstType (.unqual (.array (.unqual (.fundamental .int)) (some 3))) = false
#guard isConstType (.unqual (.array (.mk CV.c (.fundamental .int)) (some 3))) = true

#guard removeConst (.mk CV.cv (.fundamental .int)) == .mk CV.v (.fundamental .int)
#guard removeConst (.mk CV.c (.pointer (.mk CV.c (.fundamental .int)))) == .mk {} (.pointer (.mk CV.c (.fundamental .int)))
#guard removeConst (.mk {} (.reference .lvalue (.mk CV.c (.fundamental .int)))) == .mk {} (.reference .lvalue (.mk CV.c (.fundamental .int)))
#guard removeConst (.unqual (.array (.mk CV.c (.fundamental .int)) (some 3))) == .unqual (.array (.unqual (.fundamental .int)) (some 3))

#guard removeVolatile (.mk CV.cv (.fundamental .int)) == .mk CV.c (.fundamental .int)
#guard removeVolatile (.mk {} (.pointer (.mk CV.v (.fundamental .int)))) == .mk {} (.pointer (.mk CV.v (.fundamental .int)))
#guard removeCv (.mk CV.cv (.fundamental .int)) == .unqual (.fundamental .int)
#guard removeCv (.unqual (.pointer (.mk CV.cv (.fundamental .int)))) == .unqual (.pointer (.mk CV.cv (.fundamental .int)))

/-! ## Reference modifications ([meta.trans.ref]) -/

/-- [defns.referenceable]: a type that is an object type, a function type
without cv-qualifiers or a ref-qualifier, or a reference type. -/
def isReferenceable : CppType → Bool
  | .reference .. => true
  | .function _ _ _ cv ref _ => cv = CV.none && ref.isNone
  | .fundamental .void => false
  | _ => true

/-- `isReferenceable` agrees with the definition: object type, unqualified
function type, or reference type. -/
theorem isReferenceable_eq (t : CppType) :
    isReferenceable t = (t.isObjectType || t.isReference ||
      match t with
      | .function _ _ _ cv ref _ => cv = CV.none && ref.isNone
      | _ => false) := by
  cases t with
  | fundamental f => cases f <;> simp [isReferenceable, CppType.isObjectType, CppType.isReference, CppType.isFunction, CppType.isVoid]
  | _ => simp [isReferenceable, CppType.isObjectType, CppType.isReference, CppType.isFunction, CppType.isVoid]

/-- Reference types are referenceable. -/
theorem isReferenceable_reference (k : RefKind) (u : QualType) : isReferenceable (.reference k u) = true := rfl

/-- Object types are referenceable. -/
theorem isReferenceable_object (t : CppType) (h : t.isObjectType = true) : isReferenceable t = true := by
  cases t with
  | reference k u => simp [CppType.isObjectType, CppType.isReference] at h
  | fundamental f => cases f <;> simp_all [isReferenceable, CppType.isObjectType, CppType.isVoid, CppType.isFunction]
  | function r ps v cv ref n => simp [CppType.isObjectType, CppType.isFunction] at h
  | _ => rfl

/-- `void` is not referenceable. -/
theorem isReferenceable_void : isReferenceable (.fundamental .void) = false := rfl

/-- `remove_reference_t<T>`: `T1` if `T` is "reference to `T1`", otherwise `T`. -/
def removeReference : QualType → QualType
  | .mk _ (.reference _ u) => u
  | T => T

/-- `add_lvalue_reference_t<T>`: `T&`, with reference collapsing ([dcl.ref])
if `T` is itself a reference; `T` if `T` is not referenceable. -/
def addLvalueReference : QualType → QualType
  | .mk _ (.reference _ u) => .mk {} (.reference .lvalue u)
  | .mk cv (.fundamental .void) => .mk cv (.fundamental .void)
  | .mk cv (.function r ps v cv' rq n) =>
    if cv' = CV.none && rq.isNone then .mk {} (.reference .lvalue (.mk cv (.function r ps v cv' rq n)))
    else .mk cv (.function r ps v cv' rq n)
  | T => .mk {} (.reference .lvalue T)

/-- `add_rvalue_reference_t<T>`: `T&&`; if `T` is a reference type `T1&` or
`T1&&` the result collapses to that reference type itself ([dcl.ref]); `T` if
`T` is not referenceable. -/
def addRvalueReference : QualType → QualType
  | .mk _ (.reference k u) => .mk {} (.reference k u)
  | .mk cv (.fundamental .void) => .mk cv (.fundamental .void)
  | .mk cv (.function r ps v cv' rq n) =>
    if cv' = CV.none && rq.isNone then .mk {} (.reference .rvalue (.mk cv (.function r ps v cv' rq n)))
    else .mk cv (.function r ps v cv' rq n)
  | T => .mk {} (.reference .rvalue T)

/-- If `T` is referenceable, `add_lvalue_reference_t<T>` is a reference type. -/
theorem isReference_addLvalueReference (T : QualType) (h : isReferenceable T.ty = true) :
    (addLvalueReference T).ty.isReference = true := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => cases k <;> rfl
    | fundamental f =>
      cases f <;> simp_all [addLvalueReference, QualType.ty, CppType.isReference, isReferenceable]
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addLvalueReference, hr, QualType.ty, CppType.isReference]
      · exact absurd (by simpa [isReferenceable, QualType.ty] using hr) (by simpa [isReferenceable, QualType.ty] using h)
    | _ => simp [addLvalueReference, QualType.ty, CppType.isReference]

/-- If `T` is referenceable, `add_rvalue_reference_t<T>` is a reference type. -/
theorem isReference_addRvalueReference (T : QualType) (h : isReferenceable T.ty = true) :
    (addRvalueReference T).ty.isReference = true := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => cases k <;> rfl
    | fundamental f =>
      cases f <;> simp_all [addRvalueReference, QualType.ty, CppType.isReference, isReferenceable]
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addRvalueReference, hr, QualType.ty, CppType.isReference]
      · exact absurd (by simpa [isReferenceable, QualType.ty] using hr) (by simpa [isReferenceable, QualType.ty] using h)
    | _ => simp [addRvalueReference, QualType.ty, CppType.isReference]

/-- Reference collapsing: `T1& &` and `T1&& &` are `T1&`. -/
theorem addLvalueReference_collapse (k : RefKind) (u : QualType) :
    addLvalueReference (.mk {} (.reference k u)) = .mk {} (.reference .lvalue u) := by
  cases k <;> rfl

/-- Reference collapsing: `add_rvalue_reference_t<T1&>` is `T1&` and
`add_rvalue_reference_t<T1&&>` is `T1&&`. -/
theorem addRvalueReference_collapse (k : RefKind) (u : QualType) :
    addRvalueReference (.mk {} (.reference k u)) = .mk {} (.reference k u) := rfl

/-- `add_lvalue_reference` is idempotent. -/
theorem addLvalueReference_idem (T : QualType) : addLvalueReference (addLvalueReference T) = addLvalueReference T := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => cases k <;> rfl
    | fundamental f => cases f <;> rfl
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addLvalueReference, hr]
      · simp [addLvalueReference, hr]
    | _ => rfl

/-- `add_rvalue_reference_t<add_lvalue_reference_t<T>>` is
`add_lvalue_reference_t<T>` (reference collapsing). -/
theorem addRvalueReference_addLvalueReference (T : QualType) :
    addRvalueReference (addLvalueReference T) = addLvalueReference T := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => cases k <;> rfl
    | fundamental f => cases f <;> rfl
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addLvalueReference, addRvalueReference, hr]
      · simp [addLvalueReference, addRvalueReference, hr]
    | _ => rfl

/-- `add_lvalue_reference_t<add_rvalue_reference_t<T>>` is
`add_lvalue_reference_t<T>` (reference collapsing: `T&& &` is `T&`). -/
theorem addLvalueReference_addRvalueReference (T : QualType) :
    addLvalueReference (addRvalueReference T) = addLvalueReference T := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => cases k <;> rfl
    | fundamental f => cases f <;> rfl
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addLvalueReference, addRvalueReference, hr]
      · simp [addLvalueReference, addRvalueReference, hr]
    | _ => rfl

/-- `remove_reference_t<T&>` is `T` for a non-reference `T`. -/
theorem removeReference_addLvalueReference (T : QualType) (h : T.ty.isReference = false) :
    removeReference (addLvalueReference T) = T := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => simp [CppType.isReference, QualType.ty] at h
    | fundamental f => cases f <;> simp [removeReference, addLvalueReference]
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addLvalueReference, removeReference, hr]
      · simp [addLvalueReference, removeReference, hr]
    | _ => simp [addLvalueReference, removeReference]

/-- `remove_reference_t<T&&>` is `T` for a non-reference `T`. -/
theorem removeReference_addRvalueReference (T : QualType) (h : T.ty.isReference = false) :
    removeReference (addRvalueReference T) = T := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => simp [CppType.isReference, QualType.ty] at h
    | fundamental f => cases f <;> simp [removeReference, addRvalueReference]
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addRvalueReference, removeReference, hr]
      · simp [addRvalueReference, removeReference, hr]
    | _ => simp [addRvalueReference, removeReference]

/-- `remove_reference_t<T&>` is `T` for reference types. -/
theorem removeReference_lvalue (u : QualType) : removeReference (.mk {} (.reference .lvalue u)) = u := rfl
theorem removeReference_rvalue (u : QualType) : removeReference (.mk {} (.reference .rvalue u)) = u := rfl

/-- `remove_reference` is the identity on non-reference types. -/
theorem removeReference_id (T : QualType) (h : T.ty.isReference = false) : removeReference T = T := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => simp [CppType.isReference, QualType.ty] at h
    | _ => rfl

/-- `void` is not referenceable, so `add_lvalue_reference_t<void>` is `void`. -/
theorem addLvalueReference_void (cv : CV) : addLvalueReference (.mk cv (.fundamental .void)) = .mk cv (.fundamental .void) := rfl

/-- A cv-qualified or ref-qualified function type is not referenceable, so
`add_lvalue_reference_t<F>` is `F` for such `F`. -/
theorem addLvalueReference_qualifiedFunction (r : QualType) (ps : List QualType) (v : Bool) (cv : CV) (rq : RefQualifier) (n : Bool)
    (h : ¬ (cv = CV.none ∧ rq.isNone)) :
    addLvalueReference (.mk {} (.function r ps v cv rq n)) = .mk {} (.function r ps v cv rq n) := by
  have hf : (decide (cv = CV.none) && rq.isNone) = false := by
    by_cases h1 : cv = CV.none <;> by_cases h2 : rq.isNone = true <;> simp [h1, h2] <;>
      exact absurd ⟨h1, h2⟩ h
  simp [addLvalueReference, hf]

/-- Adding an lvalue reference to a referenceable object type `T` yields
`T&`, preserving the cv-qualifiers of `T`. -/
theorem addLvalueReference_object (t : CppType) (cv : CV) (h : t.isObjectType = true) :
    addLvalueReference (.mk cv t) = .mk {} (.reference .lvalue (.mk cv t)) := by
  cases t with
  | reference k u => simp [CppType.isObjectType, CppType.isReference] at h
  | fundamental f => cases f <;> simp_all [addLvalueReference, CppType.isObjectType, CppType.isVoid, CppType.isFunction]
  | function r ps v cv' ref n => simp [CppType.isObjectType, CppType.isFunction] at h
  | _ => rfl

/-! ## Array modifications ([meta.trans.arr]) -/

/-- `remove_extent_t<T>`: `U` if `T` is "array of `U`", otherwise `T`. Only
the first array dimension is removed. -/
def removeExtentQual (T : QualType) : QualType :=
  match T.ty with
  | .array e _ => e
  | _ => T

/-- `remove_all_extents_t<T>`: `U` if `T` is a (possibly multidimensional)
array of `U`, otherwise `T`. -/
def removeAllExtents : QualType → QualType
  | .mk _ (.array e _) => removeAllExtents e
  | T => T

/-- `remove_all_extents_t<T>` is not an array type. -/
theorem removeAllExtents_not_array (T : QualType) : (removeAllExtents T).ty.isArray = false := by
  cases T with
  | mk cv t =>
    cases t with
    | array e n => exact removeAllExtents_not_array e
    | _ => rfl

/-- `remove_extent` is the identity on non-array types. -/
theorem removeExtent_id (U : QualType) (h : U.ty.isArray = false) : removeExtentQual U = U := by
  cases U with
  | mk cv t =>
    cases t with
    | array e n => simp [CppType.isArray, QualType.ty] at h
    | _ => rfl

/-- `remove_extent_t<remove_all_extents_t<T>>` is `remove_all_extents_t<T>`. -/
theorem removeExtent_removeAllExtents (T : QualType) :
    removeExtentQual (removeAllExtents T) = removeAllExtents T :=
  removeExtent_id _ (removeAllExtents_not_array T)

/-- `remove_all_extents_t<T>` is `remove_extent_t<T>` for a non-array `T`. -/
theorem removeAllExtents_id (T : QualType) (h : T.ty.isArray = false) : removeAllExtents T = T := by
  cases T with
  | mk cv t =>
    cases t with
    | array e n => simp [CppType.isArray, QualType.ty] at h
    | _ => rfl

/-- `remove_all_extents_t<T[N]>` is `remove_all_extents_t<T>`. -/
theorem removeAllExtents_array (e : QualType) (n : Option Nat) (cv : CV) :
    removeAllExtents (.mk cv (.array e n)) = removeAllExtents e := rfl

/-- `remove_extent_t<T[N]>` is `T`. -/
theorem removeExtent_array (e : QualType) (n : Option Nat) (cv : CV) :
    removeExtentQual (.mk cv (.array e n)) = e := rfl

/-! ### The examples of [meta.trans.arr]/2–3 -/

#guard removeExtentQual (.unqual (.fundamental .int)) == .unqual (.fundamental .int)
#guard removeExtentQual (.unqual (.array (.unqual (.fundamental .int)) (some 2))) == .unqual (.fundamental .int)
#guard removeExtentQual (.unqual (.array (.unqual (.array (.unqual (.fundamental .int)) (some 3))) (some 2)))
  == .unqual (.array (.unqual (.fundamental .int)) (some 3))
#guard removeExtentQual (.unqual (.array (.unqual (.array (.unqual (.fundamental .int)) (some 3))) none))
  == .unqual (.array (.unqual (.fundamental .int)) (some 3))

#guard removeAllExtents (.unqual (.fundamental .int)) == .unqual (.fundamental .int)
#guard removeAllExtents (.unqual (.array (.unqual (.fundamental .int)) (some 2))) == .unqual (.fundamental .int)
#guard removeAllExtents (.unqual (.array (.unqual (.array (.unqual (.fundamental .int)) (some 3))) (some 2)))
  == .unqual (.fundamental .int)
#guard removeAllExtents (.unqual (.array (.unqual (.array (.unqual (.fundamental .int)) (some 3))) none))
  == .unqual (.fundamental .int)

/-! ## Pointer modifications ([meta.trans.ptr]) -/

/-- `remove_pointer_t<T>`: `T1` if `T` is "(possibly cv-qualified) pointer to
`T1`", otherwise `T`. -/
def removePointer (T : QualType) : QualType :=
  match T.ty with
  | .pointer p => p
  | _ => T

/-- `add_pointer_t<T>`: `remove_reference_t<T>*` if `T` is referenceable or a
cv `void` type, otherwise `T` ([meta.trans.ptr]). -/
def addPointer : QualType → QualType
  | .mk cv (.fundamental .void) => .mk {} (.pointer (.mk cv (.fundamental .void)))
  | .mk cv (.function r ps v cv' rq n) =>
    if cv' = CV.none && rq.isNone then .mk {} (.pointer (.mk cv (.function r ps v cv' rq n)))
    else .mk cv (.function r ps v cv' rq n)
  | .mk _ (.reference _ u) => .mk {} (.pointer u)
  | T => .mk {} (.pointer T)

/-- `remove_pointer_t<T*>` is `T`. -/
theorem removePointer_pointer (p : QualType) : removePointer (.mk {} (.pointer p)) = p := rfl

/-- If `T` is referenceable or cv `void`, `add_pointer_t<T>` is
`remove_reference_t<T>*`. -/
theorem addPointer_eq (T : QualType) (h : isReferenceable T.ty || T.ty.isVoid) :
    addPointer T = .mk {} (.pointer (removeReference T)) := by
  cases T with
  | mk cv t =>
    cases t with
    | fundamental f =>
      cases f <;> simp_all [addPointer, isReferenceable, CppType.isVoid, QualType.ty, removeReference]
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addPointer, hr, removeReference]
      · simp [isReferenceable, QualType.ty, CppType.isVoid, hr] at h
    | reference k u => cases k <;> simp [addPointer, removeReference]
    | _ => simp [addPointer, removeReference]

/-- If `T` is neither referenceable nor cv `void` (a cv-qualified or
ref-qualified function type), `add_pointer_t<T>` is `T`. -/
theorem addPointer_id (T : QualType) (h : ¬ (isReferenceable T.ty || T.ty.isVoid)) :
    addPointer T = T := by
  simp only [Bool.or_eq_true] at h
  cases T with
  | mk cv t =>
    cases t with
    | fundamental f =>
      cases f <;> simp_all [isReferenceable, CppType.isVoid, QualType.ty]
    | function r ps v cv' rq n =>
      have hf : (cv' = CV.none && rq.isNone) = false := by
        by_cases h1 : cv' = CV.none <;> by_cases h2 : rq.isNone = true <;> simp [h1, h2] <;>
          exact absurd (Or.inl (by simp [isReferenceable, QualType.ty, h1, h2])) h
      simp [addPointer, hf]
    | reference k u => cases k <;> exact absurd (Or.inl (by simp [isReferenceable, QualType.ty])) h
    | _ => exact absurd (Or.inl (by simp [isReferenceable, QualType.ty])) h

/-- `remove_pointer_t<add_pointer_t<T>>` is `T` for a non-reference `T`. -/
theorem removePointer_addPointer (T : QualType) (h : T.ty.isReference = false) :
    removePointer (addPointer T) = T := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u => simp [CppType.isReference, QualType.ty] at h
    | fundamental f =>
      by_cases hv : CppType.isVoid (.fundamental f) = true
      · simp [addPointer, CppType.isVoid] at hv ⊢
        cases f <;> simp_all [removePointer, QualType.ty]
      · simp [addPointer, removePointer, QualType.ty]
        cases f <;> simp_all
    | function r ps v cv' rq n =>
      by_cases hr : (cv' = CV.none && rq.isNone) = true
      · simp [addPointer, hr, removePointer, QualType.ty]
      · simp [addPointer, hr, removePointer, QualType.ty]
    | _ => simp [addPointer, removePointer, QualType.ty]

/-- `add_pointer_t<remove_pointer_t<T>>` is `T` for a cv-unqualified pointer
to a referenceable or cv `void` type. -/
theorem addPointer_removePointer (p : QualType) (hp : p.ty.isReference = false)
    (h : isReferenceable p.ty || p.ty.isVoid) :
    addPointer (removePointer (.mk {} (.pointer p))) = .mk {} (.pointer p) := by
  rw [removePointer_pointer, addPointer_eq _ h, removeReference_id p hp]

/-- `add_pointer_t<T&>` is `T*`. -/
theorem addPointer_reference (k : RefKind) (u : QualType) :
    addPointer (.mk {} (.reference k u)) = .mk {} (.pointer u) := by
  cases k <;> rfl

/-- `remove_pointer_t` is the identity on a non-pointer type. -/
theorem removePointer_id' (T : QualType) (h : T.ty.isPointer = false) : removePointer T = T := by
  cases T with
  | mk cv t =>
    cases t with
    | pointer p => simp [CppType.isPointer, QualType.ty] at h
    | _ => rfl

/-! ## Sign modifications ([meta.trans.sign]) -/

/-- [meta.trans.sign] Mandates: `T` is an integral or enumeration type other
than cv `bool`. -/
def makeSignedMandates : QualType → Bool
  | .mk _ (.fundamental f) => f.isIntegral && !(f == .bool)
  | .mk _ (.enum _) => true
  | _ => false

/-- `make_signed_t<T>`: `T` if `T` is a (possibly cv-qualified) signed integer
type; the corresponding signed integer type with the same cv-qualifiers if
`T` is an unsigned integer type; otherwise the signed integer type with
smallest rank for which `sizeof(T) == sizeof(type)`, with the same
cv-qualifiers as `T` — an implementation-defined choice ([conv.rank],
[expr.sizeof]) given by `smallestSigned`. The call throws when the Mandates
are violated ([meta.reflection.traits]/3). -/
def makeSigned (s : QualType → QualType) : QualType → MetaResult QualType
  | .mk cv (.fundamental f) =>
    if f.isIntegral && !(f == .bool) then
      .ok (if f.isSignedInteger then .mk cv (.fundamental f)
        else if f.isUnsignedInteger then .mk cv (.fundamental f.toSigned)
        else s (.mk cv (.fundamental f)))
    else .throwsMetaException
  | T => if makeSignedMandates T then .ok (s T) else .throwsMetaException

/-- `make_unsigned_t<T>`, symmetrically. -/
def makeUnsigned (s : QualType → QualType) : QualType → MetaResult QualType
  | .mk cv (.fundamental f) =>
    if f.isIntegral && !(f == .bool) then
      .ok (if f.isUnsignedInteger then .mk cv (.fundamental f)
        else if f.isSignedInteger then .mk cv (.fundamental f.toUnsigned)
        else s (.mk cv (.fundamental f)))
    else .throwsMetaException
  | T => if makeSignedMandates T then .ok (s T) else .throwsMetaException

/-- `make_signed(^^bool)` and `make_signed(^^const bool)` throw. -/
theorem makeSigned_bool (s : QualType → QualType) (cv : CV) :
    makeSigned s (.mk cv (.fundamental .bool)) = .throwsMetaException := by
  cases cv <;> simp [makeSigned, Fundamental.isIntegral]

theorem makeUnsigned_bool (s : QualType → QualType) (cv : CV) :
    makeUnsigned s (.mk cv (.fundamental .bool)) = .throwsMetaException := by
  cases cv <;> simp [makeUnsigned, Fundamental.isIntegral]

/-- `make_signed(^^void)` throws. -/
theorem makeSigned_void (s : QualType → QualType) :
    makeSigned s (.unqual (.fundamental .void)) = .throwsMetaException := by
  show makeSigned s (QualType.mk {} (CppType.fundamental .void)) = .throwsMetaException
  cases CV.mk (const := false) (volatile := false) with
  | mk c v => cases c <;> cases v <;> rfl

/-- `make_signed_t<T>` is `T` for a signed integer type. -/
theorem makeSigned_signed (s : QualType → QualType) (cv : CV) (f : Fundamental) (h : f.isSignedInteger = true)
    (hb : f ≠ .bool) :
    makeSigned s (.mk cv (.fundamental f)) = .ok (.mk cv (.fundamental f)) := by
  have hb' : (f == .bool) = false := by simp [hb]
  simp [makeSigned, h, hb', Fundamental.isIntegral]

/-- `make_signed_t<T>` is the corresponding signed type for an unsigned
integer type, with the same cv-qualifiers. -/
theorem makeSigned_unsigned (s : QualType → QualType) (cv : CV) (f : Fundamental)
    (hu : f.isUnsignedInteger = true) (hs : f.isSignedInteger = false) (hb : f ≠ .bool) :
    makeSigned s (.mk cv (.fundamental f)) = .ok (.mk cv (.fundamental f.toSigned)) := by
  have hb' : (f == .bool) = false := by simp [hb]
  simp [makeSigned, hu, hs, hb', Fundamental.isIntegral]

/-- `make_unsigned_t<T>` is the corresponding unsigned type for a signed
integer type, with the same cv-qualifiers. -/
theorem makeUnsigned_signed (s : QualType → QualType) (cv : CV) (f : Fundamental)
    (hs : f.isSignedInteger = true) (hu : f.isUnsignedInteger = false) (hb : f ≠ .bool) :
    makeUnsigned s (.mk cv (.fundamental f)) = .ok (.mk cv (.fundamental f.toUnsigned)) := by
  have hb' : (f == .bool) = false := by simp [hb]
  simp [makeUnsigned, hu, hs, hb', Fundamental.isIntegral]

/-- `make_signed_t<T>` is `T` for a signed integer type and the corresponding
signed type for an unsigned one. -/
theorem makeSigned_int (s : QualType → QualType) (cv : CV) (f : Fundamental) (hi : f.isIntegral = true)
    (hb : f ≠ .bool) :
    makeSigned s (.mk cv (.fundamental f)) =
      .ok (if f.isSignedInteger then .mk cv (.fundamental f)
        else if f.isUnsignedInteger then .mk cv (.fundamental f.toSigned)
        else s (.mk cv (.fundamental f))) := by
  have hb' : (f == .bool) = false := by simp [hb]
  simp only [makeSigned, hi, hb']
  simp only [Bool.not_false, Bool.and_true, ite_true]

/-- `make_unsigned_t<T>` is `T` for an unsigned integer type and the
corresponding unsigned type for a signed one. -/
theorem makeUnsigned_int (s : QualType → QualType) (cv : CV) (f : Fundamental) (hi : f.isIntegral = true)
    (hb : f ≠ .bool) :
    makeUnsigned s (.mk cv (.fundamental f)) =
      .ok (if f.isUnsignedInteger then .mk cv (.fundamental f)
        else if f.isSignedInteger then .mk cv (.fundamental f.toUnsigned)
        else s (.mk cv (.fundamental f))) := by
  have hb' : (f == .bool) = false := by simp [hb]
  simp only [makeUnsigned, hi, hb']
  simp only [Bool.not_false, Bool.and_true, ite_true]

/-- The cv-qualifiers of `T` are preserved by the sign modifications. -/
theorem makeSigned_cv (s : QualType → QualType) (hcv : ∀ T, (s T).cv = T.cv) (cv : CV)
    (f : Fundamental) (hi : f.isIntegral = true) (hb : f ≠ .bool) :
    (makeSigned s (.mk cv (.fundamental f))).map (·.cv) = .ok cv := by
  rw [makeSigned_int s cv f hi hb]
  split
  · rfl
  split
  · rfl
  · rw [MetaResult.map]; exact congrArg MetaResult.ok (hcv _)

theorem makeUnsigned_cv (s : QualType → QualType) (hcv : ∀ T, (s T).cv = T.cv) (cv : CV)
    (f : Fundamental) (hi : f.isIntegral = true) (hb : f ≠ .bool) :
    (makeUnsigned s (.mk cv (.fundamental f))).map (·.cv) = .ok cv := by
  rw [makeUnsigned_int s cv f hi hb]
  split
  · rfl
  split
  · rfl
  · rw [MetaResult.map]; exact congrArg MetaResult.ok (hcv _)

/-- `make_signed_t<T>` is an integral type for an enumeration type `T` when
the implementation-defined choice picks one. -/
theorem makeSigned_enum (s : QualType → QualType) (cv : CV) (e : EntityId) :
    makeSigned s (.mk cv (.enum e)) = .ok (s (.mk cv (.enum e))) := rfl

theorem makeUnsigned_enum (s : QualType → QualType) (cv : CV) (e : EntityId) :
    makeUnsigned s (.mk cv (.enum e)) = .ok (s (.mk cv (.enum e))) := rfl

/-- The Mandates of [meta.trans.sign]. -/
theorem makeSignedMandates_integral (f : Fundamental) (hb : ¬ f = .bool) :
    makeSignedMandates (.mk CV.none (.fundamental f)) = f.isIntegral := by
  simp [makeSignedMandates, hb]

theorem makeSignedMandates_enum (e : EntityId) : makeSignedMandates (.mk CV.cv (.enum e)) = true := rfl

/-- Non-integral, non-enumeration types violate the Mandates. -/
theorem makeSignedMandates_false (t : CppType) (h : ¬ (∃ f, t = .fundamental f) ∧ ¬ (∃ e, t = .enum e)) :
    makeSignedMandates (.mk CV.none t) = false := by
  cases t with
  | fundamental f => exact absurd ⟨f, rfl⟩ h.1
  | enum e => exact absurd ⟨e, rfl⟩ h.2
  | _ => rfl

/-! ## Other transformations ([meta.trans.other]) -/

/-- `remove_cvref_t<T>` denotes `remove_cv_t<remove_reference_t<T>>`. -/
def removeCvref (T : QualType) : QualType := removeCv (removeReference T)

/-- `decay_t<T>`: let `U` be `remove_reference_t<T>`; if `U` is an array
type, `remove_extent_t<U>*`; if `U` is a function type, `add_pointer_t<U>`;
otherwise `remove_cv_t<U>` ([meta.trans.other], modelling the
lvalue-to-rvalue, array-to-pointer and function-to-pointer conversions). -/
def decay (T : QualType) : QualType :=
  let U := removeReference T
  match U.ty with
  | .array e _ => .mk {} (.pointer e)
  | .function .. => addPointer U
  | _ => removeCv U

/-- `unwrap_reference_t<T>`: `X&` if `T` is `std::reference_wrapper<X>`,
otherwise `T`; `referenceWrapperOf` tells whether a class is such a
specialization and gives `X` ([refwrap]). -/
def unwrapReference (referenceWrapperOf : EntityId → Option QualType) : QualType → QualType
  | .mk cv (.class_ c) =>
    match referenceWrapperOf c with
    | some X => addLvalueReference X
    | none => .mk cv (.class_ c)
  | T => T

/-- `unwrap_ref_decay_t<T>` denotes `unwrap_reference_t<decay_t<T>>`. -/
def unwrapRefDecay (referenceWrapperOf : EntityId → Option QualType) (T : QualType) : QualType :=
  unwrapReference referenceWrapperOf (decay T)

/-- `decay_t<F>` is not a reference type for a function type `F`. -/
theorem decay_function_not_reference (cv : CV) (r : QualType) (ps : List QualType) (v : Bool) (cv' : CV) (rq : RefQualifier) (n : Bool) :
    (decay (.mk cv (.function r ps v cv' rq n))).ty.isReference = false := by
  simp only [decay, removeReference, addPointer]
  by_cases hq : (cv' = CV.none && rq.isNone) = true
  · simp [hq, QualType.ty, CppType.isReference]
  · simp [hq, QualType.ty, CppType.isReference]

/-- `decay_t<T>` is not a reference type when `T` is not a reference to a
reference. -/
theorem decay_not_reference (T : QualType) (h : (removeReference T).ty.isReference = false) :
    (decay T).ty.isReference = false := by
  cases T with
  | mk cv t =>
    cases t with
    | reference k u =>
      cases u with
      | mk cvu tu =>
        cases tu with
        | array e n => rfl
        | function r ps v cv' rq n => exact decay_function_not_reference cvu r ps v cv' rq n
        | reference k' u' =>
          simp [removeReference, QualType.ty, CppType.isReference] at h
        | _ => rfl
    | array e n => rfl
    | function r ps v cv' rq n => exact decay_function_not_reference cv r ps v cv' rq n
    | _ => rfl

/-- `decay_t<T&>` is `decay_t<T>`. -/
theorem decay_reference (k : RefKind) (u : QualType) (h : u.ty.isReference = false) :
    decay (.mk {} (.reference k u)) = decay u := by
  cases u with
  | mk cvu tu =>
    cases k <;> cases tu with
    | reference k' u' => simp [CppType.isReference, QualType.ty] at h
    | _ => rfl

/-- `decay_t<T[N]>` is `T*`, `decay_t<T[]>` is `T*`. -/
theorem decay_array (e : QualType) (n : Option Nat) : decay (.unqual (.array e n)) = .mk {} (.pointer e) := rfl

/-- `decay_t<F>` is `F*` for an unqualified function type `F`. -/
theorem decay_function (r : QualType) (ps : List QualType) (v : Bool) (n : Bool) :
    decay (.unqual (.function r ps v CV.none none n)) =
      .mk {} (.pointer (.unqual (.function r ps v CV.none none n))) := rfl

/-- `decay_t<T>` is `remove_cv_t<T>` for an object type `T` that is not an
array. -/
theorem decay_object (t : CppType) (cv : CV) (h : t.isObjectType = true) (ha : ¬ t.isArray) :
    decay (.mk cv t) = removeCv (.mk cv t) := by
  cases t with
  | reference k u => simp [CppType.isObjectType, CppType.isReference] at h
  | fundamental f => cases f <;> simp_all [decay, removeReference, QualType.ty, CppType.isObjectType, CppType.isVoid]
  | function r ps v cv' rq n => simp [CppType.isObjectType, CppType.isFunction] at h
  | array e n => simp [CppType.isArray] at ha
  | _ => simp [decay, removeReference, QualType.ty]

/-- `decay_t<T>` is cv-unqualified when `T` is not an array or function. -/
theorem decay_unqualified (T : QualType) (h : ¬ (removeReference T).ty.isArray ∧ ¬ (removeReference T).ty.isFunction) :
    isConstVolatileType (decay T) = false := by
  simp only [decay]
  cases hr : (removeReference T).ty with
  | array e n => exact absurd rfl (by rw [hr] at h; exact h.1)
  | function r ps v cv rq nn => exact absurd rfl (by rw [hr] at h; exact h.2)
  | _ =>
    have hcv := removeCv_unqualified (removeReference T)
    rw [isConstVolatileType, hcv.1, hcv.2, Bool.false_or]

/-- `remove_cvref_t<T>` is a reference type iff `remove_reference_t<T>` is
(i.e. never, for a well-formed `T`). -/
theorem removeCvref_isReference (T : QualType) :
    (removeCvref T).ty.isReference = (removeReference T).ty.isReference := by
  simp only [removeCvref]
  cases removeReference T with
  | mk cv t => cases t <;> rfl

/-- `remove_cvref_t<T>` is not a reference type when `T` is not a reference
to a reference. -/
theorem removeCvref_not_reference (T : QualType) (h : (removeReference T).ty.isReference = false) :
    (removeCvref T).ty.isReference = false := by
  rw [removeCvref_isReference, h]

/-- `remove_cvref_t<T&>` is `remove_cv_t<T>`. -/
theorem removeCvref_reference (k : RefKind) (u : QualType) : removeCvref (.mk {} (.reference k u)) = removeCv u := by
  cases k <;> rfl

/-- `unwrap_reference_t<T>` is `X&` if `T` is `reference_wrapper<X>`. -/
theorem unwrapReference_wrapper (rw : EntityId → Option QualType) (c : EntityId) (X : QualType)
    (h : rw c = some X) : unwrapReference rw (.unqual (.class_ c)) = addLvalueReference X := by
  show unwrapReference rw (QualType.mk {} (CppType.class_ c)) = _
  simp [unwrapReference, h]

/-- `unwrap_reference_t<T>` is `T` if `T` is not a class type. -/
theorem unwrapReference_id (rw : EntityId → Option QualType) (T : QualType) (h : T.ty.isClass = false) :
    unwrapReference rw T = T := by
  cases T with
  | mk cv t =>
    cases t with
    | class_ c => simp [CppType.isClass, QualType.ty] at h
    | _ => rfl

/-- `unwrap_ref_decay_t<T>` is `unwrap_reference_t<decay_t<T>>`. -/
theorem unwrapRefDecay_eq (rw : EntityId → Option QualType) (T : QualType) :
    unwrapRefDecay rw T = unwrapReference rw (decay T) := rfl

/-! ### The example of [meta.trans.other] `decay` -/

#guard decay (.unqual (.array (.unqual (.fundamental .int)) (some 3))) == .unqual (.pointer (.unqual (.fundamental .int)))
#guard decay (.mk {} (.reference .lvalue (.mk CV.c (.fundamental .int)))) == .unqual (.fundamental .int)
#guard decay (.mk CV.c (.fundamental .int)) == .unqual (.fundamental .int)
#guard decay (.unqual (.function (.unqual (.fundamental .int)) [] false CV.none none false))
  == .unqual (.pointer (.unqual (.function (.unqual (.fundamental .int)) [] false CV.none none false)))

end CppStd.Meta.Part04
