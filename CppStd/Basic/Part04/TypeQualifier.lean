import CppStd.Core
import CppStd.Basic.Part04.TypesGeneral
import CppStd.Basic.Part04.Compound

/-!
# [basic.type.qualifier] CV-qualifiers

The four cv-qualified versions of a type, const/volatile/const-volatile
objects, cv-qualification of compound and array types, the partial ordering of
cv-qualifiers and top-level cv-qualifiers.
-/

namespace CppStd.Basic.Part04

/-! ## The four cv-qualified versions of a type ([basic.type.qualifier]/1) -/

/-- [basic.type.qualifier]/1: each type other than a function or reference
type is part of a group of four distinct but related types: the
cv-unqualified, const-qualified, volatile-qualified and const-volatile
qualified versions. -/
def cvGroup (t : CppType) : List QualType :=
  [.mk {} t, .mk CV.c t, .mk CV.v t, .mk CV.cv t]

/-- The four cv-qualifiers, in the order of [basic.type.qualifier]/1. -/
def fourCV : List CV := [{}, CV.c, CV.v, CV.cv]

/-- Every cv-qualifier is one of the four. -/
theorem fourCV_exhaustive (c : CV) : c ∈ fourCV := by
  cases c with
  | mk bc bv => cases bc <;> cases bv <;> simp [fourCV, CV.c, CV.v, CV.cv]

/-- The group has four members, one per cv-qualifier. -/
theorem cvGroup_length (t : CppType) : (cvGroup t).length = 4 := rfl

/-- Members of the group have the given type and only differ in cv-qualification. -/
theorem cvGroup_ty (t : CppType) : ∀ q ∈ cvGroup t, q.ty = t := by
  simp [cvGroup, QualType.ty]

/-- The four types of the group are distinct because the four cv-qualifiers are. -/
theorem fourCV_pairwise_distinct : fourCV.Pairwise (· ≠ ·) := by
  simp [fourCV, CV.c, CV.v, CV.cv]

/-- The group members are distinct types. -/
theorem cvGroup_pairwise_distinct (t : CppType) : (cvGroup t).Pairwise (· ≠ ·) := by
  simp [cvGroup, CV.c, CV.v, CV.cv]

/-- A type is cv-unqualified. -/
def isCvUnqualified (q : QualType) : Prop := q.cv = {}

/-- A function or reference type is always cv-unqualified
([basic.type.qualifier]/1): the cv-qualifier of a qualified function or
reference type is empty. This is a constraint on how qualified types are
formed. -/
structure CvQualificationRules where
  /-- Function types are always cv-unqualified (their `cv` component is a
  ref-qualifier, see [dcl.fct]). -/
  function_unqualified : ∀ q, q.ty.isFunction = true → isCvUnqualified q
  /-- Reference types are always cv-unqualified. -/
  reference_unqualified : ∀ q, q.ty.isReference = true → isCvUnqualified q

/-- The group of a function or reference type collapses: all four members are
the same cv-unqualified type, so functions and references have no qualified
versions. -/
theorem cvGroup_function_or_reference (R : CvQualificationRules) (t : CppType)
    (h : t.isFunction = true ∨ t.isReference = true) : ∀ q ∈ cvGroup t, q = .mk {} t := by
  intro q hq
  have ht : q.ty = t := cvGroup_ty t q hq
  have hu : isCvUnqualified q := by
    rcases h with h | h
    · exact R.function_unqualified q (by rw [ht]; exact h)
    · exact R.reference_unqualified q (by rw [ht]; exact h)
  cases q with
  | mk c t' =>
      have hc : c = {} := hu
      have ht' : t' = t := ht
      subst hc; subst ht'
      rfl

/-- The types in each group shall have the same representation and alignment
requirements ([basic.type.qualifier]/1): this is meant to imply
interchangeability as arguments, return values and members of unions. -/
structure CvGroupLayout (L : TypeLayout) where
  /-- The size of a possibly cv-qualified type. -/
  sizeOf : QualType → Option Nat
  /-- The alignment of a possibly cv-qualified type. -/
  alignOf : QualType → Option Nat
  /-- The value bits of a possibly cv-qualified type. -/
  isValueBit : QualType → BitPos → Bool
  /-- Sizes in a group agree. -/
  same_size : ∀ t c₁ c₂, sizeOf (.mk c₁ t) = sizeOf (.mk c₂ t)
  /-- Alignment requirements in a group agree. -/
  same_align : ∀ t c₁ c₂, alignOf (.mk c₁ t) = alignOf (.mk c₂ t)
  /-- Representations in a group agree. -/
  same_repr : ∀ t c₁ c₂ p, isValueBit (.mk c₁ t) p = isValueBit (.mk c₂ t) p

/-- The rule as a requirement on an implementation: violation is ill-formed. -/
def cvGroupSameRepr (L : CvGroupLayout L) : Requirement where
  holds := ∀ t c₁ c₂, L.sizeOf (.mk c₁ t) = L.sizeOf (.mk c₂ t) ∧
    L.alignOf (.mk c₁ t) = L.alignOf (.mk c₂ t) ∧
    ∀ p, L.isValueBit (.mk c₁ t) p = L.isValueBit (.mk c₂ t) p
  onViolation := .illFormed

/-- Every `CvGroupLayout` satisfies the requirement. -/
theorem cvGroupSameRepr_holds (L : CvGroupLayout L) : (cvGroupSameRepr L).holds :=
  fun t c₁ c₂ => ⟨L.same_size t c₁ c₂, L.same_align t c₁ c₂, L.same_repr t c₁ c₂⟩

/-- The layout of a cv-qualified type agrees with the unqualified one, so
`TypeLayout` (indexed by unqualified types) is consistent with it. -/
def CvGroupLayout.agreesWithTypeLayout (Lq : CvGroupLayout L) : Prop :=
  ∀ q n, Lq.sizeOf q = some n ↔ L.sizeOf q.ty = some n

/-- A const object ([basic.type.qualifier]/1): an object of type
`const T` or a non-mutable subobject of a const object. Likewise for
volatile and const-volatile objects. -/
structure ObjectCvFacts where
  /-- The cv-qualification of the type of an object. -/
  typeCv : Object → CV
  /-- Whether an object is a mutable subobject ([dcl.type.cv]). -/
  isMutable : Object → Bool
  /-- The subobject relation ([intro.object]). -/
  subobjectOf : Object → Object → Prop

/-- [basic.type.qualifier]/1: a const object. -/
inductive IsConstObject (F : ObjectCvFacts) : Object → Prop where
  /-- An object of type `const T`. -/
  | ofType (o : Object) (h : (F.typeCv o).const = true) : IsConstObject F o
  /-- A non-mutable subobject of a const object. -/
  | subobject (o s : Object) (hsub : F.subobjectOf s o) (hm : F.isMutable s = false) :
      IsConstObject F o → IsConstObject F s

/-- [basic.type.qualifier]/1: a volatile object: an object of type
`volatile T` or a subobject of a volatile object (mutability is irrelevant). -/
inductive IsVolatileObject (F : ObjectCvFacts) : Object → Prop where
  /-- An object of type `volatile T`. -/
  | ofType (o : Object) (h : (F.typeCv o).volatile = true) : IsVolatileObject F o
  /-- A subobject of a volatile object. -/
  | subobject (o s : Object) (hsub : F.subobjectOf s o) : IsVolatileObject F o → IsVolatileObject F s

/-- [basic.type.qualifier]/1: a const volatile object: an object of type
`const volatile T`, a non-mutable subobject of a const volatile object, a
const subobject of a volatile object, or a non-mutable volatile subobject of
a const object. -/
inductive IsConstVolatileObject (F : ObjectCvFacts) : Object → Prop where
  /-- An object of type `const volatile T`. -/
  | ofType (o : Object) (h : (F.typeCv o).const = true ∧ (F.typeCv o).volatile = true) :
      IsConstVolatileObject F o
  /-- A non-mutable subobject of a const volatile object. -/
  | subobject (o s : Object) (hsub : F.subobjectOf s o) (hm : F.isMutable s = false) :
      IsConstVolatileObject F o → IsConstVolatileObject F s
  /-- A const subobject of a volatile object. -/
  | constSubobjectOfVolatile (o s : Object) (hsub : F.subobjectOf s o) :
      IsVolatileObject F o → IsConstObject F s → IsConstVolatileObject F s
  /-- A non-mutable volatile subobject of a const object. -/
  | volatileSubobjectOfConst (o s : Object) (hsub : F.subobjectOf s o)
      (hm : F.isMutable s = false) : IsConstObject F o → IsVolatileObject F s → IsConstVolatileObject F s

/-- A const volatile object is both const and volatile. -/
theorem IsConstVolatileObject.isConst (F : ObjectCvFacts) {o : Object}
    (h : IsConstVolatileObject F o) : IsConstObject F o := by
  induction h with
  | ofType o h => exact .ofType o h.1
  | subobject o s hsub hm _ ih => exact .subobject o s hsub hm ih
  | constSubobjectOfVolatile o s hsub _ h => exact h
  | volatileSubobjectOfConst o s hsub hm h _ => exact .subobject o s hsub hm h

/-- A const volatile object is volatile. -/
theorem IsConstVolatileObject.isVolatile (F : ObjectCvFacts) {o : Object}
    (h : IsConstVolatileObject F o) : IsVolatileObject F o := by
  induction h with
  | ofType o h => exact .ofType o h.2
  | subobject o s hsub _ _ ih => exact .subobject o s hsub ih
  | constSubobjectOfVolatile o s hsub h _ => exact .subobject o s hsub h
  | volatileSubobjectOfConst o s hsub _ _ h => exact h

/-- The type of an object includes the cv-qualifiers specified in its
declaration when it is created ([basic.type.qualifier]/1 note). -/
structure ObjectCvAtCreation (F : ObjectCvFacts) where
  /-- cv-qualifiers in the declaration of an object ([dcl.spec], [dcl.decl],
  [dcl.name], [expr.new]). -/
  declaredCv : Object → CV
  /-- The type of the object includes them. -/
  type_includes_declared : ∀ o, (F.typeCv o).const = ((F.typeCv o).const || (declaredCv o).const) ∧
    (F.typeCv o).volatile = ((F.typeCv o).volatile || (declaredCv o).volatile)

/-! ## cv-qualification of compound and array types ([basic.type.qualifier]/2–3) -/

/-- [basic.type.qualifier]/2: except for array types, a compound type is not
cv-qualified by the cv-qualifiers (if any) of the types from which it is
compounded: the cv-qualifier of the compound type is given separately from
those of its component types. -/
theorem compound_cv_independent (c : CV) (q : QualType) (t : CppType)
    (_h : t = .pointer q ∨ t = .function q [] false {} none false ∨ t = .memberPointer ⟨0⟩ q) :
    (QualType.mk c t).cv = c ∧ (QualType.mk c t).ty = t := ⟨rfl, rfl⟩

/-- The cv-qualifier of a pointer type is independent of the pointee's. -/
theorem pointer_cv_not_from_pointee (c₁ c₂ : CV) (q : QualType) :
    (QualType.mk c₁ (.pointer (.mk c₂ q.ty))).cv = c₁ := rfl

/-- Likewise for function types (whose parameters may be cv-qualified). -/
theorem function_cv_not_from_params (c : CV) (c' : CV) (ret : QualType) (ps : List QualType) :
    (QualType.mk c (.function (.mk c' ret.ty) ps false {} none false)).cv = c := rfl

/-- Likewise for pointers to members. -/
theorem memberPointer_cv_not_from_member (c c' : CV) (id : EntityId) (q : QualType) :
    (QualType.mk c (.memberPointer id (.mk c' q.ty))).cv = c := rfl

/-- [basic.type.qualifier]/3: an array type whose elements are cv-qualified is
also considered to have the same cv-qualifications as its elements: cv-qualifiers
applied to an array type attach to the underlying element type, so `cv T` for
an array type `T` refers to an array whose elements are so-qualified
([dcl.array]). -/
def applyCV (c : CV) : QualType → QualType
  | .mk _ (CppType.array el n) => .mk {} (CppType.array (applyCV c el) n)
  | q => .mk (q.cv.union c) q.ty

/-- Applying cv-qualifiers to an array type qualifies the elements, not the
array type itself: the result has no top-level cv-qualifier. -/
theorem applyCV_array_noTopLevel (c : CV) (el : QualType) (n : Option Nat) :
    (applyCV c (.mk {} (CppType.array el n))).cv = {} := by
  show (QualType.mk _ (CppType.array _ _)).cv = {}
  rfl

/-- [basic.type.qualifier]/3: cv-qualifiers applied to an array attach to the
underlying element type: the result is an array of the same bound whose
element type is `cv` applied to the element type. -/
theorem applyCV_array_element (c : CV) (el : QualType) (n : Option Nat) :
    ∃ el', (applyCV c (.mk {} (CppType.array el n))).ty = CppType.array el' n ∧
      el' = applyCV c el := ⟨_, rfl, rfl⟩

/-- Cv-qualifiers applied to a non-array type qualify that type. -/
theorem applyCV_non_array (c : CV) (q : QualType) (h : ∀ el n, q.ty ≠ CppType.array el n) :
    applyCV c q = .mk (q.cv.union c) q.ty := by
  cases q with
  | mk c' t =>
      cases t with
      | array el n => exact absurd rfl (h el n)
      | _ => rfl

/-- The example of [basic.type.qualifier]/3: `typedef char CA[5]; typedef const char CC;`
`CC arr1[5]` and `const CA arr2` both have type "array of 5 const char", and the
array type is considered const-qualified. -/
def CA : QualType := .mk {} (.array (.mk {} (.fundamental .char)) (some 5))

/-- `const CA`, i.e. cv-qualifiers applied to an array type. -/
def constCA : QualType := applyCV CV.c CA

/-- `CC arr1[5]`, i.e. an array of const char. -/
def arr1 : QualType := .mk {} (.array (.mk CV.c (.fundamental .char)) (some 5))

/-- `CC arr1[5]` and `const CA arr2` have the same type. -/
example : constCA = arr1 := rfl

/-- Both are arrays of 5 `const char`. -/
example : constCA = .mk {} (CppType.array (.mk CV.c (.fundamental .char)) (some 5)) := rfl

/-- The array type is considered const-qualified, as are its elements. -/
def arrayIsConstQualified (q : QualType) : Prop :=
  ∃ el n, q.ty = .array el n ∧ el.cv.const = true

example : arrayIsConstQualified arr1 := ⟨_, _, rfl, rfl⟩

/-- `const CA` is an array of const-qualified elements. -/
example : arrayIsConstQualified constCA := ⟨_, _, rfl, rfl⟩

/-! ## The ordering of cv-qualifiers ([basic.type.qualifier]/5) -/

/-- Table [basic.type.qualifier.rel]: the relations on `const` and `volatile`
that constitute the partial ordering: no cv-qualifier < `const`,
< `volatile`, < `const volatile`; `const` < `const volatile`; `volatile` <
`const volatile`. -/
def cvOrderTable : List (CV × CV) :=
  [({}, CV.c), ({}, CV.v), ({}, CV.cv), (CV.c, CV.cv), (CV.v, CV.cv)]

/-- A type can be said to be more cv-qualified than another: the strict order
derived from the implication order on cv-qualifiers. -/
def moreCvQualified (a b : CV) : Prop := a < b

/-- Unfolding: more cv-qualified means every present qualifier is present in
the other and the two differ, i.e. `a < b` in Core's order. -/
theorem moreCvQualified_iff (a b : CV) : moreCvQualified a b ↔
    ((a.const = true → b.const = true) ∧ (a.volatile = true → b.volatile = true) ∧ a ≠ b) := by
  constructor
  · intro h
    have h' : a ≤ b ∧ a ≠ b := h
    have hle : (a.const = true → b.const = true) ∧ (a.volatile = true → b.volatile = true) := h'.1
    exact ⟨hle.1, hle.2, h'.2⟩
  · intro h
    have : a ≤ b ∧ a ≠ b := ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    exact this

/-- Table [basic.type.qualifier.rel] is exactly the "more cv-qualified"
relation on the four cv-qualifiers. -/
theorem cvOrderTable_iff (a b : CV) : (a, b) ∈ cvOrderTable ↔ moreCvQualified a b := by
  cases a with
  | mk ac av =>
      cases ac <;> cases av <;>
      cases b with
      | mk bc bv => cases bc <;> cases bv <;>
        simp only [cvOrderTable, CV.c, CV.v, CV.cv, List.mem_cons, moreCvQualified_iff] <;>
        decide

/-- The relation is a strict partial order: irreflexive and transitive. -/
theorem moreCvQualified_irrefl (a : CV) : ¬moreCvQualified a a := by
  rw [moreCvQualified_iff]; exact fun h => h.2.2 rfl

theorem moreCvQualified_trans {a b c : CV} (h₁ : moreCvQualified a b) (h₂ : moreCvQualified b c) :
    moreCvQualified a c := by
  rw [moreCvQualified_iff] at h₁ h₂ ⊢
  refine ⟨fun hc => h₂.1 (h₁.1 hc), fun hv => h₂.2.1 (h₁.2.1 hv), ?_⟩
  intro he
  have hba : b ≤ a := ⟨fun hc => by rw [he]; exact h₂.1 hc, fun hv => by rw [he]; exact h₂.2.1 hv⟩
  exact h₁.2.2 (CV.le_antisymm ⟨h₁.1, h₁.2.1⟩ hba)

/-- No two cv-qualifiers are mutually more cv-qualified than each other. -/
theorem moreCvQualified_asymm {a b : CV} (h₁ : moreCvQualified a b) : ¬moreCvQualified b a := by
  rw [moreCvQualified_iff] at h₁ ⊢
  intro h
  exact h₁.2.2 (CV.le_antisymm ⟨h₁.1, h₁.2.1⟩ ⟨h.1, h.2.1⟩)

/-- Adding a cv-qualifier not already present makes a type more cv-qualified. -/
theorem union_moreCvQualified (a b : CV)
    (hb : (b.const = true ∧ a.const = false) ∨ (b.volatile = true ∧ a.volatile = false)) :
    moreCvQualified a (CV.union a b) := by
  rw [moreCvQualified_iff]
  cases a with
  | mk ac av =>
      cases ac <;> cases av <;> cases b with
      | mk bc bv => cases bc <;> cases bv <;>
        simp_all [CV.union, CV.mk.injEq] <;> decide

/-- Adding both qualifiers to the unqualified type is more cv-qualified. -/
example : moreCvQualified {} CV.cv := by rw [moreCvQualified_iff]; decide

/-- `const volatile` is more cv-qualified than `const` and than `volatile`. -/
example : moreCvQualified CV.c CV.cv ∧ moreCvQualified CV.v CV.cv := by
  rw [moreCvQualified_iff, moreCvQualified_iff]; decide

/-- The table rows: `{} < const`, `{} < volatile`, `{} < const volatile`,
`const < const volatile`, `volatile < const volatile`. -/
example : ({}, CV.c) ∈ cvOrderTable ∧ ({}, CV.v) ∈ cvOrderTable ∧ ({}, CV.cv) ∈ cvOrderTable ∧
    (CV.c, CV.cv) ∈ cvOrderTable ∧ (CV.v, CV.cv) ∈ cvOrderTable := by decide

/-- The table lists five relations: the partial order has exactly these pairs. -/
theorem cvOrderTable_length : cvOrderTable.length = 5 := rfl

/-! ## Top-level cv-qualifiers ([basic.type.qualifier]/6) -/

/-- [basic.type.qualifier]/6: the notation `cv` represents an arbitrary set of
cv-qualifiers, i.e. one of `{const}`, `{volatile}`, `{const, volatile}` or
the empty set. -/
def isArbitraryCvSet (c : CV) : Prop := c = {} ∨ c = CV.c ∨ c = CV.v ∨ c = CV.cv

/-- Every cv-qualifier is an arbitrary cv set in this sense. -/
theorem arbitraryCvSet_exhaustive (c : CV) : isArbitraryCvSet c := by
  cases c with
  | mk bc bv => cases bc <;> cases bv <;> simp [isArbitraryCvSet, CV.c, CV.v, CV.cv]

/-- [basic.type.qualifier]/6: for a type `cv T`, the top-level cv-qualifiers
of that type are those denoted by `cv`. -/
def topLevelCv (q : QualType) : CV := q.cv

/-- Example: the type corresponding to the `type-id` `const int&` has no
top-level cv-qualifiers. -/
example : topLevelCv (.mk {} (.reference .lvalue (.mk CV.c (.fundamental .int)))) = {} := rfl

/-- Example: the type corresponding to the `type-id` `volatile int * const` has
the top-level cv-qualifier `const`. -/
example : topLevelCv (.mk CV.c (.pointer (.mk CV.v (.fundamental .int)))) = CV.c := rfl

/-- Example: for a class type `C`, the type corresponding to the `type-id`
`void (C::* volatile)(int) const` has the top-level cv-qualifier `volatile`;
the `const` is the cv-qualifier of the function type ([dcl.fct]). -/
def C : EntityId := ⟨0⟩

example : topLevelCv (.mk CV.v (.memberPointer C (.mk {} (.function (.mk {} (.fundamental .void))
  [.mk {} (.fundamental .int)] false CV.c none false)))) = CV.v := rfl

/-- The `const` in that example is the function type's cv-qualifier, not a
top-level cv-qualifier of the pointer-to-member type. -/
example : CV.cv ≠ topLevelCv (.mk CV.v (.memberPointer C (.mk {} (.function (.mk {} (.fundamental .void))
  [.mk {} (.fundamental .int)] false CV.c none false)))) := by decide

/-- Function types that have cv-qualifiers are the business of [dcl.fct] and
[over.match.funcs] ([basic.type.qualifier]/4 note): the cv-qualifier of a
function type is its const/volatile qualification ([dcl.fct]), modelled as
the `cv` component of `CppType.function`. -/
def functionTypeCv : CppType → CV
  | .function _ _ _ cv _ _ => cv
  | _ => {}

/-- The cv-qualifier of a function type is never top-level: the qualified
function type itself is cv-unqualified. -/
theorem topLevelCv_function_unqualified (ret : QualType) (params : List QualType)
    (variadic : Bool) (cv : CV) (ref : Option RefKind) (noexcept : Bool) :
    functionTypeCv (.function ret params variadic cv ref noexcept) = cv := rfl

theorem topLevelCv_function (ret : QualType) (params : List QualType)
    (variadic : Bool) (cv : CV) (ref : Option RefKind) (noexcept : Bool) :
    topLevelCv (.mk {} (.function ret params variadic cv ref noexcept)) = {} := rfl

end CppStd.Basic.Part04
