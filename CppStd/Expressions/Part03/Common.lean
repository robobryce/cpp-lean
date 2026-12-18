import CppStd.Core

/-!
# Shared vocabulary for [expr.post]

An expression, as far as this subclause is concerned, is a static type together
with a value category. Properties of types that are defined elsewhere in the
draft (completeness, scoped enumerations, qualification decomposition, pointer
values) are kept here as minimal local definitions whose docstrings name the
owning subclause.
-/

namespace CppStd.Expressions.Part03

set_option linter.unusedVariables false

/-! ## Expressions -/

/-- An expression: its type ([basic.lval]/6 "the type of an expression") and
its value category ([basic.lval]/1). -/
structure Expr where
  ty : QualType
  cat : ValueCategory
  deriving Inhabited

namespace Expr

def ofType (q : QualType) (c : ValueCategory) : Expr := ⟨q, c⟩

/-- [basic.lval]/1: an lvalue or xvalue. -/
def isGlvalue (e : Expr) : Bool := e.cat.isGlvalue
def isLvalue (e : Expr) : Bool := e.cat == .lvalue
def isXvalue (e : Expr) : Bool := e.cat == .xvalue
def isPrvalue (e : Expr) : Bool := e.cat == .prvalue

/-- [defns.modifiable.lvalue]: an lvalue whose type is not const-qualified
(function, array and incomplete operand types are excluded by the operand
rules of this unit). -/
def isModifiableLvalue (e : Expr) : Bool := e.isLvalue && !e.ty.cv.const

theorem glvalue_iff (e : Expr) : e.isGlvalue = true ↔ e.isLvalue = true ∨ e.isXvalue = true := by
  cases e with | mk _ c => cases c <;> simp [isGlvalue, isLvalue, isXvalue, ValueCategory.isGlvalue]

theorem prvalue_or_glvalue (e : Expr) : e.isPrvalue = true ∨ e.isGlvalue = true := by
  cases e with | mk _ c => cases c <;> simp [isPrvalue, isGlvalue, ValueCategory.isGlvalue]

theorem modifiableLvalue_lvalue (e : Expr) (h : e.isModifiableLvalue = true) : e.isLvalue = true := by
  simp [isModifiableLvalue] at h; exact h.1

end Expr

/-! ## Types -/

namespace QualType

/-- The cv-unqualified type ([basic.type.qualifier]). -/
def unqualified (q : QualType) : QualType := q.removeCV

/-- The type referred to by a reference type, if any. -/
def referent? : QualType → Option QualType
  | .mk _ (.reference _ t) => some t
  | _ => none

/-- "reference to T". -/
def refTo (kind : RefKind) (q : QualType) : QualType := .mk {} (.reference kind q)

/-- "pointer to T". -/
def ptrTo (q : QualType) : QualType := .mk {} (.pointer q)

/-- Type "pointer to cv void". -/
def isPointerToVoid (q : QualType) : Bool :=
  match q.ty with
  | .pointer p => p.ty.isVoid
  | _ => false

/-- Type "pointer to (possibly cv-qualified) class type". -/
def isPointerToClass (q : QualType) : Bool :=
  match q.ty with
  | .pointer p => p.ty.isClass
  | _ => false

/-- Type "pointer to member of class C". -/
def isMemberPointer (q : QualType) : Bool := q.ty.isMemberPointer

/-- Type "pointer to data member" (member type is not a function type). -/
def isPointerToDataMember (q : QualType) : Bool :=
  match q.ty with
  | .memberPointer _ m => !m.ty.isFunction
  | _ => false

/-- An object pointer type: pointer to an object type ([basic.compound]/2). -/
def isObjectPointer (q : QualType) : Bool :=
  match q.ty with
  | .pointer p => p.ty.isObjectType
  | _ => false

/-- A function pointer type. -/
def isFunctionPointer (q : QualType) : Bool :=
  match q.ty with
  | .pointer p => p.ty.isFunction
  | _ => false

/-- "T is an lvalue reference type or an rvalue reference to function type":
the result of converting to `T` is an lvalue ([expr.call]/15,
[expr.static.cast]/1, [expr.reinterpret.cast]/1, [expr.const.cast]/1). -/
def isLvalueRefOrRefToFunction (q : QualType) : Bool :=
  match q.ty with
  | .reference .lvalue _ => true
  | .reference .rvalue t => t.ty.isFunction
  | _ => false

/-- "T is an rvalue reference to object type": the result of converting to
`T` is an xvalue. -/
def isRvalueRefToObject (q : QualType) : Bool :=
  match q.ty with
  | .reference .rvalue t => t.ty.isObjectType
  | _ => false

/-- The function type of a function type or function pointer type
([expr.call]/1: "E shall have function type or function pointer type"). -/
def functionType? : QualType → Option CppType
  | .mk _ (.function r ps v cv rf n) => some (.function r ps v cv rf n)
  | .mk _ (.pointer p) => if p.ty.isFunction then some p.ty else none
  | _ => none

/-- If this is a function type, its exception specification. -/
def isNoexcept : QualType → Bool
  | .mk _ (.function _ _ _ _ _ n) => n
  | _ => false

/-- The same function type but with the given exception specification. -/
def withNoexcept : QualType → Bool → QualType
  | .mk c (.function r ps v cv rf _) , n => .mk c (.function r ps v cv rf n)
  | q, _ => q

/-- The type referred to by a reference type (only meaningful for reference
types). -/
def referent : QualType → QualType
  | .mk _ (.reference _ t) => t
  | q => q

/-- A scoped enumeration type is never an operand of the built-in subscript
operator; `isScoped` tells which enumeration types are scoped ([dcl.enum]). -/
def isUnscopedEnumOrIntegral (isScoped : EntityId → Bool) (q : QualType) : Bool :=
  match q.ty with
  | .fundamental f => f.isIntegral
  | .enum id => !isScoped id
  | _ => false

/-- Unscoped enumeration type. -/
def isUnscopedEnum (isScoped : EntityId → Bool) (q : QualType) : Bool :=
  match q.ty with
  | .enum id => !isScoped id
  | _ => false

/-- Scoped enumeration type ([dcl.enum]/2). -/
def isScopedEnum (q : QualType) : Bool :=
  match q.ty with
  | .enum _ => true
  | _ => false

/-- Integral or enumeration type. -/
def isIntegralOrEnum (q : QualType) : Bool :=
  match q.ty with
  | .fundamental f => f.isIntegral
  | .enum _ => true
  | _ => false

/-- Enumeration type. -/
def isEnum (q : QualType) : Bool := q.ty.isEnum

end QualType

namespace CppType

/-- The class of a class type. -/
def classId? : CppType → Option EntityId
  | .class_ c => some c
  | _ => none

end CppType

/-- The value category of the result of a function call whose result type is
`T` ([expr.call]/15). The same rule gives the value category of an explicit
conversion to `T` ([expr.static.cast]/1, [expr.reinterpret.cast]/1,
[expr.const.cast]/1). -/
def valueCategoryFor (T : QualType) : ValueCategory :=
  if QualType.isLvalueRefOrRefToFunction T then .lvalue
  else if QualType.isRvalueRefToObject T then .xvalue
  else .prvalue

theorem valueCategoryFor_lvalue (T : QualType) :
    valueCategoryFor T = .lvalue ↔ QualType.isLvalueRefOrRefToFunction T = true := by
  unfold valueCategoryFor
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h, Bool.not_eq_true]

theorem valueCategoryFor_xvalue (T : QualType) :
    valueCategoryFor T = .xvalue ↔ QualType.isLvalueRefOrRefToFunction T = false ∧
      QualType.isRvalueRefToObject T = true := by
  unfold valueCategoryFor
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i h2 <;> simp [h, h2, Bool.not_eq_true]

theorem valueCategoryFor_prvalue (T : QualType) :
    valueCategoryFor T = .prvalue ↔ QualType.isLvalueRefOrRefToFunction T = false ∧
      QualType.isRvalueRefToObject T = false := by
  unfold valueCategoryFor
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i h2 <;> simp [h, h2, Bool.not_eq_true]

/-! ## Qualification-decomposition ([conv.qual]/4) -/

/-- One level `P_i` of a qualification-decomposition ([conv.qual]/4): a
pointer, or a pointer to member of a given class. -/
inductive QualLevel where
  | ptr
  | memptr (cls : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- Qualification-decomposition `cv₀ P₀ cv₁ P₁ ⋯ cvₙ₋₁ Pₙ₋₁ cvₙ U` of a type
([conv.qual]/4). Stored outermost-first. -/
abbrev QualDecomp := List (CV × QualLevel)

/-- Decompose a type ([conv.qual]/4): the `cv₀ P₀ ⋯ cvₙ₋₁ Pₙ₋₁` part. -/
def qualDecomp : QualType → QualDecomp
  | .mk c (.pointer p) => (c, .ptr) :: qualDecomp p
  | .mk c (.memberPointer cls m) => (c, .memptr cls) :: qualDecomp m
  | .mk _ _ => []

/-- Decompose a type ([conv.qual]/4): the trailing `cvₙ U`. -/
def qualLeaf : QualType → CV × CppType
  | .mk _ (.pointer p) => qualLeaf p
  | .mk _ (.memberPointer _ m) => qualLeaf m
  | .mk c t => (c, t)

/-- The `P₀ … Pₙ₋₁` of the decomposition. -/
def qualLevels (q : QualType) : List QualLevel := (qualDecomp q).map Prod.snd

/-- The `cv₀, cv₁, …, cvₙ` of the decomposition (`n + 1` entries). -/
def qualCVs (q : QualType) : List CV := (qualDecomp q).map Prod.fst ++ [(qualLeaf q).1]

/-- The `U` of the decomposition. -/
def qualU (q : QualType) : CppType := (qualLeaf q).2

/-- Rebuild a type from `P_i`s, `cv_i`s (including the trailing one) and `U`:
used to name the *mixed* type `cv⁰₂ P⁰₁ cv¹₂ P¹₁ ⋯ cvₙ₂ U₁` of
[expr.const.cast]/6. -/
def rebuildQual : List QualLevel → List CV → CppType → QualType
  | [], [cvn], u => .mk cvn u
  | [], _, u => .mk {} u
  | _ :: _, [], u => .mk {} u
  | p :: ps, cv :: cvs, u =>
    let inner := rebuildQual ps cvs u
    .mk cv (match p with
      | .ptr => .pointer inner
      | .memptr c => .memberPointer c inner)

theorem qualLevels_pointer (c : CV) (p : QualType) :
    qualLevels (.mk c (.pointer p)) = .ptr :: qualLevels p := by
  simp [qualLevels, qualDecomp]
theorem qualCVs_pointer (c : CV) (p : QualType) :
    qualCVs (.mk c (.pointer p)) = c :: qualCVs p := by
  simp [qualCVs, qualDecomp, qualLeaf]
theorem qualU_pointer (c : CV) (p : QualType) : qualU (.mk c (.pointer p)) = qualU p := by
  simp [qualU, qualLeaf]
theorem qualLevels_memptr (c : CV) (cls : EntityId) (p : QualType) :
    qualLevels (.mk c (.memberPointer cls p)) = .memptr cls :: qualLevels p := by
  simp [qualLevels, qualDecomp]
theorem qualCVs_memptr (c : CV) (cls : EntityId) (p : QualType) :
    qualCVs (.mk c (.memberPointer cls p)) = c :: qualCVs p := by
  simp [qualCVs, qualDecomp, qualLeaf]
theorem qualU_memptr (c : CV) (cls : EntityId) (p : QualType) :
    qualU (.mk c (.memberPointer cls p)) = qualU p := by
  simp [qualU, qualLeaf]

theorem qualLeaf_pointer (c : CV) (p : QualType) : qualLeaf (.mk c (.pointer p)) = qualLeaf p := rfl
theorem qualLeaf_memptr (c : CV) (cls : EntityId) (m : QualType) :
    qualLeaf (.mk c (.memberPointer cls m)) = qualLeaf m := rfl

theorem qualDecomp_leaf (c : CV) (t : CppType) :
    (∀ p, t ≠ .pointer p) → (∀ cls m, t ≠ .memberPointer cls m) →
    qualDecomp (.mk c t) = [] ∧ qualLeaf (.mk c t) = (c, t) := by
  cases t <;> first
    | exact fun _ _ => ⟨rfl, rfl⟩
    | exact fun h1 _ => absurd rfl (h1 _)
    | exact fun _ h2 => absurd rfl (h2 _ _)

/-- The `U` of a decomposition is itself a leaf: decomposing it yields no
further levels. -/
theorem qualU_leaf (q : QualType) : ∀ c, qualDecomp (.mk c (qualU q)) = [] ∧ qualLeaf (.mk c (qualU q)) = (c, qualU q) :=
  match q with
  | .mk _ (.pointer p) => fun c => by simpa only [qualU, qualLeaf] using qualU_leaf p c
  | .mk _ (.memberPointer _ m) => fun c => by simpa only [qualU, qualLeaf] using qualU_leaf m c
  | .mk c t => fun c' => by
    cases t <;> first
      | (simp only [qualU, qualLeaf]; exact qualU_leaf _ c')
      | exact ⟨rfl, rfl⟩

theorem rebuildQual_spec (hu : ∀ c, qualDecomp (.mk c u) = [] ∧ qualLeaf (.mk c u) = (c, u)) :
    ∀ ps cvs, ps.length + 1 = cvs.length →
    qualLevels (rebuildQual ps cvs u) = ps ∧ qualCVs (rebuildQual ps cvs u) = cvs ∧
    qualU (rebuildQual ps cvs u) = u := by
  intro ps
  induction ps with
  | nil =>
    intro cvs h
    cases cvs with
    | nil => simp at h
    | cons cvn cvs =>
      cases cvs with
      | nil =>
        simp only [rebuildQual]
        simp [qualLevels, qualCVs, qualU, hu]
      | cons _ _ => simp at h
  | cons p ps ih =>
    intro cvs h
    cases cvs with
    | nil => simp at h
    | cons cv cvs =>
      have hl : ps.length + 1 = cvs.length := by simpa using h
      obtain ⟨h₁, h₂, h₃⟩ := ih cvs hl
      simp only [rebuildQual]
      cases p with
      | ptr => simp [qualLevels_pointer, qualCVs_pointer, qualU_pointer, h₁, h₂, h₃]
      | memptr cls => simp [qualLevels_memptr, qualCVs_memptr, qualU_memptr, h₁, h₂, h₃]

/-- Two types are *similar* ([conv.qual]/4) when they have the same `P_i`s
and their `U`s are the same type ignoring cv-qualification. -/
def Similar (T1 T2 : QualType) : Prop :=
  qualLevels T1 = qualLevels T2 ∧ qualU T1 = qualU T2

/-- Pointwise "no less cv-qualified". -/
def CVList.LE (a b : List CV) : Prop := ∀ (i : Nat) x y, a[i]? = some x → b[i]? = some y → x ≤ y

/-- A qualification conversion from `T1` to `T2` exists ([conv.qual]/3, for
non-function types): same `P_i`s, same `U`, and every `cv` of `T1` is
contained in the corresponding `cv` of `T2`. -/
def QualificationConvertible (T1 T2 : QualType) : Prop :=
  Similar T1 T2 ∧ CVList.LE (qualCVs T1) (qualCVs T2)

/-- [expr.const.cast]/6: a conversion from `T1` to `T2` *casts away
constness* if `T1` and `T2` are different and, for the qualification-decomposition
of `T1` yielding `n`, `T2` has a decomposition `cv⁰₂ P⁰₂ cv¹₂ P¹₁ ⋯ cvₙ₂ U₂`
(with the same `n`), and no qualification conversion converts `T1` to the
mixed type `cv⁰₂ P⁰₁ cv¹₂ P¹₁ ⋯ cvₙ₂ U₁`. -/
def CastsAwayConstness (T1 T2 : QualType) : Prop :=
  T1 ≠ T2 ∧ (qualLevels T1).length = (qualLevels T2).length ∧
    ¬ QualificationConvertible T1 (rebuildQual (qualLevels T1) (qualCVs T2) (qualU T1))

/-- Equivalent arithmetic form: the mixed type has `T2`'s cv-qualifiers, so a
qualification conversion to it exists exactly when every `cv` of `T1` is
contained in the corresponding `cv` of `T2`. -/
theorem castsAwayConstness_iff (T1 T2 : QualType) :
    CastsAwayConstness T1 T2 ↔
      T1 ≠ T2 ∧ (qualLevels T1).length = (qualLevels T2).length ∧
        ¬ CVList.LE (qualCVs T1) (qualCVs T2) := by
  have key : ∀ hlen : (qualLevels T1).length = (qualLevels T2).length,
      QualificationConvertible T1 (rebuildQual (qualLevels T1) (qualCVs T2) (qualU T1)) ↔
        CVList.LE (qualCVs T1) (qualCVs T2) := by
    intro hlen
    have hl : (qualLevels T1).length + 1 = (qualCVs T2).length := by
      rw [qualLevels, qualLevels, List.length_map, List.length_map] at hlen
      simp only [qualCVs, qualLevels, List.length_map, List.length_append, List.length_singleton, hlen]
    obtain ⟨h₁, h₂, h₃⟩ := rebuildQual_spec (qualU_leaf T1) (qualLevels T1) (qualCVs T2) hl
    simp only [QualificationConvertible, Similar, h₁, h₂, h₃, true_and, and_self]
  unfold CastsAwayConstness
  constructor
  · rintro ⟨hne, hlen, h⟩; exact ⟨hne, hlen, fun le => h ((key hlen).mpr le)⟩
  · rintro ⟨hne, hlen, h⟩; exact ⟨hne, hlen, fun qc => h ((key hlen).mp qc)⟩

/-- Casting away constness requires equal numbers of levels. -/
theorem castsAwayConstness_length (T1 T2 : QualType) (h : CastsAwayConstness T1 T2) :
    (qualLevels T1).length = (qualLevels T2).length := (castsAwayConstness_iff T1 T2 |>.mp h).2.1

/-! ## Equality of types

The mutual inductive `QualType`/`CppType` of `CppStd.Core` has no derived
`DecidableEq`; boolean equality is defined by structural recursion (matching
through `QualType.mk` into `CppType`) and proved to decide equality, so that
the rules of this unit can be checked with `decide`. -/

/-- Boolean equality of possibly cv-qualified types and of lists of them
(the sum type lets both be defined by one structural recursion). -/
def beqSum : Sum QualType (List QualType) → Sum QualType (List QualType) → Bool
  | .inl (.mk c1 (.fundamental a)), .inl (.mk c2 (.fundamental b)) => c1 == c2 && a == b
  | .inl (.mk c1 (.pointer a)), .inl (.mk c2 (.pointer b)) => c1 == c2 && beqSum (.inl a) (.inl b)
  | .inl (.mk c1 (.reference k1 a)), .inl (.mk c2 (.reference k2 b)) =>
    c1 == c2 && k1 == k2 && beqSum (.inl a) (.inl b)
  | .inl (.mk c1 (.array a n)), .inl (.mk c2 (.array b m)) =>
    c1 == c2 && beqSum (.inl a) (.inl b) && n == m
  | .inl (.mk c1 (.function r1 p1 v1 cc1 q1 n1)), .inl (.mk c2 (.function r2 p2 v2 cc2 q2 n2)) =>
    c1 == c2 && beqSum (.inl r1) (.inl r2) && p1.length == p2.length && beqSum (.inr p1) (.inr p2) &&
      v1 == v2 && cc1 == cc2 && q1 == q2 && n1 == n2
  | .inl (.mk c1 (.class_ a)), .inl (.mk c2 (.class_ b)) => c1 == c2 && a == b
  | .inl (.mk c1 (.enum a)), .inl (.mk c2 (.enum b)) => c1 == c2 && a == b
  | .inl (.mk c1 (.memberPointer k1 a)), .inl (.mk c2 (.memberPointer k2 b)) =>
    c1 == c2 && k1 == k2 && beqSum (.inl a) (.inl b)
  | .inr [], .inr [] => true
  | .inr (a :: p), .inr (b :: q) => beqSum (.inl a) (.inl b) && beqSum (.inr p) (.inr q)
  | _, _ => false

/-- Syntactic boolean comparison of possibly cv-qualified types; used to
check the outcomes of examples (its reflexivity and soundness are not proved
here). -/
def beqQualType (a b : QualType) : Bool := beqSum (.inl a) (.inl b)

/-- Boolean equality of lists of types. -/
def beqQualTypeList (a b : List QualType) : Bool := beqSum (.inr a) (.inr b)

#guard beqQualType (.mk CV.c (CppType.fundamental .int)) (.mk CV.c (CppType.fundamental .int))
#guard !beqQualType (.mk CV.c (CppType.fundamental .int)) (.mk {} (CppType.fundamental .int))
#guard beqQualType (QualType.ptrTo (CppType.fundamental .void)) (QualType.ptrTo (CppType.fundamental .void))

end CppStd.Expressions.Part03

namespace CppStd.Expressions.Part03
