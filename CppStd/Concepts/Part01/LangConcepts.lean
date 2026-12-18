import CppStd.Concepts.Part01.Types
import CppStd.Concepts.Part01.Equality

/-!
# [concepts.syn], [concepts.lang]: language-related concepts

For every concept there is a *satisfaction* function (the concept's
definition, [temp.constr]) over the oracle `Lang`, and, where the draft gives
semantic requirements ("models ... only if"), a predicate over an abstract
semantic interpretation of the expressions involved.
-/

namespace CppStd.Concepts.Part01
open CppStd

/-! ## [concepts.syn] -/

/-- [concepts.syn]: a template parameter of a synopsis entry; `isPack` for
`class... Args`. -/
structure TemplateParam where
  name : String
  isPack : Bool := false
  deriving Repr, DecidableEq

/-- [concepts.syn]: the kind of entity an entry declares. -/
inductive SynopsisKind where
  /-- `template<...> concept name = see below;` -/
  | concept
  /-- `inline constexpr unspecified name = unspecified;` (a customization
  point object in an unspecified inline namespace). -/
  | customizationPointObject
  deriving Repr, DecidableEq

/-- [concepts.syn]: one declaration of the header `<concepts>` synopsis: its
namespace, name, template parameters, and the subclause that defines it. -/
structure SynopsisEntry where
  ns : String
  name : String
  kind : SynopsisKind
  params : List TemplateParam
  definedIn : String
  deriving Repr, DecidableEq

/-- [concepts.syn]: header `<concepts>` synopsis, in order. -/
def synopsis : List SynopsisEntry :=
  let c (name : String) (ps : List TemplateParam) (l : String) : SynopsisEntry :=
    ⟨"std", name, .concept, ps, l⟩
  [ c "same_as" [⟨"T", false⟩, ⟨"U", false⟩] "concept.same",
    c "derived_from" [⟨"Derived", false⟩, ⟨"Base", false⟩] "concept.derived",
    c "convertible_to" [⟨"From", false⟩, ⟨"To", false⟩] "concept.convertible",
    c "common_reference_with" [⟨"T", false⟩, ⟨"U", false⟩] "concept.commonref",
    c "common_with" [⟨"T", false⟩, ⟨"U", false⟩] "concept.common",
    c "integral" [⟨"T", false⟩] "concepts.arithmetic",
    c "signed_integral" [⟨"T", false⟩] "concepts.arithmetic",
    c "unsigned_integral" [⟨"T", false⟩] "concepts.arithmetic",
    c "floating_point" [⟨"T", false⟩] "concepts.arithmetic",
    c "assignable_from" [⟨"LHS", false⟩, ⟨"RHS", false⟩] "concept.assignable",
    ⟨"std::ranges", "swap", .customizationPointObject, [], "concept.swappable"⟩,
    c "swappable" [⟨"T", false⟩] "concept.swappable",
    c "swappable_with" [⟨"T", false⟩, ⟨"U", false⟩] "concept.swappable",
    c "destructible" [⟨"T", false⟩] "concept.destructible",
    c "constructible_from" [⟨"T", false⟩, ⟨"Args", true⟩] "concept.constructible",
    c "default_initializable" [⟨"T", false⟩] "concept.default.init",
    c "move_constructible" [⟨"T", false⟩] "concept.moveconstructible",
    c "copy_constructible" [⟨"T", false⟩] "concept.copyconstructible",
    c "equality_comparable" [⟨"T", false⟩] "concept.equalitycomparable",
    c "equality_comparable_with" [⟨"T", false⟩, ⟨"U", false⟩] "concept.equalitycomparable",
    c "totally_ordered" [⟨"T", false⟩] "concept.totallyordered",
    c "totally_ordered_with" [⟨"T", false⟩, ⟨"U", false⟩] "concept.totallyordered",
    c "movable" [⟨"T", false⟩] "concepts.object",
    c "copyable" [⟨"T", false⟩] "concepts.object",
    c "semiregular" [⟨"T", false⟩] "concepts.object",
    c "regular" [⟨"T", false⟩] "concepts.object",
    c "invocable" [⟨"F", false⟩, ⟨"Args", true⟩] "concept.invocable",
    c "regular_invocable" [⟨"F", false⟩, ⟨"Args", true⟩] "concept.regularinvocable",
    c "predicate" [⟨"F", false⟩, ⟨"Args", true⟩] "concept.predicate",
    c "relation" [⟨"R", false⟩, ⟨"T", false⟩, ⟨"U", false⟩] "concept.relation",
    c "equivalence_relation" [⟨"R", false⟩, ⟨"T", false⟩, ⟨"U", false⟩] "concept.equiv",
    c "strict_weak_order" [⟨"R", false⟩, ⟨"T", false⟩, ⟨"U", false⟩] "concept.strictweakorder" ]

/-- [concepts.syn]: "all freestanding": every entity of the header is
freestanding ([freestanding.item]). -/
def SynopsisEntry.freestanding (_ : SynopsisEntry) : Bool := true

#guard synopsis.length = 32
#guard (synopsis.filter (·.kind == .concept)).length = 31
#guard (synopsis.map (·.name)).eraseDups.length = 32
#guard synopsis.all (·.freestanding)

/-! ## [concept.same] -/

/-- [concept.same]: exposition-only `same-as-impl<T, U> = is_same_v<T, U>`. -/
def sameAsImpl (T U : QualType) : Bool := decide (T = U)

/-- [concept.same]: `same_as<T, U> = same-as-impl<T, U> && same-as-impl<U, T>`. -/
def sameAs (T U : QualType) : Bool := sameAsImpl T U && sameAsImpl U T

/-- [concept.same]: `same_as<T, U>` holds exactly when `T` and `U` are the
same type. -/
theorem sameAs_iff (T U : QualType) : sameAs T U = true ↔ T = U := by
  simp only [sameAs, sameAsImpl, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩

/-- [concept.same]/1 (note): `same_as<T, U>` subsumes `same_as<U, T>` and vice
versa — the two are built from the same atomic constraints, so they are
equivalent. -/
theorem sameAs_comm (T U : QualType) : sameAs T U = sameAs U T := by
  simp only [sameAs, Bool.and_comm]

/-! ## [concept.derived] -/

/-- [concept.derived]: `derived_from<Derived, Base> = is_base_of_v<Base, Derived>
&& is_convertible_v<const volatile Derived*, const volatile Base*>`. -/
def derivedFrom (L : Lang) (Derived Base : QualType) : Bool :=
  L.isBaseOf Base Derived &&
  match pointerTo (Derived.addCV .cv), pointerTo (Base.addCV .cv) with
  | some d, some b => L.isConvertible d b
  | _, _ => false

/-- [concept.derived]/1 (note), stated over the facts of [class.derived] and
[class.access.base]: what it means for `Derived` to be publicly and
unambiguously derived from `Base`, or the same class type ignoring
cv-qualifiers. `isClass`, `publicUnambiguousBase` are the program's
inheritance facts. -/
def derivedFromCharacterization (isClass : QualType → Bool)
    (publicUnambiguousBase : (derived base : QualType) → Bool) (Derived Base : QualType) : Bool :=
  publicUnambiguousBase Derived.removeCV Base.removeCV ||
  (isClass Derived && decide (Derived.removeCV = Base.removeCV))

/-- [concept.derived]/1 (note): a `Lang` agrees with the inheritance facts of
a program ([class.derived], [meta.rel], [conv.ptr]/3): `is_base_of` holds for
(possibly ambiguous or inaccessible) bases and for identical class types, and
the pointer conversion exists exactly for public unambiguous bases and
identical classes. -/
structure DerivedFacts (L : Lang) (isClass : QualType → Bool)
    (anyBase publicUnambiguousBase : QualType → QualType → Bool) : Prop where
  /-- A public unambiguous base is a base. -/
  pub_base : ∀ d b, publicUnambiguousBase d b = true → anyBase d b = true
  /-- No class is its own base. -/
  anyBase_irrefl : ∀ d, anyBase d d = false
  /-- [meta.rel] `is_base_of`. -/
  isBaseOf_iff : ∀ d b : QualType, L.isBaseOf b d = true ↔
    (anyBase d.removeCV b.removeCV = true ∨ (isClass d = true ∧ d.removeCV = b.removeCV))
  /-- [conv.ptr]/3: the pointer types exist and convert exactly along public
  unambiguous derivation (or identity). -/
  conv : ∀ d b : QualType, L.isBaseOf b d = true → ∃ pd pb,
    pointerTo (d.addCV .cv) = some pd ∧ pointerTo (b.addCV .cv) = some pb ∧
    (L.isConvertible pd pb = true ↔
      (publicUnambiguousBase d.removeCV b.removeCV = true ∨ d.removeCV = b.removeCV))

/-- [concept.derived]/1 (note): `derived_from<Derived, Base>` is satisfied if
and only if `Derived` is publicly and unambiguously derived from `Base`, or
they are the same class type ignoring cv-qualifiers. -/
theorem derivedFrom_iff {L : Lang} {isClass : QualType → Bool}
    {anyBase pub : QualType → QualType → Bool} (F : DerivedFacts L isClass anyBase pub)
    (D B : QualType) :
    derivedFrom L D B = true ↔ derivedFromCharacterization isClass pub D B = true := by
  unfold derivedFrom derivedFromCharacterization
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hb, hc⟩
    obtain ⟨pd, pb, h₁, h₂, hiff⟩ := F.conv D B hb
    rw [h₁, h₂] at hc
    rcases hiff.1 hc with h | h
    · exact Or.inl h
    · rcases (F.isBaseOf_iff D B).1 hb with h' | h'
      · rw [h, F.anyBase_irrefl] at h'; cases h'
      · exact Or.inr h'
  · intro h
    have hb : L.isBaseOf B D = true := by
      rcases h with h | h
      · exact (F.isBaseOf_iff D B).2 (Or.inl (F.pub_base _ _ h))
      · exact (F.isBaseOf_iff D B).2 (Or.inr h)
    obtain ⟨pd, pb, h₁, h₂, hiff⟩ := F.conv D B hb
    refine ⟨hb, ?_⟩
    rw [h₁, h₂]
    exact hiff.2 (h.imp id (·.2))

/-! ## [concept.convertible] -/

/-- [concept.convertible]: `convertible_to<From, To> = is_convertible_v<From, To>
&& requires { static_cast<To>(declval<From>()); }`. -/
def convertibleTo (L : Lang) (From To : QualType) : Bool :=
  L.isConvertible From To && L.staticCastValid To (ExprTy.declval From)

/-- [concept.convertible]/1: `convertible_to<From, To>` requires an
expression `E` with the type and value category of `declval<From>()` to be
both implicitly and explicitly convertible to `To`. -/
theorem convertibleTo_iff (L : Lang) (From To : QualType) :
    convertibleTo L From To = true ↔
      (L.isConvertible From To = true ∧ L.staticCastValid To (ExprTy.declval From) = true) := by
  simp [convertibleTo]

/-- [basic.types.general]: a reference-to-object type. -/
def isRefToObject (q : QualType) : Bool :=
  match q.ty with
  | .reference _ r => r.ty.isObjectType
  | _ => false

/-- [concept.convertible]/2: "`To` is an object or reference-to-object type". -/
def isObjectOrRefToObject (q : QualType) : Bool := isObject q || isRefToObject q

/-- [concept.convertible]/2: the three cases distinguished for
`FromR = add_rvalue_reference_t<From>`. -/
inductive FromRKind where
  /-- `FromR` is not a reference-to-object type. -/
  | notRefToObject
  /-- `FromR` is an rvalue reference to a non const-qualified (object) type. -/
  | rvalueRefNonConst
  /-- Any other reference-to-object type. -/
  | otherRefToObject
  deriving Repr, DecidableEq

/-- [concept.convertible]/2: classification of `FromR`. -/
def fromRKind (From : QualType) : FromRKind :=
  match (addRvalueReference From).ty with
  | .reference k r =>
    if !r.ty.isObjectType then .notRefToObject
    else if k = .rvalue && !r.cv.const then .rvalueRefNonConst
    else .otherRefToObject
  | _ => .notRefToObject

/-- [concept.convertible]/2: the semantic interpretation of the two
conversions of the result of the equality-preserving call `f()`. The input
(of type `F`) is the value of the object referred to by `f()`; the result is
the converted value (type `T`); the final input is the resulting state of
that object. `valid` is the set of valid states of [lib.types.movedfrom]. -/
structure ConvertibleToSem (F T : Type) where
  /-- `static_cast<To>(f())`. -/
  staticCast : Evaluation F T
  /-- `test(f)`, i.e. the implicit conversion in `return f();`. -/
  test : Evaluation F T
  valid : F → Prop

/-- [concept.convertible]/1–2: `From` and `To` model `convertible_to<From, To>`
only if (1) `To` is not an object or reference-to-object type, or
`static_cast<To>(f())` is equal to `test(f)` (the implicit and explicit
conversions produce equal results); and (2) `FromR` is not a
reference-to-object type, or: if `FromR` is an rvalue reference to a non-const
type the resulting state of the object is valid but unspecified, otherwise
the object is not modified by either expression. -/
def ConvertibleToModels {F T : Type} [Setoid F] [Setoid T] (From To : QualType)
    (S : ConvertibleToSem F T) : Prop :=
  (isObjectOrRefToObject To = true →
    ∀ x o₁ o₂, S.staticCast.domain x → S.test.domain x →
      S.staticCast.post x o₁ → S.test.post x o₂ → o₁.1 ≈ o₂.1) ∧
  (match fromRKind From with
   | .notRefToObject => True
   | .rvalueRefNonConst =>
      (∀ x o, S.staticCast.domain x → S.staticCast.post x o → S.valid o.2) ∧
      (∀ x o, S.test.domain x → S.test.post x o → S.valid o.2)
   | .otherRefToObject => S.staticCast.NonModifying id ∧ S.test.NonModifying id)

/-- [concept.convertible]/1–2: "`convertible_to<From, To>` is modeled": satisfied ([temp.constr]) and the
semantic requirements are met ([res.on.requirements]). -/
def ConvertibleToModeled {F T : Type} [Setoid F] [Setoid T] (L : Lang) (From To : QualType)
    (S : ConvertibleToSem F T) : Prop :=
  convertibleTo L From To = true ∧ ConvertibleToModels From To S

/-- [concept.convertible]/2: a conversion given by a function `conv` that leaves its source alone. -/
def ConvertibleToSem.ofFunction {F T : Type} (conv : F → T) : ConvertibleToSem F T where
  staticCast := ⟨fun _ => True, fun x o => o = (conv x, x)⟩
  test := ⟨fun _ => True, fun x o => o = (conv x, x)⟩
  valid := fun _ => True

/-- [concept.convertible]/2: a pure conversion function, used both implicitly
and explicitly, meets the semantic requirements for every `From`, `To`. -/
theorem convertibleToModels_ofFunction {F T : Type} [Setoid F] [Setoid T] (conv : F → T)
    (From To : QualType) : ConvertibleToModels From To (ConvertibleToSem.ofFunction conv) := by
  refine ⟨?_, ?_⟩
  · intro _ x o₁ o₂ _ _ h₁ h₂
    have h₁ : o₁ = _ := h₁
    have h₂ : o₂ = _ := h₂
    rw [h₁, h₂]; exact Setoid.refl _
  · split
    · trivial
    · exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    · refine ⟨?_, ?_⟩ <;>
      · intro x o _ h
        have h : o = _ := h
        rw [h]; exact Setoid.refl _

/-! ## [concept.commonref] -/

/-- [concept.commonref]: `common_reference_with<T, U> =
same_as<common_reference_t<T, U>, common_reference_t<U, T>> &&
convertible_to<T, common_reference_t<T, U>> &&
convertible_to<U, common_reference_t<T, U>>`. -/
def commonReferenceWith (L : Lang) (T U : QualType) : Bool :=
  match L.commonReference T U, L.commonReference U T with
  | some c, some c' => sameAs c c' && convertibleTo L T c && convertibleTo L U c
  | _, _ => false

/-- [concept.commonref]/1: `T` and `U` *share a common reference type* `C`
if `common_reference_t<T, U>` is well-formed and denotes a type `C` such
that both `convertible_to<T, C>` and `convertible_to<U, C>` are modeled. -/
structure ShareCommonReference {VT VU VC : Type} [Setoid VT] [Setoid VU] [Setoid VC]
    (L : Lang) (T U C : QualType)
    (ST : ConvertibleToSem VT VC) (SU : ConvertibleToSem VU VC) : Prop where
  wellFormed : L.commonReference T U = some C
  convT : ConvertibleToModeled L T C ST
  convU : ConvertibleToModeled L U C SU

/-- [concept.commonref]/2 and [concept.common]/2: for conversions `C(t)` and
`C(u)` of equality-preserving expressions: `C(t1)` equals `C(t2)` if and only
if `t1` equals `t2`, and `C(u1)` equals `C(u2)` if and only if `u1` equals
`u2`. -/
def ConversionsReflectEquality {VT VU VC : Type} [Setoid VT] [Setoid VU] [Setoid VC]
    (cT : VT → VC) (cU : VU → VC) : Prop :=
  (∀ t1 t2, cT t1 ≈ cT t2 ↔ t1 ≈ t2) ∧ (∀ u1 u2, cU u1 ≈ cU u2 ↔ u1 ≈ u2)

/-- [concept.commonref]/2: `T` and `U` model `common_reference_with<T, U>`
only if, with `C = common_reference_t<T, U>` and `cT`, `cU` the conversions
`C(t)`, `C(u)`, the conversions reflect and preserve equality. -/
def CommonReferenceWithModels {VT VU VC : Type} [Setoid VT] [Setoid VU] [Setoid VC]
    (cT : VT → VC) (cU : VU → VC) : Prop := ConversionsReflectEquality cT cU

/-- [concept.commonref]: when `common_reference_with<T, U>` is satisfied,
`common_reference_t<T, U>` is well-formed, is the same type as
`common_reference_t<U, T>`, and both types satisfy `convertible_to` it. -/
theorem commonReferenceWith_spec {L : Lang} {T U : QualType}
    (h : commonReferenceWith L T U = true) :
    ∃ C, L.commonReference T U = some C ∧ L.commonReference U T = some C ∧
      convertibleTo L T C = true ∧ convertibleTo L U C = true := by
  unfold commonReferenceWith at h
  split at h
  · rename_i c c' h₁ h₂
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hs, ht⟩, hu⟩ := h
    have := (sameAs_iff c c').1 hs
    subst this
    exact ⟨c, h₁, h₂, ht, hu⟩
  · cases h

/-- [concept.commonref]: `common_reference_with` is symmetric in its
arguments. -/
theorem commonReferenceWith_comm (L : Lang) (T U : QualType) :
    commonReferenceWith L T U = commonReferenceWith L U T := by
  unfold commonReferenceWith
  cases h₁ : L.commonReference T U <;> cases h₂ : L.commonReference U T <;> simp only
  rename_i c c'
  by_cases h : c = c'
  · subst h
    cases sameAs c c <;> cases convertibleTo L T c <;> cases convertibleTo L U c <;> rfl
  · have h₁ : sameAs c c' = false := by
      cases hs : sameAs c c'
      · rfl
      · exact absurd ((sameAs_iff _ _).1 hs) h
    have h₂ : sameAs c' c = false := by rw [sameAs_comm]; exact h₁
    simp [h₁, h₂]

/-! ## [concept.common] -/

/-- [concept.common]/1: if `T` and `U` can both be explicitly converted to
some third type `C`, then `T` and `U` *share a common type* `C` (which is
not necessarily unique). -/
def ShareCommonType (L : Lang) (T U C : QualType) : Bool :=
  L.staticCastValid C (ExprTy.declval T) && L.staticCastValid C (ExprTy.declval U)

/-- [concept.common]: `common_with<T, U>`:
`same_as<common_type_t<T, U>, common_type_t<U, T>>`, both `static_cast`s to
`common_type_t<T, U>` valid,
`common_reference_with<add_lvalue_reference_t<const T>, add_lvalue_reference_t<const U>>`,
and `common_reference_with<add_lvalue_reference_t<common_type_t<T, U>>,
common_reference_t<add_lvalue_reference_t<const T>, add_lvalue_reference_t<const U>>>`. -/
def commonWith (L : Lang) (T U : QualType) : Bool :=
  match L.commonType T U, L.commonType U T with
  | some c, some c' =>
    let ct := addLvalueReference (addConst T)
    let cu := addLvalueReference (addConst U)
    sameAs c c' &&
    ShareCommonType L T U c &&
    commonReferenceWith L ct cu &&
    (match L.commonReference ct cu with
     | some r => commonReferenceWith L (addLvalueReference c) r
     | none => false)
  | _, _ => false

/-- [concept.common]/1: if `common_with<T, U>` is satisfied then `T` and `U`
share the common type `common_type_t<T, U>`. -/
theorem commonWith_shareCommonType {L : Lang} {T U : QualType} (h : commonWith L T U = true) :
    ∃ C, L.commonType T U = some C ∧ ShareCommonType L T U C = true := by
  unfold commonWith at h
  split at h
  · rename_i c c' h₁ _
    simp only [Bool.and_eq_true] at h
    exact ⟨c, h₁, h.1.1.2⟩
  · cases h

/-- [concept.common]/2: `T` and `U` model `common_with<T, U>` only if, with
`C = common_type_t<T, U>`, `C(t1)` equals `C(t2)` iff `t1` equals `t2`, and
`C(u1)` equals `C(u2)` iff `u1` equals `u2`. -/
def CommonWithModels {VT VU VC : Type} [Setoid VT] [Setoid VU] [Setoid VC]
    (cT : VT → VC) (cU : VU → VC) : Prop := ConversionsReflectEquality cT cU

/-- [concept.common]/2: e.g. the widening conversions `int → long`,
`long → long` (identity on mathematical values) meet the requirement, while a
narrowing/truncating conversion such as `x ↦ x / 2` does not. -/
example : @CommonWithModels Int Int Int (eqSetoid _) (eqSetoid _) (eqSetoid _) id id :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

example : ¬ @CommonWithModels Int Int Int (eqSetoid _) (eqSetoid _) (eqSetoid _) (· / 2) id := by
  intro h
  have h01 : (0 : Int) = 1 := (h.1 0 1).1 (by decide : ((0 : Int) / 2) = 1 / 2)
  exact absurd h01 (by decide)

/-! ## [concepts.arithmetic] -/

/-- [concepts.arithmetic]: `integral<T> = is_integral_v<T>`. -/
def integral (T : QualType) : Bool := isIntegral T

/-- [concepts.arithmetic]: `signed_integral<T> = integral<T> && is_signed_v<T>`. -/
def signedIntegral (I : Implementation) (T : QualType) : Bool := integral T && isSigned I T

/-- [concepts.arithmetic]: `unsigned_integral<T> = integral<T> &&
!signed_integral<T>`. -/
def unsignedIntegral (I : Implementation) (T : QualType) : Bool :=
  integral T && !signedIntegral I T

/-- [concepts.arithmetic]: `floating_point<T> = is_floating_point_v<T>`. -/
def floatingPoint (T : QualType) : Bool := isFloatingPoint T

/-- [concepts.arithmetic]/1 (note): `signed_integral` can be modeled even by
types that are not signed integer types, e.g. `char` (exactly when plain
`char` is signed). -/
theorem signedIntegral_char (I : Implementation) :
    signedIntegral I (.unqual (.fundamental .char)) = I.charIsSigned ∧
    Fundamental.char.isSignedInteger = false := by
  refine ⟨?_, rfl⟩
  simp [signedIntegral, integral, isIntegral, isSigned, QualType.unqual, QualType.ty,
    CppType.isIntegral, Fundamental.isIntegral, Fundamental.isCharacter,
    Fundamental.isFloatingPoint, Implementation.isSigned]

/-- [concepts.arithmetic]/2 (note): `unsigned_integral` can be modeled even by
types that are not unsigned integer types, e.g. `bool`. -/
theorem unsignedIntegral_bool (I : Implementation) :
    unsignedIntegral I (.unqual (.fundamental .bool)) = true ∧
    Fundamental.bool.isUnsignedInteger = false := by
  refine ⟨?_, rfl⟩
  simp [unsignedIntegral, signedIntegral, integral, isIntegral, isSigned, QualType.unqual,
    QualType.ty, CppType.isIntegral, Fundamental.isIntegral, Fundamental.isFloatingPoint]

/-- [concepts.arithmetic]: every integral type is exactly one of
`signed_integral` and `unsigned_integral`. -/
theorem integral_iff_signed_xor_unsigned (I : Implementation) (T : QualType) :
    integral T = (signedIntegral I T != unsignedIntegral I T) ∧
    (signedIntegral I T && unsignedIntegral I T) = false := by
  unfold unsignedIntegral signedIntegral
  cases integral T <;> cases isSigned I T <;> exact ⟨rfl, rfl⟩

/-- [concepts.arithmetic]: `int` is `signed_integral`, `unsigned` is
`unsigned_integral`, `double` is `floating_point` and not `integral`. -/
theorem arithmetic_examples (I : Implementation) :
    signedIntegral I (.unqual (.fundamental .int)) = true ∧
    unsignedIntegral I (.unqual (.fundamental .unsignedInt)) = true ∧
    floatingPoint (.unqual (.fundamental .double)) = true ∧
    integral (.unqual (.fundamental .double)) = false := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;>
  simp [unsignedIntegral, signedIntegral, integral, isIntegral, isSigned, QualType.unqual,
    QualType.ty, CppType.isIntegral, Fundamental.isIntegral, Fundamental.isFloatingPoint,
    Fundamental.isCharacter, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger,
    Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Implementation.isSigned]

/-! ## [concept.assignable] -/

/-- [concept.assignable]: `assignable_from<LHS, RHS> = is_lvalue_reference_v<LHS>
&& common_reference_with<const remove_reference_t<LHS>&, const remove_reference_t<RHS>&>
&& requires(LHS lhs, RHS&& rhs) { { lhs = std::forward<RHS>(rhs) } -> same_as<LHS>; }`. -/
def assignableFrom (L : Lang) (LHS RHS : QualType) : Bool :=
  isLvalueReference LHS &&
  (match constLRefOfRemoveRef LHS, constLRefOfRemoveRef RHS with
   | some l, some r => commonReferenceWith L l r
   | _, _ => false) &&
  (match rrefTo RHS with
   | some _ =>
     compoundReq (L.binop .assign (ExprTy.idExpr LHS) (ExprTy.declval RHS)) (sameAs · LHS)
   | none => false)

/-- [concept.assignable]/1: the cases distinguished for the expression `rhs`
(with `decltype((rhs))` being `RHS`). -/
inductive RhsKind where
  /-- A non-`const` xvalue. -/
  | nonConstXvalue
  /-- Any other glvalue. -/
  | otherGlvalue
  /-- A prvalue. -/
  | prvalue
  deriving Repr, DecidableEq

/-- [concept.assignable]/1: classification of `rhs` from `RHS`. -/
def rhsKind (RHS : QualType) : RhsKind :=
  let e := ExprTy.ofDecltype RHS
  match e.cat with
  | .xvalue => if e.ty.cv.const then .otherGlvalue else .nonConstXvalue
  | .lvalue => .otherGlvalue
  | .prvalue => .prvalue

/-- [concept.assignable]/1: the object designated by the result of
`lhs = rhs`, as far as `addressof(lhs = rhs) == addressof(lcopy)` is
concerned. -/
inductive AssignTarget where
  | lcopy
  | other
  deriving Repr, DecidableEq

/-- [concept.assignable]/1: semantic interpretation of `lhs = rhs`.
`assign` is the evaluation when `rhs` does not refer to `lcopy`: its inputs
are the values of `lcopy` and of (the object or value denoted by) `rhs`.
`selfAssign` is the evaluation when `rhs` refers to `lcopy`. `equalLR l r`
says that an object of the left type is equal to a value of the right type
("`lhs` is equal to `rcopy`"). `validL`, `validR` are the valid states of
[lib.types.movedfrom]. -/
structure AssignSem (VL VR : Type) where
  assign : Evaluation (VL × VR) AssignTarget
  selfAssign : Evaluation VL AssignTarget
  equalLR : VL → VR → Prop
  validL : VL → Prop
  validR : VR → Prop

/-- [concept.assignable]/1: `LHS` and `RHS` model `assignable_from<LHS, RHS>`
only if
* `addressof(lhs = rhs) == addressof(lcopy)`;
* after evaluating `lhs = rhs`, `lhs` is equal to `rcopy` (a distinct object
  equal to the original `rhs`), unless `rhs` is a non-const xvalue that
  refers to `lcopy`;
* if `rhs` is a non-`const` xvalue, the resulting state of the object to
  which it refers is valid but unspecified;
* otherwise, if `rhs` is a glvalue, the object to which it refers is not
  modified. -/
def AssignableFromModels {VL VR : Type} [Setoid VL] [Setoid VR] (RHS : QualType)
    (S : AssignSem VL VR) : Prop :=
  (∀ i o, S.assign.domain i → S.assign.post i o → o.1 = .lcopy) ∧
  (∀ l o, S.selfAssign.domain l → S.selfAssign.post l o → o.1 = .lcopy) ∧
  (∀ i o, S.assign.domain i → S.assign.post i o → S.equalLR o.2.1 i.2) ∧
  (match rhsKind RHS with
   | .nonConstXvalue =>
     (∀ i o, S.assign.domain i → S.assign.post i o → S.validR o.2.2) ∧
     (∀ l o, S.selfAssign.domain l → S.selfAssign.post l o → S.validL o.2)
   | .otherGlvalue =>
     (∀ i o, S.assign.domain i → S.assign.post i o → o.2.2 ≈ i.2) ∧
     (∀ l o, S.selfAssign.domain l → S.selfAssign.post l o → o.2 ≈ l)
   | .prvalue => True)

/-- [concept.assignable]: built-in assignment of a scalar such as `int`:
`lhs` takes the value of `rhs`, which is unchanged, and the result refers to
`lhs`. -/
def scalarAssign (V : Type) : AssignSem V V where
  assign := ⟨fun _ => True, fun i o => o = (.lcopy, (i.2, i.2))⟩
  selfAssign := ⟨fun _ => True, fun l o => o = (.lcopy, l)⟩
  equalLR := Eq
  validL := fun _ => True
  validR := fun _ => True

/-- [concept.assignable]/1: built-in scalar assignment meets the semantic
requirements whatever the form of `rhs`. -/
theorem scalarAssign_models (V : Type) (RHS : QualType) :
    @AssignableFromModels V V (eqSetoid V) (eqSetoid V) RHS (scalarAssign V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i o _ h; have h : o = _ := h; rw [h]
  · intro i o _ h; have h : o = _ := h; rw [h]
  · intro i o _ h; have h : o = _ := h; rw [h]; rfl
  · split
    · exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    · refine ⟨?_, ?_⟩
      · intro i o _ h; have h : o = _ := h; rw [h]; rfl
      · intro i o _ h; have h : o = _ := h; rw [h]; rfl
    · trivial

/-- [concept.assignable]/1: `rhs` forms: `T&&` is a non-const xvalue,
`const T&` and `const T&&` are other glvalues, `T` is a prvalue. -/
example :
    let int : QualType := .unqual (.fundamental .int)
    let cint : QualType := .mk .c (.fundamental .int)
    rhsKind (.unqual (.reference .rvalue int)) = .nonConstXvalue ∧
    rhsKind (.unqual (.reference .rvalue cint)) = .otherGlvalue ∧
    rhsKind (.unqual (.reference .lvalue cint)) = .otherGlvalue ∧
    rhsKind (.unqual (.reference .lvalue int)) = .otherGlvalue ∧
    rhsKind int = .prvalue := by decide

/-! ## [concept.destructible], [concept.constructible], [concept.default.init] -/

/-- [concept.destructible]/1: `destructible<T> = is_nothrow_destructible_v<T>`:
the property of all types instances of which can be destroyed at the end of
their lifetime, or reference types. -/
def destructible (L : Lang) (T : QualType) : Bool := L.isNothrowDestructible T

/-- [concept.destructible]/2 (note), Table [tab:cpp17.destructible]: unlike
the *Cpp17Destructible* requirements, the concept forbids destructors that
are potentially throwing ([except.spec]) even if a particular invocation
does not actually throw. `potentiallyThrowing` is the destructor's exception
specification, `everThrows` whether any invocation exits via an exception. -/
structure DestructorFacts where
  potentiallyThrowing : Bool
  everThrows : Bool
  deriving Repr, DecidableEq

/-- [concept.destructible]/2 (note): the *Cpp17Destructible* requirement: no
exception is propagated. -/
def DestructorFacts.cpp17Destructible (d : DestructorFacts) : Bool := !d.everThrows

/-- [concept.destructible]/2 (note): `is_nothrow_destructible` for a type with
this destructor ([meta.unary.prop], [except.spec]). -/
def DestructorFacts.nothrowDestructible (d : DestructorFacts) : Bool := !d.potentiallyThrowing

/-- [concept.destructible]/2 (note): a `noexcept(false)` destructor that never
throws meets *Cpp17Destructible* but not `destructible`. -/
example : (DestructorFacts.mk true false).cpp17Destructible = true ∧
    (DestructorFacts.mk true false).nothrowDestructible = false := by decide

/-- [concept.constructible]/1: `constructible_from<T, Args...> = destructible<T>
&& is_constructible_v<T, Args...>`: constrains the initialization of a
variable of type `T` with the argument types `Args...`. -/
def constructibleFrom (L : Lang) (T : QualType) (Args : List QualType) : Bool :=
  destructible L T && L.isConstructible T Args

/-- [concept.default.init]/1: exposition-only `is-default-initializable<T>` is
`true` if and only if the variable definition `T t;` is well-formed for some
invented variable `t`, with access checking performed as if in a context
unrelated to `T` and considering only the validity of the immediate context
of the variable initialization. -/
def isDefaultInitializable (L : Lang) (T : QualType) : Bool :=
  L.varDefWellFormed ⟨true, true⟩ T

/-- [concept.default.init]: `default_initializable<T> = constructible_from<T> &&
requires { T{}; } && is-default-initializable<T>`. -/
def defaultInitializable (L : Lang) (T : QualType) : Bool :=
  constructibleFrom L T [] && L.braceInitValid T && isDefaultInitializable L T

/-! ## [concept.moveconstructible], [concept.copyconstructible] -/

/-- [concept.moveconstructible]: `move_constructible<T> = constructible_from<T, T>
&& convertible_to<T, T>`. -/
def moveConstructible (L : Lang) (T : QualType) : Bool :=
  constructibleFrom L T [T] && convertibleTo L T T

/-- [concept.moveconstructible]/1: semantic interpretation of the two
initializations from an rvalue `rv`. The input is the value of `rv` (equal
to that of the distinct object `u2`); the result is the value of the new
object; the final input is `rv`'s resulting state. -/
structure MoveConstructSem (V : Type) where
  /-- `T u = rv;` -/
  copyInit : Evaluation V V
  /-- `T(rv)` -/
  directInit : Evaluation V V
  /-- Valid states ([lib.types.movedfrom]). -/
  valid : V → Prop

/-- [concept.moveconstructible]/1: if `T` is an object type, `T` models
`move_constructible` only if: after `T u = rv;`, `u` is equal to `u2`;
`T(rv)` is equal to `u2`; and if `T` is not `const`, `rv`'s resulting state
is valid but unspecified, otherwise it is unchanged. -/
def MoveConstructibleModels {V : Type} [Setoid V] (T : QualType) (S : MoveConstructSem V) : Prop :=
  isObject T = true →
    (∀ rv o, S.copyInit.domain rv → S.copyInit.post rv o → o.1 ≈ rv) ∧
    (∀ rv o, S.directInit.domain rv → S.directInit.post rv o → o.1 ≈ rv) ∧
    (if isConst T then
      (∀ rv o, S.copyInit.domain rv → S.copyInit.post rv o → o.2 ≈ rv) ∧
      (∀ rv o, S.directInit.domain rv → S.directInit.post rv o → o.2 ≈ rv)
     else
      (∀ rv o, S.copyInit.domain rv → S.copyInit.post rv o → S.valid o.2) ∧
      (∀ rv o, S.directInit.domain rv → S.directInit.post rv o → S.valid o.2))

/-- [concept.copyconstructible]: `copy_constructible<T> = move_constructible<T> &&
constructible_from<T, T&> && convertible_to<T&, T> &&
constructible_from<T, const T&> && convertible_to<const T&, T> &&
constructible_from<T, const T> && convertible_to<const T, T>`. -/
def copyConstructible (L : Lang) (T : QualType) : Bool :=
  moveConstructible L T &&
  (match lrefTo T with
   | some r => constructibleFrom L T [r] && convertibleTo L r T
   | none => false) &&
  (match lrefTo (addConst T) with
   | some r => constructibleFrom L T [r] && convertibleTo L r T
   | none => false) &&
  constructibleFrom L T [addConst T] && convertibleTo L (addConst T) T

/-- [concept.copyconstructible]/1: the forms of the source `v`: an lvalue of
type `T` or `const T`, or an rvalue of type `const T`. -/
inductive CopySource where
  | lvalue
  | constLvalue
  | constRvalue
  deriving Repr, DecidableEq

/-- [concept.copyconstructible]/1: semantic interpretation of `T u = v;` and
`T(v)` for each form of `v`: input the value of `v`, result the new object,
final input the state of `v` afterwards. -/
structure CopyConstructSem (V : Type) where
  copyInit : CopySource → Evaluation V V
  directInit : CopySource → Evaluation V V

/-- [concept.copyconstructible]/1: if `T` is an object type, `T` models
`copy_constructible` only if: after `T u = v;`, `u` is equal to `v` and `v`
is not modified; and `T(v)` is equal to `v` and does not modify `v`. -/
def CopyConstructibleModels {V : Type} [Setoid V] (T : QualType) (S : CopyConstructSem V) : Prop :=
  isObject T = true → ∀ k : CopySource,
    (∀ v o, (S.copyInit k).domain v → (S.copyInit k).post v o → o.1 ≈ v ∧ o.2 ≈ v) ∧
    (∀ v o, (S.directInit k).domain v → (S.directInit k).post v o → o.1 ≈ v ∧ o.2 ≈ v)

/-- [concept.copyconstructible]/1 vs [concept.moveconstructible]/1: for a
`const` object type, initialization from a `const` rvalue that meets the
copy requirements also meets the move requirements (the source is
unchanged). -/
theorem moveModels_of_copyModels_const {V : Type} [Setoid V] (T : QualType)
    (S : CopyConstructSem V) (valid : V → Prop) (hc : isConst T = true)
    (h : CopyConstructibleModels T S) :
    MoveConstructibleModels T ⟨S.copyInit .constRvalue, S.directInit .constRvalue, valid⟩ := by
  intro ho
  have := h ho .constRvalue
  refine ⟨fun rv o hd hp => (this.1 rv o hd hp).1, fun rv o hd hp => (this.2 rv o hd hp).1, ?_⟩
  simp only [hc, ↓reduceIte]
  exact ⟨fun rv o hd hp => (this.1 rv o hd hp).2, fun rv o hd hp => (this.2 rv o hd hp).2⟩

/-- [concept.copyconstructible]: `copy_constructible` subsumes
`move_constructible`. -/
theorem moveConstructible_of_copyConstructible {L : Lang} {T : QualType}
    (h : copyConstructible L T = true) : moveConstructible L T = true := by
  unfold copyConstructible at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1

end CppStd.Concepts.Part01
