import CppStd.Core
import CppStd.LibIntro.Part01.Structure

/-!
# [conventions.general], [expos.only.entity], [type.descriptions.general],
# [enumerated.types]

Draft: `source/lib-intro.tex`.
-/

namespace CppStd.LibIntro.Part01

/-! ## [conventions.general]/1 -/

/-- A subject that the editorial conventions of [conventions] describe
([conventions.general]/1): implementation-defined types and member functions. -/
inductive ConventionSubject where
  /-- An implementation-defined type, described per [type.descriptions]. -/
  | implementationDefinedType (name : String) : ConventionSubject
  /-- A member function of a class, described per [functions.within.classes]. -/
  | memberFunction (cls name : String) : ConventionSubject
  deriving Repr, DecidableEq, Inhabited

/-- The subclause that prescribes how a subject is described. -/
def ConventionSubject.describedBy : ConventionSubject → String
  | .implementationDefinedType _ => "type.descriptions"
  | .memberFunction _ _ => "functions.within.classes"

/-- Every subject is described by one of the two subclauses named in
[conventions.general]/1, and both are labels of this unit. -/
theorem ConventionSubject.describedBy_mem (s : ConventionSubject) :
    s.describedBy ∈ ["type.descriptions", "functions.within.classes"] ∧
      s.describedBy ∈ libIntroLabels := by
  cases s with
  | implementationDefinedType n => simp only [describedBy]; decide
  | memberFunction c n => simp only [describedBy]; decide

/-! ## [expos.only.entity]: Exposition-only entities -/

/-- [expos.only.entity]/1: an entity is provided for exposition only if its
declaration is followed by a comment ending in "exposition only" (the
expansion of `\expos`). -/
def isExpositionOnly (comment : String) : Bool :=
  "exposition only".toList.isSuffixOf comment.toList

#guard isExpositionOnly "  // exposition only"
#guard !isExpositionOnly "  // freestanding"

/-- The four exposition-only entities of [expos.only.entity]/2. -/
inductive ExpositionOnlyEntity where
  | decayCopy : ExpositionOnlyEntity
  | synthThreeWay : ExpositionOnlyEntity
  | synthThreeWayResult : ExpositionOnlyEntity
  | constexprWrapperLike : ExpositionOnlyEntity
  deriving Repr, DecidableEq, Inhabited

/-! ### `decay_t` and `decay-copy` ([meta.unary.prop], minimal local form) -/

/-- `decay_t<T>` as far as [expos.only.entity]/2 and /3 need it
(owned by [meta.unary.prop]): removes cv-qualifiers and references, and
converts arrays and functions to pointers. -/
def decayType : CppType → CppType
  | .array e _ => .pointer e
  | t@(.function _ _ _ _ _ _) => .pointer (.unqual t)
  | .reference _ (.mk _ r) => decayType r
  | t => t

/-- `decay_t<T>` for a possibly cv-qualified type. -/
def decay (q : QualType) : QualType := .unqual (decayType q.ty)

/-- Decay is idempotent. -/
theorem decayType_idem : ∀ t : CppType, decayType (decayType t) = decayType t := by
  intro t
  refine CppType.rec (motive_1 := fun q => decayType (decayType q.ty) = decayType q.ty)
    (motive_3 := fun _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (fun _ _ _ _ => trivial) t
  · intro _ _ ih; exact ih
  · intro _; rfl
  · intro _ ih; rfl
  · intro _ r ih; cases r with | mk c r' => exact ih
  · intro _ _ ih; rfl
  · intro _ _ _ _ _ _ _ _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _ _ ih; rfl

theorem decay_idem (q : QualType) : decay (decay q) = decay q := by
  simp only [decay]
  exact congrArg _ (decayType_idem q.ty)

/-- Decay of an unqualified non-array, non-function, non-reference type is
the type itself. -/
theorem decay_of_plain {t : CppType} (h : ¬ t.isArray ∧ ¬ t.isFunction ∧ ¬ t.isReference) :
    decay (.unqual t) = .unqual t := by
      cases t with
  | array _ _ => exact absurd rfl h.1
  | function _ _ _ _ _ _ => exact absurd rfl h.2.1
  | reference _ _ => exact absurd rfl h.2.2
  | _ => rfl

/-- Decay ignores cv-qualifiers. -/
theorem decay_removeCV (q : QualType) (c : CV) : decay (q.addCV c) = decay q := by
  simp only [decay, QualType.addCV, QualType.ty]

/-- The decayed form of an array type is a pointer to its element. -/
theorem decay_array (e : QualType) (n : Option Nat) : decay (.unqual (.array e n)) = .unqual (.pointer e) := rfl

/-- The decayed form of a function type is a pointer to that function type. -/
theorem decay_function (t : CppType) (h : t.isFunction) : decay (.unqual t) = .unqual (.pointer (.unqual t)) := by
  cases t with
  | function _ _ _ _ _ _ => rfl
  | _ => simp [CppType.isFunction] at h

/-- The decayed form of `cv T&` is the decay of `T`. -/
theorem decay_reference (cv : CV) (r : QualType) : decay (.mk cv (.reference .lvalue r)) = decay r := by
  simp only [decay]; cases r with | mk c r' => rfl

/-- A type whose values have a decayed counterpart, with the conversion
`convertible_to<T, decay_t<T>>` that `decay-copy` requires. -/
class Decays (α : Type) where
  /-- `decay_t<α>`. -/
  decayed : Type
  /-- The conversion from a value to its decayed form. -/
  convert : α → decayed
  /-- `is_nothrow_convertible_v<α, decay_t<α>>`: whether the conversion is
  non-throwing. -/
  nothrow : Bool

/-- [expos.only.entity]/2: `decay-copy`, `constexpr decay_t<T> decay-copy(T&& v)
noexcept(is_nothrow_convertible_v<T, decay_t<T>>) { return std::forward<T>(v); }`. -/
def decayCopy [Decays α] (v : α) : Decays.decayed α := Decays.convert v

/-- Its exception specification. -/
def decayCopyNoexcept [Decays α] : Bool := Decays.nothrow (α := α)

/-- Its constraints: `convertible_to<T, decay_t<T>>` is a requirement of
the declaration, discharged here by `Decays`. -/
theorem decayCopy_convertible [Decays α] (v : α) : ∃ w : Decays.decayed α, decayCopy v = w :=
  ⟨_, rfl⟩

instance : Decays Int where
  decayed := Int
  convert := id
  nothrow := true

/-- The decayed type of `int` is `int`. -/
example : Decays.decayed Int = Int := rfl

/-- `decay-copy` of an `int` value is the value itself (no decay occurs). -/
example : decayCopy (3 : Int) = (3 : Int) := rfl

#guard decayCopyNoexcept (α := Int) = true

/-- [expos.only.entity]/3: an object `dst` is *decay-copied from* a
subexpression `src` if the type of `dst` is `decay_t<decltype((src))>` and
`dst` is copy-initialized from `src`. -/
def decayCopiedFrom (dst : QualType) (srcType : QualType)
    (copyInitialized : QualType → QualType → Prop) : Prop :=
  dst.ty = (decay srcType).ty ∧ copyInitialized dst srcType

/-- The type of `dst` is the decay of the (parenthesized) type of `src`. -/
theorem decayCopiedFrom_type {dst src : QualType} {ci : QualType → QualType → Prop}
    (h : decayCopiedFrom dst src ci) : dst.ty = (decay src).ty := h.1

/-- Decay-copying an lvalue of type `cv T` where `T` is a plain type yields
an object of type `T`. -/
theorem decayCopiedFrom_plain {t : CppType} (h : ¬ t.isArray ∧ ¬ t.isFunction ∧ ¬ t.isReference)
    (ci : QualType → QualType → Prop) (hci : ci (.unqual t) (.mk .c t)) :
    decayCopiedFrom (.unqual t) (.mk .c t) ci :=
  ⟨by simp only [decayCopiedFrom, decay, decayType, QualType.ty]; cases t with
      | array _ _ => exact absurd rfl h.1
      | function _ _ _ _ _ _ => exact absurd rfl h.2.1
      | reference _ _ => exact absurd rfl h.2.2
      | _ => rfl, hci⟩

/-! ### `synth-three-way` -/

/-- The result type of `synth-three-way`: `std::weak_ordering`
([compare.weakord]), in its minimal local form. -/
inductive WeakOrdering where
  /-- `weak_ordering::less`. -/
  | less : WeakOrdering
  /-- `weak_ordering::equivalent`. -/
  | equivalent : WeakOrdering
  /-- `weak_ordering::greater`. -/
  | greater : WeakOrdering
  deriving Repr, DecidableEq, Inhabited

/-- The operations `synth-three-way` requires: `{ t < u } -> boolean-testable`
and `{ u < t } -> boolean-testable` ([expos.only.entity]/2). -/
class SynthThreeWayOps (α β : Type) where
  /-- `t < u` for `t : α`, `u : β`. -/
  lt : α → β → Bool
  /-- `u < t` for `t : α`, `u : β`. -/
  gt : α → β → Bool

/-- [expos.only.entity]/2: `synth-three-way(t, u)`: if `t < u`, `less`; else
if `u < t`, `greater`; else `equivalent`. (When `T` and `U` are
`three_way_comparable_with`, the result is `t <=> u`, which the library
requires to agree with these comparisons.) -/
def synthThreeWay [Ops : SynthThreeWayOps α β] (t : α) (u : β) : WeakOrdering :=
  if Ops.lt t u then .less else if Ops.gt t u then .greater else .equivalent

/-- [expos.only.entity]/2: `synth-three-way-result<T, U>` is the type of
`synth-three-way(declval<T&>(), declval<U&>())`. -/
def synthThreeWayResult (α β : Type) [SynthThreeWayOps α β] : Type := WeakOrdering

/-- `synth-three-way` yields `less` exactly when `t < u`. -/
theorem synthThreeWay_eq_less [Ops : SynthThreeWayOps α β] {t : α} {u : β} :
    synthThreeWay t u = .less ↔ Ops.lt t u = true := by
      cases h1 : Ops.lt t u <;> cases h2 : Ops.gt t u <;> simp [synthThreeWay, h1, h2]

/-- `synth-three-way` yields `equivalent` exactly when neither `t < u` nor
`u < t`. -/
theorem synthThreeWay_eq_equivalent [Ops : SynthThreeWayOps α β] {t : α} {u : β} :
    synthThreeWay t u = .equivalent ↔ Ops.lt t u = false ∧ Ops.gt t u = false := by
      cases h1 : Ops.lt t u <;> cases h2 : Ops.gt t u <;> simp [synthThreeWay, h1, h2]

/-- `synth-three-way` yields `greater` exactly when `t < u` is false and
`u < t` holds. -/
theorem synthThreeWay_eq_greater [Ops : SynthThreeWayOps α β] {t : α} {u : β} :
    synthThreeWay t u = .greater ↔ Ops.lt t u = false ∧ Ops.gt t u = true := by
      cases h1 : Ops.lt t u <;> cases h2 : Ops.gt t u <;> simp [synthThreeWay, h1, h2]

/-- For a homogeneous type with consistent comparisons, `synth-three-way` is
antisymmetric: `t` is greater than `u` exactly when `u` is less than `t`. -/
theorem synthThreeWay_swap [Ops : SynthThreeWayOps α α] (h : ∀ a b, Ops.gt a b = Ops.lt b a)
    (hasym : ∀ a b, Ops.lt a b = true → Ops.lt b a = false)
    (t u : α) : synthThreeWay t u = .greater ↔ synthThreeWay u t = .less := by
      simp only [synthThreeWay_eq_greater, synthThreeWay_eq_less, h]
      cases h1 : Ops.lt t u with
      | true => rw [hasym t u h1]; simp
      | false => cases h2 : Ops.lt u t <;> simp

/-- For a homogeneous type with consistent comparisons, `synth-three-way` is
reflexive in the sense that an element equivalent to itself yields
`equivalent` only when the comparisons are both false. -/
theorem synthThreeWay_self [Ops : SynthThreeWayOps α α] (h : ∀ a b, Ops.gt a b = Ops.lt b a)
    (t : α) (hlt : Ops.lt t t = false) : synthThreeWay t t = .equivalent := by
      simp [synthThreeWay, hlt, h]

/-- Example: integers with their usual order. -/
instance : SynthThreeWayOps Int Int where
  lt := fun a b => decide (a < b)
  gt := fun a b => decide (b < a)

#guard synthThreeWay (1 : Int) (2 : Int) = .less
#guard synthThreeWay (2 : Int) (1 : Int) = .greater
#guard synthThreeWay (2 : Int) (2 : Int) = .equivalent
/-- The result type of `synth-three-way` on `int` is `weak_ordering`. -/
example : synthThreeWayResult Int Int = WeakOrdering := rfl

/-! ### `constexpr-wrapper-like` -/

/-- [expos.only.entity]/2: the exposition-only concept
`constexpr-wrapper-like`:
`convertible_to<T, decltype(T::value)> && equality_comparable_with<T, decltype(T::value)>
&& bool_constant<T() == T::value>::value && bool_constant<static_cast<decltype(T::value)>(T()) == T::value>::value`. -/
structure ConstexprWrapperLike (T V : Type) where
  /-- `T::value`. -/
  value : V
  /-- `T()` — a default-constructed `T`. -/
  default : T
  /-- The conversion `static_cast<decltype(T::value)>` (`convertible_to<T, decltype(T::value)>`). -/
  convert : T → V
  /-- `equality_comparable_with<T, decltype(T::value)>`: comparison of a `T` with a `V`. -/
  eqTV : T → V → Bool
  /-- Equality on `decltype(T::value)`. -/
  eqVV : V → V → Bool
  /-- `bool_constant<T() == T::value>::value` is `true`. -/
  default_eq : eqTV default value = true
  /-- `bool_constant<static_cast<decltype(T::value)>(T()) == T::value>::value` is `true`. -/
  cast_eq : eqVV (convert default) value = true

/-- Example (in the spirit of [expos.only.entity]/2): a wrapper of an integer
constant is `constexpr-wrapper-like`. -/
structure IntWrapper where
  n : Int

def intWrapperLike : ConstexprWrapperLike IntWrapper Int where
  value := 42
  default := ⟨42⟩
  convert := fun w => w.n
  eqTV := fun w v => w.n == v
  eqVV := fun a b => a == b
  default_eq := rfl
  cast_eq := rfl

/-- A `constexpr-wrapper-like` type's default object compares equal to its
value both directly and after conversion (the two `bool_constant` conditions). -/
theorem ConstexprWrapperLike.default_equals_value (W : ConstexprWrapperLike T V) :
    W.eqTV W.default W.value = true ∧ W.eqVV (W.convert W.default) W.value = true :=
  ⟨W.default_eq, W.cast_eq⟩

/-! ## [type.descriptions.general] -/

/-- [type.descriptions.general]/1, [structure.requirements]/6: names used in
library Clauses to describe the types a C++ program may supply as template
arguments, referenced by name, by the Requirements subclause introducing them. -/
def templateArgumentRequirementNames : List (String × List String) :=
  [("utility.requirements", ["EqualityComparable", "LessThanComparable", "CopyConstructible"]),
   ("iterator.requirements", ["InputIterator", "ForwardIterator"])]

/-- The names are used to describe types supplied as template arguments. -/
def isTemplateArgumentRequirementName (n : String) : Bool :=
  templateArgumentRequirementNames.any (fun p => p.2.contains n)

#guard isTemplateArgumentRequirementName "InputIterator"
#guard !isTemplateArgumentRequirementName "vector"

/-- [type.descriptions.general]/2: an implementation-defined type of
[input.output] is based on another type with added constraints. -/
structure BasedType where
  /-- The type it is based on. -/
  base : QualType
  /-- The constraints added to the base. -/
  addedConstraints : List (QualType → Prop)
  deriving Inhabited

/-- A type meets the description of a based type if it is the base and
satisfies every added constraint. -/
def BasedType.meets (b : BasedType) (t : QualType) : Prop :=
  t = b.base ∧ ∀ c ∈ b.addedConstraints, c t

theorem BasedType.meets_base {b : BasedType} {t : QualType} (h : b.meets t) : t = b.base := h.1

/-! ## [enumerated.types] -/

/-- [enumerated.types]/1: each enumerated type may be implemented as an
enumeration, or as a synonym for an enumeration (such as an integer type
with constant integer values, [basic.fundamental]). -/
inductive EnumeratedRepresentation where
  /-- An enumeration. -/
  | enumeration : EnumeratedRepresentation
  /-- A synonym for an enumeration: the given integer type with constant
  integer values. -/
  | synonymForEnumeration (underlying : Fundamental) : EnumeratedRepresentation
  deriving Repr, DecidableEq, Inhabited

/-- [enumerated.types]/2–3: an enumerated type `enum enumerated { V0, V1, ... }`
with its *enumerated elements* `C0, C1, ...`; all such elements have
distinct values. -/
structure EnumeratedType where
  /-- The enumerated elements `C_i` with their values `V_i`. -/
  elements : List (String × Nat)
  /-- Distinct values: no two elements have the same value. -/
  distinct : List.Pairwise (fun a b => a.2 ≠ b.2) elements
  /-- How the type is implemented. -/
  representation : EnumeratedRepresentation := .enumeration

instance : Inhabited EnumeratedType := ⟨⟨[], List.Pairwise.nil, .enumeration⟩⟩

/-- The value `V_i` of the enumerated element with the given name, if any. -/
def EnumeratedType.value? (e : EnumeratedType) (name : String) : Option Nat :=
  (e.elements.lookup name)

/-- In a list whose members have pairwise distinct second components, two
distinct members have distinct second components. -/
theorem List.pairwise_ne_values {l : List (String × Nat)}
    (h : List.Pairwise (fun a b => a.2 ≠ b.2) l) {a b : String × Nat}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : a.2 ≠ b.2 := by
      induction l generalizing a b with
  | nil => cases ha
  | cons x l' ih =>
    rw [List.pairwise_cons] at h
    cases ha with
    | head => cases hb with
      | head => exact absurd rfl hne
      | tail _ hb' => exact h.1 b hb'
    | tail _ ha' => cases hb with
      | head => intro hv; exact h.1 a ha' hv.symm
      | tail _ hb' => exact ih h.2 ha' hb' hne

/-- Two distinct enumerated elements have distinct values. -/
theorem EnumeratedType.ne_of_ne {e : EnumeratedType} {a b : String × Nat}
    (ha : a ∈ e.elements) (hb : b ∈ e.elements) (hne : a ≠ b) : a.2 ≠ b.2 :=
  List.pairwise_ne_values e.distinct ha hb hne

/-- An enumerated element is uniquely determined by its value. -/
theorem EnumeratedType.eq_of_value_eq {e : EnumeratedType} {a b : String × Nat}
    (ha : a ∈ e.elements) (hb : b ∈ e.elements) (h : a.2 = b.2) : a = b := by
      refine Classical.byContradiction fun hne => ?_
      exact e.ne_of_ne ha hb hne h

/-- The second components of a pairwise-distinct list are distinct. -/
theorem List.nodup_map_snd {l : List (String × Nat)}
    (h : List.Pairwise (fun a b => a.2 ≠ b.2) l) : (l.map (·.2)).Nodup := by
      induction l with
  | nil => simp
  | cons x l' ih =>
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      have := List.mem_map.mp hmem
      obtain ⟨b, hb, hbx⟩ := this
      exact h.1 b hb hbx.symm
    · exact ih h.2

/-- The values of the elements of an enumerated type are pairwise distinct. -/
theorem EnumeratedType.values_nodup (e : EnumeratedType) : (e.elements.map (·.2)).Nodup :=
  List.nodup_map_snd e.distinct

/-- Example of [enumerated.types]/2: a three-element enumerated type. -/
def ioState : EnumeratedType where
  elements := [("goodbit", 0), ("eofbit", 1), ("failbit", 2)]
  distinct := by decide

#guard ioState.value? "failbit" = some 2
#guard ioState.value? "badbit" = none

end CppStd.LibIntro.Part01
