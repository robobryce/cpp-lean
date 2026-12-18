import CppStd.Concepts.Part01.Compare
import CppStd.Concepts.Part01.Callable
import CppStd.Concepts.Part01.Toy

/-!
# Scope paragraphs of this Clause

The paragraphs that say what a subclause (or the whole Clause) is about, and
the notes that point at a mechanism, each have content that a data table, a
predicate or a theorem can state:

* [concepts.general]/1: the two uses and the purpose of this Clause's concepts
  (validation of template arguments, dispatch on properties of types, a
  foundation for equational reasoning).
* [concepts.lang.general]/1: the three kinds of language feature the
  language-related concepts correspond to, and which concept is of which kind.
* [concept.commonref]/3, [concept.common]/3: the class templates the behavior
  of `common_reference_with` / `common_with` is computed from, and how a user
  specialization of them changes what the concepts are satisfied by.
* [concept.assignable]/2: assignment need not be a total function; an
  assignment that modifies its right operand forces that operand out of the
  domain of `=`.
* [concepts.compare.general]/1: the comparison concepts relate values of
  possibly differing object types.
* [concepts.callable.general]/1: the callable concepts describe requirements on
  callable types and their arguments.
-/

namespace CppStd.Concepts.Part01
open CppStd

/-- Test data for the checks of this file: `const int&` in the toy program. -/
def ci : QualType := Toy.lref (Toy.const Toy.int)

/-! ## [concepts.general]/1: validation, dispatch, equational reasoning -/

/-- [concepts.general]/1: the two uses a program may put this Clause's concepts
to. -/
inductive ConceptUse where
  /-- Compile-time validation of template arguments. -/
  | validate
  /-- Function dispatch based on properties of types. -/
  | dispatch
  deriving Repr, DecidableEq, Inhabited

/-- [concepts.general]/1, [temp.constr]: validation. A concept used as a
constraint on a template's arguments must be satisfied by the arguments of any
use; otherwise the use is ill-formed. -/
def constraintConformance (satisfied : Bool) : Conformance :=
  if satisfied then .wellFormed else .illFormed

/-- [concepts.general]/1: an overload whose declaration is constrained by a
predicate on the template arguments (a concept, or a disjunction of concepts,
as far as dispatch is concerned). -/
structure ConstrainedOverload (Args : Type) where
  name : String
  satisfied : Lang → Args → Bool

/-- [concepts.general]/1: dispatch. The *viable* overloads are those whose
constraint the argument types satisfy ([over.match]); the call is unambiguous
exactly when exactly one overload is viable, and that overload is selected. -/
def viable (L : Lang) (os : List (ConstrainedOverload Args)) (a : Args) :
    List (ConstrainedOverload Args) := os.filter fun o => o.satisfied L a

/-- [concepts.general]/1: the overload selected by dispatch on the properties
of the argument types `a`, if the call is unambiguous. -/
def selected (L : Lang) (os : List (ConstrainedOverload Args)) (a : Args) :
    Option (ConstrainedOverload Args) :=
  match viable L os a with
  | [o] => some o
  | _ => none

/-- [concepts.general]/1: two overloads constrained by a predicate on the
types and by its negation, the usual shape of dispatch "based on properties of
types" (e.g. a `copy` algorithm constrained by `forwarding-range` versus not). -/
def complementaryOverloads (c : Lang → Args → Bool) : List (ConstrainedOverload Args) :=
  [{ name := "f", satisfied := c }, { name := "g", satisfied := fun L a => !c L a }]

/-- [concepts.general]/1: a predicate and its negation partition the argument
space: exactly one of the two overloads is viable, `f` when the property holds
and `g` otherwise, so the call always dispatches. -/
theorem complementaryOverloads_dispatch (c : Lang → Args → Bool) (L : Lang) (a : Args) :
    (viable L (complementaryOverloads c) a).map (·.name) = [if c L a then "f" else "g"] := by
  cases h : c L a <;> simp [viable, complementaryOverloads, h]

/-- [concepts.general]/1: consequently the call always selects exactly one
overload: `f` when the property holds, `g` otherwise. -/
theorem complementaryOverloads_selected (c : Lang → Args → Bool) (L : Lang) (a : Args) :
    (selected L (complementaryOverloads c) a).map (·.name) = some (if c L a then "f" else "g") := by
  cases h : c L a <;> simp [selected, viable, complementaryOverloads, h]

/-- [concepts.general]/1: validation and dispatch on the toy program: a
constraint `common_reference_with<int, const int&>` is satisfied, so a use
constrained by it is well-formed, while `common_reference_with<int, S>` is not. -/
example : constraintConformance (commonReferenceWith toyLang Toy.int ci) = .wellFormed ∧
    constraintConformance (commonReferenceWith toyLang Toy.int Toy.S) = .illFormed := by decide

/-- [concepts.general]/1: "establish a foundation for equational reasoning in
programs": an *equational statement* is one that derives an equality of outputs
from an equality of inputs. -/
def EquationalStatement {In Out : Type} [Setoid In] [Setoid Out] (f : In → Out) : Prop :=
  ∀ i₁ i₂ : In, i₁ ≈ i₂ → f i₁ ≈ f i₂

/-- [concepts.general]/1: an equality-preserving, well-defined expression
supports equational reasoning: for equal inputs, every output of one
evaluation is matched by an equal output of the other. -/
theorem equalInputs_equalOutputs {In Res : Type} [Setoid In] [Setoid Res]
    (e : Evaluation In Res) (hw : e.WellDefined) (he : e.EqualityPreserving)
    (i₁ i₂ : In) (h : i₁ ≈ i₂) (hd₁ : e.domain i₁) (hd₂ : e.domain i₂) (o₁ : Res × In)
    (hpost₁ : e.post i₁ o₁) :
    ∃ o₂, e.post i₂ o₂ ∧ o₁.1 ≈ o₂.1 ∧ o₁.2 ≈ o₂.2 := by
  obtain ⟨o₂, hpost₂⟩ := hw i₂ hd₂
  exact ⟨o₂, hpost₂, he i₁ i₂ hd₁ hd₂ h o₁ o₂ hpost₁ hpost₂⟩

/-- [concepts.general]/1: the semantic requirement of `common_reference_with`
and of `common_with` ([concept.commonref]/2, [concept.common]/2) is
equational in both directions: the conversion `C(t)` is an equational statement
(equal objects convert to equal results), and its converse lets generic code
reason back from `C(t1) == C(t2)` to `t1 == t2`. -/
theorem conversionsReflectEquality_equational {VT VU VC : Type} [Setoid VT] [Setoid VU] [Setoid VC]
    {cT : VT → VC} {cU : VU → VC} (h : ConversionsReflectEquality cT cU) :
    EquationalStatement cT ∧ EquationalStatement cU ∧
      ∀ t₁ t₂ : VT, cT t₁ ≈ cT t₂ → t₁ ≈ t₂ := by
  refine ⟨fun i₁ i₂ hi => (h.1 i₁ i₂).2 hi, fun i₁ i₂ hi => (h.2 i₁ i₂).2 hi, fun _ _ hi => (h.1 _ _).1 hi⟩

/-- [concepts.general]/1, [concept.commonref]/2: so modeling
`common_reference_with<T, U>` is a purely equational requirement. -/
example : ∀ {VT VU VC : Type} [Setoid VT] [Setoid VU] [Setoid VC] {cT : VT → VC} {cU : VU → VC},
    @CommonReferenceWithModels VT VU VC _ _ _ cT cU → EquationalStatement cT :=
  fun h => (conversionsReflectEquality_equational h).1

/-- [concepts.general]/1, [concepts.lang.general]/1, [concepts.callable.general]/1:
the classification of this Clause's concepts by subclause: every concept of
the synopsis [concepts.syn] is a language-related concept, a comparison
concept, an object concept or a callable concept. -/
inductive ConceptGroup where
  /-- [concepts.lang]: core language concepts. -/
  | lang
  /-- [concepts.compare]: comparison concepts. -/
  | compare
  /-- [concepts.object]: object concepts. -/
  | object
  /-- [concepts.callable]: callable concepts. -/
  | callable
  deriving Repr, DecidableEq

/-- [concepts.syn]: the group under which the synopsis declares each name
(the `// [concepts.lang]`, `// [concepts.compare]`, ... section comments). -/
def conceptGroup (name : String) : Option ConceptGroup :=
  if name ∈ ["same_as", "derived_from", "convertible_to", "common_reference_with", "common_with",
      "integral", "signed_integral", "unsigned_integral", "floating_point", "assignable_from",
      "swap", "swappable", "swappable_with", "destructible", "constructible_from",
      "default_initializable", "move_constructible", "copy_constructible"] then some .lang
  else if name ∈ ["equality_comparable", "equality_comparable_with", "totally_ordered",
      "totally_ordered_with"] then some .compare
  else if name ∈ ["movable", "copyable", "semiregular", "regular"] then some .object
  else if name ∈ ["invocable", "regular_invocable", "predicate", "relation",
      "equivalence_relation", "strict_weak_order"] then some .callable
  else none

/-! ## [concepts.lang.general]/1: what the language-related concepts express -/

/-- [concepts.lang.general]/1: the kinds of language feature the concepts of
[concepts.lang] correspond to: they "express relationships between types, type
classifications, and fundamental type properties". -/
inductive LangFeature where
  /-- A relationship between two types (`same_as`, `derived_from`, ...). -/
  | typeRelation
  /-- A type classification (`integral`, `signed_integral`, ...). -/
  | typeClassification
  /-- A fundamental type property: what can be done with values of a type
  (assign, swap, destroy, construct, default-initialize, move/copy-construct). -/
  | typeProperty
  deriving Repr, DecidableEq, Inhabited

/-- [concepts.lang.general]/1: the feature each language-related concept of
the synopsis expresses. -/
def langFeature (name : String) : Option LangFeature :=
  if name ∈ ["same_as", "derived_from", "convertible_to", "common_reference_with", "common_with"] then
    some .typeRelation
  else if name ∈ ["integral", "signed_integral", "unsigned_integral", "floating_point"] then
    some .typeClassification
  else if name ∈ ["assignable_from", "swap", "swappable", "swappable_with", "destructible",
      "constructible_from", "default_initializable", "move_constructible", "copy_constructible"] then
    some .typeProperty
  else none

/-- [concepts.lang.general]/1: every language-related concept of the synopsis
expresses exactly one of the three kinds of language feature, and each kind is
expressed: 5 relationships, 4 classifications and 9 type properties (the
`ranges::swap` customization point object is a type property). -/
example : (synopsis.filter (fun e => conceptGroup e.name == some .lang)).all
      (fun e => (langFeature e.name).isSome) = true ∧
    (synopsis.filter (fun e => langFeature e.name == some .typeRelation)).length = 5 ∧
    (synopsis.filter (fun e => langFeature e.name == some .typeClassification)).length = 4 ∧
    (synopsis.filter (fun e => langFeature e.name == some .typeProperty)).length = 9 := by
  decide

/-- [concepts.lang.general]/1: the language-related concepts are exactly the
entries of the synopsis classified `lang`, and `langFeature` classifies no
entry outside that group. -/
example : ∀ e ∈ synopsis,
    (langFeature e.name).isSome = (conceptGroup e.name == some .lang) := by
  decide

/-! ## [concept.commonref]/3, [concept.common]/3: customization -/

/-- [concept.commonref]/3, [meta.trans.other]: the user-provided half of
`common_reference_t<T, U>`: the class template `basic_common_reference<T, U,
TQual, UQual>`, whose specializations map a pair of cv-unqualified types, as a
function of the two cv-qualifiers `TQual`, `UQual` applied to them, to a type
(a *type-alias*). `none` when no user specialization applies (the primary
template has no member and makes `common_reference_t` ill-formed unless the
built-in candidates of [meta.trans.other] succeed). -/
structure BasicCommonReference where
  /-- A user specialization `basic_common_reference<remove_cvref_t<T>,
  remove_cvref_t<U>, TQual, UQual>::type`, if present. -/
  basic : QualType → QualType → CV → CV → Option QualType

/-- [concept.commonref]/3, [meta.trans.other]: the `common_reference_t`
oracle as the concept sees it: a user `basic_common_reference` specialization
takes precedence; otherwise the built-in candidates (the `S2`/`S3`-style
candidates of [meta.trans.other], here the program's own oracle) decide. -/
def Lang.commonReferenceOf (_L : Lang) (b : BasicCommonReference)
    (builtIn : QualType → QualType → Option QualType) : QualType → QualType → Option QualType :=
  fun T U =>
    match b.basic (removeCVRef T) (removeCVRef U) T.cv U.cv with
    | some C => some C
    | none => builtIn T U

/-- [concept.commonref]/3: the program obtained from `L` by installing a
`common_reference_t` computed from the user's `basic_common_reference`
specializations. -/
def Lang.withBasicCommonReference (L : Lang) (b : BasicCommonReference)
    (builtIn : QualType → QualType → Option QualType) : Lang :=
  { L with commonReference := L.commonReferenceOf b builtIn }

/-- [concept.commonref]/3: `common_reference_with` is a function of the
program's `common_reference_t` oracle (and of the conversion oracle
`convertible_to` is built from): two programs that agree on these agree on what
the concept is satisfied by, so a user's `basic_common_reference` specializations
act on the concept only through `common_reference_t`. -/
theorem commonReferenceWith_congr (L L' : Lang) (T U : QualType)
    (h : ∀ a b, L.commonReference a b = L'.commonReference a b)
    (hc : ∀ a b, L.isConvertible a b = L'.isConvertible a b)
    (hs : ∀ d e, L.staticCastValid d e = L'.staticCastValid d e) :
    commonReferenceWith L T U = commonReferenceWith L' T U := by
  simp only [commonReferenceWith, h, convertibleTo, hc, hs]

/-- [concept.commonref]/3: customizing `common_reference_t` through
`basic_common_reference` changes what `common_reference_with` is satisfied by.
In the toy program `int` and `const int&` share the common reference type
`int`; a user specialization of `basic_common_reference<int, int>` yielding
`void` (instead of the built-in candidate) leaves
`common_reference_with<int, const int&>` unsatisfied, since neither type
converts to `void`. -/
example : toyLang.commonReference Toy.int ci = some Toy.int ∧
    commonReferenceWith toyLang Toy.int ci = true ∧
    (toyLang.withBasicCommonReference
      ⟨fun a b _ _ => if a = Toy.int && b = Toy.int then some Toy.void else none⟩
      (fun _ _ => none)).commonReference Toy.int ci = some Toy.void ∧
    commonReferenceWith (toyLang.withBasicCommonReference
      ⟨fun a b _ _ => if a = Toy.int && b = Toy.int then some Toy.void else none⟩
      (fun _ _ => none)) Toy.int ci = false := by
  decide

/-- [concept.commonref]/3: a user specialization takes precedence over the
built-in candidates only when it is present: with the same `Lang`, the oracle
`commonReferenceOf` returns the user's type for `T, U` and the built-in result
for every other pair. -/
theorem commonReferenceOf_userSpec (L : Lang) (b : BasicCommonReference)
    (builtIn : QualType → QualType → Option QualType) (T U : QualType)
    (C : QualType) (h : BasicCommonReference.basic b (removeCVRef T) (removeCVRef U) T.cv U.cv = some C) :
    L.commonReferenceOf b builtIn T U = some C := by
  simp only [Lang.commonReferenceOf, h]

/-- [concept.commonref]/3: without a user specialization the oracle is the
built-in one. -/
theorem commonReferenceOf_noUserSpec (L : Lang) (b : BasicCommonReference)
    (hb : ∀ x y c d, BasicCommonReference.basic b x y c d = none) (builtIn : QualType → QualType → Option QualType) :
    L.commonReferenceOf b builtIn = builtIn := by
  funext T U
  simp only [Lang.commonReferenceOf, hb]

/-- [concept.common]/3: the user-provided half of `common_type_t<T, U>`: the
class template `common_type<T, U>` is a *transformation trait* ([meta.trans])
whose specializations for a pair of cv-unqualified types have a member `type`. -/
structure CommonTypeSpecialization where
  /-- A user specialization `common_type<remove_cvref_t<T>, remove_cvref_t<U>>::type`,
  if present. -/
  userSpec : QualType → QualType → Option QualType

/-- [concept.common]/3, [meta.trans.other]: the `common_type_t` oracle as the
concept sees it: a user `common_type` specialization takes precedence over the
built-in candidates. -/
def Lang.commonTypeOf (_L : Lang) (u : CommonTypeSpecialization)
    (builtIn : QualType → QualType → Option QualType) : QualType → QualType → Option QualType :=
  fun T U =>
    match u.userSpec (removeCVRef T) (removeCVRef U) with
    | some C => some C
    | none => builtIn T U

/-- [concept.common]/3: the program obtained from `L` by installing a
`common_type_t` computed from the user's `common_type` specializations. -/
def Lang.withCommonType (L : Lang) (u : CommonTypeSpecialization)
    (builtIn : QualType → QualType → Option QualType) : Lang :=
  { L with commonType := L.commonTypeOf u builtIn }

/-- [concept.common]/3: `common_with` is a function of the program's
`common_type_t` and `common_reference_t` oracles (and of the conversion oracle
`convertible_to` is built from): a user's `common_type` specializations act on
the concept only through `common_type_t`. -/
theorem commonWith_congr (L L' : Lang) (T U : QualType)
    (h : ∀ a b, L.commonType a b = L'.commonType a b)
    (hcr : ∀ a b, L.commonReference a b = L'.commonReference a b)
    (hc : ∀ a b, L.isConvertible a b = L'.isConvertible a b)
    (hs : ∀ d e, L.staticCastValid d e = L'.staticCastValid d e) :
    commonWith L T U = commonWith L' T U := by
  simp only [commonWith, ShareCommonType, h, hcr, hs, commonReferenceWith_congr L L' _ _ hcr hc hs]

/-- [concept.common]/3: installing a user `common_type` specialization
changes what `common_with` is satisfied by: `int` and `const int&` share the
common type `int` in the toy program; a user specialization of
`common_type<int, int>` yielding `void` makes the `static_cast`s to
`common_type_t<int, const int&>` invalid and leaves `common_with<int, const int&>`
unsatisfied. -/
example : toyLang.commonType Toy.int ci = some Toy.int ∧
    commonWith toyLang Toy.int ci = true ∧
    (toyLang.withCommonType
      ⟨fun a b => if a = Toy.int && b = Toy.int then some Toy.void else none⟩
      (fun _ _ => none)).commonType Toy.int ci = some Toy.void ∧
    commonWith (toyLang.withCommonType
      ⟨fun a b => if a = Toy.int && b = Toy.int then some Toy.void else none⟩
      (fun _ _ => none)) Toy.int ci = false := by
  decide

/-- [concept.common]/3: a user specialization takes precedence over the
built-in candidates only when it is present. -/
theorem commonTypeOf_userSpec (L : Lang) (u : CommonTypeSpecialization)
    (builtIn : QualType → QualType → Option QualType) (T U C : QualType)
    (h : u.userSpec (removeCVRef T) (removeCVRef U) = some C) :
    L.commonTypeOf u builtIn T U = some C := by
  simp only [Lang.commonTypeOf, h]

/-- [concept.common]/3: without a user specialization the oracle is the
built-in one. -/
theorem commonTypeOf_noUserSpec (L : Lang) (u : CommonTypeSpecialization)
    (hu : ∀ a b, CommonTypeSpecialization.userSpec u a b = none) (builtIn : QualType → QualType → Option QualType) :
    L.commonTypeOf u builtIn = builtIn := by
  funext T U
  simp only [Lang.commonTypeOf, hu]

/-! ## [concept.assignable]/2: assignment need not be a total function -/

/-- [concept.assignable]/2, [structure.requirements]: an assignment operation
is *total* when `lhs = rhs` is well-defined for every pair of operand values.
The concept does not require totality: its semantic requirements are quantified
over the domain of the operation. -/
def AssignSem.TotalDomain {VL VR : Type} (S : AssignSem VL VR) : Prop :=
  ∀ i : VL × VR, S.assign.domain i

/-- [concept.assignable]/2: built-in scalar assignment restricted to the
pairs whose right value satisfies `p`: an `operator=` that is not total. -/
def restrictedScalarAssign {V : Type} (p : V → Prop) : AssignSem V V where
  assign := ⟨fun i => p i.2, fun i o => p i.2 ∧ o = (.lcopy, (i.2, i.2))⟩
  selfAssign := ⟨fun _ => True, fun l o => o = (.lcopy, l)⟩
  equalLR := Eq
  validL := fun _ => True
  validR := fun _ => True

/-- [concept.assignable]/2: the restricted scalar assignment models
`assignable_from<LHS, RHS>` for every form of `rhs` whatever `p` is: the
concept's semantic requirements are all quantified over the domain of `=`, so
`=` need not be total. -/
theorem restrictedScalarAssign_models (V : Type) (RHS : QualType) (p : V → Prop) :
    @AssignableFromModels V V (eqSetoid V) (eqSetoid V) RHS (restrictedScalarAssign p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i o _ h; have h : o = _ := h.2; rw [h]
  · intro i o _ h; have h : o = _ := h; rw [h]
  · intro i o _ h; have h : o = _ := h.2; rw [h]; rfl
  · split
    · exact ⟨fun _ _ _ h => h.2 ▸ trivial, fun _ _ _ _ => trivial⟩
    · refine ⟨?_, ?_⟩
      · intro i o _ h; have h : o = _ := h.2; rw [h]; rfl
      · intro i o _ h; have h : o = _ := h; rw [h]; rfl
    · trivial

/-- [concepts.assignable]/2: ... and when `p` excludes some value the operation
is not total: `assignable_from` does not require assignment to be a total
function. -/
theorem restrictedScalarAssign_notTotal (V : Type) (p : V → Prop) (x : V) (hx : ¬ p x) :
    ¬ (restrictedScalarAssign p).TotalDomain := by
  intro h
  have := h (x, x)
  exact hx this

/-- [concept.assignable]/2: a concrete non-total case: an `operator=` that is
well-defined only for right operands of value `0` is still a model of
`assignable_from` for every `rhs`. -/
example : @AssignableFromModels Int Int (eqSetoid _) (eqSetoid _)
    (Toy.lref (Toy.const Toy.int)) (restrictedScalarAssign fun v => v = 0) :=
  restrictedScalarAssign_models Int _ (fun v => v = 0)

example : ¬ (restrictedScalarAssign (fun v : Int => v = 0)).TotalDomain :=
  restrictedScalarAssign_notTotal _ _ 1 (by decide)

/-- [concept.assignable]/2: `assign` *modifies its right operand* at input `i`
when some output leaves the right operand's object with a different value. -/
def AssignSem.ModifiesRight {VL VR : Type} [Setoid VR] (S : AssignSem VL VR) (i : VL × VR) : Prop :=
  ∃ o, S.assign.post i o ∧ ¬ o.2.2 ≈ i.2

/-- [concept.assignable]/2, with [concept.assignable]/1: if assignment to an
object `x` can result in a modification of some other object `y` (the right
operand), then `x = y` is not in the domain of `=`: for a glvalue `rhs` that
is not a non-const xvalue, modeling `assignable_from` requires the object to
which `rhs` refers to be unmodified on the domain, so every input at which
`assign` modifies its right operand lies outside the domain. -/
theorem modifiesRight_outsideDomain {VL VR : Type} [Setoid VL] [Setoid VR]
    {S : AssignSem VL VR} {RHS : QualType} (hR : rhsKind RHS = .otherGlvalue)
    (h : AssignableFromModels RHS S) :
    ∀ i, S.assign.domain i → ¬ S.ModifiesRight i := by
  unfold AssignableFromModels at h
  rw [hR] at h
  intro i hdom ⟨o, hpost, hne⟩
  exact hne (h.2.2.2.1 i o hdom hpost)

/-- [concept.assignable]/2: a type `X` whose `operator=(const X&)` records on
its right operand that it was assigned from (value = `(v, assignedFrom)`):
`x = r` sets `x.v` to `r.v` and `r.assignedFrom` to `true`. -/
def flagAssignWith (d : (Bool × Bool) × (Bool × Bool) → Prop) :
    AssignSem (Bool × Bool) (Bool × Bool) where
  assign := ⟨d, fun i o => o = (.lcopy, ((i.2.1, i.1.2), (i.2.1, true)))⟩
  selfAssign := ⟨fun _ => False, fun _ _ => False⟩
  equalLR := fun l r => l.1 = r.1
  validL := fun _ => True
  validR := fun _ => True

/-- [concepts.assignable]/2: for a prvalue `rhs` (no object to modify) the type
models `assignable_from`; for an lvalue `rhs` (`X&`, `const X&`) it models the
concept exactly on domains that exclude every pair whose right operand has not
yet been assigned from: `x = y` is not in the domain of `=`. -/
theorem flagAssignWith_models_iff (d) (hR : rhsKind RHS = .otherGlvalue) :
    @AssignableFromModels _ _ (eqSetoid _) (eqSetoid _) RHS (flagAssignWith d) ↔
      ∀ i : (Bool × Bool) × (Bool × Bool), d i → i.2.2 = true := by
  unfold AssignableFromModels
  rw [hR]
  dsimp only
  constructor
  · intro h i hi
    have h2 := h.2.2.2.1 i (.lcopy, ((i.2.1, i.1.2), (i.2.1, true))) hi (by simp [flagAssignWith])
    exact (congrArg Prod.snd h2).symm
  · intro hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i o _ hpost; have h : o = _ := hpost; rw [h]
    · intro _ o hl _; exact absurd hl (by simp [flagAssignWith])
    · intro i o _ hpost; have h : o = _ := hpost; rw [h]; rfl
    · refine ⟨fun i o hi hpost => ?_, fun l o hl _ => absurd hl (by simp [flagAssignWith])⟩
      have h : o = (.lcopy, ((i.2.1, i.1.2), (i.2.1, true))) := hpost
      rw [h]
      have h2 : i.2 = (i.2.1, true) := by
        rw [show i.2 = (i.2.1, i.2.2) from rfl, hd i hi]
      exact h2 ▸ @Setoid.refl (Bool × Bool) (eqSetoid _) _

/-- [concept.assignable]/2: for a prvalue `rhs` (no object to which it refers)
the same type models `assignable_from<X&, X>` on the whole plane: nothing is
required of a right operand that is not a glvalue. -/
example : @AssignableFromModels _ _ (eqSetoid _) (eqSetoid _)
    (.unqual (.class_ ⟨4⟩)) (flagAssignWith fun _ => True) := by
  unfold AssignableFromModels
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i o _ h; have h : o = _ := h; rw [h]
  · intro _ o hl _; exact absurd hl (by simp [flagAssignWith])
  · intro i o _ h; have h : o = _ := h; rw [h]; rfl
  · simp only [rhsKind, ExprTy.ofDecltype]
    trivial

/-- [concept.assignable]/2: with the whole plane as its domain, `X` does not
model `assignable_from<X&, const X&>`: its assignment modifies its right
operand. -/
example : ¬ @AssignableFromModels _ _ (eqSetoid _) (eqSetoid _)
    (Toy.lref (Toy.const (.unqual (.class_ ⟨4⟩)))) (flagAssignWith fun _ => True) := by
  rw [flagAssignWith_models_iff _ (by decide)]
  intro h
  have := h ((false, false), (false, false)) (by trivial)
  exact Bool.noConfusion this

/-- [concept.assignable]/2: the concept is still modeled once the domain of
`=` excludes `x = y` for an `x` that modifies `y`. -/
example : @AssignableFromModels _ _ (eqSetoid _) (eqSetoid _)
    (Toy.lref (Toy.const (.unqual (.class_ ⟨4⟩))))
    (flagAssignWith fun i => i.2.2 = true) := by
  rw [flagAssignWith_models_iff _ (by decide)]
  intro i hi; exact hi

/-- [concept.assignable]/2, [concept.assignable]/1 (self-move-assignment):
the canonical case where assignment is not required to preserve the value of
the right operand is `x = std::move(x)`. The semantic requirements waive
"`lhs` is equal to `rcopy`" when `rhs` is a non-const xvalue referring to
`lcopy`, so a moved-from value may differ from the original; only the result
(refer to `lcopy`) and validity are required. Here a self-move of
`(v, false)` leaves `(0, true)`. -/
def selfMoveAssignWith : AssignSem (Int × Bool) (Int × Bool) where
  assign := ⟨fun _ => True, fun i o => o = (.lcopy, (i.2, i.2))⟩
  selfAssign := ⟨fun _ => True, fun _ o => o = (.lcopy, (0, true))⟩
  equalLR := fun l r => l.1 = r.1
  validL := fun _ => True
  validR := fun _ => True

/-- [concept.assignable]/1–2: this is a model of `assignable_from<LHS, X&&>`,
although `x = std::move(x)` changes the value of `x`. -/
example : @AssignableFromModels _ _ (eqSetoid _) (eqSetoid _)
    (Toy.rref (.unqual (.class_ ⟨4⟩))) selfMoveAssignWith := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i o _ h; have h : o = _ := h; rw [h]
  · intro i o _ h; have h : o = _ := h; rw [h]
  · intro i o _ h; have h : o = _ := h; rw [h]; rfl
  · intro i o _ h; have h : o = _ := h; rw [h]; trivial
  · intro i o _ h; have h : o = _ := h; rw [h]; trivial

/-- [concept.assignable]/2: the self-move output differs from the input:
`x = std::move(x)` is not required to leave `x` equal to its prior value. -/
example : ¬ ∀ l : Int × Bool, ∀ o, selfMoveAssignWith.selfAssign.post l o → o.2 = l := by
  intro h
  have := h (1, false) (.lcopy, (0, true)) (by simp [selfMoveAssignWith])
  simp at this

/-! ## [concepts.compare.general]/1: relationships and orderings on values of
possibly differing object types -/

/-- [concepts.compare.general]/1: what a comparison concept establishes. -/
inductive ComparisonPurpose where
  /-- A relationship (equality) between values. -/
  | relationship
  /-- An ordering between values. -/
  | ordering
  deriving Repr, DecidableEq, Inhabited

/-- [concepts.compare.general]/1: the shape of a comparison concept of this
subclause: each is given as a unary concept `C<T>` and a binary concept
`C_with<T, U>` that relates values of two object types `T` and `U` ("possibly
differing object types"). -/
structure ComparisonShape where
  /-- The unary concept name. -/
  unary : String
  /-- The binary (`_with`) concept name. -/
  binary : String
  /-- What it establishes. -/
  purpose : ComparisonPurpose
  deriving Repr, DecidableEq

/-- [concepts.compare.general]/1: the comparison concepts of this subclause. -/
def comparisonConcepts : List ComparisonShape :=
  [ ⟨"equality_comparable", "equality_comparable_with", .relationship⟩,
    ⟨"totally_ordered", "totally_ordered_with", .ordering⟩ ]

/-- [concepts.compare.general]/1: they are exactly the comparison group of the
synopsis. -/
example : (synopsis.filter (fun e => conceptGroup e.name == some .compare)).map (·.name) =
    comparisonConcepts.flatMap fun c => [c.unary, c.binary] := by decide

/-- [concepts.compare.general]/1: the unary concepts are refinements of the
binary ones at equal types: `equality_comparable_with<T, T>` (resp.
`totally_ordered_with<T, T>`) is satisfied only if `equality_comparable<T>`
(resp. `totally_ordered<T>`) is. -/
theorem unary_of_binary_same (L : Lang) (T : QualType) :
    (equalityComparableWith L T T = true → equalityComparable L T = true) ∧
      (totallyOrderedWith L T T = true → totallyOrdered L T = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [equalityComparableWith, Bool.and_eq_true] at h; exact h.1.1.1.1
  · simp only [totallyOrderedWith, Bool.and_eq_true] at h; exact h.1.1.1.1

/- [concepts.compare.general]/1: "possibly differing object types": the binary
concepts are satisfied by types that differ. In the toy program `int` and
`const int&` model `equality_comparable_with<int, const int&>` (types that
differ), while `int` and `S` do not. -/
#guard equalityComparableWith toyLang Toy.int ci = true
#guard equalityComparableWith toyLang Toy.int Toy.S = false
#guard totallyOrderedWith toyLang Toy.int ci = true

/-! ## [concepts.callable.general]/1: requirements on callable types and their arguments -/

/-- [func.def]/4: a *callable type* is a function object type
([function.objects]) or a pointer to member. -/
def isCallableType (q : QualType) : Bool :=
  q.ty.isClass || q.ty.isMemberPointer ||
  (q.ty.isPointer && (match q.ty with | .pointer p => p.ty.isFunction | _ => false))

/-- [concepts.callable.general]/1: the shape of the argument list of a callable
concept. -/
inductive CallableArgs where
  /-- `F, Args...`: any number of argument types. -/
  | pack
  /-- `R, T, U`: invocations with two arguments, in the four orders of
  [concept.relation]. -/
  | twoTypes
  deriving Repr, DecidableEq

/-- [concepts.callable.general]/1: the requirements of a callable concept are
on a callable type `F` and on its argument types `Args...`: each concept of
[concepts.callable] is a predicate on `(F, Args)`, where the binary concepts
`relation`, `equivalence_relation`, `strict_weak_order` take the arguments in
the shape `T, U` (and the four orders of [concept.relation]). -/
structure CallableRequirement where
  /-- The concept name. -/
  name : String
  /-- Whether the concept is defined via `invoke` with a pack of arguments
  (`invocable`, `regular_invocable`, `predicate`) or via the four
  invocations `R(T, T)`, `R(U, U)`, `R(T, U)`, `R(U, T)` (`relation` and its
  refinements). -/
  args : CallableArgs
  deriving Repr, DecidableEq

/-- [concepts.callable.general]/1: the callable concepts of this subclause. -/
def callableConcepts : List CallableRequirement :=
  [ ⟨"invocable", .pack⟩, ⟨"regular_invocable", .pack⟩, ⟨"predicate", .pack⟩,
    ⟨"relation", .twoTypes⟩, ⟨"equivalence_relation", .twoTypes⟩,
    ⟨"strict_weak_order", .twoTypes⟩ ]

/-- [concepts.callable.general]/1: they are exactly the callable group of the
synopsis; every one has a callable type as its first template argument. -/
example : (synopsis.filter (fun e => conceptGroup e.name == some .callable)).map (·.name) =
    callableConcepts.map (·.name) := by decide

/-- [concepts.callable.general]/1: the concept of a callable type `F` and
arguments `Args...` is a predicate on `(F, Args)`; for the `pack` concepts
it is a function of `invoke_result_t<F, Args...>` and of the validity of
`declval` for each argument type. -/
def CallableSatisfied (name : String) (L : Lang) (F : QualType) (Args : List QualType) : Bool :=
  if name = "invocable" || name = "regular_invocable" then invocable L F Args
  else if name = "predicate" then predicate L F Args
  else false

/- [concepts.callable.general]/1: a pointer to function is a callable type,
as is a class with an `operator()`; `int` and `int&` are not. -/
example : isCallableType (Toy.fnPtr Toy.int [Toy.int]) = true ∧
    isCallableType Toy.S = true ∧ isCallableType Toy.int = false ∧
    isCallableType (Toy.lref Toy.S) = false := by decide

end CppStd.Concepts.Part01
