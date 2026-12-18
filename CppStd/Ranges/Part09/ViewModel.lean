import CppStd.Ranges.Part09.Types
import CppStd.Ranges.Part09.CommonRef

/-!
# [coro.generator.class]/3: specializations of `generator` model `view` and `input_range`

The paragraph is a statement about the concepts `view` ([range.view]) and
`input_range` ([range.refinements]), which are defined elsewhere in the draft
from `range` ([range.range]), `movable` ([concepts.object]), `enable_view`
([range.view]), `input_iterator` ([iterator.concepts.input]) and
`indirectly_readable` ([iterator.concepts.readable]). This file states those
definitions (as far as they are needed) over parameters for the concepts and
type-level facts owned by other subclauses, and derives the paragraph from
the synopsis of the specialization ([coro.generator.class]), the synopsis of
its *iterator* ([coro.generator.iterator]) and the *Mandates*.
-/

namespace CppStd.Ranges.Part09

/-! ### The iterator tag hierarchy -/

/-- [iterator.concepts.input], [iterator.concepts.forward],
[iterator.concepts.bidir], [iterator.concepts.random.access],
[iterator.concepts.contiguous]: the iterator tag classes. -/
inductive IteratorTag where
  | output | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq

/-- The direct base classes of each iterator tag class:
`forward_iterator_tag : input_iterator_tag`,
`bidirectional_iterator_tag : forward_iterator_tag`,
`random_access_iterator_tag : bidirectional_iterator_tag` and
`contiguous_iterator_tag : random_access_iterator_tag`;
`input_iterator_tag` and `output_iterator_tag` have no base classes. -/
def IteratorTag.directBases : IteratorTag → List IteratorTag
  | .output => []
  | .input => []
  | .forward => [.input]
  | .bidirectional => [.forward]
  | .randomAccess => [.bidirectional]
  | .contiguous => [.randomAccess]

/-- All base classes of an iterator tag class (the reflexive-transitive
closure of `directBases`, excluding the class itself). -/
def IteratorTag.ancestors : IteratorTag → List IteratorTag
  | .output => []
  | .input => []
  | .forward => [.input]
  | .bidirectional => [.forward, .input]
  | .randomAccess => [.bidirectional, .forward, .input]
  | .contiguous => [.randomAccess, .bidirectional, .forward, .input]

/-- `ancestors` lists the direct bases and their ancestors. -/
theorem IteratorTag.ancestors_eq (t : IteratorTag) :
    t.ancestors = t.directBases ++ t.directBases.flatMap IteratorTag.ancestors := by
  cases t <;> decide

/-- [concepts.derived] for the tag classes: `D` derives from `B` if they are
the same class or `B` is a base class of `D`. -/
def derivedFromTag (d b : IteratorTag) : Prop := d = b ∨ b ∈ d.ancestors

/-- `random_access_iterator_tag` and `contiguous_iterator_tag` derive from
`input_iterator_tag`; `input_iterator_tag` derives from itself. -/
theorem derivedFromTag_randomAccess_input : derivedFromTag .randomAccess .input := Or.inr (by decide)
theorem derivedFromTag_contiguous_input : derivedFromTag .contiguous .input := Or.inr (by decide)
theorem derivedFromTag_refl (t : IteratorTag) : derivedFromTag t t := Or.inl rfl

/-- `output_iterator_tag` derives from nothing but itself: an iterator whose
concept is `output_iterator_tag` is not an input iterator. -/
theorem not_derivedFromTag_output_input : ¬ derivedFromTag .output .input := by
  rintro (h | h) <;> simp [IteratorTag.ancestors] at h

/-! ### Parameters: concepts and type-level facts owned by other subclauses -/

/-- [iterator.concepts.general]/1: what `ITER_TRAITS(I)` provides for an
iterator type `I`: its `iterator_concept` member and its `iterator_category`
member if valid, and whether `iterator_traits<I>` is a specialization
generated from the primary template. -/
structure IteratorTraits where
  /-- `ITER_TRAITS(I)::iterator_concept`, when valid and naming a type. -/
  iteratorConceptMember : Option QualType
  /-- `ITER_TRAITS(I)::iterator_category`, when valid and naming a type. -/
  iteratorCategoryMember : Option QualType
  /-- `iterator_traits<I>` names a specialization generated from the primary
  template (so that the fallback of the third bullet applies). -/
  primaryTemplate : Bool

/-- [iterator.concepts.general]/1: `ITER_CONCEPT(I)` is `iterator_concept` if
present, else `iterator_category` if present, else
`random_access_iterator_tag` when the traits are generated from the primary
template, and is not a type otherwise. -/
def iterConcept (tr : IteratorTraits) (tag : IteratorTag → QualType) : Option QualType :=
  match tr.iteratorConceptMember, tr.iteratorCategoryMember, tr.primaryTemplate with
  | some c, _, _ => some c
  | none, some c, _ => some c
  | none, none, true => some (tag .randomAccess)
  | none, none, false => none

/-- The facts about an iterator type `I` that [iterator.concepts.readable]
(`indirectly-readable-impl`) and `input_iterator` use: the return type of
`*i`, the `value_type` used as `iter_value_t<I>` ([iterator.concepts.readable]
/2), and the traits. -/
structure IteratorSynopsis where
  /-- The type of `*in` for an `in` of `const I`: the return type of
  `operator*`. -/
  derefReturnType : QualType
  /-- `iter_value_t<I>`: `indirectly_readable_traits<I>::value_type`. -/
  valueType : QualType
  /-- `ITER_TRAITS(I)`. -/
  traits : IteratorTraits

/-- [iterator.cust.move]/1: the value category of `*E`, which determines
`ranges::iter_move(E)`: the result of a function returning `reference` is an
lvalue if `reference` is an lvalue reference type, an xvalue if it is an
rvalue reference type, and a prvalue otherwise. -/
def derefCategory (reference : QualType) : ValueCategory :=
  if isLvalueReference reference = true then .lvalue
  else if isRvalueReference reference = true then .xvalue else .prvalue

/-- [iterator.cust.move]/1: `ranges::iter_move(E)` is `iter_move(E)` when
found by argument-dependent lookup, otherwise `std::move(*E)` if `*E` is an
lvalue and `*E` otherwise. Here `*E` has type `derefType`. -/
def iterMoveResult (category : ValueCategory) (derefType : QualType) : QualType :=
  if category = .lvalue then addRvalueRef (removeReference derefType) else derefType

/-- [iterator.concepts.readable]: the associated types of an iterator with
the synopsis `s`: `iter_value_t` is `s.valueType`, `iter_reference_t` is the
type of `*in`, and `iter_rvalue_reference_t` is the type of
`ranges::iter_move(in)`, which is `iter_move(in)` only if found by ADL
(a member `iter_move` is absent from every synopsis considered here), and
otherwise determined by [iterator.cust.move]/1. -/
def IteratorSynopsis.iterTypes (s : IteratorSynopsis) : IterTypes :=
  ⟨s.valueType, s.derefReturnType, iterMoveResult (derefCategory s.derefReturnType) s.derefReturnType⟩

/-- The concepts and type-level facts owned by other subclauses, as
parameters. Each field names its subclause. -/
structure ConceptEnv where
  /-- [allocator.traits], [concept.copyconstructible], [concept.commonref]:
  the type-level facts used by the *Mandates*. -/
  typeEnv : TypeEnv
  /-- [concepts.object]/2: `movable<T>` is modeled. -/
  movable : QualType → Prop
  /-- [concepts.derived]/1: `derived_from<D, B>` is modeled. -/
  derivedFrom : QualType → QualType → Prop
  /-- [range.view]: the class `view_base`. -/
  viewBase : QualType
  /-- [range.view.interface]: the class template `view_interface<U>`. -/
  viewInterface : QualType → QualType
  /-- [class.derived]/2: the public base classes of a class type. -/
  bases : QualType → List QualType
  /-- [range.access], [range.range]: `iterator_t<T>` and `sentinel_t<T>`. -/
  iteratorOf : QualType → QualType
  /-- [range.refinements], [range.range]: `sentinel_t<T>`. -/
  sentinelOf : QualType → QualType
  /-- [iterator.concepts.iterator]: `input_or_output_iterator<I>` is modeled. -/
  inputOrOutputIterator : QualType → Prop
  /-- [concepts.object]: `semiregular<T>` is modeled. -/
  semiregular : QualType → Prop
  /-- [iterator.concepts.sentinel]: `weakly-equality-comparable-with<S, I>`
  is modeled. -/
  weaklyEqualityComparableWith : QualType → QualType → Prop
  /-- [iterator.concepts]: the class types of the iterator tags. -/
  tag : IteratorTag → QualType
  /-- [iterator.concepts.forward], [iterator.concepts.bidir],
  [iterator.concepts.random.access], [iterator.concepts.contiguous]: each tag
  class derives from every class in its `ancestors`. -/
  tagDerivedFrom : ∀ t u, u ∈ t.ancestors → derivedFrom (tag t) (tag u)
  /-- The associated types and traits of an iterator type: `iter_value_t`,
  the type of `*i`, and `ITER_TRAITS(I)`. -/
  iteratorSynopsis : QualType → IteratorSynopsis

/-! ### The concepts, from their definitions -/

/-- [range.view]/4: `is-derived-from-view-interface<T>` is `true` iff `T` has
exactly one public base class `view_interface<U>` for some type `U` and no
base classes of type `view_interface<V>` for any other type `V`. -/
def isDerivedFromViewInterface (c : ConceptEnv) (T : QualType) : Prop :=
  ∃ U, c.viewInterface U ∈ c.bases T ∧ ∀ V, c.viewInterface V ∈ c.bases T → c.viewInterface V = c.viewInterface U

/-- [range.view]/3: `enable_view<T>` is `derived_from<T, view_base> ||
is-derived-from-view-interface<T>`. -/
def enableView (c : ConceptEnv) (T : QualType) : Prop :=
  c.derivedFrom T c.viewBase ∨ isDerivedFromViewInterface c T

/-- [range.range]/2: `range<T>` is
`input_or_output_iterator<iterator_t<T>> && sentinel<sentinel_t<T>, iterator_t<T>>`;
`sentinel_for<S, I>` ([iterator.concepts.sentinel]/2) is
`semiregular<S> && weakly-equality-comparable-with<S, I>`. -/
def Range (c : ConceptEnv) (T : QualType) : Prop :=
  c.inputOrOutputIterator (c.iteratorOf T) ∧ c.semiregular (c.sentinelOf T) ∧
    c.weaklyEqualityComparableWith (c.sentinelOf T) (c.iteratorOf T)

/-- [range.view]/2: `view<T>` is `range<T> && movable<T> && enable_view<T>`. -/
def View (c : ConceptEnv) (T : QualType) : Prop :=
  Range c T ∧ c.movable T ∧ enableView c T

/-- [iterator.concepts.readable]/1: the `requires` part of
`indirectly-readable-impl<In>`: `*in` has type `iter_reference_t<In>` and
`ranges::iter_move(in)` has type `iter_rvalue_reference_t<In>`; by
definition of `iter_reference_t` and `iter_rvalue_reference_t`
([iterator.concepts.readable]/2–3) these are the types the synopsis gives. -/
def IteratorSynopsis.dereferenceAndMove (s : IteratorSynopsis) : Prop :=
  s.iterTypes.reference = s.derefReturnType ∧
    s.iterTypes.rref = iterMoveResult (derefCategory s.derefReturnType) s.derefReturnType

/-- [iterator.concepts.readable]/1–2: `indirectly_readable<In>` is
`indirectly-readable-impl<remove_cvref_t<In>>`: the `requires` part and the
three `common_reference_with` conditions over `iter_value_t<In>`,
`iter_reference_t<In>` and `iter_rvalue_reference_t<In>`. -/
def IndirectlyReadable (c : ConceptEnv) (I : QualType) : Prop :=
  (c.iteratorSynopsis I).dereferenceAndMove ∧ indirectlyReadableCommonRefs c.typeEnv (c.iteratorSynopsis I).iterTypes

/-- [iterator.concepts.input]/2: `input_iterator<I>` is
`input_or_output_iterator<I> && indirectly_readable<I> &&
requires { typename ITER_CONCEPT(I); } &&
derived_from<ITER_CONCEPT(I), input_iterator_tag>`. -/
def InputIterator (c : ConceptEnv) (I : QualType) : Prop :=
  c.inputOrOutputIterator I ∧ IndirectlyReadable c I ∧
    ∃ t, iterConcept (c.iteratorSynopsis I).traits c.tag = some t ∧
      c.derivedFrom t (c.tag .input)

/-- [range.refinements]/2: `input_range<T>` is `range<T> &&
input_iterator<iterator_t<T>>`. -/
def InputRange (c : ConceptEnv) (T : QualType) : Prop :=
  Range c T ∧ InputIterator c (c.iteratorOf T)

/-! ### `enable_view` through the `view_interface` base class -/

/-- [range.view]/4: a class whose only base class is `view_interface<U>` is
derived from a `view_interface`. -/
theorem isDerivedFromViewInterface_of_bases (c : ConceptEnv) (T U : QualType)
    (h : c.bases T = [c.viewInterface U]) : isDerivedFromViewInterface c T := by
  refine ⟨U, ?_, ?_⟩
  · rw [h]; simp
  · intro V hV
    rw [h] at hV
    simp only [List.mem_singleton] at hV
    exact hV

/-- [range.view]/3, [coro.generator.class] synopsis: a class derived publicly
from `ranges::view_interface<U>` has `enable_view<T>` modeled. -/
theorem enableView_of_viewInterface (c : ConceptEnv) (T U : QualType)
    (h : c.bases T = [c.viewInterface U]) : enableView c T :=
  Or.inr (isDerivedFromViewInterface_of_bases c T U h)

/-- [range.view]/4: a class with two different `view_interface` bases is not
derived from a `view_interface` in the sense of the exposition-only
constant. -/
theorem not_isDerivedFromViewInterface_twoBases (c : ConceptEnv) (T U V : QualType)
    (hne : c.viewInterface U ≠ c.viewInterface V) (h : c.bases T = [c.viewInterface U, c.viewInterface V]) :
    ¬ isDerivedFromViewInterface c T := by
  rintro ⟨W, hW, huniq⟩
  rw [h] at hW
  simp only [List.mem_cons] at hW
  have h1 : c.viewInterface U = c.viewInterface W := huniq _ (by rw [h]; simp)
  have h2 : c.viewInterface V = c.viewInterface W := huniq _ (by rw [h]; simp)
  exact hne (h1.trans h2.symm)

/-! ### `indirectly_readable` for the iterator of a specialization -/

/-- [coro.generator.iterator] synopsis: `operator*` returns *reference* and
`value_type` is *value* ([coro.generator.class] synopsis); the class declares
no `iterator_concept` or `iterator_category` member, and no specialization of
`iterator_traits` for it is declared, so `iterator_traits<I>` is generated
from the primary template. -/
def generatorIteratorSynopsis (a : GeneratorArgs) : IteratorSynopsis :=
  ⟨a.reference, a.iteratorValueType, ⟨none, none, true⟩⟩

/-- [dcl.ref]/1, [basic.type.qualifier]/1: a reference type is not
cv-qualified, and the type it refers to is referenceable
([defns.referenceable]) and not itself a reference, so that
`remove_reference_t<R>&&` is `r&&` for a reference `R` whose referent is `r`. -/
structure CanonicalReference (q : QualType) : Prop where
  /-- `R` has no cv-qualifiers. -/
  cv : q.cv = {}
  /-- The referent of `R` (or `R` itself, when `R` is not a reference) is
  referenceable. -/
  referent : isReferenceable (removeReference q) = true
  /-- The referent of `R` is not itself a reference ([dcl.ref]/1: references
  to references are collapsed). -/
  referentNotReference : isReference (removeReference q) = false

/-- An object type is not a reference type ([basic.types.general]/8). -/
theorem isReference_eq_false_of_isObjectType {t : CppType} (h : t.isObjectType = true) :
    t.isReference = false := by
  cases t <;> simp [CppType.isObjectType, CppType.isReference] at h ⊢

/-- Every cv-unqualified object type satisfies the condition (it is
referenceable and not a reference). -/
theorem canonicalReference_object (x : QualType) (hx : x.ty.isObjectType = true) (hcv : x.cv = {}) :
    CanonicalReference x :=
  ⟨hcv, by rw [removeReference_object x hx]; exact isReferenceable_object x hx,
    by rw [removeReference_object x hx]; exact isReference_eq_false_of_isObjectType hx⟩

/-- The lvalue reference `x&` or the rvalue reference `x&&` to an object type
`x` satisfies the condition. -/
theorem canonicalReference_lref_rref (x : QualType) (hx : x.ty.isObjectType = true) (k : RefKind) :
    CanonicalReference (QualType.mk {} (.reference k x)) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact isReferenceable_object x hx
  · exact isReference_eq_false_of_isObjectType hx

/-- The lvalue reference `x&` to an object type `x` satisfies the condition. -/
theorem canonicalReference_lref (x : QualType) (hx : x.ty.isObjectType = true) :
    CanonicalReference (addLvalueRef x) := by
  rw [addLvalueRef_eq_object x hx]; exact canonicalReference_lref_rref x hx .lvalue

/-- The rvalue reference `x&&` to an object type `x` satisfies the condition. -/
theorem canonicalReference_rref (x : QualType) (hx : x.ty.isObjectType = true) :
    CanonicalReference (addRvalueRef x) := by
  rw [addRvalueRef_eq_object x hx]; exact canonicalReference_lref_rref x hx .rvalue

/-- [meta.unary.cat], [defns.referenceable]: `add_rvalue_reference_t<x>` for a
non-reference referenceable type `x` is `x&&`. -/
private theorem addRvalueRef_of_referenceable (x : QualType) (hnf : isReference x = false)
    (h : isReferenceable x = true) : addRvalueRef x = .mk {} (.reference .rvalue x) := by
  cases x with
  | mk cv t =>
    cases t with
    | reference k r => simp [isReference, QualType.ty, CppType.isReference] at hnf
    | _ => simp [addRvalueRef, QualType.ty, h]

/-- [iterator.cust.move]/1, [coro.generator.class]/1: `ranges::iter_move(in)`
has type *RRef*: `*in` is an lvalue when *reference* is an lvalue reference,
so `iter_move(in)` is `std::move(*in)`, of type `remove_reference_t<reference>&&`;
otherwise it is an xvalue or a prvalue of type *reference*, so `iter_move(in)`
is `*in`, of type *reference*, which is `RRef` by reference collapsing. -/
theorem iterMoveResult_reference (a : GeneratorArgs) (hc : CanonicalReference a.reference) :
    iterMoveResult (derefCategory a.reference) a.reference = a.rref := by
  obtain ⟨hcv, hr, hnr⟩ := hc
  unfold iterMoveResult derefCategory GeneratorArgs.rref
  cases h : a.reference with
  | mk cv t =>
    rw [h] at hcv hr hnr
    simp only [QualType.cv] at hcv
    cases t with
    | reference k r =>
      simp only [removeReference] at hr hnr
      cases k with
      | lvalue =>
        simp [isLvalueReference, isReference, QualType.ty, CppType.isReference,
          removeReference]
      | rvalue =>
        simp only [isLvalueReference, isRvalueReference, isReference, QualType.ty, CppType.isReference,
          removeReference, hcv, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq]
        exact (addRvalueRef_of_referenceable r hnr hr).symm
    | _ =>
      simp [isLvalueReference, isRvalueReference, isReference, QualType.ty, CppType.isReference]

/-- [coro.generator.iterator] synopsis, [iterator.concepts.readable]/2–3 and
[iterator.cust.move]/1: the associated types of the iterator of a
specialization are *value*, *reference* and *RRef*. -/
theorem generatorIteratorSynopsis_iterTypes (a : GeneratorArgs) (hc : CanonicalReference a.reference) :
    (generatorIteratorSynopsis a).iterTypes = generatorIterTypes a := by
  show (⟨a.iteratorValueType, a.reference, _⟩ : IterTypes) = _
  simp only [generatorIteratorSynopsis, generatorIterTypes, GeneratorArgs.iteratorValueType,
    iterMoveResult_reference a hc]

/-- [coro.generator.iterator] synopsis, [iterator.concepts.readable]/1: the
`requires` part of `indirectly-readable-impl` holds for the iterator of a
specialization. -/
theorem generatorIteratorSynopsis_dereferenceAndMove (a : GeneratorArgs) :
    (generatorIteratorSynopsis a).dereferenceAndMove := ⟨rfl, rfl⟩

/-- [coro.generator.class]/1 (note), first half: the *Mandates* of a
specialization imply that its *iterator* models the three
`common_reference_with` conditions of `indirectly-readable-impl`. -/
theorem indirectlyReadableCommonRefs_generator_of_mandates (env : TypeEnv) (a : GeneratorArgs)
    (hc : CanonicalReference a.reference) (h : (mandates env a).holds) :
    indirectlyReadableCommonRefs env (generatorIteratorSynopsis a).iterTypes := by
  rw [generatorIteratorSynopsis_iterTypes a hc]
  exact (mandatesCommonReference_iff env a).mp h.2.2.2

/-- [dcl.ref]/1, [coro.generator.class]/1: when *reference* is a cv-unqualified
object type (the second alternative of the third bullet of the *Mandates*),
it satisfies the well-formedness condition. -/
theorem canonicalReference_of_mandatesReference (env : TypeEnv) (a : GeneratorArgs)
    (h : mandatesReference env a) (hnf : isReference a.reference = false) : CanonicalReference a.reference := by
  rcases h with (hr | ⟨hcv, hobj, _⟩)
  · rw [hr] at hnf; exact absurd hnf (by simp)
  · exact canonicalReference_object _ hobj hcv

/-- [coro.generator.class]/1 (note): the *Mandates* ensure that the
exposition-only *iterator* type models `indirectly_readable`: its associated
types are *value*, *reference* and *RRef*, and the fourth bullet of the
*Mandates* is the `common_reference_with` part of `indirectly-readable-impl`. -/
theorem indirectlyReadable_generator (c : ConceptEnv) (a : GeneratorArgs) (I : QualType)
    (hs : c.iteratorSynopsis I = generatorIteratorSynopsis a) (hc : CanonicalReference a.reference)
    (h : (mandates c.typeEnv a).holds) : IndirectlyReadable c I := by
  simp only [IndirectlyReadable, hs]
  refine ⟨generatorIteratorSynopsis_dereferenceAndMove a, ?_⟩
  rw [generatorIteratorSynopsis_iterTypes a hc]
  exact (mandatesCommonReference_iff c.typeEnv a).mp h.2.2.2

/-! ### `ITER_CONCEPT` for the iterator of a specialization -/

/-- [iterator.concepts.general]/1: when `ITER_TRAITS(I)` has no
`iterator_concept` and no `iterator_category` member and `iterator_traits<I>`
is generated from the primary template, `ITER_CONCEPT(I)` is
`random_access_iterator_tag`. -/
theorem iterConcept_fallback (tag : IteratorTag → QualType) :
    iterConcept ⟨none, none, true⟩ tag = some (tag .randomAccess) := rfl

/-- [iterator.concepts.general]/1, [iterator.concepts]: `ITER_CONCEPT(I)` of
the iterator of a specialization is `random_access_iterator_tag`, which
derives from `input_iterator_tag` through the tag hierarchy. -/
theorem iterConcept_generator (c : ConceptEnv) (a : GeneratorArgs) (I : QualType)
    (hs : c.iteratorSynopsis I = generatorIteratorSynopsis a) :
    ∃ t, iterConcept (c.iteratorSynopsis I).traits c.tag = some t ∧
      c.derivedFrom t (c.tag .input) := by
  refine ⟨c.tag .randomAccess, ?_, c.tagDerivedFrom _ _ (by decide)⟩
  rw [hs]
  exact iterConcept_fallback c.tag

/-- [coro.generator.class]/1 (note), [iterator.concepts.input]/2: the
*iterator* of a specialization models `input_iterator`, given that it models
`input_or_output_iterator`. -/
theorem inputIterator_generator (c : ConceptEnv) (a : GeneratorArgs) (I : QualType)
    (hs : c.iteratorSynopsis I = generatorIteratorSynopsis a) (hc : CanonicalReference a.reference)
    (hio : c.inputOrOutputIterator I) (h : (mandates c.typeEnv a).holds) :
    InputIterator c I :=
  ⟨hio, indirectlyReadable_generator c a I hs hc h, iterConcept_generator c a I hs⟩

/-! ### [coro.generator.class]/3 -/

/-- The type-level facts about a specialization `generator<Ref, Val, Allocator>`
that [coro.generator.class]/3 is derived from: its synopsis (`iterator begin()`,
`default_sentinel_t end() const`, move constructor and move assignment,
`class generator : public ranges::view_interface<generator<Ref, Val, Allocator>>`),
the synopsis of its *iterator* ([coro.generator.iterator]), and the *Mandates*. -/
structure GeneratorFacts (c : ConceptEnv) (a : GeneratorArgs) where
  /-- The class type `generator<Ref, Val, Allocator>`. -/
  G : QualType
  /-- [coro.generator.iterator] synopsis: the iterator type of the range has
  the associated types and traits of the exposition-only *iterator* class. -/
  iteratorSynopsis : c.iteratorSynopsis (c.iteratorOf G) = generatorIteratorSynopsis a
  /-- [iterator.concepts.iterator]: the *iterator* models
  `input_or_output_iterator` (`*i`, `++i` and `*i++` are declared, and the
  class is movable through its move constructor and move assignment). -/
  inputOrOutputIterator : c.inputOrOutputIterator (c.iteratorOf G)
  /-- [iterator.concepts.sentinel], [default.sentinel]: `end()` returns
  `default_sentinel_t`, which is semiregular, and
  `operator==(const iterator&, default_sentinel_t)` makes `default_sentinel_t`
  weakly-equality-comparable with the *iterator*. -/
  sentinel : c.semiregular (c.sentinelOf G) ∧
    c.weaklyEqualityComparableWith (c.sentinelOf G) (c.iteratorOf G)
  /-- [concepts.object]: the generator is movable (its move constructor and
  move assignment are declared, and it is swappable through them). -/
  movable : c.movable G
  /-- Synopsis: `class generator : public ranges::view_interface<generator<Ref, Val, Allocator>>`
  — the only public base class is `view_interface<G>`. -/
  bases : c.bases G = [c.viewInterface G]
  /-- [coro.generator.class]/1: the *Mandates* hold (otherwise there is no
  specialization to speak of). -/
  mandates : (mandates c.typeEnv a).holds
  /-- [dcl.ref]/1: *reference* is a well-formed type, so that *RRef* is
  `remove_reference_t<reference>&&` for a reference *reference*. When
  *reference* is an object type this follows from the *Mandates*
  (`canonicalReference_of_mandatesReference`). -/
  referenceWellFormed : CanonicalReference a.reference

/-- [coro.generator.class]/3, first half: a specialization models `range` and
`input_range`, since its *iterator* models `input_iterator` by the note
after the *Mandates*. -/
theorem inputRange_generator (c : ConceptEnv) (a : GeneratorArgs) (f : GeneratorFacts c a) :
    Range c f.G ∧ InputRange c f.G := by
  refine ⟨⟨f.inputOrOutputIterator, f.sentinel⟩,
    ⟨⟨f.inputOrOutputIterator, f.sentinel⟩,
      inputIterator_generator c a _ f.iteratorSynopsis f.referenceWellFormed f.inputOrOutputIterator
        f.mandates⟩⟩

/-- [coro.generator.class]/3, second half: a specialization models `view`,
since it models `range` and `movable` and derives publicly from
`view_interface<generator<Ref, Val, Allocator>>`, so `enable_view` holds. -/
theorem view_generator (c : ConceptEnv) (a : GeneratorArgs) (f : GeneratorFacts c a) :
    View c f.G :=
  ⟨(inputRange_generator c a f).1, f.movable, enableView_of_viewInterface c f.G f.G f.bases⟩

/-- [coro.generator.class]/3: a specialization models `view` and
`input_range`. -/
theorem generatorModels_view_inputRange_derived (c : ConceptEnv) (a : GeneratorArgs)
    (f : GeneratorFacts c a) : View c f.G ∧ InputRange c f.G :=
  ⟨view_generator c a f, (inputRange_generator c a f).2⟩

/-- Checks ([iterator.concepts.general]/1, [iterator.concepts]): the fallback
concept of an iterator without `iterator_concept` or `iterator_category`
members is `random_access_iterator_tag`, which derives from
`input_iterator_tag`, as does every tag above it in the hierarchy, while
`output_iterator_tag` does not derive from `input_iterator_tag`. -/
theorem iterConcept_fallback_derivesFromInput :
    derivedFromTag .randomAccess .input ∧ derivedFromTag .contiguous .input ∧
      ¬ derivedFromTag .output .input ∧ ¬ derivedFromTag .input .forward :=
  ⟨Or.inr (by decide), Or.inr (by decide), not_derivedFromTag_output_input, by
    rintro (h | h) <;> simp [IteratorTag.ancestors] at h⟩

/-- [coro.generator.class]/3: the concepts derived here (`view` and
`input_range`, and `range` and `movable` through their definitions) are the
ones `generatorModels` records as modeled for a specialization. -/
theorem generatorModels_derived (c : ConceptEnv) (a : GeneratorArgs) (f : GeneratorFacts c a) :
    generatorModels .view = true ∧ generatorModels .inputRange = true ∧ generatorModels .range = true ∧
      generatorModels .movable = true ∧ Range c f.G ∧ c.movable f.G :=
  ⟨rfl, rfl, rfl, rfl, (inputRange_generator c a f).1, f.movable⟩

/-! ### The common references of the *Mandates*, for concrete template arguments -/

/-- The implementation's judgment `common_reference_with` agrees with the
rules of [meta.trans.other] on every pair those rules decide. -/
def AgreesWithMetaTransOther (env : TypeEnv) : Prop :=
  ∀ p q, commonRef p q ≠ none → commonReferenceWith env p q → env.commonReferenceWith p q

/-- [coro.generator.class]/1, fourth bullet, when `Ref` is an object type `x`
and `Val` is `void`: the three `common_reference_with` conditions of the
*Mandates* hold once the implementation's `common_reference_with` agrees with
[meta.trans.other] on the pairs it decides; the common references are
`add_const_t<x>&`, `x&&` and `add_const_t<x>&`. -/
theorem mandatesCommonReference_object (env : TypeEnv) (agree : AgreesWithMetaTransOther env)
    (x : QualType) (hx : x.ty.isObjectType = true) :
    mandatesCommonReference env (GeneratorArgs.mk x voidT voidT) := by
  have h := commonReferenceWith_object env x hx
  have hn := commonRef_object_ne_none x hx
  unfold mandatesCommonReference
  exact ⟨agree _ _ hn.1 h.1, agree _ _ hn.2.1 h.2.1, agree _ _ hn.2.2 h.2.2⟩

/-- [coro.generator.class]/1, fourth bullet, when `Ref` is an lvalue reference
`x&` to an object type `x` and `Val` is `void`: the three
`common_reference_with` conditions hold as above; the common references are
`x&`, `add_const_t<x>&` and `add_const_t<x>&`. -/
theorem mandatesCommonReference_lref (env : TypeEnv) (agree : AgreesWithMetaTransOther env)
    (x : QualType) (hx : x.ty.isObjectType = true) :
    mandatesCommonReference env (GeneratorArgs.mk (addLvalueRef x) voidT voidT) := by
  have h := commonReferenceWith_lref env x hx
  have hn := commonRef_lref_ne_none x hx
  unfold mandatesCommonReference
  exact ⟨agree _ _ hn.1 h.1, agree _ _ hn.2.1 h.2.1, agree _ _ hn.2.2 h.2.2⟩

/-- Example ([coro.generator.syn], [coro.generator.class]/3): for
`generator<int>` (that is, `generator<int, void, void>`) *reference* is
`int&&`, *value* is `int`, *reference* is a well-formed type, and the common
references of the fourth bullet of the *Mandates* are `const int&`, `int&&`
and `const int&`, so that the *Mandates* hold for it (given the agreement of
the implementation's `common_reference_with` with [meta.trans.other]) and
[coro.generator.class]/3 applies to it once its synopsis facts are given. -/
theorem example_generator_int (env : TypeEnv) (agree : AgreesWithMetaTransOther env) :
    (GeneratorArgs.mk (.mk {} (.fundamental .int)) voidT voidT).reference =
      addRvalueRef (.mk {} (.fundamental .int)) ∧
    (GeneratorArgs.mk (.mk {} (.fundamental .int)) voidT voidT).value = .mk {} (.fundamental .int) ∧
    CanonicalReference (GeneratorArgs.mk (.mk {} (.fundamental .int)) voidT voidT).reference ∧
    mandatesCommonReference env (GeneratorArgs.mk (.mk {} (.fundamental .int)) voidT voidT) := by
  have hx : (QualType.mk {} (CppType.fundamental Fundamental.int)).ty.isObjectType = true := by decide
  have hr : (GeneratorArgs.mk (.mk {} (.fundamental .int)) voidT voidT).reference =
      addRvalueRef (.mk {} (.fundamental .int)) := rfl
  refine ⟨hr, rfl, ?_, mandatesCommonReference_object env agree _ hx⟩
  rw [hr]
  exact canonicalReference_rref _ hx

end CppStd.Ranges.Part09
