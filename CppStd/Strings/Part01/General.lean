import CppStd.Core

/-!
# [strings.general] — General

Draft: `source/strings.tex`, subclauses [strings.general], and the shared
parameters of unit strings-01.
-/

namespace CppStd.Strings.Part01

/-! ## Parameters owned by other subclauses -/

/-- Type properties whose definitions live outside this unit. Each field is an
oracle answering a question owned by the subclause named in its docstring. -/
structure Lang where
  /-- `is_trivially_copyable_v<T>` ([term.trivially.copyable.type],
  [meta.unary.prop]). -/
  triviallyCopyable : CppType → Prop
  /-- `is_standard_layout<T>` ([term.standard.layout.type], [class.prop],
  [meta.unary.prop]). -/
  standardLayout : CppType → Prop
  /-- `is_trivially_default_constructible_v<T>`
  ([meta.unary.prop], [dcl.init]). -/
  triviallyDefaultConstructible : CppType → Prop
  /-- Whether a type is designated a *structural type* ([temp.param]). -/
  structural : CppType → Prop
  /-- Whether an object type is a complete object type. -/
  complete : CppType → Prop
  /-- `is_convertible_v<From, To>` ([conv.integral] etc., [meta.unary.prop]);
  `To` is given as a `QualType` here because `const charT*` carries a
  qualifier. -/
  convertible : QualType → QualType → Prop
  /-- `same_as<T, U>` ([concept.same]). -/
  sameAs : CppType → CppType → Prop
  /-- Whether a type `T` models `ranges::contiguous_range` ([range.refinements]). -/
  modelsContiguousRange : CppType → Prop
  /-- Whether a type `T` satisfies `ranges::contiguous_range` (syntactically). -/
  satisfiesContiguousRange : CppType → Prop
  /-- Whether a type `T` models `ranges::sized_range` ([range.refinements]). -/
  modelsSizedRange : CppType → Prop
  /-- Whether a type `It` models `contiguous_iterator` ([iterator.concept.contiguous]). -/
  modelsContiguousIterator : CppType → Prop
  /-- Whether `It` satisfies `contiguous_iterator` (syntactically). -/
  satisfiesContiguousIterator : CppType → Prop
  /-- Whether `End` models `sized_sentinel_for<It>` ([iterator.concept.sizedsentinel]). -/
  modelsSizedSentinelFor : CppType → CppType → Prop
  /-- Whether `End` satisfies `sized_sentinel_for<It>`. -/
  satisfiesSizedSentinelFor : CppType → CppType → Prop
  /-- `iter_value_t<It>` ([iterator.traits]). -/
  iterValue : CppType → CppType
  /-- `ranges::range_value_t<R>` ([range.range].) -/
  rangeValue : CppType → CppType
  /-- Whether `T` is a class type with a valid `operator std::basic_string_view<charT, traits>()`. -/
  hasConversionToView : CppType → Prop
  /-- Whether the `qualified-id` `traits::comparison_category` is valid and
  denotes a type ([temp.deduct]). -/
  hasComparisonCategory : CppType → Prop
  /-- Whether a type denotes a comparison category type ([cmp.categories]). -/
  isComparisonCategory : CppType → Prop
  /-- Whether a type `T` satisfies the container requirements ([container.reqmts]). -/
  isContainer : CppType → Prop
  /-- Whether a container type is allocator-aware ([container.alloc.reqmts]). -/
  allocatorAware : CppType → Prop
  /-- Whether a container type uses its allocator's `construct` and `destroy`. -/
  usesConstructDestroy : CppType → Prop
  /-- Whether the allocator of a container is obtained as described in [container.reqmts]. -/
  allocatorObtained : CppType → CppType → Prop
  /-- Whether a (function) type takes an argument of reference to non-const `basic_string`. -/
  takesNonConstStringRef : CppType → Prop
  /-- `std::weak_ordering`. -/
  weakOrdering : CppType
  /-- `weak_ordering` is a comparison category type ([cmp.categories]). -/
  weakOrderingIsCategory : isComparisonCategory weakOrdering
  /-- Whether a class type `T` meets the old `Destructible` requirements
  ([cpp17.destructible]). -/
  cpp17Destructible : CppType → Prop
  /-- Whether a class type `T` meets the old `CopyAssignable` requirements
  ([cpp17.copyassignable]). -/
  cpp17CopyAssignable : CppType → Prop
  /-- Whether a class type `T` meets the old `CopyConstructible` requirements
  ([cpp17.copyconstructible]). -/
  cpp17CopyConstructible : CppType → Prop
  /-- Whether a class type `T` meets the old `DefaultConstructible` requirements
  ([cpp17.defaultconstructible]). -/
  cpp17DefaultConstructible : CppType → Prop
  /-- `allocator_traits<A>::propagate_on_container_move_assignment::value`
  ([allocator.traits]). -/
  propagateOnMoveAssignment : CppType → Prop
  /-- `allocator_traits<A>::is_always_equal::value` ([allocator.traits]). -/
  allocatorAlwaysEqual : CppType → Prop
  /-- `allocator_traits<A>::propagate_on_container_swap::value` ([allocator.traits]). -/
  propagateOnSwap : CppType → Prop
  /-- `allocator_traits<A>::value_type` ([allocator.traits]). -/
  allocatorValueType : CppType → CppType
  /-- Whether an iterator type meets the requirements of a constant
  `RandomAccessIterator` ([random.access.iterators]). -/
  constantRandomAccessIterator : CppType → Prop
  /-- Whether an iterator type meets the constexpr iterator requirements
  ([iterator.requirements.general]). -/
  constexprIterator : CppType → Prop
  /-- Whether an iterator type meets all requirements on container iterators
  ([container.requirements]). -/
  containerIteratorReqs : CppType → Prop
  /-- `allocator_traits<A>::size_type` ([allocator.traits]). -/
  allocatorSizeType : CppType → CppType
  /-- `undefinedBehaviour(P)`: the execution has undefined behaviour
  ([intro.defs]) when `P` holds; undefined behaviour is outside the model. -/
  undefinedBehaviour : Prop → Prop

/-- [basic.string.general]/3: a program whose execution modifies the null
terminator of a `basic_string` (the proposition `modified`) has undefined
behaviour. -/
def NullTerminatorModificationIsUb (L : Lang) : Prop :=
  ∀ modified : Prop, modified → L.undefinedBehaviour modified

/-! ## [strings.general]/1: char-like types -/

/-- [strings.general]/1: a *char-like type*: a non-array trivially copyable
standard-layout type `T` with `is_trivially_default_constructible_v<T>` true. -/
def CharLike (L : Lang) (T : CppType) : Prop :=
  ¬ T.isArray ∧ L.triviallyCopyable T ∧ L.standardLayout T ∧ L.triviallyDefaultConstructible T

/-- [strings.general]/1: a *char-like object*, or *character*: an object of
char-like type. Objects are identified by their type in this unit. -/
def IsCharacter (L : Lang) (T : CppType) : Prop := CharLike L T

theorem charLike_iff_character (L : Lang) (T : CppType) :
    CharLike L T ↔ IsCharacter L T := Iff.rfl

/-! ## [strings.general]/2: summary table [strings.summary] -/

/-- One row of Table [strings.summary]: subclause, title, header. -/
structure SummaryRow where
  /-- Stable label of the subclause. -/
  label : String
  /-- Title of the subclause. -/
  title : String
  /-- Header that provides the components. -/
  header : String
  deriving Repr, DecidableEq, Inhabited

/-- Table [strings.summary]: the Strings library summary. -/
def stringsSummary : List SummaryRow :=
  [{ label := "char.traits", title := "Character traits", header := "<string>" },
   { label := "string.view", title := "String view classes", header := "<string_view>" },
   { label := "string.classes", title := "String classes", header := "<string>" },
   { label := "c.strings", title := "Null-terminated sequence utilities", header := "<cstring>" }]

/-- The summary lists exactly the four subclauses of [strings.general]/2. -/
theorem stringsSummary_labels :
    stringsSummary.map (·.label) = ["char.traits", "string.view", "string.classes", "c.strings"] := by
  decide

/-- [strings.general]/2: the subclauses listed in the summary describe a
character traits class, string classes and null-terminated sequence utilities. -/
theorem stringsSummary_titles :
    stringsSummary.map (·.title) =
      ["Character traits", "String view classes", "String classes",
       "Null-terminated sequence utilities"] := by
  decide

/-! ## Shared library vocabulary -/

/-- Outcome of a library operation that may throw: a normal value or an exit
via an exception object of the named type. -/
abbrev Outcome (α : Type) := Except String α

/-- The exception type `std::out_of_range` ([out.of.range]). -/
def outOfRange : String := "out_of_range"

/-- The exception type `std::length_error` ([length.error]). -/
def lengthError : String := "length_error"

/-- `size_t` is modelled as `Nat`. -/
abbrev SizeType := Nat

/-- `basic_string_view::npos = size_type(-1)`: the largest `size_type` value,
used as "no such position" / "to the end". Modelled as `none`. -/
abbrev NPos := Option Nat

/-- `npos`. -/
def npos : NPos := none

/-- A `size_type` that defaults to `npos`, with `npos` read as the given
bound (typically the remaining length). -/
def NPos.orElse' (n : NPos) (d : Nat) : Nat := n.getD d

end CppStd.Strings.Part01
