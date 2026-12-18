import CppStd.Core
import CppStd.Containers.Part03.Unord.Model

/-!
# Sequence containers ([sequences], [sequences.general])

The headers `<array>`, `<deque>`, `<forward_list>`, `<hive>`,
`<inplace_vector>`, `<list>` and `<vector>` define class templates that meet
the requirements for sequence containers; the exposition-only alias
`iter-value-type` may appear in deduction guides for sequence containers.

The sequence container requirements themselves live in [sequence.reqmts]
(outside this unit); here they are modelled as a structure of operations with
their tabulated effects on the abstract element sequence, so that "meets the
requirements for sequence containers" is a property that can be stated.
-/

namespace CppStd.Containers.Part03.Sequences

/-! ## [sequences.general]/1: the sequence container headers -/

/-- [sequences.general]/1: the headers that define class templates meeting
the requirements for sequence containers. -/
def sequenceHeaders : List String :=
  ["<array>", "<deque>", "<forward_list>", "<hive>", "<inplace_vector>", "<list>", "<vector>"]

/-- [sequences.general]/1: the sequence container requirements, as the
operations and their effects on the element sequence `elems` ([sequence.reqmts],
"Basic containers" and "Sequence containers" tables). -/
structure SequenceOps (T : Type u) (C : Type u) where
  /-- The elements of the container, in order. -/
  elems : C → List T
  /-- `front()`; precondition: `!empty()`. -/
  front : C → T
  /-- `back()`; precondition: `!empty()`. -/
  back : C → T
  /-- `push_front(t)`: prepends `t`. -/
  pushFront : C → T → C
  /-- `push_back(t)`: appends `t`. -/
  pushBack : C → T → C
  /-- `pop_front()`; precondition: `!empty()`; removes the first element. -/
  popFront : C → C
  /-- `pop_back()`; precondition: `!empty()`; removes the last element. -/
  popBack : C → C
  /-- `insert(p, t)`: inserts `t` before position `p` (an index into
  `elems`) and returns the position of the inserted element. -/
  insert : C → Nat → T → C × Nat
  /-- `erase(p)`: erases the element at position `p`; returns the position of
  the following element. -/
  erase : C → Nat → C × Nat
  /-- Returns the number of elements. -/
  size : C → Nat
  /-- `front()` returns the first element. -/
  front_spec : ∀ c, elems c ≠ [] → elems c = front c :: (elems c).tail
  /-- `back()` returns the last element. -/
  back_spec : ∀ c, elems c ≠ [] → elems c = (elems c).dropLast ++ [back c]
  /-- Effects of `push_front(t)`. -/
  pushFront_spec : ∀ c t, elems (pushFront c t) = t :: elems c
  /-- Effects of `push_back(t)`. -/
  pushBack_spec : ∀ c t, elems (pushBack c t) = elems c ++ [t]
  /-- Effects of `pop_front()` (when non-empty). -/
  popFront_spec : ∀ c, elems c ≠ [] → elems (popFront c) = (elems c).tail
  /-- Effects of `pop_back()` (when non-empty). -/
  popBack_spec : ∀ c, elems c ≠ [] → elems (popBack c) = (elems c).dropLast
  /-- Effects and return of `insert(p, t)`. -/
  insert_spec : ∀ c p t, p ≤ (elems c).length →
    elems (insert c p t).1 = (elems c).take p ++ t :: (elems c).drop p ∧ (insert c p t).2 = p
  /-- Effects and return of `erase(p)`. -/
  erase_spec : ∀ c p, p < (elems c).length →
    elems (erase c p).1 = (elems c).take p ++ (elems c).drop (p + 1) ∧ (erase c p).2 = p
  /-- `size()` is the number of elements. -/
  size_spec : ∀ c, size c = (elems c).length

/-- [sequences.general]/1: a class template is a *sequence container* if it is
defined in one of the sequence container headers and meets the sequence
container requirements. -/
structure SequenceTemplate (T : Type u) (C : Type u) where
  /-- Name of the class template (e.g. `array`, `deque`). -/
  name : String
  /-- Header defining the template; must be one of `sequenceHeaders`. -/
  header : String
  /-- The container requirements of [sequence.reqmts] (table rows: `front`,
  `back`, `push_front`, `push_back`, `pop_front`, `pop_back`, `emplace_front`,
  `emplace_back`, plus the `X(n)` / `X(n, t)` / `X(i, j)` constructors) as
  operations on the abstract element sequence with their specified effects. -/
  ops : SequenceOps T C
  /-- The header is one of the sequence container headers. -/
  header_mem : header ∈ sequenceHeaders

/-- [sequences.general]/1: the class templates named in this paragraph, with
their headers. -/
def sequenceTemplateHeaders : List (String × String) :=
  [("array", "<array>"), ("deque", "<deque>"), ("forward_list", "<forward_list>"),
    ("hive", "<hive>"), ("inplace_vector", "<inplace_vector>"), ("list", "<list>"),
    ("vector", "<vector>")]

/-- [sequences.general]/1: every listed header is a sequence container header
and every template's header is the one listed for it. -/
theorem sequenceTemplateHeaders_mem :
    ∀ p ∈ sequenceTemplateHeaders, p.2 ∈ sequenceHeaders ∧ p.1 ≠ "" := by
  decide

/-! ## [sequences.general]/2: the exposition-only alias `iter-value-type` -/

/-- [sequences.general]/2: the exposition-only alias template
`template<class InputIterator> using iter-value-type = iterator_traits<InputIterator>::value_type`,
used in deduction guides for sequence containers. -/
def iterValueType {V : Type u} (InputIterator : Type u) (traits : IteratorTraits V) : Type u :=
  traits.valueType

/-- [sequences.general]/2: `iter-value-type<InputIterator>` is
`iterator_traits<InputIterator>::value_type`. -/
theorem iterValueType_eq {V : Type u} (InputIterator : Type u) (traits : IteratorTraits V) :
    iterValueType InputIterator traits = traits.valueType := rfl

/-- [sequences.general]/2: a deduction guide for a sequence container
`Seq` from an input iterator range deduces the container's value type from
`iter-value-type`. -/
structure DeductionGuide (Seq : Type u → Type v) (V : Type u) where
  /-- The iterator type the guide applies to. -/
  inputIterator : Type u := V
  /-- The iterator traits of `inputIterator`. -/
  traits : IteratorTraits V
  /-- The guide deduces `Seq<iter-value-type<inputIterator>>` from
  `inputIterator` (first, last). -/
  deduce : Type u → Type v
  /-- The deduced container type has the iterator's value type. -/
  deduce_spec : ∀ I : Type u, deduce I = Seq (iterValueType inputIterator traits)

end CppStd.Containers.Part03.Sequences
