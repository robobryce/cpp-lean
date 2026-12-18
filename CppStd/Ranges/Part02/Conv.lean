import CppStd.Ranges.Part02.Common

/-!
# [range.utility.conv] Range conversions
-/

namespace CppStd.Ranges.Part02

/-! ## [range.utility.conv.general] -/

/-- [range.utility.conv.general]/3: `reservable-container<Container>` is
`sized_range<Container> && requires(Container& c, range_size_t<Container> n)
{ c.reserve(n); { c.capacity() } -> same_as<decltype(n)>; { c.max_size() } -> same_as<decltype(n)>; }`. -/
structure ReservableContainer (C : Type) where
  /-- `sized_range<Container>`. -/
  sized : Bool
  /-- `c.reserve(n)`. -/
  reserve : C → Nat → C
  /-- `c.capacity()`; its type is `range_size_t<Container>` (here `Nat`). -/
  capacity : C → Nat
  /-- `c.max_size()`, also of type `range_size_t<Container>`. -/
  maxSize : C → Nat

/-- [range.utility.conv.general]/3: the concept holds iff `Container` is a
sized range and has the three members. -/
def ReservableContainer.holds (c : ReservableContainer C) : Prop := c.sized = true

/-- [range.utility.conv.general]/4: the four member functions whose presence
`container-appendable` tests, in the order the requires-expression lists
them. -/
inductive AppendKind where
  /-- `c.emplace_back(std::forward<Ref>(ref))`. -/
  | emplaceBack
  /-- `c.push_back(std::forward<Ref>(ref))`. -/
  | pushBack
  /-- `c.emplace_hint(c.end(), std::forward<Ref>(ref))`. -/
  | emplaceHint
  /-- `c.insert(c.end(), std::forward<Ref>(ref))`. -/
  | insert
  deriving Repr, DecidableEq, Inhabited

/-- [range.utility.conv.general]/4: `container-appendable<Container, Ref>` is
the disjunction of the four requires-expressions. -/
def containerAppendable (valid : AppendKind → Bool) : Bool :=
  valid .emplaceBack || valid .pushBack || valid .emplaceHint || valid .insert

theorem containerAppendable_of_valid (valid : AppendKind → Bool) (k : AppendKind)
    (h : valid k = true) : containerAppendable valid = true := by
  match k, h with
  | .emplaceBack, h => simp [containerAppendable, h]
  | .pushBack, h => simp [containerAppendable, h]
  | .emplaceHint, h => simp [containerAppendable, h]
  | .insert, h => simp [containerAppendable, h]

theorem containerAppendable_iff (valid : AppendKind → Bool) :
    containerAppendable valid = true ↔ ∃ k, valid k = true := by
  constructor
  · intro h
    by_cases h1 : valid .emplaceBack = true
    · exact ⟨.emplaceBack, h1⟩
    · by_cases h2 : valid .pushBack = true
      · exact ⟨.pushBack, h2⟩
      · by_cases h3 : valid .emplaceHint = true
        · exact ⟨.emplaceHint, h3⟩
        · by_cases h4 : valid .insert = true
          · exact ⟨.insert, h4⟩
          · simp [containerAppendable, h1, h2, h3, h4] at h
  · intro ⟨k, hk⟩
    exact containerAppendable_of_valid valid k hk

/-- [range.utility.conv.general]/5: `container-append(c)` returns a lambda
that appends `ref` using the first of the four members that is valid
(`if constexpr` chain). `None` when no member is valid: the lambda is
ill-formed unless `container-appendable` holds. -/
def containerAppend (valid : AppendKind → Bool) (append : AppendKind → C → Ref → C)
    (c : C) (ref : Ref) : Option C :=
  if valid .emplaceBack then some (append .emplaceBack c ref)
  else if valid .pushBack then some (append .pushBack c ref)
  else if valid .emplaceHint then some (append .emplaceHint c ref)
  else if valid .insert then some (append .insert c ref)
  else none

theorem containerAppend_isSome_iff (valid : AppendKind → Bool) (append : AppendKind → C → Ref → C)
    (c : C) (ref : Ref) :
    (containerAppend valid append c ref).isSome ↔ containerAppendable valid = true := by
  unfold containerAppend
  by_cases h1 : valid .emplaceBack = true
  <;> by_cases h2 : valid .pushBack = true
  <;> by_cases h3 : valid .emplaceHint = true
  <;> by_cases h4 : valid .insert = true
  <;> simp [containerAppendable, h1, h2, h3, h4]

/-- The first valid member in the `if constexpr` order is used. -/
theorem containerAppend_first_valid (valid : AppendKind → Bool) (append : AppendKind → C → Ref → C)
    (c : C) (ref : Ref) (h : containerAppendable valid = true) :
    containerAppend valid append c ref =
      some (append ([AppendKind.emplaceBack, .pushBack, .emplaceHint, .insert].find?
        (fun k => valid k) |>.get!) c ref) := by
  unfold containerAppend
  by_cases h1 : valid .emplaceBack = true
  · simp [h1]
  · by_cases h2 : valid .pushBack = true
    · simp [h1, h2]
    · by_cases h3 : valid .emplaceHint = true
      · simp [h1, h2, h3]
      · by_cases h4 : valid .insert = true
        · simp [h1, h2, h3, h4]
        · simp [containerAppendable, h1, h2, h3, h4] at h

/-! ## [range.utility.conv.to] `ranges::to` -/

/-- The facts about `C`, `R` and `Args` that decide which construction
`ranges::to<C>(r, args...)` uses ([range.utility.conv.to]/2). -/
structure ToFacts where
  /-- `C` satisfies `input_range`. -/
  cIsInputRange : Bool
  /-- `convertible_to<range_reference_t<R>, range_value_t<C>>`. -/
  convertibleRef : Bool
  /-- `constructible_from<C, R, Args...>`. -/
  constructibleDirect : Bool
  /-- `constructible_from<C, from_range_t, R, Args...>`. -/
  constructibleFromRange : Bool
  /-- `common_range<R>`. -/
  commonRange : Bool
  /-- `iterator_traits<iterator_t<R>>::iterator_category` is valid and models
  `derived_from<input_iterator_tag>`. -/
  iteratorCategoryInput : Bool
  /-- `constructible_from<C, iterator_t<R>, sentinel_t<R>, Args...>`. -/
  constructibleIterators : Bool
  /-- `constructible_from<C, Args...>`. -/
  constructibleArgs : Bool
  /-- `container-appendable<C, range_reference_t<R>>`. -/
  appendable : Bool
  /-- `input_range<range_reference_t<R>>`. -/
  inputRangeOfRef : Bool
  deriving Repr

/-- The construction selected by [range.utility.conv.to]/2. -/
inductive ToStrategy where
  /-- `C(std::forward<R>(r), std::forward<Args>(args)...)`. -/
  | direct
  /-- `C(from_range, std::forward<R>(r), std::forward<Args>(args)...)`. -/
  | fromRange
  /-- `C(ranges::begin(r), ranges::end(r), std::forward<Args>(args)...)`. -/
  | iterators
  /-- `C c(std::forward<Args>(args)...); c.reserve(...); ranges::for_each(r, container-append(c));`. -/
  | append
  /-- `to<C>(ref_view(r) | views::transform(...), args...)`: recursive
  conversion of a range of ranges. -/
  | recursive
  /-- The program is ill-formed. -/
  | illFormed
  deriving Repr, DecidableEq

/-- [range.utility.conv.to]/2: the first case whose conditions hold is chosen;
if none holds the program is ill-formed. -/
def toStrategy (f : ToFacts) : ToStrategy :=
  if !f.cIsInputRange || f.convertibleRef then
    if f.constructibleDirect then .direct
    else if f.constructibleFromRange then .fromRange
    else if f.commonRange && f.iteratorCategoryInput && f.constructibleIterators then .iterators
    else if f.constructibleArgs && f.appendable then .append
    else .illFormed
  else if f.inputRangeOfRef then .recursive
  else .illFormed

theorem toStrategy_direct (f : ToFacts) (h : (!f.cIsInputRange || f.convertibleRef) = true)
    (hd : f.constructibleDirect = true) : toStrategy f = .direct := by
  unfold toStrategy
  simp [h, hd]

theorem toStrategy_not_illFormed (f : ToFacts) (h0 : (!f.cIsInputRange || f.convertibleRef) = true)
    (h1 : f.constructibleDirect = true) : toStrategy f ≠ .illFormed := by
  unfold toStrategy
  simp [h0, h1]

/-- It is ill-formed exactly when no construction is available. -/
theorem toStrategy_illFormed_iff (f : ToFacts) :
    toStrategy f = .illFormed ↔
      ((!f.cIsInputRange || f.convertibleRef) = true ∧ f.constructibleDirect = false ∧
        f.constructibleFromRange = false ∧
        (f.commonRange && f.iteratorCategoryInput && f.constructibleIterators) = false ∧
        (f.constructibleArgs && f.appendable) = false) ∨
      ((!f.cIsInputRange || f.convertibleRef) = false ∧ f.inputRangeOfRef = false) := by
  unfold toStrategy
  by_cases h0 : (!f.cIsInputRange || f.convertibleRef) = true
  · by_cases h1 : f.constructibleDirect = true <;> by_cases h2 : f.constructibleFromRange = true <;>
      by_cases h3 : (f.commonRange && f.iteratorCategoryInput && f.constructibleIterators) = true <;>
      by_cases h4 : (f.constructibleArgs && f.appendable) = true <;>
      simp [h0, h1, h2, h3, h4]
  · by_cases h5 : f.inputRangeOfRef = true <;> simp [h0, h5]

/-- The result of `ranges::to<C>(r, args...)` under each strategy, given the
constructors and the append operation; `none` is the ill-formed case. -/
def toConstruct (f : ToFacts) (direct : R → A → C) (fromRange : R → A → C)
    (iterators : I → S → A → C) (append : A → C → List E → C) (toC : A → C)
    (begin : R → I) (endOf : R → S) (elements : R → List E) (r : R) (args : A) : Option C :=
  match toStrategy f with
  | .direct => some (direct r args)
  | .fromRange => some (fromRange r args)
  | .iterators => some (iterators (begin r) (endOf r) args)
  | .append => some (append args (toC args) (elements r))
  | .recursive => none
  | .illFormed => none

/-! ## [range.utility.conv.to]/1: Mandates -/

/-- [range.utility.conv.to]/1: `C` is a cv-unqualified class type. -/
def toMandate (isCvUnqualifiedClass : Bool) : CppStd.Requirement :=
  ⟨isCvUnqualifiedClass = true, .illFormed⟩

/-- [range.utility.conv.general]/2: `ranges::to` is applied recursively,
allowing the conversion of a range of ranges: converting a `List (List R)` of
ranges with an element conversion `g : R → C` yields the `List (List C)` of
the converted ranges. -/
def toNested (g : R → C) : List (List R) → List (List C)
  | [] => []
  | xs :: xss => xs.map g :: toNested g xss

theorem toNested_length (g : R → C) (xs : List (List R)) : (toNested g xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [toNested, ih]

/-- [range.utility.conv.general]/1: a range conversion constructs an object
from a range in one of four ways. -/
inductive ConstructionKind where
  /-- A constructor taking a range (`C(r)`), or the tagged `C(from_range, r)`
  which is the same construction made explicit. -/
  | constructorTakingRange
  /-- The `from_range_t` tagged constructor. -/
  | fromRangeTagged
  /-- A constructor taking a pair of iterators (`C(begin(r), end(r))`). -/
  | iteratorPair
  /-- Inserting each element of the range into the default-constructed object. -/
  | insertingEach
  deriving Repr, DecidableEq, Inhabited

/-- Every well-formed `ranges::to` uses exactly one of the four constructions of
[range.utility.conv.general]/1; the recursive case converts the inner ranges
with the same rule. -/
def toStrategyKind : ToStrategy → Option ConstructionKind
  | .direct => some .constructorTakingRange
  | .fromRange => some .fromRangeTagged
  | .iterators => some .iteratorPair
  | .append => some .insertingEach
  | .recursive => some .constructorTakingRange
  | .illFormed => none

theorem toStrategyKind_eq_none_iff (f : ToFacts) :
    toStrategyKind (toStrategy f) = none ↔ toStrategy f = .illFormed := by
  cases toStrategy f <;> simp [toStrategyKind]

/-! ### The example of [range.utility.conv.general]/2 -/

/-- Splitting a string at a character, as `views::split(str, ' ')` does. -/
def splitChars (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs => if x = c then [] :: splitChars c xs else
      match splitChars c xs with
      | w :: ws => (x :: w) :: ws
      | [] => [[x]]

/-- Splitting a string at a character, as `views::split(str, ' ')` does. -/
def splitOn (c : Char) (s : String) : List String := (splitChars c s.toList).map (String.ofList ·)

/-- `views::split("the quick brown fox", ' ') | to<vector<string>>()` is
`vector<string>{"the", "quick", "brown", "fox"}`. -/
example : splitOn ' ' "the quick brown fox" = ["the", "quick", "brown", "fox"] := by
  decide

example : toNested (fun (s : Char) => s) (splitChars ' ' "the quick brown fox".toList)
    = ["the".toList, "quick".toList, "brown".toList, "fox".toList] := by
  decide

/-! ## [range.utility.conv.to] The overload taking a template `C` -/

/-- The tag type `input_iterator_tag`. -/
inductive InputIteratorTag where
  deriving Repr, DecidableEq

/-- [range.utility.conv.to]/3: the exposition-only `input-iterator` type with
the member typedefs and the member signatures the `DEDUCE_EXPR` of /4 uses
(`declval<input-iterator>()`); it meets the syntactic requirements of
`InputIterator`. -/
structure InputIteratorPlaceholder (R : Type) where
  /-- `using iterator_category = input_iterator_tag;`. -/
  iteratorCategory : Type := InputIteratorTag
  /-- `using value_type = range_value_t<R>;`. -/
  valueType : Type := R
  /-- `using difference_type = ptrdiff_t;`. -/
  differenceType : Type := Int
  /-- `using pointer = add_pointer_t<range_reference_t<R>>;`. -/
  pointer : Type := Option R
  /-- `using reference = range_reference_t<R>;`. -/
  reference : Type := R
  deriving Repr

/-- [range.utility.conv.to]/4: `DEDUCE_EXPR` is the first valid expression
among `C(declval<R>(), declval<Args>()...)`,
`C(from_range, declval<R>(), declval<Args>()...)` and
`C(declval<input-iterator>(), declval<input-iterator>(), declval<Args>()...)`. -/
inductive DeduceExpr where
  /-- `C(declval<R>(), declval<Args>()...)`. -/
  | direct
  /-- `C(from_range, declval<R>(), declval<Args>()...)`. -/
  | fromRange
  /-- `C(declval<input-iterator>(), declval<input-iterator>(), declval<Args>()...)`. -/
  | iterators
  /-- The program is ill-formed. -/
  | illFormed
  deriving Repr, DecidableEq

/-- The first valid expression wins; the type deduced for `C` is the type of
that expression. -/
def deduceExpr (validDirect validFromRange validIterators : Bool) : DeduceExpr :=
  if validDirect then .direct else if validFromRange then .fromRange
  else if validIterators then .iterators else .illFormed

theorem deduceExpr_direct (a b c : Bool) (h : a = true) : deduceExpr a b c = .direct := by
  simp [deduceExpr, h]

theorem deduceExpr_fromRange (a b c : Bool) (ha : a = false) (hb : b = true) :
    deduceExpr a b c = .fromRange := by simp [deduceExpr, ha, hb]

theorem deduceExpr_iterators (a b c : Bool) (ha : a = false) (hb : b = false) (hc : c = true) :
    deduceExpr a b c = .iterators := by simp [deduceExpr, ha, hb, hc]

theorem deduceExpr_illFormed (a b c : Bool) :
    deduceExpr a b c = .illFormed ↔ a = false ∧ b = false ∧ c = false := by
  unfold deduceExpr
  by_cases h1 : a = true <;> by_cases h2 : b = true <;> by_cases h3 : c = true <;> simp [h1, h2, h3]

/-- [range.utility.conv.to]/5: the second overload returns
`to<decltype(DEDUCE_EXPR)>(std::forward<R>(r), std::forward<Args>(args)...)`,
i.e. the first overload applied to the type of the deduced expression; `none`
when the program is ill-formed. -/
def toViaDeduce (validDirect validFromRange validIterators : Bool)
    (deducedType : DeduceExpr → Type) (toC : ∀ T, R → A → T) (r : R) (args : A) :
    Option ((e : DeduceExpr) × deducedType e) :=
  match deduceExpr validDirect validFromRange validIterators with
  | .illFormed => none
  | e => some ⟨e, toC (deducedType e) r args⟩

theorem toViaDeduce_illFormed (a b c : Bool) (deducedType : DeduceExpr → Type)
    (toC : ∀ T, R → A → T) (r : R) (args : A) (h : a = false ∧ b = false ∧ c = false) :
    toViaDeduce a b c deducedType toC r args = none := by
  rw [toViaDeduce, (deduceExpr_illFormed a b c).2 h]

/-! ## [range.utility.conv.adaptors] `ranges::to` adaptors -/

/-- [range.utility.conv.adaptors]/1: for the first overload, `C` is a
cv-unqualified class type (Mandates). -/
def toAdaptorMandate (isCvUnqualifiedClass : Bool) : CppStd.Requirement :=
  ⟨isCvUnqualifiedClass = true, .illFormed⟩

/-- [range.utility.conv.adaptors]/2: the range adaptor closure object `f`
returned by `to<C>(args...)`: a perfect forwarding call wrapper
([func.def]/2) with no target object, bound argument entities `bound_args`
consisting of the decayed copies of `args...`, and call pattern
`to<C>(r, bound_args...)` where `r` is the argument of the call. -/
structure ToClosure (C R Args : Type) where
  /-- The bound argument entities: objects of types `decay_t<Args>...`
  direct-non-list-initialized with `std::forward<Args>(args)...`. -/
  boundArgs : Args
  /-- `ranges::to<C>` applied to a range and the bound arguments. -/
  toC : Args → R → C

/-- Calling the closure object. -/
def ToClosure.call (f : ToClosure C R Args) (r : R) : C := f.toC f.boundArgs r

/-- The call pattern: `f(r)` is `to<C>(r, bound_args...)`. -/
theorem ToClosure.call_pattern (f : ToClosure C R Args) (r : R) :
    f.call r = f.toC f.boundArgs r := rfl

/-- Direct-non-list-initialization of the bound arguments from `args`:
decaying an argument preserves its value, modelled by `decay`. -/
def ToClosure.of (decay : Args → Args') (toC : Args' → R → C) (args : Args) :
    ToClosure C R Args' := ⟨decay args, toC⟩

theorem ToClosure.of_call (decay : Args → Args') (toC : Args' → R → C) (args : Args) (r : R) :
    (ToClosure.of decay toC args).call r = toC (decay args) r := rfl

end CppStd.Ranges.Part02
