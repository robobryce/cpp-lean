import CppStd.Ranges.Part04.Basic

/-!
# [range.split] Split view

`split_view` takes a forward view and a delimiter and splits the view into
`subrange`s on the delimiter ([range.split.overview]/1), locating each
delimiter with `ranges::search`.
-/

namespace CppStd.Ranges.Part04
namespace Split

/-! ## [range.split.overview] -/

/-- [range.split.overview]/2 `views::split(E, F)` is expression-equivalent
to `split_view(E, F)`. -/
def adaptor : AdaptorExpansion where
  arity := 2
  template := .splitView
  explicitArgs := none
  braced := false

/-- [range.split.view] synopsis: the first deduction guide
`template<class R, class P> split_view(R&&, P&&)
-> split_view<views::all_t<R>, views::all_t<P>>`. -/
def deductionGuideRange : DeductionGuide where
  template := .splitView
  rConstraint := none
  params := [.app1 .fwdRef (.param "R"), .app1 .fwdRef (.param "P")]
  result := .app2 .splitView (.app1 .allT (.param "R")) (.app1 .allT (.param "P"))

/-- [range.split.view] synopsis: the second deduction guide
`template<forward_range R> split_view(R&&, range_value_t<R>)
-> split_view<views::all_t<R>, single_view<range_value_t<R>>>`. -/
def deductionGuideElement : DeductionGuide where
  template := .splitView
  rConstraint := some .forward
  params := [.app1 .fwdRef (.param "R"), .app1 .rangeValueT (.param "R")]
  result := .app2 .splitView (.app1 .allT (.param "R"))
    (.app1 .singleView (.app1 .rangeValueT (.param "R")))

/-! ## [range.split.view] static structure -/

/-- [range.split.view] synopsis: the template arguments `V` and `Pattern`
of `split_view<V, Pattern>` with the facts the synopsis consults. -/
structure Types where
  /-- `V`. -/
  V : ViewInfo
  /-- `Pattern`. -/
  pattern : ViewInfo
  /-- `indirectly_comparable<iterator_t<V>, iterator_t<Pattern>,
  ranges::equal_to>` ([alg.req.ind.cmp]). -/
  indirectlyComparable : Bool := true
  /-- `constructible_from<V, views::all_t<R>>` for the argument type `R` of
  the element constructor. -/
  vConstructibleFromAll : Bool := true
  /-- `constructible_from<Pattern, single_view<range_value_t<R>>>`. -/
  patternConstructibleFromSingle : Bool := false

/-- [range.split.view] synopsis: the constraints of the class template:
`forward_range<V>`, `forward_range<Pattern>`, `view<V>`, `view<Pattern>` and
`indirectly_comparable<iterator_t<V>, iterator_t<Pattern>, ranges::equal_to>`. -/
def Types.constraints (T : Types) : Requirement where
  holds := T.V.self.forward = true ∧ T.pattern.self.forward = true ∧ T.V.isView = true ∧
    T.pattern.isView = true ∧ T.indirectlyComparable = true
  onViolation := .illFormed

/-- [range.split.view] synopsis: `split_view() requires
default_initializable<V> && default_initializable<Pattern>`. -/
def Types.hasDefaultCtor (T : Types) : Bool :=
  T.V.defaultInitializable && T.pattern.defaultInitializable

/-- [range.split.view] synopsis: the constructor
`split_view(R&& r, range_value_t<R> e)` requires
`constructible_from<V, views::all_t<R>> &&
constructible_from<Pattern, single_view<range_value_t<R>>>`. -/
def Types.hasElementCtor (T : Types) : Bool :=
  T.vConstructibleFromAll && T.patternConstructibleFromSingle

/-- [range.split.view] synopsis: `base() const &` requires
`copy_constructible<V>`. -/
def Types.hasBaseConstLvalue (T : Types) : Bool := T.V.copyConstructible

/-- [range.split.view] synopsis: what `end()` returns. -/
inductive EndKind where
  /-- *`iterator`*`{*this, ranges::end(base_), {}}`. -/
  | iterator
  /-- *`sentinel`*`{*this}`. -/
  | sentinel
  deriving Repr, DecidableEq

/-- [range.split.view] synopsis, `end()`: an *`iterator`* if
`common_range<V>`, otherwise a *`sentinel`*. -/
def Types.endKind (T : Types) : EndKind := if T.V.self.common then .iterator else .sentinel

/-! ## [range.split.iterator] static structure -/

/-- [range.split.iterator] synopsis: `iterator_concept =
forward_iterator_tag`. -/
def iteratorConcept : IterTag := .forward

/-- [range.split.iterator] synopsis: `iterator_category =
input_iterator_tag`. -/
def iteratorCategory : IterTag := .input

/-- [range.split.iterator] synopsis: `value_type =
subrange<iterator_t<V>>`. -/
def valueType : TyExpr := .app1 .subrange (.app1 .iteratorT (.param "V"))

/-- [range.split.iterator] synopsis: `difference_type =
range_difference_t<V>`. -/
def differenceType : TyExpr := .app1 .rangeDifferenceT (.param "V")

/-! ## Abstract state -/

variable {α : Type}

/-- [range.split.view] Abstract state of `split_view<V, Pattern>`: the
exposition-only members *`base_`* and *`pattern_`*, and the cached result
of the first `find-next` that [range.split.view]/4 requires `begin()` to
keep. -/
structure View (α : Type) where
  /-- *`base_`*. -/
  base : List α
  /-- *`pattern_`*. -/
  pattern : List α
  /-- [range.split.view]/4 The cached `find-next(ranges::begin(base_))`. -/
  cachedNext : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- [range.split.view]/1 `split_view(V base, Pattern pattern)`: initializes
*`base_`* with `std::move(base)` and *`pattern_`* with `std::move(pattern)`. -/
def View.ctor (base pattern : List α) : View α := { base := base, pattern := pattern }

/-- [range.split.view]/2 `split_view(R&& r, range_value_t<R> e)`:
initializes *`base_`* with `views::all(std::forward<R>(r))` and *`pattern_`*
with `views::single(std::move(e))`. -/
def View.ctorElement (r : List α) (e : α) : View α := { base := r, pattern := [e] }

/-- [range.split.view]/1–2 The element constructor is the range constructor
applied to the single-element pattern. -/
theorem View.ctorElement_eq (r : List α) (e : α) : View.ctorElement r e = View.ctor r [e] := rfl

/-- [range.split.view] synopsis: `base()` returns (a copy of, or the moved)
*`base_`*. -/
def View.getBase (v : View α) : List α := v.base

/-- [range.split.iterator] Abstract state of *`iterator`*: the members
*`parent_`*, *`cur_`*, *`next_`* (a `subrange`, as a pair of positions) and
*`trailing_empty_`*. -/
structure Iter where
  /-- Whether *`parent_`* points to the view (`false`: `nullptr`). -/
  attached : Bool := false
  cur : Nat := 0
  next : Nat × Nat := (0, 0)
  trailingEmpty : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [range.split.sentinel] Abstract state of *`sentinel`*: *`end_`*. -/
structure Sentinel where
  end_ : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-! ## [range.split.view] members -/

section Eq
variable [BEq α]

/-- [range.split.view]/5 *`find-next`*`(it)`: `ranges::search` for the
pattern in `[it, end)`; if the match is not at the end and the pattern is
empty, both ends of the (empty) match are advanced by one so that progress
is made. -/
def View.findNext (v : View α) (it : Nat) : Nat × Nat :=
  let r := searchFrom v.base it v.pattern
  if r.1 ≠ v.base.length && v.pattern.isEmpty then (r.1 + 1, r.2 + 1) else r

/-- [range.split.view]/5 The subrange `[b, e)` returned by *`find-next`*`(it)`
lies within `[it, end]`, and with `it` not at the end it never starts at
`it` when the pattern is empty (the iteration makes progress). -/
theorem View.findNext_bounds (v : View α) (it : Nat) (h : it ≤ v.base.length) :
    it ≤ (v.findNext it).1 ∧ (v.findNext it).1 ≤ (v.findNext it).2 ∧
      (v.findNext it).2 ≤ v.base.length := by
  have hb := searchGo_bounds v.pattern (v.base.drop it) it
  have hl : it + (v.base.drop it).length = v.base.length := by simp; omega
  rw [hl] at hb
  unfold View.findNext searchFrom
  simp only []
  by_cases hc : (decide ((searchGo v.pattern (v.base.drop it) it).1 ≠ v.base.length) &&
      v.pattern.isEmpty) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hne, hemp⟩ := hc
    have hpat : v.pattern = [] := by simpa using hemp
    -- an empty pattern is found immediately: the match is `[it, it)`
    have hsearch : searchGo v.pattern (v.base.drop it) it = (it, it) := by
      rw [hpat]
      cases hd : v.base.drop it with
      | nil => simp [searchGo]
      | cons x xs => simp [searchGo, List.isPrefixOf]
    rw [hsearch] at hne ⊢
    simp only at hne ⊢
    omega
  · rw [if_neg hc]; exact hb

/-- [range.split.view]/3–4 `begin()`: returns `{*this, ranges::begin(base_),
find-next(ranges::begin(base_))}`; the result of *`find-next`* is cached in
the view and reused by subsequent calls. -/
def View.begin (v : View α) : Iter × View α :=
  match v.cachedNext with
  | some n => ({ attached := true, cur := 0, next := n }, v)
  | none =>
    let n := v.findNext 0
    ({ attached := true, cur := 0, next := n }, { v with cachedNext := some n })

/-- [range.split.view]/4 A cache is valid when it holds what
*`find-next`* would compute. -/
def View.cacheValid (v : View α) : Prop :=
  ∀ n, v.cachedNext = some n → n = v.findNext 0

/-- [range.split.view]/3 Whatever the (valid) cache state, `begin()` returns
`{*this, ranges::begin(base_), find-next(ranges::begin(base_))}`. -/
theorem View.begin_returns (v : View α) (h : v.cacheValid) :
    v.begin.1 = { attached := true, cur := 0, next := v.findNext 0 } := by
  unfold View.begin
  cases hc : v.cachedNext with
  | none => rfl
  | some n => simp [h n hc]

/-- [range.split.view]/4 After the first call the result is cached: a
second `begin()` returns the same iterator, leaves the view unchanged, and
performs no search (it only reads the cache). -/
theorem View.begin_cached (v : View α) :
    v.begin.2.begin = (v.begin.1, v.begin.2) ∧ v.begin.2.cachedNext = some v.begin.1.next := by
  unfold View.begin
  cases hc : v.cachedNext with
  | none => simp
  | some n => simp [hc]

/-- [range.split.view]/4 `begin()` preserves cache validity and never
changes *`base_`* or *`pattern_`*. -/
theorem View.begin_preserves (v : View α) (h : v.cacheValid) :
    v.begin.2.cacheValid ∧ v.begin.2.base = v.base ∧ v.begin.2.pattern = v.pattern := by
  unfold View.begin
  cases hc : v.cachedNext with
  | none =>
    refine ⟨?_, rfl, rfl⟩
    intro n hn
    simp only [Option.some.injEq] at hn
    subst hn
    rfl
  | some n => exact ⟨h, rfl, rfl⟩

end Eq

/-! ## [range.split.iterator] members -/

/-- [range.split.iterator]/1 *`iterator`*`(split_view& parent, iterator_t<V>
current, subrange<iterator_t<V>> next)`: initializes *`parent_`*, *`cur_`*
and *`next_`*. -/
def Iter.ctor (current : Nat) (next : Nat × Nat) : Iter :=
  { attached := true, cur := current, next := next }

/-- [range.split.iterator]/2 `base()`: equivalent to `return cur_;`. -/
def Iter.base (it : Iter) : Nat := it.cur

/-- [range.split.iterator]/3 `operator*`: equivalent to
`return {cur_, next_.begin()};` — a `subrange` as a pair of positions. -/
def Iter.deref (it : Iter) : Nat × Nat := (it.cur, it.next.1)

/-- [range.split.iterator]/3 The elements of the `subrange` returned by
`operator*`. -/
def Iter.derefElems (it : Iter) (v : View α) : List α :=
  v.base.extract it.deref.1 it.deref.2

section Eq
variable [BEq α]

/-- [range.split.iterator]/4 `operator++()`: move to the start of the next
delimiter; if that is not the end, skip the delimiter, and either note a
trailing empty subrange (delimiter at the very end) or search for the
following delimiter; at the end, clear *`trailing_empty_`*. Requires a
parent (`parent_->` is dereferenced). -/
def Iter.incr (it : Iter) (v : View α) : Option Iter :=
  if it.attached then
    let endPos := v.base.length
    if it.next.1 ≠ endPos then
      let cur := it.next.2
      if cur = endPos then some { it with cur := cur, trailingEmpty := true, next := (cur, cur) }
      else some { it with cur := cur, next := v.findNext cur }
    else some { it with cur := it.next.1, trailingEmpty := false }
  else none

/-- [range.split.iterator] synopsis: the defaulted `iterator
operator++(int)`: returns the old value and increments. -/
def Iter.postIncr (it : Iter) (v : View α) : Option (Iter × Iter) :=
  (it.incr v).map fun r => (it, r)

end Eq

/-- [range.split.iterator]/5 `operator==(x, y)`:
`x.cur_ == y.cur_ && x.trailing_empty_ == y.trailing_empty_`. -/
def Iter.eq (x y : Iter) : Bool := x.cur == y.cur && x.trailingEmpty == y.trailingEmpty

/-- [range.split.iterator]/5 Iterator equality is an equivalence relation
(reflexivity and symmetry shown; it is the kernel of a projection). -/
theorem Iter.eq_iff (x y : Iter) :
    x.eq y = true ↔ (x.cur, x.trailingEmpty) = (y.cur, y.trailingEmpty) := by
  simp [Iter.eq]

/-! ## [range.split.sentinel] members -/

/-- [range.split.sentinel]/1 *`sentinel`*`(split_view& parent)`: initializes
*`end_`* with `ranges::end(parent.base_)`. -/
def Sentinel.ctor (v : View α) : Sentinel := ⟨v.base.length⟩

/-- [range.split.sentinel]/2 `operator==(x, y)`:
`x.cur_ == y.end_ && !x.trailing_empty_`. -/
def eqSentinel (x : Iter) (y : Sentinel) : Bool := x.cur == y.end_ && !x.trailingEmpty

/-- [range.split.view] synopsis, `end()` for `common_range<V>`:
*`iterator`*`{*this, ranges::end(base_), {}}`. -/
def View.endIter (v : View α) : Iter := Iter.ctor v.base.length (0, 0)

/-- [range.split.view] synopsis, `end()` otherwise: *`sentinel`*`{*this}`. -/
def View.endSentinel (v : View α) : Sentinel := Sentinel.ctor v

/-- [range.split.view], [range.split.sentinel]/2 The two forms of `end()`
agree: an iterator equals the end iterator iff it equals the sentinel. -/
theorem eq_endIter_iff (x : Iter) (v : View α) :
    x.eq v.endIter = eqSentinel x v.endSentinel := by
  simp [Iter.eq, eqSentinel, View.endIter, View.endSentinel, Iter.ctor, Sentinel.ctor]

/-! ## Iteration -/

section Eq
variable [BEq α]

/-- [range.split.overview]/1 The subranges obtained by the loop
`for (; it != end; ++it) yield *it;` with at most `fuel` increments. -/
def drain (v : View α) : Nat → Iter → Option (List (Nat × Nat))
  | 0, it => if eqSentinel it v.endSentinel then some [] else none
  | f + 1, it =>
    if eqSentinel it v.endSentinel then some []
    else
      match it.incr v with
      | some it' => (drain v f it').map (it.deref :: ·)
      | none => none

/-- [range.split.overview]/1 The `subrange`s of a `split_view`, as position
pairs. At most `size + 1` subranges exist. -/
def toSubranges (v : View α) : Option (List (Nat × Nat)) :=
  drain v.begin.2 (v.base.length + 1) v.begin.1

/-- [range.split.overview]/1 The `subrange`s of a `split_view`, as element
sequences. -/
def toLists (v : View α) : Option (List (List α)) :=
  (toSubranges v).map fun rs => rs.map fun r => v.base.extract r.1 r.2

end Eq

/-- [range.split.overview]/2 `views::split(E, F)` with a range delimiter,
semantically. -/
def viewsSplit (e f : List α) : View α := View.ctor e f

/-- [range.split.overview]/2 `views::split(E, F)` with a single-element
delimiter (second deduction guide), semantically. -/
def viewsSplitElement (e : List α) (f : α) : View α := View.ctorElement e f

/-! ### Examples -/

/-- [range.split.overview]/3 (example) The output of
`for (auto word : views::split(str, ' ')) cout << string_view(word) << '*';`. -/
def examplePrint (str : String) : Option String :=
  (toLists (viewsSplitElement str.toList ' ')).map fun words =>
    String.join (words.map fun w => String.ofList w ++ "*")

/-- [range.split.overview]/1 The view produces the subranges given by the
reference semantics `splitSpec`. -/
def agrees [BEq α] (base pat : List α) : Bool :=
  toLists (viewsSplit base pat) == some (splitSpec base pat)

-- [range.split.overview]/3: prints `the*quick*brown*fox*`.
#guard examplePrint "the quick brown fox" == some "the*quick*brown*fox*"
#guard toSubranges (viewsSplitElement "the quick brown fox".toList ' ') ==
  some [(0, 3), (4, 9), (10, 15), (16, 19)]
#guard agrees "the quick brown fox".toList [' ']
#guard agrees "the  quick ".toList [' ']
#guard agrees " ".toList [' ']
#guard agrees "".toList [' ']
#guard agrees "abc".toList []
#guard agrees "a--b-c--".toList "--".toList
#guard agrees "--a----b-".toList "--".toList
#guard agrees "aaa".toList "aa".toList
#guard agrees "xabababy".toList "abab".toList
-- [range.split.view]/5: with an empty pattern, `find-next` advances by one.
#guard (viewsSplit [1, 2, 3] []).findNext 0 == (1, 1)
#guard (viewsSplit [1, 2, 3] []).findNext 3 == (3, 3)
#guard (viewsSplit [1, 0, 0, 2] [0, 0]).findNext 0 == (1, 3)
-- [range.split.iterator]/4: a trailing delimiter yields a trailing empty subrange.
#guard toLists (viewsSplitElement [1, 0, 2, 0] 0) == some [[1], [2], []]
#guard (Iter.ctor 2 (3, 4)).incr (viewsSplitElement [1, 0, 2, 0] 0) ==
  some { attached := true, cur := 4, next := (4, 4), trailingEmpty := true }
-- Incrementing a value-initialized iterator dereferences a null `parent_`.
#guard behaviorOf (({} : Iter).incr (viewsSplitElement [1, 0, 2, 0] 0)) == .undefined

end Split
end CppStd.Ranges.Part04
