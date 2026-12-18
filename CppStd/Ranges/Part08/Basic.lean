import CppStd.Core

/-!
# Shared model for the range adaptors of [range.stride] – [range.as.input]

The adaptors of this unit are specified by the draft in terms of an
underlying view `V`.  We model

* the *concepts* that `V` (and `const V`) model as Boolean data
  (`RangeConcepts`, `ViewType`), since every `requires`-clause, every
  `if constexpr` and every "see below" typedef of the unit is a function of
  those facts;
* the *abstract state* of an underlying range as the finite sequence of its
  elements (`List α`), an underlying iterator as its offset from
  `ranges::begin` (`Int`), and the underlying sentinel as the offset
  `ranges::distance(base)`.

Everything that is owned by another subclause is a minimal local definition
whose docstring names the owner.
-/

namespace CppStd.Ranges.Part08

/-! ## Iterator tags ([std.iterator.tags]) -/

/-- [std.iterator.tags]: the iterator category tags used by the "see below"
typedefs `iterator_concept` / `iterator_category` of this unit. -/
inductive IteratorTag where
  | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

namespace IteratorTag

/-- [std.iterator.tags]: position in the derivation chain
`input ← forward ← bidirectional ← random_access ← contiguous`. -/
def rank : IteratorTag → Nat
  | input => 0 | forward => 1 | bidirectional => 2 | randomAccess => 3 | contiguous => 4

/-- [concept.derived] applied to [std.iterator.tags]:
`derived_from<c, base>` for tag types. -/
def derivedFrom (c base : IteratorTag) : Bool := decide (base.rank ≤ c.rank)

/-- [std.iterator.tags]: derivation between tags is reflexive. -/
theorem derivedFrom_refl (c : IteratorTag) : c.derivedFrom c = true := by
  simp [derivedFrom]

/-- [std.iterator.tags]: derivation between tags is transitive. -/
theorem derivedFrom_trans {a b c : IteratorTag}
    (h₁ : a.derivedFrom b = true) (h₂ : b.derivedFrom c = true) : a.derivedFrom c = true := by
  simp [derivedFrom] at *; omega

end IteratorTag

/-! ## Concepts modeled by a range type -/

/-- The facts about a range type `R` that the `requires`-clauses and
`if constexpr` branches of this unit inspect.  Each field is the truth value
of the named concept or trait for `R`
([range.refinements], [range.sized], [range.approximately.sized],
[iterator.concepts], [iterator.cust], [iterator.traits]). -/
structure RangeConcepts where
  /-- `input_range<R>` ([range.refinements]). -/
  input : Bool := true
  /-- `forward_range<R>`. -/
  forward : Bool := false
  /-- `bidirectional_range<R>`. -/
  bidirectional : Bool := false
  /-- `random_access_range<R>`. -/
  randomAccess : Bool := false
  /-- `common_range<R>`. -/
  common : Bool := false
  /-- `sized_range<R>` ([range.sized]). -/
  sized : Bool := false
  /-- `approximately_sized_range<R>` ([range.approximately.sized]). -/
  approximatelySized : Bool := false
  /-- `equality_comparable<iterator_t<R>>`. -/
  iterEqualityComparable : Bool := false
  /-- `three_way_comparable<iterator_t<R>>`. -/
  iterThreeWayComparable : Bool := false
  /-- `sized_sentinel_for<sentinel_t<R>, iterator_t<R>>`. -/
  sizedSentinel : Bool := false
  /-- `sized_sentinel_for<iterator_t<R>, iterator_t<R>>`. -/
  sizedIterator : Bool := false
  /-- `indirectly_swappable<iterator_t<R>>`. -/
  indirectlySwappable : Bool := false
  /-- `default_initializable<iterator_t<R>>`. -/
  iterDefaultInitializable : Bool := false
  /-- `noexcept(ranges::iter_move(i))` for `i` of type `iterator_t<R>`
  ([iterator.cust.move]). -/
  nothrowIterMove : Bool := false
  /-- `noexcept(ranges::iter_swap(i, j))` for `iterator_t<R>`
  ([iterator.cust.swap]). -/
  nothrowIterSwap : Bool := false
  /-- `is_nothrow_move_constructible_v<range_rvalue_reference_t<R>>`. -/
  nothrowMoveConstructibleRvalueRef : Bool := false
  /-- `iterator_traits<iterator_t<R>>::iterator_category`
  ([iterator.traits]); meaningful when `forward` holds. -/
  category : IteratorTag := .input
  deriving Repr, DecidableEq, Inhabited

/-- [range.refinements], [range.approximately.sized]: the subsumption
relations between the range concepts that every range type satisfies. -/
structure RangeConcepts.Consistent (c : RangeConcepts) : Prop where
  forward_input : c.forward = true → c.input = true
  bidirectional_forward : c.bidirectional = true → c.forward = true
  randomAccess_bidirectional : c.randomAccess = true → c.bidirectional = true
  sized_approx : c.sized = true → c.approximatelySized = true

/-- The facts about a view type `V` and about `const V` used by this unit. -/
structure ViewType where
  /-- Concepts modeled by `V` itself. -/
  nonConst : RangeConcepts
  /-- Concepts modeled by `const V`, when `range<const V>` holds
  ([range.range]). -/
  const? : Option RangeConcepts := none
  /-- `simple-view<V>` ([range.utility.helpers]). -/
  simple : Bool := false
  /-- `copy_constructible<V>` ([concept.copyconstructible]). -/
  copyConstructible : Bool := true
  /-- `default_initializable<V>` ([concept.default.init]). -/
  defaultInitializable : Bool := true
  /-- `convertible_to<iterator_t<V>, iterator_t<const V>>`. -/
  iterConvertibleToConst : Bool := false
  /-- `convertible_to<sentinel_t<V>, sentinel_t<const V>>`. -/
  sentConvertibleToConst : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [range.utility.helpers]: `maybe-const<Const, V>` — the concepts of
`const V` if `Const`, of `V` otherwise (`none` if `const V` is not a
range). -/
def ViewType.maybeConst (V : ViewType) (Const : Bool) : Option RangeConcepts :=
  if Const then V.const? else some V.nonConst

/-- [range.utility.helpers]: `maybe-const<false, V>` is `V`. -/
theorem ViewType.maybeConst_false (V : ViewType) : V.maybeConst false = some V.nonConst := rfl

/-! ## Positions, `ranges::advance`, `ranges::distance` -/

/-! The abstract value of an iterator into an underlying sequence is its
offset from `ranges::begin`, an `Int` ([iterator.requirements.general]). -/

/-- [range.iter.op.advance]/1–3: `ranges::advance(i, n)`. -/
def advance (i : Int) (n : Int) : Int := i + n

/-- [range.iter.op.advance]/6–9: `ranges::advance(i, n, bound)`:
advances `i` by `n` but not past `bound`, and returns `n` minus the distance
actually traversed.  The result is `(new position, return value)`. -/
def advanceBounded (i : Int) (n : Int) (bound : Int) : Int × Int :=
  let step := if 0 ≤ n then min n (bound - i) else max n (bound - i)
  (i + step, n - step)

/-- [range.iter.op.advance]/9: the return value is the part of `n` that was
not traversed. -/
theorem advanceBounded_snd (i n bound : Int) :
    (advanceBounded i n bound).2 = n - ((advanceBounded i n bound).1 - i) := by
  simp [advanceBounded]; omega

/-- [range.iter.op.advance]/7: a forward bounded advance never passes the
bound when it starts at or before it. -/
theorem advanceBounded_le (i n bound : Int) (hn : 0 ≤ n) (hi : i ≤ bound) :
    i ≤ (advanceBounded i n bound).1 ∧ (advanceBounded i n bound).1 ≤ bound := by
  simp only [advanceBounded, hn, ↓reduceIte, Int.min_def]; split <;> constructor <;> omega

/-- Dereference of an underlying iterator at offset `i` in a sequence;
`none` models the undefined behavior of dereferencing a non-dereferenceable
iterator ([iterator.requirements.general]). -/
def derefAt {α : Type} (l : List α) (i : Int) : Option α :=
  if 0 ≤ i then l[i.toNat]? else none

/-- [iterator.cust.swap]: effect of `ranges::iter_swap(x, y)` on the
underlying sequence when `x`, `y` are the offsets of two dereferenceable
iterators; `none` if either is not dereferenceable. -/
def iterSwapAt {α : Type} (l : List α) (x y : Int) : Option (List α) :=
  match derefAt l x, derefAt l y with
  | some a, some b => some ((l.set x.toNat b).set y.toNat a)
  | _, _ => none

/-- [iterator.cust.swap]: `iter_swap` preserves the length of the
sequence. -/
theorem iterSwapAt_length {α : Type} (l l' : List α) (x y : Int)
    (h : iterSwapAt l x y = some l') : l'.length = l.length := by
  unfold iterSwapAt at h
  split at h
  · cases h; simp
  · cases h

/-! ## Helpers owned by other subclauses -/

/-- [range.adaptor.helpers]: exposition-only `div-ceil(num, denom)`:
```
I r = num / denom;
if (num % denom) ++r;
return r;
```
with C++ (truncating) `/` and `%` ([expr.mul]). -/
def divCeil (num denom : Int) : Int :=
  let r := num.tdiv denom
  if num.tmod denom ≠ 0 then r + 1 else r

/-- [range.adaptor.helpers]: for non-negative `num` and positive `denom`,
`div-ceil` is the ceiling of the quotient: the least `q` with
`num ≤ denom * q`. -/
theorem divCeil_spec (num denom : Int) (hn : 0 ≤ num) (hd : 0 < denom) :
    num ≤ denom * divCeil num denom ∧ denom * (divCeil num denom - 1) < num := by
  have h1 := Int.tdiv_eq_ediv_of_nonneg (b := denom) hn
  have h2 := Int.tmod_eq_emod_of_nonneg (b := denom) hn
  have h3 := Int.mul_ediv_add_emod num denom
  have h4 := Int.emod_nonneg num (Int.ne_of_gt hd)
  have h5 := Int.emod_lt_of_pos num hd
  unfold divCeil
  rw [h1, h2]
  generalize num / denom = q at *
  generalize num % denom = r at *
  subst h3
  by_cases hr : r = 0
  · subst hr
    simp only [ne_eq, not_true_eq_false, ite_false]
    refine ⟨by omega, ?_⟩
    rw [Int.mul_sub, Int.mul_one]; omega
  · simp only [ne_eq, hr, not_false_eq_true, ite_true]
    constructor
    · rw [Int.mul_add]; omega
    · have : denom * (q + 1 - 1) = denom * q := by congr 1; omega
      rw [this]; omega

/-- [ranges.syn]: exposition-only `to-unsigned-like(t)`: explicit conversion
of a non-negative integer-like value to the corresponding unsigned
type. -/
def toUnsignedLike (t : Int) : Nat := t.toNat

/-- [default.sentinel]: the value `default_sentinel` of the empty type
`default_sentinel_t`. -/
inductive DefaultSentinel where
  | defaultSentinel
  deriving Repr, DecidableEq, Inhabited

/-- [range.all]: `views::all_t<R>` — the kind of view `views::all` wraps an
expression of type `R` in. Used by the deduction guides of this unit. -/
inductive AllT where
  /-- `R` is already a view: `decay_t<R>`. -/
  | decayCopy
  /-- lvalue non-view range: `ref_view`. -/
  | refView
  /-- rvalue non-view range: `owning_view`. -/
  | owningView
  deriving Repr, DecidableEq, Inhabited

/-- [range.all.general]/2: `views::all(E)` selects the first viable of
`decay-copy(E)` (if a view), `ref_view{E}` (if an lvalue), else
`owning_view{E}`. -/
def allT (isView isLvalue : Bool) : AllT :=
  if isView then .decayCopy else if isLvalue then .refView else .owningView

/-- [expr.cmp], [cmp.categories]: lexicographic three-way comparison of two
tuples of offsets, as performed by `tuple`'s `operator<=>` ([tuple.rel]). -/
def lexCompare : List Int → List Int → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else lexCompare as bs

/-- [tuple.rel]: `x <=> x` is `equal`. -/
theorem lexCompare_self (l : List Int) : lexCompare l l = .eq := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [lexCompare, ih]

end CppStd.Ranges.Part08
