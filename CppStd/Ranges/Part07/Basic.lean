import CppStd.Core

/-!
# Shared model for [range.chunk], [range.slide], [range.chunk.by]

The underlying range `V` of each adaptor is modelled by the finite sequence
of its elements (`List α`).  An iterator of the underlying range is a
position (an `Int` offset from `ranges::begin`), the sentinel is the
position one past the last element, and `range_difference_t<V>` is `Int`.
Concepts that the draft uses to select between overloads or to constrain
members are recorded in `RangeConcepts`/`ViewType`.
-/

namespace CppStd.Ranges.Part07

/-! ## Prerequisites owned by other subclauses -/

/-- [std.iterator.tags]: the iterator category tags that `iterator_concept`
and `iterator_category` can denote in this unit. -/
inductive IterTag where
  | input | forward | bidirectional | randomAccess
  deriving Repr, DecidableEq

/-- Which of the concepts of [range.refinements], [range.sized],
[range.approximately.sized], [iterator.concept.sizedsentinel],
[concept.copyconstructible], [cmp.concept] and [alg.req.ind.swap] a range
type (`V`, `const V`, or `Base`) models.  These are facts about the template
argument and therefore parameters of this unit. -/
structure RangeConcepts where
  /-- `input_range` ([range.refinements]). -/
  input : Bool := true
  /-- `forward_range`. -/
  forward : Bool
  /-- `bidirectional_range`. -/
  bidirectional : Bool
  /-- `random_access_range`. -/
  randomAccess : Bool
  /-- `common_range`. -/
  common : Bool
  /-- `sized_range` ([range.sized]). -/
  sized : Bool
  /-- `approximately_sized_range` ([range.approximately.sized]). -/
  approximatelySized : Bool
  /-- `sized_sentinel_for<sentinel_t<R>, iterator_t<R>>`. -/
  sizedSentinel : Bool
  /-- `sized_sentinel_for<iterator_t<R>, iterator_t<R>>`. -/
  sizedIter : Bool
  /-- `three_way_comparable<iterator_t<R>>` ([cmp.concept]). -/
  threeWayComparableIter : Bool
  /-- `indirectly_swappable<iterator_t<R>>` ([alg.req.ind.swap]). -/
  indirectlySwappable : Bool
  deriving Repr, DecidableEq

/-- The subsumption relations between the range concepts
([range.refinements], [range.sized], [range.approximately.sized]). -/
def RangeConcepts.Consistent (c : RangeConcepts) : Prop :=
  (c.forward → c.input) ∧ (c.bidirectional → c.forward) ∧
  (c.randomAccess → c.bidirectional) ∧ (c.sized → c.approximatelySized) ∧
  (c.randomAccess → c.sizedIter)

/-- [range.refinements]: consistency of a concept record is decidable. -/
instance (c : RangeConcepts) : Decidable c.Consistent := by
  unfold RangeConcepts.Consistent; infer_instance

/-- Facts about a view type `V` used by the `requires`-clauses of this unit. -/
structure ViewType where
  /-- Concepts modelled by `V`. -/
  self : RangeConcepts
  /-- Concepts modelled by `const V`, or `none` if `const V` is not a range. -/
  constSelf : Option RangeConcepts
  /-- *simple-view*`<V>` ([range.utility.helpers]). -/
  simpleView : Bool
  /-- `copy_constructible<V>` ([concept.copyconstructible]). -/
  copyConstructible : Bool
  /-- `convertible_to<iterator_t<V>, iterator_t<const V>>`. -/
  iterConvertibleToConst : Bool
  /-- `convertible_to<sentinel_t<V>, sentinel_t<const V>>`. -/
  sentConvertibleToConst : Bool
  deriving Repr, DecidableEq

/-- *maybe-const*`<Const, V>` ([ranges.syn]) at the level of modelled
concepts: `const V` if `Const`, else `V`. -/
def ViewType.maybeConst (V : ViewType) (Const : Bool) : Option RangeConcepts :=
  if Const then V.constSelf else some V.self

/-- A test of a concept on `const V`; false when `const V` is not a range. -/
def ViewType.constModels (V : ViewType) (p : RangeConcepts → Bool) : Bool :=
  match V.constSelf with
  | some c => p c
  | none => false

/-- A test of a concept on *maybe-const*`<Const, V>`; this is the form of
the paired `requires C<V>` / `const requires C<const V>` overloads. -/
def ViewType.models (V : ViewType) (Const : Bool) (p : RangeConcepts → Bool) : Bool :=
  if Const then V.constModels p else p V.self

/-- The `iterator_concept` rule shared by [range.chunk.fwd.iter]/1 and
[range.slide.iterator]/1: `random_access_iterator_tag` if *Base* models
`random_access_range`, otherwise `bidirectional_iterator_tag` if it models
`bidirectional_range`, otherwise `forward_iterator_tag`. -/
def iteratorConceptRAB (base : RangeConcepts) : IterTag :=
  if base.randomAccess then .randomAccess
  else if base.bidirectional then .bidirectional
  else .forward

/-- Result of a library call: the value, or the behavior class that results
from violating a *Preconditions* element ([structure.specifications]/3:
violating a precondition is undefined behavior). -/
abbrev Checked (β : Type) := Except BehaviorClass β

/-- [structure.specifications]/3: evaluate `f` if the precondition `pre`
holds; otherwise the behavior is undefined. -/
def expects (pre : Prop) [Decidable pre] (f : Checked β) : Checked β :=
  if pre then f else .error .undefined

/-- A checked operation (`Checked`, [structure.specifications] *Preconditions*) that completed normally had its precondition satisfied. -/
theorem expects_ok {pre : Prop} [Decidable pre] {f : Checked β} {b : β}
    (h : expects pre f = .ok b) : pre := by
  unfold expects at h; split at h
  · assumption
  · cases h

/-- Address of a view object, as produced by `addressof` ([specialized.addressof]).
Iterators of [range.chunk.view.input] and [range.chunk.by.view] store one. -/
abbrev Addr := Nat

/-- `ranges::begin(base_)` ([range.access.begin]) in the position model. -/
def rbegin (_ : List α) : Int := 0

/-- `ranges::end(base_)` ([range.access.end]) in the position model. -/
def rend (l : List α) : Int := l.length

/-- `ranges::distance(base_)` ([range.iter.op.distance]). -/
def distance (l : List α) : Int := l.length

/-- `*i` for an iterator `i` of the underlying range ([iterator.cpp17]):
defined only for dereferenceable positions. -/
def elemAt (l : List α) (p : Int) : Option α :=
  if 0 ≤ p then l[p.toNat]? else none

/-- [range.iter.op.advance]/6–9: `ranges::advance(i, n, bound)`.  Moves `i`
by `n` steps but not beyond `bound`; returns the new iterator and
`n - M`, where `M` is the number of steps actually taken. -/
def advanceBounded (i : Int) (n : Int) (bound : Int) : Int × Int :=
  let m := if 0 ≤ n then min n (bound - i) else max n (bound - i)
  (i + m, n - m)

/-- [range.iter.op.advance]/6: precondition of `ranges::advance(i, n, bound)`:
`bound` is reachable from `i` in the direction of `n`. -/
def advanceBounded_pre (i : Int) (n : Int) (bound : Int) : Prop :=
  if 0 ≤ n then i ≤ bound else bound ≤ i

/-- [range.iter.op.next]/3: `ranges::next(i, n, bound)`. -/
def nextBounded (i : Int) (n : Int) (bound : Int) : Int := (advanceBounded i n bound).1

/-- [range.iter.op.prev]/3: `ranges::prev(i, n, bound)`, i.e.
`ranges::advance(i, -n, bound)`. -/
def prevBounded (i : Int) (n : Int) (bound : Int) : Int := i - min n (i - bound)

/-- [range.iter.op.advance]/6: advancing forwards towards `bound` does not pass it. -/
theorem advanceBounded_fst_le {i n bound : Int} (hn : 0 ≤ n) (_h : i ≤ bound) :
    (advanceBounded i n bound).1 ≤ bound := by
  show i + (if 0 ≤ n then min n (bound - i) else max n (bound - i)) ≤ bound
  simp only [hn, ↓reduceIte]; omega

/-- [range.iter.op.advance]/7: the returned remaining distance is non-negative for `n ≥ 0`. -/
theorem advanceBounded_snd_nonneg {i n bound : Int} (hn : 0 ≤ n) :
    0 ≤ (advanceBounded i n bound).2 := by
  show 0 ≤ n - (if 0 ≤ n then min n (bound - i) else max n (bound - i))
  simp only [hn, ↓reduceIte]; omega

/-- [range.subrange]: a `subrange(first, last)` of the underlying range. -/
structure Subrange where
  first : Int
  last : Int
  deriving Repr, DecidableEq

/-- The elements denoted by a subrange of the underlying sequence. -/
def Subrange.elems (l : List α) (s : Subrange) : List α :=
  (l.drop s.first.toNat).take (s.last - s.first).toNat

/-- [range.take.overview]: `views::take(subrange(first, last), n)` denotes the
first `min(n, last - first)` elements of the subrange. -/
def takeSubrange (first last : Int) (n : Int) : Subrange :=
  ⟨first, min (first + n) last⟩

/-- [range.counted]: `views::counted(i, n)` denotes the `n` elements starting
at `i`. -/
def counted (i : Int) (n : Int) : Subrange := ⟨i, i + n⟩

/-- Result of `end()` members whose return type depends on the modelled
concepts: an iterator, a sentinel of the adaptor, or `default_sentinel`
([default.sentinel]). -/
inductive EndResult (I S : Type) where
  | iterator (i : I)
  | sentinel (s : S)
  | defaultSentinel
  deriving Repr, DecidableEq

/-- *div-ceil* ([range.chunk.view.input], exposition-only):
`I r = num / denom; if (num % denom) ++r; return r;` with the truncating
division and remainder of [expr.mul]/4. -/
def divCeil (num denom : Int) : Int :=
  let r := num.tdiv denom
  if num.tmod denom ≠ 0 then r + 1 else r

#guard divCeil 5 2 = 3
#guard divCeil 4 2 = 2
#guard divCeil 0 3 = 0
#guard divCeil 7 3 = 3

/-- Uniqueness of quotient and remainder, in the form used below. -/
theorem ediv_eq_of {x n q r : Int} (hx : x = r + n * q) (h0 : 0 ≤ r) (h1 : r < n) :
    x / n = q := by
  have hn : n ≠ 0 := by omega
  rw [hx, Int.add_mul_ediv_left _ _ hn, Int.ediv_eq_zero_of_lt h0 h1]; omega

/-- For a non-negative numerator and positive denominator *div-ceil* is the
ceiling of the quotient. -/
theorem divCeil_eq {a n : Int} (ha : 0 ≤ a) (hn : 0 < n) :
    divCeil a n = (a + n - 1) / n := by
  unfold divCeil
  simp only [Int.tdiv_eq_ediv_of_nonneg ha, Int.tmod_eq_emod_of_nonneg ha]
  have hq := Int.emod_add_mul_ediv a n
  have hr0 := Int.emod_nonneg a (Int.ne_of_gt hn)
  have hr1 := Int.emod_lt_of_pos a hn
  generalize a / n = q at *
  generalize a % n = r at *
  split
  · next h =>
    symm; apply ediv_eq_of (r := r - 1) _ (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one]; omega
  · next h =>
    have h0 : r = 0 := by simpa using h
    symm; apply ediv_eq_of (r := n - 1) _ (by omega) (by omega)
    omega

/-- *div-ceil* really is a ceiling: `n * (r - 1) < a ≤ n * r`. -/
theorem divCeil_spec {a n : Int} (ha : 0 ≤ a) (hn : 0 < n) :
    a ≤ n * divCeil a n ∧ n * (divCeil a n - 1) < a := by
  rw [divCeil_eq ha hn]
  have h1 := Int.emod_add_mul_ediv (a + n - 1) n
  have h2 := Int.emod_nonneg (a + n - 1) (Int.ne_of_gt hn)
  have h3 := Int.emod_lt_of_pos (a + n - 1) hn
  generalize (a + n - 1) / n = q at *
  generalize (a + n - 1) % n = r at *
  have : n * (q - 1) = n * q - n := by rw [Int.mul_sub, Int.mul_one]
  omega

/-- Removing one full chunk lowers *div-ceil* by one. -/
theorem divCeil_sub {a n : Int} (ha : n ≤ a) (hn : 0 < n) :
    divCeil (a - n) n + 1 = divCeil a n := by
  rw [divCeil_eq (by omega) hn, divCeil_eq (by omega) hn]
  have h1 := Int.emod_add_mul_ediv (a - n + n - 1) n
  have h2 := Int.emod_nonneg (a - n + n - 1) (Int.ne_of_gt hn)
  have h3 := Int.emod_lt_of_pos (a - n + n - 1) hn
  generalize (a - n + n - 1) / n = q at *
  generalize (a - n + n - 1) % n = r at *
  symm; apply ediv_eq_of (r := r) _ h2 h3
  rw [Int.mul_add, Int.mul_one]; omega

/-- *div-ceil* ([range.chunk.view.input]): `div-ceil(0, n)` is `0`. -/
theorem divCeil_zero (n : Int) : divCeil 0 n = 0 := by
  simp [divCeil]

/-- A non-empty numerator not exceeding the denominator rounds up to one. -/
theorem divCeil_small {a n : Int} (ha : 0 < a) (han : a ≤ n) : divCeil a n = 1 := by
  rw [divCeil_eq (by omega) (by omega)]
  apply ediv_eq_of (r := a - 1) _ (by omega) (by omega)
  omega

/-- *to-unsigned-like* ([ranges.syn]): explicit conversion to the
corresponding unsigned-integer-like type, i.e. reduction modulo `2^w`
([conv.integral]/3) where `w` is the width of that type. -/
def toUnsignedLike (w : Nat) (x : Int) : Nat := (x % (2 : Int) ^ w).toNat

/-- *to-unsigned-like* preserves representable non-negative values. -/
theorem toUnsignedLike_of_nonneg {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) :
    (toUnsignedLike w x : Int) = x := by
  unfold toUnsignedLike
  rw [Int.emod_eq_of_lt h0 h1]; omega

/-- [range.adaptor.object]/1: a range adaptor closure object `C`; applying it
to a range `R` is written `C(R)` or `R | C`. -/
structure AdaptorClosure (ρ σ : Type) where
  apply : ρ → σ

/-- [range.adaptor.object]/1: `R | C` is equivalent to `C(R)`. -/
def pipe (r : ρ) (c : AdaptorClosure ρ σ) : σ := c.apply r

end CppStd.Ranges.Part07
