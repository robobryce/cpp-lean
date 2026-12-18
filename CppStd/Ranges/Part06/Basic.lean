import CppStd.Core

/-!
# [range.zip] – [range.adjacent.transform]: shared local vocabulary

Notions owned by other subclauses that the zip/adjacent family of range
adaptors needs.  Each is a minimal local model; its docstring names the owning
subclause.
-/

namespace CppStd.Ranges.Part06

/-! ## Iterator tags and range concepts (type level) -/

/-- [std.iterator.tags] The iterator category tags; also used to name the
strongest of the concepts `input_range` … `contiguous_range`
([range.refinements]) that a range type models. -/
inductive IterTag where
  | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

namespace IterTag

/-- [std.iterator.tags] Position in the derivation chain
`input_iterator_tag ← forward_iterator_tag ← … ← contiguous_iterator_tag`. -/
def rank : IterTag → Nat
  | input => 0 | forward => 1 | bidirectional => 2 | randomAccess => 3 | contiguous => 4

/-- [concept.derived] `derived_from<c, base>` restricted to iterator tags. -/
def derivedFrom (c base : IterTag) : Bool := decide (base.rank ≤ c.rank)

/-- [concept.derived] `derived_from` on tags is reflexive. -/
theorem derivedFrom_refl (c : IterTag) : c.derivedFrom c = true := by
  simp [derivedFrom]

/-- [concept.derived] `derived_from` on tags is transitive. -/
theorem derivedFrom_trans {a b c : IterTag} (h₁ : a.derivedFrom b = true)
    (h₂ : b.derivedFrom c = true) : a.derivedFrom c = true := by
  simp [derivedFrom] at *; omega

end IterTag

/-- [range.range], [range.refinements], [range.sized], [iterator.concepts]
The compile-time properties of one (possibly const-qualified) range type `R`
that the adaptors of this unit inspect. -/
structure RangeTraits where
  /-- Strongest of `input_range` … `contiguous_range` modeled by `R`. -/
  concept : IterTag := .input
  /-- `iterator_traits<iterator_t<R>>::iterator_category`. -/
  category : IterTag := .input
  /-- `common_range<R>` ([range.refinements]). -/
  common : Bool := false
  /-- `sized_range<R>` ([range.sized]). -/
  sized : Bool := false
  /-- `approximately_sized_range<R>` ([range.approximately.sized]). -/
  approxSized : Bool := false
  /-- `equality_comparable<iterator_t<R>>`. -/
  iterEqComparable : Bool := true
  /-- `three_way_comparable<iterator_t<R>>`. -/
  iterThreeWay : Bool := false
  /-- `sized_sentinel_for<iterator_t<R>, iterator_t<R>>`. -/
  iterSized : Bool := false
  /-- `indirectly_swappable<iterator_t<R>>`. -/
  swappable : Bool := false
  /-- `noexcept(ranges::iter_move(declval<const iterator_t<R>&>()))`. -/
  nothrowIterMove : Bool := false
  /-- `is_nothrow_move_constructible_v<range_rvalue_reference_t<R>>`. -/
  nothrowMoveRvalueRef : Bool := false
  /-- `noexcept(ranges::iter_swap(i, j))` for iterators of `R`. -/
  nothrowIterSwap : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace RangeTraits
/-- [range.refinements] `forward_range<R>`. -/
def isForward (r : RangeTraits) : Bool := r.concept.derivedFrom .forward
/-- [range.refinements] `bidirectional_range<R>`. -/
def isBidirectional (r : RangeTraits) : Bool := r.concept.derivedFrom .bidirectional
/-- [range.refinements] `random_access_range<R>`. -/
def isRandomAccess (r : RangeTraits) : Bool := r.concept.derivedFrom .randomAccess
end RangeTraits

/-- [range.view], [range.utility.helpers] The compile-time properties of a
view type `V` together with those of `const V`. -/
structure ViewTraits where
  /-- Properties of `V`. -/
  nonConst : RangeTraits
  /-- Properties of `const V`; `none` when `range<const V>` is false. -/
  const : Option RangeTraits
  /-- `view<V>` ([range.view]). -/
  isView : Bool := true
  /-- *`simple-view`*`<V>` ([range.utility.helpers]). -/
  simple : Bool
  /-- `convertible_to<iterator_t<V>, iterator_t<const V>>`. -/
  iterConvertible : Bool := true
  /-- `convertible_to<sentinel_t<V>, sentinel_t<const V>>`. -/
  sentConvertible : Bool := true
  /-- `sentinel_for<sentinel_t<maybe-const<Const, V>>,
  iterator_t<maybe-const<OtherConst, V>>>`, as a function of
  `Const` and `OtherConst`. -/
  sentinelFor : Bool → Bool → Bool := fun _ _ => true
  /-- `sized_sentinel_for<sentinel_t<maybe-const<Const, V>>,
  iterator_t<maybe-const<OtherConst, V>>>`. -/
  sizedSentinelFor : Bool → Bool → Bool := fun _ _ => false
  /-- `copy_constructible<V>`. -/
  copyConstructible : Bool := true
  /-- `default_initializable<V>`. -/
  defaultInitializable : Bool := true

namespace ViewTraits

/-- [range.utility.helpers] Traits of *`maybe-const`*`<Const, V>`: `const V`
if `Const`, else `V`; `none` if that type is not a range. -/
def mc (v : ViewTraits) (c : Bool) : Option RangeTraits := if c then v.const else some v.nonConst

/-- A view whose const and non-const flavours have identical range
properties and iterator types (a *`simple-view`*), e.g. `ref_view<vector<T>>`
or `ref_view<list<T>>`. -/
def simpleOf (r : RangeTraits) : ViewTraits :=
  { nonConst := r, const := some r, simple := true,
    sizedSentinelFor := fun _ _ => r.iterSized && r.common }

end ViewTraits

/-- [range.utility.helpers] A fold `(C<maybe-const<Const, Views>> && ...)`
of a range concept over a pack of views. A view whose
*`maybe-const`* type is not a range fails the fold. -/
def allModel (c : Bool) (vs : List ViewTraits) (p : RangeTraits → Bool) : Bool :=
  vs.all fun v => match v.mc c with
    | some r => p r
    | none => false

/-- [range.utility.helpers] *`all-random-access`*`<Const, Views...>`. -/
def allRandomAccess (c : Bool) (vs : List ViewTraits) : Bool := allModel c vs (·.isRandomAccess)
/-- [range.utility.helpers] *`all-bidirectional`*`<Const, Views...>`. -/
def allBidirectional (c : Bool) (vs : List ViewTraits) : Bool := allModel c vs (·.isBidirectional)
/-- [range.utility.helpers] *`all-forward`*`<Const, Views...>`. -/
def allForward (c : Bool) (vs : List ViewTraits) : Bool := allModel c vs (·.isForward)

/-- Traits of `std::vector<T>` viewed through `views::all` (contiguous,
common, sized); used in the draft's examples. -/
def vectorTraits : RangeTraits :=
  { concept := .contiguous, category := .randomAccess, common := true, sized := true,
    approxSized := true, iterThreeWay := true, iterSized := true, swappable := true,
    nothrowIterMove := true, nothrowMoveRvalueRef := true, nothrowIterSwap := true }

/-- Traits of `std::list<T>` viewed through `views::all` (bidirectional,
common, sized); used in the draft's examples. -/
def listTraits : RangeTraits :=
  { concept := .bidirectional, category := .bidirectional, common := true, sized := true,
    approxSized := true, swappable := true,
    nothrowIterMove := true, nothrowMoveRvalueRef := true, nothrowIterSwap := true }

/-! ## Value-level model of a range and its iterators -/

/-- [range.range], [iterator.concepts], [iterator.cust] The run-time
behaviour of one view: its iterator and sentinel values and the operations
on them.  Element storage lives in a separate `Store` so that `iter_swap`
can be expressed.  Operations that are only required by stronger concepts
are total functions here; whether a member using them exists is decided at
the type level (`RangeTraits`). -/
structure Range where
  /-- `iterator_t<V>`. -/
  Iter : Type
  /-- `sentinel_t<V>`. -/
  Sent : Type
  /-- `range_reference_t<V>`. -/
  Elem : Type
  /-- `range_rvalue_reference_t<V>`. -/
  RRef : Type
  /-- The state of the underlying elements. -/
  Store : Type
  /-- Initial element state. -/
  init : Store
  /-- `ranges::begin(v)`. -/
  begin : Iter
  /-- `ranges::end(v)`. -/
  end_ : Sent
  /-- `ranges::end(v)` as an iterator, when `common_range<V>`. -/
  endIter : Option Iter
  /-- `ranges::size(v)` ([range.prim.size]). -/
  size : Nat
  /-- `ranges::reserve_hint(v)` ([range.prim.size.hint]). -/
  reserveHint : Nat
  /-- `*i`; `none` when `i` is not dereferenceable. -/
  deref : Store → Iter → Option Elem
  /-- `ranges::iter_move(i)` ([iterator.cust.move]). -/
  iterMove : Store → Iter → Option RRef
  /-- `++i`. -/
  next : Iter → Iter
  /-- `--i`. -/
  prev : Iter → Iter
  /-- `i + n` ([random.access.iterators]). -/
  advance : Iter → Int → Iter
  /-- `i == j`. -/
  ieq : Iter → Iter → Bool
  /-- `i <=> j` (synthesized from `<` if need be, [expos.only.entity]). -/
  icmp : Iter → Iter → Ordering
  /-- `i - j`. -/
  idist : Iter → Iter → Int
  /-- `i == s`. -/
  seq : Iter → Sent → Bool
  /-- `i - s`. -/
  sdist : Iter → Sent → Int
  /-- `ranges::iter_swap(i, j)` ([iterator.cust.swap]). -/
  swap : Store → Iter → Iter → Store
  /-- `i` is incrementable ([iterator.concept.winc]). -/
  incrementable : Iter → Bool
  /-- `i` is decrementable ([iterator.concept.bidir]). -/
  decrementable : Iter → Bool
  /-- `i + n` has well-defined behavior. -/
  advanceable : Iter → Int → Bool

/-- A `Range` backed by a list: iterators are positions `0 … length`, the
sentinel is `length`.  `common` selects whether the range models
`common_range`. -/
@[reducible] def Range.ofList {α : Type} (xs : List α) (common : Bool := true) : Range where
  Iter := Nat
  Sent := Nat
  Elem := α
  RRef := α
  Store := List α
  init := xs
  begin := 0
  end_ := xs.length
  endIter := if common then some xs.length else none
  size := xs.length
  reserveHint := xs.length
  deref st i := st[i]?
  iterMove st i := st[i]?
  next i := i + 1
  prev i := i - 1
  advance i n := ((i : Int) + n).toNat
  ieq i j := i == j
  icmp i j := compare i j
  idist i j := (i : Int) - (j : Int)
  seq i s := i == s
  sdist i s := (i : Int) - (s : Int)
  swap st i j := match st[i]?, st[j]? with
    | some a, some b => (st.set i b).set j a
    | _, _ => st
  incrementable i := decide (i < xs.length)
  decrementable i := decide (0 < i)
  advanceable i n := decide (0 ≤ (i : Int) + n ∧ (i : Int) + n ≤ xs.length)

/-! ## Tuples ([tuple], [range.utility.helpers]) -/

/-- [tuple.tuple] `tuple<T...>` for a pack of `n` types: a dependent
function on the index. -/
abbrev Tuple {n : Nat} (T : Fin n → Type) : Type := (i : Fin n) → T i

/-- [range.utility.helpers] *`tuple-transform`*`(f, t)` for a callable
`f` whose result may fail (dereferencing a non-dereferenceable iterator):
the tuple of results, defined only when every component is. -/
def optTuple {n : Nat} {T : Fin n → Type} (f : (i : Fin n) → Option (T i)) : Option (Tuple T) :=
  if h : ∀ i, (f i).isSome = true then some (fun i => (f i).get (h i)) else none

/-- [range.utility.helpers] `optTuple` returns exactly the componentwise
values. -/
theorem optTuple_eq_some {n : Nat} {T : Fin n → Type} {f : (i : Fin n) → Option (T i)}
    {t : Tuple T} (h : optTuple f = some t) (i : Fin n) : f i = some (t i) := by
  unfold optTuple at h
  split at h
  · cases h; simp
  · cases h

/-- "there exists an integer `0 ≤ i < n` such that …". -/
def anyIdx (n : Nat) (p : Fin n → Bool) : Bool := (List.finRange n).any p
/-- "for every integer `0 ≤ i < n` …". -/
def allIdx (n : Nat) (p : Fin n → Bool) : Bool := (List.finRange n).all p

/-- `anyIdx` decides the existential. -/
theorem anyIdx_iff {n : Nat} {p : Fin n → Bool} : anyIdx n p = true ↔ ∃ i, p i = true := by
  simp [anyIdx]

/-- `allIdx` decides the universal. -/
theorem allIdx_iff {n : Nat} {p : Fin n → Bool} : allIdx n p = true ↔ ∀ i, p i = true := by
  simp [allIdx]

/-- [tuple.rel] `t <=> u` on tuples: lexicographic, i.e. the first
component comparison that is not `equal`. -/
def lexCmp (cs : List Ordering) : Ordering := (cs.find? (· != .eq)).getD .eq

/-! ## "the value with the smallest absolute value" -/

/-- Of two values, the one with the smaller absolute value (the first on a
tie). -/
def absMin (a b : Int) : Int := if b.natAbs < a.natAbs then b else a

/-- [range.zip.iterator]/18, [range.zip.sentinel]/5 A value with the smallest
absolute value among the given ones (0 for an empty list, which does not
occur since `sizeof...(Views) > 0`). -/
def smallestAbs : List Int → Int
  | [] => 0
  | d :: ds => ds.foldl absMin d

/-- [range.zip.iterator]/18 What "the value with the smallest absolute value
among `ds`" means. -/
def IsSmallestAbs (ds : List Int) (d : Int) : Prop :=
  d ∈ ds ∧ ∀ e ∈ ds, d.natAbs ≤ e.natAbs

theorem foldl_absMin (ds : List Int) : ∀ d,
    (ds.foldl absMin d = d ∨ ds.foldl absMin d ∈ ds) ∧
    (ds.foldl absMin d).natAbs ≤ d.natAbs ∧
    ∀ e ∈ ds, (ds.foldl absMin d).natAbs ≤ e.natAbs := by
  induction ds with
  | nil => intro d; simp
  | cons e es ih =>
    intro d
    have h1 : (absMin d e).natAbs ≤ d.natAbs ∧ (absMin d e).natAbs ≤ e.natAbs ∧
        (absMin d e = d ∨ absMin d e = e) := by
      unfold absMin
      split
      · exact ⟨by omega, by omega, Or.inr rfl⟩
      · exact ⟨by omega, by omega, Or.inl rfl⟩
    obtain ⟨ha, hb, hc⟩ := ih (absMin d e)
    simp only [List.foldl_cons]
    refine ⟨?_, by omega, ?_⟩
    · rcases ha with ha | ha
      · rcases h1.2.2 with h2 | h2
        · left; rw [ha, h2]
        · right; rw [ha, h2]; simp
      · right; simp [ha]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact hc x hx

/-- [range.zip.iterator]/18 `smallestAbs` returns a value with the smallest
absolute value among a non-empty list. -/
theorem smallestAbs_spec {ds : List Int} (h : ds ≠ []) : IsSmallestAbs ds (smallestAbs ds) := by
  cases ds with
  | nil => exact absurd rfl h
  | cons d ds =>
    obtain ⟨ha, hb, hc⟩ := foldl_absMin ds d
    refine ⟨?_, ?_⟩
    · simp only [smallestAbs]
      rcases ha with ha | ha
      · rw [ha]; simp
      · simp [ha]
    · intro e he
      simp only [smallestAbs]
      rcases List.mem_cons.1 he with rfl | he
      · exact hb
      · exact hc e he

/-- [range.zip.iterator]/18 All values with the smallest absolute value
agree up to sign. -/
theorem IsSmallestAbs.natAbs_unique {ds : List Int} {a b : Int}
    (ha : IsSmallestAbs ds a) (hb : IsSmallestAbs ds b) : a.natAbs = b.natAbs :=
  Nat.le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

/-! ## Traversal and exceptions -/

/-- [stmt.ranged] The elements visited by a range-based `for` over a range
whose iterator starts at `it`: stop when the iterator compares equal to the
end, otherwise dereference and increment.  `fuel` bounds the number of
steps. -/
def collect {I E : Type} (atEnd : I → Bool) (deref : I → Option E) (next : I → I) :
    Nat → I → List E
  | 0, _ => []
  | fuel + 1, it =>
    if atEnd it then [] else
      match deref it with
      | some e => e :: collect atEnd deref next fuel (next it)
      | none => []

/-- [stmt.ranged] Traversing with a post-composed dereference yields the
mapped elements. -/
theorem collect_map {I E F : Type} (g : E → F) (atEnd : I → Bool) (deref : I → Option E)
    (next : I → I) (fuel : Nat) (it : I) :
    collect atEnd (fun i => (deref i).map g) next fuel it =
      (collect atEnd deref next fuel it).map g := by
  induction fuel generalizing it with
  | zero => rfl
  | succ k ih =>
    simp only [collect]
    split
    · rfl
    · cases h : deref it with
      | none => simp
      | some e => simp [ih]

/-- [iterator.requirements.general] The value held by an iterator object:
a proper value or a singular one. -/
inductive IterState (I : Type) where
  | value (i : I)
  | singular

/-- [range.zip.iterator]/3, [range.adjacent.iterator]/2 Invoking a non-const
member function `op` (which may exit via an exception `ε`) on an iterator
holding `i`: on normal completion the iterator holds the result; if the
invocation exits via an exception the iterator acquires a singular value. -/
def runNonConst {I ε : Type} (op : I → Except ε I) (i : I) : IterState I × Option ε :=
  match op i with
  | .ok j => (.value j, none)
  | .error e => (.singular, some e)

/-- [range.zip.iterator]/3, [range.adjacent.iterator]/2 An exceptional exit
leaves a singular value. -/
theorem runNonConst_singular {I ε : Type} (op : I → Except ε I) (i : I) (e : ε)
    (h : (runNonConst op i).2 = some e) : (runNonConst op i).1 = .singular := by
  unfold runNonConst at *
  cases hop : op i with
  | ok j => rw [hop] at h; cases h
  | error e' => rfl

/-- Behavior of a call whose precondition (`Preconditions:` element,
[structure.specifications]) is `p`: undefined if it is violated. -/
def behaviorOf (p : Bool) : BehaviorClass := if p then .defined else .undefined

end CppStd.Ranges.Part06
