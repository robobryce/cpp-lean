import CppStd.Core
import CppStd.Containers.Part09.Common

/-!
# The flat container adaptors' common model

`flat_multimap`, `flat_set` and `flat_multiset` are container adaptors over
an underlying sequence container ([sequence.reqmts]) holding the keys (and,
for `flat_multimap`, a second container holding the mapped values). The
abstract state of this file is: `keys` (a `List`), optional `values` and the
comparison object `comp` (a strict weak order). Iterators are modelled as
offsets into the list. The operations are executable and return their cost in
key comparisons (`WithCost`).
-/

namespace CppStd.Containers.Part09

/-! ## Underlying containers -/

/-- Static properties of a candidate underlying container type `C`
([flat.multimap.overview]/7, [flat.set.overview]/7): whether `C` meets the
sequence container requirements, whether `C::iterator` meets the
`RandomAccessIterator` requirements, and whether `C::size` and
`C::max_size` are `noexcept`. -/
structure ContainerTraits where
  /-- `C` meets the sequence container requirements ([sequence.reqmts]). -/
  isSequenceContainer : Bool
  /-- `C::iterator` meets the `RandomAccessIterator` requirements. -/
  randomAccessIterator : Bool
  /-- Invocations of `C::size` do not exit via an exception. -/
  sizeNoexcept : Bool
  /-- Invocations of `C::max_size` do not exit via an exception. -/
  maxSizeNoexcept : Bool
  deriving Repr, DecidableEq

/-- `C` can be used to instantiate the adaptor. -/
def UsableContainer (t : ContainerTraits) : Prop :=
  t.isSequenceContainer = true ∧ t.randomAccessIterator = true ∧
    t.sizeNoexcept = true ∧ t.maxSizeNoexcept = true

/-- Decision procedure for `UsableContainer`. -/
def usableContainerDec (t : ContainerTraits) : UsableContainer t ∨ ¬ UsableContainer t := by
  unfold UsableContainer
  cases t.isSequenceContainer <;> cases t.randomAccessIterator <;>
    cases t.sizeNoexcept <;> cases t.maxSizeNoexcept <;> simp_all

/-- The standard containers named in the overview paragraphs
([flat.multimap.overview]/7, [flat.set.overview]/7). -/
inductive StdContainer where
  | vector (α : Type)
  | deque (α : Type)
  | vectorBool
  deriving Repr

/-- Traits of the standard containers: `vector<T>` and `deque<T>` are sequence
containers with random access iterators and non-throwing `size`/`max_size`;
`vector<bool>` is not a sequence container. -/
def stdContainerTraits : StdContainer → ContainerTraits
  | .vector _ => ⟨true, true, true, true⟩
  | .deque _ => ⟨true, true, true, true⟩
  | .vectorBool => ⟨false, true, true, true⟩

theorem usable_vector (α : Type) : UsableContainer (stdContainerTraits (.vector α)) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem usable_deque (α : Type) : UsableContainer (stdContainerTraits (.deque α)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `vector<bool>` is not a sequence container ([flat.multimap.overview]/7 note,
[flat.set.overview]/7 note). -/
theorem vectorBool_not_sequence :
    (stdContainerTraits .vectorBool).isSequenceContainer = false := rfl

theorem not_usable_vectorBool : ¬ UsableContainer (stdContainerTraits .vectorBool) := by
  rintro ⟨h, _⟩
  exact absurd h (by simp [stdContainerTraits])

/-! ## Iterators as offsets -/

/-- Iterator operations for a container of `α` ([container.reqmts],
[iterator.requirements.general]): dereference, motion, distance, comparison.
Each operation records whether it is usable in constant expressions. -/
structure IteratorOps (α It : Type) where
  /-- `*it`: `none` when not dereferenceable. -/
  deref : It → Option α
  derefConstexpr : Bool
  /-- `it + n` -/
  add : It → Nat → It
  addConstexpr : Bool
  /-- `it - n` -/
  sub : It → Nat → It
  subConstexpr : Bool
  /-- `it1 - it2` -/
  diff : It → It → Int
  diffConstexpr : Bool
  /-- `it1 == it2` -/
  eq : It → It → Bool
  eqConstexpr : Bool
  /-- `it1 < it2` -/
  lt : It → It → Bool
  ltConstexpr : Bool

/-- The iterator type of the flat adaptors ([flat.multimap.overview]/1,
[flat.multimap.overview]/11): offsets into the underlying container. -/
def offsetOps (l : List α) : IteratorOps α Nat where
  deref := fun i => l[i]?
  derefConstexpr := true
  add := fun i n => i + n
  addConstexpr := true
  sub := fun i n => i - n
  subConstexpr := true
  diff := fun i j => (i : Int) - j
  diffConstexpr := true
  eq := fun i j => i == j
  eqConstexpr := true
  lt := fun i j => i < j
  ltConstexpr := true

/-- Every operation is usable in constant expressions: `iterator` and
`const_iterator` meet the constexpr iterator requirements
([flat.multimap.overview]/11, [flat.set.overview]/10). -/
theorem offsetOps_constexpr (l : List α) :
    (offsetOps l).derefConstexpr = true ∧ (offsetOps l).addConstexpr = true ∧
      (offsetOps l).subConstexpr = true ∧ (offsetOps l).diffConstexpr = true ∧
      (offsetOps l).eqConstexpr = true ∧ (offsetOps l).ltConstexpr = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `RandomAccessIterator` laws ([iterator.concept.random.access]) for
offsets: motion is addition and subtraction on offsets, distance is their
difference, and the order is the natural order. -/
theorem offsetOps_add_sub (l : List α) (i n : Nat) (h : n ≤ i) :
    (offsetOps l).sub ((offsetOps l).add i n) n = i := by simp [offsetOps]

theorem offsetOps_diff_add (l : List α) (i j : Nat) :
    ((offsetOps l).diff ((offsetOps l).add i j) i).toNat = j := by
  simp only [offsetOps]
  omega

theorem offsetOps_deref_add (l : List α) (i n : Nat) :
    (offsetOps l).deref ((offsetOps l).add i n) = l[i + n]? := by simp [offsetOps]

theorem offsetOps_lt_iff (l : List α) (i j : Nat) : (offsetOps l).lt i j = true ↔ i < j := by
  simp [offsetOps]

/-- Dereferencing a valid offset yields the element at that offset. -/
theorem offsetOps_deref_in_range (l : List α) (i : Nat) (h : i < l.length) :
    (offsetOps l).deref i = some l[i] :=
  List.getElem?_eq_some_iff.2 ⟨h, rfl⟩

/-! ## The abstract state -/

/-- Keys and the comparison object shared by the three adaptors. -/
structure FlatKeys (Key : Type) where
  /-- The elements of the underlying key container (`c.keys` / `c`). -/
  keys : List Key
  /-- `key_comp()`; a strict weak order on `Key` ([associative.reqmts]). -/
  comp : Key → Key → Bool

/-- The state of a `flat_multimap`: keys, the associated values (at the same
offsets) and the comparison object. -/
structure FlatMultiMapState (Key T : Type) extends FlatKeys Key where
  /-- The elements of the underlying mapped container `c.values`. -/
  values : List T

/-- Size (`size()`): the number of keys. -/
def FlatKeys.size {Key : Type} (c : FlatKeys Key) : Nat := c.keys.length

/-- `empty()`. -/
def FlatKeys.empty {Key : Type} (c : FlatKeys Key) : Bool := c.keys.isEmpty

theorem size_eq_length {Key : Type} (c : FlatKeys Key) : c.size = c.keys.length := rfl

theorem empty_iff {Key : Type} (c : FlatKeys Key) : c.empty = true ↔ c.size = 0 := by
  simp [FlatKeys.empty, FlatKeys.size, List.isEmpty_iff]

/-- `begin()`. -/
def FlatKeys.begin {Key : Type} (_c : FlatKeys Key) : Nat := 0

/-- `end()`. -/
def FlatKeys.end {Key : Type} (c : FlatKeys Key) : Nat := c.size

theorem end_eq_size {Key : Type} (c : FlatKeys Key) : c.end = c.size := rfl

/-- `key_comp()`. -/
def FlatKeys.keyComp {Key : Type} (c : FlatKeys Key) : Key → Key → Bool := c.comp

/-- `value_comp()` of `flat_multimap`: compares the keys of two elements
([flat.multimap.defn] `value_compare::operator()`). -/
def valueComp {Key T : Type} (comp : Key → Key → Bool) : Key × T → Key × T → Bool :=
  fun x y => comp x.1 y.1

theorem valueComp_apply {Key T : Type} (comp : Key → Key → Bool) (x y : Key × T) :
    valueComp comp x y = comp x.1 y.1 := rfl

/-- Elements of a `flat_multimap` as pairs: the value at offset `off` is the
value associated with the key at offset `off` ([flat.multimap.overview]/5). -/
def FlatMultiMapState.elements {Key T : Type} (c : FlatMultiMapState Key T) :
    List (Key × T) := c.keys.zip c.values

theorem zip_length : ∀ (l1 : List α) (l2 : List β), (l1.zip l2).length = min l1.length l2.length := by
  intro l1
  induction l1 with
  | nil => intro l2; cases l2 with | nil => rfl | cons b bs => rfl
  | cons a as ih =>
    intro l2
    cases l2 with
    | nil => rfl
    | cons b bs => simp only [List.zip_cons_cons, List.length_cons, ih]; omega

theorem elements_length {Key T : Type} (c : FlatMultiMapState Key T) :
    c.elements.length = min c.keys.length c.values.length := zip_length c.keys c.values

/-- The value at an offset is associated with the key at that offset. -/
theorem zip_getElem : ∀ (l1 : List α) (l2 : List β) (i : Nat) (h1 : i < l1.length)
    (h2 : i < l2.length), ∃ h, (l1.zip l2)[i]'h = (l1[i], l2[i]) := by
  intro l1
  induction l1 with
  | nil => intro l2 i h1; simp at h1
  | cons a l1 ih =>
    intro l2 i h1 h2
    cases l2 with
    | nil => simp at h2
    | cons b l2 =>
      cases i with
      | zero => exact ⟨by simp, rfl⟩
      | succ i =>
        obtain ⟨h, he⟩ := ih l2 i (by simpa using h1) (by simpa using h2)
        have hz : (a :: l1).zip (b :: l2) = (a, b) :: l1.zip l2 := List.zip_cons_cons
        refine ⟨by simp only [hz, List.length_cons]; omega, ?_⟩
        simp only [hz]
        simp [he]

theorem elements_getElem {Key T : Type} (c : FlatMultiMapState Key T) (i : Nat)
    (hi : i < c.keys.length) (hi' : i < c.values.length) :
    ∃ h, c.elements[i]'h = (c.keys[i], c.values[i]) :=
  zip_getElem c.keys c.values i hi hi'

/-! ## Invariants -/

/-- The invariants of a `flat_multimap` ([flat.multimap.overview]/5): as many
keys as values, keys sorted with respect to the comparison object, and the
pairing of keys and values by offset. -/
structure FlatMultiMapInvariant (Key T : Type) (c : FlatMultiMapState Key T) : Prop where
  /-- It contains the same number of keys and values. -/
  sameNumberOfKeysAndValues : c.keys.length = c.values.length
  /-- The keys are sorted with respect to the comparison object. -/
  keysSorted : SortedLe c.comp c.keys

/-- The invariant of `flat_multiset`: the keys are sorted ([flat.multiset.overview]/5). -/
def MultiSetInvariant {Key : Type} (c : FlatKeys Key) : Prop := SortedLe c.comp c.keys

/-- The invariant of `flat_set`: the keys are sorted with respect to the
comparison object ([flat.set.overview]/5), which with a strict weak order
means sorted and unique. -/
def SetInvariant {Key : Type} (c : FlatKeys Key) : Prop := SortedLt c.comp c.keys

theorem setInvariant_sortedLe {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SetInvariant c) : SortedLe c.comp c.keys := SortedLt.to_sortedLe (S := S) h

/-- Uniqueness: no two distinct elements of a `flat_set` are equivalent. -/
theorem setInvariant_unique {Key : Type} {c : FlatKeys Key} (h : SetInvariant c) {i j : Nat}
    (hi : i < c.keys.length) (hj : j < c.keys.length) (hne : i ≠ j) :
    ¬ Equiv c.comp (c.keys[i]) (c.keys[j]) :=
  SortedLt.not_equiv h hi hj (by rintro rfl; exact hne rfl)

/-- A sorted list with duplicates satisfies the `flat_multiset` invariant
but not the `flat_set` invariant: `flat_multiset` supports equivalent keys
while `flat_set` supports unique keys ([flat.multiset.overview]/1,
[flat.set.overview]/1). -/
theorem multisetInvariant_of_sortedDuplicates {Key : Type} (lt : Key → Key → Bool)
    (S : StrictWeakOrder lt) (a b : Key) (hab : lt a b = true) :
    MultiSetInvariant ⟨[a, a, b], lt⟩ ∧ ¬ SetInvariant ⟨[a, a, b], lt⟩ := by
  refine ⟨?_, fun h => ?_⟩
  · show SortedLe lt [a, a, b]
    refine SortedLe.cons (fun x hx => ?_) (SortedLe.cons (fun x hx => ?_) (SortedLe.singleton b))
    · have hxb : x = a ∨ x = b := by
        simp only [List.mem_cons, List.mem_singleton] at hx
        rcases hx with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd e (by simp)
      rcases hxb with e | e
      · rw [e]; exact S.irrefl a
      · rw [e]; exact S.asymm hab
    · have hxa : x = b := by simpa using hx
      rw [hxa]; exact S.asymm hab
  · obtain ⟨hall, _⟩ := SortedLt.cons_iff.1 (show SortedLt lt [a, a, b] from h)
    have haa : lt a a = true := hall a (by simp)
    rw [S.irrefl a] at haa
    exact absurd haa (by simp)

/-- Erasure of all elements failing a predicate preserves each invariant. -/
theorem multiSetInvariant_eraseIf {Key : Type} {c : FlatKeys Key} (p : Key → Bool)
    (h : MultiSetInvariant c) : MultiSetInvariant ⟨(eraseIf p c.keys).1, c.comp⟩ :=
  eraseIf_sortedLe (lt := c.comp) c.keys h

theorem setInvariant_eraseIf {Key : Type} {c : FlatKeys Key} (p : Key → Bool)
    (h : SetInvariant c) : SetInvariant ⟨(eraseIf p c.keys).1, c.comp⟩ :=
  eraseIf_sortedLt (lt := c.comp) c.keys h

/-- The number of elements kept by `eraseIf` plus the number of erased
elements is the length. -/
theorem eraseIf_length_split (p : α → Bool) : ∀ l : List α,
    l.length = (eraseIf p l).1.length + (l.filter p).length := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [eraseIf, stepCost, keepStep, List.length_cons, List.filter_cons]
    split
    · simp only [ih]; cases p a <;> simp only [List.length_cons] <;> omega
    · simp only [ih]; cases p a <;> simp only [List.length_cons] <;> omega

/-- Erasure never increases the length. -/
theorem eraseIf_length_le (p : α → Bool) : ∀ l : List α, (eraseIf p l).1.length ≤ l.length := by
  intro l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    simp only [eraseIf]
    split
    · simp only [stepCost, List.length_cons]; omega
    · simp only [keepStep, List.length_cons]; omega

/-- The number of elements kept by `eraseIf` is the number of elements failing
the predicate. -/
theorem eraseIf_length_filter (p : α → Bool) (l : List α) :
    l.length - (eraseIf p l).1.length = (l.filter p).length := by
  have h := eraseIf_length_split p l
  have hle := eraseIf_length_le p l
  omega

/-- Filtering a zipped list on the first component keeps as many pairs as
`eraseIf` keeps keys. -/
theorem zip_filter_length {Key T : Type} (p : Key → Bool) : ∀ (ks : List Key) (vs : List T),
    ks.length ≤ vs.length →
    ((ks.zip vs).filter (fun e => !p e.1)).length = (eraseIf p ks).1.length := by
  intro ks
  induction ks with
  | nil => intro vs _; rfl
  | cons a ks ih =>
    intro vs hlen
    cases vs with
    | nil => simp at hlen
    | cons b vs =>
      rw [List.zip_cons_cons, List.filter_cons, eraseIf]
      cases hp : p a <;> simp [hp, stepCost, keepStep, ih vs (by simp at hlen; omega)]

/-- Erasure of a predicate over pairs: the pairs whose key satisfies `p`
are removed, keeping keys and values aligned. -/
theorem multiMapInvariant_eraseIf {Key T : Type} {c : FlatMultiMapState Key T} (p : Key → Bool)
    (h : FlatMultiMapInvariant Key T c) :
    FlatMultiMapInvariant Key T
      ⟨⟨(eraseIf p c.keys).1, c.comp⟩, (c.elements.filter (fun e => !p e.1)).map Prod.snd⟩ := by
  have hl : ((c.elements.filter (fun e => !p e.1)).map Prod.snd).length =
      (eraseIf p c.keys).1.length := by
    simp only [List.length_map, FlatMultiMapState.elements,
      zip_filter_length p c.keys c.values (Nat.le_of_eq h.1)]
  refine ⟨hl.symm, ?_⟩
  exact eraseIf_sortedLe (lt := c.comp) c.keys h.keysSorted

/-! ## Lookup -/

/-- `lower_bound(x)`. -/
def FlatKeys.lowerBound {Key : Type} (c : FlatKeys Key) (x : Key) : WithCost Nat :=
  CppStd.Containers.Part09.lowerBound c.comp c.keys x

/-- `upper_bound(x)`. -/
def FlatKeys.upperBound {Key : Type} (c : FlatKeys Key) (x : Key) : WithCost Nat :=
  CppStd.Containers.Part09.upperBound c.comp c.keys x

/-- `find(x)`: the offset of an element with a key equivalent to `x`, if any
([associative.reqmts]). -/
def FlatKeys.find {Key : Type} (c : FlatKeys Key) (x : Key) : WithCost (Option Nat) :=
  let r := c.lowerBound x
  if h : r.1 < c.keys.length then
    if Equiv.decide c.comp (c.keys[r.1]) x = true then (some r.1, r.2) else (none, r.2 + 1)
  else (none, r.2 + 1)

/-- `equal_range(x)` = `[lower_bound(x), upper_bound(x))`. -/
def FlatKeys.equalRange {Key : Type} (c : FlatKeys Key) (x : Key) : WithCost (Nat × Nat) :=
  let lo := c.lowerBound x
  let hi := c.upperBound x
  ((lo.1, hi.1), lo.2 + hi.2)

/-- `count(x)`: the number of elements with a key equivalent to `x`
([associative.reqmts] for equal keys). -/
def FlatKeys.count {Key : Type} (c : FlatKeys Key) (x : Key) : WithCost Nat :=
  let r := c.equalRange x
  (r.1.2 - r.1.1, r.2)

/-- `contains(x)`. -/
def FlatKeys.contains {Key : Type} (c : FlatKeys Key) (x : Key) : WithCost Bool :=
  let r := c.find x
  (r.1.isSome, r.2)

theorem find_spec {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    (∃ i, ∃ hi : i < c.keys.length, Equiv c.comp (c.keys[i]'hi) x) ↔ (c.find x).1.isSome := by
  simp only [FlatKeys.find]
  split
  · next hlb =>
    split
    · next heq =>
      simp only [Option.isSome_some, iff_true]
      exact ⟨_, hlb, Equiv.decide_eq_true_iff.1 heq⟩
    · next heq =>
      simp only [Option.isSome_none]
      constructor
      · intro ⟨i, hi, hix⟩
        obtain ⟨hlb', heq'⟩ := lowerBound_elem (S := S) (lt := c.comp) h ⟨i, hi, hix⟩
        have heq'' : Equiv.decide c.comp (c.keys[(lowerBound c.comp c.keys x).1]) x = true :=
          Equiv.decide_eq_true_iff.2 (heq' hlb')
        exact (heq heq'').elim
      · intro hf; simp at hf
  · next hlb =>
    simp only [Option.isSome_none]
    constructor
    · intro ⟨i, hi, hix⟩
      obtain ⟨hlb', _⟩ := lowerBound_elem (S := S) (lt := c.comp) h ⟨i, hi, hix⟩
      exact absurd hlb' hlb
    · intro hf; simp at hf

theorem lowerBound_spec' {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    (c.lowerBound x).1 ≤ c.size ∧
      (∀ i (hi : i < (c.lowerBound x).1) (hi' : i < c.keys.length), c.comp (c.keys[i]) x = true) ∧
      (∀ i (hi₁ : (c.lowerBound x).1 ≤ i) (hi : i < c.keys.length), c.comp (c.keys[i]) x = false) := by
  simpa only [FlatKeys.lowerBound, FlatKeys.size] using lowerBound_spec S h x

theorem upperBound_spec' {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    (c.upperBound x).1 ≤ c.size ∧
      (∀ i (hi : i < (c.upperBound x).1) (hi' : i < c.keys.length), c.comp x (c.keys[i]) = false) ∧
      (∀ i (hi₁ : (c.upperBound x).1 ≤ i) (hi : i < c.keys.length), c.comp x (c.keys[i]) = true) := by
  simpa only [FlatKeys.upperBound, FlatKeys.size] using upperBound_spec S h x

/-- `equal_range(x)` is exactly the range of elements equivalent to `x`. -/
theorem equalRange_spec {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    (c.lowerBound x).1 ≤ (c.upperBound x).1 ∧ (c.upperBound x).1 ≤ c.keys.length ∧
      (∀ hi : (c.upperBound x).1 < c.keys.length,
        ¬ Equiv c.comp (c.keys[(c.upperBound x).1]'hi) x) ∧
      ((c.lowerBound x).1 < (c.upperBound x).1 →
        ∀ i (hi₁ : (c.lowerBound x).1 ≤ i) (hi : i < (c.upperBound x).1) (hlen : i < c.keys.length),
          Equiv c.comp (c.keys[i]'hlen) x) := by
  obtain ⟨hl1, hl2, hl3⟩ := lowerBound_spec S h x
  obtain ⟨hu1, hu2, hu3⟩ := upperBound_spec S h x
  refine ⟨lowerBound_le_upperBound S h x, hu1, ?_, ?_⟩
  · intro hi heq
    have hlt : c.comp x (c.keys[(c.upperBound x).1]'hi) = true := hu3 _ (Nat.le_refl _) hi
    exact absurd (hlt.symm.trans heq.2) (by simp)
  · intro _ i hi₁ hi hlen
    exact ⟨hl3 i hi₁ hlen, hu2 i hi hlen⟩

theorem count_eq_card {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    (c.count x).1 = (c.upperBound x).1 - (c.lowerBound x).1 := by
  simp [FlatKeys.count, FlatKeys.equalRange]

/-- Predicate `p` applied to the element at offset `i`, `false` when out of
range. -/
def atOff (l : List α) (p : α → Bool) (i : Nat) : Bool :=
  match l[i]? with
  | some a => p a
  | none => false

theorem atOff_in_range {p : α → Bool} {l : List α} {i : Nat} (h : i < l.length) :
    atOff l p i = p (l[i]'h) := by
  rw [atOff, List.getElem?_eq_some_iff.2 ⟨h, rfl⟩]

/-- Filtering a list and filtering its index range select the same elements. -/
theorem filter_length_range {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = ((List.range l.length).filter (atOff l p)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons]
    have shift : ∀ j, atOff (a :: l) p (j + 1) = atOff l p j := by
      intro j
      rw [atOff, atOff, List.getElem?_cons_succ]
    have e0 : atOff (a :: l) p 0 = p a := by simp [atOff]
    have e : (List.map Nat.succ (List.range l.length)).filter (atOff (a :: l) p) =
        List.map Nat.succ ((List.range l.length).filter (atOff l p)) := by
      rw [List.filter_map]
      rfl
    simp only [List.range_succ_eq_map, List.filter_cons, e0, e, List.length_map]
    cases p a <;> simp [ih]

/-- No offset below `n` is at least `lo` when `n ≤ lo`. -/
theorem range_filter_nil (lo hi : Nat) : ∀ n (h : n ≤ lo),
    (List.range n).filter (fun i => decide (lo ≤ i ∧ i < hi)) = [] := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [List.range_succ, List.filter_append, ih (Nat.le_trans (Nat.le_succ n) h)]
    have hd : decide (lo ≤ n ∧ n < hi) = false :=
      decide_eq_false (by intro hcon; obtain ⟨h1, _⟩ := hcon; omega)
    simp only [List.filter_cons, List.filter_nil, hd, reduceIte, List.length_nil]
    rfl

/-- The number of offsets in `[0, n)` satisfying `lo ≤ i < hi` is
`min hi n - lo`. -/
theorem range_filter_length (lo hi : Nat) : ∀ n (hlo : lo ≤ n),
    ((List.range n).filter (fun i => decide (lo ≤ i ∧ i < hi))).length = min hi n - lo := by
  intro n
  induction n with
  | zero =>
    intro hlo
    have : lo = 0 := by omega
    subst this
    simp [List.range_eq_nil]
  | succ n ih =>
    intro hlo
    rw [List.range_succ, List.filter_append]
    rcases Nat.eq_or_lt_of_le hlo with hlo' | hlo'
    · subst hlo'
      rw [range_filter_nil (n + 1) hi n (Nat.le_succ n)]
      have hd : decide (n + 1 ≤ n ∧ n < hi) = false :=
        decide_eq_false (by intro hcon; obtain ⟨h1, _⟩ := hcon; omega)
      simp only [List.filter_cons, List.filter_nil, hd]
      have hif : (if false = true then [n] else []) = [] := ite_eq_right (by simp)
      rw [hif]
      simp only [List.length_nil, List.length_append]
      omega
    · simp only [ih (Nat.le_of_lt_succ hlo'), List.length_append]
      simp only [List.filter_cons, List.length_cons, List.length_nil]
      cases hd : decide (lo ≤ n ∧ n < hi) with
      | true =>
        have hcon := of_decide_eq_true hd
        rw [ite_eq_left rfl]
        simp only [List.filter_nil, List.length_cons, List.length_nil]
        omega
      | false =>
        have hcon := of_decide_eq_false hd
        rw [ite_eq_right (by simp)]
        simp only [List.filter_nil, List.length_nil]
        rcases Nat.lt_or_ge n hi with h | h <;> omega

/-- `count(x)` is the number of elements with a key equivalent to `x`. -/
theorem count_spec {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    (c.count x).1 = (c.keys.filter (fun k => Equiv.decide c.comp k x)).length := by
  rw [count_eq_card S h x, filter_length_range]
  obtain ⟨hl1, hl2, hl3⟩ := lowerBound_spec S h x
  obtain ⟨hu1, hu2, hu3⟩ := upperBound_spec S h x
  obtain ⟨hle, hlen, _, hrange⟩ := equalRange_spec S h x
  -- On valid offsets, "equivalent to x" is exactly "in [lower, upper)".
  have key : ∀ i (hi : i < c.keys.length),
      atOff c.keys (fun k => Equiv.decide c.comp k x) i =
        decide ((lowerBound c.comp c.keys x).1 ≤ i ∧ i < (upperBound c.comp c.keys x).1) := by
    intro i hi
    rw [atOff_in_range hi]
    cases hb : decide ((lowerBound c.comp c.keys x).1 ≤ i ∧ i < (upperBound c.comp c.keys x).1) with
    | true =>
      have hb' := of_decide_eq_true hb
      apply Equiv.decide_eq_true_iff.2
      have hlt : (lowerBound c.comp c.keys x).1 < (upperBound c.comp c.keys x).1 := by omega
      simpa only [FlatKeys.lowerBound, FlatKeys.upperBound] using hrange hlt i hb'.1 hb'.2 hi
    | false =>
      have hb' := of_decide_eq_false hb
      rw [Equiv.decide_eq_false_iff]
      intro heq
      by_cases hb1 : (lowerBound c.comp c.keys x).1 ≤ i
      · by_cases hb2 : i < (upperBound c.comp c.keys x).1
        · exact absurd ⟨hb1, hb2⟩ hb'
        · exact absurd ((hu3 i (Nat.le_of_not_lt hb2) hi).symm.trans heq.2) (by simp)
      · exact absurd ((hl2 i (Nat.lt_of_not_ge hb1) hi).symm.trans heq.1) (by simp)
  rw [List.filter_congr (fun i hi => key i (List.mem_range.1 hi))]
  have hEq : (c.upperBound x).1 = (upperBound c.comp c.keys x).1 ∧
      (c.lowerBound x).1 = (lowerBound c.comp c.keys x).1 := ⟨rfl, rfl⟩
  rw [hEq.1, hEq.2]
  have hmin : min (upperBound c.comp c.keys x).1 c.keys.length = (upperBound c.comp c.keys x).1 :=
    Nat.min_eq_left hlen
  have hlen' := range_filter_length (lowerBound c.comp c.keys x).1
    (upperBound c.comp c.keys x).1 c.keys.length hl1
  rw [hmin] at hlen'
  exact hlen'.symm

theorem contains_spec {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    (c.contains x).1 = true ↔ (c.count x).1 ≥ 1 := by
  have hspec' : (∃ i, ∃ hi : i < c.keys.length, Equiv c.comp (c.keys[i]'hi) x) ↔
      (c.find x).1.isSome = true := find_spec S h x
  simp only [FlatKeys.contains]
  rw [← hspec', count_eq_card S h x]
  constructor
  · intro hc
    have hlt := (equiv_iff_bounds S h x).2 hc
    have hEq : (c.upperBound x).1 = (upperBound c.comp c.keys x).1 ∧
      (c.lowerBound x).1 = (lowerBound c.comp c.keys x).1 := ⟨rfl, rfl⟩
    rw [hEq.1, hEq.2]
    exact Nat.sub_pos_of_lt hlt
  · intro hlt
    have hEq : (c.upperBound x).1 = (upperBound c.comp c.keys x).1 ∧
      (c.lowerBound x).1 = (lowerBound c.comp c.keys x).1 := ⟨rfl, rfl⟩
    rw [hEq.1, hEq.2] at hlt
    exact (equiv_iff_bounds S h x).1 (Nat.lt_of_sub_pos hlt)

/-- Lookup is logarithmic: `lower_bound`, `upper_bound` and `find` cost at
most `log2 N + 1` comparisons each ([associative.reqmts]). -/
theorem lowerBound_logN' (x : Key) : LogN (fun c : FlatKeys Key => c.size) (fun c => (c.lowerBound x).2) := by
  refine ⟨1, fun c => ?_⟩
  simp only [FlatKeys.lowerBound, FlatKeys.size, Nat.one_mul]
  exact lowerBound_cost (lt := c.comp) c.keys x

theorem upperBound_logN' (x : Key) : LogN (fun c : FlatKeys Key => c.size) (fun c => (c.upperBound x).2) := by
  refine ⟨1, fun c => ?_⟩
  simp only [FlatKeys.upperBound, FlatKeys.size, Nat.one_mul]
  exact upperBound_cost (lt := c.comp) c.keys x

theorem find_logN (x : Key) : LogN (fun c : FlatKeys Key => c.size) (fun c => (c.find x).2) := by
  refine ⟨2, fun c => ?_⟩
  simp only [FlatKeys.find, FlatKeys.size]
  have h : (c.lowerBound x).2 ≤ c.keys.length.log2 + 1 :=
    lowerBound_cost (lt := c.comp) c.keys x
  by_cases h1 : (c.lowerBound x).1 < c.keys.length
  · rw [dite_eq_left h1]
    by_cases h2 : Equiv.decide c.comp (c.keys[(c.lowerBound x).1]'h1) x = true
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]; omega
  · rw [dite_eq_right h1]; omega

/-! ## Erasure -/

/-- Erase the element at offset `i` (`erase(position)`): the elements after
`i` are moved, so the time is linear in the size. -/
def FlatKeys.eraseAt {Key : Type} (c : FlatKeys Key) (i : Nat) : WithCost (FlatKeys Key) :=
  (⟨c.keys.eraseIdx i, c.comp⟩, c.keys.length)

/-- Erase all elements with a key equivalent to `x` (`erase(x)`), returning
the number erased ([associative.reqmts] `a_uniq`/`a_eq` erase). -/
def FlatKeys.eraseKey {Key : Type} (c : FlatKeys Key) (x : Key) : WithCost (FlatKeys Key × Nat) :=
  let r := eraseIf (fun k => Equiv.decide c.comp k x) c.keys
  let removed : FlatKeys Key × Nat := (⟨r.1, c.comp⟩, c.keys.length - r.1.length)
  (removed, r.2)

theorem eraseAt_size {Key : Type} (c : FlatKeys Key) (i : Nat) (hi : i < c.keys.length) :
    ((c.eraseAt i).1).size = c.size - 1 := by
  simp [FlatKeys.eraseAt, FlatKeys.size, List.length_eraseIdx_of_lt hi]

/-- `erase(position)` is linear: it moves the elements after the position. -/
theorem eraseAt_linear (i : Nat) : Linear (fun c : FlatKeys Key => c.size) (fun c => (c.eraseAt i).2) := by
  refine ⟨1, fun c => ?_⟩
  simp [FlatKeys.eraseAt, FlatKeys.size]

/-- Membership in `l.eraseIdx i` (for a valid `i`): the elements of `l` other
than the one at offset `i`. -/
theorem mem_eraseIdx_iff {α : Type} : ∀ (l : List α) (i : Nat) (hi : i < l.length) (y : α),
    y ∈ l.eraseIdx i ↔ ∃ j, ∃ hj : j < l.length, ∃ hne : j ≠ i, l[j] = y := by
  intro l
  induction l with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons a l ih =>
    intro i hi y
    cases i with
    | zero =>
      simp only [List.eraseIdx_cons_zero, List.length_cons]
      constructor
      · intro hy
        obtain ⟨j, hj, hyj⟩ := List.getElem_of_mem hy
        exact ⟨j + 1, by omega, Nat.succ_ne_zero j, by rw [List.getElem_cons_succ]; exact hyj⟩
      · intro ⟨j, hj, hne, hyj⟩
        cases j with
        | zero => exact absurd rfl hne
        | succ j =>
          rw [List.getElem_cons_succ] at hyj
          have hmem : l[j] ∈ l := List.getElem_mem (by simpa using hj)
          rw [hyj] at hmem
          exact hmem
    | succ i =>
      simp only [List.eraseIdx_cons_succ, List.mem_cons, List.length_cons]
      constructor
      · intro hy
        rcases hy with rfl | hy
        · exact ⟨0, by simp, by omega, rfl⟩
        · obtain ⟨j, hj, hne, hyj⟩ := (ih i (by simpa using hi) y).1 hy
          exact ⟨j + 1, by omega, by omega, by rw [List.getElem_cons_succ]; exact hyj⟩
      · intro ⟨j, hj, hne, hyj⟩
        cases j with
        | zero => exact Or.inl hyj.symm
        | succ j =>
          have h2 : ∃ j, ∃ hj : j < l.length, ∃ hne : j ≠ i, l[j] = y :=
            ⟨j, by simpa using hj, fun e => hne (congrArg (· + 1) e), ?_⟩
          refine Or.inr ((ih i (by simpa using hi) y).2 h2)
          rw [List.getElem_cons_succ] at hyj
          exact hyj

/-- `erase(position)` removes exactly the element at `i`. -/
theorem eraseAt_mem {Key : Type} (c : FlatKeys Key) (i : Nat) (hi : i < c.keys.length) (y : Key) :
    y ∈ (c.eraseAt i).1.keys ↔ ∃ j, ∃ hj : j < c.keys.length, ∃ hne : j ≠ i, (c.keys[j]) = y := by
  exact mem_eraseIdx_iff c.keys i hi y

theorem eraseIdx_sortedLe {Key : Type} {lt : Key → Key → Bool} : ∀ (l : List Key) (i : Nat),
    SortedLe lt l → SortedLe lt (l.eraseIdx i) := by
  intro l
  induction l with
  | nil => intro i _; exact SortedLe.nil
  | cons a l ih =>
    intro i h
    obtain ⟨hall, hs⟩ := SortedLe.cons_iff.1 h
    cases i with
    | zero => exact hs
    | succ i =>
      refine SortedLe.cons (fun y hy => hall y ?_) (ih i hs)
      exact (List.eraseIdx_sublist l i).mem hy

theorem eraseAt_sortedLe {Key : Type} {c : FlatKeys Key} (h : SortedLe c.comp c.keys) (i : Nat) :
    SortedLe c.comp (c.eraseAt i).1.keys := by
  simp only [FlatKeys.eraseAt]
  exact eraseIdx_sortedLe c.keys i h

/-- The element at offset `j` of `l.eraseIdx i` is the element at offset
`j` (if `j < i`) or `j + 1` (otherwise) of `l`. -/
theorem eraseIdx_getElem? {α : Type} : ∀ (l : List α) (i : Nat) (hi : i < l.length) (j : Nat),
    (l.eraseIdx i)[j]? = if j < i then l[j]? else l[j + 1]? := by
  intro l
  induction l with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons a l ih =>
    intro i hi j
    cases i with
    | zero =>
      simp only [List.eraseIdx_cons_zero]
      cases j with
      | zero => simp
      | succ j =>
        show l[j + 1]? = (a :: l)[(j + 1) + 1]?
        rw [List.getElem?_cons_succ]
    | succ i =>
      simp only [List.eraseIdx_cons_succ]
      cases j with
      | zero => simp
      | succ j =>
        show (a :: l.eraseIdx i)[j + 1]? = _
        rw [List.getElem?_cons_succ, ih i (by simpa using hi) j]
        simp only [List.getElem?_cons_succ]
        simp only [Nat.add_lt_add_iff_right]

theorem eraseAt_sortedLt {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    {i : Nat} (hi : i < c.keys.length) (h : SortedLt c.comp c.keys) :
    SortedLt c.comp (c.eraseAt i).1.keys := by
  refine SortedLe.to_sortedLt (S := S) (eraseAt_sortedLe (SortedLt.to_sortedLe S h) i) ?_
  -- every offset `j'` of the erased list denotes the element at offset
  -- `j'` (if `j' < i`) or `j' + 1` of the original list
  have map : ∀ k (hk : k < (c.keys.eraseIdx i).length),
      ∃ hm : (if k < i then k else k + 1) < c.keys.length,
        (c.keys.eraseIdx i)[k]'hk = c.keys[(if k < i then k else k + 1)]'hm := by
    intro k hk
    have e := eraseIdx_getElem? c.keys i hi k
    rw [List.getElem?_eq_some_iff.2 ⟨hk, rfl⟩] at e
    by_cases hlt : k < i
    · rw [ite_eq_left hlt] at e
      rw [ite_eq_left hlt]
      obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.1 e.symm
      exact ⟨hm, he.symm⟩
    · rw [ite_eq_right hlt] at e
      rw [ite_eq_right hlt]
      obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.1 e.symm
      exact ⟨hm, he.symm⟩
  intro i' j' hi' hj' hij heq
  simp only [FlatKeys.eraseAt] at hi' hj'
  obtain ⟨hk1, e1⟩ := map i' hi'
  obtain ⟨hk2, e2⟩ := map j' hj'
  simp only [FlatKeys.eraseAt] at heq
  rw [e1, e2] at heq
  by_cases h1 : i' < i
  · have e1' : (if i' < i then i' else i' + 1) = i' := ite_eq_left h1
    by_cases h2 : j' < i
    · have e2' : (if j' < i then j' else j' + 1) = j' := ite_eq_left h2
      exact absurd heq (SortedLt.not_equiv h hk1 hk2 (by rw [e1', e2']; omega))
    · have e2' : (if j' < i then j' else j' + 1) = j' + 1 := ite_eq_right h2
      exact absurd heq (SortedLt.not_equiv h hk1 hk2 (by rw [e1', e2']; omega))
  · have e1' : (if i' < i then i' else i' + 1) = i' + 1 := ite_eq_right h1
    by_cases h2 : j' < i
    · have e2' : (if j' < i then j' else j' + 1) = j' := ite_eq_left h2
      omega
    · have e2' : (if j' < i then j' else j' + 1) = j' + 1 := ite_eq_right h2
      exact absurd heq (SortedLt.not_equiv h hk1 hk2 (by rw [e1', e2']; omega))

theorem eraseKey_sorted {Key : Type} {c : FlatKeys Key} (h : SortedLe c.comp c.keys) (x : Key) :
    SortedLe c.comp ((c.eraseKey x).1).1.keys := by
  simp only [FlatKeys.eraseKey]
  exact eraseIf_sortedLe (lt := c.comp) c.keys h

/-- `erase(x)` removes exactly the elements whose keys are equivalent to `x`. -/
theorem eraseKey_spec {Key : Type} (c : FlatKeys Key) (x : Key) (y : Key) :
    y ∈ ((c.eraseKey x).1).1.keys ↔ y ∈ c.keys ∧ ¬ Equiv c.comp y x := by
  simp only [FlatKeys.eraseKey]
  rw [eraseIf_mem]
  exact ⟨fun p => ⟨p.1, Equiv.decide_eq_false_iff.1 p.2⟩,
    fun p => ⟨p.1, Equiv.decide_eq_false_iff.2 p.2⟩⟩

/-- The number of elements erased by `erase(x)` is `count(x)`. -/
theorem eraseKey_count_eq {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) : ((c.eraseKey x).1).2 = (c.count x).1 := by
  simp only [FlatKeys.eraseKey]
  rw [count_spec S h x, eraseIf_length_filter]

/-- Cost of `erase(x)`: one equivalence test (two comparisons) per element:
linear in `N`. -/
theorem eraseKey_linear (x : Key) : Linear (fun c : FlatKeys Key => c.size) (fun c => (c.eraseKey x).2) := by
  refine ⟨1, fun c => ?_⟩
  simp only [FlatKeys.eraseKey, FlatKeys.size, Nat.one_mul]
  show (eraseIf (fun k => Equiv.decide c.comp k x) c.keys).2 ≤ c.keys.length + 1
  rw [eraseIf_cost_exact]
  omega

end CppStd.Containers.Part09
