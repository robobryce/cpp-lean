import CppStd.Core
import CppStd.Containers.Part09.Common
import CppStd.Containers.Part09.Flat

/-!
# Insert and the other modifiers of `flat_set` / `flat_multiset`

The member typedefs of `flat_set` / `flat_multiset`, the single-element insert, the
range inserts (`insert(first, last)`, `insert_range` and their `sorted_unique_t` /
`sorted_equivalent_t` overloads), `swap`, `extract`, `replace` and the transparent
`insert(K&&)`. Moved verbatim from `CppStd.Containers.Part09` so that the overview and
multiset modules can refer to them.
-/

namespace CppStd.Containers.Part09

/-- It is undefined behaviour to pass a `sorted_equivalent_t` / `sorted_unique_t`
argument with an unsorted container ([flat.multimap.overview]/11). -/
def RequiresSorted (lt : α → α → Bool) (l : List α) : Prop := SortedLe lt l
/-- The member types of `flat_set<Key, Compare, KeyContainer>` and
`flat_multiset` ([flat.set.defn], [flat.multiset.defn]). -/
structure FlatSetTypes (Key KeyContainer Compare : Type) : Type 1 where
  /-- `key_type` -/
  key_type : Type := Key
  /-- `value_type` is `Key` ([flat.set.overview]/1). -/
  value_type : Type := Key
  /-- `key_compare` -/
  key_compare : Type := Compare
  /-- `value_compare` -/
  value_compare : Type := Compare
  /-- `container_type` -/
  container_type : Type := KeyContainer
  /-- `iterator` -/
  iterator : Type := Nat
  /-- `const_iterator` -/
  const_iterator : Type := Nat
  /-- `size_type` -/
  size_type : Type := Nat
  deriving Repr

/-! ## Modifiers of `flat_set` / `flat_multiset` -/

/-- `insert(x)` for `flat_set` ([flat.set.modifiers] `insert`): if the set
already contains an element equivalent to `x`, nothing is inserted and the
bool is `false`; otherwise `x` is inserted at the lower bound. -/
def FlatKeys.insert {Key : Type} (c : FlatKeys Key) (x : Key) :
    WithCost (FlatKeys Key × Nat × Bool) :=
  let f := c.find x
  match f.1 with
  | some k => ((c, k, false), f.2)
  | none =>
    let k := (c.lowerBound x).1
    ((⟨insertAt x k c.keys, c.comp⟩, k, true), f.2 + k + 1)

theorem insert_not_present_sortedLt {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLt c.comp c.keys) (x : Key) (hnp : (c.find x).1 = none) :
    ∃ k, k ≤ c.keys.length ∧ (c.insert x).1.1 = ⟨insertAt x k c.keys, c.comp⟩ ∧
      SortedLt c.comp (insertAt x k c.keys) := by
  have hs := SortedLt.to_sortedLe S h
  simp only [FlatKeys.insert, hnp]
  obtain ⟨hl1, hl2, hl3⟩ := lowerBound_spec S hs x
  refine ⟨(c.lowerBound x).1, hl1, rfl, ?_⟩
  -- no element is equivalent to `x`, otherwise `find` would have found it
  have hnoeq : ∀ i (hi : i < c.keys.length), ¬ Equiv c.comp (c.keys[i]'hi) x := by
    intro i hi heq
    have : (c.find x).1.isSome := (find_spec S hs x).mp ⟨i, hi, heq⟩
    rw [hnp] at this
    exact absurd this (by simp)
  refine insertAt_sortedLt (lt := c.comp) h hl1 ?_ ?_
  · intro i hi
    exact hl2 i hi _
  · intro i hik hi
    rcases StrictWeakOrder.trichotomy (lt := c.comp) x (c.keys[i]'hi) with hlt | heq | hgt
    · exact hlt
    · exact absurd (Equiv.symm heq) (hnoeq i hi)
    · rw [hl3 i hik hi] at hgt
      exact absurd hgt (by simp)

/-- Inserting an element that is not present keeps the invariant and costs
at most a logarithmic search plus linear shifting: linear in `N`. -/
theorem insert_linear {Key : Type} (x : Key) :
    Linear (fun c : {c : FlatKeys Key // StrictWeakOrder c.comp} => c.1.size)
      (fun c => (c.1.insert x).2) := by
  obtain ⟨d, hd⟩ := find_logN (Key := Key) x
  refine ⟨2 * d + 8, fun c => ?_⟩
  obtain ⟨c, S⟩ := c
  have h : (c.find x).2 ≤ d * (Nat.log2 c.size + 1) := by
    have h' := hd c
    simpa only [FlatKeys.size] using h'
  have h2 : Nat.log2 c.size ≤ c.size := Nat.log2_le_self c.size
  have h3 : d * (Nat.log2 c.size + 1) ≤ d * (c.size + 1) :=
    Nat.mul_le_mul_left d (Nat.add_le_add h2 (Nat.le_refl 1))
  simp only [FlatKeys.insert, FlatKeys.size]
  simp only [FlatKeys.size] at h h2 h3
  split
  · -- present: only the search
    show (c.find x).2 ≤ (2 * d + 8) * c.keys.length + (2 * d + 8)
    rw [Nat.add_mul, Nat.mul_assoc 2 d _]
    have h4 : d * (c.keys.length + 1) = d * c.keys.length + d := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [h4] at h3
    omega
  · -- absent: search plus shifting `k + 1` elements
    have hk : (c.lowerBound x).1 ≤ c.keys.length := by
      simp only [FlatKeys.lowerBound]
      exact (firstTrue_bounds _ _ 0 c.keys.length (Nat.zero_le _)).2
    rw [Nat.add_mul, Nat.mul_assoc 2 d _]
    have h4 : d * (c.keys.length + 1) = d * c.keys.length + d := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [h4] at h3
    omega

/-- The container requirements met by the flat adaptors
([flat.multimap.overview]/2, [flat.set.overview]/2): a container, a reversible
container, the optional container requirements and the associative container
requirements, except for node handles, iterator invalidation and the
complexity of single-element insert/erase. -/
structure AdaptorRequirements (Key : Type) (c : FlatKeys Key) : Prop where
  /-- Meets the container requirements ([container.reqmts]): `begin() <= end()`
  and `size()` is the number of elements in the range. -/
  isContainer : c.begin ≤ c.end ∧ c.end - c.begin = c.size
  /-- Meets the reversible container requirements ([container.rev.reqmts]): the
  iterators are random-access offsets that can be ordered and dereferenced. -/
  isReversible : (∀ i j, (offsetOps c.keys).lt i j = true ↔ i < j) ∧
    ∀ i (h : i < c.keys.length), (offsetOps c.keys).deref i = some c.keys[i]
  /-- Meets the optional container requirements ([container.opt.reqmts]):
  `size()` is available in constant time. -/
  hasOptional : Constant (fun c' : FlatKeys Key => c'.size) (fun _ => 0)
  /-- Meets the associative container requirements, except that the node
  handle requirements ([container.node]) do not apply: `find` and
  `lower_bound` are logarithmic in the size. -/
  associativeExceptNodeHandles : ∀ x : Key,
    LogN (fun c' : FlatKeys Key => c'.size) (fun c' => (c'.find x).2) ∧
      LogN (fun c' : FlatKeys Key => c'.size) (fun c' => (c'.lowerBound x).2)
  /-- Iterator invalidation requirements do not apply: an offset before an
  erased position still denotes the same element after `erase(position)`. -/
  noIteratorInvalidation : ∀ (i : Nat) (hi : i < c.keys.length) (k : Nat) (hk : k < i),
    ((c.eraseAt i).1.keys)[k]? = some c.keys[k]
  /-- The operations that insert or erase a single element (including the
  ones that take an insertion position iterator) take linear time. -/
  singleElementInsertEraseLinear : (∀ x : Key, Linear (fun c' : FlatKeys Key => c'.size)
      (fun c' => (c'.eraseKey x).2)) ∧
    ∀ x : Key, Linear (fun c' : {c' : FlatKeys Key // StrictWeakOrder c'.comp} => c'.1.size)
      (fun c' => (c'.1.insert x).2)

/-- The flat adaptors meet the adaptor requirements stated above. -/
theorem flatKeys_adaptorRequirements (Key : Type) (c : FlatKeys Key) :
    AdaptorRequirements Key c := by
  refine ⟨⟨?_, ?_⟩, ⟨offsetOps_lt_iff c.keys, fun i h => offsetOps_deref_in_range c.keys i h⟩,
    ⟨0, fun _ => Nat.le_refl 0⟩, fun x => ⟨find_logN x, lowerBound_logN' x⟩, ?_,
    ⟨fun x => eraseKey_linear x, fun x => insert_linear x⟩⟩
  · simp [FlatKeys.begin, FlatKeys.end]
  · simp [FlatKeys.begin, FlatKeys.end, FlatKeys.size]
  · intro i hi k hk
    simp only [FlatKeys.eraseAt]
    rw [eraseIdx_getElem? c.keys i hi k, ite_eq_left hk]
    exact List.getElem?_eq_some_iff.2 ⟨by omega, rfl⟩

/-! ## `insert(first, last)` and `insert_range` -/

/-- `insert(first, last)` for `flat_set` ([flat.set.modifiers]): appends the
new elements, sorts them, merges with the sorted pre-existing elements and
erases all but the first of each group of consecutive equivalent elements. -/
def FlatKeys.insertRange {Key : Type} (c : FlatKeys Key) (l : List Key) :
    WithCost (FlatKeys Key) :=
  let s := sortChecked c.comp l
  let m := merge c.comp c.keys s.1
  let d := dedup c.comp m.1
  ((⟨d.1, c.comp⟩ : FlatKeys Key), s.2 + m.2 + d.2)

theorem insertRange_invariant {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SetInvariant c) (l : List Key) : SetInvariant (c.insertRange l).1 := by
  simp only [FlatKeys.insertRange]
  exact dedup_sorted S _ (merge_sorted S (SortedLt.to_sortedLe S h) (sortChecked_sorted S l))

theorem insertRange_nplusmlogm {Key : Type} :
    NPlusMLogM (fun p : (Key → Key → Bool) × {c : FlatKeys Key // StrictWeakOrder c.comp} × List Key =>
        (p.2.1.1.size, p.2.2.length))
      (fun p => (p.2.1.1.insertRange p.2.2).2) := by
  refine ⟨8, fun p => ?_⟩
  obtain ⟨_, ⟨keys, S⟩, l⟩ := p
  have hS : StrictWeakOrder keys.comp := S
  show (keys.insertRange l).2 ≤ 8 * keys.size + 8 * l.length * (Nat.log2 l.length + 1)
  simp only [FlatKeys.insertRange, FlatKeys.size]
  rw [Nat.mul_assoc 8 l.length _]
  have h1 : (sortChecked keys.comp l).2 ≤ 5 * l.length * (Nat.log2 l.length + 1) :=
    sortChecked_cost hS l
  rw [Nat.mul_assoc 5 l.length _] at h1
  have h2 := merge_cost (lt := keys.comp) keys.keys ((sortChecked keys.comp l).1)
  have hlen := merge_length (lt := keys.comp) keys.keys ((sortChecked keys.comp l).1)
  have h3 := dedup_cost (lt := keys.comp) (merge keys.comp keys.keys (sortChecked keys.comp l).1).1
  rw [hlen, sortChecked_length] at h3
  have hm : l.length ≤ l.length * (Nat.log2 l.length + 1) :=
    Nat.le_mul_of_pos_right l.length (by omega)
  have hl : (sortChecked keys.comp l).1.length = l.length := sortChecked_length _ l
  omega

/-- `insert(sorted_unique_t, first, last)` and
`insert_range(sorted_unique_t, rg)`: the new elements are already sorted, so
only the merge (and deduplication) is needed: linear in `N + M`
([flat.set.modifiers]). -/
def FlatKeys.insertRangeSorted {Key : Type} (c : FlatKeys Key) (l : List Key) :
    WithCost (FlatKeys Key) :=
  let m := merge c.comp c.keys l
  let d := dedup c.comp m.1
  ((⟨d.1, c.comp⟩ : FlatKeys Key), m.2 + d.2)

theorem insertRangeSorted_linear {Key : Type} :
    Linear (fun p : FlatKeys Key × List Key => p.1.size + p.2.length)
      (fun p => (p.1.insertRangeSorted p.2).2) := by
  refine ⟨3, fun p => ?_⟩
  obtain ⟨keys, l⟩ := p
  show (keys.insertRangeSorted l).2 ≤ 3 * (keys.size + l.length) + 3
  simp only [FlatKeys.insertRangeSorted, FlatKeys.size]
  have h2 := merge_cost (lt := keys.comp) keys.keys l
  have hlen := merge_length (lt := keys.comp) keys.keys l
  have h3 := dedup_cost (lt := keys.comp) (merge keys.comp keys.keys l).1
  rw [hlen] at h3
  omega

theorem insertRangeSorted_invariant {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SetInvariant c) {l : List Key} (hl : RequiresSorted c.comp l) :
    SetInvariant (c.insertRangeSorted l).1 := by
  simp only [FlatKeys.insertRangeSorted]
  exact dedup_sorted S _ (merge_sorted S (SortedLt.to_sortedLe S h) hl)

/-! ## Modifiers of `flat_multiset` -/

/-- `insert(first, last)` for `flat_multiset` ([flat.multiset.modifiers]): appends,
sorts the new elements and merges with the pre-existing sorted range
(equivalent keys are kept). -/
def FlatKeys.insertRangeMulti {Key : Type} (c : FlatKeys Key) (l : List Key) :
    WithCost (FlatKeys Key) :=
  let s := sortChecked c.comp l
  let m := merge c.comp c.keys s.1
  ((⟨m.1, c.comp⟩ : FlatKeys Key), s.2 + m.2)

/-- Complexity of `insert(first, last)` for `flat_multiset`: N + M log M. -/
theorem insertRangeMulti_nplusmlogm {Key : Type} :
    NPlusMLogM (fun p : (Key → Key → Bool) × {c : FlatKeys Key // StrictWeakOrder c.comp} × List Key =>
        (p.2.1.1.size, p.2.2.length))
      (fun p => (p.2.1.1.insertRangeMulti p.2.2).2) := by
  refine ⟨6, fun p => ?_⟩
  obtain ⟨_, ⟨keys, S⟩, l⟩ := p
  have hS : StrictWeakOrder keys.comp := S
  show (keys.insertRangeMulti l).2 ≤ 6 * keys.size + 6 * l.length * (Nat.log2 l.length + 1)
  simp only [FlatKeys.insertRangeMulti, FlatKeys.size]
  rw [Nat.mul_assoc 6 l.length _]
  have h1 : (sortChecked keys.comp l).2 ≤ 5 * l.length * (Nat.log2 l.length + 1) :=
    sortChecked_cost hS l
  rw [Nat.mul_assoc 5 l.length _] at h1
  have h2 := merge_cost (lt := keys.comp) keys.keys ((sortChecked keys.comp l).1)
  have hl : (sortChecked keys.comp l).1.length = l.length := sortChecked_length _ l
  have hm : l.length ≤ l.length * (Nat.log2 l.length + 1) :=
    Nat.le_mul_of_pos_right l.length (by omega)
  omega

theorem insertRangeMulti_invariant {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : MultiSetInvariant c) (l : List Key) : MultiSetInvariant (c.insertRangeMulti l).1 := by
  simp only [FlatKeys.insertRangeMulti]
  exact merge_sorted S h (sortChecked_sorted S l)

/-! ## `swap`, `extract`, `replace` -/

/-- `swap` ([flat.set.modifiers]): exchanges the comparison objects and the
underlying containers. -/
def FlatKeys.swap {Key : Type} (x y : FlatKeys Key) : FlatKeys Key × FlatKeys Key :=
  (⟨y.keys, y.comp⟩, ⟨x.keys, x.comp⟩)

theorem swap_involution {Key : Type} (x y : FlatKeys Key) :
    (x.swap y).1.swap (x.swap y).2 = (x, y) := by
  simp [FlatKeys.swap]

/-- `extract() &&` ([flat.set.modifiers]): `*this` is emptied and the
underlying container is moved out. -/
def FlatKeys.extract {Key : Type} (c : FlatKeys Key) : List Key × FlatKeys Key :=
  (c.keys, ⟨[], c.comp⟩)

theorem extract_empty {Key : Type} (c : FlatKeys Key) : (c.extract).2.size = 0 := rfl

/-- `replace(cont &&)` ([flat.set.modifiers]): the precondition is that the
elements of `cont` are sorted with respect to `compare` and contain no
equivalent elements; the effect is `c = std::move(cont)`. -/
def FlatKeys.replace {Key : Type} (c : FlatKeys Key) (cont : List Key)
    (hs : SortedLt c.comp cont) : FlatKeys Key := ⟨cont, c.comp⟩

theorem replace_invariant {Key : Type} (c : FlatKeys Key) (cont : List Key)
    (hs : SortedLt c.comp cont) : SetInvariant (c.replace cont hs) := hs

/-! ## `insert(K&&)` and the remaining modifier paragraphs -/

/-- The constraints of `insert(K&& x)` ([flat.set.modifiers]/1): `Compare::is_transparent`
is valid and denotes a type, and `value_type` is constructible from `K`. -/
structure TransparentInsert (Key K : Type) where
  /-- `Compare::is_transparent` denotes a type. -/
  isTransparent : Type
  /-- `is_constructible_v<value_type, K>`: the conversion. -/
  construct : K → Key

/-- Heterogeneous equivalence between a `K` and a stored key
(`find(x) == find(u)` in [flat.set.modifiers]/2). -/
def EquivHetero (lt : K → Key → Bool) (lt' : Key → K → Bool) (x : K) (y : Key) : Prop :=
  lt x y = false ∧ lt' y x = false

/-- `insert(K&& x)`: inserts `value_type(x)` when no equivalent element exists. -/
def FlatKeys.insertTransparent {Key K : Type} (ti : TransparentInsert Key K) (x : K)
    (c : FlatKeys Key) : WithCost (FlatKeys Key × Nat × Bool) := c.insert (ti.construct x)

/-- If the set already contains an element equivalent to `x`, `*this` is
unchanged ([flat.set.modifiers]/3). -/
theorem insert_present_unchanged {Key : Type} (c : FlatKeys Key) (x : Key)
    (h : (c.find x).1.isSome = true) : ((c.insert x).1).1 = c := by
  simp only [FlatKeys.insert]
  split
  · rfl
  · next hnone =>
    rw [hnone] at h
    exact absurd h (by simp)

/-- The `bool` component is `true` iff insertion took place and the returned
iterator points to the inserted (or found) element
([flat.set.modifiers]/4). -/
theorem insert_return {Key : Type} (c : FlatKeys Key) (x : Key) :
    (((c.insert x).1).2.2 = true ↔ (c.find x).1 = none) ∧
      (((c.insert x).1).1.keys[((c.insert x).1).2.1]? = some x ∨
        ((c.insert x).1).1 = c) := by
  constructor
  · simp only [FlatKeys.insert]
    split
    · next h => simp [h]
    · next heq => simp [heq]
  · cases hf : (c.find x).1 with
    | some k => exact Or.inr (by simp only [FlatKeys.insert, hf])
    | none =>
      refine Or.inl ?_
      simp only [FlatKeys.insert, hf]
      have hl1 : (c.lowerBound x).1 ≤ c.keys.length := by
        simp only [FlatKeys.lowerBound]
        exact (firstTrue_bounds _ _ 0 c.keys.length (Nat.zero_le _)).2
      exact insertAt_getElem? x _ _ hl1

/-- The transparent overloads: `insert(K&& x)` is `insert` of the converted
value, so all `insert` specifications apply with `x` replaced by
`construct x` ([flat.set.modifiers], paragraphs 1 to 4). -/
theorem insertTransparent_return {Key K : Type} (ti : TransparentInsert Key K) (x : K)
    (c : FlatKeys Key) : ((c.insertTransparent ti x).1).2.2 = true ↔ (c.find (ti.construct x)).1 = none :=
  (insert_return c (ti.construct x)).1

/-- Expects `find(x) == find(u)`: under the heterogeneous equivalence, the set
contains an element equivalent to the converted value `u = construct x`
exactly when some stored key is heterogeneously equivalent to `x`
([flat.set.modifiers]/2). -/
theorem insertTransparent_expects {Key K : Type} (ti : TransparentInsert Key K) (x : K)
    (compK : K → Key → Bool) (compK' : Key → K → Bool) {c : FlatKeys Key}
    (S : StrictWeakOrder c.comp) (h : SortedLe c.comp c.keys)
    (hex : ∀ y : Key, Equiv c.comp (ti.construct x) y ↔ EquivHetero compK compK' x y) :
    (c.find (ti.construct x)).1.isSome = true ↔
      ∃ i, ∃ hi : i < c.keys.length, EquivHetero compK compK' x (c.keys[i]'hi) := by
  refine Iff.trans (find_spec S h _).symm ?_
  constructor
  · rintro ⟨i, hi, he⟩; exact ⟨i, hi, (hex _).mp (Equiv.symm he)⟩
  · rintro ⟨i, hi, he⟩; exact ⟨i, hi, Equiv.symm ((hex _).mpr he)⟩

end CppStd.Containers.Part09
