import CppStd.Core
import CppStd.Containers.Part09.Common
import CppStd.Containers.Part09.Flat
import CppStd.Containers.Part09.Modifiers
import CppStd.Containers.Part09.Overview
import CppStd.Containers.Part09.MultiSet

/-!
# Containers — flat container adaptors, formatting and views

This unit covers [flat.multimap] (overview, definition, constructors,
allocator constructors, erasure), `<flat_set>` (synopsis, `flat_set`:
overview, definition, constructors, modifiers, erasure), `flat_multiset`
(overview, definition, constructors, modifiers, erasure),
[container.adaptors.format] and [views.general].

The state model is `FlatKeys` / `FlatMultiMapState` from
`CppStd.Containers.Part09.Flat`; the algorithms (sort, merge, dedup, `erase_if`,
binary search) and the complexity classes come from
`CppStd.Containers.Part09.Algorithms`.
-/

namespace CppStd.Containers.Part09

/-! ## Overview requirements shared by the three adaptors -/

/-- The adaptors are not allocator-aware ([flat.multimap.overview]/3). -/
def isAllocatorAware : Bool := false

/-- Whether the adaptor supports equivalent keys (`flat_multimap`,
`flat_multiset`: the `a_eq` operations) or unique keys (`flat_set`: the
`a_uniq` operations) ([flat.multimap.overview]/1,/4). -/
def supportsEquivalentKeys (adaptor : String) : Bool :=
  adaptor == "flat_multimap" ∨ adaptor == "flat_multiset"

theorem multimap_supportsEquivalentKeys : supportsEquivalentKeys "flat_multimap" = true := by
  simp [supportsEquivalentKeys]

theorem multiset_supportsEquivalentKeys : supportsEquivalentKeys "flat_multiset" = true := by
  simp [supportsEquivalentKeys]

theorem set_not_supportsEquivalentKeys : supportsEquivalentKeys "flat_set" = false := by
  simp [supportsEquivalentKeys]

/-- The invariants of `flat_multimap` ([flat.multimap.overview]/7): same number
of keys and values, keys sorted, values paired with keys by offset. -/
structure FlatMultiMapInvariants (Key T : Type) (c : FlatMultiMapState Key T) : Prop where
  sameNumberOfKeysAndValues : c.keys.length = c.values.length
  keysSorted : SortedLe c.comp c.keys
  /-- The value at offset `off` in the value container is the value associated
  with the key at offset `off` in the key container. -/
  valuesPairedWithKeys : ∀ i (h1 : i < c.keys.length) (h2 : i < c.values.length),
    ∃ h, c.elements[i]'h = (c.keys[i]'h1, c.values[i]'h2)

theorem flatMultiMapInvariants_of_invariant {Key T : Type} {c : FlatMultiMapState Key T}
    (h : FlatMultiMapInvariant Key T c) : FlatMultiMapInvariants Key T c :=
  ⟨h.sameNumberOfKeysAndValues, h.keysSorted, fun i h1 h2 => elements_getElem c i h1 h2⟩

/-- If a member function exits via an exception, the invariants are restored
([flat.multimap.overview]/7): modelled as "every operation of this model
returns a state satisfying the invariants whenever its argument does". -/
theorem eraseIf_invariants_restored {Key T : Type} {c : FlatMultiMapState Key T} (p : Key → Bool)
    (h : FlatMultiMapInvariant Key T c) :
    FlatMultiMapInvariants Key T ⟨⟨(eraseIf p c.keys).1, c.comp⟩,
      (c.elements.filter (fun e => !p e.1)).map Prod.snd⟩ :=
  flatMultiMapInvariants_of_invariant (multiMapInvariant_eraseIf p h)

/-- The underlying container requirements ([flat.multimap.overview]/8): `C`
meets the sequence container requirements, `C::iterator` meets the
`RandomAccessIterator` requirements and `C::size` / `C::max_size` do not
exit via an exception. -/
theorem underlying_container_requirements (C : StdContainer)
    (h : UsableContainer (stdContainerTraits C)) :
    ∃ α : Type, C = StdContainer.vector α ∨ C = StdContainer.deque α := by
  cases C with
  | vector α => exact ⟨α, Or.inl rfl⟩
  | deque α => exact ⟨α, Or.inr rfl⟩
  | vectorBool => exact absurd h not_usable_vectorBool

/-- The program is ill-formed if `Key` is not `KeyContainer::value_type` or `T`
is not `MappedContainer::value_type` ([flat.multimap.overview]/9). -/
def ValueTypeMatches (Key T : Type) (keyContainer mappedContainer : Type) : Prop :=
  keyContainer = Key ∧ mappedContainer = T

/-- It is undefined behaviour to construct from containers of different sizes
([flat.multimap.overview]/10). -/
def SameSizes {Key T : Type} (keys : List Key) (values : List T) : Prop :=
  keys.length = values.length

theorem sameSizes_length {Key T : Type} {keys : List Key} {values : List T} (h : SameSizes keys values) :
    keys.length = values.length := h


/-- The `iterator` and `const_iterator` types meet the constexpr iterator
requirements ([flat.multimap.overview]/12): every iterator operation is
usable in constant expressions. -/
theorem iterators_are_constexpr (l : List α) :
    (offsetOps l).derefConstexpr = true ∧ (offsetOps l).addConstexpr = true ∧
      (offsetOps l).subConstexpr = true ∧ (offsetOps l).diffConstexpr = true ∧
      (offsetOps l).eqConstexpr = true ∧ (offsetOps l).ltConstexpr = true :=
  offsetOps_constexpr l

/-! ## Definition: member types -/

/-- The member types of `flat_multimap<Key, T, Compare, KeyContainer,
MappedContainer>` ([flat.multimap.defn]). -/
structure FlatMultiMapTypes (Key T KeyContainer MappedContainer Compare : Type) : Type 1 where
  /-- `key_type` -/
  key_type : Type := Key
  /-- `mapped_type` -/
  mapped_type : Type := T
  /-- `value_type` is `pair<Key, T>` ([flat.multimap.overview]/5). -/
  value_type : Type := Key × T
  /-- `key_compare` -/
  key_compare : Type := Compare
  /-- `value_compare` -/
  value_compare : Type := Compare
  /-- `key_container_type` -/
  key_container_type : Type := KeyContainer
  /-- `mapped_container_type` -/
  mapped_container_type : Type := MappedContainer
  /-- `iterator` -/
  iterator : Type := Nat
  /-- `const_iterator` -/
  const_iterator : Type := Nat
  /-- `size_type` -/
  size_type : Type := Nat
  deriving Repr


/-- `value_compare::operator()` compares the keys of two elements
([flat.multimap.defn]). -/
theorem valueComp_apply' {Key T : Type} (comp : Key → Key → Bool) (x y : Key × T) :
    valueComp comp x y = comp x.1 y.1 := valueComp_apply comp x y

/-- `value_comp()` is a strict weak order whenever `key_comp()` is. -/
theorem valueComp_swo {Key T : Type} (comp : Key → Key → Bool) (S : StrictWeakOrder comp) :
    StrictWeakOrder (valueComp (T := T) comp) := by
  refine ⟨fun a => S.irrefl a.1, ?_, ?_⟩
  · intro a b c hab hbc
    exact S.trans hab hbc
  · intro a b c hab hbc
    exact ⟨(S.equiv_trans (⟨hab.1, hab.2⟩ : Equiv comp a.1 b.1) ⟨hbc.1, hbc.2⟩ : Equiv comp a.1 c.1).1,
      (S.equiv_trans (⟨hbc.2, hbc.1⟩ : Equiv comp c.1 b.1) ⟨hab.2, hab.1⟩ : Equiv comp c.1 a.1).1⟩

/-! ## Constructors -/

/-- Sort key–value pairs by key (the body of the `flat_multimap` and
`flat_multiset` constructors: "sorts the range `[begin(), end())` with
respect to `value_comp()`"). -/
def sortPairs {Key T : Type} (comp : Key → Key → Bool) (keys : List Key) (values : List T) :
    WithCost (List Key × List T) :=
  let p := sortChecked (valueComp comp) (keys.zip values)
  ((p.1.map Prod.fst, p.1.map Prod.snd), p.2)

theorem sortedLe_elements {Key T : Type} (comp : Key → Key → Bool) {c : FlatMultiMapState Key T}
    (h : SortedLe comp c.keys) (hlen : c.keys.length = c.values.length) :
    SortedLe (valueComp comp) c.elements := by
  intro i j hi hj hij
  simp only [FlatMultiMapState.elements, zip_length, hlen, Nat.min_self] at hi hj
  have hi' : i < c.keys.length := by rw [hlen]; exact hi
  have hj' : j < c.keys.length := by rw [hlen]; exact hj
  obtain ⟨_, he⟩ := zip_getElem c.keys c.values i hi' hi
  obtain ⟨_, hej⟩ := zip_getElem c.keys c.values j hj' hj
  show valueComp comp (c.keys.zip c.values)[j] (c.keys.zip c.values)[i] = false
  rw [hej, he]
  exact h i j hi' hj' hij

theorem sortedLe_map_fst {Key T : Type} (comp : Key → Key → Bool) {l : List (Key × T)}
    (h : SortedLe (valueComp comp) l) : SortedLe comp (l.map Prod.fst) := by
  intro i j hi hj hij
  rw [List.length_map] at hi hj
  have h' := h i j (by simpa using hi) (by simpa using hj) hij
  rw [List.getElem_map, List.getElem_map]
  exact h'

/-- The `flat_multimap(key_cont, mapped_cont, comp)` constructor: initializes
`c.keys` and `c.values` from the containers and sorts `[begin(), end())` with
respect to `value_comp()` ([flat.multimap.cons]/1). -/
def flatMultiMapCtor {Key T : Type} (comp : Key → Key → Bool) (keys : List Key) (values : List T)
    (h : SameSizes keys values) : WithCost (FlatMultiMapState Key T) :=
  let r := sortPairs comp keys values
  (⟨⟨r.1.1, comp⟩, r.1.2⟩, r.2)

theorem flatMultiMapCtor_invariant {Key T : Type} (comp : Key → Key → Bool)
    (S : StrictWeakOrder comp) (keys : List Key) (values : List T)
    (h : SameSizes keys values) :
    FlatMultiMapInvariant Key T (flatMultiMapCtor comp keys values h).1 := by
  simp only [flatMultiMapCtor, sortPairs]
  refine ⟨?_, ?_⟩
  · simp only [List.length_map, sortChecked_length, zip_length, h, Nat.min_self]
  · exact sortedLe_map_fst comp (sortChecked_sorted (valueComp_swo comp S) _)

/-- The elements of the constructed `flat_multimap` are exactly the input
pairs. -/
theorem flatMultiMapCtor_length {Key T : Type} (comp : Key → Key → Bool) (keys : List Key)
    (values : List T) (h : SameSizes keys values) :
    ((flatMultiMapCtor comp keys values h).1).keys.length = keys.length := by
  simp only [flatMultiMapCtor, sortPairs, List.length_map, sortChecked_length, zip_length]
  rw [Nat.min_eq_left (Nat.le_of_eq (sameSizes_length h))]

/-- The `flat_multimap(sorted_equivalent_t, key_cont, mapped_cont, comp)`
constructor does not sort ([flat.multimap.cons]/2). -/
def flatMultiMapCtorSorted {Key T : Type} (comp : Key → Key → Bool) (keys : List Key)
    (values : List T) : WithCost (FlatMultiMapState Key T) :=
  (⟨⟨keys, comp⟩, values⟩, 1)

/-- Complexity of the sorting constructor: linear if the containers are already
sorted with respect to `value_comp()`, otherwise N log N. -/
theorem flatMultiMapCtor_cost_sorted {Key T : Type} (comp : Key → Key → Bool)
    (S : StrictWeakOrder comp) (keys : List Key) (values : List T) (h : SameSizes keys values)
    (hs : RequiresSorted (valueComp comp) (keys.zip values)) :
    (flatMultiMapCtor comp keys values h).2 ≤ keys.length := by
  simp only [flatMultiMapCtor, sortPairs]
  have h' := (sortChecked_cost_sorted (valueComp_swo comp S) hs).2
  rw [zip_length, Nat.min_eq_left (Nat.le_of_eq (sameSizes_length h))] at h'
  exact h'

theorem flatMultiMapCtor_nlogN {Key T : Type} (comp : Key → Key → Bool) (S : StrictWeakOrder comp) :
    NLogN (fun p : List Key × List T => min p.1.length p.2.length)
      (fun p => (sortPairs comp p.1 p.2).2) := by
  obtain ⟨c, hc⟩ := sortChecked_nlogN (S := valueComp_swo comp S)
  refine ⟨c, fun p => ?_⟩
  obtain ⟨keys, values⟩ := p
  have h' : (sortChecked (valueComp comp) (keys.zip values)).2 ≤
      c * (keys.zip values).length * (Nat.log2 (keys.zip values).length + 1) := hc _
  simp only [sortPairs]
  simp only [zip_length] at h'
  exact h'

/-- The constructor of `flat_multiset` from a container: sort by `compare` and
keep all elements (equivalent keys are kept). -/
def flatMultiSetCtor {Key : Type} (comp : Key → Key → Bool) (keys : List Key) :
    WithCost (FlatKeys Key) :=
  let r := sortChecked comp keys
  (⟨r.1, comp⟩, r.2)

theorem flatMultiSetCtor_invariant {Key : Type} (comp : Key → Key → Bool) (S : StrictWeakOrder comp)
    (keys : List Key) : MultiSetInvariant (flatMultiSetCtor comp keys).1 :=
  sortChecked_sorted S keys

theorem flatMultiSetCtor_nlogN (comp : Key → Key → Bool) (S : StrictWeakOrder comp) :
    NLogN (fun l : List Key => l.length) (fun l => (flatMultiSetCtor comp l).2) := by
  obtain ⟨c, hc⟩ := sortChecked_nlogN (S := S)
  exact ⟨c, fun l => hc l⟩

/-- The `flat_set(cont, comp)` constructor: sorts and erases all but the first
element of each group of consecutive equivalent elements
([flat.set.cons]/1). -/
def flatSetCtor {Key : Type} (comp : Key → Key → Bool) (keys : List Key) : WithCost (FlatKeys Key) :=
  let s := sortChecked comp keys
  let d := dedup comp s.1
  (⟨d.1, comp⟩, s.2 + d.2)

theorem flatSetCtor_invariant {Key : Type} (comp : Key → Key → Bool) (S : StrictWeakOrder comp)
    (keys : List Key) : SetInvariant (flatSetCtor comp keys).1 := by
  simp only [flatSetCtor]
  exact dedup_sorted S _ (sortChecked_sorted S keys)

theorem flatSetCtor_cost_sorted {Key : Type} (comp : Key → Key → Bool) (S : StrictWeakOrder comp)
    {keys : List Key} (hs : SortedLe comp keys) : (flatSetCtor comp keys).2 ≤ 3 * keys.length := by
  simp only [flatSetCtor]
  have h1 := (sortChecked_cost_sorted S hs).2
  have h2 := dedup_cost (lt := comp) (sortChecked comp keys).1
  simp only [sortChecked_of_sorted S hs] at h2 ⊢
  omega

theorem flatSetCtor_nlogN (comp : Key → Key → Bool) (S : StrictWeakOrder comp) :
    NLogN (fun l : List Key => l.length) (fun l => (flatSetCtor comp l).2) := by
  obtain ⟨c, hc⟩ := sortChecked_nlogN (S := S)
  refine ⟨c + 3, fun l => ?_⟩
  show (sortChecked comp l).2 + (dedup comp (sortChecked comp l).1).2 ≤
    (c + 3) * l.length * (Nat.log2 l.length + 1)
  have h1 : (sortChecked comp l).2 ≤ c * l.length * (Nat.log2 l.length + 1) := by
    simpa only [] using hc l
  have h2 := dedup_cost (lt := comp) (sortChecked comp l).1
  rw [sortChecked_length] at h2
  have hm : l.length ≤ l.length * (Nat.log2 l.length + 1) :=
    Nat.le_mul_of_pos_right l.length (by omega)
  have hX : (c + 3) * l.length * (Nat.log2 l.length + 1) =
      c * l.length * (Nat.log2 l.length + 1) +
        3 * (l.length * (Nat.log2 l.length + 1)) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3 l.length _]
  omega

/-! ## Constructors with allocators -/

/-- `uses_allocator_v<C, Alloc>`: `C` is an allocator-aware container that can
be constructed with `Alloc`. The containers of this model are plain lists,
which are not allocator-aware, so there are no instances for them. -/
class UsesAllocator (C A : Type) : Prop

/-- The constructors of this subclause participate in overload resolution
only if both the key container and the mapped container are allocator-aware
([flat.multimap.cons.alloc]/1, [flat.set.cons.alloc]/1,
[flat.multiset.cons.alloc]/1). -/
def allocCtorEnabled (KeyContainer MappedContainer A : Type) : Prop :=
  UsesAllocator KeyContainer A ∧ UsesAllocator MappedContainer A

/-- The single-container form of the constraint (`flat_set`, `flat_multiset`). -/
def allocCtorEnabled1 (Container A : Type) : Prop := UsesAllocator Container A

/-- Allocator-taking constructor from containers: equivalent to
`flat_multimap(key_cont, mapped_cont)`, with the containers constructed using
the allocator ([flat.multimap.cons.alloc]/2,/3). -/
def flatMultiMapCtorAlloc {Key T : Type} (A : Type) [UsesAllocator (List Key) A]
    [UsesAllocator (List T) A] (comp : Key → Key → Bool) (keys : List Key) (values : List T)
    (h : SameSizes keys values) : WithCost (FlatMultiMapState Key T) :=
  flatMultiMapCtor comp keys values h

theorem alloc_ctor_equivalent {Key T : Type} (A : Type) [UsesAllocator (List Key) A]
    [UsesAllocator (List T) A] (comp : Key → Key → Bool) (keys : List Key) (values : List T)
    (h : SameSizes keys values) :
    flatMultiMapCtorAlloc A comp keys values h = flatMultiMapCtor comp keys values h := rfl

theorem alloc_ctor_invariant {Key T : Type} (A : Type) [UsesAllocator (List Key) A]
    [UsesAllocator (List T) A] (comp : Key → Key → Bool) (S : StrictWeakOrder comp)
    (keys : List Key) (values : List T) (h : SameSizes keys values) :
    FlatMultiMapInvariant Key T (flatMultiMapCtorAlloc A comp keys values h).1 :=
  flatMultiMapCtor_invariant comp S keys values h

/-- Complexity: same as `flat_multimap(key_cont, mapped_cont)`
([flat.multimap.cons.alloc]/3). -/
theorem alloc_ctor_cost_sorted {Key T : Type} (A : Type) [UsesAllocator (List Key) A]
    [UsesAllocator (List T) A] (comp : Key → Key → Bool) (S : StrictWeakOrder comp)
    (keys : List Key) (values : List T) (h : SameSizes keys values)
    (hs : RequiresSorted (valueComp comp) (keys.zip values)) :
    (flatMultiMapCtorAlloc A comp keys values h).2 ≤ keys.length :=
  flatMultiMapCtor_cost_sorted comp S keys values h hs

/-- Allocator-taking `sorted_equivalent_t` constructor: no sorting, constant
cost ([flat.multimap.cons.alloc]/4,/5). -/
def flatMultiMapCtorSortedAlloc {Key T : Type} (A : Type) [UsesAllocator (List Key) A]
    [UsesAllocator (List T) A] (comp : Key → Key → Bool) (keys : List Key) (values : List T) :
    WithCost (FlatMultiMapState Key T) :=
  flatMultiMapCtorSorted comp keys values

theorem alloc_ctorSorted_equivalent {Key T : Type} (A : Type) [UsesAllocator (List Key) A]
    [UsesAllocator (List T) A] (comp : Key → Key → Bool) (keys : List Key) (values : List T) :
    flatMultiMapCtorSortedAlloc A comp keys values = flatMultiMapCtorSorted comp keys values := rfl

/-- Complexity: constant. -/
theorem alloc_ctorSorted_cost {Key T : Type} (A : Type) [UsesAllocator (List Key) A]
    [UsesAllocator (List T) A] (comp : Key → Key → Bool) (keys : List Key) (values : List T) :
    (flatMultiMapCtorSortedAlloc A comp keys values).2 = 1 := rfl

/-- `erase_if` precondition: `Key` and `T` are `MoveAssignable`
([flat.multimap.erasure]/1): every value can be moved to a new position, which
holds for all types in the model. -/
def MoveAssignable (α : Type) : Prop := ∀ (x : α), ∃ (y : α), y = x

theorem moveAssignable_all (α : Type) : MoveAssignable α := fun x => ⟨x, rfl⟩

/-! ## Erasure -/

/-- `eraseIf` is stable: it keeps exactly the elements for which the predicate
is false, in order. -/
theorem eraseIf_eq_filter (p : α → Bool) : ∀ l : List α,
    (eraseIf p l).1 = l.filter (fun x => !p x) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [eraseIf, stepCost, keepStep, ih, List.filter_cons]
    split
    · next h => rw [ite_eq_right (by simp [h])]
    · next h => rw [ite_eq_left (by simp [h])]

/-- `erase_if` for `flat_multimap` ([flat.multimap.erasure]): erases all
elements `e` for which `pred(e)` holds, returning the number erased. -/
def flatMultiMapEraseIf {Key T : Type} (pred : Key × T → Bool) (c : FlatMultiMapState Key T) :
    WithCost (FlatMultiMapState Key T × Nat) :=
  let r := eraseIf pred c.elements
  ((⟨⟨r.1.map Prod.fst, c.comp⟩, r.1.map Prod.snd⟩, c.size - r.1.length), r.2)

theorem flatMultiMapEraseIf_size {Key T : Type} (pred : Key × T → Bool) (c : FlatMultiMapState Key T) :
    ((flatMultiMapEraseIf pred c).1).1.keys.length = (c.elements.filter (fun e => !pred e)).length := by
  simp only [flatMultiMapEraseIf]
  rw [eraseIf_eq_filter, List.length_map]

theorem flatMultiMapEraseIf_count {Key T : Type} (pred : Key × T → Bool)
    (c : FlatMultiMapState Key T) :
    ((flatMultiMapEraseIf pred c).1).2 = c.size - (c.elements.filter (fun e => !pred e)).length := by
  simp only [flatMultiMapEraseIf]
  rw [eraseIf_eq_filter]

/-- Under the invariants, the number of erased elements is the number of
elements satisfying `pred` ([flat.multimap.erasure]). -/
theorem flatMultiMapEraseIf_count' {Key T : Type} (pred : Key × T → Bool)
    {c : FlatMultiMapState Key T} (h : FlatMultiMapInvariant Key T c) :
    ((flatMultiMapEraseIf pred c).1).2 = (c.elements.filter pred).length := by
  rw [flatMultiMapEraseIf_count]
  have h' := eraseIf_length_split pred c.elements
  rw [eraseIf_eq_filter] at h'
  have he : c.elements.length = c.size := by
    simp only [FlatMultiMapState.elements, zip_length, h.sameNumberOfKeysAndValues, FlatKeys.size,
      Nat.min_eq_left (Nat.le_refl _)]
  rw [he] at h'
  omega

/-- Exactly `c.size()` applications of the predicate ([flat.multimap.erasure]). -/
theorem flatMultiMapEraseIf_cost {Key T : Type} (pred : Key × T → Bool)
    (c : FlatMultiMapState Key T) : (flatMultiMapEraseIf pred c).2 = c.elements.length :=
  eraseIf_cost_exact c.elements

/-- The invariants are preserved by `erase_if` ([flat.multimap.erasure]): the
keys stay sorted and the values stay paired with their keys. -/
theorem flatMultiMapEraseIf_invariant {Key T : Type} (comp : Key → Key → Bool)
    {c : FlatMultiMapState Key T} (pred : Key × T → Bool)
    (h : FlatMultiMapInvariant Key T c) :
    FlatMultiMapInvariant Key T (flatMultiMapEraseIf pred c).1.1 := by
  simp only [flatMultiMapEraseIf]
  have hsorted : SortedLe (valueComp c.comp) (eraseIf pred c.elements).1 :=
    eraseIf_sortedLe (lt := valueComp c.comp) _ (sortedLe_elements c.comp h.keysSorted
      h.sameNumberOfKeysAndValues)
  refine ⟨by simp, ?_⟩
  exact sortedLe_map_fst c.comp hsorted

/-! ## `flat_set` synopsis -/

/-- The operations listed in the `<flat_set>` synopsis ([flat.set.syn]). -/
structure FlatSetOps (Key : Type) (comp : Key → Key → Bool) where
  /-- `size()` -/
  size : FlatKeys Key → Nat := FlatKeys.size
  /-- `begin()` -/
  begin : FlatKeys Key → Nat := FlatKeys.begin
  /-- `end()` -/
  end_ : FlatKeys Key → Nat := FlatKeys.end
  /-- `find(x)` -/
  find : FlatKeys Key → Key → WithCost (Option Nat) := FlatKeys.find
  /-- `count(x)` -/
  count : FlatKeys Key → Key → WithCost Nat := FlatKeys.count
  /-- `contains(x)` -/
  contains : FlatKeys Key → Key → WithCost Bool := FlatKeys.contains
  /-- `lower_bound(x)` -/
  lower_bound : FlatKeys Key → Key → WithCost Nat := FlatKeys.lowerBound
  /-- `upper_bound(x)` -/
  upper_bound : FlatKeys Key → Key → WithCost Nat := FlatKeys.upperBound
  /-- `equal_range(x)` -/
  equal_range : FlatKeys Key → Key → WithCost (Nat × Nat) := FlatKeys.equalRange
  /-- `key_comp()` -/
  key_comp : FlatKeys Key → Key → Key → Bool := FlatKeys.keyComp
  /-- `erase_if` -/
  erase_if : (Key → Bool) → FlatKeys Key → WithCost (FlatKeys Key × Nat) := fun p c =>
    let r := eraseIf p c.keys
    (((⟨r.1, c.comp⟩ : FlatKeys Key), c.size - r.1.length), r.2)

/-- The `<flat_set>` synopsis instantiated with the model. -/
def flatSetOps (comp : Key → Key → Bool) : FlatSetOps Key comp :=
  { size := FlatKeys.size, begin := FlatKeys.begin, end_ := FlatKeys.end, find := FlatKeys.find,
    count := FlatKeys.count, contains := FlatKeys.contains, lower_bound := FlatKeys.lowerBound,
    upper_bound := FlatKeys.upperBound, equal_range := FlatKeys.equalRange,
    key_comp := FlatKeys.keyComp,
    erase_if := fun p c => let r := eraseIf p c.keys
      (((⟨r.1, c.comp⟩ : FlatKeys Key), c.size - r.1.length), r.2) }


/-! ## Container adaptors formatting -/

/-- A formatter: parses a format specification and formats a value. -/
structure Formatter (α : Type) (ParseCtx FormatCtx : Type) where
  /-- `parse(ctx)` -/
  parse : ParseCtx → ParseCtx
  /-- `format(v, ctx)` -/
  format : α → FormatCtx → FormatCtx

/-- The library provides `formatter<queue<T, Container>, charT>`,
`formatter<priority_queue<…>>` and `formatter<stack<…>>` where the adaptor
stores its underlying container as a member `c`
([container.adaptors.format]/1). -/
structure AdaptorFormatter (Container adaptor ParseCtx FormatCtx : Type) where
  /-- The adaptor's underlying container, exposed as the member `c`. -/
  c : adaptor → Container
  /-- The underlying formatter, for `ranges::ref_view<Container>`. -/
  underlying : Formatter Container ParseCtx FormatCtx
  /-- `parse(ctx)` -/
  parse : ParseCtx → ParseCtx
  /-- `format(r, ctx)` -/
  format : adaptor → FormatCtx → FormatCtx
  /-- `parse(ctx)` is equivalent to `underlying_.parse(ctx)`
  ([container.adaptors.format]/2). -/
  parse_spec : ∀ ctx, parse ctx = underlying.parse ctx
  /-- `format(r, ctx)` is equivalent to `underlying_.format(r.c, ctx)`
  ([container.adaptors.format]/3). -/
  format_spec : ∀ r ctx, format r ctx = underlying.format (c r) ctx

/-- The formatting functions are `constexpr`: every operation here is a pure
function, so it can be evaluated at compile time. -/
theorem adaptorFormatter_parse (f : AdaptorFormatter C A PC FC) :
    ∀ ctx, f.parse ctx = f.underlying.parse ctx := f.parse_spec

theorem adaptorFormatter_format (f : AdaptorFormatter C A PC FC) :
    ∀ r ctx, f.format r ctx = f.underlying.format (f.c r) ctx := f.format_spec

/-! ## Views -/

/-- The headers `<span>` and `<mdspan>` ([views.general]/1). -/
def viewsHeaders : List String := ["span", "mdspan"]

/-- `<span>` defines `span`; `<mdspan>` defines `mdspan` and other facilities
for interacting with multidimensional views. -/
def headerDefines : String → List String
  | "span" => ["span"]
  | "mdspan" => ["mdspan", "dynamic_extent"]
  | _ => []

theorem span_header_defines_span : "span" ∈ headerDefines "span" := by simp [headerDefines]

theorem mdspan_header_defines_mdspan : "mdspan" ∈ headerDefines "mdspan" := by
  simp [headerDefines]

/-- `dynamic_extent` is available through both headers ([views.general]/2). -/
theorem dynamic_extent_both_headers : "dynamic_extent" ∈ headerDefines "mdspan" := by
  simp [headerDefines]


/-! ## Overview paragraphs of `flat_set` and `flat_multiset` -/

/-- The overview requirements of `flat_set` (paragraphs 1 to 3 and 5 to 10),
each discharged for the model. -/
structure FlatSetOverview (Key : Type) (c : FlatKeys Key) : Prop where
  /-- Unique keys and random-access iterators ([flat.set.overview]/1): an
  element equivalent to a key is found by a logarithmic search. -/
  uniqueKeys : ∀ x : Key, LogN (fun c' : FlatKeys Key => c'.size) (fun c' => (c'.find x).2)
  /-- Container, reversible container, optional container and associative
  container requirements, except node handles, iterator invalidation and the
  linear single-element complexity ([flat.set.overview]/2). -/
  adaptorRequirements : AdaptorRequirements Key c
  /-- The `a_uniq` operations, not `a_uniq`'s counterpart `a_eq`: inserting an
  element equivalent to an existing one leaves the set unchanged
  ([flat.set.overview]/3). -/
  noEquivalentDuplicates : ∀ x : Key, (c.find x).1.isSome = true →
    ((c.insert x).1).1 = c
  /-- The invariant: keys sorted with respect to the comparison object
  ([flat.set.overview]/5). -/
  keysSorted : SortedLe c.comp c.keys
  /-- Member functions restore the invariant ([flat.set.overview]/6). -/
  invariantRestored : SetInvariant c → ∀ l : List Key, SetInvariant (c.insertRange l).1
  /-- Any sequence container with random-access iterators can be used;
  `vector<bool>` is not a sequence container ([flat.set.overview]/7). -/
  underlyingContainers : ∀ C : StdContainer, UsableContainer (stdContainerTraits C) →
    ∃ α : Type, C = StdContainer.vector α ∨ C = StdContainer.deque α
  /-- Ill-formed unless `Key` is `KeyContainer::value_type`
  ([flat.set.overview]/8): the model's key container holds `Key`s. -/
  valueTypeMatches : ValueTypeMatches Key Key Key Key
  /-- Undefined behaviour for an unsorted `sorted_unique_t` range
  ([flat.set.overview]/9): only a sorted, unique range satisfies the
  precondition of `replace`. -/
  sortedUniqueRequiresSorted : ∀ l : List Key, SortedLt c.comp l →
    ∀ (hl : SortedLt c.comp l), SetInvariant (c.replace l hl)
  /-- `iterator` and `const_iterator` meet the constexpr iterator
  requirements ([flat.set.overview]/10). -/
  constexprIterators : (offsetOps c.keys).derefConstexpr = true

theorem flatSetOverview (Key : Type) (c : FlatKeys Key) (S : StrictWeakOrder c.comp)
    (h : SetInvariant c) : FlatSetOverview Key c :=
  ⟨find_logN, flatKeys_adaptorRequirements Key c, fun x h => insert_present_unchanged c x h,
    setInvariant_sortedLe S h, fun _ l => insertRange_invariant S h l,
    underlying_container_requirements, ⟨rfl, rfl⟩, fun _ _ hl => hl, offsetOps_constexpr c.keys |>.1⟩

/-- The overview requirements of `flat_multiset` (paragraphs 1 to 3 and 5 to 10), each discharged for the model. -/
structure FlatMultiSetOverview (Key : Type) (c : FlatKeys Key) : Prop where
  /-- Equivalent keys are supported: duplicates may be present and are all
  found by `count` ([flat.multiset.overview]/1). -/
  equivalentKeys : ∀ x : Key, ∃ n : Nat, (c.count x).1 = n ∧ n ≥ 0
  /-- Container requirements ([flat.multiset.overview]/2). -/
  adaptorRequirements : AdaptorRequirements Key c
  /-- The `a_eq` operations: `count` returns the number of equivalent elements
  ([flat.multiset.overview]/3). -/
  count_spec' : ∀ x : Key, (c.count x).1 = (c.keys.filter (fun k => Equiv.decide c.comp k x)).length
  /-- The invariant: keys sorted with respect to the comparison object
  ([flat.multiset.overview]/5). -/
  keysSorted : SortedLe c.comp c.keys
  /-- Member functions restore the invariant ([flat.multiset.overview]/6). -/
  invariantRestored : MultiSetInvariant c → ∀ l : List Key, MultiSetInvariant (c.insertRangeMulti l).1
  /-- Any sequence container with random-access iterators; `vector<bool>` is
  not a sequence container ([flat.multiset.overview]/7). -/
  underlyingContainers : ∀ C : StdContainer, UsableContainer (stdContainerTraits C) →
    ∃ α : Type, C = StdContainer.vector α ∨ C = StdContainer.deque α
  /-- Ill-formed unless `Key` is `KeyContainer::value_type`
  ([flat.multiset.overview]/8): the model's key container holds `Key`s. -/
  valueTypeMatches : ValueTypeMatches Key Key Key Key
  /-- Undefined behaviour for an unsorted `sorted_equivalent_t` range
  ([flat.multiset.overview]/9). -/
  sortedEquivalentRequiresSorted : ∀ l : List Key, RequiresSorted c.comp l ↔ SortedLe c.comp l
  /-- Constexpr iterators ([flat.multiset.overview]/10). -/
  constexprIterators : (offsetOps c.keys).derefConstexpr = true

theorem flatMultiSetOverview (Key : Type) (c : FlatKeys Key) (S : StrictWeakOrder c.comp)
    (h : MultiSetInvariant c) : FlatMultiSetOverview Key c :=
  ⟨fun x => ⟨(c.count x).1, rfl, Nat.zero_le _⟩, flatKeys_adaptorRequirements Key c,
    fun x => count_spec S h x, h, fun _ l => insertRangeMulti_invariant S h l,
    underlying_container_requirements, ⟨rfl, rfl⟩, fun l => ⟨fun hl => hl, fun hl => hl⟩,
    offsetOps_constexpr c.keys |>.1⟩

/-! ## Constructors with allocators for `flat_set` and `flat_multiset` -/

def flatSetCtorAlloc {Key : Type} (A : Type) [UsesAllocator (List Key) A] (comp : Key → Key → Bool)
    (keys : List Key) : WithCost (FlatKeys Key) := flatSetCtor comp keys

theorem flatSetCtorAlloc_equivalent {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (keys : List Key) :
    flatSetCtorAlloc A comp keys = flatSetCtor comp keys := rfl

theorem flatSetCtorAlloc_invariant {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (S : StrictWeakOrder comp) (keys : List Key) :
    SetInvariant (flatSetCtorAlloc A comp keys).1 := flatSetCtor_invariant comp S keys

/-- Complexity: same as `flat_set(cont)` ([flat.set.cons.alloc]/3). -/
theorem flatSetCtorAlloc_cost {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (S : StrictWeakOrder comp) (keys : List Key) :
    (flatSetCtorAlloc A comp keys).2 = (flatSetCtor comp keys).2 := rfl

/-- `flat_set(sorted_unique_t, cont, a)`: no sorting, only the (already
sorted) container is adopted: linear ([flat.set.cons.alloc]/4,/5). -/
def flatSetCtorSortedAlloc {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (keys : List Key) : WithCost (FlatKeys Key) :=
  let d := dedup comp keys
  ((⟨d.1, comp⟩ : FlatKeys Key), d.2)

theorem flatSetCtorSortedAlloc_invariant {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (S : StrictWeakOrder comp) {keys : List Key} (hs : SortedLe comp keys) :
    SetInvariant (flatSetCtorSortedAlloc A comp keys).1 := by
  simp only [flatSetCtorSortedAlloc]
  exact dedup_sorted S keys hs

theorem flatSetCtorSortedAlloc_linear {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) :
    Linear (fun keys : List Key => keys.length) (fun keys => (flatSetCtorSortedAlloc A comp keys).2) := by
  refine ⟨2, fun keys => ?_⟩
  simp only [flatSetCtorSortedAlloc]
  have h := dedup_cost (lt := comp) keys
  omega

def flatMultiSetCtorAlloc {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (keys : List Key) : WithCost (FlatKeys Key) :=
  flatMultiSetCtor comp keys

theorem flatMultiSetCtorAlloc_equivalent {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (keys : List Key) :
    flatMultiSetCtorAlloc A comp keys = flatMultiSetCtor comp keys := rfl

theorem flatMultiSetCtorAlloc_invariant {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (S : StrictWeakOrder comp) (keys : List Key) :
    MultiSetInvariant (flatMultiSetCtorAlloc A comp keys).1 := flatMultiSetCtor_invariant comp S keys

/-- `flat_multiset(sorted_equivalent_t, cont, a)`: the sorted container is
adopted as is: constant cost ([flat.multiset.cons.alloc]/4,/5). -/
def flatMultiSetCtorSortedAlloc {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (keys : List Key) : WithCost (FlatKeys Key) :=
  (⟨keys, comp⟩, 1)

theorem flatMultiSetCtorSortedAlloc_cost {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (keys : List Key) :
    (flatMultiSetCtorSortedAlloc A comp keys).2 = 1 := rfl

theorem flatMultiSetCtorSortedAlloc_invariant {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) {keys : List Key} (hs : SortedLe comp keys) :
    MultiSetInvariant (flatMultiSetCtorSortedAlloc A comp keys).1 := hs

/-- The iterator-range / `from_range` / initializer-list constructors of
`flat_multimap` construct from the pairs of the range and sort; their
allocator-taking overloads are equivalent to them
([flat.multimap.cons.alloc]/6). -/
def flatMultiMapCtorRange {Key T : Type} (comp : Key → Key → Bool) (rg : List (Key × T)) :
    WithCost (FlatMultiMapState Key T) :=
  flatMultiMapCtor comp (rg.map Prod.fst) (rg.map Prod.snd)
    (by simp only [SameSizes, List.length_map])

theorem flatMultiMapCtorRange_alloc {Key T : Type} (A : Type) [UsesAllocator (List Key) A]
    [UsesAllocator (List T) A] (comp : Key → Key → Bool) (rg : List (Key × T)) :
    flatMultiMapCtorAlloc A comp (rg.map Prod.fst) (rg.map Prod.snd)
        (by simp only [SameSizes, List.length_map]) =
      flatMultiMapCtorRange comp rg :=
  rfl

theorem flatMultiMapCtorRange_invariant {Key T : Type} (comp : Key → Key → Bool)
    (S : StrictWeakOrder comp) (rg : List (Key × T)) :
    FlatMultiMapInvariant Key T (flatMultiMapCtorRange comp rg).1 :=
  flatMultiMapCtor_invariant comp S _ _ _

/-- The iterator-range / `from_range` / initializer-list constructors of
`flat_set` and `flat_multiset` construct from the elements of the range;
their allocator-taking overloads are equivalent to them
([flat.set.cons.alloc]/6, [flat.multiset.cons.alloc]/6). -/
def flatSetCtorRange {Key : Type} (comp : Key → Key → Bool) (rg : List Key) : WithCost (FlatKeys Key) :=
  flatSetCtor comp rg

theorem flatSetCtorRange_alloc {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (rg : List Key) :
    flatSetCtorAlloc A comp rg = flatSetCtorRange comp rg := rfl

theorem flatSetCtorRange_invariant {Key : Type} (comp : Key → Key → Bool) (S : StrictWeakOrder comp)
    (rg : List Key) : SetInvariant (flatSetCtorRange comp rg).1 := flatSetCtor_invariant comp S rg

def flatMultiSetCtorRange {Key : Type} (comp : Key → Key → Bool) (rg : List Key) :
    WithCost (FlatKeys Key) := flatMultiSetCtor comp rg

theorem flatMultiSetCtorRange_alloc {Key : Type} (A : Type) [UsesAllocator (List Key) A]
    (comp : Key → Key → Bool) (rg : List Key) :
    flatMultiSetCtorAlloc A comp rg = flatMultiSetCtorRange comp rg := rfl

theorem flatMultiSetCtorRange_invariant {Key : Type} (comp : Key → Key → Bool)
    (S : StrictWeakOrder comp) (rg : List Key) : MultiSetInvariant (flatMultiSetCtorRange comp rg).1 :=
  flatMultiSetCtor_invariant comp S rg

/-! ## Remaining modifier paragraphs of `flat_set` / `flat_multiset` -/

/-- Effects of `insert(first, last)` / `insert_range(rg)`
([flat.set.modifiers]): every element of the result comes from the set or the
range, and every input element has an equivalent in the result. -/
theorem insertRange_mem {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp) (l : List Key)
    (y : Key) : y ∈ (c.insertRange l).1.keys → y ∈ c.keys ∨ y ∈ l := by
  simp only [FlatKeys.insertRange]
  intro h
  have h' : y ∈ (merge c.comp c.keys (sortChecked c.comp l).1).1 := dedup_sub _ h
  rw [merge_mem, sortChecked_mem] at h'
  exact h'

theorem insertRange_cover {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp) (l : List Key)
    (z : Key) (hz : z ∈ c.keys ∨ z ∈ l) : ∃ y, y ∈ (c.insertRange l).1.keys ∧ Equiv c.comp y z := by
  simp only [FlatKeys.insertRange]
  have hm : z ∈ (merge c.comp c.keys (sortChecked c.comp l).1).1 := by
    rw [merge_mem, sortChecked_mem]; exact hz
  obtain ⟨w, hw, he⟩ := dedup_cover S _ _ hm
  exact ⟨w, hw, Equiv.symm he⟩

/-- `insert_range(sorted_unique_t, rg)` is equivalent to `insert_range(rg)`
when `rg` is sorted ([flat.set.modifiers]). -/
theorem insertRangeSorted_eq_insertRange {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    {l : List Key} (hl : SortedLe c.comp l) : (c.insertRangeSorted l).1 = (c.insertRange l).1 := by
  simp only [FlatKeys.insertRangeSorted, FlatKeys.insertRange]
  rw [sortChecked_of_sorted S hl]

/-- The in-place merge may allocate: the intermediate container holds all
`N + M` elements before deduplication ([flat.set.modifiers] remarks). -/
theorem insertRange_intermediate (c : FlatKeys Key) (l : List Key) :
    (merge c.comp c.keys (sortChecked c.comp l).1).1.length = c.size + l.length := by
  rw [merge_length, sortChecked_length]
  rfl

/-- The size after `insert_range(sorted_unique_t, rg)` is at most `N + M`
([flat.set.modifiers]); the operation itself is linear in `N + M`
(`insertRangeSorted_linear`). -/
theorem insertRangeSorted_size_le {Key : Type} (c : FlatKeys Key) (l : List Key) :
    (c.insertRangeSorted l).1.size ≤ c.size + l.length := by
  simp only [FlatKeys.insertRangeSorted, FlatKeys.size]
  have h4 := dedup_length_le (lt := c.comp) (merge c.comp c.keys l).1
  rw [merge_length] at h4
  exact h4

/-- `swap` exchanges the comparison objects and the underlying containers
([flat.set.modifiers]). -/
theorem swap_spec {Key : Type} (x y : FlatKeys Key) :
    (x.swap y).1.keys = y.keys ∧ (x.swap y).1.comp = y.comp ∧ (x.swap y).2.keys = x.keys ∧
      (x.swap y).2.comp = x.comp := by
  simp [FlatKeys.swap]

/-- `extract()` empties `*this` and returns the underlying container
([flat.set.modifiers]). -/
theorem extract_spec {Key : Type} (c : FlatKeys Key) :
    (c.extract).2.keys = [] ∧ (c.extract).1 = c.keys := ⟨rfl, rfl⟩

/-- `replace(cont &&)`: `c = std::move(cont)` ([flat.set.modifiers]). -/
theorem replace_spec {Key : Type} (c : FlatKeys Key) (cont : List Key) (hs : SortedLt c.comp cont) :
    ((c.replace cont hs).keys = cont ∧ (c.replace cont hs).comp = c.comp) ∧
      SetInvariant (c.replace cont hs) := ⟨⟨rfl, rfl⟩, hs⟩

/-- `insert(first, last)` for `flat_multiset` is the `flat_set` operation
without the final deduplication ([flat.multiset.modifiers]). -/
theorem insertRangeMulti_eq_insertRange {Key : Type} (c : FlatKeys Key) (l : List Key) :
    (c.insertRange l).1.keys = (dedup c.comp (c.insertRangeMulti l).1.keys).1 := by
  simp only [FlatKeys.insertRange, FlatKeys.insertRangeMulti]

/-- `insert(sorted_equivalent_t, first, last)` for `flat_multiset`: the new
elements are already sorted, so only the linear merge is performed
([flat.multiset.modifiers]). -/
theorem insertRangeSortedMulti_linear {Key : Type} :
    Linear (fun p : {p : FlatKeys Key × List Key // StrictWeakOrder p.1.comp ∧ SortedLe p.1.comp p.2} =>
        p.1.1.size + p.1.2.length)
      (fun p => (p.1.1.insertRangeMulti p.1.2).2) := by
  refine ⟨2, fun p => ?_⟩
  obtain ⟨pl, hprop⟩ := p
  obtain ⟨c, l⟩ := pl
  obtain ⟨S, hl⟩ := hprop
  have S' : StrictWeakOrder c.comp := S
  have hl' : SortedLe c.comp l := hl
  show (c.insertRangeMulti l).2 ≤ 2 * (c.size + l.length) + 2
  simp only [FlatKeys.insertRangeMulti, FlatKeys.size]
  have h1 := (sortChecked_cost_sorted S' hl').2
  have h2 := merge_cost (lt := c.comp) c.keys ((sortChecked c.comp l).1)
  rw [sortChecked_length] at h2
  omega

/-- The `flat_multiset` overloads share the specifications of `flat_set`
(`insert_return`, `insertTransparent_return`, `swap_spec`, `extract_spec`,
`replace_spec`) with `sorted_unique_t` replaced by `sorted_equivalent_t`;
the sorted-insert invariant is `insertRangeMulti_invariant`. -/
theorem insertRangeMulti_sorted_invariant {Key : Type} {c : FlatKeys Key}
    (S : StrictWeakOrder c.comp) (h : MultiSetInvariant c) {l : List Key} :
    MultiSetInvariant (c.insertRangeMulti l).1 := insertRangeMulti_invariant S h l

/-! ## Remaining constructor paragraph of `flat_multimap` -/

/-- The `flat_multimap(sorted_equivalent_t, ...)` constructor adopts the
containers without sorting: constant cost ([flat.multimap.cons]/3,/4). -/
theorem flatMultiMapCtorSorted_cost {Key T : Type} (comp : Key → Key → Bool) (keys : List Key)
    (values : List T) : (flatMultiMapCtorSorted comp keys values).2 = 1 := rfl

theorem flatMultiMapCtorSorted_invariant {Key T : Type} (comp : Key → Key → Bool)
    (keys : List Key) (values : List T) (h : SameSizes keys values)
    (hs : SortedLe (valueComp comp) (keys.zip values)) :
    FlatMultiMapInvariant Key T (flatMultiMapCtorSorted comp keys values).1 := by
  refine FlatMultiMapInvariant.mk (sameSizes_length h) ?_
  have hlen := sameSizes_length h
  show ∀ i j (hi : i < keys.length) (hj : j < keys.length), i < j →
    comp (keys[j]'hj) (keys[i]'hi) = false
  intro i j hi hj hij
  have h' := hs i j (by simp only [zip_length, ← hlen, Nat.min_self]; exact hi)
    (by simp only [zip_length, ← hlen, Nat.min_self]; exact hj) hij
  obtain ⟨_, he⟩ := zip_getElem keys values i hi (by rw [← hlen]; exact hi)
  obtain ⟨_, hej⟩ := zip_getElem keys values j hj (by rw [← hlen]; exact hj)
  rw [hej, he] at h'
  exact h'


end CppStd.Containers.Part09
