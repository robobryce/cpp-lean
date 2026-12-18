import CppStd.Containers.Part08.Basic
import CppStd.Containers.Part08.Guides
import CppStd.Containers.Part08.Heap

/-!
# [flat.map] Class template `flat_map`

An abstract state for `flat_map<Key, T, Compare, KeyContainer, MappedContainer>`
([flat.map.overview], [flat.map.defn]): the exposition-only `containers c`
with data members `keys` and `values`, and the comparison object `compare`,
supplied as `comp` to every operation below. Iterators are modelled as
offsets into the key container.
-/

namespace CppStd.Containers.Part08

open scoped List
open List (Perm)

/-- [flat.map.defn]: `struct containers { key_container_type keys;
mapped_container_type values; }`. -/
structure Containers (K V : Type) where
  /-- `c.keys`. -/
  keys : List K
  /-- `c.values`. -/
  values : List V
  deriving Repr, Inhabited

/-- The exposition-only `key-equiv(comp)` predicate: `!comp(x.first, y.first)
&& !comp(y.first, x.first)`. -/
def keyEquiv (comp : K → K → Bool) (x y : K) : Bool := !comp x y && !comp y x

/-- `flat_map<Key, T, Compare, KeyContainer, MappedContainer>` is its
`containers c` ([flat.map.defn]). -/
structure FlatMap (K V : Type) where
  /-- The exposition-only member `c`. -/
  c : Containers K V
  deriving Repr, Inhabited

namespace FlatMap

variable {K V : Type}

/-! ### Sortedness and the invariants ([flat.map.overview]/5) -/

/-- The keys are sorted and contain no duplicates (no two adjacent keys are
equivalent), which for a strict weak order is: every adjacent pair strictly
increases. -/
inductive StrictSorted (comp : K → K → Bool) : List K → Prop
  | nil : StrictSorted comp []
  | one (x : K) : StrictSorted comp [x]
  | cons (x : K) {y : K} {l : List K} : comp x y = true → StrictSorted comp (y :: l) →
      StrictSorted comp (x :: y :: l)

/-- The same property for a sequence of key/value pairs, comparing the keys. -/
inductive StrictSortedP (comp : K → K → Bool) : List (K × V) → Prop
  | nil : StrictSortedP comp []
  | one (p : K × V) : StrictSortedP comp [p]
  | cons (p : K × V) {q : K × V} {l : List (K × V)} : comp p.1 q.1 = true →
      StrictSortedP comp (q :: l) → StrictSortedP comp (p :: q :: l)

/-- Non-strict sortedness of pairs: adjacent keys never decrease
(`!compare(next, previous)`), the property produced by sorting with `value_comp()`. -/
inductive SortedNS (comp : K → K → Bool) : List (K × V) → Prop
  | nil : SortedNS comp []
  | one (p : K × V) : SortedNS comp [p]
  | cons (p : K × V) {q : K × V} {l : List (K × V)} : comp q.1 p.1 = false →
      SortedNS comp (q :: l) → SortedNS comp (p :: q :: l)

theorem StrictSorted.lt_all {comp : K → K → Bool} (H : StrictWeakOrder comp) :
    ∀ {l : List K}, StrictSorted comp l → ∀ {x : K} {l' : List K}, l = x :: l' →
      ∀ y ∈ l', comp x y = true := by
  intro l hs
  induction hs with
  | nil => intro x l' h; cases h
  | one z => intro x l' h; cases h; simp
  | @cons x y l hxy _ ih =>
    intro z l' h y hy
    injection h with h1 h2; subst h1
    rw [← h2] at hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxy
    · exact StrictWeakOrder.trans H x _ _ hxy (ih rfl _ hy')

theorem StrictSortedP.lt_all {comp : K → K → Bool} (H : StrictWeakOrder comp) :
    ∀ {l : List (K × V)}, StrictSortedP comp l → ∀ {p : K × V} {l' : List (K × V)},
      l = p :: l' → ∀ q ∈ l', comp p.1 q.1 = true := by
  intro l hs
  induction hs with
  | nil => intro p l' h; cases h
  | one z => intro p l' h; cases h; simp
  | @cons p q l hpq _ ih =>
    intro z l' h q hq
    injection h with h1 h2; subst h1
    rw [← h2] at hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hpq
    · exact StrictWeakOrder.trans H p.1 _ _ hpq (ih rfl _ hq')






theorem StrictSortedP_map {comp : K → K → Bool} {l : List (K × V)} (h : StrictSortedP comp l) :
    StrictSorted comp (l.map Prod.fst) := by
  induction h with
  | nil => exact StrictSorted.nil
  | one p => exact StrictSorted.one p.1
  | @cons p q l hpq _ ih =>
    show StrictSorted comp (p.1 :: (q :: l).map Prod.fst)
    exact StrictSorted.cons p.1 hpq ih
theorem SortedNS.ge_all {comp : K → K → Bool} (H : StrictWeakOrder comp) :
    ∀ {l : List (K × V)}, SortedNS comp l → ∀ {p : K × V} {l' : List (K × V)},
      l = p :: l' → ∀ q ∈ l', comp q.1 p.1 = false := by
  intro l hs
  induction hs with
  | nil => intro p l' h; cases h
  | one z => intro p l' h; cases h; simp
  | @cons p q l hpq _ ih =>
    intro z l' h q hq
    injection h with h1 h2; subst h1
    rw [← h2] at hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hpq
    · exact StrictWeakOrder.ge_trans H (ih rfl _ hq') hpq
/-- [flat.map.overview]/5: a `flat_map` maintains the invariants: it contains
the same number of keys and values, and the keys are sorted with respect to
the comparison object (and unique). The third invariant — the value at
offset `off` is associated with the key at offset `off` — is built into the
representation. -/
def Inv (comp : K → K → Bool) (m : FlatMap K V) : Prop :=
  m.c.keys.length = m.c.values.length ∧ StrictSorted comp m.c.keys

/-- The pairs of a map. -/
def toPairs (m : FlatMap K V) : List (K × V) := m.c.keys.zip m.c.values

/-- Build a map from pairs. -/
def ofPairs (l : List (K × V)) : FlatMap K V :=
  ⟨⟨l.map Prod.fst, l.map Prod.snd⟩⟩

/-- The pairs-level form of the invariants. -/
def InvP (comp : K → K → Bool) (m : FlatMap K V) : Prop :=
  m.c.keys.length = m.c.values.length ∧ StrictSortedP comp (toPairs m)

/-- The empty map satisfies the invariants. -/
theorem inv_default (comp : K → K → Bool) : Inv comp (default : FlatMap K V) :=
  ⟨rfl, StrictSorted.nil⟩

/-! ### Ordered insertion, lookup and bounds -/

/-- `ranges::upper_bound(c.keys, x, compare)`: the offset of the first key
`k` with `compare(x, k)`. -/
def upperBound (comp : K → K → Bool) (x : K) : List K → Nat
  | [] => 0
  | k :: l => if comp x k then 0 else upperBound comp x l + 1

/-- `lower_bound`: the offset of the first key `k` with `!compare(k, x)`. -/
def lowerBound (comp : K → K → Bool) (x : K) : List K → Nat
  | [] => 0
  | k :: l => if comp k x then lowerBound comp x l + 1 else 0

/-- The offset of the key equivalent to `x` in a key list, if any. -/
def findEquiv (comp : K → K → Bool) (x : K) : List K → Option Nat
  | [] => none
  | k :: l => if keyEquiv comp x k then some 0 else
      match findEquiv comp x l with
      | none => none
      | some i => some (i + 1)

theorem findEquiv_cons {comp : K → K → Bool} {x k : K} {l : List K}
    (h : keyEquiv comp x k = false) :
    findEquiv comp x (k :: l) = match findEquiv comp x l with
      | none => none
      | some i => some (i + 1) := by
  simp [findEquiv, h]

theorem findEquiv_lt_length {comp : K → K → Bool} {x : K} : ∀ (l : List K) (i : Nat),
    findEquiv comp x l = some i → i < l.length := by
  intro l
  induction l with
  | nil => intro i h; simp [findEquiv] at h
  | cons y l ih =>
    intro i h
    rw [findEquiv] at h
    split at h
    · simp at h; subst h; simp
    · match he : findEquiv comp x l with
      | none => rw [he] at h; simp at h
      | some j =>
        rw [he] at h; simp at h
        subst h
        have := ih j he; simp only [List.length_cons]; omega

/-- If no key is equivalent to `x`, `find(x)` is `none`. -/
theorem findEquiv_eq_none_iff {comp : K → K → Bool} {x : K} {l : List K} :
    findEquiv comp x l = none ↔ ∀ k ∈ l, keyEquiv comp x k = false := by
  induction l with
  | nil =>
    constructor
    · intro _ k hk; cases hk
    · intro _; rfl
  | cons y l ih =>
    constructor
    · intro h k hk
      cases hb : keyEquiv comp x y with
      | true =>
        have h0 : findEquiv comp x (y :: l) = some 0 := by rw [findEquiv, hb]; rfl
        rw [h0] at h; simp at h
      | false =>
        rw [findEquiv_cons hb] at h
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact hb
        · match he : findEquiv comp x l with
          | none => exact (ih.mp he) k hk'
          | some j => rw [he] at h; simp at h
    · intro h
      have hy : keyEquiv comp x y = false := h y (List.mem_cons_self ..)
      rw [findEquiv_cons hy, ih.mpr (fun k hk => h k (List.mem_cons_of_mem _ hk))]

/-- If `find(x)` is `some i`, the key at `i` is equivalent to `x`. -/
theorem findEquiv_some {comp : K → K → Bool} {x : K} : ∀ (l : List K) (i : Nat)
    (h : findEquiv comp x l = some i),
    keyEquiv comp x (List.get l ⟨i, findEquiv_lt_length l i h⟩) = true := by
  intro l
  induction l with
  | nil => intro i h; simp [findEquiv] at h
  | cons y l ih =>
    intro i h
    rw [findEquiv] at h
    split at h
    · simp at h; subst h; show keyEquiv comp x y = true; assumption
    · match he : findEquiv comp x l with
      | none => rw [he] at h; simp at h
      | some j =>
        rw [he] at h; simp at h
        subst h
        show keyEquiv comp x (List.get l ⟨j, findEquiv_lt_length l j he⟩) = true
        exact ih j he

/-- `find(x)`: the iterator (offset) of the key equivalent to `x`, if any. -/
def find (comp : K → K → Bool) (x : K) (m : FlatMap K V) : Option Nat :=
  findEquiv comp x m.c.keys

/-- `contains(x)`. -/
def contains (comp : K → K → Bool) (x : K) (m : FlatMap K V) : Bool :=
  (find comp x m).isSome

/-- `count(x)`: `0` or `1`, as the keys are unique. -/
def count (comp : K → K → Bool) (x : K) (m : FlatMap K V) : Nat :=
  if contains comp x m then 1 else 0

/-- `lookup(x)`: `find(x)->second` if `contains(x)`, otherwise `nullopt`. -/
def lookup (comp : K → K → Bool) (x : K) (m : FlatMap K V) : Option V :=
  (find comp x m).bind (fun i => m.c.values[i]?)

/-- `at(x)`: the mapped value for `x`; throws `out_of_range` if absent. -/
def atKey (comp : K → K → Bool) (x : K) (m : FlatMap K V) : Except Exception V :=
  match lookup comp x m with
  | some v => Except.ok v
  | none => Except.error Exception.outOfRange

/-- Insert `x` into a strictly sorted list after all keys equivalent to `x`.
`insertOrd_sorted` requires that no element is equivalent to `x`, as
established by `try_emplace` before inserting. -/
def insertOrd (comp : K → K → Bool) (x : K) : List K → List K
  | [] => [x]
  | y :: l => if comp x y then x :: y :: l else y :: insertOrd comp x l

/-- Insert `v` at offset `i` of a list (the position computed for the key). -/
def insertAt (i : Nat) (v : V) (l : List V) : List V := l.insertIdx i v

theorem insertOrd_length (comp : K → K → Bool) (x : K) (l : List K) :
    (insertOrd comp x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [insertOrd]; split <;> simp [ih]

theorem insertOrd_perm (comp : K → K → Bool) (x : K) (l : List K) :
    insertOrd comp x l ~ x :: l := by
  induction l with
  | nil => exact Perm.refl _
  | cons y l ih =>
    rw [insertOrd]
    split
    · exact Perm.refl _
    · exact ((List.perm_cons y).mpr ih).trans (List.Perm.swap x y l)

/-- The inserted key is found at offset `upper_bound`. -/
theorem getElem?_insertOrd (comp : K → K → Bool) (x : K) (l : List K) :
    (insertOrd comp x l)[upperBound comp x l]? = some x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [insertOrd, upperBound]
    split
    · rfl
    · rw [List.getElem?_cons_succ, ih]

/-- `upper_bound` is at most the length. -/
theorem upperBound_le (comp : K → K → Bool) (x : K) (l : List K) :
    upperBound comp x l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y l ih => simp only [upperBound]; split <;> simp [ih] <;> omega

/-- All keys before `upper_bound` are not less than `x`. -/
theorem upperBound_before (comp : K → K → Bool) (x : K) (l : List K) :
    ∀ (j : Nat) (hj : j < upperBound comp x l),
      comp x (List.get l ⟨j, Nat.lt_of_lt_of_le hj (upperBound_le comp x l)⟩) = false := by
  induction l with
  | nil => intro j hj; simp only [upperBound] at hj; omega
  | cons y l ih =>
    intro j hj
    simp only [upperBound] at hj
    split at hj
    · omega
    · rename_i hnot
      match j with
      | 0 =>
        show comp x y = false
        cases hb : comp x y with
        | true => rw [hb] at hnot; simp at hnot
        | false => rfl
      | j + 1 =>
        have := ih j (by omega)
        simpa using this

/-- The key at `upper_bound`, if any, is greater than `x`. -/
theorem upperBound_at (comp : K → K → Bool) (x : K) (l : List K)
    (h : upperBound comp x l < l.length) :
    ∃ k, l[upperBound comp x l]? = some k ∧ comp x k = true := by
  induction l with
  | nil => simp only [upperBound, List.length_nil] at h; omega
  | cons y l ih =>
    simp only [upperBound] at h ⊢
    cases hb : comp x y with
    | true => rw [hb] at h; simp only [↓reduceIte] at h ⊢; exact ⟨y, rfl, hb⟩
    | false =>
      rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [List.length_cons] at h
      obtain ⟨k, hk, hck⟩ := ih (by omega)
      exact ⟨k, by rw [List.getElem?_cons_succ]; exact hk, hck⟩

theorem findEquiv_lt {comp : K → K → Bool} {x : K} {m : FlatMap K V} {i : Nat}
    (hlen : m.c.keys.length = m.c.values.length) (h : find comp x m = some i) :
    i < m.c.values.length := by
  rw [← hlen]; exact findEquiv_lt_length m.c.keys i h

/-! ### Members ([flat.map.defn]) -/

/-- `constexpr flat_map() : flat_map(key_compare())`. -/
def default : FlatMap K V := ⟨⟨[], []⟩⟩

/-- `empty()`: `c.keys.empty()`. -/
def empty (m : FlatMap K V) : Bool := m.c.keys.isEmpty
/-- `size()`: `c.keys.size()` ([flat.map.capacity]). -/
def size (m : FlatMap K V) : Nat := m.c.keys.length
/-- `max_size()`: `min(c.keys.max_size(), c.values.max_size())`. -/
def maxSize (keyMax mappedMax : Nat) : Nat := min keyMax mappedMax

/-- `begin()` / `end()`: offsets into the key container. -/
def begin (_m : FlatMap K V) : Nat := 0
def endPos (m : FlatMap K V) : Nat := m.size

/-- `key_comp()`. -/
def keyComp (comp : K → K → Bool) : K → K → Bool := comp
/-- `value_comp()`: compares the keys of the elements. -/
def valueComp (comp : K → K → Bool) (x y : K × V) : Bool := comp x.1 y.1

/-- `keys()`, `values()`. -/
def keys (m : FlatMap K V) : List K := m.c.keys
def values (m : FlatMap K V) : List V := m.c.values

/-- `emplace(args...)`: initializes `t = pair(k, v)`; if the map already
contains an element whose key is equivalent to `k`, `*this` is unchanged;
otherwise inserts at `upper_bound`. The `bool` is `true` iff insertion took
place and the iterator points to the element with key equivalent to `k`. -/
def emplace (comp : K → K → Bool) (k : K) (v : V) (m : FlatMap K V) : FlatMap K V × Nat × Bool :=
  match find comp k m with
  | some i => (m, i, false)
  | none =>
    let i := upperBound comp k m.c.keys
    (⟨⟨insertOrd comp k m.c.keys, insertAt i v m.c.values⟩⟩, i, true)

/-- `insert(const value_type&)` / `insert(value_type&&)`: `emplace(x)`. -/
def insert (comp : K → K → Bool) (x : K × V) (m : FlatMap K V) : FlatMap K V × Nat × Bool :=
  emplace comp x.1 x.2 m

/-- `try_emplace(k, args...)`: the same insertion as `emplace(k, v)`. -/
def tryEmplace (comp : K → K → Bool) (k : K) (v : V) (m : FlatMap K V) : FlatMap K V × Nat × Bool :=
  emplace comp k v m

/-- `emplace_hint(position, args...)`: the hint is only a hint — the insertion is
the same as `emplace`. -/
def emplaceHint (comp : K → K → Bool) (_hint : Nat) (k : K) (v : V) (m : FlatMap K V) :
    FlatMap K V × Nat × Bool := emplace comp k v m

/-- `insert_or_assign(k, obj)`: assigns `obj` to `e.second` if `k` is present,
otherwise `try_emplace(k, obj)`. -/
def insertOrAssign (comp : K → K → Bool) (k : K) (v : V) (m : FlatMap K V) : FlatMap K V × Nat × Bool :=
  match find comp k m with
  | some i => (⟨⟨m.c.keys, m.c.values.set i v⟩⟩, i, false)
  | none => emplace comp k v m

/-- `operator[](x)`: `try_emplace(x).first->second`. -/
def opIndex (comp : K → K → Bool) (v : V) (k : K) (m : FlatMap K V) : V :=
  let r := tryEmplace comp k v m
  r.1.c.values[r.2.1]? |>.getD v

/-- [flat.map.access]/1–3: after `m[x]`, the value at the iterator returned by
`try_emplace` is `m[x]`. -/
theorem opIndex_spec (comp : K → K → Bool) (v : V) (k : K) (m : FlatMap K V)
    (hlen : m.c.keys.length = m.c.values.length) :
    (tryEmplace comp k v m).1.c.values[(tryEmplace comp k v m).2.1]? = some (opIndex comp v k m) := by
  simp only [opIndex, tryEmplace, emplace]
  cases h : find comp k m with
  | none =>
    have hu : upperBound comp k m.c.keys ≤ m.c.keys.length := upperBound_le comp k _
    have hle : upperBound comp k m.c.keys ≤ m.c.values.length := by omega
    rw [insertAt, List.getElem?_insertIdx]
    simp only [Nat.lt_irrefl, hle, ↓reduceIte, Option.getD_some]
  | some i =>
    have hi : i < m.c.values.length := findEquiv_lt hlen h
    rw [List.getElem?_eq_some_iff.2 ⟨hi, rfl⟩]
    rfl

theorem mem_insertOrd {comp : K → K → Bool} {x y : K} {l : List K}
    (h : y ∈ insertOrd comp x l) : y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertOrd] at h; exact Or.inl h
  | cons z l' ih =>
    simp only [insertOrd] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih h' with rfl | h''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h'')
theorem insertOrd_sorted (H : StrictWeakOrder comp) : ∀ {l : List K}, StrictSorted comp l →
    ∀ (x : K), (∀ k ∈ l, keyEquiv comp x k = false) →
    StrictSorted comp (insertOrd comp x l) := by
  intro l hs
  induction hs with
  | nil => intro x _; exact StrictSorted.one x
  | one y =>
    intro x hne
    simp only [insertOrd]
    split
    · rename_i hxy; exact StrictSorted.cons x hxy (StrictSorted.one y)
    · rename_i hxy
      have he := hne y (List.mem_cons_self ..)
      simp [keyEquiv, hxy] at he
      exact StrictSorted.cons y he (StrictSorted.one x)
  | @cons y z l hxy hs' ih =>
    intro x hne
    have hgt (z : K) (hxz : comp x z = false) (he : keyEquiv comp x z = false) : comp z x = true := by
      simp [keyEquiv, hxz] at he; exact he
    have hne' : ∀ k ∈ z :: l, keyEquiv comp x k = false :=
      fun k hk => hne k (List.mem_cons_of_mem _ hk)
    rw [insertOrd]
    split
    · rename_i hxy'; exact StrictSorted.cons x hxy' (StrictSorted.cons y hxy hs')
    · obtain ⟨hd, tl, hdl⟩ := List.exists_cons_of_length_pos
        (l := insertOrd comp x (z :: l)) (by rw [insertOrd_length]; omega)
      have hmem : hd ∈ insertOrd comp x (z :: l) := by
        rw [hdl]; exact List.mem_cons_self ..
      rw [hdl]
      refine StrictSorted.cons y ?_ ?_
      · rcases mem_insertOrd hmem with rfl | hmem'
        · rename_i hnot
          have hxy' : comp hd y = false := by
            cases hb : comp hd y with
            | true => rw [hb] at hnot; simp at hnot
            | false => rfl
          exact hgt y hxy' (hne y (List.mem_cons_self ..))
        · rcases List.mem_cons.mp hmem' with rfl | hmem''
          · exact hxy
          · exact StrictSorted.lt_all H (StrictSorted.cons y hxy hs') rfl hd
              (List.mem_cons_of_mem _ hmem'')
      · have h2 : StrictSorted comp (hd :: tl) := by rw [← hdl]; exact ih x hne'
        exact h2
/-- Insert `p` into a non-strictly sorted list after all equivalent keys (as `insert` does for a sorted sequence). -/
def insertPair (comp : K → K → Bool) (p : K × V) : List (K × V) → List (K × V)
  | [] => [p]
  | q :: l => if comp q.1 p.1 then q :: insertPair comp p l else p :: q :: l

theorem mem_insertPair {comp : K → K → Bool} {p q : K × V} {l : List (K × V)}
    (h : q ∈ insertPair comp p l) : q = p ∨ q ∈ l := by
  induction l with
  | nil => simp [insertPair] at h; exact Or.inl h
  | cons r l' ih =>
    rw [insertPair] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih h' with rfl | h''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h'')
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'
theorem insertPair_length (comp : K → K → Bool) (p : K × V) (l : List (K × V)) :
    (insertPair comp p l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [insertPair]; split <;> simp [ih]
theorem insertPair_sorted (H : StrictWeakOrder comp) (p : K × V) :
    ∀ {l : List (K × V)}, SortedNS comp l → SortedNS comp (insertPair comp p l) := by
  intro l hs
  induction hs with
  | nil => exact SortedNS.one p
  | one q =>
    simp only [insertPair]
    split
    · rename_i h; exact SortedNS.cons q (StrictWeakOrder.asymm H h) (SortedNS.one p)
    · rename_i h; simp only [Bool.not_eq_true] at h
      exact SortedNS.cons p h (SortedNS.one q)
  | @cons r q l hrq hs' ih =>
    cases hb : comp r.1 p.1 with
    | true =>
      rw [insertPair, hb]; simp only [↓reduceIte]
      obtain ⟨hd, tl, hdl⟩ := List.exists_cons_of_length_pos
        (l := insertPair comp p (q :: l)) (by rw [insertPair_length]; omega)
      have hmem : hd ∈ insertPair comp p (q :: l) := by
        rw [hdl]; exact List.mem_cons_self ..
      rw [hdl]
      refine SortedNS.cons r ?_ ?_
      · rcases mem_insertPair hmem with rfl | hmem'
        · exact StrictWeakOrder.asymm H hb
        · exact SortedNS.ge_all H (SortedNS.cons r hrq hs') rfl hd hmem'
      · have h2 : SortedNS comp (hd :: tl) := by rw [← hdl]; exact ih
        exact h2
    | false =>
      rw [insertPair, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact SortedNS.cons p hb (SortedNS.cons r hrq hs')
/-- Insertion sort with respect to `value_comp()`. -/
def insertSort (comp : K → K → Bool) (l : List (K × V)) : List (K × V) :=
  l.foldr (insertPair comp) []
theorem insertSort_sorted (H : StrictWeakOrder comp) (l : List (K × V)) :
    SortedNS comp (insertSort comp l) := by
  induction l with
  | nil => exact SortedNS.nil
  | cons p l ih => simp only [insertSort, List.foldr_cons]; exact insertPair_sorted H p ih
/-- Erase the duplicates of a non-strictly sorted sequence as if by `ranges::unique(zv, key-equiv(compare))`. -/
def uniqueAdj (comp : K → K → Bool) : List (K × V) → List (K × V)
  | [] => []
  | [p] => [p]
  | p :: q :: l => if comp p.1 q.1 then p :: uniqueAdj comp (q :: l) else uniqueAdj comp (p :: l)
theorem uniqueAdj_head : ∀ (l : List (K × V)) (p : K × V),
    uniqueAdj comp (p :: l) = [] ∨ ∃ l', uniqueAdj comp (p :: l) = p :: l' := by
  intro l
  induction l with
  | nil => intro p; simp only [uniqueAdj]; exact Or.inr ⟨[], rfl⟩
  | cons q l' ih =>
    intro p
    simp only [uniqueAdj]
    split
    · exact Or.inr ⟨_, rfl⟩
    · exact ih p
theorem uniqueAdj_sorted (H : StrictWeakOrder comp) : ∀ (l : List (K × V)) (p : K × V),
    SortedNS comp (p :: l) → StrictSortedP comp (uniqueAdj comp (p :: l)) := by
  intro l
  induction l with
  | nil => intro p _; simp only [uniqueAdj]; exact StrictSortedP.one p
  | cons q l' ih =>
    intro p hs
    cases hs with
    | cons _ hpq hsq =>
      simp only [uniqueAdj]
      split
      · rename_i hpq'
        have hu := ih q hsq
        rcases uniqueAdj_head l' q with h | ⟨l'', h⟩
        · rw [h]; exact StrictSortedP.one p
        · rw [h]; rw [h] at hu; exact StrictSortedP.cons p hpq' hu
      · rename_i hnot
        have hpq' : comp p.1 q.1 = false := by
          cases h : comp p.1 q.1 with
          | true => rw [h] at hnot; simp at hnot
          | false => rfl
        have hsl' : SortedNS comp (p :: l') :=
          match l', hsq with
          | [], _ => SortedNS.one p
          | z :: l'', SortedNS.cons _ hzq hsz =>
            SortedNS.cons p (StrictWeakOrder.ge_trans H hzq hpq) hsz
        exact ih p hsl'

/-- Sort with respect to `value_comp()` then erase duplicates. -/
def sortUnique (comp : K → K → Bool) (l : List (K × V)) : List (K × V) :=
  uniqueAdj comp (insertSort comp l)
theorem sortUnique_sorted (H : StrictWeakOrder comp) (l : List (K × V)) :
    StrictSortedP comp (sortUnique comp l) := by
  unfold sortUnique
  have h := insertSort_sorted H l
  match hs : insertSort comp l with
  | [] => show StrictSortedP comp (uniqueAdj comp []); simp only [uniqueAdj]; exact StrictSortedP.nil
  | p :: l' => rw [hs] at h; exact uniqueAdj_sorted H l' p h
theorem toPairs_ofPairs (l : List (K × V)) : toPairs (ofPairs l) = l := by
  simp only [toPairs, ofPairs, List.zip_map]
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (Prod.map Prod.fst Prod.snd (a, a) :: List.map (Prod.map Prod.fst Prod.snd) (l.zip l)) = a :: l
    rw [ih]; rfl

theorem size_ofPairs (l : List (K × V)) : size (ofPairs l) = l.length := by
  simp [size, ofPairs]

theorem inv_ofPairs {comp : K → K → Bool} {l : List (K × V)} (h : StrictSortedP comp l) :
    Inv comp (ofPairs l) := ⟨by simp [ofPairs], StrictSortedP_map h⟩

theorem insertPair_perm (comp : K → K → Bool) (p : K × V) (l : List (K × V)) :
    insertPair comp p l ~ p :: l := by
  induction l with
  | nil => exact Perm.refl _
  | cons q l ih =>
    rw [insertPair]
    split
    · exact ((List.perm_cons q).mpr ih).trans (List.Perm.swap p q l)
    · exact Perm.refl _

/-- Sorting only rearranges the elements. -/
theorem insertSort_perm (comp : K → K → Bool) (l : List (K × V)) : insertSort comp l ~ l := by
  induction l with
  | nil => exact Perm.refl _
  | cons p l ih =>
    simp only [insertSort, List.foldr_cons]
    exact (insertPair_perm comp p _).trans ((List.perm_cons p).mpr ih)
/-- Sorting then erasing duplicates preserves the number of keys and values. -/
theorem inv_sortUnique (H : StrictWeakOrder comp) (l : List (K × V)) : Inv comp (ofPairs (sortUnique comp l)) :=
  inv_ofPairs (sortUnique_sorted H l)

/-! ### Constructors ([flat.map.cons]) -/
/-- [flat.map.cons]/1 `flat_map(key_cont, mapped_cont, comp)`: initializes
`c`, sorts with respect to `value_comp()` and erases duplicates. -/
def mkSorted (comp : K → K → Bool) (keyCont : List K) (mappedCont : List V) : FlatMap K V :=
  ofPairs (sortUnique comp (keyCont.zip mappedCont))

/-- [flat.map.cons]/2 `flat_map(sorted_unique_t, key_cont, mapped_cont, comp)`:
initializes `c` directly. -/
def mkSortedUnique (keyCont : List K) (mappedCont : List V) : FlatMap K V :=
  ⟨⟨keyCont, mappedCont⟩⟩

/-- `flat_map(first, last, comp)`: `insert(first, last)`. -/
def mkIter (comp : K → K → Bool) (items : List (K × V)) : FlatMap K V :=
  mkSorted comp (items.map Prod.fst) (items.map Prod.snd)

/-- `flat_map(sorted_unique_t, first, last, comp)`: `insert(sorted_unique, first, last)`. -/
def mkIterSortedUnique (items : List (K × V)) : FlatMap K V := ofPairs items

/-- `flat_map(from_range_t, rg, comp)`: `insert_range(rg)`. -/
def mkRange (comp : K → K → Bool) (items : List (K × V)) : FlatMap K V := mkIter comp items

/-- `flat_map(initializer_list, comp)` and `(sorted_unique_t, il, comp)`. -/
def mkInitList (comp : K → K → Bool) (items : List (K × V)) : FlatMap K V := mkIter comp items
def mkInitListSortedUnique (items : List (K × V)) : FlatMap K V := ofPairs items

/-- Every constructor produces a map satisfying the invariants. -/
theorem mkSortedUnique_inv (comp : K → K → Bool) (hk : StrictSorted comp keyCont)
    (hl : keyCont.length = mappedCont.length) : Inv comp (mkSortedUnique keyCont mappedCont) :=
  ⟨hl, hk⟩

theorem mkIterSortedUnique_inv (comp : K → K → Bool) {items : List (K × V)}
    (h : StrictSorted comp (items.map Prod.fst)) : Inv comp (mkIterSortedUnique items) :=
  ⟨by simp [mkIterSortedUnique, ofPairs, List.length_map], h⟩

/-! ### Constructors with allocators ([flat.map.cons.alloc]) -/

/-- The allocator-aware constructors of [flat.map.cons.alloc]. -/
inductive AllocCtor where
  /-- `flat_map(const Alloc& a)`. -/
  | alloc
  /-- `flat_map(const key_compare&, const Alloc&)`. -/
  | compareAlloc
  /-- `flat_map(const key_container_type&, const mapped_container_type&, const Alloc&)`. -/
  | contAlloc
  /-- `flat_map(const key_container_type&, const mapped_container_type&, const key_compare&, const Alloc&)`. -/
  | contCompareAlloc
  /-- `flat_map(sorted_unique_t, key_cont, mapped_cont, const Alloc&)`. -/
  | sortedContAlloc
  /-- `flat_map(sorted_unique_t, key_cont, mapped_cont, const key_compare&, const Alloc&)`. -/
  | sortedContCompareAlloc
  /-- `flat_map(const flat_map&, const Alloc&)`. -/
  | copyAlloc
  /-- `flat_map(flat_map&&, const Alloc&)`. -/
  | moveAlloc
  /-- `flat_map(first, last, const Alloc&)`. -/
  | iterAlloc
  /-- `flat_map(first, last, const key_compare&, const Alloc&)`. -/
  | iterCompareAlloc
  /-- `flat_map(sorted_unique_t, first, last, const Alloc&)`. -/
  | sortedIterAlloc
  /-- `flat_map(sorted_unique_t, first, last, const key_compare&, const Alloc&)`. -/
  | sortedIterCompareAlloc
  /-- `flat_map(from_range_t, rg, const Alloc&)`. -/
  | rangeAlloc
  /-- `flat_map(from_range_t, rg, const key_compare&, const Alloc&)`. -/
  | rangeCompareAlloc
  /-- `flat_map(initializer_list, const Alloc&)`. -/
  | initListAlloc
  /-- `flat_map(initializer_list, const key_compare&, const Alloc&)`. -/
  | initListCompareAlloc
  /-- `flat_map(sorted_unique_t, initializer_list, const Alloc&)`. -/
  | sortedInitListAlloc
  /-- `flat_map(sorted_unique_t, initializer_list, const key_compare&, const Alloc&)`. -/
  | sortedInitListCompareAlloc
  deriving Repr, DecidableEq, Inhabited

/-- Arguments of an allocator-aware constructor. -/
structure AllocArgs (A K V : Type) where
  /-- The allocator `a`. -/
  a : A
  /-- A comparison argument, if the constructor takes one. -/
  comp : Option (K → K → Bool)
  /-- Container arguments, if the constructor takes them. -/
  conts : Option (List K × List V)
  /-- A range argument, if the constructor takes one. -/
  items : Option (List (K × V))
  /-- A map argument, for the copy/move constructors. -/
  self : Option (FlatMap K V)
  deriving Inhabited

/-- [flat.map.cons.alloc]/1: the constructors shall not participate in overload
resolution unless `uses_allocator_v<key_container_type, Alloc>` and
`uses_allocator_v<mapped_container_type, Alloc>` are both `true`. The effects
are those of the corresponding non-allocator constructors, with `c.keys` and
`c.values` constructed with uses-allocator construction. -/
def allocCtor (keyUses mappedUses : Bool) (less : K → K → Bool) (k : AllocCtor) (args : AllocArgs A K V) :
    Option (FlatMap K V) :=
  if keyUses && mappedUses then
    match k, args.comp, args.conts, args.items, args.self with
      | .alloc, _, _, _, _ => some default
      | .compareAlloc, _, _, _, _ => some default
      | .contAlloc, some comp, some (ks, vs), _, _ => some (mkSorted comp ks vs)
      | .contCompareAlloc, some comp, some (ks, vs), _, _ => some (mkSorted comp ks vs)
      | .sortedContAlloc, _, some (ks, vs), _, _ => some (mkSortedUnique ks vs)
      | .sortedContCompareAlloc, _, some (ks, vs), _, _ => some (mkSortedUnique ks vs)
      | .copyAlloc, _, _, _, some m => some m
      | .moveAlloc, _, _, _, some m => some m
      | .iterAlloc, _, _, some items, _ => some (mkIter less items)
      | .iterCompareAlloc, some comp, _, some items, _ => some (mkIter comp items)
      | .sortedIterAlloc, _, _, some items, _ => some (mkIterSortedUnique items)
      | .sortedIterCompareAlloc, _, _, some items, _ => some (mkIterSortedUnique items)
      | .rangeAlloc, _, _, some items, _ => some (mkRange less items)
      | .rangeCompareAlloc, some comp, _, some items, _ => some (mkRange comp items)
      | .initListAlloc, _, _, some items, _ => some (mkInitList less items)
      | .initListCompareAlloc, some comp, _, some items, _ => some (mkInitList comp items)
      | .sortedInitListAlloc, _, _, some items, _ => some (mkInitListSortedUnique items)
      | .sortedInitListCompareAlloc, _, _, some items, _ => some (mkInitListSortedUnique items)
      | _, _, _, _, _ => none
  else none

/-- If either container does not use an allocator, no allocator constructor
is selected. -/
theorem allocCtor_none (h : (keyUses && mappedUses) = false) (k : AllocCtor) (args : AllocArgs A K V) :
    allocCtor keyUses mappedUses less k args = none := by
  simp only [allocCtor]
  rw [h]
  rfl

/-- Otherwise `flat_map(key_cont, mapped_cont, comp, a)` has the effect of
`flat_map(key_cont, mapped_cont, comp)`. -/
theorem allocCtor_contCompareAlloc {keyUses mappedUses : Bool}
    (h : (keyUses && mappedUses) = true) (a : A) (comp : K → K → Bool) (ks : List K) (vs : List V) :
    allocCtor keyUses mappedUses less .contCompareAlloc ⟨a, some comp, some (ks, vs), none, none⟩ =
      some (mkSorted comp ks vs) := by
  simp only [allocCtor]
  rw [h]
  rfl

/-! ### Capacity and element access ([flat.map.capacity], [flat.map.access]) -/

theorem size_default : (default : FlatMap K V).size = 0 := rfl

theorem isEmpty_iff_length (l : List K) : l.isEmpty = decide (l.length = 0) := by
  cases l with
  | nil => rfl
  | cons a l => rfl

theorem empty_iff_size (m : FlatMap K V) : m.empty = decide (m.c.keys.length = 0) :=
  isEmpty_iff_length m.c.keys

/-- [flat.map.access]/3–6 `at(x)`: the mapped value for `x` when `x` is present. -/
theorem at_eq_of_mem {comp : K → K → Bool} {m : FlatMap K V} {x : K} {i : Nat}
    (hlen : m.c.keys.length = m.c.values.length) (h : find comp x m = some i) :
    atKey comp x m = Except.ok (m.c.values.get ⟨i, findEquiv_lt hlen h⟩) := by
  have h' : findEquiv comp x m.c.keys = some i := h
  simp only [atKey, lookup, find, h', Option.bind_some]
  rw [List.getElem?_eq_some_iff.2 ⟨findEquiv_lt hlen h, rfl⟩]
  rfl

/-- [flat.map.access]/3–6 `at(x)` throws `out_of_range` if `x` is not present. -/
theorem at_throw_of_not_mem {comp : K → K → Bool} {m : FlatMap K V} (h : contains comp x m = false) :
    atKey comp x m = Except.error Exception.outOfRange := by
  have hf : findEquiv comp x m.c.keys = none := by
    simp only [contains, find] at h
    simp at h
    exact h
  simp only [atKey, lookup, find, hf]
  rfl

theorem lookup_eq_none_iff {comp : K → K → Bool} {m : FlatMap K V}
    (hlen : m.c.keys.length = m.c.values.length) :
    lookup comp x m = none ↔ contains comp x m = false := by
  simp only [lookup, contains, find]
  cases hf : findEquiv comp x m.c.keys with
  | none => simp
  | some i =>
    have hi : i < m.c.values.length := by
      have := findEquiv_lt_length m.c.keys i hf
      omega
    simp only [Option.bind_some]
    rw [List.getElem?_eq_some_iff.2 ⟨hi, rfl⟩]
    simp

/-- `count(x)` is `1` iff `contains(x)`. -/
theorem count_eq {comp : K → K → Bool} {m : FlatMap K V} :
    count comp x m = if contains comp x m then 1 else 0 := rfl

/-! ### Modifiers ([flat.map.modifiers]) -/

/-- `emplace`: the `bool` is `true` iff insertion took place. -/
theorem emplace_inserted_iff {comp : K → K → Bool} {m : FlatMap K V} {k : K} {v : V} :
    (emplace comp k v m).2.2 = true ↔ contains comp k m = false := by
  simp only [emplace, contains, find]
  cases hf : findEquiv comp k m.c.keys with
  | none => simp
  | some i => simp

theorem emplace_size {comp : K → K → Bool} {m : FlatMap K V} {k : K} {v : V}
    (h : contains comp k m = false) : (emplace comp k v m).1.size = m.size + 1 := by
  have hf : findEquiv comp k m.c.keys = none := by
    simp only [contains, find] at h
    simp at h
    exact h
  simp only [emplace, find, hf, size, insertOrd_length]

theorem emplace_size_present {comp : K → K → Bool} {m : FlatMap K V} {k : K} {v : V}
    (h : (find comp k m).isSome = true) : (emplace comp k v m).1 = m := by
  cases hf : findEquiv comp k m.c.keys with
  | none => simp only [find] at h; rw [hf] at h; simp at h
  | some i => simp only [emplace, find, hf]

/-- `insert_or_assign` assigns to an existing element and reports `false`. -/
theorem insertOrAssign_present {comp : K → K → Bool} {m : FlatMap K V} {k : K} {v : V}
    {i : Nat} (h : find comp k m = some i) :
    insertOrAssign comp k v m = (⟨⟨m.c.keys, m.c.values.set i v⟩⟩, i, false) := by
  simp [insertOrAssign, h]

theorem insertOrAssign_absent {comp : K → K → Bool} {m : FlatMap K V} {k : K} {v : V}
    (h : contains comp k m = false) : insertOrAssign comp k v m = emplace comp k v m := by
  have hf : findEquiv comp k m.c.keys = none := by
    simp only [contains, find] at h
    simp at h
    exact h
  simp only [insertOrAssign, find, hf]

/-- `insert(first, last)` / `insert_range(rg)`: appends, sorts and erases duplicates. -/
def insertRange (comp : K → K → Bool) (m : FlatMap K V) (rg : List (K × V)) : FlatMap K V :=
  ofPairs (sortUnique comp (toPairs m ++ rg))

/-- `insert(sorted_unique_t, first, last)` / `insert_range(sorted_unique_t, rg)`: equivalent
to `insert(first, last)` / `insert_range(rg)`. -/
def insertRangeSortedUnique (comp : K → K → Bool) (m : FlatMap K V) (rg : List (K × V)) :
    FlatMap K V := insertRange comp m rg

/-- `erase(const key_type& x)`: erases the element with key equivalent to `x`, if
any; returns the number of elements erased. -/
def erase (comp : K → K → Bool) (x : K) (m : FlatMap K V) : FlatMap K V × Nat :=
  match find comp x m with
  | some i =>
    (⟨⟨m.c.keys.eraseIdx i, m.c.values.eraseIdx i⟩⟩, 1)
  | none => (m, 0)

/-- `erase(position)`: erases the element at the given offset. -/
def eraseAt (i : Nat) (m : FlatMap K V) : FlatMap K V × Nat :=
  if i < m.size then (⟨⟨m.c.keys.eraseIdx i, m.c.values.eraseIdx i⟩⟩, 1) else (m, 0)

/-- `erase(first, last)`: erases the elements in the offset range. -/
def eraseRange (i j : Nat) (m : FlatMap K V) : FlatMap K V × Nat :=
  let n := min j m.size - min i m.size
  (⟨⟨(m.c.keys.take (min i m.size)) ++ m.c.keys.drop (min j m.size),
    (m.c.values.take (min i m.size)) ++ m.c.values.drop (min j m.size)⟩⟩, n)

/-- `clear()`: erases all elements. -/
def clear (_m : FlatMap K V) : FlatMap K V := default

/-- `swap(y)`: exchanges `compare`, `c.keys` and `c.values`; returns the states of
`*this` and `y` after the call. -/
def swap (m y : FlatMap K V) : FlatMap K V × FlatMap K V := (y, m)

/-- The `noexcept` specification of `swap` and of the free `swap`. -/
def swapNoexcept (nothrowKeys nothrowValues nothrowCompare : Bool) : Bool :=
  nothrowKeys && nothrowValues && nothrowCompare

/-- `swap(x, y)`: `x.swap(y)`. -/
def swapFree (m y : FlatMap K V) : FlatMap K V × FlatMap K V := swap m y

/-- `extract() &&`: returns `std::move(c)` and leaves `*this` empty. -/
def extract (m : FlatMap K V) : Containers K V × FlatMap K V := (m.c, default)

/-- `replace(key_cont, mapped_cont)`: `c.keys = std::move(key_cont)`,
`c.values = std::move(mapped_cont)`. -/
def replace (keyCont : List K) (mappedCont : List V) (_m : FlatMap K V) : FlatMap K V :=
  ⟨⟨keyCont, mappedCont⟩⟩

/-- [flat.map.modifiers] `replace` Expects: equal sizes, sorted and unique keys;
Ensures: the invariants hold afterwards. -/
theorem replace_inv (comp : K → K → Bool) (hl : keyCont.length = mappedCont.length)
    (hs : StrictSorted comp keyCont) (m : FlatMap K V) :
    Inv comp (replace keyCont mappedCont m) := ⟨hl, hs⟩

theorem mem_eraseIdx {b : K} : ∀ {l : List K} (i : Nat), b ∈ l.eraseIdx i → b ∈ l := by
  intro l
  induction l with
  | nil => intro i h; cases i <;> simp at h
  | cons y l' ih =>
    intro i h
    cases i with
    | zero => simp only [List.eraseIdx_cons_zero] at h; exact List.mem_cons_of_mem _ h
    | succ i' =>
      simp only [List.eraseIdx_cons_succ] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih i' h')
theorem eraseIdx_sorted (H : StrictWeakOrder comp) : ∀ (l : List K) (i : Nat), StrictSorted comp l →
    StrictSorted comp (l.eraseIdx i) := by
  intro l
  induction l with
  | nil => intro i _; cases i <;> exact StrictSorted.nil
  | cons y l' ih =>
    intro i hs
    cases i with
    | zero =>
      match hs with
      | StrictSorted.one _ => exact StrictSorted.nil
      | @StrictSorted.cons _ _ _ z l hxy h => exact h
    | succ i' =>
      simp only [List.eraseIdx_cons_succ]
      match hs with
      | StrictSorted.one _ =>
        show StrictSorted comp (y :: [].eraseIdx i')
        rw [List.eraseIdx_nil]
        exact StrictSorted.one y
      | @StrictSorted.cons _ _ _ z l hxy hs'' =>
        match hl : (z :: l).eraseIdx i' with
        | [] => exact StrictSorted.one y
        | hd :: tl =>
          have hmem : hd ∈ (z :: l).eraseIdx i' := by rw [hl]; exact List.mem_cons_self ..
          refine StrictSorted.cons y ?_ ?_
          · have hz : hd ∈ z :: l := mem_eraseIdx i' hmem
            match List.mem_cons.mp hz with
            | Or.inl h => rw [h]; exact hxy
            | Or.inr hmem' =>
              exact StrictSorted.lt_all H (StrictSorted.cons y hxy hs'') rfl hd (List.mem_cons_of_mem _ hmem')
          · have h2 : StrictSorted comp (hd :: tl) := by rw [← hl]; exact ih i' hs''
            exact h2

/-- `erase(x)` leaves a map satisfying the invariants. -/
theorem erase_inv {comp : K → K → Bool} (H : StrictWeakOrder comp) {m : FlatMap K V}
    (h : Inv comp m) (x : K) : Inv comp (erase comp x m).1 := by
  cases hf : findEquiv comp x m.c.keys with
  | none => simp only [erase, find, hf]; exact h
  | some i =>
    have hi : i < m.c.keys.length := findEquiv_lt_length m.c.keys i hf
    have h1 : m.c.keys.length = m.c.values.length := h.1
    have hv : i < m.c.values.length := by omega
    simp only [erase, find, hf]
    refine ⟨?_, eraseIdx_sorted H m.c.keys i h.2⟩
    rw [List.length_eraseIdx, List.length_eraseIdx]
    simp only [hi, hv, ↓reduceIte]
    rw [h1]

/-- `clear()` leaves a map satisfying the invariants. -/
theorem clear_inv (comp : K → K → Bool) (m : FlatMap K V) : Inv comp (clear m) := inv_default comp

/-- `swap` preserves the invariants. -/
theorem swap_inv {comp : K → K → Bool} (h : Inv comp m) (h' : Inv comp y) :
    Inv comp (swap m y).1 ∧ Inv comp (swap m y).2 := ⟨h', h⟩

/-! ### Map operations -/

/-- `equal_range(x)`: `(lower_bound(x), upper_bound(x))`. -/
def equalRange (comp : K → K → Bool) (x : K) (m : FlatMap K V) : Nat × Nat :=
  (lowerBound comp x m.c.keys, upperBound comp x m.c.keys)

/-- `lower_bound(x)` and `upper_bound(x)` are at most `size()`. -/
theorem lowerBound_le (comp : K → K → Bool) (x : K) : ∀ (l : List K),
    lowerBound comp x l ≤ l.length := by
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons y l ih => simp only [lowerBound]; split <;> simp [ih] <;> omega

/-! ### Operators -/

/-- `operator==`: `x.c == y.c`. -/
def opEq [DecidableEq K] [DecidableEq V] (m y : FlatMap K V) : Bool :=
  decide (m.c.keys = y.c.keys) && decide (m.c.values = y.c.values)

/-- `operator<=>`: lexicographic comparison of the element sequences (the
keys, then the values). -/
def opCmp [Ord K] [Ord V] (m y : FlatMap K V) : Ordering :=
  match compare m.c.keys y.c.keys with
  | .eq => compare m.c.values y.c.values
  | o => o

/-! ### Erasure ([flat.map.erasure]) -/

/-- `erase_if(c, pred)`: erases all elements `e` for which `pred(e)` is
`true`; returns the number of elements erased. -/
def eraseIf (pred : K × V → Bool) (m : FlatMap K V) : FlatMap K V × Nat :=
  let kept := (toPairs m).filter (fun e => !pred e)
  (ofPairs kept, m.size - kept.length)

/-- [flat.map.erasure]/3: returns the number of elements erased. -/
theorem length_filter_add_length_filter_neg {α : Type} (f : α → Bool) :
    ∀ (l : List α), (l.filter f).length + (l.filter (fun e => !f e)).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hb : f a <;>
      simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, List.length_cons] <;> omega

/-- [flat.map.erasure]/3: returns the number of elements erased. -/
theorem eraseIf_count (pred : K × V → Bool) (m : FlatMap K V) (h : Inv comp m) :
    (eraseIf pred m).2 + (eraseIf pred m).1.size = m.size := by
  simp only [eraseIf, size_ofPairs]
  have hl : (toPairs m).length = m.size := by
    simp [toPairs, size, h.1, List.length_zip]
  rw [← hl]
  have := length_filter_add_length_filter_neg (fun e => pred e) (toPairs m)
  omega

/-- The retained elements are exactly those for which `pred` is `false`; the
operation is stable. -/
theorem eraseIf_mem (pred : K × V → Bool) (m : FlatMap K V) :
    toPairs (eraseIf pred m).1 = (toPairs m).filter (fun e => !pred e) := toPairs_ofPairs _

/-! ### Deduction guides and `uses_allocator` ([flat.map.defn]) -/

/-- The deduction guides of `flat_map`. -/
def guides : List Guide :=
  [{ patterns := [Pattern.container, Pattern.container],
     result := [TArgExpr.valueType 0, TArgExpr.valueType 1, TArgExpr.app "less" [TArgExpr.valueType 0],
       TArgExpr.arg 0, TArgExpr.arg 1] },
   { patterns := [Pattern.container, Pattern.container, Pattern.allocator],
     result := [TArgExpr.valueType 0, TArgExpr.valueType 1, TArgExpr.app "less" [TArgExpr.valueType 0],
       TArgExpr.arg 0, TArgExpr.arg 1] },
   { patterns := [Pattern.container, Pattern.container, Pattern.any, Pattern.allocator],
     result := [TArgExpr.valueType 0, TArgExpr.valueType 1, TArgExpr.arg 2, TArgExpr.arg 0,
       TArgExpr.arg 1] },
   { patterns := [Pattern.tag "sorted_unique_t", Pattern.container, Pattern.container],
     result := [TArgExpr.valueType 1, TArgExpr.valueType 2, TArgExpr.app "less" [TArgExpr.valueType 1],
       TArgExpr.arg 1, TArgExpr.arg 2] },
   { patterns := [Pattern.tag "sorted_unique_t", Pattern.container, Pattern.container, Pattern.allocator],
     result := [TArgExpr.valueType 1, TArgExpr.valueType 2, TArgExpr.app "less" [TArgExpr.valueType 1],
       TArgExpr.arg 1, TArgExpr.arg 2] },
   { patterns := [Pattern.tag "sorted_unique_t", Pattern.container, Pattern.container, Pattern.any,
       Pattern.allocator],
     result := [TArgExpr.valueType 1, TArgExpr.valueType 2, TArgExpr.arg 3, TArgExpr.arg 1,
       TArgExpr.arg 2] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator],
     result := [TArgExpr.iterValueType 0, TArgExpr.iterValueType 0, TArgExpr.app "less" [TArgExpr.iterValueType 0]] },
   { patterns := [Pattern.tag "sorted_unique_t", Pattern.inputIterator, Pattern.inputIterator],
     result := [TArgExpr.iterValueType 1, TArgExpr.iterValueType 1,
       TArgExpr.app "less" [TArgExpr.iterValueType 1]] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange, Pattern.any, Pattern.allocator],
     result := [TArgExpr.rangeValueT 1, TArgExpr.rangeValueT 1, TArgExpr.arg 2,
       TArgExpr.app "vector" [TArgExpr.rangeValueT 1,
         TArgExpr.allocRebind 3 (TArgExpr.rangeValueT 1)],
       TArgExpr.app "vector" [TArgExpr.rangeValueT 1,
         TArgExpr.allocRebind 3 (TArgExpr.rangeValueT 1)]] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange, Pattern.allocator],
     result := [TArgExpr.rangeValueT 1, TArgExpr.rangeValueT 1, TArgExpr.app "less" [TArgExpr.rangeValueT 1],
       TArgExpr.app "vector" [TArgExpr.rangeValueT 1, TArgExpr.allocRebind 2 (TArgExpr.rangeValueT 1)],
       TArgExpr.app "vector" [TArgExpr.rangeValueT 1, TArgExpr.allocRebind 2 (TArgExpr.rangeValueT 1)]] },
   { patterns := [Pattern.tag "initializer_list", Pattern.any],
     result := [TArgExpr.valueType 0, TArgExpr.arg 1] },
   { patterns := [Pattern.tag "sorted_unique_t", Pattern.tag "initializer_list", Pattern.any],
     result := [TArgExpr.valueType 1, TArgExpr.arg 2] }]

/-- `uses_allocator<flat_map<...>, Allocator>` is
`uses_allocator_v<KeyContainer, Allocator> && uses_allocator_v<MappedContainer, Allocator>`. -/
def usesAllocator (keyUses mappedUses : Bool) : Bool := keyUses && mappedUses

/-- [flat.map.syn]: the tag `sorted_unique_t` with `inline constexpr sorted_unique sorted_unique{};`. -/
def sortedUniqueTag : DeclKind := .tag

/-- The header `<flat_map>` synopsis as data. -/
def headerSynopsis : List MemberDecl :=
  [{ kind := .ctor, name := "flat_map", isConstexpr := false, isNoexcept := false, isConst := false,
     isTemplate := true, params := ["Key, T, Compare = less<Key>, KeyContainer = vector<Key>, MappedContainer = vector<T>"] },
   { kind := .tag, name := "sorted_unique_t", isConstexpr := false, isNoexcept := false,
     isConst := false, isTemplate := false, params := [] },
   { kind := .partialSpec, name := "uses_allocator", isConstexpr := false, isNoexcept := false,
     isConst := false, isTemplate := true,
     params := ["flat_map<Key, T, Compare, KeyContainer, MappedContainer>, Allocator"] },
   { kind := .nonmember, name := "erase_if", isConstexpr := true, isNoexcept := false,
     isConst := false, isTemplate := true,
     params := ["flat_map<...>& c, Predicate pred"] }]

/-- The class synopsis of `flat_map` ([flat.map.defn]) as data. -/
def synopsis : List MemberDecl :=
  let a (n : String) : MemberDecl := ⟨.alias, n, false, false, false, false, []⟩
  let c (t : Bool) (p : List String) : MemberDecl := ⟨.ctor, "flat_map", true, false, false, t, p⟩
  let m (n : String) (k : Bool) (t : Bool) (p : List String) (nc : Bool) :=
    ⟨.member, n, true, nc, k, t, p⟩
  let g (n : String) : MemberDecl := ⟨.ctor, "flat_map", true, false, false, false, [n]⟩
  [a "key_type", a "mapped_type", a "value_type", a "key_compare", a "reference", a "const_reference",
   a "size_type", a "difference_type", a "iterator", a "const_iterator", a "reverse_iterator",
   a "const_reverse_iterator", a "key_container_type", a "mapped_container_type",
   ⟨.member, "operator()", true, false, false, false, ["const_reference, const_reference"]⟩,
   ⟨.dataMember, "keys", false, false, false, false, []⟩,
   ⟨.dataMember, "values", false, false, false, false, []⟩,
   c false [], c false ["const flat_map&"], c false ["flat_map&&"],
   c false ["const key_compare&"], c false ["key_container_type, mapped_container_type, const key_compare&"],
   c true ["sorted_unique_t, key_container_type, mapped_container_type, const key_compare&"],
   c true ["InputIterator, InputIterator, const key_compare&"],
   c true ["sorted_unique_t, InputIterator, InputIterator, const key_compare&"],
   c true ["from_range_t, R&&"], c true ["from_range_t, R&&, const key_compare&"],
   c false ["initializer_list<value_type>, const key_compare&"],
   c true ["sorted_unique_t, initializer_list<value_type>, const key_compare&"],
   c true ["Alloc"], c true ["key_compare&, Alloc"], c true ["key_container_type&, mapped_container_type&, Alloc"],
   c true ["key_container_type&, mapped_container_type&, key_compare&, Alloc"],
   c true ["sorted_unique_t, key_container_type&, mapped_container_type&, Alloc"],
   c true ["sorted_unique_t, key_container_type&, mapped_container_type&, key_compare&, Alloc"],
   c true ["flat_map&, Alloc"], c true ["flat_map&&, Alloc"],
   c true ["InputIterator, InputIterator, Alloc"], c true ["InputIterator, InputIterator, key_compare&, Alloc"],
   c true ["sorted_unique_t, InputIterator, InputIterator, Alloc"],
   c true ["sorted_unique_t, InputIterator, InputIterator, key_compare&, Alloc"],
   c true ["from_range_t, R&&, Alloc"], c true ["from_range_t, R&&, key_compare&, Alloc"],
   c true ["initializer_list<value_type>, Alloc"], c true ["initializer_list<value_type>, key_compare&, Alloc"],
   c true ["sorted_unique_t, initializer_list<value_type>, Alloc"],
   c true ["sorted_unique_t, initializer_list<value_type>, key_compare&, Alloc"],
   ⟨.member, "operator=", true, false, false, false, ["initializer_list<value_type>"]⟩,
   m "begin" false false [] true, m "begin" true false [] true, m "end" false false [] true,
   m "end" true false [] true, m "rbegin" false false [] true, m "rbegin" true false [] true,
   m "rend" false false [] true, m "rend" true false [] true, m "cbegin" true false [] true,
   m "cend" true false [] true, m "crbegin" true false [] true, m "crend" true false [] true,
   m "empty" true false [] true, m "size" true false [] true, m "max_size" true false [] true,
   m "operator[]" false false ["const key_type&"] false, m "operator[]" false false ["key_type&&"] false,
   m "operator[]" false true ["K&&"] false, m "at" false false ["const key_type&"] false,
   m "at" true false ["const key_type&"] false, m "at" false true ["const K&"] false,
   m "at" true true ["const K&"] false, m "lookup" false false ["const key_type&"] false,
   m "lookup" true false ["const key_type&"] false, m "lookup" false true ["const K&"] false,
   m "lookup" true true ["const K&"] false,
   m "emplace" false true ["Args&&..."] false, m "emplace_hint" false true ["const_iterator, Args&&..."] false,
   m "insert" false false ["const value_type&"] false, m "insert" false false ["value_type&&"] false,
   m "insert" false false ["const_iterator, const value_type&"] false,
   m "insert" false false ["const_iterator, value_type&&"] false,
   m "insert" false true ["P&&"] false, m "insert" false true ["const_iterator, P&&"] false,
   m "insert" false true ["InputIterator, InputIterator"] false,
   m "insert" false true ["sorted_unique_t, InputIterator, InputIterator"] false,
   m "insert_range" false true ["R&&"] false, m "insert_range" false true ["sorted_unique_t, R&&"] false,
   m "insert" false false ["initializer_list<value_type>"] false,
   m "insert" false true ["sorted_unique_t, initializer_list<value_type>"] false,
   m "extract" false false [] false, m "replace" false false ["key_container_type&&, mapped_container_type&&"] false,
   m "try_emplace" false true ["const key_type&, Args&&..."] false,
   m "try_emplace" false true ["key_type&&, Args&&..."] false,
   m "try_emplace" false true ["K&&, Args&&..."] false,
   m "try_emplace" false true ["const_iterator, const key_type&, Args&&..."] false,
   m "try_emplace" false true ["const_iterator, key_type&&, Args&&..."] false,
   m "try_emplace" false true ["const_iterator, K&&, Args&&..."] false,
   m "insert_or_assign" false true ["const key_type&, M&&"] false,
   m "insert_or_assign" false true ["key_type&&, M&&"] false,
   m "insert_or_assign" false true ["K&&, M&&"] false,
   m "insert_or_assign" false true ["const_iterator, const key_type&, M&&"] false,
   m "insert_or_assign" false true ["const_iterator, key_type&&, M&&"] false,
   m "insert_or_assign" false true ["const_iterator, K&&, M&&"] false,
   m "erase" false false ["iterator"] false, m "erase" false false ["const_iterator"] false,
   m "erase" false false ["const key_type&"] false, m "erase" false true ["K&&"] false,
   m "erase" false false ["const_iterator, const_iterator"] false,
   m "swap" false false ["flat_map&"] false, m "clear" false false [] true,
   m "key_comp" true false [] false, m "value_comp" true false [] false,
   m "keys" true false [] true, m "values" true false [] true,
   m "find" false false ["const key_type&"] false, m "find" true false ["const key_type&"] false,
   m "find" false true ["const K&"] false, m "find" true true ["const K&"] false,
   m "count" true false ["const key_type&"] false, m "count" true true ["const K&"] false,
   m "contains" true false ["const key_type&"] false, m "contains" true true ["const K&"] false,
   m "lower_bound" false false ["const key_type&"] false, m "lower_bound" true false ["const key_type&"] false,
   m "lower_bound" false true ["const K&"] false, m "lower_bound" true true ["const K&"] false,
   m "upper_bound" false false ["const key_type&"] false, m "upper_bound" true false ["const key_type&"] false,
   m "upper_bound" false true ["const K&"] false, m "upper_bound" true true ["const K&"] false,
   m "equal_range" false false ["const key_type&"] false, m "equal_range" true false ["const key_type&"] false,
   m "equal_range" false true ["const K&"] false, m "equal_range" true true ["const K&"] false,
   ⟨.nonmember, "operator==", true, false, false, false, []⟩,
   ⟨.nonmember, "operator<=>", true, false, false, false, []⟩,
   ⟨.nonmember, "swap", true, false, false, true, []⟩,
   g "KeyContainer, MappedContainer, Compare", g "KeyContainer, MappedContainer, Allocator",
   g "KeyContainer, MappedContainer, Compare, Allocator",
   g "sorted_unique_t, KeyContainer, MappedContainer, Compare",
   g "sorted_unique_t, KeyContainer, MappedContainer, Allocator",
   g "sorted_unique_t, KeyContainer, MappedContainer, Compare, Allocator",
   g "InputIterator, InputIterator, Compare", g "sorted_unique_t, InputIterator, InputIterator, Compare",
   g "from_range_t, R&&, Compare, Allocator", g "from_range_t, R&&, Allocator",
   g "initializer_list<pair<Key, T>>, Compare", g "sorted_unique_t, initializer_list<pair<Key, T>>, Compare"]

-- The synopsis declares the `containers` members, the `a_uniq` operations and
-- no `a_eq` operations ([flat.map.overview]/3).
#guard ["emplace", "insert", "try_emplace", "insert_or_assign", "erase", "extract", "replace"].all
  (· ∈ MemberDecl.names synopsis)
#guard !(MemberDecl.names synopsis).contains "equal_range_range"
#guard (MemberDecl.names synopsis).count "operator[]" == 3
#guard (MemberDecl.names synopsis).count "lookup" == 4
#guard (headerSynopsis.map (·.name)).contains "sorted_unique_t"


variable {K' : Type}

/-! ### Overview: unique keys -/

/-- Every element at a later offset of a strictly sorted key list is greater. -/
theorem StrictSorted.lt_at (H : StrictWeakOrder comp) : ∀ (l : List K), StrictSorted comp l →
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j →
      comp (List.get l ⟨i, hi⟩) (List.get l ⟨j, hj⟩) = true := by
  intro l
  induction l with
  | nil => intro _ i j hi hj hij; simp only [List.length_nil] at hi; omega
  | cons x l' ih =>
    intro hs i j hi hj hij
    have hs' : StrictSorted comp l' := by
      cases hs with
      | one => exact StrictSorted.nil
      | cons _ _ h => exact h
    simp only [List.length_cons] at hi hj
    match i with
    | 0 =>
      match j with
      | 0 => omega
      | j' + 1 =>
        simp only [List.get_cons_succ]
        exact StrictSorted.lt_all H hs rfl _ (List.get_mem l' ⟨j', by omega⟩)
    | i' + 1 =>
      match j with
      | 0 => omega
      | j' + 1 =>
        simp only [List.get_cons_succ]
        exact ih hs' i' j' (by omega) (by omega) (by omega)

/-- [flat.map.overview]/1: a `flat_map` contains at most one of each key value: no two
distinct offsets hold equivalent keys. -/
theorem StrictSorted.unique_keys (H : StrictWeakOrder comp) {l : List K} (hs : StrictSorted comp l)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (h : keyEquiv comp (List.get l ⟨i, hi⟩) (List.get l ⟨j, hj⟩) = true) : i = j := by
  by_cases hij : i < j
  · have ht := StrictSorted.lt_at H l hs i j hi hj hij
    unfold keyEquiv at h
    rw [ht] at h
    simp at h
  by_cases hj' : j < i
  · have ht := StrictSorted.lt_at H l hs j i hj hi hj'
    unfold keyEquiv at h
    rw [ht] at h
    simp at h
  omega

/-- The count of a key is at most one. -/
theorem count_le_one (comp : K → K → Bool) (x : K) (m : FlatMap K V) : count comp x m ≤ 1 := by
  unfold count
  split <;> omega

/-! ### Overview: well-formedness of the template arguments -/

/-- [flat.map.overview]/8: the program is ill-formed if `Key` is not
`KeyContainer::value_type` or `T` is not `MappedContainer::value_type`. -/
def typesWellFormed (env : TypeEnv) (key mapped : CppType) : Prop :=
  env.valueType 0 = some key ∧ env.valueType 1 = some mapped

theorem typesWellFormed_testEnv (key mapped : CppType) :
    typesWellFormed (testEnv [some key, some mapped] [] []) key mapped := ⟨rfl, rfl⟩

theorem typesNotWellFormed_testEnv (mapped : CppType) (n : Nat) :
    ¬ typesWellFormed (testEnv [some (CppType.fundamental .int), some mapped] [] [])
      (CppType.class_ ⟨n⟩) mapped := by
  intro h
  simp [typesWellFormed, testEnv] at h

/-- The allocator constructors and the transparent overloads participate only under
their constraints: a constrained overload is `none` (does not participate) otherwise. -/
def constrained {α : Type} (participates : Bool) (f : α) : Option α :=
  if participates then some f else none

theorem constrained_eq_none {α : Type} {participates : Bool} (h : participates = false) (f : α) :
    constrained participates f = none := by simp [constrained, h]

theorem constrained_eq_some {α : Type} {participates : Bool} (h : participates = true) (f : α) :
    constrained participates f = some f := by simp [constrained, h]

/-! ### Heterogeneous overloads (transparent `Compare`) -/

/-- `find(x)` for a heterogeneous `x` with `Compare::is_transparent`: the
equivalence of `x` with a key is given by `eq x k` (`!compare(x, k) && !compare(k, x)`). -/
def findEquivBy (eq : K' → K → Bool) (x : K') : List K → Option Nat
  | [] => none
  | k :: l => if eq x k then some 0 else
      match findEquivBy eq x l with
      | none => none
      | some i => some (i + 1)

theorem findEquivBy_eq_findEquiv {comp : K → K → Bool} {eq : K' → K → Bool} {x : K'} {u : K} :
    ∀ (l : List K), (∀ k ∈ l, eq x k = keyEquiv comp u k) →
      findEquivBy eq x l = findEquiv comp u l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons k l ih =>
    intro h
    rw [findEquivBy, findEquiv, h k (List.mem_cons_self ..), ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))] <;> rfl

/-- Heterogeneous `find(x)`. -/
def findHetero (eq : K' → K → Bool) (x : K') (m : FlatMap K V) : Option Nat :=
  findEquivBy eq x m.c.keys

/-- [flat.map.access] `at(K&&)`, `lookup(K&&)` Expects: `find(x)` is well-formed; the
conversion of `x` yields `u` with `find(k) == find(u)`: this is the hypothesis under
which the heterogeneous lookup agrees with the ordinary one. -/
theorem findHetero_eq {comp : K → K → Bool} {eq : K' → K → Bool} {x : K'} {u : K} {m : FlatMap K V}
    (h : ∀ k ∈ m.c.keys, eq x k = keyEquiv comp u k) : findHetero eq x m = find comp u m :=
  findEquivBy_eq_findEquiv m.c.keys h

/-- Heterogeneous `lookup(x)`. -/
def lookupHetero (eq : K' → K → Bool) (x : K') (m : FlatMap K V) : Option V :=
  (findHetero eq x m).bind (fun i => m.c.values[i]?)

theorem lookupHetero_eq {comp : K → K → Bool} {eq : K' → K → Bool} {x : K'} {u : K} {m : FlatMap K V}
    (h : ∀ k ∈ m.c.keys, eq x k = keyEquiv comp u k) : lookupHetero eq x m = lookup comp u m := by
  rw [lookupHetero, lookup, findHetero_eq h, find]

/-- [flat.map.access]/3–11: `at(const K& x)`: constrained on `Compare::is_transparent`. -/
def atHetero (isTransparent : Bool) (eq : K' → K → Bool) (x : K') (m : FlatMap K V) :
    Option (Except Exception V) :=
  constrained isTransparent
    (match lookupHetero eq x m with
    | some v => Except.ok v
    | none => Except.error Exception.outOfRange)

theorem atHetero_none {isTransparent : Bool} (h : isTransparent = false) (eq : K' → K → Bool)
    (x : K') (m : FlatMap K V) : atHetero isTransparent eq x m = none := constrained_eq_none h _

theorem atHetero_eq {comp : K → K → Bool} {isTransparent : Bool} (h : isTransparent = true)
    {eq : K' → K → Bool} {x : K'} {u : K} {m : FlatMap K V}
    (he : ∀ k ∈ m.c.keys, eq x k = keyEquiv comp u k) :
    atHetero isTransparent eq x m = some (atKey comp u m) := by
  rw [atHetero, constrained_eq_some h, lookupHetero_eq he]
  rfl

/-- [flat.map.access]/13–16: `lookup(const K& x)`: constrained on `Compare::is_transparent`. -/
def lookupHeteroC (isTransparent : Bool) (eq : K' → K → Bool) (x : K') (m : FlatMap K V) :
    Option (Option V) := constrained isTransparent (lookupHetero eq x m)

theorem lookupHeteroC_none {isTransparent : Bool} (h : isTransparent = false) (eq : K' → K → Bool)
    (x : K') (m : FlatMap K V) : lookupHeteroC isTransparent eq x m = none := constrained_eq_none h _

theorem lookupHeteroC_eq {comp : K → K → Bool} {isTransparent : Bool} (h : isTransparent = true)
    {eq : K' → K → Bool} {x : K'} {u : K} {m : FlatMap K V}
    (he : ∀ k ∈ m.c.keys, eq x k = keyEquiv comp u k) :
    lookupHeteroC isTransparent eq x m = some (lookup comp u m) := by
  rw [lookupHeteroC, constrained_eq_some h, lookupHetero_eq he]

/-- [flat.map.access]/1–4: `operator[](K&& x)`: `try_emplace(std::forward<K>(x)).first->second`,
constrained on `Compare::is_transparent`; the key `x` is converted into `u`. -/
def opIndexHetero (isTransparent : Bool) (comp : K → K → Bool) (v : V) (_x : K') (u : K)
    (m : FlatMap K V) : Option V :=
  constrained isTransparent (opIndex comp v u m)

theorem opIndexHetero_none {isTransparent : Bool} (h : isTransparent = false) (comp : K → K → Bool)
    (v : V) (_x : K') (u : K) (m : FlatMap K V) : opIndexHetero isTransparent comp v x u m = none :=
  constrained_eq_none h _

theorem opIndexHetero_eq {isTransparent : Bool} (h : isTransparent = true) (comp : K → K → Bool)
    (v : V) (x : K') (u : K) (m : FlatMap K V) :
    opIndexHetero isTransparent comp v x u m = some (opIndex comp v u m) := by
  rw [opIndexHetero, constrained_eq_some h]

/-! ### Modifiers: iterators returned point to the element with the equivalent key -/

theorem keyEquiv_self (H : StrictWeakOrder comp) (x : K) : keyEquiv comp x x = true := by
  simp [keyEquiv, StrictWeakOrder.irrefl H]

/-- After `emplace` of an absent key, `find` locates the inserted key at the position
returned (`upper_bound`). -/
theorem findEquiv_insertOrd (H : StrictWeakOrder comp) : ∀ (l : List K) (x : K),
    (∀ k ∈ l, keyEquiv comp x k = false) →
    findEquiv comp x (insertOrd comp x l) = some (upperBound comp x l) := by
  intro l
  induction l with
  | nil => intro x _; simp only [insertOrd, upperBound, findEquiv, keyEquiv_self H, ↓reduceIte]
  | cons y l' ih =>
    intro x hne
    have hy : keyEquiv comp x y = false := hne y (List.mem_cons_self ..)
    rw [insertOrd]
    split
    · rename_i hxy
      rw [upperBound, hxy, findEquiv, keyEquiv_self H]
      simp only [↓reduceIte]
    · rename_i hxy
      have hxy' : comp x y = false := by
        cases hb : comp x y with
        | true => rw [hb] at hxy; simp at hxy
        | false => rfl
      rw [upperBound, hxy']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [findEquiv_cons hy, ih x (fun k' hk' => hne k' (List.mem_cons_of_mem _ hk'))]

/-- [flat.map.modifiers] Returns: the iterator returned by `emplace` points to the
element with key equivalent to `k`. -/
theorem emplace_returns_iterator {comp : K → K → Bool} (H : StrictWeakOrder comp) (k : K) (v : V)
    (m : FlatMap K V) : find comp k (emplace comp k v m).1 = some (emplace comp k v m).2.1 := by
  cases hf : findEquiv comp k m.c.keys with
  | none =>
    have hne : ∀ k' ∈ m.c.keys, keyEquiv comp k k' = false :=
      findEquiv_eq_none_iff.mp hf
    simp only [emplace, find, hf]
    exact findEquiv_insertOrd H m.c.keys k hne
  | some i => simp only [emplace, find, hf]

/-- `try_emplace`: the iterator returned points to the element with key equivalent to `k`. -/
theorem tryEmplace_returns_iterator {comp : K → K → Bool} (H : StrictWeakOrder comp) (k : K) (v : V)
    (m : FlatMap K V) :
    find comp k (tryEmplace comp k v m).1 = some (tryEmplace comp k v m).2.1 :=
  emplace_returns_iterator H k v m

/-- `insert_or_assign`: the iterator returned points to the element with key equivalent to `k`. -/
theorem insertOrAssign_returns_iterator {comp : K → K → Bool} (H : StrictWeakOrder comp) (k : K) (v : V)
    (m : FlatMap K V) :
    find comp k (insertOrAssign comp k v m).1 = some (insertOrAssign comp k v m).2.1 := by
  cases hf : findEquiv comp k m.c.keys with
  | none =>
    have hne : ∀ k' ∈ m.c.keys, keyEquiv comp k k' = false := findEquiv_eq_none_iff.mp hf
    simp only [insertOrAssign, find, hf]
    exact emplace_returns_iterator H k v m
  | some i => simp only [insertOrAssign, find, hf]

/-- Effects of `try_emplace`: if the map already contains an element with key equivalent
to `k`, `*this` is unchanged. -/
theorem tryEmplace_unchanged {comp : K → K → Bool} {m : FlatMap K V} {k : K} {v : V}
    (h : contains comp k m = true) : (tryEmplace comp k v m).1 = m := by
  apply emplace_size_present
  simp only [contains, find] at h
  cases h' : findEquiv comp k m.c.keys with
  | none => rw [h'] at h; simp at h
  | some i => rw [h'] at h; simp at h; rw [find, h']; rfl

/-- Effects of `insert_or_assign`: if the map already contains an element with key equivalent
to `k`, `e.second` is assigned `obj` and nothing is inserted. -/
theorem insertOrAssign_assigns {comp : K → K → Bool} {m : FlatMap K V} {k : K} {v : V}
    {i : Nat} (h : find comp k m = some i) :
    (insertOrAssign comp k v m).1 = ⟨⟨m.c.keys, m.c.values.set i v⟩⟩ ∧
      (insertOrAssign comp k v m).2.2 = false := by
  rw [insertOrAssign, h]
  refine ⟨rfl, rfl⟩

/-- [flat.map.modifiers] `try_emplace(K&& k, args...)`: constrained on
`Compare::is_transparent`; `k` converts to a key `u`. -/
def tryEmplaceHetero (isTransparent : Bool) (comp : K → K → Bool) (eq : K' → K → Bool)
    (x : K') (u : K) (v : V) (m : FlatMap K V) : Option (FlatMap K V × Nat × Bool) :=
  constrained isTransparent
    (match findHetero eq x m with
    | some i => (m, i, false)
    | none => emplace comp u v m)

theorem tryEmplaceHetero_none {isTransparent : Bool} (h : isTransparent = false) (comp : K → K → Bool)
    (eq : K' → K → Bool) (x : K') (u : K) (v : V) (m : FlatMap K V) :
    tryEmplaceHetero isTransparent comp eq x u v m = none := constrained_eq_none h _

/-- Expects: the conversion of `k` yields `u` with `find(k) == find(u)`; then the
heterogeneous `try_emplace` is `try_emplace(u, v)`. -/
theorem tryEmplaceHetero_eq {comp : K → K → Bool} {isTransparent : Bool} (h : isTransparent = true)
    {eq : K' → K → Bool} {x : K'} {u : K} {v : V} {m : FlatMap K V}
    (he : ∀ k ∈ m.c.keys, eq x k = keyEquiv comp u k) :
    tryEmplaceHetero isTransparent comp eq x u v m = some (tryEmplace comp u v m) := by
  rw [tryEmplaceHetero, constrained_eq_some h, findHetero_eq he, tryEmplace, find]
  cases hf : findEquiv comp u m.c.keys <;> simp [hf, emplace, find]

/-- [flat.map.modifiers] `insert_or_assign(K&& k, obj)`: constrained on
`Compare::is_transparent`; `k` converts to a key `u`. -/
def insertOrAssignHetero (isTransparent : Bool) (comp : K → K → Bool) (eq : K' → K → Bool)
    (x : K') (u : K) (v : V) (m : FlatMap K V) : Option (FlatMap K V × Nat × Bool) :=
  constrained isTransparent
    (match findHetero eq x m with
    | some i => (⟨⟨m.c.keys, m.c.values.set i v⟩⟩, i, false)
    | none => emplace comp u v m)

theorem insertOrAssignHetero_none {isTransparent : Bool} (h : isTransparent = false)
    (comp : K → K → Bool) (eq : K' → K → Bool) (x : K') (u : K) (v : V) (m : FlatMap K V) :
    insertOrAssignHetero isTransparent comp eq x u v m = none := constrained_eq_none h _

theorem insertOrAssignHetero_eq {comp : K → K → Bool} {isTransparent : Bool} (h : isTransparent = true)
    {eq : K' → K → Bool} {x : K'} {u : K} {v : V} {m : FlatMap K V}
    (he : ∀ k ∈ m.c.keys, eq x k = keyEquiv comp u k) :
    insertOrAssignHetero isTransparent comp eq x u v m = some (insertOrAssign comp u v m) := by
  simp only [insertOrAssignHetero, constrained_eq_some h, findHetero_eq he, insertOrAssign, find]

/-! ### `swap` exchanges the comparison objects too; `extract` empties the map -/

/-- [flat.map.modifiers] `swap(y)`: `ranges::swap(c, y.c); ranges::swap(compare, y.compare)`.
The result is the pair of maps (with their comparison objects) after the call. -/
def swapAll (comp comp' : K → K → Bool) (m y : FlatMap K V) :
    (FlatMap K V × (K → K → Bool)) × (FlatMap K V × (K → K → Bool)) :=
  ((y, comp'), (m, comp))

theorem swapAll_inv {comp comp' : K → K → Bool} (h : Inv comp m) (h' : Inv comp' y) :
    Inv comp' (swapAll comp comp' m y).1.1 ∧ Inv comp (swapAll comp comp' m y).2.1 := by
  exact ⟨h', h⟩

/-- [flat.map.modifiers] `extract() &&` Ensures: `*this` is emptied. -/
theorem extract_empties (m : FlatMap K V) : (extract m).2 = (default : FlatMap K V) := rfl

theorem extract_inv (comp : K → K → Bool) (m : FlatMap K V) : Inv comp (extract m).2 :=
  inv_default comp

/-- [flat.map.modifiers] `extract() &&` Returns: `std::move(c)`. -/
theorem extract_returns (m : FlatMap K V) : (extract m).1 = m.c := rfl

/-- Sorted keys with equally many values give sorted pairs. -/
theorem sortedP_zip {comp : K → K → Bool} : ∀ (ks : List K) (vs : List V), ks.length = vs.length →
    StrictSorted comp ks → StrictSortedP comp (ks.zip vs) := by
  intro ks
  induction ks
  · intro vs hl _; cases vs <;> first | exact StrictSortedP.nil | simp at hl
  · rename_i x l ih
    intro vs hl hs
    cases hs with
    | one =>
        cases vs with
        | nil => simp at hl
        | cons v vs' => cases vs' with
          | nil => exact StrictSortedP.one (x, v)
          | cons w _ => simp at hl
    | cons _ hxy hs' =>
        cases vs with
        | nil => simp at hl
        | cons v vs' =>
          cases vs' with
          | nil => simp at hl
          | cons w vs'' =>
            rw [List.zip_cons_cons, List.zip_cons_cons]
            rename_i y l'
            simp only [List.length_cons] at hl
            have ihz := ih (w :: vs'') (by simp only [List.length_cons]; omega) hs'
            rw [List.zip_cons_cons] at ihz
            exact StrictSortedP.cons (x, v) hxy ihz

/-- The pairs of a map with equal key/value counts are the zip, whose first
projection is the key list. -/
theorem toPairs_map_fst {comp : K → K → Bool} {m : FlatMap K V} (h : Inv comp m) :
    (toPairs m).map Prod.fst = m.c.keys := List.map_fst_zip (by rw [h.1]; exact Nat.le_refl _)

/-- Sorted keys give sorted pairs. -/
theorem toPairs_sortedP {comp : K → K → Bool} {m : FlatMap K V} (h : Inv comp m) :
    StrictSortedP comp (toPairs m) := sortedP_zip m.c.keys m.c.values h.1 h.2

/-- Filtering a strictly sorted sequence of pairs keeps it strictly sorted. -/
theorem filter_sortedP {comp : K → K → Bool} (H : StrictWeakOrder comp) (pred : K × V → Bool) :
    ∀ {l : List (K × V)}, StrictSortedP comp l → StrictSortedP comp (l.filter pred) := by
  intro l hs
  induction hs with
  | nil => exact StrictSortedP.nil
  | one q =>
      cases hp : pred q with
      | true => simp only [List.filter_cons, hp, ↓reduceIte]; exact StrictSortedP.one q
      | false => simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]; exact StrictSortedP.nil
  | @cons x y l hxy hs' ih =>
      cases hp : pred x with
      | false =>
          rw [List.filter_cons]
          simp only [hp]
          exact ih
      | true =>
          cases hfl : (y :: l).filter pred with
          | nil =>
              rw [List.filter_cons]
              simp only [hp, ↓reduceIte, hfl]
              exact StrictSortedP.one x
          | cons z zs =>
            have hm : z ∈ z :: zs := List.mem_cons_self
            rw [← hfl] at hm
            have hz := (List.mem_filter.mp hm).1
            have hxz : comp x.1 z.1 = true :=
              StrictSortedP.lt_all H (StrictSortedP.cons x hxy hs') rfl z hz
            rw [hfl] at ih
            rw [List.filter_cons]
            simp only [hp, ↓reduceIte, hfl]
            exact StrictSortedP.cons x hxz ih

/-- [flat.map.erasure]/5: `erase_if` is stable and preserves the invariants. -/
theorem eraseIf_inv {comp : K → K → Bool} (H : StrictWeakOrder comp) {m : FlatMap K V}
    (h : Inv comp m) (pred : K × V → Bool) : Inv comp (eraseIf pred m).1 := by
  refine ⟨by simp only [eraseIf, ofPairs]; simp, ?_⟩
  show StrictSorted comp (List.map Prod.fst (List.filter (fun e => !pred e) (toPairs m)))
  exact StrictSortedP_map (filter_sortedP H (fun e => !pred e) (toPairs_sortedP h))

/-- [flat.map.erasure]/4: `erase_if` applies the predicate exactly `c.size()` times. -/
def eraseIfCount (pred : K × V → Bool) (m : FlatMap K V) : FlatMap K V × Nat × Nat :=
  ((eraseIf pred m).1, (eraseIf pred m).2, (toPairs m).foldr (fun _ n => n + 1) 0)

theorem length_foldr_count {α : Type} : ∀ (l : List α),
    l.foldr (fun _ n => n + 1) 0 = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem eraseIfCount_applications {comp : K → K → Bool} (pred : K × V → Bool) (m : FlatMap K V)
    (h : Inv comp m) : (eraseIfCount pred m).2.2 = m.size := by
  simp only [eraseIfCount, length_foldr_count, toPairs, size, List.length_zip, h.1, Nat.min_self]

end FlatMap

/-! ## Checks -/

section Checks
open FlatMap

/-- `less<int>`. -/
def ltK : Int → Int → Bool := fun a b => decide (a < b)

instance [BEq ε] [BEq α] : BEq (Except ε α) :=
  ⟨fun a b => match a, b with
    | .ok a, .ok b => a == b
    | .error e, .error e' => e == e'
    | _, _ => false⟩

#guard (mkSortedUnique [1, 2, 3] ["a", "b", "c"]).size == 3
#guard (mkSortedUnique [1, 2, 3] ["a", "b", "c"]).keys == [1, 2, 3]
#guard (mkSorted ltK [3, 1, 2, 1] ["c", "a", "b", "x"]).keys == [1, 2, 3]
#guard (mkSorted ltK [3, 1, 2, 1] ["c", "a", "b", "x"]).values == ["a", "b", "c"]
#guard contains ltK 2 (mkSortedUnique [1, 2, 3] ["a", "b", "c"])
#guard !(contains ltK 5 (mkSortedUnique [1, 2, 3] ["a", "b", "c"]))
#guard lookup ltK 2 (mkSortedUnique [1, 2, 3] ["a", "b", "c"]) == some "b"
#guard lookup ltK 5 (mkSortedUnique [1, 2, 3] ["a", "b", "c"]) == none
#guard atKey ltK 2 (mkSortedUnique [1, 2, 3] ["a", "b", "c"]) == Except.ok "b"
#guard atKey ltK 5 (mkSortedUnique [1, 2, 3] ["a", "b", "c"]) == Except.error Exception.outOfRange
#guard (emplace ltK 0 "z" (mkSortedUnique [1, 2] ["a", "b"])).1.keys == [0, 1, 2]
#guard (emplace ltK 2 "q" (mkSortedUnique [1, 2] ["a", "b"])).1.values == ["a", "b"]
#guard (emplace ltK 2 "q" (mkSortedUnique [1, 2] ["a", "b"])).2.2 == false
#guard (emplace ltK 2 "q" (mkSortedUnique [1, 2] ["a", "b"])).2.1 == 1
#guard (insertOrAssign ltK 2 "q" (mkSortedUnique [1, 2] ["a", "b"])).1.values == ["a", "q"]
#guard (insertOrAssign ltK 2 "q" (mkSortedUnique [1, 2] ["a", "b"])).2.2 == false
#guard (insertRange ltK (mkSortedUnique [1, 3] ["a", "c"]) [(2, "b"), (3, "d")]).keys == [1, 2, 3]
#guard (insertRange ltK (mkSortedUnique [1, 3] ["a", "c"]) [(2, "b"), (3, "d")]).values == ["a", "b", "c"]
#guard (erase ltK 2 (mkSortedUnique [1, 2, 3] ["a", "b", "c"])).1.keys == [1, 3]
#guard (erase ltK 5 (mkSortedUnique [1, 2, 3] ["a", "b", "c"])).2 == 0
#guard (eraseIf (fun e => e.2 == "a") (mkSortedUnique [1, 2, 3] ["a", "b", "c"])).1.keys == [2, 3]
#guard (eraseIf (fun e => e.2 == "a") (mkSortedUnique [1, 2, 3] ["a", "b", "c"])).2 == 1
#guard (extract (mkSortedUnique [1] ["a"])).1.keys == [1]
#guard (extract (mkSortedUnique [1] ["a"])).2.keys == []
#guard (replace [7] ["z"] (mkSortedUnique [1] ["a"])).keys == [7]
#guard (clear (mkSortedUnique [1] ["a"])).keys == []
#guard (swap (mkSortedUnique [1] ["a"]) (mkSortedUnique [2] ["b"])).1.keys == [2]
#guard equalRange ltK 2 (mkSortedUnique [1, 2, 3] ["a", "b", "c"]) == (1, 2)
#guard count ltK 2 (mkSortedUnique [1, 2, 3] ["a", "b", "c"]) == 1
#guard opEq (mkSortedUnique [1] ["a"]) (mkSortedUnique [1] ["a"]) == true
#guard (allocCtor true true ltK .contCompareAlloc ⟨(), some ltK, some ([3, 1], ["c", "a"]), none, none⟩).map
  (·.keys) == some [1, 3]
#guard (allocCtor (V := String) true false ltK .alloc ⟨(), none, none, none, none⟩).isNone
#guard usesAllocator true true
#guard !(usesAllocator true false)

/-- The deduction guides, instantiated for `Int` keys and values. -/
abbrev FG : List Guide := FlatMap.guides

-- Deduction: `flat_map(KeyContainer, MappedContainer, Compare)` gives
-- `flat_map<KeyContainer::value_type, MappedContainer::value_type, Compare, KeyContainer, MappedContainer>`.
#guard (FG[2]!.deduce (testEnv [some (CppType.fundamental .int), some (CppType.fundamental .int)]
    [] []) [CppType.class_ ⟨9⟩, CppType.class_ ⟨4⟩, CppType.class_ ⟨5⟩, CppType.class_ ⟨42⟩]) ==
  some [CppType.fundamental .int, CppType.fundamental .int, CppType.class_ ⟨5⟩, CppType.class_ ⟨9⟩,
    CppType.class_ ⟨4⟩]

-- Deduction: `flat_map(sorted_unique_t, KeyContainer, MappedContainer)` gives
-- `flat_map<..., less<KeyContainer::value_type>, KeyContainer, MappedContainer>`.
#guard (FG[3]!.deduce (testEnv [none, some (CppType.fundamental .int), some (CppType.fundamental .int)]
    [] []) [CppType.class_ ⟨1⟩, CppType.class_ ⟨9⟩, CppType.class_ ⟨4⟩]) ==
  some [CppType.fundamental .int, CppType.fundamental .int, CppType.class_ ⟨5⟩, CppType.class_ ⟨9⟩,
    CppType.class_ ⟨4⟩]

-- The iterator guide deduces the value type of the iterator (`TArgExpr.iterValueType`).
#guard (FG[6]!.deduce (testEnv [] [some (CppType.fundamental .int), some (CppType.fundamental .int)] [])
    [CppType.class_ ⟨9⟩, CppType.class_ ⟨4⟩]) ==
  some [CppType.fundamental .int, CppType.fundamental .int, CppType.class_ ⟨5⟩]

-- Heterogeneous lookup with a transparent comparator: `at(2)` finds the mapped value.
#guard findEquivBy (fun (x k : Int) => !(x < k) && !(k < x)) 2 [1, 2, 3] == some 1
#guard atHetero true (fun (x k : Int) => !(x < k) && !(k < x)) 3 (mkSorted ltK [3, 1] ["c", "a"])
    == some (Except.ok "c")
#guard atHetero false (fun (x k : Int) => !(x < k) && !(k < x)) 2 (mkSorted ltK [3, 1] ["c", "a"])
    == none
#guard lookupHeteroC true (fun (x k : Int) => !(x < k) && !(k < x)) 3 (mkSorted ltK [2, 1] ["b", "a"])
    == some none
#guard opIndexHetero true ltK "z" 2 3 (mkSorted ltK [3, 1] ["c", "a"]) == some "c"
#guard opIndexHetero true ltK "z" 2 2 (mkSorted ltK [3, 1] ["c", "a"]) == some "z"
#guard opIndexHetero false ltK "z" 2 3 (mkSorted ltK [3, 1] ["c", "a"]) == none
-- The transparent `try_emplace` / `insert_or_assign` reduce to the ordinary ones.
#guard (tryEmplaceHetero true ltK (fun (x k : Int) => !(x < k) && !(k < x)) 2 2 "b"
    (mkSorted ltK [3, 1] ["c", "a"])).map (fun r => (r.1.size, r.2.1, r.2.2)) == some (3, 1, true)
#guard (insertOrAssignHetero true ltK (fun (x k : Int) => !(x < k) && !(k < x)) 3 3 "C"
    (mkSorted ltK [3, 1] ["c", "a"])).map (fun r => (r.1.size, Except.toOption (atKey ltK 3 r.1))) ==
    some (2, some "C")
#guard (eraseIfCount (fun e : Int × String => e.2 == "a") (mkSorted ltK [3, 1] ["c", "a"])).2.2 == 2
#guard (eraseIf (fun e : Int × String => e.2 == "a") (mkSorted ltK [3, 1] ["c", "a"])).1.size == 1

end Checks

end CppStd.Containers.Part08
