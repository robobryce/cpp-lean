import CppStd.Containers.Part03.Unord.Complexity
import CppStd.Containers.Part03.Unord.MergeIters

/-!
# Hint-dependent complexity ([unord.req.general])

For `a.emplace_hint(p, args)`, `a.insert(p, t)` and `a.insert(q, nh)` the
draft says that the iterator `p` (resp. `q`) "is a hint pointing to where the
search should start", that "implementations are permitted to ignore the
hint", and that the complexity is "average case O(1), worst case O(size())".

This file makes the hint's effect on the cost explicit. The cost of a hinted
insertion is modelled as the number of elements examined by the search for
the key:

- with a *correct* hint (one referring to an element with an equivalent key)
  the search succeeds at the hint after a single probe — constant time;
- with a wrong or absent hint the bucket of the key is searched, which costs
  `bucket_size(bucket(k))`, at most `size()` — the worst case.

An implementation that ignores the hint always pays the bucket search, which
is what `insertHint` in `Merge.lean` does; using a correct hint is never
worse. For a key that is absent no hint is correct, so the hinted insertion of
a new key costs the bucket search.
-/

namespace CppStd.Containers.Part03

namespace UState

/-! ### Correct hints -/

/-- The hint `p` is *correct* for a search for a key equivalent to `k`: it
refers to an element of `a` whose key is equivalent to `k`
([unord.req.general]: "a hint pointing to where the search should start"). -/
def hintCorrect (s : UState A K V) (p : Iter) (k : K) : Bool :=
  s.elems.any (fun e => p == some e.id && s.eq (s.key e) k)

theorem hintCorrect_iff (s : UState A K V) (p : Iter) (k : K) :
    s.hintCorrect p k = true ↔ IterPointsToKey s p k := by
  simp only [hintCorrect, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, IterPointsToKey]

/-- A wrong hint: `end()`. -/
theorem hintCorrect_end (s : UState A K V) (k : K) : s.hintCorrect none k = false := by
  simp [hintCorrect]

/-- `a.count(k)` is the number of elements with keys equivalent to `k`. -/
theorem count_eq_withKey_length (s : UState A K V) (k : K) : s.count k = (s.withKey k).length := by
  simp only [count, withKey, List.countP_eq_length_filter]

/-- If no element has a key equivalent to `k`, no hint is correct. -/
theorem hintCorrect_of_count_zero (s : UState A K V) (k : K) (hc : s.count k = 0)
    (p : Iter) : s.hintCorrect p k = false := by
  cases hp : s.hintCorrect p k with
  | false => rfl
  | true =>
    obtain ⟨e, he, _, hk⟩ := (hintCorrect_iff s p k).mp hp
    have hmem : e ∈ s.withKey k := List.mem_filter.mpr ⟨he, hk⟩
    have hlen : 0 < (s.withKey k).length := List.length_pos_of_mem hmem
    rw [← count_eq_withKey_length s k] at hlen
    rw [hc] at hlen
    exact absurd hlen (Nat.not_lt_zero _)

/-- An iterator returned by `a.find(k)` (when not `end()`) is a correct hint
for `k`. -/
theorem find_hintCorrect (s : UState A K V) (h : s.WF) (k : K) {id : Nat}
    (hf : s.find k = some id) : s.hintCorrect (some id) k = true := by
  obtain ⟨e, he, hid, hk⟩ := find_some h hf
  rw [hintCorrect_iff]
  exact ⟨e, he, hid ▸ rfl, hk⟩

/-- The iterator returned by `a_eq.insert(t)` / `a_uniq.insert(t)` (when the
insertion took place, and also when it failed) is a correct hint for the
inserted key. -/
theorem insertEquiv_iter_hintCorrect (s : UState A K V) (h : s.WF) (v : V) :
    (s.insertEquiv v).state.hintCorrect (s.insertEquiv v).iter (s.keyOf v) = true := by
  obtain ⟨id, hit, _, hmem⟩ := insertEquiv_points s v h
  rw [hintCorrect_iff, hit]
  refine ⟨⟨id, v⟩, hmem, rfl, ?_⟩
  show (s.insertEquiv v).state.hp.eq ((s.insertEquiv v).state.keyOf v) (s.keyOf v) = true
  rw [insertEquiv_keyOf s v, insertEquiv_hp s v]
  exact s.hp.refl _

/-- `a.insert(p, t)` ignores the hint (`Implementations are permitted to ignore
the hint`): the result does not depend on `p`. -/
theorem insertHint_independent (s : UState A K V) (unique : Bool) (p p' : Iter) (v : V) :
    s.insertHint unique p v = s.insertHint unique p' v := rfl

/-- `a.insert(q, nh)` ignores the hint. -/
theorem insertNodeHint_independent (s : UState A K V) (unique : Bool) (q q' : Iter)
    (nh : Node V) : s.insertHandleHint unique q nh = s.insertHandleHint unique q' nh := rfl

/-! ### The cost of the search -/

/-- The cost of searching for a key when the hint is ignored (or wrong): the
bucket of the key is examined, costing `bucket_size(bucket(k))` probes. -/
def searchCostNoHint (s : UState A K V) (k : K) : Nat := s.bucketSize (s.bucketOf k)

/-- The cost of searching for a key with the hint `p`: a correct hint yields
the element at once (one probe); otherwise the bucket of the key is searched. -/
def searchCostHint (s : UState A K V) (p : Iter) (k : K) : Nat :=
  if s.hintCorrect p k then 1 else s.searchCostNoHint k

/-- A correct hint makes the search constant. -/
theorem searchCostHint_of_correct (s : UState A K V) {p : Iter} {k : K} (hp : s.hintCorrect p k = true) :
    s.searchCostHint p k = 1 := by
  rw [searchCostHint, hp]
  exact if_pos rfl

/-- A wrong hint costs the unhinted search. -/
theorem searchCostHint_of_notCorrect (s : UState A K V) {p : Iter} {k : K} (hp : s.hintCorrect p k = false) :
    s.searchCostHint p k = s.searchCostNoHint k := by
  rw [searchCostHint, hp]
  exact if_neg (by simp)

/-- For every hint, the hinted search costs either one probe (correct hint) or
the bucket search. -/
theorem searchCostHint_cases (s : UState A K V) (p : Iter) (k : K) :
    s.searchCostHint p k = 1 ∨ s.searchCostHint p k = s.searchCostNoHint k := by
  cases hp : s.hintCorrect p k with
  | true => exact Or.inl (searchCostHint_of_correct s hp)
  | false => exact Or.inr (searchCostHint_of_notCorrect s hp)

/-- The unhinted search is at most linear in `size()`: the bucket has at most
`size()` elements (the worst case `O(a.size())`). -/
theorem searchCostNoHint_le_size (s : UState A K V) (k : K) : s.searchCostNoHint k ≤ s.size :=
  cost_find_le s k

/-- A correct hint implies the bucket of `k` is not empty (the element the hint
refers to is in it), so the bucket search costs at least one probe. -/
theorem searchCostNoHint_pos_of_correct (s : UState A K V) (h : s.WF) {p : Iter} {k : K}
    (hp : s.hintCorrect p k = true) : 1 ≤ s.searchCostNoHint k := by
  obtain ⟨e, he, _, hk⟩ := (hintCorrect_iff s p k).mp hp
  have hb : e ∈ s.bucketElems (s.bucketOf k) := by
    rw [mem_bucketElems_iff]
    -- e lies in a group whose key is equivalent to its own key, and hence to k
    obtain ⟨g, hg, heg⟩ := List.mem_flatMap.mp he
    refine ⟨g, hg, heg, ?_⟩
    have hkg : s.eq (s.key e) g.key = true := (h.groups_hom g hg).2 e heg
    rw [← bucketOf_equiv h hkg]
    exact bucketOf_equiv h hk
  have : 0 < s.bucketSize (s.bucketOf k) := List.length_pos_of_mem hb
  exact this

/-- Using the hint never costs more than ignoring it (which the draft
permits). -/
theorem searchCostHint_le_noHint (s : UState A K V) (h : s.WF) (p : Iter) (k : K) :
    s.searchCostHint p k ≤ s.searchCostNoHint k := by
  cases hp : s.hintCorrect p k with
  | true => rw [searchCostHint_of_correct s hp]; exact searchCostNoHint_pos_of_correct s h hp
  | false => rw [searchCostHint_of_notCorrect s hp]; exact Nat.le_refl _

/-- Worst case: for every hint the search costs at most `size()`. -/
theorem searchCostHint_le_size (s : UState A K V) (p : Iter) (k : K) : s.searchCostHint p k ≤ s.size := by
  cases hp : s.hintCorrect p k with
  | true =>
    rw [searchCostHint_of_correct s hp]
    obtain ⟨e, he, _, _⟩ := (hintCorrect_iff s p k).mp hp
    have hpos := List.length_pos_of_mem (l := s.elems) he
    unfold size
    omega
  | false => rw [searchCostHint_of_notCorrect s hp]; exact searchCostNoHint_le_size s k

/-- When the key is absent, the hinted search is the bucket search: no hint can
shorten the search for a new key. -/
theorem searchCostHint_of_count_zero (s : UState A K V) {k : K} (hc : s.count k = 0)
    (p : Iter) : s.searchCostHint p k = s.searchCostNoHint k :=
  searchCostHint_of_notCorrect s (hintCorrect_of_count_zero s k hc p)

/-! ### The table entry: average O(1), worst case O(size()) -/

/-- The three rows of the requirements table whose complexity depends on a hint. -/
inductive HintedOp where
  /-- `a.emplace_hint(p, args)`. -/
  | emplaceHint
  /-- `a.insert(p, t)`. -/
  | insertHint
  /-- `a.insert(q, nh)`. -/
  | insertNodeHint
  deriving Repr, DecidableEq, Inhabited

/-- The complexity stated for each of them ([unord.req.general]):
"Average case O(1), worst case O(a.size())". -/
def hintOpComplexity : HintedOp → Complexity := fun _ => .avgWorst .const (.linear .size)

/-- The key whose search dominates each hinted operation. -/
def hintedKey (s : UState A K V) : HintedOp → V → K := fun _ v => s.keyOf v

/-- The cost of a hinted operation in the model: the search for the key. -/
def hintOpCost (s : UState A K V) (p : Iter) (v : V) (o : HintedOp) : Nat :=
  s.searchCostHint p (s.hintedKey o v)

/-- Worst case `O(a.size())`: whatever the hint, the cost is at most `size()`. -/
theorem hintOpCost_le_size (s : UState A K V) (p : Iter) (v : V) (o : HintedOp) :
    s.hintOpCost p v o ≤ s.quantityValue (s.hintedKey o v) 0 .size := by
  unfold hintOpCost
  exact searchCostHint_le_size s p _

/-- Average case `O(1)`: with a correct hint the cost is constant (one probe). -/
theorem hintOpCost_of_correct (s : UState A K V) {p : Iter} {v : V} (o : HintedOp)
    (hp : s.hintCorrect p (s.hintedKey o v) = true) :
    s.hintOpCost p v o = s.quantityValue (s.hintedKey o v) 0 .one := by
  unfold hintOpCost
  rw [searchCostHint_of_correct s hp]
  rfl

/-- A wrong hint costs the unhinted bucket search, which is what an
implementation that ignores the hint pays. -/
theorem hintOpCost_of_notCorrect (s : UState A K V) {p : Iter} {v : V} (o : HintedOp)
    (hp : s.hintCorrect p (s.hintedKey o v) = false) :
    s.hintOpCost p v o = s.searchCostNoHint (s.hintedKey o v) := by
  unfold hintOpCost
  exact searchCostHint_of_notCorrect s hp

/-- Inserting a value whose key is absent (the case of a successful insertion
into a container with unique keys) costs the bucket search whatever the hint. -/
theorem hintOpCost_of_newKey (s : UState A K V) (p : Iter) (v : V) (o : HintedOp)
    (hc : s.count (s.keyOf v) = 0) : s.hintOpCost p v o = s.searchCostNoHint (s.keyOf v) :=
  searchCostHint_of_count_zero s hc p

/-- Every hinted operation has the stated complexity entry. -/
theorem hintOpComplexity_total (o : HintedOp) :
    ∃ c : Complexity, hintOpComplexity o = c := ⟨_, rfl⟩

end UState

end CppStd.Containers.Part03
