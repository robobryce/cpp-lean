import CppStd.Containers.Part02.AssocOps

/-!
# Associative containers: preservation of key order

Helper module for unit `containers-02`: proofs that the container invariant
(`AssocContainer.InOrder`, `AssocContainer.UniqueKeys`, `AssocContainer.Valid`)
is preserved by every erasing operation of the summary table
([associative.reqmts.general]/31, /33, /34, /35), by the extraction operations
(/28, /30) and by `a.merge(a2)` (/29), and that merging preserves the relative
order of the elements that remain in `a2`.

The complexity column is treated in `CppStd.Containers.Part02.AssocCost`.
-/

namespace CppStd.Containers.Part02

open List

/-! ### A pairwise predicate on positions -/

/-- A property that holds on every pair of distinct positions `i < j` of a
sequence, stated on the elements found there. `InOrder` and `UniqueKeys` are
instances. -/
def PairsHold {V : Type} (P : V → V → Prop) (l : List V) : Prop :=
  ∀ i j : Nat, i < j → j < l.length → ∀ x y, l[i]? = some x → l[j]? = some y → P x y

/-- `a.InOrder` is the pairwise predicate "the later element is not less". -/
theorem AssocContainer.inOrder_pairsHold (a : AssocContainer κ V) :
    a.InOrder ↔ PairsHold (fun x y => a.valueComp y x = false) a.elems := Iff.rfl

/-- `a.UniqueKeys` is the pairwise predicate "keys are not equivalent". -/
theorem AssocContainer.uniqueKeys_pairsHold (a : AssocContainer κ V) :
    a.UniqueKeys ↔ PairsHold (fun x y => ¬ a.ord.Equiv (a.key x) (a.key y)) a.elems := Iff.rfl

/-- The order of a container is preserved by any list operation that keeps the
relative order of the elements. -/
theorem PairsHold.mono {V : Type} {P Q : V → V → Prop} (hPQ : ∀ x y, P x y → Q x y) {l : List V}
    (h : PairsHold P l) : PairsHold Q l := fun i j hij hjl x y hx hy => hPQ x y (h i j hij hjl x y hx hy)

/-- The tail of a sequence still satisfies the pairwise predicate. -/
theorem PairsHold.tail {V : Type} {P : V → V → Prop} {x : V} {l : List V}
    (h : PairsHold P (x :: l)) : PairsHold P l := by
  intro i j hij hjl y z hy hz
  refine h (i + 1) (j + 1) (by omega) ?_ y z ?_ ?_
  · rw [List.length_cons]; omega
  · rw [List.getElem?_cons_succ]; exact hy
  · rw [List.getElem?_cons_succ]; exact hz

/-- Erasing the positions `[q1, q2)` of a sequence keeps every pair in order. -/
theorem PairsHold.erase_range {V : Type} (P : V → V → Prop) : ∀ (q1 q2 : Nat) (l : List V),
    q1 ≤ q2 → q2 ≤ l.length → PairsHold P l → PairsHold P (eraseRange q1 q2 l) := by
  intro q1 q2 l h1 h2 h
  have hl : (eraseRange q1 q2 l).length = l.length - (q2 - q1) := eraseRange.length q1 q2 l h1 h2
  intro i j hij hjl x y hx hy
  rcases Nat.lt_or_ge j q1 with hjq | hjq
  · rw [eraseRange.before q1 q2 l j hjq] at hy
    rcases Nat.lt_or_ge i q1 with hiq | hiq
    · rw [eraseRange.before q1 q2 l i hiq] at hx
      exact h i j hij (by omega) x y hx hy
    · exact absurd hij (by omega)
  · rcases Nat.lt_or_ge i q1 with hiq | hiq
    · rw [eraseRange.before q1 q2 l i hiq] at hx
      rw [eraseRange.after q1 q2 l j h1 hjq] at hy
      have hjl' : j + (q2 - q1) < l.length := by omega
      exact h i (j + (q2 - q1)) (by omega) hjl' x y hx hy
    · rw [eraseRange.after q1 q2 l i h1 hiq] at hx
      rw [eraseRange.after q1 q2 l j h1 hjq] at hy
      have hjl' : j + (q2 - q1) < l.length := by omega
      exact h (i + (q2 - q1)) (j + (q2 - q1)) (by omega) hjl' x y hx hy

/-- An element of a filtered sequence is an element of the sequence. -/
theorem filter_mem {V : Type} (p : V → Bool) : ∀ (l : List V) (j : Nat) (z : V),
    (l.filter p)[j]? = some z → ∃ j', j' < l.length ∧ l[j']? = some z := by
  intro l
  induction l with
  | nil => intro j z h; cases j with
    | zero => simp at h
    | succ j => simp at h
  | cons x l ih =>
      intro j z hz
      cases px : p x with
      | false =>
          have hf : (x :: l).filter p = l.filter p := by simp [List.filter_cons, px]
          rw [hf] at hz
          obtain ⟨j', hj', hz'⟩ := ih j z hz
          exact ⟨j' + 1, by rw [List.length_cons]; omega, hz'⟩
      | true =>
          have hf : (x :: l).filter p = x :: l.filter p := by simp [List.filter_cons, px]
          rw [hf] at hz
          cases j with
          | zero =>
              rw [List.getElem?_cons_zero] at hz
              exact ⟨0, by rw [List.length_cons]; omega, hz⟩
          | succ j =>
              rw [List.getElem?_cons_succ] at hz
              obtain ⟨j', hj', hz'⟩ := ih j z hz
              exact ⟨j' + 1, by rw [List.length_cons]; omega, hz'⟩

/-- Two elements at distinct positions `i < j` of a filtered sequence occur
at increasing positions of the sequence itself. -/
theorem filter_lt {V : Type} (p : V → Bool) : ∀ (l : List V) (i j : Nat) (y z : V),
    i < j → (l.filter p)[i]? = some y → (l.filter p)[j]? = some z →
    ∃ i' j', i' < j' ∧ j' < l.length ∧ l[i']? = some y ∧ l[j']? = some z := by
  intro l
  induction l with
  | nil => intro i j y z hij _ hy; cases i with
    | zero => simp at hy
    | succ i => simp at hy
  | cons x l ih =>
      intro i j y z hij hy hz
      cases px : p x with
      | false =>
          have hf : (x :: l).filter p = l.filter p := by simp [List.filter_cons, px]
          rw [hf] at hy hz
          obtain ⟨i', j', hlt, hj', hy', hz'⟩ := ih i j y z hij hy hz
          exact ⟨i' + 1, j' + 1, by omega, by rw [List.length_cons]; omega, hy', hz'⟩
      | true =>
          have hf : (x :: l).filter p = x :: l.filter p := by simp [List.filter_cons, px]
          rw [hf] at hy hz
          cases i with
          | zero =>
              rw [List.getElem?_cons_zero] at hy
              cases j with
              | zero => exact absurd hij (by omega)
              | succ j =>
                  rw [List.getElem?_cons_succ] at hz
                  obtain ⟨j', hj', hz'⟩ := filter_mem p l j z hz
                  exact ⟨0, j' + 1, by omega, by rw [List.length_cons]; omega, hy, hz'⟩
          | succ i =>
              cases j with
              | zero => exact absurd hij (by omega)
              | succ j =>
                  rw [List.getElem?_cons_succ] at hy hz
                  obtain ⟨i', j', hlt, hj', hy', hz'⟩ := ih i j y z (by omega) hy hz
                  exact ⟨i' + 1, j' + 1, by omega, by rw [List.length_cons]; omega, hy', hz'⟩

/-- Filtering a sequence keeps every pair in order. -/
theorem PairsHold.filter {V : Type} (P : V → V → Prop) (p : V → Bool) : ∀ l : List V,
    PairsHold P l → PairsHold P (l.filter p) := by
  intro l h i j hij hjl y z hy hz
  obtain ⟨i', j', hlt, hj', hy', hz'⟩ := filter_lt p l i j y z hij hy hz
  exact h i' j' hlt hj' y z hy' hz'

/-! ### Erasure preserves the invariant -/

/-- `a.erase(k)` ([associative.reqmts.general]/31) keeps the elements in key
order: the remaining elements keep their relative positions. -/
theorem AssocContainer.eraseKey_inOrder (a : AssocContainer κ V) (h : a.InOrder) (k : κ) :
    ((a.eraseKey k).2).InOrder := by
  rw [inOrder_pairsHold] at h ⊢
  exact PairsHold.filter (fun x y => a.valueComp y x = false) _ a.elems h

/-- `a.erase(q1, q2)` ([associative.reqmts.general]/34) keeps the elements in
key order. -/
theorem AssocContainer.eraseIterators_inOrder (a : AssocContainer κ V) (h : a.InOrder) (q1 q2 : Nat)
    (h1 : q1 ≤ q2) (h2 : q2 ≤ a.elems.length) : ((a.eraseIterators q1 q2).2).InOrder := by
  rw [inOrder_pairsHold] at h ⊢
  exact PairsHold.erase_range (fun x y => a.valueComp y x = false) q1 q2 a.elems h1 h2 h

/-- `a.erase(k)` keeps a unique-key container valid. -/
theorem AssocContainer.eraseKey_valid (a : AssocContainer κ V) (h : a.Valid) (k : κ) :
    ((a.eraseKey k).2).Valid := by
  refine ⟨eraseKey_inOrder a h.1 k, ?_⟩
  intro hu
  have hu2 := h.2 hu
  rw [uniqueKeys_pairsHold] at hu2 ⊢
  exact PairsHold.filter (fun x y => ¬ a.ord.Equiv (a.key x) (a.key y)) _ a.elems hu2

/-- `a.erase(q1, q2)` keeps a unique-key container valid. -/
theorem AssocContainer.eraseIterators_valid (a : AssocContainer κ V) (h : a.Valid) (q1 q2 : Nat)
    (h1 : q1 ≤ q2) (h2 : q2 ≤ a.elems.length) : ((a.eraseIterators q1 q2).2).Valid := by
  refine ⟨eraseIterators_inOrder a h.1 q1 q2 h1 h2, ?_⟩
  intro hu
  have hu2 := h.2 hu
  rw [uniqueKeys_pairsHold] at hu2 ⊢
  exact PairsHold.erase_range (fun x y => ¬ a.ord.Equiv (a.key x) (a.key y)) q1 q2 a.elems h1 h2 hu2

/-- `a.erase(q1, q2)` removes exactly the elements at positions `[q1, q2)`: the
result is the subsequence of `a` outside the range. -/
theorem AssocContainer.eraseIterators_elems (a : AssocContainer κ V) (q1 q2 : Nat) (h1 : q1 ≤ q2) :
    ((a.eraseIterators q1 q2).2).elems = eraseRange q1 q2 a.elems := rfl

/-! ### Extraction preserves the invariant -/

/-- `a.extract(k)` ([associative.reqmts.general]/28) keeps the container
valid: it erases the element found, if any. -/
theorem AssocContainer.extractKey_valid (a : AssocContainer κ V) (h : a.Valid) (k : κ) :
    ((a.extractKey k).2).Valid := by
  rw [AssocContainer.extractKey]
  split
  · rename_i hc
    have hb : a.find k < a.elems.length := by
      simpa [AssocContainer.contains] using hc
    exact (a.erasePos_valid h _ hb).1
  · exact h

/-- `a.extract(q)` ([associative.reqmts.general]/30) keeps the container
valid. -/
theorem AssocContainer.extractPos_valid (a : AssocContainer κ V) (h : a.Valid) (q : Nat) :
    ((a.extractPos q).2).Valid := by
  rw [AssocContainer.extractPos]
  split
  · rename_i x ha
    unfold AssocContainer.at? at ha
    rcases Nat.lt_or_ge q a.elems.length with hl | hl
    · exact (a.erasePos_valid h _ hl).1
    · rw [List.getElem?_eq_none_iff.mpr hl] at ha
      exact absurd ha (by simp)
  · exact h

/-! ### Merge preserves the invariant -/

/-- A container with no elements is in key order. -/
theorem AssocContainer.inOrder_nil (a : AssocContainer κ V) :
    ({ a with elems := [] } : AssocContainer κ V).InOrder := by
  intro i j _ hjl _ _ _ _
  exact absurd hjl (by simp)

/-- The container left as `a2` after `a.merge(a2)`: with unique keys, the
elements whose key already occurs in `a`; with equivalent keys, none. -/
theorem AssocContainer.merge_snd (a a2 : AssocContainer κ V) :
    (a.merge a2).2 = if a.unique = true then
      ({ a2 with elems := a2.elems.filter (fun v => a.contains (a.key v)) } : AssocContainer κ V) else
      ({ a2 with elems := [] } : AssocContainer κ V) := by
  rw [AssocContainer.merge]
  split <;> rfl

/-- With unique keys, the elements that stay in `a2` after `a.merge(a2)` are a
subsequence of `a2`, in their original relative order. -/
theorem AssocContainer.merge_keep_relativeOrder (a a2 : AssocContainer κ V) (hu : a.unique = true) :
    ((a.merge a2).2).elems = a2.elems.filter (fun v => a.contains (a.key v)) := by
  rw [AssocContainer.merge_snd, if_pos hu]

/-- `a.merge(a2)` ([associative.reqmts.general]/29): both results are in key
order. The transferred elements are inserted with `insertRange`; the elements
left in `a2` keep their relative order. -/
theorem AssocContainer.merge_inOrder (a a2 : AssocContainer κ V) (h : a.InOrder) (h2 : a2.InOrder) :
    ((a.merge a2).1).InOrder ∧ ((a.merge a2).2).InOrder := by
  refine ⟨?_, ?_⟩
  · unfold AssocContainer.merge
    split
    · exact a.insertRange_inOrder h _
    · exact a.insertRange_inOrder h _
  · rw [AssocContainer.merge_snd]
    split
    · rename_i hu
      show PairsHold (fun x y => a2.valueComp y x = false) _
      exact PairsHold.filter _ _ a2.elems h2
    · rename_i hu
      exact AssocContainer.inOrder_nil a2

/-- `a.merge(a2)` keeps both containers valid. -/
theorem AssocContainer.merge_valid (a a2 : AssocContainer κ V) (h : a.Valid) (h2 : a2.Valid) :
    ((a.merge a2).1).Valid ∧ ((a.merge a2).2).Valid := by
  refine ⟨?_, ?_⟩
  · unfold AssocContainer.merge
    split
    · exact a.insertRange_valid h _
    · exact a.insertRange_valid h _
  · rw [AssocContainer.merge_snd]
    split
    · rename_i hu
      show PairsHold _ _ ∧ (a2.unique = true → PairsHold _ _)
      refine ⟨PairsHold.filter _ _ a2.elems h2.1, fun hu' => PairsHold.filter _ _ a2.elems (h2.2 hu')⟩
    · rename_i hu
      show ({ a2 with elems := [] } : AssocContainer κ V).Valid
      exact ⟨AssocContainer.inOrder_nil a2, fun _ i j _ hjl _ _ _ _ => absurd hjl (by simp)⟩

/-- Every element left in `a2` after `a.merge(a2)` (unique keys) has a key
equivalent to that of an element of `a`. -/
theorem AssocContainer.merge_stay_mem (a a2 : AssocContainer κ V) (v : V) (hu : a.unique = true)
    (hv : v ∈ ((a.merge a2).2).elems) :
    ∃ w, w ∈ a.elems ∧ a.ord.Equiv (a.key w) (a.key v) := by
  rw [AssocContainer.merge_keep_relativeOrder a a2 hu] at hv
  obtain ⟨_, hc⟩ := List.mem_filter.mp hv
  obtain ⟨w, hw, hk⟩ := (a.contains_iff _).mp hc
  exact ⟨w, hw, StrictWeakOrder.Equiv.symm a.ord (a.ord.equivb_iff.mp hk)⟩

end CppStd.Containers.Part02
