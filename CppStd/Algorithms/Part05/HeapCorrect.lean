import CppStd.Algorithms.Part05.Heap

/-!
# Correctness of the heap operations

[push_heap] `/3`: the result of `push_heap` on a range whose prefix
`[first, last - 1)` is a heap is a heap. The proof is the standard sift-up
argument: the moving element is swapped with its parent while it is greater
than the parent; after each swap every node except the moving element's
position satisfies the heap condition, the children of the moving element's
former position are dominated by its new value, and the sift stops either at
the root or at a position where the parent is not less than the element.
-/

namespace CppStd.Algorithms.Part05

/-! ### Heap conditions on optional elements -/

/-- Comparison of two optional elements: `none` is dominated by everything. -/
def lt? (lt : α → α → Bool) (a b : Option α) : Bool :=
  match a, b with
  | some x, some y => lt x y
  | _, _ => false

/-- Auxiliary lemma for the correctness of [push_heap] /3 (Effects). -/
theorem heapOK_eq_lt? (lt : α → α → Bool) (l : List α) (i : Nat) :
    heapOK lt l i = !lt? lt l[heapParent i]? l[i]? := by
  unfold heapOK lt?
  cases h1 : l[heapParent i]? <;> cases h2 : l[i]? <;> simp [h1, h2]

/-- Auxiliary lemma for the correctness of [push_heap] /3 (Effects). -/
theorem lt?_get {lt : α → α → Bool} {l : List α} {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) : lt? lt l[i]? l[j]? = lt (l.get ⟨i, hi⟩) (l.get ⟨j, hj⟩) := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  rfl

/-- Auxiliary lemma for the correctness of [push_heap] /3 (Effects). -/
theorem lt?_asymm {α : Type} (lt : α → α → Bool) (h : IsStrictWeakOrder lt) {a b : Option α}
    (hab : lt? lt a b = true) :
    lt? lt b a = false := by
  unfold lt? at hab ⊢
  cases a <;> cases b <;> simp_all [h.asymm]

/-- Auxiliary lemma for the correctness of [push_heap] /3 (Effects). -/
theorem lt?_le_trans {α : Type} (lt : α → α → Bool) (h : IsStrictWeakOrder lt) {pa pb pc : α}
    (hba : lt? lt (some pb) (some pa) = false) (hcb : lt? lt (some pc) (some pb) = false) :
    lt? lt (some pc) (some pa) = false := by
  unfold lt? at hba hcb ⊢
  simp only [h.le_trans hba hcb]

/-- If `p` is not less than `s` and `p` is less than `v`, then `v` is not
less than `s`. -/
theorem lt?_not_lt_of_lt {α : Type} (lt : α → α → Bool) (h : IsStrictWeakOrder lt) {pv ps pp : α}
    (hpv : lt? lt (some pp) (some pv) = true) (hps : lt? lt (some pp) (some ps) = false) :
    lt? lt (some pv) (some ps) = false := by
  unfold lt? at hpv hps ⊢
  simp only
  cases hb : lt pv ps with
  | true =>
    have h2 := h.lt_le_of_lt hb hps
    rw [h.asymm hpv] at h2
    exact absurd h2 (by simp)
  | false => rfl

/-- The heap condition at node `i` ([alg.heap.operations.general]/1), stated
on the optional elements so that no index proof is needed. -/
def HeapWithin (lt : α → α → Bool) (n : Nat) (l : List α) : Prop :=
  ∀ j, 0 < j → j < n → lt? lt l[heapParent j]? l[j]? = false

/-- The heap condition at every node `0 < j < n` except possibly at `i`. -/
def HeapExcept (lt : α → α → Bool) (n : Nat) (l : List α) (i : Nat) : Prop :=
  ∀ j, 0 < j → j < n → j ≠ i → lt? lt l[heapParent j]? l[j]? = false

/-- Every child (in range) of node `i` is dominated by the element at the
parent of `i`; the side condition carried through a sift-up step. -/
def ChildrenBelow (lt : α → α → Bool) (n : Nat) (l : List α) (i : Nat) : Prop :=
  ∀ c, heapParent c = i → c < n → lt? lt l[heapParent i]? l[c]? = false

/-- Auxiliary lemma for the correctness of [push_heap] /3 (Effects). -/
theorem HeapWithin_iff_Heap {lt : α → α → Bool} {n : Nat} {l : List α} (hn : n = l.length) :
    HeapWithin lt n l ↔ Heap lt l := by
  constructor
  · intro h i hi hpos
    have hh := h i hpos (hn ▸ hi)
    rw [lt?_get (Nat.lt_trans (heapParent_lt hpos) hi) hi] at hh
    exact hh
  · intro h j hpos hj
    have hh := h j (hn ▸ hj) hpos
    rw [lt?_get (Nat.lt_trans (heapParent_lt hpos) (hn ▸ hj)) (hn ▸ hj)]
    exact hh

/-! ### Index arithmetic of level-order heaps -/

theorem heapParent_left (i : Nat) : heapParent (2 * i + 1) = i := by
  unfold heapParent; omega

/-- Auxiliary lemma for the correctness of [push_heap] /3 (Effects). -/
theorem heapParent_right (i : Nat) : heapParent (2 * i + 2) = i := by
  unfold heapParent; omega

/-- A node with parent `i` is one of the two children of `i`. -/
theorem eq_child_of_heapParent {j i : Nat} (hj : 0 < j) (h : heapParent j = i) :
    j = 2 * i + 1 ∨ j = 2 * i + 2 := by
  unfold heapParent at h
  have hm := Nat.div_add_mod (j - 1) 2
  have h2 : (j - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [h] at hm
  omega

/-- Two distinct nodes with the same parent are the two children of that
parent. -/
theorem sibling_of_heapParent {s i : Nat} (hs : 0 < s) (hi : 0 < i) (hne : s ≠ i)
    (h : heapParent s = heapParent i) : s = 2 * heapParent i + 1 ∨ s = 2 * heapParent i + 2 := by
  have h1 := eq_child_of_heapParent hs h
  have h2 := eq_child_of_heapParent hi rfl
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- Swapping `i` and `j` leaves every other position unchanged. -/
theorem swapIdx_get?_ne (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (k : Nat) (hki : k ≠ i) (hkj : k ≠ j) : (swapIdx l i j hi hj)[k]? = l[k]? := by
  by_cases hk : k < l.length
  · exact swapIdx_get?_other l i j hi hj k hk hki hkj
  · rw [List.getElem?_eq_none_iff.2 (by rw [swapIdx_length]; omega), List.getElem?_eq_none_iff.2 (by omega)]

/-! ### The sift-up step -/

/-- One step of the sift-up at `i` (with parent `p`): when the element at `i`
is greater than its parent, swapping the two leaves every node except `p`
satisfying the heap condition, and the children of `p` dominated by the
element at `p`'s parent. -/
theorem siftUp_step (lt : α → α → Bool) (h : IsStrictWeakOrder lt) {n : Nat} {l : List α}
    {i : Nat} (hpos : 0 < i) (hin : i < n) (hlen : n ≤ l.length)
    (hA : HeapExcept lt n l i) (hC : ChildrenBelow lt n l i)
    (hlt : lt? lt l[heapParent i]? l[i]? = true) (p : Nat) (hp : p = heapParent i) (l' : List α)
    (hl' : l' = swapIdx l p i
        (Nat.le_trans (Nat.lt_trans (by rw [hp]; exact heapParent_lt hpos) hin) hlen)
        (Nat.le_trans hin hlen)) :
    HeapExcept lt n l' p ∧ ChildrenBelow lt n l' p := by
  have hp' : heapParent i = p := hp.symm
  rw [← hp] at hlt
  have hilen : i < l.length := Nat.le_trans hin hlen
  have hplen : p < l.length := by
    rw [hp]; exact Nat.le_trans (Nat.lt_trans (heapParent_lt hpos) hin) hlen
  have hpn : p < n := by rw [hp]; exact Nat.lt_trans (heapParent_lt hpos) hin
  have hplt : p < i := by rw [hp]; exact heapParent_lt hpos
  have h0 : heapParent 0 = 0 := by simp [heapParent]
  have hgpp : heapParent p ≠ i := by
    by_cases hp0 : p = 0
    · rw [hp0, h0]; exact (Nat.ne_of_gt hpos).symm
    · have hh := heapParent_lt (Nat.pos_of_ne_zero hp0)
      omega
  have h0 : heapParent 0 = 0 := by simp [heapParent]
  -- the values after the swap
  have hv_p : l'[p]? = l[i]? := by rw [hl']; exact swapIdx_get?_i l p i hplen hilen (by omega)
  have hv_i : l'[i]? = l[p]? := by rw [hl']; exact swapIdx_get?_j l p i hplen hilen (by omega)
  have hv_other : ∀ k, k ≠ p → k ≠ i → l'[k]? = l[k]? :=
    fun k hk1 hk2 => by rw [hl']; exact swapIdx_get?_ne l p i hplen hilen k hk1 hk2
  constructor
  · -- (A'): every node except p
    intro j hjpos hjn hjp
    by_cases hji : j = i
    · -- node i now holds the former parent
      subst hji
      rw [hp', hv_p, hv_i]
      exact lt?_asymm lt h hlt
    by_cases hpar : heapParent j = i
    · -- a child of i: dominated by the former parent (side condition)
      rw [hpar, hv_i, hv_other j (by omega) hji]
      have hh := hC j hpar hjn
      rw [hp'] at hh
      exact hh
    by_cases hparp : heapParent j = p
    · -- the sibling of i: dominated by the moving element
      have hs : j = 2 * p + 1 ∨ j = 2 * p + 2 := by
        have hs := sibling_of_heapParent hjpos hpos hji (by rw [hparp, hp'])
        rw [hp'] at hs
        exact hs
      have hv_s : l'[j]? = l[j]? := hv_other j (by rcases hs with h | h <;> omega) hji
      rw [hparp, hv_p, hv_s]
      -- heap at j in l: parent p dominates j; the moving element dominates p
      have hheap : lt? lt l[p]? l[j]? = false := by rw [← hparp]; exact hA j hjpos hjn hji
      have hv : l[p]? = some (l.get ⟨p, hplen⟩) := List.getElem?_eq_getElem hplen
      have hj : l[j]? = some (l.get ⟨j, Nat.le_trans hjn hlen⟩) := List.getElem?_eq_getElem _
      have hi : l[i]? = some (l.get ⟨i, hilen⟩) := List.getElem?_eq_getElem _
      rw [hv, hj] at hheap
      rw [hv, hi] at hlt
      rw [hi, hj]
      exact lt?_not_lt_of_lt lt h hlt hheap
    · -- untouched node
      rw [hv_other j hjp hji, hv_other (heapParent j) (by omega) (by omega)]
      exact hA j hjpos hjn hji
  · -- (I2'): the children of p are dominated by the parent of p
    intro c hc hn
    by_cases hc0 : c = 0
    · rw [hc0] at hc ⊢
      rw [h0] at hc
      rw [← hc, h0]
      cases hb : l'[0]? <;> simp only [lt?, hb]
      exact h.irrefl _
    · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
      by_cases hci : c = i
      · -- c = i holds the former parent; its grandparent dominates it
        rw [hci, hv_i]
        by_cases hp0 : p = 0
        · have hv0 : l'[heapParent p]? = l[i]? := by rw [hp0, h0, ← hp0]; exact hv_p
          rw [hv0]
          exact lt?_asymm lt h hlt
        · have hgp : heapParent p < p := heapParent_lt (Nat.pos_of_ne_zero hp0)
          rw [hv_other _ (fun h => absurd h (Nat.ne_of_lt hgp))
            (fun h => Nat.lt_irrefl p (by rw [h] at hgp; omega))]
          exact hA p (by omega) hpn (by omega)
      · -- the other child of p is untouched
        have hcp : c ≠ p := by
          intro h
          have hltc := heapParent_lt hcpos
          rw [h] at hltc hc
          omega
        rw [hv_other _ hcp hci]
        have hAc : lt? lt l[heapParent c]? l[c]? = false := hA c hcpos hn hci
        rw [hc] at hAc
        by_cases hp0 : p = 0
        · have hv0 : l'[heapParent p]? = l[i]? := by rw [hp0, h0, ← hp0]; exact hv_p
          rw [hv0]
          rw [hp0] at hAc hlt
          have hz : l[0]? = some (l.get ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) hilen⟩) :=
            List.getElem?_eq_getElem _
          have hi' : l[i]? = some (l.get ⟨i, hilen⟩) := List.getElem?_eq_getElem _
          have hcc : l[c]? = some (l.get ⟨c, Nat.le_trans hn hlen⟩) := List.getElem?_eq_getElem _
          rw [hz, hi'] at hlt
          rw [hz, hcc] at hAc
          rw [hi', hcc]
          exact lt?_not_lt_of_lt lt h hlt hAc
        · have hgp : heapParent p < p := heapParent_lt (Nat.pos_of_ne_zero hp0)
          have hg_ne_p : heapParent p ≠ p := by omega
          have hg_ne_i : heapParent p ≠ i := by omega
          rw [hv_other _ hg_ne_p hg_ne_i]
          have hAp : lt? lt l[heapParent p]? l[p]? = false := hA p (by omega) hpn (by omega)
          have hg : l[heapParent p]? = some (l.get ⟨heapParent p, Nat.lt_trans hgp hplen⟩) :=
            List.getElem?_eq_getElem _
          have hpp : l[p]? = some (l.get ⟨p, hplen⟩) := List.getElem?_eq_getElem hplen
          have hcc : l[c]? = some (l.get ⟨c, Nat.le_trans hn hlen⟩) := List.getElem?_eq_getElem _
          rw [hg, hpp] at hAp
          rw [hpp, hcc] at hAc
          rw [hg, hcc]
          exact lt?_le_trans lt h hAc hAp

/-! ### Correctness of the sift-up and of `push_heap` -/

/-- The sift-up of the element at `i` produces a heap on `[0, n)`, provided
that every other node satisfies the heap condition and the children of `i`
are dominated by the parent of `i`. -/
theorem siftUp_heapWithin (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (n : Nat) :
    ∀ (fuel : Nat) (l : List α) (i : Nat), i < n → n ≤ l.length → i ≤ fuel →
      HeapExcept lt n l i → ChildrenBelow lt n l i → HeapWithin lt n (siftUp lt l fuel i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l i hin _ hle hA _
    have : i = 0 := Nat.le_zero.mp hle
    subst this
    simp only [siftUp]
    exact fun j hjpos hjn => hA j hjpos hjn (by omega)
  | succ fuel ih =>
    intro l i hin hlen hle hA hC
    simp only [siftUp]
    split
    · rename_i hcond
      have hpos : 0 < i := hcond.1
      have hilen : i < l.length := Nat.le_trans hin hlen
      split
      · -- swap and continue from the parent
        rename_i hlt
        have hlt' : lt? lt l[heapParent i]? l[i]? = true := by
          rw [lt?_get (Nat.le_trans (Nat.lt_trans (heapParent_lt hpos) hin) hlen) hilen]
          exact hlt
        have step := siftUp_step lt h hpos hin hlen hA hC hlt' _ rfl _ rfl
        rcases step with ⟨hA', hC'⟩
        have hplt := heapParent_lt hpos
        refine ih _ _ (Nat.lt_trans hplt hin) ?_ (by omega) hA' hC'
        rw [swapIdx_length]; exact hlen
      · -- stop: the parent is not less than the element
        rename_i hstop
        have hstop' : lt? lt l[heapParent i]? l[i]? = false := by
          rw [lt?_get (Nat.le_trans (Nat.lt_trans (heapParent_lt hpos) hin) hlen) hilen]
          cases hb : lt (l.get ⟨heapParent i, _⟩) (l.get ⟨i, hilen⟩) with
          | true => exact absurd hb hstop
          | false => rfl
        intro j hjpos hjn
        by_cases hji : j = i
        · subst hji; exact hstop'
        · exact hA j hjpos hjn hji
    · -- out of range or at the root: nothing to do
      rename_i hcond
      by_cases hpos : 0 < i
      · exact absurd (And.intro hpos (Nat.le_trans hin hlen)) hcond
      · have : i = 0 := Nat.eq_zero_of_not_pos hpos
        subst this
        exact fun j hjpos hjn => hA j hjpos hjn (by omega)

/-- [push_heap] `/3` Effects: placing the value at `last - 1` into the heap
`[first, last - 1)` yields a heap on `[first, last)`. -/
theorem pushHeap_heap {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α)
    (hpre : Heap lt (l.take (l.length - 1))) : Heap lt (pushHeap lt l) := by
  unfold pushHeap
  split
  · rename_i hl; subst hl; exact fun i hi _ => absurd hi (by simp)
  · rename_i hne
    have hlen : 0 < l.length := by
      cases l with
      | nil => exact absurd rfl hne
      | cons => simp
    have hpre' : HeapWithin lt (l.length - 1) l := by
      intro j hjpos hjn
      rw [lt?_get (Nat.lt_trans (heapParent_lt hjpos) (by omega)) (by omega)]
      have hjn' : j < (l.take (l.length - 1)).length := by
        rw [List.length_take]; omega
      have hh := hpre j hjn' hjpos
      have hget : (l.take (l.length - 1)).get ⟨heapParent j, Nat.lt_trans (heapParent_lt hjpos) hjn'⟩ =
          l.get ⟨heapParent j, Nat.lt_trans (heapParent_lt hjpos) (by omega : j < l.length)⟩ := by
        simp [List.getElem_take]
      have hget2 : (l.take (l.length - 1)).get ⟨j, hjn'⟩ = l.get ⟨j, by omega⟩ := by
        simp [List.getElem_take]
      rw [hget, hget2] at hh
      exact hh
    have hA : HeapExcept lt l.length l (l.length - 1) := by
      intro j hjpos hjn _
      have : j < l.length - 1 := by omega
      exact hpre' j hjpos this
    have hC : ChildrenBelow lt l.length l (l.length - 1) := by
      intro c hc hn
      by_cases hc0 : c = 0
      · have h0 : heapParent 0 = 0 := by simp [heapParent]
        have hc' : l.length - 1 = 0 := by rw [← h0, ← hc0]; exact hc.symm
        rw [hc0, hc', h0]
        cases hb : l[0]? <;> simp only [lt?, hb]
        exact h.irrefl _
      · have hcc := eq_child_of_heapParent (j := c) (Nat.pos_of_ne_zero hc0) hc
        rcases hcc with h' | h' <;> omega
    have hw := siftUp_heapWithin lt h l.length (l.length - 1) l (l.length - 1) (by omega)
      (Nat.le_refl _) (Nat.le_refl _) hA hC
    have hw' : HeapWithin lt (siftUp lt l (l.length - 1) (l.length - 1)).length
        (siftUp lt l (l.length - 1) (l.length - 1)) := by
      intro j hjpos hjn
      rw [siftUp_length] at hjn
      exact hw j hjpos hjn
    exact (HeapWithin_iff_Heap rfl).1 hw'

/-- [push_heap] `/3` Effects, for the algorithm structure. -/
theorem pushHeapAlgorithm_heap {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α)
    (hpre : Heap lt (l.take (l.length - 1))) : Heap lt ((pushHeapAlgorithm lt).result l) :=
  pushHeap_heap h l hpre

end CppStd.Algorithms.Part05
