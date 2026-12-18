import CppStd.Algorithms.Part05.HeapCorrect

/-!
# Correctness of the sift-down, `pop_heap` and `make_heap`

The sift-down from node `i` (within a heap of size `n`) repairs the subtree
rooted at `i`: if every node whose parent lies strictly below `i` satisfies
the heap condition, then after the sift-down every node whose parent is `i`
or lies below `i` does. The proof is the standard argument: the element is
swapped with its larger in-range child while it is less than that child; the
swap preserves the heap condition of every node outside the subtree of the
child chosen, the sibling is dominated by the chosen child, and the chosen
child's children are dominated by its former value.
-/

namespace CppStd.Algorithms.Part05

/-! ### Properties of the chosen child -/

/-- The chosen child is one of the two children of `i` and dominates every
other in-range child of `i`. -/
theorem heapChild_spec {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {l : List α} {n i c : Nat}
    (hn : n ≤ l.length) (hc : heapChild lt l n i = some c) :
    (c = 2 * i + 1 ∨ c = 2 * i + 2) ∧
      ∀ s, 0 < s → heapParent s = i → s < n → lt? lt l[c]? l[s]? = false := by
  have hchild : ∀ s, 0 < s → heapParent s = i → s = 2 * i + 1 ∨ s = 2 * i + 2 :=
    fun s hs0 hs => eq_child_of_heapParent hs0 hs
  by_cases h2 : 2 * i + 2 < n
  · have ha : l[2 * i + 1]? = some (l.get ⟨2 * i + 1, Nat.le_trans (by omega) hn⟩) :=
      List.getElem?_eq_getElem _
    have hb : l[2 * i + 2]? = some (l.get ⟨2 * i + 2, Nat.le_trans h2 hn⟩) :=
      List.getElem?_eq_getElem _
    simp only [heapChild, h2, ite_eq_left, ha, hb] at hc
    rw [Option.some.injEq] at hc
    by_cases hlt : lt (l.get ⟨2 * i + 1, Nat.le_trans (by omega) hn⟩) (l.get ⟨2 * i + 2, Nat.le_trans h2 hn⟩) = true
    · rw [ite_eq_left hlt] at hc
      subst hc
      refine ⟨Or.inr rfl, ?_⟩
      intro s hs0 hs hsn
      rcases hchild s hs0 hs with h' | h'
      · subst h'
        rw [hb, ha]
        exact lt?_asymm lt h (by simp only [lt?, hlt])
      · subst h'
        rw [hb]
        simp only [lt?]
        exact h.irrefl _
    · rw [ite_eq_right hlt] at hc
      subst hc
      refine ⟨Or.inl rfl, ?_⟩
      intro s hs0 hs hsn
      rcases hchild s hs0 hs with h' | h'
      · subst h'
        rw [ha]
        simp only [lt?]
        exact h.irrefl _
      · subst h'
        rw [ha, hb]
        simp only [lt?]
        rw [Bool.not_eq_true] at hlt
        exact hlt
  · have h1 : 2 * i + 1 < n := by
      unfold heapChild at hc
      rw [ite_eq_right h2] at hc
      split at hc
      · assumption
      · simp at hc
    have ha : l[2 * i + 1]? = some (l.get ⟨2 * i + 1, Nat.le_trans h1 hn⟩) :=
      List.getElem?_eq_getElem _
    simp only [heapChild, ite_eq_right h2, ite_eq_left h1] at hc
    rw [Option.some.injEq] at hc
    subst hc
    refine ⟨Or.inl rfl, ?_⟩
    intro s hs0 hs hsn
    rcases hchild s hs0 hs with h' | h'
    · subst h'
      rw [ha]
      simp only [lt?]
      exact h.irrefl _
    · subst h'; omega

/-- The chosen child is one of the two children of `i`. -/
theorem heapChild_is_child {lt : α → α → Bool} {l : List α} {n i c : Nat}
    (hc : heapChild lt l n i = some c) : c = 2 * i + 1 ∨ c = 2 * i + 2 := by
  unfold heapChild at hc
  split at hc
  · split at hc
    · split at hc <;> simp_all
    · simp_all
  · split at hc
    · simp_all
    · simp at hc

/-- The nodes whose parent lies strictly below `i` satisfy the heap
condition. -/
def HeapBelow (lt : α → α → Bool) (n : Nat) (l : List α) (i : Nat) : Prop :=
  ∀ j, 0 < j → j < n → i < heapParent j → lt? lt l[heapParent j]? l[j]? = false

/-- The subtree rooted at `i` (every node whose parent is `i` or lies below
`i`) satisfies the heap condition. -/
def HeapSubtree (lt : α → α → Bool) (n : Nat) (l : List α) (i : Nat) : Prop :=
  ∀ j, 0 < j → j < n → i ≤ heapParent j → lt? lt l[heapParent j]? l[j]? = false

/-- Auxiliary lemma for the correctness of [pop_heap] /3 (Effects). -/
theorem HeapSubtree_zero {lt : α → α → Bool} {n : Nat} {l : List α} :
    HeapSubtree lt n l 0 ↔ HeapWithin lt n l := by
  constructor
  · intro h j hjpos hjn; exact h j hjpos hjn (Nat.zero_le _)
  · intro h j hjpos hjn _; exact h j hjpos hjn

/-! ### Equation lemmas for the sift-down -/

/-- One step of the sift-down when the element is swapped with its larger
child. -/
theorem siftDown_eq_swap {lt : α → α → Bool} {l : List α} {n i c : Nat} (hi : i < n)
    (hc : heapChild lt l n i = some c) (hcc : i < l.length ∧ c < l.length)
    (hlt : lt (l.get ⟨i, hcc.1⟩) (l.get ⟨c, hcc.2⟩) = true) (fuel : Nat) :
    siftDown lt n l (fuel + 1) i = siftDown lt n (swapIdx l i c hcc.1 hcc.2) fuel c := by
  simp only [siftDown, dite_eq_left hi]
  split
  case h_1 c' hc' =>
    have hcc' : c' = c := by rw [hc'] at hc; exact Option.some.inj hc
    subst hcc'
    rw [dite_eq_left hcc, ite_eq_left hlt]
  case h_2 hc' =>
    rw [hc'] at hc
    cases hc
/-- Auxiliary lemma for the correctness of [pop_heap] /3 (Effects). -/
theorem siftDown_eq_stop {lt : α → α → Bool} {l : List α} {n i c : Nat} (hi : i < n)
    (hc : heapChild lt l n i = some c) (hcc : i < l.length ∧ c < l.length)
    (hlt : ¬ lt (l.get ⟨i, hcc.1⟩) (l.get ⟨c, hcc.2⟩) = true) (fuel : Nat) :
    siftDown lt n l (fuel + 1) i = l := by
  simp only [siftDown, dite_eq_left hi]
  split
  case h_1 c' hc' =>
    have hcc' : c' = c := by rw [hc'] at hc; exact Option.some.inj hc
    subst hcc'
    rw [dite_eq_left hcc, ite_eq_right hlt]
  case h_2 => rfl
/-- Auxiliary lemma for the correctness of [pop_heap] /3 (Effects). -/
theorem siftDown_eq_none {lt : α → α → Bool} {l : List α} {n i : Nat} (hi : i < n)
    (hc : heapChild lt l n i = none) (fuel : Nat) : siftDown lt n l (fuel + 1) i = l := by
  simp only [siftDown, dite_eq_left hi]
  split
  case h_1 c' hc' =>
    rw [hc] at hc'
    cases hc'
  case h_2 => rfl
/-- Auxiliary lemma for the correctness of [pop_heap] /3 (Effects). -/
theorem siftDown_eq_out {lt : α → α → Bool} {l : List α} {n i : Nat} (hi : ¬ i < n)
    (fuel : Nat) : siftDown lt n l (fuel + 1) i = l := by
  simp only [siftDown, dite_eq_right hi]
/-- Auxiliary lemma for the correctness of [pop_heap] /3 (Effects). -/
theorem siftDown_eq_hfalse {lt : α → α → Bool} {l : List α} {n i c : Nat} (hi : i < n)
    (hc : heapChild lt l n i = some c) (hcc : ¬ (i < l.length ∧ c < l.length)) (fuel : Nat) :
    siftDown lt n l (fuel + 1) i = l := by
  simp only [siftDown, dite_eq_left hi]
  split
  case h_1 c' hc' =>
    have hcc' : c' = c := by rw [hc'] at hc; exact Option.some.inj hc
    subst hcc'
    rw [dite_eq_right hcc]
  case h_2 => rfl

/-! ### The positions touched by a sift-down -/

/-- `BelowRoot c k` holds when `k` is the root `c` itself or a descendant of
`c` (each step goes from a node to one of its children). -/
inductive BelowRoot (c : Nat) : Nat → Prop where
  | root : BelowRoot c c
  | step (k k' : Nat) : BelowRoot c k → heapParent k' = k → BelowRoot c k'

/-- Auxiliary lemma for the correctness of [pop_heap] /3 (Effects). -/
theorem heapParent_le_self (k : Nat) : heapParent k ≤ k := by
  by_cases hk : 3 ≤ k
  · exact Nat.le_of_lt (heapParent_lt (by omega))
  · have h0 : heapParent k = 0 := (heapParent_eq_zero_iff k).2 (by omega)
    rw [h0]
    exact Nat.zero_le _

/-- Auxiliary lemma for the correctness of [pop_heap] /3 (Effects). -/
theorem BelowRoot.le {c k : Nat} (h : BelowRoot c k) : c ≤ k := by
  induction h with
  | root => exact Nat.le_refl _
  | step k k' hb hp ih =>
    have hk' : k ≤ k' := by rw [← hp]; exact heapParent_le_self k'
    exact Nat.le_trans ih hk'

/-- A non-root node of a subtree is the child of a node of the subtree. -/
theorem BelowRoot.step_inv {c j : Nat} (h : BelowRoot c j) (hj : j ≠ c) :
    ∃ k, heapParent j = k ∧ BelowRoot c k := by
  cases h with
  | root => exact absurd rfl hj
  | step k k' hb hp => exact ⟨k, hp, hb⟩

/-- A subtree of a child of `i` is a subtree of `i`. -/
theorem BelowRoot.of_parent (i c : Nat) (hp : heapParent c = i) (k : Nat) (h : BelowRoot c k) :
    BelowRoot i k := by
  induction h with
  | root => exact BelowRoot.step (c := i) i c (BelowRoot.root (c := i)) hp
  | step k k' _ hp' ih => exact BelowRoot.step (c := i) k k' ih hp'

/-- A sift-down from `c` leaves every position outside the subtree rooted at
`c` unchanged. -/
theorem siftDown_get?_outside (lt : α → α → Bool) (n : Nat) :
    ∀ (fuel : Nat) (l : List α) (i k : Nat), ¬ BelowRoot i k →
      (siftDown lt n l fuel i)[k]? = l[k]? := by
  intro fuel
  induction fuel with
  | zero => intro l i k _; rfl
  | succ fuel ih =>
    intro l i k hk
    by_cases hi : i < n
    · cases hc : heapChild lt l n i with
      | none => rw [siftDown_eq_none hi hc]
      | some c =>
        have hpci : heapParent c = i := by
          cases heapChild_is_child hc with
          | inl h' => rw [h', heapParent_left]
          | inr h' => rw [h', heapParent_right]
        by_cases hcc : i < l.length ∧ c < l.length
        · by_cases hlt : lt (l.get ⟨i, hcc.1⟩) (l.get ⟨c, hcc.2⟩) = true
          · rw [siftDown_eq_swap hi hc hcc hlt]
            rw [ih (swapIdx l i c hcc.1 hcc.2) c k (fun hb => hk (BelowRoot.of_parent i c hpci k hb))]
            exact swapIdx_get?_ne l i c hcc.1 hcc.2 k (fun h => hk (h ▸ BelowRoot.root (c := i)))
              (fun h => hk (h ▸ BelowRoot.of_parent i c hpci c (BelowRoot.root (c := c))))
          · rw [siftDown_eq_stop hi hc hcc hlt]
        · rw [siftDown_eq_hfalse hi hc hcc]
    · rw [siftDown_eq_out hi]

/-- The sibling of the chosen child is outside the subtree rooted at the
chosen child. -/
theorem BelowRoot.not_sibling {i c s : Nat} (hsc : i < c) (hs : heapParent s = i)
    (hne : s ≠ c) : ¬ BelowRoot c s := by
  intro hb
  induction hb with
  | root => exact hne rfl
  | step k k' hb hp =>
    have hck : c ≤ k := hb.le
    rw [hs] at hp
    rw [← hp] at hck
    omega

/-- The final value at the root of a sift-down is either the original value or
the former value of the child it was first swapped with. -/
theorem siftDown_root_val (lt : α → α → Bool) (n : Nat) :
    ∀ (fuel : Nat) (l : List α) (i : Nat),
      (siftDown lt n l fuel i)[i]? = l[i]? ∨
        ∃ c, heapChild lt l n i = some c ∧ i < l.length ∧ c < l.length ∧
          (siftDown lt n l fuel i)[i]? = l[c]? := by
  intro fuel
  induction fuel with
  | zero => intro l i; exact Or.inl rfl
  | succ fuel ih =>
    intro l i
    by_cases hi : i < n
    · cases hc : heapChild lt l n i with
      | none => rw [siftDown_eq_none hi hc]; exact Or.inl rfl
      | some c =>
        by_cases hcc : i < l.length ∧ c < l.length
        · by_cases hlt : lt (l.get ⟨i, hcc.1⟩) (l.get ⟨c, hcc.2⟩) = true
          · rw [siftDown_eq_swap hi hc hcc hlt]
            refine Or.inr ⟨c, rfl, hcc.1, hcc.2, ?_⟩
            rw [siftDown_get?_outside lt n fuel _ _ i (fun hb => (Nat.not_le.2 (heapChild_gt lt l n i hc)) hb.le)]
            exact swapIdx_get?_i l i c hcc.1 hcc.2 (Nat.ne_of_lt (heapChild_gt lt l n i hc))
          · rw [siftDown_eq_stop hi hc hcc hlt]; exact Or.inl rfl
        · rw [siftDown_eq_hfalse hi hc hcc]; exact Or.inl rfl
    · rw [siftDown_eq_out hi]; exact Or.inl rfl

/-! ### Correctness of the sift-down -/

/-- The sift-down from `i` repairs the subtree rooted at `i`: if the nodes
whose parent lies strictly below `i` satisfy the heap condition, then after
the sift-down the whole subtree rooted at `i` does, provided the fuel is at
least the height of the subtree (`n ≤ 2 ^ fuel · (i + 1)` guarantees that the
sift reaches a leaf). -/
theorem siftDown_heapSubtree (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (n : Nat) :
    ∀ (fuel : Nat) (l : List α) (i : Nat), i < n → n ≤ l.length → n ≤ 2 ^ fuel * (i + 1) →
      HeapBelow lt n l i → HeapSubtree lt n (siftDown lt n l fuel i) i := by
  intro fuel
  induction fuel with
  | zero =>
    intro l i hin hlen hfuel hB
    have hleaf : ¬ 2 * i + 1 < n := by
      have h1 : 2 ^ 0 * (i + 1) = i + 1 := by simp
      rw [h1] at hfuel
      omega
    intro j hjpos hjn hpar
    rcases Nat.eq_or_lt_of_le hpar with hpi | hlt
    · rcases eq_child_of_heapParent hjpos hpi.symm with h' | h' <;> subst h' <;> omega
    · exact hB j hjpos hjn hlt
  | succ fuel ih =>
    intro l i hin hlen hfuel hB
    have hpci : ∀ c, heapChild lt l n i = some c → heapParent c = i := by
      intro c hc
      cases heapChild_is_child hc with
      | inl h' => rw [h', heapParent_left]
      | inr h' => rw [h', heapParent_right]
    by_cases hi : i < n
    · cases hc : heapChild lt l n i with
      | none =>
        -- no child in range: a leaf
        have hleaf := (heapChild_none_iff lt l n i).1 hc
        rw [siftDown_eq_none hi hc]
        intro j hjpos hjn hpar
        rcases Nat.eq_or_lt_of_le hpar with hpi | hpgt
        · rcases eq_child_of_heapParent hjpos hpi.symm with h' | h' <;> subst h' <;> omega
        · exact hB j hjpos hjn hpgt
      | some c =>
        have hspec := heapChild_spec h hlen hc
        rcases hspec with ⟨hce, hmax⟩
        have hilen : i < l.length := Nat.le_trans hin hlen
        have hclen : c < l.length := Nat.le_trans (heapChild_lt lt l n i hc) hlen
        have hcg : i < c := heapChild_gt lt l n i hc
        by_cases hcc : i < l.length ∧ c < l.length
        · by_cases hlt : lt (l.get ⟨i, hcc.1⟩) (l.get ⟨c, hcc.2⟩) = true
          · -- swap with the larger child and continue from it
            have hclt : lt? lt l[i]? l[c]? = true := by
              rw [lt?_get hilen hclen]; exact hlt
            have hv_i : (swapIdx l i c hilen hclen)[i]? = l[c]? := swapIdx_get?_i l i c hilen hclen (by omega)
            have hv_c : (swapIdx l i c hilen hclen)[c]? = l[i]? := swapIdx_get?_j l i c hilen hclen (by omega)
            have hv_other : ∀ k, k ≠ i → k ≠ c → (swapIdx l i c hilen hclen)[k]? = l[k]? :=
              fun k hk1 hk2 => swapIdx_get?_ne l i c hilen hclen k hk1 hk2
            rw [siftDown_eq_swap hi hc hcc hlt]
            -- the nodes strictly below c are untouched, so the recursion's precondition holds
            have hB' : HeapBelow lt n (swapIdx l i c hilen hclen) c := by
              intro j hjpos hjn hpar
              have hjp : heapParent j < j := heapParent_lt hjpos
              rw [hv_other j (by omega) (by omega), hv_other (heapParent j) (by omega) (by omega)]
              exact hB j hjpos hjn (by omega)
            have hfuel' : n ≤ 2 ^ fuel * (c + 1) := by
              have h1 : 2 * (i + 1) ≤ c + 1 := by
                rcases hce with h' | h' <;> omega
              have h2 := Nat.mul_le_mul_left (2 ^ fuel) h1
              rw [Nat.pow_succ] at hfuel
              have h3 : 2 ^ fuel * 2 * (i + 1) = 2 ^ fuel * (2 * (i + 1)) := by
                rw [Nat.mul_assoc]
              rw [h3] at hfuel
              exact Nat.le_trans hfuel h2
            have hrec := ih (swapIdx l i c hilen hclen) c (heapChild_lt lt l n i hc)
              (by rw [swapIdx_length]; exact hlen) hfuel' hB'
            intro j hjpos hjn hpar
            rcases Nat.eq_or_lt_of_le hpar with hpi | hpgt
            · -- a child of i: dominated by the former value of the chosen child
              rw [← hpi]
              have hRi : (siftDown lt n (swapIdx l i c hilen hclen) fuel c)[i]? = l[c]? := by
                rw [siftDown_get?_outside lt n fuel _ _ i (fun hb => (Nat.not_le.2 hcg) hb.le)]
                exact hv_i
              rw [hRi]
              by_cases hjc : j = c
              · -- the chosen child: its final value is its former value or that of
                -- one of its children, both dominated by the former value of c
                rw [hjc]
                have hroot := siftDown_root_val lt n fuel (swapIdx l i c hilen hclen) c
                rcases hroot with h' | ⟨c', hc', _, _, h'⟩
                · rw [h', hv_c]
                  rw [lt?_get hclen hilen]
                  exact h.asymm hlt
                · have hc'g := heapChild_gt lt (swapIdx l i c hilen hclen) n c hc'
                  have hc'l := heapChild_lt lt (swapIdx l i c hilen hclen) n c hc'
                  rw [h', hv_other c' (by omega) (by omega)]
                  have hc'c : heapParent c' = c := by
                    cases heapChild_is_child hc' with
                    | inl h'' => rw [h'', heapParent_left]
                    | inr h'' => rw [h'', heapParent_right]
                  have hBc' := hB c' (by omega) hc'l (by rw [hc'c]; omega)
                  rw [hc'c] at hBc'
                  exact hBc'
              · -- the sibling of the chosen child: untouched, dominated by the chosen child
                have hjp : heapParent j < j := heapParent_lt hjpos
                have hRj : (siftDown lt n (swapIdx l i c hilen hclen) fuel c)[j]? = l[j]? := by
                  rw [siftDown_get?_outside lt n fuel _ _ j (BelowRoot.not_sibling hcg hpi.symm hjc)]
                  exact hv_other j (by omega) hjc
                rw [hRj]
                exact hmax j hjpos hpi.symm hjn
            · -- deeper nodes: inside the subtree of c, or untouched
              by_cases hbc : BelowRoot c j
              · have hnej : j ≠ c := by
                  intro h'
                  rw [h'] at hpgt
                  rw [hpci c hc] at hpgt
                  exact absurd hpgt (by simp)
                rcases BelowRoot.step_inv hbc hnej with ⟨k, hk, hb⟩
                have hpc : c ≤ heapParent j := by rw [hk]; exact hb.le
                exact hrec j hjpos hjn hpc
              · rw [siftDown_get?_outside lt n fuel _ _ j hbc]
                have hjp : heapParent j < j := heapParent_lt hjpos
                have hbp : ¬ BelowRoot c (heapParent j) := fun hbb =>
                  hbc (BelowRoot.step (c := c) (heapParent j) j hbb rfl)
                rw [siftDown_get?_outside lt n fuel _ _ (heapParent j) hbp]
                rw [hv_other j (by intro h'; subst h'; omega)
                  (fun h' => hbc (by rw [← h']; exact BelowRoot.root (c := _)))]
                rw [hv_other (heapParent j) (by intro h'; rw [h'] at hpgt; omega)
                  (fun h' => hbp (by rw [← h']; exact BelowRoot.root (c := _)))]
                exact hB j hjpos hjn hpgt
          · -- stop: the element is not less than the chosen child
            rw [siftDown_eq_stop hi hc hcc hlt]
            have hclt : lt? lt l[i]? l[c]? = false := by
              rw [lt?_get hilen hclen]
              rw [Bool.not_eq_true] at hlt
              exact hlt
            intro j hjpos hjn hpar
            rcases Nat.eq_or_lt_of_le hpar with hpi | hpgt
            · rw [← hpi]
              by_cases hjc : j = c
              · rw [hjc]; exact hclt
              · have hmax' := hmax j hjpos hpi.symm hjn
                have hiv : l[i]? = some (l.get ⟨i, hilen⟩) := List.getElem?_eq_getElem _
                have hcv : l[c]? = some (l.get ⟨c, hclen⟩) := List.getElem?_eq_getElem _
                have hjv : l[j]? = some (l.get ⟨j, Nat.le_trans hjn hlen⟩) := List.getElem?_eq_getElem _
                rw [hiv, hcv] at hclt
                rw [hcv, hjv] at hmax'
                rw [hiv, hjv]
                exact lt?_le_trans lt h hmax' hclt
            · exact hB j hjpos hjn hpgt
        · -- the chosen child is out of range: impossible
          have hcl := heapChild_lt lt l n i hc
          by_cases hi' : i < l.length
          · have hcc' : ¬ c < l.length := fun hcc' => hcc ⟨hi', hcc'⟩
            omega
          · omega
    · omega

end CppStd.Algorithms.Part05
