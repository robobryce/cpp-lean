import CppStd.Algorithms.Part05.Partitions

/-!
# Merge: [alg.merge], `merge`, `inplace_merge`
-/

namespace CppStd.Algorithms.Part05

open List

/-! ## `merge` -/

/-- The overloads of `merge`: `std` (with and without `comp`, each also
parallel) and `ranges` (iterator and range, each also parallel). -/
def mergeOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.std, false, false, true, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- [alg.merge] `/1`: the expression `E` is `bool(invoke(comp, invoke(proj2,
e2), invoke(proj1, e1)))`, the strict comparison of an element of the second
range with an element of the first one. -/
def MergeExpr (lt : α → α → Bool) (e₁ e₂ : α) : Bool := lt e₂ e₁

/-- [alg.merge] `/3` Effects: `e2` is copied before `e1` if and only if `E` is
`true`; the executable model is `List.merge` with the induced `le`, which
takes the head of the first range unless the head of the second range precedes
it, i.e. unless `E` holds. -/
def merge (lt : α → α → Bool) (l₁ l₂ : List α) : List α := List.merge l₁ l₂ (leOf lt)

theorem merge_eq (lt : α → α → Bool) (l₁ l₂ : List α) : merge lt l₁ l₂ = List.merge l₁ l₂ (leOf lt) :=
  rfl

/-- [alg.merge] `/3` Effects: the output contains the elements of both inputs. -/
theorem merge_perm (lt : α → α → Bool) (l₁ l₂ : List α) : merge lt l₁ l₂ ~ l₁ ++ l₂ :=
  List.merge_perm_append (leOf lt) (xs := l₁) (ys := l₂)

theorem merge_length (lt : α → α → Bool) (l₁ l₂ : List α) :
    (merge lt l₁ l₂).length = l₁.length + l₂.length := List.length_merge _ l₁ l₂

/-- [alg.merge] `/2` Expects: both input ranges are sorted with respect to
`comp` and `proj1` or `proj2`. -/
def MergeExpects (lt : α → α → Bool) (l₁ l₂ : List α) : Prop := Sorted lt l₁ ∧ Sorted lt l₂

/-- [alg.merge] `/3` Effects: the output is sorted. -/
theorem merge_sorted {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {l₁ l₂ : List α}
    (h₁ : Sorted lt l₁) (h₂ : Sorted lt l₂) : Sorted lt (merge lt l₁ l₂) :=
  sorted_of_pairwise_le
    (List.pairwise_merge (le := leOf lt) (leOf_trans_total h).1 (leOf_trans_total h).2 l₁ l₂
      (pairwise_le_of_sorted h₁) (pairwise_le_of_sorted h₂))

/-- [algorithm.stable] for `merge`, part 1: the elements of the first input
range keep their relative order in the output. -/
theorem sublist_merge_left (lt : α → α → Bool) : ∀ (l₁ l₂ : List α), l₁ <+ merge lt l₁ l₂
  | [], l₂ => by rw [merge_eq, List.nil_merge]; exact List.nil_sublist l₂
  | l₁, [] => by rw [merge_eq, List.merge_right]; exact Sublist.refl l₁
  | a :: l₁, b :: l₂ => by
    rw [merge_eq]
    simp only [List.merge]
    split
    · exact Sublist.cons_cons _ (show l₁ <+ _ from sublist_merge_left lt l₁ (b :: l₂))
    · exact Sublist.cons _ (show a :: l₁ <+ _ from sublist_merge_left lt (a :: l₁) l₂)

/-- [algorithm.stable] for `merge`, part 2: the elements of the second input
range keep their relative order in the output. -/
theorem sublist_merge_right (lt : α → α → Bool) : ∀ (l₁ l₂ : List α), l₂ <+ merge lt l₁ l₂
  | [], l₂ => by rw [merge_eq, List.nil_merge]; exact Sublist.refl l₂
  | l₁, [] => by rw [merge_eq, List.merge_right]; exact List.nil_sublist l₁
  | a :: l₁, b :: l₂ => by
    rw [merge_eq]
    simp only [List.merge]
    split
    · exact Sublist.cons _ (show b :: l₂ <+ _ from sublist_merge_right lt l₁ (b :: l₂))
    · exact Sublist.cons_cons _ (show l₂ <+ _ from sublist_merge_right lt (a :: l₁) l₂)

/-- [algorithm.stable] for `merge`: elements of an input range keep their
relative order. -/
theorem merge_stable (lt : α → α → Bool) (l₁ l₂ : List α) : Stable lt l₁ (merge lt l₁ l₂) := by
  intro a b hab _; exact hab.trans (sublist_merge_left lt l₁ l₂)

theorem merge_stable_right (lt : α → α → Bool) (l₁ l₂ : List α) : Stable lt l₂ (merge lt l₁ l₂) := by
  intro a b hab _; exact hab.trans (sublist_merge_right lt l₁ l₂)

/-! ### The number of elements taken from each input -/

/-- The number of elements taken from the first input among the first `n`
elements of the output; it mirrors the recursion of `merge`. -/
def mergeCount (lt : α → α → Bool) : List α → List α → Nat → Nat
  | [], _, _ => 0
  | a :: l₁, [], n => min n (l₁.length + 1)
  | a :: l₁, b :: l₂, 0 => 0
  | a :: l₁, b :: l₂, n + 1 =>
    if leOf lt a b then mergeCount lt l₁ (b :: l₂) n + 1 else mergeCount lt (a :: l₁) l₂ n


/-- The number of elements `e2` of `l₂` for which `E(e2, a)` holds. -/
abbrev exprCount (lt : α → α → Bool) (a : α) (l₂ : List α) : Nat :=
  (l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length

/-- `mergeCount` when the second range is empty: all (at most `n`) elements
come from the first range. -/
theorem mergeCount_nil_right (lt : α → α → Bool) : ∀ (l₁ : List α) (n : Nat),
    mergeCount lt l₁ [] n = min n l₁.length
  | [], n => by simp [mergeCount]
  | a :: l₁, n => by simp only [mergeCount, List.length_cons]

/-- [alg.merge] `/1`: `K` is the smallest integer in `[0, last1 − first1)` such
that for the element `e1` in position `first1 + K` there are at least `N − K`
elements `e2` in `[first2, last2)` for which `E` holds, and `last1 − first1`
if no such integer exists. -/
def mergeK (lt : α → α → Bool) : List α → List α → Nat → Nat
  | [], _, _ => 0
  | a :: l₁, l₂, n =>
    if n ≤ exprCount lt a l₂ then 0
    else mergeK lt l₁ l₂ (n - 1) + 1

/-- In a sorted second range whose head does not precede `a`, no element
precedes `a`. -/
theorem expr_none_of_head {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {a b : α} {l₂ : List α}
    (hs : Sorted lt (b :: l₂)) (hb : MergeExpr lt a b = false) :
    ∀ e₂ ∈ b :: l₂, MergeExpr lt a e₂ = false := by
  have hhead := (List.pairwise_cons.mp hs).1
  intro e₂ he₂
  cases hE : MergeExpr lt a e₂ with
  | false => rfl
  | true =>
    exfalso
    have hea : lt e₂ a = true := hE
    have hbe : lt e₂ b = false := by
      rcases List.mem_cons.mp he₂ with rfl | h'
      · exact h.irrefl _
      · exact hhead e₂ h'
    have : lt e₂ a = false := h.le_trans (by simpa [MergeExpr] using hb) hbe
    rw [this] at hea
    exact absurd hea (by simp)

theorem takeWhile_expr_nil {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {a b : α} {l₂ : List α}
    (hs : Sorted lt (b :: l₂)) (hb : MergeExpr lt a b = false) :
    (b :: l₂).takeWhile (fun e₂ => MergeExpr lt a e₂) = [] :=
  List.takeWhile_cons_of_neg (by
    have := expr_none_of_head h hs hb b (List.mem_cons_self)
    rw [this]; simp)


/-- The count of elements preceding `a` in a cons list whose head precedes `a`. -/
theorem exprCount_cons_of_pos {lt : α → α → Bool} {a b : α} {l₂ : List α}
    (h : MergeExpr lt a b = true) : exprCount lt a (b :: l₂) = exprCount lt a l₂ + 1 := by
  show (List.takeWhile _ _).length = _
  rw [List.takeWhile_cons_of_pos h]; rfl

/-- The count of elements preceding `a` in a cons list whose head does not
precede `a`: nothing precedes `a` (the second range is sorted). -/
theorem exprCount_cons_of_neg {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {a b : α}
    {l₂ : List α} (hs : Sorted lt (b :: l₂)) (hb : MergeExpr lt a b = false) :
    exprCount lt a (b :: l₂) = 0 := by
  show (List.takeWhile _ _).length = 0
  rw [takeWhile_expr_nil h hs hb]; rfl
/-- In a sorted first range, every element that precedes the head also
precedes every later element. -/
theorem expr_trans_tail {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {a : α} {l₁ : List α}
    (hs : Sorted lt (a :: l₁)) {e₂ : α} (hE : MergeExpr lt a e₂ = true) {x : α} (hx : x ∈ l₁) :
    MergeExpr lt x e₂ = true := by
  have hxa : lt x a = false := (List.pairwise_cons.mp hs).1 x hx
  exact h.lt_le_of_lt hE hxa

/-- [alg.merge] `/1`, helper: dropping a prefix all of whose elements precede
every element of the first range does not change `K` (the counts decrease by
the length of the prefix together with `N`). -/
theorem mergeK_drop_prefix (lt : α → α → Bool) : ∀ (l₁ L pre : List α) (m : Nat),
    (∀ e₂ ∈ pre, ∀ x ∈ l₁, MergeExpr lt x e₂ = true) → L = pre ++ L.drop pre.length →
    mergeK lt l₁ L m = mergeK lt l₁ (L.drop pre.length) (m - pre.length) := by
  intro l₁
  induction l₁ with
  | nil => intro L pre m _ _; simp [mergeK]
  | cons a l₁ ih =>
    intro L pre m hpre hsplit
    have hcount : exprCount lt a L = pre.length + exprCount lt a (L.drop pre.length) := by
      show (L.takeWhile _).length = _
      rw [hsplit,
        List.takeWhile_append_of_pos (p := fun e₂ => MergeExpr lt a e₂) (fun e₂ he₂ =>
          hpre e₂ he₂ a (List.mem_cons_self)), List.length_append,
        List.drop_left' rfl]
    simp only [mergeK, hcount]
    by_cases hm : m ≤ pre.length + exprCount lt a (L.drop pre.length)
    · rw [ite_eq_left hm, ite_eq_left (show m - pre.length ≤ exprCount lt a (L.drop pre.length) from by omega)]
    · rw [ite_eq_right hm, ite_eq_right (show ¬ m - pre.length ≤ exprCount lt a (L.drop pre.length) from by omega)]
      rw [ih L pre (m - 1) (fun e₂ he₂ x hx => hpre e₂ he₂ x (List.mem_cons_of_mem _ hx)) hsplit]
      rw [show m - 1 - pre.length = m - pre.length - 1 from by omega]

/-- [alg.merge] `/1`, helper: when the head of the second range precedes `a`,
the merge consumes the whole prefix of elements preceding `a` before `a`
itself. -/
theorem mergeCount_prefix (lt : α → α → Bool) : ∀ (c : Nat) (a : α) (l₁ : List α) (n : Nat)
    (L : List α), L = L.takeWhile (fun e₂ => MergeExpr lt a e₂) ++
      L.drop (L.takeWhile (fun e₂ => MergeExpr lt a e₂)).length →
    (L.takeWhile (fun e₂ => MergeExpr lt a e₂)).length = c →
    mergeCount lt (a :: l₁) L n = if n ≤ c then 0 else mergeCount lt l₁ (L.drop c) (n - c - 1) + 1 := by
  intro c
  induction c with
  | zero =>
    intro a l₁ n L hsplit hlen
    have hlen' : exprCount lt a L = 0 := hlen
    cases L with
    | nil =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [ite_eq_right (by omega)]
        simp only [mergeCount_nil_right, List.drop_zero, List.length_cons]
        omega
    | cons b L' =>
      have hb : ¬(MergeExpr lt a b = true) := by
        intro hcon
        have : exprCount lt a (b :: L') =
            (L'.takeWhile (fun e₂ => MergeExpr lt a e₂)).length + 1 := by
          show (List.takeWhile _ _).length = _
          rw [List.takeWhile_cons_of_pos hcon]; rfl
        rw [this] at hlen'; simp at hlen'
      have hb' : MergeExpr lt a b = false := (Bool.not_eq_true _).mp hb
      have hle : leOf lt a b = true := by
        have hb'' : lt b a = false := hb'
        simp [leOf, hb'']
      cases n with
      | zero => rfl
      | succ n =>
        rw [ite_eq_right (by omega)]
        simp only [mergeCount, hle, List.drop_zero, ite_true]
        congr 1
  | succ c ih =>
    intro a l₁ n L hsplit hlen
    cases L with
    | nil => simp [exprCount] at hlen
    | cons b L' =>
      have hb : MergeExpr lt a b = true := by
        cases hb : MergeExpr lt a b with
        | true => rfl
        | false =>
          have : exprCount lt a (b :: L') = 0 := by
            show (List.takeWhile _ _).length = 0
            rw [List.takeWhile_cons_of_neg (by rw [hb]; simp)]; rfl
          have hlen' : exprCount lt a (b :: L') = c + 1 := by exact hlen
          rw [this] at hlen'; simp at hlen' 
      have hle : leOf lt a b = false := by
        have hb'' : lt b a = true := hb
        simp [leOf, hb'']
      have hc : exprCount lt a L' = c := by
        have h : exprCount lt a (b :: L') = c + 1 := by exact hlen
        rw [exprCount_cons_of_pos hb] at h
        omega
      cases n with
      | zero => rfl
      | succ n =>
        simp only [mergeCount, hle, List.drop_succ_cons]
        rw [ite_eq_right (by simp)]
        rw [ih a l₁ n L' (takeWhile_prefix (fun e₂ => MergeExpr lt a e₂) L') hc]
        by_cases hn : n ≤ c
        · rw [ite_eq_left hn, ite_eq_left (by omega)]
        · rw [ite_eq_right hn, ite_eq_right (by omega)]
          rw [show n + 1 - (c + 1) - 1 = n - c - 1 from by omega]

/-- `K` when the second range is empty: all (at most `n`) elements come from
the first range. -/
theorem mergeK_nil_right (lt : α → α → Bool) : ∀ (l₁ : List α) (n : Nat),
    mergeK lt l₁ [] n = min n l₁.length
  | [], n => by simp [mergeK]
  | a :: l₁, n => by
    have hc : exprCount lt a [] = 0 := rfl
    simp only [mergeK, hc]
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, mergeK_nil_right lt l₁ n]
      simp only [List.length_cons]
      omega

/-- [alg.merge] `/1`: on sorted ranges, `K` as characterized in the draft
equals the number of elements of the first range among the first `N`
elements of the output. -/
theorem mergeCount_eq_mergeK (lt : α → α → Bool) (h : IsStrictWeakOrder lt) :
    ∀ (fuel : Nat) (l₁ l₂ : List α) (n : Nat),
    n + l₁.length + l₂.length ≤ fuel → Sorted lt l₁ → Sorted lt l₂ →
    mergeCount lt l₁ l₂ n = mergeK lt l₁ l₂ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ n hf _ _
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => cases n with | zero => rfl | succ n => simp at hf
      | cons b l₂ => simp at hf
    | cons a l₁ => simp at hf
  | succ fuel ih =>
    intro l₁ l₂ n hf hs₁ hs₂
    cases l₁ with
    | nil => simp [mergeCount, mergeK]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp only [mergeK_nil_right, mergeCount_nil_right]
      | cons b l₂ =>
        cases n with
        | zero => rfl
        | succ n =>
          by_cases hE : MergeExpr lt a b = true
          · have hle : leOf lt a b = false := by
              have hE' : lt b a = true := hE
              simp [leOf, hE']
            simp only [mergeCount, hle, mergeK, exprCount_cons_of_pos hE]
            rw [ite_eq_right (by simp)]
            by_cases hn : n ≤ exprCount lt a l₂
            · rw [ite_eq_left (Nat.succ_le_succ hn)]
              rw [mergeCount_prefix lt _ a l₁ n l₂
                (takeWhile_prefix (fun e₂ => MergeExpr lt a e₂) l₂) rfl, ite_eq_left hn]
            · rw [ite_eq_right (fun h => hn (Nat.le_of_succ_le_succ h))]
              have hpre : ∀ e₂ ∈ b :: l₂.takeWhile (fun e₂ => MergeExpr lt a e₂), ∀ x ∈ l₁,
                  MergeExpr lt x e₂ = true := by
                intro e₂ he₂ x hx
                rcases List.mem_cons.mp he₂ with rfl | he₂'
                · exact expr_trans_tail h hs₁ hE hx
                · exact expr_trans_tail h hs₁ (mem_takeWhile he₂') hx
              have htw : (b :: l₂).takeWhile (fun e₂ => MergeExpr lt a e₂) =
                  b :: l₂.takeWhile (fun e₂ => MergeExpr lt a e₂) := by
                rw [List.takeWhile_cons_of_pos hE]
              have hsplit : b :: l₂ = (b :: l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)) ++
                  (b :: l₂).drop (b :: l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length := by
                rw [← htw]
                exact takeWhile_prefix (fun e₂ => MergeExpr lt a e₂) (b :: l₂)
              rw [Nat.add_sub_cancel]
              rw [mergeK_drop_prefix lt l₁ (b :: l₂) (b :: l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)) n
                hpre hsplit]
              have hdrop : (b :: l₂).drop (b :: l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length =
                  l₂.drop (l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length := by
                have hlen : (b :: l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length =
                    (l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length + 1 := rfl
                rw [hlen, List.drop_succ_cons]
              rw [hdrop, mergeCount_prefix lt _ a l₁ n l₂
                (takeWhile_prefix (fun e₂ => MergeExpr lt a e₂) l₂) rfl, ite_eq_right hn]
              rw [ih l₁ (l₂.drop (l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length)
                (n - (l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length - 1)
                (by
                  have hn' : ¬ n ≤ (l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length := by exact hn
                  simp only [List.length_drop, List.length_cons] at hf ⊢
                  omega)
                ((List.pairwise_cons.mp hs₁).2)
                ((List.pairwise_cons.mp hs₂).2.sublist (List.drop_sublist _ _))]
              have hl : (b :: l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length =
                  (l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length + 1 := rfl
              rw [hl]
              rw [show n - (l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length - 1 =
                n - ((l₂.takeWhile (fun e₂ => MergeExpr lt a e₂)).length + 1) from by omega]
          · have hb' : MergeExpr lt a b = false := by
              cases hE' : MergeExpr lt a b with
              | false => rfl
              | true => exact absurd hE' hE
            have hle : leOf lt a b = true := by
              have hb'' : lt b a = false := hb'
              simp [leOf, hb'']
            simp only [mergeCount, hle, mergeK]
            rw [ite_eq_left trivial]
            rw [exprCount_cons_of_neg h hs₂ hb']
            rw [ite_eq_right (by omega), Nat.add_sub_cancel]
            have hf' : n + l₁.length + (b :: l₂).length ≤ fuel := by
              simp only [List.length_cons] at hf ⊢
              omega
            rw [ih l₁ (b :: l₂) n hf' (List.pairwise_cons.mp hs₁).2 hs₂]

/-- `mergeCount` never exceeds the number `n` of output elements. -/
theorem mergeCount_le (lt : α → α → Bool) : ∀ (l₁ l₂ : List α) (n : Nat), mergeCount lt l₁ l₂ n ≤ n
  | [], _, _ => by simp [mergeCount]
  | a :: l₁, [], n => by
    simp only [mergeCount]
    omega
  | a :: l₁, b :: l₂, 0 => Nat.zero_le _
  | a :: l₁, b :: l₂, n + 1 => by
    simp only [mergeCount]
    split
    · have := mergeCount_le lt l₁ (b :: l₂) n
      omega
    · have := mergeCount_le lt (a :: l₁) l₂ n
      omega

/-- Placing `a` (whose turn it is) first commutes with taking a prefix of
`b :: l₂`. -/
theorem merge_cons_left (lt : α → α → Bool) {a b : α} (h : leOf lt a b = true) (X : List α)
    (l₂ : List α) (m : Nat) :
    merge lt (a :: X) ((b :: l₂).take m) = a :: merge lt X ((b :: l₂).take m) := by
  cases m with
  | zero => simp only [List.take_zero, merge_eq, List.nil_merge, List.merge_right]
  | succ m =>
    rw [merge_eq, merge_eq, List.take_succ_cons]
    simp only [List.merge, h, ite_true]

/-- When `a` is preceded by `b` (or `a` is not taken at all), `b` comes first
in a merge with a prefix of `a :: X`. -/
theorem merge_cons_snd (lt : α → α → Bool) {a b : α} (hab : leOf lt a b = false) (X : List α)
    (l₂ : List α) (m : Nat) :
    merge lt ((a :: X).take m) (b :: l₂) = b :: merge lt ((a :: X).take m) l₂ := by
  cases m with
  | zero => simp only [List.take_zero, merge_eq, List.nil_merge, List.merge_right]
  | succ m =>
    rw [List.take_succ_cons, merge_eq, merge_eq]
    simp only [List.merge]
    rw [ite_eq_right (show ¬(leOf lt a b = true) from by rw [hab]; simp)]

/-- [alg.merge] `/3` Effects, bounded version: the first `N` elements of the
output are the merge of the first `K` elements of the first range and the
first `N − K` elements of the second range. -/
theorem merge_take_split (lt : α → α → Bool) : ∀ (l₁ l₂ : List α) (n : Nat),
    (merge lt l₁ l₂).take n =
      merge lt (l₁.take (mergeCount lt l₁ l₂ n)) (l₂.take (n - mergeCount lt l₁ l₂ n))
  | [], l₂, n => by
    simp only [merge_eq, List.nil_merge, mergeCount, List.take_zero, Nat.sub_zero]
  | a :: l₁, [], n => by
    simp only [merge_eq, List.merge_right, mergeCount, List.take_nil]
    by_cases h : n ≤ l₁.length + 1
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega : l₁.length + 1 ≤ n)]
      have h2 : (a :: l₁).take (l₁.length + 1) = a :: l₁ :=
        List.take_of_length_le (by rw [List.length_cons]; exact Nat.le_refl _)
      rw [h2]
      exact List.take_of_length_le (l := a :: l₁) (i := n) (by
        simp only [List.length_cons]; omega)
  | a :: l₁, b :: l₂, n => by
    cases n with
    | zero =>
      simp only [mergeCount, List.take_zero, Nat.sub_zero]
      rw [merge_eq, List.nil_merge]
    | succ n =>
      rw [merge_eq]
      simp only [List.merge]
      split
      · rename_i hle
        have hrec := merge_take_split lt l₁ (b :: l₂) n
        rw [merge_eq] at hrec
        have ht : (a :: List.merge l₁ (b :: l₂) (leOf lt)).take (n + 1) =
            a :: (List.merge l₁ (b :: l₂) (leOf lt)).take n := rfl
        rw [ht, hrec]
        simp only [mergeCount]
        rw [ite_eq_left hle]
        have hk := mergeCount_le lt l₁ (b :: l₂) n
        rw [List.take_succ_cons]
        rw [show n + 1 - (mergeCount lt l₁ (b :: l₂) n + 1) = n - mergeCount lt l₁ (b :: l₂) n from by omega]
        exact (merge_cons_left lt hle _ _ _).symm
      · rename_i hle
        have hrec := merge_take_split lt (a :: l₁) l₂ n
        rw [merge_eq] at hrec
        have ht : (b :: List.merge (a :: l₁) l₂ (leOf lt)).take (n + 1) =
            b :: (List.merge (a :: l₁) l₂ (leOf lt)).take n := rfl
        rw [ht, hrec]
        simp only [mergeCount]
        rw [ite_eq_right hle]
        have hk := mergeCount_le lt (a :: l₁) l₂ n
        have harg : n + 1 - mergeCount lt (a :: l₁) l₂ n = n - mergeCount lt (a :: l₁) l₂ n + 1 := by
          omega
        rw [harg, List.take_succ_cons]
        exact (merge_cons_snd lt ((Bool.not_eq_true _).mp hle) _ _ _).symm

/-- [alg.merge] `/1`: `N` is `(last1 − first1) + (last2 − first2)` for the
overloads with no `result_last`, and `min((last1 − first1) + (last2 − first2),
result_last − result)` otherwise. -/
def mergeN (lt : α → α → Bool) (l₁ l₂ : List α) (m : Option Nat) : Nat :=
  min (l₁.length + l₂.length) (m.getD (l₁.length + l₂.length))

/-- [alg.merge] `/4` Complexity: at most `N − 1` comparisons and applications
of each projection for the non-parallel overloads, `O(N)` for the parallel
overloads. -/
def mergeComplexity (o : Overload) : Complexity :=
  { comparisons := some (fun n => n), projections := some (fun n => n) }

/-- A merging algorithm: two input ranges and an optional bound on the
output range; returns the output together with `K` and `N`. -/
structure MergeAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- Preconditions on the input ranges. -/
  expects : Overload → StdRequirements α → List α → List α → Prop
  /-- The output range and the offsets `K` and `N`. -/
  result : List α → List α → Option Nat → List α × Nat × Nat
  /-- Complexity. -/
  complexity : Overload → Complexity

/-- The specification of `std::merge` / `ranges::merge`. -/
def mergeAlgorithm (lt : α → α → Bool) : MergeAlgorithm α :=
  { overloads := mergeOverloads
    expects := fun _ _ l₁ l₂ => MergeExpects lt l₁ l₂
    result := fun l₁ l₂ m =>
      let n := mergeN lt l₁ l₂ m
      ((merge lt l₁ l₂).take n, mergeCount lt l₁ l₂ n, n)
    complexity := mergeComplexity }

/-- [alg.merge] `/4` Returns, for the model: `result + N` (`std`) and
`{first1 + K, first2 + N − K, result + N}` (`ranges`), with `K` the number of
elements of the first range among the first `N` elements of the output and
the output the merge of the first `K` and `N − K` elements. -/
theorem mergeAlgorithm_spec (lt : α → α → Bool) (l₁ l₂ : List α) (m : Option Nat) :
    ((mergeAlgorithm lt).result l₁ l₂ m).2.2 = mergeN lt l₁ l₂ m ∧
      ((mergeAlgorithm lt).result l₁ l₂ m).1 =
        merge lt (l₁.take ((mergeAlgorithm lt).result l₁ l₂ m).2.1)
          (l₂.take (((mergeAlgorithm lt).result l₁ l₂ m).2.2 - ((mergeAlgorithm lt).result l₁ l₂ m).2.1)) := by
  simp only [mergeAlgorithm]
  exact ⟨trivial, merge_take_split lt l₁ l₂ _⟩

/-! ## `inplace_merge` -/

/-- The overloads of `inplace_merge`: `std` (with and without `comp`, each also
parallel) and `ranges` (iterator and range, each also parallel). -/
def inplaceMergeOverloads : List Overload := mergeOverloads

/-- [alg.merge] `inplace_merge` `/2` Expects: `[first, middle)` and
`[middle, last)` are sorted; for `std`, `BidirectionalIterator` meets the
ValueSwappable requirements and the type of `*first` meets the
MoveConstructible and MoveAssignable requirements. -/
def InplaceMergeExpects (o : Overload) (lt : α → α → Bool) (R : StdRequirements α) (l : List α)
    (m : Nat) : Prop :=
    Sorted lt (l.take m) ∧ Sorted lt (l.drop m) ∧
      (o.ns ≠ Namespace.std ∨ (R.valueSwappable ∧ R.moveConstructible ∧ R.moveAssignable))

/-- [alg.merge] `inplace_merge` `/3` Effects: merges the two consecutive
sorted ranges in place; the model merges the two halves. -/
def inplaceMerge (lt : α → α → Bool) (m : Nat) (l : List α) : List α :=
  merge lt (l.take m) (l.drop m)

/-- Singleton sublists from membership. -/
theorem singleton_sublist_of_mem {a : α} {l : List α} (h : a ∈ l) : [a] <+ l := by
  rcases List.mem_iff_append.mp h with ⟨s, t, rfl⟩
  exact List.Sublist.append (List.nil_sublist s) (List.Sublist.cons_cons a (List.nil_sublist t))

/-- `[a, b]` is a sublist of `l` exactly when `l` splits as `s ++ a :: t`
with `b ∈ t`: `a` occurs before `b`. -/
theorem sublist_pair_iff {α : Type} (a b : α) (l : List α) :
    [a, b] <+ l ↔ ∃ s t, l = s ++ a :: t ∧ b ∈ t := by
  induction l with
  | nil => simp
  | cons c l ih =>
    constructor
    · intro h
      cases h with
      | cons _ h =>
        rcases ih.mp h with ⟨s, t, rfl, hb⟩
        exact ⟨c :: s, t, rfl, hb⟩
      | cons_cons _ h =>
        exact ⟨[], l, rfl, List.Sublist.subset h (List.mem_cons_self (a := b))⟩
    · rintro ⟨s, t, hst, hb⟩
      cases s with
      | nil =>
        rw [List.nil_append] at hst
        cases hst
        exact List.Sublist.cons_cons _ (singleton_sublist_of_mem hb)
      | cons s' s =>
        rw [List.cons_append] at hst
        cases hst
        exact List.Sublist.cons _ (ih.mpr ⟨s, t, rfl, hb⟩)

/-- [algorithm.stable] for `merge`, part 3: an element `a` of the first range
precedes an equivalent element `b` of the second range in the output. -/
theorem merge_equiv_cross (lt : α → α → Bool) (h : IsStrictWeakOrder lt) :
    ∀ (fuel : Nat) (l₁ l₂ : List α) (a b : α), l₁.length + l₂.length ≤ fuel →
      Sorted lt l₁ → a ∈ l₁ → b ∈ l₂ → Equivalent lt a b → [a, b] <+ merge lt l₁ l₂ := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ a b hf
    cases l₁ <;> cases l₂ <;> simp_all
  | succ fuel ih =>
    intro l₁ l₂ a b hf hs ha hb hab
    cases l₁ with
    | nil => cases ha
    | cons a' l₁' =>
      cases l₂ with
      | nil => cases hb
      | cons b' l₂' =>
        have hf1 : l₁'.length + (l₂'.length + 1) ≤ fuel := by
          simp only [List.length_cons] at hf; omega
        have hf2 : (l₁'.length + 1) + l₂'.length ≤ fuel := by
          simp only [List.length_cons] at hf; omega
        have hs' : Sorted lt l₁' := (List.pairwise_cons.mp hs).2
        rw [merge_eq]
        simp only [List.merge]
        split
        · -- `a'` is taken first
          rcases List.mem_cons.mp ha with rfl | ha'
          · have hb' : b ∈ merge lt l₁' (b' :: l₂') :=
              (sublist_merge_right lt l₁' (b' :: l₂')).subset hb
            exact List.Sublist.cons_cons _ (singleton_sublist_of_mem hb')
          · exact List.Sublist.cons _ (ih l₁' (b' :: l₂') a b hf1 hs' ha' hb hab)
        · -- `b'` is taken first
          rename_i hle
          have hlt : lt b' a' = true := by
            have h' := (Bool.not_eq_true _).mp hle
            simp only [leOf] at h'
            simpa using h'
          rcases List.mem_cons.mp ha with rfl | ha'
          · have hb' : b ∈ l₂' := by
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact absurd hab.2 (by simp [hlt])
              · exact hb'
            exact List.Sublist.cons _ (ih (a :: l₁') l₂' a b hf2 hs (List.mem_cons_self (a := a)) hb' hab)
          · have hb' : b ∈ l₂' := by
              rcases List.mem_cons.mp hb with rfl | hb'
              · exfalso
                have hlt' : lt a a' = true :=
                  IsStrictWeakOrder.equiv_lt_right h ⟨hab.2, hab.1⟩ hlt
                rw [(List.pairwise_cons.mp hs).1 a ha'] at hlt'
                exact absurd hlt' (by simp)
              · exact hb'
            exact List.Sublist.cons _ (ih (a' :: l₁') l₂' a b hf2 hs (List.mem_cons_of_mem _ ha') hb' hab)

/-- The result is a permutation of the input. -/
theorem inplaceMerge_perm (lt : α → α → Bool) (m : Nat) (l : List α) : inplaceMerge lt m l ~ l := by
  rw [inplaceMerge]
  exact (merge_perm lt (l.take m) (l.drop m)).trans (by rw [List.take_append_drop])

/-- The result is sorted. -/
theorem inplaceMerge_sorted {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {m : Nat} {l : List α}
    (h₁ : Sorted lt (l.take m)) (h₂ : Sorted lt (l.drop m)) : Sorted lt (inplaceMerge lt m l) :=
  merge_sorted h h₁ h₂

/-- [algorithm.stable]: the result is stable. -/
theorem inplaceMerge_stable (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (m : Nat) (l : List α)
    (hs : Sorted lt l) : Stable lt l (inplaceMerge lt m l) := by
  have hsub : ∀ {l₁ l₂ : List α}, l₁ <+ l₂ → Sorted lt l₂ → Sorted lt l₁ := by
    intro l₁ l₂ h1 h2
    exact (h2 : Pairwise (fun a b => lt b a = false) l₂).sublist h1
  intro a b hab heq
  rcases sublist_pair_iff a b l |>.mp hab with ⟨s, t, rfl, hb⟩
  show [a, b] <+ merge lt ((s ++ a :: t).take m) ((s ++ a :: t).drop m)
  have htk : ∀ k, (s ++ a :: t).take (s.length + 1 + k) = s ++ a :: t.take k := by
    intro k
    rw [List.take_append, List.take_of_length_le (by omega : s.length ≤ s.length + 1 + k),
      show s.length + 1 + k - s.length = k + 1 from by omega, List.take_succ_cons]
  have hdk : ∀ k, (s ++ a :: t).drop (s.length + 1 + k) = t.drop k := by
    intro k
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega : s.length ≤ s.length + 1 + k),
      show s.length + 1 + k - s.length = k + 1 from by omega, List.drop_succ_cons, List.nil_append]
  by_cases hm : s.length + 1 ≤ m
  · -- `a` lies in the first half
    obtain ⟨k, hk⟩ : ∃ k, m = s.length + 1 + k := ⟨m - (s.length + 1), by omega⟩
    subst hk
    rw [htk, hdk]
    by_cases hbd : b ∈ t.drop k
    · -- `a` is in the first half and `b` in the second
      exact merge_equiv_cross lt h _ _ _ a b (Nat.le_refl _)
        (hsub (List.Sublist.append (List.Sublist.refl s) (List.Sublist.cons_cons _ (List.take_sublist k t))) hs)
        (List.mem_append_right _ (List.mem_cons_self (a := a))) hbd heq
    · -- both lie in the first half
      have hb' : b ∈ t.take k ++ t.drop k := by rw [List.take_append_drop]; exact hb
      have hbt : b ∈ t.take k := by
        rcases List.mem_append.mp hb' with h | h
        · exact h
        · exact absurd h hbd
      have hsubl : [a, b] <+ s ++ a :: t.take k :=
        List.Sublist.append (List.nil_sublist s) (List.Sublist.cons_cons _ (singleton_sublist_of_mem hbt))
      exact merge_stable lt _ _ a b hsubl heq
  · -- both lie in the second half
    have hm' : m ≤ s.length := by omega
    have hdrop : (s ++ a :: t).drop m = s.drop m ++ a :: t := by
      rw [List.drop_append, Nat.sub_eq_zero_of_le hm', List.drop_zero]
    rw [hdrop]
    have hsubl : [a, b] <+ s.drop m ++ a :: t :=
      List.Sublist.append (List.nil_sublist _) (List.Sublist.cons_cons _ (singleton_sublist_of_mem hb))
    exact merge_stable_right lt _ _ a b hsubl heq

/-- [alg.merge] `inplace_merge` `/5` Complexity: at most `N − 1` comparisons
if enough additional memory is available, otherwise `O(N log N)`; twice as
many projections as comparisons. -/
def inplaceMergeComplexity : Complexity :=
  { comparisons := some (fun n => n * Nat.log2 (n + 1)), projections := some (fun n => 2 * n * Nat.log2 (n + 1)) }

/-- The specification of `std::inplace_merge` / `ranges::inplace_merge`; the
`ranges` overloads return `last`. -/
def inplaceMergeAlgorithm (lt : α → α → Bool) : PartitionAlgorithm α :=
  { overloads := inplaceMergeOverloads
    expects := fun o R l => InplaceMergeExpects o lt R l (l.length / 2) -- the middle is a parameter
    effects := fun l l' => ∃ m : Nat, l' = inplaceMerge lt m l
    returns := fun o _ l' => if o.ns = Namespace.ranges then some l'.length else none
    complexity := fun _ => inplaceMergeComplexity }

end CppStd.Algorithms.Part05
