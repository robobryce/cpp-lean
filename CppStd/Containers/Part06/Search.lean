import CppStd.Containers.Part06.Model

/-!
# Binary search and comparison counts

The sequence operations are stated with linear scans (`lowerBound`), which
specify *what* is computed. This module gives the algorithm the draft assumes
(a binary search over the sorted elements), proves it computes the same
position, and counts the comparisons it makes: at most `⌊log₂ n⌋ + 1` for a
sequence of `n` elements ([map.access]/3, /8, /12, [map.modifiers]). With that,
the Complexity paragraphs are statements about a concrete cost, not about the
specification.
-/

namespace CppStd.Containers.Part06

/-! ### Monotonicity of `log₂` -/

theorem Nat.log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    rw [Nat.log2_def a, Nat.log2_def b]
    by_cases h2 : 2 ≤ a
    · have h2b : 2 ≤ b := Nat.le_trans h2 h
      rw [ite_eq_left h2, ite_eq_left h2b]
      exact Nat.succ_le_succ (ih (a / 2) (by omega) (Nat.div_le_div_right h))
    · rw [ite_eq_right h2]
      split
      · omega
      · exact Nat.zero_le _

/-! ### Binary search -/

variable {α : Type} {c : Compare α}

/-- Binary search for the lower bound of the probe `p` among the elements of
`l` with index in `[lo, hi)`: the smallest index in `[lo, hi]` whose element is
not less than the probe, assuming every element before `lo` is less than the
probe and `hi` is at most the lower bound. -/
def bsearch (p : Probe c) (l : List α) : Nat → Nat → Nat
  | lo, hi =>
    if lo ≥ hi then lo
    else
      match h : l[(lo + hi) / 2]? with
      | none => lo
      | some e => if p.less e then bsearch p l ((lo + hi) / 2 + 1) hi else bsearch p l lo ((lo + hi) / 2)
termination_by lo hi => hi - lo
decreasing_by all_goals omega

/-- The number of comparisons with the probe made by `bsearch`: one per step. -/
def bsearchCost (p : Probe c) (l : List α) : Nat → Nat → Nat
  | lo, hi =>
    if lo ≥ hi then 0
    else
      1 + match l[(lo + hi) / 2]? with
        | none => 0
        | some e => if p.less e then bsearchCost p l ((lo + hi) / 2 + 1) hi else bsearchCost p l lo ((lo + hi) / 2)
termination_by lo hi => hi - lo
decreasing_by all_goals omega

/-- An empty window costs nothing. -/
theorem bsearchCost_empty (p : Probe c) (l : List α) {lo hi : Nat} (h : hi ≤ lo) :
    bsearchCost p l lo hi = 0 := by
  unfold bsearchCost
  rw [ite_eq_left (by omega : lo ≥ hi)]

/-- The cost of a binary search over a window of `n` elements is at most
`⌊log₂ n⌋ + 1` comparisons: each step halves the window. -/
theorem bsearchCost_le (p : Probe c) (l : List α) :
    ∀ (n lo hi : Nat), hi - lo = n → hi ≤ l.length → bsearchCost p l lo hi ≤ n.log2 + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lo hi hn hlen
    unfold bsearchCost
    by_cases hge : lo ≥ hi
    · rw [ite_eq_left hge]
      have : n = 0 := by omega
      simp [this]
    · rw [ite_eq_right hge]
      have hlt : lo < hi := by omega
      cases hm : l[(lo + hi) / 2]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hm
        simp only
        omega
      | some e =>
        have hmid := (List.getElem?_eq_some_iff.mp hm).1
        simp only [hm]
        by_cases hless : p.less e
        · rw [ite_eq_left hless]
          have ih1 := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl (by omega)
          rw [Nat.log2_def n]
          by_cases h2 : 2 ≤ n
          · rw [ite_eq_left h2]
            have := Nat.log2_mono (a := hi - ((lo + hi) / 2 + 1)) (b := n / 2) (by omega)
            omega
          · -- n = 1: the window below the middle is empty
            have hn1 : hi - ((lo + hi) / 2 + 1) = 0 := by omega
            rw [ite_eq_right h2, bsearchCost_empty p l (by omega)]
            omega
        · rw [ite_eq_right hless]
          have ih2 := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl (by omega)
          rw [Nat.log2_def n]
          by_cases h2 : 2 ≤ n
          · rw [ite_eq_left h2]
            have := Nat.log2_mono (a := (lo + hi) / 2 - lo) (b := n / 2) (by omega)
            omega
          · have hn1 : (lo + hi) / 2 - lo = 0 := by omega
            rw [ite_eq_right h2, bsearchCost_empty p l (by omega)]
            omega

/-- The lower bound of a non-decreasing sequence: the index `lo` returned by
`bsearch` over `[lo, hi)` is the lower bound when the lower bound lies in
`[lo, hi]`. -/
theorem bsearch_eq_lowerBound_aux (p : Probe c) {l : List α} (h : NonDec c l) :
    ∀ (n lo hi : Nat), hi - lo = n → hi ≤ l.length → lo ≤ p.lowerBound l → p.lowerBound l ≤ hi →
      bsearch p l lo hi = p.lowerBound l := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lo hi hn hlen hlo hhi
    unfold bsearch
    by_cases hge : lo ≥ hi
    · have : lo = hi := by omega
      rw [ite_eq_left hge, this]
      exact Nat.le_antisymm (by rw [← this]; exact hlo) hhi
    · rw [ite_eq_right hge]
      have hlt : lo < hi := by omega
      cases hm : l[(lo + hi) / 2]? with
      | none =>
        have hnl := List.getElem?_eq_none_iff.mp hm
        have hmidlt : (lo + hi) / 2 < hi := by omega
        have hlt2 := Nat.lt_of_lt_of_le hmidlt hlen
        omega
      | some e =>
        have hmid := (List.getElem?_eq_some_iff.mp hm).1
        split
        · rename_i hscr
          exact absurd hscr (by simp)
        · rename_i e' hscr
          cases hless : p.less e' with
          | true =>
            simp only [reduceIte]
            -- the element at the middle is less than the probe, so the bound is after it
            have hlb : (lo + hi) / 2 < p.lowerBound l :=
              Nat.not_le.mp (fun hle => by
                have hlt' := p.lowerBound_le h _ e' (show l[(lo + hi) / 2]? = some e' from hm ▸ hscr) hle
                rw [hless] at hlt'
                exact absurd hlt' (by simp))
            exact ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl (by omega) hlb hhi
          | false =>
            rw [ite_eq_right (by simp)]
            have hlb : p.lowerBound l ≤ (lo + hi) / 2 :=
              Nat.not_lt.mp (fun hlt' => by
                have hlt2 := p.lt_lowerBound l _ e' (show l[(lo + hi) / 2]? = some e' from hm ▸ hscr) hlt'
                rw [hless] at hlt2
                exact absurd hlt2 (by simp))
            exact ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl (by omega) hlo hlb

/-- Binary search over the whole sequence computes the lower bound. -/
theorem bsearch_eq_lowerBound (p : Probe c) {l : List α} (h : NonDec c l) :
    bsearch p l 0 l.length = p.lowerBound l :=
  bsearch_eq_lowerBound_aux p h l.length 0 l.length rfl (Nat.le_refl _) (Nat.zero_le _)
    (p.lowerBound_le_length l)

/-- Binary search over the whole sequence makes at most `Complexity.logarithmic`
comparisons. -/
theorem bsearch_cost (p : Probe c) (l : List α) :
    bsearchCost p l 0 l.length ≤ Complexity.logarithmic.bound l.length 0 :=
  bsearchCost_le p l l.length 0 l.length rfl (Nat.le_refl _)

/-- Linear scan from the end: when the last element is less than the probe, the
lower bound is `length` ([map.cons]: inserting a sorted range at the end). -/
theorem lowerBound_eq_length_of_last_lt (p : Probe c) {l : List α} (h : NonDec c l) {e : α}
    (he : l[l.length - 1]? = some e) (hlt : p.less e = true) (hpos : 0 < l.length) :
    p.lowerBound l = l.length := by
  rcases Nat.lt_or_ge (p.lowerBound l) l.length with hlt' | hge
  · have hlt2 := p.lowerBound_le h (l.length - 1) e he (by omega)
    rw [hlt] at hlt2
    exact absurd hlt2 (by simp)
  · exact Nat.le_antisymm (p.lowerBound_le_length l) hge

end CppStd.Containers.Part06
