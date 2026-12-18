import CppStd.Containers.Part06.Order

/-!
# Sorted sequences: the abstract state of the associative containers

An associative container ([associative.reqmts.general]/4, /5) keeps its
elements ordered by the comparison object. The abstract state of each of the
four container classes of this unit is a list of values together with such an
ordering invariant; the member functions are the algorithms of this module.
Positions (`iterator`s) are indices into the list; `end()` is the length.
-/

namespace CppStd.Containers.Part06

/-! ### Ordering invariants -/

/-- Elements strictly increasing: no two elements have equivalent keys. This is
the invariant of containers with *unique keys* ([associative.reqmts.general]/4:
"may contain at most one element for each key"). -/
def StrictSorted (c : Compare α) (l : List α) : Prop :=
  l.Pairwise (fun a b => c.lt a b = true)

/-- Elements non-decreasing: elements with equivalent keys are adjacent. This
is the invariant of containers with *equivalent keys*
([associative.reqmts.general]/4). -/
def NonDec (c : Compare α) (l : List α) : Prop :=
  l.Pairwise (fun a b => c.lt b a = false)

theorem StrictSorted.nondec {c : Compare α} {l : List α} (h : StrictSorted c l) : NonDec c l :=
  h.imp (fun hab => c.lt_not_lt hab)

/-- A non-decreasing sequence is strictly increasing exactly when no two
elements are equivalent. -/
theorem strictSorted_iff_nondec_no_equiv {c : Compare α} {l : List α} (h : NonDec c l) :
    StrictSorted c l ↔
      ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → ¬ c.Equiv l[i] l[j] := by
  constructor
  · intro hs i j hi hj hij hab
    have hlt := List.pairwise_iff_getElem.mp hs i j hi hj hij
    have h1 := hab.1
    rw [hlt] at h1
    exact absurd h1 (by decide)
  · intro hn
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    cases hl : c.lt l[i] l[j] with
    | true => rfl
    | false =>
      have hle : c.lt l[j] l[i] = false := List.pairwise_iff_getElem.mp h i j hi hj hij
      exact absurd (hn i j hi hj hij ⟨hl, hle⟩) id

/-! ### Bounds -/

namespace Probe

variable {α : Type} {c : Compare α} (p : Probe c)

/-- Position of the first element `e` with `!comp(e, x)` (the lower bound). -/
def lowerBound : List α → Nat
  | [] => 0
  | e :: l => if p.less e then lowerBound l + 1 else 0

/-- Position of the first element `e` with `comp(x, e)` (the upper bound). -/
def upperBound : List α → Nat
  | [] => 0
  | e :: l => if p.greater e then 0 else upperBound l + 1

theorem lowerBound_cons_lt (e : α) (l : List α) (h : p.less e = true) :
    p.lowerBound (e :: l) = p.lowerBound l + 1 := by simp [lowerBound, h]

theorem lowerBound_cons_ge (e : α) (l : List α) (h : p.less e = false) :
    p.lowerBound (e :: l) = 0 := by simp [lowerBound, h]

theorem upperBound_cons_gt (e : α) (l : List α) (h : p.greater e = true) :
    p.upperBound (e :: l) = 0 := by simp [upperBound, h]

theorem upperBound_cons_le (e : α) (l : List α) (h : p.greater e = false) :
    p.upperBound (e :: l) = p.upperBound l + 1 := by simp [upperBound, h]

/-- Dual of `not_both`: `x < e` excludes `e < x`. -/
theorem not_both' (e : α) (h : p.greater e = true) : p.less e = false := by
  cases hl : p.less e with
  | false => rfl
  | true => rw [p.not_both e hl] at h; exact absurd h (by simp)

theorem lowerBound_le_length : ∀ l : List α, p.lowerBound l ≤ l.length := by
  intro l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e l ih =>
    cases hl : p.less e
    · rw [p.lowerBound_cons_ge e l hl]; omega
    · rw [p.lowerBound_cons_lt e l hl]; simp only [List.length_cons]; omega

theorem upperBound_le_length : ∀ l : List α, p.upperBound l ≤ l.length := by
  intro l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e l ih =>
    cases hg : p.greater e
    · rw [p.upperBound_cons_le e l hg]; simp only [List.length_cons]; omega
    · rw [p.upperBound_cons_gt e l hg]; simp only [List.length_cons]; omega

/-- Everything before the lower bound is less than the probe. -/
theorem lt_lowerBound : ∀ (l : List α) (i : Nat) (e : α), l[i]? = some e →
    i < p.lowerBound l → p.less e = true := by
  intro l
  induction l with
  | nil => intro i e _ hi; simp [lowerBound] at hi
  | cons e l ih =>
    intro i f hf hi
    cases hl : p.less e
    · rw [p.lowerBound_cons_ge e l hl] at hi
      exact absurd hi (by omega)
    · rw [p.lowerBound_cons_lt e l hl] at hi
      cases i with
      | zero => rw [List.getElem?_cons_zero] at hf; cases hf; exact hl
      | succ i =>
        rw [List.getElem?_cons_succ] at hf
        exact ih i f hf (by omega)

/-- Everything before the upper bound is not greater than the probe. -/
theorem lt_upperBound : ∀ (l : List α) (i : Nat) (e : α), l[i]? = some e →
    i < p.upperBound l → p.greater e = false := by
  intro l
  induction l with
  | nil => intro i e _ hi; simp [upperBound] at hi
  | cons e l ih =>
    intro i f hf hi
    cases hg : p.greater e
    · rw [p.upperBound_cons_le e l hg] at hi
      cases i with
      | zero => rw [List.getElem?_cons_zero] at hf; cases hf; exact hg
      | succ i =>
        rw [List.getElem?_cons_succ] at hf
        exact ih i f hf (by omega)
    · rw [p.upperBound_cons_gt e l hg] at hi
      exact absurd hi (by omega)

/-- Everything from the lower bound on is not less than the probe, in a
non-decreasing sequence. -/
theorem lowerBound_le : ∀ {l : List α}, NonDec c l → ∀ (i : Nat) (e : α), l[i]? = some e →
    p.lowerBound l ≤ i → p.less e = false := by
  intro l
  induction l with
  | nil => intro _ i e hf _; simp at hf
  | cons e l ih =>
    intro hs i f hf hi
    cases hl : p.less e
    · rw [p.lowerBound_cons_ge e l hl] at hi
      cases i with
      | zero => rw [List.getElem?_cons_zero] at hf; cases hf; exact hl
      | succ i =>
        rw [List.getElem?_cons_succ] at hf
        have hmem : f ∈ l := by
          obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hf
          rw [← he]
          exact List.getElem_mem h
        have hle : c.lt f e = false := List.rel_of_pairwise_cons hs hmem
        have hmono := p.less_mono e f hle
        cases hlf : p.less f with
        | false => rfl
        | true => rw [hlf] at hmono; rw [hl] at hmono; exact absurd hmono (by decide)
    · rw [p.lowerBound_cons_lt e l hl] at hi
      cases i with
      | zero => omega
      | succ i =>
        rw [List.getElem?_cons_succ] at hf
        have hnd : NonDec c l := List.Pairwise.of_cons hs
        exact ih hnd i f hf (by omega)

/-- Everything from the upper bound on is greater than the probe, in a
non-decreasing sequence. -/
theorem upperBound_le : ∀ {l : List α}, NonDec c l → ∀ (i : Nat) (e : α), l[i]? = some e →
    p.upperBound l ≤ i → p.greater e = true := by
  intro l
  induction l with
  | nil => intro _ i e hf _; simp at hf
  | cons e l ih =>
    intro hs i f hf hi
    cases hg : p.greater e
    · rw [p.upperBound_cons_le e l hg] at hi
      cases i with
      | zero => omega
      | succ i =>
        rw [List.getElem?_cons_succ] at hf
        have hnd : NonDec c l := List.Pairwise.of_cons hs
        exact ih hnd i f hf (by omega)
    · rw [p.upperBound_cons_gt e l hg] at hi
      cases i with
      | zero => rw [List.getElem?_cons_zero] at hf; cases hf; exact hg
      | succ i =>
        rw [List.getElem?_cons_succ] at hf
        have hmem : f ∈ l := by
          obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hf
          rw [← he]
          exact List.getElem_mem h
        exact p.greater_mono e f (List.rel_of_pairwise_cons hs hmem) hg

/-- The lower bound does not exceed the upper bound. -/
theorem upperBound_eq_zero_iff : ∀ l : List α,
    p.upperBound l = 0 ↔ ∀ e l', l = e :: l' → p.greater e = true := by
  intro l
  cases l with
  | nil => exact ⟨fun _ _ l' h => absurd h (by simp), fun _ => rfl⟩
  | cons e l =>
    cases hg : p.greater e
    · rw [p.upperBound_cons_le e l hg]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        have := h e l rfl
        rw [this] at hg
        exact absurd hg (by simp)
    · simp only [p.upperBound_cons_gt e l hg]
      constructor
      · intro _ e' l' h; cases h; exact hg
      · intro _; trivial

theorem lowerBound_le_upperBound : ∀ l : List α, p.lowerBound l ≤ p.upperBound l := by
  intro l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e l ih =>
    cases hl : p.less e
    · rw [p.lowerBound_cons_ge e l hl]; omega
    · rw [p.lowerBound_cons_lt e l hl, p.upperBound_cons_le e l (p.not_both e hl)]
      omega

/-- In a strictly increasing sequence at most one element is equivalent to the
probe, so the upper bound is at most one past the lower bound. -/
theorem upperBound_le_lowerBound_add_one : ∀ {l : List α}, StrictSorted c l →
    p.upperBound l ≤ p.lowerBound l + 1 := by
  intro l
  induction l with
  | nil => intro _; simp [lowerBound, upperBound]
  | cons e l ih =>
    intro hs
    cases hl : p.less e
    · rw [p.lowerBound_cons_ge e l hl]
      cases hg : p.greater e
      · rw [p.upperBound_cons_le e l hg]
        have hzero : p.upperBound l = 0 := by
          rw [p.upperBound_eq_zero_iff]
          intro f l' hmem
          have hfin : f ∈ l := by rw [hmem]; exact List.mem_cons_self
          exact p.middle_lt e f hl hg (List.rel_of_pairwise_cons hs hfin)
        omega
      · rw [p.upperBound_cons_gt e l hg]; omega
    · rw [p.lowerBound_cons_lt e l hl, p.upperBound_cons_le e l (p.not_both e hl)]
      have := ih (List.Pairwise.of_cons hs)
      omega

end Probe

/-! ### Find, count, contains -/

/-- Position of an element equivalent to the probe, or `end()`. -/
def Probe.find {α : Type} {c : Compare α} (p : Probe c) (l : List α) : Nat :=
  match l[p.lowerBound l]? with
  | some e => if p.greater e then l.length else p.lowerBound l
  | none => l.length

/-- `a.contains(x)`. -/
def Probe.contains {α : Type} {c : Compare α} (p : Probe c) (l : List α) : Bool :=
  decide (p.find l < l.length)

/-- `a.count(x)`: the number of elements equivalent to the probe. -/
def Probe.count {α : Type} {c : Compare α} (p : Probe c) (l : List α) : Nat :=
  p.upperBound l - p.lowerBound l

theorem Probe.find_le_length {α : Type} {c : Compare α} (p : Probe c) (l : List α) :
    p.find l ≤ l.length := by
  unfold Probe.find
  split
  · split
    · exact Nat.le_refl _
    · exact p.lowerBound_le_length l
  · exact Nat.le_refl _

/-- `find` never points before the lower bound. -/
theorem Probe.find_ge_lowerBound {α : Type} {c : Compare α} (p : Probe c) (l : List α) :
    p.lowerBound l ≤ p.find l := by
  unfold Probe.find
  split
  · split
    · exact p.lowerBound_le_length l
    · exact Nat.le_refl _
  · exact p.lowerBound_le_length l

theorem Probe.find_of_none {α : Type} {c : Compare α} {p : Probe c} {l : List α}
    (h : l[p.lowerBound l]? = none) : p.find l = l.length := by
  unfold Probe.find; rw [h]

theorem Probe.find_of_greater {α : Type} {c : Compare α} {p : Probe c} {l : List α} {e : α}
    (h : l[p.lowerBound l]? = some e) (hg : p.greater e = true) : p.find l = l.length := by
  unfold Probe.find; simp only [h, hg, ite_true]

theorem Probe.find_of_equiv {α : Type} {c : Compare α} {p : Probe c} {l : List α} {e : α}
    (h : l[p.lowerBound l]? = some e) (hg : p.greater e = false) :
    p.find l = p.lowerBound l := by
  unfold Probe.find; simp only [h, hg, Bool.false_eq_true, ite_false]

/-- If `find` finds an element, it points at the lower bound. -/
theorem Probe.find_eq_lowerBound_of_lt {α : Type} {c : Compare α} {p : Probe c} {l : List α}
    (hf : p.find l < l.length) : p.find l = p.lowerBound l := by
  cases hl : l[p.lowerBound l]? with
  | none => rw [p.find_of_none hl] at hf; omega
  | some e =>
    cases hg : p.greater e
    · rw [p.find_of_equiv hl hg]
    · rw [p.find_of_greater hl hg] at hf; omega

/-- If `find` finds an element, every element before it is not greater than the
probe. -/
theorem Probe.lt_upperBound_of_find {α : Type} {c : Compare α} {p : Probe c} {l : List α}
    {i : Nat} {e : α} (hf : p.find l < l.length) (hi : i < p.find l) (he : l[i]? = some e) :
    p.greater e = false :=
  p.not_both e (p.lt_lowerBound l i e he (p.find_eq_lowerBound_of_lt hf ▸ hi))

/-- `find(x) != end()` exactly when some element is equivalent to `x`. -/
theorem Probe.find_lt_length_iff {α : Type} {c : Compare α} {p : Probe c} {l : List α}
    (h : NonDec c l) : p.find l < l.length ↔ 0 < p.count l := by
  constructor
  · intro hf
    have hlt : p.lowerBound l < p.upperBound l := by
      by_cases hn : p.upperBound l ≤ p.lowerBound l
      · exfalso
        -- the element at the lower bound is greater (or absent), so find returned end()
        cases hl : l[p.lowerBound l]? with
        | none => rw [p.find_of_none hl] at hf; omega
        | some e =>
          rw [p.find_of_greater hl (p.upperBound_le h (p.lowerBound l) e hl hn)] at hf
          omega
      · omega
    show 0 < p.upperBound l - p.lowerBound l
    omega
  · intro hc
    rw [Probe.count] at hc
    have hlt : p.lowerBound l < p.upperBound l := by omega
    have hlen : p.lowerBound l < l.length := Nat.lt_of_lt_of_le hlt (p.upperBound_le_length l)
    cases hl : l[p.lowerBound l]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hl) (by omega)
    | some e =>
      rw [p.find_of_equiv hl (p.lt_upperBound l (p.lowerBound l) e hl hlt)]
      exact hlen

/-- In a container with unique keys, `count` is 0 or 1. -/
theorem Probe.count_le_one {α : Type} {c : Compare α} {p : Probe c} {l : List α}
    (h : StrictSorted c l) : p.count l ≤ 1 := by
  have h1 := p.lowerBound_le_upperBound l
  have h2 := p.upperBound_le_lowerBound_add_one h
  show p.upperBound l - p.lowerBound l ≤ 1
  omega

/-- If `find` does not return `end()`, it points to an element equivalent to the
probe. -/
theorem Probe.find_equiv {α : Type} {c : Compare α} {p : Probe c} {l : List α} {e : α}
    (h : NonDec c l) (hf : p.find l < l.length) (he : l[p.find l]? = some e) :
    p.less e = false ∧ p.greater e = false := by
  have heq : p.find l = p.lowerBound l := p.find_eq_lowerBound_of_lt hf
  rw [heq] at he
  have hlt : p.lowerBound l < p.upperBound l := by
    have hc := (p.find_lt_length_iff h).mp hf
    rw [Probe.count] at hc
    omega
  exact ⟨p.lowerBound_le h _ e he (Nat.le_refl _), p.lt_upperBound l _ e he hlt⟩

/-- `contains` is `find != end()`. -/
theorem Probe.contains_iff_find {α : Type} {c : Compare α} (p : Probe c) (l : List α) :
    p.contains l = true ↔ p.find l < l.length := by
  unfold Probe.contains; exact decide_eq_true_iff

/-- `contains` is `0 < count`. -/
theorem Probe.contains_iff_count {α : Type} {c : Compare α} {p : Probe c} {l : List α}
    (h : NonDec c l) : p.contains l = true ↔ 0 < p.count l :=
  (p.contains_iff_find l).trans (p.find_lt_length_iff h)

/-- In a strictly sorted sequence, the element equivalent to the probe (if
any) is the one `find` selects: `find` yields its index. -/
theorem Probe.find_of_mem {α : Type} {c : Compare α} {p : Probe c} {l : List α} {i : Nat} {e : α}
    (h : StrictSorted c l) (he : l[i]? = some e) (hl : p.less e = false)
    (hg : p.greater e = false) : p.find l = i := by
  have hlb : p.lowerBound l ≤ i :=
    Nat.not_lt.mp (fun hlt => by rw [p.lt_lowerBound l i e he hlt] at hl; exact absurd hl (by decide))
  have hub : i < p.upperBound l :=
    Nat.not_le.mp (fun hge => by rw [p.upperBound_le h.nondec i e he hge] at hg; exact absurd hg (by decide))
  have hcount : 0 < p.count l := by unfold Probe.count; omega
  have hf : p.find l < l.length := (p.find_lt_length_iff h.nondec).mpr hcount
  rw [p.find_eq_lowerBound_of_lt hf]
  have h1 := p.upperBound_le_lowerBound_add_one h
  omega

end CppStd.Containers.Part06

