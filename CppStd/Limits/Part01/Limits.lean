import CppStd.Limits.Part01.Table

/-!
# [implimits]/1 — implementations exhibiting limitations

"Implementations can exhibit limitations for various quantities." An
implementation's limitations are a parameter: for each quantity of the list,
the largest value it supports, or no limitation at all. The bracketed number
is a *potential* minimum: the annex is informative and attaches no
conformance consequence ([intro.compliance]) to a limitation of any size, so
the parameter carries no constraint field; satisfying the potential minimum is
a separate predicate.
-/

namespace CppStd.Limits.Part01

/-- The limitation an implementation exhibits for one quantity: `some k` is
the largest supported value, `none` means no limitation. -/
abbrev Limit := Option Nat

namespace Limit

/-- Ordering of limitations by strength: `a ≤ b` if everything `a` supports
is supported by `b` (`none`, no limitation, is the greatest). -/
def le : Limit → Limit → Bool
  | some a, some b => a ≤ b
  | _, none => true
  | none, some _ => false

theorem le_refl (a : Limit) : Limit.le a a = true := by
  cases a <;> simp [le]

theorem le_trans {a b c : Limit} (h₁ : Limit.le a b = true) (h₂ : Limit.le b c = true) :
    Limit.le a c = true := by
  cases a with
  | none => cases b with
    | none => cases c <;> simp [le] at h₂ ⊢
    | some b => simp [le] at h₁
  | some a => cases b with
    | none => cases c with
      | none => simp [le]
      | some c => simp [le] at h₂
    | some b => cases c with
      | none => simp [le]
      | some c =>
        simp only [le, decide_eq_true_eq] at h₁ h₂ ⊢
        exact Nat.le_trans h₁ h₂

/-- No limitation is above every limitation. -/
theorem le_none (a : Limit) : Limit.le a none = true := by
  cases a <;> simp [le]

/-- A limitation admits the value `n`: always if `none`, otherwise if `n`
is at most the limitation. -/
def supports : Limit → Nat → Prop
  | none, _ => True
  | some k, n => n ≤ k

/-- Everything a weaker limitation admits is admitted by a stronger one. -/
theorem supports_mono {a b : Limit} (n : Nat) (h : Limit.le a b = true)
    (ha : a.supports n) : b.supports n := by
  cases a <;> cases b <;> simp_all [supports, le]
  exact Nat.le_trans ha h

end Limit

/-- The limitations an implementation exhibits for the quantities of
[implimits]/1: for each quantity the largest value it supports (`some k`) or
no limitation (`none`). -/
structure ImplementationLimits where
  /-- The limitation for each quantity; `none` if the implementation exhibits
  none. -/
  limit : Quantity → Limit

namespace ImplementationLimits

/-- The implementation supports a program that exhibits value `n` of
quantity `q`: no limitation, or `n` is at most the limitation. -/
def Supports (L : ImplementationLimits) (q : Quantity) (n : Nat) : Prop :=
  (L.limit q).supports n

/-- The program exceeds the implementation's limitation for `q`. -/
def Exceeds (L : ImplementationLimits) (q : Quantity) (n : Nat) : Prop :=
  ∃ k, L.limit q = some k ∧ k < n

theorem supports_iff_not_exceeds (L : ImplementationLimits) (q : Quantity) (n : Nat) :
    L.Supports q n ↔ ¬ L.Exceeds q n := by
  unfold Supports Exceeds
  cases hk : L.limit q with
  | none => simp [Limit.supports]
  | some k =>
    simp only [Limit.supports]
    constructor
    · intro hn h
      obtain ⟨k', hk', hlt⟩ := h
      simp only [Option.some.injEq] at hk'
      omega
    · intro h
      cases Nat.lt_or_ge k n with
      | inl hlt => exact absurd (Exists.intro k ⟨rfl, hlt⟩) h
      | inr h => exact h

/-- The implementation supports at least the potential minimum of every
quantity: the bracketed numbers of [implimits]/1 are met. -/
def MeetsPotentialMinimum (L : ImplementationLimits) : Prop :=
  ∀ q, Limit.le (some (potentialMinimum q)) (L.limit q) = true

theorem meets_iff (L : ImplementationLimits) :
    L.MeetsPotentialMinimum ↔ ∀ q n, n ≤ potentialMinimum q → L.Supports q n := by
  constructor
  · intro h q n hn
    have hq := h q
    cases hk : L.limit q with
    | none => simp only [Supports, hk, Limit.supports]
    | some k =>
      simp only [hk, Limit.le, decide_eq_true_eq] at hq
      simp only [Supports, hk, Limit.supports]
      exact Nat.le_trans hn hq
  · intro h q
    cases hk : L.limit q with
    | none => exact Limit.le_none _
    | some k =>
      have hs := h q (potentialMinimum q) (Nat.le_refl _)
      simp only [Supports, hk, Limit.supports] at hs
      simp only [Limit.le, decide_eq_true_eq]
      exact hs

/-- An implementation exhibiting no limitation at all. -/
def unbounded : ImplementationLimits where
  limit _ := none

theorem unbounded_meets : unbounded.MeetsPotentialMinimum := fun _ => Limit.le_none _

/-- An implementation whose limitation for each quantity is exactly its
bracketed number. -/
def atPotentialMinimum : ImplementationLimits where
  limit q := some (potentialMinimum q)

theorem atPotentialMinimum_meets : atPotentialMinimum.MeetsPotentialMinimum := by
  intro q; simp [atPotentialMinimum, Limit.le]

theorem atPotentialMinimum_supports (_q : Quantity) (n : Nat) (h : n ≤ potentialMinimum _q) :
    atPotentialMinimum.Supports _q n := by
  simp only [atPotentialMinimum, Supports]
  exact h

/-- A concrete implementation whose limitation for each quantity is the
profile `p`. -/
def ofProfile (p : Quantity → Nat) : ImplementationLimits where
  limit q := some (p q)

/-- Monotonicity in the limitations. -/
theorem meets_of_pointwise_le {L₁ L₂ : ImplementationLimits}
    (h : ∀ q, Limit.le (L₁.limit q) (L₂.limit q) = true)
    (h₁ : L₁.MeetsPotentialMinimum) : L₂.MeetsPotentialMinimum :=
  fun q => Limit.le_trans (h₁ q) (h q)

/-- The pointwise join of two implementations' limitations: it supports
whatever either of them supports. -/
def max (L₁ L₂ : ImplementationLimits) : ImplementationLimits where
  limit q := match L₁.limit q, L₂.limit q with
    | some a, some b => some (Nat.max a b)
    | _, none => none
    | none, _ => none

theorem le_max_left (L₁ L₂ : ImplementationLimits) (q : Quantity) :
    Limit.le (L₁.limit q) ((max L₁ L₂).limit q) = true := by
  cases h₁ : L₁.limit q with
  | none => cases h₂ : L₂.limit q with
    | none => simp [max, h₁, h₂, Limit.le]
    | some b => simp [max, h₁, h₂, Limit.le]
  | some a => cases h₂ : L₂.limit q with
    | none => simp [max, h₁, h₂, Limit.le]
    | some b =>
      simp only [max, h₁, h₂, Limit.le]
      simp only [decide_eq_true_eq]
      exact Nat.le_max_left a b

theorem le_max_right (L₁ L₂ : ImplementationLimits) (q : Quantity) :
    Limit.le (L₂.limit q) ((max L₁ L₂).limit q) = true := by
  cases h₁ : L₁.limit q with
  | none => cases h₂ : L₂.limit q with
    | none => simp [max, h₁, h₂, Limit.le]
    | some b => simp [max, h₁, h₂, Limit.le]
  | some a => cases h₂ : L₂.limit q with
    | none => simp [max, h₁, h₂, Limit.le]
    | some b =>
      simp only [max, h₁, h₂, Limit.le]
      simp only [decide_eq_true_eq]
      exact Nat.le_max_right a b

/-! ### Programs -/

/-- The quantities a program exhibits: for each quantity of [implimits]/1,
the largest value the program contains (0 if none). -/
abbrev Profile := Quantity → Nat

/-- The program is within every limitation of the implementation. -/
def WithinLimits (L : ImplementationLimits) (p : Profile) : Prop :=
  ∀ q, L.Supports q (p q)

/-- Monotonicity of `WithinLimits` in the limitations. -/
theorem withinLimits_of_pointwise_le {L₁ L₂ : ImplementationLimits} (p : Profile)
    (h : ∀ q, Limit.le (L₁.limit q) (L₂.limit q) = true) (hw : L₁.WithinLimits p) :
    L₂.WithinLimits p := by
  intro q
  exact Limit.supports_mono (p q) (h q) (hw q)

/-- A program none of whose quantities exceeds the potential minimums is
within the limitations of any implementation that meets them. -/
theorem withinLimits_of_meets {L : ImplementationLimits} (p : Profile)
    (hp : ∀ q, p q ≤ potentialMinimum q) (hL : L.MeetsPotentialMinimum) :
    L.WithinLimits p := fun q => (meets_iff L).1 hL q (p q) (hp q)

/-- A program within the limitations of two implementations is within the
limitations of their join. (The converse fails: a value between L₁'s and
L₂'s limitations is within the join only.) -/
theorem withinLimits_max_of_both (L₁ L₂ : ImplementationLimits) (p : Profile)
    (h₁ : L₁.WithinLimits p) (h₂ : L₂.WithinLimits p) :
    (max L₁ L₂).WithinLimits p := by
  intro q
  cases ha : L₁.limit q with
  | none =>
    cases hb : L₂.limit q with
    | none => simp only [Supports, ImplementationLimits.max, ha, hb, Limit.supports]
    | some b => simp only [Supports, ImplementationLimits.max, ha, hb, Limit.supports]
  | some a =>
    cases hb : L₂.limit q with
    | none => simp only [Supports, ImplementationLimits.max, ha, hb, Limit.supports]
    | some b =>
      simp only [Supports, ImplementationLimits.max, ha, hb, Limit.supports]
      have e₁ := h₁ q
      have e₂ := h₂ q
      simp only [Supports, ha, hb, Limit.supports] at e₁ e₂
      exact Nat.le_trans e₁ (Nat.le_max_left a b)

/-- Every program is within the limitations of an implementation that
exhibits none. -/
theorem withinLimits_unbounded (p : Profile) : unbounded.WithinLimits p := by
  intro q; simp [unbounded, Supports, Limit.supports]

end ImplementationLimits

end CppStd.Limits.Part01
