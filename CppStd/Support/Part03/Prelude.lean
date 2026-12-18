import CppStd.Core

/-!
# Arithmetic helpers used throughout [cmp]

The comparison category types are specified over an exposition-only `int`
member compared with `0`. These helpers turn decidable `Int` comparisons into
propositions so that `omega` can reason about them.
-/

namespace CppStd.Support.Part03

/-- `decide p = false` is `¬ p`, as a rewrite rule usable by `simp`. -/
theorem decide_eq_false_iff' {p : Prop} [Decidable p] : (decide p = false) ↔ ¬p :=
  ⟨of_decide_eq_false, fun h => Bool.eq_false_iff.mpr fun e => h (of_decide_eq_true e)⟩

/-- `i == 0` as a proposition. -/
theorem Int.beq_zero_true_iff (i : Int) : ((i == 0 : Bool) = true) ↔ i = 0 := by simp

theorem Int.beq_zero_false_iff (i : Int) : ((i == 0 : Bool) = false) ↔ i ≠ 0 := by simp [Ne]

/-- `a == b` as a proposition. -/
theorem Int.beq_true_iff (a b : Int) : ((a == b : Bool) = true) ↔ a = b := by simp

theorem Int.beq_false_iff (a b : Int) : ((a == b : Bool) = false) ↔ a ≠ b := by simp

/-- Everything implied by `i < 0`, in both propositional and Bool form. -/
theorem Int.lt_zero_props (i : Int) (h : (i < 0 : Bool) = true) :
    i < 0 ∧ i ≠ 0 ∧ ¬ 0 < i ∧ i ≤ 0 ∧ ¬ i ≥ 0 ∧ (i <= 0 : Bool) = true ∧ (i >= 0 : Bool) = false := by
  have h' : i < 0 := of_decide_eq_true h
  refine ⟨h', ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve
      | assumption
      | (simp only [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff] <;> omega)
      | omega

/-- Everything implied by `i == 0`, in both propositional and Bool form. -/
theorem Int.eq_zero_props (i : Int) (h : (i == 0 : Bool) = true) :
    i = 0 ∧ ¬ i < 0 ∧ ¬ 0 < i ∧ i ≤ 0 ∧ i ≥ 0 ∧ (i <= 0 : Bool) = true ∧ (i >= 0 : Bool) = true := by
  have h' : i = 0 := by simp at h; exact h
  refine ⟨h', ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve
      | assumption
      | (simp only [decide_eq_true_eq, decide_eq_false_iff', h'] <;> omega)
      | omega

/-- Everything implied by `i > 0`, in both propositional and Bool form. -/
theorem Int.gt_zero_props (i : Int) (h : (i > 0 : Bool) = true) :
    0 < i ∧ ¬ i < 0 ∧ i ≠ 0 ∧ ¬ i ≤ 0 ∧ i ≥ 0 ∧ (i <= 0 : Bool) = false ∧ (i >= 0 : Bool) = true := by
  have h' : 0 < i := of_decide_eq_true h
  refine ⟨h', ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve
      | assumption
      | (simp only [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff] <;> omega)
      | omega

/-- Convert every decidable `Int` comparison in the goal and context into a
proposition, then hand over to `omega`. -/
macro "int_decide" : tactic =>
  `(tactic| first
      | (simp only [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff,
          CppStd.Support.Part03.Int.beq_false_iff'] at * <;> omega)
      | omega)

theorem Int.lt_zero_not_ge (i : Int) : (i < 0 : Bool) = !(i >= 0 : Bool) := by
  cases h1 : (i < 0 : Bool) <;> cases h2 : (i >= 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff', Bool.not_true, Bool.not_false] at h1 h2 ⊢ <;>
    omega

theorem Int.gt_zero_not_le (i : Int) : (i > 0 : Bool) = !(i <= 0 : Bool) := by
  cases h1 : (i > 0 : Bool) <;> cases h2 : (i <= 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff', Bool.not_true, Bool.not_false] at h1 h2 ⊢ <;>
    omega

theorem Int.le_zero_not_gt (i : Int) : (i <= 0 : Bool) = !(i > 0 : Bool) := by
  cases h1 : (i <= 0 : Bool) <;> cases h2 : (i > 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff', Bool.not_true, Bool.not_false] at h1 h2 ⊢ <;>
    omega

theorem Int.ge_zero_not_lt (i : Int) : (i >= 0 : Bool) = !(i < 0 : Bool) := by
  cases h1 : (i >= 0 : Bool) <;> cases h2 : (i < 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff', Bool.not_true, Bool.not_false] at h1 h2 ⊢ <;>
    omega


/-- Exactly one of `< 0`, `== 0`, `> 0` holds for every integer. -/
theorem Int.trichotomy (i : Int) :
    ((i < 0 : Bool) = true ∨ (i == 0 : Bool) = true ∨ (i > 0 : Bool) = true) ∧
    ((i < 0 : Bool) = true → (i == 0 : Bool) = false ∧ (i > 0 : Bool) = false) ∧
    ((i == 0 : Bool) = true → (i < 0 : Bool) = false ∧ (i > 0 : Bool) = false) ∧
    ((i > 0 : Bool) = true → (i < 0 : Bool) = false ∧ (i == 0 : Bool) = false) := by
  cases h1 : (i < 0 : Bool) <;> cases h2 : (i == 0 : Bool) <;> cases h3 : (i > 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_zero_true_iff, CppStd.Support.Part03.Int.beq_zero_false_iff] at h1 h2 h3 ⊢ <;>
    first
      | (simp <;> omega)
      | (repeat constructor <;> omega)
      | (constructor <;> (try constructor) <;> omega)
      | (constructor <;> omega)

theorem Int.lt_or_eq_or_gt (i : Int) :
    (i < 0 : Bool) = true ∨ (i == 0 : Bool) = true ∨ (i > 0 : Bool) = true := (trichotomy i).1

theorem Int.lt_zero_excl (i : Int) (h : (i < 0 : Bool) = true) :
    (i == 0 : Bool) = false ∧ (i > 0 : Bool) = false := (trichotomy i).2.1 h

theorem Int.eq_zero_excl (i : Int) (h : (i == 0 : Bool) = true) :
    (i < 0 : Bool) = false ∧ (i > 0 : Bool) = false := (trichotomy i).2.2.1 h

theorem Int.gt_zero_excl (i : Int) (h : (i > 0 : Bool) = true) :
    (i < 0 : Bool) = false ∧ (i == 0 : Bool) = false := (trichotomy i).2.2.2 h

theorem Int.neg_lt (i : Int) : (-i < 0 : Bool) = (i > 0 : Bool) := by
  cases h1 : (-i < 0 : Bool) <;> cases h2 : (i > 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff'] at h1 h2 ⊢ <;> omega

theorem Int.neg_gt (i : Int) : (-i > 0 : Bool) = (i < 0 : Bool) := by
  cases h1 : (-i > 0 : Bool) <;> cases h2 : (i < 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff'] at h1 h2 ⊢ <;> omega

theorem Int.neg_le (i : Int) : (-i <= 0 : Bool) = (i >= 0 : Bool) := by
  cases h1 : (-i <= 0 : Bool) <;> cases h2 : (i >= 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff'] at h1 h2 ⊢ <;> omega

theorem Int.neg_ge (i : Int) : (-i >= 0 : Bool) = (i <= 0 : Bool) := by
  cases h1 : (-i >= 0 : Bool) <;> cases h2 : (i <= 0 : Bool) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff'] at h1 h2 ⊢ <;> omega

theorem Int.neg_eq_zero (i : Int) : (-i == 0 : Bool) = (i == 0 : Bool) := by
  cases h1 : (-i == 0 : Bool) <;> cases h2 : (i == 0 : Bool) <;>
    simp only [CppStd.Support.Part03.Int.beq_zero_true_iff, CppStd.Support.Part03.Int.beq_zero_false_iff] at h1 h2 ⊢ <;>
    omega


/-- Reversal of a three-way result: swaps `.lt` and `.gt`. -/
def Ord.flip : Ordering → Ordering
  | .lt => .gt | .eq => .eq | .gt => .lt

theorem Ord.flip_flip (o : Ordering) : Ord.flip (Ord.flip o) = o := by cases o <;> rfl

/-- `Ordering` viewed as the sign of an integer. -/
def Ord.ofInt (i : Int) : Ordering := if i < 0 then .lt else if i <= 0 then .eq else .gt

theorem Ord.ofInt_lt_iff (i : Int) : Ord.ofInt i = .lt ↔ i < 0 := by
  unfold Ord.ofInt; split <;> (try split) <;> simp_all

theorem Ord.ofInt_eq_iff (i : Int) : Ord.ofInt i = .eq ↔ i = 0 := by
  unfold Ord.ofInt; split <;> (try split) <;> simp_all <;> omega

theorem Ord.ofInt_gt_iff (i : Int) : Ord.ofInt i = .gt ↔ 0 < i := by
  unfold Ord.ofInt; split <;> (try split) <;> simp_all <;> omega

theorem Ord.ofInt_lt (i : Int) : (Ord.ofInt i = .lt) = (i < 0 : Bool) := by simp [ofInt_lt_iff]

theorem Ord.ofInt_eq (i : Int) : (Ord.ofInt i = .eq) = (i == 0 : Bool) := by simp [ofInt_eq_iff]

theorem Ord.ofInt_gt (i : Int) : (Ord.ofInt i = .gt) = (i > 0 : Bool) := by simp [ofInt_gt_iff]

/-- The sign of the negation is the reversed order. -/
theorem Ord.ofInt_neg (i : Int) : Ord.ofInt (-i) = (Ord.flip (Ord.ofInt i)) := by
  unfold Ord.ofInt; split <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all <;> first | rfl | omega

end CppStd.Support.Part03
