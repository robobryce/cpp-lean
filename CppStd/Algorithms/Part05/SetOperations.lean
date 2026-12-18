import CppStd.Algorithms.Part05.Merge

/-!
# Set operations on sorted structures: [alg.set.operations]
-/

namespace CppStd.Algorithms.Part05

open List

/-- The overloads of `includes`, and of the four set algorithms (without the
`result_last` overloads, see `setOpOverloads`): three `std` overloads (plain,
parallel, and with `comp`) and the four `ranges` overloads (iterator and
range forms, each plain and parallel) with `comp` and the projections
defaulted. -/
def includesOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.std, false, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, true, false, true, true⟩,
   ⟨.ranges, false, true, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-! ## `includes` -/

/-- [includes] `/3` Returns: `true` if and only if the second range is a
subsequence of the first (up to equivalence, for the comparator overloads).
The executable model follows the classical algorithm: an element of the
second range that precedes the head of the first range cannot be matched
later (the ranges are sorted). -/
def includes (lt : α → α → Bool) : List α → List α → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: l₁, b :: l₂ =>
    if lt b a then false
    else if lt a b then includes lt l₁ (b :: l₂)
    else includes lt l₁ l₂

/-- `l₂` is a subsequence of `l₁` up to equivalence: it can be obtained by
removing elements of `l₁` and replacing the remaining ones by equivalent
elements, keeping the order. -/
inductive SubseqEquiv (lt : α → α → Bool) : List α → List α → Prop where
  | nil (l₁ : List α) : SubseqEquiv lt l₁ []
  | cons {a b : α} {l₁ l₂ : List α} (hab : Equivalent lt a b) (h : SubseqEquiv lt l₁ l₂) :
    SubseqEquiv lt (a :: l₁) (b :: l₂)
  | skip {a : α} {l₁ l₂ : List α} (h : SubseqEquiv lt l₁ l₂) : SubseqEquiv lt (a :: l₁) l₂

/-- Removing the head of the second range of a subsequence relation. -/
theorem SubseqEquiv.drop_head {lt : α → α → Bool} {l₁ l₂ : List α} (h : SubseqEquiv lt l₁ l₂) :
    ∀ {b : α} {l₂' : List α}, l₂ = b :: l₂' → SubseqEquiv lt l₁ l₂' := by
  induction h with
  | nil _ => intro b l₂' heq; exact absurd heq (by simp)
  | cons hab h ih => intro b l₂' heq; injection heq with _ heq'; exact .skip (heq' ▸ h)
  | skip h ih => intro b l₂' heq; exact .skip (ih heq)

/-- The head of the second range of a subsequence relation has an equivalent
in the first range. -/
theorem SubseqEquiv.mem_head {lt : α → α → Bool} {l₁ l₂ : List α} (h : SubseqEquiv lt l₁ l₂) :
    ∀ {b : α} {l₂' : List α}, l₂ = b :: l₂' → ∃ x ∈ l₁, Equivalent lt x b := by
  induction h with
  | nil _ => intro b l₂' heq; exact absurd heq (by simp)
  | cons hab h ih => intro b l₂' heq; injection heq with heq _; exact ⟨_, List.mem_cons_self (a := _), heq ▸ hab⟩
  | skip h ih => intro b l₂' heq; obtain ⟨x, hx, hxb⟩ := ih heq; exact ⟨x, List.mem_cons_of_mem _ hx, hxb⟩

/-- If equivalence is equality, a subsequence up to equivalence is an
ordinary subsequence (the `less{}` overloads). -/
theorem SubseqEquiv.sublist {lt : α → α → Bool} (heq : ∀ a b : α, Equivalent lt a b → a = b) :
    ∀ {l₁ l₂ : List α}, SubseqEquiv lt l₁ l₂ → l₂ <+ l₁
  | l₁, _, .nil _ => List.nil_sublist l₁
  | _, _, .cons (a := a) (b := b) (l₁ := l₁) (l₂ := l₂) hab h => by
    rw [heq _ _ hab]
    exact List.Sublist.cons_cons _ (@SubseqEquiv.sublist α lt heq l₁ l₂ h)
  | _, _, .skip (l₁ := l₁) (l₂ := l₂) h => List.Sublist.cons _ (@SubseqEquiv.sublist α lt heq l₁ l₂ h)

theorem includes_eq_false_of_lt {lt : α → α → Bool} {a b : α} {l₁ l₂ : List α} (h : lt b a = true) :
    includes lt (a :: l₁) (b :: l₂) = false := by
  rw [includes, ite_eq_left h]

/-- [includes] `/3` Returns: on sorted ranges, `includes` decides the
subsequence relation up to equivalence. -/
theorem includes_iff (lt : α → α → Bool) (h : IsStrictWeakOrder lt) : ∀ (l₁ l₂ : List α), Sorted lt l₁ → Sorted lt l₂ →
    (includes lt l₁ l₂ = true ↔ SubseqEquiv lt l₁ l₂) := by
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil =>
    intro hs₁ hs₂
    cases l₂ with
    | nil => exact iff_of_true rfl (SubseqEquiv.nil [])
    | cons b l₂ =>
      rw [show includes lt [] (b :: l₂) = false from rfl]
      exact iff_of_false (by simp) (fun h => nomatch h)
  | cons a l₁ ih =>
    intro hs₁ hs₂
    cases l₂ with
    | nil => exact iff_of_true (rfl : includes lt _ [] = true) (SubseqEquiv.nil _)
    | cons b l₂ =>
      have hs₁' : Sorted lt l₁ := (List.pairwise_cons.mp hs₁).2
      constructor
      · intro ht
        by_cases hba : lt b a = true
        · rw [includes_eq_false_of_lt hba] at ht; exact absurd ht (by simp)
        · rw [includes, ite_eq_right hba] at ht
          by_cases hab : lt a b = true
          · rw [ite_eq_left hab] at ht
            exact .skip ((ih (b :: l₂) hs₁' hs₂).mp ht)
          · rw [ite_eq_right hab] at ht
            exact .cons ⟨(Bool.not_eq_true _).mp hab, (Bool.not_eq_true _).mp hba⟩
              ((ih l₂ hs₁' (List.pairwise_cons.mp hs₂).2).mp ht)
      · intro hsub
        cases hsub with
        | cons hab h =>
          simp only [includes, hab.1, hab.2]
          rw [ite_eq_right (by simp), ite_eq_right (by simp)]
          exact (ih l₂ hs₁' (List.pairwise_cons.mp hs₂).2).mpr h
        | skip hsk =>
          have hba : lt b a = false := by
            cases hba : lt b a with
            | false => rfl
            | true =>
              obtain ⟨x, hx, hxb⟩ := hsk.mem_head rfl
              have hxa : lt x a = false := (List.pairwise_cons.mp hs₁).1 x hx
              have : lt x a = true := h.equiv_lt_right ⟨hxb.2, hxb.1⟩ hba
              rw [this] at hxa; exact absurd hxa (by simp)
          simp only [includes, hba]
          rw [ite_eq_right (by simp)]
          by_cases hab : lt a b = true
          · rw [ite_eq_left hab]
            exact (ih (b :: l₂) hs₁' hs₂).mpr hsk
          · rw [ite_eq_right hab]
            exact (ih l₂ hs₁' (List.pairwise_cons.mp hs₂).2).mpr (hsk.drop_head rfl)

/-- Number of comparisons performed by `includes` (one per step, two when
the heads are equivalent). -/
def includesCount (lt : α → α → Bool) : List α → List α → Nat
  | _, [] => 0
  | [], _ :: _ => 0
  | a :: l₁, b :: l₂ =>
    if lt b a then 1
    else if lt a b then 1 + includesCount lt l₁ (b :: l₂)
    else 2 + includesCount lt l₁ l₂

/-- [includes] `/4` Complexity: at most `2 * ((last1 - first1) + (last2 - first2)) - 1`
comparisons. -/
theorem includesCount_le (lt : α → α → Bool) : ∀ (l₁ l₂ : List α),
    includesCount lt l₁ l₂ ≤ 2 * (l₁.length + l₂.length) - 1 := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; cases l₂ <;> simp [includesCount]
  | cons a l₁ ih =>
    intro l₂
    cases l₂ with
    | nil => simp [includesCount]
    | cons b l₂ =>
      rw [includesCount]
      simp only [List.length_cons]
      split
      · omega
      · split
        · have := ih (b :: l₂)
          simp only [List.length_cons] at this
          omega
        · have := ih l₂
          omega

/-- The specification of `std::includes` / `ranges::includes`. -/
structure IncludesAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- Preconditions on the two ranges: both sorted. -/
  expects : List α → List α → Prop
  /-- The boolean result. -/
  result : List α → List α → Bool
  /-- Complexity. -/
  complexity : Complexity

/-- [includes] -/
def includesAlgorithm (lt : α → α → Bool) : IncludesAlgorithm α :=
  { overloads := includesOverloads
    expects := fun l₁ l₂ => Sorted lt l₁ ∧ Sorted lt l₂
    result := includes lt
    complexity :=
      { comparisons := some (fun n => 2 * n - 1), projections := some (fun n => 2 * n - 1) } }

/-- [includes] `/2`, `/3`: on sorted ranges the algorithm decides the
subsequence relation up to equivalence. -/
theorem includesAlgorithm_spec (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l₁ l₂ : List α)
    (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    (includesAlgorithm lt).result l₁ l₂ = true ↔ SubseqEquiv lt l₁ l₂ :=
  includes_iff lt h l₁ l₂ hs₁ hs₂

/-- [includes] `/4`: the comparison count is bounded by the stated complexity. -/
theorem includesAlgorithm_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    includesCount lt l₁ l₂ ≤ (includesAlgorithm lt).complexity.comparisons.getD id (l₁.length + l₂.length) := by
  simpa [includesAlgorithm] using includesCount_le lt l₁ l₂

/-! ## Set operations: the generic algorithm -/

/-- The decision taken at one step of a set operation on the heads `a` (first
range) and `b` (second range). -/
inductive SetStep where
  /-- Copy `a`, advance the first range. -/
  | copyFirst
  /-- Copy `a`, advance both ranges. -/
  | copyFirstBoth
  /-- Copy `b`, advance the second range. -/
  | copySecond
  /-- Advance the first range. -/
  | skipFirst
  /-- Advance the second range. -/
  | skipSecond
  /-- Advance both ranges. -/
  | skipBoth
  deriving DecidableEq, Repr

/-- The common structure of `set_union`, `set_intersection`, `set_difference`
and `set_symmetric_difference`: a step function deciding what happens to the
two heads, and whether the remaining elements of an exhausted range are copied
when the other range is exhausted first. -/
def setOp (step : α → α → SetStep) (restFirst restSecond : Bool) : List α → List α → List α
  | [], l₂ => if restSecond then l₂ else []
  | a :: l₁, [] => if restFirst then a :: l₁ else []
  | a :: l₁, b :: l₂ =>
    match step a b with
    | .copyFirst => a :: setOp step restFirst restSecond l₁ (b :: l₂)
    | .copyFirstBoth => a :: setOp step restFirst restSecond l₁ l₂
    | .copySecond => b :: setOp step restFirst restSecond (a :: l₁) l₂
    | .skipFirst => setOp step restFirst restSecond l₁ (b :: l₂)
    | .skipSecond => setOp step restFirst restSecond (a :: l₁) l₂
    | .skipBoth => setOp step restFirst restSecond l₁ l₂

/-- Validity of a step with respect to the comparison: a copied head must not
be preceded by anything that can follow it in the output. -/
def SetStep.Valid (lt : α → α → Bool) (a b : α) : SetStep → Prop
  | .copyFirst => lt b a = false
  | .copyFirstBoth => lt b a = false
  | .copySecond => lt a b = false
  | _ => True

/-- Every element of the output is an element of one of the inputs. -/
theorem mem_setOp (step : α → α → SetStep) (restFirst restSecond : Bool) :
    ∀ (fuel : Nat) (l₁ l₂ : List α) (x : α), l₁.length + l₂.length ≤ fuel →
      x ∈ setOp step restFirst restSecond l₁ l₂ → x ∈ l₁ ∨ x ∈ l₂ := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ x hf h
    cases l₁ <;> cases l₂ <;> simp [setOp] at h hf
  | succ fuel ih =>
    intro l₁ l₂ x hf h
    cases l₁ with
    | nil =>
      rw [setOp] at h
      split at h
      · exact Or.inr h
      · cases h
    | cons a l₁ =>
      cases l₂ with
      | nil =>
        rw [setOp] at h
        split at h
        · exact Or.inl h
        · cases h
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          simp only [List.length_cons] at hf; omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          simp only [List.length_cons] at hf; omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          simp only [List.length_cons] at hf; omega
        rw [setOp] at h
        split at h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (List.mem_cons_self (a := x))
          · exact (ih l₁ (b :: l₂) x hf1 h).imp_left (List.mem_cons_of_mem _)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (List.mem_cons_self (a := x))
          · exact (ih l₁ l₂ x hf3 h).imp_left (List.mem_cons_of_mem _)
            |>.imp_right (List.mem_cons_of_mem _)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr (List.mem_cons_self (a := x))
          · exact (ih (a :: l₁) l₂ x hf2 h).imp_right (List.mem_cons_of_mem _)
        · exact (ih l₁ (b :: l₂) x hf1 h).imp_left (List.mem_cons_of_mem _)
        · exact (ih (a :: l₁) l₂ x hf2 h).imp_right (List.mem_cons_of_mem _)
        · exact (ih l₁ l₂ x hf3 h).imp_left (List.mem_cons_of_mem _)
            |>.imp_right (List.mem_cons_of_mem _)

/-- The output of a valid set operation on sorted ranges is sorted. -/
theorem setOp_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (step : α → α → SetStep)
    (hstep : ∀ a b : α, (step a b).Valid lt a b) (restFirst restSecond : Bool) :
    ∀ (fuel : Nat) (l₁ l₂ : List α), l₁.length + l₂.length ≤ fuel →
      Sorted lt l₁ → Sorted lt l₂ →
      Sorted lt (setOp step restFirst restSecond l₁ l₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => intro _ _; rw [setOp]; split <;> exact List.Pairwise.nil
      | cons b l₂ => simp at hf
    | cons a l₁ => cases l₂ <;> simp at hf
  | succ fuel ih =>
    intro l₁ l₂ hf hs₁ hs₂
    cases l₁ with
    | nil =>
      rw [setOp]
      split
      · exact hs₂
      · exact List.Pairwise.nil
    | cons a l₁ =>
      have hsorted₁ : Sorted lt l₁ := (List.pairwise_cons.mp hs₁).2
      have hhead₁ : ∀ x ∈ l₁, lt x a = false := (List.pairwise_cons.mp hs₁).1
      cases l₂ with
      | nil =>
        rw [setOp]
        split
        · exact hs₁
        · exact List.Pairwise.nil
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hsorted₂ : Sorted lt l₂ := (List.pairwise_cons.mp hs₂).2
        have hhead₂ : ∀ x ∈ l₂, lt x b = false := (List.pairwise_cons.mp hs₂).1
        rw [setOp]
        split
        · rename_i hs
          have hv := hstep a b
          rw [hs] at hv
          refine List.pairwise_cons.mpr ⟨?_, ih l₁ (b :: l₂) hf1 hsorted₁ hs₂⟩
          intro x hx
          rcases mem_setOp step restFirst restSecond fuel l₁ (b :: l₂) x hf1 hx with hx' | hx'
          · exact hhead₁ x hx'
          · rcases List.mem_cons.mp hx' with rfl | hx'
            · exact hv
            · exact h.le_trans hv (hhead₂ x hx')
        · rename_i hs
          have hv := hstep a b
          rw [hs] at hv
          refine List.pairwise_cons.mpr ⟨?_, ih l₁ l₂ hf3 hsorted₁ hsorted₂⟩
          intro x hx
          rcases mem_setOp step restFirst restSecond fuel l₁ l₂ x hf3 hx with hx' | hx'
          · exact hhead₁ x hx'
          · exact h.le_trans hv (hhead₂ x hx')
        · rename_i hs
          have hv := hstep a b
          rw [hs] at hv
          refine List.pairwise_cons.mpr ⟨?_, ih (a :: l₁) l₂ hf2 hs₁ hsorted₂⟩
          intro x hx
          rcases mem_setOp step restFirst restSecond fuel (a :: l₁) l₂ x hf2 hx with hx' | hx'
          · rcases List.mem_cons.mp hx' with rfl | hx'
            · exact hv
            · exact h.le_trans hv (hhead₁ x hx')
          · exact hhead₂ x hx'
        · exact ih l₁ (b :: l₂) hf1 hsorted₁ hs₂
        · exact ih (a :: l₁) l₂ hf2 hs₁ hsorted₂
        · exact ih l₁ l₂ hf3 hsorted₁ hsorted₂

  /-- A list is a shuffle of `o₁` and `o₂` if it interleaves them in order. -/
  inductive Shuffle {α : Type} : List α → List α → List α → Prop where
    | left (l₁ : List α) : Shuffle l₁ l₁ []
    | right (l₂ : List α) : Shuffle l₂ [] l₂
    | consLeft (a : α) : Shuffle l o₁ o₂ → Shuffle (a :: l) (a :: o₁) o₂
    | consRight (a : α) : Shuffle l o₁ o₂ → Shuffle (a :: l) o₁ (a :: o₂)

  /-- [algorithm.stable]: the output interleaves a subsequence of the first
  range with a subsequence of the second range; elements kept from either range
  keep their relative order. -/
  theorem setOp_shuffle (step : α → α → SetStep) (restFirst restSecond : Bool) :
      ∀ (fuel : Nat) (l₁ l₂ : List α), l₁.length + l₂.length ≤ fuel →
        ∃ o₁ o₂ : List α, o₁ <+ l₁ ∧ o₂ <+ l₂ ∧
          Shuffle (setOp step restFirst restSecond l₁ l₂) o₁ o₂ := by
    intro fuel
    induction fuel with
    | zero =>
      intro l₁ l₂ hf
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil =>
          rw [setOp]; split
          · exact ⟨[], [], List.nil_sublist _, List.nil_sublist _, .left []⟩
          · exact ⟨[], [], List.nil_sublist _, List.nil_sublist _, .left []⟩
        | cons b l₂ => simp at hf
      | cons a l₁ => cases l₂ <;> simp at hf
    | succ fuel ih =>
      intro l₁ l₂ hf
      cases l₁ with
      | nil =>
        rw [setOp]
        split
        · exact ⟨[], l₂, List.nil_sublist _, List.Sublist.refl _, .right l₂⟩
        · exact ⟨[], [], List.nil_sublist _, List.nil_sublist _, .left []⟩
      | cons a l₁ =>
        cases l₂ with
        | nil =>
          rw [setOp]
          split
          · exact ⟨a :: l₁, [], List.Sublist.refl _, List.nil_sublist _, .left _⟩
          · exact ⟨[], [], List.nil_sublist _, List.nil_sublist _, .left []⟩
        | cons b l₂ =>
          have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
            cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
          have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
            cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
          have hf3 : l₁.length + l₂.length ≤ fuel := by
            cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
          rw [setOp]
          split
          · obtain ⟨o₁, o₂, h₁, h₂, hsh⟩ := ih l₁ (b :: l₂) hf1
            exact ⟨a :: o₁, o₂, List.Sublist.cons_cons _ h₁, h₂, .consLeft _ hsh⟩
          · obtain ⟨o₁, o₂, h₁, h₂, hsh⟩ := ih l₁ l₂ hf3
            exact ⟨a :: o₁, o₂, List.Sublist.cons_cons _ h₁, List.Sublist.cons _ h₂, .consLeft _ hsh⟩
          · obtain ⟨o₁, o₂, h₁, h₂, hsh⟩ := ih (a :: l₁) l₂ hf2
            exact ⟨o₁, b :: o₂, h₁, List.Sublist.cons_cons _ h₂, .consRight _ hsh⟩
          · obtain ⟨o₁, o₂, h₁, h₂, hsh⟩ := ih l₁ (b :: l₂) hf1
            exact ⟨o₁, o₂, List.Sublist.cons _ h₁, h₂, hsh⟩
          · obtain ⟨o₁, o₂, h₁, h₂, hsh⟩ := ih (a :: l₁) l₂ hf2
            exact ⟨o₁, o₂, h₁, List.Sublist.cons _ h₂, hsh⟩
          · obtain ⟨o₁, o₂, h₁, h₂, hsh⟩ := ih l₁ l₂ hf3
            exact ⟨o₁, o₂, List.Sublist.cons _ h₁, List.Sublist.cons _ h₂, hsh⟩

/-- The output is no longer than the two inputs together. -/
  theorem setOp_length_le (step : α → α → SetStep) (restFirst restSecond : Bool) :
      ∀ (fuel : Nat) (l₁ l₂ : List α), l₁.length + l₂.length ≤ fuel →
        (setOp step restFirst restSecond l₁ l₂).length ≤ l₁.length + l₂.length := by
    intro fuel
    induction fuel with
    | zero =>
      intro l₁ l₂ hf
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => rw [setOp]; split <;> simp
        | cons b l₂ => simp at hf
      | cons a l₁ => cases l₂ <;> simp at hf
    | succ fuel ih =>
      intro l₁ l₂ hf
      cases l₁ with
      | nil =>
        rw [setOp]
        split
        · simp
        · exact Nat.zero_le _
      | cons a l₁ =>
        cases l₂ with
        | nil =>
          rw [setOp]
          split
          · omega
          · exact Nat.zero_le _
        | cons b l₂ =>
          have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
            cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
          have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
            cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
          have hf3 : l₁.length + l₂.length ≤ fuel := by
            cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
          rw [setOp]
          split
          · simp only [List.length_cons]; have := ih l₁ (b :: l₂) hf1; simp only [List.length_cons] at this; omega
          · simp only [List.length_cons]; have := ih l₁ l₂ hf3; omega
          · simp only [List.length_cons]; have := ih (a :: l₁) l₂ hf2; simp only [List.length_cons] at this; omega
          · simp only [List.length_cons]; have := ih l₁ (b :: l₂) hf1; simp only [List.length_cons] at this; omega
          · simp only [List.length_cons]; have := ih (a :: l₁) l₂ hf2; simp only [List.length_cons] at this; omega
          · simp only [List.length_cons]; have := ih l₁ l₂ hf3; omega

/-- Number of recursive steps of a set operation. -/
def setOpSteps (step : α → α → SetStep) : List α → List α → Nat
  | _, [] => 0
  | [], _ => 0
  | a :: l₁, b :: l₂ =>
    match step a b with
    | .copyFirst | .skipFirst => 1 + setOpSteps step l₁ (b :: l₂)
    | .copySecond | .skipSecond => 1 + setOpSteps step (a :: l₁) l₂
    | _ => 1 + setOpSteps step l₁ l₂

/-- Number of comparisons performed by a set operation whose step is decided
by the two comparisons `lt b a` and `lt a b` (the second is only evaluated
when the first is `false`). -/
def setOpCount (lt : α → α → Bool) (step : Bool → Bool → SetStep) : List α → List α → Nat
  | _, [] => 0
  | [], _ => 0
  | a :: l₁, b :: l₂ =>
    (if lt b a then 1 else 2) +
      (match step (lt b a) (lt a b) with
       | .copyFirst | .skipFirst => setOpCount lt step l₁ (b :: l₂)
       | .copySecond | .skipSecond => setOpCount lt step (a :: l₁) l₂
       | _ => setOpCount lt step l₁ l₂)

/-- The recursive steps consume at least one element each. -/
theorem setOpSteps_le (step : α → α → SetStep) : ∀ (fuel : Nat) (l₁ l₂ : List α),
    l₁.length + l₂.length ≤ fuel →
      setOpSteps step l₁ l₂ ≤ l₁.length + l₂.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil => cases l₂ <;> simp [setOpSteps] at hf ⊢
    | cons a l₁ => cases l₂ <;> simp [setOpSteps] at hf ⊢
  | succ fuel ih =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil => cases l₂ <;> simp [setOpSteps]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [setOpSteps]
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        simp only [List.length_cons] at hf
        rw [setOpSteps]
        cases hs : step a b <;> simp only [List.length_cons]
        · have := ih l₁ (b :: l₂) hf1; simp only [List.length_cons] at this; omega
        · have := ih l₁ l₂ hf3; omega
        · have := ih (a :: l₁) l₂ hf2; simp only [List.length_cons] at this; omega
        · have := ih l₁ (b :: l₂) hf1; simp only [List.length_cons] at this; omega
        · have := ih (a :: l₁) l₂ hf2; simp only [List.length_cons] at this; omega
        · have := ih l₁ l₂ hf3; omega

/-- Each step consumes at least one element, so for a nonempty input there is
at least one element that is never the head of a step: at most `n - 1` steps
for `n` elements. -/
theorem setOpSteps_lt (step : α → α → SetStep) : ∀ (fuel : Nat) (l₁ l₂ : List α),
    l₁.length + l₂.length ≤ fuel → 1 ≤ l₁.length + l₂.length →
      setOpSteps step l₁ l₂ + 1 ≤ l₁.length + l₂.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil => cases l₂ <;> simp [setOpSteps] at hf ⊢
    | cons a l₁ => cases l₂ <;> simp [setOpSteps] at hf ⊢
  | succ fuel ih =>
    intro l₁ l₂ hf hn
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => simp at hn
      | cons b l₂ => simp [setOpSteps]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [setOpSteps]
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hsteps3 : setOpSteps step l₁ l₂ ≤ l₁.length + l₂.length :=
          setOpSteps_le step fuel l₁ l₂ hf3
        simp only [List.length_cons] at hf
        rw [setOpSteps]
        cases hs : step a b <;> simp only [List.length_cons]
        · have := ih l₁ (b :: l₂) hf1 (by simp; omega); simp only [List.length_cons] at this; omega
        · omega
        · have := ih (a :: l₁) l₂ hf2 (by simp; omega); simp only [List.length_cons] at this; omega
        · have := ih l₁ (b :: l₂) hf1 (by simp; omega); simp only [List.length_cons] at this; omega
        · have := ih (a :: l₁) l₂ hf2 (by simp; omega); simp only [List.length_cons] at this; omega
        · omega

/-- At most two comparisons per step. -/
theorem setOpCount_le (lt : α → α → Bool) (step : Bool → Bool → SetStep) : ∀ (fuel : Nat) (l₁ l₂ : List α),
    l₁.length + l₂.length ≤ fuel →
      setOpCount lt step l₁ l₂ ≤ 2 * (l₁.length + l₂.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil => cases l₂ <;> simp [setOpCount] at hf ⊢
    | cons a l₁ => cases l₂ <;> simp [setOpCount] at hf ⊢
  | succ fuel ih =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil => cases l₂ <;> simp [setOpCount]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [setOpCount]
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        simp only [List.length_cons] at hf
        rw [setOpCount]
        have h1 := ih (a :: l₁) l₂ hf2
        have h2 := ih l₁ (b :: l₂) hf1
        have h3 := ih l₁ l₂ hf3
        simp only [List.length_cons] at h1 h2
        split <;> split <;> simp only [List.length_cons] <;> omega

/-- Each step consumes at least one element, so for a nonempty input the last
element is never compared: at most `2 * n - 1` comparisons for `n` elements. -/
theorem setOpCount_lt (lt : α → α → Bool) (step : Bool → Bool → SetStep) :
    ∀ (fuel : Nat) (l₁ l₂ : List α), l₁.length + l₂.length ≤ fuel → 1 ≤ l₁.length + l₂.length →
      setOpCount lt step l₁ l₂ + 1 ≤ 2 * (l₁.length + l₂.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil => cases l₂ <;> simp [setOpCount] at hf ⊢
    | cons a l₁ => cases l₂ <;> simp [setOpCount] at hf ⊢
  | succ fuel ih =>
    intro l₁ l₂ hf hn
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => simp at hn
      | cons b l₂ => simp [setOpCount]; omega
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [setOpCount]; omega
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        simp only [List.length_cons] at hf
        rw [setOpCount]
        have h1 := ih (a :: l₁) l₂ hf2 (by simp; omega)
        have h2 := ih l₁ (b :: l₂) hf1 (by simp; omega)
        have h3 : setOpCount lt step l₁ l₂ + 1 ≤ 2 * (l₁.length + l₂.length) + 1 := by
          by_cases hm : 1 ≤ l₁.length + l₂.length
          · have := ih l₁ l₂ hf3 hm
            omega
          · have := setOpCount_le lt step fuel l₁ l₂ hf3
            have h0 : l₁.length + l₂.length = 0 := by omega
            simp only [h0]
            omega
        simp only [List.length_cons] at h1 h2
        split <;> split <;> simp only [List.length_cons] <;> omega

/-- Restated with truncated subtraction, matching the Complexity clause. -/
theorem setOpCount_le' (lt : α → α → Bool) (step : Bool → Bool → SetStep) (l₁ l₂ : List α) :
    setOpCount lt step l₁ l₂ ≤ 2 * (l₁.length + l₂.length) - 1 := by
  by_cases hn : 1 ≤ l₁.length + l₂.length
  · have := setOpCount_lt lt step (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hn
    omega
  · have := setOpCount_le lt step (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _)
    have h0 : l₁.length + l₂.length = 0 := by omega
    simp only [h0]
    cases l₁ with
    | nil => cases l₂ <;> simp [setOpCount]
    | cons a l₁ => simp at h0

/-! ## `set_union`, `set_intersection`, `set_difference`, `set_symmetric_difference` -/

/-- Step function of `set_union`: copy the smaller head; copy the head of the
first range and advance both when the heads are equivalent. -/
def unionStep : Bool → Bool → SetStep
  | true, _ => .copySecond
  | false, true => .copyFirst
  | false, false => .copyFirstBoth

/-- Step function of `set_intersection`: copy the head of the first range and
advance both when the heads are equivalent; otherwise advance the range whose
head is smaller. -/
def intersectionStep : Bool → Bool → SetStep
  | true, _ => .skipSecond
  | false, true => .skipFirst
  | false, false => .copyFirstBoth

/-- Step function of `set_difference`: copy the head of the first range when it
is smaller; skip both when equivalent; otherwise advance the second range. -/
def differenceStep : Bool → Bool → SetStep
  | true, _ => .skipSecond
  | false, true => .copyFirst
  | false, false => .skipBoth

/-- Step function of `set_symmetric_difference`: copy the smaller head; skip
both when equivalent. -/
def symmetricDifferenceStep : Bool → Bool → SetStep
  | true, _ => .copySecond
  | false, true => .copyFirst
  | false, false => .skipBoth

theorem unionStep_copySecond {p q : Bool} (h : unionStep p q = .copySecond) : p = true := by
  cases p <;> cases q <;> simp [unionStep] at h
  all_goals trivial
theorem unionStep_copyFirst {p q : Bool} (h : unionStep p q = .copyFirst) : p = false ∧ q = true := by
  cases p <;> cases q <;> simp [unionStep] at h
  all_goals trivial
theorem unionStep_copyFirstBoth {p q : Bool} (h : unionStep p q = .copyFirstBoth) :
    p = false ∧ q = false := by
  cases p <;> cases q <;> simp [unionStep] at h
  all_goals trivial
theorem intersectionStep_skipSecond {p q : Bool} (h : intersectionStep p q = .skipSecond) :
    p = true := by
  cases p <;> cases q <;> simp [intersectionStep] at h
  all_goals trivial
theorem intersectionStep_skipFirst {p q : Bool} (h : intersectionStep p q = .skipFirst) :
    p = false ∧ q = true := by
  cases p <;> cases q <;> simp [intersectionStep] at h
  all_goals trivial
theorem intersectionStep_copyFirstBoth {p q : Bool} (h : intersectionStep p q = .copyFirstBoth) :
    p = false ∧ q = false := by
  cases p <;> cases q <;> simp [intersectionStep] at h
  all_goals trivial
theorem differenceStep_skipSecond {p q : Bool} (h : differenceStep p q = .skipSecond) :
    p = true := by
  cases p <;> cases q <;> simp [differenceStep] at h
  all_goals trivial
theorem differenceStep_copyFirst {p q : Bool} (h : differenceStep p q = .copyFirst) :
    p = false ∧ q = true := by
  cases p <;> cases q <;> simp [differenceStep] at h
  all_goals trivial
theorem differenceStep_skipBoth {p q : Bool} (h : differenceStep p q = .skipBoth) :
    p = false ∧ q = false := by
  cases p <;> cases q <;> simp [differenceStep] at h
  all_goals trivial
theorem symmetricDifferenceStep_copySecond {p q : Bool} (h : symmetricDifferenceStep p q = .copySecond) :
    p = true := by
  cases p <;> cases q <;> simp [symmetricDifferenceStep] at h
  all_goals trivial
theorem symmetricDifferenceStep_copyFirst {p q : Bool} (h : symmetricDifferenceStep p q = .copyFirst) :
    p = false ∧ q = true := by
  cases p <;> cases q <;> simp [symmetricDifferenceStep] at h
  all_goals trivial
theorem symmetricDifferenceStep_skipBoth {p q : Bool} (h : symmetricDifferenceStep p q = .skipBoth) :
    p = false ∧ q = false := by
  cases p <;> cases q <;> simp [symmetricDifferenceStep] at h
  all_goals trivial

/-- [set_union] `/3` Effects: constructs a sorted union; the output contains
all elements of both ranges (for equivalent elements, all copies from both). -/
def setUnion (lt : α → α → Bool) (l₁ l₂ : List α) : List α :=
  setOp (fun a b => unionStep (lt b a) (lt a b)) true true l₁ l₂

/-- [set_intersection] `/3` Effects: constructs a sorted intersection. -/
def setIntersection (lt : α → α → Bool) (l₁ l₂ : List α) : List α :=
  setOp (fun a b => intersectionStep (lt b a) (lt a b)) false false l₁ l₂

/-- [set_difference] `/3` Effects: constructs a sorted difference. -/
def setDifference (lt : α → α → Bool) (l₁ l₂ : List α) : List α :=
  setOp (fun a b => differenceStep (lt b a) (lt a b)) true false l₁ l₂

/-- [set_symmetric_difference] `/3` Effects: constructs a sorted symmetric
difference. -/
def setSymmetricDifference (lt : α → α → Bool) (l₁ l₂ : List α) : List α :=
  setOp (fun a b => symmetricDifferenceStep (lt b a) (lt a b)) true true l₁ l₂

theorem setUnion_eq (lt : α → α → Bool) (l₁ l₂ : List α) :
    setUnion lt l₁ l₂ = setOp (fun a b => unionStep (lt b a) (lt a b)) true true l₁ l₂ := rfl
theorem setIntersection_eq (lt : α → α → Bool) (l₁ l₂ : List α) :
    setIntersection lt l₁ l₂ = setOp (fun a b => intersectionStep (lt b a) (lt a b)) false false l₁ l₂ := rfl
theorem setDifference_eq (lt : α → α → Bool) (l₁ l₂ : List α) :
    setDifference lt l₁ l₂ = setOp (fun a b => differenceStep (lt b a) (lt a b)) true false l₁ l₂ := rfl
theorem setSymmetricDifference_eq (lt : α → α → Bool) (l₁ l₂ : List α) :
    setSymmetricDifference lt l₁ l₂ = setOp (fun a b => symmetricDifferenceStep (lt b a) (lt a b)) true true l₁ l₂ := rfl

/-- [set_union] `/3` Effects: the output is sorted. -/
theorem setUnion_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l₁ l₂ : List α)
    (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) : Sorted lt (setUnion lt l₁ l₂) := by
  refine setOp_sorted lt h (fun a b => unionStep (lt b a) (lt a b)) (fun a b => ?_) true true (l₁.length + l₂.length) l₁ l₂
    (Nat.le_refl _) hs₁ hs₂
  unfold SetStep.Valid
  cases h1 : lt b a
  · cases h2 : lt a b <;> simp only [unionStep, h1, h2]
  · simp only [unionStep, h1]
    exact h.asymm h1

/-- [set_intersection] `/3` Effects: the output is sorted. -/
theorem setIntersection_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l₁ l₂ : List α)
    (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) : Sorted lt (setIntersection lt l₁ l₂) := by
  refine setOp_sorted lt h (fun a b => intersectionStep (lt b a) (lt a b)) (fun a b => ?_) false false
    (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hs₁ hs₂
  unfold SetStep.Valid
  cases h1 : lt b a
  · cases h2 : lt a b <;> simp only [intersectionStep, h1, h2]
  · simp only [intersectionStep, h1]

/-- [set_difference] `/3` Effects: the output is sorted. -/
theorem setDifference_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l₁ l₂ : List α)
    (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) : Sorted lt (setDifference lt l₁ l₂) := by
  refine setOp_sorted lt h (fun a b => differenceStep (lt b a) (lt a b)) (fun a b => ?_) true false
    (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hs₁ hs₂
  unfold SetStep.Valid
  cases h1 : lt b a
  · cases h2 : lt a b <;> simp only [differenceStep, h1, h2]
  · simp only [differenceStep, h1]

/-- [set_symmetric_difference] `/3` Effects: the output is sorted. -/
theorem setSymmetricDifference_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l₁ l₂ : List α)
    (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) : Sorted lt (setSymmetricDifference lt l₁ l₂) := by
  refine setOp_sorted lt h (fun a b => symmetricDifferenceStep (lt b a) (lt a b)) (fun a b => ?_)
    true true (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hs₁ hs₂
  unfold SetStep.Valid
  cases h1 : lt b a
  · cases h2 : lt a b <;> simp only [symmetricDifferenceStep, h1, h2]
  · simp only [symmetricDifferenceStep, h1]
    exact h.asymm h1

/-- [algorithm.stable]: each operation is a shuffle of subsequences of its
inputs; elements kept from either range keep their relative order. -/
theorem setUnion_stable (lt : α → α → Bool) (l₁ l₂ : List α) :
    ∃ o₁ o₂ : List α, o₁ <+ l₁ ∧ o₂ <+ l₂ ∧ Shuffle (setUnion lt l₁ l₂) o₁ o₂ :=
  setOp_shuffle _ true true (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _)

theorem setIntersection_stable (lt : α → α → Bool) (l₁ l₂ : List α) :
    ∃ o₁ o₂ : List α, o₁ <+ l₁ ∧ o₂ <+ l₂ ∧ Shuffle (setIntersection lt l₁ l₂) o₁ o₂ :=
  setOp_shuffle _ false false (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _)

theorem setDifference_stable (lt : α → α → Bool) (l₁ l₂ : List α) :
    ∃ o₁ o₂ : List α, o₁ <+ l₁ ∧ o₂ <+ l₂ ∧ Shuffle (setDifference lt l₁ l₂) o₁ o₂ :=
  setOp_shuffle _ true false (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _)

theorem setSymmetricDifference_stable (lt : α → α → Bool) (l₁ l₂ : List α) :
    ∃ o₁ o₂ : List α, o₁ <+ l₁ ∧ o₂ <+ l₂ ∧ Shuffle (setSymmetricDifference lt l₁ l₂) o₁ o₂ :=
  setOp_shuffle _ true true (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _)

/-- `/4` Complexity: at most `2 * ((last1 - first1) + (last2 - last2)) - 1`
comparisons (and as many projections). -/
theorem setUnion_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    setOpCount lt unionStep l₁ l₂ ≤ 2 * (l₁.length + l₂.length) - 1 :=
  setOpCount_le' lt unionStep l₁ l₂

theorem setIntersection_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    setOpCount lt intersectionStep l₁ l₂ ≤ 2 * (l₁.length + l₂.length) - 1 :=
  setOpCount_le' lt intersectionStep l₁ l₂

theorem setDifference_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    setOpCount lt differenceStep l₁ l₂ ≤ 2 * (l₁.length + l₂.length) - 1 :=
  setOpCount_le' lt differenceStep l₁ l₂

theorem setSymmetricDifference_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    setOpCount lt symmetricDifferenceStep l₁ l₂ ≤ 2 * (l₁.length + l₂.length) - 1 :=
  setOpCount_le' lt symmetricDifferenceStep l₁ l₂

/-- Overloads of the four set operations: in `std`, `(first1, last1, first2,
last2, result)` with or without `comp`, and the parallel overloads with an
execution policy (freestanding-deleted) with or without `comp`; in `ranges`,
the iterator/sentinel form and the two-range form, each with `comp`, `proj1`
and `proj2`, and the parallel `result_last` forms (freestanding-deleted). -/
def setOpOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, false, false, true, false⟩,
   ⟨.std, true, false, false, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- The `result_last` overloads of the four set operations (parallel, in
namespace `ranges`), returning `{first1 + A, first2 + B, result_last}`. -/
def setOpResultLastOverloads : List Overload :=
  [⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- The specification of a set operation. -/
structure SetOpAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- Preconditions on the two ranges: both sorted. -/
  expects : List α → List α → Prop
  /-- The output range. -/
  result : List α → List α → List α
  /-- Complexity. -/
  complexity : Complexity

/-- Common complexity of the four set operations. -/
def setOpComplexity : Complexity :=
  { comparisons := some (fun n => 2 * n - 1), projections := some (fun n => 2 * n - 1) }

/-- [set_union] -/
def setUnionAlgorithm (lt : α → α → Bool) : SetOpAlgorithm α :=
  { overloads := setOpOverloads
    expects := fun l₁ l₂ => Sorted lt l₁ ∧ Sorted lt l₂
    result := setUnion lt
    complexity := setOpComplexity }

/-- [set_intersection] -/
def setIntersectionAlgorithm (lt : α → α → Bool) : SetOpAlgorithm α :=
  { overloads := setOpOverloads
    expects := fun l₁ l₂ => Sorted lt l₁ ∧ Sorted lt l₂
    result := setIntersection lt
    complexity := setOpComplexity }

/-- [set_difference] -/
def setDifferenceAlgorithm (lt : α → α → Bool) : SetOpAlgorithm α :=
  { overloads := setOpOverloads
    expects := fun l₁ l₂ => Sorted lt l₁ ∧ Sorted lt l₂
    result := setDifference lt
    complexity := setOpComplexity }

/-- [set_symmetric_difference] -/
def setSymmetricDifferenceAlgorithm (lt : α → α → Bool) : SetOpAlgorithm α :=
  { overloads := setOpOverloads
    expects := fun l₁ l₂ => Sorted lt l₁ ∧ Sorted lt l₂
    result := setSymmetricDifference lt
    complexity := setOpComplexity }

theorem setUnionAlgorithm_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l₁ l₂ : List α)
    (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    Sorted lt ((setUnionAlgorithm lt).result l₁ l₂) := setUnion_sorted lt h l₁ l₂ hs₁ hs₂

theorem setUnionAlgorithm_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    setOpCount lt unionStep l₁ l₂ ≤
      (setUnionAlgorithm lt).complexity.comparisons.getD id (l₁.length + l₂.length) := by
  simpa [setUnionAlgorithm, setOpComplexity] using setUnion_complexity lt l₁ l₂

theorem setIntersectionAlgorithm_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l₁ l₂ : List α)
    (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    Sorted lt ((setIntersectionAlgorithm lt).result l₁ l₂) := setIntersection_sorted lt h l₁ l₂ hs₁ hs₂

theorem setIntersectionAlgorithm_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    setOpCount lt intersectionStep l₁ l₂ ≤
      (setIntersectionAlgorithm lt).complexity.comparisons.getD id (l₁.length + l₂.length) := by
  simpa [setIntersectionAlgorithm, setOpComplexity] using setIntersection_complexity lt l₁ l₂

theorem setDifferenceAlgorithm_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l₁ l₂ : List α)
    (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    Sorted lt ((setDifferenceAlgorithm lt).result l₁ l₂) := setDifference_sorted lt h l₁ l₂ hs₁ hs₂

theorem setDifferenceAlgorithm_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    setOpCount lt differenceStep l₁ l₂ ≤
      (setDifferenceAlgorithm lt).complexity.comparisons.getD id (l₁.length + l₂.length) := by
  simpa [setDifferenceAlgorithm, setOpComplexity] using setDifference_complexity lt l₁ l₂

theorem setSymmetricDifferenceAlgorithm_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt)
    (l₁ l₂ : List α) (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    Sorted lt ((setSymmetricDifferenceAlgorithm lt).result l₁ l₂) :=
  setSymmetricDifference_sorted lt h l₁ l₂ hs₁ hs₂

theorem setSymmetricDifferenceAlgorithm_complexity (lt : α → α → Bool) (l₁ l₂ : List α) :
    setOpCount lt symmetricDifferenceStep l₁ l₂ ≤
      (setSymmetricDifferenceAlgorithm lt).complexity.comparisons.getD id (l₁.length + l₂.length) := by
  simpa [setSymmetricDifferenceAlgorithm, setOpComplexity]
    using setSymmetricDifference_complexity lt l₁ l₂

/-! ### Effects in terms of equivalence classes -/

/-- Boolean test for equivalence of `a` and `x`. -/
def equivB (lt : α → α → Bool) (a x : α) : Bool := !lt a x && !lt x a

theorem equivB_true_iff : equivB lt a x = true ↔ Equivalent lt a x := by
  simp [equivB, Equivalent, Bool.and_eq_true, Bool.not_eq_true']

/-- Number of elements of `l` that are equivalent to `a`. -/
def classCount (lt : α → α → Bool) (a : α) : List α → Nat
  | [] => 0
  | x :: l => (if equivB lt a x then 1 else 0) + classCount lt a l

theorem classCount_cons (lt : α → α → Bool) (a x : α) (l : List α) :
    classCount lt a (x :: l) = (if equivB lt a x then 1 else 0) + classCount lt a l := rfl

theorem classCount_cons_of_equiv {lt : α → α → Bool} {a x : α} (h : Equivalent lt a x) (l : List α) :
    classCount lt a (x :: l) = classCount lt a l + 1 := by
  simp [classCount_cons, equivB_true_iff.2 h, Nat.add_comm]

theorem classCount_cons_of_not_equiv {lt : α → α → Bool} {a x : α} (h : ¬ Equivalent lt a x) (l : List α) :
    classCount lt a (x :: l) = classCount lt a l := by
  have hb : equivB lt a x = false := by
    cases hb : equivB lt a x with
    | false => rfl
    | true => exact absurd (equivB_true_iff.1 hb) h
  simp [classCount_cons, hb]

theorem classCount_eq_zero_of_forall {lt : α → α → Bool} {a : α} {l : List α}
    (h : ∀ y ∈ l, ¬ Equivalent lt a y) : classCount lt a l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [classCount_cons_of_not_equiv (h y (List.mem_cons_self (a := y)))]
    exact ih (fun y' hy' => h y' (List.mem_cons_of_mem _ hy'))

/-- If `a < b` and `a` is equivalent to `x`, then nothing in `b :: l` (sorted)
is equivalent to `x`. -/
theorem classCount_lt_head (lt : α → α → Bool) (h : IsStrictWeakOrder lt) {a b x : α} (hab : lt a b = true)
    (hax : Equivalent lt x a) {l : List α} (hs : Sorted lt (b :: l)) :
    classCount lt x l = 0 ∧ ¬ Equivalent lt x b := by
  have hxa : Equivalent lt a x := hax.symm
  have hnb : ¬ Equivalent lt x b := by
    intro hxb
    have hab' : lt a b = false :=
      (h.equiv_trans a x b hxa.1 hxa.2 hxb.1 hxb.2).1
    rw [hab'] at hab; exact Bool.noConfusion hab
  refine ⟨classCount_eq_zero_of_forall ?_, hnb⟩
  intro y hy
  intro hxy
  have hle : lt y b = false := (List.pairwise_cons.mp hs).1 y hy
  have hay : lt a y = true := h.lt_le_of_lt hab hle
  have hab'' : lt a y = false := (h.equiv_trans a x y hxa.1 hxa.2 hxy.1 hxy.2).1
  rw [hab''] at hay; exact Bool.noConfusion hay

/-- Equivalent heads are equivalent to the same elements. -/
theorem equiv_head_iff (lt : α → α → Bool) (h : IsStrictWeakOrder lt) {a b : α}
    (hab : Equivalent lt a b) (x : α) :
    Equivalent lt x a ↔ Equivalent lt x b := by
  constructor
  · intro hxa
    have h1 : lt x b = false := (h.equiv_trans x a b hxa.1 hxa.2 hab.1 hab.2).1
    have h2 : lt b x = false := (h.equiv_trans b a x hab.2 hab.1 hxa.2 hxa.1).1
    exact ⟨h1, h2⟩
  · intro hxb
    have h1 : lt x a = false := (h.equiv_trans x b a hxb.1 hxb.2 hab.2 hab.1).1
    have h2 : lt a x = false := (h.equiv_trans a b x hab.1 hab.2 hxb.2 hxb.1).1
    exact ⟨h1, h2⟩

/-- [set_union] `/3` Effects: the number of copies of an element in the result
is the maximum of the numbers of copies in the two ranges. -/
theorem setUnion_classCount (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (x : α) :
    ∀ (fuel : Nat) (l₁ l₂ : List α), l₁.length + l₂.length ≤ fuel →
      Sorted lt l₁ → Sorted lt l₂ →
      classCount lt x (setUnion lt l₁ l₂) = max (classCount lt x l₁) (classCount lt x l₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => intro _ _; simp [setUnion, setOp, classCount]
      | cons b l₂ => simp at hf
    | cons a l₁ => cases l₂ <;> simp at hf
  | succ fuel ih =>
    intro l₁ l₂ hf hs₁ hs₂
    cases l₁ with
    | nil => simp [setUnion, setOp, classCount]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [setUnion, setOp, classCount]
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hsorted₁ : Sorted lt l₁ := (List.pairwise_cons.mp hs₁).2
        have hsorted₂ : Sorted lt l₂ := (List.pairwise_cons.mp hs₂).2
        rw [setUnion, setOp]
        split
        · rename_i hstep
          have hb := unionStep_copyFirst hstep
          have ih' := ih l₁ (b :: l₂) hf1 hsorted₁ hs₂
          rw [setUnion_eq] at ih'
          by_cases hax : Equivalent lt x a
          · have hk := classCount_lt_head lt h hb.2 hax hs₂
            rw [classCount_cons_of_equiv hax, ih', classCount_cons_of_not_equiv hk.2, classCount_cons_of_equiv hax, hk.1]
            omega
          · rw [classCount_cons_of_not_equiv hax, classCount_cons_of_not_equiv hax, ih']
        · rename_i hstep
          have hb := unionStep_copyFirstBoth hstep
          have hab : Equivalent lt a b := ⟨hb.2, hb.1⟩
          have ih' := ih l₁ l₂ hf3 hsorted₁ hsorted₂
          rw [setUnion_eq] at ih'
          by_cases hax : Equivalent lt x a
          · have hxb : Equivalent lt x b := (equiv_head_iff lt h hab x).1 hax
            rw [classCount_cons_of_equiv hax, ih', classCount_cons_of_equiv hax, classCount_cons_of_equiv hxb]
            omega
          · have hxb : ¬ Equivalent lt x b := fun hx => hax ((equiv_head_iff lt h hab x).2 hx)
            rw [classCount_cons_of_not_equiv hax, ih', classCount_cons_of_not_equiv hax, classCount_cons_of_not_equiv hxb]
        · rename_i hstep
          have hb := unionStep_copySecond hstep
          have ih' := ih (a :: l₁) l₂ hf2 hs₁ hsorted₂
          rw [setUnion_eq] at ih'
          by_cases hxb : Equivalent lt x b
          · have hk := classCount_lt_head lt h hb hxb hs₁
            rw [classCount_cons_of_equiv hxb, ih', classCount_cons_of_not_equiv hk.2, classCount_cons_of_equiv hxb, hk.1]
            omega
          · rw [classCount_cons_of_not_equiv hxb, classCount_cons_of_not_equiv hxb, ih']

        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [unionStep, h1, h2] at hstep <;> try cases hstep
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [unionStep, h1, h2] at hstep <;> try cases hstep
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [unionStep, h1, h2] at hstep <;> try cases hstep
/-- [set_intersection] `/3` Effects: the number of copies of an element in the
result is the minimum of the numbers of copies in the two ranges. -/

theorem setIntersection_classCount (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (x : α) :
    ∀ (fuel : Nat) (l₁ l₂ : List α), l₁.length + l₂.length ≤ fuel →
      Sorted lt l₁ → Sorted lt l₂ →
      classCount lt x (setIntersection lt l₁ l₂) = min (classCount lt x l₁) (classCount lt x l₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => intro _ _; simp [setIntersection, setOp, classCount]
      | cons b l₂ => simp at hf
    | cons a l₁ => cases l₂ <;> simp at hf
  | succ fuel ih =>
    intro l₁ l₂ hf hs₁ hs₂
    cases l₁ with
    | nil => simp [setIntersection, setOp, classCount]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [setIntersection, setOp, classCount]
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hsorted₁ : Sorted lt l₁ := (List.pairwise_cons.mp hs₁).2
        have hsorted₂ : Sorted lt l₂ := (List.pairwise_cons.mp hs₂).2
        rw [setIntersection, setOp]
        split
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [intersectionStep, h1, h2] at hstep <;> try cases hstep
        · rename_i hstep
          have hb := intersectionStep_copyFirstBoth hstep
          have hab : Equivalent lt a b := ⟨hb.2, hb.1⟩
          have ih' := ih l₁ l₂ hf3 hsorted₁ hsorted₂
          rw [setIntersection_eq] at ih'
          by_cases hax : Equivalent lt x a
          · have hxb : Equivalent lt x b := (equiv_head_iff lt h hab x).1 hax
            rw [classCount_cons_of_equiv hax, ih', classCount_cons_of_equiv hax, classCount_cons_of_equiv hxb]
            omega
          · have hxb : ¬ Equivalent lt x b := fun hx => hax ((equiv_head_iff lt h hab x).2 hx)
            rw [classCount_cons_of_not_equiv hax, ih', classCount_cons_of_not_equiv hax, classCount_cons_of_not_equiv hxb]
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [intersectionStep, h1, h2] at hstep <;> try cases hstep
        · rename_i hstep
          have hb := intersectionStep_skipFirst hstep
          have ih' := ih l₁ (b :: l₂) hf1 hsorted₁ hs₂
          rw [setIntersection_eq] at ih'
          by_cases hax : Equivalent lt x a
          · have hk := classCount_lt_head lt h hb.2 hax hs₂
            rw [classCount_cons_of_equiv hax, ih', classCount_cons_of_not_equiv hk.2, hk.1]
            omega
          · rw [ih', classCount_cons_of_not_equiv hax]
        · rename_i hstep
          have hb := intersectionStep_skipSecond hstep
          have ih' := ih (a :: l₁) l₂ hf2 hs₁ hsorted₂
          rw [setIntersection_eq] at ih'
          by_cases hxb : Equivalent lt x b
          · have hk := classCount_lt_head lt h hb hxb hs₁
            rw [ih', classCount_cons_of_not_equiv hk.2, classCount_cons_of_equiv hxb]
            omega
          · rw [ih', classCount_cons_of_not_equiv hxb]
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [intersectionStep, h1, h2] at hstep <;> try cases hstep

/-- [set_difference] `/3` Effects: the number of copies of an element in the
result is the number of copies in the first range in excess of those in the
second range. -/
theorem setDifference_classCount (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (x : α) :
    ∀ (fuel : Nat) (l₁ l₂ : List α), l₁.length + l₂.length ≤ fuel →
      Sorted lt l₁ → Sorted lt l₂ →
      classCount lt x (setDifference lt l₁ l₂) = classCount lt x l₁ - classCount lt x l₂ := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => intro _ _; simp [setDifference, setOp, classCount]
      | cons b l₂ => simp at hf
    | cons a l₁ => cases l₂ <;> simp at hf
  | succ fuel ih =>
    intro l₁ l₂ hf hs₁ hs₂
    cases l₁ with
    | nil => simp [setDifference, setOp, classCount]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [setDifference, setOp, classCount]
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hsorted₁ : Sorted lt l₁ := (List.pairwise_cons.mp hs₁).2
        have hsorted₂ : Sorted lt l₂ := (List.pairwise_cons.mp hs₂).2
        rw [setDifference, setOp]
        split
        · rename_i hstep
          have hb := differenceStep_copyFirst hstep
          have ih' := ih l₁ (b :: l₂) hf1 hsorted₁ hs₂
          rw [setDifference_eq] at ih'
          by_cases hax : Equivalent lt x a
          · have hk := classCount_lt_head lt h hb.2 hax hs₂
            rw [classCount_cons_of_equiv hax, ih', classCount_cons_of_not_equiv hk.2, classCount_cons_of_equiv hax, hk.1]
            omega
          · rw [classCount_cons_of_not_equiv hax, classCount_cons_of_not_equiv hax, ih']
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [differenceStep, h1, h2] at hstep <;> try cases hstep
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [differenceStep, h1, h2] at hstep <;> try cases hstep
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [differenceStep, h1, h2] at hstep <;> try cases hstep
        · rename_i hstep
          have hb := differenceStep_skipSecond hstep
          have ih' := ih (a :: l₁) l₂ hf2 hs₁ hsorted₂
          rw [setDifference_eq] at ih'
          by_cases hxb : Equivalent lt x b
          · have hk := classCount_lt_head lt h hb hxb hs₁
            rw [ih', classCount_cons_of_not_equiv hk.2, classCount_cons_of_equiv hxb]
            omega
          · rw [ih', classCount_cons_of_not_equiv hxb]
        · rename_i hstep
          have hb := differenceStep_skipBoth hstep
          have hab : Equivalent lt a b := ⟨hb.2, hb.1⟩
          have ih' := ih l₁ l₂ hf3 hsorted₁ hsorted₂
          rw [setDifference_eq] at ih'
          by_cases hax : Equivalent lt x a
          · have hxb : Equivalent lt x b := (equiv_head_iff lt h hab x).1 hax
            rw [classCount_cons_of_equiv hax, ih', classCount_cons_of_equiv hxb]
            omega
          · have hxb : ¬ Equivalent lt x b := fun hx => hax ((equiv_head_iff lt h hab x).2 hx)
            rw [classCount_cons_of_not_equiv hax, ih', classCount_cons_of_not_equiv hxb]

/-- [set_symmetric_difference] `/3` Effects: the number of copies of an element
in the result is the absolute difference of the numbers of copies in the two
ranges. -/
theorem setSymmetricDifference_classCount (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (x : α) :
    ∀ (fuel : Nat) (l₁ l₂ : List α), l₁.length + l₂.length ≤ fuel →
      Sorted lt l₁ → Sorted lt l₂ →
      classCount lt x (setSymmetricDifference lt l₁ l₂) =
        (classCount lt x l₁ - classCount lt x l₂) + (classCount lt x l₂ - classCount lt x l₁) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l₁ l₂ hf
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => intro _ _; simp [setSymmetricDifference, setOp, classCount]
      | cons b l₂ => simp at hf
    | cons a l₁ => cases l₂ <;> simp at hf
  | succ fuel ih =>
    intro l₁ l₂ hf hs₁ hs₂
    cases l₁ with
    | nil => simp [setSymmetricDifference, setOp, classCount]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [setSymmetricDifference, setOp, classCount]
      | cons b l₂ =>
        have hf1 : l₁.length + (l₂.length + 1) ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf2 : (l₁.length + 1) + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hf3 : l₁.length + l₂.length ≤ fuel := by
          cases l₂ <;> simp only [List.length_nil, List.length_cons] at hf ⊢ <;> omega
        have hsorted₁ : Sorted lt l₁ := (List.pairwise_cons.mp hs₁).2
        have hsorted₂ : Sorted lt l₂ := (List.pairwise_cons.mp hs₂).2
        rw [setSymmetricDifference, setOp]
        split
        · rename_i hstep
          have hb := symmetricDifferenceStep_copyFirst hstep
          have ih' := ih l₁ (b :: l₂) hf1 hsorted₁ hs₂
          rw [setSymmetricDifference_eq] at ih'
          by_cases hax : Equivalent lt x a
          · have hk := classCount_lt_head lt h hb.2 hax hs₂
            rw [classCount_cons_of_equiv hax, ih', classCount_cons_of_not_equiv hk.2, classCount_cons_of_equiv hax, hk.1]
            omega
          · rw [classCount_cons_of_not_equiv hax, classCount_cons_of_not_equiv hax, ih']
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [symmetricDifferenceStep, h1, h2] at hstep <;> try cases hstep
        · rename_i hstep
          have hb := symmetricDifferenceStep_copySecond hstep
          have ih' := ih (a :: l₁) l₂ hf2 hs₁ hsorted₂
          rw [setSymmetricDifference_eq] at ih'
          by_cases hxb : Equivalent lt x b
          · have hk := classCount_lt_head lt h hb hxb hs₁
            rw [classCount_cons_of_equiv hxb, ih', classCount_cons_of_not_equiv hk.2, classCount_cons_of_equiv hxb, hk.1]
            omega
          · rw [classCount_cons_of_not_equiv hxb, classCount_cons_of_not_equiv hxb, ih']
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [symmetricDifferenceStep, h1, h2] at hstep <;> try cases hstep
        · exfalso
          rename_i hstep
          cases h1 : lt b a <;> cases h2 : lt a b <;>
            simp only [symmetricDifferenceStep, h1, h2] at hstep <;> try cases hstep
        · rename_i hstep
          have hb := symmetricDifferenceStep_skipBoth hstep
          have hab : Equivalent lt a b := ⟨hb.2, hb.1⟩
          have ih' := ih l₁ l₂ hf3 hsorted₁ hsorted₂
          rw [setSymmetricDifference_eq] at ih'
          by_cases hax : Equivalent lt x a
          · have hxb : Equivalent lt x b := (equiv_head_iff lt h hab x).1 hax
            rw [classCount_cons_of_equiv hax, ih', classCount_cons_of_equiv hxb]
            omega
          · have hxb : ¬ Equivalent lt x b := fun hx => hax ((equiv_head_iff lt h hab x).2 hx)
            rw [classCount_cons_of_not_equiv hax, ih', classCount_cons_of_not_equiv hxb]

/-- The set operation algorithms compute the stated class counts. -/
theorem setUnionAlgorithm_classCount (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (x : α)
    (l₁ l₂ : List α) (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    classCount lt x ((setUnionAlgorithm lt).result l₁ l₂) =
      max (classCount lt x l₁) (classCount lt x l₂) :=
  setUnion_classCount lt h x (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hs₁ hs₂

theorem setIntersectionAlgorithm_classCount (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (x : α)
    (l₁ l₂ : List α) (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    classCount lt x ((setIntersectionAlgorithm lt).result l₁ l₂) =
      min (classCount lt x l₁) (classCount lt x l₂) :=
  setIntersection_classCount lt h x (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hs₁ hs₂

theorem setDifferenceAlgorithm_classCount (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (x : α)
    (l₁ l₂ : List α) (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    classCount lt x ((setDifferenceAlgorithm lt).result l₁ l₂) =
      classCount lt x l₁ - classCount lt x l₂ :=
  setDifference_classCount lt h x (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hs₁ hs₂

theorem setSymmetricDifferenceAlgorithm_classCount (lt : α → α → Bool) (h : IsStrictWeakOrder lt)
    (x : α) (l₁ l₂ : List α) (hs₁ : Sorted lt l₁) (hs₂ : Sorted lt l₂) :
    classCount lt x ((setSymmetricDifferenceAlgorithm lt).result l₁ l₂) =
      (classCount lt x l₁ - classCount lt x l₂) + (classCount lt x l₂ - classCount lt x l₁) :=
  setSymmetricDifference_classCount lt h x (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hs₁ hs₂

end CppStd.Algorithms.Part05
