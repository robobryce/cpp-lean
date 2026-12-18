import CppStd.Algorithms.Part06.MinMax

/-!
# [alg.clamp] Bounded value
-/

namespace CppStd.Algorithms.Part06

variable {α β : Type}

/-- `std::clamp(v, lo, hi)`, `ranges::clamp(v, lo, hi)` ([alg.clamp]/3):
`lo` if `v < lo`, `hi` if `hi < v`, otherwise `v`. -/
def clamp (comp : Comparator α) (v lo hi : α) : α :=
  if comp v lo = true then lo else if comp hi v = true then hi else v

/-- `clamp` with comparator and projection: `bool(invoke(comp, invoke(proj, a), invoke(proj, b)))`. -/
def clampProj (proj : Projection α β) (comp : Comparator β) (v lo hi : α) : α :=
  clamp (compareProj proj comp) v lo hi

/-- [alg.clamp]/1: for the overloads with no `comp`, `comp` is `less{}` and for
the overloads with no `proj`, `proj` is `identity{}`. -/
theorem clampProj_id (comp : Comparator α) (v lo hi : α) :
    clampProj id comp v lo hi = clamp comp v lo hi := rfl

/-- [alg.clamp]/2 Precondition: `bool(invoke(comp, invoke(proj, hi), invoke(proj, lo)))`
is `false` (i.e. `¬ hi < lo`). -/
def ClampPrecondition (comp : Comparator α) (lo hi : α) : Prop := comp hi lo = false

/-- [alg.clamp]/2: for the first form, `T` meets the Cpp17 `LessThanComparable`
requirements; its `operator<` is the comparator. -/
def clampDefault (L : LessThanComparable α) (v lo hi : α) : α := clamp L.lt v lo hi

/-- [alg.clamp]/3: the three cases of the return value. -/
theorem clamp_spec (comp : Comparator α) (v lo hi : α) :
    (comp v lo = true ∧ clamp comp v lo hi = lo) ∨
    (comp v lo = false ∧ comp hi v = true ∧ clamp comp v lo hi = hi) ∨
    (comp v lo = false ∧ comp hi v = false ∧ clamp comp v lo hi = v) := by
  unfold clamp
  split
  · rename_i h1; exact Or.inl ⟨h1, rfl⟩
  · rename_i h1
    have h1' : comp v lo = false := by
      cases hc : comp v lo with
      | true => exact absurd hc h1
      | false => rfl
    split
    · rename_i h2; exact Or.inr (Or.inl ⟨h1', h2, rfl⟩)
    · rename_i h2
      have h2' : comp hi v = false := by
        cases hc : comp hi v with
        | true => exact absurd hc h2
        | false => rfl
      exact Or.inr (Or.inr ⟨h1', h2', rfl⟩)

/-- Under the precondition `¬ hi < lo` and a strict weak order, `clamp` returns a
value between `lo` and `hi` inclusive: `¬ clamp < lo` and `¬ hi < clamp`. -/
theorem clamp_bounded (H : IsStrictWeakOrder comp) {lo hi : α} (hpre : ClampPrecondition comp lo hi)
    (v : α) :
    comp (clamp comp v lo hi) lo = false ∧ comp hi (clamp comp v lo hi) = false := by
  unfold clamp
  split
  · exact ⟨IsStrictWeakOrder.irrefl H lo, hpre⟩
  · split
    · exact ⟨hpre, IsStrictWeakOrder.irrefl H hi⟩
    · rename_i h1 h2
      have h1' : comp v lo = false := by
        cases hc : comp v lo with
        | true => exact absurd hc h1
        | false => rfl
      have h2' : comp hi v = false := by
        cases hc : comp hi v with
        | true => exact absurd hc h2
        | false => rfl
      exact ⟨h1', h2'⟩

/-- [alg.clamp]/5 Complexity: at most two comparisons and three applications of
the projection. The counted version evaluates `proj v` once and `proj lo`,
`proj hi` as needed. -/
def clampCounted (proj : Projection α β) (comp : Comparator β) (v lo hi : α) : α × Nat × Nat :=
  let pv := proj v
  if comp pv (proj lo) = true then (lo, 1, 2)
  else if comp (proj hi) pv = true then (hi, 2, 3) else (v, 2, 3)

/-- The counted version computes `clamp` and performs at most two comparisons
and three projections. -/
theorem clampCounted_spec (proj : Projection α β) (comp : Comparator β) (v lo hi : α) :
    (clampCounted proj comp v lo hi).1 = clampProj proj comp v lo hi ∧
    (clampCounted proj comp v lo hi).2.1 ≤ 2 ∧ (clampCounted proj comp v lo hi).2.2 ≤ 3 := by
  cases h1 : comp (proj v) (proj lo) with
  | true => simp [clampCounted, clampProj, clamp, compareProj, h1]
  | false =>
    cases h2 : comp (proj hi) (proj v) with
    | true => simp [clampCounted, clampProj, clamp, compareProj, h1, h2]
    | false => simp [clampCounted, clampProj, clamp, compareProj, h1, h2]

/-- Overloads of `clamp` ([alg.clamp]/0). -/
def clampOverloads : List Overload :=
  [ { ns := .std, params := [TemplateParam.tLt], hasCompare := false },
    { ns := .std, params := [TemplateParam.tLt, TemplateParam.cmp] },
    { ns := .ranges, params := [TemplateParam.t, TemplateParam.proj, TemplateParam.comp], hasProj := true } ]

#guard clamp lessNat 2 5 7 = 5
#guard clamp (fun a b : Int => decide (a < b)) 10 0 7 = 7
#guard clamp (fun a b : Int => decide (a < b)) 3 0 7 = 3
#guard (clampCounted id lessNat 3 1 5).2 = (2, 3)
#guard (clampCounted id lessNat 0 1 5).2 = (1, 2)

end CppStd.Algorithms.Part06
