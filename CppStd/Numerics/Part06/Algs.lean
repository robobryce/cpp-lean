/-
Numerics-06: BLAS 1 algorithms ([linalg.algs.reqs], [linalg.algs.blas1]).

The in-place algorithms are modelled as transformations of the abstract store
`Store α` (see `Mdspan.lean`): each writes one output element per step, in
sequence, through the output view's offsets.  The pure algorithms (dot
products, norms) are modelled with the generalized sums of `Reqs.lean`.
-/
import CppStd.Numerics.Part06.Transforms

open CppStd

namespace CppStd.Numerics.Part06

/-! ### [linalg.algs.reqs] Algorithm requirements based on template parameter name -/

/-- An expectation on the arguments of an algorithm (`Expects` clauses) whose
violation makes the behavior undefined; expectations are not translation
rules, so they carry a behavior class instead of a `Conformance`. -/
structure Expectation where
  holds : Prop
  onViolation : BehaviorClass := .undefined

/-- [linalg.algs.reqs]/1 (first bullet): `is_execution_policy<ExecutionPolicy>::value`
is `true` for every template parameter named `ExecutionPolicy`. -/
def executionPolicyRequirement (t : TypeDesc) : Requirement where
  holds := t.is_execution_policy
  onViolation := .illFormedNDR

/-- [linalg.algs.reqs]/1 (second bullet): `Real` is a type such that
`complex<Real>` is specified ([complex.numbers.general]): the arithmetic of
`complex<Real>` is given in terms of that of `Real`. -/
structure RealSpec (Real : Type) where
  add : Real → Real → Real
  sub : Real → Real → Real
  mul : Real → Real → Real
  neg : Real → Real

def intRealSpec : RealSpec Int where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := Neg.neg

/-- From a specified `Real` one gets the operations of `complex<Real>`
([complex.numbers.general] member functions). -/
def RealSpec.complexAdd (S : RealSpec Real) : Complex Real → Complex Real → Complex Real :=
  fun z w => Complex.mk (S.add z.re w.re) (S.add z.im w.im)

/-- [linalg.algs.reqs]/1 (third bullet): `Triangle` is either
`upper_triangle_t` or `lower_triangle_t`; the tag type has exactly these two
values. -/
theorem triangle_is_upper_or_lower (t : Triangle) : t = .upper ∨ t = .lower := by
  cases t <;> simp

/-- [linalg.algs.reqs]/1 (fourth bullet): `DiagonalStorage` is either
`implicit_unit_diagonal_t` or `explicit_diagonal_t`. -/
theorem diagonal_is_implicit_or_explicit (d : Diagonal) :
    d = .implicitUnit ∨ d = .explicit := by
  cases d <;> simp

/-! ### [linalg.algs.blas1.complexity] Complexity -/

/-- The maximum product of extents of any `mdspan` parameter of an algorithm. -/
def maxProduct (vs : List (View α)) : Nat :=
  (vs.map (fun v => v.extents.product)).foldl max 0

theorem foldl_max_ge : ∀ (m : Nat) (l : List Nat), m ≤ l.foldl max m := by
  intro m l
  induction l generalizing m with
  | nil => exact Nat.le_refl m
  | cons a l ih => rw [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- Every element of a list is bounded by its running maximum. -/
theorem le_foldl_max_of_mem : ∀ (b : Nat) (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldl max b := by
  intro b l
  induction l generalizing b with
  | nil => intro x h; exact absurd h List.not_mem_nil
  | cons a l ih =>
    intro x h
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge _ l)
    · exact ih _ x h'

/-- Every parameter's product of extents is bounded by the maximum. -/
theorem product_le_maxProduct {vs : List (View α)} {v : View α} (h : v ∈ vs) :
    v.extents.product ≤ maxProduct vs := by
  rw [maxProduct]
  exact le_foldl_max_of_mem 0 _ _ (List.mem_map.2 ⟨v, h, rfl⟩)

/-- The product of extents of a rank-`1` extent list is its single extent. -/
theorem product_of_rank_one {e : Extents} (h : e.rank = 1) : e.product = e.extent 0 := by
  match e with
  | [x] => simp [Extents.product, Extents.extent, List.prod_cons, List.prod_nil]
  | [] => exact absurd h (by simp [Extents.rank])
  | a :: b :: l => exact absurd h (by simp [Extents.rank])

/-- [linalg.algs.blas1.complexity]/1: an algorithm whose number of `mdspan`
accesses and arithmetic operations is `accesses` performs a count linear in
the maximum product of extents of its `mdspan` parameters `vs`. -/
def ComplexityLinear (vs : List (View α)) (accesses : Nat) : Prop :=
  ∃ c : Nat, accesses ≤ c * maxProduct vs

/-- A count bounded by a multiple of the product of extents of one parameter is
linear in the maximum product. -/
theorem ComplexityLinear.of_mul {vs : List (View α)} {v : View α} (hv : v ∈ vs) (k : Nat)
    {accesses : Nat} (h : accesses ≤ k * v.extents.product) : ComplexityLinear vs accesses :=
  ⟨k, Nat.le_trans h (Nat.mul_le_mul_left k (product_le_maxProduct hv))⟩

/-! ### In-place elementwise transformations of the store -/

/-- Uniqueness of a view on its domain, phrased with offsets. -/
theorem View.uniqueOn' {v : View α} (hU : v.UniqueOn) {i j : List Nat} (hi : v.InDomain i)
    (hj : v.InDomain j) (h : v.offset i = v.offset j) : i = j :=
  hU i j hi hj (Nat.add_left_cancel h)

/-- `σ[p ↦ v]`: the store with element `p` replaced by `v`. -/
def Store.update (σ : Store α) (p : Nat) (v : α) : Store α :=
  fun q => if q = p then v else σ q

theorem Store.update_self (σ : Store α) (p : Nat) (v : α) : Store.update σ p v p = v := by
  simp [Store.update]

theorem Store.update_ne {σ : Store α} {p q : Nat} (h : q ≠ p) (v : α) :
    Store.update σ p v q = σ q := by
  simp [Store.update, h]

/-- Sequentially, for every index `idx` of `l` (in order), write
`g σ idx` through the output view `out`, where `g` reads the current store. -/
def foldUpdates (out : View α) (g : Store α → List Nat → α) (l : List (List Nat))
    (σ : Store α) : Store α :=
  l.foldl (fun σ idx => Store.update σ (out.offset idx) (g σ idx)) σ

theorem foldUpdates_nil (out : View α) (g : Store α → List Nat → α) (σ : Store α) :
    foldUpdates out g [] σ = σ := rfl

theorem foldUpdates_cons (out : View α) (g : Store α → List Nat → α) (jdx : List Nat)
    (l : List (List Nat)) (σ : Store α) :
    foldUpdates out g (jdx :: l) σ =
      foldUpdates out g l (Store.update σ (out.offset jdx) (g σ jdx)) := rfl

/-- Positions not written by any step of `foldUpdates` keep their value. -/
theorem foldUpdates_out (out : View α) (g : Store α → List Nat → α) :
    ∀ (l : List (List Nat)) (σ : Store α) (p : Nat), (∀ idx ∈ l, out.offset idx ≠ p) →
      foldUpdates out g l σ p = σ p := by
  intro l
  induction l with
  | nil => intro σ p _; rfl
  | cons idx l ih =>
    intro σ p h
    rw [foldUpdates_cons, ih _ _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact Store.update_ne (h idx List.mem_cons_self).symm _

/-- After `foldUpdates`, the element at `out.offset idx` for `idx ∈ l` is the
value written at the step for `idx`: the store just before that step is the
result of the steps for the preceding indices `l₁`.  This only needs `out` to
be unique on its domain and `l` to have no duplicate indices. -/
theorem foldUpdates_at (out : View α) (g : Store α → List Nat → α) (hU : out.UniqueOn) :
    ∀ (l : List (List Nat)) (σ : Store α) (idx : List Nat), idx ∈ l →
      (∀ j ∈ l, out.InDomain j) → l.Pairwise (· ≠ ·) →
      ∃ l₁ l₂, l = l₁ ++ idx :: l₂ ∧
        foldUpdates out g l σ (out.offset idx) = g (foldUpdates out g l₁ σ) idx := by
  intro l
  induction l with
  | nil => intro σ idx hl; exact absurd hl List.not_mem_nil
  | cons jdx l ih =>
    intro σ idx hl hIn hnd
    by_cases hj : idx = jdx
    · subst hj
      have hmem : ∀ j ∈ l, idx ≠ j := (List.pairwise_cons.1 hnd).1
      have hIn' : ∀ j ∈ l, out.InDomain j := fun j hj => hIn j (List.mem_cons_of_mem _ hj)
      refine ⟨[], l, rfl, ?_⟩
      rw [foldUpdates_cons]
      rw [foldUpdates_out out g l _ (out.offset idx)
        (fun j hj hne => hmem j hj
          (View.uniqueOn' hU (hIn idx List.mem_cons_self) (hIn' j hj) hne.symm))]
      rw [foldUpdates_nil, Store.update_self]
    · have hl' : idx ∈ l := (List.mem_cons.1 hl).resolve_left hj
      obtain ⟨l₁, l₂, hrfl, hval⟩ :=
        ih (Store.update σ (out.offset jdx) (g σ jdx)) idx hl'
          (fun j hj => hIn j (List.mem_cons_of_mem _ hj)) (List.pairwise_cons.1 hnd).2
      refine ⟨jdx :: l₁, l₂, by rw [hrfl, List.cons_append], ?_⟩
      simp only [foldUpdates_cons]
      exact hval

/-- The elements of `l₁` precede `idx` in `l₁ ++ idx :: l₂`, so with no
duplicates they differ from `idx`. -/
theorem ne_of_mem_of_pairwise_append {l₁ l₂ : List (List Nat)} {idx : List Nat}
    (hnd : (l₁ ++ idx :: l₂).Pairwise (· ≠ ·)) {j : List Nat} (hj : j ∈ l₁) : j ≠ idx :=
  fun h => (List.pairwise_append.1 hnd).2.2 j hj idx List.mem_cons_self h

/-- If every position read by `g` at `idx` is written by no step of `l` other
than the step for `idx`, the value written at `idx` is computed from the
original store. -/
theorem foldUpdates_effect (out : View α) (g : Store α → List Nat → α) (hU : out.UniqueOn)
    (l : List (List Nat)) (σ : Store α) (idx : List Nat) (reads : List Nat)
    (hl : idx ∈ l) (hIn : ∀ j ∈ l, out.InDomain j) (hnd : l.Pairwise (· ≠ ·))
    (hg : ∀ σ σ' : Store α, (∀ p ∈ reads, σ p = σ' p) → g σ idx = g σ' idx)
    (hread : ∀ j ∈ l, j ≠ idx → ∀ p ∈ reads, out.offset j ≠ p) :
    foldUpdates out g l σ (out.offset idx) = g σ idx := by
  obtain ⟨l₁, l₂, hrfl, hval⟩ := foldUpdates_at out g hU l σ idx hl hIn hnd
  subst hrfl
  rw [hval, hg _ _ (fun p hp =>
    foldUpdates_out out g l₁ _ _ (fun j hj =>
      hread j (List.mem_append_left _ hj) (ne_of_mem_of_pairwise_append hnd hj) p hp))]

/-- Sequentially, for every index `idx` of `l`, write `g1 σ idx` through `out1`
and then `g2 σ idx` through `out2` (both read the current store). -/
def foldUpdates2 (out1 out2 : View α) (g1 g2 : Store α → List Nat → α) (l : List (List Nat))
    (σ : Store α) : Store α :=
  l.foldl (fun σ idx =>
    Store.update (Store.update σ (out1.offset idx) (g1 σ idx)) (out2.offset idx) (g2 σ idx)) σ

theorem foldUpdates2_nil (out1 out2 : View α) (g1 g2 : Store α → List Nat → α) (σ : Store α) :
    foldUpdates2 out1 out2 g1 g2 [] σ = σ := rfl

theorem foldUpdates2_cons (out1 out2 : View α) (g1 g2 : Store α → List Nat → α) (jdx : List Nat)
    (l : List (List Nat)) (σ : Store α) :
    foldUpdates2 out1 out2 g1 g2 (jdx :: l) σ =
      foldUpdates2 out1 out2 g1 g2 l
        (Store.update (Store.update σ (out1.offset jdx) (g1 σ jdx)) (out2.offset jdx) (g2 σ jdx)) :=
  rfl

/-- Positions written by no step keep their value. -/
theorem foldUpdates2_out (out1 out2 : View α) (g1 g2 : Store α → List Nat → α) :
    ∀ (l : List (List Nat)) (σ : Store α) (p : Nat),
      (∀ idx ∈ l, out1.offset idx ≠ p ∧ out2.offset idx ≠ p) →
      foldUpdates2 out1 out2 g1 g2 l σ p = σ p := by
  intro l
  induction l with
  | nil => intro σ p _; rfl
  | cons idx l ih =>
    intro σ p h
    rw [foldUpdates2_cons, ih _ _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rw [Store.update_ne ((h idx List.mem_cons_self).2).symm,
      Store.update_ne ((h idx List.mem_cons_self).1).symm]

/-- The two values written at the step for `idx` survive all other steps, so
each is computed from the store just before that step. -/
theorem foldUpdates2_at (out1 out2 : View α) (g1 g2 : Store α → List Nat → α)
    (hU1 : out1.UniqueOn) (hU2 : out2.UniqueOn) :
    ∀ (l : List (List Nat)) (σ : Store α) (idx : List Nat), idx ∈ l →
      (∀ j ∈ l, out1.InDomain j ∧ out2.InDomain j) →
      (∀ j ∈ l, ∀ j' ∈ l, out2.offset j ≠ out1.offset j') → l.Pairwise (· ≠ ·) →
      ∃ l₁ l₂, l = l₁ ++ idx :: l₂ ∧
        foldUpdates2 out1 out2 g1 g2 l σ (out1.offset idx) = g1 (foldUpdates2 out1 out2 g1 g2 l₁ σ) idx ∧
        foldUpdates2 out1 out2 g1 g2 l σ (out2.offset idx) = g2 (foldUpdates2 out1 out2 g1 g2 l₁ σ) idx := by
  intro l
  induction l with
  | nil => intro σ idx hl; exact absurd hl List.not_mem_nil
  | cons jdx l ih =>
    intro σ idx hl hIn hdis hnd
    by_cases hj : idx = jdx
    · subst hj
      have hmem : ∀ j ∈ l, idx ≠ j := (List.pairwise_cons.1 hnd).1
      have hIn' : ∀ j ∈ l, out1.InDomain j ∧ out2.InDomain j :=
        fun j hj => hIn j (List.mem_cons_of_mem _ hj)
      have hdis' : ∀ j ∈ idx :: l, ∀ j' ∈ idx :: l, out2.offset j ≠ out1.offset j' := hdis
      have hdisidx := hdis idx List.mem_cons_self idx List.mem_cons_self
      refine ⟨[], l, rfl, ?_, ?_⟩
      · rw [foldUpdates2_cons]
        rw [foldUpdates2_out out1 out2 g1 g2 l _ (out1.offset idx)
          (fun j hj => ⟨fun h => hmem j hj
            (View.uniqueOn' hU1 (hIn idx List.mem_cons_self).1 (hIn' j hj).1 h.symm),
            fun h => hdis' j (List.mem_cons_of_mem _ hj) idx List.mem_cons_self h⟩),
          Store.update_ne hdisidx.symm, Store.update_self]
        rw [foldUpdates2_nil]
      · rw [foldUpdates2_cons]
        rw [foldUpdates2_out out1 out2 g1 g2 l _ (out2.offset idx)
          (fun j hj => ⟨fun h => (hdis' idx List.mem_cons_self j (List.mem_cons_of_mem _ hj)).symm h,
            fun h => hmem j hj
              (View.uniqueOn' hU2 (hIn idx List.mem_cons_self).2 (hIn' j hj).2 h.symm)⟩),
          Store.update_self]
        rw [foldUpdates2_nil]
    · have hl' : idx ∈ l := (List.mem_cons.1 hl).resolve_left hj
      obtain ⟨l₁, l₂, hrfl, hv1, hv2⟩ :=
        ih (Store.update (Store.update σ (out1.offset jdx) (g1 σ jdx)) (out2.offset jdx) (g2 σ jdx)) idx
          hl' (fun j hj => hIn j (List.mem_cons_of_mem _ hj))
          (fun j hj j' hj' => hdis j (List.mem_cons_of_mem _ hj) j' (List.mem_cons_of_mem _ hj'))
          (List.pairwise_cons.1 hnd).2
      refine ⟨jdx :: l₁, l₂, by rw [hrfl, List.cons_append], ?_, ?_⟩
      · simp only [foldUpdates2_cons]; exact hv1
      · simp only [foldUpdates2_cons]; exact hv2

/-- If every position read by `g1`, `g2` at `idx` is written by no step of `l`
other than the step for `idx`, both values written at `idx` are computed from
the original store. -/
theorem foldUpdates2_effect (out1 out2 : View α) (g1 g2 : Store α → List Nat → α)
    (hU1 : out1.UniqueOn) (hU2 : out2.UniqueOn) (l : List (List Nat)) (σ : Store α)
    (idx : List Nat) (reads : List Nat) (hl : idx ∈ l)
    (hIn : ∀ j ∈ l, out1.InDomain j ∧ out2.InDomain j)
    (hdis : ∀ j ∈ l, ∀ j' ∈ l, out2.offset j ≠ out1.offset j') (hnd : l.Pairwise (· ≠ ·))
    (hg : ∀ σ σ' : Store α, (∀ p ∈ reads, σ p = σ' p) → g1 σ idx = g1 σ' idx ∧ g2 σ idx = g2 σ' idx)
    (hread : ∀ j ∈ l, j ≠ idx → ∀ p ∈ reads, out1.offset j ≠ p ∧ out2.offset j ≠ p) :
    foldUpdates2 out1 out2 g1 g2 l σ (out1.offset idx) = g1 σ idx ∧
      foldUpdates2 out1 out2 g1 g2 l σ (out2.offset idx) = g2 σ idx := by
  obtain ⟨l₁, l₂, hrfl, hv1, hv2⟩ := foldUpdates2_at out1 out2 g1 g2 hU1 hU2 l σ idx hl hIn hdis hnd
  subst hrfl
  have hagree : ∀ p ∈ reads, foldUpdates2 out1 out2 g1 g2 l₁ σ p = σ p := fun p hp =>
    foldUpdates2_out out1 out2 g1 g2 l₁ σ p (fun j hj =>
      ⟨hread j (List.mem_append_left _ hj) (ne_of_mem_of_pairwise_append hnd hj) p hp |>.1,
        hread j (List.mem_append_left _ hj) (ne_of_mem_of_pairwise_append hnd hj) p hp |>.2⟩)
  obtain ⟨e1, e2⟩ := hg _ _ hagree
  rw [hv1, e1, hv2, e2]
  exact ⟨rfl, rfl⟩

/-! ### Index lists -/

/-- `List.range N` has no duplicates. -/
theorem range_pairwise (N : Nat) : (List.range N).Pairwise (· ≠ ·) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    have := List.mem_range.1 hx
    omega

/-- The indices of a rank-`1` view: `[i]` is in the domain iff `i < extent(0)`. -/
theorem inDomain_vec {v : View α} (h : v.rank = 1) (i : Nat) :
    v.InDomain [i] ↔ i < v.extent 0 := by
  have h' : v.extents.rank = 1 := h
  rw [View.InDomain, Extents.inDomain_iff, h']
  constructor
  · intro hh
    exact hh.2 0 (by omega)
  · intro hi
    refine ⟨rfl, fun r hr => ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0
    exact hi

/-- The indices of a rank-`2` view: `[i, j]` is in the domain iff
`i < extent(0)` and `j < extent(1)`. -/
theorem inDomain_mat {v : View α} (h : v.rank = 2) (i j : Nat) :
    v.InDomain [i, j] ↔ i < v.extent 0 ∧ j < v.extent 1 := by
  have h' : v.extents.rank = 2 := h
  rw [View.InDomain, Extents.inDomain_iff, h']
  constructor
  · intro hh
    refine ⟨hh.2 0 (by omega), hh.2 1 (by omega)⟩
  · intro hi
    refine ⟨rfl, fun r hr => ?_⟩
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact hi.1
    · exact hi.2

/-- All indices `[i, j]` with `i < N₀` and `j < N₁`. -/
def indices2 (N₀ N₁ : Nat) : List (List Nat) :=
  (List.range N₀).flatMap (fun i => (List.range N₁).map (fun j => [i, j]))

theorem mem_indices2 {idx : List Nat} {N₀ N₁ : Nat} :
    idx ∈ indices2 N₀ N₁ ↔ ∃ i j, idx = [i, j] ∧ i < N₀ ∧ j < N₁ := by
  rw [indices2, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hj⟩
    obtain ⟨j, hj', rfl⟩ := List.mem_map.1 hj
    exact ⟨i, j, rfl, List.mem_range.1 hi, List.mem_range.1 hj'⟩
  · rintro ⟨i, j, rfl, hi, hj⟩
    exact ⟨i, List.mem_range.2 hi, (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)⟩

theorem indices2_pairwise (N₀ N₁ : Nat) : (indices2 N₀ N₁).Pairwise (· ≠ ·) := by
  induction N₀ with
  | zero => simp [indices2]
  | succ n ih =>
    rw [indices2, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
    have hblock : (List.range N₁).Pairwise (· ≠ ·) := range_pairwise N₁
    have hmap : ((List.range N₁).map (fun j => [n, j])).Pairwise (· ≠ ·) := by
      rw [List.pairwise_map]
      simpa using hblock
    refine ⟨ih, hmap, ?_⟩
    intro x hx y hy
    obtain ⟨j, -, hy'⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨j', -, hx''⟩ := List.mem_map.1 hx'
    have hi := List.mem_range.1 hi
    intro heq
    have hii : [i, j'] = [n, j] := hx''.trans (heq.trans hy'.symm)
    obtain ⟨h, -⟩ := List.cons.inj hii
    omega


/-- Non-overlapping views have no common element position. -/
theorem offset_ne_of_not_overlap {x y : View α} (hno : ¬ Overlap x y) {i j : List Nat}
    (hi : x.InDomain i) (hj : y.InDomain j) : x.offset i ≠ y.offset j :=
  fun h => hno ⟨i, j, hi, hj, h⟩

/-! ### [linalg.algs.blas1.givens.lartg] Compute Givens rotation -/

/-- The operators needed to state the Givens rotation beyond the arithmetic of
the real scalars `Real` and of the values `β`: a conjugate and a squared norm
`normSq` landing in `Real`. -/
class GivensOps (Real β : Type) where
  conj : β → β
  normSq : β → Real

/-- `conj` of the Givens operators. -/
def gconj [GivensOps Real β] (x : β) : β := (inferInstance : GivensOps Real β).conj x

/-- The squared norm of the Givens operators. -/
def gnormSq [GivensOps Real β] (x : β) : Real := (inferInstance : GivensOps Real β).normSq x

variable {Real β : Type}

/-- `setup_givens_rotation_result<Real>`: the rotation `c`, `s` and the norm `r`. -/
structure GivensResult (Real β : Type) where
  /-- `c`: always a real scalar. -/
  c : Real
  /-- `s`. -/
  s : β
  /-- `r`: the Euclidean norm of the input vector. -/
  r : β

variable [Add Real] [Mul Real] [OfNat Real 1] [Add β] [Mul β] [Neg β] [Zero β] [HMul Real β β]
  [GivensOps Real β]

/-- [linalg.algs.blas1.givens.lartg]/1: the 2 x 2 system of equations
`[[c, s], [-conj(s), c]] * [a, b] = [r, 0]` with `c` real and `c² + |s|² = 1`. -/
structure GivensSpec (res : GivensResult Real β) (a b : β) : Prop where
  /-- First row: `c * a + s * b = r`. -/
  first : res.c * a + res.s * b = res.r
  /-- Second row: `-conj(s) * a + c * b = 0`. -/
  second : -(gconj (Real := Real) res.s) * a + res.c * b = 0
  /-- `c² + |s|² = 1`. -/
  unit : res.c * res.c + gnormSq (Real := Real) res.s = 1
  /-- `r` is the Euclidean norm of the two-component vector `(a, b)`. -/
  r_norm : gnormSq (Real := Real) res.r = gnormSq (Real := Real) a + gnormSq (Real := Real) b

/-- [linalg.algs.blas1.givens.lartg]/2 (`Returns`): `setup_givens_rotation(a, b)`
returns `{c, s, r}` forming the Givens plane rotation of `a` and `b`. -/
def setupGivensRotationSpec (a b : β) (res : GivensResult Real β) : Expectation where
  holds := GivensSpec res a b

/-- For real values (`conj` is the identity) the second row reads
`-s * a + c * b = 0`. -/
theorem givens_real_second (hconj : ∀ x : β, gconj (Real := Real) x = x) {res : GivensResult Real β}
    {a b : β} (h : GivensSpec res a b) : -(res.s) * a + res.c * b = 0 := by
  rw [← hconj res.s]; exact h.second

/-! ### [linalg.algs.blas1.givens.rot] Apply a computed Givens rotation to vectors -/

/-- [linalg.algs.blas1.givens.rot]/3 (`Mandates`):
`compatible-static-extents<InOutVec1, InOutVec2>(0, 0)` is `true`. -/
def applyGivensRotationMandate (x y : View α) : Requirement where
  holds := x.compatible y 0 0
  onViolation := .illFormed

/-- [linalg.algs.blas1.givens.rot]/4 (`Expects`): `x.extent(0)` equals `y.extent(0)`. -/
def applyGivensRotationPrecondition (x y : View α) : Expectation where
  holds := x.extent 0 = y.extent 0

/-- [linalg.algs.blas1.givens.rot]/5 (`Effects`): the plane rotation applied to
the vectors `x` and `y` seen as the rows of a 2 x N matrix: for each index,
`x[i] := c * x[i] + s * y[i]` and `y[i] := -conj(s) * x[i] + c * y[i]`, both
computed from the values before the step. -/
def applyGivensRotationStore [Add α] [Mul α] [Neg α] [Conj α] (c s : α) (x y : View α)
    (l : List (List Nat)) (σ : Store α) : Store α :=
  foldUpdates2 x y
    (fun σ idx => c * σ (x.offset idx) + s * σ (y.offset idx))
    (fun σ idx => -(Conj.conj s) * σ (x.offset idx) + c * σ (y.offset idx)) l σ

theorem applyGivensRotation_effect [Add α] [Mul α] [Neg α] [Conj α] (c s : α) (x y : View α)
    (l : List (List Nat)) (σ : Store α) (idx : List Nat) (hl : idx ∈ l)
    (hxU : x.UniqueOn) (hyU : y.UniqueOn) (hno : ¬ Overlap x y)
    (hIn : ∀ j ∈ l, x.InDomain j ∧ y.InDomain j) (hnd : l.Pairwise (· ≠ ·)) :
    applyGivensRotationStore c s x y l σ (x.offset idx) =
        c * σ (x.offset idx) + s * σ (y.offset idx) ∧
      applyGivensRotationStore c s x y l σ (y.offset idx) =
        -(Conj.conj s) * σ (x.offset idx) + c * σ (y.offset idx) := by
  refine foldUpdates2_effect x y _ _ hxU hyU l σ idx [x.offset idx, y.offset idx] hl hIn ?_ hnd
    (fun σ σ' h => ⟨by rw [h _ (by simp), h _ (by simp)], by rw [h _ (by simp), h _ (by simp)]⟩) ?_
  · intro j hj j' hj'
    exact (offset_ne_of_not_overlap hno (hIn j' hj').1 (hIn j hj).2).symm
  · intro j hj hne p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact ⟨fun h => hne (View.uniqueOn' hxU (hIn j hj).1 (hIn idx hl).1 h),
        (offset_ne_of_not_overlap hno (hIn idx hl).1 (hIn j hj).2).symm⟩
    · obtain rfl : p = y.offset idx := List.mem_singleton.1 hp'
      exact ⟨offset_ne_of_not_overlap hno (hIn j hj).1 (hIn idx hl).2,
        fun h => hne (View.uniqueOn' hyU (hIn j hj).2 (hIn idx hl).2 h)⟩

/-! ### [linalg.algs.blas1.swap] Swap matrix or vector elements -/

/-- [linalg.algs.blas1.swap]/3 (`Constraints`): `x.rank()` equals `y.rank()`. -/
def swapElementsConstraint (x y : View α) : Requirement where
  holds := x.rank = y.rank
  onViolation := .illFormed

/-- [linalg.algs.blas1.swap]/4 (`Mandates`): for all `r` in `[0, x.rank())`,
`compatible-static-extents<InOutObj1, InOutObj2>(r, r)` is `true`. -/
def swapElementsMandate (x y : View α) : Requirement where
  holds := ∀ r (hr : r < x.rank), x.compatible y r r
  onViolation := .illFormed

/-- [linalg.algs.blas1.swap]/5 (`Expects`): `x.extents()` equals `y.extents()`. -/
def swapElementsPrecondition (x y : View α) : Expectation where
  holds := x.extents = y.extents

/-- [linalg.algs.blas1.swap]/6 (`Effects`): swaps all corresponding elements of
`x` and `y`: for every index, `x[idx]` gets the former `y[idx]` and `y[idx]`
the former `x[idx]`. -/
def swapStore (x y : View α) (l : List (List Nat)) (σ : Store α) : Store α :=
  foldUpdates2 x y (fun σ idx => σ (y.offset idx)) (fun σ idx => σ (x.offset idx)) l σ

theorem swapStore_effect (x y : View α) (l : List (List Nat)) (σ : Store α) (idx : List Nat)
    (hl : idx ∈ l) (hxU : x.UniqueOn) (hyU : y.UniqueOn) (hno : ¬ Overlap x y)
    (hIn : ∀ j ∈ l, x.InDomain j ∧ y.InDomain j) (hnd : l.Pairwise (· ≠ ·)) :
    swapStore x y l σ (x.offset idx) = σ (y.offset idx) ∧
      swapStore x y l σ (y.offset idx) = σ (x.offset idx) := by
  refine foldUpdates2_effect x y _ _ hxU hyU l σ idx [x.offset idx, y.offset idx] hl hIn ?_ hnd
    (fun σ σ' h => ⟨by rw [h _ (by simp)], by rw [h _ (by simp)]⟩) ?_
  · intro j hj j' hj'
    exact (offset_ne_of_not_overlap hno (hIn j' hj').1 (hIn j hj).2).symm
  · intro j hj hne p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact ⟨fun h => hne (View.uniqueOn' hxU (hIn j hj).1 (hIn idx hl).1 h),
        (offset_ne_of_not_overlap hno (hIn idx hl).1 (hIn j hj).2).symm⟩
    · obtain rfl : p = y.offset idx := List.mem_singleton.1 hp'
      exact ⟨offset_ne_of_not_overlap hno (hIn j hj).1 (hIn idx hl).2,
        fun h => hne (View.uniqueOn' hyU (hIn j hj).2 (hIn idx hl).2 h)⟩

/-- Swapping `N` corresponding elements performs `2 * N` reads and `2 * N`
writes, a count linear in the product of extents. -/
theorem swap_complexity (x y : View α) (N : Nat) (hN : N ≤ x.extents.product) :
    ComplexityLinear [x, y] (4 * N) :=
  ComplexityLinear.of_mul (by simp) 4 (Nat.mul_le_mul_left 4 hN)

/-! ### [linalg.algs.blas1.scal] Multiply the elements of an object in place by a scalar -/

/-- [linalg.algs.blas1.scal]/2 (`Effects`): `scale(alpha, x)` overwrites `x`
with the elementwise product `alpha * x[idx]`. -/
def scaleStore [Mul α] (alpha : α) (x : View α) (l : List (List Nat)) (σ : Store α) : Store α :=
  foldUpdates x (fun σ idx => alpha * σ (x.offset idx)) l σ

theorem scaleStore_effect [Mul α] (alpha : α) (x : View α) (l : List (List Nat)) (σ : Store α)
    (idx : List Nat) (hl : idx ∈ l) (hU : x.UniqueOn) (hIn : ∀ j ∈ l, x.InDomain j)
    (hnd : l.Pairwise (· ≠ ·)) :
    scaleStore alpha x l σ (x.offset idx) = alpha * σ (x.offset idx) := by
  refine foldUpdates_effect x _ hU l σ idx [x.offset idx] hl hIn hnd
    (fun σ σ' h => by rw [h _ (by simp)]) ?_
  intro j hj hne p hp
  obtain rfl : p = x.offset idx := List.mem_singleton.1 hp
  exact fun h => hne (View.uniqueOn' hU (hIn j hj) (hIn idx hl) h)

/-- Scaling `N` elements performs `N` reads, `N` products and `N` writes, a
count linear in the product of extents. -/
theorem scale_complexity [Mul α] (alpha : α) (x : View α) (N : Nat) (hN : N ≤ x.extents.product) :
    ComplexityLinear [x] (3 * N) :=
  ComplexityLinear.of_mul (by simp) 3 (Nat.mul_le_mul_left 3 hN)

/-! ### [linalg.algs.blas1.copy] Copy elements of one matrix or vector into another -/

/-- [linalg.algs.blas1.copy]/3 (`Constraints`): `x.rank()` equals `y.rank()`. -/
def copyConstraint (x y : View α) : Requirement where
  holds := x.rank = y.rank
  onViolation := .illFormed

/-- [linalg.algs.blas1.copy]/4 (`Mandates`): for all `r` in `[0, x.rank())`,
`compatible-static-extents<InObj, OutObj>(r, r)` is `true`. -/
def copyMandate (x y : View α) : Requirement where
  holds := ∀ r (hr : r < x.rank), x.compatible y r r
  onViolation := .illFormed

/-- [linalg.algs.blas1.copy]/5 (`Expects`): `x.extents()` equals `y.extents()`. -/
def copyPrecondition (x y : View α) : Expectation where
  holds := x.extents = y.extents

/-- [linalg.algs.blas1.copy]/6 (`Effects`): assigns each element of `x` to the
corresponding element of `y`. -/
def copyStore (x y : View α) (l : List (List Nat)) (σ : Store α) : Store α :=
  foldUpdates y (fun σ idx => σ (x.offset idx)) l σ

theorem copyStore_effect (x y : View α) (l : List (List Nat)) (σ : Store α) (idx : List Nat)
    (hl : idx ∈ l) (hyU : y.UniqueOn) (hxIn : ∀ j ∈ l, x.InDomain j)
    (hyIn : ∀ j ∈ l, y.InDomain j) (hno : ¬ Overlap x y) (hnd : l.Pairwise (· ≠ ·)) :
    copyStore x y l σ (y.offset idx) = σ (x.offset idx) := by
  refine foldUpdates_effect y _ hyU l σ idx [x.offset idx] hl hyIn hnd
    (fun σ σ' h => by rw [h _ (by simp)]) ?_
  intro j hj hne p hp
  obtain rfl : p = x.offset idx := List.mem_singleton.1 hp
  exact (offset_ne_of_not_overlap hno (hxIn idx hl) (hyIn j hj)).symm

/-! ### [linalg.algs.blas1.add] Add vectors or matrices elementwise -/

/-- [linalg.algs.blas1.add]/3 (`Constraints`): `x.rank()`, `y.rank()` and
`z.rank()` are all equal. -/
def addConstraint (x y z : View α) : Requirement where
  holds := x.rank = y.rank ∧ y.rank = z.rank
  onViolation := .illFormed

/-- [linalg.algs.blas1.add]/4 (`Mandates`): `possibly-addable<InObj1, InObj2, OutObj>()`
is `true` (vector case). -/
def addMandateVec (x y z : View α) : Requirement where
  holds := x.possiblyAddableVec y z
  onViolation := .illFormed

/-- [linalg.algs.blas1.add]/5 (`Expects`): `addable(x, y, z)` is `true` (vector
case). -/
def addPreconditionVec (x y z : View α) : Expectation where
  holds := x.addableVec y z = true

/-- [linalg.algs.blas1.add]/6 (`Effects`): computes `z = x + y`: for every
index, `z[idx]` becomes `x[idx] + y[idx]`, both addends being read before the
write. -/
def addStore [Add α] (x y z : View α) (l : List (List Nat)) (σ : Store α) : Store α :=
  foldUpdates z (fun σ idx => σ (x.offset idx) + σ (y.offset idx)) l σ

/-- The effect when the output does not overlap either input. -/
theorem addStore_effect [Add α] (x y z : View α) (l : List (List Nat)) (σ : Store α)
    (idx : List Nat) (hl : idx ∈ l) (hzU : z.UniqueOn) (hxIn : ∀ j ∈ l, x.InDomain j)
    (hyIn : ∀ j ∈ l, y.InDomain j) (hzIn : ∀ j ∈ l, z.InDomain j)
    (hnox : ¬ Overlap z x) (hnoy : ¬ Overlap z y) (hnd : l.Pairwise (· ≠ ·)) :
    addStore x y z l σ (z.offset idx) = σ (x.offset idx) + σ (y.offset idx) := by
  refine foldUpdates_effect z _ hzU l σ idx [x.offset idx, y.offset idx] hl hzIn hnd
    (fun σ σ' h => by rw [h _ (by simp), h _ (by simp)]) ?_
  intro j hj hne p hp
  rcases List.mem_cons.1 hp with rfl | hp'
  · exact offset_ne_of_not_overlap hnox (hzIn j hj) (hxIn idx hl)
  · obtain rfl : p = y.offset idx := List.mem_singleton.1 hp'
    exact offset_ne_of_not_overlap hnoy (hzIn j hj) (hyIn idx hl)

/-- [linalg.algs.blas1.add]/7 (`Remarks`): `z` may alias `x` (or `y`); since
both addends are read before each write, the result is still `z = x + y`. -/
theorem addStore_effect_alias [Add α] (x y z : View α) (l : List (List Nat)) (σ : Store α)
    (idx : List Nat) (hl : idx ∈ l) (hzU : z.UniqueOn) (hxIn : ∀ j ∈ l, x.InDomain j)
    (hyIn : ∀ j ∈ l, y.InDomain j) (hzIn : ∀ j ∈ l, z.InDomain j)
    (hx : ∀ j ∈ l, z.offset j = x.offset j) (hnoy : ¬ Overlap z y)
    (hnd : l.Pairwise (· ≠ ·)) :
    addStore x y z l σ (z.offset idx) = σ (x.offset idx) + σ (y.offset idx) := by
  refine foldUpdates_effect z _ hzU l σ idx [x.offset idx, y.offset idx] hl hzIn hnd
    (fun σ σ' h => by rw [h _ (by simp), h _ (by simp)]) ?_
  intro j hj hne p hp
  rcases List.mem_cons.1 hp with rfl | hp'
  · exact fun h => hne (View.uniqueOn' hzU (hzIn j hj) (hzIn idx hl)
      (h.trans (hx idx hl).symm))
  · obtain rfl : p = y.offset idx := List.mem_singleton.1 hp'
    exact offset_ne_of_not_overlap hnoy (hzIn j hj) (hyIn idx hl)

end CppStd.Numerics.Part06
