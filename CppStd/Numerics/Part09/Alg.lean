import CppStd.Numerics.Part09.Creation
import CppStd.Numerics.Part09.Reductions

/-!
# [simd.alg] SIMD algorithms: `min`, `max`, `minmax`, `clamp`, `select`
-/

namespace CppStd.Numerics.Part09

open SimdVec SimdMask

/-! ## [simd.alg] `min`, `max`, `minmax` -/

/-- Scalar `std::min(a, b)`: returns `b` if `b < a`, otherwise `a`. -/
def scalarMin {T : Type} (lt : T → T → Bool) (a b : T) : T := if lt b a then b else a

/-- Scalar `std::max(a, b)`: returns `b` if `a < b`, otherwise `a`. -/
def scalarMax {T : Type} (lt : T → T → Bool) (a b : T) : T := if lt a b then b else a

/-- [simd.alg]/1: `min(a, b)` is the element-wise `std::min(a[i], b[i])`. -/
def minVec {T : Type} (lt : T → T → Bool) (a b : SimdVec T) : SimdVec T :=
  a.map2 (scalarMin lt) b

/-- [simd.alg]/2: `max(a, b)` is the element-wise `std::max(a[i], b[i])`. -/
def maxVec {T : Type} (lt : T → T → Bool) (a b : SimdVec T) : SimdVec T :=
  a.map2 (scalarMax lt) b

@[simp] theorem minVec_size {T : Type} (lt : T → T → Bool) (a b : SimdVec T) :
    (minVec lt a b).size = min a.size b.size := by simp [minVec]

@[simp] theorem maxVec_size {T : Type} (lt : T → T → Bool) (a b : SimdVec T) :
    (maxVec lt a b).size = min a.size b.size := by simp [maxVec]

/-- [simd.alg]/1 (Returns): element access on `min`. -/
theorem minVec_nth {T : Type} (lt : T → T → Bool) {a b : SimdVec T} {i : Nat}
    (h : i < (minVec lt a b).size) (ha : i < a.size) (hb : i < b.size) :
    (minVec lt a b)[i]'h = scalarMin lt (a[i]'ha) (b[i]'hb) :=
  map2_nth (scalarMin lt) ha hb

/-- [simd.alg]/2 (Returns): element access on `max`. -/
theorem maxVec_nth {T : Type} (lt : T → T → Bool) {a b : SimdVec T} {i : Nat}
    (h : i < (maxVec lt a b).size) (ha : i < a.size) (hb : i < b.size) :
    (maxVec lt a b)[i]'h = scalarMax lt (a[i]'ha) (b[i]'hb) :=
  map2_nth (scalarMax lt) ha hb

/-- Elementwise characterization: `min(a, b)[i]` is `b[i]` if `b[i] < a[i]`. -/
theorem minVec_nth_lt {T : Type} (lt : T → T → Bool) {a b : SimdVec T} {i : Nat} (ha : i < a.size)
    (hb : i < b.size) (h : lt (b[i]'hb) (a[i]'ha) = true) :
    (minVec lt a b)[i]'(by simp only [minVec_size]; omega) = b[i]'hb := by
  rw [minVec_nth lt (by simp only [minVec_size]; omega) ha hb, scalarMin, ite_eq_left h]

/-- Elementwise characterization: `min(a, b)[i]` is `a[i]` if `b[i] < a[i]` is false. -/
theorem minVec_nth_ge {T : Type} (lt : T → T → Bool) {a b : SimdVec T} {i : Nat} (ha : i < a.size)
    (hb : i < b.size) (h : lt (b[i]'hb) (a[i]'ha) = false) :
    (minVec lt a b)[i]'(by simp only [minVec_size]; omega) = a[i]'ha := by
  rw [minVec_nth lt (by simp only [minVec_size]; omega) ha hb, scalarMin, ite_eq_right (by simp [h])]

/-- Elementwise characterization: `max(a, b)[i]` is `b[i]` if `a[i] < b[i]`. -/
theorem maxVec_nth_lt {T : Type} (lt : T → T → Bool) {a b : SimdVec T} {i : Nat} (ha : i < a.size)
    (hb : i < b.size) (h : lt (a[i]'ha) (b[i]'hb) = true) :
    (maxVec lt a b)[i]'(by simp only [maxVec_size]; omega) = b[i]'hb := by
  rw [maxVec_nth lt (by simp only [maxVec_size]; omega) ha hb, scalarMax, ite_eq_left h]

/-- Elementwise characterization: `max(a, b)[i]` is `a[i]` if `a[i] < b[i]` is false. -/
theorem maxVec_nth_ge {T : Type} (lt : T → T → Bool) {a b : SimdVec T} {i : Nat} (ha : i < a.size)
    (hb : i < b.size) (h : lt (a[i]'ha) (b[i]'hb) = false) :
    (maxVec lt a b)[i]'(by simp only [maxVec_size]; omega) = a[i]'ha := by
  rw [maxVec_nth lt (by simp only [maxVec_size]; omega) ha hb, scalarMax, ite_eq_right (by simp [h])]

/-- `min(a, b)[i]` is one of `a[i]`, `b[i]`. -/
theorem minVec_mem {T : Type} (lt : T → T → Bool) {a b : SimdVec T} {i : Nat} (ha : i < a.size)
    (hb : i < b.size) :
    (minVec lt a b)[i]'(by simp only [minVec_size]; omega) = a[i]'ha ∨
      (minVec lt a b)[i]'(by simp only [minVec_size]; omega) = b[i]'hb := by
  rw [minVec_nth lt (by simp only [minVec_size]; omega) ha hb, scalarMin]
  by_cases h : lt (b[i]'hb) (a[i]'ha) = true
  · rw [ite_eq_left h]; exact Or.inr rfl
  · rw [ite_eq_right h]; exact Or.inl rfl

/-- `max(a, b)[i]` is one of `a[i]`, `b[i]`. -/
theorem maxVec_mem {T : Type} (lt : T → T → Bool) {a b : SimdVec T} {i : Nat} (ha : i < a.size)
    (hb : i < b.size) :
    (maxVec lt a b)[i]'(by simp only [maxVec_size]; omega) = a[i]'ha ∨
      (maxVec lt a b)[i]'(by simp only [maxVec_size]; omega) = b[i]'hb := by
  rw [maxVec_nth lt (by simp only [maxVec_size]; omega) ha hb, scalarMax]
  by_cases h : lt (a[i]'ha) (b[i]'hb) = true
  · rw [ite_eq_left h]; exact Or.inr rfl
  · rw [ite_eq_right h]; exact Or.inl rfl

/-- [simd.alg]/3: `minmax(a, b)` is `pair{min(a, b), max(a, b)}`. -/
def minmaxVec {T : Type} (lt : T → T → Bool) (a b : SimdVec T) : SimdVec T × SimdVec T :=
  (minVec lt a b, maxVec lt a b)

theorem minmaxVec_fst {T : Type} (lt : T → T → Bool) (a b : SimdVec T) :
    (minmaxVec lt a b).1 = minVec lt a b := rfl

theorem minmaxVec_snd {T : Type} (lt : T → T → Bool) (a b : SimdVec T) :
    (minmaxVec lt a b).2 = maxVec lt a b := rfl

/-- `min(a, b) ≤ max(a, b)` element-wise, for a strict weak ordering: if `min` picks
`a[i]` then `max` picks `a[i]` or `b[i]` with `a[i] < b[i]`. -/
theorem minVec_le_maxVec {T : Type} (lt : T → T → Bool) (o : StrictWeakOrdering T lt) {a b : SimdVec T} {i : Nat} (ha : i < a.size)
    (hb : i < b.size) :
    (minVec lt a b)[i]'(by simp only [minVec_size]; omega) = (maxVec lt a b)[i]'(by simp only [maxVec_size]; omega) ∨
      lt ((minVec lt a b)[i]'(by simp only [minVec_size]; omega)) ((maxVec lt a b)[i]'(by simp only [maxVec_size]; omega)) = true := by
  rw [minVec_nth lt (by simp only [minVec_size]; omega) ha hb, maxVec_nth lt (by simp only [maxVec_size]; omega) ha hb,
    scalarMin, scalarMax]
  by_cases h1 : lt (b[i]'hb) (a[i]'ha) = true
  · rw [ite_eq_left h1]
    have h3 := o.asymm _ _ h1
    rw [ite_eq_right (by simp [h3])]
    exact Or.inr h1
  · rw [ite_eq_right (by simp [h1])]
    by_cases h2 : lt (a[i]'ha) (b[i]'hb) = true
    · rw [ite_eq_left h2]; exact Or.inr h2
    · rw [ite_eq_right (by simp [h2])]; exact Or.inl rfl

/-! ## [simd.alg] `clamp` -/

/-- Scalar `std::clamp(v, lo, hi)`: `v` clamped into `[lo, hi]`. -/
def scalarClamp {T : Type} (lt : T → T → Bool) (v lo hi : T) : T :=
  if lt v lo then lo else if lt hi v then hi else v

/-- [simd.alg]/4-6: `clamp(v, lo, hi)` is the element-wise `std::clamp(v[i], lo[i], hi[i])`.
Precondition ([simd.alg]/5): no element of `lo` is greater than the corresponding
element of `hi`. -/
def clampVec {T : Type} (lt : T → T → Bool) (v lo hi : SimdVec T) : SimdVec T :=
  (v.map2 (fun a c => (a, c)) hi).map2 (fun p b => scalarClamp lt p.1 b p.2) lo

@[simp] theorem clampVec_size {T : Type} (lt : T → T → Bool) (v lo hi : SimdVec T) :
    (clampVec lt v lo hi).size = min (min v.size hi.size) lo.size := by simp [clampVec]

/-- [simd.alg]/6 (Returns): element access on `clamp`. -/
theorem clampVec_nth {T : Type} (lt : T → T → Bool) {v lo hi : SimdVec T} {i : Nat}
    (h : i < (clampVec lt v lo hi).size) (hv : i < v.size) (hl : i < lo.size) (hh : i < hi.size) :
    (clampVec lt v lo hi)[i]'h = scalarClamp lt (v[i]'hv) (lo[i]'hl) (hi[i]'hh) := by
  have h1 : i < (v.map2 (fun a c => (a, c)) hi).size := by simp only [size_map2]; omega
  have e2 := map2_nth (fun (a c : T) => (a, c)) (x := v) (y := hi) hv hh
  have e1 := map2_nth (T := T × T) (U := T) (V := T)
    (fun (p : T × T) (b : T) => scalarClamp lt p.1 b p.2) h1 hl
  rw [e2] at e1
  show ((v.map2 (fun a c => (a, c)) hi).map2 (fun p b => scalarClamp lt p.1 b p.2) lo)[i]'h = _
  exact e1

/-- The clamp precondition ([simd.alg]/5): no element of `lo` is greater than the
corresponding element of `hi`, expressed through the ordering: `¬ (hi[i] < lo[i])`. -/
def ClampPrecondition {T : Type} (lt : T → T → Bool) (lo hi : SimdVec T) : Prop :=
  ∀ i (h : i < lo.size) (h' : i < hi.size), lt (hi[i]'h') (lo[i]'h) = false

/-- [simd.alg]/6: under the precondition, `clamp(v, lo, hi)[i] = v[i]` whenever
`lo[i] ≤ v[i] ≤ hi[i]` (in the ordering). -/
theorem clampVec_nth_of_mem {T : Type} (lt : T → T → Bool) {v lo hi : SimdVec T} {i : Nat}
    (hv : i < v.size) (hl : i < lo.size) (hh : i < hi.size)
    (h1 : lt (v[i]'hv) (lo[i]'hl) = false) (h2 : lt (hi[i]'hh) (v[i]'hv) = false) :
    (clampVec lt v lo hi)[i]'(by simp only [clampVec_size]; omega) = v[i]'hv := by
  rw [clampVec_nth lt (by simp only [clampVec_size]; omega) hv hl hh, scalarClamp, ite_eq_right (by simp [h1]),
    ite_eq_right (by simp [h2])]

/-- [simd.alg]/6: the result is never above `hi`, provided the precondition holds and the
ordering is a strict weak ordering. -/
theorem clampVec_le_hi {T : Type} (lt : T → T → Bool) (o : StrictWeakOrdering T lt) {v lo hi : SimdVec T}
    {i : Nat} (hv : i < v.size) (hl : i < lo.size) (hh : i < hi.size)
    (hpre : ClampPrecondition lt lo hi) :
    lt (hi[i]'hh) ((clampVec lt v lo hi)[i]'(by simp only [clampVec_size]; omega)) = false := by
  rw [clampVec_nth lt (by simp only [clampVec_size]; omega) hv hl hh, scalarClamp]
  simp only [ClampPrecondition] at hpre
  by_cases h1 : lt (v[i]'hv) (lo[i]'hl) = true
  · rw [ite_eq_left h1]
    exact hpre i hl hh
  · rw [ite_eq_right (by simp [h1])]
    by_cases h2 : lt (hi[i]'hh) (v[i]'hv) = true
    · rw [ite_eq_left h2]; exact o.irrefl _
    · rw [ite_eq_right (by simp [h2])]; exact Bool.not_eq_true _ ▸ h2

/-- [simd.alg]/6: the result is never below `lo` under the same hypotheses. -/
theorem clampVec_lo_le {T : Type} (lt : T → T → Bool) (o : StrictWeakOrdering T lt) {v lo hi : SimdVec T}
    {i : Nat} (hv : i < v.size) (hl : i < lo.size) (hh : i < hi.size)
    (hpre : ClampPrecondition lt lo hi) :
    lt ((clampVec lt v lo hi)[i]'(by simp only [clampVec_size]; omega)) (lo[i]'hl) = false := by
  rw [clampVec_nth lt (by simp only [clampVec_size]; omega) hv hl hh, scalarClamp]
  simp only [ClampPrecondition] at hpre
  by_cases h1 : lt (v[i]'hv) (lo[i]'hl) = true
  · rw [ite_eq_left h1]; exact o.irrefl _
  · rw [ite_eq_right (by simp [h1])]
    by_cases h2 : lt (hi[i]'hh) (v[i]'hv) = true
    · rw [ite_eq_left h2]
      exact hpre i hl hh
    · rw [ite_eq_right (by simp [h2])]; exact Bool.not_eq_true _ ▸ h1

/-! ## [simd.alg] `select` -/

/-- [simd.alg]/7: scalar `select(c, a, b)` is `c ? a : b`. -/
def selectScalar {T : Type} (c : Bool) (a b : T) : T := if c then a else b

theorem selectScalar_true {T : Type} {a b : T} : selectScalar true a b = a := rfl

theorem selectScalar_false {T : Type} {a b : T} : selectScalar false a b = b := rfl

/-- [simd.alg]/8: `select(mask, a, b)` is `simd-select-impl(mask, a, b)`: element-wise
selection of `a[i]` where `mask[i]` is `true`, and `b[i]` otherwise. -/
def selectMask {T : Type} (mask : SimdMask) (a b : SimdVec T) : SimdVec T := simdSelectImpl mask a b

theorem selectMask_size {T : Type} {mask : SimdMask} {a b : SimdVec T}
    (ha : mask.size = a.size) (hb : mask.size = b.size) :
    (selectMask mask a b).size = mask.size := simdSelectImpl_size ha hb

/-- [simd.alg]/8 (Returns): element-wise characterization of mask `select`. -/
theorem selectMask_nth {T : Type} {mask : SimdMask} {a b : SimdVec T}
    (ha : mask.size = a.size) (hb : mask.size = b.size) {i : Nat} (hi : i < mask.size) :
    (selectMask mask a b)[i]'(by rw [selectMask_size ha hb]; exact hi) =
      selectScalar (mask[i]'hi) (a[i]'(ha ▸ hi)) (b[i]'(hb ▸ hi)) := by
  have := simdSelectImpl_nth ha hb i hi
  show (simdSelectImpl mask a b).nth i _ = _
  rw [this]
  simp only [selectScalar]
  rfl

theorem selectMask_nth_true {T : Type} {mask : SimdMask} {a b : SimdVec T}
    (ha : mask.size = a.size) (hb : mask.size = b.size) {i : Nat} (hi : i < mask.size)
    (h : mask[i]'hi = true) :
    (selectMask mask a b)[i]'(by rw [selectMask_size ha hb]; exact hi) = (a[i]'(ha ▸ hi)) := by
  rw [selectMask_nth ha hb hi, h, selectScalar_true]

theorem selectMask_nth_false {T : Type} {mask : SimdMask} {a b : SimdVec T}
    (ha : mask.size = a.size) (hb : mask.size = b.size) {i : Nat} (hi : i < mask.size)
    (h : mask[i]'hi = false) :
    (selectMask mask a b)[i]'(by rw [selectMask_size ha hb]; exact hi) = (b[i]'(hb ▸ hi)) := by
  rw [selectMask_nth ha hb hi, h, selectScalar_false]

/-- [simd.alg]/8-9: the mask overload is the elementwise generalization of the scalar
conditional operator: with equal-size operands it selects per index. -/
theorem selectMask_eq_zipSelect {T : Type} {mask : SimdMask} {a b : SimdVec T} :
    (selectMask mask a b).elems = zipSelect mask.elems a.elems b.elems := rfl

end CppStd.Numerics.Part09
