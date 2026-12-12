import CppStd.U.Numerics09.Basic

/-!
# [simd.loadstore]: Load and store functions

Memory (`r`, a contiguous sized range) is modelled as a `List U` of the
range's value type; `static_cast<T>(x)` is a conversion function
`U → T`. The `flags<Flags...>` parameter pack is modelled by `LoadFlags`.
-/

namespace CppStd.Numerics09

/-- The `flags` relevant to [simd.loadstore] ([simd.flags]): no flags,
`convert-flag`, `aligned-flag`, or `overaligned-flag<N>`. -/
inductive LoadFlags where
  | none
  /-- `flag_convert<T, U>` / `convert-flag`: conversions need not be
  value-preserving. -/
  | convert
  /-- `aligned-flag`: the data is aligned to `alignment_v<basic_vec, U>`. -/
  | aligned
  /-- `overaligned-flag<N>`: the data is aligned to `N`. -/
  | overaligned (N : Nat)
  deriving Repr, DecidableEq

/-- [simd.flags]/1: `flag_convert<T, U>` is an alias for `convert-flag`. -/
abbrev convertFlag : LoadFlags := .convert

/-- [simd.flags]/2: `aligned-flag`. -/
abbrev alignedFlag : LoadFlags := .aligned

/-- [simd.loadstore]/7, /14 (Mandates): if `convert-flag` is absent, the
conversion `U → T` must be value-preserving. -/
def conversionOk (f : LoadFlags) {U T : Type} (c : U → T) : Prop :=
  match f with
  | .convert => True
  | _ => ValuePreserving c

theorem conversionOk_convert {U T : Type} (c : U → T) : conversionOk .convert c := trivial

theorem conversionOk_of_valuePreserving {U T : Type} (f : LoadFlags) {c : U → T}
    (h : ValuePreserving c) : conversionOk f c := by
  cases f with
  | convert => trivial
  | _ => exact h

/-- The alignment expectation ([simd.loadstore]/8, /15): with
`aligned-flag` the data must be aligned to `alignment_v<basic_vec, U>`; with
`overaligned-flag<N>` to `N`; otherwise no alignment is required. -/
def requiredAlignment (f : LoadFlags) (alignmentV : Nat) : Option Nat :=
  match f with
  | .aligned => some alignmentV
  | .overaligned n => some n
  | _ => none

/-- The common "Let" clauses of [simd.loadstore]/1, /6, /11, /16: the mask
is `mask_type(true)` (all `true`) for the overloads with no mask parameter. -/
def defaultMask (size : Nat) : SimdMask := SimdMask.true_ size

/-! ## `partial_load` -/

/-- Auxiliary: the elements of a `partial_load`: one per element of the
result, taken from the range where the mask is `true`, otherwise `dflt`. -/
def loadElems {U T : Type} (cast : U → T) (dflt : T) : List U → List Bool → Nat → List T
  | _, _, 0 => []
  | [], _, n + 1 => dflt :: loadElems cast dflt [] [] n
  | _ :: us, [], n + 1 => dflt :: loadElems cast dflt us [] n
  | u :: us, m :: ms, n + 1 => (if m then cast u else dflt) :: loadElems cast dflt us ms n

theorem loadElems_length {U T : Type} (cast : U → T) (dflt : T) :
    ∀ (r : List U) (ms : List Bool) (n : Nat), (loadElems cast dflt r ms n).length = n := by
  intro r ms n
  induction n generalizing r ms with
  | zero => rfl
  | succ n ih =>
    cases r with
    | nil => simp [loadElems, ih]
    | cons u us =>
      cases ms with
      | nil => simp [loadElems, ih]
      | cons m ms => simp [loadElems, ih]

/-- [simd.loadstore]/9 (Returns): a loaded element. -/
theorem loadElems_getElem {U T : Type} (cast : U → T) (dflt : T) :
    ∀ (r : List U) (ms : List Bool) (n i : Nat), (hi : i < n) → (hr : i < r.length) →
      (hm : i < ms.length) →
      (loadElems cast dflt r ms n)[i]'(by rw [loadElems_length]; exact hi) =
        if ms[i]'(hm) then cast (r[i]'(hr)) else dflt := by
  intro r ms n
  induction n generalizing r ms with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi hr hm
    cases i with
    | zero =>
      cases r with
      | nil => simp at hr
      | cons u us =>
        cases ms with
        | nil => simp at hm
        | cons m ms =>
          simp only [loadElems, List.getElem_cons_zero]
    | succ i =>
      cases r with
      | nil => simp at hr
      | cons u us =>
        cases ms with
        | nil => simp at hm
        | cons m ms =>
          simp only [loadElems, List.getElem_cons_succ]
          simp only [List.length_cons] at hr hm
          exact ih us ms i (by omega) (by omega) (by omega)

/-- [simd.loadstore]/9 (Returns): an element outside the range or with no
mask element is `T()`. -/
theorem loadElems_getElem_out {U T : Type} (cast : U → T) (dflt : T) :
    ∀ (r : List U) (ms : List Bool) (n i : Nat), (hi : i < n) → (h : ¬ (i < r.length ∧ i < ms.length)) →
      (loadElems cast dflt r ms n)[i]'(by rw [loadElems_length]; exact hi) = dflt := by
  intro r ms n
  induction n generalizing r ms with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi h
    cases i with
    | zero =>
      cases r with
      | nil => rfl
      | cons u us =>
        cases ms with
        | nil => rfl
        | cons m ms =>
          exact absurd (Nat.zero_lt_succ us.length) (fun hp => h ⟨hp, Nat.zero_lt_succ ms.length⟩)
    | succ i =>
      cases r with
      | nil =>
        show (loadElems cast dflt [] [] n)[i]'(by rw [loadElems_length]; omega) = dflt
        exact ih [] [] i (by omega) (by intro hh; simp at hh)
      | cons u us =>
        cases ms with
        | nil =>
          show (loadElems cast dflt us [] n)[i]'(by rw [loadElems_length]; omega) = dflt
          exact ih us [] i (by omega) (by intro hh; simp at hh)
        | cons m ms =>
          show (loadElems cast dflt us ms n)[i]'(by rw [loadElems_length]; omega) = dflt
          have hl : (u :: us).length = us.length + 1 := rfl
          have hm : (m :: ms).length = ms.length + 1 := rfl
          exact ih us ms i (by omega) (fun hh => h ⟨by omega, by omega⟩)

/-- `partial_load` ([simd.loadstore]/6-10). Returns: a `basic_vec` object
whose `i`-th element is initialized with
`mask[i] && i < ranges::size(r) ? static_cast<T>(ranges::data(r)[i]) : T()`
for all `i` in the range of `[0, V::size())`, where `T` is `V::value_type`.
`dflt` is `T()`, `cast` is `static_cast<T>`, `n` is `V::size()`. -/
def partialLoad {U T : Type} (cast : U → T) (dflt : T) (n : Nat) (r : List U)
    (mask : SimdMask) : SimdVec T :=
  ⟨loadElems cast dflt r mask.elems n⟩

@[simp] theorem partialLoad_size {U T : Type} (cast : U → T) (dflt : T) (n : Nat) (r : List U)
    (mask : SimdMask) : (partialLoad cast dflt n r mask).size = n := loadElems_length cast dflt r _ n

/-- [simd.loadstore]/9 (Returns). -/
theorem partialLoad_nth {U T : Type} (cast : U → T) (dflt : T) (n : Nat) (r : List U)
    (mask : SimdMask) (i : Nat) (hi : i < n) (hr : i < r.length) (hm : i < mask.size) :
    (partialLoad cast dflt n r mask)[i]'(by rw [partialLoad_size]; exact hi) =
      if mask[i]'(hm) then cast (r[i]'(hr)) else dflt :=
  loadElems_getElem cast dflt r mask.elems n i hi hr hm

/-- [simd.loadstore]/9 (Returns): an element beyond the range is `T()`. -/
theorem partialLoad_nth_out {U T : Type} (cast : U → T) (dflt : T) (n : Nat) (r : List U)
    (mask : SimdMask) (i : Nat) (hi : i < n) (h : ¬ (i < r.length ∧ i < mask.size)) :
    (partialLoad cast dflt n r mask)[i]'(by rw [partialLoad_size]; exact hi) = dflt :=
  loadElems_getElem_out cast dflt r mask.elems n i hi h

/-- With the all-`true` mask ([simd.loadstore]/6 "Let mask be ..."). -/
theorem partialLoad_defaultMask {U T : Type} (cast : U → T) (dflt : T) (n : Nat) (r : List U)
    (i : Nat) (hi : i < n) (hr : i < r.length) :
    (partialLoad cast dflt n r (defaultMask n))[i]'(by rw [partialLoad_size]; exact hi) =
      cast (r[i]'(hr)) := by
  have hm : i < (defaultMask n).size := by rw [show defaultMask n = SimdMask.true_ n from rfl, SimdMask.size_true]; exact hi
  rw [partialLoad_nth cast dflt n r _ i hi hr hm]
  exact ite_eq_left (by
    show (SimdMask.true_ n)[i]'(by rw [SimdMask.size_true]; exact hi) = true
    exact SimdMask.getElem_true (by rw [SimdMask.size_true]; exact hi))

/-- Nothing is loaded from an all-`false` mask. -/
theorem partialLoad_falseMask {U T : Type} (cast : U → T) (dflt : T) (n : Nat) (r : List U) :
    partialLoad cast dflt n r (SimdMask.false_ n) = SimdVec.ofList (List.replicate n dflt) := by
  apply SimdVec.ext_getElem (by rw [partialLoad_size]; simp)
  intro i hi
  rw [partialLoad_size] at hi
  simp only [SimdVec.ofList]
  by_cases h : i < r.length ∧ i < (SimdMask.false_ n).size
  · have h2 : i < (SimdMask.false_ n).size := h.2
    rw [partialLoad_nth cast dflt n r (SimdMask.false_ n) i hi h.1 h2]
    rw [SimdMask.getElem_false h2]
    change dflt = (List.replicate n dflt)[i]'_
    exact (List.getElem_replicate (by simpa using hi)).symm
  · rw [partialLoad_nth_out cast dflt n r (SimdMask.false_ n) i hi h]
    change dflt = (List.replicate n dflt)[i]'_
    exact (List.getElem_replicate (by simpa using hi)).symm

/-! ## `unchecked_load` -/

/-- `unchecked_load` ([simd.loadstore]/1-5). Expects: `ranges::size(r) ≥ V::size()`
(and that the range is valid). Effects: equivalent to
`return partial_load<V>(r, mask, f);`. The precondition is a hypothesis. -/
def uncheckedLoad {U T : Type} (cast : U → T) (dflt : T) (n : Nat) (r : List U)
    (mask : SimdMask) (_h : n ≤ r.length) : SimdVec T :=
  partialLoad cast dflt n r mask

/-- [simd.loadstore]/4 (Effects). -/
theorem uncheckedLoad_eq_partialLoad {U T : Type} (cast : U → T) (dflt : T) (n : Nat) (r : List U)
    (mask : SimdMask) (h : n ≤ r.length) :
    uncheckedLoad cast dflt n r mask h = partialLoad cast dflt n r mask := rfl

/-- [simd.loadstore]/5 (Remarks): the default argument for `V` is
`basic_vec<ranges::range_value_t<R>>`, i.e. the element type of the range. -/
theorem uncheckedLoad_defaultV (U : Type) (_n : Nat) (_r : List U) : True := trivial

/-! ## `partial_store` -/

/-- Auxiliary for `partial_store`: walks the vector, the mask and the range
in lockstep, replacing range elements where the mask is `true`; the rest of
the range is kept. -/
def storeElems {T U : Type} (cast : T → U) : List T → List Bool → List U → List U
  | [], _, r => r
  | _ :: _, [], r => r
  | _ :: _, _, [] => []
  | x :: xs, m :: ms, u :: us => (if m then cast x else u) :: storeElems cast xs ms us

theorem storeElems_length {T U : Type} (cast : T → U) :
    ∀ (v : List T) (ms : List Bool) (r : List U), (storeElems cast v ms r).length = r.length := by
  intro v
  induction v with
  | nil => intro ms r; cases r <;> rfl
  | cons x xs ih =>
    intro ms r
    cases ms with
    | nil => cases r <;> rfl
    | cons m ms =>
      cases r with
      | nil => rfl
      | cons u us => simp [storeElems, ih]

/-- [simd.loadstore]/20 (Effects): a stored element. -/
theorem storeElems_getElem {T U : Type} (cast : T → U) :
    ∀ (v : List T) (ms : List Bool) (r : List U) (i : Nat), (hv : i < v.length) →
      (hm : i < ms.length) → (hr : i < r.length) →
      (storeElems cast v ms r)[i]'(by rw [storeElems_length]; exact hr) =
        if ms[i]'(hm) = true then cast (v[i]'(hv)) else r[i]'(hr) := by
  intro v
  induction v with
  | nil => intro ms r i hv; simp at hv
  | cons x xs ih =>
    intro ms r i hv hm hr
    cases ms with
    | nil => simp at hm
    | cons m ms =>
      cases r with
      | nil => simp at hr
      | cons u us =>
        cases i with
        | zero =>
          simp only [storeElems, List.getElem_cons_zero]
        | succ i =>
          simp only [storeElems, List.getElem_cons_succ]
          simp only [List.length_cons] at hv hm hr
          exact ih ms us i (by omega) (by omega) (by omega)

/-- [simd.loadstore]/20 (Effects): an element not selected is unchanged. -/
theorem storeElems_getElem_unselected {T U : Type} (cast : T → U) :
    ∀ (v : List T) (ms : List Bool) (r : List U) (i : Nat), (hr : i < r.length) →
      (h : ¬ (i < v.length ∧ i < ms.length)) →
      (storeElems cast v ms r)[i]'(by rw [storeElems_length]; exact hr) = r[i]'(hr) := by
  intro v
  induction v with
  | nil => intro ms r i hr _; cases r <;> rfl
  | cons x xs ih =>
    intro ms r i hr h
    cases i with
    | zero =>
      cases ms with
      | nil => cases r <;> rfl
      | cons m ms =>
        cases r with
        | nil => simp at hr
        | cons u us => exact absurd (List.length_pos_iff.1 hr) (fun _ => h (by simp))
    | succ i =>
      cases ms with
      | nil => cases r <;> rfl
      | cons m ms =>
        cases r with
        | nil => simp at hr
        | cons u us =>
          simp only [storeElems, List.getElem_cons_succ] at *
          refine ih ms us i (Nat.lt_of_succ_lt_succ hr) ?_
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at h ⊢
          omega

/-- `partial_store` ([simd.loadstore]/16-20). Effects: for all `i` in the range
of `[0, basic_vec<T, Abi>::size())`, if `mask[i] && i < ranges::size(r)` is
`true`, evaluates `ranges::data(r)[i] = static_cast<ranges::range_value_t<R>>(v[i])`.
The updated memory is returned; `cast` is `static_cast<ranges::range_value_t<R>>`. -/
def partialStore {T U : Type} (cast : T → U) (v : SimdVec T) (r : List U) (mask : SimdMask) :
    List U := storeElems cast v.elems mask.elems r

theorem partialStore_length {T U : Type} (cast : T → U) (v : SimdVec T) (r : List U)
    (mask : SimdMask) : (partialStore cast v r mask).length = r.length :=
  storeElems_length cast v.elems mask.elems r

/-- [simd.loadstore]/20 (Effects): a selected element is stored. -/
theorem partialStore_getElem {T U : Type} (cast : T → U) {v : SimdVec T} {r : List U}
    {mask : SimdMask} {i : Nat} (hv : i < v.size) (hr : i < r.length) (hm : i < mask.size)
    (hmask : mask[i]'(hm) = true) :
    (partialStore cast v r mask)[i]'(by rw [partialStore_length]; exact hr) = cast (v[i]'(hv)) := by
  show (storeElems cast v.elems mask.elems r)[i]'(by rw [storeElems_length]; exact hr) = _
  have h : (storeElems cast v.elems mask.elems r)[i]'(by rw [storeElems_length]; exact hr)
      = if mask.elems[i]'(hm) = true then cast (v.elems[i]'(hv)) else r[i]'(hr) :=
    storeElems_getElem cast v.elems mask.elems r i hv hm hr
  rw [ite_eq_left (show mask.elems[i]'(hm) = true from hmask)] at h
  exact h

/-- [simd.loadstore]/20 (Effects): an element not selected by the mask is
unchanged. -/
theorem partialStore_getElem_unselected {T U : Type} (cast : T → U) {v : SimdVec T} {r : List U}
    {mask : SimdMask} {i : Nat} (hr : i < r.length)
    (hmask : ∀ hm : i < mask.size, mask[i]'(hm) = false) :
    (partialStore cast v r mask)[i]'(by rw [partialStore_length]; exact hr) = (r[i]'(hr)) := by
  show (storeElems cast v.elems mask.elems r)[i]'(by rw [storeElems_length]; exact hr) = _
  by_cases h : i < v.elems.length ∧ i < mask.elems.length
  · have hst : (storeElems cast v.elems mask.elems r)[i]'(by rw [storeElems_length]; exact hr)
        = if mask.elems[i]'(h.2) = true then cast (v.elems[i]'(h.1)) else r[i]'(hr) :=
      storeElems_getElem cast v.elems mask.elems r i h.1 h.2 hr
    have hb : ¬ (mask.elems[i]'(h.2) = true) := by
      intro hc
      have hf : mask.elems[i]'(h.2) = false := hmask h.2
      rw [hf] at hc
      exact Bool.noConfusion hc
    rw [ite_eq_right hb] at hst
    exact hst
  · exact storeElems_getElem_unselected cast v.elems mask.elems r i hr h

/-- Storing with an all-`false` mask leaves memory unchanged. -/
theorem partialStore_falseMask {T U : Type} (cast : T → U) (v : SimdVec T) (r : List U) :
    partialStore cast v r (SimdMask.false_ v.size) = r := by
  apply List.ext_getElem (partialStore_length cast v r _)
  intro i hr _
  rw [partialStore_length] at hr
  exact partialStore_getElem_unselected (r := r) cast hr (fun hm => SimdMask.getElem_false hm)

/-- Storing with the all-`true` mask writes every element in range. -/
theorem partialStore_defaultMask {T U : Type} (cast : T → U) {v : SimdVec T} {r : List U}
    {i : Nat} (hv : i < v.size) (hr : i < r.length) :
    (partialStore cast v r (defaultMask v.size))[i]'(by rw [partialStore_length]; exact hr) = cast (v[i]'(hv)) := by
  have hm : i < (defaultMask v.size).size := by
    rw [show defaultMask v.size = SimdMask.true_ v.size from rfl, SimdMask.size_true]; exact hv
  exact partialStore_getElem (r := r) cast hv hr hm (SimdMask.getElem_true hm)

/-! ## `unchecked_store` -/

/-- `unchecked_store` ([simd.loadstore]/11-15). Expects: `ranges::size(r) ≥ simd-size-v<T, Abi>`.
Effects: equivalent to `partial_store(v, r, mask, f)`. -/
def uncheckedStore {T U : Type} (cast : T → U) (v : SimdVec T) (r : List U) (mask : SimdMask)
    (_h : v.size ≤ r.length) : List U := partialStore cast v r mask

/-- [simd.loadstore]/15 (Effects). -/
theorem uncheckedStore_eq_partialStore {T U : Type} (cast : T → U) (v : SimdVec T) (r : List U)
    (mask : SimdMask) (h : v.size ≤ r.length) :
    uncheckedStore cast v r mask h = partialStore cast v r mask := rfl

/-- [simd.loadstore]/15, /20 (Effects) for `unchecked_store` with the default mask. -/
theorem uncheckedStore_getElem {T U : Type} (cast : T → U) {v : SimdVec T} {r : List U}
    (h : v.size ≤ r.length) {i : Nat} (hi : i < v.size) :
    (uncheckedStore cast v r (defaultMask v.size) h)[i]'(by
      show i < (partialStore cast v r (defaultMask v.size)).length; rw [partialStore_length]; exact Nat.lt_of_lt_of_le hi h) =
      cast (v[i]'(hi)) := partialStore_defaultMask cast hi (Nat.lt_of_lt_of_le hi h)

-- Check ([simd.loadstore]/9): loading from a short range value-initializes the remaining elements.
#guard partialLoad (fun x : Int => x) 0 4 [1, 2] (SimdMask.true_ 4) = SimdVec.ofList [1, 2, 0, 0]

-- Check ([simd.loadstore]/20): storing with a mask.
#guard partialStore (fun x : Int => x * 2) (SimdVec.ofList [1, 2, 3]) [0, 0, 0, 0]
    (SimdVec.ofList [true, false, true]) = [2, 0, 6, 0]

end CppStd.Numerics09
