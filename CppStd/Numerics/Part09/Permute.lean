import CppStd.Numerics.Part09.Binary
import CppStd.Numerics.Part09.LoadStore

/-!
# [simd.permute.static], [simd.permute.dynamic], [simd.permute.mask], [simd.permute.memory]: Permutation
-/

namespace CppStd.Numerics.Part09

open SimdVec SimdMask

/-- [simd.flags]/3: `zero_element` (`simd-size-type` value `-1`): a `permute`
index mapping to this produces a value-initialized element. -/
def zeroElement : Int := -1

/-- [simd.flags]/4: `uninit_element` (`simd-size-type` value `-2`): a
`permute` index mapping to this produces an unspecified value. -/
def uninitElement : Int := -2

/-- The result of the `idxmap` of `permute` for one output element
([simd.permute.static]/2): `zero_element`, `uninit_element`, or an index in
the range of `[0, V::size())`. -/
inductive PermIndex where
  /-- `zero_element`: value-initialized. -/
  | zero
  /-- `uninit_element`: unspecified value. -/
  | uninit
  /-- An index into `v`. -/
  | idx (n : Nat)
  deriving Repr, DecidableEq

/-- [simd.permute.static]/1-5: `permute<N>(v, idxmap)`. Let `N` be the width of
the result (default `V::size()`), `genFn i` be `idxmap(i, V::size())` if well
formed and `idxmap(i)` otherwise, `dflt` be `value_type()`, and `unspec` an
unspecified value per element. Returns: a data-parallel object where the
`i`-th element is initialized to the result of `perm-fn<i>()`. -/
def permuteStatic {T : Type} (dflt : T) (unspec : Nat → T) (N : Nat)
    (genFn : Nat → PermIndex) (v : SimdVec T) : SimdVec T :=
  SimdVec.ofFn N (fun i =>
    match genFn i with
    | .zero => dflt
    | .uninit => unspec i
    | .idx n => if h : n < v.size then v[n] else dflt)

@[simp] theorem permuteStatic_size {T : Type} (dflt : T) (unspec : Nat → T) (N : Nat)
    (genFn : Nat → PermIndex) (v : SimdVec T) : (permuteStatic dflt unspec N genFn v).size = N :=
  SimdVec.size_ofFn N _

/-- [simd.permute.static]/5 (Returns). -/
theorem permuteStatic_nth {T : Type} (dflt : T) (unspec : Nat → T) (N : Nat)
    (genFn : Nat → PermIndex) (v : SimdVec T) (i : Nat) (hi : i < (permuteStatic dflt unspec N genFn v).size) :
    (permuteStatic dflt unspec N genFn v)[i]'hi =
      match genFn i with
      | .zero => dflt
      | .uninit => unspec i
      | .idx n => if h : n < v.size then v[n] else dflt :=
  SimdVec.getElem_ofFn N _ i (by have h := hi; rw [permuteStatic_size] at h; exact h)

/-- [simd.permute.static]/4 (Mandates): `gen-fn(i)` is a constant expression
whose value is `zero_element`, `uninit_element`, or in the range of
`[0, V::size())` for all `i` in the range of `[0, N)`. -/
def PermIdxMapValid (N : Nat) (genFn : Nat → PermIndex) (vsize : Nat) : Prop :=
  ∀ i (_hi : i < N) (n : Nat), genFn i = .idx n → n < vsize

/-- [simd.permute.static]/5 (Returns) for an index mapping. -/
theorem permuteStatic_nth_idx {T : Type} (dflt : T) (unspec : Nat → T) {N : Nat}
    {genFn : Nat → PermIndex} {v : SimdVec T} (h : PermIdxMapValid N genFn v.size)
    (i : Nat) (hi : i < (permuteStatic dflt unspec N genFn v).size) (n : Nat) (hg : genFn i = .idx n) :
    (permuteStatic dflt unspec N genFn v)[i]'hi = v[n]'(h i (by have h := hi; rw [permuteStatic_size] at h; exact h) n hg) := by
  rw [permuteStatic_size] at hi
  rw [permuteStatic_nth, hg]
  exact dite_eq_left _

/-- [simd.permute.static]/5 (Returns) for `zero_element`. -/
theorem permuteStatic_nth_zero {T : Type} (dflt : T) (unspec : Nat → T) {N : Nat}
    {genFn : Nat → PermIndex} {v : SimdVec T} {i : Nat} (hi : i < (permuteStatic dflt unspec N genFn v).size)
    (hg : genFn i = .zero) :
    (permuteStatic dflt unspec N genFn v)[i]'hi = dflt := by
  rw [permuteStatic_size] at hi
  rw [permuteStatic_nth, hg]

/-- [simd.permute.static]/5 (Returns) for `uninit_element`. -/
theorem permuteStatic_nth_uninit {T : Type} (dflt : T) (unspec : Nat → T) {N : Nat}
    {genFn : Nat → PermIndex} {v : SimdVec T} {i : Nat} (hi : i < (permuteStatic dflt unspec N genFn v).size)
    (hg : genFn i = .uninit) :
    (permuteStatic dflt unspec N genFn v)[i]'hi = unspec i := by
  rw [permuteStatic_size] at hi
  rw [permuteStatic_nth, hg]

/-- [simd.permute.static]/6 (Remarks): the default argument for `N` is `V::size()`. -/
theorem permuteStatic_defaultN {T : Type} (dflt : T) (unspec : Nat → T) (genFn : Nat → PermIndex)
    (v : SimdVec T) : permuteStatic dflt unspec v.size genFn v = permuteStatic dflt unspec v.size genFn v := rfl

/-! ## Dynamic permute -/

/-- [simd.permute.dynamic]/1-3: `permute(v, indices)`. Expects: all values in
`indices` are in the range of `[0, V::size())`. Returns: a data-parallel object
where the `i`-th element is initialized to the result of `v[indices[i]]` for
all `i` in the range of `[0, I::size())`. Out-of-range indices yield `dflt`. -/
def permuteDynamic {T : Type} (dflt : T) (v : SimdVec T) (indices : SimdVec Nat) : SimdVec T :=
  SimdVec.ofFn indices.size (fun i =>
    match indices.get? i with
    | some k => if h : k < v.size then v[k]'(h) else dflt
    | none => dflt)

@[simp] theorem permuteDynamic_size {T : Type} (dflt : T) (v : SimdVec T) (indices : SimdVec Nat) :
    (permuteDynamic dflt v indices).size = indices.size := SimdVec.size_ofFn _ _

/-- [simd.permute.dynamic]/3 (Returns). -/
theorem permuteDynamic_nth {T : Type} (dflt : T) (v : SimdVec T) (indices : SimdVec Nat)
    (i : Nat) (hi : i < indices.size) :
    (permuteDynamic dflt v indices)[i]'(by rw [permuteDynamic_size]; exact hi) =
      if hk : indices[i]'(hi) < v.size then v[indices[i]'(hi)]'hk else dflt := by
  have h1 := SimdVec.get?_eq_some_iff (x := indices) (i := i) (v := indices[i]'(hi))
  unfold permuteDynamic
  rw [SimdVec.getElem_ofFn _ _ i hi]
  simp only [h1.2 ⟨hi, rfl⟩]

/-- [simd.permute.dynamic]/2 (Expects): all values in `indices` are in the range
of `[0, V::size())`. -/
def IndicesInRange (v : SimdVec Nat) (vsize : Nat) : Prop :=
  ∀ i (hi : i < v.size), v[i]'(hi) < vsize

/-- [simd.permute.dynamic]/3 (Returns) under the precondition. -/
theorem permuteDynamic_nth_inRange {T : Type} (dflt : T) {v : SimdVec T} {indices : SimdVec Nat}
    (h : IndicesInRange indices v.size) (i : Nat) (hi : i < indices.size) :
    (permuteDynamic dflt v indices)[i]'(by rw [permuteDynamic_size]; exact hi) = v[indices[i]'(hi)]'(h i hi) := by
  rw [permuteDynamic_nth dflt v indices i hi, dite_eq_left (h i hi)]

/-! ## Mask permute -/

/-- `bit-index(i)` ([simd.permute.mask]/2): the index of the `i`-th element of
`selector` that is `true`, if it exists. -/
def bitIndex? (selector : SimdMask) (i : Nat) : Option Nat := selector.selectedIndices[i]?

/-- `bit-lookup(b)` ([simd.permute.mask]/6): the position of `b` in the list
of indices of `true` elements of `selector`, if it is one. -/
def bitLookup? (selector : SimdMask) (b : Nat) : Option Nat :=
  if b ∈ selector.selectedIndices then some (List.idxOf b selector.selectedIndices) else none

theorem bitIndex_bitLookup {selector : SimdMask} {b : Nat} (h : b ∈ selector.selectedIndices) :
    bitIndex? selector (List.idxOf b selector.selectedIndices) = some b :=
  List.getElem?_eq_some_iff.2 ⟨List.idxOf_lt_length_of_mem h,
    List.getElem_idxOf (List.idxOf_lt_length_of_mem h)⟩

theorem bitLookup_mem {selector : SimdMask} {b k : Nat}
    (h : bitLookup? selector b = some k) : bitIndex? selector k = some b := by
  simp only [bitLookup?] at h
  split at h
  · rename_i hb
    rw [Option.some.injEq] at h
    subst h
    exact List.getElem?_eq_some_iff.2 ⟨List.idxOf_lt_length_of_mem hb,
      List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)⟩
  · cases h

/-- `compress(v, selector)` ([simd.permute.mask]/1-5). Returns: a data-parallel
object where the `i`-th element is initialized to the result of
`select-value(i)` for all `i` in the range of `[0, V::size())`, where
`select-value(i)` is `v[bit-index(i)]` for `i` in the range of
`[0, reduce_count(selector))` and a valid but unspecified value otherwise
(`unspec`). -/
def compress {T : Type} (unspec : Nat → T) (v : SimdVec T) (selector : SimdMask) : SimdVec T :=
  SimdVec.ofFn v.size (fun i =>
    match bitIndex? selector i with
    | some k => if h : k < v.size then v[k] else unspec i
    | none => unspec i)

@[simp] theorem compress_size {T : Type} (unspec : Nat → T) (v : SimdVec T) (selector : SimdMask) :
    (compress unspec v selector).size = v.size := SimdVec.size_ofFn _ _

/-- [simd.permute.mask]/5 (Returns). -/
theorem compress_nth {T : Type} (unspec : Nat → T) (v : SimdVec T) (selector : SimdMask)
    (i : Nat) (hi : i < v.size) :
    (compress unspec v selector)[i]'(by rw [compress_size]; exact hi) =
      match bitIndex? selector i with
      | some k => if h : k < v.size then v[k] else unspec i
      | none => unspec i :=
  SimdVec.getElem_ofFn _ _ i hi

/-- The `i`-th selected element, for `i < reduce_count(selector)` and a
selector of the same width as `v`. -/
theorem compress_nth_selected {T : Type} (unspec : Nat → T) {v : SimdVec T} {selector : SimdMask}
    (hs : selector.size = v.size) (i : Nat) (hi : i < v.size) (hr : i < selector.reduceCount) :
    ∃ k, ∃ hk : k < selector.size, selector[k]'(hk) = true ∧
      (compress unspec v selector)[i]'(by rw [compress_size]; exact hi) = v[k]'(hs ▸ hk) := by
  have hlen : i < selector.selectedIndices.length := by
    rw [← reduceCount_eq_length_selectedIndices]; exact hr
  have hk' := mem_selectedIndices.1 (List.getElem_mem (l := selector.selectedIndices) hlen)
  refine ⟨_, hk'.1, hk'.2, ?_⟩
  have hidx : bitIndex? selector i = some (selector.selectedIndices[i]'hlen) :=
    List.getElem?_eq_some_iff.2 ⟨hlen, rfl⟩
  rw [compress_nth unspec v selector i hi, hidx]
  exact dite_eq_left (hs ▸ hk'.1)

/-- `compress(v, selector, fill_value)` ([simd.permute.mask]/7-10): as above but
`fill_value` is used for the elements that are not selected. -/
def compressStore {T : Type} (v : SimdVec T) (selector : SimdMask) (fill : T) : SimdVec T :=
  compress (fun _ => fill) v selector

/-- [simd.permute.mask]/10 (Returns). -/
theorem compressStore_nth {T : Type} (v : SimdVec T) (selector : SimdMask) (fill : T)
    (i : Nat) (hi : i < v.size) :
    (compressStore v selector fill)[i]'(by simp only [compressStore, compress_size]; exact hi) =
      match bitIndex? selector i with
      | some k => if h : k < v.size then v[k] else fill
      | none => fill :=
  compress_nth _ v selector i hi

/-- `expand(v, selector, original)` ([simd.permute.mask]/11-15). Returns: a
data-parallel object where the `i`-th element is `v[bit-lookup(i)]` if
`selector[i]` is `true`, otherwise `original[i]`. -/
def expand {T : Type} (unspec : T) (v : SimdVec T) (selector : SimdMask) (original : SimdVec T) : SimdVec T :=
  SimdVec.ofFn v.size (fun i =>
    match selector.get? i with
    | some true =>
      match bitLookup? selector i with
      | some k => v.get? k |>.getD (original.get? i |>.getD unspec)
      | none => original.get? i |>.getD unspec
    | _ => original.get? i |>.getD unspec)

@[simp] theorem expand_size {T : Type} (unspec : T) (v : SimdVec T) (selector : SimdMask) (original : SimdVec T) :
    (expand unspec v selector original).size = v.size := SimdVec.size_ofFn _ _

/-- [simd.permute.mask]/15 (Returns): if `selector[i]` is `true` and `bit-lookup(i)`
is in range, the result is `v[bit-lookup(i)]`. -/
theorem expand_nth_selected {T : Type} (unspec : T) (v : SimdVec T) (selector : SimdMask) (original : SimdVec T)
    {i : Nat} (hi : i < v.size) (hs : i < selector.size) (hsel : selector[i]'(hs) = true)
    {k : Nat} (hk : bitLookup? selector i = some k) (hkr : k < v.size) :
    (expand unspec v selector original)[i]'(by rw [expand_size]; exact hi) = v[k]'(hkr) := by
  have h1 := SimdVec.get?_eq_some_iff (x := selector) (i := i) (v := true)
  have h2 := SimdVec.get?_eq_some_iff (x := v) (i := k) (v := v[k]'(hkr))
  unfold expand
  rw [SimdVec.getElem_ofFn _ _ i hi]
  simp only [h1.2 ⟨hs, hsel⟩, hk, h2.2 ⟨hkr, rfl⟩, Option.getD_some]

/-- [simd.permute.mask]/15 (Returns): if `selector[i]` is `false`, the result is
`original[i]`. -/
theorem expand_nth_notSelected {T : Type} (unspec : T) (v : SimdVec T) (selector : SimdMask) (original : SimdVec T)
    {i : Nat} (hi : i < v.size) (hs : i < selector.size) (hsel : selector[i]'(hs) = false)
    (ho : i < original.size) :
    (expand unspec v selector original)[i]'(by rw [expand_size]; exact hi) = original[i]'(ho) := by
  have h1 := SimdVec.get?_eq_some_iff (x := selector) (i := i) (v := false)
  have h3 := SimdVec.get?_eq_some_iff (x := original) (i := i) (v := original[i]'(ho))
  unfold expand
  rw [SimdVec.getElem_ofFn _ _ i hi]
  simp only [h1.2 ⟨hs, hsel⟩, h3.2 ⟨ho, rfl⟩, Option.getD_some]

/-- [simd.permute.mask]/15 (Returns): if `selector[i]` is `true` but `bit-lookup(i)`
is out of range, the result is `original[i]`. -/
theorem expand_nth_selected_out {T : Type} (unspec : T) (v : SimdVec T) (selector : SimdMask) (original : SimdVec T)
    {i : Nat} (hi : i < v.size) (hs : i < selector.size) (hsel : selector[i]'(hs) = true)
    {k : Nat} (hk : bitLookup? selector i = some k) (hkr : ¬ k < v.size)
    (ho : i < original.size) :
    (expand unspec v selector original)[i]'(by rw [expand_size]; exact hi) = original[i]'(ho) := by
  have h1 := SimdVec.get?_eq_some_iff (x := selector) (i := i) (v := true)
  have h3 := SimdVec.get?_eq_some_iff (x := original) (i := i) (v := original[i]'(ho))
  have h2 : v.get? k = none :=
    List.getElem?_eq_none_iff.2 (Nat.le_of_not_lt (by simpa only [SimdVec.size_eq] using hkr))
  unfold expand
  rw [SimdVec.getElem_ofFn _ _ i hi]
  simp only [h1.2 ⟨hs, hsel⟩, hk, h2, h3.2 ⟨ho, rfl⟩, Option.getD_none, Option.getD_some]

/-! ## Memory permute -/

/-- `select(mask, indices, value)` ([simd.alg]/9-11 used by [simd.permute.memory]):
applies `simd-select-impl(mask, indices, basic_vec(value))`. -/
def selectVec {T : Type} (mask : SimdMask) (v : SimdVec T) (dflt : T) : SimdVec T :=
  simdSelectImpl mask v (SimdVec.ofList (List.replicate mask.size dflt))

theorem selectVec_nth {T : Type} {mask : SimdMask} {v : SimdVec T} {dflt : T}
    (hv : mask.size = v.size) (i : Nat) (hi : i < mask.size) :
    (selectVec mask v dflt).nth i (by
      have hb : mask.size = (SimdVec.ofList (List.replicate mask.size dflt)).size := by
        rw [SimdVec.size_ofList, List.length_replicate]
      unfold selectVec; rw [simdSelectImpl_size hv hb]; exact hi) =
      if mask.nth i hi then v.nth i (hv ▸ hi) else dflt := by
  have hb : mask.size = (SimdVec.ofList (List.replicate mask.size dflt)).size := by
    rw [SimdVec.size_ofList, List.length_replicate]
  have h := simdSelectImpl_nth hv hb i hi
  by_cases hm : mask.nth i hi = true
  · rw [ite_eq_left hm] at h ⊢
    exact h
  · rw [ite_eq_right hm] at h ⊢
    exact h.trans (List.getElem_replicate (by rw [List.length_replicate]; exact hi))

/-- `select` in element-access form. -/
theorem selectVec_nth' {T : Type} {mask : SimdMask} {v : SimdVec T} {dflt : T}
    (hv : mask.size = v.size) (i : Nat) (hi : i < mask.size) :
    (selectVec mask v dflt)[i]'(by
      have hb : mask.size = (SimdVec.ofList (List.replicate mask.size dflt)).size := by
        rw [SimdVec.size_ofList, List.length_replicate]
      unfold selectVec; rw [simdSelectImpl_size hv hb]; exact hi) =
      if mask[i]'(hi) = true then v[i]'(hv ▸ hi) else dflt := by
  have hb : mask.size = (SimdVec.ofList (List.replicate mask.size dflt)).size := by
    rw [SimdVec.size_ofList, List.length_replicate]
  have h := simdSelectImpl_nth hv hb i hi
  by_cases hm : mask[i]'(hi) = true
  · rw [ite_eq_left hm]
    rw [ite_eq_left (show SimdVec.nth mask i hi = true from hm)] at h
    exact h
  · rw [ite_eq_right (fun e => hm e)]
    rw [ite_eq_right (show SimdVec.nth mask i hi ≠ true from fun e => hm e)] at h
    exact h.trans (List.getElem_replicate (by rw [List.length_replicate]; exact hi))

/-- `partial_gather_from<V>(in, mask, indices, f)` ([simd.permute.memory]/7-14).
Let `T` be `V::value_type`, `cast` be `static_cast<T>`, `dflt` be `T()`.
Returns: a `basic_vec` object where the `i`-th element is initialized to
`mask[i] && indices[i] < ranges::size(in) ? static_cast<T>(ranges::data(in)[indices[i]]) : T()`
for all `i` in the range of `[0, I::size())`. -/
def partialGatherFrom {U T : Type} (cast : U → T) (dflt : T) (input : List U)
    (mask : SimdMask) (indices : SimdVec Nat) : SimdVec T :=
  SimdVec.ofFn indices.size (fun i =>
    match indices.get? i with
    | some k =>
      match mask.get? i with
      | some true => if h : k < input.length then cast (input[k]'(h)) else dflt
      | _ => dflt
    | none => dflt)

@[simp] theorem partialGatherFrom_size {U T : Type} (cast : U → T) (dflt : T) (input : List U)
    (mask : SimdMask) (indices : SimdVec Nat) :
    (partialGatherFrom cast dflt input mask indices).size = indices.size := SimdVec.size_ofFn _ _

/-- [simd.permute.memory]/13 (Returns). -/
theorem partialGatherFrom_nth {U T : Type} (cast : U → T) (dflt : T) (input : List U)
    (mask : SimdMask) (indices : SimdVec Nat) (i : Nat) (hi : i < indices.size)
    (hm : i < mask.size) :
    (partialGatherFrom cast dflt input mask indices)[i]'(by rw [partialGatherFrom_size]; exact hi) =
      if h : indices[i]'(hi) < input.length ∧ mask[i]'(hm) = true then
        cast (input[indices[i]'(hi)]'(h.1)) else dflt := by
  have h1 := SimdVec.get?_eq_some_iff (x := indices) (i := i) (v := indices[i]'(hi))
  have h2 := SimdVec.get?_eq_some_iff (x := mask) (i := i) (v := mask[i]'(hm))
  unfold partialGatherFrom
  rw [SimdVec.getElem_ofFn _ _ i hi]
  by_cases hm2 : mask[i]'(hm) = true
  · have hmt : mask.get? i = some true := by rw [h2.2 ⟨hm, rfl⟩, hm2]
    simp only [h1.2 ⟨hi, rfl⟩, hmt]
    by_cases hk : indices[i]'(hi) < input.length
    · rw [dite_eq_left hk, dite_eq_left ⟨hk, hm2⟩]
    · rw [dite_eq_right hk, dite_eq_right (fun h => hk h.1)]
  · have hmf : mask.get? i = some false := by
      rw [h2.2 ⟨hm, rfl⟩]
      simp only [Bool.not_eq_true] at hm2
      rw [hm2]
    simp only [h1.2 ⟨hi, rfl⟩, hmf]
    have hn : ¬ (indices[i]'(hi) < input.length ∧ mask[i]'(hm) = true) := fun h => absurd h.2 hm2
    rw [dite_eq_right hn]

/-- [simd.permute.memory]/13 (Returns) for a selected, in-range index. -/
theorem partialGatherFrom_nth_in {U T : Type} (cast : U → T) (dflt : T) (input : List U)
    (mask : SimdMask) (indices : SimdVec Nat) (i : Nat) (hi : i < indices.size)
    (hm : i < mask.size) (hk : indices[i]'(hi) < input.length) (hm2 : mask[i]'(hm) = true) :
    (partialGatherFrom cast dflt input mask indices)[i]'(by rw [partialGatherFrom_size]; exact hi) =
      cast (input[indices[i]'(hi)]'hk) := by
  rw [partialGatherFrom_nth cast dflt input mask indices i hi hm, dite_eq_left ⟨hk, hm2⟩]

/-- [simd.permute.memory]/13 (Returns) for an unselected or out-of-range index. -/
theorem partialGatherFrom_nth_out {U T : Type} (cast : U → T) (dflt : T) (input : List U)
    (mask : SimdMask) (indices : SimdVec Nat) (i : Nat) (hi : i < indices.size)
    (hm : i < mask.size) (h : ¬ (indices[i]'(hi) < input.length ∧ mask[i]'(hm) = true)) :
    (partialGatherFrom cast dflt input mask indices)[i]'(by rw [partialGatherFrom_size]; exact hi) = dflt := by
  rw [partialGatherFrom_nth cast dflt input mask indices i hi hm, dite_eq_right h]

/-- [simd.permute.memory]/1-6 (Preconditions): the precondition on `unchecked_gather_from`
is that every selected index is in range. -/
def GatherPrecondition (input : List U) (mask : SimdMask) (indices : SimdVec Nat) : Prop :=
  ∀ i (hi : i < indices.size) (hm : i < mask.size),
    mask[i]'(hm) = true → indices[i]'(hi) < input.length

/-- `unchecked_gather_from<V>(in, indices, f)` ([simd.permute.memory]/1-6).
Expects: all values in `select(mask, indices, I::value_type())` are in the
range of `[0, ranges::size(in))`, i.e. `GatherPrecondition input mask indices`.
Effects: equivalent to `return partial_gather_from<V>(in, mask, indices, f)`. -/
def uncheckedGatherFrom {U T : Type} (cast : U → T) (dflt : T) (input : List U)
    (mask : SimdMask) (indices : SimdVec Nat) (_h : GatherPrecondition input mask indices) :
    SimdVec T := partialGatherFrom cast dflt input mask indices

/-- [simd.permute.memory]/5 (Effects). -/
theorem uncheckedGatherFrom_eq_partialGatherFrom {U T : Type} (cast : U → T) (dflt : T)
    (input : List U) (mask : SimdMask) (indices : SimdVec Nat) (h : GatherPrecondition input mask indices) :
    uncheckedGatherFrom cast dflt input mask indices h = partialGatherFrom cast dflt input mask indices := rfl

/-- Under the precondition of `unchecked_gather_from` every selected element is
loaded ([simd.permute.memory]/5 + /13). -/
theorem uncheckedGatherFrom_nth {U T : Type} (cast : U → T) (dflt : T) (input : List U)
    (mask : SimdMask) (indices : SimdVec Nat) (h : GatherPrecondition input mask indices)
    (i : Nat) (hi : i < indices.size) (hm : i < mask.size) (hmask : mask[i]'(hm) = true) :
    (uncheckedGatherFrom cast dflt input mask indices h)[i]'(by
      unfold uncheckedGatherFrom; rw [partialGatherFrom_size]; exact hi) =
      cast (input[indices[i]'(hi)]'(h i hi hm hmask)) := by
  unfold uncheckedGatherFrom
  exact partialGatherFrom_nth_in cast dflt input mask indices i hi hm (h i hi hm hmask) hmask

/-- Auxiliary for `partial_scatter_to`: walks the vector, the indices and the
mask in lockstep, writing `out[indices[i]] = cast v[i]` where selected. -/
def scatterElems {T U : Type} (cast : T → U) : List T → List Nat → List Bool → List U → List U
  | [], _, _, out => out
  | _ :: _, [], _, out => out
  | _ :: _, _, [], out => out
  | x :: xs, k :: ks, m :: ms, out =>
      if m && k < out.length then scatterElems cast xs ks ms (out.set k (cast x))
      else scatterElems cast xs ks ms out

theorem scatterElems_cons_true {T U : Type} (cast : T → U) (x : T) (xs : List T) (k : Nat) (ks : List Nat)
    (m : Bool) (ms : List Bool) (out : List U) (hm : m = true) (hk : k < out.length) :
    scatterElems cast (x :: xs) (k :: ks) (m :: ms) out = scatterElems cast xs ks ms (out.set k (cast x)) := by
  rw [scatterElems, ite_eq_left (by simp [hm, hk])]

theorem scatterElems_cons_false {T U : Type} (cast : T → U) (x : T) (xs : List T) (k : Nat) (ks : List Nat)
    (m : Bool) (ms : List Bool) (out : List U) (h : ¬ (m = true ∧ k < out.length)) :
    scatterElems cast (x :: xs) (k :: ks) (m :: ms) out = scatterElems cast xs ks ms out := by
  rw [scatterElems, ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨h1, h2⟩; exact h ⟨h1, h2⟩)]

theorem scatterElems_length {T U : Type} (cast : T → U) :
    ∀ (v : List T) (ks : List Nat) (ms : List Bool) (out : List U),
      (scatterElems cast v ks ms out).length = out.length := by
  intro v
  induction v with
  | nil => intro ks ms out; cases ks <;> cases ms <;> rfl
  | cons x xs ih =>
    intro ks ms out
    cases ks with
    | nil => cases ms <;> rfl
    | cons k ks =>
      cases ms with
      | nil => rfl
      | cons m ms =>
        by_cases h : m = true ∧ k < out.length
        · rw [scatterElems_cons_true cast x xs k ks m ms out h.1 h.2, ih, List.length_set]
        · rw [scatterElems_cons_false cast x xs k ks m ms out h, ih]

/-- [simd.permute.memory]/18 (Effects): an index that is not targeted by any
selected position is unchanged. -/
theorem scatterElems_get?_untargeted {T U : Type} (cast : T → U) :
    ∀ (v : List T) (ks : List Nat) (ms : List Bool) (out : List U) (i : Nat),
      (∀ j (_hj : j < v.length) (hk : j < ks.length) (hm : j < ms.length), ms[j]'(hm) = true → ks[j]'(hk) ≠ i) →
      (scatterElems cast v ks ms out)[i]? = out[i]? := by
  intro v
  induction v with
  | nil => intro ks ms out i _; cases ks <;> cases ms <;> rfl
  | cons x xs ih =>
    intro ks ms out i h
    cases ks with
    | nil => cases ms <;> rfl
    | cons k ks =>
      cases ms with
      | nil => rfl
      | cons m ms =>
        have hk : m = true → k ≠ i := fun hm0 => h 0 (by simp) (by simp) (by simp) hm0
        have htail : ∀ j (hj : j < xs.length) (hk' : j < ks.length) (hm : j < ms.length),
            ms[j]'(hm) = true → ks[j]'(hk') ≠ i := by
          intro j hj hk' hm hm'
          have := h (j + 1) (by simp; omega) (by simp; omega) (by simp; omega)
            (by rw [List.getElem_cons_succ]; exact hm')
          rw [List.getElem_cons_succ] at this
          exact this
        by_cases hc : m = true ∧ k < out.length
        · rw [scatterElems_cons_true cast x xs k ks m ms out hc.1 hc.2,
            ih ks ms (out.set k (cast x)) i htail]
          rw [List.getElem?_set_ne (hk hc.1)]
        · rw [scatterElems_cons_false cast x xs k ks m ms out hc, ih ks ms out i htail]

/-- [simd.permute.memory]/18 (Effects): element-access form. -/
theorem scatterElems_getElem_untargeted {T U : Type} (cast : T → U) (v : List T) (ks : List Nat)
    (ms : List Bool) (out : List U) (i : Nat) (hi : i < out.length)
    (h : ∀ j (_hj : j < v.length) (hk : j < ks.length) (hm : j < ms.length), ms[j]'(hm) = true → ks[j]'(hk) ≠ i) :
    (scatterElems cast v ks ms out)[i]'(by rw [scatterElems_length]; exact hi) = out[i]'(hi) := by
  have h := scatterElems_get?_untargeted cast v ks ms out i h
  rw [List.getElem?_eq_some_iff.2 ⟨(by rw [scatterElems_length]; exact hi), rfl⟩,
    List.getElem?_eq_some_iff.2 ⟨hi, rfl⟩] at h
  exact Option.some.inj h

/-- [simd.permute.memory]/20 (Effects) for a selected, uniquely targeted index:
the `j`-th selected element is written to `out[indices[j]]`. -/
theorem scatterElems_get?_selected {T U : Type} (cast : T → U) :
    ∀ (v : List T) (ks : List Nat) (ms : List Bool) (out : List U) (j : Nat) (hj : j < v.length)
      (hjk : j < ks.length) (hjm : j < ms.length), ms[j]'(hjm) = true →
      ks[j]'(hjk) < out.length →
      (∀ j' (_hj' : j' < v.length) (hk' : j' < ks.length) (hm' : j' < ms.length), j' ≠ j →
        ms[j']'(hm') = true → ks[j']'(hk') ≠ ks[j]'(hjk)) →
      ∀ (k : Nat) (_hke : ks[j]'(hjk) = k), (scatterElems cast v ks ms out)[k]? = some (cast (v[j]'(hj))) := by
  intro v
  induction v with
  | nil => intro ks ms out j hj; simp at hj
  | cons x xs ih =>
    intro ks ms out j hj hjk hjm hm hk huniq
    cases ks with
    | nil => simp at hjk
    | cons k ks =>
      cases ms with
      | nil => simp at hjm
      | cons m ms =>
        have htail : ∀ j' (hj' : j' < xs.length) (hk' : j' < ks.length) (hm' : j' < ms.length), j' + 1 ≠ j →
            ms[j']'(hm') = true → ks[j']'(hk') ≠ (k :: ks)[j]'(hjk) := by
          intro j' hj' hk' hm' hne hm2
          have := huniq (j' + 1) (Nat.succ_lt_succ hj') (Nat.succ_lt_succ hk')
            (Nat.succ_lt_succ hm') hne hm2
          rw [List.getElem_cons_succ] at this
          exact this
        cases j with
        | zero =>
          have e0 : (k :: ks)[0]'(hjk) = k := List.getElem_cons_zero k ks hjk
          rw [scatterElems_cons_true cast x xs k ks m ms out hm hk]
          intro k' hke'
          subst k'
          rw [e0, List.getElem_cons_zero x xs hj]
          have hset : (out.set k (cast x))[k]? = some (cast x) := by
            apply List.getElem?_eq_some_iff.2
            refine ⟨?_, ?_⟩
            · rw [List.length_set]; exact hk
            · rw [List.getElem_set (by rw [List.length_set]; exact hk), ite_eq_left rfl]
          rw [scatterElems_get?_untargeted cast xs ks ms (out.set k (cast x)) k
            (fun j' hj' hk' hm' hm3 => by
              rw [← e0]
              exact htail j' hj' hk' hm' (by omega) hm3)]
          exact hset
        | succ n =>
          have e : (k :: ks)[n + 1]'(hjk) = ks[n]'(Nat.lt_of_succ_lt_succ hjk) :=
            List.getElem_cons_succ k ks n hjk
          have hm' : ms[n]'(Nat.lt_of_succ_lt_succ hjm) = true := by
            rw [← List.getElem_cons_succ m ms n hjm]
            exact hm
          have htail' : ∀ j' (hj' : j' < xs.length) (hk' : j' < ks.length) (hm2 : j' < ms.length), j' ≠ n →
              ms[j']'(hm2) = true → ks[j']'(hk') ≠ ks[n]'(Nat.lt_of_succ_lt_succ hjk) := by
            intro j' hj' hk' hm2 hne hm3
            have h := htail j' hj' hk' hm2 (by omega) hm3
            rwa [e] at h
          by_cases hc : m = true ∧ k < out.length
          · rw [scatterElems_cons_true cast x xs k ks m ms out hc.1 hc.2]
            intro k' hke'
            subst k'
            rw [e, List.getElem_cons_succ x xs n hj]
            have h := ih ks ms (out.set k (cast x)) n (Nat.lt_of_succ_lt_succ hj)
              (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hjm) hm'
              (by rw [List.length_set]; exact hk) htail'
              (ks[n]'(Nat.lt_of_succ_lt_succ hjk)) rfl
            exact h
          · rw [scatterElems_cons_false cast x xs k ks m ms out hc]
            intro k' hke'
            subst k'
            rw [e, List.getElem_cons_succ x xs n hj]
            exact ih ks ms out n (Nat.lt_of_succ_lt_succ hj)
              (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hjm) hm' hk htail'
              (ks[n]'(Nat.lt_of_succ_lt_succ hjk)) rfl

/-- [simd.permute.memory]/20 (Effects) for a selected, uniquely targeted index:
element-access form. -/
theorem scatterElems_getElem_selected {T U : Type} (cast : T → U) (v : List T) (ks : List Nat)
    (ms : List Bool) (out : List U) (j : Nat) (hj : j < v.length) (hjk : j < ks.length)
    (hjm : j < ms.length) (hm : ms[j]'(hjm) = true)
    (hun : ∀ j' (_hj' : j' < v.length) (hk' : j' < ks.length) (hm' : j' < ms.length), j' ≠ j →
      ms[j']'(hm') = true → ks[j']'(hk') ≠ ks[j]'(hjk)) (hk : ks[j]'(hjk) < out.length) :
    (scatterElems cast v ks ms out)[ks[j]'(hjk)]'(by rw [scatterElems_length]; exact hk) =
      cast (v[j]'(hj)) := by
  have h := scatterElems_get?_selected cast v ks ms out j hj hjk hjm hm hk hun _ rfl
  obtain ⟨h', hEq⟩ := List.getElem?_eq_some_iff.1 h
  rw [hEq]

/-- `partial_scatter_to(v, out, mask, indices, f)` ([simd.permute.memory]/15-20).
Effects: for all `i` in the range of `[0, I::size())`, if
`mask[i] && (indices[i] < ranges::size(out))` is `true`, evaluates
`ranges::data(out)[indices[i]] = static_cast<ranges::range_value_t<R>>(v[i])`.
Expects: for all selected indices `i`, the values `indices[i]` are unique. -/
def partialScatterTo {T U : Type} (cast : T → U) (v : SimdVec T) (out : List U)
    (mask : SimdMask) (indices : SimdVec Nat) : List U :=
  scatterElems cast v.elems indices.elems mask.elems out

theorem partialScatterTo_length {T U : Type} (cast : T → U) (v : SimdVec T) (out : List U)
    (mask : SimdMask) (indices : SimdVec Nat) :
    (partialScatterTo cast v out mask indices).length = out.length :=
  scatterElems_length cast v.elems indices.elems mask.elems out

/-- [simd.permute.memory]/20 (Effects): an index not targeted by any selected
position is unchanged. -/
theorem partialScatterTo_getElem_untargeted {T U : Type} (cast : T → U) (v : SimdVec T) (out : List U)
    (mask : SimdMask) (indices : SimdVec Nat) (i : Nat) (hi : i < out.length)
    (h : ∀ j (_hj : j < v.size) (hk : j < indices.size) (hm : j < mask.size), mask[j]'(hm) = true →
      indices[j]'(hk) ≠ i) :
    (partialScatterTo cast v out mask indices)[i]'(by rw [partialScatterTo_length]; exact hi) = out[i]'(hi) :=
  scatterElems_getElem_untargeted cast v.elems indices.elems mask.elems out i hi h

/-- [simd.permute.memory]/20 (Effects) for a selected, uniquely targeted index. -/
theorem partialScatterTo_getElem {T U : Type} (cast : T → U) (v : SimdVec T) (out : List U)
    (mask : SimdMask) (indices : SimdVec Nat) (j : Nat) (hj : j < v.size) (hji : j < indices.size)
    (hjm : j < mask.size) (hmask : mask[j]'(hjm) = true)
    (hk : indices[j]'(hji) < out.length)
    (hunique : ∀ j' (_hj' : j' < v.size) (hk' : j' < indices.size) (hm' : j' < mask.size), j' ≠ j →
      mask[j']'(hm') = true → indices[j']'(hk') ≠ indices[j]'(hji)) :
    (partialScatterTo cast v out mask indices)[indices[j]'(hji)]'(by
      rw [partialScatterTo_length]; exact hk) = cast (v[j]'(hj)) :=
  scatterElems_getElem_selected cast v.elems indices.elems mask.elems out j hj hji hjm hmask hunique hk

/-- `unchecked_scatter_to(v, out, indices, f)` ([simd.permute.memory]/9-14).
Expects: all values in `select(mask, indices, I::value_type())` are in the
range of `[0, ranges::size(out))`. Effects: equivalent to
`partial_scatter_to(v, out, mask, indices, f)`. -/
def uncheckedScatterTo {T U : Type} (cast : T → U) (v : SimdVec T) (out : List U)
    (mask : SimdMask) (indices : SimdVec Nat) : List U := partialScatterTo cast v out mask indices

/-- [simd.permute.memory]/12 (Effects). -/
theorem uncheckedScatterTo_eq_partialScatterTo {T U : Type} (cast : T → U) (v : SimdVec T) (out : List U)
    (mask : SimdMask) (indices : SimdVec Nat) :
    uncheckedScatterTo cast v out mask indices = partialScatterTo cast v out mask indices := rfl

/-- [simd.permute.memory]/11 (Expects): the precondition on `unchecked_scatter_to`
is that every selected index is in range. -/
def ScatterPrecondition (out : List U) (mask : SimdMask) (indices : SimdVec Nat) : Prop :=
  ∀ j (hj : j < indices.size) (hm : j < mask.size), mask[j]'(hm) = true → indices[j]'(hj) < out.length

/-- [simd.permute.memory]/12 (Effects) for a selected index under the precondition. -/
theorem uncheckedScatterTo_getElem {T U : Type} (cast : T → U) (v : SimdVec T) (out : List U)
    (mask : SimdMask) (indices : SimdVec Nat) (hpre : ScatterPrecondition out mask indices)
    (j : Nat) (hj : j < v.size) (hji : j < indices.size) (hjm : j < mask.size) (hmask : mask[j]'(hjm) = true)
    (hunique : ∀ j' (_hj' : j' < v.size) (hk' : j' < indices.size) (hm' : j' < mask.size), j' ≠ j →
      mask[j']'(hm') = true → indices[j']'(hk') ≠ indices[j]'(hji)) :
    (uncheckedScatterTo cast v out mask indices)[indices[j]'(hji)]'(by
      rw [uncheckedScatterTo, partialScatterTo_length]; exact hpre j hji hjm hmask) =
      cast (v[j]'(hj)) :=
  partialScatterTo_getElem cast v out mask indices j hj hji hjm hmask (hpre j hji hjm hmask) hunique

-- Check ([simd.permute.dynamic]/3).
#guard permuteDynamic 0 (SimdVec.ofList [10, 20, 30]) (SimdVec.ofList [2, 0, 1, 1])
  = SimdVec.ofList [30, 10, 20, 20]

-- Check ([simd.permute.mask]/5): `compress` keeps the selected elements.
#guard compress (fun _ => 0) (SimdVec.ofList [10, 20, 30]) (SimdVec.ofList [false, true, true])
  = SimdVec.ofList [20, 30, 0]

-- Check ([simd.permute.mask]/15): `expand`.
#guard expand 0 (SimdVec.ofList [10, 20]) (SimdVec.ofList [true, false, true]) (SimdVec.ofList [0, 0, 0])
  = SimdVec.ofList [10, 0]

-- Check ([simd.permute.memory]/13): `partial_gather_from`.
#guard partialGatherFrom (fun x : Int => x * 2) 0 [1, 2, 3] (SimdVec.ofList [true, false, true])
    (SimdVec.ofList [2, 0, 1]) = SimdVec.ofList [6, 0, 4]

-- Check ([simd.permute.memory]/20): `partial_scatter_to`.
#guard partialScatterTo (fun x : Int => x * 2) (SimdVec.ofList [1, 2, 3]) [0, 0, 0, 0]
    (SimdVec.ofList [true, false, true]) (SimdVec.ofList [2, 0, 1]) = [0, 6, 2, 0]

end CppStd.Numerics.Part09
