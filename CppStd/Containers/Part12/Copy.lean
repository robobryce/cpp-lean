import CppStd.Containers.Part12.Mdspan

/-!
# Multidimensional copy algorithms ([mdspan.copy]).
-/

namespace CppStd.Containers.Part12

/-! ### Multidimensional copy algorithms ([mdspan.copy]) -/

/-- The constraints of `copy(src, dst)` ([mdspan.copy]/1): both arguments are
`mdspan` specializations with the same rank, and each static extent is either
dynamic or the same in both. -/
def CopyConstraints (src dst : Mdspan α) : Prop :=
  Mdspan.rank src = Mdspan.rank dst ∧
    ∀ k, Mdspan.static_extent src k = none ∨ Mdspan.static_extent src k = Mdspan.static_extent dst k

/-- The (soft) preconditions of `copy` ([mdspan.copy]/2): `dst` is unique and
no element of `src` is also an element of `dst`. -/
def CopyExpects (src dst : Mdspan α) : Prop :=
  dst.is_unique = true ∧
    ∀ i ∈ src.map.ext.indexSpace, ∀ j ∈ dst.map.ext.indexSpace,
      dst.acc.offset dst.ptr (dst.map.call j) ≠ src.acc.offset src.ptr (src.map.call i)

/-- The hard precondition of `copy` ([mdspan.copy]/3): the extents agree. -/
def CopyHardExpects (src dst : Mdspan α) : Prop := src.map.ext = dst.map.ext

/-- Unconditional element access of `src` at a multidimensional index. -/
def get' (m : Mdspan α) (buf : List α) (i : List Nat) : α :=
  m.acc.access buf m.ptr (m.map.call i)

theorem get_eq_get' (m : Mdspan α) (buf : List α) (i : List Nat) (h : m.map.ext.IsIndexIn i) :
    m.get buf i h = get' m buf i := rfl

/-- Assigns each `(offset, value)` pair to the buffer, in order. -/
def copyList : List (Nat × α) → List α → List α
  | [], buf => buf
  | (o, v) :: rest, buf => (copyList rest buf).set o v

theorem copyList_length [Inhabited α] (l : List (Nat × α)) (buf : List α) : (copyList l buf).length = buf.length := by
  induction l generalizing buf with
  | nil => rfl
  | cons p rest ih => simp only [copyList, List.length_set, ih]

/-- Assignments to other offsets do not affect a given offset. -/
theorem copyList_getElem!_not_mem [Inhabited α] {l : List (Nat × α)} {buf : List α} {o : Nat} (ho : o < buf.length)
    (h : ∀ p ∈ l, p.1 ≠ o) : (copyList l buf)[o]! = buf[o]! := by
  induction l generalizing buf with
  | nil => rfl
  | cons p rest ih =>
    show ((copyList rest buf).set p.1 p.2)[o]! = buf[o]!
    have hne : p.1 ≠ o := h p List.mem_cons_self
    simp only [List.getElem!_eq_getElem?_getD]
    have e : ((copyList rest buf).set p.1 p.2)[o]? = (copyList rest buf)[o]? := List.getElem?_set_ne hne
    rw [e]
    simpa only [List.getElem!_eq_getElem?_getD] using ih ho (fun q hq => h q (List.mem_cons_of_mem p hq))

/-- If a pair `(o, v)` occurs and `o` is assigned nowhere else, the final
value at `o` is `v`. -/
theorem copyList_getElem!_mem_unique [Inhabited α] {l : List (Nat × α)} {buf : List α} {o : Nat} {v : α}
    (ho : o < buf.length) (hmem : (o, v) ∈ l)
    (h : ∀ p ∈ l, p.1 = o → p = (o, v)) : (copyList l buf)[o]! = v := by
  induction l generalizing buf with
  | nil => simp at hmem
  | cons p rest ih =>
    have hb : o < (copyList rest buf).length := by rw [copyList_length rest buf]; exact ho
    simp only [copyList]
    rcases List.mem_cons.mp hmem with hp | hmem
    · rw [show p = (o, v) from hp.symm]
      simp [hb]
    · rcases Classical.em (p.1 = o) with hpo | hpo
      · rw [h p List.mem_cons_self hpo]
        simp [hb]
      · simp only [List.getElem!_eq_getElem?_getD]
        have e : ((copyList rest buf).set p.1 p.2)[o]? = (copyList rest buf)[o]? := List.getElem?_set_ne hpo
        rw [e]
        simpa only [List.getElem!_eq_getElem?_getD] using ih ho hmem (fun q hq => h q (List.mem_cons_of_mem p hq))

/-- `copy(src, dst)` ([mdspan.copy]/4): assigns each element of `src` to the
element of `dst` at the same multidimensional index, returning the updated
destination buffer. -/
def copy (src dst : Mdspan α) (srcBuf dstBuf : List α) : List α :=
  copyList ((src.map.ext.indexSpace).map (fun i =>
    (dst.acc.offset dst.ptr (dst.map.call i), get' src srcBuf i))) dstBuf

/-- Effects of `copy` ([mdspan.copy]/4): when the extents agree, the destination
offsets are in range and `dst` is unique, each element of `dst` is assigned the
corresponding element of `src`. -/
theorem copy_effects [Inhabited α] (src dst : Mdspan α) (srcBuf dstBuf : List α) (hext : src.map.ext = dst.map.ext)
    (hrange : AccessibleRange dstBuf dst.acc dst.ptr dst.map.requiredSpanSize)
    (huniq : ∀ i ∈ dst.map.ext.indexSpace, ∀ j ∈ dst.map.ext.indexSpace,
      dst.map.call i = dst.map.call j → i = j)
    (hinj : ∀ a b, dst.acc.offset dst.ptr a = dst.acc.offset dst.ptr b → a = b)
    {i : List Nat} (hi : i ∈ src.map.ext.indexSpace) :
    (copy src dst srcBuf dstBuf)[dst.acc.offset dst.ptr (dst.map.call i)]! = get' src srcBuf i := by
  have hlen : ∀ p ∈ (src.map.ext.indexSpace).map (fun i =>
      (dst.acc.offset dst.ptr (dst.map.call i), get' src srcBuf i)),
      p.1 < dstBuf.length := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    exact hrange _ (LayoutMapping.call_lt_requiredSpanSize _ (Extents.mem_indexSpace.mp (hext ▸ hj)))
  refine copyList_getElem!_mem_unique (hlen _ (List.mem_map_of_mem hi)) (List.mem_map_of_mem hi) ?_
  intro p hp hpo
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  simp only [Prod.mk.injEq]
  have hj' : j ∈ dst.map.ext.indexSpace := hext ▸ hj
  have hji : j = i := huniq j hj' i (hext ▸ hi) (hinj _ _ hpo)
  exact ⟨hji ▸ rfl, hji ▸ rfl⟩

/-- `fill(dst, value)` ([mdspan.copy]/5): assigns `value` to each element of
`dst`, returning the updated buffer. -/
def fill (dst : Mdspan α) (value : α) (dstBuf : List α) : List α :=
  copyList ((dst.map.ext.indexSpace).map (fun i => (dst.acc.offset dst.ptr (dst.map.call i), value))) dstBuf

/-- Effects of `fill` ([mdspan.copy]/5): every element of `dst` holds `value`. -/
theorem fill_effects [Inhabited α] (dst : Mdspan α) (value : α) (dstBuf : List α)
    (hrange : AccessibleRange dstBuf dst.acc dst.ptr dst.map.requiredSpanSize)
    (hinj : ∀ a b, dst.acc.offset dst.ptr a = dst.acc.offset dst.ptr b → a = b)
    {i : List Nat} (hi : i ∈ dst.map.ext.indexSpace) :
    (fill dst value dstBuf)[dst.acc.offset dst.ptr (dst.map.call i)]! = value := by
  have hlen : ∀ p ∈ (dst.map.ext.indexSpace).map (fun i => (dst.acc.offset dst.ptr (dst.map.call i), value)),
      p.1 < dstBuf.length := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    exact hrange _ (LayoutMapping.call_lt_requiredSpanSize _ (Extents.mem_indexSpace.mp hj))
  refine copyList_getElem!_mem_unique (hlen _ (List.mem_map_of_mem hi)) (List.mem_map_of_mem hi) ?_
  intro p hp hpo
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  have hji : dst.map.call j = dst.map.call i := hinj _ _ hpo
  exact hji ▸ rfl

end CppStd.Containers.Part12
