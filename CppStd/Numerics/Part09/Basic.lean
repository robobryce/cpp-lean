import CppStd.Core

/-!
# Data-parallel objects for [simd.nonmembers]

Vocabulary shared by the subclauses of [simd.nonmembers]. The definitions
are owned by earlier subclauses of [simd] (the owning label is cited).

A `basic_vec<T, Abi>` ([simd.class]) is modelled as `SimdVec T`: a sequence of
elements. Its width `basic_vec<T, Abi>::size()` is a constant expression of the
type in C++; here it is `SimdVec.size`, and the type-level constraints
"`V::size() == I::size()`" of the draft become hypotheses on sizes. A
`basic_mask<Bytes, Abi>` ([simd.mask.overview]) is a `SimdMask`, i.e. a
`SimdVec Bool`.
-/

namespace CppStd.Numerics.Part09

/-- A data-parallel object `basic_vec<T, Abi>` ([simd.class.overview]): a
sequence of elements of the value type. -/
structure SimdVec (T : Type) where
  /-- The elements, in index order. -/
  elems : List T
  deriving Repr, DecidableEq

instance {T : Type} : Inhabited (SimdVec T) := ⟨⟨[]⟩⟩

/-- A `basic_mask<Bytes, Abi>` ([simd.mask.overview]): a data-parallel object of
`bool` whose width equals the width of the `basic_vec` it belongs to. -/
abbrev SimdMask := SimdVec Bool

namespace SimdVec

/-- `basic_vec::size()` ([simd.class.overview]): the number of elements. -/
def size {T : Type} (x : SimdVec T) : Nat := x.elems.length

/-- `x[i]?`: the `i`-th element if `i` is in the range of `[0, size())`. -/
def get? {T : Type} (x : SimdVec T) (i : Nat) : Option T := x.elems[i]?

instance {T : Type} : GetElem (SimdVec T) Nat T (fun x i => i < x.size) where
  getElem x i h := x.elems[i]

theorem size_eq {T : Type} (x : SimdVec T) : x.size = x.elems.length := rfl

@[simp] theorem size_mk {T : Type} (l : List T) : (SimdVec.mk l).size = l.length := rfl

@[simp] theorem getElem_mk {T : Type} (l : List T) (i : Nat) (h : i < (SimdVec.mk l).size) :
    (SimdVec.mk l)[i] = l[i] := rfl

theorem getElem_eq_elems {T : Type} {x : SimdVec T} {i : Nat} (h : i < x.size) :
    x[i] = x.elems[i] := rfl

/-- Two data-parallel objects are equal if their element sequences are. -/
theorem ext {T : Type} {x y : SimdVec T} (h : x.elems = y.elems) : x = y := by
  cases x <;> cases y <;> exact congrArg SimdVec.mk h

theorem elems_eq {T : Type} {x y : SimdVec T} (h : x = y) : x.elems = y.elems := by rw [h]

/-- Equality element by element, given equal sizes. -/
theorem ext_getElem {T : Type} {x y : SimdVec T} (hs : x.size = y.size)
    (h : ∀ i (hi : i < x.size), x[i] = y[i]) : x = y := by
  apply ext
  apply List.ext_getElem
  · simpa only [size] using hs
  · intro i h₁ h₂; exact h i (by simpa only [size] using h₁)

/-- The `i`-th element exists iff `i` is in the range of `[0, size())`
([simd.subscr]). -/
theorem get?_eq_some_iff {T : Type} {x : SimdVec T} {i : Nat} {v : T} :
    x.get? i = some v ↔ ∃ h : i < x.size, x[i] = v := by
  simp only [get?, List.getElem?_eq_some_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Builds a data-parallel object of width `n` from a generator: the
`basic_vec(G&& gen)` constructor of [simd.ctor]/7, whose `i`-th element is
`gen(i)`. -/
def ofFn {T : Type} (n : Nat) (f : Nat → T) : SimdVec T := ⟨(List.range n).map f⟩

theorem size_ofFn {T : Type} (n : Nat) (f : Nat → T) : (ofFn n f).size = n := by
  simp only [ofFn, size_eq, List.length_map, List.length_range]

theorem getElem_ofFn {T : Type} (n : Nat) (f : Nat → T) (i : Nat) (hi : i < n) :
    (ofFn n f)[i]'(by rw [size_ofFn]; exact hi) = f i := by
  have h1 : i < (List.range n).length := by simpa using hi
  have h2 : i < (List.map f (List.range n)).length := by simpa using hi
  have e := List.getElem_map (f := f) (l := List.range n) (i := i) (h := h2)
  rw [List.getElem_range h1] at e
  exact e

/-- Constructs from a list (used in examples and by the library functions
whose element sequences are computed as lists). -/
def ofList {T : Type} (l : List T) : SimdVec T := ⟨l⟩

@[simp] theorem getElem_ofList {T : Type} (l : List T) (i : Nat) (h : i < (ofList l).size) :
    (ofList l)[i] = l[i] := rfl

@[simp] theorem size_ofList {T : Type} (l : List T) : (ofList l).size = l.length := rfl

/-- The empty data-parallel object. -/
def nil {T : Type} : SimdVec T := ⟨[]⟩

/-- Concatenation of the element sequences; `cat` of [simd.creation] is defined
in terms of it. -/
def append {T : Type} (x y : SimdVec T) : SimdVec T := ⟨x.elems ++ y.elems⟩

theorem size_append {T : Type} (x y : SimdVec T) : (x.append y).size = x.size + y.size := by
  simp only [append, size_eq, List.length_append]

theorem getElem_append_left {T : Type} {x y : SimdVec T} {i : Nat} (h : i < x.size) :
    (x.append y)[i]'(by simp only [size_append]; exact Nat.lt_add_right y.size h) = x[i] := by
  exact List.getElem_append_left h

theorem getElem_append_right {T : Type} {x y : SimdVec T} {i : Nat} (h : i < y.size) :
    (x.append y)[x.size + i]'(by simp only [size_append]; exact Nat.add_lt_add_left h x.size) = y[i] := by
  have hl : x.elems.length ≤ x.elems.length + i := Nat.le_add_right _ _
  have e := (List.getElem_append_right' x.elems h).symm
  simp only [Nat.add_comm i x.elems.length] at e
  exact e

/-- Unary element-wise operation ([simd.general]/4). -/
def map {T U : Type} (f : T → U) (x : SimdVec T) : SimdVec U := ⟨x.elems.map f⟩

@[simp] theorem size_map {T U : Type} (f : T → U) (x : SimdVec T) : (x.map f).size = x.size := by
  simp only [map, size_eq, List.length_map]

theorem getElem_map {T U : Type} (f : T → U) (x : SimdVec T) {i : Nat} (h : i < x.size) :
    (x.map f)[i]'(by simp only [size_map]; exact h) = f x[i] := by
  have h2 : i < (x.elems.map f).length := by rw [List.length_map]; exact h
  exact List.getElem_map f (h := h2)

/-- Binary element-wise operation ([simd.general]/4): applies `f` to
corresponding elements. -/
def map2 {T U V : Type} (f : T → U → V) (x : SimdVec T) (y : SimdVec U) : SimdVec V :=
  ⟨x.elems.zipWith f y.elems⟩

@[simp] theorem map2_elems {T U V : Type} (f : T → U → V) (x : SimdVec T) (y : SimdVec U) :
    (x.map2 f y).elems = List.zipWith f x.elems y.elems := rfl

@[simp] theorem map_elems {T U : Type} (f : T → U) (x : SimdVec T) :
    (x.map f).elems = List.map f x.elems := rfl

@[simp] theorem append_elems {T : Type} (x y : SimdVec T) : (x.append y).elems = x.elems ++ y.elems := rfl

@[simp] theorem ofFn_elems {T : Type} (n : Nat) (f : Nat → T) :
    (ofFn n f).elems = (List.range n).map f := rfl

@[simp] theorem size_map2 {T U V : Type} (f : T → U → V) (x : SimdVec T) (y : SimdVec U) :
    (x.map2 f y).size = min x.size y.size := by
  simp only [map2, size_eq, List.length_zipWith]

theorem getElem_map2 {T U V : Type} (f : T → U → V) {x : SimdVec T} {y : SimdVec U} {i : Nat}
    (hx : i < x.size) (hy : i < y.size) :
    (x.map2 f y)[i]'(by simp only [size_map2]; exact Nat.lt_min.2 ⟨hx, hy⟩) = f x[i] y[i] := by
  have h2 : i < (x.elems.zipWith f y.elems).length := by
    rw [List.length_zipWith]; exact Nat.lt_min.2 ⟨hx, hy⟩
  exact List.getElem_zipWith (h := h2)

/-- Element access as a plain function: `x.nth i h` is the `i`-th element of
`x`, for `i` in the range of `[0, size())`. -/
def nth {T : Type} (x : SimdVec T) (i : Nat) (h : i < x.size) : T := x.elems[i]

@[simp] theorem nth_eq {T : Type} (x : SimdVec T) (i : Nat) (h : i < x.size) :
    x.nth i h = x.elems[i] := rfl

/-- Element access on the element sequences: binary case. -/
theorem map2_nth {T U V : Type} (f : T → U → V) {x : SimdVec T} {y : SimdVec U} {i : Nat}
    (hx : i < x.size) (hy : i < y.size) :
    (x.map2 f y).nth i (by simp only [map2, SimdVec.size_eq, List.length_zipWith]; exact Nat.lt_min.2 ⟨hx, hy⟩) =
      f (x.nth i hx) (y.nth i hy) :=
  List.getElem_zipWith

/-- Element access on the element sequences: unary case. -/
theorem map_nth {T U : Type} (f : T → U) {x : SimdVec T} {i : Nat} (h : i < x.size) :
    (x.map f).nth i (by simp only [map, SimdVec.size_eq, List.length_map]; exact h) = f (x.nth i h) :=
  List.getElem_map f

/-- Equality via the element sequences. -/
theorem ext_nth {T : Type} {x y : SimdVec T} (hs : x.size = y.size)
    (h : ∀ (i : Nat) (h₁ : i < x.size) (_ : i < y.size), x.nth i h₁ = y.nth i (hs ▸ h₁)) : x = y := by
  refine ext (List.ext_getElem ?_ ?_)
  · simpa only [size_eq] using hs
  · intro i h₁ h₂; exact h i h₁ (by simpa only [size_eq] using h₂)

/-- Replaces the `i`-th element. -/
def setElem {T : Type} (x : SimdVec T) (i : Nat) (v : T) : SimdVec T := ⟨x.elems.set i v⟩

@[simp] theorem size_setElem {T : Type} (x : SimdVec T) (i : Nat) (v : T) :
    (x.setElem i v).size = x.size := by simp only [setElem, size_eq, List.length_set]

theorem getElem_setElem_self {T : Type} {x : SimdVec T} {i : Nat} (h : i < x.size) (v : T) :
    (x.setElem i v)[i]'(by simp only [size_setElem]; exact h) = v := by
  have e := List.getElem_set (l := x.elems) (i := i) (j := i) (a := v) (by rw [List.length_set]; exact h)
  simp only [reduceIte] at e
  exact e

theorem getElem_setElem_ne {T : Type} {x : SimdVec T} {i j : Nat} (h : i ≠ j) (v : T)
    (hj : j < x.size) : (x.setElem i v)[j]'(by simp only [size_setElem]; exact hj) = x[j] :=
  List.getElem_set_ne h (by rw [List.length_set]; exact hj)

/-- The first `n` elements and the rest. -/
def take {T : Type} (n : Nat) (x : SimdVec T) : SimdVec T := ⟨x.elems.take n⟩

def drop {T : Type} (n : Nat) (x : SimdVec T) : SimdVec T := ⟨x.elems.drop n⟩

@[simp] theorem size_take {T : Type} (n : Nat) (x : SimdVec T) : (x.take n).size = min n x.size := by
  simp only [take, size_eq, List.length_take]

@[simp] theorem size_drop {T : Type} (n : Nat) (x : SimdVec T) : (x.drop n).size = x.size - n := by
  simp only [drop, size_eq, List.length_drop]

theorem take_append_drop {T : Type} (n : Nat) (x : SimdVec T) : (x.take n).append (x.drop n) = x := by
  apply ext; simp only [take, drop, append, List.take_append_drop]

end SimdVec

/-! ## Masks -/

namespace SimdMask

/-- `V::mask_type(true)`: the mask selecting every element. -/
def true_ (n : Nat) : SimdMask := .ofList (List.replicate n true)

/-- `V::mask_type(false)`: the mask selecting no element. -/
def false_ (n : Nat) : SimdMask := .ofList (List.replicate n false)

@[simp] theorem size_true (n : Nat) : (true_ n).size = n := by
  simp only [true_, SimdVec.ofList, SimdVec.size_eq, List.length_replicate]

@[simp] theorem size_false (n : Nat) : (false_ n).size = n := by
  simp only [false_, SimdVec.ofList, SimdVec.size_eq, List.length_replicate]

@[simp] theorem getElem_true {n i : Nat} (h : i < (true_ n).size) : (true_ n)[i] = true := by
  simp [true_]; exact List.getElem_replicate h

@[simp] theorem getElem_false {n i : Nat} (h : i < (false_ n).size) : (false_ n)[i] = false := by
  simp [false_]; exact List.getElem_replicate h

/-- `all_of(mask)` ([simd.mask.all]): `true` iff every element is `true`. -/
def allOf (m : SimdMask) : Bool := m.elems.all id

/-- `none_of(mask)` ([simd.mask.none]): `true` iff no element is `true`. -/
def noneOf (m : SimdMask) : Bool := m.elems.all (fun b => !b)

/-- `any_of(mask)` ([simd.mask.some]). -/
def anyOf (m : SimdMask) : Bool := m.elems.any id

/-- `reduce_count(mask)` ([simd.mask.count]): the number of `true` elements. -/
def reduceCount (m : SimdMask) : Nat := m.elems.count true

/-- `reduce_min_index(mask)` ([simd.mask.count]/2): the index of the first
`true` element, if any. -/
def reduceMinIndex? (m : SimdMask) : Option Nat := m.elems.findIdx? (fun b => b)

/-- Auxiliary for `selectedIndices`: the indices (offset by `off`) of the
`true` elements of a list of `bool`. -/
def indicesGo (off : Nat) : List Bool → List Nat
  | [] => []
  | b :: l => (if b then [off] else []) ++ indicesGo (off + 1) l

theorem length_indicesGo (l : List Bool) (off : Nat) :
    (indicesGo off l).length = l.count true := by
  induction l generalizing off with
  | nil => simp [indicesGo]
  | cons b l ih => cases b <;> simp [indicesGo, ih]

theorem indicesGo_cons_true (off : Nat) (l : List Bool) :
    indicesGo off (true :: l) = off :: indicesGo (off + 1) l := by
  simp [indicesGo]

theorem indicesGo_cons_false (off : Nat) (l : List Bool) :
    indicesGo off (false :: l) = indicesGo (off + 1) l := by
  simp [indicesGo]

theorem mem_indicesGo {l : List Bool} {off i : Nat} :
    i ∈ indicesGo off l ↔ ∃ k : Nat, (∃ h : k < l.length, l[k] = true) ∧ i = off + k := by
  induction l generalizing off with
  | nil => simp [indicesGo]
  | cons b l ih =>
    cases b with
    | true =>
      rw [indicesGo_cons_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, ⟨h, e⟩, rfl⟩)
        · exact ⟨0, ⟨Nat.zero_lt_succ _, rfl⟩, rfl⟩
        · exact ⟨k + 1, ⟨by simpa using h, by simpa using e⟩, by omega⟩
      · rintro ⟨k, ⟨hk, ek⟩, rfl⟩
        match k, hk, ek with
        | 0, _, _ => exact Or.inl rfl
        | (k + 1), hk, ek => exact Or.inr ⟨k, ⟨by simpa using hk, by simpa using ek⟩, by omega⟩
    | false =>
      rw [indicesGo_cons_false, ih]
      constructor
      · rintro ⟨k, ⟨h, e⟩, rfl⟩
        exact ⟨k + 1, ⟨by simpa using h, by simpa using e⟩, by omega⟩
      · rintro ⟨k, ⟨hk, ek⟩, rfl⟩
        match k, hk, ek with
        | 0, _, ek => exact absurd ek (by simp)
        | (k + 1), hk, ek => exact ⟨k, ⟨by simpa using hk, by simpa using ek⟩, by omega⟩

/-- The selected indices of `mask` ([simd.general]/5): the integers `i` in the
range of `[0, size())` for which `mask[i]` is `true`, in ascending order. -/
def selectedIndices (m : SimdMask) : List Nat := indicesGo 0 m.elems

theorem mem_selectedIndices {m : SimdMask} {i : Nat} :
    i ∈ m.selectedIndices ↔ ∃ h : i < m.size, m[i] = true := by
  simp only [selectedIndices, mem_indicesGo]
  constructor
  · rintro ⟨k, ⟨h, e⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · show 0 + k < m.elems.length; omega
    · simp only [Nat.zero_add]; exact e
  · rintro ⟨h, e⟩; exact ⟨i, ⟨by simpa only [SimdVec.size_eq] using h, e⟩, by omega⟩

/-- A mask is determined by its selected indices. -/
theorem ext_selectedIndices {m₁ m₂ : SimdMask} (hs : m₁.size = m₂.size)
    (h : m₁.selectedIndices = m₂.selectedIndices) : m₁ = m₂ := by
  apply SimdVec.ext_getElem hs
  intro i hi
  have hi₂ : i < m₂.size := by rw [← hs]; exact hi
  cases hm₁ : m₁[i] with
  | true =>
    have hm : i ∈ m₁.selectedIndices := mem_selectedIndices.mpr ⟨hi, hm₁⟩
    have hm₂' := mem_selectedIndices.mp (h ▸ hm)
    simp only [hm₂'.choose_spec]
  | false =>
    cases hm₂ : m₂[i] with
    | false => rfl
    | true =>
      have hm : i ∈ m₂.selectedIndices := mem_selectedIndices.mpr ⟨hi₂, hm₂⟩
      have hm₁' : i ∈ m₁.selectedIndices := by rw [h]; exact hm
      have := mem_selectedIndices.mp hm₁'
      rw [this.choose_spec] at hm₁
      exact Bool.noConfusion hm₁

/-- The selected indices are in ascending order ([simd.permute.mask]/4
`exposid{set-indices}`). -/
theorem selectedIndices_pairwise (m : SimdMask) : m.selectedIndices.Pairwise (· < ·) := by
  have go : ∀ (l : List Bool) (off : Nat), (indicesGo off l).Pairwise (· < ·) ∧
      ∀ i ∈ indicesGo off l, off ≤ i := by
    intro l
    induction l with
    | nil => intro off; simp [indicesGo]
    | cons b l ih =>
      intro off
      obtain ⟨hw, hle⟩ := ih (off + 1)
      cases b with
      | true =>
        rw [indicesGo_cons_true]
        refine ⟨List.Pairwise.cons (fun a' ha' => by have := hle _ ha'; omega) hw, fun i hi => ?_⟩
        rcases List.mem_cons.1 hi with h | hi
        · subst h; exact Nat.le_refl _
        · have := hle _ hi; omega
      | false =>
        rw [indicesGo_cons_false]
        refine ⟨hw, fun i hi => ?_⟩
        have := hle _ hi; omega
  exact (go m.elems 0).1

/-- `reduce_count` counts the selected indices. -/
theorem reduceCount_eq_length_selectedIndices (m : SimdMask) :
    m.reduceCount = m.selectedIndices.length := by
  simp only [reduceCount, selectedIndices, length_indicesGo]

/-- If `i` is selected then its position in the selected indices is less than
`reduce_count`. -/
theorem idxOf_lt_reduceCount {m : SimdMask} {b : Nat} (h : b ∈ m.selectedIndices) :
    m.selectedIndices.idxOf b < m.reduceCount := by
  rw [reduceCount_eq_length_selectedIndices]
  exact List.idxOf_lt_length_of_mem h

theorem getElem_iff_mem_indicesGo {l : List Bool} {off k : Nat} (h : k < l.length) :
    l[k] = true ↔ off + k ∈ indicesGo off l := by
  rw [mem_indicesGo]
  constructor
  · intro e; exact ⟨k, ⟨h, e⟩, rfl⟩
  · rintro ⟨k', ⟨_, e⟩, hk⟩
    have hk' : k = k' := Nat.add_left_cancel hk
    subst hk'; exact e

/-- `none_of(mask)` iff there are no selected indices. -/
theorem noneOf_iff {m : SimdMask} : m.noneOf = true ↔ m.selectedIndices = [] := by
  simp only [noneOf, selectedIndices, List.all_eq_true]
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h k hk
    obtain ⟨k', ⟨hk', ek'⟩, rfl⟩ := mem_indicesGo.mp hk
    have hb : (!m.elems[k']) = true := h _ (List.getElem_mem hk')
    simp only [Bool.not_eq_true'] at hb
    rw [hb] at ek'; exact Bool.noConfusion ek'
  · intro h b hb
    cases b with
    | false => rfl
    | true =>
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem hb
      exact absurd ((getElem_iff_mem_indicesGo (off := 0) hk).mp e) (h _)

/-- `all_of(mask)` iff every index is selected. -/
theorem allOf_iff {m : SimdMask} :
    m.allOf = true ↔ m.selectedIndices = List.range m.size := by
  have go : ∀ (l : List Bool) (off : Nat),
      l.all id = true ↔ indicesGo off l = List.range' off l.length := by
    intro l
    induction l with
    | nil => intro off; simp [indicesGo]
    | cons b l ih =>
      intro off
      cases b with
      | true =>
        rw [indicesGo_cons_true]
        simp only [id_eq, List.length_cons, List.range'_succ, List.all_cons, Bool.true_and]
        rw [ih (off + 1)]
        exact ⟨fun h => by rw [h], fun h => (List.cons.inj h).2⟩
      | false =>
        rw [indicesGo_cons_false]
        simp only [id_eq, List.length_cons, List.range'_succ, List.all_cons, Bool.false_and]
        have hc : ¬ indicesGo (off + 1) l = off :: List.range' (off + 1) l.length := by
          intro h
          have hl : (indicesGo (off + 1) l).length = l.length + 1 := by
            rw [h]; simp only [List.length_cons, List.length_range']
          have hlen := length_indicesGo l (off + 1)
          have : l.count true ≤ l.length := List.count_le_length ..
          omega
        constructor
        · intro h; simp only [Bool.false_eq_true] at h
        · intro h; exact absurd h hc
  rw [allOf, selectedIndices, go m.elems 0, List.range_eq_range']
  simp only [SimdVec.size_eq]

/-- `none_of(mask)` iff `reduce_count(mask)` is `0`. -/
theorem noneOf_iff_reduceCount {m : SimdMask} : m.noneOf = true ↔ m.reduceCount = 0 := by
  rw [noneOf_iff, reduceCount_eq_length_selectedIndices]; simp

end SimdMask

/-! ## Element types and type-level constraints

The C++ type of the elements, as far as [simd] constrains it.
-/

/-- The C++ type of an element of a data-parallel object. [simd.general]/2: the
vectorizable types are the arithmetic types and `complex<T>` where `T` is a
vectorizable floating-point type. -/
inductive SimdElemType where
  /-- An arithmetic (fundamental) type. -/
  | fundamental (f : Fundamental)
  /-- A specialization of `complex<T>` ([complex]) with `T` a floating-point
  type. -/
  | complex (inner : Fundamental)
  deriving Repr, DecidableEq

namespace SimdElemType

/-- [simd.general]/2: vectorizable types. -/
def isVectorizable : SimdElemType → Bool
  | fundamental f => f.isArithmetic
  | complex inner => inner.isFloatingPoint

/-- `is_integral_v<T>`. -/
def isIntegral : SimdElemType → Bool
  | fundamental f => f.isIntegral
  | complex _ => false

/-- An unsigned integer type ([basic.fundamental]/2). -/
def isUnsignedInteger : SimdElemType → Bool
  | fundamental f => f.isUnsignedInteger
  | complex _ => false

/-- A signed or unsigned integer type ([basic.fundamental]/1-2). -/
def isSignedOrUnsignedInteger : SimdElemType → Bool
  | fundamental f => f.isSignedInteger || f.isUnsignedInteger
  | complex _ => false

/-- `is_arithmetic_v<T>`. -/
def isArithmetic : SimdElemType → Bool
  | fundamental f => f.isArithmetic
  | complex _ => false

/-- `is_floating_point_v<T>`. -/
def isFloatingPoint : SimdElemType → Bool
  | fundamental f => f.isFloatingPoint
  | complex _ => false

/-- `make_signed_t<T>`. -/
def makeSigned : SimdElemType → SimdElemType
  | fundamental f => fundamental f.toSigned
  | t => t

/-- Every unsigned integer type is vectorizable and integral. -/
theorem isUnsignedInteger_isVectorizable {t : SimdElemType} (h : t.isUnsignedInteger = true) :
    t.isVectorizable = true ∧ t.isIntegral = true := by
  cases t with
  | fundamental f =>
    simp only [isUnsignedInteger] at h
    simp only [isVectorizable, isIntegral, Fundamental.isArithmetic, Fundamental.isIntegral, h,
      Bool.or_true, Bool.true_or, and_true]
  | complex _ => simp [isUnsignedInteger] at h

/-- Every vectorizable floating-point type is vectorizable. -/
theorem isFloatingPoint_isVectorizable {t : SimdElemType} (h : t.isFloatingPoint = true) :
    t.isVectorizable = true := by
  cases t with
  | fundamental f =>
    simp only [isFloatingPoint] at h
    simp only [isVectorizable, Fundamental.isArithmetic, h, Bool.or_true]
  | complex _ => simp [isFloatingPoint] at h

end SimdElemType

/-- `exposconcept{explicitly-convertible-to}<From, To>` ([simd.expos]/7):
`static_cast<To>(declval<From>())` is well-formed. Modelled as the presence of
a conversion function. -/
def ExplicitlyConvertibleTo (From : Type) (To : Type) : Type := From → To

/-- [simd.general]/6: the conversion from an arithmetic type `U` to a
vectorizable type `T` is *value-preserving* if all possible values of `U` can
be represented with type `T`. For a conversion `c : U → T` this means that
distinct values of `U` have distinct representations, i.e. `c` is injective. -/
def ValuePreserving {U T : Type} (c : U → T) : Prop :=
  ∀ u₁ u₂ : U, c u₁ = c u₂ → u₁ = u₂

namespace ValuePreserving

theorem injective {U T : Type} {c : U → T} (h : ValuePreserving c) : Function.Injective c := h

theorem of_injective {U T : Type} (c : U → T) (h : Function.Injective c) : ValuePreserving c := h

/-- When `U` is nonempty, value-preservation is the existence of a
representation map `d : T → U` recovering every value (`d (c u) = u`). -/
theorem exists_inv {U T : Type} [Nonempty U] {c : U → T} (h : ValuePreserving c) :
    ∃ d : T → U, ∀ u, d (c u) = u := by
  classical
  refine ⟨fun t => if ht : ∃ u, c u = t then ht.choose else Classical.choice (inferInstance : Nonempty U),
    fun u => ?_⟩
  have hu : ∃ u', c u' = c u := ⟨u, rfl⟩
  show (if ht : ∃ u', c u' = c u then ht.choose else _) = u
  rw [dite_eq_left hu]
  exact h _ _ hu.choose_spec

theorem of_inv {U T : Type} (d : T → U) (c : U → T) (h : ∀ u, d (c u) = u) :
    ValuePreserving c := fun a b e => by rw [← h a, ← h b, e]

end ValuePreserving

end CppStd.Numerics.Part09
