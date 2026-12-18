import CppStd.Numerics.Part04.Basic

/-!
# [class.slice], [class.gslice] and the index sets of the subset operations

`slice` and `gslice` objects, the sequence of one-dimensional indices each
of the four subset selectors (slice, gslice, mask, indirection) designates,
and the two primitive operations on an array value that the subset
operations of [valarray.sub] and the four reference templates are built
from: selecting and modifying the elements at a sequence of indices.
-/

namespace CppStd.Numerics.Part04

/-! ## [class.slice] -/

/-- [class.slice.overview]/1: the `slice` class represents a BLAS-like slice
from an array, specified by a starting index, a length, and a stride.
The derived `DecidableEq` is the `operator==` of [slice.ops]. -/
structure Slice where
  /-- `start()` ([slice.access]/1). -/
  start : Nat
  /-- `size()`: the length ([slice.access]/1). -/
  size : Nat
  /-- `stride()` ([slice.access]/1). -/
  stride : Nat
  deriving Repr, DecidableEq

namespace Slice

/-- [cons.slice]/1: `slice(size_t start, size_t length, size_t stride)`
takes a start, length, and stride parameter. -/
def ofArgs (start length stride : Nat) : Slice := ⟨start, length, stride⟩

/-- [cons.slice]/1: the default constructor is equivalent to
`slice(0, 0, 0)`. -/
def default : Slice := ofArgs 0 0 0

/-- [cons.slice]/1: Decidability/instance for the preceding declaration. -/
instance : Inhabited Slice := ⟨Slice.default⟩

/-- [slice.access]/1: the access functions return the start, length, or
stride specified by a slice object (round trip with the constructor). -/
theorem access_ofArgs (s l d : Nat) :
    (ofArgs s l d).start = s ∧ (ofArgs s l d).size = l ∧ (ofArgs s l d).stride = d :=
  ⟨rfl, rfl, rfl⟩

/-- [slice.ops]/1: `operator==`, defined as
`x.start() == y.start() && x.size() == y.size() && x.stride() == y.stride()`. -/
def eq (x y : Slice) : Bool :=
  x.start == y.start && x.size == y.size && x.stride == y.stride

/-- [slice.ops]/1: `operator==` is equality of slices. -/
theorem eq_iff (x y : Slice) : eq x y = true ↔ x = y := by
  cases x; cases y; simp [eq, Bool.and_eq_true, and_assoc]

/-- [slice.ops]: `operator==` is reflexive. -/
theorem eq_refl (x : Slice) : eq x x = true := (eq_iff x x).2 rfl

/-- [slice.ops]: `operator==` is symmetric. -/
theorem eq_symm (x y : Slice) : eq x y = eq y x := by
  cases h : eq y x
  · cases h' : eq x y
    · rfl
    · rw [(eq_iff x y).1 h', eq_refl] at h; cases h
  · rw [(eq_iff y x).1 h, eq_refl]

/-- [class.slice.overview]/1, [cons.slice]/2: the indices a slice selects:
`start, start + stride, …` (`size` of them). -/
def indices (s : Slice) : List Nat :=
  (List.range s.size).map (fun i => s.start + i * s.stride)

/-- A slice selects `size()` elements. -/
@[simp] theorem length_indices (s : Slice) : s.indices.length = s.size := by
  simp [indices]

/-- The `i`-th selected index. -/
theorem indices_getElem? (s : Slice) (i : Nat) (h : i < s.size) :
    s.indices[i]? = some (s.start + i * s.stride) := by
  simp [indices, h]

/-- The default slice selects nothing. -/
theorem indices_default : Slice.default.indices = [] := rfl

/-- [cons.slice]/2 example: `slice(3, 8, 2)` selects elements
3, 5, 7, …, 17. -/
example : (ofArgs 3 8 2).indices = [3, 5, 7, 9, 11, 13, 15, 17] := by decide

/-- [template.slice.array.overview]/2 example: for `slice(1, 5, 3)` the
elements selected are 1, 4, …, 13. -/
example : (ofArgs 1 5 3).indices = [1, 4, 7, 10, 13] := by decide

end Slice

/-- [slice.access]/2, [gslice.access]/2, [valarray.cons]/7,
[valarray.assign]/6, [valarray.members]/2, /4: complexity classes named by
this subclause. -/
inductive Complexity where
  | constant
  | linear
  deriving Repr, DecidableEq

/-- What a complexity requirement says about the number of basic operations
`cost n` an implementation performs on an input of size `n`. -/
def Complexity.Bounds : Complexity → (Nat → Nat) → Prop
  | .constant, cost => ∃ c, ∀ n, cost n ≤ c
  | .linear, cost => ∃ c, ∀ n, cost n ≤ c * (n + 1)

/-- A constant-time operation is also linear. -/
theorem Complexity.constant_linear {cost : Nat → Nat} (h : Complexity.constant.Bounds cost) :
    Complexity.linear.Bounds cost := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun n => Nat.le_trans (hc n) ?_⟩
  have := Nat.mul_le_mul_left c (Nat.succ_le_succ (Nat.zero_le n))
  simpa using this

/-! ## [class.gslice] -/

/-- [class.gslice.overview]/1: a `gslice` is defined by a starting offset
(`s`), a set of lengths (`l_j`), and a set of strides (`d_j`). -/
structure Gslice where
  /-- `start()` ([gslice.access]/1). -/
  start : Nat
  /-- `size()`: the lengths ([gslice.access]/1). -/
  size : Valarray Nat
  /-- `stride()`: the strides ([gslice.access]/1). -/
  stride : Valarray Nat
  deriving Repr, DecidableEq

namespace Gslice

/-- [gslice.cons]/1: `gslice(size_t start, const valarray<size_t>& lengths,
const valarray<size_t>& strides)`. -/
def ofArgs (start : Nat) (lengths strides : Valarray Nat) : Gslice := ⟨start, lengths, strides⟩

/-- [gslice.cons]/1: the default constructor is equivalent to
`gslice(0, valarray<size_t>(), valarray<size_t>())`. -/
def default : Gslice := ofArgs 0 ⟨[]⟩ ⟨[]⟩

/-- [gslice.cons]/1: Decidability/instance for the preceding declaration. -/
instance : Inhabited Gslice := ⟨Gslice.default⟩

/-- [gslice.access]/1: the access functions return the representation of
the start, lengths, or strides specified for the gslice. -/
theorem access_ofArgs (s : Nat) (l d : Valarray Nat) :
    (ofArgs s l d).start = s ∧ (ofArgs s l d).size = l ∧ (ofArgs s l d).stride = d :=
  ⟨rfl, rfl, rfl⟩

/-- [class.gslice.overview]/1: the number of lengths shall equal the number
of strides. -/
def Valid (g : Gslice) : Prop := g.size.size = g.stride.size

/-- [class.gslice.overview]/1: Decidability/instance for the preceding declaration. -/
instance (g : Gslice) : Decidable g.Valid := inferInstanceAs (Decidable (_ = _))

/-- [class.gslice.overview]/2: the multidimensional indices `(i_0, i_1, …)`,
where `i_j` ranges from 0 to `l_j - 1`, in the order in which the gslice
enumerates them: the highest-ordered index turns fastest (/3). -/
def multiIndices : List Nat → List (List Nat)
  | [] => [[]]
  | l :: ls => (List.range l).flatMap (fun i => (multiIndices ls).map (fun m => i :: m))

/-- [class.gslice.overview]/2: the one-dimensional index
`k = s + Σ_j i_j d_j` of a multidimensional index. -/
def flatIndex (s : Nat) : List Nat → List Nat → Nat
  | d :: ds, i :: is => flatIndex (s + i * d) ds is
  | _, _ => s

/-- The index sequence, computed directly (lengths and strides in step). -/
def indicesFrom (s : Nat) : List Nat → List Nat → List Nat
  | [], [] => [s]
  | l :: ls, d :: ds => (List.range l).flatMap (fun i => indicesFrom (s + i * d) ls ds)
  | _, _ => []

/-- [class.gslice.overview]/2: the set of one-dimensional index values
specified by a gslice, in order. (For the default-constructed gslice the
formula has an empty sum and yields the single index `k = s`.) -/
def indices (g : Gslice) : List Nat := indicesFrom g.start g.size.elems g.stride.elems

/-- [class.gslice.overview]/2: `indices` is exactly the image of the
multidimensional indices under `k = s + Σ_j i_j d_j`. -/
theorem indicesFrom_eq_map (ls : List Nat) : ∀ (s : Nat) (ds : List Nat),
    ls.length = ds.length →
    indicesFrom s ls ds = (multiIndices ls).map (flatIndex s ds) := by
  induction ls with
  | nil => intro s ds h; cases ds with
    | nil => rfl
    | cons _ _ => simp at h
  | cons l ls ih => intro s ds h; cases ds with
    | nil => simp at h
    | cons d ds =>
      have h' : ls.length = ds.length := by simpa using h
      simp only [indicesFrom, multiIndices, List.map_flatMap, List.map_map]
      congr 1; funext i
      rw [ih _ _ h']
      apply List.map_congr_left; intro m _; rfl

/-- [class.gslice.overview]/2 for a `Valid` gslice. -/
theorem indices_eq_map (g : Gslice) (h : g.Valid) :
    g.indices = (multiIndices g.size.elems).map (flatIndex g.start g.stride.elems) :=
  indicesFrom_eq_map _ _ _ h

/-- The number of multidimensional indices is the product of the lengths. -/
theorem length_multiIndices (ls : List Nat) :
    (multiIndices ls).length = ls.foldr (· * ·) 1 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have : ∀ (n c : Nat), ((List.range n).map (fun _ => c)).sum = n * c := by
      intro n c
      induction n with
      | zero => simp
      | succ n ihn => simp [List.range_succ, ihn, Nat.succ_mul]
    simp [multiIndices, this, ih]

/-- [class.gslice.overview]/4: a generalized slice is *degenerate* if an
address (index) is repeated. -/
def Degenerate (g : Gslice) : Prop := ¬ g.indices.Nodup

/-- [class.gslice.overview]/4: Decidability/instance for the preceding declaration. -/
instance (g : Gslice) : Decidable g.Degenerate := inferInstanceAs (Decidable (¬ _))

/-- [class.gslice.overview]/3 example: start = 3, length = {2, 4, 3},
stride = {19, 4, 1}. -/
def example3 : Gslice := ofArgs 3 ⟨[2, 4, 3]⟩ ⟨[19, 4, 1]⟩

/-- [class.gslice.overview]/3: the table of `(i_0, i_1, i_2, k)`; the
highest-ordered index turns fastest. -/
example :
    ((multiIndices example3.size.elems).zip example3.indices).take 14 =
      [([0, 0, 0], 3), ([0, 0, 1], 4), ([0, 0, 2], 5), ([0, 1, 0], 7), ([0, 1, 1], 8),
       ([0, 1, 2], 9), ([0, 2, 0], 11), ([0, 2, 1], 12), ([0, 2, 2], 13), ([0, 3, 0], 15),
       ([0, 3, 1], 16), ([0, 3, 2], 17), ([1, 0, 0], 22), ([1, 0, 1], 23)] := by decide

/-- [class.gslice.overview]/3: the last row is `(1, 3, 2, 36)`. -/
example : ((multiIndices example3.size.elems).zip example3.indices).getLast? =
    some ([1, 3, 2], 36) := by decide

/-- [class.gslice.overview]/3: this gslice is not degenerate. -/
example : ¬ example3.Degenerate := by decide

/-- [class.gslice.overview]/5 example: with strides {1, 1, 1} the first few
indices are 3, 4, 5, 4, 5, 6, … — a degenerate slice. -/
example : ((ofArgs 3 ⟨[2, 4, 3]⟩ ⟨[1, 1, 1]⟩).indices.take 6 = [3, 4, 5, 4, 5, 6]) ∧
    (ofArgs 3 ⟨[2, 4, 3]⟩ ⟨[1, 1, 1]⟩).Degenerate := by decide

end Gslice

/-- [gslice.access]/2, [slice.access]/2: the complexity of the access
functions. `start()` (and all `slice` accessors) is constant time; `size()`
and `stride()` of a `gslice` are linear in the number of strides. -/
structure AccessCosts where
  /-- Cost of `slice::start()`, `slice::size()`, `slice::stride()`. -/
  sliceAccess : Nat → Nat
  /-- Cost of `gslice::start()` as a function of the number of strides. -/
  gsliceStart : Nat → Nat
  /-- Cost of `gslice::size()` as a function of the number of strides. -/
  gsliceSize : Nat → Nat
  /-- Cost of `gslice::stride()` as a function of the number of strides. -/
  gsliceStride : Nat → Nat
  /-- [slice.access]/2 -/
  sliceAccess_constant : Complexity.constant.Bounds sliceAccess
  /-- [gslice.access]/2 -/
  gsliceStart_constant : Complexity.constant.Bounds gsliceStart
  /-- [gslice.access]/2 -/
  gsliceSize_linear : Complexity.linear.Bounds gsliceSize
  /-- [gslice.access]/2 -/
  gsliceStride_linear : Complexity.linear.Bounds gsliceStride

/-! ## Mask and indirection -/

/-- [valarray.sub]/6, [template.mask.array.overview]/2: the elements a
boolean mask selects — those for which the corresponding element of the
mask is `true`. -/
def maskIndices (mask : Valarray Bool) : List Nat :=
  (List.range mask.size).filter (fun i => mask.elems[i]? == some true)

/-- [valarray.sub]/8, [template.indirect.array.overview]/2: the elements an
indirection array selects — those whose indices appear in it, in order. -/
def indirectIndices (ind : Valarray Nat) : List Nat := ind.elems

/-- A mask never selects an element twice. -/
theorem maskIndices_nodup (mask : Valarray Bool) : (maskIndices mask).Nodup :=
  List.Pairwise.sublist List.filter_sublist List.nodup_range

/-- A masked element is one whose mask element is `true`. -/
theorem mem_maskIndices (mask : Valarray Bool) (i : Nat) :
    i ∈ maskIndices mask ↔ mask.get? i = some true := by
  simp only [maskIndices, List.mem_filter, List.mem_range, Valarray.get?, Valarray.size,
    beq_iff_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases Nat.lt_or_ge i mask.elems.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h

/-- The four kinds of subset selector accepted by `valarray::operator[]`
([valarray.sub]). -/
inductive Selector where
  | slice (s : Slice)
  | gslice (g : Gslice)
  | mask (m : Valarray Bool)
  | indirect (i : Valarray Nat)
  deriving Repr, DecidableEq

/-- The sequence of indices a selector designates. -/
def Selector.indices : Selector → List Nat
  | .slice s => s.indices
  | .gslice g => g.indices
  | .mask m => maskIndices m
  | .indirect i => indirectIndices i

/-! ## Selecting and modifying elements at a sequence of indices -/

namespace Valarray
variable {T : Type}

/-- [valarray.sub]/1: "In each case the selected element(s) shall exist." -/
def HasAll (v : Valarray T) (idx : List Nat) : Prop := ∀ i ∈ idx, i < v.size

/-- [valarray.sub]/1: Decidability/instance for the preceding declaration. -/
instance (v : Valarray T) (idx : List Nat) : Decidable (v.HasAll idx) :=
  inferInstanceAs (Decidable (∀ i ∈ idx, _))

/-- The elements at the given indices, in order (missing elements are
skipped; see `select` for the checked version). -/
def pick (v : Valarray T) (idx : List Nat) : Valarray T := ⟨idx.filterMap v.get?⟩

/-- [valarray.sub]/2, /4, /6, /8: the const subset operations return a new
array containing the designated elements of the controlled sequence; if a
selected element does not exist the behavior is undefined (/1). -/
def select (v : Valarray T) (idx : List Nat) : Outcome (Valarray T) :=
  Outcome.expects (decide (v.HasAll idx)) (.ok (v.pick idx))

/-- Apply `fs[k]` to the element at index `idx[k]`, for each `k` in order. -/
def modifyList : List T → List Nat → List (T → T) → List T
  | l, i :: is, f :: fs => modifyList (l.modify i f) is fs
  | l, _, _ => l

/-- Modify the selected elements: element `idx[k]` becomes `fs[k]` applied
to its old value. The common core of the assignments of the four
reference templates. -/
def modifyAt (v : Valarray T) (idx : List Nat) (fs : List (T → T)) : Valarray T :=
  ⟨modifyList v.elems idx fs⟩

/-- Assign `vals[k]` to the element at `idx[k]`. -/
def assignAt (v : Valarray T) (idx : List Nat) (vals : List T) : Valarray T :=
  v.modifyAt idx (vals.map (fun x _ => x))

/-- Assign `c` to every selected element. -/
def fillAt (v : Valarray T) (idx : List Nat) (c : T) : Valarray T :=
  v.modifyAt idx (idx.map (fun _ _ => c))

/-- [valarray.sub]/2: Supporting lemma for the preceding declaration (`length_modifyList`). -/
theorem length_modifyList (l : List T) (is : List Nat) (fs : List (T → T)) :
    (modifyList l is fs).length = l.length := by
  induction is generalizing l fs with
  | nil => simp [modifyList]
  | cons i is ih => cases fs with
    | nil => simp [modifyList]
    | cons f fs => simp [modifyList, ih]

/-- Modifying selected elements does not change the length of the array. -/
@[simp] theorem size_modifyAt (v : Valarray T) (idx : List Nat) (fs : List (T → T)) :
    (v.modifyAt idx fs).size = v.size := length_modifyList _ _ _

/-- [valarray.sub]/2: Supporting lemma for the preceding declaration (`modifyList_getElem?_of_not_mem`). -/
theorem modifyList_getElem?_of_not_mem (l : List T) (is : List Nat) (fs : List (T → T))
    (j : Nat) (h : j ∉ is) : (modifyList l is fs)[j]? = l[j]? := by
  induction is generalizing l fs with
  | nil => simp [modifyList]
  | cons i is ih => cases fs with
    | nil => simp [modifyList]
    | cons f fs =>
      have hij : i ≠ j := fun e => h (by simp [e])
      have hj : j ∉ is := fun e => h (by simp [e])
      simp [modifyList, ih _ _ hj, hij]

/-- Reference semantics touch only the selected elements: every other
element keeps its value. -/
theorem get?_modifyAt_of_not_mem (v : Valarray T) (idx : List Nat) (fs : List (T → T))
    (j : Nat) (h : j ∉ idx) : (v.modifyAt idx fs).get? j = v.get? j :=
  modifyList_getElem?_of_not_mem _ _ _ _ h

/-- [valarray.sub]/2: Supporting lemma for the preceding declaration (`modifyList_getElem?`). -/
theorem modifyList_getElem? (l : List T) (is : List Nat) (fs : List (T → T))
    (hnd : is.Nodup) (k : Nat) (i : Nat) (f : T → T)
    (hi : is[k]? = some i) (hf : fs[k]? = some f) :
    (modifyList l is fs)[i]? = l[i]?.map f := by
  induction is generalizing l fs k with
  | nil => simp at hi
  | cons i₀ is ih => cases fs with
    | nil => simp at hf
    | cons f₀ fs =>
      have hnd' := List.nodup_cons.1 hnd
      cases k with
      | zero =>
        simp at hi hf; subst hi; subst hf
        simp [modifyList, modifyList_getElem?_of_not_mem _ _ _ _ hnd'.1]
      | succ k =>
        simp at hi hf
        have hmem : i ∈ is := List.mem_of_getElem? hi
        have hne : i₀ ≠ i := fun e => hnd'.1 (e ▸ hmem)
        simp [modifyList, ih _ _ hnd'.2 k hi hf, hne]

/-- When no index is repeated, the element at `idx[k]` becomes `fs[k]`
applied to its old value. -/
theorem get?_modifyAt (v : Valarray T) (idx : List Nat) (fs : List (T → T))
    (hnd : idx.Nodup) (k i : Nat) (f : T → T)
    (hi : idx[k]? = some i) (hf : fs[k]? = some f) :
    (v.modifyAt idx fs).get? i = (v.get? i).map f :=
  modifyList_getElem? _ _ _ hnd k i f hi hf

/-- After `a[sel] = b`, element `idx[k]` of `a` has the value `b[k]`
(no repeated index, the element exists). -/
theorem get?_assignAt (v : Valarray T) (idx : List Nat) (vals : List T)
    (hnd : idx.Nodup) (k i : Nat) (x : T)
    (hi : idx[k]? = some i) (hx : vals[k]? = some x) (hlt : i < v.size) :
    (v.assignAt idx vals).get? i = some x := by
  have := get?_modifyAt v idx (vals.map (fun x _ => x)) hnd k i (fun _ => x) hi (by simp [hx])
  rw [assignAt, this]
  simp only [get?, size] at *
  simp [List.getElem?_eq_getElem hlt]

/-- The const subset operation returns one element per selected index. -/
theorem size_pick (v : Valarray T) (idx : List Nat) (h : v.HasAll idx) :
    (v.pick idx).size = idx.length := by
  simp only [pick, size]
  induction idx with
  | nil => rfl
  | cons i is ih =>
    have hi : i < v.elems.length := h i (by simp)
    have his : v.HasAll is := fun j hj => h j (by simp [hj])
    simp [get?, List.getElem?_eq_getElem hi, ih his]

/-- The `k`-th element of the selected subset is the element at `idx[k]`. -/
theorem get?_pick (v : Valarray T) (idx : List Nat) (h : v.HasAll idx) (k : Nat) :
    (v.pick idx).get? k = (idx[k]?).bind v.get? := by
  simp only [pick, get?]
  induction idx generalizing k with
  | nil => simp
  | cons i is ih =>
    have hi : i < v.elems.length := h i (by simp)
    have his : v.HasAll is := fun j hj => h j (by simp [hj])
    cases k with
    | zero => simp [get?, List.getElem?_eq_getElem hi]
    | succ k => simp [get?, List.getElem?_eq_getElem hi, ih his]

end Valarray

end CppStd.Numerics.Part04
