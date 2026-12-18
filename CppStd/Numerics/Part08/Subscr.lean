import CppStd.Numerics.Part08.Class

/-!
# [simd.subscr]: Subscript operator

The subscript operator is a total, non-throwing function of a vector and an
index; its precondition `i >= 0 && i < size()` ([simd.subscr]) is the
well-formedness of the index, which is carried as a `Fin`. The `simd-integral`
overload is *equivalent to* `permute(*this, indices)` ([simd.permute.dynamic]),
which is reproduced here as the dynamic permutation.
-/

namespace CppStd.Numerics.Part08

/-- [simd.subscr]/1, Preconditions and Returns: `operator[](i)` for an index
`i` with `i >= 0 && i < size()` ([simd.subscr]) returns the value of the
`i`th element. The index type `simd-size-type` is an unsigned integer, so
`i >= 0` is vacuous; `i < size()` is the `Fin` membership. -/
def Vec.subscript {α : Type u} {n : Nat} (v : Vec α n) (i : Fin n) : α := v.get i

theorem Vec.subscript_eq_get {α : Type u} {n : Nat} (v : Vec α n) (i : Fin n) :
    v.subscript i = v.get i := rfl

/-- [simd.subscr]/2, Throws: `operator[]` throws nothing: the specification
above is a total function into plain values (`α`), with no exceptional
result, so every call terminates normally with the `i`th element. -/
theorem Vec.subscript_throws_nothing {α : Type u} {n : Nat} (v : Vec α n) (i : Fin n) :
    ∃ a, v.subscript i = a := ⟨_, rfl⟩

/-- A `simd-size-type` index outside the range: the result is undefined; the
partial value is `none`. -/
def Vec.subscript? {α : Type u} {n : Nat} (v : Vec α n) (i : Nat) : Option α :=
  if h : i < n then some (v.get ⟨i, h⟩) else none

theorem Vec.subscript?_eq_some_iff {α : Type u} {n : Nat} {v : Vec α n} {i : Nat} {a : α}
    :
    v.subscript? i = some a ↔ ∃ h : i < n, v.get ⟨i, h⟩ = a := by
  simp only [Vec.subscript?]
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun h' => ⟨h, h'⟩, fun ⟨h', h''⟩ => h''⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun h' => absurd h'.1 h

theorem Vec.subscript?_of_lt {α : Type u} {n : Nat} (v : Vec α n) {i : Nat} (h : i < n) :
    v.subscript? i = some (v.get ⟨i, h⟩) := by
  simp only [Vec.subscript?]
  split
  · rfl
  · rename_i h'; exact absurd h h'

theorem Vec.subscript?_of_ge {α : Type u} {n : Nat} (v : Vec α n) {i : Nat} (h : ¬ i < n) :
    v.subscript? i = none := by
  simp only [Vec.subscript?]
  split
  · rename_i h'; exact absurd h' h
  · rfl

/-- The second overload takes a `simd-integral` `I` whose size becomes the
width of the result: `resize_t<I::size(), basic_vec>`. -/
structure Indices (n : Nat) (m : Nat) where
  /-- `I::size()`. -/
  size : Nat := m
  /-- `indices[i]` for `i < I::size()`; all in `[0, size())` ([simd.permute.dynamic]). -/
  values : Fin m → Fin n

/-- [simd.subscr]/2, Effects: `v[indices]` is equivalent to
`permute(*this, indices)`: a data-parallel object whose `i`th element is
`v[indices[i]]` for all `i` in `[0, I::size())`. -/
def Vec.permute {α : Type u} {n m : Nat} (v : Vec α n) (idx : Indices n m) : Vec α m :=
  Vec.generate m (fun i => v.get (idx.values i))

theorem Vec.permute_get {α : Type u} {n m : Nat} (v : Vec α n) (idx : Indices n m) (i : Fin m) :
    (v.permute idx).get i = v.subscript (idx.values i) := rfl

/-- `v[indices]` is `v.permute indices`. -/
theorem Vec.subscript_indices {α : Type u} {n m : Nat} (v : Vec α n) (idx : Indices n m) :
    v.permute idx = Vec.generate m (fun i => v.get (idx.values i)) := rfl

/-- A permutation with `I::size()` equal to `size()` is `v` itself when
`indices` is the identity. -/
theorem Vec.permute_id {α : Type u} {n : Nat} (v : Vec α n) :
    v.permute ⟨n, id⟩ = v := Vec.ext fun _ => rfl

/-- Repeated indices produce repeated elements. -/
example : Vec.permute (Vec.generate 3 (fun i : Fin 3 => (i.val : Int)))
    ({ size := 2, values := fun _ : Fin 2 => (⟨1, by omega⟩ : Fin 3) } : Indices 3 2) = Vec.const 2 1 :=
  Vec.ext fun _ => rfl

end CppStd.Numerics.Part08
