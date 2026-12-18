import CppStd.Containers.Part05.Common
import CppStd.Containers.Part05.ListOps

/-!
# [vector.bool] `vector<bool>` specialization — proxy references and formatting

The specialization `vector<bool, Allocator>` packs `bool` values and returns a
proxy reference from `operator[]`. The abstract state is the list of the
stored `bool` values, the capacity, the storage tag and the allocator; a
reference is a (vector, index) pair.
-/

namespace CppStd.Containers.Part05

open List

/-! ## [vector.bool.pspc] Proxy reference -/

/-- [vector.bool.pspc]/1: the abstract state of `vector<bool, Allocator>`. -/
structure VectorBool (A : Type) where
  /-- The stored `bool` values, in sequence order. -/
  bits : List Bool
  /-- `capacity()`. -/
  capacity : Nat
  /-- The identity of the current array; changed by every reallocation. -/
  storage : Nat
  /-- The allocator. -/
  alloc : A
  deriving Repr

/-- [vector.bool.pspc]/1 `size()`. -/
def VectorBool.size (v : VectorBool A) : SizeType := v.bits.length

/-- [vector.bool.pspc]/1: `size() ≤ capacity()`. -/
def VectorBool.Invariant (v : VectorBool A) : Prop := v.bits.length ≤ v.capacity

/-- [vector.bool.pspc]/1: `iterator` is an implementation-defined type; modelled as an
index into the storage. -/
abbrev VectorBool.Iterator := Nat

/-- [vector.bool.pspc]/1: `const_reference` is `bool`. -/
abbrev VectorBool.ConstReference := Bool

/-- [vector.bool.pspc]/1: `reference`, the proxy class returned by `operator[]`:
`struct reference { ... }` referring to one stored bit. -/
structure VectorBool.Reference (A : Type) where
  /-- The vector the proxy refers to. -/
  vec : VectorBool A
  /-- The index of the bit. -/
  index : Nat
  deriving Repr

/-- Store a value at an index, ignoring out-of-range indices (used for `reference::operator=`). -/
def listSetD : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: t, 0, a => a :: t
  | x :: t, n + 1, a => x :: listSetD t n a

theorem listSetD_length (l : List α) (i : Nat) (a : α) : (listSetD l i a).length = l.length := by
  induction l generalizing i with
  | nil => simp [listSetD]
  | cons x t ih =>
    cases i with
    | zero => simp [listSetD]
    | succ n => simp [listSetD, ih]

theorem listGetD_setD (l : List α) (i : Nat) (a : α) (d : α) (h : i < l.length) :
    (listSetD l i a).getD i d = a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x t ih =>
    cases i with
    | zero => simp [listSetD, List.getD_cons_succ, List.getD_cons_zero]
    | succ n =>
      simp only [listSetD, List.getD_cons_succ, List.length_cons] at h ⊢
      exact ih n (Nat.lt_of_succ_lt_succ h)

theorem listGetD_setD_ne (l : List α) (i j : Nat) (a : α) (d : α) (h : i ≠ j) :
    (listSetD l i a).getD j d = l.getD j d := by
  induction l generalizing i j with
  | nil => simp [listSetD]
  | cons x t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl h
      | succ m => simp [listSetD, List.getD_cons_succ]
    | succ n =>
      cases j with
      | zero => simp [listSetD, List.getD_cons_zero]
      | succ m =>
        simp only [listSetD, List.getD_cons_succ]
        exact ih n m (fun e => h (congrArg (· + 1) e))

/-- [vector.bool.pspc]/1: `operator bool()` / reading a reference: the stored bit. -/
def VectorBool.Reference.get (r : VectorBool.Reference A) : Bool :=
  r.vec.bits.getD r.index false

/-- [vector.bool.pspc]/1: `reference::operator=(bool x)`: stores `x` in the bit. -/
def VectorBool.Reference.set (r : VectorBool.Reference A) (x : Bool) : VectorBool A :=
  { r.vec with bits := listSetD r.vec.bits r.index x }

/-- [vector.bool.pspc]/1: assigning a reference changes the addressed bit to `x`. -/
theorem VectorBool.Reference.get_set (r : VectorBool.Reference A) (x : Bool) (h : r.index < r.vec.size) :
    (⟨r.set x, r.index⟩ : VectorBool.Reference A).get = x := by
  simp only [VectorBool.Reference.get, VectorBool.Reference.set]
  have h' : r.index < r.vec.bits.length := h
  exact listGetD_setD _ _ _ _ h'

/-- [vector.bool.pspc]/1: assigning a reference leaves the other bits unchanged. -/
theorem VectorBool.Reference.set_get_ne (r : VectorBool.Reference A) (x : Bool) (j : Nat) (h : j ≠ r.index) :
    (⟨r.set x, j⟩ : VectorBool.Reference A).get = (⟨r.vec, j⟩ : VectorBool.Reference A).get :=
  listGetD_setD_ne r.vec.bits r.index j x false (fun e => h e.symm)

/-- [vector.bool.pspc]/1: `reference::flip()`: negates the stored bit. -/
def VectorBool.Reference.flip (r : VectorBool.Reference A) : VectorBool A :=
  r.set (!r.get)

/-- [vector.bool.pspc]/1: flipping twice restores the bit. -/
theorem VectorBool.Reference.flip_flip (r : VectorBool.Reference A) (h : r.index < r.vec.size) :
    (⟨(⟨r.flip, r.index⟩ : VectorBool.Reference A).flip, r.index⟩ :
      VectorBool.Reference A).get = r.get := by
  have h1 : r.index < (r.set !r.get).size := by
    simp only [VectorBool.Reference.set, VectorBool.size, listSetD_length]
    exact h
  simp only [VectorBool.Reference.flip]
  rw [VectorBool.Reference.get_set _ _ h1, VectorBool.Reference.get_set _ _ h]
  exact Bool.not_not _

/-- [vector.bool.pspc]/1: `static void swap(reference x, reference y)`: exchanges the
two addressed bits. -/
def VectorBool.Reference.swap (x y : VectorBool.Reference A) : VectorBool A :=
  { y.vec with bits := listSetD (listSetD y.vec.bits y.index x.get) x.index y.get }

/-- [vector.bool.pspc]/1: swapping two bits of one vector exchanges their values. -/
theorem VectorBool.Reference.swap_get (v : VectorBool A) (i j : Nat) (h : i < v.size) :
    (⟨(⟨v, i⟩ : VectorBool.Reference A).swap ⟨v, j⟩, i⟩ : VectorBool.Reference A).get =
      v.bits.getD j false := by
  simp only [VectorBool.Reference.swap, VectorBool.Reference.get]
  have hlen : i < (listSetD v.bits j (v.bits.getD i false)).length := by
    rw [listSetD_length]
    exact h
  rw [listGetD_setD _ _ _ _ hlen]

/-- [vector.bool.pspc]/1: `swap(vector<bool>& x)` ([vector.modifiers]): exchanges the
contents of two vectors. -/
def VectorBool.swap (v w : VectorBool A) : VectorBool A × VectorBool A := (w, v)

/-- [vector.bool.pspc]/1: `flip()`: negates every stored bit. -/
def VectorBool.flipAll (v : VectorBool A) : VectorBool A :=
  { v with bits := v.bits.map (!·) }

/-- [vector.bool.pspc]/1: `flip` keeps the size. -/
theorem VectorBool.flipAll_size (v : VectorBool A) : v.flipAll.size = v.size := by
  simp [VectorBool.flipAll, VectorBool.size, List.length_map]

/-- [vector.bool.pspc]/1: flipping twice restores the vector. -/
theorem VectorBool.flipAll_flipAll (v : VectorBool A) : v.flipAll.flipAll = v := by
  simp [VectorBool.flipAll, List.map_map, Function.comp_def, Bool.not_not]

/-! ## Modifiers of `vector<bool>` -/

/-- [vector.modifiers]/1: `push_back(bool x)` appends `x`, reallocating if full. -/
def VectorBool.pushBack (v : VectorBool A) (x : Bool) (growth : Nat → Nat → Nat) :
    VectorBool A :=
  if v.size == v.capacity then
    ⟨v.bits ++ [x], growth (v.size + 1) v.capacity, v.storage + 1, v.alloc⟩
  else
    ⟨v.bits ++ [x], v.capacity, v.storage, v.alloc⟩

/-- [vector.modifiers]/1: the bit is appended. -/
theorem VectorBool.pushBack_size (v : VectorBool A) (x : Bool) (growth : Nat → Nat → Nat) :
    (v.pushBack x growth).size = v.size + 1 := by
  unfold VectorBool.pushBack
  split <;> simp [VectorBool.size, List.length_append]

/-- [vector.modifiers]/8: `erase_if(c, pred)` removes the bits for which `pred` is true. -/
def vectorBoolEraseIf (c : VectorBool A) (pred : Bool → Bool) : SizeType × VectorBool A :=
  let kept := listRemove pred c.bits
  (c.size - kept.length, { c with bits := kept })

/-- [vector.erasure]/2: the bits left are exactly those for which `pred` is false. -/
theorem vectorBoolEraseIf_keep (c : VectorBool A) (pred : Bool → Bool) (b : Bool) :
    b ∈ (vectorBoolEraseIf c pred).2.bits ↔ (b ∈ c.bits ∧ pred b = false) :=
  listRemove_mem pred c.bits b

/-- [vector.erasure]/1: `erase(c, value)` removes the bits equal to `value`. -/
def vectorBoolErase (c : VectorBool A) (value : Bool) : SizeType × VectorBool A :=
  vectorBoolEraseIf c (fun b => decide (b = value))

/-- [vector.erasure]/1–2: the count returned is the number of bits erased. -/
theorem vectorBoolEraseIf_count (c : VectorBool A) (pred : Bool → Bool) :
    (vectorBoolEraseIf c pred).1 + (vectorBoolEraseIf c pred).2.size = c.size := by
  have h := listRemove_count pred c.bits
  have hle : (listRemove pred c.bits).length ≤ c.bits.length := by
    have h' := h
    omega
  simp only [vectorBoolEraseIf, VectorBool.size]
  exact Nat.sub_add_cancel hle

/-! ## [vector.bool.fmt] Formatting -/

/-- [vector.bool.fmt]/1: `formatter<vector<bool>, charT>`: the vector is formatted as a
range of `bool`, with each element formatted by `formatter<bool, charT>`; the
fill and separator are those of range formatting. -/
def formatBool (b : Bool) : String := if b then "true" else "false"

/-- [vector.bool.fmt]/1: a sequence of elements formatted with `f`, separated by `sep`
and enclosed in brackets. -/
def formatRange (f : α → String) (sep : String) (l : List α) : String :=
  "[" ++ String.intercalate sep (l.map f) ++ "]"

/-- [vector.bool.fmt]/1: formatting `vector<bool>` formats its elements like any
range of `bool`. -/
def VectorBool.format (sep : String) (v : VectorBool A) : String :=
  formatRange formatBool sep v.bits

/-- [vector.bool.fmt]/1: the result of formatting. -/
theorem VectorBool.format_eq (sep : String) (v : VectorBool A) :
    v.format sep = "[" ++ String.intercalate sep (v.bits.map formatBool) ++ "]" := rfl

/-- [vector.bool.fmt]/1: formatting an empty vector yields `[]`. -/
theorem VectorBool.format_nil (sep : String) (a : A) :
  (VectorBool.mk [] 0 0 a).format sep = "[]" := rfl

/-- [vector.bool.fmt]/1: formatting is determined by the stored bits: equal bits give
equal output. -/
theorem VectorBool.format_congr (sep : String) {v w : VectorBool A} (h : v.bits = w.bits) :
    v.format sep = w.format sep := by simp only [VectorBool.format, h]

/-- [vector.bool.fmt]/1: `static void swap(vector<bool>& x)` ([vector.bool.pspc]/1) is
used by the `swap` member. -/
def VectorBool.swapSpec : MemberSpec (VectorBool A × VectorBool A) Unit Unit where
  pre := fun _ _ => True
  effects s _ s' := s' = s.1.swap s.2
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

end CppStd.Containers.Part05
