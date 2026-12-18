import CppStd.Core

/-!
# A memory model for [allocator.requirements.general]

A heap is a list of slots. A slot is free, is the raw (unconstructed) storage
of an element of an allocated array, or holds a constructed object. Pointers
are adresses (`Nat`) into the heap. The executable operations below model
`allocate`, `deallocate`, `construct` and `destroy` of
[allocator.requirements.general]; the abstract requirements are stated on top
of this model in `AllocatorSpec.lean`.
-/

namespace CppStd.LibIntro.Part02.Allocator

/-- State of one slot of the heap. -/
inductive Slot (T : Type) where
  /-- Not part of any allocated array. -/
  | free
  /-- Storage for an element of an allocated array whose element has not been
  constructed. -/
  | raw
  /-- A constructed object. -/
  | obj (v : T)
  deriving Repr, DecidableEq

/-- The heap: a list of slots. -/
abbrev Heap (T : Type) := List (Slot T)

/-- The slot at address `i`, `free` outside the heap. -/
def Heap.slot (h : Heap T) (i : Nat) : Slot T := h.getD i .free

/-- `IsRawArray h p n`: the slots `p`, …, `p+n-1` are the unconstructed
storage of the elements of an array of `n` `T` that has been created. -/
def Heap.IsRawArray (h : Heap T) (p n : Nat) : Prop := ∀ i, i < n → h.slot (p + i) = .raw

/-- `IsFreeRange h p n`: the slots `p`, …, `p+n-1` are not allocated. -/
def Heap.IsFreeRange (h : Heap T) (p n : Nat) : Prop := ∀ i, i < n → h.slot (p + i) = .free

/-- `HasObject h p v`: a constructed object `v` occupies address `p`. -/
def Heap.HasObject (h : Heap T) (p : Nat) (v : T) : Prop := h.slot p = .obj v

/-- `List.take n` of an append of two lists of length `n` is the first list. -/
theorem take_append_of_length {α : Type} {l₁ l₂ : List α} (n : Nat) (h : l₁.length = n) :
    (l₁ ++ l₂).take n = l₁ := by rw [← h, List.take_left]

/-- `List.drop n` of an append of two lists of length `n` is the second list. -/
theorem drop_append_of_length {α : Type} {l₁ l₂ : List α} (n : Nat) (h : l₁.length = n) :
    (l₁ ++ l₂).drop n = l₂ := by rw [← h, List.drop_left]

/-- Create an array object of `n` `T` at `p` without constructing its
elements: the slots become `raw`. -/
def allocateRaw {T : Type} (h : Heap T) (p n : Nat) : Heap T :=
  h.take p ++ List.replicate n .raw ++ h.drop (p + n)

/-- Deallocate the array at `p` of `n` elements: the slots become free. -/
def deallocateRaw {T : Type} (h : Heap T) (p n : Nat) : Heap T :=
  h.take p ++ List.replicate n .free ++ h.drop (p + n)

/-- Construct an object `v` at address `p` (`a.construct(p, v)`). -/
def constructAt {T : Type} (h : Heap T) (p : Nat) (v : T) : Heap T :=
  h.take p ++ [.obj v] ++ h.drop (p + 1)

/-- Destroy the object at address `p` (`a.destroy(p)`). -/
def destroyAt {T : Type} (h : Heap T) (p : Nat) : Heap T :=
  h.take p ++ [.raw] ++ h.drop (p + 1)

/-- Allocation yields exactly the requested number of raw slots. -/
theorem length_allocateRaw {T : Type} (h : Heap T) (p n : Nat) (hp : p ≤ h.length) :
    p + n ≤ (allocateRaw h p n).length := by
  simp only [allocateRaw, List.length_append, List.length_replicate, List.length_take]
  have h1 : h.length - (p + n) ≤ h.length - p := by omega
  simp only [List.length_drop]
  omega

/-- An allocation yields a raw array region ([allocator.requirements.general]). -/
theorem isRawArray_allocateRaw {T : Type} (h : Heap T) (p n : Nat) (hp : p ≤ h.length) :
    (allocateRaw h p n).IsRawArray p n := by
  intro i hi
  have ht : (h.take p).length = p := by simp; omega
  simp only [Heap.slot, allocateRaw, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate,
    List.length_append, List.length_replicate, List.length_take, List.length_drop, ht]
  rw [if_pos (show p + i < p + n by omega), if_neg (show ¬ p + i < p by omega),
    if_pos (show p + i - p < n by omega), Option.getD_some]

/-- Deallocating a freshly allocated array (at an address within the heap)
yields the original heap with the array's slots free. -/
theorem deallocateRaw_allocateRaw {T : Type} (h : Heap T) (p n : Nat) (hp : p ≤ h.length) :
    deallocateRaw (allocateRaw h p n) p n = h.take p ++ List.replicate n .free ++ h.drop (p + n) := by
  have ht : (h.take p).length = p := by simp; omega
  have hr : (List.replicate n (Slot.raw : Slot T)).length = n := by simp
  simp only [allocateRaw, deallocateRaw, List.append_assoc, take_append_of_length _ ht,
    List.take_append_drop]
  rw [← List.drop_drop, drop_append_of_length _ ht, drop_append_of_length _ hr]

/-- The first `n` slots of `h` starting at `p`, if all free, form `n` free slots. -/
theorem take_drop_of_free {T : Type} (h : Heap T) :
    ∀ n p, p + n ≤ h.length → h.IsFreeRange p n →
      (h.drop p).take n = List.replicate n (.free : Slot T) := by
  intro n
  induction n with
  | zero => intro p _ _; rfl
  | succ n ih =>
    intro p hl hf
    have hpn : p + n ≤ h.length := by omega
    have hb := hf n (by omega)
    rw [Heap.slot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p + n < h.length),
      Option.getD_some] at hb
    have he : (h.drop p)[n]? = some (Slot.free : Slot T) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega : p + n < h.length), hb]
    rw [List.take_add_one, ih p hpn (fun i hi => hf i (by omega)), he, List.replicate_succ']
    rfl

/-- If the range was free before, allocation followed by deallocation
restores the heap exactly. -/
theorem deallocateRaw_allocateRaw_eq {T : Type} (h : Heap T) (p n : Nat)
    (hf : h.IsFreeRange p n) (hl : p + n ≤ h.length) :
    deallocateRaw (allocateRaw h p n) p n = h := by
  rw [deallocateRaw_allocateRaw _ _ _ (by omega)]
  have key := take_drop_of_free h n p hl hf
  rw [← List.drop_drop, ← key]
  simp only [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- Constructing an object in an allocated array's slot and destroying it
leaves the slot raw again. -/
theorem destroyAt_constructAt {T : Type} (h : Heap T) (p : Nat) (v : T) (hp : p ≤ h.length) :
    destroyAt (constructAt h p v) p = h.take p ++ [.raw] ++ h.drop (p + 1) := by
  have ht : (h.take p).length = p := by simp; omega
  have h1 : ([Slot.obj v] : Heap T).length = 1 := by simp
  simp only [constructAt, destroyAt, List.append_assoc, take_append_of_length _ ht]
  rw [← List.drop_drop, drop_append_of_length _ ht, drop_append_of_length _ h1]

-- Example: allocating three `Int`s at the end of an empty heap yields raw
-- slots; constructing and destroying an element returns the slot to raw.
#guard allocateRaw ([] : Heap Nat) 0 3 == [Slot.raw, Slot.raw, Slot.raw]
example : (allocateRaw ([] : Heap Nat) 0 3).IsRawArray 0 3 := isRawArray_allocateRaw _ _ _ (by decide)
#guard deallocateRaw (allocateRaw ([] : Heap Nat) 0 3) 0 3 == [Slot.free, Slot.free, Slot.free]
#guard constructAt (allocateRaw ([] : Heap Nat) 0 3) 1 7 == [Slot.raw, Slot.obj 7, Slot.raw]
#guard destroyAt (constructAt (allocateRaw ([] : Heap Nat) 0 3) 1 7) 1 == [Slot.raw, Slot.raw, Slot.raw]

end CppStd.LibIntro.Part02.Allocator
