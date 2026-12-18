import CppStd.Containers.Part05.Vector
import CppStd.Containers.Part05.VectorBool
import CppStd.Containers.Part05.VectorSyn

/-!
# [vector.bool.pspc] Bit packing, the reference class, iterators and constexpr

Formalizes the paragraphs of [vector.bool.pspc] left abstract by `VectorBool.lean`:
the correspondence with the primary template ([vector.bool.pspc]/1), the
space-optimized packed storage with a round-trip theorem and a word count of
`⌈size / 64⌉` ([vector.bool.pspc]/2), the members of the proxy class `reference`
([vector.bool.pspc]/3–9), the implementation-defined iterator and pointer types
as random-access positions, the `constexpr` nature of every listed member, and
the `hash` / `is-vector-bool-reference` exposition ([vector.bool.pspc]/11–12).
-/

namespace CppStd.Containers.Part05

open List

/-! ## [vector.bool.pspc]/1: correspondence with the primary template -/

/-- [vector.bool.pspc]/1: "operations dealing with the `bool` value type map to bit
values in the container storage": the specialization as a primary-template state. -/
def VectorBool.toVector (v : VectorBool A) : VectorC Bool A :=
  ⟨v.bits, v.capacity, v.storage, v.alloc⟩

theorem VectorBool.toVector_size (v : VectorBool A) : v.toVector.size = v.size := rfl

theorem VectorBool.toVector_elems (v : VectorBool A) : v.toVector.elems = v.bits := rfl

/-- [vector.bool.pspc]/1: `allocator_traits::construct` is not used to construct the
`bool` values: storing a bit performs no construction. -/
def VectorBool.pushBackCost : Cost := Cost.zero

/-- [vector.bool.pspc]/1: `push_back` appends the bit, as does `push_back` of the
primary template ([vector.modifiers]/1). -/
theorem VectorBool.pushBack_corresponds (v : VectorBool A) (x : Bool) (growth : Nat → Nat → Nat) :
    (v.pushBack x growth).toVector.elems = v.toVector.elems ++ [x] := by
  rw [VectorBool.toVector_elems, VectorBool.toVector_elems]
  cases h : v.size == v.capacity <;> simp [VectorBool.pushBack, h] <;> rfl

/-- [vector.bool.pspc]/1: `const_reference` is `bool`: reading through a constant
reference yields the stored bit. -/
def VectorBool.constRead (v : VectorBool A) (i : Nat) : VectorBool.ConstReference :=
  v.bits.getD i false

theorem VectorBool.constRead_eq (v : VectorBool A) {i : Nat} (h : i < v.size) :
    v.constRead i = v.bits[i] := (List.getElem_eq_getD false).symm

/-! ## [vector.bool.pspc]/2: a space-optimized representation of bits -/

/-- The word size of the packed representation. -/
def VectorBool.wordSize : Nat := 64

/-- Packs a list of at most `wordSize` bits into a machine word (little-endian:
the first bit is the least significant one). -/
def VectorBool.packWord : List Bool → Nat
  | [] => 0
  | b :: bs => VectorBool.packWord bs * 2 + (if b then 1 else 0)

/-- A word of `w` bits: packing at most `w` bits yields a value below `2^w`. -/
theorem VectorBool.packWord_lt (w : Nat) : ∀ bs : List Bool, bs.length ≤ w → VectorBool.packWord bs < 2 ^ w := by
  intro bs
  induction bs generalizing w with
  | nil => intro _; simp only [VectorBool.packWord]; exact Nat.two_pow_pos w
  | cons b bs ih =>
    intro h
    have hw : 1 ≤ w := by
      rw [List.length_cons] at h; omega
    rw [VectorBool.packWord]
    have hlt := ih (w - 1) (by rw [List.length_cons] at h; omega)
    have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
    have hgen : ∀ n k c : Nat, n < k → c ≤ 1 → n * 2 + c < k * 2 := by
      intro n k c hk hc; omega
    have hpow : 2 ^ w = 2 ^ (w - 1) * 2 := by
      have hp := Nat.pow_succ 2 (w - 1)
      rw [show (w - 1).succ = w - 1 + 1 from rfl, Nat.sub_add_cancel hw] at hp
      exact hp
    rw [hpow]
    exact hgen _ _ _ hlt hb

theorem VectorBool.packWord_lt_64 (bs : List Bool) (h : bs.length ≤ 64) :
    VectorBool.packWord bs < 2 ^ 64 := VectorBool.packWord_lt 64 bs h

/-- Unpacks a word into `w` bits (little-endian). -/
def VectorBool.unpackWord : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: VectorBool.unpackWord w (n / 2)

theorem VectorBool.unpackWord_length (w n : Nat) : (VectorBool.unpackWord w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [VectorBool.unpackWord, ih]

theorem VectorBool.unpackWord_zero (w : Nat) : VectorBool.unpackWord w 0 = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih =>
    show (_ == 1) :: VectorBool.unpackWord w (0 / 2) = _
    rw [Nat.zero_div, ih]
    simp [List.replicate_succ]

/-- Packing then unpacking a word recovers the bits; the unused high bits of the
word are zero. -/
theorem VectorBool.unpackWord_packWord (w : Nat) : ∀ bs : List Bool, bs.length ≤ w →
    VectorBool.unpackWord w (VectorBool.packWord bs) = bs ++ List.replicate (w - bs.length) false := by
  induction w with
  | zero =>
    intro bs h
    have : bs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    rfl
  | succ w ih =>
    intro bs h
    cases bs with
    | nil => rw [VectorBool.packWord]; exact VectorBool.unpackWord_zero _
    | cons b bs =>
      have h' : bs.length ≤ w := by
        rw [List.length_cons] at h; omega
      have hc : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
      rw [VectorBool.packWord]
      have hcomm : VectorBool.packWord bs * 2 + (if b then 1 else 0) =
          (if b then 1 else 0) + VectorBool.packWord bs * 2 := Nat.add_comm _ _
      rw [hcomm]
      have hmod : ((if b then 1 else 0) + VectorBool.packWord bs * 2) % 2 = if b then 1 else 0 := by
        omega
      have hdiv : ((if b then 1 else 0) + VectorBool.packWord bs * 2) / 2 = VectorBool.packWord bs := by
        omega
      have hbit : ∀ c : Bool, ((if c = true then 1 else 0) == 1) = c := by
        intro c; cases c <;> rfl
      show (((if b then 1 else 0) + VectorBool.packWord bs * 2) % 2 == 1) ::
        VectorBool.unpackWord w (((if b then 1 else 0) + VectorBool.packWord bs * 2) / 2) =
          (b :: bs) ++ List.replicate (w + 1 - (bs.length + 1)) false
      rw [hdiv, hmod, ih bs h', hbit]
      have hs : w + 1 - (bs.length + 1) = w - bs.length := by omega
      rw [hs]
      rfl

/-- Splits a list into chunks of `w` elements (`w > 0`). -/
def VectorBool.chunksOf (w : Nat) (hw : 0 < w) : List Bool → List (List Bool)
  | bs => if bs = [] then [] else bs.take w :: VectorBool.chunksOf w hw (bs.drop w)
termination_by bs => bs.length
decreasing_by
  · simp only [List.length_drop]
    show bs.length - w < bs.length
    have hne : bs ≠ [] := by assumption
    have hpos := List.length_pos_iff.mpr hne
    omega

theorem VectorBool.wordSize_pos : 0 < VectorBool.wordSize := by decide

theorem VectorBool.chunksOf_nil (w : Nat) (hw : 0 < w) : VectorBool.chunksOf w hw [] = [] := by
  simp [VectorBool.chunksOf]

theorem VectorBool.chunksOf_ne_nil (w : Nat) (hw : 0 < w) (bs : List Bool) (h : bs ≠ []) :
    VectorBool.chunksOf w hw bs = bs.take w :: VectorBool.chunksOf w hw (bs.drop w) := by
  rw [VectorBool.chunksOf, if_neg h]

theorem VectorBool.drop_length_lt (w : Nat) (hw : 0 < w) (bs : List Bool) (h : bs ≠ []) :
    (bs.drop w).length < bs.length := by
  rw [List.length_drop]
  have hpos := List.length_pos_iff.mpr h
  omega

theorem VectorBool.chunksOf_flatten (w : Nat) (hw : 0 < w) (bs : List Bool) :
    (VectorBool.chunksOf w hw bs).flatten = bs := by
  induction h : bs.length using Nat.strongRecOn generalizing bs with
  | ind n ih =>
    by_cases hb : bs = []
    · subst hb; rw [VectorBool.chunksOf_nil]; rfl
    · rw [VectorBool.chunksOf_ne_nil w hw bs hb, List.flatten_cons]
      rw [ih (bs.drop w).length (by rw [← h]; exact VectorBool.drop_length_lt w hw bs hb)
        (bs.drop w) rfl, List.take_append_drop]

theorem VectorBool.chunksOf_length_le (w : Nat) (hw : 0 < w) (bs : List Bool) (c : List Bool)
    (h : c ∈ VectorBool.chunksOf w hw bs) : c.length ≤ w := by
  induction hlen : bs.length using Nat.strongRecOn generalizing bs with
  | ind n ih =>
    by_cases hb : bs = []
    · subst hb; simp [VectorBool.chunksOf] at h
    · rw [VectorBool.chunksOf_ne_nil w hw bs hb] at h
      rcases List.mem_cons.mp h with h | h
      · subst h; exact List.length_take_le w bs
      · exact ih (bs.drop w).length (by rw [← hlen]; exact VectorBool.drop_length_lt w hw bs hb)
          (bs.drop w) h rfl

/-- `concatMap` (a `List.flatMap` without notations). -/
def VectorBool.concatMap (f : α → List β) : List α → List β
  | [] => []
  | c :: cs => f c ++ VectorBool.concatMap f cs

/-- [vector.bool.pspc]/2: decoding the packed words of `bs` yields `bs` followed by
some zero padding (the unused bits of the last word). -/
theorem VectorBool.concatMap_unpack (w : Nat) (hw : 0 < w) (bs : List Bool) :
    ∃ p, VectorBool.concatMap (fun c => VectorBool.unpackWord w (VectorBool.packWord c))
      (VectorBool.chunksOf w hw bs) = bs ++ p := by
  induction h : bs.length using Nat.strongRecOn generalizing bs with
  | ind n ih =>
    by_cases hb : bs = []
    · subst hb; exact ⟨[], by rw [VectorBool.chunksOf_nil]; rfl⟩
    · by_cases hle : bs.length ≤ w
      · rw [VectorBool.chunksOf_ne_nil w hw bs hb]
        have hd : bs.drop w = [] := List.drop_eq_nil_of_le hle
        rw [hd, VectorBool.chunksOf_nil]
        simp only [List.map_cons, VectorBool.concatMap, List.map_nil, List.append_nil]
        have ht : bs.take w = bs := List.take_of_length_le hle
        refine ⟨List.replicate (w - bs.length) false, ?_⟩
        rw [ht]
        exact VectorBool.unpackWord_packWord w bs hle
      · rw [VectorBool.chunksOf_ne_nil w hw bs hb]
        simp only [List.map_cons, VectorBool.concatMap]
        have hp := VectorBool.unpackWord_packWord w (bs.take w) (List.length_take_le w bs)
        rw [List.length_take_of_le (by omega : w ≤ bs.length), Nat.sub_self, List.replicate_zero] at hp
        obtain ⟨q, hq⟩ := ih (bs.drop w).length (by rw [← h]; exact VectorBool.drop_length_lt w hw bs hb)
          (bs.drop w) rfl
        rw [hp, hq, ← List.append_assoc, List.append_nil, List.take_append_drop]
        exact ⟨q, rfl⟩

theorem VectorBool.concatMap_map (f : Nat → List Bool) (g : List Bool → Nat) (cs : List (List Bool)) :
    VectorBool.concatMap f (cs.map g) = VectorBool.concatMap (fun c => f (g c)) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, VectorBool.concatMap, ih]

/-- The packed storage of a `vector<bool>`: one machine word per chunk of 64 bits. -/
def VectorBool.pack (bs : List Bool) : List Nat :=
  (VectorBool.chunksOf VectorBool.wordSize VectorBool.wordSize_pos bs).map VectorBool.packWord

/-- Reading back the packed storage, keeping `n` bits: the size is stored separately
from the bit array, whose last word may be partially used. -/
def VectorBool.unpack (n : Nat) (ws : List Nat) : List Bool :=
  (VectorBool.concatMap (VectorBool.unpackWord VectorBool.wordSize) ws).take n

/-- [vector.bool.pspc]/2: the packed representation is lossless: unpacking the
packed words recovers the sequence. -/
theorem VectorBool.unpack_pack (bs : List Bool) :
    VectorBool.unpack bs.length (VectorBool.pack bs) = bs := by
  obtain ⟨p, hp⟩ := VectorBool.concatMap_unpack VectorBool.wordSize VectorBool.wordSize_pos bs
  unfold VectorBool.unpack VectorBool.pack
  rw [VectorBool.concatMap_map, hp, List.take_append, List.take_length, Nat.sub_self, List.take_zero,
    List.append_nil]

/-- The number of words needed for `n` bits: `⌈n / 64⌉`. -/
def VectorBool.ceilDiv64 (n : Nat) : Nat := n / 64 + (if n % 64 = 0 then 0 else 1)

theorem VectorBool.ceilDiv64_zero : VectorBool.ceilDiv64 0 = 0 := by decide

/-- [vector.bool.pspc]/2: the packed storage of `n` bits occupies `⌈n / 64⌉` words. -/
theorem VectorBool.pack_length (bs : List Bool) :
    (VectorBool.pack bs).length = VectorBool.ceilDiv64 bs.length := by
  unfold VectorBool.pack
  induction h : bs.length using Nat.strongRecOn generalizing bs with
  | ind n ih =>
    by_cases hb : bs = []
    · subst hb
      rw [VectorBool.chunksOf_nil]
      have h0 : n = 0 := h.symm
      subst h0
      simp [VectorBool.ceilDiv64]
    · rw [VectorBool.chunksOf_ne_nil _ VectorBool.wordSize_pos bs hb]
      simp only [List.map_cons, List.length_cons]
      rw [ih (bs.drop _).length (by rw [← h]; exact VectorBool.drop_length_lt _ VectorBool.wordSize_pos bs hb)
        (bs.drop _) rfl, List.length_drop]
      have hn : 1 ≤ n := by rw [← h]; exact List.length_pos_iff.mpr hb
      simp only [VectorBool.ceilDiv64, VectorBool.wordSize]
      by_cases h1 : (bs.length - 64) % 64 = 0 <;> by_cases h2 : n % 64 = 0 <;>
        simp only [h1, h2, if_true, if_false] <;> omega

/-- [vector.bool.pspc]/2: the packed storage is space-optimized: for non-empty
sequences it uses no more words than bits. -/
theorem VectorBool.pack_length_le (bs : List Bool) (h : bs ≠ []) :
    (VectorBool.pack bs).length ≤ bs.length := by
  rw [VectorBool.pack_length]
  have hpos : 0 < bs.length := List.length_pos_iff.mpr h
  simp only [VectorBool.ceilDiv64]
  split <;> omega

/-- [vector.bool.pspc]/2: up to 64 bits fit in a single word. -/
theorem VectorBool.pack_one_word (bs : List Bool) (h : bs.length ≤ 64) (hne : bs ≠ []) :
    VectorBool.pack bs = [VectorBool.packWord bs] := by
  unfold VectorBool.pack
  rw [VectorBool.chunksOf_ne_nil _ VectorBool.wordSize_pos bs hne]
  have hd : bs.drop VectorBool.wordSize = [] := List.drop_eq_nil_of_le h
  rw [hd, VectorBool.chunksOf_nil]
  simp only [VectorBool.wordSize] at h ⊢
  rw [List.take_of_length_le h]
  rfl

/-! ## [vector.bool.pspc]/3–9: the proxy class `reference` -/

/-- [vector.bool.pspc]/3: `reference` simulates a reference to a single bit: a
`reference` value is a position (vector and index). -/
theorem VectorBool.Reference_is_position (r : VectorBool.Reference A) :
    ∃ v i, r = ⟨v, i⟩ := ⟨_, _, rfl⟩

/-- [vector.bool.pspc]/4: `reference(const reference& x)` initializes `*this` to refer
to the same bit as `x`: the copy denotes the same position. -/
def VectorBool.Reference.copy (r : VectorBool.Reference A) : VectorBool.Reference A := r

theorem VectorBool.Reference.copy_get (r : VectorBool.Reference A) : r.copy.get = r.get := rfl

theorem VectorBool.Reference.copy_index (r : VectorBool.Reference A) : r.copy.index = r.index := rfl

/-- [vector.bool.pspc]/5: `~reference()` has no effects: the vector is unchanged. -/
def VectorBool.Reference.destroy (v : VectorBool A) : VectorBool A := v

theorem VectorBool.Reference.destroy_no_effects (v : VectorBool A) :
    VectorBool.Reference.destroy v = v := rfl

/-- [vector.bool.pspc]/6: `operator=` sets the bit to `bool(x)` and returns `*this`. -/
def VectorBool.Reference.assign (r : VectorBool.Reference A) (x : Bool) :
    VectorBool.Reference A × VectorBool A :=
  (r, r.set x)

theorem VectorBool.Reference.assign_returns_self (r : VectorBool.Reference A) (x : Bool) :
    (r.assign x).1 = r := rfl

theorem VectorBool.Reference.assign_sets (r : VectorBool.Reference A) (x : Bool)
    (h : r.index < r.vec.size) : ((r.assign x).2).bits = listSetD r.vec.bits r.index x := rfl

theorem VectorBool.Reference.assign_get (r : VectorBool.Reference A) (x : Bool)
    (h : r.index < r.vec.size) : VectorBool.Reference.get ⟨(r.assign x).2, r.index⟩ = x :=
  VectorBool.Reference.get_set r x h

/-- [vector.bool.pspc]/6: `operator=(const reference& x)` assigns the value of `x`. -/
def VectorBool.Reference.assignRef (r s : VectorBool.Reference A) : VectorBool.Reference A × VectorBool A :=
  r.assign s.get

theorem VectorBool.Reference.assignRef_sets (r s : VectorBool.Reference A) (hvec : s.vec = r.vec) :
    ((r.assignRef s).2).bits = listSetD r.vec.bits r.index (r.vec.bits.getD s.index false) := by
  simp only [VectorBool.Reference.assignRef, VectorBool.Reference.assign, VectorBool.Reference.set,
    VectorBool.Reference.get]
  rw [← hvec]

/-- [vector.bool.pspc]/6: the `const` overload `operator=(bool x) const` also sets the
referred bit (the proxy is a reference, not a value). -/
def VectorBool.Reference.assignConst (r : VectorBool.Reference A) (x : Bool) :
    VectorBool.Reference A × VectorBool A := r.assign x

theorem VectorBool.Reference.assignConst_sets (r : VectorBool.Reference A) (x : Bool)
    (h : r.index < r.vec.size) : ((r.assignConst x).2).bits = listSetD r.vec.bits r.index x := rfl

/-- [vector.bool.pspc]/7: `operator bool()` reads the bit. -/
def VectorBool.Reference.toBool (r : VectorBool.Reference A) : Bool := r.get

/-- [vector.bool.pspc]/8: `flip()` is equivalent to `*this = !*this`. -/
theorem VectorBool.Reference.flip_eq_assign_not (r : VectorBool.Reference A) :
    r.flip = (r.assign (!r.get)).2 := rfl

/-- [vector.bool.pspc]/8: `flip()` changes exactly the referred bit. -/
theorem VectorBool.Reference.flip_sets (r : VectorBool.Reference A) (h : r.index < r.vec.size) :
    r.flip.bits = listSetD r.vec.bits r.index (!r.get) := rfl

/-- [vector.bool.pspc]/9: `swap(reference x, reference y)` exchanges the bits. -/
theorem listSetD_comm (l : List α) (i j : Nat) (a b : α) (h : i ≠ j) :
    listSetD (listSetD l j b) i a = listSetD (listSetD l i a) j b := by
  induction l generalizing i j with
  | nil => simp [listSetD]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl h
      | succ j => simp [listSetD, ih j 0]
    | succ i =>
      cases j with
      | zero => simp [listSetD, ih 0 i]
      | succ j => simp [listSetD, ih i j (fun he => h (by rw [he]))]

/-- [vector.bool.pspc]/9: swapping is symmetric. -/
theorem VectorBool.Reference.swap_symm (v : VectorBool A) (i j : Nat) (h : i ≠ j) :
    (⟨v, i⟩ : VectorBool.Reference A).swap ⟨v, j⟩ = (⟨v, j⟩ : VectorBool.Reference A).swap ⟨v, i⟩ := by
  simp only [VectorBool.Reference.swap, VectorBool.Reference.get]
  congr 1
  exact listSetD_comm _ _ _ _ _ h

/-- [vector.bool.pspc]/9: `swap(reference x, reference y)` exchanges the bits. -/
theorem VectorBool.Reference.swap_spec (x y : VectorBool.Reference A) (hvec : x.vec = y.vec)
    (hx : x.index < x.vec.size) (hy : y.index < y.vec.size) (hne : x.index ≠ y.index) :
    ((x.swap y).bits).getD x.index false = y.vec.bits.getD y.index false ∧
      ((x.swap y).bits).getD y.index false = x.vec.bits.getD x.index false := by
  rw [← hvec] at hy
  have h1 : x.swap y = (⟨x.vec, x.index⟩ : VectorBool.Reference A).swap ⟨x.vec, y.index⟩ := by
    simp only [VectorBool.Reference.swap, VectorBool.Reference.get, hvec]
  rw [h1]
  have h2 := VectorBool.Reference.swap_get x.vec x.index y.index hx
  have h3 := VectorBool.Reference.swap_get x.vec y.index x.index hy
  rw [VectorBool.Reference.swap_symm x.vec y.index x.index (Ne.symm hne)] at h3
  simp only [VectorBool.Reference.get] at h2 h3
  rw [← hvec]
  exact ⟨h2, h3⟩

/-- [vector.bool.pspc]/9: `swap(reference x, bool& y)`: as if by `bool b = x; x = y; y = b`. -/
def VectorBool.Reference.swapBool (x : VectorBool.Reference A) (y : Bool) : Bool × VectorBool A :=
  (x.get, x.set y)

theorem VectorBool.Reference.swapBool_get (x : VectorBool.Reference A) (y : Bool)
    (h : x.index < x.vec.size) :
    (x.swapBool y).1 = x.vec.bits.getD x.index false ∧
      ((x.swapBool y).2).bits = listSetD x.vec.bits x.index y := by
  refine ⟨?_, rfl⟩
  show x.vec.bits.getD x.index false = x.vec.bits.getD x.index false
  rfl

/-! ## Iterators and pointers ([vector.bool.pspc] synopsis) -/

/-- `const_iterator` is implementation-defined (see [container.requirements]); modelled
as an index into the sequence, like `iterator`. -/
abbrev VectorBool.ConstIterator := Nat

/-- `iterator` converts to `const_iterator`. -/
def VectorBool.toConstIterator (it : VectorBool.Iterator) : VectorBool.ConstIterator := it

/-- `pointer` / `const_pointer` are implementation-defined; modelled as positions. -/
abbrev VectorBool.Pointer := Nat
abbrev VectorBool.ConstPointer := Nat

/-- The random-access iterator requirements of [container.requirements] for the
implementation-defined `iterator`: addition and subtraction of a difference. -/
def VectorBool.Iterator.addDiff (it : VectorBool.Iterator) (n : Nat) : VectorBool.Iterator := it + n

def VectorBool.Iterator.subDiff (it : VectorBool.Iterator) (n : Nat) : VectorBool.Iterator := it - n

theorem VectorBool.Iterator.addDiff_subDiff (it : VectorBool.Iterator) (n : Nat) (h : n ≤ it) :
    (it.subDiff n).addDiff n = it := by
  simp only [VectorBool.Iterator.addDiff, VectorBool.Iterator.subDiff]
  exact Nat.sub_add_cancel h

theorem VectorBool.Iterator.valid_add (v : VectorBool A) {it : VectorBool.Iterator} (n : Nat)
    (h : it + n ≤ v.size) : it.addDiff n ≤ v.size := by
  have hs : v.size = v.bits.length := rfl
  rw [hs] at h ⊢
  show it + n ≤ v.bits.length
  exact h

theorem VectorBool.Iterator.valid_sub (v : VectorBool A) {it : VectorBool.Iterator} (n : Nat)
    (h : it ≤ v.size) : it.subDiff n ≤ v.size := by
  have hs : v.size = v.bits.length := rfl
  rw [hs] at h ⊢
  show it - n ≤ v.bits.length
  exact Nat.le_trans (Nat.sub_le it n) h

/-! ## `constexpr` members ([vector.bool.pspc] synopsis) -/

/-- Every member function listed in the synopsis of `vector<bool>` is declared
`constexpr`. -/
def VectorBool.isConstexpr (_ : VectorBoolMember) : Bool := true

theorem VectorBool.all_constexpr (m : VectorBoolMember) : VectorBool.isConstexpr m = true := by
  cases m <;> rfl

/-- The members of the synopsis that are `noexcept`. -/
def VectorBool.isNoexcept : VectorBoolMember → Bool
  | .general _ => false
  | .swapRef => true
  | .swapVec => true
  | .flip => true

theorem VectorBool.flip_noexcept : VectorBool.isNoexcept .flip = true := rfl

theorem VectorBool.swapRef_noexcept : VectorBool.isNoexcept .swapRef = true := rfl

/-! ## [vector.bool.pspc]/10–12 -/

/-- [vector.bool.pspc]/10: `flip()` replaces each element with its complement. -/
theorem VectorBool.flipAll_spec (v : VectorBool A) {i : Nat} (h : i < v.size) :
    v.flipAll.bits.getD i false = !v.bits.getD i false := by
  have hs : v.size = v.bits.length := rfl
  rw [hs] at h
  show (v.bits.map (!·)).getD i false = !v.bits.getD i false
  revert h
  induction v.bits generalizing i with
  | nil => intro h; simp at h
  | cons b bs ih =>
    intro h
    cases i with
    | zero => simp
    | succ i =>
      rw [List.length_cons] at h
      have hi : i < bs.length := by omega
      show (List.map (fun x => !x) bs).getD i false = !(bs.getD i false)
      exact ih hi

/-- [vector.bool.pspc]/11: `hash<vector<bool, Allocator>>` is enabled. -/
instance (A : Type) : Hashable (VectorBool A) := ⟨fun v => hash v.bits⟩

/-- [vector.bool.pspc]/11: equal vectors hash equally (the `Hashable` law). -/
theorem VectorBool.hash_eq {v w : VectorBool A} (h : v = w) : hash v = hash w := by rw [h]

/-- [vector.bool.pspc]/12: `is-vector-bool-reference<T>` is `true` iff `T` is
`vector<bool, Alloc>::reference` for some `Alloc`. -/
def IsVectorBoolReference (T : Type) : Prop := ∃ A : Type, T = VectorBool.Reference A

theorem isVectorBoolReference_reference (A : Type) : IsVectorBoolReference (VectorBool.Reference A) :=
  ⟨A, rfl⟩

/-- A `reference` can always be constructed for a non-empty allocator type. -/
theorem VectorBool.Reference.nonempty (a : A) : Nonempty (VectorBool.Reference A) :=
  ⟨⟨⟨[], 0, 0, a⟩, 0⟩⟩

end CppStd.Containers.Part05
