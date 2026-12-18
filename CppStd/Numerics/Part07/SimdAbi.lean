import CppStd.Numerics.Part07.Simd

/-!
# ABI tags ([simd.expos.abi])

An *ABI tag* "is a type that indicates a choice of size and binary
representation for objects of data-parallel type" ([simd.expos.abi]/1). The
structure `SimdImpl` (see `CppStd.Numerics.Part07.Simd`) models the tags as the
values of `Abi` for which `isAbiTag` holds and the widths they induce; this
file models what a tag *is*: a size and a binary representation.

- A binary representation (`BinaryRep`) is an encoding of the lane values of
  a data-parallel object into its bits, with a decoding that is a two-sided
  inverse on the valid objects (`decode ∘ encode`, `encode ∘ decode`).
- An ABI tag (`AbiTag`) fixes, for each supported element type, the object
  size and the representation; the width is implied by the two
  ([simd.expos.abi]/2, note: "The ABI tag, together with a given element type,
  implies the width").
- The tags are orthogonal to the machine instruction set, which only limits
  the usable tags ([simd.expos.abi]/2, note, with [simd.overview]).
- Objects can be passed between translation units safely exactly when both
  sides agree on the tag ([simd.expos.abi]/2, note).
-/

namespace CppStd.Numerics.Part07

/-- A bit of an object representation. -/
abbrev Bit := Bool

/-! ### Little-endian lane codecs -/

/-- `encodeLittle w n`: the `w`-bit little-endian encoding of `n` (the low
bit first). -/
def encodeLittle : Nat → Nat → List Bit
  | 0, _ => []
  | w + 1, n => decide (n % 2 = 1) :: encodeLittle w (n / 2)

/-- `decodeLittle w b`: the value of a `w`-bit little-endian bit string. -/
def decodeLittle : Nat → List Bit → Option Nat
  | 0, [] => some 0
  | 0, _ :: _ => none
  | _ + 1, [] => none
  | w + 1, b :: rest => (decodeLittle w rest).map (fun v => if b then 2 * v + 1 else 2 * v)

theorem encodeLittle_length (w n : Nat) : (encodeLittle w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encodeLittle, ih]

theorem decodeLittle_of_length : ∀ (w : Nat) (b : List Bit), b.length = w → ∃ n, decodeLittle w b = some n := by
  intro w
  induction w with
  | zero => intro b h; cases b with
    | nil => exact ⟨0, rfl⟩
    | cons b bs => simp at h
  | succ w ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons b bs =>
      have hl : bs.length = w := by simp at h; omega
      obtain ⟨n, hn⟩ := ih bs hl
      exact ⟨if b then 2 * n + 1 else 2 * n, by simp [decodeLittle, hn]⟩

theorem decodeLittle_length : ∀ (w : Nat) (b : List Bit) (n : Nat), decodeLittle w b = some n → b.length = w := by
  intro w
  induction w with
  | zero => intro b n h; cases b with
    | nil => rfl
    | cons b bs => simp [decodeLittle] at h
  | succ w ih =>
    intro b n h
    cases b with
    | nil => simp [decodeLittle] at h
    | cons b bs =>
      simp only [decodeLittle, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, _⟩ := h
      have := ih bs m hm
      simp [this]

/-- The little-endian codec is a round trip on the values that fit. -/
theorem decodeLittle_encodeLittle (w : Nat) {n : Nat} (h : n < 2 ^ w) :
    decodeLittle w (encodeLittle w n) = some n := by
  induction w generalizing n with
  | zero =>
    have hn : n = 0 := Nat.lt_one_iff.1 (by simpa using h)
    subst hn
    rfl
  | succ w ih =>
    have hpow : (2 : Nat) ^ (w + 1) = 2 * 2 ^ w := Nat.pow_succ'
    have hlt : n / 2 < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [hpow] at h; exact h)
    have hd := Nat.div_add_mod n 2
    have hval : (if decide (n % 2 = 1) then 2 * (n / 2) + 1 else 2 * (n / 2)) = n := by
      by_cases hb : n % 2 = 1
      · simp [hb] <;> omega
      · simp [hb] <;> omega
    simp only [encodeLittle, decodeLittle, ih hlt, Option.map_some, hval]

/-- The little-endian codec is a round trip on the bit strings of width `w`. -/
theorem encodeLittle_decodeLittle : ∀ (w : Nat) (b : List Bit) (n : Nat),
    decodeLittle w b = some n → encodeLittle w n = b := by
  intro w
  induction w with
  | zero => intro b n h; cases b with
    | nil => rfl
    | cons b bs => simp [decodeLittle] at h
  | succ w ih =>
    intro b n h
    cases b with
    | nil => simp [decodeLittle] at h
    | cons b bs =>
      simp only [decodeLittle, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, hn⟩ := h
      have henc := ih bs m hm
      have hn' : n / 2 = m ∧ decide (n % 2 = 1) = b := by
        rw [← hn]
        cases b <;> simp <;> omega
      simp only [encodeLittle, hn', henc]

theorem decodeLittle_lt : ∀ (w : Nat) (b : List Bit) (n : Nat), decodeLittle w b = some n → n < 2 ^ w := by
  intro w
  induction w with
  | zero => intro b n h; cases b with
    | nil =>
      simp only [decodeLittle] at h
      have hn : n = 0 := Option.some.inj h.symm
      subst hn
      simp
    | cons b bs => simp [decodeLittle] at h
  | succ w ih =>
    intro b n h
    cases b with
    | nil => simp [decodeLittle] at h
    | cons b bs =>
      simp only [decodeLittle, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, hn⟩ := h
      have := ih bs m hm
      have key := this
      rw [← hn]
      split <;> omega

/-- [simd.expos.abi]/1: the binary representation of objects of a data-parallel
type with `lanes` elements of `laneBits` bits each: an encoding of the lane
values into the `lanes * laneBits` bits of the object and a decoding of an
object's bits back into lane values. Both directions are inverse to each
other on the valid objects. -/
structure BinaryRep where
  /-- the number of elements (lanes) of the object -/
  lanes : Nat
  /-- [simd.general]/5: "A data-parallel type consists of one or more elements". -/
  lanes_pos : 0 < lanes
  /-- the number of bits used to encode one lane -/
  laneBits : Nat
  /-- the lane values representable with `laneBits` bits -/
  valid : List Nat → Prop
  /-- all-zero lane values are representable -/
  valid_zero : valid (List.replicate lanes 0)
  /-- the bits of the object holding the given lane values -/
  encode : List Nat → List Bit
  /-- the lane values of the object with the given bits; `none` if the bits
  do not form an object of this representation -/
  decode : List Bit → Option (List Nat)
  /-- an object has `lanes * laneBits` bits -/
  encode_length : ∀ v, v.length = lanes → (encode v).length = lanes * laneBits
  /-- decoding accepts exactly the bits of an object and yields valid lane values -/
  decode_length : ∀ b v, decode b = some v → v.length = lanes ∧ valid v ∧ b.length = lanes * laneBits
  /-- decoding an encoded object gives back its lane values -/
  decode_encode : ∀ v, v.length = lanes → valid v → decode (encode v) = some v
  /-- encoding a decoded object gives back its bits -/
  encode_decode : ∀ b v, decode b = some v → encode v = b

namespace BinaryRep

/-- Encoding is injective on lane-value lists. -/
theorem encode_injective (r : BinaryRep) {v w : List Nat} (hv : v.length = r.lanes)
    (hw : w.length = r.lanes) (hv' : r.valid v) (hw' : r.valid w) (h : r.encode v = r.encode w) :
    v = w := by
  have h1 := r.decode_encode v hv hv' 
  rw [h] at h1
  rw [r.decode_encode w hw hw'] at h1
  exact (Option.some.inj h1).symm

/-- Decoding is injective on the bits of objects. -/
theorem decode_injective (r : BinaryRep) {b c : List Bit} {v : List Nat}
    (hb : r.decode b = some v) (hc : r.decode c = some v) : b = c := by
  exact (r.encode_decode b v hb).symm.trans (r.encode_decode c v hc)

/-- [simd.expos.abi]/1, note: a representation storing the lanes in the
reverse order has the same size but is a different binary representation. -/
def reversed (r : BinaryRep) : BinaryRep where
  lanes := r.lanes
  lanes_pos := r.lanes_pos
  laneBits := r.laneBits
  valid v := r.valid v.reverse
  valid_zero := by
    show r.valid (List.replicate r.lanes 0).reverse
    rw [List.reverse_replicate]
    exact r.valid_zero
  encode v := r.encode v.reverse
  decode b := (r.decode b).map List.reverse
  encode_length v h := r.encode_length v.reverse (by rw [List.length_reverse]; exact h)
  decode_length b v h := by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hw, hv⟩ := h
    obtain ⟨hl, hvw, hb⟩ := r.decode_length b w hw
    exact ⟨by rw [← hv, List.length_reverse]; exact hl,
      by rw [← hv, List.reverse_reverse]; exact hvw, hb⟩
  decode_encode v h hv := by
    simp only [Option.map_eq_some_iff,
      r.decode_encode v.reverse (by rw [List.length_reverse]; exact h) hv]
    exact ⟨v.reverse, rfl, List.reverse_reverse v⟩
  encode_decode b v h := by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hw, hv⟩ := h
    have hvr : v.reverse = w := by rw [← hv, List.reverse_reverse]
    rw [hvr]
    exact r.encode_decode b w hw

/-- The decoding side of `BinaryRep.sequential`: splits the bits into `l`
chunks of `w` bits and decodes each chunk little-endian. -/
def decodeSeq : Nat → Nat → List Bit → Option (List Nat)
  | 0, _, [] => some []
  | 0, _, _ :: _ => none
  | l + 1, w, b =>
    match decodeLittle w (b.take w), decodeSeq l w (b.drop w) with
    | some x, some rest => some (x :: rest)
    | _, _ => none

/-- The encoding side of `BinaryRep.sequential`. -/
def encodeSeq (w : Nat) (v : List Nat) : List Bit := v.flatMap (encodeLittle w)

/-- Valid lane values for a lane width: each fits in `w` bits. -/
def lanesValid (w : Nat) (v : List Nat) : Prop := ∀ x ∈ v, x < 2 ^ w

theorem decodeSeq_length (w : Nat) : ∀ (l : Nat) (b : List Bit) (v : List Nat),
    decodeSeq l w b = some v → v.length = l ∧ lanesValid w v ∧ b.length = l * w := by
  intro l
  induction l with
  | zero =>
    intro b v h
    cases b with
    | nil =>
      simp only [decodeSeq] at h
      have hv : v = [] := Option.some.inj h |>.symm
      subst hv
      exact ⟨rfl, by simp [lanesValid], by simp⟩
    | cons b bs => simp [decodeSeq] at h
  | succ l ih =>
    intro b v h
    simp only [decodeSeq] at h
    split at h
    · rename_i x rest hx hrest
      simp only [Option.some.injEq] at h
      obtain ⟨hl, hval, hb⟩ := ih _ _ hrest
      rw [← h]
      have hdrop : (b.drop w).length = b.length - w := List.length_drop
      rw [hdrop] at hb
      have hxl := decodeLittle_length w _ _ hx
      have hge : w ≤ b.length := by
        have h := List.take_append_drop w b
        rw [← h]
        rw [List.length_append, hxl]
        exact Nat.le_add_right w _
      have hb' : b.length = l * w + w := by omega
      rw [hb', Nat.succ_mul]
      refine ⟨by simp [hl], ?_, rfl⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact decodeLittle_lt w _ _ hx
      · exact hval y hy
    all_goals simp_all

theorem decodeSeq_encode_decode (w : Nat) : ∀ (l : Nat) (b : List Bit) (v : List Nat),
    decodeSeq l w b = some v → encodeSeq w v = b := by
  intro l
  induction l with
  | zero =>
    intro b v h
    cases b with
    | nil =>
      simp [decodeSeq] at h
      subst h
      rfl
    | cons b bs => simp [decodeSeq] at h
  | succ l ih =>
    intro b v h
    simp only [decodeSeq] at h
    split at h
    · rename_i x rest hx hrest
      simp only [Option.some.injEq] at h
      subst h
      have h1 := encodeLittle_decodeLittle w _ x hx
      have h2 := ih _ _ hrest
      simp only [encodeSeq, List.flatMap_cons]
      simp only [encodeSeq] at h2
      rw [h1, h2]
      exact List.take_append_drop w b
    all_goals simp_all

theorem encodeSeq_length (w : Nat) (v : List Nat) : (encodeSeq w v).length = v.length * w := by
  induction v with
  | nil => simp [encodeSeq]
  | cons x xs ih =>
    simp only [encodeSeq, List.flatMap_cons, List.length_append, encodeLittle_length]
    rw [show List.flatMap (encodeLittle w) xs = encodeSeq w xs from rfl, ih, Nat.add_comm,
      List.length_cons, Nat.succ_mul]

theorem decodeSeq_encode (w : Nat) : ∀ (l : Nat) (v : List Nat), v.length = l → lanesValid w v →
    decodeSeq l w (encodeSeq w v) = some v := by
  intro l
  induction l with
  | zero => intro v h hv; cases v with
    | nil => rfl
    | cons x xs => simp at h
  | succ l ih =>
    intro v h hv
    cases v with
    | nil => simp at h
    | cons x xs =>
      have hxs : xs.length = l := by simp at h; omega
      have hxs' : lanesValid w xs := fun y hy => hv y (List.mem_cons_of_mem _ hy)
      have hx : x < 2 ^ w := hv x (List.mem_cons_self ..)
      have ih' := ih xs hxs hxs'
      have henc := encodeLittle_length w x
      have ht : List.take w (encodeLittle w x ++ List.flatMap (encodeLittle w) xs) =
          encodeLittle w x := List.take_left' henc
      have hd : List.drop w (encodeLittle w x ++ List.flatMap (encodeLittle w) xs) =
          List.flatMap (encodeLittle w) xs := List.drop_left' henc
      simp only [encodeSeq, List.flatMap_cons, decodeSeq]
      simp only [encodeSeq] at ih'
      rw [ht, hd, ih', decodeLittle_encodeLittle w hx]

/-- A lane-major (sequential) representation: lane `i` occupies the
`laneBits` bits starting at bit `i * laneBits`, each lane in little-endian
order. -/
def sequential (l w : Nat) (hl : 0 < l) : BinaryRep where
  lanes := l
  lanes_pos := hl
  laneBits := w
  valid := lanesValid w
  valid_zero := by
    simp only [lanesValid, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    exact Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos w))
  encode := encodeSeq w
  decode := decodeSeq l w
  encode_length v h := by rw [encodeSeq_length, h]
  decode_length b v h := decodeSeq_length w l b v h
  decode_encode v h hv := decodeSeq_encode w l v h hv
  encode_decode b v h := decodeSeq_encode_decode w l b v h

end BinaryRep

/-! ### ABI tags: size and binary representation -/

/-- [simd.expos.abi]/1: an ABI tag, "a type that indicates a choice of size
and binary representation for objects of data-parallel type". For each
supported element type `T` the tag fixes the size (in bytes) of a
`basic_vec<T, Abi>` object and the binary representation of its lane values;
`elemBits T` is the number of bits in an object of type `T` (the
implementation's `sizeof(T)` times 8). -/
structure AbiTag (elemBits : ElemTy → Nat) where
  /-- the element types `T` for which `basic_vec<T, Abi>` has this
  representation ([simd.overview]: other specializations are disabled). -/
  support : ElemTy → Bool
  /-- the size in bytes of an object of `basic_vec<T, Abi>`, `0` if unsupported. -/
  size : ElemTy → Nat
  /-- a supported object is non-empty -/
  size_pos : ∀ t, support t = true → 0 < size t
  /-- the binary representation of the lane values of an object -/
  rep : ElemTy → BinaryRep
  /-- a lane is encoded in the bits of an element of `T` -/
  rep_laneBits : ∀ t, support t = true → (rep t).laneBits = elemBits t
  /-- the object's bits are all the lanes' bits: the width is implied by the
  size and the element type -/
  lanes_bits : ∀ t, support t = true → (rep t).lanes * elemBits t = 8 * size t

/-- [simd.expos.abi]/2, note: "The ABI tag, together with a given element type,
implies the width": the width of `basic_vec<T, Abi>` for an ABI tag `A`, `none`
if `A` does not support `T`. -/
def AbiTag.widthOf {elemBits : ElemTy → Nat} (A : AbiTag elemBits) (t : ElemTy) : Option Nat :=
  if A.support t = true then some (A.rep t).lanes else none

namespace AbiTag

theorem widthOf_eq_div {elemBits : ElemTy → Nat} (A : AbiTag elemBits) (t : ElemTy)
    (h : A.support t = true) : A.widthOf t = some (8 * A.size t / elemBits t) := by
  simp only [widthOf, h, ite_true]
  have hbits := A.lanes_bits t h
  have hpos : 0 < elemBits t := by
    have := A.size_pos t h
    have hrep : (A.rep t).lanes > 0 := (A.rep t).lanes_pos
    have hzero : elemBits t ≠ 0 := by
      intro h0
      rw [h0] at hbits
      simp at hbits
      omega
    exact Nat.pos_of_ne_zero hzero
  exact congrArg some (Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hbits)

theorem widthOf_mul {elemBits : ElemTy → Nat} (A : AbiTag elemBits) (t : ElemTy)
    (h : A.support t = true) : (A.widthOf t).getD 0 * elemBits t = 8 * A.size t := by
  simp only [widthOf, h, ite_true, Option.getD_some]
  exact A.lanes_bits t h

/-- The width is determined by the tag's size and the element type: element
types of the same size get the same width under a tag. -/
theorem widthOf_congr {elemBits : ElemTy → Nat} (A : AbiTag elemBits) (t t' : ElemTy)
    (hs : A.size t = A.size t') (hb : elemBits t = elemBits t') (h : A.support t = true)
    (h' : A.support t' = true) : A.widthOf t = A.widthOf t' := by
  rw [A.widthOf_eq_div t h, A.widthOf_eq_div t' h', hs, hb]

theorem widthOf_pos {elemBits : ElemTy → Nat} (A : AbiTag elemBits) (t : ElemTy)
    (h : A.support t = true) : 0 < (A.widthOf t).getD 0 := by
  simp only [widthOf, h, ite_true, Option.getD_some]
  exact (A.rep t).lanes_pos

theorem widthOf_eq_none {elemBits : ElemTy → Nat} (A : AbiTag elemBits) (t : ElemTy)
    (h : A.support t = false) : A.widthOf t = none := by
  simp only [widthOf, h, Bool.false_eq_true, ite_false]

end AbiTag

/-! ### Orthogonality to the instruction set -/

/-- Instruction-set extensions of the target architecture, ordered by the
size of the data-parallel operations they provide ([simd.overview]). -/
inductive Isa where
  | scalar
  | sse
  | avx
  | avx512
  deriving Repr, DecidableEq, Inhabited

namespace Isa

/-- The largest object size, in bytes, on which the instruction set provides
data-parallel operations. -/
def bytes : Isa → Nat
  | scalar => 8
  | sse => 16
  | avx => 32
  | avx512 => 64

/-- The extension order on instruction sets. -/
def le : Isa → Isa → Bool
  | scalar, _ => true
  | sse, sse | sse, avx | sse, avx512 => true
  | avx, avx | avx, avx512 => true
  | avx512, avx512 => true
  | _, _ => false

theorem le_refl (a : Isa) : a.le a = true := by cases a <;> decide

theorem le_trans {a b c : Isa} (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [le]

theorem le_total (a b : Isa) : a.le b = true ∨ b.le a = true := by
  cases a <;> cases b <;> simp [le] <;> omega

theorem bytes_mono {a b : Isa} (h : a.le b = true) : a.bytes ≤ b.bytes := by
  cases a <;> cases b <;> simp_all [le, bytes]

end Isa

/-- [simd.expos.abi]/2, note: "The ABI tag is orthogonal to selecting the
machine instruction set. The selected machine instruction set limits the
usable ABI tag types, though": an ABI tag is usable under an instruction set
if every object it defines fits in the size the instruction set operates on. -/
def Usable (isa : Isa) {elemBits : ElemTy → Nat} (A : AbiTag elemBits) : Prop :=
  ∀ t, A.support t = true → A.size t ≤ isa.bytes

theorem Usable.mono {isa₁ isa₂ : Isa} {elemBits : ElemTy → Nat} (A : AbiTag elemBits)
    (h : isa₁.le isa₂ = true) (hu : Usable isa₁ A) : Usable isa₂ A :=
  fun t ht => Nat.le_trans (hu t ht) (Isa.bytes_mono h)

/-- Orthogonality: the instruction set affects the usability of a tag only
through the object size it supports. -/
theorem usable_iff_bytes {isa₁ isa₂ : Isa} {elemBits : ElemTy → Nat} (A : AbiTag elemBits)
    (h : isa₁.bytes = isa₂.bytes) : Usable isa₁ A ↔ Usable isa₂ A := by
  simp only [Usable, h]

/-! ### Passing objects between translation units -/

/-- [simd.expos.abi]/2, note: objects of a data-parallel type pass safely from
a translation unit using ABI tag `A` to one using ABI tag `B` if decoding in
`B` of the bits encoded in `A` yields the same lane values, for every object
of the element type. -/
def PassesSafely {elemBits : ElemTy → Nat} (A B : AbiTag elemBits) (t : ElemTy) : Prop :=
  ∀ v, v.length = (A.rep t).lanes → (A.rep t).valid v →
    (B.rep t).decode ((A.rep t).encode v) = some v

theorem passesSafely_refl {elemBits : ElemTy → Nat} (A : AbiTag elemBits) (t : ElemTy) :
    PassesSafely A A t := fun v h hv => (A.rep t).decode_encode v h hv

/-- Objects cannot pass safely between translation units whose tags disagree
on the object size: the bits of an object of one size are not an object of
the other. -/
theorem not_passesSafely_of_size_neq {elemBits : ElemTy → Nat} (A B : AbiTag elemBits)
    (t : ElemTy) (hA : A.support t = true) (hB : B.support t = true)
    (hs : A.size t ≠ B.size t) : ¬ PassesSafely A B t := by
  intro hpass
  have hvlen : (List.replicate (A.rep t).lanes 0).length = (A.rep t).lanes := List.length_replicate
  have h := hpass _ hvlen (A.rep t).valid_zero
  obtain ⟨_, _, hb⟩ := (B.rep t).decode_length _ _ h
  have hA' := (A.rep t).encode_length _ hvlen
  have hbitsA : (A.rep t).laneBits = elemBits t := A.rep_laneBits t hA
  have hbitsB : (B.rep t).laneBits = elemBits t := B.rep_laneBits t hB
  rw [hbitsB] at hb
  rw [hbitsA] at hA'
  have hlen : (A.rep t).lanes * elemBits t = (B.rep t).lanes * elemBits t := hA'.symm.trans hb
  have hmA := A.lanes_bits t hA
  have hmB := B.lanes_bits t hB
  have hz : elemBits t ≠ 0 := by
    intro h0
    rw [h0] at hmA
    simp only [Nat.mul_zero] at hmA
    have := A.size_pos t hA
    omega
  have hlanes : (A.rep t).lanes = (B.rep t).lanes :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hz) hlen
  rw [← hlanes] at hmB
  apply hs
  omega


/-- `k * a / (k * b) = a / b` for positive `k`, `b`. -/
theorem mul_div_mul_left' (k a b : Nat) (hk : 0 < k) (hb : 0 < b) : k * a / (k * b) = a / b := by
  have hac : (a / b) * (k * b) = k * ((a / b) * b) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have hac2 : (a / b + 1) * (k * b) = k * ((a / b + 1) * b) := by
    simp only [Nat.mul_assoc, Nat.mul_comm]
  refine Nat.div_eq_of_lt_le (k := a / b) ?_ ?_
  · rw [hac]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self a b)
  · rw [hac2]
    refine Nat.mul_lt_mul_of_pos_left (n := a) (m := (a / b + 1) * b) ?_ hk
    have hlt : a / b < a / b + 1 := Nat.lt_succ_self _
    have := (Nat.div_lt_iff_lt_mul (k := b) hb).1 hlt
    simpa [Nat.add_mul, Nat.mul_comm b (a / b), Nat.one_mul] using this

/-! ### The ABI tags of the example implementation -/

/-- The bits of an object of a vectorizable element type on the example target. -/
def exampleElemBits (t : ElemTy) : Nat := 8 * exampleElemSize t

theorem exampleElemSize_dvd (t : ElemTy) (h : t.vectorizable ⟨false, false, false⟩ = true) :
    exampleElemSize t ∣ 16 := by
  match t with
  | .arith a => cases a <;> simp_all [exampleElemSize, exampleSizeof, ElemTy.vectorizable,
      Arith.vectorizable, Arith.isStandardInteger, Arith.isStandardSigned,
      Arith.isStandardUnsigned, Arith.isCharacter]
  | .complex (.arith a) => cases a <;> simp_all [exampleElemSize, exampleSizeof,
      ElemTy.vectorizable, Arith.vectorizable, Arith.isFloatingPoint, Arith.isIntegral,
      Arith.isStandardInteger, Arith.isStandardSigned, Arith.isStandardUnsigned, Arith.isCharacter]
  | .complex (.complex _) => simp [ElemTy.vectorizable] at h
  | .complex (.other _) => simp [ElemTy.vectorizable] at h
  | .other _ => simp [ElemTy.vectorizable] at h

/-- A tag of the example implementation for objects of `16 * k` bytes and the
supported element types: one lane per element (`k = 1` is `__simd128`,
`k = 2` is `__simd256`). Unsupported element types get an arbitrary
representation; they are never enabled ([simd.overview]). -/
def exampleTag (k : Nat) (hk : 0 < k) (support : ElemTy → Bool)
    (hsup : ∀ t, support t = true → t.vectorizable ⟨false, false, false⟩ = true) :
    AbiTag exampleElemBits where
  support := support
  size := fun _ => 16 * k
  size_pos _ _ := Nat.mul_pos (by decide) hk
  rep := fun t =>
    match h : support t with
    | true => BinaryRep.sequential (16 * k / exampleElemSize t) (exampleElemBits t)
        (Nat.div_pos (Nat.le_trans (exampleElemSize_bounds t (hsup t h)).2
          (by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_left 16 hk)) (exampleElemSize_bounds t (hsup t h)).1)
    | false => BinaryRep.sequential 1 8 (by decide)
  rep_laneBits t h := by
    split
    · rfl
    · rename_i heq; rw [h] at heq; exact absurd heq (by simp)
  lanes_bits t h := by
    have hv := hsup t h
    have hd : exampleElemSize t ∣ 16 * k := by
      have h1 : exampleElemSize t ∣ k * 16 := Nat.dvd_trans (exampleElemSize_dvd t hv) (Nat.dvd_mul_left 16 k)
      rw [Nat.mul_comm k 16] at h1
      exact h1
    split
    · have h1 : (16 * k / exampleElemSize t) * exampleElemSize t = 16 * k := Nat.div_mul_cancel hd
      show (16 * k / exampleElemSize t) * (8 * exampleElemSize t) = 8 * (16 * k)
      rw [Nat.mul_comm 8 (exampleElemSize t), ← Nat.mul_assoc, h1]
      simp only [Nat.mul_comm]
    · rename_i heq; rw [h] at heq; exact absurd heq (by simp)

/-- [simd.expos.abi]/3: the `__simd128` tag of the example implementation. -/
def simd128Tag : AbiTag exampleElemBits :=
  exampleTag 1 (by decide) (fun t => t.vectorizable ⟨false, false, false⟩) (fun _ h => h)

/-- [simd.expos.abi]/3: the `__simd256` tag, supported for floating-point
element types only (the example of [simd.expos.abi]/6). -/
def simd256Tag : AbiTag exampleElemBits :=
  exampleTag 2 (by decide) (fun t => t.vectorizable ⟨false, false, false⟩ && t.isFloatingPoint)
    (fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1)

theorem simd128Tag_support (t : ElemTy) :
    simd128Tag.support t = (t.vectorizable ⟨false, false, false⟩) := rfl

theorem simd256Tag_support (t : ElemTy) :
    simd256Tag.support t = (t.vectorizable ⟨false, false, false⟩ && t.isFloatingPoint) := rfl

theorem simd128Tag_size (t : ElemTy) : simd128Tag.size t = 16 := rfl

theorem simd256Tag_size (t : ElemTy) : simd256Tag.size t = 32 := rfl

/-- [simd.expos.abi]/4: the tag named by *deduce-abi-t*`<T, N>` for a width `N`
in the example implementation: an object of `N` elements of `T`. -/
def fixedTag (n : Nat) (hn : 0 < n) : AbiTag exampleElemBits where
  support := fun t => t.vectorizable ⟨false, false, false⟩
  size := fun t => n * exampleElemSize t
  size_pos t h := Nat.mul_pos hn (exampleElemSize_bounds t h).1
  rep := fun t =>
    match h : t.vectorizable ⟨false, false, false⟩ with
    | true => BinaryRep.sequential n (exampleElemBits t) hn
    | false => BinaryRep.sequential 1 8 (by decide)
  rep_laneBits t h := by
    split
    · rfl
    · rename_i heq; rw [h] at heq; exact absurd heq (by simp)
  lanes_bits t h := by
    split
    · show n * (8 * exampleElemSize t) = 8 * (n * exampleElemSize t)
      simp only [Nat.mul_left_comm]
    · rename_i heq; rw [h] at heq; exact absurd heq (by simp)

theorem fixedTag_widthOf (n : Nat) (hn : 0 < n) (t : ElemTy) :
    (fixedTag n hn).widthOf t =
      if t.vectorizable ⟨false, false, false⟩ = true then some n else none := by
  by_cases h : t.vectorizable ⟨false, false, false⟩ = true
  · rw [(fixedTag n hn).widthOf_eq_div t h]
    simp only [h, ite_true]
    have hb := exampleElemSize_bounds t h
    have hs : (fixedTag n hn).size t = n * exampleElemSize t := rfl
    rw [hs, show exampleElemBits t = 8 * exampleElemSize t from rfl]
    rw [Nat.mul_comm n (exampleElemSize t), ← Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) hb.1)]
  · have h' : t.vectorizable ⟨false, false, false⟩ = false := by
      cases hv : t.vectorizable ⟨false, false, false⟩ with
      | true => exact absurd hv h
      | false => rfl
    rw [AbiTag.widthOf_eq_none _ _ h']
    simp [h']

/-- The ABI tag named by each type of `ExampleAbi`: *deduce-abi-t*`<T, N>` names
`fixed n` only for `0 < n ≤ 64`, the implementation-defined maximum. -/
def exampleTagOf : ExampleAbi → Option (AbiTag exampleElemBits)
  | .simd128 => some simd128Tag
  | .simd256 => some simd256Tag
  | .fixed n => if hn : 0 < n ∧ n ≤ 64 then some (fixedTag n hn.1) else none
  | .notATag => none

/-- [simd.expos.abi]/5: in the example implementation the width of
`basic_vec<T, Abi>` is the width implied by the ABI tag named by `Abi`. -/
theorem exampleTagOf_width (t : ElemTy) (a : ExampleAbi) :
    exampleVecWidth t a = (exampleTagOf a).bind (fun tag => tag.widthOf t) := by
  have hb : 0 < exampleElemSize t → 8 * 16 / exampleElemBits t = 16 / exampleElemSize t ∧
      8 * 32 / exampleElemBits t = 32 / exampleElemSize t := by
    intro hpos
    constructor
    · show 8 * 16 / (8 * exampleElemSize t) = 16 / exampleElemSize t
      exact mul_div_mul_left' 8 16 _ (by decide) hpos
    · show 8 * 32 / (8 * exampleElemSize t) = 32 / exampleElemSize t
      exact mul_div_mul_left' 8 32 _ (by decide) hpos
  cases a with
  | simd128 =>
    show (if t.vectorizable ⟨false, false, false⟩ then some (16 / exampleElemSize t) else none) = _
    rw [exampleTagOf, Option.bind_some]
    by_cases h : t.vectorizable ⟨false, false, false⟩ = true
    · rw [simd128Tag.widthOf_eq_div t h]
      simp only [h, ite_true, simd128Tag_size]
      exact congrArg some (hb (exampleElemSize_bounds t h).1).1.symm
    · have h' : t.vectorizable ⟨false, false, false⟩ = false := by
        cases hv : t.vectorizable ⟨false, false, false⟩ with
        | true => exact absurd hv h
        | false => rfl
      rw [AbiTag.widthOf_eq_none _ _ h']
      simp [h']
  | simd256 =>
    show (if t.vectorizable ⟨false, false, false⟩ then
        if t.isFloatingPoint then some (32 / exampleElemSize t) else none
      else none) = _
    rw [exampleTagOf, Option.bind_some]
    by_cases h : t.vectorizable ⟨false, false, false⟩ = true
    · by_cases hf : t.isFloatingPoint = true
      · have hs : simd256Tag.support t = true := by rw [simd256Tag_support]; simp only [hf, h, Bool.and_true]
        rw [simd256Tag.widthOf_eq_div t hs]
        simp only [h, hf, ite_true, simd256Tag_size]
        exact congrArg some (hb (exampleElemSize_bounds t h).1).2.symm
      · have hf' : t.isFloatingPoint = false := by
          cases hv : t.isFloatingPoint with
          | true => exact absurd hv hf
          | false => rfl
        rw [AbiTag.widthOf_eq_none _ _ (by rw [simd256Tag_support, hf', Bool.and_false])]
        simp [hf']
    · have h' : t.vectorizable ⟨false, false, false⟩ = false := by
        cases hv : t.vectorizable ⟨false, false, false⟩ with
        | true => exact absurd hv h
        | false => rfl
      rw [AbiTag.widthOf_eq_none _ _ (by rw [simd256Tag_support, h', Bool.false_and])]
      simp [h']
  | fixed n =>
    rw [exampleTagOf]
    by_cases hn : 0 < n ∧ n ≤ 64
    · simp only [dite_eq_left hn, Option.bind_some, fixedTag_widthOf, exampleVecWidth]
      simp [hn]
    · simp only [dite_eq_right hn, Option.bind_none, exampleVecWidth]
      by_cases h : t.vectorizable ⟨false, false, false⟩ = true
      · rw [ite_eq_left h, ite_eq_right hn]
      · rw [ite_eq_right h]
  | notATag => simp [exampleVecWidth, exampleTagOf]

/-! ### Usable tags on the target architecture -/

theorem simd128Tag_usable_sse : Usable Isa.sse simd128Tag :=
  fun _ _ => Nat.le_refl _

theorem simd256Tag_not_usable_sse : ¬ Usable Isa.sse simd256Tag := by
  intro h
  have hs : simd256Tag.support (.arith .float) = true := by
    rw [simd256Tag_support]
    decide
  have := h _ hs
  rw [simd256Tag_size] at this
  simp only [Isa.bytes] at this
  omega

theorem simd256Tag_usable_avx : Usable Isa.avx simd256Tag := fun _ _ => Nat.le_refl _

/-- [simd.expos.abi]/2, note: the instruction set limits the usable tags:
`__simd256` is usable with AVX but not with SSE, while `__simd128` is usable
with both. -/
theorem usable_sse_subset_avx {elemBits : ElemTy → Nat} (A : AbiTag elemBits)
    (h : Usable Isa.sse A) : Usable Isa.avx A := Usable.mono A (by decide) h

/-- [simd.expos.abi]/6, note: "For target architectures with ISA extensions,
compiler flags can change the type of the *native-abi*`<T>` alias": the
example implementation aliases `__simd256` for floating-point types when the
target supports AVX, and `__simd128` otherwise. -/
def exampleNativeAbi (isa : Isa) (t : ElemTy) : AbiTag exampleElemBits :=
  if (decide (32 ≤ isa.bytes) && t.isFloatingPoint) = true then simd256Tag else simd128Tag

theorem exampleNativeAbi_sse (t : ElemTy) : exampleNativeAbi Isa.sse t = simd128Tag := by
  simp [exampleNativeAbi, Isa.bytes]

theorem exampleNativeAbi_avx (t : ElemTy) (hf : t.isFloatingPoint = true) :
    exampleNativeAbi Isa.avx t = simd256Tag := by
  simp [exampleNativeAbi, Isa.bytes, hf]

/-- [simd.expos.abi]/6: `basic_vec<T, native-abi<T>>` is enabled: the native
tag is usable on every target with at least SSE. -/
theorem exampleNativeAbi_usable (isa : Isa) (h : Isa.sse.le isa = true) (t : ElemTy) :
    Usable isa (exampleNativeAbi isa t) := by
  rw [exampleNativeAbi]
  by_cases hc : (decide (32 ≤ Isa.bytes isa) && t.isFloatingPoint) = true
  · rw [ite_eq_left hc]
    have havx : Isa.avx.le isa = true := by
      cases isa <;> simp_all [Isa.le, Isa.bytes]
    exact Usable.mono simd256Tag (Isa.le_trans (by decide) havx) simd256Tag_usable_avx
  · rw [ite_eq_right hc]
    exact Usable.mono simd128Tag h simd128Tag_usable_sse

/-! ### Different binary representations of the same size -/

/-- Two translation units using tags of the same size but different binary
representations (here: lanes in reverse order) do not pass objects safely:
the receiving side decodes different lane values. -/
example : ((BinaryRep.sequential 2 8 (by decide)).reversed).decode
    ((BinaryRep.sequential 2 8 (by decide)).encode [1, 2]) = some [2, 1] := by decide

example : ((BinaryRep.sequential 2 8 (by decide)).reversed).decode
    ((BinaryRep.sequential 2 8 (by decide)).encode [1, 2]) ≠ some [1, 2] := by decide

/-- The sequential and reversed representations have the same size. -/
example : (((BinaryRep.sequential 2 8 (by decide)).reversed).encode [1, 2]).length =
    ((BinaryRep.sequential 2 8 (by decide)).encode [1, 2]).length := by decide

/-- The encoding of two 8-bit lanes: little-endian within each lane, lanes in
order. -/
example : (BinaryRep.sequential 2 8 (by decide)).encode [1, 2] =
    [true, false, false, false, false, false, false, false,
      false, true, false, false, false, false, false, false] := by decide

example : (BinaryRep.sequential 2 8 (by decide)).decode
    [true, false, false, false, false, false, false, false,
      false, true, false, false, false, false, false, false] = some [1, 2] := by decide

end CppStd.Numerics.Part07
