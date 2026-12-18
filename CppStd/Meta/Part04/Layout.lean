import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext
import CppStd.Meta.Part04.AccessQueries
import CppStd.Meta.Part04.MemberQueries

/-!
# [meta.reflection.layout] Reflection layout queries
-/

namespace CppStd.Meta.Part04

open Info

/-- `struct member_offset` ([meta.reflection.layout]/1): an offset in bytes and
bits. The defaulted `operator<=>` is the lexicographic comparison of `bytes`
then `bits`. -/
structure MemberOffset where
  bytes : Int
  bits : Int
  deriving Repr, DecidableEq

/-- `ptrdiff_t member_offset::total_bits() const` returns
`bytes * CHAR_BIT + bits`. -/
def MemberOffset.totalBits (m : Model) (o : MemberOffset) : Int :=
  o.bytes * m.charBit + o.bits

/-- The defaulted `operator<=>`: compare `bytes`, then `bits`. -/
instance : Ord MemberOffset :=
  ⟨fun a b =>
    match compare a.bytes b.bytes with
    | .lt => .lt
    | .eq => compare a.bits b.bits
    | .gt => .gt⟩

/-- `compare` on `Int` is `lt`, `eq` or `gt` according to the usual order. -/
theorem Int.compare_def (a b : Int) :
    compare a b = (if a < b then .lt else if a = b then .eq else .gt) := by
  with_unfolding_all rfl

theorem Int.compareOfLessAndEq_eq (a b : Int) : compareOfLessAndEq a b = compare a b := by
  with_unfolding_all rfl

theorem Int.compare_eq_lt_iff (a b : Int) : compare a b = .lt ↔ a < b := by
  rw [← Int.compareOfLessAndEq_eq]; exact compareOfLessAndEq_eq_lt (x := a) (y := b)

theorem Int.compare_eq_eq_iff (a b : Int) : compare a b = .eq ↔ a = b := by
  rw [Int.compare_def]
  split
  · next h => exact ⟨fun hc => absurd hc (by simp), fun hc => absurd hc (Int.ne_of_lt h)⟩
  · split
    · next h => exact ⟨fun _ => h, fun _ => rfl⟩
    · next h => simp [h]

theorem Int.compare_eq_gt_iff (a b : Int) : compare a b = .gt ↔ b < a := by
  rw [Int.compare_def]
  split
  · next h => exact ⟨fun hc => absurd hc (by simp), fun hc => absurd hc (Int.not_lt.mpr (Int.le_of_lt h))⟩
  · split
    · next h₁ h₂ =>
        exact ⟨fun hc => absurd hc (by simp),
          fun hc => by rw [h₂] at hc; exact absurd hc (Int.lt_irrefl b)⟩
    · next h₁ h₂ =>
        have hlt : b < a := by omega
        exact ⟨fun _ => hlt, fun _ => rfl⟩

/-- The defaulted `operator<=>` compares `bytes`, then `bits`. -/
theorem MemberOffset.compare_def (a b : MemberOffset) :
    compare a b = (if a.bytes < b.bytes then .lt
      else if a.bytes = b.bytes then compare a.bits b.bits else .gt) := by
  simp only [compare, Ord.compare]
  rw [Int.compareOfLessAndEq_eq]
  cases h : compare a.bytes b.bytes with
  | lt => rw [Int.compare_eq_lt_iff] at h; simp [h]
  | eq => rw [Int.compare_eq_eq_iff] at h; simp [h]
  | gt =>
      rw [Int.compare_eq_gt_iff] at h
      rw [if_neg (Int.not_lt.mpr (Int.le_of_lt h)), if_neg (fun e => absurd e.symm (Int.ne_of_lt h))]

/-- The defaulted `operator<`. -/
instance : LT MemberOffset := ⟨fun a b => compare a b = .lt⟩

/-- `compare a b` is `less` iff `a < b`; i.e. iff `a.bytes < b.bytes`, or
the byte offsets are equal and `a.bits < b.bits`. -/
theorem MemberOffset.compare_lt_iff (a b : MemberOffset) :
    compare a b = .lt ↔ a.bytes < b.bytes ∨ (a.bytes = b.bytes ∧ a.bits < b.bits) := by
  simp only [compare_def]
  split
  · next h => exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
  · next h₁ =>
      split
      · next h₂ =>
          rw [Int.compare_eq_lt_iff]
          refine ⟨fun h => Or.inr ⟨h₂, h⟩, ?_⟩
          rintro (h | ⟨_, h⟩)
          · exact (h₁ h).elim
          · exact h
      · next h₂ =>
          constructor
          · intro hc; exact absurd hc (by simp)
          · rintro (h | ⟨h, _⟩)
            · exact (h₁ h).elim
            · exact (h₂ h).elim

/-- `compare a b` is `equal` iff both components are equal. -/
theorem MemberOffset.compare_eq_iff (a b : MemberOffset) :
    compare a b = .eq ↔ a.bytes = b.bytes ∧ a.bits = b.bits := by
  simp only [compare_def]
  split
  · next hlt =>
      constructor
      · intro hc; exact absurd hc (by simp)
      · rintro ⟨hbe, _⟩
        rw [← hbe] at hlt
        exact absurd hlt (Int.lt_irrefl _)
  · next h₁ =>
      split
      · next h₂ =>
          rw [Int.compare_eq_eq_iff]
          exact ⟨fun h => ⟨h₂, h⟩, fun ⟨_, h⟩ => h⟩
      · next h₂ =>
          constructor
          · intro hc; exact absurd hc (by simp)
          · rintro ⟨h, _⟩; exact (h₂ h).elim

/-- [meta.reflection.layout]/3: `offset_of(r)` throws unless `r` represents a
non-static data member, an unnamed bit-field, or a direct base class
relationship $(D,B)$ for which $B$ is not a virtual base class or $D$ is not
an abstract class. -/
def offsetOfThrows (m : Model) (r : Info) : Bool :=
  match r.dealias.construct with
  | .nonstaticDataMember _ _ _ | .unnamedBitField _ _ => false
  | .directBaseClassRelationship D b =>
      match b.ty with
      | .class_ B =>
          (m.baseSpecs D).any (fun s => s.base.ty = .class_ B && s.virtual) &&
            m.isAbstract D
      | _ => true
  | _ => true

/-- `consteval member_offset offset_of(info r);`: `{V / CHAR_BIT, V % CHAR_BIT}`
where `V` is the offset in bits supplied by the model. -/
def offsetOf (m : Model) (r : Info) : MetaResult MemberOffset :=
  MetaResult.guard (offsetOfThrows m r = false)
    (match m.offsetBits r with
    | some V => ⟨V / m.charBit, V % m.charBit⟩
    | none => ⟨0, 0⟩)

theorem offsetOf_ok (m : Model) (r : Info) (V : Int) (h : offsetOfThrows m r = false)
    (hV : m.offsetBits r = some V) :
    offsetOf m r = .ok ⟨V / m.charBit, V % m.charBit⟩ := by
  simp [offsetOf, h, hV, MetaResult.guard_true]

theorem offsetOf_throws (m : Model) (r : Info) (h : offsetOfThrows m r = true) :
    offsetOf m r = .throwsMetaException := by
  simp [offsetOf, h, MetaResult.guard_false]

/-- `sizeof(T)` for a possibly reference type `T`: for a reference type
`size_of(add_pointer(^^T))`, i.e. the size of a pointer. -/
def sizeofQual (m : Model) (q : QualType) : Nat :=
  match q.ty with
  | .reference _ t => m.sizeof (.pointer t)
  | t => m.sizeof t

/-- [meta.reflection.layout]/5: the Throws conditions of `size_of(r)`. -/
def sizeOfThrows (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  match (dealias r).construct with
  | .type _ => !m.isCompleteType ec (dealias r)
  | .object _ _ _ | .value _ _ => false
  | .variable _ _ ty => ty.ty.isReference
  | .nonstaticDataMember _ _ (.mk _ _ _ w _ _) => w.isSome
  | .directBaseClassRelationship _ _ => false
  | .dataMemberDescription (.mk _ _ _ w _ _) => w.isSome
  | _ => true

/-- [meta.reflection.layout]/4: the result of `size_of(r)`. -/
def sizeOfBody (m : Model) (r : Info) : Nat :=
  match r.construct with
  | .nonstaticDataMember _ _ (.mk ty _ _ _ _ _) | .dataMemberDescription (.mk ty _ _ _ _ _) =>
      sizeofQual m ty
  | _ =>
    match (dealias r).construct with
    | .type ty => sizeofQual m ty
    | _ => match qualTypeOf r with
      | some q => sizeofQual m q
      | none => 0

/-- `consteval size_t size_of(info r);` -/
def sizeOf (m : Model) (ec : EvalContext) (r : Info) : MetaResult Nat :=
  MetaResult.guard (sizeOfThrows m ec r = false) (sizeOfBody m r)

theorem sizeOf_ok (m : Model) (ec : EvalContext) (r : Info) (h : sizeOfThrows m ec r = false) :
    sizeOf m ec r = .ok (sizeOfBody m r) := by
  simp [sizeOf, h, MetaResult.guard_true]

theorem sizeOf_throws (m : Model) (ec : EvalContext) (r : Info) (h : sizeOfThrows m ec r = true) :
    sizeOf m ec r = .throwsMetaException := by
  simp [sizeOf, h, MetaResult.guard_false]

/-- [meta.reflection.layout]/7: the Throws conditions of `alignment_of(r)`. -/
def alignmentOfThrows (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  match (dealias r).construct with
  | .type _ => !m.isCompleteType ec (dealias r)
  | .object _ _ _ => false
  | .value _ _ => true
  | .variable _ _ ty => ty.ty.isReference
  | .nonstaticDataMember _ _ (.mk _ _ _ w _ _) => w.isSome
  | .directBaseClassRelationship _ _ => false
  | .dataMemberDescription (.mk _ _ _ w _ _) => w.isSome
  | _ => true

/-- [meta.reflection.layout]/6: the result of `alignment_of(r)`. -/
def alignmentOfBody (m : Model) (r : Info) : Nat :=
  match (dealias r).construct with
  | .type ty =>
      match ty.ty with
      | .reference _ t => m.alignof (.pointer t)
      | t => m.alignof t
  | _ =>
    match r.construct with
    | .object id _ _ | .variable id _ _ => m.entityAlignment id
    | .directBaseClassRelationship _ _ => match qualTypeOf r with
      | some q => m.alignof q.ty
      | none => 0
    | .nonstaticDataMember _ _ _ => m.dataMemberAlignment r.construct
    | .dataMemberDescription (.mk ty _ a _ _ _) =>
        match a with
        | some A => A.toNat
        | none => m.alignof ty.ty
    | _ => 0

/-- `consteval size_t alignment_of(info r);` -/
def alignmentOf (m : Model) (ec : EvalContext) (r : Info) : MetaResult Nat :=
  MetaResult.guard (alignmentOfThrows m ec r = false) (alignmentOfBody m r)

theorem alignmentOf_ok (m : Model) (ec : EvalContext) (r : Info)
    (h : alignmentOfThrows m ec r = false) : alignmentOf m ec r = .ok (alignmentOfBody m r) := by
  simp [alignmentOf, h, MetaResult.guard_true]

theorem alignmentOf_throws (m : Model) (ec : EvalContext) (r : Info)
    (h : alignmentOfThrows m ec r = true) : alignmentOf m ec r = .throwsMetaException := by
  simp [alignmentOf, h, MetaResult.guard_false]

/-- The `A` component of a data member description, or `alignment_of(^^T)`. -/
theorem alignmentOfBody_dataMemberDescription (m : Model) (ty : QualType) (N : Option Identifier)
    (A : Option Int) (W : Option Int) (nua : Bool) (ann : InfoList) :
    alignmentOfBody m ⟨.dataMemberDescription (.mk ty N A W nua ann)⟩ =
      match A with
      | some A => A.toNat
      | none => m.alignof ty.ty := by
  cases A <;> (simp only [alignmentOfBody, Info.dealias]; rfl)

/-- [meta.reflection.layout]/9: the Throws conditions of `bit_size_of(r)`. -/
def bitSizeOfThrows (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  match (dealias r).construct with
  | .type _ => !m.isCompleteType ec (dealias r)
  | .object _ _ _ | .value _ _ => false
  | .variable _ _ ty => ty.ty.isReference
  | .nonstaticDataMember _ _ _ | .unnamedBitField _ _ => false
  | .directBaseClassRelationship _ _ => false
  | .dataMemberDescription _ => false
  | _ => true

/-- The width of a bit-field reflection, if any. -/
def bitFieldWidth (r : Info) : Option Int :=
  match r.construct with
  | .nonstaticDataMember _ _ (.mk _ _ _ w _ _) | .unnamedBitField _ (.mk _ _ _ w _ _)
  | .dataMemberDescription (.mk _ _ _ w _ _) => w
  | _ => none

/-- `consteval size_t bit_size_of(info r);`: `W` for a bit-field, otherwise
`CHAR_BIT * size_of(r)`. -/
def bitSizeOf (m : Model) (ec : EvalContext) (r : Info) : MetaResult Nat :=
  match bitFieldWidth r with
  | some W => MetaResult.guard (bitSizeOfThrows m ec r = false) W.toNat
  | none => MetaResult.map (fun s => m.charBit * s) (sizeOf m ec r)

theorem bitSizeOf_width (m : Model) (ec : EvalContext) (r : Info) (W : Int)
    (hW : bitFieldWidth r = some W) (h : bitSizeOfThrows m ec r = false) :
    bitSizeOf m ec r = .ok W.toNat := by
  simp [bitSizeOf, hW, h, MetaResult.guard_true]

theorem bitSizeOf_size (m : Model) (ec : EvalContext) (r : Info)
    (hW : bitFieldWidth r = none) (h : sizeOfThrows m ec r = false) :
    bitSizeOf m ec r = .ok (m.charBit * sizeOfBody m r) := by
  simp [bitSizeOf, hW, sizeOf_ok m ec r h, MetaResult.map]

/-! ## The example of [meta.reflection.layout]/2 -/

namespace LayoutExample

/- A model with `CHAR_BIT == 8` in which the member `m` has offset 22 bits. -/
def model : Model :=
  { (default : Model) with offsetBits := fun _ => some 22 }

/- `offset_of(^^m)` is `{2, 6}` when `m` has offset 22 bits. -/
#guard offsetOf model ⟨.nonstaticDataMember "m" ⟨1⟩ (.mk (.unqual (.fundamental .int)) none none none false .nil)⟩ == .ok ⟨2, 6⟩

/- `total_bits()` recovers the offset in bits. -/
#guard (offsetOf model ⟨.nonstaticDataMember "m" ⟨1⟩ (.mk (.unqual (.fundamental .int)) none none none false .nil)⟩).map (MemberOffset.totalBits model) == .ok 22

/- `offset_of` of a type reflection throws. -/
#guard offsetOf model ⟨.type (.unqual (.fundamental .int))⟩ == .throwsMetaException

end LayoutExample

end CppStd.Meta.Part04
