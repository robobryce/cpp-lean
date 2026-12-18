/-
Copyright (c) 2026 The C++ Standards Committee Formalization Contributors.
SPDX-License-Identifier: MIT

[over.best.ics.general]/2: implicit conversion sequences are concerned only
with the type, cv-qualification and value category of the argument. The other
properties of the argument–parameter pair (lifetime, storage duration,
linkage, alignment, accessibility, bit-field-ness, deletedness) are ignored, so
a sequence can be defined for a pair although the conversion is ill-formed in
the final analysis.
-/
import CppStd.Overloading.Part02.Match

namespace CppStd.Overloading.Part02

/-! # What a conversion sequence is concerned with -/

/-- The properties of an argument–parameter pair other than the type,
cv-qualification and value category of the argument ([over.best.ics.general]/2,
note). Implicit conversion sequences ignore every one of them. -/
structure OtherProperties where
  /-- Whether the argument's lifetime has ended ([basic.life]). -/
  lifetimeEnded : Bool
  /-- Storage duration of the argument ([basic.stc]). -/
  storageDuration : StorageDuration
  /-- Linkage of the argument, if it denotes an entity ([basic.link]). -/
  linkage : Linkage
  /-- Alignment of the argument, in bytes ([basic.align]). -/
  alignment : Nat
  /-- Whether the argument is accessible from the context ([class.access]). -/
  accessible : Bool
  /-- Whether the argument is a bit-field ([class.bit]). -/
  bitField : Bool
  /-- Whether the candidate function is deleted ([dcl.fct.def.delete]). -/
  deleted : Bool
  deriving DecidableEq, Repr

/-- An argument in full: its operand (type, cv-qualification and value
category) and the properties a conversion sequence ignores. -/
structure Argument where
  /-- All an implicit conversion sequence is concerned with. -/
  op : Operand
  /-- Properties ignored by implicit conversion sequences. -/
  other : OtherProperties
  deriving DecidableEq

/-- The implicit conversion sequence for converting an argument to a target:
the sequence found for its operand. `find` is the conversion-finding
procedure of [over.best.ics]/3 (a function of the operand only). -/
def Argument.sequence (find : Operand → Target → Option ICS) (a : Argument)
    (t : Target) : Option ICS := find a.op t

/-- [over.best.ics.general]/2: arguments with the same type, cv-qualification
and value category have the same implicit conversion sequences, whatever their
other properties. -/
theorem Argument.sequence_congr (find : Operand → Target → Option ICS) {a a' : Argument}
    (t : Target) (h : a.op = a'.op) : a.sequence find t = a'.sequence find t := by
  unfold Argument.sequence
  rw [h]

/-- The standard conversions of a sequence applied to an argument depend only
on its operand. -/
theorem StdConvSeq.apply_argument (I : Implementation) (h : ClassHierarchy) (s : StdConvSeq)
    (a a' : Argument) (tgt : QualType) (e : a.op = a'.op) :
    StdConvSeq.apply I h s a.op tgt = StdConvSeq.apply I h s a'.op tgt := by
  rw [e]

/-- [dcl.init.ref]/5.3.1: an lvalue reference binds directly to the
initializer expression only if that expression is an lvalue (and not a
bit-field). A sequence that binds an lvalue reference directly would bind a
bit-field argument to the reference. -/
def RefBinding.bindsLvalueDirectly (r : RefBinding) : Bool := r.direct && r.kind == .lvalue

/-- Whether a sequence ends in a direct binding of an lvalue reference, which
is ill-formed for a bit-field argument. -/
def ICS.directLvalueBinding : ICS → Bool
  | .standard s => s.ref.any RefBinding.bindsLvalueDirectly
  | .userDefined _ _ s2 => s2.ref.any RefBinding.bindsLvalueDirectly
  | .list _ i => i.directLvalueBinding
  | _ => false

/-- [over.best.ics.general]/2: whether the conversion of an argument to its
parameter is well-formed in the final analysis. A defined sequence is not
sufficient: the initialization itself can be ill-formed (a bit-field bound
directly to an lvalue reference, [dcl.init.ref]/5.3.1) and a selected function
can be deleted ([dcl.fct.def.delete]). -/
def Argument.conversionWellFormed (a : Argument) (ics : ICS) : Bool :=
  !a.other.deleted && !(a.other.bitField && ics.directLvalueBinding)

/-- The final analysis depends on the operand's sequence and on the ignored
properties bit-field-ness and deletedness only; lifetime, storage duration,
linkage, alignment and accessibility play no role in overload resolution. -/
theorem Argument.conversionWellFormed_congr {a a' : Argument} (ics : ICS)
    (hd : a.other.deleted = a'.other.deleted)
    (hb : a.other.bitField = a'.other.bitField) :
    a.conversionWellFormed ics = a'.conversionWellFormed ics := by
  unfold Argument.conversionWellFormed
  rw [hd, hb]

/-- A non-deleted candidate and a non-bit-field argument make every defined
conversion well-formed in the final analysis. -/
theorem Argument.conversionWellFormed_of_benign {a : Argument} (ics : ICS)
    (hd : a.other.deleted = false) (hb : a.other.bitField = false) :
    a.conversionWellFormed ics = true := by
  unfold Argument.conversionWellFormed
  rw [hd, hb]
  simp

/-- If the conversion is well-formed in the final analysis, the candidate is
not deleted. -/
theorem Argument.not_deleted_of_wellFormed {a : Argument} (ics : ICS)
    (h : a.conversionWellFormed ics = true) : a.other.deleted = false := by
  unfold Argument.conversionWellFormed at h
  simp at h
  exact h.1

/-! ## The note: a defined sequence whose conversion is ill-formed -/

/-- An `int` bit-field lvalue with every other property benign. -/
def exBitFields : OtherProperties :=
  { lifetimeEnded := false, storageDuration := .automatic, linkage := .none, alignment := 4,
    accessible := true, bitField := true, deleted := false }

/-- An `int` lvalue that is a bit-field. -/
def exBitField : Argument := ⟨Operand.lvalue (.unqual (.fundamental .int)), exBitFields⟩

/-- An `int` lvalue that is not a bit-field. -/
def exIntLvalue : Argument := ⟨Operand.lvalue (.unqual (.fundamental .int)), { exBitFields with bitField := false }⟩

/-- An `int` lvalue used for a deleted candidate function. -/
def exDeletedArg : Argument := ⟨Operand.lvalue (.unqual (.fundamental .int)), { exBitFields with deleted := true }⟩

/-- The sequence binding `int&` to an `int` lvalue: a direct binding with
Exact Match rank. -/
def exIntRefICS : ICS :=
  refBindingICS ClassHierarchy.empty .lvalue (.unqual (.fundamental .int)) exIntLvalue.op

/-- The sequence binding `const int&` to an `int` lvalue: a direct binding to
a more cv-qualified type. -/
def exConstIntRefICS : ICS :=
  refBindingICS ClassHierarchy.empty .lvalue (.mk CV.c (.fundamental .int)) exIntLvalue.op

/-- The Identity conversion (with an lvalue-to-rvalue transformation) of an
`int` lvalue to an `int` parameter. -/
def exIdentityICS : ICS := .standard { lt := some .lvalueToRvalue }

/-- An `int` lvalue whose lifetime has ended, with external linkage, alignment
8, inaccessible and of static storage duration: none of these properties
affects its conversion sequences. -/
def exStaleOther : OtherProperties :=
  { lifetimeEnded := true, storageDuration := .static, linkage := .external,
    alignment := 8, accessible := false, bitField := false, deleted := false }

def exStaleLvalue : Argument := ⟨exIntLvalue.op, exStaleOther⟩

/-- The conversion finder for a parameter of type `int&`. -/
def exFindIntRef : Operand → Target → Option ICS := fun o _ =>
  some (refBindingICS ClassHierarchy.empty .lvalue (.unqual (.fundamental .int)) o)

-- The same sequence is found for the bit-field and the non-bit-field lvalue:
-- the finder sees only the operand ([over.best.ics.general]/2).
#guard exBitField.sequence exFindIntRef { kind := .other } == exIntLvalue.sequence exFindIntRef { kind := .other }
-- A sequence is defined for binding `int&` to the bit-field ...
#guard exIntRefICS.directLvalueBinding
-- ... yet the conversion is ill-formed in the final analysis ([dcl.init.ref]/5.3.1).
#guard !exBitField.conversionWellFormed exIntRefICS
-- ... while it is well-formed for the non-bit-field lvalue.
#guard exIntLvalue.conversionWellFormed exIntRefICS
-- The direct binding to `const int&` is likewise a direct lvalue binding,
-- ill-formed for the bit-field; the well-formed conversion goes through a
-- temporary (an indirect binding), i.e. a sequence without a direct binding.
#guard exConstIntRefICS.directLvalueBinding
#guard !exBitField.conversionWellFormed exConstIntRefICS
#guard !exIdentityICS.directLvalueBinding
#guard exBitField.conversionWellFormed exIdentityICS
-- A deleted function's parameter: the sequence is defined for the operand ...
#guard (exDeletedArg.sequence (fun _ _ => some exIdentityICS) { kind := .other }).isSome
-- ... but the program is ill-formed if the deleted function is selected,
#guard !exDeletedArg.conversionWellFormed exIdentityICS
-- while the same sequence for a non-deleted candidate is well-formed.
#guard exIntLvalue.conversionWellFormed exIdentityICS
-- Lifetime, storage duration, linkage, alignment and accessibility do not
-- matter: an argument whose lifetime has ended has the same sequences and
-- the same final analysis as one whose lifetime has not.
#guard exStaleLvalue.conversionWellFormed exIntRefICS == true
#guard exStaleLvalue.sequence exFindIntRef { kind := .other } == exIntLvalue.sequence exFindIntRef { kind := .other }

end CppStd.Overloading.Part02
