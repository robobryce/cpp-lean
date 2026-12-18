import CppStd.Core
import CppStd.Iostreams.Part02.Bitmask
import CppStd.Iostreams.Part02.Types
import CppStd.Iostreams.Part02.IosTypes
import CppStd.Iostreams.Part02.IosBase

/-!
# [std.ios.manip]: `ios_base` manipulators ([fmtflags.manip], [adjustfield.manip],
[basefield.manip], [floatfield.manip])

Every manipulator has the signature `ios_base& f(ios_base& str)`: it applies an
effect to `str` through the state functions of [fmtflags.state] and returns
`str` — the same object, in its post-effect state. The `str` parameter is the
stream object on which every manipulator acts ([adjustfield.manip]/1,
[basefield.manip]/1, [floatfield.manip]/1). `[basefield.manip]/2`
footnote: the signature permits `str << f` through
`basic_ostream::operator<<(ios_base& (*)(ios_base&))`.
-/

namespace CppStd.Iostreams.Part02

/-- The signature `ios_base& f(ios_base& str)`: the argument object is
returned in its post-effect state, so the returned reference denotes `str`. -/
abbrev Manipulator (L : Type) := IosBase L → IosBase L

namespace Manipulator

variable {L : Type}

/-- [fmtflags.manip]/1: each function of [std.ios.manip] is a designated
addressable function ([namespace.std]): a named function in namespace `std`
whose identity is its entry in the synopsis ([ios.syn]). -/
structure DesignatedAddressable (L : Type) where
  /-- The name in namespace `std`. -/
  name : String
  /-- The function it denotes. -/
  fn : Manipulator L
  deriving Inhabited

/-- The generic "set a flag" manipulator: `str.setf(f)`; returns `str`. -/
def setfManip (f : FmtFlags) : Manipulator L := fun s => (IosBase.setf s f).2

/-- The generic "clear a flag" manipulator: `str.unsetf(f)`; returns `str`. -/
def unsetfManip (f : FmtFlags) : Manipulator L := fun s => IosBase.unsetf s f

/-- The generic "set `f` within `mask`" manipulator: `str.setf(f, mask)`;
returns `str`. -/
def setfMaskManip (f mask : FmtFlags) : Manipulator L := fun s => (IosBase.setfMask s f mask).2

/-- Every manipulator only changes `flags()`: all other members are those of
the argument (`Returns str`). -/
theorem setfManip_only_flags (f : FmtFlags) (s : IosBase L) :
    setfManip f s = { s with flags := Bitmask.union s.flags f } := rfl
theorem unsetfManip_only_flags (f : FmtFlags) (s : IosBase L) :
    unsetfManip f s = { s with flags := Bitmask.clear s.flags f } := by simp only [unsetfManip, IosBase.unsetf]
theorem setfMaskManip_only_flags (f mask : FmtFlags) (s : IosBase L) :
    setfMaskManip f mask s = { s with flags := Bitmask.setMasked s.flags f mask } := rfl

/-- The effect of a manipulator is visible in the returned object: `boolalpha(str).flags()`
has `boolalpha` set ([fmtflags.manip] `Effects`). -/
theorem setfManip_sets (f : FmtFlags) (e : FmtElem) (s : IosBase L) :
    Bitmask.mem e (setfManip f s).flags = (Bitmask.mem e s.flags || Bitmask.mem e f) :=
  IosBase.setf_effect s f e
theorem unsetfManip_clears (f : FmtFlags) (e : FmtElem) (s : IosBase L) :
    Bitmask.mem e (unsetfManip f s).flags = (Bitmask.mem e s.flags && !(Bitmask.mem e f)) := by
  simp only [unsetfManip]; exact IosBase.unsetf_effect s f e

/-- Applying a `setf` manipulator twice is the same as once (flags are a set). -/
theorem setfManip_idem (f : FmtFlags) (s : IosBase L) : setfManip f (setfManip f s) = setfManip f s := by
  simp only [setfManip_only_flags]; rw [← Bitmask.union_assoc, Bitmask.union_self]
theorem unsetfManip_idem (f : FmtFlags) (s : IosBase L) : unsetfManip f (unsetfManip f s) = unsetfManip f s := by
  simp only [unsetfManip_only_flags]; congr 1
  exact Bitmask.eq_of_mem fun x => by
    simp only [Bitmask.mem_clear]; cases Bitmask.mem x s.flags <;> cases Bitmask.mem x f <;> decide
/-- `noshowbase(showbase(str))` leaves `str` with `f` cleared. -/
theorem unsetf_after_setf (f : FmtFlags) (s : IosBase L) :
    (unsetfManip f (setfManip f s)).flags = Bitmask.clear s.flags f := by
  simp only [setfManip_only_flags, unsetfManip_only_flags]
  exact Bitmask.eq_of_mem fun x => by
    simp only [Bitmask.mem_clear, Bitmask.mem_union]
    cases Bitmask.mem x s.flags <;> cases Bitmask.mem x f <;> decide
/-- `noshowbase(str)` then `showbase(str)` sets the flag and leaves the rest. -/
theorem setf_after_unsetf (f : FmtFlags) (s : IosBase L) :
    (setfManip f (unsetfManip f s)).flags = Bitmask.union (Bitmask.clear s.flags f) f := by
  simp only [setfManip_only_flags, unsetfManip_only_flags]

end Manipulator

/-! ## [fmtflags.manip] `fmtflags` manipulators -/

namespace FmtManip

variable {L : Type}

/-- [fmtflags.manip]/2–3: `boolalpha(str)` calls `str.setf(ios_base::boolalpha)` and returns `str`. -/
def boolalpha : Manipulator L := Manipulator.setfManip FmtFlags.boolalpha
/-- [fmtflags.manip]/4–5: `noboolalpha(str)` calls `str.unsetf(ios_base::boolalpha)`. -/
def noboolalpha : Manipulator L := Manipulator.unsetfManip FmtFlags.boolalpha
/-- [fmtflags.manip]/6–7: `showbase(str)` calls `str.setf(ios_base::showbase)`. -/
def showbase : Manipulator L := Manipulator.setfManip FmtFlags.showbase
/-- [fmtflags.manip]/8–9: `noshowbase(str)` calls `str.unsetf(ios_base::showbase)`. -/
def noshowbase : Manipulator L := Manipulator.unsetfManip FmtFlags.showbase
/-- [fmtflags.manip]/10–11: `showpoint(str)` calls `str.setf(ios_base::showpoint)`. -/
def showpoint : Manipulator L := Manipulator.setfManip FmtFlags.showpoint
/-- [fmtflags.manip]/12–13: `noshowpoint(str)` calls `str.unsetf(ios_base::showpoint)`. -/
def noshowpoint : Manipulator L := Manipulator.unsetfManip FmtFlags.showpoint
/-- [fmtflags.manip]/14–15: `showpos(str)` calls `str.setf(ios_base::showpos)`. -/
def showpos : Manipulator L := Manipulator.setfManip FmtFlags.showpos
/-- [fmtflags.manip]/16–17: `noshowpos(str)` calls `str.unsetf(ios_base::showpos)`. -/
def noshowpos : Manipulator L := Manipulator.unsetfManip FmtFlags.showpos
/-- [fmtflags.manip]/18–19: `skipws(str)` calls `str.setf(ios_base::skipws)`. -/
def skipws : Manipulator L := Manipulator.setfManip FmtFlags.skipws
/-- [fmtflags.manip]/20–21: `noskipws(str)` calls `str.unsetf(ios_base::skipws)`. -/
def noskipws : Manipulator L := Manipulator.unsetfManip FmtFlags.skipws
/-- [fmtflags.manip]/22–23: `uppercase(str)` calls `str.setf(ios_base::uppercase)`. -/
def uppercase : Manipulator L := Manipulator.setfManip FmtFlags.uppercase
/-- [fmtflags.manip]/24–25: `nouppercase(str)` calls `str.unsetf(ios_base::uppercase)`. -/
def nouppercase : Manipulator L := Manipulator.unsetfManip FmtFlags.uppercase
/-- [fmtflags.manip]/26–27: `unitbuf(str)` calls `str.setf(ios_base::unitbuf)`. -/
def unitbuf : Manipulator L := Manipulator.setfManip FmtFlags.unitbuf
/-- [fmtflags.manip]/28–29: `nounitbuf(str)` calls `str.unsetf(ios_base::unitbuf)`. -/
def nounitbuf : Manipulator L := Manipulator.unsetfManip FmtFlags.unitbuf

/-- Table of the [fmtflags.manip] functions with the flag each sets or clears. -/
def fmtflagsManipulators : List (String × FmtFlags × Bool) :=
  [("boolalpha", FmtFlags.boolalpha, true), ("noboolalpha", FmtFlags.boolalpha, false),
   ("showbase", FmtFlags.showbase, true), ("noshowbase", FmtFlags.showbase, false),
   ("showpoint", FmtFlags.showpoint, true), ("noshowpoint", FmtFlags.showpoint, false),
   ("showpos", FmtFlags.showpos, true), ("noshowpos", FmtFlags.showpos, false),
   ("skipws", FmtFlags.skipws, true), ("noskipws", FmtFlags.skipws, false),
   ("uppercase", FmtFlags.uppercase, true), ("nouppercase", FmtFlags.uppercase, false),
   ("unitbuf", FmtFlags.unitbuf, true), ("nounitbuf", FmtFlags.unitbuf, false)]

#guard fmtflagsManipulators.map (fun r => r.1) ==
  ["boolalpha", "noboolalpha", "showbase", "noshowbase", "showpoint", "noshowpoint", "showpos",
   "noshowpos", "skipws", "noskipws", "uppercase", "nouppercase", "unitbuf", "nounitbuf"]

/-- Each `fmtflags` manipulator is one of the two generic shapes. -/
theorem boolalpha_def (s : IosBase L) : boolalpha s = Manipulator.setfManip FmtFlags.boolalpha s := rfl
theorem noboolalpha_def (s : IosBase L) : noboolalpha s = Manipulator.unsetfManip FmtFlags.boolalpha s := rfl
theorem showbase_def (s : IosBase L) : showbase s = Manipulator.setfManip FmtFlags.showbase s := rfl
theorem noshowbase_def (s : IosBase L) : noshowbase s = Manipulator.unsetfManip FmtFlags.showbase s := rfl
theorem showpoint_def (s : IosBase L) : showpoint s = Manipulator.setfManip FmtFlags.showpoint s := rfl
theorem noshowpoint_def (s : IosBase L) : noshowpoint s = Manipulator.unsetfManip FmtFlags.showpoint s := rfl
theorem showpos_def (s : IosBase L) : showpos s = Manipulator.setfManip FmtFlags.showpos s := rfl
theorem noshowpos_def (s : IosBase L) : noshowpos s = Manipulator.unsetfManip FmtFlags.showpos s := rfl
theorem skipws_def (s : IosBase L) : skipws s = Manipulator.setfManip FmtFlags.skipws s := rfl
theorem noskipws_def (s : IosBase L) : noskipws s = Manipulator.unsetfManip FmtFlags.skipws s := rfl
theorem uppercase_def (s : IosBase L) : uppercase s = Manipulator.setfManip FmtFlags.uppercase s := rfl
theorem nouppercase_def (s : IosBase L) : nouppercase s = Manipulator.unsetfManip FmtFlags.uppercase s := rfl
theorem unitbuf_def (s : IosBase L) : unitbuf s = Manipulator.setfManip FmtFlags.unitbuf s := rfl
theorem nounitbuf_def (s : IosBase L) : nounitbuf s = Manipulator.unsetfManip FmtFlags.unitbuf s := rfl

/-- Example ([fmtflags.manip]): `boolalpha` sets `ios_base::boolalpha` in the returned stream. -/
example (s : IosBase L) : Bitmask.mem .boolalpha (boolalpha s).flags = true := by
  simp only [boolalpha, Manipulator.setfManip_only_flags, FmtFlags.boolalpha, Bitmask.mem_singleton,
    Bitmask.mem_union]
  cases Bitmask.mem .boolalpha s.flags <;> decide
example (s : IosBase L) : Bitmask.mem .boolalpha (noboolalpha (boolalpha s)).flags = false := by
  simp only [noboolalpha, boolalpha, Manipulator.setfManip_only_flags, Manipulator.unsetfManip_only_flags,
    FmtFlags.boolalpha, Bitmask.mem_singleton, Bitmask.mem_union, Bitmask.mem_clear]
  cases Bitmask.mem .boolalpha s.flags <;> decide

end FmtManip

/-! ## [adjustfield.manip] `adjustfield` manipulators -/

namespace AdjustManip

variable {L : Type}

/-- [adjustfield.manip]/2–3: `internal(str)` calls `str.setf(ios_base::internal, ios_base::adjustfield)`. -/
def internal : Manipulator L := Manipulator.setfMaskManip FmtFlags.internal FmtFlags.adjustfield
/-- [adjustfield.manip]/4–5: `left(str)` calls `str.setf(ios_base::left, ios_base::adjustfield)`. -/
def left : Manipulator L := Manipulator.setfMaskManip FmtFlags.left FmtFlags.adjustfield
/-- [adjustfield.manip]/6–7: `right(str)` calls `str.setf(ios_base::right, ios_base::adjustfield)`. -/
def right : Manipulator L := Manipulator.setfMaskManip FmtFlags.right FmtFlags.adjustfield

/-- After any `adjustfield` manipulator exactly the chosen element of `adjustfield` is set. -/
theorem internal_adjust (s : IosBase L) : Bitmask.inter (internal s).flags FmtFlags.adjustfield = FmtFlags.internal :=
  IosBase.setfMask_mask_bits s _ _
theorem left_adjust (s : IosBase L) : Bitmask.inter (left s).flags FmtFlags.adjustfield = FmtFlags.left :=
  IosBase.setfMask_mask_bits s _ _
theorem right_adjust (s : IosBase L) : Bitmask.inter (right s).flags FmtFlags.adjustfield = FmtFlags.right :=
  IosBase.setfMask_mask_bits s _ _

/-- The last `adjustfield` manipulator wins: `left(internal(str))` has `left` and not `internal`. -/
theorem left_after_internal (s : IosBase L) :
    Bitmask.inter (left (internal s)).flags FmtFlags.adjustfield = FmtFlags.left :=
  left_adjust (internal s)
theorem right_after_left (s : IosBase L) :
    Bitmask.inter (right (left s)).flags FmtFlags.adjustfield = FmtFlags.right :=
  right_adjust (left s)

/-- All `adjustfield` manipulators leave the rest of `flags()` unchanged. -/
theorem internal_other_bits (s : IosBase L) :
    Bitmask.clear (internal s).flags FmtFlags.adjustfield = Bitmask.clear s.flags FmtFlags.adjustfield :=
  IosBase.setfMask_other_bits s _ _

/-- The three are the designated addressable functions of [adjustfield.manip]/1. -/
def adjustfieldManipulators : List (String × Manipulator L) :=
  [("internal", internal), ("left", left), ("right", right)]

end AdjustManip

/-! ## [basefield.manip] `basefield` manipulators -/

namespace BaseManip

variable {L : Type}

/-- [basefield.manip]/2–3: `dec(str)` calls `str.setf(ios_base::dec, ios_base::basefield)`;
footnote: `cout << dec` uses `operator<<(ios_base& (*)(ios_base&))`. -/
def dec : Manipulator L := Manipulator.setfMaskManip FmtFlags.dec FmtFlags.basefield
/-- [basefield.manip]/4–5: `hex(str)` calls `str.setf(ios_base::hex, ios_base::basefield)`. -/
def hex : Manipulator L := Manipulator.setfMaskManip FmtFlags.hex FmtFlags.basefield
/-- [basefield.manip]/6–7: `oct(str)` calls `str.setf(ios_base::oct, ios_base::basefield)`. -/
def oct : Manipulator L := Manipulator.setfMaskManip FmtFlags.oct FmtFlags.basefield

/-- After `dec(str)`, `dec` is set and `oct`, `hex` are not. -/
theorem dec_base (s : IosBase L) : Bitmask.inter (dec s).flags FmtFlags.basefield = FmtFlags.dec :=
  IosBase.setfMask_mask_bits s _ _
theorem hex_base (s : IosBase L) : Bitmask.inter (hex s).flags FmtFlags.basefield = FmtFlags.hex :=
  IosBase.setfMask_mask_bits s _ _
theorem oct_base (s : IosBase L) : Bitmask.inter (oct s).flags FmtFlags.basefield = FmtFlags.oct :=
  IosBase.setfMask_mask_bits s _ _

theorem dec_clears (s : IosBase L) (e : FmtElem) (h : e = .oct ∨ e = .hex) :
    Bitmask.mem e (dec s).flags = false := by
  rw [dec, Manipulator.setfMaskManip_only_flags]; exact FmtFlags.setMasked_dec_clears s.flags e h
theorem hex_clears (s : IosBase L) (e : FmtElem) (h : e = .oct ∨ e = .dec) :
    Bitmask.mem e (hex s).flags = false := by
  rcases h with h | h <;> subst h <;> rw [hex, Manipulator.setfMaskManip_only_flags, Bitmask.mem_setMasked,
    FmtFlags.mem_basefield] <;> cases Bitmask.mem _ s.flags <;> decide
theorem oct_clears (s : IosBase L) (e : FmtElem) (h : e = .dec ∨ e = .hex) :
    Bitmask.mem e (oct s).flags = false := by
  rcases h with h | h <;> subst h <;> rw [oct, Manipulator.setfMaskManip_only_flags, Bitmask.mem_setMasked,
    FmtFlags.mem_basefield] <;> cases Bitmask.mem _ s.flags <;> decide

/-- The integer base selected after each `basefield` manipulator. -/
theorem integerBase_dec (s : IosBase L) : FmtFlags.integerBase (dec s).flags = some 10 :=
  FmtFlags.integerBase_setMasked_dec s.flags
theorem integerBase_hex (s : IosBase L) : FmtFlags.integerBase (hex s).flags = some 16 :=
  FmtFlags.integerBase_setMasked_hex s.flags
theorem integerBase_oct (s : IosBase L) : FmtFlags.integerBase (oct s).flags = some 8 :=
  FmtFlags.integerBase_setMasked_oct s.flags

/-- `hex(dec(str))`: the last manipulator wins. -/
theorem hex_after_dec (s : IosBase L) : Bitmask.inter (hex (dec s)).flags FmtFlags.basefield = FmtFlags.hex :=
  hex_base (dec s)

/-- Flags outside `basefield` survive. -/
theorem dec_other_bits (s : IosBase L) :
    Bitmask.clear (dec s).flags FmtFlags.basefield = Bitmask.clear s.flags FmtFlags.basefield :=
  IosBase.setfMask_other_bits s _ _

def basefieldManipulators : List (String × Manipulator L) := [("dec", dec), ("hex", hex), ("oct", oct)]

end BaseManip

/-! ## [floatfield.manip] `floatfield` manipulators -/

namespace FloatManip

variable {L : Type}

/-- [floatfield.manip]/2–3: `fixed(str)` calls `str.setf(ios_base::fixed, ios_base::floatfield)`. -/
def fixed : Manipulator L := Manipulator.setfMaskManip FmtFlags.fixed FmtFlags.floatfield
/-- [floatfield.manip]/4–5: `scientific(str)` calls `str.setf(ios_base::scientific, ios_base::floatfield)`. -/
def scientific : Manipulator L := Manipulator.setfMaskManip FmtFlags.scientific FmtFlags.floatfield
/-- [floatfield.manip]/6–7: `hexfloat(str)` calls
`str.setf(ios_base::fixed | ios_base::scientific, ios_base::floatfield)`. -/
def hexfloat : Manipulator L :=
  Manipulator.setfMaskManip (Bitmask.union FmtFlags.fixed FmtFlags.scientific) FmtFlags.floatfield
/-- [floatfield.manip]/9–10: `defaultfloat(str)` calls `str.unsetf(ios_base::floatfield)`. -/
def defaultfloat : Manipulator L := Manipulator.unsetfManip FmtFlags.floatfield

theorem fixed_float (s : IosBase L) : Bitmask.inter (fixed s).flags FmtFlags.floatfield = FmtFlags.fixed :=
  IosBase.setfMask_mask_bits s _ _
theorem scientific_float (s : IosBase L) :
    Bitmask.inter (scientific s).flags FmtFlags.floatfield = FmtFlags.scientific :=
  IosBase.setfMask_mask_bits s _ _
theorem hexfloat_float (s : IosBase L) :
    Bitmask.inter (hexfloat s).flags FmtFlags.floatfield = Bitmask.union FmtFlags.fixed FmtFlags.scientific :=
  IosBase.setfMask_mask_bits s _ _
theorem defaultfloat_float (s : IosBase L) : Bitmask.inter (defaultfloat s).flags FmtFlags.floatfield = Bitmask.empty :=
  IosBase.unsetf_clears s _

/-- [floatfield.manip]/8 note: `ios_base::hex` cannot specify a hexadecimal floating-point
format because it is not part of `floatfield`: `hexfloat` sets `fixed | scientific`, and
`hex` is not set by any `floatfield` manipulator. -/
theorem hexfloat_not_hex (s : IosBase L) : Bitmask.mem .hex (hexfloat s).flags = Bitmask.mem .hex s.flags := by
  simp only [hexfloat, Manipulator.setfMaskManip_only_flags, Bitmask.mem_setMasked, FmtFlags.mem_floatfield,
    FmtFlags.fixed, FmtFlags.scientific, Bitmask.mem_singleton, Bitmask.mem_union]
  cases Bitmask.mem .hex s.flags <;> decide
theorem fixed_not_hex (s : IosBase L) : Bitmask.mem .hex (fixed s).flags = Bitmask.mem .hex s.flags := by
  simp only [fixed, Manipulator.setfMaskManip_only_flags, Bitmask.mem_setMasked, FmtFlags.mem_floatfield,
    FmtFlags.fixed, FmtFlags.scientific, Bitmask.mem_singleton]
  cases Bitmask.mem .hex s.flags <;> decide
theorem scientific_not_hex (s : IosBase L) : Bitmask.mem .hex (scientific s).flags = Bitmask.mem .hex s.flags := by
  simp only [scientific, Manipulator.setfMaskManip_only_flags, Bitmask.mem_setMasked, FmtFlags.mem_floatfield,
    FmtFlags.hex, FmtFlags.fixed, FmtFlags.scientific, Bitmask.mem_singleton]
  cases Bitmask.mem .hex s.flags <;> decide

/-- `defaultfloat` after `fixed`: no floatfield flag is set. -/
theorem defaultfloat_after_fixed (s : IosBase L) :
    Bitmask.inter (defaultfloat (fixed s)).flags FmtFlags.floatfield = Bitmask.empty :=
  defaultfloat_float (fixed s)

def floatfieldManipulators : List (String × Manipulator L) :=
  [("fixed", fixed), ("scientific", scientific), ("hexfloat", hexfloat), ("defaultfloat", defaultfloat)]

end FloatManip

end CppStd.Iostreams.Part02
