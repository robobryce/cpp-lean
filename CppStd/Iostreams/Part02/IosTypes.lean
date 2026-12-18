import CppStd.Core
import CppStd.Iostreams.Part02.Bitmask
import CppStd.Iostreams.Part02.Types

/-!
# [ios.fmtflags], [ios.iostate], [ios.openmode], [ios.seekdir]: the member types of `ios_base`
-/

namespace CppStd.Iostreams.Part02

/-! ## [ios.fmtflags] Type `ios_base::fmtflags` -/

/-- The elements of the bitmask type `fmtflags` ([ios.fmtflags]/1–2): the fifteen
flags of Table [ios.fmtflags]; `fmtflags` is a bitmask type ([bitmask.types])
and setting an element has the effect of its row (see `FmtEffect`). -/
inductive FmtElem where
  | boolalpha | dec | fixed | hex | internal | left | oct | right | scientific
  | showbase | showpoint | showpos | skipws | unitbuf | uppercase
  deriving Repr, DecidableEq, Inhabited

instance : BitmaskElems FmtElem where
  bit := fun e => match e with
    | .boolalpha => 0 | .dec => 1 | .fixed => 2 | .hex => 3 | .internal => 4 | .left => 5 | .oct => 6
    | .right => 7 | .scientific => 8 | .showbase => 9 | .showpoint => 10 | .showpos => 11
    | .skipws => 12 | .unitbuf => 13 | .uppercase => 14
  bit_inj := by intro x y h; cases x <;> cases y <;> simp at h ⊢

/-- [ios.base.general]: `using fmtflags = T1`, a bitmask type. -/
abbrev FmtFlags := Bitmask FmtElem

namespace FmtFlags
/-- The fifteen flag constants of the synopsis. -/
def boolalpha : FmtFlags := Bitmask.singleton .boolalpha
def dec : FmtFlags := Bitmask.singleton .dec
def fixed : FmtFlags := Bitmask.singleton .fixed
def hex : FmtFlags := Bitmask.singleton .hex
def internal : FmtFlags := Bitmask.singleton .internal
def left : FmtFlags := Bitmask.singleton .left
def oct : FmtFlags := Bitmask.singleton .oct
def right : FmtFlags := Bitmask.singleton .right
def scientific : FmtFlags := Bitmask.singleton .scientific
def showbase : FmtFlags := Bitmask.singleton .showbase
def showpoint : FmtFlags := Bitmask.singleton .showpoint
def showpos : FmtFlags := Bitmask.singleton .showpos
def skipws : FmtFlags := Bitmask.singleton .skipws
def unitbuf : FmtFlags := Bitmask.singleton .unitbuf
def uppercase : FmtFlags := Bitmask.singleton .uppercase

/-- Table [ios.fmtflags.const]: `adjustfield` has the allowable value
`left | right | internal`. -/
def adjustfield : FmtFlags := Bitmask.union (Bitmask.union left right) internal
/-- Table [ios.fmtflags.const]: `basefield` has the allowable value `dec | oct | hex`. -/
def basefield : FmtFlags := Bitmask.union (Bitmask.union dec oct) hex
/-- Table [ios.fmtflags.const]: `floatfield` has the allowable value `scientific | fixed`. -/
def floatfield : FmtFlags := Bitmask.union scientific fixed

/-- `dec`, `oct` and `hex` are pairwise distinct, so a basefield value names
at most one integer base. -/
theorem dec_ne_hex : dec ≠ hex := by decide
theorem dec_ne_oct : dec ≠ oct := by decide
theorem oct_ne_hex : oct ≠ hex := by decide

/-- Elements of `adjustfield`. -/
theorem mem_adjustfield (e : FmtElem) : Bitmask.mem e adjustfield = (decide (e = .left || e = .right || e = .internal)) := by
  simp [adjustfield, Bitmask.mem_union, Bitmask.mem_singleton]; cases e <;> decide
theorem mem_basefield (e : FmtElem) : Bitmask.mem e basefield = (decide (e = .dec || e = .oct || e = .hex)) := by
  simp [basefield, Bitmask.mem_union, Bitmask.mem_singleton]; cases e <;> decide
theorem mem_floatfield (e : FmtElem) : Bitmask.mem e floatfield = (decide (e = .scientific || e = .fixed)) := by
  simp [floatfield, Bitmask.mem_union, Bitmask.mem_singleton]; cases e <;> decide

/-- The three composite constants are pairwise disjoint. -/
theorem adjustfield_inter_basefield : Bitmask.inter adjustfield basefield = Bitmask.empty := by
  refine Bitmask.eq_of_mem fun x => ?_; simp only [Bitmask.mem_inter, mem_adjustfield, mem_basefield]
  cases x <;> decide
theorem adjustfield_inter_floatfield : Bitmask.inter adjustfield floatfield = Bitmask.empty := by
  refine Bitmask.eq_of_mem fun x => ?_; simp only [Bitmask.mem_inter, mem_adjustfield, mem_floatfield]
  cases x <;> decide
theorem basefield_inter_floatfield : Bitmask.inter basefield floatfield = Bitmask.empty := by
  refine Bitmask.eq_of_mem fun x => ?_; simp only [Bitmask.mem_inter, mem_basefield, mem_floatfield]
  cases x <;> decide

/-- [floatfield.manip]/4 note: `ios_base::hex` is not part of `floatfield`
(Table [ios.fmtflags.const]), so it cannot specify a hexadecimal floating-point
format. -/
theorem hex_not_in_floatfield : Bitmask.mem .hex floatfield = false := by decide

/-- The integer base selected by the flags: the unique one of `dec`, `oct`,
`hex` that is set if exactly one is ([ios.fmtflags] "converts integer input or
generates integer output in decimal/hexadecimal/octal base"). -/
def integerBase (f : FmtFlags) : Option Nat :=
  if Bitmask.mem .dec f then some 10
  else if Bitmask.mem .oct f then some 8
  else if Bitmask.mem .hex f then some 16
  else none

/-- Setting `dec` in `basefield` (the `dec` manipulator) selects base 10. -/
theorem integerBase_setMasked_dec (f : FmtFlags) :
    integerBase (Bitmask.setMasked f dec basefield) = some 10 := by
  simp only [integerBase, Bitmask.mem_setMasked, mem_basefield, Bitmask.mem_singleton]
  cases Bitmask.mem .dec f <;> cases Bitmask.mem .oct f <;> cases Bitmask.mem .hex f <;> decide
theorem integerBase_setMasked_hex (f : FmtFlags) :
    integerBase (Bitmask.setMasked f hex basefield) = some 16 := by
  simp only [integerBase, Bitmask.mem_setMasked, mem_basefield, Bitmask.mem_singleton]
  cases Bitmask.mem .dec f <;> cases Bitmask.mem .oct f <;> cases Bitmask.mem .hex f <;> decide
theorem integerBase_setMasked_oct (f : FmtFlags) :
    integerBase (Bitmask.setMasked f oct basefield) = some 8 := by
  simp only [integerBase, Bitmask.mem_setMasked, mem_basefield, Bitmask.mem_singleton]
  cases Bitmask.mem .dec f <;> cases Bitmask.mem .oct f <;> cases Bitmask.mem .hex f <;> decide

/-- After setting `dec` in `basefield`, neither `oct` nor `hex` is set. -/
theorem setMasked_dec_clears (f : FmtFlags) (e : FmtElem) (h : e = .oct ∨ e = .hex) :
    Bitmask.mem e (Bitmask.setMasked f dec basefield) = false := by
  rcases h with h | h <;> subst h <;>
    rw [Bitmask.mem_setMasked, mem_basefield] <;> cases Bitmask.mem _ f <;> decide

/-- Where fill characters are added. -/
inductive FillPosition where
  | atInternalPoint | onTheRight | onTheLeft
  deriving Repr, DecidableEq

/-- The kind of effect a `fmtflags` element has ([ios.fmtflags], Table [ios.fmtflags]). -/
inductive FmtEffect where
  /-- `boolalpha`: insert and extract `bool` in alphabetic format. -/
  | boolAlphabetic
  /-- `dec`, `hex`, `oct`: integer input/output in the given base. -/
  | integerBase (base : Nat)
  /-- `fixed`, `scientific`: floating-point output notation. -/
  | floatNotation (fmt : Nat)
  /-- `internal`, `left`, `right`: fill placement. -/
  | fill (position : FillPosition)
  /-- `showbase`: prefix indicating the numeric base of generated integer output. -/
  | showBase
  /-- `showpoint`: decimal-point character unconditionally in floating-point output. -/
  | showPoint
  /-- `showpos`: `+` sign in non-negative generated numeric output. -/
  | showPos
  /-- `skipws`: skip leading whitespace before certain input operations. -/
  | skipWhitespace
  /-- `unitbuf`: flush output after each output operation. -/
  | flushEach
  /-- `uppercase`: replace certain lowercase letters by uppercase in output. -/
  | uppercase
  deriving Repr, DecidableEq

/-- Table [ios.fmtflags]: the effect of each element. -/
def fmtflagsEffects : List (FmtElem × FmtEffect) :=
  [(.boolalpha, .boolAlphabetic), (.dec, .integerBase 10), (.fixed, .floatNotation 0),
   (.hex, .integerBase 16), (.internal, .fill .atInternalPoint), (.left, .fill .onTheRight),
   (.oct, .integerBase 8), (.right, .fill .onTheLeft), (.scientific, .floatNotation 1),
   (.showbase, .showBase), (.showpoint, .showPoint), (.showpos, .showPos),
   (.skipws, .skipWhitespace), (.unitbuf, .flushEach), (.uppercase, .uppercase)]

/-- Every element appears in the table exactly once. -/
def allFmtElems : List FmtElem :=
  [.boolalpha, .dec, .fixed, .hex, .internal, .left, .oct, .right, .scientific, .showbase,
   .showpoint, .showpos, .skipws, .unitbuf, .uppercase]

#guard fmtflagsEffects.map Prod.fst == allFmtElems
#guard allFmtElems.eraseDups == allFmtElems

/-- The effect of an element, as given by the table. -/
def effect (e : FmtElem) : FmtEffect :=
  match e with
  | .boolalpha => .boolAlphabetic | .dec => .integerBase 10 | .fixed => .floatNotation 0
  | .hex => .integerBase 16 | .internal => .fill .atInternalPoint | .left => .fill .onTheRight
  | .oct => .integerBase 8 | .right => .fill .onTheLeft | .scientific => .floatNotation 1
  | .showbase => .showBase | .showpoint => .showPoint | .showpos => .showPos
  | .skipws => .skipWhitespace | .unitbuf => .flushEach | .uppercase => .uppercase

theorem effect_mem_table (e : FmtElem) : (e, effect e) ∈ fmtflagsEffects := by
  cases e <;> decide
theorem table_effect (e : FmtElem) (eff : FmtEffect) (h : (e, eff) ∈ fmtflagsEffects) :
    eff = effect e := by
  cases e <;> simp [fmtflagsEffects, effect] at h <;> exact h

/-- Table [ios.fmtflags.const]: constants with allowable values. -/
def fmtflagsConstants : List (String × FmtFlags) :=
  [("adjustfield", adjustfield), ("basefield", basefield), ("floatfield", floatfield)]

#guard fmtflagsConstants.map Prod.fst == ["adjustfield", "basefield", "floatfield"]
#guard fmtflagsConstants.lookup "adjustfield" == some (Bitmask.union (Bitmask.union FmtFlags.left FmtFlags.right) FmtFlags.internal)
#guard fmtflagsConstants.lookup "basefield" == some (Bitmask.union (Bitmask.union FmtFlags.dec FmtFlags.oct) FmtFlags.hex)
#guard fmtflagsConstants.lookup "floatfield" == some (Bitmask.union FmtFlags.scientific FmtFlags.fixed)

/-- The default flags of `basic_ios::init`: `skipws | dec` ([basic.ios.cons]
Table [basic.ios.cons]). -/
def initFlags : FmtFlags := Bitmask.union skipws dec

end FmtFlags

/-! ## [ios.iostate] Type `ios_base::iostate` -/

/-- The elements of the bitmask type `iostate` ([ios.iostate]/1, Table [ios.iostate]). -/
inductive IostateElem where
  /-- Indicates a loss of integrity in an input or output sequence. -/
  | badbit
  /-- Indicates that an input operation reached the end of an input sequence. -/
  | eofbit
  /-- Indicates that an input operation failed to read the expected characters,
  or that an output operation failed to generate the desired characters. -/
  | failbit
  deriving Repr, DecidableEq, Inhabited

instance : BitmaskElems IostateElem where
  bit := fun e => match e with | .badbit => 0 | .eofbit => 1 | .failbit => 2
  bit_inj := by intro x y h; cases x <;> cases y <;> simp at h ⊢

/-- [ios.base.general]: `using iostate = T2`, a bitmask type. -/
abbrev Iostate := Bitmask IostateElem

namespace Iostate
/-- `ios_base::badbit`. -/
def badbit : Iostate := Bitmask.singleton .badbit
/-- `ios_base::eofbit`. -/
def eofbit : Iostate := Bitmask.singleton .eofbit
/-- `ios_base::failbit`. -/
def failbit : Iostate := Bitmask.singleton .failbit
/-- [ios.iostate]/2: `goodbit` is the value zero. -/
def goodbit : Iostate := Bitmask.empty

theorem goodbit_is_zero : goodbit = Bitmask.empty := rfl
theorem goodbit_isZero : Bitmask.isZero goodbit = true := rfl

/-- The three elements are distinct. -/
theorem badbit_ne_eofbit : badbit ≠ eofbit := by decide
theorem badbit_ne_failbit : badbit ≠ failbit := by decide
theorem eofbit_ne_failbit : eofbit ≠ failbit := by decide

/-- `rdstate() == 0` ([iostate.flags] `good()`) is `rdstate() == goodbit`. -/
theorem eq_zero_iff_eq_goodbit (s : Iostate) : Bitmask.isZero s = true ↔ s = goodbit :=
  Bitmask.isZero_iff s

/-- Table [ios.iostate]: the effect of each element. -/
def iostateEffects : List (IostateElem × String) :=
  [(.badbit, "indicates a loss of integrity in an input or output sequence"),
   (.eofbit, "indicates that an input operation reached the end of an input sequence"),
   (.failbit, "indicates that an input operation failed to read the expected characters, or that an output operation failed to generate the desired characters")]

#guard iostateEffects.map Prod.fst == [.badbit, .eofbit, .failbit]

/-- The circumstances an `iostate` element indicates. -/
inductive IostateEffect where
  /-- `badbit`: loss of integrity in an input or output sequence (such as an
  irrecoverable read error from a file). -/
  | lossOfIntegrity
  /-- `eofbit`: an input operation reached the end of an input sequence. -/
  | endOfInput
  /-- `failbit`: an input operation failed to read the expected characters, or
  an output operation failed to generate the desired characters. -/
  | failedOperation
  deriving Repr, DecidableEq

def effect : IostateElem → IostateEffect
  | .badbit => .lossOfIntegrity | .eofbit => .endOfInput | .failbit => .failedOperation

end Iostate

/-! ## [ios.openmode] Type `ios_base::openmode` -/

/-- The elements of the bitmask type `openmode` ([ios.openmode]/1, Table [ios.openmode]). -/
inductive OpenmodeElem where
  | app | ate | binary | in_ | noreplace | out | trunc
  deriving Repr, DecidableEq, Inhabited

instance : BitmaskElems OpenmodeElem where
  bit := fun e => match e with
    | .app => 0 | .ate => 1 | .binary => 2 | .in_ => 3 | .noreplace => 4 | .out => 5 | .trunc => 6
  bit_inj := by intro x y h; cases x <;> cases y <;> simp at h ⊢

/-- [ios.base.general]: `using openmode = T3`, a bitmask type. -/
abbrev Openmode := Bitmask OpenmodeElem

namespace Openmode
/-- `ios_base::app`. -/
def app : Openmode := Bitmask.singleton .app
/-- `ios_base::ate`. -/
def ate : Openmode := Bitmask.singleton .ate
/-- `ios_base::binary`. -/
def binary : Openmode := Bitmask.singleton .binary
/-- `ios_base::in`. -/
def in_ : Openmode := Bitmask.singleton .in_
/-- `ios_base::noreplace`. -/
def noreplace : Openmode := Bitmask.singleton .noreplace
/-- `ios_base::out`. -/
def out : Openmode := Bitmask.singleton .out
/-- `ios_base::trunc`. -/
def trunc : Openmode := Bitmask.singleton .trunc

/-- The seven elements are pairwise distinct. -/
theorem pairwise_distinct (e e' : OpenmodeElem) (h : BitmaskElems.bit e = BitmaskElems.bit e') : e = e' :=
  BitmaskElems.bit_inj h

/-- The effect of an `openmode` element (Table [ios.openmode]). -/
inductive OpenmodeEffect where
  /-- `app`: seek to end before each write. -/
  | seekToEndBeforeEachWrite
  /-- `ate`: open and seek to end immediately after opening. -/
  | seekToEndAfterOpening
  /-- `binary`: perform input and output in binary mode (as opposed to text mode). -/
  | binaryMode
  /-- `in`: open for input. -/
  | openForInput
  /-- `noreplace`: open in exclusive mode. -/
  | exclusiveMode
  /-- `out`: open for output. -/
  | openForOutput
  /-- `trunc`: truncate an existing stream when opening. -/
  | truncateExisting
  deriving Repr, DecidableEq

def effect : OpenmodeElem → OpenmodeEffect
  | .app => .seekToEndBeforeEachWrite | .ate => .seekToEndAfterOpening | .binary => .binaryMode
  | .in_ => .openForInput | .noreplace => .exclusiveMode | .out => .openForOutput
  | .trunc => .truncateExisting

/-- Table [ios.openmode]: rows (element, effect). -/
def openmodeEffects : List (OpenmodeElem × OpenmodeEffect) :=
  [(.app, .seekToEndBeforeEachWrite), (.ate, .seekToEndAfterOpening), (.binary, .binaryMode),
   (.in_, .openForInput), (.noreplace, .exclusiveMode), (.out, .openForOutput),
   (.trunc, .truncateExisting)]

#guard openmodeEffects.map (fun r => effect r.1) == openmodeEffects.map Prod.snd
#guard openmodeEffects.map Prod.fst == [.app, .ate, .binary, .in_, .noreplace, .out, .trunc]

/-- Whether a mode opens for input / output / binary / truncating: the
predicates on open modes that the file streams ([ifstream] etc.) test. -/
def opensForInput (m : Openmode) : Bool := Bitmask.mem .in_ m
def opensForOutput (m : Openmode) : Bool := Bitmask.mem .out m
def isBinary (m : Openmode) : Bool := Bitmask.mem .binary m
def truncates (m : Openmode) : Bool := Bitmask.mem .trunc m
/-- [ios.openmode] `app`: seek to end before each write — applies when `app` is set. -/
def appends (m : Openmode) : Bool := Bitmask.mem .app m
/-- [ios.openmode] `noreplace`: open in exclusive mode. -/
def isExclusive (m : Openmode) : Bool := Bitmask.mem .noreplace m

end Openmode

/-! ## [ios.seekdir] Type `ios_base::seekdir` -/

/-- [ios.seekdir]/1: the enumerated type `seekdir` with the elements of Table [ios.seekdir]. -/
inductive SeekDir where
  /-- `beg`: request a seek relative to the beginning of the stream. -/
  | beg
  /-- `cur`: request a seek relative to the current position within the sequence. -/
  | cur
  /-- `end`: request a seek relative to the current end of the sequence. -/
  | end
  deriving Repr, DecidableEq, Inhabited

instance : Enumerated SeekDir where
  values := [.beg, .cur, .end]
  complete x := by cases x <;> simp

/-- Table [ios.seekdir]: the meaning of each element. -/
def seekdirEffects : List (SeekDir × String) :=
  [(.beg, "request a seek (for subsequent input or output) relative to the beginning of the stream"),
   (.cur, "request a seek relative to the current position within the sequence"),
   (.end, "request a seek relative to the current end of the sequence")]

#guard seekdirEffects.map Prod.fst == [.beg, .cur, .end]

/-- Resolve a seek request to a position: `beg` from the start, `cur` from the
current position, `end` from the end of the sequence. -/
def seekPosition (mode : SeekDir) (start current length : Nat) (offset : Int) : Int :=
  (match mode with
    | .beg => (start : Int)
    | .cur => (current : Int)
    | .end => (length : Int)) + offset

#guard seekPosition .beg 0 5 10 3 = 3
#guard seekPosition .cur 0 5 10 3 = 8
#guard seekPosition .end 0 5 10 (-2) = 8

end CppStd.Iostreams.Part02
