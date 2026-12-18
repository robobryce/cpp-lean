import CppStd.Core

/-!
# Shared model for [output.streams], [std.manip], [ext.manip], [quoted.manip], [print.fun]

The unit formalizes `basic_ostream` and its inserters, manipulators and print
functions as operations on an *abstract stream state*. Everything the draft
defines in other subclauses (the `ios_base` flag and state types, the
`basic_streambuf` interface, locales, facets, format arguments) is either a
minimal local definition whose docstring names the owning subclause, or a
parameter.

Draft: `source/iostreams.tex`, lines 5897–7921.
-/

namespace CppStd.Iostreams.Part05

/-! ## Exceptions and outcomes -/

/-- The exception objects this unit distinguishes. `iosFailure` is
`ios_base::failure` ([ios.failure]), thrown by `clear`/`setstate`;
`formatError` is what `vformat` throws ([format.err.report]);
`systemError` and `badAlloc` are the exceptions [print.fun] names; `other`
is any other exception from a called function. -/
inductive Exn where
  | iosFailure | formatError | systemError | badAlloc | other
  deriving Repr, DecidableEq, Inhabited

/-- Result of an operation that may throw: a value, or the exception that
escaped. -/
abbrev Outcome (α : Type) := Except Exn α

/-- Prove a decidable predicate on all naturals below `n` by deciding it on
`Fin n`. -/
theorem boundedDecide {n : Nat} {p : Nat → Prop} [DecidablePred p]
    (h : ∀ i : Fin n, p (i : Nat)) : ∀ s, s < n → p s := fun s hs => h ⟨s, hs⟩

/-- Whether an outcome is an exception. -/
def Outcome.isError {α : Type} (o : Outcome α) : Bool :=
  match o with
  | .error _ => true
  | .ok _ => false

/-! ## [ios.iostate] `ios_base::iostate` -/

/-- `ios_base::iostate`: a bitmask type ([ios.iostate]) with elements `badbit`,
`eofbit`, `failbit`; `goodbit` is the empty mask. Values are natural-number
bit masks. -/
abbrev IosState := Nat

namespace IosState

/-- `ios_base::goodbit`. -/
def goodbit : IosState := 0
/-- `ios_base::badbit`: indicates a loss of integrity in an input or output
sequence. -/
def badbit : IosState := 1
/-- `ios_base::eofbit`: indicates that an input operation reached the end of an
input sequence. -/
def eofbit : IosState := 2
/-- `ios_base::failbit`: indicates that an input operation failed to read the
expected characters, or that an output operation failed to generate the
desired characters. -/
def failbit : IosState := 4

/-- Membership of a bit in a state (`(s & bit) != 0`). -/
def has (s : IosState) (bit : IosState) : Bool := s &&& bit != 0

theorem has_goodbit_eq_false (s : IosState) : s.has goodbit = false := by
  simp [has, goodbit]

theorem has_badbit_iff (s : IosState) : s.has badbit ↔ s % 2 = 1 := by
  simp [has, badbit, Nat.and_one_is_mod]

theorem has_or (s a b : IosState) : s.has (a ||| b) = (s.has a || s.has b) := by
  simp only [has, Nat.and_or_distrib_left]
  cases h1 : s &&& a <;> cases h2 : s &&& b <;> simp_all [Nat.or_eq_zero_iff]

theorem has_or_left (a b bit : IosState) : (a ||| b).has bit = (a.has bit || b.has bit) := by
  simp only [has]
  rw [Nat.and_comm (a ||| b) bit, Nat.and_comm a bit, Nat.and_comm b bit]
  exact IosState.has_or bit a b

/-- An `iostate` value has only the three named bits. -/
def Valid (s : IosState) : Prop := s < 8

/-- An `iostate` value with no bit set is `goodbit`. -/
theorem eq_goodbit_of_not_has {s : IosState} (hv : s.Valid) (h₁ : ¬ s.has badbit)
    (h₂ : ¬ s.has eofbit) (h₃ : ¬ s.has failbit) : s = goodbit := by
  have : ∀ t : Nat, t < 8 → ¬ IosState.has t badbit → ¬ IosState.has t eofbit → ¬ IosState.has t failbit → t = goodbit := by
    refine boundedDecide (n := 8) ?_
    decide
  exact this s hv h₁ h₂ h₃

end IosState

/-- Bitwise `and` acts bit by bit. -/
theorem Nat.testBit_land' (x y i : Nat) :
    (x &&& y).testBit i = (x.testBit i && y.testBit i) := by
  show (Nat.bitwise _ x y).testBit i = _
  rw [Nat.testBit_bitwise (by simp)]

/-- Bitwise `or` in terms of `xor` and `and`. -/
theorem Nat.or_eq_xor_xor_and (x y : Nat) : x ||| y = x ^^^ y ^^^ (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_land']
  cases x.testBit i <;> cases y.testBit i <;> simp

/-! ## [ios.fmtflags] `ios_base::fmtflags` -/

/-- `ios_base::fmtflags`: a bitmask type ([ios.fmtflags]). Values are
natural-number bit masks; the named constants are the bits. -/
abbrev FmtFlags := Nat

namespace FmtFlags

/-- Generate a constant from its bit index. -/
def bit (i : Nat) : Nat := 2 ^ i

/-- `ios_base::dec`: converts integer input or generates integer output in
decimal base. -/
def dec : FmtFlags := bit 0
/-- `ios_base::oct`: base 8. -/
def oct : FmtFlags := bit 1
/-- `ios_base::hex`: base 16. -/
def hex : FmtFlags := bit 2
/-- `ios_base::left`: left-justify (pad on the right). -/
def left : FmtFlags := bit 3
/-- `ios_base::right`: right-justify. -/
def right : FmtFlags := bit 4
/-- `ios_base::internal`: internal fill. -/
def internal : FmtFlags := bit 5
/-- `ios_base::scientific`: generate floating-point output in scientific
notation. -/
def scientific : FmtFlags := bit 6
/-- `ios_base::fixed`: fixed notation. -/
def fixed : FmtFlags := bit 7
/-- `ios_base::boolalpha`: insert/extract `bool` values as alphabetic strings. -/
def boolalpha : FmtFlags := bit 8
/-- `ios_base::showbase`: generate a prefix indicating the numeric base. -/
def showbase : FmtFlags := bit 9
/-- `ios_base::showpoint`: generate a decimal-point character. -/
def showpoint : FmtFlags := bit 10
/-- `ios_base::showpos`: generate a `+` sign in non-negative generated numeric
output. -/
def showpos : FmtFlags := bit 11
/-- `ios_base::skipws`: skip leading whitespace before certain input
operations. -/
def skipws : FmtFlags := bit 12
/-- `ios_base::unitbuf`: flush output after each output operation. -/
def unitbuf : FmtFlags := bit 13
/-- `ios_base::uppercase`: replaces certain lowercase letters with their
uppercase equivalents in generated output. -/
def uppercase : FmtFlags := bit 14

/-- Table [ios.fmtflags.const]: `basefield = dec | oct | hex`. -/
def basefield : FmtFlags := dec ||| oct ||| hex
/-- Table [ios.fmtflags.const]: `adjustfield = left | right | internal`. -/
def adjustfield : FmtFlags := left ||| right ||| internal
/-- Table [ios.fmtflags.const]: `floatfield = scientific | fixed`. -/
def floatfield : FmtFlags := scientific ||| fixed

theorem basefield_eq : basefield = 7 := by decide
theorem adjustfield_eq : adjustfield = 56 := by decide
theorem floatfield_eq : floatfield = 192 := by decide

/-- Membership of bits in a flag set. -/
def has (f : FmtFlags) (mask : FmtFlags) : Bool := f &&& mask != 0

/-- `str.setf(fmtfl, mask)` ([ios.base.fmtflags]): clears `mask` in `flags()`
then sets `fmtfl & mask`. -/
def setfMasked (f fmtfl mask : FmtFlags) : FmtFlags :=
  (f ^^^ (f &&& mask)) ||| (fmtfl &&& mask)

/-- `str.setf(fmtfl)` ([ios.base.fmtflags]): sets `fmtfl` in `flags()`. -/
def setf (f fmtfl : FmtFlags) : FmtFlags := f ||| fmtfl

/-- `str.unsetf(mask)` ([ios.base.fmtflags]): clears `mask` in `flags()`. -/
def unsetf (f mask : FmtFlags) : FmtFlags := f ^^^ (f &&& mask)

theorem unsetf_eq : unsetf f mask = f ^^^ (f &&& mask) := rfl

/-- `unsetf(mask)` clears every bit of the mask. -/
theorem clear_and (f mask : FmtFlags) : (f ^^^ (f &&& mask)) &&& mask = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit, Nat.testBit_land', Nat.testBit_xor]
  cases f.testBit i <;> cases mask.testBit i <;> simp

/-- `unsetf` clears every bit of the mask. -/
theorem unsetf_and (f mask : FmtFlags) : unsetf f mask &&& mask = 0 := by
  simp [unsetf, clear_and]

/-- `setf(fmtfl, mask)`: afterwards exactly `fmtfl & mask` is set within
`mask`. -/
theorem setfMasked_and (f fmtfl mask : FmtFlags) :
    setfMasked f fmtfl mask &&& mask = fmtfl &&& mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [setfMasked, Nat.testBit_land', Nat.testBit_or, Nat.testBit_xor]
  cases f.testBit i <;> cases mask.testBit i <;> cases fmtfl.testBit i <;> simp

/-- `setf(fmtfl, mask)` keeps every bit outside `mask`. -/
theorem setfMasked_outside (f fmtfl mask : FmtFlags) :
    setfMasked f fmtfl mask ^^^ (setfMasked f fmtfl mask &&& mask) =
      f ^^^ (f &&& mask) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [setfMasked, Nat.testBit_land', Nat.testBit_or, Nat.testBit_xor]
  cases f.testBit i <;> cases mask.testBit i <;> cases fmtfl.testBit i <;> simp

/-- `unsetf` leaves bits outside the mask: `unsetf f mask ||| (f &&& mask) = f`. -/
theorem unsetf_or (f mask : FmtFlags) : unsetf f mask ||| (f &&& mask) = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [unsetf, Nat.testBit_land', Nat.testBit_or, Nat.testBit_xor]
  cases f.testBit i <;> cases mask.testBit i <;> simp

end FmtFlags

/-! ## [ios.seekdir], [ios.openmode] -/

/-- `ios_base::seekdir` ([ios.seekdir]): an enumerated type with elements
`beg`, `cur`, `end`. -/
inductive SeekDir where
  /-- `ios_base::beg`: request a seek relative to the beginning of the
  stream. -/
  | beg
  /-- `ios_base::cur`: relative to the current position within the sequence. -/
  | cur
  /-- `ios_base::end`: relative to the current end of the sequence. -/
  | end
  deriving Repr, DecidableEq, Inhabited

/-- `ios_base::openmode` ([ios.openmode]): a bitmask type. Only `out` matters
in this unit. -/
abbrev OpenMode := Nat

namespace OpenMode
/-- `ios_base::in`: input. -/
def input : OpenMode := 1
/-- `ios_base::out`: output. -/
def output : OpenMode := 2
end OpenMode

/-! ## [streambuf] The stream buffer interface used by output functions -/

/-- The members of `basic_streambuf` that [output.streams] calls
([streambuf], [streambuf.pub.assign], [streambuf.get.area], and the
`basic_syncbuf` members of [syncbuf.streams]). `SB` is the abstract state of a
stream buffer; every operation returns the updated buffer. A failure
indication is `none` (for `sputc`: `eof()`), `-1` (for `pubsync`) or
`pos_type(-1)` (for the seeks). -/
structure StreambufOps (charT SB : Type) where
  /-- `rdbuf()->sputc(c)`: stores `c` at the put position; `none` means the
  character could not be stored (`eof()`). -/
  sputc : SB → charT → Outcome (Option SB)
  /-- `rdbuf()->sputn(s, n)`: writes the sequence; returns the number of
  characters written. -/
  sputn : SB → List charT → Outcome (Nat × SB)
  /-- `rdbuf()->pubsync()`: synchronizes; returns `-1` on failure. -/
  pubsync : SB → Outcome Int
  /-- `rdbuf()->pubseekoff(off, dir, out)`: returns the new position or
  `pos_type(-1)` on failure, with the repositioned buffer. -/
  pubseekoff : SB → Int → SeekDir → OpenMode → Outcome (Int × SB)
  /-- `rdbuf()->pubseekpos(pos, out)`: returns the new position or
  `pos_type(-1)` on failure, with the repositioned buffer. -/
  pubseekpos : SB → Int → OpenMode → Outcome (Int × SB)
  /-- `sb->sbumpc()` (used by the `basic_streambuf*` inserter): reads a
  character and advances; `none` is end-of-file on the input sequence. -/
  sbumpc : SB → Outcome (Option (charT × SB))
  /-- Whether the buffer is a `basic_syncbuf<charT, traits, Allocator>`
  ([syncbuf.streams]). -/
  isSyncbuf : SB → Bool
  /-- `buf->set_emit_on_sync(b)` ([syncbuf.members]). -/
  setEmitOnSync : SB → Bool → SB
  /-- `buf->emit()` ([syncbuf.members]): `true` on success. -/
  emit : SB → Outcome Bool

variable {charT SB : Type}

/-- `traits::pos_type(-1)`: the value that signals failure ([fpos.operations]/2). -/
def posFailure : Int := -1

/-! ## The abstract state of a `basic_ostream` -/

/-- The observable state of a `basic_ostream<charT, traits>` object: the
`ios_base` data members ([ios.base], Table [basic.ios.cons]) and the
`basic_ios` data members ([basic.ios]). `Loc` is the abstract type of
`locale` values ([locale]); `SB` the abstract state of the associated
stream buffer. `tie` is the buffer of the tied output stream (whose `flush()`
the `sentry` constructor calls). -/
structure OstreamState (charT Loc SB : Type) where
  /-- `flags()`. -/
  flags : FmtFlags
  /-- `precision()`. -/
  precision : Nat
  /-- `width()`. -/
  width : Nat
  /-- `getloc()`. -/
  getloc : Loc
  /-- `rdbuf()`; `none` is a null pointer. -/
  rdbuf : Option SB
  /-- `tie()`; `none` is a null pointer. -/
  tie : Option SB
  /-- `fill()`. -/
  fill : charT
  /-- `rdstate()`. -/
  rdstate : IosState
  /-- `exceptions()`. -/
  exceptions : IosState
  deriving Repr, DecidableEq

instance [Inhabited charT] [Inhabited Loc] [Inhabited SB] :
    Inhabited (OstreamState charT Loc SB) where
  default := ⟨0, 0, 0, default, default, default, default, 0, 0⟩

namespace OstreamState

variable {Loc : Type}

/-- `basic_ios<charT, traits>::init(sb)` ([basic.ios.cons], Table
[basic.ios.cons]): the postconditions of the base class initialization.
`loc` is a copy of `locale()` and `widenSpace` is `widen(' ')`
([basic.ios.members] `widen`). -/
def init (loc : Loc) (widenSpace : charT) (sb : Option SB) : OstreamState charT Loc SB where
  flags := FmtFlags.skipws ||| FmtFlags.dec
  precision := 6
  width := 0
  getloc := loc
  rdbuf := sb
  tie := none
  fill := widenSpace
  rdstate := if sb.isSome then IosState.goodbit else IosState.badbit
  exceptions := IosState.goodbit

theorem init_rdbuf (loc : Loc) (w : charT) (sb : Option SB) : (init loc w sb).rdbuf = sb := rfl

theorem init_rdstate (loc : Loc) (w : charT) (sb : Option SB) :
    (init loc w sb).rdstate = if sb.isSome then IosState.goodbit else IosState.badbit := rfl

/-- `os.good()`: `rdstate() == IosState.goodbit`. -/
def good (s : OstreamState charT Loc SB) : Bool := s.rdstate = IosState.goodbit

/-- `os.eof()`: `rdstate() & IosState.eofbit` nonzero. -/
def eof (s : OstreamState charT Loc SB) : Bool := IosState.has s.rdstate IosState.eofbit

/-- `os.fail()`: `rdstate() & (IosState.badbit | IosState.failbit)` nonzero. -/
def fail (s : OstreamState charT Loc SB) : Bool :=
  IosState.has s.rdstate (IosState.badbit ||| IosState.failbit)

/-- `os.bad()`: `rdstate() & IosState.badbit` nonzero. -/
def bad (s : OstreamState charT Loc SB) : Bool := IosState.has s.rdstate IosState.badbit

theorem valid_init (loc : Loc) (w : charT) (sb : Option SB) :
    (init loc w sb).rdstate.Valid := by
  simp [init, IosState.goodbit, IosState.badbit]
  split <;> simp [IosState.Valid]

theorem good_iff (s : OstreamState charT Loc SB) (hv : s.rdstate.Valid) :
    s.good = true ↔ ¬ s.fail ∧ ¬ s.eof := by
  have h : ∀ t : Nat, t < 8 →
      ((t = IosState.goodbit : Bool) = true ↔
        ¬ (IosState.has t (IosState.badbit ||| IosState.failbit) = true) ∧
          ¬ (IosState.has t IosState.eofbit = true)) := by
    refine boundedDecide (n := 8) ?_
    decide
  exact h s.rdstate hv

/-- Not `good()` is `fail() || eof()` ([basic.ios.members]: `good() == !fail() && !eof()`). -/
theorem not_good_iff (s : OstreamState charT Loc SB) (hv : s.rdstate.Valid) :
    s.good = false ↔ s.fail = true ∨ s.eof = true := by
  rw [← Bool.not_eq_true s.good, good_iff s hv]
  cases s.fail <;> cases s.eof <;> simp

/-- With a null `rdbuf()` the stream is not `good()` once `init` or `clear` has
run, since `IosState.badbit` is set. -/
theorem not_good_of_null_rdbuf {loc : Loc} {w : charT} {sb : Option SB}
    (h : sb.isNone = true) : (init loc w sb).good = false := by
  simp [init, good, h, IosState.badbit, IosState.goodbit]

/-- `basic_ios::clear(state)` ([iostate.flags]): sets `rdstate()` to
`state | (rdbuf() ? IosState.goodbit : IosState.badbit)` unless that state intersects
`exceptions()`, in which case `ios_base::failure` is thrown. -/
def clear (s : OstreamState charT Loc SB) (st : IosState) :
    Outcome (OstreamState charT Loc SB) :=
  let st' := st ||| (if s.rdbuf.isSome then IosState.goodbit else IosState.badbit)
  if IosState.has st' s.exceptions then
    Except.error Exn.iosFailure
  else
    Except.ok { s with rdstate := st' }

theorem clear_of_no_throw {s : OstreamState charT Loc SB} {st : IosState}
    {s' : OstreamState charT Loc SB} (h : s.clear st = .ok s') :
    s'.rdstate = st ||| (if s.rdbuf.isSome then IosState.goodbit else IosState.badbit) ∧
    s'.rdbuf = s.rdbuf ∧ s'.flags = s.flags ∧ s'.exceptions = s.exceptions := by
  simp only [clear] at h
  by_cases hr : s.rdbuf.isSome = true
  · simp only [hr, ite_true] at h ⊢
    split at h
    · exact absurd h (by simp)
    · cases h; simp_all
  · simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · exact absurd h (by simp)
    · cases h; simp_all

/-- `clear` throws exactly when the requested state intersects
`exceptions()`; the exception is `ios_base::failure`. -/
theorem clear_error_iff {s : OstreamState charT Loc SB} {st : IosState} :
    s.clear st = .error Exn.iosFailure ↔
      IosState.has (st ||| (if s.rdbuf.isSome then IosState.goodbit else IosState.badbit))
        s.exceptions = true := by
  simp only [clear]
  by_cases hr : s.rdbuf.isSome = true
  · simp only [hr, ite_true]
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h, reduceCtorEq]
  · simp only [hr, Bool.false_eq_true, ite_false]
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h, reduceCtorEq]

/-- With `exceptions() == goodbit`, `clear` never throws. -/
theorem clear_of_goodbit_exceptions (s : OstreamState charT Loc SB) (st : IosState)
    (h : s.exceptions = IosState.goodbit) : s.clear st ≠ .error Exn.iosFailure := by
  intro hc
  rw [clear_error_iff, h] at hc
  simp [IosState.has, IosState.goodbit] at hc

/-- `os.setstate(state)` ([iostate.flags]): adds `state` to `rdstate()`
(through `clear`). -/
def setstate (s : OstreamState charT Loc SB) (st : IosState) :
    Outcome (OstreamState charT Loc SB) :=
  s.clear (s.rdstate ||| st)

/-- `rdstate()` gets `st` without consulting `exceptions()`: "sets `IosState.badbit` in
`os.rdstate()` without propagating an exception" ([ostream.sentry],
[ostream.formatted.reqmts]). -/
def setStateDirect (s : OstreamState charT Loc SB) (st : IosState) :
    OstreamState charT Loc SB := { s with rdstate := s.rdstate ||| st }

theorem setStateDirect_rdbuf (s : OstreamState charT Loc SB) (st : IosState) :
    (s.setStateDirect st).rdbuf = s.rdbuf := rfl

/-- Setting the state directly does not consult `exceptions()` and leaves it
unchanged. -/
theorem setStateDirect_exceptions (s : OstreamState charT Loc SB) (st : IosState) :
    (s.setStateDirect st).exceptions = s.exceptions := rfl

theorem setStateDirect_rdstate (s : OstreamState charT Loc SB) (st : IosState) :
    (s.setStateDirect st).rdstate = s.rdstate ||| st := rfl

/-- `width(n)`: sets the field width and returns the previous value. -/
def setWidth (s : OstreamState charT Loc SB) (n : Nat) : OstreamState charT Loc SB :=
  { s with width := n }

/-- `basic_ios<charT, traits>::move(rhs)` ([basic.ios.cons]): `*this` gets
the state `rhs` had, except that `rdbuf()` is null. -/
def moveFrom (rhs : OstreamState charT Loc SB) : OstreamState charT Loc SB :=
  { rhs with rdbuf := none }

/-- What [basic.ios.cons] requires of `rhs` after `move`: `rhs.rdbuf()` is
unchanged and `rhs.tie()` is null (the rest is a valid but unspecified
state). -/
def MoveLeavesRhs (rhs rhs' : OstreamState charT Loc SB) : Prop :=
  rhs'.rdbuf = rhs.rdbuf ∧ rhs'.tie = none

/-- `basic_ios<charT, traits>::swap(rhs)` ([basic.ios.cons]): the states are
exchanged except that each `rdbuf()` keeps its value. -/
def swapWith (a b : OstreamState charT Loc SB) :
    OstreamState charT Loc SB × OstreamState charT Loc SB :=
  ({ b with rdbuf := a.rdbuf }, { a with rdbuf := b.rdbuf })

theorem swapWith_rdbuf (a b : OstreamState charT Loc SB) :
    (a.swapWith b).1.rdbuf = a.rdbuf ∧ (a.swapWith b).2.rdbuf = b.rdbuf := ⟨rfl, rfl⟩

theorem swapWith_state (a b : OstreamState charT Loc SB) :
    (a.swapWith b).1.flags = b.flags ∧ (a.swapWith b).2.flags = a.flags ∧
    (a.swapWith b).1.tie = b.tie ∧ (a.swapWith b).2.tie = a.tie ∧
    (a.swapWith b).1.fill = b.fill ∧ (a.swapWith b).2.fill = a.fill ∧
    (a.swapWith b).1.rdstate = b.rdstate ∧ (a.swapWith b).2.rdstate = a.rdstate :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Swapping twice restores both streams. -/
theorem swapWith_twice (a b : OstreamState charT Loc SB) :
    (a.swapWith b).1.swapWith (a.swapWith b).2 = (a, b) := by
  cases a <;> cases b <;> simp [swapWith]

end OstreamState

end CppStd.Iostreams.Part05
