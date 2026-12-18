import CppStd.Core

/-!
# Shared vocabulary for [span.streams] and [file.streams]

The two subclauses of this unit specify stream buffers in terms of
*pointers* into a character sequence (`eback()`, `gptr()`, `pbase()`, ...),
`ios_base::openmode` flags, stream positions and the C standard file
interface. None of these live in `CppStd.Core`, so they are modelled here,
minimally, each with a docstring naming the subclause that owns it.
-/

namespace CppStd.Iostreams.Part07

/-! ## Pointers and sequence areas -/

/-- A pointer into the abstract character store: an address, or `none` for a
null pointer (`nullptr`). -/
abbrev Ptr := Option Nat

/-- Pointer arithmetic `p + n` ([expr.add]); a null pointer stays null. -/
def Ptr.add (p : Ptr) (n : Nat) : Ptr := p.map (· + n)

/-- Pointer difference `p - q` ([expr.add]) for pointers into one sequence
(`p` after `q`); zero if either is null. -/
def Ptr.diff (p q : Ptr) : Nat :=
  match p, q with
  | some a, some b => a - b
  | _, _ => 0

@[simp] theorem Ptr.add_none (n : Nat) : Ptr.add none n = none := rfl
@[simp] theorem Ptr.add_some (a n : Nat) : Ptr.add (some a) n = some (a + n) := rfl
@[simp] theorem Ptr.add_zero (p : Ptr) : Ptr.add p 0 = p := by
  cases p <;> simp
@[simp] theorem Ptr.add_diff (a n : Nat) : Ptr.diff (some (a + n)) (some a) = n := by
  simp [Ptr.diff]
@[simp] theorem Ptr.diff_self (p : Ptr) : Ptr.diff p p = 0 := by
  cases p <;> simp [Ptr.diff]

/-- An address `p` is `n` past `q`. -/
def Ptr.offsetBy (p q : Ptr) (n : Nat) : Prop := p = Ptr.add q n

/-! ## [views.span]: `std::span<charT>` as used by [spanbuf] -/

/-- `std::span<charT>` ([span.object]): a view of `size` contiguous elements
of the character store starting at `data`. The span does not own the
elements ([spanbuf.members]/1 note). -/
structure Span where
  /-- `s.data()`: address of the first element; `none` for a default
  constructed (empty) span. -/
  data : Ptr := none
  /-- `s.size()`. -/
  size : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Span

/-- `std::span<charT>()`. -/
def empty : Span := {}

/-- `s.empty()` is `true` iff `s.size() == 0`. -/
def isEmpty (s : Span) : Bool := s.size == 0

/-- `std::span<charT>(p, n)`: the span of `n` elements at address `p`. -/
def ofPtr (p : Ptr) (n : Nat) : Span := ⟨p, n⟩

/-- `std::span<charT>(first, last)` for two pointers into one sequence. -/
def ofRange (first last : Ptr) : Span := ⟨first, Ptr.diff last first⟩

/-- The `std::span<charT>` of a *string-literal*: it includes the terminating
`'NUL'` ([ispanstream.general]/1 note). -/
def ofLiteral (cs : List Char) (addr : Nat) : Span := ⟨some addr, cs.length + 1⟩

theorem size_ofLiteral (cs : List Char) (addr : Nat) : (ofLiteral cs addr).size = cs.length + 1 := rfl

/-- Two spans address overlapping elements ([span.streams.overview]/1 note). -/
def overlaps (a b : Span) : Bool :=
  a.data.isSome && b.data.isSome &&
    (a.data.getD 0 < b.data.getD 0 + b.size && b.data.getD 0 < a.data.getD 0 + a.size)

end Span

/-! ## [ios.openmode]: `ios_base::openmode` -/

/-- The `ios_base::openmode` bits used by [span.streams] and [file.streams]:
`in`, `out`, `ate`, `app`, `trunc`, `binary` ([ios.openmode]) and
`noreplace` ([ios.openmode], added for Table [filebuf.open.modes]). -/
structure OpenMode where
  «in» : Bool := false
  out : Bool := false
  ate : Bool := false
  app : Bool := false
  trunc : Bool := false
  binary : Bool := false
  noreplace : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace OpenMode

/-- `mode₁ | mode₂`: bitwise inclusive or of two openmode values. -/
def or (a b : OpenMode) : OpenMode :=
  ⟨a.«in» || b.«in», a.out || b.out, a.ate || b.ate, a.app || b.app, a.trunc || b.trunc,
    a.binary || b.binary, a.noreplace || b.noreplace⟩

/-- `mode₁ & mode₂`. -/
def and (a b : OpenMode) : OpenMode :=
  ⟨a.«in» && b.«in», a.out && b.out, a.ate && b.ate, a.app && b.app, a.trunc && b.trunc,
    a.binary && b.binary, a.noreplace && b.noreplace⟩

/-- `mode & ~ios_base::ate` ([filebuf.members]/2). -/
def withoutAte (a : OpenMode) : OpenMode := { a with ate := false }

@[simp] theorem withoutAte_withoutAte (a : OpenMode) : a.withoutAte.withoutAte = a.withoutAte := rfl

/-- No bits set: the `ios_base::openmode` value `0`. -/
def zero : OpenMode := {}

/-- `ios_base::in`. -/
def inMode : OpenMode := { «in» := true }
/-- `ios_base::out`. -/
def outMode : OpenMode := { out := true }
/-- `ios_base::in | ios_base::out`. -/
def inOut : OpenMode := { «in» := true, out := true }
/-- `ios_base::binary`. -/
def binaryMode : OpenMode := { binary := true }

instance : HOr OpenMode OpenMode OpenMode := ⟨OpenMode.or⟩
instance : HAnd OpenMode OpenMode OpenMode := ⟨OpenMode.and⟩

@[simp] theorem or_self (a : OpenMode) : OpenMode.or (a) (a) = a := by
  cases a <;> simp [OpenMode.or] <;> decide
@[simp] theorem or_comm (a b : OpenMode) : OpenMode.or (a) (b) = OpenMode.or (b) (a) := by
  cases a <;> cases b <;> simp [OpenMode.or, Bool.or_comm]
@[simp] theorem or_zero (a : OpenMode) : OpenMode.or (a) (OpenMode.zero) = a := by
  cases a <;> simp [OpenMode.or, OpenMode.zero] <;> decide
@[simp] theorem or_inOut_in (a : OpenMode) : OpenMode.or (a) (OpenMode.inMode) = { a with «in» := true } := by
  cases a <;> simp [OpenMode.or, OpenMode.inMode] <;> decide
@[simp] theorem or_inOut_out (a : OpenMode) : OpenMode.or (a) (OpenMode.outMode) = { a with out := true } := by
  cases a <;> simp [OpenMode.or, OpenMode.outMode] <;> decide

end OpenMode

/-! ## [ios seekdir]: `ios_base::seekdir` -/

/-- `ios_base::seekdir` with its enumerators `beg`, `cur` and `end`
([ios.basic.ios.members] / [iosfwd]); `basic_ios::beg` etc. name the same
values. -/
inductive SeekDir where
  | beg | cur | end
  deriving DecidableEq, Repr, Inhabited

/-! ## [ios.iostate]: `ios_base::iostate` -/

/-- `ios_base::iostate` flags ([ios.iostate]): `badbit`, `eofbit`, `failbit`;
`goodbit` is the zero value. -/
structure Iostate where
  eofbit : Bool := false
  failbit : Bool := false
  badbit : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Iostate

/-- `ios_base::goodbit`. -/
def goodbit : Iostate := {}
/-- `ios_base::eofbit`. -/
def eof : Iostate := { eofbit := true }
/-- `ios_base::failbit`. -/
def fail : Iostate := { failbit := true }
/-- `ios_base::badbit`. -/
def bad : Iostate := { badbit := true }

def or (a b : Iostate) : Iostate :=
  ⟨a.eofbit || b.eofbit, a.failbit || b.failbit, a.badbit || b.badbit⟩
def and (a b : Iostate) : Iostate :=
  ⟨a.eofbit && b.eofbit, a.failbit && b.failbit, a.badbit && b.badbit⟩

instance : HOr Iostate Iostate Iostate := ⟨Iostate.or⟩
instance : HAnd Iostate Iostate Iostate := ⟨Iostate.and⟩

/-- `(state & mask) != 0`. -/
def tests (state mask : Iostate) : Bool := Iostate.and (state) (mask) != goodbit

/-- `rdstate() == 0`: the stream has no error bits set. -/
def isGood (s : Iostate) : Bool := s = goodbit

@[simp] theorem or_self (a : Iostate) : Iostate.or (a) (a) = a := by
  cases a <;> simp [Iostate.or] <;> decide
@[simp] theorem or_goodbit (a : Iostate) : Iostate.or (a) (goodbit) = a := by
  cases a <;> simp [Iostate.or, goodbit] <;> decide
@[simp] theorem or_comm (a b : Iostate) : Iostate.or (a) (b) = Iostate.or (b) (a) := by
  cases a <;> cases b <;> simp [Iostate.or, Bool.or_comm]
@[simp] theorem and_goodbit (a : Iostate) : Iostate.and (a) (goodbit) = goodbit := by
  cases a <;> simp [Iostate.and, goodbit] <;> decide
@[simp] theorem tests_zero {s : Iostate} : s.tests goodbit = false := by
  simp [tests, and_goodbit]

end Iostate

/-! ## [basic.ios]: minimal model of a stream object's state -/

/-- Minimal model of the state of `basic_ios<charT, traits>` ([basic.ios]):
the associated stream buffer pointer, the error state, the exception mask,
and representative members (`tie()`, `getloc()`) that `basic_ios::swap`
exchanges ([basic.ios.members]). `basic_istream`, `basic_ostream` and
`basic_iostream` add no state that this unit observes. -/
structure IosState where
  /-- `rdbuf()`. -/
  rdbuf : Ptr := none
  /-- `rdstate()`. -/
  rdstate : Iostate := Iostate.goodbit
  /-- `exceptions()`. -/
  exceptions : Iostate := Iostate.goodbit
  /-- `tie()`. -/
  tie : Ptr := none
  /-- `getloc()`, identified by an index into the set of locales. -/
  loc : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace IosState

/-- `basic_ios::init(sb)` ([basic.ios.cons], Table [basic.ios.cons]):
`rdbuf() == sb`, `tie() == nullptr`, `rdstate()` is `goodbit` if `sb` is
not null and `badbit` otherwise, `exceptions()` is `goodbit`. -/
def init (sb : Ptr) : IosState := { rdbuf := sb, rdstate := if sb.isSome then Iostate.goodbit else Iostate.bad }

/-- The value `rdstate()` takes after `clear(state)` ([basic.ios.members]):
`state` if a stream buffer is associated, `state | badbit` otherwise. -/
def cleared (s : IosState) (state : Iostate) : Iostate :=
  if s.rdbuf.isSome then state else (Iostate.or state Iostate.bad)

/-- `clear(state)` ([basic.ios.members]): sets `rdstate()` and reports
whether `ios_base::failure` is thrown, which happens iff
`(state | (rdbuf() ? goodbit : badbit)) & exceptions()) != 0`. -/
def clear (s : IosState) (state : Iostate) : IosState × Bool :=
  ({ s with rdstate := s.cleared state },
    (Iostate.and (Iostate.or state (if s.rdbuf.isSome then Iostate.goodbit else Iostate.bad)) s.exceptions) != Iostate.goodbit)

/-- `setstate(state)` ([basic.ios.members]): `clear(rdstate() | state)`. -/
def setstate (s : IosState) (state : Iostate) : IosState × Bool :=
  s.clear (Iostate.or s.rdstate state)

/-- `set_rdbuf(sb)` ([basic.ios.members]); precondition `sb != nullptr`. -/
def setRdbuf (s : IosState) (sb : Nat) : IosState := { s with rdbuf := some sb }

/-- `basic_ios::move(rhs)` ([basic.ios.members]): `*this` receives the state
of `rhs` except that `rdbuf()` is null; `rhs.tie()` becomes null. -/
def moveFrom (rhs : IosState) : IosState × IosState :=
  ({ rhs with rdbuf := none }, { rhs with tie := none })

/-- `basic_ios::swap(rhs)` ([basic.ios.members]): exchanges the state except
`rdbuf()`, which each object keeps. -/
def swap (a b : IosState) : IosState × IosState :=
  ({ b with rdbuf := a.rdbuf }, { a with rdbuf := b.rdbuf })

theorem clear_rdstate (s : IosState) (state : Iostate) : (s.clear state).1.rdstate = s.cleared state := by
  simp [clear]
theorem clear_throws_iff (s : IosState) (state : Iostate) :
    (s.clear state).2 = true ↔
      (Iostate.and (Iostate.or state (if s.rdbuf.isSome then Iostate.goodbit else Iostate.bad)) s.exceptions) != Iostate.goodbit := by
  simp [clear]
/-- With the default exception mask `goodbit`, `clear` never throws. -/
theorem clear_throws_goodbit_exceptions (s : IosState) (state : Iostate) (h : s.exceptions = Iostate.goodbit) :
    (s.clear state).2 = false := by
  simp [clear, h, Iostate.and_goodbit]
theorem cleared_congr (s t : IosState) (state : Iostate) (h : s.rdbuf = t.rdbuf) :
    s.cleared state = t.cleared state := by simp [cleared, h]

theorem clear_clear (s : IosState) (state : Iostate) : ((s.clear state).1.clear state).1 = (s.clear state).1 := by
  simp only [clear]
  congr 1 <;> rfl
theorem or_and_self (a b : Bool) : ((a || b) && b) = b := by cases a <;> cases b <;> rfl

theorem setstate_sets (s : IosState) (state : Iostate) :
    Iostate.and ((s.setstate state).1.rdstate) state = state := by
  cases s with
  | mk rdbuf rdstate ex tie loc =>
    cases rdstate <;> cases state <;> cases rdbuf <;>
      simp [setstate, clear, cleared, Iostate.or, Iostate.and, Iostate.bad, or_and_self]
theorem swap_swap (a b : IosState) : ((a.swap b).1.swap (a.swap b).2) = (a, b) := by
  simp only [swap]
theorem swap_keeps_rdbuf (a b : IosState) : (a.swap b).1.rdbuf = a.rdbuf ∧ (a.swap b).2.rdbuf = b.rdbuf := by
  simp [swap]

end IosState

/-! ## [char.traits], [fpos]: the `traits` interface this unit uses -/

/-- Minimal model of `char_traits<charT>` ([char.traits]): the types and
functions [filebuf.virtuals] names. -/
structure CharTraits (α IntType : Type) where
  /-- `traits::eof()`. -/
  eof : IntType
  /-- `traits::eq_int_type(c, d)`. -/
  eqIntType : IntType → IntType → Bool
  /-- `traits::eq(a, b)`. -/
  eq : α → α → Bool
  /-- `traits::to_char_type(c)`. -/
  toCharType : IntType → α
  /-- `traits::not_eof(c)`. -/
  notEof : IntType → IntType
  /-- [char.traits.requirements]: `eq_int_type(c, eof())` iff `c` is `eof()`. -/
  eqIntType_eof (c : IntType) : eqIntType c eof = true ↔ c = eof
  /-- [char.traits.requirements]: `not_eof(c)` is `c` unless `c` is `eof()`. -/
  notEof_ne (c : IntType) (h : ¬eqIntType c eof) : notEof c = c
  /-- [char.traits.requirements]: `not_eof(eof())` is not `eof()`. -/
  notEof_eof : eqIntType (notEof eof) eof = false

/-- `char_traits<char>::eof()`: `-1`. -/
def charEof : Int := -1

/-- `char_traits<char>::not_eof(c)`: `c`, or `0` if `c` is `eof()`. -/
def charNotEof (c : Int) : Int := if c == -1 then 0 else c

/-- `std::char_traits<char>` ([char.traits.specializations]): `int_type` is
`int`, `eof()` is `-1`, `not_eof(-1)` is `0`. -/
def charTraits : CharTraits Char Int where
  eof := -1
  eqIntType := fun a b => a == b
  eq := fun a b => a == b
  toCharType := fun c => if 0 ≤ c ∧ c ≤ 255 then Char.ofNat c.toNat else Char.ofNat 0
  notEof := charNotEof
  eqIntType_eof c := by simp
  notEof_ne c h := by
    simp only [charNotEof]
    split
    · rename_i h1; exact absurd h1 h
    · rfl
  notEof_eof := by decide

#guard charTraits.notEof charTraits.eof = 0
#guard charTraits.notEof 65 = 65

/-- `std::fpos<State>` ([fpos]): a stream position, an `off_type` offset
together with the conversion state. -/
structure FPos (State : Type) where
  /-- `pos` ([fpos.members]): the offset. -/
  off : Int
  /-- The conversion state ([fpos.members] `state()`). -/
  state : State
  deriving DecidableEq, Inhabited

/-- `pos_type(off_type(-1))`: the failure value of the positioning
functions ([filebuf.virtuals]). -/
def FPos.fail (State : Type) [Inhabited State] : FPos State := ⟨-1, default⟩

/-! ## [locale.codecvt]: the `a_codecvt` facet used by [filebuf.virtuals] -/

/-- `codecvt_base::result` ([locale.codecvt.base]). -/
inductive CodecvtResult where
  | ok | incomplete | error | noconv
  deriving DecidableEq, Repr, Inhabited

/-- Minimal model of `a_codecvt` ([filebuf.general]/7,
[locale.codecvt.virtuals]) for the conversions [filebuf.virtuals] performs.
Extern sequences are byte sequences; intern sequences are `charT`
sequences. -/
structure Codecvt (α State : Type) where
  /-- `a_codecvt.encoding()`: a constant `width > 0` naming the number of
  bytes per character, `0` for variable-width encodings, `-1` if
  state-dependent ([locale.codecvt.virtuals]). -/
  encoding : Int
  /-- `a_codecvt.in(state, from, from_end, from_next, to, to_end, to_next)`
  applied to the available extern bytes and an intern buffer of a given
  capacity: the result, the number of extern bytes consumed (`from_next -
  from`) and the intern characters produced (`to_next - to`). -/
  inConv : List Char → Nat → CodecvtResult × Nat × List α
  /-- `a_codecvt.out(state, from, from_end, from_next, to, to_end, to_next)`
  applied to the intern characters `b .. p` and an `xbuf` of a given
  capacity: the result, the number of intern characters consumed
  (`from_next - from`, called `end` in [filebuf.virtuals]/5) and the extern
  bytes produced (`to_next - to`). -/
  outConv : List α → Nat → CodecvtResult × Nat × List Char
  /-- `a_codecvt.unshift(state, to, to_end, to_next)`: the unshift
  sequence, if one is needed; `false` if it cannot produce one. -/
  unshift : Nat → Option (List Char)
  /-- The position ([fpos]) that can be recovered for the `k`-th intern
  character when the extern bytes `bytes` have been consumed
  ([filebuf.virtuals]/2): depends on the bytes only, so that the class can
  recover the position corresponding to each character. -/
  posOf : List Char → Nat → FPos State
  /-- The state after converting the given extern bytes. -/
  stateAfter : List Char → State

/-- The laws [locale.codecvt.virtuals] imposes on `inConv`/`outConv` that
[filebuf.virtuals] relies on. -/
structure CodecvtLaws (cv : Codecvt α State) : Prop where
  /-- [locale.codecvt.virtuals]/6: the `codecvt_base` result meaning that the intern buffer ran out of space
  (called `incomplete` here) from `in` means the intern buffer ran out of space, so the whole intern buffer was filled. -/
  incomplete_fills (bytes : List Char) (cap : Nat) (n : Nat) (out : List α)
      (h : cv.inConv bytes cap = (CodecvtResult.incomplete, n, out)) : out.length = cap
  /-- [locale.codecvt.virtuals]/6: `ok` from `in` means the whole extern
  sequence was consumed. -/
  ok_consumes_all (bytes : List Char) (cap : Nat) (n : Nat) (out : List α)
      (h : cv.inConv bytes cap = (CodecvtResult.ok, n, out)) : n = bytes.length
  /-- At most the available extern bytes are consumed. -/
  consumed_le (bytes : List Char) (cap : Nat) (n : Nat) (out : List α)
      (h : cv.inConv bytes cap = (CodecvtResult.incomplete, n, out)) : n ≤ bytes.length
  /-- At most the intern characters given to `out` are consumed. -/
  out_consumed_le (cs : List α) (cap : Nat) (n : Nat) (bytes : List Char)
      (h : cv.outConv cs cap = (CodecvtResult.incomplete, n, bytes) ∨
           cv.outConv cs cap = (CodecvtResult.ok, n, bytes) ∨
           cv.outConv cs cap = (CodecvtResult.noconv, n, bytes)) : n ≤ cs.length
  /-- [locale.codecvt.virtuals]/4: `noconv` consumes all intern characters. -/
  noconv_consumes_all (cs : List α) (cap : Nat) (n : Nat) (bytes : List Char)
      (h : cv.outConv cs cap = (CodecvtResult.noconv, n, bytes)) : n = cs.length
  /-- [locale.codecvt.virtuals]/4: `ok` from `out` consumes all intern
  characters. -/
  okout_consumes_all (cs : List α) (cap : Nat) (n : Nat) (bytes : List Char)
      (h : cv.outConv cs cap = (CodecvtResult.ok, n, bytes)) : n = cs.length

/-- The minimal `codecvt<char, char, mbstate_t>`-like facet ([locale.codecvt]):
identity conversion (`noconv`), one byte per character. -/
def Codecvt.identity : Codecvt Char Unit where
  encoding := 1
  inConv := fun bytes _ => if bytes.isEmpty then (CodecvtResult.ok, 0, []) else (CodecvtResult.noconv, bytes.length, bytes)
  outConv := fun cs _ => (CodecvtResult.noconv, cs.length, cs)
  unshift := fun _ => some []
  posOf := fun bytes k => ⟨(bytes.take k).length, ()⟩
  stateAfter := fun _ => ()

theorem CodecvtLaws.identity : CodecvtLaws (Codecvt.identity : Codecvt Char Unit) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bytes cap n out h
    simp only [Codecvt.identity] at h
    split at h <;> simp_all
  · intro bytes cap n out h
    simp only [Codecvt.identity] at h
    split at h <;> simp_all
  · intro bytes cap n out h
    simp only [Codecvt.identity] at h
    split at h <;> simp_all
  · intro cs cap n bytes h
    simp only [Codecvt.identity] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  · intro cs cap n bytes h
    simp only [Codecvt.identity] at h
    simp at h
    exact h.1.symm
  · intro cs cap n bytes h
    simp only [Codecvt.identity] at h
    cases h

/-! ## Offsets: `traits::off_type` and `traits::pos_type` for span buffers -/

/-- Model of `traits::off_type` (`char_traits<X>::off_type`,
[char.traits.typedefs]): a signed offset type with its representable range;
arithmetic outside `[lo, hi]` "would overflow" ([spanbuf.virtuals]/5). For a
span buffer `pos_type` is also an offset (`pos_type(off_type(sp))`,
[spanbuf.virtuals]/7). -/
structure OffLimits where
  lo : Int
  hi : Int
  lo_le_hi : lo ≤ hi

/-- The failure value `pos_type(off_type(-1))`. -/
def posFail : Int := -1

namespace OffLimits

/-- `x` is representable: `baseoff + off` does not overflow. -/
def inRange (L : OffLimits) (x : Int) : Bool := decide (L.lo ≤ x ∧ x ≤ L.hi)

/-- The `off_type` of a typical 64-bit implementation. -/
def int64 : OffLimits := ⟨-(2 ^ 63), 2 ^ 63 - 1, by omega⟩

/-- 64-bit bounds, written as literals. -/
theorem int64_bounds : int64.lo = -9223372036854775808 ∧ int64.hi = 9223372036854775807 := by
  decide

@[simp] theorem inRange_int64_small (x : Int)
    (h : -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807) :
    int64.inRange x = true := by
  refine decide_eq_true ?_
  rw [int64_bounds.1, int64_bounds.2]
  omega

theorem not_inRange_int64_pow : int64.inRange (2 ^ 63) = false := by
  simp only [inRange, int64]
  decide

end OffLimits

end CppStd.Iostreams.Part07
