import CppStd.Core

/-!
# Model of `basic_istream` ([istream])

The abstract state of `basic_istream<charT, traits>` and of the stream buffer it
reads from. Types defined in other subclauses that are not in `CppStd.Core`
(`char_traits`, `ios_base::iostate`, `basic_streambuf`, `locale`, `ios_base`
openmode/seekdir) get minimal local definitions here, each citing its owning
label. Everything is parametric in the implementation choices (`Impl`).
-/

namespace CppStd.Iostreams.Part04

/-! ## [char.traits] `char_traits<charT>` -/

/-- The parts of `char_traits<charT>` ([char.traits]) that `basic_istream`
relies on: the associated types and the `eof`, `eq`, `eq_int_type`,
`to_int_type`, `to_char_type` functions, with their specified properties. ([istream.general]/2). -/
structure Traits (C : Type) where
  /-- `traits::int_type` -/
  int_type : Type
  /-- `traits::pos_type` -/
  pos_type : Type
  /-- `traits::off_type` -/
  off_type : Type
  /-- `off_type(0)`, the offset used by `tellg()` -/
  zero_off : off_type
  /-- `pos_type(p) == pos_type(-1)`: whether a seek failed -/
  pos_eq : pos_type → pos_type → Bool
  /-- `traits::eof()` -/
  eof : int_type
  /-- `traits::eq(c, d)` -/
  eq : C → C → Bool
  /-- `traits::eq_int_type(a, b)` -/
  eq_int : int_type → int_type → Bool
  /-- `traits::to_int_type(c)` -/
  to_int : C → int_type
  /-- `traits::to_char_type(c)` -/
  to_char : int_type → C
  /-- `pos_type(-1)`: the value `tellg()` returns to indicate failure ([fpos]). -/
  pos_fail : pos_type
  /-- [char.traits.requirements]: `eq(c, c)` holds. -/
  eq_refl : ∀ c, eq c c = true
  /-- [char.traits.requirements]: `eq_int_type(c, c)` holds. -/
  eq_int_refl : ∀ i, eq_int i i = true
  /-- [char.traits.requirements]: `to_int_type(c)` never equals `eof()`. -/
  to_int_neq_eof : ∀ c, eq_int (to_int c) eof = false
  /-- [char.traits.requirements]: `eq_int_type(to_int_type(c), to_int_type(d))` is `eq(c, d)`. -/
  eq_int_to_int : ∀ c d, eq_int (to_int c) (to_int d) = eq c d
  /-- [char.traits.requirements]: `to_char_type(to_int_type(c))` is `c`. -/
  to_char_to_int : ∀ c, to_char (to_int c) = c
  /-- `charT()`: the null character stored after the characters extracted into
  an array by `get(s, n, delim)`, `getline(s, n, delim)` and `operator>>(charT (&)[N])`
  ([istream.unformatted]/9, /21, [istream.extractors]/9). -/
  null_char : C

/-- The contents of an array of `charT` after an extraction that stored `l`:
the stored characters followed by the null character `charT()`, which may be the
first position if no characters were extracted. ([istream.unformatted]/9). -/
def nullTerminate (T : Traits C) (l : List C) : List C := l ++ [T.null_char]

/-- [istream.unformatted]/9, /21, [istream.extractors]/9: the null character is stored
in the position right after the extracted characters. -/
theorem nullTerminate_length (T : Traits C) (l : List C) :
    (nullTerminate T l).length = l.length + 1 := List.length_append

/-- [istream.unformatted]/9, /21, [istream.extractors]/9: the last stored character is
`charT()`. -/
theorem nullTerminate_getLast? (T : Traits C) (l : List C) :
    (nullTerminate T l).getLast? = some T.null_char := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [nullTerminate]
    | cons b l =>
      simp only [nullTerminate]
      rw [List.cons_append, List.cons_append, List.getLast?_cons_cons]
      exact ih

/-- [istream.unformatted]/9, /21, [istream.extractors]/9: when no character was stored,
the null character is the first (and only) stored character. -/
theorem nullTerminate_nil (T : Traits C) : nullTerminate T [] = [T.null_char] := rfl

/-- Whether an `int_type` value is `traits::eof()`. ([istream.general]/2). -/
def isEof (T : Traits C) (c : T.int_type) : Bool := T.eq_int c T.eof

/-- [input.streams]: `traits::to_int_type(c)` never equals `traits::eof()` for a real character. ([istream.general]/3). -/
theorem isEof_to_int (T : Traits C) (c : C) : isEof T (T.to_int c) = false := T.to_int_neq_eof c

/-! ## [ios.iostate] `ios_base::iostate` -/

/-- `ios_base::iostate` ([ios.iostate]): the bits `eofbit`, `failbit`,
`badbit`; `goodbit` is the value with no bit set. Also the type of
`exceptions()`. ([istream.formatted.reqmts]/1). -/
structure Iostate where
  /-- `ios_base::eofbit` -/
  eof : Bool := false
  /-- `ios_base::failbit` -/
  fail : Bool := false
  /-- `ios_base::badbit` -/
  bad : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Iostate

/-- `ios_base::goodbit` ([istream.formatted.reqmts]/1). -/
def goodbit : Iostate := {}
/-- `ios_base::eofbit` ([istream.formatted.reqmts]/1). -/
def eofbit : Iostate := { eof := true }
/-- `ios_base::failbit` ([istream.formatted.reqmts]/1). -/
def failbit : Iostate := { fail := true }
/-- `ios_base::badbit` ([istream.formatted.reqmts]/1). -/
def badbit : Iostate := { bad := true }
/-- `failbit | eofbit` ([istream.sentry]/2). -/
def eofFail : Iostate := { eof := true, fail := true }
/-- `failbit | badbit`: the bits tested by `fail()`. ([istream.formatted.reqmts]/1). -/
def failBad : Iostate := { fail := true, bad := true }
/-- Bitwise or (`|`) of two states. ([istream.formatted.reqmts]/1). -/
def or (a b : Iostate) : Iostate :=
  ⟨a.eof || b.eof, a.fail || b.fail, a.bad || b.bad⟩
/-- Bitwise and (`&`) of two states. ([istream.formatted.reqmts]/1). -/
def and (a b : Iostate) : Iostate :=
  ⟨a.eof && b.eof, a.fail && b.fail, a.bad && b.bad⟩
/-- The state is not `goodbit`. ([istream.formatted.reqmts]/1). -/
def nonzero (a : Iostate) : Bool := a.eof || a.fail || a.bad
/-- `rdstate() & ~bit` ([istream.formatted.reqmts]/1). -/
def clear (a b : Iostate) : Iostate :=
  ⟨a.eof && !b.eof, a.fail && !b.fail, a.bad && !b.bad⟩

/-- [input.streams]: `a & b` is nonzero iff the two states share a bit. ([istream.general]/3). -/
theorem and_nonzero_iff (a b : Iostate) : (a.and b).nonzero = true ↔
    (a.eof && b.eof = true) ∨ (a.fail && b.fail = true) ∨ (a.bad && b.bad = true) := by
  cases a with | mk ae af ab => cases b with | mk be bf bb =>
    cases ae <;> cases be <;> cases af <;> cases bf <;> cases ab <;> cases bb <;> simp [and, nonzero]

/-- [input.streams]: `a | b` is nonzero iff one of them is. ([istream.general]/3). -/
theorem or_nonzero_iff (a b : Iostate) : (a.or b).nonzero = true ↔ a.nonzero = true ∨ b.nonzero = true := by
  simp only [or, nonzero, Bool.or_eq_true]; cases a.eof <;> cases b.eof <;> cases a.fail <;>
    cases b.fail <;> cases a.bad <;> cases b.bad <;> simp

/-- [input.streams]: `a | failbit` has the `fail` bit set. ([istream.general]/3). -/
theorem or_fail (a b : Iostate) : (a.or b).fail = (a.fail || b.fail) := rfl

/-- [input.streams]: `a | eofbit` has the `eof` bit set. ([istream.general]/3). -/
theorem or_eof (a b : Iostate) : (a.or b).eof = (a.eof || b.eof) := rfl

/-- [input.streams]: `a | badbit` has the `bad` bit set. ([istream.general]/3). -/
theorem or_bad (a b : Iostate) : (a.or b).bad = (a.bad || b.bad) := rfl

/-- [input.streams]: `goodbit` is the unit of `|`. ([istream.general]/3). -/
theorem or_goodbit (a : Iostate) : a.or goodbit = a := by
  cases a with
  | mk e f b => simp [or, goodbit]

/-- [input.streams]: `goodbit & a = a`. ([istream.general]/3). -/
theorem clear_goodbit (a : Iostate) : a.clear goodbit = a := by
  cases a with | mk e f b => simp [clear, goodbit]

end Iostate

/-! ## [ios.openmode], [ios.seekdir] -/

/-- `ios_base::openmode` ([ios.openmode]). ([istream.unformatted]/42). -/
structure Openmode where
  app : Bool := false
  ate : Bool := false
  binary : Bool := false
  inp : Bool := false
  out : Bool := false
  trunc : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `ios_base::in`. ([istream.unformatted]/42). -/
def Openmode.iosIn : Openmode := { inp := true }

/-- `ios_base::seekdir` ([ios.seekdir]): `beg`, `cur`, `end`. ([istream.unformatted]/44). -/
inductive Seekdir where
  | beg | cur | end
  deriving Repr, DecidableEq, Inhabited

/-! ## [locale.ctype], [ios.base.locales] -/

/-- The `locale` imbued in a stream (`getloc()`, the private member `loc` of
`basic_ios`), restricted to the `ctype<charT>` facet members the input
functions use. ([istream.sentry]/3). -/
structure Locale (C : Type) where
  /-- `use_facet<ctype<charT>>(loc).is(ctype.space, c) != 0`: `c` is a whitespace character. -/
  isSpace : C → Bool
  /-- `use_facet<ctype<charT>>(loc).widen(c)`. -/
  widen : Char → C

/-! ## [ios.base.storage] The tied output stream -/

/-- The output stream pointed to by `tie()`, restricted to the state the
`sentry` constructor observes: its put area. ([istream.sentry]/2). -/
structure Tie (C : Type) where
  /-- Characters in the put area, not yet flushed. -/
  putArea : List C := []
  deriving Repr, DecidableEq, Inhabited

/-- `is.tie()->flush()`: the put area is delivered to the output sequence. ([istream.sentry]/2). -/
def Tie.flush (t : Tie C) : Tie C := { t with putArea := [] }

/-! ## Implementation choices -/

/-- Implementation-defined quantities of this subclause. ([istream.general]/2). -/
structure Impl where
  /-- `numeric_limits<streamsize>::max()` ([support.limits]). -/
  streamsizeMax : Int
  streamsizeMax_pos : 0 < streamsizeMax
  /-- [istream.sentry]/3: the implementation may suppress the call to
  `is.tie()->flush()` when the put area of `is.tie()` is empty; whether it
  does so. -/
  suppressEmptyTieFlush : Bool

/-! ## Exceptions -/

/-- An exception propagated out of an input function. ([istream.formatted.reqmts]/1). -/
inductive Exn (E : Type) where
  /-- `ios_base::failure` thrown by `setstate` ([iostate.flags]). -/
  | failure : Exn E
  /-- An exception thrown during input, rethrown because
  `(exceptions() & badbit) != 0`. -/
  | input (e : E) : Exn E
  deriving Repr, Inhabited

/-! ## [streambuf] `basic_streambuf<charT, traits>` -/

/-- The stream buffer interface used by `basic_istream` ([streambuf.pub.get],
[streambuf.pub.pback], [streambuf.pub.put], [streambuf.virtuals]). `S` is the
abstract state of a buffer object. Every operation that can throw returns
`Except E`; `in_avail()` is a pure query. ([istream.general]/3). -/
structure Streambuf (C : Type) (T : Traits C) (E : Type) where
  /-- Abstract state of a `basic_streambuf` object. -/
  S : Type
  /-- `rdbuf()->sgetc()`: the current character, without advancing; `eof()` if none. -/
  sgetc : S → Except E T.int_type
  /-- `rdbuf()->sbumpc()`: the current character, advancing; `eof()` if none. -/
  sbumpc : S → Except E (T.int_type × S)
  /-- `rdbuf()->sputbackc(c)`; returns `eof()` on failure. -/
  sputbackc : C → S → Except E (T.int_type × S)
  /-- `rdbuf()->sungetc()`; returns `eof()` on failure. -/
  sungetc : S → Except E (T.int_type × S)
  /-- `rdbuf()->in_avail()`. -/
  in_avail : S → Int
  /-- `rdbuf()->pubsync()`; `-1` on failure. -/
  pubsync : S → Except E (Int × S)
  /-- `rdbuf()->pubseekoff(off, dir, which)`; `pos_type(-1)` on failure. -/
  pubseekoff : T.off_type → Seekdir → Openmode → S → Except E (T.pos_type × S)
  /-- `rdbuf()->pubseekpos(pos, which)`; `pos_type(-1)` on failure. -/
  pubseekpos : T.pos_type → Openmode → S → Except E (T.pos_type × S)
  /-- `sb->sputc(c)` on a second buffer; `eof()` on failure. -/
  sputc : C → S → Except E (T.int_type × S)
  /-- "One `sbumpc()` step forward": `step s' s` when `s'` is a state reachable from `s` by extracting a character. -/
  step : S → S → Prop
  /-- Only finitely many backward steps exist: loops that extract characters terminate. -/
  step_wf : WellFounded step
  /-- A successful `sbumpc()` is a step forward. -/
  sbumpc_step : ∀ s s' c, sbumpc s = .ok (c, s') → step s' s
  /-- If `sgetc()` returns a character, `sbumpc()` returns the same character. -/
  sgetc_sbumpc : ∀ s c, sgetc s = .ok c → isEof T c = false →
      ∃ s', sbumpc s = .ok (c, s')
  /-- If `sbumpc()` returns a character, it is the one `sgetc()` returns. -/
  sbumpc_sgetc : ∀ s c s', sbumpc s = .ok (c, s') → isEof T c = false → sgetc s = .ok c

namespace Streambuf

/-- Step relation lifted to optional buffer states (`none` is never a successor). ([istream.general]/3). -/
def stepOpt (B : Streambuf C T E) : Option B.S → Option B.S → Prop :=
  fun a b => ∃ s s', a = some s' ∧ b = some s ∧ B.step s' s

/-- [input.streams]: every sequence of single buffer steps terminates (no buffer state has an infinite predecessor chain). ([istream.general]/3). -/
theorem stepOpt_wf (B : Streambuf C T E) : WellFounded B.stepOpt := by
  apply WellFounded.intro
  intro a
  match a with
  | none =>
    exact Acc.intro _ (fun b hb => by
      simp only [stepOpt] at hb
      obtain ⟨_, _, _, h2, _⟩ := hb
      simp at h2)
  | some s =>
    refine Acc.recOn (B.step_wf.apply s) (motive := fun s _ => Acc B.stepOpt (some s)) ?_
    intro s' _ ih
    refine Acc.intro _ (fun b hb => ?_)
    simp only [stepOpt] at hb
    obtain ⟨t, t', ht, ht', hst⟩ := hb
    subst ht
    rw [Option.some.injEq] at ht'
    subst ht'
    exact ih t' hst

/-- Reflexive-transitive closure of `stepOpt`: `Reach a b` holds when `b`'s
buffer state can be obtained from `a`'s by zero or more forward steps. ([istream.general]/3). -/
inductive Reach (B : Streambuf C T E) : Option B.S → Option B.S → Prop where
  /-- No step. -/
  | refl (a : Option B.S) : B.Reach a a
  /-- One more forward step. -/
  | step {a b c : Option B.S} : B.stepOpt c b → B.Reach a b → B.Reach a c

/-- [istream.general]/3: reachability of buffer states by single steps is transitive. -/
theorem Reach.trans {B : Streambuf C T E} {a b c : Option B.S} (h₁ : B.Reach a b) (h₂ : B.Reach b c) :
    B.Reach a c := by
  revert h₁
  induction h₂ with
  | refl => intro h₁; exact h₁
  | step hs h ih => intro h₁; exact .step hs (ih h₁)

/-- [istream.general]/3: a single buffer step makes the new state reachable from the old one. -/
theorem stepOpt_reach {B : Streambuf C T E} {a b : Option B.S} (h : B.stepOpt b a) : B.Reach a b :=
  .step h (.refl _)

end Streambuf

/-! ## [basic.ios] The stream state -/

/-- Abstract state of a `basic_istream<charT, traits>` object: the `basic_ios`
subobject (`rdbuf()`, `rdstate()`, `exceptions()`, the `skipws` flag,
`width()`, `tie()`, the imbued locale `loc`) and the `gcount()` counter. ([istream.general]/2). -/
structure Istream (C : Type) (T : Traits C) (E : Type) (B : Streambuf C T E) where
  /-- `rdbuf()` -/
  rdbuf : Option B.S
  /-- `rdstate()` -/
  rdstate : Iostate := Iostate.goodbit
  /-- `exceptions()` -/
  exceptions : Iostate := Iostate.goodbit
  /-- `(flags() & ios_base::skipws) != 0` -/
  skipws : Bool := true
  /-- `width()` -/
  width : Nat := 0
  /-- `tie()` -/
  tie : Option (Tie C) := none
  /-- The imbued locale, `getloc()` (the private member `loc` of `basic_ios`). -/
  loc : Locale C
  /-- The value returned by `gcount()`. -/
  gcount : Nat := 0

namespace Istream

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-- `good()`: `rdstate() == goodbit` ([ios.iostate]). ([istream.sentry]/2). -/
def good (is : Istream C T E B) : Bool := is.rdstate = Iostate.goodbit

/-- `eof()`: `rdstate() & eofbit` nonzero. ([istream.sentry]/2). -/
def eof (is : Istream C T E B) : Bool := is.rdstate.eof

/-- `bad()`: `rdstate() & badbit` nonzero. ([istream.formatted.reqmts]/1). -/
def bad (is : Istream C T E B) : Bool := is.rdstate.bad

/-- `fail()`: `rdstate() & (failbit | badbit)` nonzero. ([istream.sentry]/2). -/
def fail (is : Istream C T E B) : Bool := is.rdstate.fail || is.rdstate.bad

/-- [input.streams]: `good()` holds iff the state is `goodbit`. ([istream.general]/3). -/
theorem good_iff (is : Istream C T E B) : is.good = true ↔ is.rdstate = Iostate.goodbit := by
  simp only [good, decide_eq_true_iff]

/-- [input.streams]: `good()` fails iff `fail()` or `eof()` holds. ([istream.general]/3). -/
theorem not_good_iff_fail_or (is : Istream C T E B) : is.good = false ↔ is.fail = true ∨ is.eof = true := by
  simp only [good, fail, eof, Bool.or_eq_true]
  cases is.rdstate with
  | mk e f b => cases e <;> cases f <;> cases b <;> simp [Iostate.goodbit]

/-- `clear(state)`: `rdstate()` becomes `state`; throws `ios_base::failure` if
`(exceptions() & state) != 0` ([basic.ios.members], [iostate.flags]). ([istream.formatted.reqmts]/1). -/
def clear (s : Iostate) (is : Istream C T E B) : Istream C T E B × Option (Exn E) :=
  let is' := { is with rdstate := s }
  (is', if (is.exceptions.and s).nonzero then some .failure else none)

/-- `setstate(state)`: calls `rdstate(rdstate() | state)`; throws
`ios_base::failure` if `(exceptions() & (rdstate() | state)) != 0`. ([istream.general]/3). -/
def setstate (s : Iostate) (is : Istream C T E B) : Istream C T E B × Option (Exn E) :=
  clear (is.rdstate.or s) is

/-- [input.streams]: with an empty exception mask, `clear()` never throws. ([istream.general]/3). -/
theorem clear_noThrow {is : Istream C T E B} (h : is.exceptions = Iostate.goodbit) (s : Iostate) :
    (clear s is).2 = none := by
  simp only [clear, h, Iostate.and, Iostate.goodbit, Iostate.nonzero]
  cases s with | mk e f b => simp

/-- [input.streams]: with an empty exception mask, `setstate()` never throws. ([istream.general]/3). -/
theorem setstate_noThrow {is : Istream C T E B} (h : is.exceptions = Iostate.goodbit) (s : Iostate) :
    (setstate s is).2 = none := clear_noThrow h _

/-- [input.streams]: `clear()` leaves `rdbuf()` unchanged. ([istream.general]/3). -/
theorem clear_rdbuf (s : Iostate) (is : Istream C T E B) : (clear s is).1.rdbuf = is.rdbuf := rfl

/-- [input.streams]: `setstate()` leaves `rdbuf()` unchanged. ([istream.general]/3). -/
theorem setstate_rdbuf (s : Iostate) (is : Istream C T E B) : (setstate s is).1.rdbuf = is.rdbuf := by
  simp only [setstate, clear_rdbuf]

/-- [input.streams]: `clear(s)` sets `rdstate()` to `s`. ([istream.general]/3). -/
theorem clear_rdstate (s : Iostate) (is : Istream C T E B) : (clear s is).1.rdstate = s := by
  simp only [clear]

/-- [input.streams]: `setstate(s)` sets `rdstate()` to `rdstate() | s`. ([istream.general]/3). -/
theorem setstate_rdstate (s : Iostate) (is : Istream C T E B) :
    (setstate s is).1.rdstate = is.rdstate.or s := by
  simp only [setstate, clear_rdstate]

/-- [input.streams]: `clear(s)` throws `ios_base::failure` iff `exceptions() & s` is nonzero. ([istream.general]/3). -/
theorem clear_throws_iff (s : Iostate) (is : Istream C T E B) :
    (clear s is).2 = some (Exn.failure : Exn E) ↔ (is.exceptions.and s).nonzero = true := by
  simp only [clear]
  split <;> rename_i h <;> simp [h]

/-- [input.streams]: `setstate(s)` throws `ios_base::failure` iff `exceptions() & (rdstate() | s)` is nonzero. ([istream.general]/3). -/
theorem setstate_throws_iff (s : Iostate) (is : Istream C T E B) :
    (setstate s is).2 = some (Exn.failure : Exn E) ↔
      (is.exceptions.and (is.rdstate.or s)).nonzero = true := by
  simp only [setstate, clear_throws_iff]

/-- `widen('\n')`: the delimiter used by the two-argument `get` and `getline`. ([istream.unformatted]/11). -/
def newline (is : Istream C T E B) : C := is.loc.widen '\n'

/-- `rdbuf()->sgetc()`. A null `rdbuf()` behaves as an empty sequence. ([istream.general]/3). -/
def sgetc (is : Istream C T E B) : Except E T.int_type :=
  match is.rdbuf with
  | none => .ok T.eof
  | some sb => B.sgetc sb

/-- `rdbuf()->sbumpc()`, updating `rdbuf()`. A null `rdbuf()` behaves as an empty sequence. ([istream.general]/3). -/
def sbumpc (is : Istream C T E B) : Except E (T.int_type × Istream C T E B) :=
  match is.rdbuf with
  | none => .ok (T.eof, is)
  | some sb => (B.sbumpc sb).map fun (c, sb') => (c, { is with rdbuf := some sb' })

/-- `rdbuf()->sputbackc(c)`. ([istream.unformatted]/35). -/
def sputbackc (c : C) (is : Istream C T E B) : Except E (T.int_type × Istream C T E B) :=
  match is.rdbuf with
  | none => .ok (T.eof, is)
  | some sb => (B.sputbackc c sb).map fun (r, sb') => (r, { is with rdbuf := some sb' })

/-- `rdbuf()->sungetc()`. ([istream.unformatted]/37). -/
def sungetc (is : Istream C T E B) : Except E (T.int_type × Istream C T E B) :=
  match is.rdbuf with
  | none => .ok (T.eof, is)
  | some sb => (B.sungetc sb).map fun (r, sb') => (r, { is with rdbuf := some sb' })

/-- `rdbuf()->pubsync()`. ([istream.unformatted]/39). -/
def pubsync (is : Istream C T E B) : Except E (Int × Istream C T E B) :=
  match is.rdbuf with
  | none => .ok (-1, is)
  | some sb => (B.pubsync sb).map fun (r, sb') => (r, { is with rdbuf := some sb' })

/-- `rdbuf()->pubseekoff(off, dir, which)`. ([istream.unformatted]/41). -/
def pubseekoff (off : T.off_type) (dir : Seekdir) (which : Openmode) (is : Istream C T E B) :
    Except E (T.pos_type × Istream C T E B) :=
  match is.rdbuf with
  | none => .ok (T.pos_fail, is)
  | some sb => (B.pubseekoff off dir which sb).map fun (p, sb') => (p, { is with rdbuf := some sb' })

/-- `rdbuf()->pubseekpos(pos, which)`. ([istream.unformatted]/42). -/
def pubseekpos (pos : T.pos_type) (which : Openmode) (is : Istream C T E B) :
    Except E (T.pos_type × Istream C T E B) :=
  match is.rdbuf with
  | none => .ok (T.pos_fail, is)
  | some sb => (B.pubseekpos pos which sb).map fun (p, sb') => (p, { is with rdbuf := some sb' })

/-- `rdbuf()->in_avail()`; a null `rdbuf()` reports no characters. ([istream.unformatted]/33). -/
def in_avail (is : Istream C T E B) : Int :=
  match is.rdbuf with
  | none => 0
  | some sb => B.in_avail sb

/-- Step relation on streams: the stream buffer moved one extraction step forward. ([istream.general]/3). -/
def stepB (is' is : Istream C T E B) : Prop := B.stepOpt is'.rdbuf is.rdbuf

/-- [input.streams]: the stream-level single step is well founded. ([istream.general]/3). -/
theorem stepB_wf : WellFounded (@stepB C T E B) := by
  apply WellFounded.intro
  intro is
  refine Acc.recOn ((Streambuf.stepOpt_wf B).apply is.rdbuf)
    (motive := fun a _ => ∀ is, is.rdbuf = a → Acc (@stepB C T E B) is) ?_ is rfl
  intro a _ ih is' hb
  refine Acc.intro _ (fun b hstep => ?_)
  exact ih b.rdbuf (hb ▸ hstep) b rfl

/-- [input.streams]: with a null buffer, `sgetc()` returns `traits::eof()`. ([istream.general]/3). -/
theorem sgetc_none {is : Istream C T E B} (hb : is.rdbuf = none) : sgetc is = .ok (T.eof) := by
  cases is with
  | mk rdbuf _ _ _ _ _ _ _ => cases rdbuf with
    | none => rfl
    | some sb => exact absurd hb (by simp)

/-- [input.streams]: with a null buffer, `sbumpc()` returns `traits::eof()`. ([istream.general]/3). -/
theorem sbumpc_none {is : Istream C T E B} (hb : is.rdbuf = none) : sbumpc is = .ok (T.eof, is) := by
  cases is with
  | mk rdbuf _ _ _ _ _ _ _ => cases rdbuf with
    | none => rfl
    | some sb => exact absurd hb (by simp)

/-- [istream.general]/3: with a non-null buffer, `sbumpc()` is `rdbuf()->sbumpc()`. -/
theorem sbumpc_some {is : Istream C T E B} {sb : B.S} (hb : is.rdbuf = some sb) :
    sbumpc is = (B.sbumpc sb).map fun (c, sb') => (c, { is with rdbuf := some sb' }) := by
  cases is with
  | mk rdbuf _ _ _ _ _ _ _ => cases rdbuf with
    | none => exact absurd hb (by simp)
    | some sb' =>
      have hb' := Option.some.inj hb
      subst hb'
      rfl

/-- [istream.general]/3: with a non-null buffer, `sgetc()` is `rdbuf()->sgetc()`. -/
theorem sgetc_some {is : Istream C T E B} {sb : B.S} (hb : is.rdbuf = some sb) :
    sgetc is = B.sgetc sb := by
  cases is with
  | mk rdbuf _ _ _ _ _ _ _ => cases rdbuf with
    | none => exact absurd hb (by simp)
    | some sb' =>
      have hb' := Option.some.inj hb
      subst hb'
      rfl

/-- `sbumpc()` changes only `rdbuf()`. ([istream.general]/3). -/
theorem sbumpc_preserves {is is' : Istream C T E B} {c} (h : sbumpc is = .ok (c, is')) :
    is'.rdstate = is.rdstate ∧ is'.exceptions = is.exceptions ∧ is'.skipws = is.skipws ∧
      is'.width = is.width ∧ is'.tie = is.tie ∧ is'.loc = is.loc ∧ is'.gcount = is.gcount := by
  match hb : is.rdbuf with
  | none => rw [sbumpc_none hb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain rfl := h.2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some sb =>
    rw [sbumpc_some hb] at h
    cases hs : B.sbumpc sb with
    | error e => rw [hs] at h; simp only [Except.map] at h; simp at h
    | ok p =>
      rw [hs] at h
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain rfl := h.2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A successful `sbumpc()` that did not return `eof()` is a step forward. ([istream.general]/3). -/
theorem sbumpc_step {is is' : Istream C T E B} {c} (h : sbumpc is = .ok (c, is'))
    (he : isEof T c = false) : stepB is' is := by
  simp only [stepB]
  match hb : is.rdbuf with
  | none =>
    rw [sbumpc_none hb] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1] at he
    simp [isEof, T.eq_int_refl] at he
  | some sb =>
    rw [sbumpc_some hb] at h
    cases hs : B.sbumpc sb with
    | error e => rw [hs] at h; simp only [Except.map] at h; simp at h
    | ok p =>
      rw [hs] at h
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      show B.stepOpt (some p.2) (some sb)
      exact ⟨sb, p.2, rfl, rfl, B.sbumpc_step sb p.2 p.1 hs⟩

/-- A successful `sbumpc()` that did not hit `eof()` extracts the character `sgetc()` showed. ([istream.general]/3). -/
theorem sbumpc_sgetc {is is' : Istream C T E B} {c c'} (h : sbumpc is = .ok (c, is'))
    (hg : sgetc is = .ok c') (he : isEof T c = false) : c = c' := by
  match hb : is.rdbuf with
  | none =>
    rw [sbumpc_none hb] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1] at he
    simp [isEof, T.eq_int_refl] at he
  | some sb =>
    rw [sbumpc_some hb] at h
    rw [sgetc_some hb] at hg
    cases hs : B.sbumpc sb with
    | error e => rw [hs] at h; simp only [Except.map] at h; simp at h
    | ok p =>
      rw [hs] at h
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1] at he
      rw [B.sbumpc_sgetc sb p.1 p.2 hs he] at hg
      simp only [Except.ok.injEq] at hg
      exact h.1.symm.trans hg

end Istream

end CppStd.Iostreams.Part04
