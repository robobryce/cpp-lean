import CppStd.Iostreams.Part04.Directives

/-!
# `basic_istream`: general, constructors, assignment and swap

[istream.general], [istream.cons], [istream.assign]. The abstract state of a
`basic_istream` is `Istream` (see `Model.lean`); this file gives the class's
two groups of input functions, the constructor via `basic_ios::init()`, the
move constructor, the destructor, the move assignment and `swap`.
-/

namespace CppStd.Iostreams.Part04

open Iostate

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-! ### [istream.general] -/

/-- [istream.general]/3. An input function (stream in, stream / exception /
result out) *obtains its input through the stream buffer* if, whenever it
leaves the stream changed, the new buffer state is reachable from the old one
by steps of the buffer (`sbumpc()` / `sgetc()` never move backwards), i.e.
its effect on the stream goes through `rdbuf()->sbumpc()` or
`rdbuf()->sgetc()`. -/
def ObtainsInputViaBuffer (f : Istream C T E B → Istream C T E B × Option (Exn E) × α) : Prop :=
  ∀ is, B.Reach is.rdbuf (f is).1.rdbuf

/-- Clearing `eofbit` does not move the stream buffer. ([istream.formatted.reqmts]/1). -/
theorem Istream.stepB_refl_start (o : InputFnOpts) (is : Istream C T E B) :
    B.Reach is.rdbuf (InputFnOpts.start o is).rdbuf := by
  rw [start_rdbuf]
  exact @Streambuf.Reach.refl C T E B _

/-- [istream.general]/3: a *formatted input function* (an extractor) is an
input function following the common protocol of [istream.formatted.reqmts]:
a `sentry` with `noskipws == false`, no change of `gcount()`. -/
def FormattedInputFunction (impl : Impl)
    (f : Istream C T E B → Istream C T E B × Option (Exn E) × α) : Prop :=
  ∃ body ret, f = fun is => inputFunction impl formattedOpts body ret is

/-- [istream.general]/3: an *unformatted input function* is an input function
following the common protocol of [istream.unformatted]/1: a `sentry` with
`noskipws == true`, the number of extracted characters stored in `gcount()`. -/
def UnformattedInputFunction (impl : Impl)
    (f : Istream C T E B → Istream C T E B × Option (Exn E) × α) : Prop :=
  ∃ body ret, f = fun is => inputFunction impl unformattedOpts body ret is

/-- [istream.general]/3. Every input function written with the common protocol
obtains its input through the stream buffer provided its body does. -/
theorem inputFunction_obtains_via_buffer (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α)
    (hb : ∀ is, B.Reach is.rdbuf (body is).rdbuf) :
    ObtainsInputViaBuffer (inputFunction impl o body abortRet) := by
  intro is
  simp only [inputFunction]
  split
  · rw [(setGcount_preserves o 0 _).1]
    exact (Istream.stepB_refl_start o is).trans
      ((sentry_reach impl (InputFnOpts.start o is) o.noskipws).trans (@Streambuf.Reach.refl C T E B _))
  · split
    · rw [(finishInput_rdbuf o (body (sentry impl (o.start is) o.noskipws).stream) _).1]
      exact (Istream.stepB_refl_start o is).trans ((sentry_reach impl (InputFnOpts.start o is) o.noskipws).trans
        (hb (sentry impl (InputFnOpts.start o is) o.noskipws).stream))
    · rw [(setGcount_preserves o 0 _).1]
      exact (Istream.stepB_refl_start o is).trans
        ((sentry_reach impl (InputFnOpts.start o is) o.noskipws).trans (@Streambuf.Reach.refl C T E B _))

/-! ### [istream.cons] -/

/-- [istream.cons]/1 with the `basic_ios::init()` effects table
([basic.ios.cons]): `basic_istream(sb)` initializes the `basic_ios` base class
with `init(sb)`: `rdbuf()` is `sb`, `tie()` is null, `rdstate()` is `goodbit`
if `sb` is not null and `badbit` otherwise, `exceptions()` is `goodbit`,
`flags()` is `skipws | dec` (so `skipws` is set), `width()` is 0, and the
locale is the default one (passed as a parameter). -/
def basic_ios_init (sb : Option B.S) (defaultLocale : Locale C) : Istream C T E B :=
  { rdbuf := sb
    rdstate := if sb.isNone then Iostate.badbit else Iostate.goodbit
    exceptions := Iostate.goodbit
    skipws := true
    width := 0
    tie := none
    loc := defaultLocale
    gcount := 0 }

/-- [istream.cons]/1: `explicit basic_istream(basic_streambuf<charT, traits>* sb)`. -/
def basic_istream (sb : Option B.S) (defaultLocale : Locale C) : Istream C T E B :=
  basic_ios_init sb defaultLocale

/-- [istream.cons]/2: `gcount() == 0` after construction. -/
theorem basic_istream_gcount (sb : Option B.S) (l : Locale C) :
    (basic_istream sb l).gcount = 0 := rfl

/-- [basic.ios.cons] effects table: `rdbuf() == sb`. ([istream.cons]/1-3). -/
theorem basic_istream_rdbuf (sb : Option B.S) (l : Locale C) :
    (basic_istream sb l).rdbuf = sb := rfl

/-- [basic.ios.cons] effects table: `rdstate()` is `badbit` for a null buffer. ([istream.cons]/1-3). -/
theorem basic_istream_rdstate_null (l : Locale C) :
    (basic_istream (none : Option B.S) l).rdstate = Iostate.badbit := rfl

/-- [basic.ios.cons] effects table: `rdstate()` is `goodbit` for a non-null buffer. ([istream.cons]/1-3). -/
theorem basic_istream_rdstate_some (sb : B.S) (l : Locale C) :
    (basic_istream (some sb) l).rdstate = Iostate.goodbit := rfl

/-- [basic.ios.cons] effects table: `exceptions() == goodbit`. ([istream.cons]/1-3). -/
theorem basic_istream_exceptions (sb : Option B.S) (l : Locale C) :
    (basic_istream sb l).exceptions = Iostate.goodbit := rfl

/-- [basic.ios.cons] effects table: `flags() == skipws | dec`, so `skipws` is set. ([istream.cons]/1-3). -/
theorem basic_istream_skipws (sb : Option B.S) (l : Locale C) :
    (basic_istream sb l).skipws = true := rfl

/-- [basic.ios.cons] effects table: `width() == 0`. ([istream.cons]/1-3). -/
theorem basic_istream_width (sb : Option B.S) (l : Locale C) :
    (basic_istream sb l).width = 0 := rfl

/-- [basic.ios.cons] effects table: `tie() == 0`. ([istream.cons]/1-3). -/
theorem basic_istream_tie (sb : Option B.S) (l : Locale C) :
    (basic_istream sb l).tie = (none : Option (Tie C)) := rfl

/-- [basic.ios.cons] `basic_ios::move(rhs)`: `*this` gets the state `rhs` had,
except that `rdbuf()` is null. ([istream.cons]/3). -/
def basic_ios_move (rhs : Istream C T E B) : Istream C T E B :=
  { rhs with rdbuf := none }

/-- [istream.cons]/3: `basic_istream(basic_istream&& rhs)` default constructs
the base class, copies `gcount()` from `rhs`, calls `basic_ios::move(rhs)` and
sets `rhs.gcount()` to 0 (`rhs.tie()` becomes null, `rhs.rdbuf()` is kept).
Returns the new object and `rhs` afterwards. -/
def moveCtor (rhs : Istream C T E B) : Istream C T E B × Istream C T E B :=
  (⟨none, rhs.rdstate, rhs.exceptions, rhs.skipws, rhs.width, rhs.tie, rhs.loc, rhs.gcount⟩,
    ⟨rhs.rdbuf, rhs.rdstate, rhs.exceptions, rhs.skipws, rhs.width, none, rhs.loc, 0⟩)

/-- [istream.cons]/3: the new object copies `gcount()` from `rhs`. -/
theorem moveCtor_gcount (rhs : Istream C T E B) : (moveCtor rhs).1.gcount = rhs.gcount := rfl

/-- [istream.cons]/3: the new object has `rhs`'s error state, mask and flags. -/
theorem moveCtor_state (rhs : Istream C T E B) :
    (moveCtor rhs).1.rdstate = rhs.rdstate ∧ (moveCtor rhs).1.exceptions = rhs.exceptions ∧
      (moveCtor rhs).1.skipws = rhs.skipws ∧ (moveCtor rhs).1.width = rhs.width ∧
      (moveCtor rhs).1.loc = rhs.loc := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [basic.ios.cons] `move`: the new object's `rdbuf()` is null. ([istream.cons]/3). -/
theorem moveCtor_rdbuf (rhs : Istream C T E B) : (moveCtor rhs).1.rdbuf = none := rfl

/-- [istream.cons]/3: `rhs.gcount()` is 0 afterwards. -/
theorem moveCtor_rhs_gcount (rhs : Istream C T E B) : (moveCtor rhs).2.gcount = 0 := rfl

/-- [basic.ios.cons] `move`: `rhs.rdbuf()` is unchanged and `rhs.tie()` is null. ([istream.cons]/3). -/
theorem moveCtor_rhs (rhs : Istream C T E B) :
    (moveCtor rhs).2.rdbuf = rhs.rdbuf ∧ (moveCtor rhs).2.tie = none ∧
      (moveCtor rhs).2.rdstate = rhs.rdstate := ⟨rfl, rfl, rfl⟩

/-- [istream.cons]/4: the destructor `~basic_istream()` performs no operations
of `rdbuf()`: its effect does not depend on the buffer. -/
def basic_istream_dtor (is : Istream C T E B) : PUnit := PUnit.unit

/-- [istream.cons]/4: the destructor's behaviour is independent of `rdbuf()`. -/
theorem basic_istream_dtor_rdbuf (is : Istream C T E B) (sb : Option B.S) :
    basic_istream_dtor is = basic_istream_dtor { is with rdbuf := sb } := rfl

/-! ### [istream.assign] -/

/-- [basic.ios.cons] `swap`: the states of `*this` and `rhs` are exchanged,
except that each `rdbuf()` keeps its value. ([istream.assign]/3). -/
def basic_ios_swap (rhs is : Istream C T E B) : Istream C T E B :=
  ⟨is.rdbuf, rhs.rdstate, rhs.exceptions, rhs.skipws, rhs.width, rhs.tie, rhs.loc, is.gcount⟩

/-- [istream.assign]/3: `swap(rhs)` calls `basic_ios::swap(rhs)` and exchanges
the values returned by `gcount()` and `rhs.gcount()`. Returns `*this` and
`rhs` afterwards. -/
def swap (rhs is : Istream C T E B) : Istream C T E B × Istream C T E B :=
  (⟨is.rdbuf, rhs.rdstate, rhs.exceptions, rhs.skipws, rhs.width, rhs.tie, rhs.loc, rhs.gcount⟩,
    ⟨rhs.rdbuf, is.rdstate, is.exceptions, is.skipws, is.width, is.tie, is.loc, is.gcount⟩)

/-- [istream.assign]/3: `swap` exchanges `gcount()`. -/
theorem swap_gcount (rhs is : Istream C T E B) :
    (swap rhs is).1.gcount = rhs.gcount ∧ (swap rhs is).2.gcount = is.gcount := ⟨rfl, rfl⟩

/-- [istream.assign]/3: `swap` leaves each `rdbuf()` in place. -/
theorem swap_rdbuf (rhs is : Istream C T E B) :
    (swap rhs is).1.rdbuf = is.rdbuf ∧ (swap rhs is).2.rdbuf = rhs.rdbuf := ⟨rfl, rfl⟩

/-- [istream.assign]/3: `swap` exchanges the `basic_ios` state (error state,
mask, flags, width, tie, locale). -/
theorem swap_state (rhs is : Istream C T E B) :
    (swap rhs is).1.rdstate = rhs.rdstate ∧ (swap rhs is).1.exceptions = rhs.exceptions ∧
      (swap rhs is).1.skipws = rhs.skipws ∧ (swap rhs is).1.width = rhs.width ∧
      (swap rhs is).1.tie = rhs.tie ∧ (swap rhs is).1.loc = rhs.loc ∧
      (swap rhs is).2.rdstate = is.rdstate := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- [istream.assign]/3: swapping twice restores both streams. -/
theorem swap_swap (rhs is : Istream C T E B) :
    (swap (swap rhs is).2 (swap rhs is).1).1 = is ∧ (swap (swap rhs is).2 (swap rhs is).1).2 = rhs := by
  exact ⟨rfl, rfl⟩

/-- [istream.assign]/1-2: `basic_istream& operator=(basic_istream&& rhs)` is
equivalent to `swap(rhs)` and returns `*this`. -/
def moveAssign (rhs is : Istream C T E B) : Istream C T E B := (swap rhs is).1

/-- [istream.assign]/1-2: move assignment is `swap(rhs)` and returns `*this`. -/
theorem moveAssign_eq_swap (rhs is : Istream C T E B) : moveAssign rhs is = (swap rhs is).1 := rfl

end CppStd.Iostreams.Part04
