import CppStd.Iostreams.Part04.Sentry

/-!
# Common requirements: [istream.formatted.reqmts] and [istream.unformatted]/1
-/

namespace CppStd.Iostreams.Part04

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-- The options that distinguish the formatted input functions
([istream.formatted.reqmts]) from the unformatted ones ([istream.unformatted]/1). -/
structure InputFnOpts where
  /-- The `noskipws` (second) argument of the `sentry` constructor: `false`
  for formatted input functions, the default `true` for unformatted ones. -/
  noskipws : Bool
  /-- Some unformatted functions first clear `eofbit` (`putback`, `unget`,
  `seekg`) before behaving as described. -/
  clearsEofbit : Bool
  /-- Whether the number of characters extracted is stored in `gcount()`
  (unformatted functions, except `sync`, `tellg`, `seekg` and `ws`). -/
  counts : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [istream.formatted.reqmts]/1: `noskipws` is `false`, `eofbit` is not
cleared, `gcount()` is not touched. -/
def formattedOpts : InputFnOpts := ⟨false, false, false⟩

/-- [istream.unformatted]/1: `noskipws` is `true`, `eofbit` is not cleared,
`gcount()` records the number of extracted characters. -/
def unformattedOpts : InputFnOpts := ⟨true, false, true⟩

/-- What the body of an input function reports once the `sentry` object has
been constructed with `ok_` true. The body reads through `rdbuf()` and
reports the stream buffer as it left it, the bits it set in the *local error
state*, whether it stopped because `rdbuf()->sbumpc()` or `rdbuf()->sgetc()`
returned `traits::eof()`, the number of characters it extracted, an
exception thrown during input, and the function's own result. ([istream.formatted.reqmts]/1). -/
structure Body (C : Type) (T : Traits C) (E : Type) (B : Streambuf C T E) (α : Type) where
  /-- `rdbuf()` after the body. -/
  rdbuf : Option B.S
  /-- `width()` after the body (`operator>>(charT (&)[N])` sets it to 0). -/
  width : Nat
  /-- Bits the body set in the local error state (`ios_base::iostate`). -/
  err : Iostate
  /-- The body stopped because the stream buffer returned `traits::eof()`. -/
  eof : Bool
  /-- Number of characters extracted by the body. -/
  count : Nat
  /-- Exception thrown during input, if any. -/
  threw : Option E
  /-- The value the function returns. -/
  ret : α

/-- The local error state after a body: the bits the body set, plus `eofbit`
when the body stopped because `rdbuf()->sbumpc()` or `rdbuf()->sgetc()`
returned `traits::eof()`. ([istream.formatted.reqmts]/1). -/
def localError (b : Body C T E B α) : Iostate :=
  b.err.or (if b.eof then Iostate.eofbit else Iostate.goodbit)

/-- Set `gcount()` to `n` if the function counts characters; otherwise leave the stream. ([istream.formatted.reqmts]/1). -/
def setGcount (o : InputFnOpts) (n : Nat) (is : Istream C T E B) : Istream C T E B :=
  if o.counts then { is with gcount := n } else is

/-- [istream.formatted.reqmts]/1, [istream.unformatted]/1: what happens after
the body ran on the stream `is` (whose buffer and width are already updated).
If an exception was thrown during input, `badbit` is set in the local error
state, `*this`'s error state is set to it, and the exception is rethrown iff
`(exceptions() & badbit) != 0`; otherwise (if the function counts) the
number of extracted characters is stored in `gcount()`. Then `setstate` is
called with the local error state, which may throw `ios_base::failure`. -/
def finishInput (o : InputFnOpts) (b : Body C T E B α) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) :=
  match b.threw with
  | some e =>
    let is' := { is with rdstate := (localError b).or Iostate.badbit }
    if (is'.exceptions.and Iostate.badbit).nonzero then (is', some (.input e))
    else Istream.setstate (localError b) is'
  | none =>
    Istream.setstate (localError b) (setGcount o b.count is)

/-- The initial stream after the optional `eofbit` clearing. ([istream.formatted.reqmts]/1). -/
def InputFnOpts.start (o : InputFnOpts) (is : Istream C T E B) : Istream C T E B :=
  if o.clearsEofbit then { is with rdstate := is.rdstate.clear Iostate.eofbit } else is

/-- [istream.formatted.reqmts]/1 and [istream.unformatted]/1. The common
protocol of every input function with body `body`, options `o`, on the stream
`is`: construct the `sentry` (after clearing `eofbit` if `o.clearsEofbit`);
if the sentry constructor exits by throwing an exception, or if the sentry
object converts to `false`, return `abortRet` without attempting to obtain any
input (and, if `o.counts`, set `gcount()` to 0). Otherwise run the body on the
stream and finish as `finishInput` describes. Returns the stream, the
exception propagated out, and the function's result. -/
def inputFunction (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × α :=
  let r := sentry impl (InputFnOpts.start o is) o.noskipws
  match r.exn with
  | some e => (setGcount o 0 r.stream, some e, abortRet)
  | none =>
    if r.ok then
      let b := body r.stream
      let is' := { r.stream with rdbuf := b.rdbuf, width := b.width }
      ((finishInput o b is').1, (finishInput o b is').2, b.ret)
    else (setGcount o 0 r.stream, none, abortRet)

/-- [istream.unformatted]/1, [istream.formatted.reqmts]/1: with `clearEof` set, the sentry is constructed on a stream whose `eofbit` has been cleared. -/
theorem start_clears (o : InputFnOpts) (is : Istream C T E B) (h : o.clearsEofbit = true) :
    (InputFnOpts.start o is).rdstate.eof = false := by
  simp only [InputFnOpts.start, h, ite_true, Iostate.clear]
  cases is.rdstate with
  | mk e f b => cases e <;> cases f <;> cases b <;> rfl

/-- [istream.formatted.reqmts]/1: constructing the sentry never changes the stream buffer. -/
theorem start_rdbuf (o : InputFnOpts) (is : Istream C T E B) :
    (InputFnOpts.start o is).rdbuf = is.rdbuf := by
  simp only [InputFnOpts.start]
  split
  · rfl
  · rfl

/-- [istream.formatted.reqmts]/1: for a formatted input function the stream is handed to the sentry unchanged. -/
theorem start_uncleared (o : InputFnOpts) (is : Istream C T E B) (h : o.clearsEofbit = false) :
    InputFnOpts.start o is = is := by
  simp only [InputFnOpts.start, h, Bool.false_eq_true, ite_false]

/-- [istream.formatted.reqmts]/1: the stream handed to the sentry differs from `is` at most in `rdstate`. -/
theorem start_preserves (o : InputFnOpts) (is : Istream C T E B) :
    (InputFnOpts.start o is).rdbuf = is.rdbuf ∧ (InputFnOpts.start o is).exceptions = is.exceptions ∧
      (InputFnOpts.start o is).gcount = is.gcount := by
  simp only [InputFnOpts.start]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- [istream.unformatted]/1: `setGcount` with the current `gcount()` leaves the stream unchanged. -/
theorem setGcount_id (o : InputFnOpts) (n : Nat) (is : Istream C T E B) (h : o.counts = false) :
    setGcount o n is = is := by
  simp only [setGcount, h, Bool.false_eq_true, ite_false]

/-- [istream.unformatted]/1: `setGcount` changes no member of the stream but `count`. -/
theorem setGcount_preserves (o : InputFnOpts) (n : Nat) (is : Istream C T E B) :
    (setGcount o n is).rdbuf = is.rdbuf ∧ (setGcount o n is).rdstate = is.rdstate ∧
      (setGcount o n is).exceptions = is.exceptions := by
  simp only [setGcount]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- [istream.unformatted]/1: `setGcount` leaves `width()` unchanged. -/
theorem setGcount_width (o : InputFnOpts) (n : Nat) (is : Istream C T E B) :
    (setGcount o n is).width = is.width := by
  simp only [setGcount]
  split
  · rfl
  · rfl

/-- [istream.formatted.reqmts]/1: finishing an input function leaves `exceptions()` unchanged. -/
theorem finishInput_exceptions (o : InputFnOpts) (b : Body C T E B α) (is : Istream C T E B) :
    (finishInput o b is).1.exceptions = is.exceptions := by
  simp only [finishInput]
  split
  · split
    · rfl
    · simp only [Istream.setstate, Istream.clear]
  · simp only [Istream.setstate, Istream.clear]
    exact (setGcount_preserves o b.count is).2.2

/-- `finishInput` changes neither `rdbuf()` nor `width()`. ([istream.formatted.reqmts]/1). -/
theorem finishInput_rdbuf (o : InputFnOpts) (b : Body C T E B α) (is : Istream C T E B) :
    (finishInput o b is).1.rdbuf = is.rdbuf ∧ (finishInput o b is).1.width = is.width := by
  simp only [finishInput]
  split
  · split
    · exact ⟨rfl, rfl⟩
    · constructor <;> simp only [Istream.setstate, Istream.clear]
  · constructor
    · simp only [Istream.setstate, Istream.clear]
      exact (setGcount_preserves o b.count is).1
    · simp only [Istream.setstate, Istream.clear]
      exact setGcount_width o b.count is

/-- `finishInput` never propagates `ios_base::failure` when `exceptions()` is `goodbit`. ([istream.formatted.reqmts]/1). -/
theorem finishInput_noFailure (o : InputFnOpts) (b : Body C T E B α) {is : Istream C T E B}
    (h : is.exceptions = Iostate.goodbit) :
    (finishInput o b is).2 ≠ some (Exn.failure : Exn E) := by
  simp only [finishInput]
  split
  · split
    · intro hx
      exact nomatch hx
    · have hm : ({ is with rdstate := (localError b).or Iostate.badbit }).exceptions =
        Iostate.goodbit := h
      intro hx
      rw [Istream.setstate_noThrow (is := { is with rdstate := (localError b).or Iostate.badbit })
        hm (localError b)] at hx
      exact nomatch hx
  · have hm : (setGcount o b.count is).exceptions = Iostate.goodbit :=
    (setGcount_preserves o b.count is).2.2.trans h
    intro hx
    rw [Istream.setstate_noThrow (is := setGcount o b.count is) hm (localError b)] at hx
    exact nomatch hx

/-- `finishInput` leaves `gcount()` unchanged when the function does not count. ([istream.formatted.reqmts]/1). -/
theorem finishInput_gcount (o : InputFnOpts) (b : Body C T E B α) (is : Istream C T E B)
    (h : o.counts = false) : (finishInput o b is).1.gcount = is.gcount := by
  simp only [finishInput]
  split
  · split
    · rfl
    · simp only [Istream.setstate, Istream.clear]
  · simp only [Istream.setstate, Istream.clear, setGcount_id o b.count is h]

/-- An input function never propagates `ios_base::failure` when `exceptions()`
is `goodbit`: neither `setstate` nor the rethrow condition
`(exceptions() & badbit) != 0` can fire. ([istream.formatted.reqmts]/1). -/
theorem inputFunction_noFailure (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) {is : Istream C T E B}
    (h : is.exceptions = Iostate.goodbit) :
    (inputFunction impl o body abortRet is).2.1 ≠ some (Exn.failure : Exn E) := by
  have hs : (InputFnOpts.start o is).exceptions = Iostate.goodbit := (start_preserves o is).2.1.trans h
  have hn := sentry_noFailure impl (InputFnOpts.start o is) o.noskipws hs
  have hb : (sentry impl (InputFnOpts.start o is) o.noskipws).stream.exceptions = Iostate.goodbit :=
    (sentry_exceptions impl (InputFnOpts.start o is) o.noskipws).trans hs
  simp only [inputFunction]
  split
  · rename_i e he
    rw [← he]
    exact hn
  · split
    · rename_i hk he
      exact finishInput_noFailure o (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream) hb
    · rename_i hk he
      intro hx
      exact nomatch hx

/-- A function that does not count characters leaves `gcount()` unchanged. ([istream.formatted.reqmts]/1). -/
theorem inputFunction_gcount (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (h : o.counts = false) : (inputFunction impl o body abortRet is).1.gcount = is.gcount := by
  have hp := start_preserves o is
  simp only [inputFunction]
  split
  · rw [setGcount_id o _ _ h]
    exact (sentry_gcount impl (InputFnOpts.start o is) o.noskipws).trans hp.2.2
  · split
    · rename_i hk he
      exact (finishInput_gcount o (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream) _ h).trans
        ((sentry_gcount impl (InputFnOpts.start o is) o.noskipws).trans hp.2.2)
    · rename_i hk he
      rw [setGcount_id o _ _ h]
      exact (sentry_gcount impl (InputFnOpts.start o is) o.noskipws).trans hp.2.2

/-- A function that counts characters sets `gcount()` to 0 when it returns
without obtaining input (the sentry threw or converted to `false`), setting
`gcount()` to 0 and leaving the stream buffer as the sentry left it. ([istream.formatted.reqmts]/1). -/
theorem inputFunction_abort (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (ho : o.counts = true) (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = false) :
    (inputFunction impl o body abortRet is).1.gcount = 0 ∧
      (inputFunction impl o body abortRet is).1.rdbuf =
        (sentry impl (InputFnOpts.start o is) o.noskipws).stream.rdbuf := by
  simp only [inputFunction, ho, ite_true, setGcount]
  split
  · exact ⟨rfl, rfl⟩
  · split
    · rename_i he he'
      rw [hk] at he'
      exact absurd he' (by simp)
    · exact ⟨rfl, rfl⟩

/-- An input function that returns without obtaining input (the sentry threw
or converted to `false`) leaves the error state as the sentry left it. ([istream.formatted.reqmts]/1). -/
theorem inputFunction_abort_rdstate (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = false) :
    (inputFunction impl o body abortRet is).1.rdstate =
      (sentry impl (InputFnOpts.start o is) o.noskipws).stream.rdstate := by
  simp only [inputFunction]
  split
  · simp only [setGcount]
    split
    · rfl
    · rfl
  · split
    · rename_i he he'
      rw [hk] at he'
      exact absurd he' (by simp)
    · simp only [setGcount]
      split
      · rfl
      · rfl

/-- [istream.unformatted]/1: when no exception escapes, the final `gcount()` is the count recorded by the body (if counted). -/
theorem finishInput_gcount_of_none (o : InputFnOpts) (b : Body C T E B α) (is : Istream C T E B)
    (ht : b.threw = none) (ho : o.counts = true) : (finishInput o b is).1.gcount = b.count := by
  simp only [finishInput]
  split
  · rename_i e h
    rw [ht] at h
    exact absurd h (by simp)
  · simp only [Istream.setstate, Istream.clear]
    rw [setGcount, ho]
    rfl

/-- [istream.unformatted]/1: when the sentry object converts to `true` and the
body throws no exception, `gcount()` is the number of characters the body
extracted. -/
theorem inputFunction_gcount_of_ok (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (he : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = true)
    (ht : (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).threw = none)
    (ho : o.counts = true) :
    (inputFunction impl o body abortRet is).1.gcount =
      (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).count := by
  simp only [inputFunction]
  split
  · rename_i e h
    rw [he] at h
    exact absurd h (by simp)
  · simp only [hk, ite_true]
    exact finishInput_gcount_of_none o _ _ ht ho

/-- `finishInput` leaves `width()` as the body set it. ([istream.formatted.reqmts]/1). -/
theorem finishInput_width (o : InputFnOpts) (b : Body C T E B α) (is : Istream C T E B) :
    (finishInput o b is).1.width = is.width := by
  simp only [finishInput]
  split
  · simp only [Istream.setstate, Istream.clear]
    split <;> rfl
  · simp only [setGcount]
    split
    · simp only [Istream.setstate, Istream.clear]
    · simp only [Istream.setstate, Istream.clear]

/-- Evaluation of an input function when the `sentry` constructor exits by
throwing an exception: the function returns without obtaining input. ([istream.formatted.reqmts]/1). -/
theorem inputFunction_exn (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B) {e : Exn E}
    (h : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = some e) :
    inputFunction impl o body abortRet is =
      (setGcount o 0 (sentry impl (InputFnOpts.start o is) o.noskipws).stream, some e, abortRet) := by
  simp only [inputFunction, h]

/-- Evaluation of an input function when the sentry object converts to `false`:
the function returns without obtaining input. ([istream.formatted.reqmts]/1). -/
theorem inputFunction_not_ok (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (h : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = false) :
    inputFunction impl o body abortRet is =
      (setGcount o 0 (sentry impl (InputFnOpts.start o is) o.noskipws).stream, none, abortRet) := by
  simp only [inputFunction, h]
  simp only [hk, Bool.false_eq_true, ite_false]

/-- Evaluation of an input function when the sentry object converts to `true`:
the body runs on the stream as the sentry left it, then `finishInput` is
applied to the stream updated with the body's buffer and width. ([istream.formatted.reqmts]/1). -/
theorem inputFunction_ok (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (h : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = true) :
    inputFunction impl o body abortRet is =
      ((finishInput o (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream)
        { (sentry impl (InputFnOpts.start o is) o.noskipws).stream with
          rdbuf := (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).rdbuf,
          width := (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).width }).1,
       (finishInput o (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream)
        { (sentry impl (InputFnOpts.start o is) o.noskipws).stream with
          rdbuf := (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).rdbuf,
          width := (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).width }).2,
       (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).ret) := by
  simp only [inputFunction, h]
  simp only [hk, ite_true]

/-- `finishInput` with no exception thrown sets `rdstate()` to the local
error state (the rethrow branch is not taken, as `badbit` is only set by
`setstate`). ([istream.formatted.reqmts]/1). -/
theorem finishInput_rdstate_of_none (o : InputFnOpts) (b : Body C T E B α) (is : Istream C T E B)
    (ht : b.threw = none) :
    (finishInput o b is).1.rdstate = (setGcount o b.count is).rdstate.or (localError b) := by
  simp only [finishInput]
  split
  · rename_i e h
    rw [ht] at h
    exact absurd h (by simp)
  · exact Istream.setstate_rdstate (localError b) (setGcount o b.count is)

/-- After an input function whose sentry object converted to `true`, the
stream's buffer is the one the body left and its error state is the local
error state (or `badbit` if the body threw and `exceptions()` includes `badbit`). ([istream.formatted.reqmts]/1). -/
theorem inputFunction_rdbuf_of_ok (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (he : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = true) :
    (inputFunction impl o body abortRet is).1.rdbuf =
      (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).rdbuf := by
  rw [inputFunction_ok impl o body abortRet is he hk]
  exact (finishInput_rdbuf _ _ _).1

/-- [istream.unformatted]/1: when the sentry object converts to `true` and the body throws no exception, the stream's `rdstate()` is the body's. -/
theorem inputFunction_rdstate_of_ok (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (he : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = true)
    (ht : (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).threw = none) :
    (inputFunction impl o body abortRet is).1.rdstate =
      (sentry impl (InputFnOpts.start o is) o.noskipws).stream.rdstate.or
        (localError (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream)) := by
  rw [inputFunction_ok impl o body abortRet is he hk]
  rw [finishInput_rdstate_of_none _ _ _ ht]
  simp only [setGcount]
  split
  · rfl
  · simp only [Iostate.or_goodbit]

/-- [istream.unformatted]/1: when the sentry object converts to `true`, the result is the body's return value. -/
theorem inputFunction_ret_of_ok (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B)
    (he : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = true) :
    (inputFunction impl o body abortRet is).2.2 =
      (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).ret := by
  rw [inputFunction_ok impl o body abortRet is he hk]

end CppStd.Iostreams.Part04
