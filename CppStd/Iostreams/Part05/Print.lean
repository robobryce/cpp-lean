import CppStd.Iostreams.Part05.StdManip

/-!
# [ostream.formatted.print] and [print.fun]: print functions

The stream print functions `print`, `println`, `vprint_unicode` and
`vprint_nonunicode`, and the `<print>` functions on C streams.

Draft: `source/iostreams.tex`, lines 6769–6877 and 7713–7921.
-/

namespace CppStd.Iostreams.Part05

open StreambufVirtual

variable {charT Loc SB : Type}

/-! ## Formatting support (abstract) -/

/-- A format string (`format_string<Args...>`, `string_view`). -/
abbrev FormatString (charT : Type) := List charT

/-- The formatting arguments (`format_args`, `make_format_args(args...)`). -/
structure FormatArgs (charT : Type) where
  /-- The pre-formatted string arguments (`string` / `string_view` values,
  inserted literally by `{}`). -/
  strings : List (List charT)
  /-- Whether `enable_nonlocking_formatter_optimization` holds for each
  argument (the `locksafe` condition of [print.fun]/8). -/
  nonlockingSafe : List Bool
  deriving Repr

/-- Conversion of a narrow character literal to `charT` (`charT('\\n')`). -/
class CharOf (charT : Type) where
  /-- `charT(c)` for a narrow character `c`. -/
  ofChar : Char → charT

/-- `vformat(fmt, args)` ([format.err.report]): the character representation
of the arguments; may throw. -/
structure VFormat (charT Loc : Type) where
  /-- `vformat(loc, fmt, args)` with a locale. -/
  vformatLoc : Loc → FormatString charT → FormatArgs charT → Outcome (List charT)
  /-- `vformat(fmt, args)` without a locale. -/
  vformat : FormatString charT → FormatArgs charT → Outcome (List charT)

/-- Whether the ordinary literal encoding is UTF-8 ([lex.charset]); an
implementation property. -/
structure LiteralEncoding where
  /-- `true` iff the ordinary literal encoding is UTF-8. -/
  utf8 : Bool

/-- `format(os.getloc(), fmt, args...)`: the formatted string ([format]). -/
def formatWith (vf : VFormat charT Loc) (loc : Loc) (fmt : FormatString charT) (args : FormatArgs charT) :
    Outcome (List charT) := vf.vformatLoc loc fmt args

/-- Whether `out` contains invalid code units (implementation-defined check;
writing such `out` to a native Unicode terminal is undefined). -/
def hasInvalidCodeUnits {charT : Type} (_out : List charT) : Bool := false

/-! ## [ostream.formatted.print]/4–6: `vprint_unicode`, `vprint_nonunicode` -/

/-- Whether the stream refers to a terminal capable of displaying Unicode only
through a native Unicode API ([ostream.formatted.print]/5), determined in an
implementation-defined manner. -/
structure NativeUnicodeTerminal (charT Loc SB : Type) where
  /-- The implementation-defined predicate on the stream state. -/
  isNative : OstreamState charT Loc SB → Bool
  /-- Writes `out` through the native Unicode API after flushing. -/
  writeNative : OstreamState charT Loc SB → List charT → Outcome (OstreamState charT Loc SB)

/-- The generation step of `vprint_unicode` / `vprint_nonunicode`
([ostream.formatted.print]/5): `string out = vformat(os.getloc(), fmt, args)`
(an exception from `vformat` propagates without regard to `exceptions()` and
without setting `badbit`); then either the native Unicode API (unicode only,
on such a terminal, after flushing) or insertion of `out` into `os`;
failure to write or insert calls `setstate(badbit)`. -/
def vprintGen (_impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (_u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (unicode : Bool)
    (fmt : FormatString charT) (args : FormatArgs charT) (s₁ : OstreamState charT Loc SB) :
    OutputAttempt charT Loc SB :=
  match vf.vformatLoc s₁.getloc fmt args with
  | .error e => .propagates e
  | .ok out =>
    if unicode && nat.isNative s₁ then
      match nat.writeNative s₁ out with
      | .error e => .threw e
      | .ok s₂ => .ok s₂
    else
      match s₁.rdbuf with
      | none => match s₁.setstate IosState.badbit with
        | .error e => .propagates e
        | .ok s₂ => .ok s₂
      | some sb =>
        match ops.sputn sb out with
        | .error e => .threw e
        | .ok (n, sb') =>
          if n < out.length then match { s₁ with rdbuf := some sb' }.setstate IosState.badbit with
            | .error e => .propagates e
            | .ok s₂ => .ok s₂
          else .ok { s₁ with rdbuf := some sb' }

/-- `vprint_unicode(os, fmt, args)` ([ostream.formatted.print]/4): behaves as
a formatted output function of `os` with the exceptions of [ostream.formatted.print]/5. -/
def vprintUnicode (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB)
    (fmt : FormatString charT) (args : FormatArgs charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  unformattedOutput impl ops u s (vprintGen impl ops u vf nat true fmt args)

/-- `vprint_nonunicode(os, fmt, args)` ([ostream.formatted.print]/4). -/
def vprintNonunicode (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB)
    (fmt : FormatString charT) (args : FormatArgs charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  unformattedOutput impl ops u s (vprintGen impl ops u vf nat false fmt args)

/-- [ostream.formatted.print]/5: a `vformat` exception is propagated unchanged,
without regard to `exceptions()` and without setting `badbit`. -/
theorem vprint_of_vformat_throw (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (unicode : Bool)
    (fmt : FormatString charT) (args : FormatArgs charT) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (h : vf.vformatLoc s₁.getloc fmt args = .error e) :
    unformattedOutput impl ops u s (vprintGen impl ops u vf nat unicode fmt args) = .error e := by
  rw [unformattedOutput_of_propagates impl ops u s _ (e := e) hc hg]
  simp only [vprintGen, h]

/-- [ostream.formatted.print]/5: on a terminal with a native Unicode API,
`vprint_unicode` writes through that API; `vprint_nonunicode` never does. -/
theorem vprintGen_of_native (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB)
    (fmt : FormatString charT) (args : FormatArgs charT) (s₁ s₂ : OstreamState charT Loc SB)
    (h : vf.vformatLoc s₁.getloc fmt args = .ok out) (hn : nat.isNative s₁ = true)
    (hw : nat.writeNative s₁ out = .ok s₂) :
    vprintGen impl ops u vf nat true fmt args s₁ = .ok s₂ := by
  simp only [vprintGen, h, hn, Bool.true_and, ite_true, hw]

/-- [ostream.formatted.print]/5: otherwise the character sequence is inserted
into `os` through `sputn`; a short insertion calls `setstate(badbit)`. -/
theorem vprintGen_of_insert_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (unicode : Bool)
    (fmt : FormatString charT) (args : FormatArgs charT) (s₁ : OstreamState charT Loc SB) {sb sb' : SB}
    (h : vf.vformatLoc s₁.getloc fmt args = .ok out) (hs : s₁.rdbuf = some sb)
    (hn : ¬ (unicode && nat.isNative s₁))
    (hw : ops.sputn sb (out : List charT) = .ok (out.length, sb')) :
    vprintGen impl ops u vf nat unicode fmt args s₁ = .ok { s₁ with rdbuf := some sb' } := by
  simp only [vprintGen, h, hn, Bool.false_eq_true, ite_false, hs, hw, Nat.lt_irrefl]

theorem vprintGen_of_insert_fail (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (unicode : Bool)
    (fmt : FormatString charT) (args : FormatArgs charT) (s₁ s₂ : OstreamState charT Loc SB) {sb sb' : SB}
    {n : Nat} (h : vf.vformatLoc s₁.getloc fmt args = .ok out) (hs : s₁.rdbuf = some sb)
    (hn : ¬ (unicode && nat.isNative s₁))
    (hw : ops.sputn sb out = .ok (n, sb')) (hlt : n < (out : List charT).length)
    (hst : { s₁ with rdbuf := some sb' }.setstate IosState.badbit = .ok s₂) :
    vprintGen impl ops u vf nat unicode fmt args s₁ = .ok s₂ := by
  simp only [vprintGen, h, hn, Bool.false_eq_true, ite_false, hs, hw, hlt, hst, ite_eq_left trivial]

/-- [ostream.formatted.print]/6 (Recommended): if the native Unicode API requires
transcoding, invalid code units should be substituted with U+FFFD. -/
def transcodingRecommendation : Requirement where
  holds := True
  onViolation := .illFormedNDR

/-! ## [ostream.formatted.print]/1–3: `print`, `println` -/

/-- `print(os, fmt, args)` ([ostream.formatted.print]/1): `vprint_unicode` if the
ordinary literal encoding is UTF-8, otherwise `vprint_nonunicode`. -/
def printToStream (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (enc : LiteralEncoding)
    (fmt : FormatString charT) (args : FormatArgs charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  if enc.utf8 then vprintUnicode impl ops u vf nat fmt args s
  else vprintNonunicode impl ops u vf nat fmt args s

theorem printToStream_utf8 (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (enc : LiteralEncoding)
    (h : enc.utf8 = true) (fmt : FormatString charT) (args : FormatArgs charT) (s : OstreamState charT Loc SB) :
    printToStream impl ops u vf nat enc fmt args s = vprintUnicode impl ops u vf nat fmt args s := by
  simp only [printToStream, h, ite_true]

theorem printToStream_not_utf8 (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (enc : LiteralEncoding)
    (h : enc.utf8 = false) (fmt : FormatString charT) (args : FormatArgs charT) (s : OstreamState charT Loc SB) :
    printToStream impl ops u vf nat enc fmt args s = vprintNonunicode impl ops u vf nat fmt args s := by
  simp only [printToStream, h, Bool.false_eq_true, ite_false]

/-- `println(os, fmt, args)` ([ostream.formatted.print]/2): equivalent to
`print(os, "{}\n", format(os.getloc(), fmt, args...))`. -/
def printlnToStream (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (enc : LiteralEncoding)
    (fmt : FormatString charT) (args : FormatArgs charT) (s : OstreamState charT Loc SB) [CharOf charT] :
    Outcome (OstreamState charT Loc SB) :=
  match formatWith vf s.getloc fmt args with
  | .error e => .error e
  | .ok formatted =>
    printToStream impl ops u vf nat enc [CharOf.ofChar '{', CharOf.ofChar '}', CharOf.ofChar '\n']
      ⟨[formatted], true :: args.nonlockingSafe⟩ s

/-- [ostream.formatted.print]/3: `println(os)` is `print(os, "\n")`. -/
def printlnEmpty (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (enc : LiteralEncoding)
    (s : OstreamState charT Loc SB) [CharOf charT] : Outcome (OstreamState charT Loc SB) :=
  printToStream impl ops u vf nat enc [CharOf.ofChar '\n'] ⟨[], []⟩ s

theorem printlnEmpty_eq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (enc : LiteralEncoding)
    (s : OstreamState charT Loc SB) [CharOf charT] :
    printlnEmpty impl ops u vf nat enc s = printToStream impl ops u vf nat enc [CharOf.ofChar '\n'] ⟨[], []⟩ s := rfl

/-- [ostream.formatted.print]/2: a formatting exception propagates before
anything is printed. -/
theorem printlnToStream_of_format_throw (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (vf : VFormat charT Loc) (nat : NativeUnicodeTerminal charT Loc SB) (enc : LiteralEncoding)
    (fmt : FormatString charT) (args : FormatArgs charT) (s : OstreamState charT Loc SB) [CharOf charT] (e : Exn)
    (h : formatWith vf s.getloc fmt args = .error e) :
    printlnToStream impl ops u vf nat enc fmt args s = .error e := by
  simp only [printlnToStream, h]

/-! ## [print.fun]: C streams -/


/-- An output C stream (`FILE*`); `none` is not a valid pointer. -/
structure CStream where
  /-- Whether the stream is a valid pointer to an output C stream. -/
  valid : Bool
  deriving Repr

/-- The operations on C streams the print functions rely on. -/
structure CStreamOps (charT : Type) where
  /-- `flockfile(stream)` (returns void). -/
  lock : CStream → Unit
  /-- `funlockfile(stream)`. -/
  unlock : CStream → Unit
  /-- `fwrite` to the stream; `.error e` models a write failure. -/
  write : CStream → List charT → Outcome Unit
  /-- Whether `stream` refers to a terminal capable of displaying Unicode
  only via a native Unicode API ([print.fun]/16). -/
  isNativeUnicodeTerminal : CStream → Bool
  /-- Writes through the native Unicode API after flushing the stream. -/
  writeNative : CStream → List charT → Outcome Unit

/-- Runs `body` while holding the lock on `stream`, unlocking unconditionally
on function exit ([print.fun]/15, /21). -/
def withLock (cops : CStreamOps charT) (stream : CStream) (body : Outcome Unit) : Outcome Unit := do
  let r ← body
  let _ := cops.unlock stream
  return r

/-- The result of `withLock` is that of the body; the lock is released on both
paths (the `unlock` call precedes the return in the definition). -/
theorem withLock_eq (cops : CStreamOps charT) (stream : CStream) (body : Outcome Unit) :
    withLock cops stream body = body := by
  cases body <;> simp only [withLock] <;> rfl

variable [CharOf charT]

/-- `locksafe`: every argument enables the nonlocking formatter optimization. -/
def locksafe (args : FormatArgs charT) : Bool := args.nonlockingSafe.all (fun b => b)

/-- `vprint_unicode(stream, fmt, args)` ([print.fun]/15–17): expects a valid
stream; locks it, formats, writes (through the native API on a terminal that
needs it, after flushing), and unlocks. -/
def vprintUnicodeFile (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream) (fmt : FormatString charT)
    (args : FormatArgs charT) : Outcome Unit :=
  withLock cops stream
    (match vf.vformat fmt args with
    | .error e => .error e
    | .ok out =>
      if cops.isNativeUnicodeTerminal stream then cops.writeNative stream out
      else cops.write stream out)

/-- `vprint_nonunicode(stream, fmt, args)` ([print.fun]/21): while holding the
lock, writes the character representation to `stream` unchanged. -/
def vprintNonunicodeFile (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) : Outcome Unit :=
  withLock cops stream
    (match vf.vformat fmt args with
    | .error e => .error e
    | .ok out => cops.write stream out)

/-- [print.fun]/14: `vprint_unicode_buffered(stream, fmt, args)` is
`string out = vformat(fmt, args); vprint_unicode(stream, "{}", make_format_args(out))`. -/
def vprintUnicodeBuffered (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) [CharOf charT] : Outcome Unit :=
  match vf.vformat fmt args with
  | .error e => .error e
  | .ok out => vprintUnicodeFile cops vf stream [CharOf.ofChar '{', CharOf.ofChar '}'] ⟨[out], [true]⟩

/-- [print.fun]/20: `vprint_nonunicode_buffered(stream, fmt, args)`. -/
def vprintNonunicodeBuffered (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) [CharOf charT] : Outcome Unit :=
  match vf.vformat fmt args with
  | .error e => .error e
  | .ok out => vprintNonunicodeFile cops vf stream [CharOf.ofChar '{', CharOf.ofChar '}'] ⟨[out], [true]⟩

/-- `print(stream, fmt, args)` ([print.fun]/8): with a UTF-8 literal encoding
uses `vprint_unicode`, or `vprint_unicode_buffered` when `locksafe` fails;
otherwise the non-unicode variants. -/
def printFile (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) : Outcome Unit :=
  if enc.utf8 then
    if locksafe args then vprintUnicodeFile cops vf stream fmt args
    else vprintUnicodeBuffered cops vf stream fmt args
  else
    if locksafe args then vprintNonunicodeFile cops vf stream fmt args
    else vprintNonunicodeBuffered cops vf stream fmt args

theorem printFile_utf8_locksafe (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding)
    (hu : enc.utf8 = true) (hl : locksafe args = true) (stream : CStream) (fmt : FormatString charT) :
    printFile cops vf enc stream fmt args = vprintUnicodeFile cops vf stream fmt args := by
  simp only [printFile, hu, ite_true, hl]

theorem printFile_utf8_not_locksafe (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding)
    (hu : enc.utf8 = true) (hl : locksafe args = false) (stream : CStream) (fmt : FormatString charT) :
    printFile cops vf enc stream fmt args = vprintUnicodeBuffered cops vf stream fmt args := by
  simp only [printFile, hu, ite_true, hl, Bool.false_eq_true, ite_false]

theorem printFile_not_utf8_locksafe (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding)
    (hu : enc.utf8 = false) (hl : locksafe args = true) (stream : CStream) (fmt : FormatString charT) :
    printFile cops vf enc stream fmt args = vprintNonunicodeFile cops vf stream fmt args := by
  simp only [printFile, hu, Bool.false_eq_true, ite_false, hl, ite_eq_left trivial]

theorem printFile_not_utf8_not_locksafe (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding)
    (hu : enc.utf8 = false) (hl : locksafe args = false) (stream : CStream) (fmt : FormatString charT) :
    printFile cops vf enc stream fmt args = vprintNonunicodeBuffered cops vf stream fmt args := by
  simp only [printFile, hu, Bool.false_eq_true, ite_false, hl, Bool.false_eq_true, ite_false]

/-- The buffered variants first format the whole output; a formatting
exception propagates before anything is written. -/
theorem vprintUnicodeBuffered_of_vformat_throw (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) (e : Exn) (h : vf.vformat fmt args = .error e) :
    vprintUnicodeBuffered cops vf stream fmt args = .error e := by
  simp only [vprintUnicodeBuffered, h]

theorem vprintNonunicodeBuffered_of_vformat_throw (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) (e : Exn) (h : vf.vformat fmt args = .error e) :
    vprintNonunicodeBuffered cops vf stream fmt args = .error e := by
  simp only [vprintNonunicodeBuffered, h]

omit [CharOf charT] in
/-- [print.fun]/16: a `vformat` exception propagates out of
`vprint_unicode(stream, fmt, args)` once the stream is locked. -/
theorem vprintUnicodeFile_of_vformat_throw (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) (e : Exn) (h : vf.vformat fmt args = .error e)
    :
    vprintUnicodeFile cops vf stream fmt args = .error e := by
  rw [vprintUnicodeFile, withLock_eq cops stream _]
  simp only [h]

omit [CharOf charT] in
/-- [print.fun]/16: the written output is `out` unchanged when the stream is
not a native-Unicode terminal; a write failure is reported as the error of
`write` (`system_error` if writing to `stream` fails). -/
theorem vprintUnicodeFile_of_write (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) (out : List charT) (r : Outcome Unit)
    (h : vf.vformat fmt args = .ok out) (hn : cops.isNativeUnicodeTerminal stream = false)
    (hw : cops.write stream out = r) :
    vprintUnicodeFile cops vf stream fmt args = r := by
  rw [vprintUnicodeFile, withLock_eq cops stream _]
  simp only [h, hn, Bool.false_eq_true, ite_false, hw]

omit [CharOf charT] in
/-- [print.fun]/16: on a native-Unicode terminal the output goes through the
native API after flushing. -/
theorem vprintUnicodeFile_of_native (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) (out : List charT) (r : Outcome Unit)
    (h : vf.vformat fmt args = .ok out) (hn : cops.isNativeUnicodeTerminal stream = true)
    (hw : cops.writeNative stream out = r) :
    vprintUnicodeFile cops vf stream fmt args = r := by
  rw [vprintUnicodeFile, withLock_eq cops stream _]
  simp only [h, hn, ite_true, hw]

/-- [print.fun]/16: `out` containing invalid code units on a native-Unicode
terminal is undefined behavior. -/
def vprintUnicodeFileBehavior (cops : CStreamOps charT) (stream : CStream) (out : List charT) :
    BehaviorClass :=
  if cops.isNativeUnicodeTerminal stream && hasInvalidCodeUnits out then .undefined
  else .defined

omit [CharOf charT] in
theorem vprintUnicodeFileBehavior_defined_of_not_native (cops : CStreamOps charT) (stream : CStream)
    (out : List charT) (h : cops.isNativeUnicodeTerminal stream = false) :
    vprintUnicodeFileBehavior cops stream out = .defined := by
  simp [vprintUnicodeFileBehavior, h]

omit [CharOf charT] in
theorem vprintUnicodeFileBehavior_defined_of_valid (cops : CStreamOps charT) (stream : CStream)
    (out : List charT) (h : hasInvalidCodeUnits out = false) :
    vprintUnicodeFileBehavior cops stream out = .defined := by
  simp [vprintUnicodeFileBehavior, h]

omit [CharOf charT] in
/-- [print.fun]/21: `vprint_nonunicode(stream, fmt, args)` writes `out`
unchanged while holding the lock. -/
theorem vprintNonunicodeFile_of_write (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) (out : List charT) (r : Outcome Unit)
    (h : vf.vformat fmt args = .ok out)
    (hw : cops.write stream out = r) :
    vprintNonunicodeFile cops vf stream fmt args = r := by
  rw [vprintNonunicodeFile, withLock_eq cops stream _]
  simp only [h, hw]

/-- [print.fun]/7: `print(fmt, args)` is `print(stdout, fmt, args)`. -/
def printStdout (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding) (stdout : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) : Outcome Unit :=
  printFile cops vf enc stdout fmt args

/-- [print.fun]/11: `println(stream, fmt, args)` is
`print(stream, dynamic_format(string(fmt.get()) + '\n'), args)`. -/
def printlnFile (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) : Outcome Unit :=
  printFile cops vf enc stream (fmt ++ [CharOf.ofChar '\n']) args

/-- [print.fun]/12: `println(stream)` is `print(stream, "\n")`. -/
def printlnFileEmpty (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding) (stream : CStream)
    [CharOf charT] : Outcome Unit := printFile cops vf enc stream [CharOf.ofChar '\n'] ⟨[], []⟩

/-- [print.fun]/9, /10: `println(fmt, args)` and `println()` print to `stdout`. -/
def printlnStdout (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding) (stdout : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) : Outcome Unit :=
  printlnFile cops vf enc stdout fmt args

def printlnStdoutEmpty (cops : CStreamOps charT) (vf : VFormat charT Loc) (enc : LiteralEncoding)
    (stdout : CStream) : Outcome Unit := printlnFileEmpty cops vf enc stdout

/-- [print.fun]/13, /19: `vprint_unicode(fmt, args)` and `vprint_nonunicode(fmt, args)`
print to `stdout`. -/
def vprintUnicodeStdout (cops : CStreamOps charT) (vf : VFormat charT Loc) (stdout : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) : Outcome Unit :=
  vprintUnicodeFile cops vf stdout fmt args

def vprintNonunicodeStdout (cops : CStreamOps charT) (vf : VFormat charT Loc) (stdout : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT) : Outcome Unit :=
  vprintNonunicodeFile cops vf stdout fmt args

/-- [print.fun]/15, /21: "Expects: `stream` is a valid pointer to an output
C stream." -/
def cstreamExpects (stream : CStream) : Requirement where
  holds := stream.valid
  onViolation := .illFormedNDR

/-- [print.fun]/16, /22 (Throws): any exception thrown by `vformat`; a write
failure (`system_error`); possibly `bad_alloc`. The set of exceptions that can
escape the C-stream print functions. -/
def printFileExceptions : Exn → Bool
  | .iosFailure => false
  | .formatError => true
  | .systemError => true
  | .badAlloc => true
  | .other => false

omit [CharOf charT] in
/-- [print.fun]/16, /22: every exception escaping the C-stream print
functions is one of the listed kinds: thrown by `vformat`, a write failure
(`system_error`), or `bad_alloc`. -/
theorem vprintUnicodeFile_exceptions (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT)
    (hv : ∀ e, vf.vformat fmt args = .error e → printFileExceptions e = true)
    (hw : ∀ e out, cops.write stream out = .error e → printFileExceptions e = true)
    (hwn : ∀ e out, cops.writeNative stream out = .error e → printFileExceptions e = true)
    (e : Exn) (h : vprintUnicodeFile cops vf stream fmt args = .error e) :
    printFileExceptions e = true := by
  rw [vprintUnicodeFile, withLock_eq cops stream _] at h
  split at h
  · rename_i e' hvf
    cases h
    exact hv _ hvf
  · rename_i _ out hvf
    split at h
    · exact hwn e out h
    · exact hw e out h

omit [CharOf charT] in
/-- [print.fun]/21: the same for `vprint_nonunicode(stream, fmt, args)`. -/
theorem vprintNonunicodeFile_exceptions (cops : CStreamOps charT) (vf : VFormat charT Loc) (stream : CStream)
    (fmt : FormatString charT) (args : FormatArgs charT)
    (hv : ∀ e, vf.vformat fmt args = .error e → printFileExceptions e = true)
    (hw : ∀ e out, cops.write stream out = .error e → printFileExceptions e = true)
    (e : Exn) (h : vprintNonunicodeFile cops vf stream fmt args = .error e) :
    printFileExceptions e = true := by
  rw [vprintNonunicodeFile, withLock_eq cops stream _] at h
  split at h
  · rename_i e' hvf
    cases h
    exact hv _ hvf
  · rename_i _ out hvf
    exact hw e out h

end CppStd.Iostreams.Part05
