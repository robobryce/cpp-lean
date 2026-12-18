import CppStd.Diagnostics.Part01.SysErr

/-!
# [syserr.fmt] Formatting of `error_code`
-/

namespace CppStd.Diagnostics.Part01

/-- [format.string.std]: *align*, one of `<`, `>`, `^`. -/
inductive FmtAlign where
  /-- `<` -/
  | left
  /-- `>` -/
  | right
  /-- `^` -/
  | center
  deriving Repr, DecidableEq, Inhabited

/-- [format.string.std]: the *align* a character denotes, if any. -/
def FmtAlign.ofChar : Char → Option FmtAlign
  | '<' => some .left
  | '>' => some .right
  | '^' => some .center
  | _ => none

/-- [format.string.std]: *width*: *positive-integer*, or
`{` *arg-id*ₒₚₜ `}` (a dynamic width taken from a formatting argument). -/
inductive FmtWidth where
  /-- *positive-integer* -/
  | literal (n : Nat)
  /-- `{` *arg-id*ₒₚₜ `}` -/
  | arg (argId : Option Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [syserr.fmt]/2: *error-code-format-spec*:
*fill-and-align*ₒₚₜ *width*ₒₚₜ `?`ₒₚₜ `s`ₒₚₜ. This is the state stored in
the `formatter<error_code, charT>` by `parse`. -/
structure ErrorCodeFormatSpec where
  /-- *fill* ([format.string.std]: any character other than `{` or `}`);
  present only together with *align*. -/
  fill : Option Char := none
  /-- *align* -/
  align : Option FmtAlign := none
  /-- *width* -/
  width : Option FmtWidth := none
  /-- the `?` option -/
  debug : Bool := false
  /-- the `s` option -/
  useS : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [syserr.fmt]/2: well-formedness of the stored specifiers with respect
to the grammar: a *fill* is not `{` or `}` and requires an *align*, and a
literal *width* is a *positive-integer*. -/
def ErrorCodeFormatSpec.WF (s : ErrorCodeFormatSpec) : Prop :=
  (∀ f, s.fill = some f → f ≠ '{' ∧ f ≠ '}' ∧ s.align.isSome) ∧
    (∀ n, s.width = some (.literal n) → 0 < n)

instance (s : ErrorCodeFormatSpec) : Decidable s.WF := by
  unfold ErrorCodeFormatSpec.WF
  cases s.fill <;> cases s.width with
  | none => simp; infer_instance
  | some w => cases w <;> simp <;> infer_instance

/-- [syserr.fmt]/1: `set_debug_format()`: modifies the state of the
formatter to be as if the *error-code-format-spec* parsed by the last call
to `parse` contained the `?` option. -/
def ErrorCodeFormatSpec.setDebugFormat (s : ErrorCodeFormatSpec) : ErrorCodeFormatSpec :=
  { s with debug := true }

/-- [syserr.fmt]/1: `set_debug_format` is idempotent and changes only the
`?` option. -/
theorem ErrorCodeFormatSpec.setDebugFormat_idem (s : ErrorCodeFormatSpec) :
    s.setDebugFormat.setDebugFormat = s.setDebugFormat := rfl

/-- Value of a sequence of decimal digits. -/
def digitsValue (ds : List Char) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0

/-- [format.string.std]: parses *fill-and-align*ₒₚₜ: *fill*ₒₚₜ *align*,
where *fill* is any character other than `{` or `}`. -/
def parseFillAndAlign : List Char → Option Char × Option FmtAlign × List Char
  | f :: a :: rest =>
    match FmtAlign.ofChar a with
    | some al => if f ≠ '{' ∧ f ≠ '}' then (some f, some al, rest) else
        match FmtAlign.ofChar f with
        | some al' => (none, some al', a :: rest)
        | none => (none, none, f :: a :: rest)
    | none =>
      match FmtAlign.ofChar f with
      | some al' => (none, some al', a :: rest)
      | none => (none, none, f :: a :: rest)
  | [a] =>
    match FmtAlign.ofChar a with
    | some al => (none, some al, [])
    | none => (none, none, [a])
  | [] => (none, none, [])

/-- [format.string.std]: parses *width*ₒₚₜ: a *positive-integer* (no
leading `0`), or `{` *arg-id*ₒₚₜ `}`. The outer `Option` is `none` when a
`{` is not followed by a well-formed *arg-id*ₒₚₜ `}` (a `format_error`). -/
def parseWidth (s : List Char) : Option (Option FmtWidth × List Char) :=
  match s with
  | '{' :: rest =>
    let ds := rest.takeWhile Char.isDigit
    match rest.dropWhile Char.isDigit with
    | '}' :: rest' =>
      if ds = [] then some (some (.arg none), rest')
      else if ds.head? = some '0' ∧ ds.length ≠ 1 then none
      else some (some (.arg (some (digitsValue ds))), rest')
    | _ => none
  | c :: _ =>
    if c.isDigit ∧ c ≠ '0' then
      some (some (.literal (digitsValue (s.takeWhile Char.isDigit))), s.dropWhile Char.isDigit)
    else some (none, s)
  | [] => some (none, [])

/-- Consumes one optional terminal character. -/
def parseOptChar (c : Char) : List Char → Bool × List Char
  | d :: rest => if d = c then (true, rest) else (false, d :: rest)
  | [] => (false, [])

/-- [syserr.fmt]/2-3: `parse(ctx)`: parses the format specifier (the
characters of the *format-spec* from `ctx.begin()`) as an
*error-code-format-spec*, yielding the stored specifiers and the iterator
past the end of the *error-code-format-spec* (the remaining characters).
`none` models the `format_error` thrown when the range does not end, or
continue with `}`, after the specification ([formatter.requirements]). -/
def ErrorCodeFormatSpec.parse (s : List Char) : Option (ErrorCodeFormatSpec × List Char) :=
  let (fill, align, s₁) := parseFillAndAlign s
  match parseWidth s₁ with
  | none => none
  | some (width, s₂) =>
    let (debug, s₃) := parseOptChar '?' s₂
    let (useS, s₄) := parseOptChar 's' s₃
    match s₄ with
    | [] | '}' :: _ => some ({ fill, align, width, debug, useS }, s₄)
    | _ => none

#guard ErrorCodeFormatSpec.parse [] = some ({}, [])
#guard ErrorCodeFormatSpec.parse "}".toList = some ({}, "}".toList)
#guard ErrorCodeFormatSpec.parse "s}".toList = some ({ useS := true }, "}".toList)
#guard ErrorCodeFormatSpec.parse "?s".toList = some ({ debug := true, useS := true }, [])
#guard ErrorCodeFormatSpec.parse "*^20?}x".toList =
  some ({ fill := some '*', align := some .center, width := some (.literal 20), debug := true },
    "}x".toList)
#guard ErrorCodeFormatSpec.parse ">{}s}".toList =
  some ({ align := some .right, width := some (.arg none), useS := true }, "}".toList)
#guard ErrorCodeFormatSpec.parse "{3}".toList =
  some ({ width := some (.arg (some 3)) }, [])
#guard ErrorCodeFormatSpec.parse "s?".toList = none  -- options out of grammar order
#guard ErrorCodeFormatSpec.parse "d".toList = none
#guard ErrorCodeFormatSpec.parse "05".toList = none  -- width is a positive-integer
#guard ErrorCodeFormatSpec.parse "{x}".toList = none
#guard (ErrorCodeFormatSpec.parse "*^20?}x".toList).all (·.1.WF)

/-- [syserr.fmt]/2: unparses a width. -/
def FmtWidth.unparse : FmtWidth → List Char
  | .literal n => (toString n).toList
  | .arg none => "{}".toList
  | .arg (some i) => '{' :: (toString i).toList ++ ['}']

/-- [syserr.fmt]/2: the characters of an *error-code-format-spec*, in
grammar order. -/
def ErrorCodeFormatSpec.unparse (s : ErrorCodeFormatSpec) : List Char :=
  s.fill.toList ++ (match s.align with
    | some .left => ['<'] | some .right => ['>'] | some .center => ['^'] | none => []) ++
  (match s.width with | some w => w.unparse | none => []) ++
  (if s.debug then ['?'] else []) ++ (if s.useS then ['s'] else [])

#guard (ErrorCodeFormatSpec.parse "*^20?s".toList).map (·.1.unparse) = some "*^20?s".toList
#guard (ErrorCodeFormatSpec.parse ">{1}s".toList).map (·.1.unparse) = some ">{1}s".toList

/-- [syserr.fmt]/5: what the formatting of an `error_code` delegates to
other subclauses, to the Unicode Standard and to the implementation. -/
structure ErrorCodeFormatEnv where
  /-- Whether the ordinary literal encoding is UTF-8 ([lex.charset]). -/
  literalEncodingIsUtf8 : Bool
  /-- [syserr.fmt]/5.1: transcoding to UTF-8 with maximal subparts of
  ill-formed subsequences substituted with U+FFFD (Unicode Standard,
  Chapter 3.9, "U+FFFD Substitution in Conversion"). -/
  transcodeUtf8 : CppString → CppString
  /-- [syserr.fmt]/5.2: transcoding to an implementation-defined encoding
  (which may depend on whether `charT` is `char`). -/
  transcodeImplDefined : (charTIsChar : Bool) → CppString → CppString
  /-- [format.string.escaped]: formatting as an escaped string. -/
  escape : CppString → CppString
  /-- [format.string.std]: the estimated width of a string in field width
  units. -/
  estimatedWidth : CppString → Nat
  /-- [format.string.std]: the value of the formatting argument used as a
  dynamic *width* `{` *arg-id*ₒₚₜ `}`. -/
  dynamicWidth : Option Nat → Nat

/-- [syserr.fmt]/5: the string `msg`. If the `s` option is used, then
`ec.message()` transcoded to UTF-8 when `charT` is `char` and the
ordinary literal encoding is UTF-8, and otherwise transcoded to an
implementation-defined encoding. Without `s`, `msg` is
`format("{}:{}", ec.category().name(), ec.value())`. If the `?` option is
used `msg` is formatted as an escaped string. -/
def ErrorCodeFormatSpec.msg (F : ErrorCodeFormatEnv) (E : SysErrEnv) (charTIsChar : Bool)
    (spec : ErrorCodeFormatSpec) (ec : ErrorCode) : CppString :=
  let msg :=
    if spec.useS then
      if charTIsChar && F.literalEncodingIsUtf8 then F.transcodeUtf8 (ec.message E)
      else F.transcodeImplDefined charTIsChar (ec.message E)
    else (E.objects ec.category).name ++ lit ":" ++ decimal ec.value
  if spec.debug then F.escape msg else msg

/-- [format.string.std]: the minimum field width requested by a *width*. -/
def FmtWidth.resolve (F : ErrorCodeFormatEnv) : FmtWidth → Nat
  | .literal n => n
  | .arg i => F.dynamicWidth i

/-- [format.string.std]: `msg` adjusted according to *fill-and-align* and
*width*: padded with the fill character (default: space) to the minimum
field width, on the right for `<` (the default for non-arithmetic types),
on the left for `>`, and with ⌊n/2⌋ before and ⌈n/2⌉ after for `^`. -/
def fmtAdjust (F : ErrorCodeFormatEnv) (fill : Option Char) (align : Option FmtAlign)
    (width : Option FmtWidth) (msg : CppString) : CppString :=
  let n := (width.map (·.resolve F)).getD 0 - F.estimatedWidth msg
  let f := fill.getD ' '
  match align.getD .left with
  | .left => msg ++ List.replicate n f
  | .right => List.replicate n f ++ msg
  | .center => List.replicate (n / 2) f ++ msg ++ List.replicate (n - n / 2) f

/-- [syserr.fmt]/5-6: `format(ec, ctx)`: writes `msg` into `ctx.out()`,
adjusted according to the *error-code-format-spec*; the result is the
sequence of characters written (the returned iterator is past its end). -/
def ErrorCodeFormatSpec.format (F : ErrorCodeFormatEnv) (E : SysErrEnv) (charTIsChar : Bool)
    (spec : ErrorCodeFormatSpec) (ec : ErrorCode) : CppString :=
  fmtAdjust F spec.fill spec.align spec.width (spec.msg F E charTIsChar ec)

/-- [syserr.fmt]/5, [syserr.errcode.nonmembers]/2: with the empty
specification `{}`, formatting produces the same characters as stream
insertion. -/
theorem ErrorCodeFormatSpec.format_default (F : ErrorCodeFormatEnv) (E : SysErrEnv)
    (charTIsChar : Bool) (ec : ErrorCode) :
    ErrorCodeFormatSpec.format F E charTIsChar {} ec = ec.streamInsert E := by
  simp [format, msg, fmtAdjust, ErrorCode.streamInsert]

/-- [syserr.fmt]/5: without a *width* nothing is added to `msg`. -/
theorem ErrorCodeFormatSpec.format_no_width (F : ErrorCodeFormatEnv) (E : SysErrEnv)
    (charTIsChar : Bool) (spec : ErrorCodeFormatSpec) (ec : ErrorCode) (h : spec.width = none) :
    spec.format F E charTIsChar ec = spec.msg F E charTIsChar ec := by
  simp only [format, fmtAdjust, h]
  cases spec.align.getD .left <;> simp

/-- [syserr.fmt]/5: the written output always contains `msg`. -/
theorem ErrorCodeFormatSpec.msg_infix_format (F : ErrorCodeFormatEnv) (E : SysErrEnv)
    (charTIsChar : Bool) (spec : ErrorCodeFormatSpec) (ec : ErrorCode) :
    spec.msg F E charTIsChar ec <:+: spec.format F E charTIsChar ec := by
  simp only [format, fmtAdjust]
  cases spec.align.getD .left
  · exact ⟨[], _, by simp; rfl⟩
  · exact ⟨_, [], by simp; rfl⟩
  · exact ⟨_, _, rfl⟩

/-- [syserr.fmt]/5: when characters have width 1, the adjusted output has
at least the minimum field width. -/
theorem fmtAdjust_length (F : ErrorCodeFormatEnv) (fill : Option Char) (align : Option FmtAlign)
    (width : Option FmtWidth) (msg : CppString) (h : F.estimatedWidth msg = msg.length) :
    (fmtAdjust F fill align width msg).length =
      max msg.length ((width.map (·.resolve F)).getD 0) := by
  simp only [fmtAdjust, h]
  cases align.getD .left <;> simp <;> omega

end CppStd.Diagnostics.Part01
