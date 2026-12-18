import CppStd.Text.Part03.Format.Formatter

/-!
# [format.string.general] Format strings, and [format.functions] the
formatting functions

Draft: `source/text.tex`, [format.string.general], [format.err.report],
[format.fmt.string], [format.functions], [format.syn], with the synopsis
entities that these subclauses specify.
-/

namespace CppStd.Text.Part03

instance : Inhabited Arg := ⟨.int 0⟩

/-! ## [format.string.general]/1: syntax -/

/-- The pieces of a format string: characters copied unchanged, escape
sequences (`{{` or `}}`), and replacement fields with an optional `arg-id`
and an optional `format-specifier`. -/
inductive FmtItem where
  /-- A character that is not part of a replacement field or escape sequence. -/
  | lit (c : Char)
  /-- An escape sequence `{{` or `}}`, replaced with `{` or `}`. -/
  | esc (c : Char)
  /-- A replacement field `{` `opt{arg-id}` `opt{: format-spec}` `}`. -/
  | field (argId : Option Nat) (spec : List Char)
  deriving Repr, DecidableEq

/-- The remainder of a replacement field after `{`: `opt{arg-id}`
`opt{: format-spec}` `}`, where `format-spec` cannot start with `}`. -/
def parseField (rest : List Char) : Except FormatError (FmtItem × List Char) :=
  match rest with
  | '}' :: r => .ok (.field none [], r)
  | ':' :: '}' :: _ => .error <| .mk "format-spec cannot start with }"
  | ':' :: r =>
      match r.splitAt (findBrace 0 r 0) with
      | (spec, '}' :: r') => .ok (.field none spec, r')
      | _ => .error <| .mk "unterminated replacement field"
  | _ =>
      match parseArgId rest with
      | none => .error <| .mk "invalid replacement field"
      | some (n, r1) =>
          if r1.head? = some ':' then
            match r1.tail with
            | '}' :: _ => .error <| .mk "format-spec cannot start with }"
            | r =>
                match r.splitAt (findBrace 0 r 0) with
                | (spec, '}' :: r') => .ok (.field (some n) spec, r')
                | _ => .error <| .mk "unterminated replacement field"
          else if r1.head? = some '}' then .ok (.field (some n) [], r1.tail)
          else .error <| .mk "invalid replacement field"
where
  /-- The number of characters before the first `}` at brace depth `d`
  (or to the end); nested `{` … `}` are skipped. -/
  findBrace : Nat → List Char → Nat → Nat
  | 0, '}' :: _, k => k
  | d + 1, '}' :: r, k => findBrace d r (k + 1)
  | d, '{' :: r, k => findBrace (d + 1) r (k + 1)
  | d, _ :: r, k => findBrace d r (k + 1)
  | _, [], k => k

/-- [format.string.general]/1: parse a format string into its pieces. An
unmatched `{` or `}` is not part of any format string. `k` bounds the
recursion (`s.length + 1` suffices). -/
def parseFormatStringGo : Nat → List Char → Except FormatError (List FmtItem)
  | _, [] => .ok []
  | k, '{' :: '{' :: rest => (parseFormatStringGo k rest).map (fun is => .esc '{' :: is)
  | k, '}' :: '}' :: rest => (parseFormatStringGo k rest).map (fun is => .esc '}' :: is)
  | k + 1, '{' :: rest => do
      let (f, r) ← parseField rest
      let is ← parseFormatStringGo k r
      .ok (f :: is)
  | 0, '{' :: _ => .error <| .mk "unterminated replacement field"
  | _, '}' :: _ => .error <| .mk "unmatched } in format string"
  | k, c :: rest => (parseFormatStringGo k rest).map (fun is => .lit c :: is)

/-- [format.string.general]/1: parse a format string into its pieces. -/
def parseFormatString (s : List Char) : Except FormatError (List FmtItem) :=
  parseFormatStringGo s.length s

/-! ## [format.string.general]/2, 4, 5: argument indices and specifications -/

/-- A replacement field whose `arg-id` and nested width/precision `arg-id`s
have been resolved to argument indices, with its parsed specification. -/
structure ResolvedField where
  /-- The index of the argument formatted by the field. -/
  index : Nat
  /-- The parsed `format-spec`, with `width` and `precision` resolved to
  literal values. -/
  spec : StdFormatSpec
  deriving Repr, DecidableEq

/-- The indexing mode of a format string so far: undetermined, automatic
(all `arg-id`s omitted) or manual (all present). -/
inductive IndexMode where
  /-- No `arg-id` seen yet. -/
  | undetermined
  /-- All `arg-id`s omitted: indices 0, 1, 2, … in order. -/
  | automatic
  /-- All `arg-id`s present. -/
  | manual
  deriving Repr, DecidableEq

/-- Resolve the `width` (or `precision`) option of a specification: an
option `{` `opt{arg-id}` `}` takes the value of the corresponding argument,
which shall be of integer type and non-negative; an omitted `arg-id` takes
the next automatic index. Returns the value, the next automatic index and
the indexing mode. -/
def resolveSizeOpt (args : List Arg) (next : Nat) (o : Option SizeOpt) :
    Except FormatError (Nat × Nat × IndexMode) :=
  match o with
  | none => .ok (0, next, .undetermined)
  | some (.literal n) => .ok (n, next, .undetermined)
  | some (.argId id) =>
      let (idx, next', mode') :=
        match id with
        | some n => (n, next, .manual)
        | none => (next, next + 1, .automatic)
      if h : idx < args.length then
        match args[idx] with
        | .int v => if 0 ≤ v then .ok (v.toNat, next', mode') else .error <| .mk "negative width"
        | _ => .error <| .mk "width argument is not of integer type"
      else .error <| .mk "argument index out of range"

/-- [format.string.general]/2, 4, 5: resolve the fields of a format string
for the given arguments. Fails (the string is not a format string for
`args`) if an `arg-id` has no argument, if automatic and manual indexing are
mixed, or if a `format-spec` does not conform to the format specifications
for the argument's type. -/
def resolveFields (args : List Arg) : List FmtItem → Nat → IndexMode →
    Except FormatError (List ResolvedField)
  | [], _, _ => .ok []
  | .lit _ :: rest, next, mode => resolveFields args rest next mode
  | .esc _ :: rest, next, mode => resolveFields args rest next mode
  | .field id spec :: rest, next, mode => do
      let (idx, next₁, mode₁) :=
        match id with
        | some n => (n, next, IndexMode.manual)
        | none => (next, next + 1, IndexMode.automatic)
      let mode := match mode with | .undetermined => mode₁ | m => m
      if mode ≠ mode₁ then .error <| .mk "mixing automatic and manual indexing"
      else if h : idx < args.length then
        match parseStdFormatSpec spec with
          | some (sp, []) => do
              if !validSpecFor args[idx].kind sp then
                .error <| .mk "format-spec is not valid for the argument type"
              else do
                let (w, next₂, mode₂) ← resolveSizeOpt args next₁ sp.width
                let (p, next₃, mode₃) ← resolveSizeOpt args next₂ sp.precision
                if mode₂ ≠ .undetermined && mode₂ ≠ mode then
                  .error <| .mk "mixing automatic and manual indexing"
                else if mode₃ ≠ .undetermined && mode₃ ≠ mode then
                  .error <| .mk "mixing automatic and manual indexing"
                else do
                  let rest' ← resolveFields args rest next₃ mode
                  let w' := sp.width.map (fun _ => SizeOpt.literal w)
                  let p' := sp.precision.map (fun _ => SizeOpt.literal p)
                  .ok (⟨idx, { sp with width := w', precision := p' }⟩ :: rest')
          | _ => .error <| .mk "invalid format-spec"
        else .error <| .mk "argument index out of range"
termination_by items _ _ => items.length

/-- [format.string.general]/2–5: `fmt` is a *format string* for `args`. -/
def IsFormatStringFor (args : List Arg) (fmt : List Char) : Prop :=
  (parseFormatString fmt).bind (fun items => resolveFields args items 0 IndexMode.undetermined) |>.isOk

/-- Resolve a format string for `args`, or fail. -/
def resolveFormatString (args : List Arg) (fmt : List Char) :
    Except FormatError (List ResolvedField) :=
  parseFormatString fmt >>= fun items => resolveFields args items 0 .undetermined

/-- The value of a resolved option. -/
def sizeOptValue : SizeOpt → Nat
  | .literal n => n
  | .argId _ => 0

/-- The body of `vformat`: apply each resolved field to its argument, copying
literal characters and escape sequences unchanged. -/
def vformatGo (I : FormatImpl) (args : List Arg) :
    List FmtItem → List ResolvedField → Except FormatError (List Char)
  | [], [] => .ok []
  | .lit c :: is, fs => (vformatGo I args is fs).map (fun o => c :: o)
  | .esc c :: is, fs => (vformatGo I args is fs).map (fun o => c :: o)
  | .field _ _ :: is, f :: fs => do
      let min := f.spec.width.map sizeOptValue |>.getD 0
      let body ← formatArg I f.spec min args[f.index]!
      let o ← vformatGo I args is fs
      .ok (body ++ o)
  | _, _ => .error <| .mk "internal: fields and items disagree"

/-- [format.functions] `vformat(fmt, args)`: the character representation of
formatting the arguments according to `fmt`; throws `format_error` if `fmt`
is not a format string for `args`. -/
def vformat (I : FormatImpl) (args : List Arg) (fmt : List Char) :
    Except FormatError (List Char) :=
  (parseFormatString fmt).bind fun items =>
    (resolveFields args items 0 IndexMode.undetermined).bind (vformatGo I args items)

/-! ## Examples ([format.string.general]/3, 4, 5) -/

-- [format.string.general]/3: `format("{0}-{{", 8)` == `"8-{"`.
#guard (vformat default [.int 8] "{0}-{{".toList) == .ok "8-{".toList
#guard (vformat default [.string "a".toList, .string "b".toList] "{} to {}".toList)
    == .ok "a to b".toList
#guard (vformat default [.string "a".toList, .string "b".toList] "{1} to {0}".toList)
    == .ok "b to a".toList
-- [format.string.general]/2: mixing automatic and manual indexing is not a format string.
#guard (vformat default [.string "a".toList, .string "b".toList] "{0} to {}".toList |> isFormatError)
#guard (vformat default [.string "a".toList, .string "b".toList] "{} to {1}".toList |> isFormatError)
-- No argument with the index: not a format string.
#guard (vformat default [.int 1] "{1}".toList |> isFormatError)
-- [format.string.general]/5: a format-spec that does not conform for the argument type.
#guard (vformat default [.string "a".toList] "{:d}".toList |> isFormatError)
-- A nested width taken from an argument (automatic index, then manual).
#guard (vformat default [.string "ab".toList, .int 6] "{:{}}".toList) == .ok "ab    ".toList
#guard (vformat default [.string "ab".toList, .int 6] "{0:{1}}".toList) == .ok "ab    ".toList
-- A negative width from an argument throws `format_error`.
#guard (vformat default [.string "ab".toList, .int (-6)] "{:{}}".toList |> isFormatError)
#guard (vformat default [.int 1] "{:{}}".toList |> isFormatError)
-- Precision from an argument, for a string.
#guard (vformat default [.string "123456".toList, .int 3] "{:.{}}".toList) == .ok "123".toList
-- An unmatched `}` or `{` is not a format string.
#guard (vformat default [.int 1] "}".toList |> isFormatError)
#guard (vformat default [.int 1] "{".toList |> isFormatError)
-- Escape sequences.
#guard (vformat default [] "}}".toList) == .ok "}".toList

/-! ## [format.syn] Output iterators and `format_to_n_result` -/

/-- An output iterator over `charT`: `*out = c` then `++out`. -/
structure OutIterator (α : Type) where
  /-- The type of the iterator. -/
  It : Type
  /-- Writes one element and advances. -/
  write : It → α → It
  /-- `out + n`. -/
  add : It → Nat → It

/-- [format.syn]/1: `template<class Out> struct format_to_n_result { Out out;
iter_difference_t<Out> size; }`: exactly these two members. -/
structure FormatToNResult (It : Type) where
  /-- `out`: `out + M`. -/
  out : It
  /-- `size`: `N`, the number of characters in the full representation. -/
  size : Nat
  deriving Repr, DecidableEq

/-! ## [format.functions] The formatting functions -/

/-- [format.functions] `vformat_to(out, fmt, args)`: places the character
representation into the range `out` to `out + N` and returns `out + N`;
throws as specified in [format.err.report]. -/
def vformatTo (out : OutIterator Char) (it : out.It) (args : List Arg) (fmt : List Char) :
    Except FormatError out.It :=
  (vformat default args fmt).map (fun s => s.foldl out.write it)

/-- [format.functions] `format_to(out, fmt, args...)`:
`return vformat_to(std::move(out), fmt.str, make_format_args(args...));`. -/
def formatTo (out : OutIterator Char) (it : out.It) (args : List Arg) (fmt : List Char) :
    Except FormatError out.It :=
  vformatTo out it args fmt

/-- `format_to` is `vformat_to` applied to the same arguments. -/
theorem formatTo_eq_vformatTo (out : OutIterator Char) (it : out.It) (args : List Arg)
    (fmt : List Char) : formatTo out it args fmt = vformatTo out it args fmt := rfl

/-- [format.functions] `formatted_size(fmt, args...)`: the number of
characters in the character representation. -/
def formattedSize (args : List Arg) (fmt : List Char) : Except FormatError Nat :=
  (vformat default args fmt).map (fun s => s.length)

/-- [format.functions] `format_to_n(out, n, fmt, args...)`: places the first
`M = clamp(n, 0, N)` characters into `out` to `out + M` and returns
`{out + M, N}`. -/
def formatToN (out : OutIterator Char) (it : out.It) (n : Nat) (args : List Arg)
    (fmt : List Char) : Except FormatError (FormatToNResult out.It) := do
  let s ← vformat default args fmt
  let m := min n s.length
  .ok ⟨s.take m |>.foldl out.write it, s.length⟩

/-- `format_to_n` succeeds exactly when `vformat` does, and then returns
`{out + M, N}` with `M = clamp(n, 0, N)`. -/
theorem formatToN_of_ok (out : OutIterator Char) (it : out.It) (n : Nat) (args : List Arg)
    {fmt : List Char} {s : List Char} (h : vformat default args fmt = .ok s) :
    formatToN out it n args fmt
      = .ok ⟨(s.take (min n s.length)).foldl out.write it, s.length⟩ := by
  simp only [formatToN]
  rw [h]
  rfl

/-- `format_to_n` throws `format_error` exactly when `vformat` does. -/
theorem formatToN_of_error (out : OutIterator Char) (it : out.It) (n : Nat) (args : List Arg)
    {fmt : List Char} {e : FormatError} (h : vformat default args fmt = .error e) :
    formatToN out it n args fmt = .error e := by
  simp only [formatToN]
  rw [h]
  rfl

/-- `format_to_n`'s `size` is `N`, i.e. `formatted_size(fmt, args...)`. -/
theorem formatToN_size (out : OutIterator Char) (it : out.It) (n : Nat) (args : List Arg)
    (fmt : List Char) :
    (formatToN out it n args fmt).map (·.size) = formattedSize args fmt := by
  cases hv : vformat default args fmt with
  | error e => simp only [formatToN, formattedSize, hv]; rfl
  | ok s => simp only [formatToN, formattedSize, hv]; rfl

/-- `M = clamp(n, 0, N)` is at most `n` and at most `N`. -/
theorem formatToN_size_le (n N : Nat) : min n N ≤ n ∧ min n N ≤ N := ⟨Nat.min_le_left n N, Nat.min_le_right n N⟩

/-- [format.functions] `format(fmt, args...)`: a string holding the
character representation. -/
def format (args : List Arg) (fmt : List Char) : Except FormatError (List Char) :=
  vformat default args fmt

/-- `formatted_size` is the length of `format`'s result. -/
theorem formattedSize_eq (args : List Arg) (fmt : List Char) (r : Except FormatError (List Char))
    (h : format args fmt = r) : formattedSize args fmt = r.map (fun s => s.length) := by
  simp only [formattedSize, format]
  rw [show vformat default args fmt = r from h]

/-! ## [format.functions]/1: constant subexpressions -/

/-- Which formatter specializations are constexpr-enabled
([format.formatter.spec]). -/
def ConstexprEnabled := ArgKind → Bool

/-- [format.functions]/1: a call to a formatting function is a constant
subexpression only if each used formatter specialization is
constexpr-enabled, and a call using the locale-specific form (`L`) is not a
constant subexpression. -/
def isConstantSubexpression (ce : ConstexprEnabled) (args : List Arg)
    (fields : List ResolvedField) : Bool :=
  fields.all (fun f => ce args[f.index]!.kind && !f.spec.localized)

/-- A call that is a constant subexpression uses only constexpr-enabled
formatters. -/
theorem isConstantSubexpression_of_used {ce : ConstexprEnabled} {args : List Arg}
    {fields : List ResolvedField} (h : isConstantSubexpression ce args fields = true)
    (f : ResolvedField) (hf : f ∈ fields) : ce args[f.index]!.kind = true := by
  simp only [isConstantSubexpression] at h
  have h' := List.all_eq_true.mp h f hf
  simp only [Bool.and_eq_true] at h'
  exact h'.1


/-- A call with the locale-specific form specified is not a constant
subexpression. -/
theorem not_constantSubexpression_of_localized {ce : ConstexprEnabled} {args : List Arg}
    {fields : List ResolvedField} (f : ResolvedField) (hf : f ∈ fields)
    (hl : f.spec.localized = true) :
    isConstantSubexpression ce args fields = false := by
  simp only [isConstantSubexpression]
  cases hall : fields.all (fun f => ce args[f.index]!.kind && !f.spec.localized) with
  | false => rfl
  | true =>
      have h' := List.all_eq_true.mp hall f hf
      simp [hl] at h'

/-! ## [format.err.report] Error reporting -/

/-- [format.err.report]/1: formatting functions throw `format_error` if `fmt`
is not a format string for `args`. -/
theorem vformat_throws_of_not_format_string (I : FormatImpl) (args : List Arg) (fmt : List Char)
    (h : ¬ IsFormatStringFor args fmt) : ∃ e, vformat I args fmt = .error e := by
  simp only [IsFormatStringFor] at h
  cases hf : parseFormatString fmt with
  | error e => exact ⟨e, by simp only [vformat, hf]; rfl⟩
  | ok items =>
      cases hr : resolveFields args items 0 IndexMode.undetermined with
      | error e =>
          refine ⟨e, ?_⟩
          simp only [vformat, hf, Except.bind]
          rw [hr]
      | ok fs =>
          simp only [Except.bind, hf, hr, Except.isOk] at h
          contradiction

/-- Conversely, when `fmt` is a format string for `args`, `vformat` does
not throw `format_error` because of the format string: it succeeds or
fails only inside a formatter specialization. -/
theorem vformat_eq_of_format_string (I : FormatImpl) (args : List Arg) (fmt : List Char)
    (items : List FmtItem) (fields : List ResolvedField)
    (hp : parseFormatString fmt = .ok items)
    (hr : resolveFields args items 0 IndexMode.undetermined = .ok fields) :
    vformat I args fmt = vformatGo I args items fields := by
  simp only [vformat, hp, Except.bind]
  rw [hr]

/-! ## [format.fmt.string] Class template `basic_format_string` -/

/-- A sample argument of each kind, standing for the type of an argument
whose value is irrelevant for deciding whether a string is a format string. -/
def sampleArg : ArgKind → Arg
  | .int => .int 0
  | .charT => .char ' '
  | .bool => .bool false
  | .float => .float 0.0
  | .ptr => .ptr 0
  | .string => .string []

/-- [format.fmt.string]: `basic_format_string<charT, Args...>` holds a string
view `str` that is a format string for arguments of types `Args` (given by
their kinds). -/
structure BasicFormatString (kinds : List ArgKind) where
  /-- `str`. -/
  str : List Char
  /-- `str` is a format string for arguments of the types `Args`. -/
  isFormatString : IsFormatStringFor (kinds.map sampleArg) str
  deriving Repr

open Classical in
/-- [format.fmt.string]/1–3: `template<class T> consteval
basic_format_string(const T& s)`: the call is not a core constant expression
unless `s` is a format string for arguments of types `Args`. -/
noncomputable def basicFormatString? (kinds : List ArgKind) (s : List Char) :
    Option (BasicFormatString kinds) :=
  if h : IsFormatStringFor (kinds.map sampleArg) s then some ⟨s, h⟩ else none

/-- `basic_format_string` construction succeeds exactly for format strings. -/
theorem basicFormatString?_eq_some_iff {kinds : List ArgKind} {s : List Char} :
    basicFormatString? kinds s ≠ none ↔ IsFormatStringFor (kinds.map sampleArg) s := by
  simp only [basicFormatString?, ne_eq]
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => Option.some_ne_none _⟩
  · rename_i h
    exact ⟨fun k => (k rfl).elim, fun hb => (h hb).elim⟩

/-- [format.fmt.string]: `basic_string_view<charT> get() const noexcept`. -/
def BasicFormatString.get {kinds : List ArgKind} (fs : BasicFormatString kinds) : List Char :=
  fs.str

/-- `get()` returns the string the object was constructed with. -/
theorem BasicFormatString.get_eq {kinds : List ArgKind} {s : List Char}
    {h : IsFormatStringFor (kinds.map sampleArg) s} :
    (⟨s, h⟩ : BasicFormatString kinds).get = s := rfl

/-- [format.syn]: `dynamic-format-string<charT>` holds a string view; it is
not copyable. -/
structure DynamicFormatString where
  /-- `str`. -/
  str : List Char
  deriving Repr, DecidableEq

/-- `dynamic_format(fmt)`. -/
def dynamicFormat (fmt : List Char) : DynamicFormatString where
  str := fmt

/-- [format.fmt.string]: the `constexpr` constructor from a
`dynamic-format-string<charT>`, which does not check the string. -/
def BasicFormatString.ofDynamic {kinds : List ArgKind} (s : DynamicFormatString)
    (h : IsFormatStringFor (kinds.map sampleArg) s.str) :
    BasicFormatString kinds where
  str := s.str
  isFormatString := h

end CppStd.Text.Part03
