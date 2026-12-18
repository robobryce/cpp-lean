import CppStd.Text.Part03.Format.Format

/-!
# [format.syn] Header `<format>` synopsis, and [format.err.report]

The synopsis declares the context types, `formatter`, `formattable`,
`range_format`, `format_kind`, `basic_format_string`,
`dynamic-format-string`, `format_to_n_result`, and the formatting
functions. The entities specified in this unit (`basic_format_string`,
`dynamic-format-string`, `format_to_n_result`, and the functions) are
defined in `CppStd.Text.Part03.Format.Format`; the ones specified in later
units ([format.parse.context], [format.context], [format.args],
[format.formatter], [format.range]) are given here as the minimal local
definitions that the synopsis's signatures need.
-/

namespace CppStd.Text.Part03

/-! ## `range_format` and `format_kind` ([format.range]) -/

/-- [format.syn]: `enum class range_format { disabled, map, set, sequence,
string, debug_string }`: exactly these six enumerators. -/
inductive RangeFormat where
  /-- `range_format::disabled`. -/
  | disabled
  /-- `range_format::map`. -/
  | map
  /-- `range_format::set`. -/
  | set
  /-- `range_format::sequence`. -/
  | sequence
  /-- `range_format::string`. -/
  | string
  /-- `range_format::debug_string`. -/
  | debug_string
  deriving Repr, DecidableEq, Inhabited

/-- [format.syn]: `range_format` has exactly six enumerators. -/
theorem RangeFormat.card : [RangeFormat.disabled, .map, .set, .sequence, .string, .debug_string].length = 6 := rfl

/-- [format.syn]: `template<class R> constexpr unspecified format_kind = unspecified;`
with the `input_range` specialization: a function from ranges
(types) to `range_format`. -/
def FormatKind := Type → Option RangeFormat

/-- [format.syn]: `enable_nonlocking_formatter_optimization<T, charT>` is
`false` unless a specialization says otherwise ([format.formatter.locking]). -/
def enableNonlockingFormatterOptimization (_T : Type) (_charT : Type) : Bool := false

/-! ## `formatter`, `formattable` ([format.formatter]) -/

/-- [format.syn]: `template<class T, class charT = char> struct formatter`:
the formatter specialization for a type of kind `k`: `parse` consumes a
format-spec and `format` produces the representation. -/
structure Formatter (I : FormatImpl) (k : ArgKind) where
  /-- `constexpr typename ParseContext::iterator parse(ParseContext& ctx)`. -/
  parse : List Char → Except FormatError StdFormatSpec
  /-- `template<class FormatContext> typename FormatContext::iterator
  format(const T& value, FormatContext& ctx) const;` formats `value` with
  the given specification and minimum field width, into the context. -/
  format : StdFormatSpec → Nat → Arg → Except FormatError (List Char)

/-- The default formatter for a kind: parses a standard format-specifier
([format.string.std]) and formats as [format.string.std] specifies. -/
def stdFormatter (I : FormatImpl) (k : ArgKind) : Formatter I k where
  parse := fun s =>
    match parseStdFormatSpec s with
    | some (sp, []) => if validSpecFor k sp then .ok sp else .error <| .mk "invalid format-spec"
    | _ => .error <| .mk "invalid format-spec"
  format := fun sp min a => formatArg I sp min a

/-- [format.syn]: `formattable<T, charT>`: a type `T` is formattable if
`formatter<remove_cvref_t<T>, charT>` satisfies the formatter requirements
([format.formatter]). Modeled: a kind is formattable with the implementation
`I` if its standard formatter accepts every standard format-specification
valid for it and produces the [format.string.std] representation. -/
def Formattable (I : FormatImpl) (k : ArgKind) : Prop :=
  ∀ s sp, parseStdFormatSpec s = some (sp, []) → validSpecFor k sp →
    Formatter.parse (stdFormatter I k) s = .ok sp ∧
      Formatter.format (stdFormatter I k) sp 0 (sampleArg k) = formatArg I sp 0 (sampleArg k)

/-- The standard formatter conforms by construction. -/
theorem stdFormatter_formattable (I : FormatImpl) (k : ArgKind) : Formattable I k := by
  intro s sp hp hv
  simp only [stdFormatter, hp, hv]
  refine ⟨?_, ?_⟩ <;> simp

/-! ## `basic_format_parse_context`, `basic_format_args`, `basic_format_context` -/

/-- [format.syn]: `template<class charT> class basic_format_parse_context`:
over a format string range, with the automatic argument index counter. -/
structure BasicFormatParseContext where
  /-- The whole format string range `[begin, end)`. -/
  whole : List Char
  /-- The current position in the range. -/
  pos : Nat
  /-- The next automatic argument index ([format.parse.context]/4). -/
  nextArgId : Nat

/-- [format.parse.context]/4: `check_arg_id(id)` has no effect when manual
indexing is in use; the index is in range when `id < num_args`. -/
def BasicFormatParseContext.checkArgId (_ctx : BasicFormatParseContext) (numArgs : Nat) (id : Nat) :
    Except FormatError Unit :=
  if id < numArgs then .ok () else .error <| .mk "argument index out of range"

/-- [format.parse.context]/5: `next_arg_id()` increments and returns the
automatic argument index; throws if manual indexing has been used. -/
def BasicFormatParseContext.nextAutoArgId (ctx : BasicFormatParseContext) (manual : Bool) :
    Except FormatError (Nat × BasicFormatParseContext) :=
  if manual then .error <| .mk "mixing automatic and manual indexing"
  else .ok (ctx.nextArgId, { ctx with nextArgId := ctx.nextArgId + 1 })

/-- [format.syn]: `template<class Context> class basic_format_args`: the
formatted arguments; `get(id)` returns the argument with index `id`. -/
structure BasicFormatArgs where
  /-- The arguments, in order. -/
  args : List Arg

/-- `basic_format_arg<Context> get(size_t id) const`: the argument with
index `id`, if any. -/
def BasicFormatArgs.get (a : BasicFormatArgs) (id : Nat) : Option Arg := a.args[id]?

/-- `get(id)` returns the `id`-th argument when in range. -/
theorem BasicFormatArgs.get_eq (a : BasicFormatArgs) (id : Nat) (h : id < a.args.length) :
    a.get id = some a.args[id] := List.getElem?_eq_getElem h

/-- [format.syn]: `template<class Out, class charT> class basic_format_context`:
the output iterator, the locale and the argument store. -/
structure BasicFormatContext (It : Type) where
  /-- `Out out()`: the output iterator. -/
  out : It
  /-- The locale (which fixes the implementation's `numpunct` facets). -/
  impl : FormatImpl
  /-- `basic_format_args<basic_format_context> args()`. -/
  args : BasicFormatArgs

/-- `format_context` = `basic_format_context<unspec, char>`: the character
type is `char`. -/
abbrev FormatContext (It : Type) := BasicFormatContext It

/-! ## `format_to_n_result` ([format.syn]/1) -/

/-- [format.syn]/1: `format_to_n_result` has the template parameters, data
members and special members specified, and *no base classes or members
other than those specified*: every value is determined by `out` and `size`. -/
theorem FormatToNResult.ext {It : Type} (r r' : FormatToNResult It)
    (hout : r.out = r'.out) (hsize : r.size = r'.size) : r = r' := by
  cases r; cases r'; simp only [FormatToNResult.mk.injEq]; exact ⟨hout, hsize⟩

/-- [format.syn]/1: there is no member of `format_to_n_result` other than
`out` and `size`: the structure is inhabited exactly by pairs. -/
theorem FormatToNResult.eta {It : Type} (r : FormatToNResult It) :
    r = ⟨r.out, r.size⟩ := rfl

/-! ## The functions of the synopsis ([format.functions]) -/

/-- [format.syn]: the signatures declared in the header, each instantiated by
the function specified in [format.functions]. The overloads taking a
`const locale&` differ only in the `numpunct` facets used, modeled by
`FormatImpl`; the overloads without a locale use the global C locale. -/
structure FormatApi (out : OutIterator Char) where
  /-- `string format(format_string<Args...> fmt, Args&&... args)`. -/
  format : List Arg → List Char → Except FormatError (List Char) := format
  /-- `string format(const locale& loc, format_string<Args...> fmt, Args&&... args)`. -/
  formatWithLocale : FormatImpl → List Arg → List Char → Except FormatError (List Char)
  /-- `string vformat(string_view fmt, format_args args)`. -/
  vformat : List Arg → List Char → Except FormatError (List Char) := vformat default
  /-- `string vformat(const locale& loc, string_view fmt, format_args args)`. -/
  vformatWithLocale : FormatImpl → List Arg → List Char → Except FormatError (List Char)
  /-- `Out format_to(Out out, format_string<Args...> fmt, Args&&... args)`. -/
  formatTo : out.It → List Arg → List Char → Except FormatError out.It := fun it => formatTo out it
  /-- `Out format_to(Out out, const locale& loc, ...)`. -/
  formatToWithLocale : FormatImpl → out.It → List Arg → List Char → Except FormatError out.It
  /-- `Out vformat_to(Out out, string_view fmt, format_args args)`. -/
  vformatTo : out.It → List Arg → List Char → Except FormatError out.It := fun it => vformatTo out it
  /-- `Out vformat_to(Out out, const locale& loc, ...)`. -/
  vformatToWithLocale : FormatImpl → out.It → List Arg → List Char → Except FormatError out.It
  /-- `format_to_n_result<Out> format_to_n(Out out, iter_difference_t<Out> n, fmt, args...)`. -/
  formatToN : out.It → Nat → List Arg → List Char → Except FormatError (FormatToNResult out.It) :=
    fun it => formatToN out it
  /-- `format_to_n(Out out, n, const locale& loc, ...)`. -/
  formatToNWithLocale : FormatImpl → out.It → Nat → List Arg → List Char →
    Except FormatError (FormatToNResult out.It)
  /-- `size_t formatted_size(format_string<Args...> fmt, Args&&... args)`. -/
  formattedSize : List Arg → List Char → Except FormatError Nat := formattedSize
  /-- `size_t formatted_size(const locale& loc, fmt, args...)`. -/
  formattedSizeWithLocale : FormatImpl → List Arg → List Char → Except FormatError Nat

/-- [format.functions]: the overloads with a locale. -/
def stdFormatApi (out : OutIterator Char) : FormatApi out where
  formatWithLocale I := vformat I
  vformatWithLocale I := vformat I
  formatToWithLocale I it := fun args fmt => (vformat I args fmt).map (fun s => s.foldl out.write it)
  vformatToWithLocale I it := fun args fmt => (vformat I args fmt).map (fun s => s.foldl out.write it)
  formatToNWithLocale I it n := fun args fmt => do
    let s ← vformat I args fmt
    let m := min n s.length
    .ok ⟨s.take m |>.foldl out.write it, s.length⟩
  formattedSizeWithLocale I := fun args fmt => (vformat I args fmt).map (fun s => s.length)

/-- The locale overloads with the global C locale's facets are the plain
overloads. -/
theorem stdFormatApi_global (out : OutIterator Char) :
    (stdFormatApi out).formatWithLocale default = format
    ∧ (stdFormatApi out).vformatWithLocale default = vformat default
    ∧ (stdFormatApi out).formatToWithLocale default = formatTo out
    ∧ (stdFormatApi out).vformatToWithLocale default = vformatTo out
    ∧ (stdFormatApi out).formatToNWithLocale default = formatToN out
    ∧ (stdFormatApi out).formattedSizeWithLocale default = formattedSize := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, rfl⟩
  · funext it args fmt
    simp only [stdFormatApi, formatTo, vformatTo]
  · funext it n args fmt
    simp only [stdFormatApi, formatToN]

end CppStd.Text.Part03
