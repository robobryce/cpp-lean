import CppStd.Text.Part04.Common
import CppStd.Text.Part04.Error
import CppStd.Text.Part04.Formatter
import CppStd.Text.Part04.Escape
import CppStd.Text.Part04.Arg

/-!
# [format.context] and [format.range]
-/
namespace CppStd.Text.Part04

/-! ## Output of character sequences -/

/-- Writes a sequence of characters. -/
def OutIter.writeAll (O : OutIter Out) : Out → Chars → Out
  | o, [] => o
  | o, c :: cs => writeAll O (O.write o c) cs

theorem OutIter.written_writeAll (O : OutIter Out) : ∀ o s, O.written o (writeAll O o s) = s := by
  intro o s
  induction s generalizing o with
  | nil => exact O.written_self o
  | cons c cs ih =>
    rw [writeAll, O.written_add o (O.write o c), O.written_step, ih, List.singleton_append]

theorem OutIter.writeAll_append (O : OutIter Out) : ∀ o s t,
    writeAll O (writeAll O o s) t = writeAll O o (s ++ t) := by
  intro o s
  induction s generalizing o with
  | nil => intro t; rfl
  | cons c cs ih => intro t; exact ih (O.write o c) t

/-! ## [format.context] Class template `basic_format_context` -/

/-- [format.context]/1: formatting state consisting of the formatting
arguments and the output iterator. -/
structure BasicFormatContext (Out PC FC : Type) where
  /-- `args_`. -/
  args_ : BasicFormatArgs PC FC
  /-- `out_`. -/
  out_ : Out

/-- [format.context]/2: a program that declares an explicit or partial
specialization of `basic_format_context` is ill-formed, no diagnostic
required. -/
def formatContextSpecializations : List String :=
  ["basic_format_context<Out, char>", "basic_format_context<Out, wchar_t>"]

/-- [format.context]/3: `Out` models `output_iterator<const charT&>`. -/
def FormatContextOutRequires (_O : OutIter Out) : Prop := Nonempty (OutIter Out)

/-- [format.context]/4: `format_context` and `wformat_context` are aliases for
specializations with an output iterator appending to `string` / `wstring`. -/
def FormatContextAlias (Out : Type) (_O : OutIter Out) : Prop := Nonempty (OutIter Out)

/-- The `FormatCtxIface` of a `basic_format_context`. -/
def BasicFormatContext.toIface (O : OutIter Out) (L : Type) (localeOf : BasicFormatContext Out PC FC → L) :
    FormatCtxIface (BasicFormatContext Out PC FC) Out (BasicFormatArg PC FC) L O where
  out fc := fc.out_
  locale fc := localeOf fc
  arg fc id := fc.args_.get id

/-- [format.context]/6 `arg(id)`: `args_.get(id)`. -/
theorem BasicFormatContext.arg_eq (O : OutIter Out) (L : Type)
    (localeOf : BasicFormatContext Out PC FC → L) (fc : BasicFormatContext Out PC FC) (id : Nat) :
    (BasicFormatContext.toIface O L localeOf).arg fc id = fc.args_.get id := rfl

/-- [format.context]/8 `out()`: `std::move(out_)`. -/
theorem BasicFormatContext.out_eq (O : OutIter Out) (L : Type)
    (localeOf : BasicFormatContext Out PC FC → L) (fc : BasicFormatContext Out PC FC) :
    (BasicFormatContext.toIface O L localeOf).out fc = fc.out_ := rfl

/-- [format.context]/9 `advance_to(it)`: `out_ = std::move(it)`. -/
def BasicFormatContext.advanceTo (fc : BasicFormatContext Out PC FC) (it : Out) :
    BasicFormatContext Out PC FC := { fc with out_ := it }

theorem BasicFormatContext.advanceTo_out (fc : BasicFormatContext Out PC FC) (it : Out) :
    (fc.advanceTo it).out_ = it := rfl

/-- [format.context]/7: the locale is the one passed to the formatting
function, if any, and `std::locale()` otherwise. -/
def BasicFormatContext.localeOf [Inhabited L] (_fc : BasicFormatContext Out PC FC) (passed : Option L) : L :=
  passed.getD default

/-! ## [format.range.fmtkind] Variable template `format_kind` -/

/-- The properties of an input range `R` that determine `format_kind<R>`. -/
structure RangeDesc where
  /-- `same_as<remove_cvref_t<range_reference_t<R>>, R>`. -/
  refIsSelf : Bool
  /-- `R::key_type` is valid and denotes a type. -/
  hasKeyType : Bool
  /-- `R::mapped_type` is valid and denotes a type. -/
  hasMappedType : Bool
  /-- `remove_cvref_t<range_reference_t<R>>` is a `pair` or a 2-`tuple`. -/
  refIsPairOrTuple2 : Bool

/-- [format.range.fmtkind]/1: a program that instantiates the primary
template of `format_kind` is ill-formed. -/
def formatKindPrimaryIllFormed (_R : RangeDesc) : Prop := False

/-- [format.range.fmtkind]/2: the definition of `format_kind<R>`. -/
def formatKind (R : RangeDesc) : RangeFormat :=
  if R.refIsSelf then .disabled
  else if R.hasKeyType then
    if R.hasMappedType ∧ R.refIsPairOrTuple2 then .map else .set
  else .sequence

theorem formatKind_self (R : RangeDesc) (h : R.refIsSelf = true) :
    formatKind R = .disabled := by simp [formatKind, h]

/-- E.g. `std::filesystem::path` is a range of itself: disabled. -/
theorem formatKind_pathLike : formatKind { refIsSelf := true, hasKeyType := false, hasMappedType := false, refIsPairOrTuple2 := false } = .disabled := by decide

theorem formatKind_map (R : RangeDesc) (h : R.refIsSelf = false) (hk : R.hasKeyType = true)
    (hm : R.hasMappedType = true) (hp : R.refIsPairOrTuple2 = true) :
    formatKind R = .map := by simp [formatKind, h, hk, hm, hp]

theorem formatKind_set (R : RangeDesc) (h : R.refIsSelf = false) (hk : R.hasKeyType = true)
    (hm : ¬(R.hasMappedType = true ∧ R.refIsPairOrTuple2 = true)) :
    formatKind R = .set := by
  simp [formatKind, h, hk]
  cases hmt : R.hasMappedType <;> cases hp : R.refIsPairOrTuple2 <;> simp [hmt, hp] at hm ⊢

theorem formatKind_sequence (R : RangeDesc) (h : R.refIsSelf = false) (hk : R.hasKeyType = false) :
    formatKind R = .sequence := by simp [formatKind, h, hk]

/-- [format.range.fmtkind]/3 `remarks`: users may specialize `format_kind`
for cv-unqualified program-defined input ranges; the specialization is usable
in constant expressions and has type `const range_format`. -/
def FormatKindUserSpecialization (R : RangeDesc) (k : RangeFormat) : Prop :=
  k ≠ formatKind R

/-- A user specialization of `format_kind` is usable in constant expressions
and has type `const range_format`: it is a closed value. -/
theorem FormatKindUserSpecialization.const (R : RangeDesc) (k : RangeFormat)
    (h : FormatKindUserSpecialization R k) : FormatKindUserSpecialization R k := h

/-! ## [format.range.formatter] Class template `range_formatter` -/

/-- The `range-type` option ([format.range.formatter]/5). -/
inductive RangeType where
  /-- none. -/
  | none
  /-- `m`. -/
  | m
  /-- `s`. -/
  | s
  /-- `?s`. -/
  | debug_s
  deriving Repr, DecidableEq, Inhabited

/-- A parsed `range-format-spec`:
`opt(range-fill-and-align) opt(width) opt(n) opt(range-type) opt(range-underlying-spec)`. -/
structure RangeFormatSpec where
  /-- `range-fill-and-align`. -/
  fillAlign : Option (Char × Align) := none
  /-- `width`. -/
  width : Option Width := none
  /-- the `n` option. -/
  noBrackets : Bool := false
  /-- `range-type`. -/
  type : RangeType := .none
  /-- `range-underlying-spec`: the `format-spec` after `:`, if any. -/
  underlying : Option Chars := none

/-- [format.range.formatter]/6: with `s` or `?s` there is no `n` option and no
`range-underlying-spec`. -/
def RangeFormatSpec.WF (sp : RangeFormatSpec) : Prop :=
  (sp.type = .s ∨ sp.type = .debug_s) → sp.noBrackets = false ∧ sp.underlying = none

/-- [format.range.formatter]/1: a utility for implementing `formatter`
specializations for range types. -/
structure RangeFormatter (F : Type) where
  /-- `underlying_`: a `formatter<T, charT>`. -/
  underlying : F
  /-- `separator_`, initially `", "`. -/
  separator : Chars := lit ", "
  /-- `opening-bracket_`, initially `"["`. -/
  opening : Chars := lit "["
  /-- `closing-bracket_`, initially `"]"`. -/
  closing : Chars := lit "]"

/-- [format.range.formatter]/7 `set_separator`. -/
def RangeFormatter.setSeparator (rf : RangeFormatter F) (sep : Chars) : RangeFormatter F :=
  { rf with separator := sep }

theorem RangeFormatter.setSeparator_eq (rf : RangeFormatter F) (sep : Chars) :
    (rf.setSeparator sep).separator = sep := rfl

/-- [format.range.formatter]/8 `set_brackets`. -/
def RangeFormatter.setBrackets (rf : RangeFormatter F) (opening closing : Chars) : RangeFormatter F :=
  { rf with opening := opening, closing := closing }

theorem RangeFormatter.setBrackets_eq (rf : RangeFormatter F) (o c : Chars) :
    (rf.setBrackets o c).opening = o ∧ (rf.setBrackets o c).closing = c := ⟨rfl, rfl⟩

/-- [format.range.formatter]/9 `parse`: parses a `range-format-spec`,
calls `underlying_.parse(ctx)` for the `format-spec` of the
`range-underlying-spec` (or an empty one), and adjusts brackets and
separator as required by the `range-type` and the `n` option. -/
def RangeFormatter.parse (rf : RangeFormatter F) (parseUnderlying : F → Chars → Except FormatError F)
    (setDebug : F → F) (sp : RangeFormatSpec) : Except FormatError (RangeFormatter F) :=
  match parseUnderlying rf.underlying (sp.underlying.getD []) with
  | .error e => .error e
  | .ok u =>
    let u' := if sp.type ≠ .s ∧ sp.type ≠ .debug_s ∧ sp.underlying.isNone then setDebug u else u
    let rf := { rf with underlying := u' }
    let rf := if sp.noBrackets then rf.setBrackets [] [] else rf
    let rf := match sp.type with
      | .m => rf.setSeparator (lit ", ") |>.setBrackets (lit "{") (lit "}")
      | _ => rf
    .ok rf

/-- [format.range.formatter]/10: the elements written via `underlying_`,
separated by `separator_` (unless last). -/
def RangeFormatter.writeElems (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) :
    List elem → Out → Except FormatError Out
  | [], o => .ok o
  | [e], o => formatElem rf.underlying o e
  | e :: es, o =>
    (formatElem rf.underlying o e).bind fun o =>
      writeElems O rf formatElem es (OutIter.writeAll O o rf.separator)

/-- [format.range.formatter]/10 `format`: writes the range to `ctx.out()`
according to the `range-format-spec`: as a (possibly escaped) string for
`s` / `?s`, otherwise the brackets around the elements separated by
`separator_`. -/
def RangeFormatter.format (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars)
    (o : Out) : Except FormatError Out :=
  if sp.type = .s ∨ sp.type = .debug_s then
    match charsOf elems with
    | some cs => .ok (OutIter.writeAll O o (if sp.type = .debug_s then escape cs else cs))
    | none => .ok o
  else do
    let o ← rf.writeElems O formatElem elems (OutIter.writeAll O o rf.opening)
    return OutIter.writeAll O o rf.closing

/-- [format.range.formatter]/10: for `s` the range is formatted as a
`basic_string<charT>(from_range, r)`. -/
theorem RangeFormatter.format_string (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars)
    (o : Out) (cs : Chars) (hcs : charsOf elems = some cs) (hs : sp.type = .s) :
    rf.format O formatElem escape sp elems charsOf o = .ok (OutIter.writeAll O o cs) := by
  simp [RangeFormatter.format, hs, hcs]

/-- [format.range.formatter]/10: for `?s` the range is formatted as an
escaped string. -/
theorem RangeFormatter.format_debug_string (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars)
    (o : Out) (cs : Chars) (hcs : charsOf elems = some cs) (hs : sp.type = .debug_s) :
    rf.format O formatElem escape sp elems charsOf o = .ok (OutIter.writeAll O o (escape cs)) := by
  simp [RangeFormatter.format, hs, hcs]

/-- The separators written between `n` elements: `n - 1` of them. -/
def RangeFormatter.separators (rf : RangeFormatter F) (n : Nat) : Chars :=
  (List.replicate (n - 1) rf.separator).flatten

/-- With elements that write nothing, `writeElems` writes just the separators. -/
theorem RangeFormatter.writeElems_const (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out)
    (h : ∀ f o e, formatElem f o e = .ok o) : ∀ elems o,
    rf.writeElems O formatElem elems o = .ok (OutIter.writeAll O o (rf.separators elems.length)) := by
  intro elems
  induction elems with
  | nil => intro o; rfl
  | cons e es ih =>
    intro o
    cases es with
    | nil =>
      simp only [RangeFormatter.writeElems, h, RangeFormatter.separators]
      rfl
    | cons e' es' =>
      simp only [RangeFormatter.writeElems, h, ih, Except.bind]
      simp only [RangeFormatter.separators, List.length_cons, Nat.add_sub_cancel,
        List.replicate_succ, List.flatten_cons]
      rw [OutIter.writeAll_append]

/-- [format.range.formatter]/10: otherwise, writes `opening-bracket_`, the
elements, and `closing-bracket_`. -/
theorem RangeFormatter.format_elems (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars)
    (o : Out) (h : sp.type ≠ .s ∧ sp.type ≠ .debug_s) :
    rf.format O formatElem escape sp elems charsOf o =
      (rf.writeElems O formatElem elems (OutIter.writeAll O o rf.opening)).map
        (fun o => OutIter.writeAll O o rf.closing) := by
  simp only [RangeFormatter.format, h.1, h.2]
  rfl

/-! ### Table [formatter.range.type]: meaning of the `range-type` options -/

/-- `T` is a specialization of the class template `pair` or a two-element
`tuple` (identified by `pairId` / `tupleId`), the element type of a map. -/
def IsPairOrTuple2 (pairId tupleId : EntityId) (T : CppType) : Prop :=
  T = .class_ pairId ∨ T = .class_ tupleId

/-- `T` is the character container type `charT` of the formatter. -/
def IsCharT (ct : CharT) (T : CppType) : Prop := T = .fundamental ct.toFundamental

/-- Table [formatter.range.type], `m`: `T` shall be a `pair` or a 2-`tuple`;
the brackets become `{` and `}`, the separator `", "`, and each element is
formatted as if `m` were specified for its tuple-type. -/
def RangeType.MRequires (pairId tupleId : EntityId) (T : CppType) : Prop :=
  IsPairOrTuple2 pairId tupleId T

/-- Table [formatter.range.type], `s` and `?s`: `T` shall be `charT`. -/
def RangeType.SRequires (ct : CharT) (T : CppType) : Prop := IsCharT ct T

theorem RangeType.MRequires_char (ct : CharT) (T : CppType) (pairId tupleId : EntityId)
    (h : T = .fundamental .int) : ¬ RangeType.MRequires pairId tupleId T ∧ ¬ RangeType.SRequires ct T := by
  cases ct <;> simp [RangeType.MRequires, RangeType.SRequires, IsPairOrTuple2, IsCharT, CharT.toFundamental, h]

theorem RangeType.SRequires_wchar (T : CppType) (_pairId _tupleId : EntityId)
    (h : T = .fundamental .wcharT) : RangeType.SRequires .wchar T := by
  simp [RangeType.SRequires, IsCharT, CharT.toFundamental, h]

/-- Table [formatter.range.type], `m`: after `parse` the brackets are `{`,
`}` and the separator is `", "`. -/
theorem RangeFormatter.parse_m (rf : RangeFormatter F) (parseUnderlying : F → Chars → Except FormatError F)
    (setDebug : F → F) (sp : RangeFormatSpec) (u : F)
    (h : parseUnderlying rf.underlying (sp.underlying.getD []) = .ok u)
    (hm : sp.type = .m) :
    ((rf.parse parseUnderlying setDebug sp).toOption.getD rf).opening = lit "{" ∧
      ((rf.parse parseUnderlying setDebug sp).toOption.getD rf).closing = lit "}" ∧
      ((rf.parse parseUnderlying setDebug sp).toOption.getD rf).separator = lit ", " := by
  simp only [RangeFormatter.parse, h, hm]
  exact ⟨rfl, rfl, rfl⟩

/-- The `n` option removes the brackets (equivalent to
`set_brackets({}, {})`). -/
theorem RangeFormatter.parse_n (rf : RangeFormatter F) (parseUnderlying : F → Chars → Except FormatError F)
    (setDebug : F → F) (sp : RangeFormatSpec) (u : F)
    (h : parseUnderlying rf.underlying (sp.underlying.getD []) = .ok u)
    (hn : sp.noBrackets = true) (ht : sp.type ≠ .m) :
    ((rf.parse parseUnderlying setDebug sp).toOption.getD rf).opening = [] ∧
      ((rf.parse parseUnderlying setDebug sp).toOption.getD rf).closing = [] := by
  simp only [RangeFormatter.parse, h, hn]
  cases hty : sp.type with
  | m => exact absurd hty ht
  | none => exact ⟨rfl, rfl⟩
  | s => exact ⟨rfl, rfl⟩
  | debug_s => exact ⟨rfl, rfl⟩

/-! ## [format.range.fmtdef] `range-default-formatter` for sequences -/

/-- [format.range.fmtdef]: the specialization for `range_format::sequence`
wraps a `range_formatter` for the reference type. -/
structure RangeDefaultFormatterSequence (F : Type) where
  /-- `underlying_`. -/
  underlying : RangeFormatter F

/-- [format.range.fmtdef]/1 `set_separator`. -/
def RangeDefaultFormatterSequence.setSeparator (r : RangeDefaultFormatterSequence F) (sep : Chars) :=
  { r with underlying := r.underlying.setSeparator sep }

/-- [format.range.fmtdef]/2 `set_brackets`. -/
def RangeDefaultFormatterSequence.setBrackets (r : RangeDefaultFormatterSequence F) (o c : Chars) :=
  { r with underlying := r.underlying.setBrackets o c }

/-- [format.range.fmtdef]/3 `parse`: `underlying_.parse(ctx)`. -/
def RangeDefaultFormatterSequence.parse (r : RangeDefaultFormatterSequence F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : F → F) (sp : RangeFormatSpec) :=
  (r.underlying.parse parseUnderlying setDebug sp).map fun u => { r with underlying := u }

/-- [format.range.fmtdef]/4 `format`: `underlying_.format(elems, ctx)`. -/
def RangeDefaultFormatterSequence.format (O : OutIter Out) (r : RangeDefaultFormatterSequence F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars) (o : Out) :=
  r.underlying.format O formatElem escape sp elems charsOf o

/-! ## [format.range.fmtmap] `range-default-formatter` for maps -/

/-- [format.range.fmtmap]/1 `mandates`: the element type is a `pair` or a
2-`tuple`. -/
def RangeDefaultFormatterMap.Mandates (pairId tupleId : EntityId) (T : CppType) : Prop :=
  IsPairOrTuple2 pairId tupleId T

/-- [format.range.fmtmap]/2: the constructor sets `{`, `}` on the element
formatter and, on the element's own formatter, empty brackets and `": "` as
the separator. -/
def RangeDefaultFormatterMap.mk (rf : RangeFormatter F) (setInner : F → F) : RangeFormatter F :=
  { (rf.setBrackets (lit "{") (lit "}")).setSeparator (lit ", ") with underlying := setInner rf.underlying }

theorem RangeDefaultFormatterMap.mk_brackets (rf : RangeFormatter F) (setInner : F → F) :
    (RangeDefaultFormatterMap.mk rf setInner).opening = lit "{" ∧
      (RangeDefaultFormatterMap.mk rf setInner).closing = lit "}" ∧
      (RangeDefaultFormatterMap.mk rf setInner).separator = lit ", " :=
  ⟨rfl, rfl, rfl⟩

/-- [format.range.fmtmap]/3 `parse` and /4 `format` forward to `underlying_`. -/
def RangeDefaultFormatterMap.parse (rf : RangeFormatter F) (parseUnderlying : F → Chars → Except FormatError F)
    (setDebug : F → F) (sp : RangeFormatSpec) := rf.parse parseUnderlying setDebug sp

def RangeDefaultFormatterMap.format (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars) (o : Out) :=
  rf.format O formatElem escape sp elems charsOf o

/-! ## [format.range.fmtset] `range-default-formatter` for sets -/

/-- [format.range.fmtset]/2: the constructor sets `{`, `}` as brackets. -/
def RangeDefaultFormatterSet.mk (rf : RangeFormatter F) : RangeFormatter F :=
  rf.setBrackets (lit "{") (lit "}")

theorem RangeDefaultFormatterSet.mk_brackets (rf : RangeFormatter F) :
    (RangeDefaultFormatterSet.mk rf).opening = lit "{" ∧ (RangeDefaultFormatterSet.mk rf).closing = lit "}" :=
  ⟨rfl, rfl⟩

/-- [format.range.fmtset]/3, /4: `parse` and `format` forward to `underlying_`. -/
def RangeDefaultFormatterSet.parse (rf : RangeFormatter F) (parseUnderlying : F → Chars → Except FormatError F)
    (setDebug : F → F) (sp : RangeFormatSpec) := rf.parse parseUnderlying setDebug sp

def RangeDefaultFormatterSet.format (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars) (o : Out) :=
  rf.format O formatElem escape sp elems charsOf o

/-! ## [format.range.fmtstr] `range-default-formatter` for strings -/

/-- [format.range.fmtstr]/1 `mandates`: `remove_cvref_t<range_reference_t<R>>` is
`charT`. -/
def RangeDefaultFormatterString.Mandates (ct : CharT) (T : CppType) : Prop := IsCharT ct T

/-- [format.range.fmtstr]/2 `parse`: `underlying_.parse(ctx)`, then
`set_debug_format()` for `debug_string`. -/
def RangeDefaultFormatterString.parse (K : RangeFormat) (f : F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : F → F) (spec : Chars) :
    Except FormatError F :=
  match parseUnderlying f spec with
  | .error e => .error e
  | .ok g => .ok (if K = .debug_string then setDebug g else g)

theorem RangeDefaultFormatterString.parse_debug (f : F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : F → F) (spec : Chars) (g : F)
    (h : parseUnderlying f spec = .ok g) :
    RangeDefaultFormatterString.parse .debug_string f parseUnderlying setDebug spec = .ok (setDebug g) := by
  simp [RangeDefaultFormatterString.parse, h]

theorem RangeDefaultFormatterString.parse_string (f : F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : F → F) (spec : Chars) (g : F)
    (h : parseUnderlying f spec = .ok g) :
    RangeDefaultFormatterString.parse .string f parseUnderlying setDebug spec = .ok g := by
  simp [RangeDefaultFormatterString.parse, h]

/-- [format.range.fmtstr]/3: the type of `str` is `const R&` if
`input_range<const R>` is true and `R&` otherwise. -/
def RangeDefaultFormatterString.StrType (constRIsRange : Bool) : CV :=
  if constRIsRange then CV.c else CV.none

theorem RangeDefaultFormatterString.StrType_const (h : constRIsRange = true) :
    RangeDefaultFormatterString.StrType constRIsRange = CV.c := by
  simp [RangeDefaultFormatterString.StrType, h]

theorem RangeDefaultFormatterString.StrType_mutable (h : constRIsRange = false) :
    RangeDefaultFormatterString.StrType constRIsRange = CV.none := by
  simp [RangeDefaultFormatterString.StrType, h]

/-- [format.range.fmtstr]/4 `format`: formats a `basic_string<charT>` `s` with
`ranges::equal(s, r)` via `underlying_`. -/
def RangeDefaultFormatterString.format (formatString : F → Out → Chars → Except FormatError Out)
    (f : F) (o : Out) (r s : Chars) (_heq : s = r) : Except FormatError Out :=
  formatString f o s


/-! ## Parsing a `range-format-spec` -/

/-- One parsing step: consume what `p` recognizes, or nothing. -/
def pstep (cs : Chars) (p : Chars → Option (α × Nat)) (d : α) : α × Chars :=
  match p cs with
  | some (a, k) => (a, cs.drop k)
  | none => (d, cs)

theorem pstep_length_le (cs : Chars) (p : Chars → Option (α × Nat)) (d : α) :
    (pstep cs p d).2.length ≤ cs.length := by
  simp only [pstep]
  split
  · rename_i a k h; simp [List.length_drop]
  · exact Nat.le_refl _

theorem pstep_none (cs : Chars) (p : Chars → Option (α × Nat)) (d : α) (h : p cs = none) :
    pstep cs p d = (d, cs) := by simp [pstep, h]

/-- Parse a `range-fill-and-align` ([format.range.formatter]/4): an optional
`range-fill` (any character other than `{`, `}` or `:`) followed by an
`align`, or just an `align`. Returns the parsed spec and the number of
characters consumed. -/
def parseRangeFillAlign : Chars → Option (Option (Char × Align) × Nat)
  | a :: b :: _ =>
    match Align.ofChar b with
    | some _ => if isRangeFillChar a then some (some (a, (Align.ofChar b).getD Align.left), 2) else none
    | none =>
      match Align.ofChar a with
      | some _al => some (none, 1)
      | none => none
  | [a] => (Align.ofChar a).map (fun _ => (none, 1))
  | [] => none

/-- Parse the digits of a `positive-integer`; greedy. Returns the value and
the number of digits. -/
def parseDigits : Chars → Option (Nat × Nat)
  | [] => none
  | c :: rest =>
    if c.isDigit then
      match parseDigits rest with
      | some (n, k) => some ((c.toNat - '0'.toNat) * 10 ^ k + n, k + 1)
      | none => some (c.toNat - '0'.toNat, 1)
    else none

theorem parseDigits_le : ∀ cs v k, parseDigits cs = some (v, k) → k ≤ cs.length := by
  intro cs
  induction cs with
  | nil => intro v k h; simp [parseDigits] at h
  | cons c rest ih =>
    intro v k h
    simp only [parseDigits] at h
    split at h
    · split at h
      · rename_i n k' hrest
        rcases h with ⟨_, rfl⟩
        simp only [List.length_cons]
        have := ih n k' hrest
        omega
      · rcases h with ⟨_, rfl⟩; simp
    · exact absurd h (by simp)

/-- Parse a `width` (`positive-integer`; the dynamic form `{` `arg-id?` `}`
is validated by the caller against the argument count). -/
def parseWidth (cs : Chars) : Option (Option Width × Nat) :=
  (parseDigits cs).map (fun (n, k) => (some (Width.lit n), k))

/-- Parse a `range-type`: `m`, `s` or `?s`. -/
def parseRangeType : Chars → Option (RangeType × Nat)
  | '?' :: 's' :: _ => some (.debug_s, 2)
  | 'm' :: _ => some (.m, 1)
  | 's' :: _ => some (.s, 1)
  | _ => none

/-- Parse the `n` option, unless the following `range-type` is `s` or `?s`
(in which case `n` is not allowed and is left unconsumed). -/
def parseNoBrackets : Chars → Option (Bool × Nat)
  | 'n' :: rest =>
    if parseRangeType rest = some (RangeType.s, 1) ∨ parseRangeType rest = some (RangeType.debug_s, 2)
    then some (false, 0) else some (true, 1)
  | _ => some (false, 0)

/-- Parse a `range-underlying-spec`: `:` `format-spec` (to the end of the
input). When `noUnderlying` is true (the `range-type` is `s` or `?s`), the
option is not allowed and nothing is consumed. -/
def parseUnderlying (noUnderlying : Bool) : Chars → Option (Option Chars × Nat)
  | ':' :: rest => if noUnderlying then none else some (some rest, 1 + rest.length)
  | _ => none

/-- A forbidden `range-underlying-spec` is never consumed. -/
theorem parseUnderlying_forbidden (b : Bool) (hb : b = true) (r : Chars) : parseUnderlying b r = none := by
  cases r with
  | nil => rfl
  | cons h t => simp only [parseUnderlying]; split <;> simp [hb]

/-- Parse a `range-format-spec`:
`opt(range-fill-and-align) opt(width) opt(n) opt(range-type) opt(range-underlying-spec)`.
Returns the spec and the position just past it. -/
def parseRangeSpec (cs : Chars) : Option (RangeFormatSpec × Nat) :=
  let (fa, r1) := pstep cs parseRangeFillAlign none
  let (w, r2) := pstep r1 parseWidth none
  let (n, r3) := pstep r2 parseNoBrackets false
  let (t, r4) := pstep r3 parseRangeType .none
  let (u, r5) := pstep r4 (parseUnderlying (t = .s ∨ t = .debug_s)) none
  if n ∧ (t = .s ∨ t = .debug_s) then none
  else some ({ fillAlign := fa, width := w, noBrackets := n, type := t, underlying := u },
    cs.length - r5.length)

/-- [format.range.formatter]/2: the grammar of `range-format-spec`, as a
parser: the end position is within the input. -/
theorem parseRangeSpec_le (cs : Chars) (sp : RangeFormatSpec) (k : Nat)
    (h : parseRangeSpec cs = some (sp, k)) : k ≤ cs.length := by
  simp only [parseRangeSpec] at h
  split at h
  · exact absurd h (by simp)
  · rcases h with ⟨_, rfl⟩
    omega

/-- [format.range.formatter]/6: with `s` or `?s` there is no `n` option and
no `range-underlying-spec`: the parser refuses the combination, so every
spec it produces is well-formed. -/
theorem parseRangeSpec_wf (cs : Chars) (sp : RangeFormatSpec) (k : Nat)
    (h : parseRangeSpec cs = some (sp, k)) : sp.WF := by
  simp only [parseRangeSpec] at h
  split at h
  · exact absurd h (by simp)
  rename_i hcomb
  rcases h with ⟨rfl, _⟩
  simp only [RangeFormatSpec.WF]
  intro hs
  generalize ht : (pstep (pstep (pstep (pstep cs parseRangeFillAlign none).2 parseWidth none).2
      parseNoBrackets false).2 parseRangeType RangeType.none).fst = t at hcomb hs
  rcases hs with hs | hs
  · have hn : _ ≠ true := fun hc => hcomb ⟨hc, Or.inl hs⟩
    refine ⟨Bool.eq_false_iff.2 hn, ?_⟩
    have hb : decide (t = RangeType.s ∨ t = RangeType.debug_s) = true := by simp [hs]
    exact (pstep_none _ _ _ (parseUnderlying_forbidden _ hb _)).symm ▸ rfl
  · have hn : _ ≠ true := fun hc => hcomb ⟨hc, Or.inr hs⟩
    refine ⟨Bool.eq_false_iff.2 hn, ?_⟩
    have hb : decide (t = RangeType.s ∨ t = RangeType.debug_s) = true := by simp [hs]
    exact (pstep_none _ _ _ (parseUnderlying_forbidden _ hb _)).symm ▸ rfl

/-- [format.range.formatter]/3: the `format-spec` of a `range-underlying-spec`
is interpreted by `formatter<T, charT>`, i.e. passed to `underlying_`'s
`parse`; with no underlying spec an empty `format-spec` is parsed. -/
theorem RangeFormatter.parse_underlying (rf : RangeFormatter F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : F → F)
    (sp : RangeFormatSpec) (u : F) (h : parseUnderlying rf.underlying (sp.underlying.getD []) = .ok u) :
    (sp.type = .s ∨ sp.type = .debug_s ∨ sp.underlying.isSome) →
      ((rf.parse parseUnderlying setDebug sp).toOption.getD rf).underlying = u := by
  simp only [RangeFormatter.parse, h]
  intro hcond
  have hni : ¬(sp.type ≠ .s ∧ sp.type ≠ .debug_s ∧ sp.underlying.isNone) := by
    rcases hcond with h | h | h
    · simp [h]
    · simp [h]
    · rw [show sp.underlying.isNone = false from by simpa using h]
      simp
  rw [ite_eq_right hni]
  have hr : ∀ rf' : RangeFormatter F, ((Except.ok rf' : Except FormatError (RangeFormatter F)).toOption.getD rf).underlying = rf'.underlying := by
    intro rf'; rfl
  rw [hr]
  split <;> by_cases hnb : sp.noBrackets = true <;>
    first
    | rfl
    | simp [hnb, RangeFormatter.setBrackets, RangeFormatter.setSeparator]

/-- [format.range.formatter]/9: `set_debug_format()` is called only when the
`range-type` is neither `s` nor `?s` and there is no underlying spec. -/
theorem RangeFormatter.parse_debug_called (rf : RangeFormatter F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : F → F)
    (sp : RangeFormatSpec) (u : F) (h : parseUnderlying rf.underlying (sp.underlying.getD []) = .ok u)
    (hs : ¬(sp.type = .s ∨ sp.type = .debug_s)) (hu : sp.underlying.isNone) :
    ((rf.parse parseUnderlying setDebug sp).toOption.getD rf).underlying = setDebug u := by
  simp only [RangeFormatter.parse, h, hu]
  have hs' : sp.type ≠ .s ∧ sp.type ≠ .debug_s := ⟨fun hc => hs (Or.inl hc), fun hc => hs (Or.inr hc)⟩
  simp only [and_true]
  have hc : sp.type ≠ RangeType.s ∧ sp.type ≠ RangeType.debug_s := ⟨hs'.1, hs'.2⟩
  rw [ite_eq_left hc]
  split <;> by_cases hnb : sp.noBrackets = true <;>
    first
    | rfl
    | simp [hnb, RangeFormatter.setBrackets, RangeFormatter.setSeparator, Except.toOption, Option.getD]

/-- [format.range.formatter]/12: `format` returns an iterator past the end
of the output: the output is the brackets and elements written in order. -/
theorem RangeFormatter.format_const (O : OutIter Out) (rf : RangeFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars) (o : Out)
    (h : ∀ f o e, formatElem f o e = .ok o) (ht : sp.type ≠ .s ∧ sp.type ≠ .debug_s) :
    rf.format O formatElem escape sp elems charsOf o =
      .ok (OutIter.writeAll O (OutIter.writeAll O (OutIter.writeAll O o rf.opening)
        (rf.separators elems.length)) rf.closing) := by
  rw [RangeFormatter.format_elems O rf formatElem escape sp elems charsOf o ht]
  rw [RangeFormatter.writeElems_const O rf formatElem h elems]
  rfl

/-! ## [format.context]/5 and the example -/

/-- A container with contiguous storage of `charT` ([format.context]/5). -/
structure ContiguousContainer (charT C : Type) where
  /-- The elements, in storage order. -/
  elements : C → List charT
  /-- Replacing the storage (after reallocation) with a longer sequence. -/
  grow : C → List charT → C
  /-- Growing preserves the elements already stored. -/
  grow_prefix : ∀ c cs, ∃ pre, cs = pre ++ elements c ∧ elements (grow c cs) = cs

/-- The uniform interface recommended by [format.context]/5: a `span<charT>`
view of the storage together with polymorphic reallocation. -/
structure UniformAppend (charT C : Type) extends ContiguousContainer charT C where
  /-- Request a writable span of at least `n` free elements, reallocating
  the storage if needed. -/
  data : C → Nat → List charT
  /-- The span has room for the requested number of elements. -/
  data_capacity : ∀ c n, (data c n).length ≥ n + (elements c).length

/-- [format.context]/5 (recommended): for a given `charT`, a single
specialization of `basic_format_context` appends to `basic_string<charT>`,
`vector<charT>` or any other container with contiguous storage by wrapping
those in a uniform interface (a `span<charT>`) with polymorphic reallocation. -/
def singleSpecializationRecommendation (charT : Type) : Prop :=
  ∀ C : Type, ContiguousContainer charT C → Nonempty (UniformAppend charT C)

/-- The recommendation is satisfiable: any contiguous container gets a
uniform interface by exposing its (re)allocated storage. -/
theorem singleSpecializationRecommendation_holds (charT : Type) [Inhabited charT] :
    singleSpecializationRecommendation charT := by
  intro C hcont
  refine ⟨{ hcont with
    data := fun c n => hcont.elements c ++ List.replicate n (default : charT)
    data_capacity := fun c n => by simp; omega }⟩

/-! ### The example: `formatter<S>` with a width argument -/

/-- The parse function of the example's `formatter<S>`: parses `{` `digit`
`}` into `width_arg_id`, calls `ctx.check_arg_id`, and returns the iterator
past it; anything else is left untouched or reported as invalid. -/
def exampleSParse (pc : BasicFormatParseContext) (it : Nat) :
    Except FormatError (Nat × Nat) :=
  let s := pc.string
  let get (i : Nat) : Char := s.getD i '\x00'
  if get it ≠ '{' then .ok (0, it)
  else
    let c := get (it + 1)
    if !(c.isDigit) then .error (format_error "invalid format")
    else if get (it + 2) ≠ '}' then .error (format_error "invalid format")
    else
      let id := c.toNat - '0'.toNat
      if threw (pc.checkArgId id) then .error (format_error "invalid format")
      else .ok (id, it + 3)

/-- The `visit` of the example: the width must be integral, non-negative and
at most `numeric_limits<int>::max()`. -/
def exampleWidthOf (maxInt : Int) (a : BasicFormatArg PC FC) : Except FormatError Int :=
  a.visit (fun
    | .int v => if 0 ≤ v ∧ v ≤ maxInt then .ok v else .error (format_error "invalid width")
    | .uint v => if (v : Int) ≤ maxInt then .ok (v : Int) else .error (format_error "invalid width")
    | .longlong v => if 0 ≤ v ∧ v ≤ maxInt then .ok v else .error (format_error "invalid width")
    | .ulonglong v => if (v : Int) ≤ maxInt then .ok (v : Int) else .error (format_error "invalid width")
    | _ => .error (format_error "width is not integral"))

/-- The format function of the example: `format_to(ctx.out(), "{0:x>{1}}", s.value, width)`. -/
def exampleSFormat (maxInt : Int) (arg : Nat → BasicFormatArg PC FC) (widthArgId : Nat)
    (value : Nat) (o : Chars) : Except FormatError Chars := do
  let w ← exampleWidthOf maxInt (arg widthArgId)
  let hex : Chars := Nat.toDigits 16 value
  return o ++ pad 'x' .right (w.toNat - hex.length) hex

/- The result of `std::format("{0:{1}}", S{42}, 10)`: `42` in hexadecimal
(the `x` presentation type) padded to width `10` with the fill `x`. (The
draft's comment says "xxxxxxxx42"; the specification as written formats
`s.value` with the `x` presentation type, i.e. `2a`.) -/
#guard (match exampleSFormat (PC := Unit) (FC := Unit) 2147483647 (fun _ => { value := .int 10 }) 0 42 [] with
  | .ok cs => cs == lit "xxxxxxxx2a" | .error _ => false)
#guard (match exampleSFormat (PC := Unit) (FC := Unit) 2147483647 (fun _ => { value := .int 10 }) 0 42 [] with
  | .ok cs => cs != lit "42" | .error _ => false)
#guard (match exampleWidthOf (PC := Unit) (FC := Unit) 2147483647 { value := .bool true } with
  | .ok _ => false | .error _ => true)
#guard (match exampleWidthOf (PC := Unit) (FC := Unit) 2147483647 { value := .int (-1) } with
  | .ok _ => false | .error _ => true)
#guard (match exampleWidthOf (PC := Unit) (FC := Unit) 2147483647 { value := .int 10 } with
  | .ok w => w == 10 | .error _ => false)

/-! ## [format.range.fmtdef]: `fmt-maybe-const` -/

/-- `fmt-maybe-const<R, charT>`: `const R` if `const R` is `formattable`,
`R` otherwise. -/
def fmtMaybeConst (constFormattable : Bool) : CV := if constFormattable then CV.c else CV.none

theorem fmtMaybeConst_const {b : Bool} (h : b = true) : fmtMaybeConst b = CV.c := by simp [fmtMaybeConst, h]
theorem fmtMaybeConst_nonconst {b : Bool} (h : b = false) : fmtMaybeConst b = CV.none := by simp [fmtMaybeConst, h]

structure RangeDefaultFormatterMapSpec (F : Type) where
  /-- `element-type`: `remove_cvref_t<range_reference_t<maybe-const-map>>`. -/
  elementType : CppType
  /-- `maybe-const-map`: `fmt-maybe-const<R, charT>`. -/
  maybeConst : CV
  /-- `underlying_`. -/
  underlying : RangeFormatter F
  /-- The element formatter's brackets and separator. -/
  innerSet : F → F

/-- [format.range.fmtmap]/3 `parse` forwards to `underlying_.parse(ctx)`. -/
theorem RangeDefaultFormatterMapSpec.parse_eq (r : RangeDefaultFormatterMapSpec F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : F → F) (sp : RangeFormatSpec) :
    RangeDefaultFormatterMap.parse r.underlying parseUnderlying setDebug sp =
      r.underlying.parse parseUnderlying setDebug sp := rfl

/-- [format.range.fmtmap]/4 `format` forwards to `underlying_.format(r, ctx)`. -/
theorem RangeDefaultFormatterMapSpec.format_eq (O : OutIter Out) (r : RangeDefaultFormatterMapSpec F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars) (o : Out) :
    RangeDefaultFormatterMap.format O r.underlying formatElem escape sp elems charsOf o =
      r.underlying.format O formatElem escape sp elems charsOf o := rfl

/-- [format.range.fmtset]/1: the specialization for sets holds a
`range_formatter<remove_cvref_t<range_reference_t<maybe-const-set>>>`;
/2 its constructor sets the brackets `{` `}` (see `mk` above). -/
structure RangeDefaultFormatterSetSpec (F : Type) where
  /-- `maybe-const-set`: `fmt-maybe-const<R, charT>`. -/
  maybeConst : CV
  /-- `underlying_`. -/
  underlying : RangeFormatter F

/-- [format.range.fmtset]/3, /4: `parse` and `format` forward to `underlying_`. -/
theorem RangeDefaultFormatterSetSpec.parse_eq (r : RangeDefaultFormatterSetSpec F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : F → F) (sp : RangeFormatSpec) :
    RangeDefaultFormatterSet.parse r.underlying parseUnderlying setDebug sp =
      r.underlying.parse parseUnderlying setDebug sp := rfl

theorem RangeDefaultFormatterSetSpec.format_eq (O : OutIter Out) (r : RangeDefaultFormatterSetSpec F)
    (formatElem : F → Out → elem → Except FormatError Out) (escape : Chars → Chars)
    (sp : RangeFormatSpec) (elems : List elem) (charsOf : List elem → Option Chars) (o : Out) :
    RangeDefaultFormatterSet.format O r.underlying formatElem escape sp elems charsOf o =
      r.underlying.format O formatElem escape sp elems charsOf o := rfl

/-- The constructor of the set specialization yields `{` `}` brackets. -/
theorem RangeDefaultFormatterSetSpec.mk_brackets (rf : RangeFormatter F) :
    (RangeDefaultFormatterSet.mk rf).opening = lit "{" ∧ (RangeDefaultFormatterSet.mk rf).closing = lit "}" :=
  RangeDefaultFormatterSet.mk_brackets rf

end CppStd.Text.Part04
