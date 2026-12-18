import CppStd.Text.Part02.Collate

/-!
# [category.time] The time category: `time_get` and `time_put`
-/

namespace CppStd.Text.Part02

/-! ## [locale.time.get.general]: `tm`, `time_base` and the facet -/

/-- `struct tm` ([c.libs.time]), the broken-down time that `time_get` fills
and `time_put` formats. -/
structure Tm where
  /-- `tm_sec`. -/
  sec : Int := 0
  /-- `tm_min`. -/
  min : Int := 0
  /-- `tm_hour`. -/
  hour : Int := 0
  /-- `tm_mday`. -/
  mday : Int := 1
  /-- `tm_mon`. -/
  mon : Int := 0
  /-- `tm_year`. -/
  year : Int := 0
  /-- `tm_wday`. -/
  wday : Int := 0
  /-- `tm_yday`. -/
  yday : Int := 0
  /-- `tm_isdst`. -/
  isdst : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- [locale.time.get.general]/1: `time_base::dateorder`. -/
inductive Dateorder where
  /-- `no_order`. -/
  | no_order
  | dmy
  | mdy
  | ymd
  | ydm
  deriving Repr, DecidableEq, Inhabited

/-- Result of a parsing virtual: the resulting `err`, the (possibly updated)
`tm` object, the iterator returned and whether the end iterator was reached
during parsing. -/
structure ParseResult (α : Type) where
  err : Iostate
  tm : Tm
  rest : List α
  /-- `in == end` was reached during parsing. -/
  hitEnd : Bool
  deriving Repr, DecidableEq

/-- [locale.time.get.general]/1: the facet `time_get<charT, InputIterator>`
with its virtual functions; `iter_type` is the list of unconsumed characters. -/
structure TimeGet (α : Type) where
  /-- `do_date_order()`. -/
  do_date_order : Dateorder
  /-- `do_get_time(s, end, str, err, t)`. -/
  do_get_time : Iostate → Tm → List α → ParseResult α
  /-- `do_get_date(s, end, str, err, t)`. -/
  do_get_date : Iostate → Tm → List α → ParseResult α
  /-- `do_get_weekday(s, end, str, err, t)`. -/
  do_get_weekday : Iostate → Tm → List α → ParseResult α
  /-- `do_get_monthname(s, end, str, err, t)`. -/
  do_get_monthname : Iostate → Tm → List α → ParseResult α
  /-- `do_get_year(s, end, str, err, t)`. -/
  do_get_year : Iostate → Tm → List α → ParseResult α
  /-- `do_get(s, end, f, err, t, format, modifier)`. -/
  do_get : Iostate → Tm → Char → Option Char → List α → ParseResult α
  /-- [locale.time.get.general]/3: if the end iterator is reached during
  parsing by any `get` member, the member sets `eofbit` in `err`. -/
  eof_on_end_time : ∀ e t inp, (do_get_time e t inp).hitEnd = true → (do_get_time e t inp).err.eofbit = true
  /-- Same for `do_get_date`. -/
  eof_on_end_date : ∀ e t inp, (do_get_date e t inp).hitEnd = true → (do_get_date e t inp).err.eofbit = true
  /-- Same for `do_get_weekday`. -/
  eof_on_end_weekday : ∀ e t inp, (do_get_weekday e t inp).hitEnd = true → (do_get_weekday e t inp).err.eofbit = true
  /-- Same for `do_get_monthname`. -/
  eof_on_end_monthname : ∀ e t inp, (do_get_monthname e t inp).hitEnd = true →
    (do_get_monthname e t inp).err.eofbit = true
  /-- Same for `do_get_year`. -/
  eof_on_end_year : ∀ e t inp, (do_get_year e t inp).hitEnd = true → (do_get_year e t inp).err.eofbit = true
  /-- Same for `do_get`. -/
  eof_on_end_get : ∀ e t f m inp, (do_get e t f m inp).hitEnd = true → (do_get e t f m inp).err.eofbit = true

/-! ## [locale.time.get.members]: members -/

/-- [locale.time.get.members]/1: `date_order()` returns `do_date_order()`. -/
def TimeGet.date_order (tg : TimeGet α) : Dateorder := tg.do_date_order

/-- [locale.time.get.members]/2: `get_time(s, end, str, err, t)` returns
`do_get_time(s, end, str, err, t)`. -/
def TimeGet.get_time (tg : TimeGet α) (err : Iostate) (t : Tm) (s : List α) : ParseResult α :=
  tg.do_get_time err t s

/-- [locale.time.get.members]/3: `get_date` returns `do_get_date(...)`. -/
def TimeGet.get_date (tg : TimeGet α) (err : Iostate) (t : Tm) (s : List α) : ParseResult α :=
  tg.do_get_date err t s

/-- [locale.time.get.members]/4: `get_weekday` and `get_monthname` return
`do_get_weekday(...)` and `do_get_monthname(...)`. -/
def TimeGet.get_weekday (tg : TimeGet α) (err : Iostate) (t : Tm) (s : List α) : ParseResult α :=
  tg.do_get_weekday err t s
def TimeGet.get_monthname (tg : TimeGet α) (err : Iostate) (t : Tm) (s : List α) : ParseResult α :=
  tg.do_get_monthname err t s

/-- [locale.time.get.members]/5: `get_year` returns `do_get_year(...)`. -/
def TimeGet.get_year (tg : TimeGet α) (err : Iostate) (t : Tm) (s : List α) : ParseResult α :=
  tg.do_get_year err t s

/-- [locale.time.get.members]/6: `get(s, end, f, err, t, format, modifier)`
returns `do_get(s, end, f, err, t, format, modifier)`; the default argument is
`modifier = 0` (`'\0'`). -/
def TimeGet.get_one (tg : TimeGet α) (err : Iostate) (t : Tm) (format : Char) (modifier : Option Char)
    (s : List α) : ParseResult α := tg.do_get err t format modifier s

theorem TimeGet.get_one_eq (tg : TimeGet α) (err : Iostate) (t : Tm) (format : Char) (m : Option Char)
    (s : List α) : tg.get_one err t format m s = tg.do_get err t format m s := rfl

/-! ## [locale.time.get.members]/7–10: `get(s, end, f, err, t, fmt, fmtend)` -/

/-- The conversion specification at the start of `fmt`, if it is `'%', an
optional modifier, a format specifier` valid for `strptime` ([locale.time.get.members]/9):
`some (spec, modifier, length)` when complete, `none` when it is not a valid
conversion specification, and `incomplete` when there are not enough elements
to decide. -/
inductive ConvSpecScan where
  /-- A complete, valid conversion specification. -/
  | complete (spec : Char) (modifier : Option Char) (length : Nat)
  /-- Not a conversion specification. -/
  | none
  /-- Not enough elements to determine completeness and validity. -/
  | incomplete
  deriving Repr, DecidableEq

/-- [locale.time.get.members]/9, fourth bullet: the next element of `fmt` is
`'%'`, optionally followed by a modifier character, followed by a conversion
specifier character valid for `strptime`. -/
def scanConvSpec (validSpec : Char → Bool) (validMod : Char → Bool) (narrow : α → Char) :
    List α → ConvSpecScan
  | c :: rest =>
    if narrow c ≠ '%' then .none
    else
      match rest with
      | [] => .incomplete
      | m :: rest' =>
        if validMod (narrow m) then
          match rest' with
          | [] => .incomplete
          | s :: _ => if validSpec (narrow s) then .complete (narrow s) (some (narrow m)) 3 else .none
        else if validSpec (narrow m) then .complete (narrow m) none 2
        else .none
  | [] => .none

/-- `narrow(c, 0)` as used for `fmt` characters. -/
def narrow0 (ct : CType α) (c : α) : Char := ct.narrow c '\x00'

/-- Case-insensitive equality of two `char`s ([locale.time.get.members]/11
leaves the means unspecified; lower-casing both is one such means). -/
def sameLetter (a b : Char) : Bool := a.toLower.toNat == b.toLower.toNat

/-- [locale.time.get.members]/8–10: the loop of `get(s, end, f, err, t, fmt, fmtend)`.
It starts with `err = goodbit` and, at each iteration, reads zero or more
characters from `s` until the first of the terminating conditions holds:
`fmt == fmtend`; `err != goodbit`; `s == end` (setting `failbit | eofbit`); a
complete conversion specification (calling `do_get`, and advancing `fmt` past
it when no error occurred; an insufficient number of elements sets
`failbit`); whitespace in `fmt` (skipping whitespace in both); or a character
of `s` matching `fmt` case-insensitively (`failbit` otherwise). `validSpec` and
`validMod` give the specifiers and modifiers valid for `strptime`. Returns
`err`, `t`, the iterator `s` and the remainder of `fmt` at termination. -/
def getPatternLoop (tg : TimeGet α) (ct : CType α) (validSpec : Char → Bool) (validMod : Char → Bool)
    (f : IosBase α) (r : Iostate × Tm × List α) (fmt : List α) (fuel : Nat) :
    Iostate × Tm × List α × List α :=
  if fuel = 0 then (Iostate.fail, r.2.1, r.2.2, fmt) else
  match fmt with
  | [] => (r.1, r.2.1, r.2.2, [])
  | _ :: _ =>
    if r.1 ≠ Iostate.goodbit then (r.1, r.2.1, r.2.2, fmt) else
    match r.2.2 with
    | [] => (Iostate.or Iostate.fail Iostate.eof, r.2.1, [], fmt)
    | _ :: _ =>
      match scanConvSpec validSpec validMod (narrow0 ct) fmt with
      | .complete spec m len =>
        let res := tg.do_get r.1 r.2.1 spec m r.2.2
        if res.err.isGood then
          getPatternLoop tg ct validSpec validMod f (res.err, res.tm, res.rest) (fmt.drop len) (fuel - 1)
        else (res.err, res.tm, res.rest, fmt)
      | .incomplete => (Iostate.fail, r.2.1, r.2.2, fmt)
      | .none =>
        match fmt with
        | fc :: fmt' =>
          if ct.isSpace fc then
            getPatternLoop tg ct validSpec validMod f (r.1, r.2.1, r.2.2.dropWhile ct.isSpace)
              (fmt'.dropWhile ct.isSpace) (fuel - 1)
          else match r.2.2 with
            | sc :: s' =>
              if sameLetter (narrow0 ct fc) (narrow0 ct sc) then
                getPatternLoop tg ct validSpec validMod f (r.1, r.2.1, s') fmt' (fuel - 1)
              else (Iostate.fail, r.2.1, r.2.2, fmt)
            | [] => (Iostate.fail, r.2.1, r.2.2, fmt)
        | [] => (Iostate.fail, r.2.1, r.2.2, fmt)
termination_by fuel
decreasing_by
  all_goals omega

/-- [locale.time.get.members]/7–12: `get(s, end, f, err, t, fmt, fmtend)`:
expects `[fmt, fmtend)` to be a valid range (a list), evaluates
`err = goodbit`, runs the loop, and returns `s`. -/

def getPattern (tg : TimeGet α) (ct : CType α) (validSpec : Char → Bool) (validMod : Char → Bool)
    (f : IosBase α) (t : Tm) (fmt0 : List α) (s0 : List α) :
    Iostate × Tm × List α × List α :=
  getPatternLoop tg ct validSpec validMod f (Iostate.goodbit, t, s0) fmt0 (fmt0.length + s0.length + 1)

/-- One iteration of the loop of `get(fmt, fmtend)`; `fuel` bounds the number
of iterations (each consumes a character of `fmt` or of `s`). -/
def TimeGet.get_pattern (tg : TimeGet α) (ct : CType α) (validSpec : Char → Bool) (validMod : Char → Bool)
    (f : IosBase α) (t : Tm) (fmt : List α) (s : List α) : Iostate × Tm × List α × List α :=
  getPattern tg ct validSpec validMod f t fmt s

/-- The returned iterator is the `s` of the loop's result
([locale.time.get.members]/12). -/
theorem TimeGet.get_pattern_returns_s (tg : TimeGet α) (ct : CType α) (validSpec : Char → Bool)
    (validMod : Char → Bool) (f : IosBase α) (t : Tm) (fmt s : List α) :
    (tg.get_pattern ct validSpec validMod f t fmt s).2.2 = (getPattern tg ct validSpec validMod f t fmt s).2.2 :=
  rfl

/-! ### Checks of the loop -/

/-- A parser that leaves everything untouched but reports `eofbit` when the
input is already exhausted. -/
def idleParse (e : Iostate) (t : Tm) (s : List α) : ParseResult α :=
  ⟨if s.isEmpty then Iostate.or e Iostate.eof else e, t, s, s.isEmpty⟩

theorem idleParse_eof (e : Iostate) (t : Tm) (s : List α) :
    (idleParse e t s).hitEnd = true → (idleParse e t s).err.eofbit = true := by
  simp only [idleParse]; intro h; simp [h]
  cases e <;> simp [Iostate.or, Iostate.eof]

/-- A `do_get` consuming `4` characters for `%Y`, `2` otherwise, and recording
the specifier in `tm_year`; `failbit` when fewer remain. -/
def demoLen : Char → Nat := fun c => if c == 'Y' then 4 else 2

def demoDoGet (e : Iostate) (t : Tm) (format : Char) (_m : Option Char) (s : List Char) : ParseResult Char :=
  if s.length < demoLen format then ⟨Iostate.or e Iostate.fail, t, s, false⟩
  else ⟨e, { t with year := format.toNat }, s.drop (demoLen format), false⟩

/-- A `time_get` whose `do_get` consumes one character and records the
specifier in `tm_year`. -/
def demoTimeGet : TimeGet Char where
  do_date_order := .ymd
  do_get_time := idleParse
  do_get_date := idleParse
  do_get_weekday := idleParse
  do_get_monthname := idleParse
  do_get_year := idleParse
  do_get := demoDoGet
  eof_on_end_time := idleParse_eof
  eof_on_end_date := idleParse_eof
  eof_on_end_weekday := idleParse_eof
  eof_on_end_monthname := idleParse_eof
  eof_on_end_year := idleParse_eof
  eof_on_end_get := by
    intro e t f m s h
    simp only [demoDoGet] at h
    split at h <;> simp_all

/-- Specifiers and modifiers of POSIX `strptime` as used by the checks. -/
def posixSpecs : Char → Bool := fun c => "aAbBcCdDeFgGhHjImmnprRStTuUVwWxXyYzZ%".toList.contains c
def posixMods : Char → Bool := fun c => c = 'E' || c = 'O'

#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y-%m-%d".toList "2024-01-31".toList).1 = Iostate.goodbit
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y-%m-%d".toList "2024-01-31".toList).2.1.year = 'd'.toNat
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y-%m-%d".toList "2024-01-31".toList).2.2.1 = ([] : List Char)
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y-%m-%d".toList "2024-01-31".toList).2.2.2 = ([] : List Char)
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y-%m-%d".toList "2024-01-x".toList).1 = Iostate.fail
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y-%m-%d".toList "2024-01-x".toList).2.2.1 = "x".toList
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y %d".toList "2024 31".toList).1 = Iostate.goodbit
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y  %d".toList "2024 31".toList).1 = Iostate.goodbit
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%E".toList "2024".toList).1 = Iostate.fail
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%E".toList "2024".toList).2.2.1 = "2024".toList
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Q".toList "2024".toList).1 = Iostate.fail
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Yd".toList "2024D".toList).1 = Iostate.goodbit
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%EY".toList "2024".toList).2.1.year = 'Y'.toNat
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Oy".toList "2024".toList).2.1.year = 'y'.toNat
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y".toList "".toList).1 = Iostate.or Iostate.fail Iostate.eof
/-! ## [locale.time.get.virtuals]: virtual functions -/

/-- Table [locale.time.get.dogetdate]: the format `do_get_date` parses for each
`date_order()`. -/
def doGetDateFormat : Dateorder → List Char
  | .no_order => "%m%d%y".toList
  | .dmy => "%d%m%y".toList
  | .mdy => "%m%d%y".toList
  | .ymd => "%y%m%d".toList
  | .ydm => "%y%d%m".toList

#guard doGetDateFormat .dmy = "%d%m%y".toList
#guard doGetDateFormat .ydm = "%y%d%m".toList
#guard doGetDateFormat .no_order = doGetDateFormat .mdy

/-- [locale.time.get.virtuals]/2: `do_get_date` may also accept additional
implementation-defined formats. -/
abbrev ExtraDateFormats := List (List Char)

/-- The formats a `time_get` uses for `do_get_date`: the one of Table
[locale.time.get.dogetdate] for its `date_order()`, plus the additional
implementation-defined ones. -/
def dateFormats (tg : TimeGet α) (extra : ExtraDateFormats) : List (List Char) :=
  doGetDateFormat tg.do_date_order :: extra

/-- The result of the loop seen as a `ParseResult`: the end was reached when
the whole input was consumed. -/
def loopResult (r : Iostate × Tm × List α × List α) : ParseResult α :=
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.1.isEmpty⟩

/-- [locale.time.get.virtuals]/2: `do_get_date` parses with the format of Table
[locale.time.get.dogetdate] for `date_order()` or with one of the additional
implementation-defined formats. -/
def UsesDateFormats (ct : CType α) (tg : TimeGet α) (validSpec : Char → Bool) (validMod : Char → Bool)
    (f : IosBase α) (extra : ExtraDateFormats) : Prop :=
  ∀ e t s, ∃ p ∈ dateFormats tg extra,
    tg.do_get_date e t s = loopResult (getPattern tg ct validSpec validMod f t (p.map ct.widen) s)

/-- [locale.time.get.virtuals]/6: whether two-digit year numbers are accepted,
and (if so) what century they are assumed to lie in, is
implementation-defined. -/
structure YearPolicy where
  /-- Whether two-digit year numbers are accepted. -/
  twoDigit : Bool
  /-- The century two-digit years lie in, if accepted: `year = century * 100 + v`
  for a two-digit value `v`. -/
  century : Int := 19

/-- [locale.time.get.virtuals]/6: `do_get_year` sets `t->tm_year` from an
unambiguous year identifier; under a policy accepting two-digit years, a value
`v < 100` denotes the year `century * 100 + v` (minus 1900, the `tm` origin),
otherwise the year itself. -/
def yearFromIdentifier (p : YearPolicy) (v : Int) : Int :=
  if p.twoDigit && v < 100 then p.century * 100 + v - 1900 else v - 1900

#guard yearFromIdentifier { twoDigit := false } 2024 = 124
#guard yearFromIdentifier { twoDigit := true, century := 19 } 24 = 24
#guard yearFromIdentifier { twoDigit := true, century := 20 } 24 = 124
#guard yearFromIdentifier { twoDigit := true, century := 19 } 2024 = 124

/-! ## [locale.time.get.byname]: class template `time_get_byname` -/

/-- [locale.time.get.byname]: `time_get_byname<charT, InputIterator>` is a
`time_get` whose data comes from the implementation-defined mapping from locale
names ([locale.category]). -/
def timeGetByName (α : Type) (name : String) (data : String → TimeGet α) : TimeGet α := data name

/-! ## [locale.time.put.general]: class template `time_put` -/

/-- [locale.time.put.general]/1: the facet `time_put<charT, OutputIterator>`
with its virtual function; an output iterator is the sequence already written. -/
structure TimePut (α : Type) where
  /-- `do_put(s, str, fill, t, format, modifier)`: writes the formatted
  `tm` and returns the iterator after the last character produced. -/
  do_put : IosBase α → α → Tm → Char → Option Char → List α → List α

/-- [locale.time.put.virtuals]/1: the formatting follows `strftime` for the
`format` and `modifier`, except that the sequences described as depending on
the C locale are implementation-defined; this parameter is that dependence. -/
structure StrftimeSpec (α : Type) where
  /-- Valid `strftime` conversion specifier characters. -/
  validSpec : Char → Bool
  /-- Valid modifier characters (`E`, `O` in POSIX). -/
  validMod : Char → Bool
  /-- The character sequence produced for `format`, `modifier` and `tm`
  (implementation-defined for the C-locale-dependent specifiers). -/
  produce : Tm → Char → Option Char → List α

/-- One step of scanning the pattern of `put(s, str, fill, t, pattern, pat_end)`:
either a character that is not part of a conversion sequence (written
immediately), a complete conversion sequence `'%', optional modifier, valid
specifier` (passed to `do_put`), or the tail of the pattern when it holds an
incomplete sequence (written as is). -/
inductive PutStep (α : Type) where
  /-- A character to write; `rest` is the remaining pattern. -/
  | literal (c : α) (rest : List α)
  /-- A conversion sequence; `rest` is the remaining pattern. -/
  | spec (spec : Char) (modifier : Option Char) (rest : List α)
  /-- The remaining pattern is an incomplete sequence; written as is. -/
  | done (tail : List α)
  deriving Repr

/-- [locale.time.put.members]/1: scan the next step of the pattern. -/
def putStep (ct : CType α) (sf : StrftimeSpec α) : List α → PutStep α
  | [] => .done []
  | [c] =>
    if narrow0 ct c == '%' then .done [c] else .literal c []
  | [c, m] =>
    match narrow0 ct c == '%', sf.validMod (narrow0 ct m), sf.validSpec (narrow0 ct m) with
    | true, true, _ => .done [c, m]
    | true, false, true => .spec (narrow0 ct m) none []
    | _, _, _ => .literal c [m]
  | c :: m :: sc :: rest'' =>
    match narrow0 ct c == '%', sf.validMod (narrow0 ct m), sf.validSpec (narrow0 ct m),
      sf.validSpec (narrow0 ct sc) with
    | true, true, _, true => .spec (narrow0 ct sc) (some (narrow0 ct m)) rest''
    | true, false, true, _ => .spec (narrow0 ct m) none (sc :: rest'')
    | _, _, _, _ => .literal c (m :: sc :: rest'')

/-- A `literal` step continues with the tail of the pattern. -/
theorem putStep_literal_rest (ct : CType α) (sf : StrftimeSpec α) (c : α) (p r : List α)
    (h : putStep ct sf (c :: p) = PutStep.literal (α := α) c' r) : r = p := by
  match p with
  | [] => cases hA : narrow0 ct c == '%' <;> simp [putStep, hA] at h <;> simp_all
  | [m] =>
    simp only [putStep] at h
    cases hA : narrow0 ct c == '%' <;> cases hB : sf.validMod (narrow0 ct m) <;>
    cases hC : sf.validSpec (narrow0 ct m) <;> simp [hA, hB, hC] at h <;> simp_all
  | m :: sc :: p'' =>
    simp only [putStep] at h
    cases hA : narrow0 ct c == '%' <;> cases hB : sf.validMod (narrow0 ct m) <;>
    cases hC : sf.validSpec (narrow0 ct m) <;> cases hD : sf.validSpec (narrow0 ct sc) <;>
    simp [hA, hB, hC, hD] at h <;> simp_all

/-- A `spec` step continues with the tail of the pattern after the conversion
sequence (two or three elements). -/
theorem putStep_spec_rest (ct : CType α) (sf : StrftimeSpec α) (c : α) (p r : List α)
    (h : putStep ct sf (c :: p) = PutStep.spec (α := α) s m r) :
    r = p.drop 1 ∨ r = p.drop 2 := by
  match p with
  | [] => cases hA : narrow0 ct c == '%' <;> simp [putStep, hA] at h <;> simp_all
  | [m'] =>
    simp only [putStep] at h
    cases hA : narrow0 ct c == '%' <;> cases hB : sf.validMod (narrow0 ct m') <;>
    cases hC : sf.validSpec (narrow0 ct m') <;> simp [hA, hB, hC] at h <;> simp_all
  | m' :: sc' :: p'' =>
    simp only [putStep] at h
    cases hA : narrow0 ct c == '%' <;> cases hB : sf.validMod (narrow0 ct m') <;>
    cases hC : sf.validSpec (narrow0 ct m') <;> cases hD : sf.validSpec (narrow0 ct sc') <;>
    simp [hA, hB, hC, hD] at h <;> simp_all

/-- Every step strictly shortens the pattern. -/
theorem putStep_rest_lt (ct : CType α) (sf : StrftimeSpec α) (p r : List α)
    (h : (∃ c, putStep ct sf p = PutStep.literal (α := α) c r) ∨
         (∃ s m, putStep ct sf p = PutStep.spec (α := α) s m r)) : r.length < p.length := by
  match p with
  | [] => rcases h with ⟨c, h⟩ | ⟨s, m, h⟩ <;> simp [putStep] at h
  | c :: p' =>
    rcases h with ⟨c₁, h⟩ | ⟨s, m, h⟩
    · rw [putStep_literal_rest ct sf c p' r h]; simp
    · rcases putStep_spec_rest ct sf c p' r h with h' | h' <;> rw [h'] <;> simp <;> omega

/-- [locale.time.put.members]/1: `put(s, str, fill, t, pattern, pat_end)` steps
through the pattern writing each character not part of a format sequence and
calling `do_put(s, str, fill, t, format, modifier)` for each format sequence. -/
def putPattern (tp : TimePut α) (ct : CType α) (sf : StrftimeSpec α) (f : IosBase α) (fill : α)
    (t : Tm) (out : List α) (p : List α) : List α :=
  match _h : putStep ct sf p with
  | .literal c rest => putPattern tp ct sf f fill t (out ++ [c]) rest
  | .spec spec m rest => putPattern tp ct sf f fill t (tp.do_put f fill t spec m out) rest
  | .done tail => out ++ tail
termination_by p.length
decreasing_by
  all_goals first
    | exact putStep_rest_lt ct sf p _ (Or.inl ⟨_, ‹_›⟩)
    | exact putStep_rest_lt ct sf p _ (Or.inr ⟨_, _, ‹_›⟩)

/-- `put` writes `w` after whatever was already in `out`
([locale.time.put.members]/4: the iterator returned points immediately after
the last character produced). -/
theorem putPattern_appends (tp : TimePut α) (ct : CType α) (sf : StrftimeSpec α) (f : IosBase α)
    (fill : α) (t : Tm) (out : List α) (p : List α)
    (appends : ∀ spec m out, ∃ k, tp.do_put f fill t spec m out = out ++ k) :
    ∃ w, putPattern tp ct sf f fill t out p = out ++ w := by
  have main : ∀ (n : Nat) (p : List α), p.length = n → ∀ out : List α,
      ∃ w, putPattern tp ct sf f fill t out p = out ++ w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hn out
      match p with
      | [] => exact ⟨[], by rw [putPattern.eq_def]; rfl⟩
      | c :: rest =>
        rw [putPattern.eq_def]
        split
        · rename_i c₁ r₁ heq
          have hr := putStep_literal_rest ct sf c rest r₁ heq
          subst r₁
          rw [List.length_cons] at hn
          obtain ⟨w, hw⟩ := ih rest.length (by omega) rest rfl (out ++ [c₁])
          exact ⟨[c₁] ++ w, by simpa using hw⟩
        · rename_i spec m r₁ heq
          rw [List.length_cons] at hn
          obtain ⟨w, hw⟩ :=
            ih r₁.length (by rw [← hn]; exact putStep_rest_lt ct sf _ r₁ (Or.inr ⟨spec, m, heq⟩)) r₁ rfl
              (tp.do_put f fill t spec m out)
          obtain ⟨k, hk⟩ := appends spec m out
          exact ⟨k ++ w, by rw [hw, hk, List.append_assoc]⟩
        · rename_i tail heq; exact ⟨tail, rfl⟩
  exact main p.length p rfl out

/-- [locale.time.put.members]/2: `put(s, str, fill, t, format, modifier)` calls
`do_put(s, str, fill, t, format, modifier)`. -/
def TimePut.put_one (tp : TimePut α) (f : IosBase α) (fill : α) (t : Tm) (format : Char)
    (modifier : Option Char) (s : List α) : List α := tp.do_put f fill t format modifier s

/-- [locale.time.put.members]/1: `put(s, str, fill, t, pattern, pat_end)` steps
through the pattern, writing each character not part of a format sequence and
calling `do_put` for each format sequence. -/
def TimePut.put_pattern (tp : TimePut α) (ct : CType α) (sf : StrftimeSpec α) (f : IosBase α)
    (fill : α) (t : Tm) (pattern : List α) (s : List α) : List α :=
  putPattern tp ct sf f fill t s pattern

theorem TimePut.put_one_eq (tp : TimePut α) (f : IosBase α) (fill : α) (t : Tm) (format : Char)
    (m : Option Char) (s : List α) : tp.put_one f fill t format m s = tp.do_put f fill t format m s := rfl

/-- A `time_put` whose `do_put` writes the specifier character. -/
def demoDoPut (_f : IosBase Char) (_fill : Char) (_t : Tm) (format : Char) (m : Option Char)
    (out : List Char) : List Char := out ++ (m.map (fun c => ['[', c, ']']) |>.getD []) ++ [format]

def demoTimePut : TimePut Char := ⟨demoDoPut⟩

def posixStrftime : StrftimeSpec Char := ⟨posixSpecs, posixMods, fun _ _ _ => []⟩


#guard putPattern demoTimePut ctypeChar posixStrftime cIosBase ' ' default [] "x%Y-%m%Ey%d".toList = "xY-m[E]yd".toList
#guard putPattern demoTimePut ctypeChar posixStrftime cIosBase ' ' default [] "%Qx%E".toList = "%Qx%E".toList
#guard putPattern demoTimePut ctypeChar posixStrftime cIosBase ' ' default [] "%%".toList = "%".toList
#guard TimePut.put_pattern demoTimePut ctypeChar posixStrftime cIosBase ' ' default "x%Y".toList [] = "xY".toList
#guard TimePut.put_one demoTimePut cIosBase ' ' default 'Y' none [] = "Y".toList

/-- [locale.time.put.byname]: `time_put_byname<charT, OutputIterator>` is a
`time_put` whose data comes from the implementation-defined mapping from locale
names ([locale.category]). -/
def timePutByName (α : Type) (name : String) (data : String → TimePut α) : TimePut α := data name

end CppStd.Text.Part02
