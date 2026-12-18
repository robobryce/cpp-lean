import CppStd.Time.Part05.Chrono

/-!
# [time.format] Formatting

The `formatter` specializations of the chrono library interpret their format
specification as a `chrono-format-spec`:

```
chrono-format-spec:
  fill-and-align(opt) width(opt) precision(opt) L(opt) chrono-specs(opt)
chrono-specs:
  conversion-spec | chrono-specs conversion-spec | chrono-specs literal-char
conversion-spec:
  % modifier(opt) type
modifier: one of E O
type: one of a A b B c C d D e F g G h H I j m M n p q Q r R S t T u U V w W x X y Y z Z %
```

The replacement of each conversion specifier is given by the table
[time.format.spec]. Locale-dependent replacements are parameters: a
`Locale` supplies the names and the "alternative representations" selected by
the `E` and `O` modifiers; for the `"C"` locale the alternatives coincide with
the unmodified commands. All other replacements are computed exactly from the
formatted value.
-/

namespace CppStd.Time.Part05

/-- Decidable equality on `Except` (not provided by the core library). -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun a b => match a, b with
  | .ok x, .ok y =>
      if h : x = y then isTrue (by rw [h]) else isFalse (fun e => h (Except.ok.inj e))
  | .error x, .error y =>
      if h : x = y then isTrue (by rw [h]) else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse (fun e => by simp at e)
  | .error _, .ok _ => isFalse (fun e => by simp at e)

namespace Format

/-! ## Syntax of the format specification -/

/-- `modifier`: one of `E`, `O`. -/
inductive Modifier where
  /-- No modifier. -/
  | none
  | E
  | O
  deriving Repr, DecidableEq, Inhabited

/-- `type`: one of `a A b B c C d D e F g G h H I j m M n p q Q r R S t T u U
V w W x X y Y z Z %`. -/
inductive SpecType where
  | a | A | b | B | c | C | d | D | e | F | g | G | h | H | I | j | m | M | n
  | p | q | Q | r | R | S | t | T | u | U | V | w | W | x | X | y | Y | z | Z
  /-- `%%`. -/
  | pct
  deriving Repr, DecidableEq, Inhabited

/-- `conversion-spec`: `%` `modifier`? `type`. -/
structure ConversionSpec where
  /-- The modifier. -/
  modifier : Modifier
  /-- The type. -/
  type : SpecType
  deriving Repr, DecidableEq, Inhabited

/-- `chrono-specs`: a list of conversion specifiers and literal characters. -/
inductive ChronoSpec where
  /-- A `conversion-spec`. -/
  | conversion (s : ConversionSpec)
  /-- A `literal-char`: any character other than `{`, `}` or `%`. -/
  | literal (c : Char)
  deriving Repr, DecidableEq, Inhabited

/-- Alignment of [format.align]. -/
inductive Alignment where
  /-- No alignment. -/
  | none
  /-- `'<'`: left. -/
  | left
  /-- `'^'`: center. -/
  | center
  /-- `'>'`: right. -/
  | right
  deriving Repr, DecidableEq, Inhabited

/-- The `fill-and-align` of [format.string]: the fill character and the
alignment, if any. -/
structure FillAlign where
  /-- The fill character (`' '` unless given). -/
  fill : Char := ' '
  /-- The alignment. -/
  align : Alignment := .none
  deriving Repr, DecidableEq, Inhabited

/-- `chrono-format-spec`: the parsed format specification. -/
structure ChronoFormatSpec where
  /-- `fill-and-align`. -/
  fillAlign : FillAlign := {}
  /-- `width`. -/
  width : Option Nat := none
  /-- `precision`: valid only for durations with a floating-point `rep`. -/
  precision : Option Nat := none
  /-- The `L` flag: use the formatting locale. -/
  L : Bool := false
  /-- `chrono-specs`; empty when omitted. -/
  specs : List ChronoSpec := []
  deriving Repr, DecidableEq, Inhabited

/-- Parse a `type` character. -/
def typeOfChar : Char → Option SpecType
  | 'a' => some .a | 'A' => some .A | 'b' => some .b | 'B' => some .B
  | 'c' => some .c | 'C' => some .C | 'd' => some .d | 'D' => some .D
  | 'e' => some .e | 'F' => some .F | 'g' => some .g | 'G' => some .G
  | 'h' => some .h | 'H' => some .H | 'I' => some .I | 'j' => some .j
  | 'm' => some .m | 'M' => some .M | 'n' => some .n | 'p' => some .p
  | 'q' => some .q | 'Q' => some .Q | 'r' => some .r | 'R' => some .R
  | 'S' => some .S | 't' => some .t | 'T' => some .T | 'u' => some .u
  | 'U' => some .U | 'V' => some .V | 'w' => some .w | 'W' => some .W
  | 'x' => some .x | 'X' => some .X | 'y' => some .y | 'Y' => some .Y
  | 'z' => some .z | 'Z' => some .Z | '%' => some .pct
  | _ => none

/-- Parse `chrono-specs`: a sequence of conversion specifiers and literal
characters. `%` not followed by a modifier (optional) and a type is a
`format_error`; `{` and `}` are not literal characters. -/
def parseChronoSpecs : List Char → Except String (List ChronoSpec)
  | [] => .ok []
  | '%' :: '%' :: rest => (parseChronoSpecs rest).map (ChronoSpec.conversion ⟨.none, .pct⟩ :: ·)
  | '%' :: 'E' :: t :: rest => match typeOfChar t with
    | some ty => (parseChronoSpecs rest).map (ChronoSpec.conversion ⟨.E, ty⟩ :: ·)
    | none => .error "invalid chrono format specifier"
  | '%' :: 'O' :: t :: rest => match typeOfChar t with
    | some ty => (parseChronoSpecs rest).map (ChronoSpec.conversion ⟨.O, ty⟩ :: ·)
    | none => .error "invalid chrono format specifier"
  | '%' :: t :: rest => match typeOfChar t with
    | some ty => (parseChronoSpecs rest).map (ChronoSpec.conversion ⟨.none, ty⟩ :: ·)
    | none => .error "invalid chrono format specifier"
  | '%' :: _ => .error "invalid chrono format specifier"
  | '{' :: _ => .error "invalid chrono format specifier"
  | '}' :: _ => .error "invalid chrono format specifier"
  | c :: rest => (parseChronoSpecs rest).map (ChronoSpec.literal c :: ·)

/-! ## The formatting locale -/

/-- [time.format]/3: the formatting locale is the `"C"` locale unless `L`
is present, in which case it is the locale passed to the formatting function,
if any, and otherwise the global locale. -/
def formattingLocale (hasL : Bool) (passed : Option String) (global : String) : String :=
  if hasL then passed.getD global else "C"

theorem formattingLocale_noL (passed : Option String) (global : String) :
    formattingLocale false passed global = "C" := by
  simp [formattingLocale]

theorem formattingLocale_L (passed : Option String) (global : String) :
    formattingLocale true passed global = passed.getD global := by
  simp [formattingLocale]

/-! ## The formatted value -/

/-- Locale-dependent data ([time.format]/4): names and alternative
representations (`E` / `O` modified commands), and the locale's date and
time layouts. The `"C"` locale has no alternative representations. -/
structure Locale where
  /-- Abbreviated weekday names, Sunday first. -/
  daysAbbrev : List String := ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"]
  /-- Full weekday names, Sunday first. -/
  daysFull : List String :=
    ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]
  /-- Abbreviated month names, January first. -/
  monthsAbbrev : List String :=
    ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  /-- Full month names. -/
  monthsFull : List String :=
    ["January", "February", "March", "April", "May", "June", "July", "August", "September",
      "October", "November", "December"]
  /-- `%p`: ante meridiem and post meridiem. -/
  amPm : String × String := ("AM", "PM")
  /-- `%c`: the locale's date and time representation. -/
  dateTimeSpecs : List ChronoSpec :=
    [.conversion ⟨.none, .a⟩, .literal ' ', .conversion ⟨.none, .b⟩, .literal ' ',
      .conversion ⟨.none, .e⟩, .literal ' ', .conversion ⟨.none, .H⟩, .literal ':',
      .conversion ⟨.none, .M⟩, .literal ':', .conversion ⟨.none, .S⟩, .literal ' ',
      .conversion ⟨.none, .Y⟩]
  /-- `%x`: the locale's date representation. -/
  dateSpecs : List ChronoSpec :=
    [.conversion ⟨.none, .m⟩, .literal '/', .conversion ⟨.none, .d⟩, .literal '/',
      .conversion ⟨.none, .y⟩]
  /-- `%X`: the locale's time representation. -/
  timeSpecs : List ChronoSpec :=
    [.conversion ⟨.none, .H⟩, .literal ':', .conversion ⟨.none, .M⟩, .literal ':',
      .conversion ⟨.none, .S⟩]
  /-- `%r`: the locale's 12-hour clock time. -/
  time12Specs : List ChronoSpec :=
    [.conversion ⟨.none, .I⟩, .literal ':', .conversion ⟨.none, .M⟩, .literal ':',
      .conversion ⟨.none, .S⟩, .literal ' ', .conversion ⟨.none, .p⟩]
  /-- Alternative representations selected by `E` / `O`; `none` means the
  locale has none and the unmodified command is used. -/
  altRep : ConversionSpec → Option String := fun _ => none
  /-- Alternative layouts for `%Ec`, `%Ex`, `%EX`. -/
  altLayouts : SpecType → Option (List ChronoSpec) := fun _ => none

/-- The `"C"` locale. -/
def Locale.c : Locale := {}

/-- The value being formatted: a time point (seconds since its epoch, with the
clock's leap-second state), or a duration (its count in seconds, with the
unit suffix for `%q` and whether the representation is floating-point), plus
the time zone abbreviation and offset, when available. -/
structure FormatInput where
  /-- Seconds since the epoch of the time point, if a time point. -/
  seconds : Option Int := none
  /-- Whether the time point is a `utc_time` inside a positive leap second
  insertion; the seconds field is then `60`. -/
  inLeapSecond : Bool := false
  /-- The count of a duration in seconds, if a duration. -/
  duration : Option Int := none
  /-- `%q`: the duration's unit suffix. -/
  unitSuffix : String := "s"
  /-- Whether the duration's `rep` is a floating-point type. -/
  fractional : Bool := false
  /-- Ticks per second when `fractional`. -/
  ticksPerSecond : Nat := 1
  /-- `%Z`: the time zone abbreviation. -/
  zoneAbbrev : Option String := none
  /-- `%z`: the offset from UTC in seconds. -/
  offset : Option Int := none
  deriving Repr, DecidableEq

/-- Input for a `sys_time`-like time point without time zone information. -/
def FormatInput.ofSeconds (s : Int) : FormatInput := { seconds := some s }

/-- The year of a time point. -/
def yearOf (p : Int) : Int := (Civil.ofSeconds p).1

/-- The month of a time point. -/
def monthOf (p : Int) : Int := (Civil.ofSeconds p).2.1

/-- The day of month of a time point. -/
def dayOfMonth (p : Int) : Int := (Civil.ofSeconds p).2.2.1

/-- Day count of a time point. -/
def dayOf (s : Int) : Int := s / 86400

/-- Sunday-based index of the weekday of a time point's day (Sunday is 0). -/
def sundayIndex (p : Int) : Nat := (Civil.weekday (dayOf p) % 7).toNat

/-- Time of day of a time point, in `[0, 86400)`. -/
def todOf (s : Int) : Int := s % 86400

/-- The day of year of a time point, `1`-based (January 1 is `001`). -/
def dayOfYear (s : Int) : Int :=
  let (y, _, _) := Civil.civilFromDays (dayOf s)
  dayOf s - Civil.daysFromCivil y 1 1 + 1

/-- ISO 8601 week-based year and week number of a day count. -/
def isoWeek (z : Int) : Int × Int :=
  let th := z - (Civil.weekday z - 1) + 3
  let (y, _, _) := Civil.civilFromDays th
  (y, (th - Civil.daysFromCivil y 1 1) / 7 + 1)

/-- Space-padded two-digit number (`%e`). -/
def twoSpace (n : Int) : String :=
  let ds := ToString.toString (Int.toNat n)
  String.ofList (List.replicate (2 - ds.length) ' ') ++ ds

/-- `%C`: the year divided by 100 using floored division, padded to two digits
(with a sign for negative years). -/
def century (y : Int) : String :=
  let c := y / 100
  if c < 0 then "-" ++ padNat 2 (Int.toNat (-c)) else padNat 2 (Int.toNat c)

/-- `%y`: the last two decimal digits of the year, regardless of sign. -/
def yearTwo (y : Int) : String := padNat 2 ((Int.natAbs y) % 100)

/-- `%z`: ±`HHMM` from a non-negative magnitude. -/
def offsetBasic (sign : Char) (h m : Nat) : String :=
  String.ofList [sign] ++ padNat 2 h ++ padNat 2 m

/-- `%z` (ISO 8601): `-0430` is 4h30 behind UTC; zero is `+0000`. -/
def offsetOf (o : Int) : String :=
  let mag := Int.toNat (if o < 0 then -o else o)
  offsetBasic (if o < 0 then '-' else '+') (mag / 3600) (mag % 3600 / 60)

/-- `%Ez` / `%Oz`: `-04:30`. -/
def offsetExtended (o : Int) : String :=
  let mag := Int.toNat (if o < 0 then -o else o)
  String.ofList [(if o < 0 then '-' else '+')] ++ padNat 2 (mag / 3600) ++ ":" ++
    padNat 2 (mag % 3600 / 60)

/-- `%I`: the hour on a 12-hour clock (`1`-`12`). -/
def hour12 (h : Int) : Int := (h + 11) % 12 + 1

/-- Number of decimal digits of a positive natural number. -/
def digits (n : Nat) : Nat := (ToString.toString n).length

/-- `%S` for a floating-point representation with `ticksPerSecond` ticks per
second: the integral seconds (two digits), a decimal point and `digits
ticksPerSecond` fractional digits ([time.format.spec] `%S`). -/
def fracSeconds (ticks : Int) (ticksPerSecond : Nat) : String :=
  two (ticks / ticksPerSecond) ++ "." ++ padNat (digits ticksPerSecond - 1)
    (Int.toNat (ticks % ticksPerSecond))

/-- The `E` / `O` alternative representation of a locale for a conversion
specifier, when the locale has one. -/
def Locale.hasAlt (loc : Locale) (s : ConversionSpec) : Bool :=
  (loc.altRep s).isSome

/-- [time.format.spec]: the composite conversion specifiers and the
locale's layouts, as the list of `chrono-specs` they are equivalent to. -/
def expand (loc : Locale) (s : ConversionSpec) : Option (List ChronoSpec) :=
  match s.modifier, s.type with
  | .none, .D => some [.conversion ⟨.none, .m⟩, .literal '/', .conversion ⟨.none, .d⟩, .literal '/',
      .conversion ⟨.none, .y⟩]
  | .none, .F => some [.conversion ⟨.none, .Y⟩, .literal '-', .conversion ⟨.none, .m⟩, .literal '-',
      .conversion ⟨.none, .d⟩]
  | .none, .h => some [.conversion ⟨.none, .b⟩]
  | .none, .R => some [.conversion ⟨.none, .H⟩, .literal ':', .conversion ⟨.none, .M⟩]
  | .none, .T => some [.conversion ⟨.none, .H⟩, .literal ':', .conversion ⟨.none, .M⟩, .literal ':',
      .conversion ⟨.none, .S⟩]
  | .none, .c => some loc.dateTimeSpecs
  | .E, .c => some ((loc.altLayouts .c).getD loc.dateTimeSpecs)
  | .none, .x => some loc.dateSpecs
  | .E, .x => some ((loc.altLayouts .x).getD loc.dateSpecs)
  | .none, .X => some loc.timeSpecs
  | .E, .X => some ((loc.altLayouts .X).getD loc.timeSpecs)
  | .none, .r => some loc.time12Specs
  | _, _ => none

/-- [time.format.spec]: the replacement of an atomic conversion specifier
for the formatted value, or a `format_error` when the value does not contain
the information the specifier refers to. -/
def replace (loc : Locale) (x : FormatInput) (s : ConversionSpec) : Except String String :=
  let point : Except String Int :=
    match x.seconds with
    | some p => .ok p
    | none => .error "value does not contain a date"
  let ofPoint (f : Int → String) : Except String String := point.map f
  let tod (f : Int → String) : Except String String :=
    match x.seconds with
    | some p => .ok (f (todOf p))
    | none => match x.duration with
      | some d => if 0 ≤ d then .ok (f (d % 86400)) else .error "negative duration"
      | none => .error "value does not contain a time of day"
  let alt (fallback : Except String String) : Except String String :=
    match loc.altRep s with
    | some a => .ok a
    | none => fallback
  match s.modifier, s.type with
  | .none, .a => ofPoint (fun p => loc.daysAbbrev.getD (sundayIndex p) "?")
  | .none, .A => ofPoint (fun p => loc.daysFull.getD (sundayIndex p) "?")
  | .none, .b => ofPoint (fun p => loc.monthsAbbrev.getD (Int.toNat (monthOf p) - 1) "?")
  | .none, .B => ofPoint (fun p => loc.monthsFull.getD (Int.toNat (monthOf p) - 1) "?")
  | .none, .C => ofPoint (fun p => century (yearOf p))
  | .E, .C => alt (ofPoint (fun p => century (yearOf p)))
  | .none, .d => ofPoint (fun p => two (dayOfMonth p))
  | .O, .d => alt (ofPoint (fun p => two (dayOfMonth p)))
  | .none, .e => ofPoint (fun p => twoSpace (dayOfMonth p))
  | .O, .e => alt (ofPoint (fun p => twoSpace (dayOfMonth p)))
  | .none, .g => ofPoint (fun p => yearTwo (isoWeek (dayOf p)).1)
  | .none, .G => ofPoint (fun p => year (isoWeek (dayOf p)).1)
  | .none, .H => tod (fun t => two (t / 3600))
  | .O, .H => alt (tod (fun t => two (t / 3600)))
  | .none, .I => tod (fun t => two (hour12 (t / 3600)))
  | .O, .I => alt (tod (fun t => two (hour12 (t / 3600))))
  | .none, .j =>
      match x.duration with
      | some d => .ok (ToString.toString (Int.toNat (d / 86400)))
      | none => ofPoint (fun p => padNat 3 (Int.toNat (dayOfYear p)))
  | .none, .m => ofPoint (fun p => two (monthOf p))
  | .O, .m => alt (ofPoint (fun p => two (monthOf p)))
  | .none, .M => tod (fun t => two (t % 3600 / 60))
  | .O, .M => alt (tod (fun t => two (t % 3600 / 60)))
  | _, .n => .ok "\n"
  | .none, .p => tod (fun t => if t / 3600 < 12 then loc.amPm.1 else loc.amPm.2)
  | .none, .q =>
      match x.duration with
      | some _ => .ok x.unitSuffix
      | none => .error "value is not a duration"
  | .none, .Q =>
      match x.duration with
      | some d => .ok (ToString.toString (Int.toNat d))
      | none => .error "value is not a duration"
  | .none, .S =>
      if x.fractional then
        match x.duration with
        | some d => .ok (fracSeconds d x.ticksPerSecond)
        | none => .error "value is not a duration"
      else tod (fun t => if x.inLeapSecond then "60" else two (t % 60))
  | .O, .S => alt (tod (fun t => if x.inLeapSecond then "60" else two (t % 60)))
  | _, .t => .ok "\t"
  | .none, .u => ofPoint (fun p => ToString.toString (Civil.weekday (dayOf p)))
  | .O, .u => alt (ofPoint (fun p => ToString.toString (Civil.weekday (dayOf p))))
  | .none, .U => ofPoint (fun p => two ((dayOfYear p - 1 + 7 - Civil.weekday (dayOf p) % 7) / 7))
  | .O, .U => alt (ofPoint (fun p => two ((dayOfYear p - 1 + 7 - Civil.weekday (dayOf p) % 7) / 7)))
  | .none, .V => ofPoint (fun p => two (isoWeek (dayOf p)).2)
  | .O, .V => alt (ofPoint (fun p => two (isoWeek (dayOf p)).2))
  | .none, .w => ofPoint (fun p => ToString.toString (Civil.weekday (dayOf p) % 7))
  | .O, .w => alt (ofPoint (fun p => ToString.toString (Civil.weekday (dayOf p) % 7)))
  | .none, .W => ofPoint (fun p => two ((dayOfYear p - 1 + 7 - (Civil.weekday (dayOf p) - 1)) / 7))
  | .O, .W => alt (ofPoint (fun p => two ((dayOfYear p - 1 + 7 - (Civil.weekday (dayOf p) - 1)) / 7)))
  | .none, .y => ofPoint (fun p => yearTwo (yearOf p))
  | .O, .y => alt (ofPoint (fun p => yearTwo (yearOf p)))
  | .E, .y => alt (ofPoint (fun p => yearTwo (yearOf p)))
  | .none, .Y => ofPoint (fun p => year (yearOf p))
  | .E, .Y => alt (ofPoint (fun p => year (yearOf p)))
  | .none, .z =>
      match x.offset with
      | some o => .ok (offsetOf o)
      | none => .error "time zone offset not available"
  | .E, .z =>
      match x.offset with
      | some o => .ok (offsetExtended o)
      | none => .error "time zone offset not available"
  | .O, .z =>
      match x.offset with
      | some o => .ok (offsetExtended o)
      | none => .error "time zone offset not available"
  | .none, .Z =>
      match x.zoneAbbrev with
      | some a => .ok a
      | none => .error "time zone abbreviation not available"
  | _, .pct => .ok "%"
  | _, _ => .error "invalid chrono format specifier"

/-- `replaceAll`: apply `replace` to a list of `chrono-specs`; literal
characters are copied unchanged. Composite specifiers and locale layouts are
expanded, up to `fuel` nested expansions (a locale whose layouts refer to
themselves is rejected rather than looping). -/
def replaceAll : Nat → Locale → FormatInput → List ChronoSpec → Except String String
  | _, _, _, [] => .ok ""
  | 0, _, _, _ => .error "chrono format expansion too deep"
  | fuel + 1, loc, x, ChronoSpec.literal c :: rest =>
      (replaceAll fuel loc x rest).map (String.ofList [c] ++ ·)
  | fuel + 1, loc, x, ChronoSpec.conversion s :: rest =>
      match expand loc s with
      | some specs' => replaceAll fuel loc x (specs' ++ rest)
      | none => do
        let r ← replace loc x s
        let t ← replaceAll fuel loc x rest
        .ok (r ++ t)

/-- Helper for `replaceAllDuration`: the literals before the initial atomic
conversion specifier, with `-` placed before that specifier's replacement. -/
def negPrefix : Nat → Locale → FormatInput → List ChronoSpec → Except String String
  | _, _, _, [] => .error "no conversion specifier"
  | 0, _, _, _ => .error "chrono format expansion too deep"
  | fuel + 1, loc, x, ChronoSpec.literal c :: rest =>
      (negPrefix fuel loc x rest).map (String.ofList [c] ++ ·)
  | fuel + 1, loc, x, ChronoSpec.conversion s :: rest =>
      match expand loc s with
      | some specs' => negPrefix fuel loc x (specs' ++ rest)
      | none => replaceAll 64 loc x (ChronoSpec.conversion s :: rest) >>= fun r => .ok ("-" ++ r)

/-- [time.format]/5: formatting a negative `duration` (or an `hh_mm_ss` for
which `is_negative()`) is equivalent to formatting the corresponding positive
value with `-` placed before the replacement of the initial conversion
specifier. -/
def replaceAllDuration (loc : Locale) (count : Int) (specs : List ChronoSpec) : Except String String :=
  let x : FormatInput := { duration := some (Int.natAbs count) }
  if 0 ≤ count then replaceAll 64 loc x specs else negPrefix 64 loc x specs

end Format

/-! ## Checks of [time.format.spec] -/

open Format

def specs (s : String) : List ChronoSpec := (parseChronoSpecs s.toList).toOption.getD []
def out (e : Except String String) : String := e.toOption.getD "!"

#guard specs "%F %T" == [.conversion ⟨.none, .F⟩, .literal ' ', .conversion ⟨.none, .T⟩]
#guard (specs "minutes %M, hours %H, seconds %S").length == 29
#guard (specs "%Q s").length == 3
#guard (parseChronoSpecs "%".toList).toOption == none
#guard (parseChronoSpecs "%V{".toList).toOption == none
#guard specs "%Ey" == [.conversion ⟨.E, .y⟩]
#guard specs "%%" == [.conversion ⟨.none, .pct⟩]
#guard specs "%Ez" == [.conversion ⟨.E, .z⟩]

#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%a %b %e %H:%M:%S %Y")) ==
  "Thu Jan  1 00:00:00 1970"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%F %T")) == "1970-01-01 00:00:00"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%c")) ==
  out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) Locale.c.dateTimeSpecs)
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%x")) == "01/01/70"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%D")) == "01/01/70"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%X")) == "00:00:00"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (3600 * 13)) (specs "%r")) == "01:00:00 PM"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%I %p")) == "12 AM"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (3600 * 12)) (specs "%I %p")) == "12 PM"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%u %w")) == "4 4"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%j")) == "001"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 12 31 * 86400)) (specs "%j")) ==
  "366"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 1 3 * 86400)) (specs "%U")) == "01"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 1 1 * 86400)) (specs "%U")) == "00"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 1 4 * 86400)) (specs "%W")) == "01"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 1 1 * 86400)) (specs "%W")) == "00"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 3 13 * 86400)) (specs "%V")) == "10"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 1 1 * 86400)) (specs "%V")) == "53"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 1 1 * 86400)) (specs "%G")) == "2015"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 2016 1 1 * 86400)) (specs "%g")) == "15"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%C")) == "19"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil (-1976) 1 1 * 86400)) (specs "%C %y")) ==
  "-20 76"
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds (Civil.daysFromCivil 5 1 1 * 86400)) (specs "%C %y")) ==
  "00 05"
#guard out (replaceAll 64 Locale.c { seconds := some 0, zoneAbbrev := some "UTC", offset := some 0 } (specs "%Z %z")) ==
  "UTC +0000"
-- -4h30m = -16200 s; +5h30m = 19800 s
#guard out (replaceAll 64 Locale.c { offset := some (-16200) } (specs "%z %Ez %Oz")) == "-0430 -04:30 -04:30"
#guard out (replaceAll 64 Locale.c { offset := some 19800 } (specs "%z")) == "+0530"
#guard (replace Locale.c (FormatInput.ofSeconds 0) ⟨.none, .Z⟩).toOption == none
#guard (replace Locale.c (FormatInput.ofSeconds 0) ⟨.none, .z⟩).toOption == none
#guard out (replaceAll 64 Locale.c (FormatInput.ofSeconds 0) (specs "%%|%n|%t|")) == "%|\n|\t|"
#guard out (replaceAll 64 Locale.c { duration := some 10000 } (specs "%T")) == "02:46:40"
#guard out (replaceAll 64 Locale.c { duration := some 10000 } (specs "%j")) == "0"
#guard out (replaceAll 64 Locale.c { duration := some 259200 } (specs "%j")) == "3"
#guard (replace Locale.c { duration := some 10000 } ⟨.none, .a⟩).toOption == none
#guard out (replaceAll 64 Locale.c { duration := some 10000 } (specs "%Q")) == "10000"
#guard out (replaceAll 64 Locale.c { duration := some 10000, unitSuffix := "ms" } (specs "%q")) == "ms"
#guard (replace Locale.c (FormatInput.ofSeconds 0) ⟨.none, .Q⟩).toOption == none
#guard out (replaceAll 64 Locale.c { duration := some 1500, fractional := true, ticksPerSecond := 1000 } (specs "%S")) ==
  "01.500"
#guard out (replaceAll 64 Locale.c { seconds := some 0, inLeapSecond := true } (specs "%S")) == "60"
#guard out (replaceAllDuration Locale.c (-10000) (specs "%T")) == "-02:46:40"
#guard out (replaceAllDuration Locale.c (-10000) (specs "%H:%M:%S")) == "-02:46:40"
#guard out (replaceAllDuration Locale.c (-10000) (specs "minutes %M, hours %H, seconds %S")) ==
  "minutes -46, hours 02, seconds 40"
#guard out (replaceAllDuration Locale.c 10000 (specs "%T")) == "02:46:40"
#guard out (replaceAllDuration Locale.c (-10000) (specs "%R")) == "-02:46"

/-! ## Composite specifiers and locale layouts -/

namespace Format

theorem expand_D (loc : Locale) :
    expand loc ⟨.none, .D⟩ = some [.conversion ⟨.none, .m⟩, .literal '/', .conversion ⟨.none, .d⟩,
      .literal '/', .conversion ⟨.none, .y⟩] := rfl

theorem expand_F (loc : Locale) :
    expand loc ⟨.none, .F⟩ = some [.conversion ⟨.none, .Y⟩, .literal '-', .conversion ⟨.none, .m⟩,
      .literal '-', .conversion ⟨.none, .d⟩] := rfl

theorem expand_h (loc : Locale) : expand loc ⟨.none, .h⟩ = some [.conversion ⟨.none, .b⟩] := rfl

theorem expand_R (loc : Locale) :
    expand loc ⟨.none, .R⟩ = some [.conversion ⟨.none, .H⟩, .literal ':', .conversion ⟨.none, .M⟩] := rfl

theorem expand_T (loc : Locale) :
    expand loc ⟨.none, .T⟩ = some [.conversion ⟨.none, .H⟩, .literal ':', .conversion ⟨.none, .M⟩,
      .literal ':', .conversion ⟨.none, .S⟩] := rfl

theorem expand_c (loc : Locale) : expand loc ⟨.none, .c⟩ = some loc.dateTimeSpecs := rfl
theorem expand_x (loc : Locale) : expand loc ⟨.none, .x⟩ = some loc.dateSpecs := rfl
theorem expand_X (loc : Locale) : expand loc ⟨.none, .X⟩ = some loc.timeSpecs := rfl
theorem expand_r (loc : Locale) : expand loc ⟨.none, .r⟩ = some loc.time12Specs := rfl

theorem expand_Ec_of_alt (loc : Locale) (specs : List ChronoSpec) (h : loc.altLayouts .c = some specs) :
    expand loc ⟨.E, .c⟩ = some specs := by simp [expand, h]

/-- A composite specifier is replaced by the replacement of the specs it is
equivalent to. -/
theorem replaceAll_expand (fuel : Nat) (loc : Locale) (x : FormatInput) (s : ConversionSpec)
    {specs' : List ChronoSpec} (h : expand loc s = some specs') (rest : List ChronoSpec) :
    replaceAll (fuel + 1) loc x (ChronoSpec.conversion s :: rest) = replaceAll fuel loc x (specs' ++ rest) := by
  rw [replaceAll, h]

/-! ## Width, fill-and-align, precision and the default format -/

/-- Apply `width` with `fill-and-align` ([format.string]): the output is
padded with the fill character to `width`, on the right (default), left or
both sides. -/
def applyWidth (fa : FillAlign) (width : Option Nat) (s : String) : String :=
  match width with
  | none => s
  | some w =>
    let n := w - s.length
    let fill := String.ofList (List.replicate n fa.fill)
    if s.length ≥ w then s else
      match fa.align with
      | .left => s ++ fill
      | .center => String.ofList (List.replicate (n / 2) fa.fill) ++ s ++
          String.ofList (List.replicate (n - n / 2) fa.fill)
      | _ => fill ++ s

theorem applyWidth_none (fa : FillAlign) (s : String) : applyWidth fa none s = s := rfl

theorem applyWidth_right (fa : FillAlign) (w : Nat) (s : String) (h : s.length < w)
    (ha : fa.align = .right ∨ fa.align = .none) :
    applyWidth fa (some w) s = String.ofList (List.replicate (w - s.length) fa.fill) ++ s := by
  simp only [applyWidth]
  rw [ite_eq_right (by omega : ¬ s.length ≥ w)]
  cases ha with
  | inl h => rw [h]
  | inr h => rw [h]

/-- [time.format]/1: a `precision` is valid only for a `duration` whose `rep`
is a floating-point type; otherwise `format_error` is thrown. -/
def precisionAllowed (x : FormatInput) : Bool := x.duration.isSome && x.fractional

/-- Validate a parsed format specification against the value being
formatted. -/
def validate (x : FormatInput) (spec : ChronoFormatSpec) : Except String ChronoFormatSpec :=
  if spec.precision.isSome && !precisionAllowed x then
    .error "precision not allowed for this type"
  else .ok spec

theorem validate_precision_duration (x : FormatInput) (spec : ChronoFormatSpec) (h : precisionAllowed x) :
    validate x spec = .ok spec := by
  simp [validate, h]

theorem validate_precision_error (x : FormatInput) (spec : ChronoFormatSpec) (p : Nat)
    (h : !precisionAllowed x) :
    validate x { spec with precision := some p } = .error "precision not allowed for this type" := by
  simp [validate, h]

/-- Streaming a `duration` ([time.duration.io]): the count and the unit
suffix. -/
def streamDuration (count : Int) (unitSuffix : String) : String :=
  (if count < 0 then "-" ++ ToString.toString (Int.natAbs count)
    else ToString.toString (Int.toNat count)) ++ unitSuffix

/-- [time.format]/9: when `chrono-specs` is omitted, the object is formatted
as if by streaming it (`"%F %T"` for a time point, the count and unit for a
duration); otherwise the conversion specifiers are applied. -/
def formatBody (loc : Locale) (x : FormatInput) (spec : ChronoFormatSpec) : Except String String :=
  match spec.specs with
  | [] =>
    match x.seconds with
    | some s => .ok (Format.dateTime s)
    | none => match x.duration with
      | some d => .ok (streamDuration d x.unitSuffix)
      | none => .error "no value"
  | _ :: _ => replaceAll 64 loc x spec.specs

/-- Formatting with the whole specification: `validate`, then the body,
with padding and adjustment from `fill-and-align` and `width`. -/
def format (loc : Locale) (x : FormatInput) (spec : ChronoFormatSpec) : Except String String :=
  validate x spec >>= fun spec => (formatBody loc x spec).map (applyWidth spec.fillAlign spec.width)

theorem format_default (loc : Locale) (s : Int) :
    format loc (FormatInput.ofSeconds s) {} = .ok (Format.dateTime s) := rfl

/-- `format("{:=>8}", 42ms)` gives `"====42ms"`. -/
theorem format_42ms : format Locale.c { duration := some 42, unitSuffix := "ms" }
    { fillAlign := { fill := '=', align := .right }, width := some 8 } = .ok "====42ms" := by
  simp [format, validate, formatBody, streamDuration, precisionAllowed]
  decide

/-! ## Formatter specializations -/

/-- `formatter<sys_time>`: `%Z` is `UTC` and `%z` formats an offset of
`0min`. -/
def sysInput (s : Int) : FormatInput := { seconds := some s, zoneAbbrev := some "UTC", offset := some 0 }

theorem formatter_sys_Z (loc : Locale) (s : Int) :
    replace loc (sysInput s) ⟨.none, .Z⟩ = .ok "UTC" := rfl

theorem formatter_sys_z (loc : Locale) (s : Int) :
    replace loc (sysInput s) ⟨.none, .z⟩ = .ok "+0000" := rfl

/-- `formatter<utc_time>`: as `sys_time`; during a positive leap second
insertion a formatted seconds field has integral portion `60`. -/
def utcInput (s : Int) (inLeap : Bool) : FormatInput :=
  { sysInput s with inLeapSecond := inLeap }

theorem formatter_utc_leap (loc : Locale) : replace loc (utcInput 0 true) ⟨.none, .S⟩ = .ok "60" := rfl

/-- `formatter<tai_time>`: `TAI`, offset `0min`; date and time as a
`sys_time` initialized with `tp - (1970-01-01 - 1958-01-01)`. -/
def taiToSys (t : Int) : Int :=
  t - (Civil.daysFromCivil 1970 1 1 - Civil.daysFromCivil 1958 1 1) * 86400

/-- `formatter<gps_time>`: `GPS`, offset `0min`; date and time as a
`sys_time` initialized with `tp + (1980-01-06 - 1970-01-01)`. -/
def gpsToSys (t : Int) : Int :=
  t + (Civil.daysFromCivil 1980 1 6 - Civil.daysFromCivil 1970 1 1) * 86400

theorem taiToSys_eq (t : Int) : taiToSys t = t - 378691200 := by
  simp [taiToSys]
  decide

theorem gpsToSys_eq (t : Int) : gpsToSys t = t + 315964800 := by
  simp [gpsToSys]
  decide

/-- `formatter<local_time>`: `%Z`, `%z` or a modified `%z` throws
`format_error`. -/
theorem formatter_local_Z (loc : Locale) (s : Int) :
    replace loc (FormatInput.ofSeconds s) ⟨.none, .Z⟩ = .error "time zone abbreviation not available" := rfl

theorem formatter_local_z (loc : Locale) (s : Int) :
    replace loc (FormatInput.ofSeconds s) ⟨.none, .z⟩ = .error "time zone offset not available" := rfl

theorem formatter_local_Ez (loc : Locale) (s : Int) :
    replace loc (FormatInput.ofSeconds s) ⟨.E, .z⟩ = .error "time zone offset not available" := rfl

/-- `local-time-format-t`: a `local_time` with optional abbreviation and
offset. -/
structure LocalTimeFormat where
  /-- `time_`. -/
  time : Int
  /-- `abbrev_`. -/
  abbrevPtr : Option String
  /-- `offset-sec`. -/
  offsetSec : Option Int

/-- `local_time_format(time, abbrev, offset_sec)` returns
`{time, abbrev, offset_sec}`. -/
def localTimeFormat (time : Int) (abbrevPtr : Option String := none) (offsetSec : Option Int := none) :
    LocalTimeFormat := ⟨time, abbrevPtr, offsetSec⟩

theorem localTimeFormat_eq (time : Int) (abbrevPtr : Option String) (offsetSec : Option Int) :
    localTimeFormat time abbrevPtr offsetSec = ⟨time, abbrevPtr, offsetSec⟩ := rfl

/-- The input of `formatter<local-time-format-t>`: omitted `chrono-specs`
mean `%F %T %Z`; `%Z` and `%z` use the pointers when non-null and throw
otherwise. -/
def LocalTimeFormat.input (f : LocalTimeFormat) : FormatInput :=
  { seconds := some f.time, zoneAbbrev := f.abbrevPtr, offset := f.offsetSec }

theorem formatter_ltf_default (loc : Locale) (f : LocalTimeFormat) :
    formatBody loc f.input { specs := specs "%F %T %Z" } = replaceAll 64 loc f.input (specs "%F %T %Z") := by
  have h : specs "%F %T %Z" =
      [.conversion ⟨.none, .F⟩, .literal ' ', .conversion ⟨.none, .T⟩, .literal ' ',
        .conversion ⟨.none, .Z⟩] := by
    decide
  rw [h]
  rfl

theorem formatter_ltf_streamed (loc : Locale) (f : LocalTimeFormat) :
    format loc f.input {} = .ok (Format.dateTime f.time) := rfl

/-- `formatter<zoned_time>`: equivalent to formatting
`local_time_format(tp.get_local_time(), &info.abbrev, &info.offset)` with
`info = tp.get_info()`. -/
theorem formatter_zoned (loc : Locale) (t : Int) (abbrevTxt : String) (offset : Int) (spec : List ChronoSpec) :
    replaceAll 64 loc (localTimeFormat t (some abbrevTxt) (some offset)).input spec =
      replaceAll 64 loc { seconds := some t, zoneAbbrev := some abbrevTxt, offset := some offset } spec := rfl

/-- [time.format]/11: the `enable_nonlocking_formatter_optimization`
specializations: a `duration` has it exactly when its `rep` has, and
`zoned_time<Duration, const time_zone*>` has it. -/
def enableNonlockingDuration (rep : Bool) : Bool := rep

def enableNonlockingZonedTime : Bool := true

end Format

end CppStd.Time.Part05
