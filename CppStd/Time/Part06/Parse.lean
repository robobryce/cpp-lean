import CppStd.Time.Part06.Format

/-!
# The `from_stream` parsing algorithm of [time.parse]

An executable model of what [time.parse]/15-17 say every `from_stream`
overload does with a format string: ordinary characters, whitespace and the
flags of Table [time.parse.spec]. The locale-dependent flags and the
`E`/`O` alternative representations are parameters (a `Locale`); the width
of `%S` when the precision is not convertible to seconds is an implementation
parameter. The conversion of the collected fields into the parsed object is
owned by the per-type `from_stream` paragraphs ([time.duration.io],
[time.clock.system], [time.cal.*]); the completeness and validity tests
here restate the "complete duration, time point, or calendrical data
structure" and `ok()` requirements those paragraphs rely on.
-/

namespace CppStd.Time.Part06

/-! ## Parameters -/

/-- `ratio<num, den>` ([ratio]), the period of a `duration`. -/
structure Precision where
  num : Nat := 1
  den : Nat := 1
  deriving Repr, DecidableEq

/-- A period of exactly one second. -/
def Precision.second : Precision := {}

/-- `minutes` ([time.duration.syn]): `ratio<60, 1>`. -/
def Precision.minute : Precision := ⟨60, 1⟩

/-- Whether a `duration` with this period is implicitly convertible to
`seconds` ([time.duration]/2: `ratio_divide<Period, ratio<1>>::den == 1`,
i.e. `den` divides `num` after reduction). -/
def Precision.convertibleToSeconds (p : Precision) : Bool := p.num % p.den == 0

theorem Precision.second_convertible : Precision.second.convertibleToSeconds = true := by decide
theorem Precision.minute_convertible : Precision.minute.convertibleToSeconds = true := by decide
theorem Precision.nano_not_convertible : (⟨1, 1000000000⟩ : Precision).convertibleToSeconds = false := by
  decide

/-- Implementation choices left open by [time.parse.spec] for `%S`. -/
structure ParseImpl where
  /-- "Otherwise the default width is determined by the decimal precision of
  the input and the field is interpreted as a `long double` in a fixed
  format": the width used when the precision is not convertible to seconds. -/
  secondsWidth : Precision → Nat := fun _ => 12
  /-- How many times locale-delegated flags (`%c`, `%x`, ...) are replaced by
  the locale's format string before parsing. -/
  localeDepth : Nat := 2

/-- The locale ([locale.conventions]) as far as [time.parse.spec] consults
it: names, AM/PM designations, the decimal point character, the
representations delegated to the C standard library's `strftime` (given as
format strings over the same flags), and the alternative (`E`/`O`)
representations of numbers. -/
structure Locale where
  /-- `%a`, `%A`: weekday names, full and abbreviated, matched
  case-insensitively (Sunday first). -/
  weekdayNames : List String := ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday",
    "Friday", "Saturday", "Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"]
  /-- `%b`, `%B`, `%h`: month names, full and abbreviated (January first). -/
  monthNames : List String := ["January", "February", "March", "April", "May", "June", "July",
    "August", "September", "October", "November", "December", "Jan", "Feb", "Mar", "Apr", "May",
    "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  /-- `%p`: the AM designation of the 12-hour clock. -/
  am : String := "AM"
  /-- `%p`: the PM designation of the 12-hour clock. -/
  pm : String := "PM"
  /-- The decimal point character `%S` may encounter. -/
  decimalPoint : Char := '.'
  /-- `%c`: the locale's date and time representation. -/
  dateTime : List FormatItem := [FormatItem.flag (flagOf 'a'), .literal ' ', .flag (flagOf 'b'),
    .literal ' ', .flag (flagOf 'd'), .literal ' ', .literal '1', .literal '2', .literal ':',
    .literal '0', .literal '0', .literal ':', .literal '0', .literal '0', .blank ' ', .flag (flagOf 'Y')]
  /-- `%Ec`: the locale's alternative date and time representation. -/
  altDateTime : List FormatItem := [FormatItem.flag (flagOf 'x'), .blank ' ', .flag (flagOf 'X')]
  /-- `%x`: the locale's date representation. -/
  date : List FormatItem := [FormatItem.flag (flagOf 'm'), .literal '/', .flag (flagOf 'd'),
    .literal '/', .flag (flagOf 'y')]
  /-- `%Ex`: the locale's alternative date representation. -/
  altDate : List FormatItem := [FormatItem.flag (flagOf 'y'), .literal '/', .flag (flagOf 'm'),
    .literal '/', .flag (flagOf 'd')]
  /-- `%X`: the locale's time representation. -/
  time : List FormatItem := [FormatItem.flag (flagOf 'H'), .literal ':', .flag (flagOf 'M'),
    .literal ':', .flag (flagOf 'S')]
  /-- `%EX`: the locale's alternative time representation. -/
  altTime : List FormatItem := [FormatItem.flag (flagOf 'I'), .literal ':', .flag (flagOf 'M'),
    .literal ':', .flag (flagOf 'S'), .blank ' ', .flag (flagOf 'p')]
  /-- `%r`: the locale's 12-hour clock time. -/
  time12 : List FormatItem := [FormatItem.flag (flagOf 'I'), .literal ':', .flag (flagOf 'M'),
    .literal ':', .flag (flagOf 'S'), .blank ' ', .flag (flagOf 'p')]
  /-- `%EC`, `%EY`, `%Ey`, `%Od`, `%OH`, `%OI`, `%Om`, `%OM`, `%OS`, `%Ow`,
  `%OU`, `%OW`, `%Oy`: the locale's alternative representation of a number. -/
  altNumber : List Char → Option (Int × List Char) := fun cs =>
    match cs with
    | c :: rest => if c = '0' then some (0, rest)
      else if isDigit c then some (((digitsValue (c :: rest) : Int)), (c :: rest).drop 1)
      else none
    | [] => none

/-! ## The type being parsed -/

/-- The types with a `from_stream` overload in the draft ([time.duration.io],
[time.clock.system], [time.cal.day], [time.cal.month], [time.cal.year],
[time.cal.wd], [time.cal.md], [time.cal.ym], [time.cal.ymd]). -/
inductive Target where
  /-- `duration<Rep, Period>` with its period. -/
  | duration (prec : Precision)
  /-- A `time_point` (`sys_time`, `utc_time`, `local_time`, ...). -/
  | timePoint
  | day
  | month
  | year
  | weekday
  | monthDay
  | yearMonth
  | yearMonthDay
  deriving Repr, DecidableEq

def Target.isDuration : Target → Bool
  | .duration _ => true
  | _ => false

/-- Seconds parsed from a `%S` field: whole seconds and, in fixed format,
the fractional digits. -/
structure Second where
  whole : Int
  frac : Option (List Char) := none
  deriving Repr, DecidableEq

/-- The date and time information collected so far from the stream, one
component per flag of Table [time.parse.spec]. -/
structure Fields where
  /-- `%C`, `%EC`: the century. -/
  century : Option Int := none
  /-- `%y`: the last two decimal digits of the year. -/
  year2 : Option Nat := none
  /-- `%Y`, `%G`: the year. -/
  year : Option Int := none
  /-- `%m`: the month, January being 1. -/
  month : Option Nat := none
  /-- `%d`: the day of the month. -/
  day : Option Nat := none
  /-- `%j`: the day of the year. -/
  yday : Option Nat := none
  /-- `%j` into a `duration`: the number of days. -/
  days : Option Int := none
  /-- `%a`, `%A`, `%u`, `%w`: the weekday, Sunday being 0. -/
  weekday : Option Nat := none
  /-- `%U`, `%W`, `%V`: the week number. -/
  week : Option Nat := none
  /-- `%H`, `%I`: the hour as read (12-hour clock when `twelveHour`). -/
  hour : Option Nat := none
  /-- Whether `hour` was read with `%I`. -/
  twelveHour : Bool := false
  /-- `%p`: whether the time is PM. -/
  pm : Option Bool := none
  /-- `%M`: the minutes. -/
  minute : Option Nat := none
  /-- `%S`: the seconds. -/
  second : Option Second := none
  /-- `%z`: the offset from UTC in minutes. -/
  offset : Option Int := none
  /-- `%Z`: the time zone abbreviation or name. -/
  tzAbbrev : Option String := none
  deriving Repr, DecidableEq

/-- The state carried through the format string: the fields plus the
output objects `*abbrev` and `*offset`. -/
structure PState where
  fields : Fields := {}
  abbrevOut : String := ""
  offset : Int := 0
  deriving Repr, DecidableEq

/-! ## Reading from the stream -/

/-- The digit characters read for a flag: at most `w` characters (the width
`N` "specifies the maximum number of characters to read"). -/
def takeBounded : Nat → Stream → (List Char × Stream)
  | 0, s => ([], s)
  | w + 1, s =>
    match s.peek with
    | some c =>
      if isDigit c then
        let (ds, s') := takeBounded w s.bump.2
        (c :: ds, s')
      else ([], s)
    | none => ([], s)

/-- `readNumber signed w`: a decimal number in at most `w` characters, with
an optional leading sign when `signed`. "Leading zeroes are permitted but
not required." Fails when no digit is read. -/
def readNumber (signed : Bool) (w : Nat) (s : Stream) : Option (Int × Stream) :=
  let (sign, s1, w1) :=
    if signed then
      match s.peek with
      | some '-' => (-1, s.bump.2, w - 1)
      | some '+' => (1, s.bump.2, w - 1)
      | _ => (1, s, w)
    else (1, s, w)
  let (ds, s2) := takeBounded w1 s1
  if ds == [] then none else some ((sign * (digitsValue ds : Int), s2))

/-- The input after its leading whitespace. -/
def skipBlanksInput : List Char → List Char
  | c :: cs => if isSpace c then skipBlanksInput cs else c :: cs
  | [] => []

/-- Consume zero or more whitespace characters: a whitespace character of the
format string "matches zero or more whitespace characters in the input
stream". -/
def skipBlanks (s : Stream) : Stream := { s with input := skipBlanksInput s.input }

/-- `%n`: "matches one whitespace character". -/
def matchOneSpace (s : Stream) : Option Stream :=
  match s.peek with
  | some c => if isSpace c then some s.bump.2 else none
  | none => none

/-- `%t`: "matches zero or one whitespace characters". -/
def matchOptionalSpace (s : Stream) : Stream :=
  match s.peek with
  | some c => if isSpace c then s.bump.2 else s
  | none => s

/-- An ordinary character is "parsed unchanged from the stream". -/
def matchLiteral (c : Char) (s : Stream) : Option Stream :=
  match s.peek with
  | some c' => if c' = c then some s.bump.2 else none
  | none => none

/-- A sequence of ordinary characters parsed unchanged. -/
def matchLiterals : List Char → Stream → Option Stream
  | [], s => some s
  | c :: cs, s => match matchLiteral c s with
    | some s' => matchLiterals cs s'
    | none => none

/-- Match a name case-insensitively: the first of `names`, in order, that is
a prefix of the input; returns its index. -/
def matchName (names : List String) (s : Stream) : Option (Nat × Stream) :=
  match names with
  | [] => none
  | n :: rest =>
    let cs := n.toList
    let (got, s') := s.bumpN cs.length
    if got.map Char.toLower == cs.map Char.toLower then some (0, s')
    else match matchName rest s with
      | some (k, s'') => some (k + 1, s'')
      | none => none

/-- Case-insensitive match of a string with the stream prefix; consumes it on
success. -/
def matchString (n : String) (s : Stream) : Option Stream :=
  match matchName [n] s with
  | some (_, s') => some s'
  | none => none

/-- The characters a `%Z` word may contain: "characters from the basic
character set that are alphanumeric, or one of `_`, `/`, `-`, `+`". -/
def isTimeZoneWordChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || c = '_' || c = '/' || c = '-' || c = '+'

/-- The longest prefix of allowed word characters, with the rest. -/
def takeWord : List Char → List Char × List Char
  | c :: cs => if isTimeZoneWordChar c then let (w, rest) := takeWord cs; (c :: w, rest) else ([], c :: cs)
  | [] => ([], [])

/-- `%Z`: "A single word is parsed" — a nonempty maximal run of allowed
characters, stored in `*abbrev`. -/
def readTimeZoneWord (s : Stream) : Option (String × Stream) :=
  let (w, rest) := takeWord s.input
  if w == [] then none else some (String.ofList w, { s with input := rest })

/-- Exactly two digits, or nothing consumed. -/
def twoDigits (s : Stream) : Option (Nat × Stream) :=
  let (ds, s') := takeBounded 2 s
  if ds.length == 2 then some (digitsValue ds, s') else none

/-- The hours and minutes of a `%z` field after the sign: `hh[mm]`, or
`h[h][:mm]` for the modified commands `%Ez` and `%Oz`. -/
def readHourMinute (modified : Bool) (s : Stream) : Option (Int × Stream) :=
  let (hh, s1) := takeBounded 2 s
  if hh == [] then none
  else
    let hasColon := modified && s1.peek == some ':'
    let s2 := if hasColon then s1.bump.2 else s1
    match twoDigits s2 with
    | some (m, s3) => some (((digitsValue hh : Int) * 60 + m, s3))
    | none => if hasColon then none else some (((digitsValue hh : Int) * 60, s2))

/-- `%z`, `%Ez`, `%Oz`: the offset from UTC, `[+|-]hh[mm]` or
`[+|-]h[h][:mm]` for the modified commands, in minutes. -/
def readOffset (modified : Bool) (s : Stream) : Option (Int × Stream) :=
  match s.peek with
  | some '-' => (readHourMinute modified s.bump.2).map (fun (v, s') => (-v, s'))
  | some '+' => readHourMinute modified s.bump.2
  | _ => none

/-! ## Representing and completing the parsed type -/

/-- [time.parse]/16: "If the type being parsed cannot represent the information
that the format flag refers to, `is.setstate(ios_base::failbit)` is called."
Information that is written to `*abbrev`/`*offset` or that only matches
input is not stored in the parsed object, so every type can take it. -/
def Target.canRepresent : Target → FlagMeaning → Bool
  | .duration _, .hour24 _ | .duration _, .hour12 _ | .duration _, .minute _
  | .duration _, .second _ | .duration _, .amPm | .duration _, .dayOfYear => true
  | .duration _, .utcOffset _ | .duration _, .tzName | .duration _, .oneSpace
  | .duration _, .optionalSpace | .duration _, .percent => true
  | .duration _, _ => false
  | .timePoint, _ => true
  | .day, .dayOfMonth _ => true
  | .month, .month _ => true
  | .year, .year _ | .year, .year2 _ | .year, .century _ => true
  | .weekday, .weekdayNum _ | .weekday, .isoWeekday | .weekday, .weekdayName => true
  | .monthDay, .month _ | .monthDay, .dayOfMonth _ => true
  | .yearMonth, .year _ | .yearMonth, .year2 _ | .yearMonth, .century _ | .yearMonth, .month _ => true
  | .yearMonthDay, .year _ | .yearMonthDay, .year2 _ | .yearMonthDay, .century _
  | .yearMonthDay, .month _ | .yearMonthDay, .dayOfMonth _ => true
  | _, .utcOffset _ | _, .tzName | _, .oneSpace | _, .optionalSpace | _, .percent => true
  | _, _ => false

/-- The information of a flag that refers to a "time of day"
([time.parse]/16: `%H`, `%I`, `%p`, etc.), which a `duration` takes as the
time of day elapsed since midnight. -/
def FlagMeaning.isTimeOfDay : FlagMeaning → Bool
  | .hour24 _ | .hour12 _ | .minute _ | .second _ | .amPm => true
  | _ => false

theorem canRepresent_timeOfDay (p : Precision) (m : FlagMeaning) (h : m.isTimeOfDay = true) :
    (Target.duration p).canRepresent m = true := by
  cases m <;> simp_all [FlagMeaning.isTimeOfDay, Target.canRepresent]

-- Example ([time.parse]/16): "A `duration` cannot represent a `weekday`."
#guard (Target.duration Precision.second).canRepresent .weekdayName = false

/-- "The last two decimal digits of the year, regardless of the sign of the
year" ([time.parse.spec], `%y`). -/
def lastTwoDigits (y : Int) : Nat := y.natAbs % 100

/-- The century of a year: `y / 100` rounding towards minus infinity, so that
`-1976` lies in century `-20`. -/
def centuryOf (y : Int) : Int :=
  if 0 ≤ y then ((y.toNat / 100 : Nat) : Int)
  else -(((y.natAbs + 99) / 100 : Nat) : Int)

/-- A non-negative year of century `n` with digits `y2`. -/
theorem lastTwoDigits_natCast (n y2 : Nat) (h : y2 < 100) :
    lastTwoDigits ((n * 100 + y2 : Nat) : Int) = y2 ∧ centuryOf ((n * 100 + y2 : Nat) : Int) = n := by
  unfold lastTwoDigits centuryOf
  rw [Int.natAbs_natCast, if_pos (by omega), Int.toNat_natCast]
  omega

/-- A negative year `- (n * 100 + y2)` with `1 ≤ y2 ≤ 99` lies in century
`-(n + 1)` and has digits `y2`. -/
theorem lastTwoDigits_negNatCast (n y2 : Nat) (h1 : 1 ≤ y2) (h2 : y2 ≤ 99) :
    lastTwoDigits (-((n * 100 + y2 : Nat) : Int)) = y2 ∧
      centuryOf (-((n * 100 + y2 : Nat) : Int)) = -(n + 1) := by
  unfold lastTwoDigits centuryOf
  rw [Int.natAbs_neg, Int.natAbs_natCast, if_neg (by omega)]
  have hd : (n * 100 + y2 + 99) / 100 = n + 1 := by omega
  rw [hd]
  constructor <;> omega

/-- The year `%y` denotes: with the century otherwise specified, the year of
that century whose last two digits are `y2` (for a negative century the year
is negative: the example `"-20 76"` of [time.parse.spec] gives `-1976y`);
otherwise values 69–99 refer to 1969–1999 and 00–68 to 2000–2068. -/
def resolveYear (century : Option Int) (y2 : Nat) : Int :=
  match century with
  | some c => if 0 ≤ c then c * 100 + y2 else (c + 1) * 100 - y2
  | none => if 69 ≤ y2 then 1900 + y2 else 2000 + y2

/-- Round trip for a non-negative century and a two-digit year. -/
theorem resolveYear_spec_nonneg (n y2 : Nat) (h : y2 < 100) :
    lastTwoDigits (resolveYear (some (n : Int)) y2) = y2 ∧
      centuryOf (resolveYear (some (n : Int)) y2) = n := by
  have h1 : resolveYear (some (n : Int)) y2 = ((n * 100 + y2 : Nat) : Int) := by
    simp only [resolveYear]
    rw [if_pos (by omega)]
    simp only [Int.natCast_mul, Int.natCast_add]
    omega
  rw [h1]
  exact lastTwoDigits_natCast n y2 h

/-- Round trip for a negative century `-(n + 1)` and a two-digit year in
`1..99` (no year of a negative century has digits `00`). -/
theorem resolveYear_spec_neg (n y2 : Nat) (h1 : 1 ≤ y2) (h2 : y2 ≤ 99) :
    lastTwoDigits (resolveYear (some (-(n + 1 : Nat))) y2) = y2 ∧
      centuryOf (resolveYear (some (-(n + 1 : Nat))) y2) = -(n + 1) := by
  have h1' : resolveYear (some (-(n + 1 : Nat))) y2 = -((n * 100 + y2 : Nat) : Int) := by
    simp only [resolveYear]
    rw [if_neg (by omega)]
    simp only [Int.natCast_mul, Int.natCast_add]
    omega
  rw [h1']
  exact lastTwoDigits_negNatCast n y2 h1 h2

/-- Without a century, the presumed century is 19 for 69–99 and 20 for 00–68. -/
theorem resolveYear_none_spec (y2 : Nat) :
    resolveYear none y2 = if 69 ≤ y2 then (1900 : Int) + y2 else 2000 + y2 := rfl

/-- The hour on the 24-hour clock from `%I` and `%p`: 12 AM is 0, 12 PM is 12. -/
def toHour24 (h12 : Nat) (pm : Bool) : Nat :=
  if h12 = 12 then (if pm then 12 else 0) else if pm then h12 + 12 else h12

/-- The hour on the 24-hour clock as read into the fields (`%I` without `%p`
is an hour of the 12-hour clock before noon). -/
def Fields.hour24 (f : Fields) : Option Nat :=
  f.hour.map (fun h => match f.pm with
    | some pm => if f.twelveHour then toHour24 h pm else h
    | none => if f.twelveHour then toHour24 h false else h)

/-- [time.parse]/16: a `duration` is parsed as "a time of day elapsed since
midnight", plus the days of `%j`. -/
def durationSeconds (f : Fields) : Int :=
  (f.days.map (fun d => d * 86400)).getD 0 + (f.hour24.map (fun h => (h * 3600 : Int))).getD 0 +
    (f.minute.map (fun m => (m * 60 : Int))).getD 0 + (f.second.map Second.whole).getD 0

/-- The year a decoded object denotes, resolving `%y` against the century. -/
def Fields.resolvedYear (f : Fields) : Option Int :=
  match f.year with
  | some y => some y
  | none => f.year2.map (resolveYear f.century)

/-! ### Completeness and validity of the parsed information -/

/-- [time.parse]/17: "insufficient information is parsed to specify a
complete object" — the components each type needs. A `duration` is complete
once any of its components was read; a `month` or a `weekday` (via `%a`)
needs only its own component. -/
def Target.complete : Target → Fields → Bool
  | .duration _, f => (f.hour24.map (fun _ => true)).getD false || f.minute.isSome ||
      f.second.isSome || f.days.isSome
  | .timePoint, f => f.resolvedYear.isSome && f.month.isSome && f.day.isSome
  | .day, f => f.day.isSome
  | .month, _ => true
  | .year, f => f.resolvedYear.isSome
  | .weekday, f => f.weekday.isSome
  | .monthDay, f => f.month.isSome && f.day.isSome
  | .yearMonth, f => f.resolvedYear.isSome && f.month.isSome
  | .yearMonthDay, f => f.resolvedYear.isSome && f.month.isSome && f.day.isSome

/-- [time.parse]/17: "invalid information is parsed" — the range checks on the
parsed components. -/
def Target.valid : Target → Fields → Bool
  | _, f =>
    (f.month.map (fun m => decide (1 ≤ m) && decide (m ≤ 12))).getD true &&
    (f.day.map (fun d => decide (1 ≤ d) && decide (d ≤ 31))).getD true &&
    (f.hour.map (fun h => decide (h ≤ if f.twelveHour then 12 else 23))).getD true &&
    (f.minute.map (fun m => decide (m ≤ 59))).getD true &&
    (f.second.map (fun s => decide ((0 : Int) ≤ s.whole) && decide (s.whole ≤ 60))).getD true &&
    (f.weekday.map (fun w => decide (w ≤ 6))).getD true &&
    (f.week.map (fun w => decide (w ≤ 53))).getD true &&
    (f.year2.map (fun y => decide (y ≤ 99))).getD true &&
    (f.yday.map (fun d => decide (1 ≤ d) && decide (d ≤ 366))).getD true

/-! ### Locale-delegated flags, widths -/

/-- The format string the locale delegates a flag to ([time.parse.spec]: "the
locale's date and time representation", `%x`, `%X`, `%r` and their
alternative representations). -/
def Locale.formatFor : Locale → FlagMeaning → Option (List FormatItem)
  | L, .localeDateTime alt => some (if alt then L.altDateTime else L.dateTime)
  | L, .localeDate alt => some (if alt then L.altDate else L.date)
  | L, .localeTime alt => some (if alt then L.altTime else L.time)
  | L, .localeTime12 => some (L.time12)
  | _, _ => none

/-- One step of replacing a locale-delegated flag by the locale's format
string (the C standard library's `strftime` is consulted for them). -/
def expandLocaleStep (L : Locale) : List FormatItem → List FormatItem
  | [] => []
  | .flag f :: rest =>
    match (lookupFlag f).bind (fun row => L.formatFor row.meaning) with
    | some items => items ++ expandLocaleStep L rest
    | none => .flag f :: expandLocaleStep L rest
  | it :: rest => it :: expandLocaleStep L rest

/-- The format string after `depth` rounds of locale expansion. -/
def expandLocale (L : Locale) (depth : Nat) (items : List FormatItem) : List FormatItem :=
  match depth with
  | 0 => items
  | d + 1 => expandLocale L d (expandLocaleStep L items)

/-- [time.parse]/15: the width `N` "specifies the maximum number of characters
to read"; the defaults are those of Table [time.parse.spec]. For `%S` "the
default is 2 if the input time has a precision convertible to seconds;
otherwise the default width is determined by the decimal precision of the
input" (`ParseImpl.secondsWidth`). -/
def effectiveWidth (impl : ParseImpl) (target : Target) (f : Flag) (row : Row) : Nat :=
  match f.width with
  | some n => n
  | none =>
    match row.defaultWidth with
    | .fixed n => n
    | .fromPrecision =>
      let prec := match target with
        | .duration p => p
        | _ => Precision.second
      if prec.convertibleToSeconds then 2 else impl.secondsWidth prec

/-! ### Reading according to the flags -/

/-- The result of a parsing step: the stream and state after it, or a
failure with the stream as far as it got. -/
inductive PResult where
  | ok (s : Stream) (p : PState)
  | fail (s : Stream)
  deriving Repr

/-- A decimal number in at most `w` characters; the modified commands `%Od`,
`%OH`, ... take the locale's alternative representation of the number. -/
def readAltNumber (L : Locale) (alt : Bool) (w : Nat) (s : Stream) : Option (Int × Stream) :=
  if alt then
    match L.altNumber s.input with
    | some (v, rest) => some (v, { s with input := rest })
    | none => none
  else readNumber false w s

/-- The seconds of `%S`: a decimal number in at most `w` characters, followed
when the width allows it by the locale's decimal point and a fractional
part ("the field is interpreted as a `long double` in a fixed format"). -/
def readSeconds (L : Locale) (alt : Bool) (w : Nat) (s : Stream) : Option (Second × Stream) :=
  match readAltNumber L alt w s with
  | none => none
  | some (v, s') =>
    let used := s.input.length - s'.input.length
    if used < w then
      match s'.peek with
      | some c =>
        if c = L.decimalPoint then
          let (fd, s'') := takeBounded (w - used - 1) s'.bump.2
          if fd == [] then none else some (⟨v, some fd⟩, s'')
        else some (⟨v, none⟩, s')
      | none => some (⟨v, none⟩, s')
    else some (⟨v, none⟩, s')

/-- `mod` is `E` or `O` when a modified `%z` is parsed. -/
def Modifier.isSome (m : Modifier) : Bool := m != Modifier.none

/-- Parse one flag of Table [time.parse.spec] whose row has meaning `m`, with
modifier `mod` and width `w`, updating the state. -/
def parseFlagMeaning (L : Locale) (_impl : ParseImpl) (target : Target) (_mod : Modifier)
    (w : Nat) (m : FlagMeaning) (p : PState) (s : Stream) : PResult :=
  let fld (g : Fields → Fields) : PState := { p with fields := g p.fields }
  match m with
  | .weekdayName =>
    match matchName L.weekdayNames s with
    | some (i, s') => PResult.ok s' (fld (fun f => { f with weekday := some (i % 7) }))
    | none => PResult.fail s
  | .monthName =>
    match matchName L.monthNames s with
    | some (i, s') => PResult.ok s' (fld (fun f => { f with month := some (i % 12 + 1) }))
    | none => PResult.fail s
  | .century alt =>
    match (if alt then L.altNumber s.input |>.map (fun (v, rest) => (v, { s with input := rest })) else readNumber true w s) with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with century := some v }))
    | none => PResult.fail s
  | .dayOfMonth alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with day := some v.toNat }))
    | none => PResult.fail s
  | .isoYear2 =>
    match readNumber false w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with year2 := some v.natAbs }))
    | none => PResult.fail s
  | .isoYear =>
    match readNumber true w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with year := some v }))
    | none => PResult.fail s
  | .hour24 alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with hour := some v.toNat, twelveHour := false }))
    | none => PResult.fail s
  | .hour12 alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with hour := some v.toNat, twelveHour := true }))
    | none => PResult.fail s
  | .dayOfYear =>
    match readNumber false w s with
    | some (v, s') =>
      if target.isDuration then
        PResult.ok s' (fld (fun f => { f with days := some v }))
      else PResult.ok s' (fld (fun f => { f with yday := some v.toNat }))
    | none => PResult.fail s
  | .month alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with month := some v.toNat }))
    | none => PResult.fail s
  | .minute alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with minute := some v.toNat }))
    | none => PResult.fail s
  | .oneSpace =>
    match matchOneSpace s with
    | some s' => PResult.ok s' p
    | none => PResult.fail s
  | .amPm =>
    match matchString L.am s with
    | some s' => PResult.ok s' (fld (fun f => { f with pm := some false }))
    | none =>
      match matchString L.pm s with
      | some s' => PResult.ok s' (fld (fun f => { f with pm := some true }))
      | none => PResult.fail s
  | .localeTime12 => PResult.fail s
  | .second alt =>
    match readSeconds L alt w s with
    | some (sec, s') => PResult.ok s' (fld (fun f => { f with second := some sec }))
    | none => PResult.fail s
  | .optionalSpace => PResult.ok (matchOptionalSpace s) p
  | .isoWeekday =>
    match readNumber false w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with weekday := some (v.natAbs % 7) }))
    | none => PResult.fail s
  | .weekSunday alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with week := some v.toNat }))
    | none => PResult.fail s
  | .isoWeek =>
    match readNumber false w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with week := some v.toNat }))
    | none => PResult.fail s
  | .weekdayNum alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with weekday := some v.toNat }))
    | none => PResult.fail s
  | .weekMonday alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with week := some v.toNat }))
    | none => PResult.fail s
  | .year2 alt =>
    match readAltNumber L alt w s with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with year2 := some v.natAbs }))
    | none => PResult.fail s
  | .year alt =>
    match (if alt then L.altNumber s.input |>.map (fun (v, rest) => (v, { s with input := rest })) else readNumber true w s) with
    | some (v, s') => PResult.ok s' (fld (fun f => { f with year := some v }))
    | none => PResult.fail s
  | .utcOffset modifier =>
    match readOffset modifier.isSome s with
    | some (v, s') => PResult.ok s' { p with offset := v, fields := { p.fields with offset := some v } }
    | none => PResult.fail s
  | .tzName =>
    match readTimeZoneWord s with
    | some (wd, s') =>
      PResult.ok s' { p with abbrevOut := wd, fields := { p.fields with tzAbbrev := some wd } }
    | none => PResult.fail s
  | .percent =>
    match matchLiteral '%' s with
    | some s' => PResult.ok s' p
    | none => PResult.fail s
  | .localeDateTime _ | .localeDate _ | .localeTime _ | .equivalent _ => PResult.fail s

/-- Parse one flag: it must be represented in Table [time.parse.spec], the
type being parsed must be able to represent the information, and the parse
of its meaning must succeed. -/
def parseFlagTable (L : Locale) (impl : ParseImpl) (target : Target) (f : Flag) (p : PState)
    (s : Stream) : PResult :=
  match lookupFlag f with
  | none => PResult.fail s
  | some row =>
    if !target.canRepresent row.meaning then PResult.fail s
    else parseFlagMeaning L impl target f.modifier (effectiveWidth impl target f row)
      (match row.meaning, f.modifier with
       | .utcOffset _, m => .utcOffset m
       | m, _ => m) p s

/-- Parse a sequence of format items: ordinary characters are "parsed
unchanged from the stream", whitespace matches zero or more whitespace
characters, and flags are parsed by Table [time.parse.spec]. -/
def parseItems (L : Locale) (impl : ParseImpl) (target : Target) :
    List FormatItem → PState → Stream → PResult
  | [], p, s => PResult.ok s p
  | .literal c :: rest, p, s =>
    match matchLiteral c s with
    | some s' => parseItems L impl target rest p s'
    | none => PResult.fail s
  | .blank _ :: rest, p, s => parseItems L impl target rest p (skipBlanks s)
  | .flag f :: rest, p, s =>
    match parseFlagTable L impl target f p s with
    | PResult.ok s' p' => parseItems L impl target rest p' s'
    | PResult.fail s' => PResult.fail s'

/-- The stream carrying the characters not yet extracted; `ios_base::goodbit`. -/
def ofInput (cs : List Char) : Stream := { input := cs }

/-! ### `from_stream` -/

/-- The input-obtaining phase of `from_stream`: the stream after the parse
(whose state carries the *local error state*) and the state holding the
fields read and the values written to `*abbrev` and `*offset`. The format
string is first expanded ("Equivalent to" rows, then the locale's
representations). The parse fails — setting `failbit` and leaving the
output objects untouched — when the format string is ill-formed, when a
component cannot be read, when the type cannot represent the information,
or when the information is insufficient or invalid
([time.parse]/16-17). -/
def fromStreamObtain (L : Locale) (impl : ParseImpl) (target : Target) (fmt : List Char)
    (s : Stream) : Stream × PState :=
  match parseFormat fmt with
  | none => (s.setstate .failbit, {})
  | some items =>
    match parseItems L impl target (expandLocale L impl.localeDepth (expandItems items)) {}
      (skipBlanks s) with
    | PResult.fail s' => (s'.setstate .failbit, {})
    | PResult.ok s' p =>
      if target.complete p.fields && target.valid p.fields then
        ({ s' with state := { s'.state with failbit := false }, gcount := s.input.length - s'.input.length }, p)
      else (s'.setstate .failbit, {})

/-- The transition of `from_stream` after a successful sentry. -/
def obtainStream (L : Locale) (impl : ParseImpl) (target : Target) (fmt : List Char)
    (s : Stream) : Stream := (fromStreamObtain L impl target fmt s).1

/-- The transition of `from_stream` after a successful sentry. -/
def fromStreamGood (L : Locale) (impl : ParseImpl) (target : Target) (fmt : List Char)
    (s : Stream) : Stream :=
  { s with
    input := (obtainStream L impl target fmt s.withLocalState).input,
    state := s.state.union (obtainStream L impl target fmt s.withLocalState).state,
    gcount := (obtainStream L impl target fmt s.withLocalState).gcount }

/-- `from_stream(is, fmt, tp, ...)`: an unformatted input function whose
input-obtaining phase is `fromStreamObtain`, run on the stream with the
*local error state*; the resulting iostate is the union of the original
iostate and the local error state ([istream.unformatted]/1). -/
def fromStream (L : Locale) (impl : ParseImpl) (target : Target) (fmt : List Char)
    (s : Stream) : Stream :=
  match sentry s with
  | (false, s') => { s' with gcount := 0 }
  | (true, s') => fromStreamGood L impl target fmt s'

/-- The shape of a `from_stream` input-obtaining phase: either the parse
failed (or the information is insufficient/invalid), the local error state
carries `failbit` and nothing is written; or it succeeded, and the
information parsed is complete and valid ([time.parse]/16-17). -/
theorem fromStreamObtain_cases (L : Locale) (impl : ParseImpl) (target : Target)
    (fmt : List Char) (s : Stream) :
    (∃ s', fromStreamObtain L impl target fmt s = (Stream.setstate s' StateBit.failbit, ({ } : PState))) ∨
      (∃ (s' : Stream) (p : PState), fromStreamObtain L impl target fmt s =
        (Stream.mk s'.input { s'.state with failbit := false } (s.input.length - s'.input.length), p) ∧
          (target.complete p.fields && target.valid p.fields) = true) := by
  simp only [fromStreamObtain]
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · exact Or.inl ⟨_, rfl⟩
    · rename_i _ s' p _
      by_cases hc : (target.complete p.fields && target.valid p.fields) = true
      · rw [if_pos hc]; exact Or.inr ⟨s', p, rfl, hc⟩
      · rw [if_neg hc]; exact Or.inl ⟨_, rfl⟩

/-- [time.parse]/17: when the parse fails, nothing is written: the output
state is empty. -/
theorem fromStreamObtain_fail (L : Locale) (impl : ParseImpl) (target : Target)
    (fmt : List Char) (s : Stream)
    (h : ((fromStreamObtain L impl target fmt s).1.state).failbit = true) :
    (fromStreamObtain L impl target fmt s).2 = {} := by
  rcases fromStreamObtain_cases L impl target fmt s with ⟨s', hs⟩ | ⟨s', p, hs, _⟩
  · rw [hs] at h ⊢
  · rw [hs] at h; simp at h

/-- [time.parse]/17: when the parse succeeds, the information parsed is
sufficient for a complete object and valid. -/
theorem fromStreamObtain_good (L : Locale) (impl : ParseImpl) (target : Target)
    (fmt : List Char) (s : Stream)
    (h : ((fromStreamObtain L impl target fmt s).1.state).failbit = false) :
    target.complete (fromStreamObtain L impl target fmt s).2.fields ∧
      target.valid (fromStreamObtain L impl target fmt s).2.fields := by
  rcases fromStreamObtain_cases L impl target fmt s with ⟨s', hs⟩ | ⟨s', p, hs, hc⟩
  · rw [hs] at h; simp [Stream.setstate, IosState.set] at h
  · rw [hs] at h ⊢
    simp only [Bool.and_eq_true] at hc
    exact hc

/-- Under a good sentry, the stream after a `from_stream` call carries the
local error state of the parse ([time.parse]/17): `failbit` is set exactly
when the parse did not produce a complete, valid object. -/
theorem fromStream_failbit (L : Locale) (impl : ParseImpl) (target : Target) (fmt : List Char)
    (s : Stream) (hg : s.good = true) :
    ((fromStream L impl target fmt s).state).failbit = true ↔
      ((fromStreamObtain L impl target fmt s.withLocalState).1.state).failbit = true := by
  have hf : s.state.failbit = false := by
    cases hf : s.state.failbit with
    | false => rfl
    | true => simp only [Stream.good, IosState.good] at hg; rw [hf] at hg; simp at hg
  simp only [fromStream, fromStreamGood, obtainStream, sentry_true s hg, IosState.union, hf]
  simp only [Bool.false_or]

/-- [time.parse]/15: "All `from_stream` overloads behave as unformatted input
functions, except that they have an unspecified effect on the value returned
by subsequent calls to `basic_istream<>::gcount()`". -/
theorem fromStream_behaves (L : Locale) (impl : ParseImpl) (target : Target) (fmt : List Char) :
    BehavesAsUnformattedInput (fun s s' => s'.input = (fromStream L impl target fmt s).input ∧
      s'.state = (fromStream L impl target fmt s).state) :=
  ⟨fun s => (fromStreamObtain L impl target fmt s).1, fun s s' => by
    simp only [ModuloGcount, UnformattedInput, fromStream, fromStreamGood, obtainStream]
    cases hb : s.good with
    | false =>
      rw [sentry_false s hb]
      simp only [Stream.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨0, Or.inl ⟨trivial, ?_, ?_, rfl⟩⟩
        · exact h1
        · exact h2
      · rintro ⟨g, ⟨_, heq⟩ | ⟨ht, _⟩⟩
        · rcases heq with ⟨e1, e2, _⟩
          exact ⟨e1, e2⟩
        · exact absurd ht (by simp)
    | true =>
      rw [sentry_true s hb]
      simp only [Stream.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨_, Or.inr ⟨trivial, h1, h2, rfl⟩⟩
      · rintro ⟨g, ⟨ht, _⟩ | ⟨_, heq⟩⟩
        · exact absurd ht (by simp)
        · rcases heq with ⟨e1, e2, _⟩
          exact ⟨e1, e2⟩⟩

/-! ## The `parse` manipulators -/

/-- Which output objects the `parse` overload binds ([time.parse]/3, /6,
/9, /12). -/
inductive Outputs where
  /-- `parse(fmt, tp)`. -/
  | none
  /-- `parse(fmt, tp, abbrev)`. -/
  | abbrev
  /-- `parse(fmt, tp, offset)`. -/
  | offset
  /-- `parse(fmt, tp, abbrev, offset)`. -/
  | abbrevOffset
  deriving Repr, DecidableEq

/-- How an output argument is passed to the underlying `from_stream` call:
omitted, a null pointer, or the address of the bound object. -/
inductive Arg where
  /-- Not passed at all. -/
  | omitted
  /-- `static_cast<basic_string<charT, traits, Alloc>*>(nullptr)`. -/
  | nullPtr
  /-- `addressof(x)` / `&x`. -/
  | address
  deriving Repr, DecidableEq

/-- The `abbrev` argument of the `from_stream` call the manipulator makes
([time.parse]/5, /8, /11, /14): omitted for `parse(fmt, tp)`,
`addressof(abbrev)` when `abbrev` is bound, and a null pointer for
`parse(fmt, tp, offset)`. -/
def Outputs.abbrevArg : Outputs → Arg
  | .none => .omitted
  | .offset => .nullPtr
  | .abbrev | .abbrevOffset => .address

/-- The `offset` argument of the call. -/
def Outputs.offsetArg : Outputs → Arg
  | .none | .abbrev => .omitted
  | .offset | .abbrevOffset => .address

/-- The format string of a `parse` overload: `const charT*` or
`basic_string<charT, traits, Alloc>`; `F` is `fmt` or `fmt.c_str()`. -/
inductive FormatSource where
  | cstring (cs : List Char)
  | basicString (cs : List Char)
  deriving Repr

/-- `$F$` of [time.parse]/3-4: the format string the call sees. -/
def FormatSource.F : FormatSource → List Char
  | .cstring cs => cs
  | .basicString cs => cs

/-- [time.parse]/4: the "unspecified" return type of `parse`: a manipulator
holding `$F$`, the object `tp` being parsed into, and the output objects. -/
structure Manipulator where
  /-- The format string `$F$`. -/
  fmt : List Char
  /-- `Parsable& tp`: the type and the object parsed into. -/
  target : Target
  /-- Whether `abbrev` and `offset` arguments are bound. -/
  outputs : Outputs := Outputs.none
  deriving Repr

/-- The output values written by the manipulator (`*abbrev`, `*offset`)
after a successful parse; `none` when the argument is not bound or the
parse failed. -/
def Manipulator.outputsOf (m : Manipulator) (p : PState) : Option String × Option Int :=
  match m.outputs with
  | .none => (none, none)
  | .abbrev => (p.fields.tzAbbrev, none)
  | .offset => (none, p.fields.offset)
  | .abbrevOffset => (p.fields.tzAbbrev, p.fields.offset)

/-- [time.parse]/5: "the expression `is >> parse(fmt, tp)` ... calls
`from_stream(is, F, tp)`": applying the manipulator to a stream. -/
def Manipulator.apply (m : Manipulator) (L : Locale) (impl : ParseImpl) (s : Stream) :
    Stream × (Option String × Option Int) :=
  let r := fromStreamObtain L impl m.target m.fmt s.withLocalState
  (fromStream L impl m.target m.fmt s, if r.1.state.failbit then (none, none) else m.outputsOf r.2)

/-- [time.parse]/5: the expression `is >> parse(fmt, tp)` has value `is`:
the stream returned is the one `from_stream` leaves. -/
theorem Manipulator.apply_returns_is (m : Manipulator) (L : Locale) (impl : ParseImpl) (s : Stream) :
    (m.apply L impl s).1 = fromStream L impl m.target m.fmt s := rfl

/-- Nothing is written to the output objects when they are not bound. -/
theorem Manipulator.outputs_none (m : Manipulator) (h : m.outputs = Outputs.none) (p : PState) :
    m.outputsOf p = (none, none) := by simp [Manipulator.outputsOf, h]

/-- The output objects of an overload without them are not bound. -/
theorem Manipulator.outputs_not_written (m : Manipulator) (h : m.outputs = Outputs.none) :
    ∀ L impl s, (m.apply L impl s).2 = (none, none) := by
  intro L impl s; simp [Manipulator.apply, Manipulator.outputsOf, h]

-- Example ([time.parse.spec], `%y`): parsing `"-20 76"` with `"%3C %y"` into
-- a `year` yields `-1976y`.
#guard
  let r := fromStreamObtain {} {} .year "%3C %y".toList (ofInput "-20 76".toList)
  (r.2.fields.resolvedYear == some (-1976 : Int)) && r.1.state.good

-- A year from `%y` without a century: `76` is 1976.
#guard
  let r := fromStreamObtain {} {} .year "%y".toList (ofInput "76".toList)
  (r.2.fields.resolvedYear == some (1976 : Int)) && r.1.state.good

-- Example ([time.parse]/16): a `duration` cannot represent a weekday, so
-- `%a` into a `duration` sets `failbit`.
#guard (fromStream {} {} (.duration Precision.second) "%a".toList (ofInput "Monday".toList)).state.failbit = true

-- A `duration` is parsed as the time of day elapsed since midnight.
#guard
  let r := fromStreamObtain {} {} (.duration Precision.second) "%H:%M:%S".toList (ofInput "01:30:05".toList)
  durationSeconds r.2.fields = (5405 : Int) && r.1.state.good

-- [time.parse]/17: insufficient information for a complete `year_month_day`
-- sets `failbit`.
#guard (fromStream {} {} .yearMonthDay "%Y-%m".toList (ofInput "2024-05".toList)).state.failbit = true
#guard (fromStream {} {} .yearMonthDay "%Y-%m-%d".toList (ofInput "2024-05-06".toList)).state.good = true

-- A literal is parsed unchanged; a mismatch fails.
#guard (fromStream {} {} .day "day %d".toList (ofInput "day 7".toList)).state.good = true
#guard (fromStream {} {} .day "day %d".toList (ofInput "dy 7".toList)).state.failbit = true

-- A whitespace character of the format string matches zero or more
-- whitespace characters; `%n` matches exactly one; `%t` zero or one.
#guard (fromStream {} {} .day "%d %d".toList (ofInput "7 8".toList)).state.good = true
-- Information that is out of range is invalid and sets `failbit` ([time.parse]/17).
#guard (fromStream {} {} .day "%d%d".toList (ofInput "78".toList)).state.failbit = true
#guard (fromStream {} {} .day "%d%d".toList (ofInput "0712".toList)).state.good = true
#guard (fromStream {} {} .day "%d %d".toList (ofInput "7 8".toList)).input = []
#guard (fromStream {} {} .day "%d%n%d".toList (ofInput "7 8".toList)).state.good = true
#guard (fromStream {} {} .day "%d%n%d".toList (ofInput "78".toList)).state.failbit = true
#guard (fromStream {} {} .day "%d%t%d".toList (ofInput "1 2".toList)).state.good = true
#guard (fromStream {} {} .day "%d%t%d".toList (ofInput "7 8".toList)).state.good = true
-- "%n%t%t" matches one to three whitespace characters
#guard (fromStream {} {} .day "%d%n%t%t%d".toList (ofInput "7 8".toList)).state.good = true
#guard (fromStream {} {} .day "%d%n%t%t%d".toList (ofInput "7   8".toList)).state.good = true
#guard (fromStream {} {} .day "%d%n%t%t%d".toList (ofInput "7    8".toList)).state.failbit = true

-- Leading zeroes are permitted but not required; the width limits the
-- number of characters read.
-- The default width of `%d` is 2: `00` is read (and is an invalid day), `7` remains.
#guard (fromStream {} {} .day "%d".toList (ofInput "007".toList)).input = ['7']
#guard (fromStream {} {} .day "%d".toList (ofInput "007".toList)).state.failbit = true
#guard (fromStream {} {} .day "%3d".toList (ofInput "007".toList)).input = []
#guard (fromStream {} {} .day "%d".toList (ofInput "ab".toList)).state.failbit = true

-- `%D` is equivalent to `%m/%d/%y`.
#guard
  let r := fromStreamObtain {} {} .yearMonthDay "%D".toList (ofInput "05/06/24".toList)
  r.2.fields.month == some 5 && r.2.fields.day == some 6 && r.2.fields.year2 == some 24 && r.1.state.good

-- `%z`: `-0430` is 4 hours 30 minutes behind UTC, `04` is 4 hours ahead.
#guard readOffset false (ofInput "-0430".toList) = some ((-270 : Int), ofInput [])
#guard readOffset false (ofInput "+04".toList) = some ((240 : Int), ofInput [])
-- `%Ez` and `%Oz` parse a `:` between hours and minutes.
#guard readOffset true (ofInput "-04:30".toList) = some ((-270 : Int), ofInput [])
#guard readOffset true (ofInput "+4".toList) = some ((240 : Int), ofInput [])
#guard
  let r := fromStreamObtain {} {} .year "%Y%z".toList (ofInput "2024+0200".toList)
  r.2.offset = (120 : Int) && r.2.fields.year == some 2024 && r.1.state.good

-- `%Z`: a single word of allowed characters.
#guard
  let r := fromStreamObtain {} {} .month "%Z".toList (ofInput "Europe/Paris rest".toList)
  r.2.abbrevOut = "Europe/Paris" && r.2.fields.tzAbbrev = some "Europe/Paris" && r.1.input = " rest".toList
#guard (fromStream {} {} .month "%Z".toList (ofInput " ()".toList)).state.failbit = true

-- `%%` extracts a `%`.
#guard (fromStream {} {} .day "%%".toList (ofInput "%".toList)).input = []
#guard (fromStream {} {} .day "%%".toList (ofInput "x".toList)).state.failbit = true

-- The sentry: a stream that is not good gets `failbit` and extracts nothing.
#guard (fromStream {} {} .day "%d".toList ({ ofInput "7".toList with state := IosState.goodbit.set .eofbit })).input = "7".toList
#guard (fromStream {} {} .day "%d".toList ({ ofInput "7".toList with state := IosState.goodbit.set .eofbit })).state.failbit = true

-- The locale's `%x` representation is used for `%x` (expanded before parsing).
#guard
  let r := fromStreamObtain {} {} .yearMonthDay "%x".toList (ofInput "05/06/24".toList)
  r.2.fields.month == some 5 && r.2.fields.day == some 6 && r.1.state.good

-- A format string ending inside a flag cannot be parsed.
#guard (fromStream {} {} .day "%".toList (ofInput "7".toList)).state.failbit = true

end CppStd.Time.Part06
