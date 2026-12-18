import CppStd.Text.Part02.Time

/-!
# [locale.time.get.virtuals]: the virtual functions of `time_get`

`Time.lean` gives the signatures of the virtuals and the `get(fmt, fmtend)`
loop. This module gives executable reference implementations of the virtuals
themselves with the content the draft states for them:

* `do_get_weekday` / `do_get_monthname` (/7–8) read the (perhaps abbreviated)
  name of a weekday or month, continuing past an abbreviation while a full
  name can still match, and set `tm_wday` / `tm_mon`;
* `do_get_time` (/3–4) reads the fields used by `time_put<>::put` for
  `"%H:%M:%S"` (the 24-hour form); the 12-hour forms `%I` and `%p` are read
  by `do_get`, which also reads `%r` (`"%I:%M:%S %p"`);
* `do_get_date` (/1–2) reads the format of Table [locale.time.get.dogetdate]
  chosen by `date_order()`;
* `do_get_year` (/5–6) reads a year; two-digit years follow a `YearPolicy`;
* `do_get` (/9–13) starts from `err = goodbit`, reads `'%' modifier? format`
  as POSIX `strptime` does, sets `failbit` for an invalid directive, `eofbit`
  when `s == end` after a character was read, and composes the complex
  conversions (`%c`, `%x`, `%X`, `%r`, `%D`, `%F`, `%R`, `%T`) from the
  elementary ones.
-/

namespace CppStd.Text.Part02

/-! ## Results and error states -/

/-- [locale.time.get.general]/2, [locale.time.get.virtuals]/10: build the result
of a virtual that read `consumed` characters and stopped with `rest` remaining:
`err |= eofbit` when `s == end` holds after a character was read (the rest is
empty) and `err |= failbit` when the parse `failed`. -/
def parseFinish (e : Iostate) (t : Tm) (consumed : Nat) (rest : List α) (failed : Bool) :
    ParseResult α :=
  let hitEnd := 0 < consumed && rest.isEmpty
  let e1 := if hitEnd then Iostate.or e Iostate.eof else e
  let e2 := if failed then Iostate.or e1 Iostate.fail else e1
  ⟨e2, t, rest, hitEnd⟩

/-- The result of a finished parse reports `eofbit` whenever it reached `end`. -/
theorem parseFinish_eof (e : Iostate) (t : Tm) (consumed : Nat) (rest : List α) (failed : Bool)
    (h : (parseFinish e t consumed rest failed).hitEnd = true) :
    (parseFinish e t consumed rest failed).err.eofbit = true := by
  simp only [parseFinish] at h ⊢
  rw [h]
  cases failed <;> simp [Iostate.or, Iostate.eof]

/-- A failed parse has `failbit`. -/
theorem parseFinish_failbit (e : Iostate) (t : Tm) (consumed : Nat) (rest : List α) :
    (parseFinish e t consumed rest true).err.failbit = true := by
  simp [parseFinish, Iostate.or, Iostate.fail]

/-- The `failbit` of a finished parse: the incoming `failbit` unless the parse
failed. -/
theorem parseFinish_failbit' (e : Iostate) (t : Tm) (consumed : Nat) (rest : List α)
    (failed : Bool) : (parseFinish e t consumed rest failed).err.failbit = (e.failbit || failed) := by
  cases hb : (0 < consumed && rest.isEmpty) <;>
    cases failed <;>
    simp only [parseFinish, hb, Iostate.or, Iostate.fail, Iostate.eof, Bool.or_true, Bool.or_false] <;>
    cases e <;> rfl

/-- The `tm` of a finished parse is the one given. -/
theorem parseFinish_tm (e : Iostate) (t : Tm) (consumed : Nat) (rest : List α) (failed : Bool) :
    (parseFinish e t consumed rest failed).tm = t := rfl

/-- A finished parse that neither reached `end` nor failed keeps `err`. -/
theorem parseFinish_keep (e : Iostate) (t : Tm) (consumed : Nat) (rest : List α)
    (h1 : consumed = 0 ∨ ¬rest.isEmpty) : (parseFinish e t consumed rest false).err = e := by
  simp only [parseFinish]
  have h2 : ((0 < consumed) && rest.isEmpty) = false := by
    rcases h1 with h | h
    · simp [h]
    · simp [h]
  rw [h2]
  rfl

/-- Every virtual of the reference facet ends with `parseFinish` or with the
loop; `eofWrap` makes the `eofbit` rule of [locale.time.get.general]/3 hold for
any result: `hitEnd` is set when the input was exhausted and `eofbit` then. -/
def eofWrap (r : ParseResult α) : ParseResult α :=
  let h := r.hitEnd || r.rest.isEmpty
  ⟨if h then Iostate.or r.err Iostate.eof else r.err, r.tm, r.rest, h⟩

theorem eofWrap_eof (r : ParseResult α) (h : (eofWrap r).hitEnd = true) :
    (eofWrap r).err.eofbit = true := by
  simp only [eofWrap] at h ⊢
  split <;> simp_all [Iostate.or, Iostate.eof]

theorem eofWrap_tm (r : ParseResult α) : (eofWrap r).tm = r.tm := rfl
theorem eofWrap_rest (r : ParseResult α) : (eofWrap r).rest = r.rest := rfl

/-- A `time_get` whose `do_get` is `dg` and whose other virtuals leave the
input untouched; used to run the `get(fmt, fmtend)` loop over an elementary
`do_get`. -/
def tgOfDoGet (dg : Iostate → Tm → Char → Option Char → List α → ParseResult α) : TimeGet α :=
  { do_date_order := .no_order
    do_get_time := fun e t s => eofWrap (idleParse e t s)
    do_get_date := fun e t s => eofWrap (idleParse e t s)
    do_get_weekday := fun e t s => eofWrap (idleParse e t s)
    do_get_monthname := fun e t s => eofWrap (idleParse e t s)
    do_get_year := fun e t s => eofWrap (idleParse e t s)
    do_get := fun e t fm m s => eofWrap (dg e t fm m s)
    eof_on_end_time := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_date := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_weekday := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_monthname := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_year := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_get := fun _ _ _ _ _ h => eofWrap_eof _ h }

/-! ## [locale.time.get.virtuals]/7–8: weekday and month names -/

/-- The names a `time_get` recognises: for each weekday (Sunday first) and
month (January first) the full name and the abbreviation, and the strings
matched by `%p`. These are locale data ([locale.time.get.byname]); the `"C"`
locale values are `cTimeNames`. -/
structure TimeNames (α : Type) where
  /-- `(full name, abbreviation)` for each weekday, in `tm_wday` order. -/
  weekdays : List (List α × List α)
  /-- `(full name, abbreviation)` for each month, in `tm_mon` order. -/
  months : List (List α × List α)
  /-- The ante meridiem string of `%p`. -/
  am : List α
  /-- The post meridiem string of `%p`. -/
  pm : List α

/-- The `"C"` locale weekday and month names (`"Sunday"`, `"Sun"`, ...,
`"January"`, `"Jan"`, ...) and `"AM"`, `"PM"`. -/
def cTimeNames : TimeNames Char where
  weekdays := [("Sunday".toList, "Sun".toList), ("Monday".toList, "Mon".toList),
    ("Tuesday".toList, "Tue".toList), ("Wednesday".toList, "Wed".toList),
    ("Thursday".toList, "Thu".toList), ("Friday".toList, "Fri".toList),
    ("Saturday".toList, "Sat".toList)]
  months := [("January".toList, "Jan".toList), ("February".toList, "Feb".toList),
    ("March".toList, "Mar".toList), ("April".toList, "Apr".toList),
    ("May".toList, "May".toList), ("June".toList, "Jun".toList),
    ("July".toList, "Jul".toList), ("August".toList, "Aug".toList),
    ("September".toList, "Sep".toList), ("October".toList, "Oct".toList),
    ("November".toList, "Nov".toList), ("December".toList, "Dec".toList)]
  am := "AM".toList
  pm := "PM".toList

theorem cTimeNames_weekdays_length : cTimeNames.weekdays.length = 7 := by decide
theorem cTimeNames_months_length : cTimeNames.months.length = 12 := by decide

/-- How the head of the input matches a name: the number of leading characters
that match, and whether the whole name matched (`complete`), the input ended
before the name did (`incomplete`: more input could complete the match), or a
character differed (`none`). -/
inductive NameMatchState where
  /-- The whole name matched. -/
  | complete
  /-- The input ended before the name did. -/
  | incomplete
  /-- A character differed. -/
  | none
  deriving Repr, DecidableEq

/-- Match the leading characters of `name` against `inp`: the number of
matching leading characters and the state of the match. -/
def nameMatch {α : Type} [BEq α] : List α → List α → Nat × NameMatchState
  | [], _ => (0, .complete)
  | c :: name', d :: inp' =>
    if c == d then let (n, st) := nameMatch name' inp'; (n + 1, st) else (0, .none)
  | _ :: _, [] => (0, .incomplete)

/-- `l` paired with the indices of its elements. -/
def withIndex (l : List β) : List (Nat × β) :=
  match l with
  | [] => []
  | x :: rest => (0, x) :: (withIndex rest).map (fun (i, y) => (i + 1, y))

/-- The first complete match in a list of `(index, matched length, state)`. -/
def firstCompleteMatch : List (Nat × Nat × NameMatchState) → Option (Nat × Nat)
  | [] => none
  | (i, n, .complete) :: _ => some (i, n)
  | _ :: rest => firstCompleteMatch rest

/-- The longest partial match in a list of `(index, matched length, state)`. -/
def longestMatch : List (Nat × Nat × NameMatchState) → Nat
  | [] => 0
  | (_, n, _) :: rest => max n (longestMatch rest)

/-- [locale.time.get.virtuals]/7: match the (perhaps abbreviated) name at the
head of `inp` against `names` (each entry `(full, abbreviated)`), reading
characters until a name is extracted. A full name takes precedence over its
abbreviation. If an abbreviation is followed by characters that can match a
full name, reading continues until the full name matches or fails; the match
also fails when the input ends inside a candidate. Returns `some (index,
characters consumed)` on success and `none` together with the number of
characters examined on failure. -/
def matchName {α : Type} [BEq α] (names : List (List α × List α)) (inp : List α) :
    Option (Nat × Nat) × Nat :=
  let fulls := (withIndex names).map (fun (i, nm) => (i, nameMatch nm.1 inp))
  let abbrs := (withIndex names).map (fun (i, nm) => (i, nameMatch nm.2 inp))
  match firstCompleteMatch fulls with
  | some (i, n) => (some (i, n), n)
  | none =>
    match firstCompleteMatch abbrs with
    | some (i, n) => if longestMatch fulls ≤ n then (some (i, n), n) else (none, longestMatch fulls)
    | none =>
      let m := max (longestMatch fulls) (longestMatch abbrs)
      (none, if m = 0 && !inp.isEmpty then 1 else m)

/-! ## Numeric fields -/

/-- Read a decimal number of one to `maxd` digits from the head of `inp`
(after skipping leading whitespace, as `strptime` does before a numeric field):
the value, the number of characters consumed (whitespace included) and the
rest; `none` when no digit is found. -/
def readNumber {α : Type} [BEq α] (ct : CType α) (maxd : Nat) (inp : List α) :
    Option (Int × Nat × List α) :=
  let skipped : Nat := inp.length - (inp.dropWhile ct.isSpace).length
  let rec go (acc : Int) (n : Nat) : List α → Option (Int × Nat × List α)
    | c :: rest =>
      if n < maxd && ct.isDigit c then
        go (acc * 10 + Int.ofNat ((ct.narrow c '\x00').toNat - '0'.toNat)) (n + 1) rest
      else if n = 0 then none else some (acc, n, c :: rest)
    | [] => if n = 0 then none else some (acc, n, [])
  (go (0 : Int) 0 (inp.dropWhile ct.isSpace)).map (fun (v, n, r) => (v, n + skipped, r))

/-- The characters examined when no digit follows the leading whitespace: the
whitespace, plus the character that is not a digit if there is one. -/
def noFieldExamined {α : Type} (ct : CType α) (inp : List α) : Nat × List α :=
  let rest := inp.dropWhile ct.isSpace
  (inp.length - rest.length + if rest.isEmpty then 0 else 1, rest)

/-- [locale.time.get.virtuals]/7: whether the next character is `x`, compared
case-insensitively ([locale.time.get.members]/11 leaves the means
unspecified; lower-casing both is one such means); returns the rest. -/
def matchChar {α : Type} [BEq α] (ct : CType α) (x : Char) (inp : List α) : Option (List α) :=
  match inp with
  | c :: rest => if sameLetter (ct.narrow c '\x00') x then some rest else none
  | [] => none

/-- The `tm` with `tm_wday` set to `i`. -/
def Tm.setWday (t : Tm) (i : Int) : Tm := { t with wday := i }
/-- The `tm` with `tm_mon` set to `i`. -/
def Tm.setMon (t : Tm) (i : Int) : Tm := { t with mon := i }
/-- The `tm` with `tm_mday` set to `i`. -/
def Tm.setMday (t : Tm) (i : Int) : Tm := { t with mday := i }
/-- The `tm` with `tm_hour` set to `i`. -/
def Tm.setHour (t : Tm) (i : Int) : Tm := { t with hour := i }
/-- The `tm` with `tm_min` set to `i`. -/
def Tm.setMin (t : Tm) (i : Int) : Tm := { t with min := i }
/-- The `tm` with `tm_sec` set to `i`. -/
def Tm.setSec (t : Tm) (i : Int) : Tm := { t with sec := i }
/-- The `tm` with `tm_yday` set to `i`. -/
def Tm.setYday (t : Tm) (i : Int) : Tm := { t with yday := i }
/-- The `tm` with `tm_year` set to `i`. -/
def Tm.setYear (t : Tm) (i : Int) : Tm := { t with year := i }

/-- [locale.time.get.virtuals]/7–8: read the name at `s` against `names`, set
the member through `set` (with the index of the name), and report `failbit`
when no name matches; `eofbit` when `end` was reached while reading. -/
def doGetName {α : Type} [BEq α] (names : List (List α × List α)) (set : Nat → Tm → Tm)
    (e : Iostate) (t : Tm) (inp : List α) : ParseResult α :=
  match (matchName names inp).1 with
  | some (i, n) => parseFinish e (set i t) n (inp.drop n) false
  | none => parseFinish e t (matchName names inp).2 (inp.drop (matchName names inp).2) true

/-- [locale.time.get.virtuals]/3–4: `do_get_time` reads the `tm` members used
by `time_put<>::put` for the format `"%H:%M:%S"`: the hour in the 24-hour
form (`%H`, `00`–`23`), `':'`, the minutes (`00`–`59`), `':'`, the seconds
(`00`–`60`), or until an error or the end of the sequence. Returns `hitEnd`
when the end was reached while reading. -/
def doGetTime {α : Type} [BEq α] (ct : CType α) (e : Iostate) (t : Tm) (inp : List α) :
    ParseResult α :=
  match readNumber ct 2 inp with
  | none => let (k, r) := noFieldExamined ct inp; parseFinish e t k r true
  | some (h, n1, r1) =>
    if h > 23 then parseFinish e t n1 r1 true
    else
      match r1 with
      | c :: r2 =>
        if c != ct.widen ':' then parseFinish e t n1 r1 true
        else
          match readNumber ct 2 r2 with
          | none => let (k, r) := noFieldExamined ct r2; parseFinish e t (n1 + 1 + k) r true
          | some (m, n2, r3) =>
            if m > 59 then parseFinish e t (n1 + 1 + n2) r3 true
            else
              match r3 with
              | c' :: r4 =>
                if c' != ct.widen ':' then parseFinish e t (n1 + 1 + n2) r3 true
                else
                  match readNumber ct 2 r4 with
                  | none => let (k, r) := noFieldExamined ct r4; parseFinish e t (n1 + 1 + n2 + 1 + k) r true
                  | some (sec, n3, r5) =>
                    if sec > 60 then parseFinish e t (n1 + 1 + n2 + 1 + n3) r5 true
                    else
                      parseFinish e (((t.setHour h).setMin m).setSec sec) (n1 + 1 + n2 + 1 + n3) r5 false
              | [] => parseFinish e t (n1 + 1 + n2) r3 true
      | [] => parseFinish e t n1 r1 true

/-- [locale.time.get.virtuals]/6: `do_get_year` reads an unambiguous year
identifier of one to four digits and sets `t->tm_year`; whether two-digit
years are accepted (and their century) is the implementation-defined
`YearPolicy`. -/
def doGetYear {α : Type} [BEq α] (ct : CType α) (yp : YearPolicy) (e : Iostate) (t : Tm)
    (inp : List α) : ParseResult α :=
  match readNumber ct 4 inp with
  | none => let (k, r) := noFieldExamined ct inp; parseFinish e t k r true
  | some (v, n, r) =>
    if yp.twoDigit then parseFinish e (t.setYear (yearFromIdentifier yp v)) n r false
    else if v < 100 then parseFinish e t n r true
    else parseFinish e (t.setYear (yearFromIdentifier yp v)) n r false

/-! ## [locale.time.get.virtuals]/9–13: `do_get` -/

/-- The elementary `strptime` directives the reference `do_get` reads, and the
complex ones it composes from them ([locale.time.get.virtuals]/11). -/
def refSpecs : Char → Bool := fun c =>
  "aAbBcCdeFhHIjMmntprRSTwxyY%".toList.contains c

/-- The `strptime` patterns of the complex conversion specifications in the
reference: `%x` is the date format of `date_order()` (Table
[locale.time.get.dogetdate]), `%X` and `%T` the time (`do_get_time`'s format),
`%R` the hour and minute, `%r` the 12-hour clock with `%p`, `%D` and `%F`
numeric dates, `%c` the full date and time. -/
def complexPattern (dateOrder : Dateorder) : Char → Option (List Char)
  | 'x' => some (doGetDateFormat dateOrder)
  | 'X' | 'T' => some "%H:%M:%S".toList
  | 'R' => some "%H:%M".toList
  | 'r' => some "%I:%M:%S %p".toList
  | 'D' => some "%m/%d/%y".toList
  | 'F' => some "%Y-%m-%d".toList
  | 'c' => some "%a %b %e %H:%M:%S %Y".toList
  | _ => none

/-- `do_get` for an elementary directive: read the field and set the member;
`none` when the field is out of range or not recognised. `%I` reads the hour
in the 12-hour form (`01`–`12`); `%p` then converts it to the 24-hour form
(`12 AM` is hour `0`, `PM` adds `12`). `%n` and `%t` match any whitespace,
including none; `%%` matches `'%`'. -/
def doGetField {α : Type} [BEq α] (ct : CType α) (names : TimeNames α) (yp : YearPolicy)
    (spec : Char) (t : Tm) (inp : List α) : Option (Tm × Nat × List α) :=
  let num (maxd : Nat) (lo hi : Int) (set : Tm → Int → Tm) : Option (Tm × Nat × List α) :=
    match readNumber ct maxd inp with
    | some (v, n, r) => if lo ≤ v && v ≤ hi then some (set t v, n, r) else none
    | none => none
  match spec with
  | 'a' | 'A' =>
    match matchName names.weekdays inp with
    | (some (i, n), _) => some (t.setWday i, n, inp.drop n)
    | _ => none
  | 'b' | 'B' | 'h' =>
    match matchName names.months inp with
    | (some (i, n), _) => some (t.setMon i, n, inp.drop n)
    | _ => none
  | 'd' | 'e' => num 2 1 31 (fun t v => t.setMday v)
  | 'm' => num 2 1 12 (fun t v => t.setMon (v - 1))
  | 'H' => num 2 0 23 (fun t v => t.setHour v)
  | 'I' => num 2 1 12 (fun t v => t.setHour v)
  | 'M' => num 2 0 59 (fun t v => t.setMin v)
  | 'S' => num 2 0 60 (fun t v => t.setSec v)
  | 'j' => num 3 1 366 (fun t v => t.setYday (v - 1))
  | 'C' => num 2 0 99 (fun t v => t.setYear (v * 100 - 1900))
  | 'Y' => num 4 0 9999 (fun t v => t.setYear (v - 1900))
  | 'y' =>
    match readNumber ct 2 inp with
    | some (v, n, r) => if yp.twoDigit then some (t.setYear (yearFromIdentifier yp v), n, r) else none
    | none => none
  | 'w' => num 1 0 6 (fun t v => t.setWday v)
  | 'p' =>
    match matchChar ct 'A' inp, matchChar ct 'P' inp with
    | some r, none =>
      match matchChar ct 'M' r with
      | some r' => some (if t.hour = 12 then t.setHour 0 else t, 2, r')
      | none => none
    | none, some r =>
      match matchChar ct 'M' r with
      | some r' => some (if t.hour < 12 then t.setHour (t.hour + 12) else t, 2, r')
      | none => none
    | _, _ => none
  | '%' =>
    match inp with
    | c :: r => if ct.narrow c '\x00' = '%' then some (t, 1, r) else none
    | [] => none
  | 'n' | 't' =>
    some (t, inp.length - (inp.dropWhile ct.isSpace).length, inp.dropWhile ct.isSpace)
  | _ => none

/-- The number of characters examined when an elementary directive fails:
for a name, the partial match; otherwise the characters read before the
field was found missing. -/
def examinedOnFailure {α : Type} [BEq α] (ct : CType α) (names : TimeNames α) (spec : Char)
    (inp : List α) : Nat :=
  match spec with
  | 'a' | 'A' => (matchName names.weekdays inp).2
  | 'b' | 'B' | 'h' => (matchName names.months inp).2
  | 'n' | 't' => 0
  | '%' => if inp.isEmpty then 0 else 1
  | _ => (noFieldExamined ct inp).1

/-- The rest of the input when an elementary directive fails: after the
characters examined, except for a name, where the unmatched characters stay. -/
def restOnFailure {α : Type} [BEq α] (ct : CType α) (names : TimeNames α) (spec : Char)
    (inp : List α) : List α :=
  match spec with
  | 'a' | 'A' => inp.drop (matchName names.weekdays inp).2
  | 'b' | 'B' | 'h' => inp.drop (matchName names.months inp).2
  | 'n' | 't' | '%' => inp
  | _ => (noFieldExamined ct inp).2

/-- Turn the result of the `get(fmt, fmtend)` loop into a `ParseResult`:
`hitEnd` when the input was exhausted; the loop sets `eofbit` itself when it
stops because `s == end`, and the virtuals it calls set it when they reach
`end`, so `eofbit` is added whenever `hitEnd`. -/
def loopFinish (r : Iostate × Tm × List α × List α) : ParseResult α :=
  let hitEnd := r.2.2.1.isEmpty
  ⟨if hitEnd then Iostate.or r.1 Iostate.eof else r.1, r.2.1, r.2.2.1, hitEnd⟩

theorem loopFinish_eof (r : Iostate × Tm × List α × List α)
    (h : (loopFinish r).hitEnd = true) : (loopFinish r).err.eofbit = true := by
  simp only [loopFinish] at h ⊢
  split <;> simp_all [Iostate.or, Iostate.eof]

theorem loopFinish_tm (r : Iostate × Tm × List α × List α) : (loopFinish r).tm = r.2.1 := rfl

mutual

/-- [locale.time.get.virtuals]/10–13: `do_get(s, end, f, err, t, format, modifier)`
of the reference, with `fuel` bounding the nesting of complex directives. `err`
is set to `goodbit` first. An elementary directive sets its member and reports
`failbit` when the field is not recognised. When `'%' modifier? format` is
not a valid directive (`validSpec` rejects `format`, or `validMod` rejects the
modifier) the function leaves `t` unchanged and sets `failbit`. The modifiers
`E` and `O` select alternative representations; the reference reads the same
fields. A complex directive is parsed by the `get(fmt, fmtend)` loop over the
elementary `do_get`, and, as /11 specifies for conversions that cannot
unambiguously determine some members, reports `eofbit` as well as `failbit`
when that parse fails. -/

def doGetRef {α : Type} [BEq α] (fuel : Nat) (ct : CType α) (names : TimeNames α) (yp : YearPolicy)
    (dateOrder : Dateorder) (validSpec validMod : Char → Bool) (f : IosBase α) :
    Iostate → Tm → Char → Option Char → List α → ParseResult α
  | _, t, format, modifier, inp =>
    let invalid : ParseResult α := parseFinish Iostate.goodbit t 0 inp true
    if fuel = 0 then invalid
    else if !validSpec format then invalid
    else
      match modifier with
      | some m =>
        if !validMod m then invalid
        else doGetRefBody (fuel - 1) ct names yp dateOrder validSpec validMod f t format inp
      | none => doGetRefBody (fuel - 1) ct names yp dateOrder validSpec validMod f t format inp
termination_by fuel
decreasing_by all_goals omega

/-- The body of `doGetRef` once `'%' modifier? format` is a valid directive. -/
def doGetRefBody {α : Type} [BEq α] (fuel : Nat) (ct : CType α) (names : TimeNames α)
    (yp : YearPolicy) (dateOrder : Dateorder) (validSpec validMod : Char → Bool) (f : IosBase α)
    (t : Tm) (format : Char) (inp : List α) : ParseResult α :=
  if fuel = 0 then parseFinish Iostate.goodbit t 0 inp true
  else
    match complexPattern dateOrder format with
    | some p =>
      let tg := tgOfDoGet (doGetRef (fuel - 1) ct names yp dateOrder validSpec validMod f)
      let r := loopFinish (getPattern tg ct validSpec validMod f t (p.map ct.widen) inp)
      let consumed := inp.length - r.rest.length
      parseFinish Iostate.goodbit r.tm consumed r.rest r.err.failbit
    | none =>
      match doGetField ct names yp format t inp with
      | some (t', n, r) => parseFinish Iostate.goodbit t' n r false
      | none =>
        parseFinish Iostate.goodbit t (examinedOnFailure ct names format inp)
          (restOnFailure ct names format inp) true
termination_by fuel
decreasing_by all_goals omega

end

/-! ## The reference facet -/

/-- [locale.time.get.general]/1: the reference `time_get` with the virtuals
above. `do_get_date` parses the format of Table [locale.time.get.dogetdate] for
`dateOrder` through the `get(fmt, fmtend)` loop over the elementary `do_get`
([locale.time.get.virtuals]/1–2); the facet's `do_get` is `doGetRef`. Every
virtual's result passes through `eofWrap`, so [locale.time.get.general]/3 holds. -/
def timeGetRefCore {α : Type} [BEq α] (ct : CType α) (names : TimeNames α) (yp : YearPolicy)
    (dateOrder : Dateorder) (validSpec validMod : Char → Bool) (f : IosBase α) : TimeGet α :=
  let dg : Iostate → Tm → Char → Option Char → List α → ParseResult α :=
    fun e t fm m inp => doGetRef (inp.length + 1) ct names yp dateOrder validSpec validMod f e t fm m inp
  let elem := tgOfDoGet dg
  { do_date_order := dateOrder
    do_get_time := fun e t s => eofWrap (doGetTime ct e t s)
    do_get_date := fun e t s =>
      let r := loopFinish (getPattern elem ct validSpec validMod f t
        ((doGetDateFormat dateOrder).map ct.widen) s)
      eofWrap { r with err := Iostate.or e r.err }
    do_get_weekday := fun e t s => eofWrap (doGetName names.weekdays (fun i t => t.setWday i) e t s)
    do_get_monthname := fun e t s => eofWrap (doGetName names.months (fun i t => t.setMon i) e t s)
    do_get_year := fun e t s => eofWrap (doGetYear ct yp e t s)
    do_get := fun e t fm m s => eofWrap (dg e t fm m s)
    eof_on_end_time := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_date := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_weekday := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_monthname := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_year := fun _ _ _ h => eofWrap_eof _ h
    eof_on_end_get := fun _ _ _ _ _ h => eofWrap_eof _ h }

/-- The reference facet for `"C"` locale names, four-digit years, `mdy`
dates and the directives of `refSpecs` (the `strptime` conversion specifiers
it reads; [locale.time.get.members]/9 takes the valid set as a parameter). -/
def cTimeGet : TimeGet Char :=
  timeGetRefCore ctypeChar cTimeNames { twoDigit := false } .mdy refSpecs posixMods cIosBase

/-- The reference facet accepting two-digit years in the 20th century, with
`dmy` dates. -/
def twoDigitTimeGet : TimeGet Char :=
  timeGetRefCore ctypeChar cTimeNames { twoDigit := true, century := 20 } .dmy refSpecs posixMods
    cIosBase

/-! ## Properties of the reference virtuals -/

/-- [locale.time.get.virtuals]/7–8: when a name matches, the parse succeeds,
sets exactly the member (and leaves every other member as it was), and
returns an iterator pointing immediately beyond the last character of the
name. -/
theorem doGetName_match {α : Type} [BEq α] (names : List (List α × List α))
    (set : Nat → Tm → Tm) (e : Iostate) (t : Tm) (inp : List α) (i n : Nat)
    (h : (matchName names inp).1 = some (i, n)) :
    (doGetName names set e t inp).tm = set i t ∧ (doGetName names set e t inp).rest = inp.drop n ∧
      (doGetName names set e t inp).err.failbit = e.failbit := by
  unfold doGetName
  rw [h]
  refine ⟨rfl, rfl, ?_⟩
  rw [parseFinish_failbit']
  simp

/-- [locale.time.get.virtuals]/7: `do_get_weekday` changes only `tm_wday`. -/
theorem doGetName_weekday_keeps {α : Type} [BEq α] (names : List (List α × List α))
    (e : Iostate) (t : Tm) (inp : List α) (i n : Nat)
    (h : (matchName names inp).1 = some (i, n)) :
    (doGetName names (fun i t => t.setWday i) e t inp).tm.year = t.year ∧
      (doGetName names (fun i t => t.setWday i) e t inp).tm.mon = t.mon := by
  rw [(doGetName_match names (fun i t => t.setWday i) e t inp i n h).1]
  exact ⟨rfl, rfl⟩

/-- [locale.time.get.virtuals]/8: when no name matches, `failbit` is set and
`t` is unchanged. -/
theorem doGetName_nomatch {α : Type} [BEq α] (names : List (List α × List α))
    (set : Nat → Tm → Tm) (e : Iostate) (t : Tm) (inp : List α)
    (h : (matchName names inp).1 = none) :
    (doGetName names set e t inp).err.failbit = true ∧ (doGetName names set e t inp).tm = t := by
  unfold doGetName
  rw [h]
  exact ⟨parseFinish_failbit e t _ _, rfl⟩

/-- [locale.time.get.virtuals]/10: `do_get` starts by evaluating `err = goodbit`:
the incoming `err` has no influence on the result. -/
theorem timeGetRefCore_do_get_ignores_err {α : Type} [BEq α] (ct : CType α) (names : TimeNames α)
    (yp : YearPolicy) (dateOrder : Dateorder) (validSpec validMod : Char → Bool) (f : IosBase α)
    (e e' : Iostate) (t : Tm) (format : Char) (m : Option Char) (inp : List α) :
    (timeGetRefCore ct names yp dateOrder validSpec validMod f).do_get e t format m inp =
      (timeGetRefCore ct names yp dateOrder validSpec validMod f).do_get e' t format m inp := by
  simp only [timeGetRefCore, doGetRef.eq_def]

/-- The common shape of the invalid-directive proofs: after the facet and the
guard `fuel ≠ 0` are unfolded, the result is `eofWrap (parseFinish goodbit t 0 inp true)`. -/
theorem invalid_directive_result (t : Tm) (inp : List α) :
    (eofWrap (parseFinish Iostate.goodbit t (0 : Nat) inp true)).tm = t ∧
      (eofWrap (parseFinish Iostate.goodbit t (0 : Nat) inp true)).err.failbit = true ∧
      (eofWrap (parseFinish Iostate.goodbit t (0 : Nat) inp true)).rest = inp := by
  simp [eofWrap, parseFinish, Iostate.or, Iostate.fail, Iostate.eof]
  split <;> rfl

/-- [locale.time.get.virtuals]/10: when `'%' modifier? format` is not a valid
directive, `do_get` leaves the object unchanged and sets `failbit`. -/
theorem timeGetRefCore_do_get_invalid {α : Type} [BEq α] (ct : CType α) (names : TimeNames α)
    (yp : YearPolicy) (dateOrder : Dateorder) (validSpec validMod : Char → Bool) (f : IosBase α)
    (t : Tm) (format : Char) (inp : List α) (h : ¬validSpec format = true) :
    ((timeGetRefCore ct names yp dateOrder validSpec validMod f).do_get Iostate.goodbit t format none inp).tm = t ∧
      ((timeGetRefCore ct names yp dateOrder validSpec validMod f).do_get Iostate.goodbit t format none inp).err.failbit = true ∧
      ((timeGetRefCore ct names yp dateOrder validSpec validMod f).do_get Iostate.goodbit t format none inp).rest = inp := by
  simp only [timeGetRefCore, h, doGetRef.eq_def]
  have hf : ¬ (inp.length + 1) = 0 := by omega
  simp only [hf, h, ite_true]
  exact invalid_directive_result t inp

/-- [locale.time.get.virtuals]/10: with an invalid modifier, `do_get` leaves
the object unchanged and sets `failbit`. -/
theorem timeGetRefCore_do_get_invalid_mod {α : Type} [BEq α] (ct : CType α) (names : TimeNames α)
    (yp : YearPolicy) (dateOrder : Dateorder) (validSpec validMod : Char → Bool) (f : IosBase α)
    (t : Tm) (format : Char) (m : Char) (inp : List α)
    (h1 : validSpec format = true) (h2 : ¬validMod m = true) :
    ((timeGetRefCore ct names yp dateOrder validSpec validMod f).do_get Iostate.goodbit t format (some m) inp).tm = t ∧
      ((timeGetRefCore ct names yp dateOrder validSpec validMod f).do_get Iostate.goodbit t format (some m) inp).err.failbit = true ∧
      ((timeGetRefCore ct names yp dateOrder validSpec validMod f).do_get Iostate.goodbit t format (some m) inp).rest = inp := by
  simp only [timeGetRefCore, h1, h2, doGetRef.eq_def]
  have hf : ¬ (inp.length + 1) = 0 := by omega
  simp only [hf, h1, h2, ite_true]
  exact invalid_directive_result t inp

/-- [locale.time.get.general]/3: the reference facet sets `eofbit` whenever a
`get` member reaches the end iterator during parsing; this is the facet's
`eof_on_end_*` content, re-stated for `cTimeGet`. -/
theorem cTimeGet_eof_time : ∀ e t s, (cTimeGet.do_get_time e t s).hitEnd = true →
    (cTimeGet.do_get_time e t s).err.eofbit = true := cTimeGet.eof_on_end_time

theorem cTimeGet_eof_date : ∀ e t s, (cTimeGet.do_get_date e t s).hitEnd = true →
    (cTimeGet.do_get_date e t s).err.eofbit = true := cTimeGet.eof_on_end_date

theorem cTimeGet_eof_weekday : ∀ e t s, (cTimeGet.do_get_weekday e t s).hitEnd = true →
    (cTimeGet.do_get_weekday e t s).err.eofbit = true := cTimeGet.eof_on_end_weekday

theorem cTimeGet_eof_monthname : ∀ e t s, (cTimeGet.do_get_monthname e t s).hitEnd = true →
    (cTimeGet.do_get_monthname e t s).err.eofbit = true := cTimeGet.eof_on_end_monthname

theorem cTimeGet_eof_year : ∀ e t s, (cTimeGet.do_get_year e t s).hitEnd = true →
    (cTimeGet.do_get_year e t s).err.eofbit = true := cTimeGet.eof_on_end_year

theorem cTimeGet_eof_get : ∀ e t fm m s, (cTimeGet.do_get e t fm m s).hitEnd = true →
    (cTimeGet.do_get e t fm m s).err.eofbit = true := cTimeGet.eof_on_end_get

/-- [locale.time.get.virtuals]/1: `date_order()` of the reference is the
`dateOrder` it was built with. -/
theorem timeGetRefCore_date_order {α : Type} [BEq α] (ct : CType α) (names : TimeNames α)
    (yp : YearPolicy) (dateOrder : Dateorder) (validSpec validMod : Char → Bool) (f : IosBase α) :
    (timeGetRefCore ct names yp dateOrder validSpec validMod f).date_order = dateOrder := rfl

/-! ## Checks -/

def zeroTm : Tm := {}

-- [locale.time.get.virtuals]/7: full names and abbreviations, Sunday first.
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sunday".toList).tm.wday = 0
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sun".toList).tm.wday = 0
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Monday".toList).tm.wday = 1
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sat".toList).tm.wday = 6
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Saturday".toList).tm.wday = 6

-- An abbreviation followed by characters that cannot continue a full name is accepted.
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sunx".toList).tm.wday = 0
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sunx".toList).rest = "x".toList
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sunx".toList).err = Iostate.goodbit
-- An abbreviation followed by characters that can continue the full name: read on;
-- the input ends inside the name, so the parse fails and `end` was reached.
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sund".toList).err = Iostate.or Iostate.fail Iostate.eof
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sund".toList).rest = ([] : List Char)
-- A partial abbreviation with no complete match fails.
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sa".toList).err = Iostate.or Iostate.fail Iostate.eof
-- A full name consumes exactly the name; the rest is left.
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Tuesday 3".toList).rest = " 3".toList
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Tuesday 3".toList).err = Iostate.goodbit
-- Reaching `end` after reading a character sets `eofbit`.
#guard (cTimeGet.do_get_weekday Iostate.goodbit zeroTm "Sunday".toList).err = Iostate.eof

-- [locale.time.get.virtuals]/8: month names, January first.
#guard (cTimeGet.do_get_monthname Iostate.goodbit zeroTm "January".toList).tm.mon = 0
#guard (cTimeGet.do_get_monthname Iostate.goodbit zeroTm "March".toList).tm.mon = 2
#guard (cTimeGet.do_get_monthname Iostate.goodbit zeroTm "Dec".toList).tm.mon = 11
#guard (cTimeGet.do_get_monthname Iostate.goodbit zeroTm "December".toList).tm.mon = 11
#guard (cTimeGet.do_get_monthname Iostate.goodbit zeroTm "Dec x".toList).rest = " x".toList
#guard (cTimeGet.do_get_monthname Iostate.goodbit zeroTm "Dece".toList).err = Iostate.or Iostate.fail Iostate.eof
#guard (cTimeGet.do_get_monthname Iostate.goodbit zeroTm "May".toList).tm.mon = 4
-- Other members are untouched ([locale.time.get.virtuals]/13: the reference overwrites
-- the members it reads and updates the rest).
#guard (cTimeGet.do_get_monthname Iostate.goodbit { zeroTm with year := 124 } "May".toList).tm.year = 124
#guard (cTimeGet.do_get_weekday Iostate.goodbit { zeroTm with mon := 3 } "Fri".toList).tm.mon = 3

-- [locale.time.get.virtuals]/3: `do_get_time` reads `%H:%M:%S`.
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "12:34:56".toList).tm = { zeroTm with hour := 12, min := 34, sec := 56 }
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "12:34:56".toList).err = Iostate.eof
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "12:34:56 x".toList).rest = " x".toList
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "12:34:56 x".toList).err = Iostate.goodbit
-- One-digit fields are accepted.
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "9:5:0 x".toList).tm = { zeroTm with hour := 9, min := 5, sec := 0 }
-- The hour is in the 24-hour form: 24 is out of range, and nothing is stored.
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "24:00:00".toList).err = Iostate.fail
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "24:00:00".toList).tm = zeroTm
-- A missing separator or field fails.
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "12:34".toList).err = Iostate.or Iostate.fail Iostate.eof
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "12-34-56".toList).err = Iostate.fail
#guard (cTimeGet.do_get_time Iostate.goodbit zeroTm "12:34:61".toList).err = Iostate.or Iostate.fail Iostate.eof

-- [locale.time.get.virtuals]/6: `do_get_year`.
#guard (cTimeGet.do_get_year Iostate.goodbit zeroTm "2024".toList).tm.year = 124
#guard (cTimeGet.do_get_year Iostate.goodbit zeroTm "2024".toList).err = Iostate.eof
#guard (cTimeGet.do_get_year Iostate.goodbit zeroTm "2024 x".toList).rest = " x".toList
-- Two-digit years are not accepted by this policy.
#guard (cTimeGet.do_get_year Iostate.goodbit zeroTm "24".toList).err = Iostate.or Iostate.fail Iostate.eof
#guard (cTimeGet.do_get_year Iostate.goodbit zeroTm "24".toList).tm = zeroTm
-- Under a policy accepting them, in the 20th century.
#guard (twoDigitTimeGet.do_get_year Iostate.goodbit zeroTm "24".toList).tm.year = 124
#guard (twoDigitTimeGet.do_get_year Iostate.goodbit zeroTm "2024".toList).tm.year = 124
#guard (cTimeGet.do_get_year Iostate.goodbit zeroTm "202".toList).tm.year = -1698

-- [locale.time.get.virtuals]/1–2: `do_get_date` with the format of Table
-- [locale.time.get.dogetdate] for `date_order()`; `cTimeGet` has `mdy`.
#guard cTimeGet.date_order = .mdy
#guard (cTimeGet.do_get_date Iostate.goodbit zeroTm "01312024".toList).tm.mon = 0
#guard (cTimeGet.do_get_date Iostate.goodbit zeroTm "01312024".toList).tm.mday = 31
-- `%y` with two digits fails for the four-digit policy, after `%m%d` were read.
#guard (cTimeGet.do_get_date Iostate.goodbit zeroTm "013124".toList).err = Iostate.fail
#guard (cTimeGet.do_get_date Iostate.goodbit zeroTm "013124".toList).rest = "24".toList
-- The `dmy` facet accepting two-digit years reads `"311224"` as 31 December 2024.
#guard (twoDigitTimeGet.do_get_date Iostate.goodbit zeroTm "311224".toList).tm = { zeroTm with mday := 31, mon := 11, year := 124 }
#guard (twoDigitTimeGet.do_get_date Iostate.goodbit zeroTm "311224".toList).err = Iostate.eof
-- A date of the wrong order for the facet fails.
#guard (cTimeGet.do_get_date Iostate.goodbit zeroTm "311224".toList).err = Iostate.fail

-- [locale.time.get.virtuals]/9–13: `do_get`.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'H' none "07".toList).tm.hour = 7
-- Leading whitespace before a numeric field is skipped.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'd' none " 7".toList).tm.mday = 7
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'd' none " 7".toList).rest = ([] : List Char)
-- Out of range: `failbit`, the member unchanged.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'd' none "32".toList).err = Iostate.fail
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'd' none "32".toList).tm = zeroTm
-- `err` is set to `goodbit` first: an incoming `failbit` is not propagated.
#guard (cTimeGet.do_get Iostate.fail zeroTm 'H' none "07".toList).err = Iostate.eof
-- Not a valid directive: `failbit`, `t` unchanged, nothing consumed.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'Q' none "01".toList).err = Iostate.fail
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'Q' none "01".toList).rest = "01".toList
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'Y' (some 'Q') "01".toList).err = Iostate.fail
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'Y' (some 'Q') "01".toList).tm = zeroTm
-- The modifiers `E` and `O` read the same fields.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'Y' (some 'E') "2024".toList).tm.year = 124
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'y' (some 'O') "24".toList).err = Iostate.fail
-- The 12-hour form: `%I` reads `01`–`12` and `%p` converts to the 24-hour form.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'I' none "12".toList).tm.hour = 12
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'I' none "00".toList).err = Iostate.fail
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'p' none "pm".toList).tm.hour = 12
#guard (cTimeGet.do_get Iostate.goodbit { zeroTm with hour := 12 } 'p' none "AM".toList).tm.hour = 0
#guard (cTimeGet.do_get Iostate.goodbit { zeroTm with hour := 3 } 'p' none "PM".toList).tm.hour = 15
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'p' none "am".toList).tm.hour = 0
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'p' none "am".toList).err = Iostate.eof
#guard (cTimeGet.do_get Iostate.goodbit { zeroTm with hour := 12 } 'p' none "pm".toList).tm.hour = 12
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'p' none "xx".toList).err = Iostate.fail
-- The complex directives: `%r` is `"%I:%M:%S %p"`.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'r' none "01:02:03 PM".toList).tm = { zeroTm with hour := 13, min := 2, sec := 3 }
-- `%R` is `"%H:%M"`, `%T`/`%X` the time.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'R' none "01:02".toList).tm = { zeroTm with hour := 1, min := 2 }
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'T' none "01:02:03".toList).tm = { zeroTm with hour := 1, min := 2, sec := 3 }
-- `%F` is `"%Y-%m-%d"`.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'F' none "2024-01-31".toList).tm = { zeroTm with year := 124, mon := 0, mday := 31 }
-- `%x` is the date format of `date_order()`.
#guard (twoDigitTimeGet.do_get Iostate.goodbit zeroTm 'x' none "311224".toList).tm.mday = 31
-- `%c` is `"%a %b %e %H:%M:%S %Y"`.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'c' none "Thu Jan  4 01:02:03 2024".toList).tm =
  { zeroTm with wday := 4, mon := 0, mday := 4, hour := 1, min := 2, sec := 3, year := 124 }
-- A complex conversion that cannot determine its members reports `eofbit` with `failbit`.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'c' none "Thu Jan  4 01:02:03 ".toList).err = Iostate.or Iostate.fail Iostate.eof
-- Weekday and month names through `do_get`.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'a' none "Fri".toList).tm.wday = 5
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'B' none "February".toList).tm.mon = 1
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'b' none "Feb".toList).tm.mon = 1
-- Day of year, weekday number, century.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'j' none " 366 ".toList).tm.yday = 365
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'j' none " 366 ".toList).rest = " ".toList
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'w' none "6".toList).tm.wday = 6
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'C' none "20".toList).tm.year = 100
-- Whitespace directives match any whitespace, including none; `%%` matches `'%'`.
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 'n' none "  x".toList).rest = "x".toList
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 't' none " x".toList).rest = "x".toList
#guard (cTimeGet.do_get Iostate.goodbit zeroTm 't' none "x".toList).rest = "x".toList
#guard (cTimeGet.do_get Iostate.goodbit zeroTm '%' none "%x".toList).rest = "x".toList
#guard (cTimeGet.do_get Iostate.goodbit zeroTm '%' none "x".toList).err = Iostate.fail

-- The `get(fmt, fmtend)` loop over the reference facet: `"%a %d %B %Y"` reads a date.
#guard (getPattern cTimeGet ctypeChar refSpecs posixMods cIosBase zeroTm "%a %d %B %Y".toList
    "Thu 4 January 2024".toList).1 = Iostate.eof
#guard (getPattern cTimeGet ctypeChar refSpecs posixMods cIosBase zeroTm "%a %d %B %Y".toList
    "Thu 4 January 2024".toList).2.1 = { zeroTm with wday := 4, mday := 4, mon := 0, year := 124 }
#guard (getPattern cTimeGet ctypeChar refSpecs posixMods cIosBase zeroTm "%a %d %B %Y".toList
    "Thu 4 January 2024".toList).2.2.1 = ([] : List Char)
-- A literal mismatch fails.
#guard (getPattern cTimeGet ctypeChar refSpecs posixMods cIosBase zeroTm "%a %d %B %Y".toList
    "Thu 4 January, 2024".toList).1 = Iostate.fail
-- A complete parse of `"%d/%m/%y"` with two-digit years.
#guard (getPattern twoDigitTimeGet ctypeChar refSpecs posixMods cIosBase zeroTm "%d/%m/%y".toList
    "31/12/24".toList).2.1 = { zeroTm with mday := 31, mon := 11, year := 124 }

end CppStd.Text.Part02
