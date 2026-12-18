import CppStd.Time.Part04.Hms

/-!
# [time.hms.nonmembers]/2: the output of `operator<<`

The example prints `-01:08:03.007`, `01:08:03.007`, `18:15:45.123` and
`18:15:45` for `-4083007ms`, `4083007ms`, `65745123ms` and `65745s`. `Hms.toString`
gives only `hh:mm:ss`; the fractional second is the `%S` conversion of
`hh_mm_ss` whose precision is finer than seconds ([time.clock.fmt] `%S`:
"a decimal floating-point number with a fixed format and a precision matching
that of the input", [time.clock.fmt] `%T` = `%H:%M:%S`).
-/

namespace CppStd.Time.Part04

namespace Hms

/-- [time.clock.fmt] `%S` for a subsecond duration `r` whose precision is
`10^-w` seconds (`fractional_width` = `w`): the fractional part of `r` in
seconds, `10^w * count * num / den mod 10^w`, written with exactly `w`
digits. -/
def fractionalDigits (w : Nat) (r : Duration) : String :=
  let n := (10 ^ w * r.count.toNat * r.num / r.den) % 10 ^ w
  let digits := ToString.toString n
  if w = 0 then "" else String.ofList (List.replicate (w - digits.length) '0') ++ digits

/-- [time.hms.nonmembers]/2 with [time.clock.fmt] `%T`, `%S`: the text of a
`hh_mm_ss<Duration>` with `fractional_width` `w`: `Hms.toString` (the sign,
`hours:minutes:seconds`) followed by `.` and `fractionalDigits` whenever
`subseconds()` is not a zero duration; nothing is appended for a whole
number of seconds. -/
def toStringFrac (w : Nat) (x : Hms) : String :=
  x.toString ++
    (if decide (x.ss.count * x.ss.num ≠ 0) then "." ++ fractionalDigits w x.ss else "")

/-- [time.hms.nonmembers]/1, /2: `format(os.getloc(), "{:L%T}", hms)`: the
`{:L}` formatting of a `hh_mm_ss<Duration>` with `fractional_width` `w` is
the locale's `%T` formatting applied to the text of `hms`. -/
def format (loc : FormatEnv) (w : Nat) (x : Hms) : String := loc.hms (toStringFrac w x)

/-- [time.hms.nonmembers]/1, /2: `os << hms` for a `hh_mm_ss<Duration>` with
`fractional_width` `w`. -/
def streamFrac (os : Ostream) (w : Nat) (x : Hms) : Ostream :=
  os.insertFormat streamFmt [format os.loc w x]

theorem streamFrac_eq (os : Ostream) (w : Nat) (x : Hms) :
    streamFrac os w x = os.insertStr (os.loc.hms (toStringFrac w x)) := by
  simp [streamFrac, streamFmt, format, Ostream.insertFormat_one]

/-- The "C" locale ([time.hms.nonmembers]/2: "assuming the "C" locale"):
no conversion depends on the locale; each `%L` formatting is the identity on
the text produced for the type. -/
def cLocale : FormatEnv := ⟨fun _ => "", fun _ => "", fun _ => "", fun _ => "", fun _ => "", id⟩

theorem format_cLocale (w : Nat) (x : Hms) : format cLocale w x = toStringFrac w x := rfl

/-- [time.clock.fmt] `%S`: a whole number of seconds has no fractional part,
so the `%T` text is exactly `hh:mm:ss`. -/
theorem toStringFrac_of_zero_subseconds (w : Nat) (x : Hms) (h : x.ss.count * x.ss.num = 0) :
    toStringFrac w x = x.toString := by
  simp [toStringFrac, h]

/-- [time.format]/5: the result of formatting an `hh_mm_ss` `h` with
`h.is_negative()` is the output for the corresponding positive value with a
`-` placed before the replacement of the initial conversion specifier. -/
theorem toStringFrac_isNeg (w : Nat) (h : Duration) (m : Duration) (s : Duration)
    (ss : Duration) :
    toStringFrac w ⟨true, h, m, s, ss⟩ = "-" ++ toStringFrac w ⟨false, h, m, s, ss⟩ := by
  have ht : toString ⟨true, h, m, s, ss⟩ = "-" ++ toString ⟨false, h, m, s, ss⟩ := rfl
  simp only [toStringFrac, ht, String.append_assoc]

/-- The text of a `hh_mm_ss` is never empty, so the insertion through
`operator<<` appends the `%T` text to the stream's output. -/
theorem streamFrac_out (os : Ostream) (w : Nat) (x : Hms) :
    (streamFrac os w x).out = os.out ++ os.loc.hms (toStringFrac w x) := by
  simp [streamFrac_eq, Ostream.insertStr]

/-- The insertion through `operator<<` leaves `failbit` unchanged unless the
locale's `%T` formatting produced no character ([ostream.inserters.character]). -/
theorem streamFrac_failbit (os : Ostream) (w : Nat) (x : Hms)
    (h : os.loc.hms (toStringFrac w x) ≠ "") :
    (streamFrac os w x).failbit = os.failbit := by
  rw [streamFrac_eq, Ostream.insertStr]
  simp [h]

/-! ### The example ([time.hms.nonmembers]/2) -/

/-- The `fractional_width` of `milliseconds` ([time.hms.width]): 3. -/
example : fractionalWidth ⟨0, 1, 1000⟩ = 3 := by decide

/-- The `fractional_width` of `seconds` ([time.hms.width]): 0. -/
example : fractionalWidth ⟨0, 1, 1⟩ = 0 := by decide

/- `hh_mm_ss hms{ms}; cout << hms << '\n';` for `-4083007ms` prints
`-01:08:03.007`, for `4083007ms` prints `01:08:03.007`, for `65745123ms`
prints `18:15:45.123`; `cout << hh_mm_ss{65745s}` prints `18:15:45`
(assuming the "C" locale). -/
#guard format cLocale (fractionalWidth ⟨0, 1, 1000⟩) (make false ⟨-4083007, 1, 1000⟩) = "-01:08:03.007"
#guard format cLocale (fractionalWidth ⟨0, 1, 1000⟩) (make false ⟨4083007, 1, 1000⟩) = "01:08:03.007"
#guard format cLocale (fractionalWidth ⟨0, 1, 1000⟩) (make false ⟨65745123, 1, 1000⟩) = "18:15:45.123"
#guard format cLocale (fractionalWidth ⟨0, 1, 1⟩) (make false ⟨65745, 1, 1⟩) = "18:15:45"
#guard (make false ⟨-4083007, 1, 1000⟩).toStringFrac 3 = "-01:08:03.007"
#guard fractionalDigits 3 ⟨7, 1, 1000⟩ = "007"
#guard fractionalDigits 3 ⟨123, 1, 1000⟩ = "123"
#guard fractionalDigits 0 ⟨0, 1, 1⟩ = ""
#guard toStringFrac 0 (make false ⟨65745, 1, 1⟩) = (make false ⟨65745, 1, 1⟩).toString
#guard toStringFrac 0 ofZero = "00:00:00"

/- The stream output of the example's loop: each line is the `%T` text of
`hms`. -/
#guard (streamFrac { loc := cLocale } 3 (make false ⟨65745123, 1, 1000⟩)).out = "18:15:45.123"
#guard (streamFrac { loc := cLocale } 3 (make false ⟨65745123, 1, 1000⟩)).failbit = false

end Hms

end CppStd.Time.Part04
