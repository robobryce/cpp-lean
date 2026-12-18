import CppStd.Text.Part02.Basic
import CppStd.Text.Part02.Numpunct
import CppStd.Text.Part02.NumGet
import CppStd.Text.Part02.NumPut
import CppStd.Text.Part02.Collate
import CppStd.Text.Part02.Time
import CppStd.Text.Part02.Money
import CppStd.Text.Part02.Messages
import CppStd.Text.Part02.Iostream
import CppStd.Text.Part02.TimeGetRef

/-!
# [category.numeric], [category.collate], [category.time], [category.monetary],
# [category.messages]: the locale categories of the `<locale>` header
(lines 2392–4907 of the working draft).

The subclauses are formalized in the helper modules `CppStd.Text.Part02.*`:
`Basic` (shared vocabulary: `Iostate`, `Fmtflags`, `CType`, digit grouping,
`money_base`), `Numpunct`, `NumGet`, `NumPut`, `Collate`, `Time`, `Money`,
`Messages`, `Iostream` (the standard extractors and inserters of
[category.numeric.general]/3 as delegations to the facets) and `TimeGetRef`
(executable reference virtuals of `time_get`, [locale.time.get.virtuals]).
This module re-exports them; the checks below run the reference
`num_put`/`num_get`, `money_put`/`money_get`, `time_get` and `messages` on the
examples of the draft.
-/

namespace CppStd.Text.Part02

/-! ## Round trips between the facets -/

/-- [locale.money.put.virtuals] → [locale.money.get.virtuals]: for the common
United States locale of [locale.money.get.virtuals]/1, reading back what
`money_put` wrote for `units` yields the same `units` (`showbase` set on both
sides). -/
def moneyRoundTrip (u : Int) : Int :=
  (usMoneyGet.get_units (usMoneyPut.put_units [] false usIosBase ' ' u).1 false usIosBase
    Iostate.goodbit 0).2.1

#guard moneyRoundTrip 0 = 0
#guard moneyRoundTrip 1 = 1
#guard moneyRoundTrip 99 = 99
#guard moneyRoundTrip 100 = 100
#guard moneyRoundTrip 105623 = 105623
#guard moneyRoundTrip (-105623) = -105623
#guard moneyRoundTrip 12345678901 = 12345678901

/-- [facet.num.put.virtuals] → [facet.num.get.virtuals]: reading back what
`num_put` wrote for a `long` in the `"C"` locale yields the same value. -/
def numRoundTrip (v : Int) : Int :=
  (cNumGet.getInt cIosBase Iostate.goodbit .longLong (cNumPut.put [] cIosBase ' ' (.longLong v)).out).value

#guard numRoundTrip 0 = 0
#guard numRoundTrip (-42) = -42
#guard numRoundTrip 123456789012 = 123456789012

/-- [category.numeric.general]/3: `out << v` followed by `in >> n` round-trips
a `long long` through the iostream inserters and extractors, which delegate to
`num_put` and `num_get` of the stream's locale. -/
def ioRoundTrip (v : Int) : Int :=
  (extractNum cNumGet cIosBase (istreamOf (insertNum cNumPut cIosBase cOstream ' ' (.longLong v)).1.out)
    .longLong).1.value

#guard ioRoundTrip 0 = 0
#guard ioRoundTrip (-42) = -42
#guard ioRoundTrip 123456789012 = 123456789012
#guard (insertNum cNumPut cIosBase cOstream ' ' (.longLong (-7))).2.rdstate = Iostate.goodbit

/- [locale.time.get.general]/2: each `get` member parses a format produced by
the corresponding specifier of `time_put`; reading `"Thu 4 January 2024"` with
`"%a %d %B %Y"` recovers the fields. -/
#guard (cTimeGet.get_pattern ctypeChar refSpecs posixMods cIosBase zeroTm "%a %d %B %Y".toList
    "Thu 4 January 2024".toList).2.1 = { zeroTm with wday := 4, mday := 4, mon := 0, year := 124 }

/-- A `time_put` writing four digits for `%Y` and two for the other fields. -/
def demoTimePutDigits : TimePut Char :=
  ⟨fun _ _ _ format _ out => out ++ List.replicate (demoLen format) '0'⟩

/- [locale.time.put.virtuals] → [locale.time.get.virtuals]: the `time_get` loop
consumes everything a `time_put` produced for the same pattern. -/
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y-%m-%d".toList
    (putPattern demoTimePutDigits ctypeChar posixStrftime cIosBase ' ' default [] "%Y-%m-%d".toList)).2.2.1 = []
#guard (getPattern demoTimeGet ctypeChar posixSpecs posixMods cIosBase default "%Y-%m-%d".toList
    (putPattern demoTimePutDigits ctypeChar posixStrftime cIosBase ' ' default [] "%Y-%m-%d".toList)).1 = Iostate.goodbit

end CppStd.Text.Part02
