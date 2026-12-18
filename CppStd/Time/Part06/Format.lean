import CppStd.Time.Part06.Stream

/-!
# The format string of [time.parse]

The structure of the format string ([time.parse]/15): ordinary characters,
whitespace, and flags `%[E|O][N]spec`; the meaning of every flag of
Table [time.parse.spec] as data; and the "Equivalent to" rows as an expansion.
-/

namespace CppStd.Time.Part06

/-- Whitespace characters of the basic character set ([lex.charset]/6): space,
horizontal tab, new-line, vertical tab, form feed, carriage return. -/
def isSpace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\x0b' || c = '\x0c' || c = '\r'

/-- `[lex.charset]/6`: a decimal digit of the basic character set. -/
def isDigit (c : Char) : Bool := c.isDigit

/-- A decimal digit's value. -/
def digitValue (c : Char) : Nat := c.toNat - '0'.toNat

theorem digitValue_lt (c : Char) (h : isDigit c) : digitValue c < 10 := by
  have h' := (Char.isDigit_iff_toNat).mp (by simpa [isDigit] using h)
  have h9 : ('9' : Char).toNat = ('0' : Char).toNat + 9 := by decide
  simp only [digitValue]; omega

/-- Value of a nonempty digit sequence, first digit most significant. -/
def digitsValue (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + digitValue c) 0

/-! ## Flags -/

/-- [time.parse]/15: "Some flags can be modified by `E` or `O`." -/
inductive Modifier where
  | none
  | E
  | O
  deriving Repr, DecidableEq, Inhabited

/-- How the default width of a flag is determined ([time.parse.spec]). -/
inductive WidthDefault where
  /-- "If `N` is not specified, the default is n". -/
  | fixed (n : Nat)
  /-- `%S`: "the default width is determined by the decimal precision of
  the input" (when the precision is not convertible to seconds). -/
  | fromPrecision
  deriving Repr, DecidableEq

/-- A flag of the format string: `%`, optional modifier, optional width
`N` (a positive decimal integer, [time.parse]/15), and the specifier. -/
structure Flag where
  modifier : Modifier := Modifier.none
  width : Option Nat := none
  spec : Char
  deriving Repr, DecidableEq

/-- Spelling of a flag, e.g. `%Ec`, `%5d`. -/
def Flag.spelling (f : Flag) : List Char :=
  '%' :: (match f.modifier with
    | Modifier.none => []
    | Modifier.E => ['E']
    | Modifier.O => ['O']) ++
    (match f.width with
    | none => []
    | some n => Nat.toDigits 10 n |>.reverse) ++ [f.spec]

/-- The canonical (unmodified, unwidthed) flag of a specifier. -/
def flagOf (c : Char) : Flag := ⟨Modifier.none, none, c⟩

/-- An item of a format string. -/
inductive FormatItem where
  /-- An ordinary character: "parsed unchanged from the stream". -/
  | literal (c : Char)
  /-- A whitespace character of the format string: "matches zero or more
  whitespace characters in the input stream". -/
  | blank (c : Char)
  /-- A flag. -/
  | flag (f : Flag)
  deriving Repr, DecidableEq

/-- What a flag parses: the "Parsed value" column of Table [time.parse.spec].
Rows of the form "Equivalent to ..." are `equivalent`. -/
inductive FlagMeaning where
  /-- `%a`, `%A`: the locale's full or abbreviated case-insensitive weekday name. -/
  | weekdayName
  /-- `%b`, `%B`, `%h`: the locale's full or abbreviated case-insensitive month name. -/
  | monthName
  /-- `%c`, `%Ec`: the locale's (alternative) date and time representation. -/
  | localeDateTime (alt : Bool)
  /-- `%C`, `%EC`: the century as a decimal number (the locale's alternative
  representation of the century for the modified command). -/
  | century (alt : Bool)
  /-- `%d`, `%Od`: the day of the month as a decimal number (locale's
  alternative representation for the modified command). -/
  | dayOfMonth (alt : Bool)
  /-- `%g`: the last two decimal digits of the ISO 8601 week-calendar year. -/
  | isoYear2
  /-- `%G`: the calendar year as a decimal number of the ISO 8601 week calendar. -/
  | isoYear
  /-- `%H`, `%OH`: the hour (24-hour clock) as a decimal number. -/
  | hour24 (alt : Bool)
  /-- `%I`, `%OI`: the hour (12-hour clock) as a decimal number. -/
  | hour12 (alt : Bool)
  /-- `%j`: for a `duration` a decimal number of days; otherwise the day of the
  year, January 1 being 1. -/
  | dayOfYear
  /-- `%m`, `%Om`: the month as a decimal number, January being 1. -/
  | month (alt : Bool)
  /-- `%M`, `%OM`: the minutes as a decimal number. -/
  | minute (alt : Bool)
  /-- `%n`: matches one whitespace character. -/
  | oneSpace
  /-- `%p`: the locale's equivalent of the AM/PM designations. -/
  | amPm
  /-- `%r`: the locale's 12-hour clock time. -/
  | localeTime12
  /-- `%S`, `%OS`: the seconds as a (possibly fractional) decimal number. -/
  | second (alt : Bool)
  /-- `%t`: matches zero or one whitespace characters. -/
  | optionalSpace
  /-- `%u`: the calendar day of week (1–7), Monday being 1. -/
  | isoWeekday
  /-- `%U`, `%OU`: the week number of the year, the first Sunday starting week 01. -/
  | weekSunday (alt : Bool)
  /-- `%V`: the calendar week of year of the ISO 8601 week calendar. -/
  | isoWeek
  /-- `%w`, `%Ow`: the weekday as a decimal number (0–6), Sunday being 0. -/
  | weekdayNum (alt : Bool)
  /-- `%W`, `%OW`: the week number of the year, the first Monday starting week 01. -/
  | weekMonday (alt : Bool)
  /-- `%x`, `%Ex`: the locale's (alternative) date representation. -/
  | localeDate (alt : Bool)
  /-- `%X`, `%EX`: the locale's (alternative) time representation. -/
  | localeTime (alt : Bool)
  /-- `%y`, `%Ey`, `%Oy`: the last two decimal digits of the year. -/
  | year2 (alt : Bool)
  /-- `%Y`, `%EY`: the year as a decimal number. -/
  | year (alt : Bool)
  /-- `%z`, `%Ez`, `%Oz`: the offset from UTC. -/
  | utcOffset (modifier : Modifier)
  /-- `%Z`: the time zone abbreviation or name; a single word. -/
  | tzName
  /-- `%%`: a `%` character is extracted. -/
  | percent
  /-- "Equivalent to ..." rows; the items stand in for the flag, see
  `expandFlag`. -/
  | equivalent (items : List (FormatItem × Bool))
  deriving Repr, DecidableEq

/-- Rows of the form "Equivalent to `...`" of Table [time.parse.spec], keyed
by specifier: the format items the flag stands for. Width and modifier of the
original flag are copied onto the item marked `true` (`%e` "can be modified
like `%d`"; the width of `%F` "is applied to only `%Y`"). -/
def equivItems : Char → List (FormatItem × Bool)
  | 'A' => [(.flag (flagOf 'a'), false)]
  | 'B' => [(.flag (flagOf 'b'), false)]
  | 'h' => [(.flag (flagOf 'b'), false)]
  | 'e' => [(.flag (flagOf 'd'), true)]
  | 'D' => [(.flag (flagOf 'm'), false), (.literal '/', false), (.flag (flagOf 'd'), false),
            (.literal '/', false), (.flag (flagOf 'y'), false)]
  | 'R' => [(.flag (flagOf 'H'), false), (.literal ':', false), (.flag (flagOf 'M'), false)]
  | 'T' => [(.flag (flagOf 'H'), false), (.literal ':', false), (.flag (flagOf 'M'), false),
            (.literal ':', false), (.flag (flagOf 'S'), false)]
  | 'F' => [(.flag (flagOf 'Y'), true), (.literal '-', false), (.flag (flagOf 'm'), false),
            (.literal '-', false), (.flag (flagOf 'd'), false)]
  | _ => []

/-- The specifiers of the "Equivalent to" rows. -/
def equivSpecs : List Char := ['A', 'B', 'h', 'e', 'D', 'R', 'T', 'F']

/-- Whether a flag's row is an "Equivalent to" row. -/
def isEquivFlag (f : Flag) : Bool := equivSpecs.contains f.spec

/-- A flag whose row is not an "Equivalent to" row. -/
def isPrimitiveFlag (f : Flag) : Bool := !(equivSpecs.contains f.spec)

/-- Every flag an "Equivalent to" row stands for is itself primitive, so
expanding once is complete. -/
theorem equivItems_primitive (c : Char) :
    (equivItems c).all (fun (it, _) => match it with
      | .flag g => isPrimitiveFlag g | _ => true) = true := by
  unfold equivItems; split <;> decide

/-- Whether any item of the row takes over the flag's modifier and width. -/
def equivCopies (c : Char) : Bool := (equivItems c).any (fun q => q.2)

/-- One row of Table [time.parse.spec]: specifier, which modifiers are
listed, whether a width `N` can be given, the default width, and the parsed
value. -/
structure Row where
  spec : Char
  /-- The modified command `%E` + spec is listed. -/
  eMod : Bool := false
  /-- The modified command `%O` + spec is listed. -/
  oMod : Bool := false
  /-- "The modified command `%N`spec specifies the maximum number of characters to read." -/
  width : Bool := false
  defaultWidth : WidthDefault := WidthDefault.fixed 0
  meaning : FlagMeaning
  deriving Repr, DecidableEq

/-- Whether a flag with this modifier is listed in the row: the unmodified
command, or `E`/`O` when the row lists that modified command. -/
def Row.acceptsModifier (r : Row) (m : Modifier) : Bool :=
  match m with
  | Modifier.none => true
  | Modifier.E => r.eMod
  | Modifier.O => r.oMod

/-- The "Equivalent to" row for specifier `c`. -/
def equivRow (c : Char) : Row :=
  { spec := c, width := equivCopies c, meaning := .equivalent (equivItems c) }

/-- Table [time.parse.spec], "Meaning of `parse` flags", one row per
flag, in the order of the draft. -/
def table : List Row :=
  [ { spec := 'a', meaning := .weekdayName }
  , equivRow 'A'
  , { spec := 'b', meaning := .monthName }
  , equivRow 'B'
  , { spec := 'c', eMod := true, meaning := .localeDateTime false }
  , { spec := 'C', eMod := true, width := true, defaultWidth := .fixed 2, meaning := .century false }
  , { spec := 'd', oMod := true, width := true, defaultWidth := .fixed 2, meaning := .dayOfMonth false }
  , equivRow 'D'
  , equivRow 'e'
  , equivRow 'F'
  , { spec := 'g', width := true, defaultWidth := .fixed 2, meaning := .isoYear2 }
  , { spec := 'G', width := true, defaultWidth := .fixed 4, meaning := .isoYear }
  , equivRow 'h'
  , { spec := 'H', oMod := true, width := true, defaultWidth := .fixed 2, meaning := .hour24 false }
  , { spec := 'I', oMod := true, width := true, defaultWidth := .fixed 2, meaning := .hour12 false }
  , { spec := 'j', width := true, defaultWidth := .fixed 3, meaning := .dayOfYear }
  , { spec := 'm', oMod := true, width := true, defaultWidth := .fixed 2, meaning := .month false }
  , { spec := 'M', oMod := true, width := true, defaultWidth := .fixed 2, meaning := .minute false }
  , { spec := 'n', meaning := .oneSpace }
  , { spec := 'p', meaning := .amPm }
  , { spec := 'r', meaning := .localeTime12 }
  , equivRow 'R'
  , { spec := 'S', oMod := true, width := true, defaultWidth := .fromPrecision, meaning := .second false }
  , { spec := 't', meaning := .optionalSpace }
  , equivRow 'T'
  , { spec := 'u', width := true, defaultWidth := .fixed 1, meaning := .isoWeekday }
  , { spec := 'U', oMod := true, width := true, defaultWidth := .fixed 2, meaning := .weekSunday false }
  , { spec := 'V', width := true, defaultWidth := .fixed 2, meaning := .isoWeek }
  , { spec := 'w', oMod := true, width := true, defaultWidth := .fixed 1, meaning := .weekdayNum false }
  , { spec := 'W', oMod := true, width := true, defaultWidth := .fixed 2, meaning := .weekMonday false }
  , { spec := 'x', eMod := true, meaning := .localeDate false }
  , { spec := 'X', eMod := true, meaning := .localeTime false }
  , { spec := 'y', eMod := true, oMod := true, width := true, defaultWidth := .fixed 2, meaning := .year2 false }
  , { spec := 'Y', eMod := true, width := true, defaultWidth := .fixed 4, meaning := .year false }
  , { spec := 'z', eMod := true, oMod := true, meaning := .utcOffset .none }
  , { spec := 'Z', meaning := .tzName }
  , { spec := '%', meaning := .percent } ]

/-- Lookup of a flag in Table [time.parse.spec]: `some row` when the flag is
"represented in" the table (specifier listed, modifier listed, width only
where the row allows `N`). -/
def lookupFlag (f : Flag) : Option Row :=
  (table.filter (fun r => r.spec == f.spec && r.acceptsModifier f.modifier
    && (f.width.isNone || r.width))).head?

/-- The row of a specifier, ignoring modifiers and width. -/
def rowOfSpec (c : Char) : Option Row := (table.filter (fun r => r.spec == c)).head?

theorem equivItems_ne_nil (c : Char) (h : equivSpecs.contains c = true) : equivItems c ≠ [] := by
  simp only [equivSpecs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  <;> try simp [equivItems]
  exact h.elim

/-- The items a flag stands for: for an "Equivalent to" row, the row's items
with modifier and width transferred to the item marked `true`; otherwise the
flag itself. -/
def expandFlag (f : Flag) : List FormatItem :=
  if isEquivFlag f then
    (equivItems f.spec).map (fun (it, copy) =>
      match it, copy with
      | .flag g, true => .flag ⟨f.modifier, f.width, g.spec⟩
      | it, _ => it)
  else [.flag f]

/-- A primitive flag stands for itself. -/
theorem expandFlag_primitiveFlag (f : Flag) (h : isPrimitiveFlag f = true) : expandFlag f = [.flag f] := by
  have h' : equivSpecs.contains f.spec = false := by simpa [isPrimitiveFlag, Bool.not_eq_true'] using h
  unfold expandFlag
  split
  · next he =>
    rw [show isEquivFlag f = equivSpecs.contains f.spec from rfl, h'] at he
    exact absurd he (by simp)
  · rfl

/-- The expansion of a format string: each flag is replaced by what it
stands for; literals and whitespace stand for themselves. -/
def expandItem : FormatItem → List FormatItem
  | .flag f => expandFlag f
  | it => [it]

/-- Expansion produces only primitive flags (or literals). -/
theorem expandFlag_primitive (f : Flag) :
    (expandFlag f).all (fun it => match it with | .flag g => isPrimitiveFlag g | _ => true) := by
  unfold expandFlag
  split
  · have h := equivItems_primitive f.spec
    simp only [List.all_eq_true, List.mem_map] at h ⊢
    intro a ha
    obtain ⟨⟨it, copy⟩, hp, heq⟩ := ha
    rw [← heq]
    rcases it with _ | _ | g
    · rfl
    · rfl
    · rcases copy with _ | _
      · exact h _ hp
      · exact h _ hp
  · next h => simpa [isPrimitiveFlag, isEquivFlag] using h

theorem expandItem_primitive (it : FormatItem) :
    (expandItem it).all (fun it => match it with | .flag g => isPrimitiveFlag g | _ => true) := by
  rcases it with _ | _ | g
  · rfl
  · rfl
  · exact expandFlag_primitive _

/-- A list every element of which is a primitive flag or a literal is
unchanged by expansion. -/
theorem flatMap_expandItem (l : List FormatItem)
    (h : ∀ x ∈ l, (match x with | .flag g => isPrimitiveFlag g | _ => true) = true) :
    l.flatMap expandItem = l := by
  induction l with
  | nil => rfl
  | cons it items ih =>
    show expandItem it ++ items.flatMap expandItem = it :: items
    have hi : expandItem it = [it] := by
      rcases it with _ | _ | g
      · rfl
      · rfl
      · exact expandFlag_primitiveFlag _ (h _ (List.mem_cons_self ..))
    rw [hi, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- Expanding again changes nothing: the result contains only primitive
flags, which stand for themselves. -/
theorem expandItem_idem (it : FormatItem) : (expandItem it).flatMap expandItem = expandItem it :=
  flatMap_expandItem _ (by simpa using expandItem_primitive it)

/-- Expanding a list of items gives every item's expansion. -/
def expandItems (xs : List FormatItem) : List FormatItem := xs.flatMap expandItem

theorem expandItems_idem (xs : List FormatItem) : expandItems (expandItems xs) = expandItems xs := by
  induction xs with
  | nil => rfl
  | cons it items ih =>
    show (expandItem it ++ items.flatMap expandItem).flatMap expandItem = expandItem it ++ items.flatMap expandItem
    have ih' : (items.flatMap expandItem).flatMap expandItem = items.flatMap expandItem := ih
    rw [List.flatMap_append, expandItem_idem, ih']

/-- The table's rows, keyed by specifier, in the order of the draft: every
flag of Table [time.parse.spec] has exactly one row. -/
theorem table_specs :
    table.map (fun r => r.spec) = ['a', 'A', 'b', 'B', 'c', 'C', 'd', 'D', 'e', 'F', 'g', 'G', 'h',
      'H', 'I', 'j', 'm', 'M', 'n', 'p', 'r', 'R', 'S', 't', 'T', 'u', 'U', 'V', 'w', 'W', 'x', 'X',
      'y', 'Y', 'z', 'Z', '%'] := rfl

/-- The specifiers of the table are pairwise distinct, so `rowOfSpec` finds
exactly the draft's row. -/
theorem table_nodup : table.map (fun r => r.spec) |>.Pairwise (· ≠ ·) := by
  simp [table_specs]

-- Examples ([time.parse.spec]): the equivalences as spelled format strings.Examples ([time.parse.spec]): the equivalences as spelled format strings.
#guard expandFlag (flagOf 'D') = [.flag (flagOf 'm'), .literal '/', .flag (flagOf 'd'), .literal '/', .flag (flagOf 'y')]
#guard expandFlag (flagOf 'F') = [.flag (flagOf 'Y'), .literal '-', .flag (flagOf 'm'), .literal '-', .flag (flagOf 'd')]
#guard expandFlag ⟨.none, some 3, 'F'⟩ = [.flag ⟨.none, some 3, 'Y'⟩, .literal '-', .flag (flagOf 'm'), .literal '-', .flag (flagOf 'd')]
#guard expandFlag ⟨.O, none, 'e'⟩ = [.flag ⟨.O, none, 'd'⟩]
#guard expandFlag (flagOf 'T') = [.flag (flagOf 'H'), .literal ':', .flag (flagOf 'M'), .literal ':', .flag (flagOf 'S')]
#guard expandFlag (flagOf 'h') = [.flag (flagOf 'b')]
#guard expandFlag (flagOf 'd') = [.flag (flagOf 'd')]
#guard lookupFlag ⟨.E, none, 'c'⟩ = some { spec := 'c', eMod := true, meaning := .localeDateTime false }
#guard (lookupFlag ⟨.E, none, 'a'⟩).isNone
#guard (lookupFlag ⟨.none, some 2, 'a'⟩).isNone
#guard (lookupFlag ⟨.none, some 2, 'S'⟩).isSome
#guard Flag.spelling ⟨.E, some 3, 'C'⟩ = "%E3C".toList
#guard Flag.spelling (flagOf '%') = "%%".toList

/-! ## Parsing the format string -/

/-- The longest prefix of digits of a list, with the rest. -/
def takeDigits : List Char → List Char × List Char
  | c :: cs => if isDigit c then let (ds, rest) := takeDigits cs; (c :: ds, rest) else ([], c :: cs)
  | [] => ([], [])

theorem takeDigits_snd_le (cs : List Char) : (takeDigits cs).2.length ≤ cs.length := by
  induction cs with
  | nil => simp [takeDigits]
  | cons c cs ih =>
    by_cases h : isDigit c = true
    · simp only [takeDigits, h, ite_true, List.length_cons]; omega
    · simp only [takeDigits, h]; exact Nat.le_refl _

/-- After the optional `E`/`O` modifier: the optional width (a positive
decimal integer) and the specifier. Fails when the format string ends inside
a flag or the width is not positive. -/
def parseFlagRest (m : Modifier) (cs : List Char) : Option (Flag × List Char) :=
  if (takeDigits cs).1 != [] && digitsValue (takeDigits cs).1 == 0 then none
  else
    match (takeDigits cs).2 with
    | spec :: rest =>
      some (⟨m, if (takeDigits cs).1 == [] then none else some (digitsValue (takeDigits cs).1), spec⟩, rest)
    | [] => none

theorem parseFlagRest_lt {m : Modifier} {cs : List Char} {f : Flag} {rest : List Char}
    (h : parseFlagRest m cs = some (f, rest)) : rest.length < cs.length := by
  simp only [parseFlagRest] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · rename_i _ rest spec _ heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, hrest⟩ := h
      subst hrest
      have hlt := takeDigits_snd_le cs
      rw [heq] at hlt
      simp only [List.length_cons] at hlt
      omega
    · exact absurd h (by simp)
/-- [time.parse]/15: "Some flags can be modified by `E` or `O`" and "Some
flags can be modified by a width parameter given as a positive decimal
integer". Parses what follows a `%`: optional modifier, optional width,
then the specifier. -/
def parseFlag : List Char → Option (Flag × List Char)
  | 'E' :: rest => parseFlagRest .E rest
  | 'O' :: rest => parseFlagRest .O rest
  | cs => parseFlagRest .none cs

theorem parseFlag_lt {cs : List Char} {f : Flag} {rest : List Char}
    (h : parseFlag cs = some (f, rest)) : rest.length < cs.length := by
  rcases cs with _ | ⟨c, cs'⟩
  · simp only [parseFlag] at h
    exact parseFlagRest_lt h
  · by_cases hE : c = 'E'
    · subst hE
      rw [show parseFlag ('E' :: cs') = parseFlagRest .E cs' from rfl] at h
      have := parseFlagRest_lt h
      simp only [List.length_cons]; omega
    · by_cases hO : c = 'O'
      · subst hO
        rw [show parseFlag ('O' :: cs') = parseFlagRest .O cs' from rfl] at h
        have := parseFlagRest_lt h
        simp only [List.length_cons]; omega
      · simp only [parseFlag] at h
        split at h
        · rename_i he; injection he with h1 _; exact absurd h1 hE
        · rename_i he; injection he with h1 _; exact absurd h1 hO
        · exact parseFlagRest_lt h

/-- After a modifier (or directly), a specifier that is not a digit parses
as a flag without width. -/
theorem parseFlagRest_single (m : Modifier) {c : Char} (hd : ¬ isDigit c = true) :
    parseFlagRest m [c] = some (⟨m, none, c⟩, []) := by
  simp only [parseFlagRest, takeDigits, hd, digitsValue]
  simp

/-- A specifier that is not a digit and not `E`/`O` parses as an unmodified
flag without width. -/
theorem parseFlag_single {c : Char} (hd : ¬ isDigit c = true) (hE : c ≠ 'E') (hO : c ≠ 'O') :
    parseFlag [c] = some (flagOf c, []) := by
  unfold parseFlag
  split
  · rename_i he; injection he with h1 _; exact absurd h1 hE
  · rename_i he; injection he with h1 _; exact absurd h1 hO
  · exact parseFlagRest_single _ hd

mutual
/-- One step of format-string parsing after a `%`: the flag and the rest. -/
def parseFlagStep (n : Nat) (cs : List Char) : Option (List FormatItem) :=
  match parseFlag cs with
  | some (f, rest) => (parseFormatFuel n rest).map (FormatItem.flag f :: ·)
  | none => none

/-- One step of format-string parsing at an ordinary or whitespace character. -/
def parseCharStep (n : Nat) (c : Char) (cs : List Char) : Option (List FormatItem) :=
  (parseFormatFuel n cs).map ((if isSpace c then FormatItem.blank c else FormatItem.literal c) :: ·)

/-- [time.parse]/15: the format string consists of ordinary characters,
whitespace, and flags each beginning with `%`. `parseFormatFuel n cs` parses
`cs` with at most `n` character steps; `n = cs.length` always suffices since
each step consumes at least one character. -/
def parseFormatFuel : Nat → List Char → Option (List FormatItem)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | n + 1, c :: cs =>
    if c = '%' then parseFlagStep n cs else parseCharStep n c cs
end

theorem parseFormatFuel_perc (n : Nat) (cs : List Char) :
    parseFormatFuel (n + 1) ('%' :: cs) = parseFlagStep n cs := by
  simp only [parseFormatFuel, ite_true]

theorem parseFormatFuel_char (n : Nat) {c : Char} (cs : List Char) (h : c ≠ '%') :
    parseFormatFuel (n + 1) (c :: cs) = parseCharStep n c cs := by
  simp only [parseFormatFuel, h, ite_false]

theorem parseFormatFuel_lt : ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
    parseFormatFuel n cs = parseFormatFuel cs.length cs
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (by simp)
  | Nat.succ n, [], _ => by simp only [parseFormatFuel, List.length_nil]
  | Nat.succ n, c :: cs, h => by
    have hlt : cs.length ≤ n := by simp only [List.length_cons] at h; omega
    simp only [List.length_cons]
    by_cases hp : c = '%'
    · subst hp
      rw [parseFormatFuel_perc, parseFormatFuel_perc]
      simp only [parseFlagStep]
      split
      · rename_i f rest hf
        have hlt' := parseFlag_lt hf
        rw [parseFormatFuel_lt n rest (by omega), parseFormatFuel_lt cs.length rest (by omega)]
      · rfl
    · rw [parseFormatFuel_char _ _ hp, parseFormatFuel_char _ _ hp]
      simp only [parseCharStep]
      rw [parseFormatFuel_lt n cs hlt]

/-- [time.parse]/15: the format string consists of ordinary characters,
whitespace, and flags each beginning with `%`. -/
def parseFormat (cs : List Char) : Option (List FormatItem) := parseFormatFuel cs.length cs

theorem parseFormat_nil : parseFormat [] = some [] := by simp [parseFormat, parseFormatFuel]

theorem parseFormat_cons_flag {cs : List Char} :
    parseFormat ('%' :: cs) = match parseFlag cs with
      | some (f, rest) => (parseFormat rest).map (FormatItem.flag f :: ·)
      | none => none := by
  rw [show parseFormat ('%' :: cs) = parseFormatFuel (cs.length + 1) ('%' :: cs) from rfl,
    parseFormatFuel_perc]
  simp only [parseFlagStep]
  split
  · rename_i f rest hf
    have hlt := parseFlag_lt hf
    rw [parseFormatFuel_lt cs.length rest (by omega)]
    rfl
  · rfl

theorem parseFormat_cons_char {c : Char} {cs : List Char} (h : c ≠ '%') :
    parseFormat (c :: cs) = (parseFormat cs).map ((if isSpace c then FormatItem.blank c else FormatItem.literal c) :: ·) := by
  rw [show parseFormat (c :: cs) = parseFormatFuel (cs.length + 1) (c :: cs) from rfl,
    parseFormatFuel_char _ _ h]
  simp only [parseFormat, parseCharStep]

/-- An unmodified flag parses back from its spelling. -/
theorem parseFormat_flagOf {c : Char} (hd : ¬ isDigit c = true) (hE : c ≠ 'E') (hO : c ≠ 'O') :
    parseFormat ('%' :: [c]) = some [FormatItem.flag (flagOf c)] := by
  simp only [parseFormat_cons_flag, parseFlag_single hd hE hO, parseFormat_nil, Option.map_some]

/-- Every flag of Table [time.parse.spec] is a specifier that is neither a
digit nor `E`/`O`. -/
theorem table_specs_not_special :
    table.all (fun r => ¬ isDigit r.spec = true ∧ r.spec ≠ 'E' ∧ r.spec ≠ 'O') = true := by
  decide

/-- The spelling of a flag without width parses back to that flag. -/
theorem parseFormat_spelling (f : Flag) (h : f.width = none) (hd : ¬ isDigit f.spec = true)
    (hE : f.spec ≠ 'E') (hO : f.spec ≠ 'O') :
    parseFormat (Flag.spelling f) = some [FormatItem.flag f] := by
  rcases f with ⟨m, w, s⟩
  subst h
  simp only [Flag.spelling]
  cases m with
  | none =>
    dsimp only
    simp only [List.singleton_append]
    simp only [parseFormat_cons_flag, parseFlag_single hd hE hO, parseFormat_nil, Option.map_some]
    rfl
  | E =>
    simp only [List.cons_append, List.nil_append]
    rw [parseFormat_cons_flag]
    rw [show parseFlag ['E', s] = parseFlagRest .E [s] from rfl, parseFlagRest_single _ hd]
    simp only [parseFormat_nil, Option.map_some]
  | O =>
    simp only [List.cons_append, List.nil_append]
    rw [parseFormat_cons_flag]
    rw [show parseFlag ['O', s] = parseFlagRest .O [s] from rfl, parseFlagRest_single _ hd]
    simp only [parseFormat_nil, Option.map_some]

-- Examples ([time.parse]/15)
#guard parseFormat "%Y-%m-%d %H:%M:%S".toList = some
  [.flag (flagOf 'Y'), .literal '-', .flag (flagOf 'm'), .literal '-', .flag (flagOf 'd'),
   .blank ' ', .flag (flagOf 'H'), .literal ':', .flag (flagOf 'M'), .literal ':', .flag (flagOf 'S')]
#guard parseFormat "%3C %y".toList = some [.flag ⟨.none, some 3, 'C'⟩, .blank ' ', .flag (flagOf 'y')]
#guard parseFormat "%Ec".toList = some [.flag ⟨.E, none, 'c'⟩]
#guard parseFormat "%%".toList = some [.flag (flagOf '%')]
#guard parseFormat "%".toList = none
#guard parseFormat "%0d".toList = none
#guard parseFormat "%5".toList = none
#guard parseFormat "a%".toList = none
#guard parseFormat "".toList = some []
#guard parseFormat "abc\n".toList = some [.literal 'a', .literal 'b', .literal 'c', .blank '\n']

end CppStd.Time.Part06
