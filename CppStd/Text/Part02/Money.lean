import CppStd.Text.Part02.Time

/-!
# [category.monetary]: `money_get`, `money_put` and the `moneypunct` members
-/

namespace CppStd.Text.Part02

/-! ## [category.monetary.general] -/

/-- [category.monetary.general]/1: a monetary facet is instantiated for the
local (`intl = false`) or the international (`intl = true`) format. -/
abbrev Intl := Bool

/-! ## [locale.moneypunct.members]: members of `moneypunct` -/

/-- [locale.moneypunct.members]/1: `decimal_point()` returns
`do_decimal_point()`. -/
def Moneypunct.decimal_point (mp : Moneypunct α) : α := mp.do_decimal_point

/-- [locale.moneypunct.members]/1: `thousands_sep()` returns `do_thousands_sep()`. -/
def Moneypunct.thousands_sep (mp : Moneypunct α) : α := mp.do_thousands_sep

/-- [locale.moneypunct.members]/1: `grouping()` returns `do_grouping()`. -/
def Moneypunct.grouping (mp : Moneypunct α) : List Int := mp.do_grouping

/-- [locale.moneypunct.members]/1: `curr_symbol()` returns `do_curr_symbol()`. -/
def Moneypunct.curr_symbol (mp : Moneypunct α) : List α := mp.do_curr_symbol

/-- [locale.moneypunct.members]/1: `positive_sign()` returns `do_positive_sign()`. -/
def Moneypunct.positive_sign (mp : Moneypunct α) : List α := mp.do_positive_sign

/-- [locale.moneypunct.members]/1: `negative_sign()` returns `do_negative_sign()`. -/
def Moneypunct.negative_sign (mp : Moneypunct α) : List α := mp.do_negative_sign

/-- [locale.moneypunct.members]/1: `frac_digits()` returns `do_frac_digits()`. -/
def Moneypunct.frac_digits (mp : Moneypunct α) : Int := mp.do_frac_digits

/-- [locale.moneypunct.members]/1: `pos_format()` returns `do_pos_format()`. -/
def Moneypunct.pos_format (mp : Moneypunct α) : Pattern := mp.do_pos_format

/-- [locale.moneypunct.members]/1: `neg_format()` returns `do_neg_format()`. -/
def Moneypunct.neg_format (mp : Moneypunct α) : Pattern := mp.do_neg_format

/-- [locale.moneypunct.virtuals]/7: the required specializations return the
pattern `{ symbol, sign, none, value }` from `do_pos_format()` and
`do_neg_format()`. -/
def moneypunctRequiredFormat (mp : Moneypunct α) : Prop :=
  mp.do_pos_format = patternSymbolSignNoneValue ∧ mp.do_neg_format = patternSymbolSignNoneValue

/-! ## [locale.money.get.general]: the facet `money_get` -/

/-- [locale.money.get.general]/1: the facet `money_get<charT, InputIterator>`
with its virtual functions; the iterator is the list of unconsumed characters.
`do_get(s, end, intl, str, err, units)` returns the new `err`, `units` and the
iterator; likewise for `digits`. -/
structure MoneyGet (α : Type) where
  /-- `do_get(s, end, intl, str, err, units)`. -/
  do_get_units : List α → Intl → IosBase α → Iostate → Int → Iostate × Int × List α
  /-- `do_get(s, end, intl, str, err, digits)`. -/
  do_get_digits : List α → Intl → IosBase α → Iostate → List α → Iostate × List α × List α
  /-- [locale.money.get.virtuals]/1: `err` is left unchanged when a valid
  sequence is recognized, and otherwise only gains `failbit`, plus `eofbit`
  when no more characters are available. -/
  err_shape_units : ∀ s intl str err units, let r := do_get_units s intl str err units
      r.1 = err ∨ r.1 = Iostate.or err Iostate.fail ∨
      r.1 = Iostate.or (Iostate.or err Iostate.fail) Iostate.eof
  /-- Same for `digits`. -/
  err_shape_digits : ∀ s intl str err d, let r := do_get_digits s intl str err d
      r.1 = err ∨ r.1 = Iostate.or err Iostate.fail ∨
      r.1 = Iostate.or (Iostate.or err Iostate.fail) Iostate.eof
  /-- [locale.money.get.virtuals]/1: on an unsuccessful parse `units` is not
  changed. -/
  units_unchanged_on_fail : ∀ s intl str err units, let r := do_get_units s intl str err units
      r.1 ≠ err → r.2.1 = units
  /-- Same for `digits`. -/
  digits_unchanged_on_fail : ∀ s intl str err d, let r := do_get_digits s intl str err d
      r.1 ≠ err → r.2.1 = d

/-- [locale.money.get.members]/1–2: `get(...)` returns `do_get(...)`. -/
def MoneyGet.get_units (mg : MoneyGet α) (s : List α) (intl : Intl) (str : IosBase α)
    (err : Iostate) (units : Int) : Iostate × Int × List α := mg.do_get_units s intl str err units

def MoneyGet.get_digits (mg : MoneyGet α) (s : List α) (intl : Intl) (str : IosBase α)
    (err : Iostate) (d : List α) : Iostate × List α × List α := mg.do_get_digits s intl str err d

theorem MoneyGet.get_units_eq (mg : MoneyGet α) (s : List α) (intl : Intl) (str : IosBase α)
    (err : Iostate) (units : Int) : mg.get_units s intl str err units = mg.do_get_units s intl str err units := rfl

theorem MoneyGet.get_digits_eq (mg : MoneyGet α) (s : List α) (intl : Intl) (str : IosBase α)
    (err : Iostate) (d : List α) : mg.get_digits s intl str err d = mg.do_get_digits s intl str err d := rfl

/-! ## [locale.money.get.virtuals]: the format-directed parse -/

/-- Skip zero or more whitespace characters ([locale.money.get.virtuals]/2). -/
def skipSpace (ct : CType α) (s : List α) : List α := s.dropWhile ct.isSpace

/-- Whether `p` is a prefix of `s`; returns the remainder. -/
def matchPrefix [DecidableEq α] (p : List α) (s : List α) : Option (List α) :=
  if p.length ≤ s.length then
    if s.take p.length = p then some (s.drop p.length) else none
  else none

/-- The result of reading the numeric monetary component. -/
structure ValueScan (α : Type) where
  /-- Integer-part digits (narrowed), in order. -/
  pre : List Char
  /-- Fractional digits (narrowed), in order. -/
  frac : List Char
  /-- Number of integer-part digits before each thousands separator read, in
  input order. -/
  seps : List Nat
  /-- Remaining input. -/
  rest : List α
  /-- Parsing was terminated at a thousands separator although no separators
  are permitted ([locale.money.get.virtuals]/1). -/
  stopped : Bool
  /-- The input was exhausted while still reading the component. -/
  hitEnd : Bool
  deriving Repr, Inhabited

/-- [locale.money.get.virtuals]/4: read digits, optional thousands separators
and an optional decimal point with at most `do_frac_digits()` fractional digits.
A thousands separator is not read when `grouping()` is empty. -/
def readValue (ct : CType α) [DecidableEq α] (mp : Moneypunct α) (fracMode : Bool) :
    List α → Nat → List Char → List Char → List Nat → ValueScan α
  | [], _, pre, frac, seps => ⟨pre.reverse, frac.reverse, seps.reverse, [], false, true⟩
  | c :: rest, n, pre, frac, seps =>
    let d := ct.narrow c '\x00'
    if ct.isDigit c then
      if fracMode then
        if n < mp.do_frac_digits.toNat then readValue ct mp true rest (n + 1) pre (d :: frac) seps
        else ⟨pre.reverse, frac.reverse, seps.reverse, c :: rest, false, false⟩
      else readValue ct mp false rest (n + 1) (d :: pre) frac seps
    else if fracMode then ⟨pre.reverse, frac.reverse, seps.reverse, c :: rest, false, false⟩
    else if c = mp.do_decimal_point && 0 < mp.do_frac_digits then
      readValue ct mp true rest 0 pre frac seps
    else if c = mp.do_thousands_sep then
      if mp.do_grouping.isEmpty then ⟨pre.reverse, frac.reverse, seps.reverse, c :: rest, true, false⟩
      else readValue ct mp false rest n pre frac (n :: seps)
    else ⟨pre.reverse, frac.reverse, seps.reverse, c :: rest, false, false⟩
termination_by s _ _ _ _ => s.length
decreasing_by all_goals simp_wf <;> omega

/-- `sscanf(buf2, "%Lf", &units)` on the digit string: `pre` followed by `frac`
padded with `'0'` to `do_frac_digits()` characters ([locale.money.get.virtuals]/4). -/
def moneyUnits (mp : Moneypunct α) (negative : Bool) (pre frac : List Char) : Int :=
  let fd := mp.do_frac_digits.toNat
  let ds := pre ++ (frac ++ List.replicate fd '0').take fd
  let v := ds.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
  if negative then -v else v

/-- The `digits` result: the digits in order, preceded by `'-'` iff negative. -/
def moneyDigits (negative : Bool) (pre frac : List Char) : List Char :=
  (if negative then ['-'] else []) ++ pre ++ frac

/-- [locale.money.get.virtuals]/3: detect a sign at the start of `s`. Returns
whether the value is negative, the remaining characters of the sign string
(required after all other format components) and the remaining input. -/
def detectSign [DecidableEq α] (mp : Moneypunct α) (s : List α) :
    Option (Bool × List α × List α) :=
  let neg := mp.do_negative_sign
  let pos := mp.do_positive_sign
  match neg, pos with
  | n :: nrest, p :: prest =>
    if n = p then matchPrefix [n] s |>.map (fun r => (false, prest, r))
    else
      match matchPrefix [n] s with
      | some r => some (true, nrest, r)
      | none => matchPrefix [p] s |>.map (fun r => (false, prest, r))
  | [], p :: prest => matchPrefix [p] s |>.map (fun r => (false, prest, r))
  | n :: nrest, [] => matchPrefix [n] s |>.map (fun r => (true, nrest, r))
  | [], [] => some (false, [], s)

/-- Whether a sign is required: not when `positive_sign()` or
`negative_sign()` is empty ([locale.money.get.virtuals]/3). -/
def signOptional (mp : Moneypunct α) : Bool :=
  mp.do_positive_sign.isEmpty || mp.do_negative_sign.isEmpty

/-- The sign when none is detected: the one "that corresponds to the source of
the empty string" — negative only when `negative_sign()` is empty and
`positive_sign()` is not; positive when both are empty. -/
def signByDefault (mp : Moneypunct α) : Bool :=
  !mp.do_positive_sign.isEmpty && mp.do_negative_sign.isEmpty

/-- The state of the format-directed parse. -/
structure MoneyScan (α : Type) where
  /-- The resulting `err`. -/
  err : Iostate
  /-- Whether the value is negative. -/
  negative : Bool
  /-- Remaining sign characters still to be matched after the format. -/
  signRest : List α
  /-- The numeric component, once read. -/
  value : ValueScan α
  /-- Remaining input. -/
  rest : List α
  /-- The input was exhausted when a required element was being read. -/
  hitEnd : Bool
  deriving Repr

/-- [locale.money.get.virtuals]/1–3: parse `s` against the remaining pattern
`parts` (of total length `n`); the last element is the one with `parts.length = 1`. -/
def parseMoneyPattern (ct : CType α) [DecidableEq α] (mp : Moneypunct α) (str : IosBase α) :
    List Part → List α → Bool → List α → ValueScan α → Bool → Bool → MoneyScan α
  | [], s, neg, signRest, v, hitEnd, symPending =>
    -- the currency symbol skipped earlier, being optional, is consumed when the
    -- remaining sign characters need it ([locale.money.get.virtuals]/3)
    match matchPrefix signRest s with
    | some r => ⟨Iostate.goodbit, neg, [], v, r, hitEnd⟩
    | none =>
      if symPending then
        match matchPrefix mp.do_curr_symbol (skipSpace ct s) with
        | some r =>
          match matchPrefix signRest r with
          | some r' => ⟨Iostate.goodbit, neg, [], v, r', hitEnd⟩
          | none =>
            ⟨Iostate.or Iostate.fail (if r.isEmpty then Iostate.eof else Iostate.goodbit), neg, signRest, v, r, hitEnd⟩
        | none =>
          ⟨Iostate.or Iostate.fail (if s.isEmpty then Iostate.eof else Iostate.goodbit), neg, signRest, v, s, hitEnd⟩
      else
        ⟨Iostate.or Iostate.fail (if s.isEmpty then Iostate.eof else Iostate.goodbit), neg, signRest, v, s, hitEnd⟩
  | part :: parts, s, neg, signRest, v, hitEnd, symPending =>
    let fail := ⟨Iostate.or Iostate.fail (if s.isEmpty then Iostate.eof else Iostate.goodbit), neg, signRest, v, s, hitEnd⟩
    let last := parts.isEmpty
    if part = Part.symbol then
      match matchPrefix mp.do_curr_symbol s with
      | some r => parseMoneyPattern ct mp str parts r neg signRest v hitEnd false
      | none =>
        if str.flags.showbase then fail
        else parseMoneyPattern ct mp str parts s neg signRest v hitEnd true
    else if part = Part.sign then
      match detectSign mp s with
      | some (neg', signRest', r) => parseMoneyPattern ct mp str parts r neg' signRest' v hitEnd symPending
      | none =>
        if signOptional mp then
          parseMoneyPattern ct mp str parts s (signByDefault mp) signRest v hitEnd symPending
        else fail
    else if part = Part.value then
      let v := readValue ct mp false s 0 [] [] []
      parseMoneyPattern ct mp str parts v.rest neg signRest v (hitEnd || v.hitEnd) symPending
    else if part = Part.space then
      if last then parseMoneyPattern ct mp str parts s neg signRest v hitEnd symPending
      else
        let r := skipSpace ct s
        if r.length = s.length then fail
        else parseMoneyPattern ct mp str parts r neg signRest v hitEnd symPending
    else
      let r := if last then s else skipSpace ct s
      parseMoneyPattern ct mp str parts r neg signRest v hitEnd symPending
termination_by parts _ _ _ _ _ _ => parts.length
decreasing_by all_goals simp_wf <;> omega

/-- [locale.money.get.virtuals]/1: parse `s` with the pattern
`mp.neg_format()` ("Uses the pattern returned by `mp.neg_format()` to parse all
values"). -/
def moneyScan (ct : CType α) [DecidableEq α] (mp : Moneypunct α) (str : IosBase α)
    (s : List α) : MoneyScan α :=
  parseMoneyPattern ct mp str mp.do_neg_format s false [] default false false

/-- Whether a scan recognized a valid monetary value: every format component
was read, no impermissible thousands separator appeared and the separators that
did appear are correctly placed ([locale.money.get.virtuals]/1). -/
def MoneyScan.sepsFromRight (r : MoneyScan α) : List Nat :=
  r.value.seps.reverse.map (fun p => r.value.pre.length - p)

def MoneyScan.isValid (mp : Moneypunct α) (charMax : Int) (r : MoneyScan α) : Bool :=
  r.err.isGood && !r.value.stopped && !(r.value.pre.isEmpty && r.value.frac.isEmpty) &&
    groupingConsistent charMax mp.do_grouping r.value.pre.length r.sepsFromRight

/-- [locale.money.get.virtuals]/1: `err` after a scan: unchanged when valid,
otherwise `err | failbit`, or with `eofbit` too when no more characters were
available. -/
def MoneyScan.err' (_ct : CType α) (mp : Moneypunct α) (charMax : Int) (r : MoneyScan α)
    (err : Iostate) : Iostate :=
  if r.isValid mp charMax then err
  else Iostate.or (Iostate.or err Iostate.fail) (if r.hitEnd then Iostate.eof else Iostate.goodbit)

/-- The `units` produced by a valid scan ([locale.money.get.virtuals]/4). -/
def MoneyScan.units (mp : Moneypunct α) (r : MoneyScan α) : Int :=
  moneyUnits mp r.negative r.value.pre r.value.frac

/-- The `digits` produced by a valid scan, widened. -/
def MoneyScan.digits (ct : CType α) (r : MoneyScan α) : List α :=
  (moneyDigits r.negative r.value.pre r.value.frac).map ct.widen

/-! ### The reference facet -/

/-- [locale.money.get.virtuals]/1: the reference `do_get` for `units`. -/
def moneyGetUnitsRef (ct : CType α) [DecidableEq α] (mp : Moneypunct α) (charMax : Int)
    (str : IosBase α) (err : Iostate) (units : Int) (s : List α) : Iostate × Int × List α :=
  let r := moneyScan ct mp str s
  if r.isValid mp charMax then (err, r.units mp, r.rest)
  else (r.err' ct mp charMax err, units, r.rest)

/-- [locale.money.get.virtuals]/1: the reference `do_get` for `digits`. -/
def moneyGetDigitsRef (ct : CType α) [DecidableEq α] (mp : Moneypunct α) (charMax : Int)
    (str : IosBase α) (err : Iostate) (d : List α) (s : List α) : Iostate × List α × List α :=
  let r := moneyScan ct mp str s
  if r.isValid mp charMax then (err, r.digits ct, r.rest)
  else (r.err' ct mp charMax err, d, r.rest)

theorem err'_shape (ct : CType α) (mp : Moneypunct α) (charMax : Int) (r : MoneyScan α) (err : Iostate) :
    r.err' ct mp charMax err = err ∨ r.err' ct mp charMax err = Iostate.or err Iostate.fail ∨
    r.err' ct mp charMax err = Iostate.or (Iostate.or err Iostate.fail) Iostate.eof := by
  simp only [MoneyScan.err']
  cases r.hitEnd <;> split <;> simp [Iostate.or, Iostate.goodbit]

theorem moneyGetUnitsRef_shape (ct : CType α) [DecidableEq α] (mp : Moneypunct α) (charMax : Int)
    (str : IosBase α) (err : Iostate) (units : Int) (s : List α) :
    (moneyGetUnitsRef ct mp charMax str err units s).1 = err ∨
      (moneyGetUnitsRef ct mp charMax str err units s).1 = Iostate.or err Iostate.fail ∨
      (moneyGetUnitsRef ct mp charMax str err units s).1 = Iostate.or (Iostate.or err Iostate.fail) Iostate.eof := by
  simp only [moneyGetUnitsRef]
  split
  · exact Or.inl rfl
  · exact err'_shape ct mp charMax _ err

theorem moneyGetUnitsRef_fail (ct : CType α) [DecidableEq α] (mp : Moneypunct α) (charMax : Int)
    (str : IosBase α) (err : Iostate) (units : Int) (s : List α) :
    (moneyGetUnitsRef ct mp charMax str err units s).1 ≠ err →
      (moneyGetUnitsRef ct mp charMax str err units s).2.1 = units := by
  simp only [moneyGetUnitsRef]
  split <;> simp

/-- [locale.money.get.virtuals]: the reference `money_get` for a `moneypunct`
and a `ctype`. -/
def moneyGetRef (ct : CType α) [DecidableEq α] (mp : Moneypunct α) (charMax : Int) : MoneyGet α where
  do_get_units s _ str err units := moneyGetUnitsRef ct mp charMax str err units s
  do_get_digits s _ str err d := moneyGetDigitsRef ct mp charMax str err d s
  err_shape_units s intl str err units := moneyGetUnitsRef_shape ct mp charMax str err units s
  err_shape_digits s intl str err d := by
    simp only [moneyGetDigitsRef]
    split
    · exact Or.inl rfl
    · exact err'_shape ct mp charMax _ err
  units_unchanged_on_fail s intl str err units := moneyGetUnitsRef_fail ct mp charMax str err units s
  digits_unchanged_on_fail s intl str err d := by
    simp only [moneyGetDigitsRef]
    split <;> simp

/-! ### Checks: the example of [locale.money.get.virtuals]/1 -/

/-- A `moneypunct<char, false>` in a common United States locale. -/
def usMoneypunct : Moneypunct Char where
  intl := false
  do_decimal_point := '.'
  do_thousands_sep := ','
  do_grouping := [3]
  do_curr_symbol := "$".toList
  do_positive_sign := []
  do_negative_sign := "-".toList
  do_frac_digits := 2
  do_pos_format := patternSymbolSignNoneValue
  do_neg_format := patternSymbolSignNoneValue
  valid_pos := patternSymbolSignNoneValue_valid
  valid_neg := patternSymbolSignNoneValue_valid

/-- The `money_get` for `usMoneypunct` with `showbase`. -/
def usMoneyGet : MoneyGet Char := moneyGetRef ctypeChar usMoneypunct 127

def usIosBase : IosBase Char := (cIosBase.setFlags { showbase := true })

#guard (usMoneyGet.get_units "$1,056.23".toList false usIosBase Iostate.goodbit 0).2.1 = 105623
#guard (usMoneyGet.get_digits "$1,056.23".toList false usIosBase Iostate.goodbit []).2.1 = "105623".toList
#guard (usMoneyGet.get_units "$1,056.23".toList false usIosBase Iostate.goodbit 0).1 = Iostate.goodbit
#guard (usMoneyGet.get_units "$-1,056.23".toList false usIosBase Iostate.goodbit 0).2.1 = -105623
#guard (usMoneyGet.get_digits "$-1,056.23".toList false usIosBase Iostate.goodbit []).2.1 = "-105623".toList
/- Without `showbase` the currency symbol is optional. -/
#guard (usMoneyGet.get_units "1,056.23".toList false cIosBase Iostate.goodbit 0).2.1 = 105623
/- With `showbase` a missing symbol fails and leaves `units` unchanged. -/
#guard (usMoneyGet.get_units "1,056.23".toList false usIosBase Iostate.goodbit 42).1 = Iostate.fail
#guard (usMoneyGet.get_units "1,056.23".toList false usIosBase Iostate.goodbit 42).2.1 = 42
/- A misplaced separator fails the grouping check. -/
#guard (usMoneyGet.get_units "$10,56.23".toList false usIosBase Iostate.goodbit 0).1 = Iostate.or Iostate.fail Iostate.eof
/- Running out of characters while a required element is read sets `eofbit` as well. -/
#guard (usMoneyGet.get_units "$".toList false usIosBase Iostate.goodbit 0).1 = Iostate.or Iostate.fail Iostate.eof
/- The fractional part is optional: the digits are padded with zeros. -/
#guard (usMoneyGet.get_units "$1,056".toList false usIosBase Iostate.goodbit 0).2.1 = 105600
/- `()`: the closing parenthesis is required after the other components. -/
def parenMoneypunct : Moneypunct Char := { usMoneypunct with do_negative_sign := "()".toList }

#guard ((moneyGetRef ctypeChar parenMoneypunct 127).get_units "(100 $)".toList false cIosBase Iostate.goodbit 0).2.1 = -10000
#guard ((moneyGetRef ctypeChar parenMoneypunct 127).get_units "(100 $".toList false cIosBase Iostate.goodbit 0).1 = Iostate.fail

/-! ## [locale.money.put.general]: the facet `money_put` -/

/-- [locale.money.put.general]/1: the facet `money_put<charT, OutputIterator>`; an
output iterator is the sequence written so far. -/
structure MoneyPut (α : Type) where
  /-- `do_put(s, intl, str, fill, units)` returns the output and the `str`
  after the call. -/
  do_put_units : List α → Intl → IosBase α → α → Int → List α × IosBase α
  /-- `do_put(s, intl, str, fill, digits)`. -/
  do_put_digits : List α → Intl → IosBase α → α → List α → List α × IosBase α
  /-- [locale.money.put.virtuals]/2: `do_put` calls `str.width(0)`. -/
  width_zero_units : ∀ s intl str fill u, (do_put_units s intl str fill u).2 = str.setWidth 0
  /-- Same for `digits`. -/
  width_zero_digits : ∀ s intl str fill d, (do_put_digits s intl str fill d).2 = str.setWidth 0

/-- [locale.money.put.members]/1: `put(...)` returns `do_put(...)`. -/
def MoneyPut.put_units (mp : MoneyPut α) (s : List α) (intl : Intl) (str : IosBase α)
    (fill : α) (u : Int) : List α × IosBase α := mp.do_put_units s intl str fill u

def MoneyPut.put_digits (mp : MoneyPut α) (s : List α) (intl : Intl) (str : IosBase α)
    (fill : α) (d : List α) : List α × IosBase α := mp.do_put_digits s intl str fill d

theorem MoneyPut.put_units_eq (mp : MoneyPut α) (s : List α) (intl : Intl) (str : IosBase α)
    (fill : α) (u : Int) : mp.put_units s intl str fill u = mp.do_put_units s intl str fill u := rfl

theorem MoneyPut.put_digits_eq (mp : MoneyPut α) (s : List α) (intl : Intl) (str : IosBase α)
    (fill : α) (d : List α) : mp.put_digits s intl str fill d = mp.do_put_digits s intl str fill d := rfl

/-! ## [locale.money.put.virtuals]: the format-directed output -/

/-- [locale.money.put.virtuals]/1: the digits of `digits`: only the optional
leading minus sign and the immediately subsequent digit characters are used. -/
def moneyPutDigits (ct : CType α) (d : List α) : Bool × List Char :=
  match d with
  | c :: rest =>
    if ct.narrow c '\x00' = '-' then (true, rest.takeWhile ct.isDigit |>.map (fun c => ct.narrow c '\x00'))
    else (false, (c :: rest).takeWhile ct.isDigit |>.map (fun c => ct.narrow c '\x00'))
  | [] => (false, [])

/-- The fractional part of a digit string has `do_frac_digits()` digits; the
decimal point is inserted that many digits from the right, and a shorter digit
string is padded with leading zeros (units `1` with two fractional digits is
`0.01`). -/
def splitFraction (fd : Nat) (ds : List Char) : List Char × List Char :=
  if ds.length ≤ fd then (['0'], ds) else (ds.take (ds.length - fd), ds.drop (ds.length - fd))

/-- [locale.money.put.virtuals]/1: the value component: digits interspersed
with thousands separators and the decimal point. -/
def moneyValueOut (ct : CType α) (mp : Moneypunct α) (charMax : Int) (ds : List Char) : List α :=
  let fd := mp.do_frac_digits.toNat
  let (pre, frac) := splitFraction fd ds
  let frac := (List.replicate (fd - frac.length) '0' ++ frac).take fd
  let grouped := (insertThousands charMax mp.do_thousands_sep mp.do_grouping (pre.map ct.widen))
  if 0 < mp.do_frac_digits then
    grouped ++ [mp.do_decimal_point] ++ frac.map ct.widen
  else grouped

/-- The pattern selected by the sign ([locale.money.put.virtuals]/1). -/
def moneyPattern (mp : Moneypunct α) (negative : Bool) : Pattern :=
  if negative then mp.do_neg_format else mp.do_pos_format

/-- [locale.money.put.virtuals]/1: one element of the pattern. -/
def moneyPart (ct : CType α) (mp : Moneypunct α) (charMax : Int) (str : IosBase α)
    (negative : Bool) (ds : List Char) : Part → List α
  | .symbol => if str.flags.showbase then mp.do_curr_symbol else []
  | .sign => if negative then mp.do_negative_sign else mp.do_positive_sign
  | .value => moneyValueOut ct mp charMax ds
  | .space => [ct.widen ' ']
  | .none => []

/-- [locale.money.put.virtuals]/3: where fill characters are inserted: at the
`none` or `space` element for `internal`, after for `left`, before otherwise. -/
def moneyPadSplit (ct : CType α) (mp : Moneypunct α) (charMax : Int) (str : IosBase α)
    (negative : Bool) (ds : List Char) : List α × List α :=
  let parts := moneyPart ct mp charMax str negative ds
  match str.flags.adjustfield with
  | .left => ((moneyPattern mp negative).map parts |>.flatten, [])
  | .internal =>
    let rec go : List Part → List Part → List α × List α
      | [], acc => (acc.reverse.map parts |>.flatten, [])
      | p :: rest, acc =>
        if !rest.isEmpty && (p = Part.none || p = Part.space) then
          (acc.reverse.map parts |>.flatten, (p :: rest).map parts |>.flatten)
        else go rest (p :: acc)
    go (moneyPattern mp negative) []
  | .right | .none => ([], (moneyPattern mp negative).map parts |>.flatten)

/-- Pad `seq` to `str.width()` with `fill`. -/
def moneyPad (str : IosBase α) (fill : α) (before after : List α) : List α :=
  let len := before.length + after.length
  if len < str.width then before ++ List.replicate (str.width - len) fill ++ after
  else before ++ after

/-- [locale.money.put.virtuals]: the reference `money_put` for a `moneypunct`
and a `ctype`. `sprintf("%.0Lf", units)` is the integral digit string. -/
def moneyPutRef (ct : CType α) (mp : Moneypunct α) (charMax : Int) : MoneyPut α where
  do_put_units s _ str fill u :=
    let ds := u.natAbs.repr.toList  -- "%.0Lf" of an integral value
    let negative := u < 0
    let (before, after) := moneyPadSplit ct mp charMax str negative ds
    (s ++ moneyPad str fill before after, str.setWidth 0)
  do_put_digits s _ str fill d :=
    let (negative, ds) := moneyPutDigits ct d
    let (before, after) := moneyPadSplit ct mp charMax str negative ds
    (s ++ moneyPad str fill before after, str.setWidth 0)
  width_zero_units _ _ _ _ _ := rfl
  width_zero_digits _ _ _ _ _ := rfl

def usMoneyPut : MoneyPut Char := moneyPutRef ctypeChar usMoneypunct 127

#guard (usMoneyPut.put_digits [] false usIosBase ' ' "-105623".toList).1 = "$-1,056.23".toList
#guard (usMoneyPut.put_digits [] false (usIosBase.setFlags {}) ' ' "105623".toList).1 = "1,056.23".toList
#guard (usMoneyPut.put_units [] false usIosBase ' ' (-105623)).1 = "$-1,056.23".toList
#guard (usMoneyPut.put_units [] false usIosBase ' ' 105623).1 = "$1,056.23".toList
#guard (usMoneyPut.put_units [] false usIosBase ' ' 105623).2.width = 0
/- Only the immediately subsequent digit characters are used. -/
#guard (usMoneyPut.put_digits [] false (usIosBase.setFlags {}) ' ' "12x34".toList).1 = "0.12".toList
/- Left adjustment pads after, right adjustment before. -/
#guard (usMoneyPut.put_units [] false ((usIosBase.setFlags { showbase := true, left := true }).setWidth 12) '*'
    105623).1 = "$1,056.23***".toList
#guard (usMoneyPut.put_units [] false (usIosBase.setWidth 12) '*' 105623).1 = "***$1,056.23".toList
/- Internal adjustment pads at the `none` position of `{ symbol, sign, none, value }`. -/
#guard (usMoneyPut.put_units [] false ((usIosBase.setFlags { showbase := true, internal := true }).setWidth 12) '*'
    105623).1 = "$***1,056.23".toList

end CppStd.Text.Part02
