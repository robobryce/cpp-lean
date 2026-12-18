import CppStd.Text.Part02.Basic

/-!
# [facet.numpunct] The numeric punctuation facet
-/

namespace CppStd.Text.Part02

/-! ## [locale.numpunct.general]: class template `numpunct` -/

/-- [locale.numpunct.general]/1: the `numpunct<charT>` facet specifies numeric
punctuation. Its synopsis ([locale.numpunct.general]) is the record
`Numpunct`: `char_type` is `charT`, `string_type` is `basic_string<charT>`,
modelled as a list of `charT`. `explicit numpunct(size_t refs = 0)` constructs
a facet whose virtual functions have their base-class results
([facet.numpunct.virtuals]/2, /4); `refs` only affects lifetime ([locale.facet]). -/
def numpunctBase (α : Type) [Inhabited α] (widen : Char → α) : Numpunct α :=
  Numpunct.cLocale α widen

theorem numpunctBase_decimal_point (α : Type) [Inhabited α] (widen : Char → α) :
    (numpunctBase α widen).do_decimal_point = widen '.' := rfl
theorem numpunctBase_thousands_sep (α : Type) [Inhabited α] (widen : Char → α) :
    (numpunctBase α widen).do_thousands_sep = widen ',' := rfl
theorem numpunctBase_grouping (α : Type) [Inhabited α] (widen : Char → α) :
    (numpunctBase α widen).do_grouping = [] := rfl
theorem numpunctBase_truename (α : Type) [Inhabited α] (widen : Char → α) :
    (numpunctBase α widen).do_truename = "true".toList.map widen := rfl
theorem numpunctBase_falsename (α : Type) [Inhabited α] (widen : Char → α) :
    (numpunctBase α widen).do_falsename = "false".toList.map widen := rfl

/-- [locale.numpunct.general]/1: the specializations `numpunct<char>` and
`numpunct<wchar_t>` contain information equivalent to the `"C"` locale. For
`char` the widening is the identity. -/
def numpunctChar : Numpunct Char := numpunctBase Char id

/-! ## The syntax for number formats ([locale.numpunct.general]/2) -/

open CppStd.Grammar

/-- [locale.numpunct.general]/2: the grammar of integer and floating-point
number formats as draft productions. `digit`, `thousands-sep` and
`decimal-point` are the results of the corresponding `numpunct<charT>` members
(`digit` being the radix set of the `fmtflags`). -/
def numberFormatGrammar : Grammar :=
  [ { name := "intval", label := "locale.numpunct.general",
      alts := [[.opt (.nt "sign"), .nt "units"]] },
    { name := "sign", label := "locale.numpunct.general",
      alts := [[.t "+"], [.t "-"]] },
    { name := "units", label := "locale.numpunct.general",
      alts := [[.nt "digits"], [.nt "digits", .prose "thousands-sep", .nt "units"]] },
    { name := "digits", label := "locale.numpunct.general",
      alts := [[.prose "digit", .opt (.nt "digits")]] },
    { name := "floatval", label := "locale.numpunct.general",
      alts :=
        [ [.opt (.nt "sign"), .nt "units", .opt (.nt "fractional"), .opt (.nt "exponent")],
          [.opt (.nt "sign"), .prose "decimal-point", .nt "digits", .opt (.nt "exponent")] ] },
    { name := "fractional", label := "locale.numpunct.general",
      alts := [[.prose "decimal-point", .opt (.nt "digits")]] },
    { name := "exponent", label := "locale.numpunct.general",
      alts := [[.nt "e", .opt (.nt "sign"), .nt "digits"]] },
    { name := "e", label := "locale.numpunct.general", alts := [[.t "e"], [.t "E"]] } ]

/-- Every nonterminal used by the number-format grammar is defined in it. -/
theorem numberFormatGrammar_defined : numberFormatGrammar.undefined = [] := by
  decide

/-! ### A recogniser for the number-format grammar -/

variable {α : Type} [BEq α]

/-- `digits`: one or more `digit`s. -/
def isDigits (digit : α → Bool) : List α → Bool
  | [] => false
  | [c] => digit c
  | c :: cs => digit c && isDigits digit cs

/-- Scan the longest prefix of `cs` of the shape `digits (sep digits)*`.
Returns the number of digits, for each consumed separator the number of digits
to its left, the number of digits in the current (rightmost) group, and the
rest. A separator that does not follow a digit is not consumed. -/
def scanUnits (digit : α → Bool) (sep : α) (cs : List α) : Nat × List Nat × Nat × List α :=
  let rec go (n g : Nat) (seps : List Nat) : List α → Nat × List Nat × Nat × List α
    | [] => (n, seps.reverse, g, [])
    | c :: rest =>
      if c == sep then
        if g = 0 then (n, seps.reverse, g, c :: rest) else go n 0 (n :: seps) rest
      else if digit c then go (n + 1) (g + 1) seps rest
      else (n, seps.reverse, g, c :: rest)
  go 0 0 [] cs

/-- The digits of a scanned `units` with the separators removed. -/
def isUnitsScan (charMax : Int) (vec : List Int) (n : Nat) (seps : List Nat) (g : Nat) : Bool :=
  0 < g && (seps.isEmpty ||
    groupingConsistent charMax vec n (seps.reverse.map (fun p => n - p)))

/-- [locale.numpunct.general]/2: `units` are `digits` or
`digits thousands-sep units`, with the number of digits between separators as
specified by `grouping`. When there are no separators the grouping is not
applied. -/
def isUnits (digit : α → Bool) (sep : α) (charMax : Int) (vec : List Int)
    (cs : List α) : Bool :=
  match scanUnits digit sep cs with
  | (n, seps, g, []) => isUnitsScan charMax vec n seps g
  | _ => false

/-- `exponent`: `e opt(sign) digits`, where `e` is `narrow(c, 0)` equal to
`'e'` or `'E'`. -/
def isExponent (ct : CType α) (digit : α → Bool) : List α → Bool
  | c :: r =>
    let k := ct.narrow c '\x00'
    if k = 'e' || k = 'E' then
      match r with
      | s :: r' => if ct.narrow s '\x00' = '+' || ct.narrow s '\x00' = '-' then isDigits digit r'
                   else isDigits digit r
      | [] => false
    else false
  | [] => false

/-- `opt(fractional) opt(exponent)` following a `units`: `fractional` is
`decimal-point opt(digits)`. -/
def isFractional (ct : CType α) (digit : α → Bool) (dp : α) : List α → Bool
  | [] => true
  | d :: rest =>
    if d == dp then
      let dg := rest.takeWhile digit
      match rest.drop dg.length with
      | [] => true
      | after => isExponent ct digit after
    else isExponent ct digit (d :: rest)

/-- The body of a `floatval` after the optional sign. -/
def isFloatvalBody (ct : CType α) (digit : α → Bool) (sep dp : α) (charMax : Int)
    (vec : List Int) : List α → Bool
  | [] => false
  | c :: cs =>
    if c == dp then isDigits digit cs && (isFractional ct digit dp [])
    else
      match scanUnits digit sep (c :: cs) with
      | (n, seps, g, rest) => isUnitsScan charMax vec n seps g && isFractional ct digit dp rest

/-- `floatval`: `opt(sign) units opt(fractional) opt(exponent)` or
`opt(sign) decimal-point digits opt(exponent)`. -/
def isFloatval (ct : CType α) (digit : α → Bool) (sep dp : α) (charMax : Int)
    (vec : List Int) : List α → Bool
  | c :: r =>
    if ct.narrow c '\x00' = '+' || ct.narrow c '\x00' = '-' then
      isFloatvalBody ct digit sep dp charMax vec r
    else isFloatvalBody ct digit sep dp charMax vec (c :: r)
  | [] => false

/-- [locale.numpunct.general]/2: `intval`: `opt(sign) units`. -/
def isIntval (ct : CType α) (digit : α → Bool) (sep : α) (charMax : Int) (vec : List Int) :
    List α → Bool
  | c :: r =>
    if ct.narrow c '\x00' = '+' || ct.narrow c '\x00' = '-' then isUnits digit sep charMax vec r
    else isUnits digit sep charMax vec (c :: r)
  | [] => false

/-- In the `"C"` locale for `char`, the digit set is the decimal digits. -/
def cDigit : Char → Bool := fun c => '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat

#guard isIntval ctypeChar cDigit ',' 127 [] "123".toList
#guard isIntval ctypeChar cDigit ',' 127 [] "+123".toList
#guard isIntval ctypeChar cDigit ',' 127 [] "-123".toList
#guard !isIntval ctypeChar cDigit ',' 127 [] "12a".toList
#guard isIntval ctypeChar cDigit ',' 127 [3] "1,234,567".toList
#guard !isIntval ctypeChar cDigit ',' 127 [3] "12,34,567".toList
#guard isIntval ctypeChar cDigit ',' 127 [3] "1,234,567,890".toList
#guard !isIntval ctypeChar cDigit ',' 127 [] "1,234".toList -- empty grouping: a separator is not allowed
#guard isFloatval ctypeChar cDigit ',' '.' 127 [] "1.5e10".toList
#guard isFloatval ctypeChar cDigit ',' '.' 127 [] "1".toList
#guard isFloatval ctypeChar cDigit ',' '.' 127 [] ".5".toList
#guard isFloatval ctypeChar cDigit ',' '.' 127 [] "1.".toList
#guard !isFloatval ctypeChar cDigit ',' '.' 127 [] ".e5".toList
#guard !isFloatval ctypeChar cDigit ',' '.' 127 [] "-1,234.5E+2".toList -- separators without grouping
#guard isFloatval ctypeChar cDigit ',' '.' 127 [3] "-1,234.5E+2".toList
#guard !isFloatval ctypeChar cDigit ',' '.' 127 [3] "-12,34.5E+2".toList

/-! ## [facet.numpunct.members]: members -/

/-- [facet.numpunct.members]/1: `char_type decimal_point() const` returns
`do_decimal_point()`. -/
def Numpunct.decimal_point (n : Numpunct α) : α := n.do_decimal_point

/-- [facet.numpunct.members]/2: `thousands_sep()` returns `do_thousands_sep()`. -/
def Numpunct.thousands_sep (n : Numpunct α) : α := n.do_thousands_sep

/-- [facet.numpunct.members]/3: `string grouping() const` returns
`do_grouping()`. -/
def Numpunct.grouping (n : Numpunct α) : List Int := n.do_grouping

/-- [facet.numpunct.members]/4: `truename()` and `falsename()` return
`do_truename()` and `do_falsename()`, respectively. -/
def Numpunct.truename (n : Numpunct α) : List α := n.do_truename
def Numpunct.falsename (n : Numpunct α) : List α := n.do_falsename

/-! ## [facet.numpunct.virtuals]: virtual functions -/

/-- [facet.numpunct.virtuals]/1: `do_decimal_point()` returns a character for
use as the decimal radix separator. -/
def Numpunct.isDecimalPointResult (n : Numpunct α) (c : α) : Prop := c = n.do_decimal_point

/-- [facet.numpunct.virtuals]/1: the required specializations return `'.'`
(here `numpunct<char>`); `L'.'` is the widening of `'.'`. -/
theorem numpunctChar_decimal_point : numpunctChar.do_decimal_point = '.' := rfl

/-- [facet.numpunct.virtuals]/2: the required specializations return `','`
(here `numpunct<char>`). -/
theorem numpunctChar_thousands_sep : numpunctChar.do_thousands_sep = ',' := rfl

/-- [facet.numpunct.virtuals]/3: `vec[i]` is the number of digits in group `i`
(position 0 the rightmost); `vec.size() <= i` repeats the previous group;
`i < 0 || vec[i] <= 0 || vec[i] == CHAR_MAX` makes the group unlimited.
`Numpunct.groupSize` is that interpretation. -/
theorem groupSize_repeat (charMax : Int) (vec : List Int) (i : Nat)
    (h : vec.length ≤ i) : groupSize charMax vec i = groupSize charMax vec (vec.length - 1) := by
  cases vec with
  | nil => simp [groupSize]
  | cons v vs =>
    have h2 : (v :: vs).length - 1 ≤ i := by omega
    have hm : i.min ((v :: vs).length - 1) = (v :: vs).length - 1 := Nat.min_eq_right h2
    have hm2 : ((v :: vs).length - 1).min ((v :: vs).length - 1) = (v :: vs).length - 1 :=
      Nat.min_eq_right (Nat.le_refl _)
    simp only [groupSize, hm, hm2]

/-- Footnote [facet.numpunct.virtuals]/3: the string `"\003"` specifies groups
of 3 digits each, and `"3"` probably groups of 51, the ASCII value of `"3"`. -/
example : groupSize 127 [3] 0 = some 3 ∧ groupSize 127 [3] 7 = some 3 := by decide
example : groupSize 127 [51] 0 = some 51 := by decide
example : groupSize 127 [0] 0 = none ∧ groupSize 127 [127] 0 = none := by decide

/-- [facet.numpunct.virtuals]/4: the required specializations return the empty
string, indicating no grouping. -/
theorem numpunctChar_grouping : numpunctChar.do_grouping = [] := rfl

/-- [facet.numpunct.virtuals]/5: `do_truename()` and `do_falsename()` return the
names of `true` and `false`; in the base class implementation they are
`"true"` and `"false"` (or `L"true"`, `L"false"`). -/
theorem numpunctChar_truename : numpunctChar.do_truename = "true".toList := rfl
theorem numpunctChar_falsename : numpunctChar.do_falsename = "false".toList := rfl

/- [facet.numpunct.virtuals]/3, [facet.num.put.virtuals]/5: inserting
thousands separators into the digits of an integer with grouping `vec`. -/
theorem insertThousands_c_no_grouping (ds : List Char) :
    insertThousands 127 ',' [] ds = ds := rfl

/- `"\003"` groups by three from the right. -/
#guard insertThousands 127 ',' [3] "1234567".toList = "1,234,567".toList
#guard insertThousands 127 ',' [3] "1234".toList = "1,234".toList
#guard insertThousands 127 ',' [3] "123".toList = "123".toList
#guard insertThousands 127 ',' [51] "1234567".toList = "1234567".toList
#guard insertThousands 127 ',' [0] "1234567".toList = "1234567".toList
#guard insertThousands 127 ',' [127] "1234567".toList = "1234567".toList

/- A field produced by inserting separators according to `vec` satisfies the
grouping constraint of the number-format grammar ([locale.numpunct.general]/2):
the separators are exactly where the grammar requires them. -/
#guard isIntval ctypeChar cDigit ',' 127 [3] (insertThousands 127 ',' [3] "1234567".toList)
#guard isIntval ctypeChar cDigit ',' 127 [3] (insertThousands 127 ',' [3] "1234".toList)
#guard isIntval ctypeChar cDigit ',' 127 [3] (insertThousands 127 ',' [3] "123".toList)
#guard !isIntval ctypeChar cDigit ',' 127 [3] ",234".toList
#guard !isIntval ctypeChar cDigit ',' 127 [3] "1,,234".toList
#guard !isIntval ctypeChar cDigit ',' 127 [3] "1234,".toList
#guard isIntval ctypeChar cDigit ',' 127 [3] "1234,567".toList -- the leftmost group is unconstrained

/-! ## [locale.numpunct.byname]: class template `numpunct_byname` -/

/-- [locale.numpunct.byname]: `numpunct_byname<charT>` is a `numpunct<charT>`
constructed from a locale name; the mapping from the name to the punctuation
is implementation-defined. The class is specialized for `char` and `wchar_t`. -/
def numpunctByNameChar (name : String) (data : String → Numpunct Char) : Numpunct Char :=
  Numpunct.byname Char name data

end CppStd.Text.Part02
