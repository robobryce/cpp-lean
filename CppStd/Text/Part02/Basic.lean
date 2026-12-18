import CppStd.Core
import CppStd.Grammar

/-!
# Shared vocabulary of the locale categories ([locale.categories])

Minimal local definitions of the things owned by other subclauses that the
categories of this unit rely on: `ios_base` ([ios.base]), the `ctype<>`
facet ([facet.ctype]), `numpunct<>` and `moneypunct<>` facet data
([facet.numpunct], [locale.moneypunct]), digit grouping
([facet.numpunct.virtuals]) and a locale as a bundle of facets ([locale]).
Each definition cites the subclause that owns the concept.
-/

namespace CppStd.Text.Part02

/-! ## [ios.base.iostate]: stream state bits -/

/-- [ios.base.iostate]/1: the stream state `ios_base::iostate`, a bitmask
with elements `badbit`, `eofbit` and `failbit`; `goodbit` is the zero value. -/
structure Iostate where
  eofbit : Bool := false
  failbit : Bool := false
  badbit : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Iostate

/-- `ios_base::goodbit`. -/
def goodbit : Iostate := {}
/-- `ios_base::eofbit`. -/
def eof : Iostate := { eofbit := true }
/-- `ios_base::failbit`. -/
def fail : Iostate := { failbit := true }
/-- `ios_base::badbit`. -/
def bad : Iostate := { badbit := true }

/-- `err |= s`, i.e. `err = err | s`: bitwise or of the state masks. -/
def or (a b : Iostate) : Iostate :=
  ⟨a.eofbit || b.eofbit, a.failbit || b.failbit, a.badbit || b.badbit⟩

/-- `str.goodbit`: the state is the zero mask. -/
def isGood (s : Iostate) : Bool := s = goodbit

theorem or_comm (a b : Iostate) : or a b = or b a := by
  simp [or, Bool.or_comm]
theorem or_assoc (a b c : Iostate) : or (or a b) c = or a (or b c) := by
  simp [or, Bool.or_assoc]
theorem or_idem (a : Iostate) : or a a = a := by simp [or]
theorem or_good (a : Iostate) : or goodbit a = a := by simp [or, goodbit]
theorem or_fail_eof : or fail eof = { eofbit := true, failbit := true } := rfl
theorem isGood_iff (s : Iostate) : isGood s = true ↔ s = goodbit := by
  simp [isGood]

end Iostate

/-! ## [ios.base.fmtflags]: format flags -/

/-- [ios.base.fmtflags]/1: `ios_base::fmtflags`, the bits this unit reads. -/
structure Fmtflags where
  boolalpha : Bool := false
  dec : Bool := false
  oct : Bool := false
  hex : Bool := false
  fixed : Bool := false
  scientific : Bool := false
  uppercase : Bool := false
  showpos : Bool := false
  showbase : Bool := false
  showpoint : Bool := false
  left : Bool := false
  right : Bool := false
  internal : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Fmtflags

/-- The named values of `flags & ios_base::basefield` ([ios.base.fmtflags]). -/
inductive Basefield where
  /-- `basefield == 0`. -/
  | zero
  | dec
  | oct
  | hex
  deriving Repr, DecidableEq, Inhabited

/-- The masked base field. When several base bits are set the result is
neither `oct` nor `hex`, so it behaves as `dec` for the ordered tables. -/
def basefield (f : Fmtflags) : Basefield :=
  if f.oct && !f.dec && !f.hex then .oct
  else if f.hex && !f.dec && !f.oct then .hex
  else if f.dec then .dec
  else .zero

/-- The named values of `flags & ios_base::floatfield`. -/
inductive Floatfield where
  /-- `floatfield == 0`. -/
  | none
  | fixed
  | scientific
  /-- `floatfield == fixed | scientific`. -/
  | both
  deriving Repr, DecidableEq, Inhabited

/-- The masked float field ([ios.base.fmtflags]). -/
def floatfield (f : Fmtflags) : Floatfield :=
  if f.fixed && f.scientific then .both
  else if f.fixed then .fixed
  else if f.scientific then .scientific
  else .none

/-- The named values of `flags & ios_base::adjustfield`. -/
inductive Adjustfield where
  /-- `adjustfield == 0`. -/
  | none
  | left
  | right
  | internal
  deriving Repr, DecidableEq, Inhabited

/-- The masked adjust field. If several bits are set, the first applicable row
of the ordered Table [facet.num.put.fill] governs: `internal` precedes
`right`, and `left` is tested first but is not `internal`. -/
def adjustfield (f : Fmtflags) : Adjustfield :=
  if f.internal then .internal
  else if f.left then .left
  else if f.right then .right
  else .none

theorem basefield_oct (f : Fmtflags) : f.basefield = .oct ↔ f.oct && !f.dec && !f.hex := by
  simp only [basefield]; cases f.oct <;> cases f.dec <;> cases f.hex <;> decide
theorem basefield_hex (f : Fmtflags) : f.basefield = .hex ↔ f.hex && !f.dec && !f.oct := by
  simp only [basefield]; cases f.oct <;> cases f.dec <;> cases f.hex <;> decide
theorem basefield_zero (f : Fmtflags) :
    f.basefield = .zero ↔ !f.dec ∧ (f.oct = f.hex) := by
  simp only [basefield]; cases f.oct <;> cases f.dec <;> cases f.hex <;> decide
theorem floatfield_both (f : Fmtflags) : f.floatfield = .both ↔ f.fixed && f.scientific := by
  simp only [floatfield]; cases f.fixed <;> cases f.scientific <;> decide
theorem floatfield_ne_both_iff (f : Fmtflags) :
    f.floatfield ≠ .both ↔ !f.fixed || !f.scientific := by
  simp only [floatfield]; cases f.fixed <;> cases f.scientific <;> decide

end Fmtflags

/-! ## [facet.ctype]: the `ctype<charT>` facet (minimal local definition) -/

/-- The `ctype<charT>` facet ([facet.ctype]), as far as this unit uses it:
`widen` ([facet.ctype.members]/8), `narrow` (/5), `is(space, c)` and
`is(digit, c)` ([facet.ctype.members]/2). -/
structure CType (α : Type) where
  widen : Char → α
  narrow : α → Char → Char
  isSpace : α → Bool
  isDigit : α → Bool
  /-- `narrow(widen(c), d) == c`. -/
  narrow_widen : ∀ c d : Char, narrow (widen c) d = c
  /-- Widening preserves digit classification. -/
  isDigit_widen : ∀ c : Char, isDigit (widen c) = ('0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat)

/-- The `ctype<char>` of the `"C"` locale: identity mapping, the classic
whitespace set and the ASCII digits. -/
def ctypeChar : CType Char where
  widen := id
  narrow := fun c _ => c
  isSpace := fun c => c ∈ [' ', '\t', '\n', '\x0b', '\x0c', '\r']
  isDigit := fun c => '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat
  narrow_widen := fun _ _ => rfl
  isDigit_widen := fun _ => rfl

/-! ## [facet.numpunct]: the numeric punctuation facet -/

/-- [facet.numpunct]/1, [facet.numpunct.virtuals]: the `numpunct<charT>`
facet. The fields are the virtual functions' results; the public members
`decimal_point()` etc. return the corresponding field
([facet.numpunct.members]). -/
structure Numpunct (α : Type) where
  /-- `do_decimal_point()` ([facet.numpunct.virtuals]/1). -/
  do_decimal_point : α
  /-- `do_thousands_sep()` (/2). -/
  do_thousands_sep : α
  /-- `do_grouping()` (/3): the vector of group sizes as integer values. -/
  do_grouping : List Int
  /-- `do_truename()` (/4). -/
  do_truename : List α
  /-- `do_falsename()` (/4). -/
  do_falsename : List α
  deriving Repr, DecidableEq, Inhabited

instance (α) [Repr α] : Repr (Numpunct α) := ⟨fun _ _ => "Numpunct"⟩

namespace Numpunct

/-- [facet.numpunct.general]/1: the specializations `numpunct<char>` and
`numpunct<wchar_t>` provide classic `"C"` numeric formats. -/
def cLocale (α : Type) [Inhabited α] (widen : Char → α) : Numpunct α where
  do_decimal_point := widen '.'
  do_thousands_sep := widen ','
  do_grouping := []
  do_truename := "true".toList.map widen
  do_falsename := "false".toList.map widen

/-- [locale.numpunct.byname]: the `numpunct_byname<charT>` facet, whose values
come from the implementation-defined mapping from locale names to facet data
([locale.category]); the constructor takes the name. -/
def byname (α : Type) (name : String)
    (data : String → Numpunct α) : Numpunct α := data name

end Numpunct

/-! ## Digit grouping ([facet.numpunct.virtuals]/3) -/

/-- Number of digits in a group: `some n` means exactly `n`, `none` means the
group is unlimited. -/
abbrev GroupSize := Option Nat

/-- A grouping vector element `vec[i]` is an integer character value; it
denotes an unlimited group when `vec[i] <= 0 || vec[i] == CHAR_MAX`
([facet.numpunct.virtuals]/3). -/
def groupSizeOf (charMax : Int) (v : Int) : GroupSize :=
  if v ≤ 0 || v = charMax then none else some v.toNat

/-- [facet.numpunct.virtuals]/3: the number of digits in group `i`, counting
from the rightmost group (position 0). If `vec.size() <= i` the number is the
same as for group `i - 1`, i.e. the last element repeats. -/
def groupSize (charMax : Int) (vec : List Int) (i : Nat) : GroupSize :=
  match vec with
  | [] => none
  | _ =>
    match vec.drop (i.min (vec.length - 1)) with
    | v :: _ => groupSizeOf charMax v
    | [] => none

/-- Auxiliary for `insertThousands`: `rev` is the remaining digits, rightmost
first; `i` the group being filled and `n` the digits already placed in it. -/
def insertThousandsAux (charMax : Int) (sep : α) (vec : List Int) :
    List α → Nat → Nat → List α
  | [], _, _ => []
  | d :: rest, i, n =>
    match groupSize charMax vec i with
    | none => d :: rest
    | some m =>
      if n + 1 = m && !rest.isEmpty then d :: sep :: insertThousandsAux charMax sep vec rest (i + 1) 0
      else d :: insertThousandsAux charMax sep vec rest i (n + 1)

/-- Insert `sep` into the digit string `ds` (leftmost first) as the grouping
`vec` requires ([facet.num.put.virtuals]/5, [facet.numpunct.virtuals]/3). -/
def insertThousands (charMax : Int) (sep : α) (vec : List Int) (ds : List α) :
    List α :=
  if vec.isEmpty then ds else (insertThousandsAux charMax sep vec ds.reverse 0 0).reverse

/-- [facet.num.get.virtuals]/7: the positions of discarded thousands separators
(number of digits to the right of each, increasing) are consistent with the
grouping `vec` when every group between separators has exactly its size and the
leftmost group is nonempty. -/
def groupingConsistent (charMax : Int) (vec : List Int) (total : Nat)
    (seps : List Nat) : Bool :=
  if vec.isEmpty then seps.isEmpty else
    let rec go : Nat → Nat → List Nat → Bool
      | _, _, [] => true
      | i, prev, p :: rest =>
        match groupSize charMax vec i with
        | none => false
        | some m => if prev < p && p - prev = m then go (i + 1) p rest else false
    match seps with
    | [] => true
    | _ => go 0 0 seps && (seps.getLast?.map (fun p => decide (p < total))).getD true

/-! ## [locale.moneypunct]: the monetary punctuation facet data -/

/-- [locale.moneypunct.general]/1: `money_base::part`. -/
inductive Part where
  /-- `money_base::none`. -/
  | none
  /-- `money_base::space`. -/
  | space
  /-- `money_base::symbol`. -/
  | symbol
  /-- `money_base::sign`. -/
  | sign
  /-- `money_base::value`. -/
  | value
  deriving Repr, DecidableEq, Inhabited

/-- `money_base::pattern { char field[4]; }`: the four components of a
monetary format, in order. -/
abbrev Pattern := List Part

/-- [locale.moneypunct.general]/1: in `field`, each of `symbol`, `sign`,
`value` and either `space` or `none` appears exactly once; `none`, if
present, is not first; `space`, if present, is neither first nor last. -/
def validPattern (p : Pattern) : Bool :=
  p.length = 4 ∧
  p.count Part.symbol = 1 ∧ p.count Part.sign = 1 ∧ p.count Part.value = 1 ∧
  (p.count Part.none = 1 ∧ p.count Part.space = 0 ∨ p.count Part.none = 0 ∧ p.count Part.space = 1) ∧
  (p.count Part.none = 0 ∨ p[0]? ≠ some Part.none) ∧
  (p.count Part.space = 0 ∨ (p[0]? ≠ some Part.space ∧ p[3]? ≠ some Part.space))

/-- [locale.moneypunct]/1, [locale.moneypunct.virtuals]: the
`moneypunct<charT, Intl>` facet; fields are the results of the virtual
functions, the public members return them ([locale.moneypunct.members]). -/
structure Moneypunct (α : Type) where
  /-- `intl`: the `International` template argument. -/
  intl : Bool
  /-- `do_decimal_point()` ([locale.moneypunct.virtuals]/1). -/
  do_decimal_point : α
  /-- `do_thousands_sep()` (/2). -/
  do_thousands_sep : α
  /-- `do_grouping()` (/3). -/
  do_grouping : List Int
  /-- `do_curr_symbol()` (/4). -/
  do_curr_symbol : List α
  /-- `do_positive_sign()` (/5). -/
  do_positive_sign : List α
  /-- `do_negative_sign()` (/5). -/
  do_negative_sign : List α
  /-- `do_frac_digits()` (/6). -/
  do_frac_digits : Int
  /-- `do_pos_format()` (/7). -/
  do_pos_format : Pattern
  /-- `do_neg_format()` (/7). -/
  do_neg_format : Pattern
  /-- Both patterns are valid. -/
  valid_pos : validPattern do_pos_format = true
  /-- Both patterns are valid. -/
  valid_neg : validPattern do_neg_format = true
  deriving Repr

instance (α) [Inhabited α] : Inhabited (Moneypunct α) where
  default :=
    { intl := false, do_decimal_point := default, do_thousands_sep := default,
      do_grouping := [], do_curr_symbol := [], do_positive_sign := [],
      do_negative_sign := [], do_frac_digits := 0,
      do_pos_format := [.symbol, .sign, .none, .value],
      do_neg_format := [.symbol, .sign, .none, .value],
      valid_pos := by decide, valid_neg := by decide }

/-- [locale.moneypunct.virtuals]/7: the pattern `{ symbol, sign, none, value }`
returned by the required specializations. -/
def patternSymbolSignNoneValue : Pattern := [.symbol, .sign, .none, .value]

theorem patternSymbolSignNoneValue_valid : validPattern patternSymbolSignNoneValue = true := by
  decide

/-- [locale.moneypunct.byname]: `moneypunct_byname<charT, Intl>`, constructed
from the implementation-defined mapping from locale names to facet data
([locale.category]). -/
def moneypunctByName (α : Type) (name : String) (intl : Bool)
    (data : Bool → String → Moneypunct α) : Moneypunct α := data intl name

/-! ## [locale]: a locale as a bundle of facets (minimal local definition) -/

/-- [locale.general]/2: a locale is a set of facets. Only the facets this unit
uses are represented. -/
structure Locale (α : Type) where
  /-- `use_facet<ctype<charT>>(loc)`. -/
  ctype : CType α
  /-- `use_facet<numpunct<charT>>(loc)`. -/
  numpunct : Numpunct α
  /-- `use_facet<moneypunct<charT, Intl>>(loc)` for `intl = Intl`. -/
  moneypunct : Bool → Moneypunct α

/-! ## [ios.base]: `ios_base` (minimal local definition) -/

/-- [ios.base]: the stream base of which the facets receive a reference:
`flags()`, `precision()`, `width()` and `getloc()`. -/
structure IosBase (α : Type) where
  flags : Fmtflags := {}
  /-- `str.precision()`; `none` models "not specified". -/
  precision : Nat := 6
  /-- `str.width()`. -/
  width : Nat := 0
  /-- `str.getloc()`. -/
  loc : Locale α

/-- `str.width(w)`: sets the width, keeping every other member. -/
def IosBase.setWidth (str : IosBase α) (w : Nat) : IosBase α :=
  { flags := str.flags, precision := str.precision, width := w, loc := str.loc }

/-- `str.flags(f)`: sets the flags, keeping every other member. -/
def IosBase.setFlags (str : IosBase α) (f : Fmtflags) : IosBase α :=
  { flags := f, precision := str.precision, width := str.width, loc := str.loc }

theorem IosBase.setWidth_flags (str : IosBase α) (w : Nat) : (str.setWidth w).flags = str.flags := rfl

theorem IosBase.setFlags_width (str : IosBase α) (f : Fmtflags) : (str.setFlags f).width = str.width := rfl

/-! ## The `src`/`atoms` tables of [facet.num.get.virtuals]/5 and
[locale.money.get.virtuals]/4 -/

/-- `static const char src[] = "0123456789abcdefpxABCDEFPX+-";` -/
def srcChars : List Char := "0123456789abcdefpxABCDEFPX+-".toList

theorem srcChars_length : srcChars.length = 28 := by decide

/-- `char_type atoms[sizeof(src)]`: the widened `src` characters. -/
def atomsOf (α : Type) (ct : CType α) : List α := srcChars.map ct.widen

/-- Auxiliary for `charOf`: walk `atoms` and `src` in parallel. -/
def charOfAux {α : Type} [BEq α] (ct : CType α) (c : α) : List α → List Char → Char
  | [], _ => '\x00'
  | _ :: as, s :: ss => if ct.widen s == c then s else charOfAux ct c as ss
  | _ :: _, [] => '\x00'

/-- `src[find(atoms, atoms + sizeof(src) - 1, ct) - atoms]`: the `char` whose
widening is `c`, or the terminating `'\0'` when none is. -/
def charOf (α : Type) [BEq α] (ct : CType α) (c : α) : Char :=
  charOfAux ct c (atomsOf α ct) srcChars

theorem charOfAux_widen {ct : CType Char} {c : Char} (hinj : ∀ x y : Char, ct.widen x = ct.widen y → x = y) :
    ∀ (as : List Char), c ∈ as → charOfAux ct (ct.widen c) (as.map ct.widen) as = c := by
  intro as
  induction as with
  | nil => intro h; simp at h
  | cons d ds ih =>
    intro h
    simp only [List.map_cons, charOfAux]
    by_cases hd : ct.widen d == ct.widen c
    · rw [ite_eq_left hd]; cases h with
      | head => rfl
      | tail _ h' => exact hinj _ _ (by simpa using hd)
    · rw [ite_eq_right hd]; cases h with
      | head => simp at hd
      | tail _ h' => exact ih h'

theorem charOf_widen {ct : CType Char} {c : Char}
    (hinj : ∀ x y : Char, ct.widen x = ct.widen y → x = y) (h : c ∈ srcChars) :
    charOf Char ct (ct.widen c) = c := charOfAux_widen hinj srcChars h

theorem charOf_widen_char (c : Char) (h : c ∈ srcChars) :
    charOf Char ctypeChar (ctypeChar.widen c) = c := charOfAux_widen (fun _ _ h => h) srcChars h
