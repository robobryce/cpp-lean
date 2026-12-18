import CppStd.Text.Part05.Constants
/-!
# [re.traits]: class template `regex_traits`

The locale facets `ctype` and `collate` ([category.ctype],
[category.collate]) and `char_traits` ([char.traits]) are owned by other
subclauses; they appear here as parameters.
-/

namespace CppStd.Text.Part05

/-! ## Parameters owned by other subclauses -/

/-- [category.ctype] (`ctype_base`): the elementary character
classifications that a `ctype_base::mask` can hold. -/
inductive CtypeCat where
  | space | print | cntrl | upper | lower | alpha | digit | punct | xdigit | blank
  deriving Repr, DecidableEq, Inhabited

/-- [category.ctype]: a `ctype_base::mask` value, as the set of elementary
classifications set in it. -/
abbrev CtypeMask := List CtypeCat

/-- [category.ctype]: the named `ctype_base` mask constants;
`alnum = alpha | digit` and `graph = alnum | punct`. -/
inductive CtypeBase where
  | alnum | alpha | blank | cntrl | digit | graph | lower | print | punct | space | upper
  | xdigit
  deriving Repr, DecidableEq, Inhabited

/-- [category.ctype]: the value of each `ctype_base` constant. -/
def CtypeBase.mask : CtypeBase → CtypeMask
  | .alnum => [.alpha, .digit]
  | .alpha => [.alpha]
  | .blank => [.blank]
  | .cntrl => [.cntrl]
  | .digit => [.digit]
  | .graph => [.alpha, .digit, .punct]
  | .lower => [.lower]
  | .print => [.print]
  | .punct => [.punct]
  | .space => [.space]
  | .upper => [.upper]
  | .xdigit => [.xdigit]

/-- Set inclusion of masks. -/
def CtypeMask.subset (a b : CtypeMask) : Bool := a.all (b.contains ·)

/-- Set equality of masks. -/
def CtypeMask.same (a b : CtypeMask) : Bool := a.subset b && b.subset a

/-- [locale.ctype] (owned by the localization library): the part of a
`ctype<charT>` facet that `regex_traits` uses. -/
structure CtypeFacet (C : Type) where
  /-- `is(m, c)`: whether `c` has a classification set in `m`. -/
  is : CtypeMask → C → Bool
  /-- `tolower(c)`. -/
  tolower : C → C
  /-- `widen(ch)`. -/
  widen : Char → C

/-- [locale.collate], [locale.collate.byname] (owned by the localization
library): the part of a `collate<charT>` facet that `regex_traits` uses. -/
structure CollateFacet (C : Type) where
  /-- `transform(low, high)`: the sort key of a character sequence. -/
  transform : List C → List C
  /-- Whether the facet's dynamic type is `collate_byname<charT>`. -/
  isByname : Bool
  /-- [re.traits]/7: the primary sort key obtained from a `transform`
  result, when "the form of the sort key ... is known and can be converted
  into a primary sort key" (implementation-specific). -/
  primaryOfKey : List C → Option (List C)

/-- [locale] (owned by the localization library): locales and the facets
they hold. -/
structure LocaleEnv (C : Type) where
  /-- `std::locale`. -/
  Locale : Type
  /-- `use_facet<ctype<charT>>(loc)`. -/
  ctype : Locale → CtypeFacet C
  /-- `use_facet<collate<charT>>(loc)`. -/
  collate : Locale → CollateFacet C

/-- [char.traits.require]: `char_traits<charT>::length(p)` for the character
sequence `s` starting at `p`: "the smallest `i` such that `p[i] == 0`"
(`nul` is `charT()`). -/
def charTraitsLength {C : Type} [DecidableEq C] (nul : C) (s : List C) : Nat :=
  (s.takeWhile (· ≠ nul)).length

/-- A pointer `p` to a null-terminated sequence: the characters from `p` up
to the end of its array. [re.regex.construct]/2 requires
`[p, p + char_traits<charT>::length(p))` to be a valid range, i.e. that a
terminator exists. -/
def hasTerminator {C : Type} [DecidableEq C] (nul : C) (s : List C) : Bool := s.contains nul

/-- The characters of the null-terminated sequence at `p`:
`[p, p + char_traits<charT>::length(p))`. -/
def ntbs {C : Type} [DecidableEq C] (nul : C) (s : List C) : List C := s.takeWhile (· ≠ nul)

/-- `ntbs` has `charTraitsLength` characters, none of them the terminator. -/
theorem ntbs_spec {C : Type} [DecidableEq C] (nul : C) (s : List C) :
    (ntbs nul s).length = charTraitsLength nul s ∧ nul ∉ ntbs nul s := by
  refine ⟨rfl, ?_⟩
  unfold ntbs
  induction s with
  | nil => simp
  | cons a as ih =>
    by_cases h : a = nul
    · simp [List.takeWhile, h]
    · have h' : ¬ nul = a := fun e => h e.symm
      simp only [decide_not] at ih
      simp [List.takeWhile, h, h']
      exact ih

/-! ## Table [re.traits.classnames] -/

/-- Table [re.traits.classnames]: one row. -/
structure ClassnameRow where
  /-- Narrow character name, e.g. `"alnum"`. -/
  narrow : String
  /-- Wide character name, e.g. `L"alnum"` (the same characters, widened). -/
  wide : String
  /-- Corresponding `ctype_base::mask` value. -/
  mask : CtypeBase
  deriving Repr, DecidableEq

/-- Table [re.traits.classnames]: character class names and corresponding
`ctype` masks. -/
def classnamesTable : List ClassnameRow :=
  [⟨"alnum", "alnum", .alnum⟩,
   ⟨"alpha", "alpha", .alpha⟩,
   ⟨"blank", "blank", .blank⟩,
   ⟨"cntrl", "cntrl", .cntrl⟩,
   ⟨"digit", "digit", .digit⟩,
   ⟨"d", "d", .digit⟩,
   ⟨"graph", "graph", .graph⟩,
   ⟨"lower", "lower", .lower⟩,
   ⟨"print", "print", .print⟩,
   ⟨"punct", "punct", .punct⟩,
   ⟨"space", "space", .space⟩,
   ⟨"s", "s", .space⟩,
   ⟨"upper", "upper", .upper⟩,
   ⟨"w", "w", .alnum⟩,
   ⟨"xdigit", "xdigit", .xdigit⟩]

#guard classnamesTable.length == 15
#guard classnamesTable.all fun r => r.narrow == r.wide

/-! ## Implementation choices -/

/-- [re.traits]/2, /8–/10, /14: what the draft leaves to the implementation
of `regex_traits<charT>`. -/
structure TraitsImpl (C : Type) (L : LocaleEnv C) where
  /-- [re.traits]/2: `char_class_type`, a bitmask type "capable of holding
  an implementation specific set returned by `lookup_classname`". -/
  ClassType : Type
  /-- Bitmask values can be compared. -/
  decEq : DecidableEq ClassType
  /-- `char_class_type()`: the empty bitmask. -/
  none : ClassType
  /-- Bitwise `|`. -/
  or : ClassType → ClassType → ClassType
  /-- Bitwise `&`. -/
  and : ClassType → ClassType → ClassType
  /-- [re.traits]/9: the "unspecified value that represents the character
  classification named by the character sequence", per locale; the `Bool`
  is `icase`. -/
  classOfName : L.Locale → List C → Bool → ClassType
  /-- [re.traits]/12: the exposition-only `convert`: the `ctype_base::mask`
  in which each value corresponding to a value in `f` named in Table
  [re.traits.classnames] is set. -/
  convert : ClassType → CtypeMask
  /-- [re.traits]/8: the characters representing the collating element
  named by a sequence; empty when it is not a valid collating element. -/
  collatingElement : L.Locale → List C → List C
  /-- [re.traits]/14: the value of a character as a digit (in bases up to
  16), if it is one. -/
  digit : C → Option Nat

attribute [instance] TraitsImpl.decEq

/-- The constraints the draft places on those choices. -/
structure TraitsImpl.Conforming {C : Type} {L : LocaleEnv C} (T : TraitsImpl C L) : Prop where
  /-- [bitmask.types]: `x & x == x`. -/
  and_self : ∀ x, T.and x x = x
  /-- [re.traits]/12: `convert(f | g)` has exactly the values set in
  either. -/
  convert_or : ∀ f g cat, cat ∈ T.convert (T.or f g) ↔ cat ∈ T.convert f ∨ cat ∈ T.convert g
  /-- [re.traits]/12: the empty bitmask converts to the empty mask. -/
  convert_none : T.convert T.none = []
  /-- [re.traits]/9: "The value returned shall be independent of the case
  of the characters in the character sequence." -/
  name_case : ∀ loc name icase,
    T.classOfName loc (name.map (L.ctype loc).tolower) icase = T.classOfName loc name icase
  /-- [re.traits]/10: at least the names in Table [re.traits.classnames]
  shall be recognized (for `char` the narrow names, for `wchar_t` the wide
  names; both are the widened characters of the name). -/
  recognized : ∀ loc, ∀ row ∈ classnamesTable, ∀ icase,
    T.classOfName loc (row.narrow.toList.map (L.ctype loc).widen) icase ≠ T.none
  /-- Table [re.traits.classnames], [re.traits]/12: a recognized table name
  (case honoured) converts to a mask with the corresponding `ctype_base`
  value set. -/
  table_mask : ∀ loc, ∀ row ∈ classnamesTable,
    CtypeMask.subset row.mask.mask
      (T.convert (T.classOfName loc (row.narrow.toList.map (L.ctype loc).widen) false)) = true
  /-- [re.traits]/14: digit values are those of bases up to 16. -/
  digit_lt : ∀ c d, T.digit c = some d → d < 16

/-! ## The class -/

/-- [re.traits] synopsis: the state of a `regex_traits<charT>` object — the
locale in use ([re.traits]/15–/18). -/
structure RegexTraits {C : Type} (L : LocaleEnv C) where
  /-- The imbued locale, or the global locale at construction. -/
  loc : L.Locale

namespace RegexTraits
variable {C : Type} {L : LocaleEnv C}

/-- [re.traits] synopsis `regex_traits()`; [re.traits]/17–/18: the locale
is "the global locale in effect at the time of construction". -/
def ctor (globalLocale : L.Locale) : RegexTraits L := ⟨globalLocale⟩

/-- [re.traits]/3: `static size_t length(const char_type* p)` returns
`char_traits<charT>::length(p)`. -/
def length [DecidableEq C] (nul : C) (p : List C) : Nat := charTraitsLength nul p

/-- [re.traits]/4: `translate(c)` returns `c`. -/
def translate (_t : RegexTraits L) (c : C) : C := c

/-- [re.traits]/5: `translate_nocase(c)` returns
`use_facet<ctype<charT>>(getloc()).tolower(c)`. -/
def translateNocase (t : RegexTraits L) (c : C) : C := (L.ctype t.loc).tolower c

/-- [re.traits]/6: `transform(first, last)`: as if by
`use_facet<collate<charT>>(getloc()).transform(str.data(), str.data() + str.length())`. -/
def transform (t : RegexTraits L) (s : List C) : List C := (L.collate t.loc).transform s

/-- [re.traits]/7: `transform_primary(first, last)`: the primary sort key
if the collate facet is a `collate_byname<charT>` and the form of its sort
key is known and convertible; "otherwise returns an empty string". -/
def transformPrimary (t : RegexTraits L) (s : List C) : List C :=
  let col := L.collate t.loc
  if col.isByname then (col.primaryOfKey (col.transform s)).getD [] else []

/-- [re.traits]/8: `lookup_collatename(first, last)`. -/
def lookupCollatename (T : TraitsImpl C L) (t : RegexTraits L) (s : List C) : List C :=
  T.collatingElement t.loc s

/-- [re.traits]/8: whether a character sequence is a valid collating
element: exactly when `lookup_collatename` is non-empty. -/
def isCollatingElement (T : TraitsImpl C L) (t : RegexTraits L) (s : List C) : Bool :=
  !(lookupCollatename T t s).isEmpty

/-- [re.traits]/9: `lookup_classname(first, last, icase = false)`. -/
def lookupClassname (T : TraitsImpl C L) (t : RegexTraits L) (s : List C)
    (icase : Bool := false) : T.ClassType :=
  T.classOfName t.loc s icase

/-- [re.traits]/9: "If the name is not recognized then returns
`char_class_type()`": the recognized names are those with a non-empty
result. -/
def recognizesClassname (T : TraitsImpl C L) (t : RegexTraits L) (s : List C) : Bool :=
  lookupClassname T t s != T.none

/-- [re.traits]/11–/12: `isctype(c, f)`, "as if by" the code of /12. -/
def isctype [DecidableEq C] (T : TraitsImpl C L) (t : RegexTraits L) (c : C)
    (f : T.ClassType) : Bool :=
  let m := T.convert f
  let ct := L.ctype t.loc
  if ct.is m c then true
  else if c = ct.widen '_' then
    let x := lookupClassname T t [ct.widen 'w']
    T.and f x = x
  else false

/-- [re.traits]/13: *Preconditions* of `value`: "The value of `radix` is 8,
10, or 16." -/
def valuePre (radix : Int) : Bool := radix == 8 || radix == 10 || radix == 16

/-- [re.traits]/14: `value(ch, radix)`: "The value represented by the digit
`ch` in base `radix` if the character `ch` is a valid digit in base `radix`;
otherwise returns `-1`." -/
def value (T : TraitsImpl C L) (_t : RegexTraits L) (ch : C) (radix : Int) : Int :=
  match T.digit ch with
  | some d => if (d : Int) < radix then d else -1
  | none => -1

/-- [re.traits]/15–/17: `imbue(loc)`: imbues `*this` with `loc` and returns
the previously used locale (the global locale at construction if none was
imbued, otherwise the last argument passed to `imbue`). The pair is
(return value, new state). -/
def imbue (t : RegexTraits L) (loc : L.Locale) : L.Locale × RegexTraits L := (t.loc, ⟨loc⟩)

/-- [re.traits]/18: `getloc()`. -/
def getloc (t : RegexTraits L) : L.Locale := t.loc

/-- [re.traits]/16: *Postconditions* of `imbue`: `getloc() == loc`. -/
theorem getloc_imbue (t : RegexTraits L) (loc : L.Locale) : (t.imbue loc).2.getloc = loc := rfl

/-- [re.traits]/17: `imbue` returns what `getloc()` returned before. -/
theorem imbue_returns (t : RegexTraits L) (loc : L.Locale) : (t.imbue loc).1 = t.getloc := rfl

/-- [re.traits]/17–/18: with no locale imbued, `getloc()` and the first
`imbue` return the global locale in effect at construction. -/
theorem getloc_ctor (g loc : L.Locale) :
    (ctor (L := L) g).getloc = g ∧ ((ctor (L := L) g).imbue loc).1 = g := ⟨rfl, rfl⟩

/-- [re.traits]/17: a second `imbue` returns "the last argument passed to
`imbue`". -/
theorem imbue_imbue (t : RegexTraits L) (l₁ l₂ : L.Locale) :
    ((t.imbue l₁).2.imbue l₂).1 = l₁ := rfl

/-- [re.traits]/14: the result of `value` is `-1` or a digit value below
the radix. -/
theorem value_range (T : TraitsImpl C L) (t : RegexTraits L) (ch : C) (radix : Int) :
    value T t ch radix = -1 ∨ (0 ≤ value T t ch radix ∧ value T t ch radix < radix) := by
  unfold value
  split
  · split
    · right; exact ⟨Int.natCast_nonneg _, by assumption⟩
    · left; rfl
  · left; rfl

/-- [re.traits]/12: a character that the `ctype` facet classifies under the
converted mask is a member. -/
theorem isctype_of_is [DecidableEq C] (T : TraitsImpl C L) (t : RegexTraits L) (c : C)
    (f : T.ClassType) (h : (L.ctype t.loc).is (T.convert f) c = true) :
    isctype T t c f = true := by
  simp [isctype, h]

/-- [re.traits]/12 (second example, in general): for a conforming
implementation the underscore is a member of the class named `w`. -/
theorem isctype_underscore_w [DecidableEq C] (T : TraitsImpl C L) (hT : T.Conforming)
    (t : RegexTraits L) :
    isctype T t ((L.ctype t.loc).widen '_')
      (lookupClassname T t [(L.ctype t.loc).widen 'w']) = true := by
  simp only [isctype]
  split
  · rfl
  · simp [hT.and_self]

/-- [re.traits]/12: a character other than the underscore is a member only
if the `ctype` facet says so. -/
theorem isctype_eq_is [DecidableEq C] (T : TraitsImpl C L) (t : RegexTraits L) (c : C)
    (f : T.ClassType) (h : c ≠ (L.ctype t.loc).widen '_') :
    isctype T t c f = (L.ctype t.loc).is (T.convert f) c := by
  simp only [isctype]
  split <;> simp_all

/-- [re.traits]/8: a valid collating element is represented by "one or more
characters". -/
theorem lookupCollatename_ne_nil (T : TraitsImpl C L) (t : RegexTraits L) (s : List C)
    (h : isCollatingElement T t s = true) : lookupCollatename T t s ≠ [] := by
  intro h'
  simp [isCollatingElement, h'] at h

end RegexTraits

/-! ## [re.traits]/1: the traits requirements -/

/-- [re.req] (owned by the preceding subclause): the operations a regular
expression traits class `X` over `charT = C` provides. Only the signatures
and the `imbue`/`getloc` law are recorded here. -/
structure TraitsClass (C : Type) where
  /-- The traits object type `X`. -/
  X : Type
  /-- `X::locale_type`. -/
  LocaleType : Type
  /-- `X::char_class_type`. -/
  ClassType : Type
  length : List C → Nat
  translate : X → C → C
  translateNocase : X → C → C
  transform : X → List C → List C
  transformPrimary : X → List C → List C
  lookupCollatename : X → List C → List C
  lookupClassname : X → List C → Bool → ClassType
  isctype : X → C → ClassType → Bool
  value : X → C → Int → Int
  imbue : X → LocaleType → LocaleType × X
  getloc : X → LocaleType
  /-- [re.req]: `imbue` "returns the previous locale used by `u`", and
  `getloc` then returns the imbued locale. -/
  imbue_getloc : ∀ u loc, (imbue u loc).1 = getloc u ∧ getloc (imbue u loc).2 = loc

/-- [re.traits]/1: `regex_traits<charT>` provides every operation of a
regular expression traits class ([re.req]); stated for any character type
with a `ctype`/`collate` environment, in particular `char` and `wchar_t`. -/
def regexTraitsClass {C : Type} [DecidableEq C] (nul : C) (L : LocaleEnv C)
    (T : TraitsImpl C L) : TraitsClass C where
  X := RegexTraits L
  LocaleType := L.Locale
  ClassType := T.ClassType
  length := RegexTraits.length nul
  translate := RegexTraits.translate
  translateNocase := RegexTraits.translateNocase
  transform := RegexTraits.transform
  transformPrimary := RegexTraits.transformPrimary
  lookupCollatename := RegexTraits.lookupCollatename T
  lookupClassname := fun t s ic => RegexTraits.lookupClassname T t s ic
  isctype := RegexTraits.isctype T
  value := RegexTraits.value T
  imbue := RegexTraits.imbue
  getloc := RegexTraits.getloc
  imbue_getloc := fun _ _ => ⟨rfl, rfl⟩

/-! ## A sample `regex_traits<char>` in the "C" locale, for the examples -/

namespace Sample

/-- The classic "C" locale classification of ASCII characters (ISO C
`<ctype.h>`), used only for the checks below. -/
def classify (cat : CtypeCat) (c : Char) : Bool :=
  let n := c.toNat
  let upper := 65 ≤ n && n ≤ 90
  let lower := 97 ≤ n && n ≤ 122
  let digit := 48 ≤ n && n ≤ 57
  match cat with
  | .space => n == 32 || (9 ≤ n && n ≤ 13)
  | .print => 32 ≤ n && n ≤ 126
  | .cntrl => n < 32 || n == 127
  | .upper => upper
  | .lower => lower
  | .alpha => upper || lower
  | .digit => digit
  | .punct => (33 ≤ n && n ≤ 126) && !(upper || lower || digit)
  | .xdigit => digit || (65 ≤ n && n ≤ 70) || (97 ≤ n && n ≤ 102)
  | .blank => n == 32 || n == 9

/-- ASCII lower-casing. -/
def lower (c : Char) : Char := if 65 ≤ c.toNat && c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c

/-- The sample locale environment: a single locale. -/
def env : LocaleEnv Char where
  Locale := Unit
  ctype := fun _ => { is := fun m c => m.any (classify · c), tolower := lower, widen := id }
  collate := fun _ => { transform := id, isByname := false, primaryOfKey := fun _ => none }

/-- Bit index of an elementary classification in the sample
`char_class_type`; bit 10 is the extra "underscore" bit of `w`. -/
def catBit : CtypeCat → Nat
  | .space => 0 | .print => 1 | .cntrl => 2 | .upper => 3 | .lower => 4 | .alpha => 5
  | .digit => 6 | .punct => 7 | .xdigit => 8 | .blank => 9

/-- All elementary classifications. -/
def allCats : List CtypeCat :=
  [.space, .print, .cntrl, .upper, .lower, .alpha, .digit, .punct, .xdigit, .blank]

/-- The sample `char_class_type` value for a `ctype_base::mask`. -/
def bitsOf (m : CtypeMask) : Nat := m.foldr (fun cat acc => acc ||| 2 ^ catBit cat) 0

/-- The sample `lookup_classname`. With `icase`, `lower` and `upper` name
the classification `alpha` ([re.traits]/9 footnote). -/
def classOfName (name : List Char) (icase : Bool) : Nat :=
  let n := String.ofList (name.map lower)
  match classnamesTable.find? (·.narrow == n) with
  | none => 0
  | some row =>
    let base := if icase && (row.mask == .lower || row.mask == .upper) then CtypeBase.alpha
                else row.mask
    bitsOf base.mask ||| (if n == "w" then 2 ^ 10 else 0)

/-- The sample implementation of `regex_traits<char>`. -/
def impl : TraitsImpl Char env where
  ClassType := Nat
  decEq := inferInstance
  none := 0
  or := (· ||| ·)
  and := (· &&& ·)
  classOfName := fun _ => classOfName
  convert := fun f => allCats.filter fun cat => f.testBit (catBit cat)
  collatingElement := fun _ s => if s.length == 1 then s else []
  digit := fun c =>
    let n := c.toNat
    if 48 ≤ n && n ≤ 57 then some (n - 48)
    else if 97 ≤ n && n ≤ 102 then some (n - 87)
    else if 65 ≤ n && n ≤ 70 then some (n - 55)
    else none

/-- A sample traits object. -/
def t : RegexTraits env := RegexTraits.ctor ()

/-- Abbreviation used by the checks below; not a draft entity. -/
private def cls (s : String) (icase := false) := RegexTraits.lookupClassname impl t s.toList icase

-- [re.traits]/12, first example: `convert(d | upper) == digit | upper`.
#guard CtypeMask.same (impl.convert (impl.or (cls "d") (cls "upper")))
  (CtypeBase.digit.mask ++ CtypeBase.upper.mask)
-- [re.traits]/12, second example.
#guard RegexTraits.isctype impl t 'A' (cls "w")
#guard RegexTraits.isctype impl t '_' (cls "w")
#guard !RegexTraits.isctype impl t ' ' (cls "w")
-- [re.traits]/9 footnote: with `icase`, `[[:lower:]]` is the same as `[[:alpha:]]`.
#guard cls "lower" true == cls "alpha" true
#guard cls "lower" != cls "alpha"
-- [re.traits]/9: unrecognized names give `char_class_type()`; case of the name is irrelevant.
#guard cls "nosuchclass" == impl.none
#guard cls "ALNUM" == cls "alnum" && cls "Digit" == cls "d"
-- [re.traits]/10 and Table [re.traits.classnames]: every table name is recognized with its mask.
#guard classnamesTable.all fun row =>
  cls row.narrow != impl.none && cls row.narrow true != impl.none &&
  CtypeMask.subset row.mask.mask (impl.convert (cls row.narrow))
-- [re.traits]/12: `_` is not a member of `alnum` itself.
#guard !RegexTraits.isctype impl t '_' (cls "alnum")
-- [re.traits]/14.
#guard RegexTraits.value impl t '7' 8 == 7
#guard RegexTraits.value impl t '8' 8 == -1
#guard RegexTraits.value impl t 'f' 16 == 15
#guard RegexTraits.value impl t 'F' 16 == 15
#guard RegexTraits.value impl t 'a' 10 == -1
#guard RegexTraits.value impl t 'g' 16 == -1
#guard RegexTraits.valuePre 16 && !RegexTraits.valuePre 2
-- [re.traits]/3–/5.
#guard RegexTraits.length '\x00' "abc\x00def".toList == 3
#guard RegexTraits.translate t 'A' == 'A'
#guard RegexTraits.translateNocase t 'A' == 'a'
-- [re.traits]/7: the facet is not a `collate_byname`, so the result is empty.
#guard RegexTraits.transformPrimary t "abc".toList == []
#guard RegexTraits.transform t "abc".toList == "abc".toList

end Sample

end CppStd.Text.Part05
