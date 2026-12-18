import CppStd.Text.Part04.Common
import CppStd.Text.Part04.Error

/-!
# [re.general] General and [re.req] Requirements for regular expression traits
-/
namespace CppStd.Text.Part04

/-! ## [re.general] -/

/-- [re.general]/1: the components described by [re] let programs perform
operations involving regular expression matching and searching. -/
def RegexLibrary.summary : List String :=
  ["re.req", "re.const", "re.badexp", "re.traits", "re.regex", "re.submatch", "re.results",
    "re.alg", "re.iter", "re.grammar"]

/-- [re.general]/2 (Table [re.summary]): the components described by the
regular expression library: the basic regex class template and its traits,
two specializations for `char` and `wchar_t`, match results, algorithms and
two iterator types. -/
def RegexLibrary.components : List String :=
  ["basic_regex", "regex_traits", "regex", "wregex", "match_results", "sub_match",
    "regex_match", "regex_search", "regex_replace", "regex_iterator", "regex_token_iterator"]

/-- Table [re.summary] lists eleven components. -/
theorem RegexLibrary.components_length : RegexLibrary.components.length = 11 := by rfl

/-- Every component is named. -/
theorem RegexLibrary.components_all_ne_nil : ∀ c ∈ RegexLibrary.components, c ≠ "" := by
  decide

/-- [re.general]/3: "ECMA-262" denotes the ECMAScript Language Specification,
Standard Ecma-262. -/
def ECMA262 : String := "Standard ECMA-262"

/-! ## [re.req] Requirements -/

/- [re.req]/1–3: `X`, a traits class for the character container type
`charT`, provides the types and functions `basic_regex<CharT, Traits>` needs. -/

/-- [re.req]/4: the values used in the requirements. -/
structure RegexTraitsEnv (X charT : Type) where
  /-- `u`: an object of type `X`. -/
  u : X
  /-- `v`: an object of type `const X`. -/
  v : X
  /-- `p`: a value of type `const charT*`. -/
  p : List charT
  /-- `c`: a value of type `const charT`. -/
  c : charT
  /-- `s`: an object of type `X::string_type`. -/
  s : List charT
  /-- `cs`: an object of type `const X::string_type`. -/
  cs : List charT
  /-- `b`: a value of type `bool`. -/
  b : Bool
  /-- `I`: a value of type `int`. -/
  I : Int
  /-- `cl`: an object of type `X::char_class_type`. -/
  cl : Nat
  /-- `loc`: an object of type `X::locale_type`. -/
  loc : Unit

/-- The null character, to which `X::length` looks. -/
def zeroChar : Char := '\x00'

/-- Locale-dependent collation data referenced by the [re.req] semantics:
the collation order of sequences, the order of sort keys, the membership of
characters in class combinations, the recognized class and collating-element
names, and the numeric values of digit characters. -/
structure Collation (charT cl : Type) where
  /-- Collation order of the locale on sequences ([re.req]/13). -/
  collate : List charT → List charT → Ordering
  /-- Case-insensitive collation order ([re.req]/14). -/
  collateNoCase : List charT → List charT → Ordering
  /-- Strict order on the sort keys produced by `transform`. -/
  ltKey : List charT → List charT → Prop
  /-- Members of each character-class combination ([re.req]/17]). -/
  members : cl → List charT
  /-- Recognized character-class names, lower-case ([re.req]/16). -/
  classNames : List (List charT)
  /-- Names of collating elements ([re.req]/15). -/
  collatingNames : List (List charT)
  /-- Numeric value of a digit character, if it is one ([re.req]/18). -/
  digitVal : charT → Option Nat
  /-- Case folding of a character ([re.req], `lookup_classname` with `b`). -/
  lower : charT → charT

/-- Two characters are equivalent iff they collate equally as single-element
sequences; `translate` maps equivalent characters to the same character. -/
def Equivalent (K : Collation charT cl) (c d : charT) : Prop :=
  K.collate [c] [d] = Ordering.eq

/-- Two characters are case-equivalent iff they collate equally ignoring
case; `translate_nocase` maps them to the same character. -/
def CaseEquivalent (K : Collation charT cl) (c d : charT) : Prop :=
  K.collateNoCase [c] [d] = Ordering.eq

/-- Sequence `g` sorts before `h`. -/
def SortsBefore (K : Collation charT cl) (g h : List charT) : Prop :=
  K.collate g h = Ordering.lt

/-- Sequence `g` sorts before `h` when case is not considered. -/
def SortsBeforeNoCase (K : Collation charT cl) (g h : List charT) : Prop :=
  K.collateNoCase g h = Ordering.lt

/-- Whether `s` names a valid collating element. -/
def IsValidCollatingElement (K : Collation charT cl) (s : List charT) : Prop :=
  s ∈ K.collatingNames

/-- Whether `s` is the name of a character class recognized by the traits. -/
def IsClassName (K : Collation charT cl) (s : List charT) : Prop :=
  s.map K.lower ∈ K.classNames

/-- Whether `c` is a member of one of the character classes `cl`. -/
def MemberOfSomeClass (K : Collation charT cl) (c : charT) (classes : cl) : Prop :=
  c ∈ K.members classes

/-- Whether `c` is a valid digit with value `< i` in base `i`. -/
def IsDigitInBase (K : Collation charT cl) (c : charT) (i : Int) : Prop :=
  ∃ d, K.digitVal c = some d ∧ (d : Int) < i

/-- Whether the sort key `a` sorts before the sort key `b`. -/
def SortKeyLt (K : Collation charT cl) (a b : List charT) : Prop := K.ltKey a b

/-- [re.req]/5: a traits class `X` meets the requirements if the following
types and expressions are well-formed with the specified semantics. -/
structure RegexTraits (X charT : Type) where
  /-- `X::char_type` is `charT`, the character container type ([re.req]/6). -/
  char_type : Type
  char_type_eq : char_type = charT
  /-- `X::string_type` is `basic_string<charT>` ([re.req]/7). -/
  string_type : Type
  string_type_eq : string_type = List charT
  /-- `X::locale_type`: a copy constructible type representing the locale
  ([re.req]/8). -/
  locale_type : Type
  /-- `X::char_class_type`: a bitmask type representing a character
  classification ([re.req]/9). -/
  char_class_type : Type
  /-- The locale-dependent collation data. -/
  coll : Collation charT char_class_type
  /-- Bitwise `or` of class types: membership in either class. -/
  orClass : char_class_type → char_class_type → char_class_type
  /-- `0`: no class. -/
  zeroClass : char_class_type
  /-- `X::length(p)`: the smallest `i` such that `p[i] == 0` ([re.req]/10). -/
  length : List charT → Nat
  /-- The null character `charT()` of the character container type. -/
  null : charT
  /-- `v.translate(c)` ([re.req]/11). -/
  translate : X → charT → charT
  /-- `v.translate_nocase(c)` ([re.req]/12). -/
  translate_nocase : X → charT → charT
  /-- `v.transform(F1, F2)` ([re.req]/13). -/
  transform : X → List charT → List charT
  /-- `v.transform_primary(F1, F2)` ([re.req]/14). -/
  transform_primary : X → List charT → List charT
  /-- `v.lookup_collatename(F1, F2)` ([re.req]/15). -/
  lookup_collatename : X → List charT → List charT
  /-- `v.lookup_classname(F1, F2, b)` ([re.req]/16). -/
  lookup_classname : X → List charT → Bool → char_class_type
  /-- `v.isctype(c, cl)` ([re.req]/17). -/
  isctype : X → charT → char_class_type → Bool
  /-- `v.value(c, I)` ([re.req]/18). -/
  value : X → charT → Int → Int
  /-- The locale type. -/
  Locale : Type
  /-- `u.imbue(loc)` ([re.req]/19): the new traits object and the previous
  locale. -/
  imbue : X → Locale → X × Locale
  /-- `v.getloc()` ([re.req]/20). -/
  getloc : X → Locale
  /-- `X::length(p)` returns the smallest `i` with `p[i] == 0`. -/
  length_min : ∀ p i (h : i < p.length), p.get ⟨i, h⟩ = null →
    (∀ j (hj : j < i), p.get ⟨j, by omega⟩ ≠ null) → length p = i
  /-- `v.translate`: for any `d` equivalent to `c`, `translate(c) = translate(d)`. -/
  translate_spec : ∀ (v : X) c d, Equivalent coll c d → translate v c = translate v d
  /-- `v.translate_nocase`: for all `C` case-equivalent to `c`,
  `translate_nocase(c) = translate_nocase(C)`. -/
  translate_nocase_spec : ∀ (v : X) c d, CaseEquivalent coll c d →
    translate_nocase v c = translate_nocase v d
  /-- `v.transform`: if `[G1, G2)` sorts before `[H1, H2)` then
  `transform(G) < transform(H)`. -/
  transform_spec : ∀ (v : X) g h, SortsBefore coll g h →
    SortKeyLt coll (transform v g) (transform v h)
  /-- `v.transform_primary`: as `transform`, ignoring case. -/
  transform_primary_spec : ∀ (v : X) g h, SortsBeforeNoCase coll g h →
    SortKeyLt coll (transform_primary v g) (transform_primary v h)
  /-- `v.lookup_collatename`: empty iff not a valid collating element. -/
  lookup_collatename_spec : ∀ (v : X) s,
    lookup_collatename v s = [] ↔ ¬ IsValidCollatingElement coll s
  /-- `v.lookup_classname`: `0` if not a class name; the value is independent
  of the case of the characters; class types can be `or`ed. -/
  lookup_classname_spec : ∀ (v : X) s b, ¬ IsClassName coll s →
    lookup_classname v s b = zeroClass
  /-- `v.isctype`: true iff `c` is a member of one of the classes. -/
  isctype_spec : ∀ (v : X) c classes, isctype v c classes = true ↔ MemberOfSomeClass coll c classes
  /-- `v.value(c, I)`: the digit value in base `I` (8, 10 or 16), or `-1`. -/
  value_spec : ∀ (v : X) c i, i = 8 ∨ i = 10 ∨ i = 16 →
    (value v c i = -1 ↔ ¬ IsDigitInBase coll c i)
  /-- `u.imbue(loc)`: returns the previous locale. -/
  imbue_spec : ∀ (u : X) loc, (imbue u loc).2 = getloc u
  /-- `v.getloc()`: after `imbue(loc)` the current locale is `loc`. -/
  getloc_spec : ∀ (u : X) loc, getloc (imbue u loc).1 = loc
  /-- Values returned from `lookup_classname` can be bitwise `or`ed: the
  result represents membership in either class ([re.req]/24). -/
  orClass_spec : ∀ (v : X) c a b, isctype v c (orClass a b) = (isctype v c a || isctype v c b)
  /-- The value returned by `lookup_classname` is independent of the case of
  the characters in the sequence ([re.req]/24). -/
  lookup_classname_case : ∀ (v : X) s b, lookup_classname v (s.map coll.lower) b = lookup_classname v s b
  /-- With `b` true the bitmask is suitable for matching characters without
  regard to their case: case-equivalent characters get the same `isctype`
  result ([re.req]/24). -/
  lookup_classname_nocase : ∀ (v : X) s c d, CaseEquivalent coll c d →
    isctype v c (lookup_classname v s true) = isctype v d (lookup_classname v s true)

/-- [re.req]/10: the smallest `i` with `p[i] == 0`, linear in `i`. -/
def ntctsLength (p : List Char) : Nat := p.idxOf zeroChar

theorem ntctsLength_spec : ∀ (p : List Char) (i : Nat) (h : i < p.length),
    p.get ⟨i, h⟩ = zeroChar →
    (∀ j (hj : j < i), p.get ⟨j, by omega⟩ ≠ zeroChar) → ntctsLength p = i := by
  intro p
  induction p with
  | nil => intro i h; simp at h
  | cons a p ih =>
    intro i
    cases i with
    | zero =>
      intro _ h0 _
      simp [ntctsLength, ← h0, List.idxOf_cons_self]
    | succ k =>
      intro hlt h0 hmin
      have hne : a ≠ zeroChar := hmin 0 (by omega)
      simp only [ntctsLength, List.idxOf_cons, hne, beq_iff_eq]
      rw [List.get_cons_succ] at h0
      rw [List.length_cons] at hlt
      rw [show List.idxOf zeroChar p = ntctsLength p by rfl,
        ih k (by omega) h0 (fun j hj => by
          have h := hmin (j + 1) (by omega)
          rwa [List.get_cons_succ] at h)]
      simp

/-- The trivial collation used for the model traits below: equality order,
singleton membership, one class name, one collating element, decimal digits. -/
def modelCollation : Collation Char Nat where
  collate a b := if a = b then Ordering.eq else Ordering.lt
  collateNoCase a b := if a = b then Ordering.eq else Ordering.lt
  ltKey a b := a ≠ b
  members _ := ['a']
  classNames := [lit "alpha"]
  collatingNames := [lit "ch"]
  digitVal c := if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none
  lower c := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

theorem modelCollate_eq (a b : List Char) : modelCollation.collate a b = Ordering.eq ↔ a = b := by
  simp [modelCollation]

/-- The character `n + 32` for an upper-case letter is valid. -/
theorem charOfNatShift (c : Char) (h : c ≤ 'Z') : (Char.ofNat (c.toNat + 32)).toNat = c.toNat + 32 := by
  have h2 : c.toNat ≤ 'Z'.toNat := h
  have hz : 'Z'.toNat = 90 := rfl
  rw [Char.ofNat, dite_eq_left (by rw [Nat.isValidChar]; omega)]
  simp [Char.ofNatAux, UInt32.toNat_ofNatLT]
  omega

/-- Case folding is idempotent. -/
theorem modelLower_idem (c : Char) : modelCollation.lower (modelCollation.lower c) = modelCollation.lower c := by
  simp only [modelCollation]
  by_cases h : 'A' ≤ c ∧ c ≤ 'Z'
  · have hn := charOfNatShift c h.2
    have h1 : 'A'.toNat ≤ c.toNat := h.1
    have h2 : c.toNat ≤ 'Z'.toNat := h.2
    rw [ite_eq_left h, ite_eq_right (by
      change ¬ ('A'.toNat ≤ (Char.ofNat (c.toNat + 32)).toNat ∧
        (Char.ofNat (c.toNat + 32)).toNat ≤ 'Z'.toNat)
      rw [hn]
      have : 'A'.toNat = 65 := rfl
      have : 'Z'.toNat = 90 := rfl
      omega)]
  · simp only [ite_eq_right h]

theorem modelCollate_lt (a b : List Char) : modelCollation.collate a b = Ordering.lt ↔ a ≠ b := by
  simp [modelCollation]

/-- [re.req]/33 note: a traits class over `char` with the trivial collation
meets the [re.req] requirements; this is the model of
`regex_traits<char>` / `regex_traits<wchar_t>` being valid. -/
def regexTraitsChar : RegexTraits Unit Char where
  char_type := Char
  char_type_eq := rfl
  string_type := List Char
  string_type_eq := rfl
  locale_type := Unit
  char_class_type := Nat
  coll := modelCollation
  orClass a b := max a b
  zeroClass := 0
  length := ntctsLength
  null := zeroChar
  translate _ c := c
  translate_nocase _ c := c
  transform _ s := s
  transform_primary _ s := s
  lookup_collatename _ s := if s = lit "ch" then lit "ch" else []
  lookup_classname _ s _ := if s.map modelCollation.lower = lit "alpha" then 1 else 0
  isctype _ c _ := decide (c = 'a')
  value _ c i :=
    match modelCollation.digitVal c with
    | some d => if (d : Int) < i then (d : Int) else -1
    | none => -1
  Locale := Unit
  imbue _ loc := ((), loc)
  getloc _ := ()
  length_min := fun p i h h0 hmin => ntctsLength_spec p i h h0 hmin
  translate_spec _ _ _ h := by
    have : [(_ : Char)] = [_] := modelCollate_eq _ _ |>.1 h
    simp only [List.cons.injEq] at this
    exact this.1
  translate_nocase_spec _ _ _ h := by
    have : [(_ : Char)] = [_] := modelCollate_eq _ _ |>.1 h
    simp only [List.cons.injEq] at this
    exact this.1
  transform_spec _ g h hs := by
    simp only [SortsBefore, SortKeyLt, modelCollation] at hs ⊢
    simpa using (modelCollate_lt g h).1 hs
  transform_primary_spec _ g h hs := by
    simp only [SortsBeforeNoCase, SortKeyLt, modelCollation] at hs ⊢
    simpa using (modelCollate_lt g h).1 hs
  lookup_collatename_spec _ s := by
    have hne : lit "ch" ≠ [] := by decide
    by_cases hs : s = lit "ch"
    · simp [hs, IsValidCollatingElement, modelCollation, hne]
    · simp [hs, IsValidCollatingElement, modelCollation]
  lookup_classname_spec _ s _ hs := by
    simp only [IsClassName, modelCollation] at hs
    have hs' : s.map modelCollation.lower ≠ lit "alpha" := fun h => hs (h ▸ List.mem_cons_self)
    simp [hs']
  isctype_spec _ c _ := by
    simp [MemberOfSomeClass, modelCollation]
  value_spec _ c i _hi := by
    simp only [IsDigitInBase]
    cases hd : modelCollation.digitVal c with
    | none => simp
    | some d =>
      by_cases hlt : (d : Int) < i
      · simp [hlt]
      · simp [hlt]
  imbue_spec _ _ := rfl
  getloc_spec _ _ := rfl
  orClass_spec _ _ _ _ := by
    simp
  lookup_classname_case _ s _ := by
    simp only [List.map_map, Function.comp_def, modelLower_idem]
  lookup_classname_nocase _ _ c d h := by
    have hcd : [c] = [d] := modelCollate_eq _ _ |>.1 h
    simp only [List.cons.injEq] at hcd
    simp only [hcd.1]

/-- [re.req]/33: `regex_traits<char>` meets the requirements (modeled by
`regexTraitsChar`). -/
theorem regexTraitsMeetsRequirements : Nonempty (RegexTraits Unit Char) :=
  ⟨regexTraitsChar⟩


/-! ## [re.req]/1–4: purpose and notation -/

/-- [re.req]/1: a traits class `X` for character container type `charT` meets
the regular expression traits requirements when it is a `RegexTraits`. -/
def MeetsRegexTraitsRequirements (X charT : Type) : Prop := Nonempty (RegexTraits X charT)

/-- [re.req]/2: `basic_regex<CharT, Traits>` is parameterized on the traits
class, which provides the member typedef-names and functions whose semantics
this subclause defines. -/
structure BasicRegexTemplate (charT Traits : Type) where
  /-- The `traits` template parameter. -/
  traits : Traits

/-- [re.req]/3: to specialize `basic_regex` for a character container `CharT`
and a traits class `Traits`, use `basic_regex<CharT, Traits>`. -/
def basicRegex (charT Traits : Type) := BasicRegexTemplate charT Traits

/-- [re.req]/4: the notation used in the requirements — `X`, `u`, `v`, `p`,
`I1`/`I2`, `F1`/`F2`, `c`, `s`, `cs`, `b`, `I`, `cl`, `loc` — is given by
`RegexTraitsEnv`; the forward-iterator ranges `[F1, F2)` are pairs of
positions. -/
def IteratorRange : Type := Nat × Nat

/-- The sequence designated by a forward-iterator range `[F1, F2)`. -/
def IteratorRange.designates (r : IteratorRange) (s : List charT) : List charT :=
  (s.drop r.1).take (r.2 - r.1)

theorem IteratorRange.designates_le (r : IteratorRange) (s : List charT) :
    (r.designates s).length ≤ r.2 - r.1 := by
  simp [IteratorRange.designates]
  omega

end CppStd.Text.Part04
