import CppStd.Text.Part06.Const

/-!
# [re.grammar] Modified ECMAScript regular expression grammar
-/

namespace CppStd.Text.Part06

open SyntaxOptionType

/-! ## [re.grammar]/1–4: the modified grammar -/

/-- [re.grammar]/4: a `ClassName` is a non-empty sequence of
`ClassNameCharacter`s. -/
structure ClassName where
  /-- The characters of the name. -/
  chars : List Char
  /-- [re.grammar]/4: at least one `ClassNameCharacter`. -/
  nonEmpty : chars ≠ []
  deriving Repr, DecidableEq

/-- [re.grammar]/4: `ClassNameCharacter` is any `SourceCharacter` but not
one of `.`, `=` or `:`. -/
def ClassNameCharacter (c : Char) : Prop := c ≠ '.' ∧ c ≠ '=' ∧ c ≠ ':'

/-- [re.grammar]/4: every character of the name is a `ClassNameCharacter`. -/
def ClassName.WellFormed (n : ClassName) : Prop := ∀ c ∈ n.chars, ClassNameCharacter c

instance (c : Char) : Decidable (ClassNameCharacter c) := by
  unfold ClassNameCharacter; infer_instance

instance (n : ClassName) : Decidable (n.WellFormed) := by
  unfold ClassName.WellFormed; infer_instance

/-- [re.grammar]/3: the `ClassAtom` production of ECMA-262 is modified to
`ClassAtom ::= - | ClassAtomNoDash | ClassAtomExClass | ClassAtomCollatingElement
| ClassAtomEquivalence`. -/
inductive ClassAtom where
  /-- `-` -/
  | dash
  /-- `ClassAtomNoDash` -/
  | noDash (c : Char)
  /-- `ClassAtomExClass` -/
  | exClass (name : ClassName)
  /-- `ClassAtomCollatingElement` -/
  | collatingElement (name : ClassName)
  /-- `ClassAtomEquivalence` -/
  | equivalence (name : ClassName)
  deriving Repr, DecidableEq, Inhabited

/-- [re.grammar]/4: the productions added to the ECMAScript grammar. -/
inductive AddedProduction where
  /-- `ClassAtomExClass : "[:" ClassName ":]"` -/
  | exClass
  /-- `ClassAtomCollatingElement : "[." ClassName ".]"` -/
  | collatingElement
  /-- `ClassAtomEquivalence : "[=" ClassName "=]"` -/
  | equivalence
  /-- `ClassName : ClassNameCharacter | ClassNameCharacter ClassName` -/
  | className
  /-- `ClassNameCharacter : SourceCharacter but not one of '.' or '=' or ':'` -/
  | classNameCharacter
  deriving Repr, DecidableEq, Inhabited

/-- [re.grammar]/4: the `ClassAtom` alternatives that are added productions. -/
def ClassAtom.addedProduction : ClassAtom → Option AddedProduction
  | dash | noDash _ => none
  | exClass _ => some AddedProduction.exClass
  | collatingElement _ => some AddedProduction.collatingElement
  | equivalence _ => some AddedProduction.equivalence

/-- [re.grammar]/4: every added production is reachable through exactly one
`ClassAtom` alternative. -/
theorem addedProduction_surjective (p : AddedProduction) (h : p ≠ .className ∧ p ≠ .classNameCharacter) :
    ∃ a : ClassAtom, a.addedProduction = some p := by
  cases p with
  | exClass => exact ⟨ClassAtom.exClass ⟨['a'], by simp⟩, rfl⟩
  | collatingElement => exact ⟨ClassAtom.collatingElement ⟨['a'], by simp⟩, rfl⟩
  | equivalence => exact ⟨ClassAtom.equivalence ⟨['a'], by simp⟩, rfl⟩
  | className => exact absurd rfl h.1
  | classNameCharacter => exact absurd rfl h.2

/-- [re.grammar]/2: the `regex_traits` specialization stored within each
`basic_regex` object as `traits_inst`. The members are those used by the
grammar rules below. -/
structure GrammarTraits (charT : Type) where
  /-- `translate(c)`: the collating-order key of a character. -/
  translate : charT → charT
  /-- `translate_nocase(c)`: the case-folded key of a character. -/
  translate_nocase : charT → charT
  /-- `transform(first, last)`: the sort key of a string (given as a list). -/
  transform : List charT → List charT
  /-- `transform_primary(first, last)`: the primary sort key. -/
  transform_primary : List charT → List charT
  /-- `lookup_collatename(first, last)`: the collating element named by the
  string, or an empty string if none. -/
  lookup_collatename : ClassName → List charT
  /-- `lookup_classname(first, last, icase)`: the character class named by the
  string, or zero if none. -/
  lookup_classname : ClassName → Bool → Nat
  /-- `isctype(c, cls)`: whether `c` is a member of the character class. -/
  isctype : charT → Nat → Bool

/-- [re.grammar]/2: `basic_regex` stores a default-constructed instance of its
`traits` template parameter. -/
class DefaultGrammarTraits (charT : Type) where
  /-- The default-constructed `traits_inst`. -/
  default : GrammarTraits charT

/-- [re.grammar]/2: a `basic_regex` specialization stores its `traits_inst`;
all locale-dependent behaviour is routed through it (the functions below take
`traits_inst` as their only locale parameter). -/
structure BasicRegexSpec (charT : Type) [DefaultGrammarTraits charT] where
  /-- The stored traits instance. -/
  traits_inst : GrammarTraits charT := DefaultGrammarTraits.default
  /-- [re.grammar]/2: it is the default-constructed instance. -/
  traits_default : traits_inst = DefaultGrammarTraits.default

/-! ## [re.grammar]/7–10: validity of the added productions -/

/-- [re.grammar]/7: the names that shall be recognized as valid `ClassName`s. -/
def requiredClassNames : List String :=
  ["alnum", "alpha", "blank", "cntrl", "digit", "graph", "lower", "print", "punct", "space",
    "upper", "xdigit", "d", "s", "w"]

/-- [re.grammar]/7: the shorthand escapes and the character classes they are
equivalent to. -/
def shorthandEquivalents : List (String × String) :=
  [("\\d", "[[:digit:]]"), ("\\D", "[^[:digit:]]"), ("\\s", "[[:space:]]"),
    ("\\S", "[^[:space:]]"), ("\\w", "[_[:alnum:]]"), ("\\W", "[^_[:alnum:]]")]

/-- [re.grammar]/7: a `ClassName` used in `ClassAtomExClass` is valid iff
`traits_inst.lookup_classname` does not return zero for it. -/
def ValidClassName (T : GrammarTraits charT) (icase : Bool) (n : ClassName) : Prop :=
  T.lookup_classname n icase ≠ 0

/-- [re.grammar]/8: a `ClassName` used in `ClassAtomCollatingElement` is valid
iff `lookup_collatename` returns a non-empty string. -/
def ValidCollatingElement (T : GrammarTraits charT) (n : ClassName) : Prop :=
  T.lookup_collatename n ≠ []

/-- [re.grammar]/10: a `ClassName` used in `ClassAtomEquivalence` is valid iff
`lookup_collatename` returns a non-empty string whose primary sort key is
non-empty. -/
def ValidEquivalence (T : GrammarTraits charT) (n : ClassName) : Prop :=
  ValidCollatingElement T n ∧ T.transform_primary (T.lookup_collatename n) ≠ []

/-- [re.grammar]/9: the results of several `lookup_classname` calls may be
bitwise or'ed and passed to `isctype`. -/
def lookupClassnameOr (T : GrammarTraits charT) (icase : Bool) : List ClassName → Nat
  | [] => 0
  | n :: ns => T.lookup_classname n icase ||| lookupClassnameOr T icase ns

/-- [re.grammar]/9: a character is in the union of the named classes iff
`isctype` accepts the or'ed class masks. -/
def inClassUnion (T : GrammarTraits charT) (icase : Bool) (c : charT) (names : List ClassName) :
    Bool := T.isctype c (lookupClassnameOr T icase names)

/-! ## [re.grammar]/11–12: error conditions -/

/-- [re.grammar]/11: if a `ClassName` used in `ClassAtomExClass` is not valid
the construction throws `regex_error`. -/
def checkClassName (T : GrammarTraits charT) (icase : Bool) (n : ClassName) : Outcome Unit :=
  if T.lookup_classname n icase = 0 then .error { code := .error_ctype } else .ok ()

theorem checkClassName_ok (T : GrammarTraits charT) (icase : Bool) (n : ClassName)
    (h : ValidClassName T icase n) : checkClassName T icase n = .ok () := by
  simp only [checkClassName, h]
  rw [if_neg h]

theorem checkClassName_error (T : GrammarTraits charT) (icase : Bool) (n : ClassName)
    (h : ¬ ValidClassName T icase n) : checkClassName T icase n = .error { code := .error_ctype } := by
  simp only [checkClassName]
  rw [if_pos (Classical.byContradiction (by
    simp only [ValidClassName, Ne] at h
    exact h))]

/-- [re.grammar]/11: a `ClassName` used in `ClassAtomCollatingElement` whose
name is not valid makes the construction throw `regex_error`. -/
def checkCollatingElement (T : GrammarTraits charT) (n : ClassName) : Outcome Unit :=
  if T.lookup_collatename n = [] then .error { code := .error_collate } else .ok ()

theorem checkCollatingElement_ok (T : GrammarTraits charT) (n : ClassName)
    (h : ValidCollatingElement T n) : checkCollatingElement T n = .ok () := by
  simp only [checkCollatingElement, if_neg h]

theorem checkCollatingElement_error (T : GrammarTraits charT) (n : ClassName)
    (h : ¬ ValidCollatingElement T n) : checkCollatingElement T n = .error { code := .error_collate } := by
  simp only [checkCollatingElement]
  rw [if_pos (Classical.byContradiction (by
    simp only [ValidCollatingElement, Ne] at h
    exact h))]

/-- [re.grammar]/12: a `ClassName` used in `ClassAtomEquivalence` that is not
valid makes the construction throw `regex_error`. -/
def checkEquivalence (T : GrammarTraits charT) (n : ClassName) : Outcome Unit :=
  if T.lookup_collatename n = [] then .error { code := .error_collate }
  else if T.transform_primary (T.lookup_collatename n) = [] then
    .error { code := .error_collate }
  else .ok ()

theorem checkEquivalence_ok (T : GrammarTraits charT) (n : ClassName)
    (h : ValidEquivalence T n) : checkEquivalence T n = .ok () := by
  obtain ⟨h1, h2⟩ := h
  simp only [checkEquivalence, if_neg h1, if_neg h2]

theorem checkEquivalence_error (T : GrammarTraits charT) (n : ClassName)
    (h : ¬ ValidEquivalence T n) : checkEquivalence T n = .error { code := .error_collate } := by
  simp only [checkEquivalence]
  by_cases h1 : T.lookup_collatename n = []
  · rw [if_pos h1]
  · have h2 : T.transform_primary (T.lookup_collatename n) = [] := by
      refine Classical.byContradiction (fun hn => h ⟨h1, hn⟩)
    rw [if_neg h1, if_pos h2]

/-- [re.grammar]/12: the largest code unit value of the character container. -/
def UnicodeEscapeSequence.toChar (cu : Nat) : Outcome Char :=
  if cu > 0x10FFFF then .error { code := .error_escape } else .ok (Char.ofNat cu)

/-- [re.grammar]/12: if the CV of a `UnicodeEscapeSequence` is greater than
the largest code unit value, `regex_error` is thrown. -/
theorem unicodeEscape_tooLarge (cu : Nat) (h : cu > 0x10FFFF) :
    UnicodeEscapeSequence.toChar cu = .error { code := .error_escape } := by
  simp only [UnicodeEscapeSequence.toChar, if_pos h]

/-- [re.grammar]/12: a `UnicodeEscapeSequence` within range yields the code unit. -/
theorem unicodeEscape_inRange (cu : Nat) (h : cu ≤ 0x10FFFF) :
    UnicodeEscapeSequence.toChar cu = .ok (Char.ofNat cu) := by
  simp only [UnicodeEscapeSequence.toChar, if_neg (Nat.not_lt_of_le h)]

/-! ## [re.grammar]/14: character comparison during matching -/

variable [DecidableEq charT] [Ord charT]

/-- Lexicographic comparison of sort keys. -/
def keyLe (a b : List charT) : Bool :=
  match compare a b with
  | .lt => true
  | .eq => true
  | .gt => false

/-- [re.grammar]/14: two characters `c` and `d` are equal under the flags:
with `icase`, if `translate_nocase(c) == translate_nocase(d)`; otherwise with
`collate`, if `translate(c) == translate(d)`; otherwise if `c == d`. -/
def charEqual (T : GrammarTraits charT) (flags : SyntaxOptionType) (c d : charT) : Bool :=
  if flags.has icaseMask then decide (T.translate_nocase c = T.translate_nocase d)
  else if flags.has collateMask then decide (T.translate c = T.translate d)
  else decide (c = d)

theorem charEqual_icase (T : GrammarTraits charT) {flags : SyntaxOptionType}
    (hi : flags.icase = true) (c d : charT) :
    charEqual T flags c d = decide (T.translate_nocase c = T.translate_nocase d) := by
  simp only [charEqual, has_icase, hi, if_true]

theorem charEqual_collate (T : GrammarTraits charT) {flags : SyntaxOptionType}
    (hi : flags.icase = false) (hc : flags.collate = true) (c d : charT) :
    charEqual T flags c d = decide (T.translate c = T.translate d) := by
  simp only [charEqual, has_icase, hi, Bool.false_eq_true, if_false, has_collate, hc, if_true]

theorem charEqual_plain (T : GrammarTraits charT) {flags : SyntaxOptionType}
    (hi : flags.icase = false) (hc : flags.collate = false) (c d : charT) :
    charEqual T flags c d = decide (c = d) := by
  simp only [charEqual, has_icase, hi, if_false, has_collate, hc, Bool.false_eq_true, if_false]

/-- [re.grammar]/14: `charEqual` is reflexive and symmetric. -/
theorem charEqual_refl (T : GrammarTraits charT) (flags : SyntaxOptionType) (c : charT) :
    charEqual T flags c c = true := by
  cases hi : flags.icase <;> cases hc : flags.collate <;>
    simp only [charEqual, has_icase, hi, Bool.not_false, Bool.and_true, if_true, if_false,
      has_collate, hc, Bool.false_eq_true] <;> simp

theorem charEqual_symm (T : GrammarTraits charT) (flags : SyntaxOptionType) (c d : charT) :
    charEqual T flags c d = charEqual T flags d c := by
  cases hi : flags.icase <;> cases hc : flags.collate <;>
    simp only [charEqual, has_icase, hi, Bool.not_false, Bool.and_true, if_true, if_false,
      has_collate, hc, Bool.false_eq_true] <;> simp [eq_comm]

/-- The sort key of a single character under the flags. -/
def sortKey (T : GrammarTraits charT) (flags : SyntaxOptionType) (c : charT) : List charT :=
  [if flags.has icaseMask then T.translate_nocase c else T.translate c]

/-- [re.grammar]/14: comparison of a collating element range `c1-c2` against
a character `c`: without `collate`, `c1 <= c && c <= c2`; otherwise the sort
keys of `c1`, `c` and `c2` are compared via `transform`. -/
def inRange (T : GrammarTraits charT) (flags : SyntaxOptionType) (c1 c2 c : charT) : Bool :=
  if !flags.has collateMask then
    (compare c1 c ≠ .gt) && (compare c c2 ≠ .gt)
  else
    keyLe (T.transform (sortKey T flags c1)) (T.transform (sortKey T flags c)) &&
      keyLe (T.transform (sortKey T flags c)) (T.transform (sortKey T flags c2))

theorem inRange_noCollate (T : GrammarTraits charT) {flags : SyntaxOptionType}
    (hc : flags.collate = false) (c1 c2 c : charT) :
    inRange T flags c1 c2 c = ((compare c1 c ≠ .gt) && (compare c c2 ≠ .gt)) := by
  simp only [inRange, has_collate, hc, Bool.false_eq_true, Bool.not_false, if_true]

/-- [re.grammar]/14: a collating element `elem` is a member of the primary
equivalence class of `cls` iff their primary sort keys are equal. -/
def inEquivClass (T : GrammarTraits charT) (elem cls : List charT) : Bool :=
  decide (T.transform_primary elem = T.transform_primary cls)

theorem inEquivClass_refl (T : GrammarTraits charT) (x : List charT) :
    inEquivClass T x x = true := by simp [inEquivClass]

theorem inEquivClass_symm (T : GrammarTraits charT) (x y : List charT) :
    inEquivClass T x y = inEquivClass T y x := by simp [inEquivClass, eq_comm]

theorem inEquivClass_trans (T : GrammarTraits charT) {x y z : List charT}
    (hxy : inEquivClass T x y = true) (hyz : inEquivClass T y z = true) :
    inEquivClass T x z = true := by
  simp only [inEquivClass, decide_eq_true_eq] at hxy hyz ⊢
  rw [hxy, hyz]

/-- [re.grammar]/14: `c` is a member of the character class designated by the
name `n` iff `traits_inst.isctype(c, lookup_classname(n, icase))`. -/
def inClassName (T : GrammarTraits charT) (flags : SyntaxOptionType) (c : charT)
    (n : ClassName) : Bool :=
  T.isctype c (T.lookup_classname n (flags.has icaseMask))

/-! ## The grammar check -/

/-- [re.grammar]/7–12: checking a `ClassAtom` against the traits; invalid
names throw `regex_error`. -/
def checkClassAtom (T : GrammarTraits charT) (flags : SyntaxOptionType) :
    ClassAtom → Outcome Unit
  | .dash => .ok ()
  | .noDash _ => .ok ()
  | .exClass n => checkClassName T (flags.has icaseMask) n
  | .collatingElement n => checkCollatingElement T n
  | .equivalence n => checkEquivalence T n

theorem checkClassAtom_exClass_ok (T : GrammarTraits charT) (flags : SyntaxOptionType)
    (n : ClassName) (h : ValidClassName T (flags.has icaseMask) n) :
    checkClassAtom T flags (.exClass n) = .ok () := checkClassName_ok T _ _ h

theorem checkClassAtom_collating_ok (T : GrammarTraits charT) (flags : SyntaxOptionType)
    (n : ClassName) (h : ValidCollatingElement T n) :
    checkClassAtom T flags (.collatingElement n) = .ok () := by
  rw [checkClassAtom]; exact checkCollatingElement_ok T _ h

theorem checkClassAtom_equivalence_ok (T : GrammarTraits charT) (flags : SyntaxOptionType)
    (n : ClassName) (h : ValidEquivalence T n) :
    checkClassAtom T flags (.equivalence n) = .ok () := by
  rw [checkClassAtom]; exact checkEquivalence_ok T _ h

/-- The error codes the grammar rules of [re.grammar]/7–13 can produce:
`error_ctype` for an invalid class name and `error_collate` for an invalid
collating element or equivalence. -/
def GrammarErrorAllowed (e : RegexError) : Prop :=
  e.code = .error_ctype ∨ e.code = .error_collate

instance (e : RegexError) : Decidable (GrammarErrorAllowed e) := by
  unfold GrammarErrorAllowed; cases e with | mk c => cases c <;> infer_instance

/-- The outcome of a grammar check throws only allowed `regex_error`s. -/
def GrammarWellThrown (o : Outcome Unit) : Prop := ∀ e, o = .error e → GrammarErrorAllowed e

/-- Every error thrown by the grammar check is an allowed `regex_error`. -/
theorem checkClassAtom_wellThrown (T : GrammarTraits charT) (flags : SyntaxOptionType)
    (a : ClassAtom) : GrammarWellThrown (checkClassAtom T flags a) := by
  cases a with
  | dash | noDash _ => intro e h; simp [checkClassAtom] at h
  | exClass n =>
    intro e h
    simp only [checkClassAtom, checkClassName] at h
    split at h
    · injection h with h; cases h; exact Or.inl rfl
    · simp at h
  | collatingElement n =>
    intro e h
    simp only [checkClassAtom, checkCollatingElement] at h
    split at h
    · injection h with h; cases h; exact Or.inr rfl
    · simp at h
  | equivalence n =>
    intro e h
    simp only [checkClassAtom, checkEquivalence] at h
    split at h
    · injection h with h; cases h; exact Or.inr rfl
    · split at h
      · injection h with h; cases h; exact Or.inr rfl
      · simp at h

end CppStd.Text.Part06
