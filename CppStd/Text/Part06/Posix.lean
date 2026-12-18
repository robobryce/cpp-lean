import CppStd.Text.Part06.Grammar

/-!
# [re.grammar]/5: equivalence with the POSIX bracket-expression features

[re.grammar]/5 remarks that the productions `ClassAtomExClass`,
`ClassAtomCollatingElement` and `ClassAtomEquivalence` "provide functionality
equivalent to that of the same features in regular expressions in POSIX"
(POSIX.1-2017 §9.3.5, bracket expressions). The remark is formalized as data:
the three POSIX features, the one-to-one correspondence with the three added
`ClassAtom` alternatives, the identity of their spellings, and the predicate
on a traits instance and a POSIX implementation under which the functionality
agrees.
-/

namespace CppStd.Text.Part06

/-- The POSIX regular expression features (POSIX.1-2017 §9.3.5, "RE Bracket
Expressions") that the added productions of [re.grammar]/4 provide. -/
inductive PosixFeature where
  /-- `[:`*class*`:]`: a character class; matches any character in the named
  class. -/
  | characterClass
  /-- `[.`*symbol*`.]`: a collating symbol; matches the named collating
  element. -/
  | collatingSymbol
  /-- `[=`*equiv*`=]`: an equivalence class; matches any collating element
  whose primary collating weight is that of the named element. -/
  | equivalenceClass
  deriving Repr, DecidableEq, Inhabited

/-- The opening delimiter of a POSIX feature in a bracket expression. -/
def PosixFeature.open : PosixFeature → String
  | .characterClass => "[:"
  | .collatingSymbol => "[."
  | .equivalenceClass => "[="

/-- The closing delimiter of a POSIX feature in a bracket expression. -/
def PosixFeature.close : PosixFeature → String
  | .characterClass => ":]"
  | .collatingSymbol => ".]"
  | .equivalenceClass => "=]"

/-- The POSIX spelling of a feature with a given name: the delimiters around
the name. -/
def PosixFeature.spell (f : PosixFeature) (name : String) : String :=
  f.open ++ name ++ f.close

/-- A `ClassName` as a string. -/
def ClassName.toString (n : ClassName) : String := String.ofList n.chars

/-- The `ClassName` of an added-production `ClassAtom`; `none` for the
alternatives that are not added productions. -/
def ClassAtom.className : ClassAtom → Option ClassName
  | .exClass n | .collatingElement n | .equivalence n => some n
  | .dash | .noDash _ => none

/-- [re.grammar]/5: the POSIX feature whose functionality an added-production
`ClassAtom` provides: `ClassAtomExClass` is the character class,
`ClassAtomCollatingElement` the collating symbol and `ClassAtomEquivalence`
the equivalence class; the unmodified alternatives provide none. -/
def ClassAtom.posixFeature : ClassAtom → Option PosixFeature
  | .exClass _ => some .characterClass
  | .collatingElement _ => some .collatingSymbol
  | .equivalence _ => some .equivalenceClass
  | .dash | .noDash _ => none

/-- The spelling of a `ClassAtom` as it appears inside a bracket expression
(`"[:digit:]"`, `"[.ch.]"`, `"[=a=]"`); `none` for the alternatives that are
not added productions. -/
def ClassAtom.text : ClassAtom → Option String
  | .exClass n => some (PosixFeature.characterClass.spell n.toString)
  | .collatingElement n => some (PosixFeature.collatingSymbol.spell n.toString)
  | .equivalence n => some (PosixFeature.equivalenceClass.spell n.toString)
  | .dash | .noDash _ => none

/-- [re.grammar]/4–5: each added production is spelled exactly as the POSIX
feature whose functionality it provides. -/
theorem ClassAtom.text_eq_posix (a : ClassAtom) :
    text a = (posixFeature a).map fun f =>
      ((className a).map fun n => f.spell n.toString).getD "" := by
  cases a <;> simp [text, posixFeature, className]

/-- The concrete spellings of the three added productions. -/
theorem ClassAtom.text_exClass (n : ClassName) :
    text (.exClass n) = some ("[:" ++ n.toString ++ ":]") := rfl

theorem ClassAtom.text_collatingElement (n : ClassName) :
    text (.collatingElement n) = some ("[." ++ n.toString ++ ".]") := rfl

theorem ClassAtom.text_equivalence (n : ClassName) :
    text (.equivalence n) = some ("[=" ++ n.toString ++ "=]") := rfl

/- The spellings of the example names, as in POSIX. -/
#guard ClassAtom.text (.exClass ⟨"digit".toList, by decide⟩) == some "[:digit:]"
#guard ClassAtom.text (.collatingElement ⟨"ch".toList, by decide⟩) == some "[.ch.]"
#guard ClassAtom.text (.equivalence ⟨"a".toList, by decide⟩) == some "[=a=]"

/-- [re.grammar]/5: the POSIX feature provided by each added production of
[re.grammar]/4; `ClassName` and `ClassNameCharacter` provide none. -/
def AddedProduction.posixFeature : AddedProduction → Option PosixFeature
  | .exClass => some .characterClass
  | .collatingElement => some .collatingSymbol
  | .equivalence => some .equivalenceClass
  | .className | .classNameCharacter => none

/-- [re.grammar]/4–5: a `ClassAtom` provides exactly the POSIX feature of the
added production it is. -/
theorem ClassAtom.posixFeature_eq_addedProduction (a : ClassAtom) :
    posixFeature a = (addedProduction a).bind AddedProduction.posixFeature := by
  cases a <;> rfl

/-- [re.grammar]/5: the correspondence between the three added productions and
the three POSIX features is injective. -/
theorem AddedProduction.posixFeature_injective {p q : AddedProduction}
    (hp : (posixFeature p).isSome = true) (h : posixFeature p = posixFeature q) : p = q := by
  cases p <;> cases q <;> simp_all [posixFeature]

/-- [re.grammar]/5: every POSIX feature is provided by exactly one of the
added productions. -/
theorem AddedProduction.posixFeature_surjective (f : PosixFeature) :
    ∃ p : AddedProduction, posixFeature p = some f ∧ (posixFeature p).isSome = true := by
  cases f with
  | characterClass => exact ⟨.exClass, rfl, rfl⟩
  | collatingSymbol => exact ⟨.collatingElement, rfl, rfl⟩
  | equivalenceClass => exact ⟨.equivalence, rfl, rfl⟩

/-- [re.grammar]/5: every POSIX feature is provided by an added-production
`ClassAtom`. -/
theorem ClassAtom.posixFeature_surjective (f : PosixFeature) :
    ∃ a : ClassAtom, posixFeature a = some f := by
  cases f with
  | characterClass => exact ⟨.exClass ⟨['a'], by decide⟩, rfl⟩
  | collatingSymbol => exact ⟨.collatingElement ⟨['a'], by decide⟩, rfl⟩
  | equivalenceClass => exact ⟨.equivalence ⟨['a'], by decide⟩, rfl⟩

/-! ## The functionality of the features -/

/-- The POSIX semantics of the three bracket-expression features (POSIX.1-2017
§9.3.5) as functions of a POSIX locale's character classification and
collation: class membership, the collating element of a symbol, and membership
in a primary equivalence class. -/
structure PosixSemantics (charT : Type) where
  /-- `[:`*class*`:]`: whether `c` is a member of the named character class. -/
  inClass : ClassName → charT → Bool
  /-- `[.`*symbol*`.]`: the collating element named by the symbol, or `[]` if
  the name is not a collating element. -/
  collatingElement : ClassName → List charT
  /-- `[=`*equiv*`=]`: whether the collating element `e` has the primary
  collating weight of the named equivalence class. -/
  inEquivClass : ClassName → List charT → Bool

/-- [re.grammar]/5: a `regex_traits` instance `T` (used as in [re.grammar]/14
and /7–10) provides functionality equivalent to a POSIX implementation `P` if
the character classes, collating elements and equivalence classes designated by
a name agree. -/
def FunctionallyEquivalent [DecidableEq charT] (T : GrammarTraits charT) (flags : SyntaxOptionType)
    (P : PosixSemantics charT) : Prop :=
  (∀ n c, inClassName T flags c n = P.inClass n c) ∧
    (∀ n, T.lookup_collatename n = P.collatingElement n) ∧
    (∀ n e, inEquivClass T (T.lookup_collatename n) e = P.inEquivClass n e)

/-- The POSIX semantics canonically derived from a traits instance: the
functionality of [re.grammar]/14 with the names resolved by the traits. -/
def GrammarTraits.toPosix [DecidableEq charT] (T : GrammarTraits charT) (flags : SyntaxOptionType) :
    PosixSemantics charT where
  inClass n c := inClassName T flags c n
  collatingElement n := T.lookup_collatename n
  inEquivClass n e := inEquivClass T (T.lookup_collatename n) e

/-- A traits instance is functionally equivalent to the POSIX semantics derived
from itself; so the validity rules of [re.grammar]/7–10 (a name is valid iff
the traits resolve it) are exactly the POSIX rules that the named class,
collating element or equivalence class exists. -/
theorem functionallyEquivalent_toPosix [DecidableEq charT] (T : GrammarTraits charT)
    (flags : SyntaxOptionType) : FunctionallyEquivalent T flags (T.toPosix flags) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- [re.grammar]/5, /7–10: under the equivalence, a `ClassName` is a valid
class name, collating element or equivalence exactly when the POSIX feature
it names exists (is non-empty / resolves to a non-zero class). -/
theorem valid_iff_posix [DecidableEq charT] (T : GrammarTraits charT) (flags : SyntaxOptionType)
    {P : PosixSemantics charT} (h : FunctionallyEquivalent T flags P) (n : ClassName) :
    ValidCollatingElement T n ↔ P.collatingElement n ≠ [] := by
  simp only [ValidCollatingElement, h.2.1 n]

end CppStd.Text.Part06
