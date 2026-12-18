import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Token
import CppStd.Grammar
import CppStd.Lex.Part01.Ppnumber

/-!
# [lex.name] Identifiers
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

variable (U : UnicodeData)

/-- [lex.name]/1: an identifier, with the constraint of the subclause: an
`identifier` is well-formed only if it conforms to Normalization Form C. -/
structure Identifier where
  /-- The spelling. -/
  name : String
  /-- It has the lexical form of an `identifier`. -/
  lexical : isIdentifierSyntax U name.toList = true
  /-- Normalization Form C ([lex.name]/1). -/
  nfc : U.isNFC name.toList = true
  deriving Repr

-- [lex.name]/1 note: identifiers are case-sensitive.
#guard isIdentifierSyntax asciiUnicode "Foo".toList && isIdentifierSyntax asciiUnicode "foo".toList
#guard "Foo" != "foo"

/-- [lex.name]/1, Table [lex.name.special]: identifiers with special meaning. -/
structure SpecialIdentifier where
  /-- The identifier. -/
  name : String
  /-- It is listed in the table. -/
  listed : name ∈ specialIdentifiers
  deriving Repr, DecidableEq

/-- Table [lex.name.special], as rows. -/
def specialIdentifierTable : List SpecialIdentifier :=
  [⟨"final", by decide⟩, ⟨"import", by decide⟩, ⟨"module", by decide⟩,
   ⟨"override", by decide⟩, ⟨"post", by decide⟩, ⟨"pre", by decide⟩]

theorem specialIdentifierTable_names : specialIdentifierTable.map (·.name) = specialIdentifiers := by
  decide

/-- [lex.name]/2: the special meaning of an identifier when it appears in a
certain context; unless otherwise specified, ambiguity is resolved to the
regular identifier. -/
inductive IdentifierMeaning
  /-- A regular identifier. -/
  | regular
  /-- The identifier has the special meaning of the listed identifier. -/
  | special (s : SpecialIdentifier)
  deriving Repr, DecidableEq

/-- [lex.name]/2: when an identifier's special meaning is not determined by
the context (`some m`), it is a regular identifier. -/
def resolveMeaning (U : UnicodeData) (context : Identifier U → Option IdentifierMeaning) (id : Identifier U) :
    IdentifierMeaning :=
  (context id).getD .regular

/-- [lex.name]/3 note: identifiers with special meaning cannot be used as
macro names ([cpp.replace.general]). -/
def canBeMacroName (U : UnicodeData) (id : Identifier U) : Prop :=
  ∀ s ∈ specialIdentifierTable, id.name ≠ s.name

/-- [lex.name]/4: identifiers reserved for the implementation. -/
inductive ReservedKind where
  /-- Contains `__` or begins with underscore followed by an uppercase
  letter: reserved for any use. -/
  | anyUse
  /-- Begins with an underscore: reserved as a name in the global
  namespace. -/
  | globalNamespace
  deriving Repr, DecidableEq, Inhabited

/-- The identifiers specified in the document itself (e.g. `__cplusplus`),
which are not reserved for the program's use but are not available to it
either; they are exempt from the reservation rule. -/
abbrev SpecifiedIdentifiers := List String

/-- [lex.name]/4: whether an identifier is reserved. -/
def reserved (specified : SpecifiedIdentifiers) (s : String) : Option ReservedKind :=
  if specified.contains s then none
  else if isReservedAnyUse s then some .anyUse
  else if isReservedGlobal s then some .globalNamespace
  else none

/-- [lex.name]/4: reserved identifiers shall not be used otherwise; no
diagnostic is required. -/
def useConformance (specified : SpecifiedIdentifiers) (s : String) : Conformance :=
  match reserved specified s with
  | none => .wellFormed
  | some _ => .illFormedNDR

#guard reserved [] "_cplusplus" = some .globalNamespace
#guard reserved [] "_Foo" = some .anyUse
#guard reserved ["__cplusplus"] "__cplusplus" = none
#guard reserved [] "_x" = some .globalNamespace
#guard reserved [] "x_" = none
#guard reserved [] "x__y" = some .anyUse
#guard useConformance [] "_Z1fv" = .illFormedNDR

/-- [lex.name]/1 note: in translation phase 4, `identifier` also includes
the preprocessing tokens differentiated as keywords in phase 7: every
keyword has the lexical form of an identifier. -/
theorem keywords_areIdentifierSyntax (U : UnicodeData) :
    ∀ k ∈ keywords, isIdentifierSyntax asciiUnicode k.toList = true := by
  decide

/-- The grammar's `nondigit` alternatives are exactly the basic characters
that are nondigits (as sets). -/
theorem nondigit_rule_eq :
    (((CppStd.Grammar.rule_lex_20).alts.flatMap (fun a => match a with | [.t s] => [s] | _ => [])).all
        (fun s => (basicCharset.filter fun c => isNondigit c).contains s.toList[0]!) && (basicCharset.filter fun c => isNondigit c).all
        (fun c => ((CppStd.Grammar.rule_lex_20).alts.flatMap (fun a => match a with | [.t s] => [s] | _ => [])).contains c.toString)) = true := by
  decide

end CppStd.Lex.Part01
