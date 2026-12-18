import CppStd.Ifndr.Part01.Model
import CppStd.Lex.Token

/-! # [ifndr.over]: Overloading -/

namespace CppStd.Ifndr.Part01

/-- A declaration whose declarator-id is a literal-operator-id ([over.literal]). -/
structure LiteralOperatorDecl extends Decl where
  /-- The literal suffix identifier. -/
  suffix : String := ""
  /-- Whether the suffix is written as an identifier (`operator "" _Bq`)
  rather than as a user-defined-string-literal (`operator ""_Bq`). -/
  identifierForm : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [usrlit.suffix]/1: literal suffix identifiers that do not start with an
underscore are reserved for future standardization; those containing a
double underscore are reserved for use by the implementation. -/
def reservedLiteralSuffix (s : String) : Bool := !(s.toList.head? == some '_') || s.contains "__"

/-- [lex.name]/3 applies when the suffix is an identifier. -/
def reservedSuffixIdentifier (s : String) : Bool :=
  reservedLiteralSuffix s || CppStd.Lex.isReservedAnyUse s || CppStd.Lex.isReservedGlobal s

/-- [ifndr.over]/1 [over.literal.reserved]: a declaration whose
literal-operator-id uses a reserved literal suffix identifier. -/
def reservedLiteralViolation (P : Program LiteralOperatorDecl) : Bool :=
  P.decls.any fun d => if d.identifierForm then reservedSuffixIdentifier d.suffix else reservedLiteralSuffix d.suffix

/-- [over.literal.reserved]: ill-formed, no diagnostic required. -/
def reservedLiteralRule (P : Program LiteralOperatorDecl) : Requirement := noDiagRule (reservedLiteralViolation P)

/-- Example [ifndr.over]/2. -/
def reservedLiteralExample : Program LiteralOperatorDecl :=
  twoUnitProgram LiteralOperatorDecl.toDecl
    ([ { unit := 0, pos := 0, suffix := "E" },
       { unit := 0, pos := 1, suffix := "_Bq", identifierForm := true },
       -- `operator""_Bq` does not use the reserved identifier `_Bq`
       { unit := 0, pos := 2, suffix := "_Bq" } ] : List LiteralOperatorDecl)

#guard reservedLiteralViolation reservedLiteralExample = true
#guard (reservedLiteralExample.decls.map fun d => if d.identifierForm then reservedSuffixIdentifier d.suffix else reservedLiteralSuffix d.suffix) = [true, true, false]
#guard reservedSuffixIdentifier "_Bq" = true
#guard reservedLiteralSuffix "_Bq" = false
#guard reservedLiteralSuffix "_x" = false
#guard reservedLiteralSuffix "__x" = true

end CppStd.Ifndr.Part01
