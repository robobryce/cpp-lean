import CppStd.Lex.Token
import CppStd.Ifndr.Part01.Model

/-! # [ifndr.lex]: Lexical conventions -/

namespace CppStd.Ifndr.Part01

/-- A declaration that names an entity. -/
structure NamedDecl extends Decl where
  /-- Identifier used to declare (or denote) the entity. -/
  name : String := ""
  /-- Whether the identifier appears at global scope. -/
  globalScope : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [lex.name.reserved], [ifndr.lex]/1: a use of an identifier reserved
for use by the C++ implementation. [lex.name]/3: identifiers containing
`__` or beginning with `_` followed by an uppercase letter are reserved for
any use; identifiers beginning with `_` are reserved as names in the global
namespace. -/
def reservedIdentifierUse (globalScope : Bool) (name : String) : Bool :=
  CppStd.Lex.isReservedAnyUse name || (globalScope && CppStd.Lex.isReservedGlobal name)

/-- [ifndr.lex]/1: the program uses an identifier reserved for use by
the implementation. -/
def lexReservedViolation (P : Program NamedDecl) : Bool :=
  P.decls.any fun d => reservedIdentifierUse d.globalScope d.name

/-- [ifndr.lex]/1: using a reserved identifier is ill-formed, no diagnostic
required. -/
def lexReservedRule (P : Program NamedDecl) : Requirement := noDiagRule (lexReservedViolation P)

/-- Example [ifndr.lex]/2. -/
def lexReservedExample : Program NamedDecl :=
  twoUnitProgram (D := NamedDecl) NamedDecl.toDecl
    ([ { name := "_z", globalScope := true, unit := 0, pos := 0 },
       -- `main` is not reserved
       { name := "main", globalScope := true, unit := 0, pos := 1 },
       { name := "__x", unit := 0, pos := 2 },
       { name := "_Y", unit := 0, pos := 3 },
       { name := "x__y", unit := 0, pos := 4 },
       -- `_x` declared in a function body is not reserved
       { name := "_x", unit := 0, pos := 5 } ] : List NamedDecl)

#guard lexReservedExample.decls.map (fun d => reservedIdentifierUse d.globalScope d.name) =
  [true, false, true, true, true, false]
#guard lexReservedViolation lexReservedExample = true
#guard reservedIdentifierUse true "std" = false
#guard reservedIdentifierUse false "_Bq" = true
#guard reservedIdentifierUse true "_Bq" = true
#guard reservedIdentifierUse false "E" = false

end CppStd.Ifndr.Part01
