import CppStd.Ifndr.Part01.Model
import CppStd.Lex.Token

/-! # [ifndr.cpp]: Preprocessing directives ([cpp]). -/

namespace CppStd.Ifndr.Part01

/-! ## [cpp.cond.defined.after.macro] -/

/-- A macro definition ([cpp.replace]): the parameters and the replacement
list, as preprocessing tokens. -/
structure Macro where
  /-- The macro name. -/
  name : String := ""
  /-- The replacement list. -/
  replacement : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- Whether a token is the `defined` keyword ([cpp.cond]). -/
def isDefined (t : String) : Bool := t == "defined"

/-- [ifndr.cpp]/1 [cpp.cond.defined.after.macro]: the expansion of a macro
produces the preprocessing token `defined`. -/
def definedAfterMacroViolation (macros : List Macro) : Bool :=
  macros.any fun m => m.replacement.any isDefined

/-- [cpp.cond.defined.after.macro]: ill-formed, no diagnostic required. -/
def definedAfterMacroRule (macros : List Macro) : Requirement := noDiagRule (definedAfterMacroViolation macros)

/-- Example [ifndr.cpp]/2: `#define A defined` and `#if A`. -/
def definedAfterMacroExample : List Macro := [{ name := "A", replacement := ["defined"] }]

#guard definedAfterMacroViolation definedAfterMacroExample = true
#guard definedAfterMacroViolation [{ name := "A", replacement := ["DEFINED"] }] = false
#guard definedAfterMacroViolation [] = false

/-! ## [cpp.cond.defined.malformed] -/

/-- Whether the `defined` unary operator at the head of a token list matches
one of the two specified forms: `defined identifier` or
`defined ( identifier )`, where `identifier` is an identifier token ([lex.name]). -/
def isIdentifierToken (t : String) : Bool :=
  t != "" && (t.toList[0]!.isAlpha || t.toList[0]! == '_') &&
    (t.toList.all fun c => c.isAlphanum || c == '_') && !(CppStd.Lex.keywords.contains t)

def definedWellFormed (tokens : List String) : Bool :=
  match tokens with
  | "defined" :: "(" :: t :: ")" :: _ => isIdentifierToken t
  | "defined" :: t :: _ => isIdentifierToken t
  | _ => false

/-- [ifndr.cpp]/3 [cpp.cond.defined.malformed]: the `defined` unary operator
is used in a way that does not match one of the specified grammatical forms. -/
def definedMalformedViolation (controlling : List String) : Bool :=
  controlling.zipIdx.any fun (t, i) =>
    isDefined t && !definedWellFormed (controlling.drop i)

/-- [cpp.cond.defined.malformed]: ill-formed, no diagnostic required. -/
def definedMalformedRule (controlling : List String) : Requirement :=
  noDiagRule (definedMalformedViolation controlling)

/-- Example [ifndr.cpp]/4: `#if defined ( B // IFNDR` after `#define B A)`
and `#define A`. -/
def definedMalformedExample : List String := ["defined", "(", "A"]

#guard definedMalformedViolation definedMalformedExample = true
#guard definedMalformedViolation ["defined", "A"] = false
#guard definedMalformedViolation ["defined", "(", "A", ")"] = false
#guard definedMalformedViolation ["defined"] = true
#guard definedMalformedViolation ["A"] = false

/-! ## [cpp.include.malformed.headername] -/

/-- Whether a token list forms a `< hchars >` header-name ([lex.header]). -/
def angleHeaderName (tokens : List String) : Bool :=
  match tokens with
  | "<" :: rest => match rest.reverse with
    | ">" :: _ => !(rest.take (rest.length - 1)).any fun t => t == ">" || t == "<"
    | _ => false
  | _ => false

/-- Whether a token list forms a `" qchars "` header-name. -/
def quotedHeaderName (tokens : List String) : Bool :=
  match tokens with
  | [t] => 2 ≤ t.length && t.startsWith "\"" && t.endsWith "\"" && !t.contains "\n"
  | _ => false

/-- [ifndr.cpp]/5 [cpp.include.malformed.headername]: the
`header-name-tokens` after an `#include` directive cannot be formed into a
`header-name`. -/
def malformedHeaderNameViolation (tokens : List String) : Bool :=
  !(angleHeaderName tokens || quotedHeaderName tokens)

/-- [cpp.include.malformed.headername]: ill-formed, no diagnostic required. -/
def malformedHeaderNameRule (tokens : List String) : Requirement :=
  noDiagRule (malformedHeaderNameViolation tokens)

/-- Example [ifndr.cpp]/6: `#include `` ` does not match either form. -/
def malformedHeaderNameExample : List String := ["`", "`"]

#guard malformedHeaderNameViolation malformedHeaderNameExample = true
#guard malformedHeaderNameViolation ["<", "a.h", ">"] = false
#guard malformedHeaderNameViolation ["\"a.h\""] = false
#guard malformedHeaderNameViolation [] = true
#guard malformedHeaderNameViolation ["<", "a.h"] = true

end CppStd.Ifndr.Part01
