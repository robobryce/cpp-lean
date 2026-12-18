import CppStd.Core
import CppStd.Lex.Charset

/-!
# [lex.literal], [lex.literal.kinds] Literals
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.literal.kinds]/1: the kinds of literals. -/
inductive LiteralKind where
  /-- `integer-literal` -/
  | integer (spelling : String)
  /-- `character-literal` -/
  | character (spelling : String)
  /-- `floating-point-literal` -/
  | floating (spelling : String)
  /-- `string-literal` -/
  | string (spelling : String)
  /-- `boolean-literal`: `false` or `true` -/
  | boolean (b : Bool)
  /-- `pointer-literal`: `nullptr` -/
  | pointer
  /-- `user-defined-literal` -/
  | userDefined (spelling : String)
  deriving Repr, DecidableEq

/-- [lex.bool]/1, [lex.nullptr]/1: the keyword spellings of the Boolean and
pointer literals. -/
def LiteralKind.spelling : LiteralKind → String
  | .integer s => s | .character s => s | .floating s => s | .string s => s
  | .boolean false => "false" | .boolean true => "true"
  | .pointer => "nullptr"
  | .userDefined s => s

/-- The type of a literal as an expression ([expr.prim.literal] via the
[lex.literal.kinds]/1 note): integer, character and floating-point literal
types are determined by tables of their subclauses; Boolean literals have
type `bool`, the pointer literal `std::nullptr_t`. -/
inductive LiteralType where
  /-- Determined by [lex.icon]/3, [lex.ccon]/2, [lex.fcon]/1 respectively. -/
  | ofInteger | ofCharacter | ofFloating | ofString
  /-- `bool` -/
  | boolean
  /-- `std::nullptr_t` -/
  | nullptrT
  /-- The literal operator's return type ([over.literal]). -/
  | userDefined
  deriving Repr, DecidableEq

/-- [lex.literal.kinds]/1 note: a literal appearing as an expression has a
type and a value category; every literal is a prvalue. -/
def LiteralKind.valueCategory (k : LiteralKind) : ValueCategory := .prvalue

theorem LiteralKind.valueCategory_isRvalue (k : LiteralKind) : (k.valueCategory.isRvalue) = true := by
  cases k <;> rfl

def LiteralKind.typeKind : LiteralKind → LiteralType
  | .integer _ => .ofInteger | .character _ => .ofCharacter | .floating _ => .ofFloating
  | .string _ => .ofString | .boolean _ => .boolean | .pointer => .nullptrT
  | .userDefined _ => .userDefined

/-- The Boolean literals have type `bool`; the pointer literal has type
`std::nullptr_t` ([basic.fundamental]). -/
def LiteralType.fundamental : LiteralType → Option Fundamental
  | .boolean => some .bool | .nullptrT => some .nullptrT | _ => none

#guard (LiteralKind.typeKind (.boolean true)).fundamental = some .bool
#guard (LiteralKind.typeKind .pointer).fundamental = some .nullptrT

end CppStd.Lex.Part01
