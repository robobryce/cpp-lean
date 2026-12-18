import CppStd.Core

/-!
# Syntax of initializers and expressions ([dcl.init.general])

The initializers of [dcl.init] are given here as data, following the grammar
blocks of [dcl.init.general], together with a minimal model of expressions
that carries exactly what the initialization rules inspect: type, value
category, value, constness, bit-field width.
-/

namespace CppStd.Declarations.Part03

/-! ## Equality of the types of `CppStd.Core`

`CppStd.QualType` and `CppStd.CppType` are mutually defined and carry no
equality; structural equality is defined here. -/
mutual
  /-- Structural equality of types. -/
  def CppType.beq : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer a, .pointer b => QualType.beq a b
    | .reference k a, .reference k' b => k == k' && QualType.beq a b
    | .array a n, .array b m => QualType.beq a b && n == m
    | .function r ps v c q e, .function r' ps' v' c' q' e' =>
        QualType.beq r r' && qualListBeq ps ps' && v == v' && c == c' && q == q' && e == e'
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer c m, .memberPointer c' m' => c == c' && QualType.beq m m'
    | _, _ => false
  def qualListBeq : List QualType → List QualType → Bool
    | [], [] => true
    | a :: as, b :: bs => QualType.beq a b && qualListBeq as bs
    | _, _ => false
  /-- Structural equality of possibly cv-qualified types. -/
  def QualType.beq : QualType → QualType → Bool
    | .mk c t, .mk c' t' => c == c' && CppType.beq t t'
end

instance : BEq CppType := ⟨CppType.beq⟩
instance : BEq QualType := ⟨QualType.beq⟩

deriving instance Repr for QualType
deriving instance Repr for CppType

/-! ## Some types used in examples and tables -/

def intT : QualType := .unqual (.fundamental .int)
def uintT : QualType := .unqual (.fundamental .unsignedInt)
def charT : QualType := .unqual (.fundamental .char)
def scharT : QualType := .unqual (.fundamental .signedChar)
def ucharT : QualType := .unqual (.fundamental .unsignedChar)
def boolT : QualType := .unqual (.fundamental .bool)
def floatT : QualType := .unqual (.fundamental .float)
def doubleT : QualType := .unqual (.fundamental .double)
def voidT : QualType := .unqual (.fundamental .void)
def nullptrT : QualType := .unqual (.fundamental .nullptrT)

/-- `const`-qualified version of a type. -/
def constT (q : QualType) : QualType := q.addCV CV.c

/-- Pointer to `q`. -/
def ptrT (q : QualType) : QualType := .unqual (.pointer q)

/-- Lvalue reference to `q`. -/
def lrefT (q : QualType) : QualType := .unqual (.reference .lvalue q)

/-- Rvalue reference to `q`. -/
def rrefT (q : QualType) : QualType := .unqual (.reference .rvalue q)

/-- Array of `n` elements of type `q`. -/
def arrayT (q : QualType) (n : Nat) : QualType := .unqual (.array q (some n))

/-- Entity identifier of a class, as used by examples. -/
def cid (n : Nat) : EntityId := ⟨n⟩

/-- A class type with identifier `i`. -/
def classT (i : Nat) : QualType := .unqual (.class_ ⟨i⟩)

/-! ## String literals and expressions -/

/-- Encoding kinds of string literals ([lex.string]). -/
inductive StringLiteralKind where
  /-- `"..."` -/
  | ordinary
  /-- `u8"..."` -/
  | utf8
  /-- `u"..."` -/
  | utf16
  /-- `U"..."` -/
  | utf32
  /-- `L"..."` -/
  | wide
  deriving Repr, DecidableEq, Inhabited

/-- A string literal ([lex.string]): its kind and its value, the characters
without the terminating null character. -/
structure StringLiteral where
  kind : StringLiteralKind
  chars : List Char
  deriving Repr, DecidableEq

/-- The character type whose array a string literal of this kind is
([lex.string]/3–10). -/
def StringLiteralKind.charType : StringLiteralKind → QualType
  | ordinary => charT
  | utf8 => .unqual (.fundamental .char8T)
  | utf16 => .unqual (.fundamental .char16T)
  | utf32 => .unqual (.fundamental .char32T)
  | wide => .unqual (.fundamental .wcharT)

/-- The type of a string literal: array of `n + 1` `const` characters. -/
def StringLiteral.ty (s : StringLiteral) : QualType :=
  .mk CV.c (.array s.kind.charType (some (s.chars.length + 1)))

/-- An expression ([expr]) as the initialization rules inspect it. -/
inductive Expr where
  /-- A constant expression of scalar type with value `v` (an integer
  literal, or a constant variable read). -/
  | lit (ty : QualType) (v : Int)
  /-- A string literal. -/
  | str (s : StringLiteral)
  /-- A non-constant expression (a variable, a function call, ...): its
  name, type, value category and, for examples, its value. -/
  | var (name : String) (ty : QualType) (cat : ValueCategory) (v : Int)
  /-- A bit-field designator expression of width `w`. -/
  | bitfield (name : String) (ty : QualType) (v : Int) (width : Nat)
  deriving Repr, BEq, Inhabited

namespace Expr

def ty : Expr → QualType
  | lit t _ => t
  | str s => s.ty
  | var _ t _ _ => t
  | bitfield _ t _ _ => t

/-- The value of the expression when it is an integer-valued example. -/
def val : Expr → Int
  | lit _ v => v
  | str s => s.chars.length
  | var _ _ _ v => v
  | bitfield _ _ v _ => v

/-- Value category ([basic.lval]); literals and string literals are prvalues
and lvalues respectively. -/
def cat : Expr → ValueCategory
  | lit _ _ => .prvalue
  | str _ => .lvalue
  | var _ _ c _ => c
  | bitfield _ _ _ _ => .lvalue

/-- Whether the expression is a constant expression ([expr.const]). -/
def isConstant : Expr → Bool
  | lit _ _ => true
  | str _ => true
  | var _ _ _ _ => false
  | bitfield _ _ _ _ => false

/-- Width of the bit-field that is the source of the conversion, if any. -/
def bitfieldWidth? : Expr → Option Nat
  | bitfield _ _ _ w => some w
  | _ => none

def isStringLiteral : Expr → Bool
  | str _ => true
  | _ => false

/-- The cv-unqualified version of the source type ([dcl.init.general]/15). -/
def srcType (e : Expr) : QualType := (ty e).removeCV

end Expr

/-! ## Initializers -/

mutual
  /-- `initializer-clause`: an assignment-expression or a braced-init-list,
  optionally followed by an ellipsis (a pack expansion, [temp.variadic]). -/
  inductive InitClause where
  /-- `assignment-expression` -/
  | expr (e : Expr) (packExpansion : Bool := false)
  /-- `braced-init-list` -/
  | braced (b : BracedInitList)

  /-- `designated-initializer-clause`: `designator brace-or-equal-initializer`
  where the designator is `. identifier`. -/
  structure DesignatedClause where
  /-- The designated `identifier`. -/
  name : String
  /-- Its `brace-or-equal-initializer`. -/
  init : InitClause

  /-- `braced-init-list` ([dcl.init.general]). The optional trailing comma is
  not distinguished. -/
  inductive BracedInitList where
  /-- `{ }` -/
  | empty
  /-- `{ initializer-list }` -/
  | list (cs : List InitClause)
  /-- `{ designated-initializer-list }` consisting of a
  `designated-only-initializer-list` -/
  | designated (ds : List DesignatedClause)
  /-- `{ initializer-list , designated-only-initializer-list }` -/
    | listAndDesignated (cs : List InitClause) (ds : List DesignatedClause)
end

deriving instance Repr, BEq for InitClause
deriving instance Repr, BEq for BracedInitList
deriving instance Repr, BEq for DesignatedClause

/-- `initializer`: a `brace-or-equal-initializer` or a parenthesized
`expression-list`. -/
inductive Initializer where
  /-- `= initializer-clause` or `braced-init-list` -/
  | braceOrEqual (c : InitClause)
  /-- `( expression-list )` -/
  | parens (es : List Expr)
  deriving Repr, BEq

namespace Initializer

/-- The `T x = e;` form. -/
def copyInit (e : Expr) : Initializer := .braceOrEqual (.expr e)
/-- The `T x{...};` form. -/
def directListInit (b : BracedInitList) : Initializer := .braceOrEqual (.braced b)
/-- The `T x(e...);` form. -/
def directInit (es : List Expr) : Initializer := .parens es

end Initializer

namespace BracedInitList

/-- The `initializer-clause`s of the `initializer-list` part, if any. -/
def initListClauses : BracedInitList → List InitClause
  | empty => []
  | list cs => cs
  | designated _ => []
  | listAndDesignated cs _ => cs

/-- The `designated-initializer-clause`s of the `designated-only-initializer-list` part, if any. -/
def designatedClauses : BracedInitList → List DesignatedClause
  | empty => []
  | list _ => []
  | designated ds => ds
  | listAndDesignated _ ds => ds

/-- Whether the `braced-init-list` has a `designated-initializer-list`. -/
def hasDesignated : BracedInitList → Bool
  | empty | list _ => false
  | designated _ | listAndDesignated _ _ => true

/-- Number of elements of the initializer list ([dcl.init.list]/1). -/
def numElements (b : BracedInitList) : Nat :=
  b.initListClauses.length + b.designatedClauses.length

end BracedInitList

mutual
/-- Expressions of the `initializer-clause`s of a list, in textual order. -/
def clauseExprs : List InitClause → List Expr
  | [] => []
  | c :: cs => InitClause.exprs c ++ clauseExprs cs
/-- Expressions of the `designated-initializer-clause`s of a list, in textual order. -/
def designatedExprs : List DesignatedClause → List Expr
  | [] => []
  | ⟨_, i⟩ :: ds => InitClause.exprs i ++ designatedExprs ds
/-- Expressions of a `braced-init-list`, in textual order. -/
def BracedInitList.exprs : BracedInitList → List Expr
  | .empty => []
  | .list cs => clauseExprs cs
  | .designated ds => designatedExprs ds
  | .listAndDesignated cs ds => clauseExprs cs ++ designatedExprs ds
/-- Every expression of an initializer, in textual order (the
`initializer-clause`s, possibly nested within `braced-init-list`s). -/
def InitClause.exprs : InitClause → List Expr
  | .expr e _ => [e]
  | .braced b => b.exprs
end

/-- Whether a clause begins with a left brace ([dcl.init.aggr]/16). -/
def InitClause.beginsWithBrace (c : InitClause) : Bool :=
  match c with
  | .expr _ _ => false
  | .braced _ => true

/-- An `initializer-clause` followed by an ellipsis is a pack expansion
([dcl.init.general]/17, [temp.variadic]). -/
def InitClause.isPackExpansion (c : InitClause) : Bool :=
  match c with
  | .expr _ p => p
  | .braced _ => false
