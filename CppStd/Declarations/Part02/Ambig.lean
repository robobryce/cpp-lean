import CppStd.Declarations.Part02.Name

/-!
# [dcl.ambig.res]: Ambiguity resolution

Three resolutions: a construct that could be a declaration is a declaration
(/1), a construct that could be a type-id in its context is a type-id (/2),
and a type-name nested in parentheses in a parameter-declaration-clause is a
simple-type-specifier (/3). Each is a decision procedure over a description
of the ambiguous construct, and the draft's examples are checks.
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.ambig.res]/1: declaration versus function-style cast -/

/-- What follows the declarator-id in a construct that could be a declaration
with a function declarator, or an object declaration whose initializer is a
function-style cast ([dcl.ambig.res]/1, [stmt.ambig]). -/
inductive ArgumentSyntax where
  /-- `T ( name )`: a function-style cast of `name`, or a parameter declaration
  of `name` of type `T` with redundant parentheses around the declarator-id. -/
  | typeName (ty name : String)
  /-- `T ( )`: a value-initialized temporary, or an unnamed parameter of
  function type. -/
  | typeEmpty (ty : String)
  /-- `( T ( x ) )`: a function-style cast in parentheses: not a
  parameter-declaration. -/
  | castInParens (ty x : String)
  /-- `( T ) x`: a C-style cast: not a parameter-declaration. -/
  | cStyleCast (ty x : String)
  /-- `N ( ) -> C`: a construct whose outermost declarator would have a
  trailing-return-type ([dcl.ambig.res]/1); `auto` records whether it starts
  with `auto`. -/
  | trailing (auto x ret : String)
  deriving Repr, DecidableEq, Inhabited

namespace ArgumentSyntax

/-- [dcl.ambig.res]/1: the construct could syntactically be a declaration. -/
def canBeDeclaration : ArgumentSyntax → Bool
  | typeName .. | typeEmpty .. => true
  | trailing .. => true
  | castInParens .. | cStyleCast .. => false

/-- Whether the outermost declarator would have a trailing-return-type. -/
def hasTrailingReturnType : ArgumentSyntax → Bool
  | trailing .. => true
  | _ => false

/-- Whether the construct starts with `auto`. -/
def startsWithAuto : ArgumentSyntax → Bool
  | trailing "auto" _ _ => true
  | _ => false

end ArgumentSyntax

/-- [dcl.ambig.res]/1: the resolution is to consider any construct that could
possibly be a declaration to be a declaration; however, a construct that can
syntactically be a declaration whose outermost declarator would match the
grammar of a declarator with a trailing-return-type is a declaration only if
it starts with `auto`. -/
def isDeclaration (a : ArgumentSyntax) : Bool :=
  a.canBeDeclaration && (!a.hasTrailingReturnType || a.startsWithAuto)

/-- [dcl.ambig.res]/1: an object declaration whose initializer is a
function-style cast. -/
def isObjectDeclaration (a : ArgumentSyntax) : Bool := !isDeclaration a

namespace Ex
open ArgumentSyntax

/-- `S v(int(a));` is a function declaration. -/
example : isDeclaration (typeName "int" "a") = true := by decide
/-- `S w(int());` is a function declaration. -/
example : isDeclaration (typeEmpty "int") = true := by decide
/-- `S x((int(a)));` is an object declaration. -/
example : isObjectDeclaration (castInParens "int" "a") = true := by decide
/-- `S y((int)a);` is an object declaration. -/
example : isObjectDeclaration (cStyleCast "int" "a") = true := by decide
/-- `S a(B()->C);` is an object declaration: trailing-return-type form that
does not start with `auto`. -/
example : isObjectDeclaration (trailing "B" "()" "C") = true := by decide
/-- `S b(auto()->C);` is a function declaration. -/
example : isDeclaration (trailing "auto" "()" "C") = true := by decide

/-- A construct with a trailing-return-type form is a declaration only if it
starts with `auto`. -/
example (a : ArgumentSyntax) (h : a.hasTrailingReturnType = true) :
    isDeclaration a = a.startsWithAuto := by
  cases a <;> simp_all [isDeclaration, ArgumentSyntax.hasTrailingReturnType,
    ArgumentSyntax.canBeDeclaration, ArgumentSyntax.startsWithAuto]

end Ex

/-! ## [dcl.ambig.res]/2: type-id versus expression -/

/-- The syntactic context of a construct that could be a type-id
([dcl.ambig.res]/2). Whether a type-id is possible depends on the grammar of
the context: a template-argument is a type-id; the operand of `sizeof`,
`alignof`, `new` and of a C-style cast is a `nofun-type-id`
([expr.unary.general]/1, [expr.new], [expr.cast]). -/
inductive TypeIdContext where
  /-- `X<int()>`: a template-argument for a type-parameter. -/
  | templateArgument
  /-- `sizeof(T)`, `alignof(T)`, `new(T)`, `(T)x`: a `nofun-type-id`. -/
  | nofunTypeOperand
  deriving Repr, DecidableEq, Inhabited

/-- A construct that could be a type-id or an expression ([dcl.ambig.res]/2). -/
inductive TypeIdCandidate where
  /-- Tokens that can be read as a type-id; `startsAuto` records whether the
  construct starts with `auto`. -/
  | typeId (t : TypeId) (startsAuto : Bool)
  /-- A function-style cast `T ( e )` whose argument is not a declarator-id:
  only an expression, e.g. `int(1)`. -/
  | cast (ty arg : String)
  deriving Repr, Inhabited

/-- Whether the outermost abstract declarator has a trailing-return-type. -/
def hasTrailingReturnType? : Option AbstractDeclarator → Bool
  | some (.function _ _ _ _ _ (some _)) => true
  | _ => false

/-- [dcl.ambig.res]/2: the resolution is that any construct that could possibly
be a type-id in its syntactic context shall be considered a type-id; however, a
construct that can syntactically be a type-id whose outermost
abstract-declarator would match the grammar of an abstract-declarator with a
trailing-return-type is considered a type-id only if it starts with `auto`. -/
def isTypeId (ctx : TypeIdContext) (c : TypeIdCandidate) : Bool :=
  match c with
  | .typeId t startsAuto =>
      (match ctx with
        | .templateArgument => true
        | .nofunTypeOperand => t.isNofun) &&
      (!hasTrailingReturnType? t.decl || startsAuto)
  | .cast .. => false

namespace Ex

/-- `X<int()>` is a type-id. -/
example :
    isTypeId .templateArgument (.typeId { spec := .unqual (.fundamental .int), decl := some (.function .none .empty {} none false none) } false) = true := by
  decide

/-- `X<int(1)>` is an expression (ill-formed). -/
example : isTypeId .templateArgument (.cast "int" "1") = false := by decide

/-- `Y<int()>` is a type-id. -/
example :
    isTypeId .templateArgument (.typeId { spec := .unqual (.fundamental .int), decl := some (.function .none .empty {} none false none) } false) = true := by
  decide

/-- `Y<int(1)>` is an expression. -/
example : isTypeId .templateArgument (.cast "int" "1") = false := by decide

/-- `sizeof(int())` is an expression: `int()` is not a `nofun-type-id`. -/
example :
    isTypeId .nofunTypeOperand (.typeId { spec := .unqual (.fundamental .int), decl := some (.function .none .empty {} none false none) } false) = false := by
  decide

/-- `sizeof(int(a))` is an expression: as a parameter-declaration it is not
part of a nofun-type-id; the cast reading is the only one. -/
example : isTypeId .nofunTypeOperand (.cast "int" "a") = false := by decide

/-- `sizeof(int(unsigned(a)))` is an expression. -/
example : isTypeId .nofunTypeOperand (.cast "int" "unsigned(a)") = false := by decide

/-- `(int())+1`, `(int(a))+1` and `(int(unsigned(a)))+1` are expressions. -/
example :
    isTypeId .nofunTypeOperand (.cast "int" "") = false ∧
      isTypeId .nofunTypeOperand (.cast "int" "a") = false ∧
      isTypeId .nofunTypeOperand (.cast "int" "unsigned(a)") = false := by
  decide

/-- `sizeof(B()->C[1])` is an expression (of the form `sizeof(expression)`);
the trailing-return-type form does not start with `auto`. -/
example :
    isTypeId .nofunTypeOperand
      (.typeId { spec := .unqual (.fundamental .int),
                 decl := some (.function .none .empty {} none false
                   (some (QualType.mk {} (CppType.array (.unqual (.class_ ⟨3⟩)) (some 1))))) } false) = false := by
  decide

end Ex

/-! ## [dcl.ambig.res]/3: type-name in parentheses in a parameter-declaration-clause -/

/-- A parameter declaration of the form `T ( X )` or `T ( X [ n ] )`, where
`X` may or may not be a type-name ([dcl.ambig.res]/3). -/
structure ParenParameter where
  /-- The type denoted by the leading type specifiers (e.g. `int` or `int *`). -/
  ty : QualType
  /-- What `X` denotes: a type if `X` is a type-name, `none` if it is not
  (then it can only be a declarator-id). -/
  x : Option QualType
  /-- The array declarator `X [ n ]`, if present. -/
  bound : Option Nat
  deriving Repr, Inhabited

/-- Resolution of the ambiguity: the choice is between a parameter of
pointer-to-function type and a parameter with redundant parentheses around the
declarator-id. -/
inductive ParameterReading where
  /-- A parameter of function type `T ( X )` (adjusted to a pointer to
  function when the function type is formed, [dcl.fct]/5). -/
  | functionParameter (ret : QualType) (params : List QualType)
  /-- A parameter (with redundant parentheses around its declarator-id) of the
  given type. -/
  | namedParameter (ty : QualType)
  deriving Repr, Inhabited

/-- The parameter types of a function-parameter reading, for checks. -/
def ParameterReading.functionParamTypes? : ParameterReading → Option (List QualType)
  | .functionParameter _ ps => some ps
  | .namedParameter _ => none

/-- The type of a named-parameter reading, for checks. -/
def ParameterReading.paramType? : ParameterReading → Option QualType
  | .functionParameter .. => none
  | .namedParameter ty => some ty

/-- [dcl.ambig.res]/3: the resolution is to consider the type-name as a
`simple-type-specifier` rather than a declarator-id. -/
def resolveParenParameter (p : ParenParameter) : ParameterReading :=
  match p.x with
  | some xt =>
      .functionParameter p.ty
        [match p.bound with
         | some n => QualType.mk {} (CppType.array xt (some n))
         | none => xt]
  | none =>
      .namedParameter
        (match p.bound with
         | some n => QualType.mk {} (CppType.array p.ty (some n))
         | none => p.ty)

namespace Ex

/-- `C` of the example of [dcl.ambig.res]/3 is a class. -/
def C3 : QualType := .unqual (.class_ ⟨3⟩)

/-- `void f(int(C))` declares `void f(int (*fp)(C c))`, not `void f(int C)`. -/
example :
    (resolveParenParameter { ty := .unqual (.fundamental .int), x := some C3, bound := none }).functionParamTypes? ==
      some [C3] := by decide

/-- If `C` were not a type-name, `int(C)` would declare a parameter `C` of
type `int` with redundant parentheses. -/
example :
    (resolveParenParameter { ty := .unqual (.fundamental .int), x := none, bound := none }).paramType? ==
      some (.unqual (.fundamental .int)) := by decide

/-- `void h(int *(C[10]))` declares `void h(int *(*fp)(C parm[10]))`, not
`void h(int *C[10])`: the parameter is of function type taking an array of 10
`C` and returning `int *`. -/
example :
    (resolveParenParameter { ty := .mk {} (CppType.pointer (.unqual (.fundamental .int))), x := some C3, bound := some 10 }).functionParamTypes? ==
      some [QualType.mk {} (CppType.array C3 (some 10))] := by decide

/-- If `C` were not a type-name, `int *(C[10])` would declare an array of 10
pointers to `int` named `C`. -/
example :
    (resolveParenParameter { ty := .mk {} (CppType.pointer (.unqual (.fundamental .int))), x := none, bound := some 10 }).paramType? ==
      some (QualType.mk {} (CppType.array (.mk {} (CppType.pointer (.unqual (.fundamental .int)))) (some 10))) := by
  decide

/-- A named parameter never has function-parameter reading and conversely. -/
example (p : ParenParameter) :
    (resolveParenParameter p).functionParamTypes?.isSome = p.x.isSome := by
  rcases p with ⟨ty, x, b⟩
  cases x <;> cases b <;> simp [resolveParenParameter, ParameterReading.functionParamTypes?]

end Ex

end CppStd.Declarations.Part02
