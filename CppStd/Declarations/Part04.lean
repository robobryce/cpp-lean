import CppStd.Declarations.Part04.Pre
import CppStd.Declarations.Part04.FunctionDef.General
import CppStd.Declarations.Part04.FunctionDef.Default
import CppStd.Declarations.Part04.FunctionDef.Delete
import CppStd.Declarations.Part04.FunctionDef.Coroutine
import CppStd.Declarations.Part04.FunctionDef.Replace
import CppStd.Declarations.Part04.StructBind
import CppStd.Declarations.Part04.Enum.Decl
import CppStd.Declarations.Part04.Enum.Udecl
import CppStd.Declarations.Part04.Namespace.General
import CppStd.Declarations.Part04.Namespace.Udir
import CppStd.Declarations.Part04.Namespace.Udecl
import CppStd.Declarations.Part04.Namespace.UdirOrder
import CppStd.Declarations.Part04.Namespace.UdeclClass
import CppStd.Declarations.Part04.Asm
import CppStd.Declarations.Part04.Link
import CppStd.Declarations.Part04.Link.FnType

/-!
# Unit declarations-04: [dcl.fct.def] through [dcl.link]

Umbrella module for the formalization of [declarations.tex] lines 7071–9646:
function definitions (general, default, deleted, coroutine, replaceable),
structured binding declarations, enumerations, namespaces and the `using`
declaration, the `asm` declaration and linkage specifications. The
subclause models live in the helper modules imported above; the shared
vocabulary of the unit (declarations, correspondence, the namespace tree
and lookup) is in `CppStd.Declarations.Part04.Pre`.

## Section-level entities of [dcl.fct.def]

[dcl.fct.def] itself has no paragraphs; its grammar (function-definition,
function-body, deleted-function-body and defaulted-function-body) is
formalized in `CppStd.Declarations.Part04.FunctionDef.General` together with
[dcl.fct.def.general], and the semantic vocabulary shared by the
subclauses is summarized below.
-/

namespace CppStd.Declarations.Part04

/-- [dcl.fct.def] grammar: a function-definition is a decl-specifier-seq,
declarator and body; the body is a compound-statement, function-try-block,
`= default ;` or `= delete ;`. -/
inductive FunctionBodyKind where
  /-- A compound statement. -/
  | compound
  /-- A function-try-block. -/
  | functionTryBlock
  /-- `= default ;` ([dcl.fct.def.default]). -/
  | defaulted
  /-- `= delete ;` ([dcl.fct.def.delete]). -/
  | deleted
  deriving Repr, DecidableEq, Inhabited

/-- The subclause of [dcl.fct.def] governing each kind of body. -/
def FunctionBodyKind.subclause : FunctionBodyKind → String
  | .compound => "dcl.fct.def.general"
  | .functionTryBlock => "dcl.fct.def.general"
  | .defaulted => "dcl.fct.def.default"
  | .deleted => "dcl.fct.def.delete"

/-- Whether a body of this kind makes the function a coroutine
([dcl.fct.def.coroutine]): only a compound-statement or function-try-block
body can contain `co_await`, `co_yield` or `co_return`. -/
def FunctionBodyKind.canBeCoroutine : FunctionBodyKind → Bool
  | .compound | .functionTryBlock => true
  | _ => false

/-- A function definition in the umbrella model: its declarator, body kind
and whether the body is a coroutine. -/
structure UnitFunctionDefinition where
  /-- The declarator. -/
  declarator : FunctionDeclarator
  /-- Kind of body. -/
  body : FunctionBodyKind
  /-- Whether the body contains coroutine keywords. -/
  hasCoroutineKeywords : Bool
  deriving Inhabited

/-- A function definition is a coroutine iff its body can be one (a
compound statement or function-try-block) and it contains a coroutine
keyword. -/
def UnitFunctionDefinition.isCoroutine (d : UnitFunctionDefinition) : Bool :=
  d.body.canBeCoroutine && d.hasCoroutineKeywords

theorem isCoroutine_deleted (d : UnitFunctionDefinition) (h : d.body = .deleted) :
    d.isCoroutine = false := by
  simp only [UnitFunctionDefinition.isCoroutine, h, FunctionBodyKind.canBeCoroutine,
    Bool.false_and]

/-- [dcl.fct.def]/1: a function definition is a declaration that introduces
the function and provides its body; a function whose body is `= default ;`
or `= delete ;` is a special member function ([dcl.fct.def.default]). -/
def UnitFunctionDefinition.isSpecialMemberDefinition (d : UnitFunctionDefinition) : Bool :=
  d.body == .defaulted || d.body == .deleted

end CppStd.Declarations.Part04
