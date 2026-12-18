import CppStd.Core
import CppStd.Grammar
import CppStd.Exceptions.Part01.Types

/-!
# [except.pre] Preamble: grammar, try blocks, handlers, control-flow-limited statements
-/

namespace CppStd.Exceptions.Part01

open CppStd.Grammar

/-! ## The grammar of [except.pre] (the `bnf` block before [except.pre]/2) -/

/-- `try-block: try compound-statement handler-seq` ([except.pre]). -/
def tryBlockRule : Rule where
  name := "try-block"
  label := "except.pre"
  alts := [[.t "try", .nt "compound-statement", .nt "handler-seq"]]

/-- `function-try-block: try ctor-initializer opt compound-statement handler-seq`
([except.pre]). -/
def functionTryBlockRule : Rule where
  name := "function-try-block"
  label := "except.pre"
  alts := [[.t "try", .opt (.nt "ctor-initializer"), .nt "compound-statement", .nt "handler-seq"]]

/-- `handler-seq: handler handler-seq opt` ([except.pre]). -/
def handlerSeqRule : Rule where
  name := "handler-seq"
  label := "except.pre"
  alts := [[.nt "handler", .opt (.nt "handler-seq")]]

/-- `handler: catch ( exception-declaration ) compound-statement` ([except.pre]). -/
def handlerRule : Rule where
  name := "handler"
  label := "except.pre"
  alts := [[.t "catch", .t "(", .nt "exception-declaration", .t ")", .nt "compound-statement"]]

/-- `exception-declaration: attribute-specifier-seq opt type-specifier-seq declarator |
attribute-specifier-seq opt type-specifier-seq abstract-declarator opt | ...`
([except.pre]). -/
def exceptionDeclarationRule : Rule where
  name := "exception-declaration"
  label := "except.pre"
  alts :=
    [[.opt (.nt "attribute-specifier-seq"), .nt "type-specifier-seq", .nt "declarator"],
     [.opt (.nt "attribute-specifier-seq"), .nt "type-specifier-seq", .opt (.nt "abstract-declarator")],
     [.t "..."]]

/-- The grammar of [except.pre] as data: every nonterminal of the subclause,
each defined exactly once. -/
def preGrammar : Grammar :=
  [tryBlockRule, functionTryBlockRule, handlerSeqRule, handlerRule, exceptionDeclarationRule]

example : preGrammar.duplicates = [] := by decide

example : (preGrammar.find? "handler-seq").map (·.alts.length) = some 1 := by decide

/-- The nonterminals the grammar of [except.pre] uses but does not define:
`compound-statement` ([stmt.pre]), `ctor-initializer` ([class.mem]),
`attribute-specifier-seq` ([dcl.attr]), `type-specifier-seq` ([dcl.type]),
`declarator` and `abstract-declarator` ([dcl.decl]). -/
example : (preGrammar.undefined.filter (fun n => n == "compound-statement" || n == "ctor-initializer" ||
    n == "attribute-specifier-seq" || n == "type-specifier-seq" || n == "declarator" ||
    n == "abstract-declarator")) = preGrammar.undefined := by decide

/-- [except.pre]/2: the optional attribute-specifier-seq in an exception-declaration
appertains to the parameter of the catch clause. -/
example : ExceptionDeclaration.attributesAppertainToParameter (.catchAll) = false := by decide
example : ExceptionDeclaration.attributesAppertainToParameter
    (.decl none {} (.class_ (.mk 0))) = true := by decide

/-! ## Kinds of try blocks ([except.pre]/3 note, [except.pre]/4) -/

/-- The kind of function whose body a function-try-block is part of. -/
inductive FunctionKind where
  /-- A function that is neither a constructor nor a destructor. -/
  | ordinary
  /-- [class.ctor]. -/
  | constructor
  /-- [class.dtor]. -/
  | destructor
  deriving Repr, DecidableEq, Inhabited

/-- A try block in the terminology of [except] ([except.pre]/3 note): either a
`try-block` or a `function-try-block`. A `try-block` is a statement
([stmt.pre]). -/
inductive TryBlockKind where
  /-- `try-block` ([except.pre]). -/
  | tryBlock
  /-- `function-try-block` of the body of a function of the given kind. -/
  | functionTryBlock (fn : FunctionKind)
  deriving Repr, DecidableEq, Inhabited

/-- [except.pre]/3 note: in this Clause "try block" means either kind. -/
def isTryBlock : TryBlockKind → Bool
  | .tryBlock => true
  | .functionTryBlock _ => true

/-- Whether a try block is a `try-block` proper (a statement), as opposed to a
function-try-block. -/
def isStatement : TryBlockKind → Bool
  | .tryBlock => true
  | .functionTryBlock _ => false

/-! ## Control-flow-limited statements ([except.pre]/3) -/

/-- The compound-statement of a try block or of a handler; a
control-flow-limited statement ([stmt.label]/1). Labels declared inside can
only be jumped to src inside. -/
structure Region where
  /-- Identity of the compound-statement. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A statement together with the control-flow-limited statement that
directly contains it. -/
structure Statement where
  /-- The enclosing compound-statement of a try block or handler, if any. -/
  region : Region
  deriving Repr, DecidableEq, Inhabited

/-- [except.pre]/3: a `goto`, `break`, `return` or `continue` can transfer
control out of a try block or handler; a jump whose target is a label in a
different control-flow-limited statement is ill-formed ([stmt.label]/1). -/
def jumpWellFormed (target src : Statement) : Bool := target.region == src.region

/-- [except.pre]/3 as a requirement. -/
def jumpRequirement (target src : Statement) : Requirement where
  holds := jumpWellFormed target src = true
  onViolation := .illFormed

/-- Regions of the example in [except.pre]/3: the body of `f`, the compound
statement of the try block, and the compound statement of the handler. -/
def outerRegion : Region := ⟨0⟩
def tryRegion : Region := ⟨1⟩
def handlerRegion : Region := ⟨2⟩

/-- `l1: ;` is in the try block, `l2: ;` is in the handler. -/
def l1 : Statement := ⟨tryRegion⟩
def l2 : Statement := ⟨handlerRegion⟩

/-- The example in [except.pre]/3, goto by goto. -/
example : jumpWellFormed l1 ⟨outerRegion⟩ = false := by decide -- goto l1; src f: error
example : jumpWellFormed l2 ⟨outerRegion⟩ = false := by decide -- goto l2; src f: error
example : jumpWellFormed l1 ⟨tryRegion⟩ = true := by decide -- goto l1; src try: OK
example : jumpWellFormed l2 ⟨tryRegion⟩ = false := by decide -- goto l2; src try: error
example : jumpWellFormed l1 ⟨handlerRegion⟩ = false := by decide -- goto l1; src handler: error
example : jumpWellFormed l2 ⟨handlerRegion⟩ = true := by decide -- goto l2; src handler: OK

/-- [except.pre]/3: when control leaves a try block or handler by a jump, each
variable declared in the try block is destroyed in the context that directly
contains its declaration; the try blocks being left are exited innermost
first, and the variables of each are destroyed in reverse order of
construction ([except.ctor]/2). -/
structure LocalVariable where
  /-- Identity of the variable. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A try block with the automatic variables declared in its compound
statement, in order of construction, and the handlers attached to it. -/
structure TryBlock where
  /-- Kind of the try block. -/
  kind : TryBlockKind
  /-- Automatic variables declared in the try block and still alive, in
  order of completion of construction. -/
  vars : List LocalVariable
  /-- The handler-seq, in order of appearance ([except.handle]/4). -/
  handlers : List ExceptionDeclaration
  deriving DecidableEq, Inhabited

/-- The destruction performed when control leaves the try blocks `blocks`
(innermost first) by a `goto`, `break`, `return` or `continue`: for each block,
its live variables in reverse order of construction, each in the context of
its declaration, i.e. with the handlers of that block active. -/
def destructionOnExit (blocks : List TryBlock) : List (TryBlock × LocalVariable) :=
  blocks.flatMap fun b => b.vars.reverse.map (b, ·)

/-- A try block's own variables are destroyed before those of blocks that
directly contain it. -/
theorem destructionOnExit_cons (b : TryBlock) (bs : List TryBlock) :
    destructionOnExit (b :: bs) = b.vars.reverse.map (b, ·) ++ destructionOnExit bs := rfl

/-- The example in [except.pre]/3: `lab: try { T1 t1; try { T2 t2; if
(condition) goto lab; } catch(...) { handler 2 } } catch(...) { handler 1 }`.
Executing `goto lab;` destroys `t2` (handler 2 active), then `t1` (handler 1
active). -/
def t1 : LocalVariable := ⟨1⟩
def t2 : LocalVariable := ⟨2⟩

def outerBlock : TryBlock where
  kind := .tryBlock
  vars := [t1]
  handlers := [.catchAll] -- handler 1
def innerBlock : TryBlock where
  kind := .tryBlock
  vars := [t2]
  handlers := [.catchAll] -- handler 2

/-- The sequence of (block whose handlers are active, variable destroyed). -/
example : destructionOnExit [innerBlock, outerBlock] = [(innerBlock, t2), (outerBlock, t1)] := by
  decide

/-- The exception handler that catches an exception thrown by the destructor of
a variable being destroyed on exit: the handlers of the block in which it was
declared. -/
def handlerForDestruction (_blocks : List TryBlock) : List (TryBlock × LocalVariable) →
    List (List ExceptionDeclaration) :=
  List.map fun (b, _) => b.handlers

/-- For the example, `t2` is destroyed with handler 2 active and `t1` with
handler 1 active. -/
example : handlerForDestruction [innerBlock, outerBlock]
    (destructionOnExit [innerBlock, outerBlock]) = [innerBlock.handlers, outerBlock.handlers] := by
  decide

/-! ## Function-try-blocks ([except.pre]/4) -/

/-- Where an exception is thrown, relative to the function whose
function-try-block is under consideration. -/
inductive ThrowSite where
  /-- During the evaluation of the ctor-initializer ([class.base.init]). -/
  | inCtorInitializer
  /-- During the execution of the compound-statement (function body). -/
  | inCompoundStatement
  /-- During the initialization of the class's subobjects. -/
  | inSubobjectInitialization
  /-- During the destruction of the class's subobjects. -/
  | inSubobjectDestruction
  /-- Outside this function's body, initializer and subobjects. -/
  | elsewhere
  deriving Repr, DecidableEq, Inhabited

/-- [except.pre]/4: a function-try-block associates a handler-seq with the
ctor-initializer, if present, and the compound-statement. An exception thrown
during the execution of the compound-statement or, for constructors and
destructors, during the initialization or destruction, respectively, of the
class's subobjects, transfers control to a handler in the function-try-block
in the same way as for a `try-block`. -/
def handledByFunctionTryBlock (fn : FunctionKind) (site : ThrowSite) : Bool :=
  match site with
  | .inCtorInitializer => true
  | .inCompoundStatement => true
  | .inSubobjectInitialization => fn == FunctionKind.constructor
  | .inSubobjectDestruction => fn == FunctionKind.destructor
  | .elsewhere => false

/-- A constructor's function-try-block covers its ctor-initializer, body and
subobject initialization, but not subobject destruction. -/
example : handledByFunctionTryBlock .constructor .inCtorInitializer = true := by decide
example : handledByFunctionTryBlock .constructor .inCompoundStatement = true := by decide
example : handledByFunctionTryBlock .constructor .inSubobjectInitialization = true := by decide
example : handledByFunctionTryBlock .constructor .inSubobjectDestruction = false := by decide

/-- A destructor's function-try-block covers its body and subobject destruction. -/
example : handledByFunctionTryBlock .destructor .inSubobjectDestruction = true := by decide
example : handledByFunctionTryBlock .destructor .inSubobjectInitialization = false := by decide

/-- An ordinary function's function-try-block covers only its body. -/
example : handledByFunctionTryBlock .ordinary .inCompoundStatement = true := by decide
example : handledByFunctionTryBlock .ordinary .inSubobjectInitialization = false := by decide

end CppStd.Exceptions.Part01
