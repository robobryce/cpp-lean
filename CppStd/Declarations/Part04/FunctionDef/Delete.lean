import CppStd.Declarations.Part04.FunctionDef.Default

/-!
# [dcl.fct.def.delete]: deleted definitions (paragraphs 1–4)
-/
namespace CppStd.Declarations.Part04

/-! ## Paragraph 1: deleted definitions and deleted functions -/

/-- How a function got its deleted definition ([dcl.fct.def.delete]/1,
[dcl.fct.def.default]/5). -/
inductive DeletedCause where
  /-- Its `function-body` is a `deleted-function-body`. -/
  | deletedFunctionBody (body : DeletedFunctionBody)
  /-- An explicitly-defaulted definition of the function where the function is
  defined as deleted. -/
  | defaulted
  /-- Implicitly defined as deleted ([dcl.fct.def.default]/5). -/
  | implicit
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.delete]/1: a *deleted definition* is a function definition
whose function-body is a `deleted-function-body` or an explicitly-defaulted
definition where the function is defined as deleted. -/
def DeletedCause.isDeletedDefinition : DeletedCause → Bool
  | .deletedFunctionBody _ | .defaulted => true
  | .implicit => false

/-- A *deleted function* ([dcl.fct.def.delete]/1): a function with a deleted
definition or a function that is implicitly defined as deleted. -/
structure DeletedFn where
  cause : DeletedCause
  /-- Whether the deleted definition is on the first declaration of the
  function or, for an explicit specialization of a function template, the
  first declaration of that specialization ([dcl.fct.def.delete]/4). -/
  onFirstDeclaration : Bool
  /-- An implicitly declared allocation or deallocation function
  ([basic.stc.dynamic]). -/
  isImplicitAllocFn : Bool := false
  deriving Inhabited

/-- Every `DeletedFn` is a deleted function: it has a deleted definition or
is implicitly defined as deleted. -/
theorem DeletedFn.isDeletedFunction (d : DeletedFn) :
    d.cause.isDeletedDefinition ∨ d.cause = .implicit := by
  cases d.cause with
  | deletedFunctionBody _ => exact Or.inl rfl
  | defaulted => exact Or.inl rfl
  | implicit => exact Or.inr rfl

/-- [dcl.fct.def.delete]/1: the `unevaluated-string` of a
`deleted-function-body`, if the function was deleted that way. -/
def DeletedFn.message (d : DeletedFn) : Option String :=
  match d.cause with
  | .deletedFunctionBody b => b.message
  | _ => none

/-! ## Paragraph 2: designating a deleted function -/

/-- Kinds of construct that designate a function ([dcl.fct.def.delete]/2). -/
inductive UsageKind where
  /-- Declaring the function. -/
  | declaration
  /-- Appearing as the operand of a `reflect-expression` ([expr.reflect]). -/
  | reflectOperand
  /-- Calling the function implicitly or explicitly. -/
  | call
  /-- Forming a pointer or pointer-to-member to the function. -/
  | formPointer
  /-- The implicit odr-use ([term.odr.use]) of a virtual function, which does
  not by itself constitute a reference to the function. -/
  | implicitOdrUseOfVirtual
  /-- Any other construct that designates the function. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A construct that designates a function, with the information whether the
expression in which it appears is potentially evaluated. -/
structure Usage where
  kind : UsageKind
  /-- The expression is potentially evaluated ([intro.execution]). -/
  potentiallyEvaluated : Bool := true
  deriving Inhabited

/-- [dcl.fct.def.delete]/2: a construct that designates a deleted function
implicitly or explicitly, other than to declare it or appear as the operand of
a `reflect-expression`, is ill-formed. The implicit odr-use of a virtual
function does not by itself constitute a reference. -/
def designatingDeleted (u : Usage) : Conformance :=
  match u.kind with
  | .declaration | .reflectOperand | .implicitOdrUseOfVirtual => .wellFormed
  | _ => .illFormed

/-- It applies even for references in expressions that are not potentially
evaluated. -/
theorem designatingDeleted_unevaluated (k : UsageKind) (b₁ b₂ : Bool) :
    designatingDeleted ⟨k, b₁⟩ = designatingDeleted ⟨k, b₂⟩ := by
  cases k <;> rfl

/-- Declaring a deleted function, or naming it as the operand of a
`reflect-expression`, is not a reference to it. -/
theorem designatingDeleted_decl (b : Bool) : designatingDeleted ⟨.declaration, b⟩ = .wellFormed := by
  rfl

theorem designatingDeleted_reflect (b : Bool) : designatingDeleted ⟨.reflectOperand, b⟩ = .wellFormed := by
  rfl

/-- Calling a deleted function, or forming a pointer to it, is ill-formed,
whether or not the expression is evaluated. -/
theorem designatingDeleted_call (b : Bool) : designatingDeleted ⟨.call, b⟩ = .illFormed := by
  rfl

theorem designatingDeleted_formPointer (b : Bool) :
    designatingDeleted ⟨.formPointer, b⟩ = .illFormed := by
  rfl

/-- The implicit odr-use of a virtual function does not, by itself,
constitute a reference to it. -/
theorem designatingDeleted_implicitOdrUseOfVirtual (b : Bool) :
    designatingDeleted ⟨.implicitOdrUseOfVirtual, b⟩ = .wellFormed := by
  rfl

/-- The diagnostic message should include the text of the
`unevaluated-string`, if one is supplied ([dcl.fct.def.delete]/2,
Recommended practice). -/
def diagnostic (d : DeletedFn) : String :=
  match d.message with
  | some s => "use of deleted function: " ++ s
  | none => "use of deleted function"

theorem diagnostic_includes_message (d : DeletedFn) (s : String) (h : d.message = some s) :
    ∃ p, diagnostic d = p ++ s := by
  exact ⟨"use of deleted function: ", by simp [diagnostic, h]⟩

/-- For an overload set, only the function selected by overload resolution is
referenced: a deleted candidate that is not selected does not make the call
ill-formed, and a selected deleted function does. -/
def callConformance (args : List Fundamental) (cands : List Decl) : Conformance :=
  match resolveOverloaded cands args with
  | .selected d => if d.name == "__deleted" then .illFormed else .wellFormed
  | .ambiguous _ => .illFormed
  | .noMatch => .illFormed

/-- A declaration standing for a deleted function in the examples below. -/
def deletedCand (_name : String) (params : List CppType) (generic : Bool := false) : Decl :=
  Decl.mk "__deleted" (.function false) 0 params none .accNone false false generic

/-- A declaration standing for a non-deleted function in the examples below. -/
def liveCand (name : String) (params : List CppType) : Decl :=
  Decl.mk name (.function false) 1 params none .accNone false false false

/- The example `onlydouble` of [dcl.fct.def.delete]/3: `onlydouble() = delete`
(OK, but redundant), `template<class T> onlydouble(T) = delete;` and
`onlydouble(double)`. -/

-- The example `onlydouble` of [dcl.fct.def.delete]/3: default initialization
-- and initialization by non-`double`s select a deleted constructor.
namespace ExampleOnlydouble

def cands : List Decl :=
  [deletedCand "__deleted" [], deletedCand "__deleted" [CppType.fundamental .void] true,
    liveCand "onlydouble" [CppType.fundamental .double]]

-- `onlydouble od(1.0)` selects the live constructor: OK.
#guard callConformance [.double] cands = .wellFormed
-- `onlydouble od(1)` selects the deleted constructor template: error.
#guard callConformance [.int] cands = .illFormed
-- `onlydouble od;` (default initialization) selects a deleted function: error.
#guard callConformance [] cands = .illFormed

/-- A deleted candidate that is not selected does not make the call
ill-formed. -/
theorem notSelected_notIllFormed (d : Decl) (_name : d.name = "__deleted")
    (args : List Fundamental) (live : Decl) (hl : live.name ≠ "__deleted")
    (hs : resolveOverloaded (d :: [live]) args = .selected live) :
    callConformance args (d :: [live]) = .wellFormed := by
  have hl' : (live.name == "__deleted") = false := by simpa using hl
  simp [callConformance, hs, hl']

end ExampleOnlydouble

/-! ### The `sometype` and `moveonly` examples -/

/-- The allocation functions considered by a `new-expression` for a class
([expr.new], [class.free]: a class's own `operator new` / `operator new[]`
hide the global ones). -/
def allocationCandidates (clsNew clsNewArr : Option Decl) (isArray : Bool) : Option Decl :=
  if isArray then clsNewArr else clsNew

/-- `new sometype;` designates the class `operator new`; `new sometype[3];`
designates the class `operator new[]`. With deleted definitions of both, both
expressions are ill-formed ([dcl.fct.def.delete]/3). -/
def newExpressionConformance (clsNew clsNewArr : Option Decl) (isArray : Bool) : Conformance :=
  match allocationCandidates clsNew clsNewArr isArray with
  | some d => if d.name == "__deleted" then .illFormed else .wellFormed
  | none => .wellFormed

namespace ExampleSometype

def opNew : Decl := deletedCand "__deleted" [CppType.fundamental .void]
def opNewArr : Decl := deletedCand "__deleted" [CppType.fundamental .void]

-- `sometype* p = new sometype;` — error: deleted class `operator new`.
#guard newExpressionConformance (some opNew) (some opNewArr) false = .illFormed
-- `sometype* q = new sometype[3];` — error: deleted class `operator new[]`.
#guard newExpressionConformance (some opNew) (some opNewArr) true = .illFormed

-- Without a class allocation function the global one is used and the
-- expression is not affected by [dcl.fct.def.delete].
#guard newExpressionConformance none none false = .wellFormed

end ExampleSometype

/-- Overload selection for the `moveonly` example of [dcl.fct.def.delete]/3
(overload resolution itself is owned by [over.match]): an lvalue argument
selects the copy constructor, an rvalue the move constructor. -/
def selectOnValueCategory (rvalue : Bool) (copyCtor moveCtor : Decl) : Decl :=
  if rvalue then moveCtor else copyCtor

-- `moveonly` has a deleted copy constructor and copy assignment operator,
-- and defaulted move constructor and move assignment operator.
namespace ExampleMoveonly

def copyCtor : Decl := deletedCand "__deleted" [CppType.fundamental .void]
def moveCtor : Decl := liveCand "moveonly(moveonly&&)" [CppType.fundamental .void]

-- `moveonly q(*p);` — error: deleted copy constructor.
#guard (selectOnValueCategory false copyCtor moveCtor).name == "__deleted"
-- `moveonly r(static_cast<moveonly&&>(q));` — OK: calls the move constructor.
#guard (selectOnValueCategory true copyCtor moveCtor).name == "moveonly(moveonly&&)"

/-- Copying from an lvalue designates the deleted copy constructor, hence is
ill-formed; moving from an xvalue is well-formed. -/
def initConformance (rvalue : Bool) : Conformance :=
  let d := selectOnValueCategory rvalue copyCtor moveCtor
  if d.name == "__deleted" then .illFormed else .wellFormed

#guard initConformance false = .illFormed
#guard initConformance true = .wellFormed

end ExampleMoveonly

/-! ## Paragraph 4: consequences -/

/-- Properties of a function that follow from how it is defined. -/
structure FunctionProps where
  /-- Declared or implicitly `inline` ([dcl.inline]). -/
  isInline : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.delete]/4: a deleted function is implicitly an inline
function; the one-definition rule ([basic.def.odr]) applies to deleted
definitions. -/
def DeletedFn.props (_d : DeletedFn) : FunctionProps := ⟨true⟩

theorem DeletedFn.props_inline (d : DeletedFn) : (DeletedFn.props d).isInline := by
  simp [DeletedFn.props]

/- [dcl.fct.def.delete]/4: a deleted definition of a function shall be the
first declaration of the function or, for an explicit specialization of a
function template, the first declaration of that specialization. An implicitly
declared allocation or deallocation function ([basic.stc.dynamic]) shall not
be defined as deleted. -/
def deletedConformance (d : DeletedFn) : Conformance :=
  if !d.onFirstDeclaration then .illFormed
  else if d.isImplicitAllocFn then .illFormed
  else .wellFormed

theorem deletedConformance_laterDeclaration (d : DeletedFn) (h : ¬d.onFirstDeclaration) :
    deletedConformance d = .illFormed := by simp [deletedConformance, h]

theorem deletedConformance_implicitAlloc (d : DeletedFn) (h : d.isImplicitAllocFn) :
    deletedConformance d = .illFormed := by simp [deletedConformance, h]

theorem deletedConformance_ok (d : DeletedFn) (h₁ : d.onFirstDeclaration)
    (h₂ : ¬d.isImplicitAllocFn) : deletedConformance d = .wellFormed := by
  simp [deletedConformance, h₁, h₂]

/- A deleted definition is in all cases either well-formed or ill-formed. -/
theorem deletedConformance_total (d : DeletedFn) :
    deletedConformance d = .wellFormed ∨ deletedConformance d = .illFormed := by
  simp only [deletedConformance]
  split <;> simp

/- The example of [dcl.fct.def.delete]/4: `sometype::sometype() = delete;`
after `sometype();` is an error: the deleted definition is not the first
declaration. -/
def laterDeleted : DeletedFn := { cause := .deletedFunctionBody .plain, onFirstDeclaration := false }
def firstDeletedMsg : DeletedFn :=
  { cause := .deletedFunctionBody (.withMessage "use X"), onFirstDeclaration := true }

#guard deletedConformance laterDeleted = .illFormed
#guard deletedConformance firstDeletedMsg = .wellFormed
#guard diagnostic firstDeletedMsg = "use of deleted function: use X"

end CppStd.Declarations.Part04
