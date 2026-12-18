import CppStd.Grammar
import CppStd.Declarations.Part04.Pre

/-!
# [dcl.fct.def.general]: function definitions (paragraphs 1–8)
-/

namespace CppStd.Declarations.Part04

open CppStd.Grammar

/-! ## The grammar of [dcl.fct.def.general]/1 -/

/-- `deleted-function-body`: `= delete ;` or
`= delete ( unevaluated-string ) ;`. -/
inductive DeletedFunctionBody where
  /-- `= delete ;` -/
  | plain
  /-- `= delete ( msg ) ;` -/
  | withMessage (msg : String)
  deriving Repr, DecidableEq, Inhabited

/-- The message of a deleted-function-body, if any ([dcl.fct.def.delete]/2). -/
def DeletedFunctionBody.message : DeletedFunctionBody → Option String
  | .plain => none
  | .withMessage s => some s

/-- `function-body`. -/
inductive FunctionBody where
  /-- `opt ctor-initializer compound-statement`; the flag records whether a
  `ctor-initializer` is present. -/
  | compound (hasCtorInitializer : Bool)
  /-- `function-try-block` -/
  | tryBlock
  /-- `= default ;` -/
  | defaulted
  /-- `deleted-function-body` -/
  | deleted (body : DeletedFunctionBody)
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.default]/1: a function-body of the form `= default ;`. -/
def FunctionBody.isDefaulted : FunctionBody → Bool
  | .defaulted => true
  | _ => false

/-- [dcl.fct.def.delete]/1: a function-body that is a `deleted-function-body`. -/
def FunctionBody.isDeleted : FunctionBody → Bool
  | .deleted _ => true
  | _ => false

/-- Whether the body is one of the special forms `= default ;` or
`= delete ... ;` (i.e., not a compound statement or function-try-block). -/
def FunctionBody.isSpecial : FunctionBody → Bool
  | .compound _ | .tryBlock => false
  | _ => true

/-- The terminal word of a `deleted-function-body`. -/
def DeletedFunctionBody.tokens : DeletedFunctionBody → List String
  | .plain => ["=", "delete", ";"]
  | .withMessage s => ["=", "delete", "(", s, ")", ";"]

/-- Every `deleted-function-body` is derived by the draft's grammar
(`rule_declarations_78`), given that its `unevaluated-string` is derived. -/
theorem deleted_function_body_derives (interp : String → List String → Prop)
    (b : DeletedFunctionBody)
    (hs : ∀ s ∈ b.message.toList, Derives rules interp (.nt "unevaluated-string") [s]) :
    Derives rules interp (.nt "deleted-function-body") b.tokens := by
  rcases b with _ | s
  · exact Derives.nt (by decide : rule_declarations_78 ∈ rules) rfl
      (by decide : [Sym.t "=", Sym.t "delete", Sym.t ";"] ∈ rule_declarations_78.alts)
      (DerivesSeq.cons (Derives.t "=") (DerivesSeq.cons (Derives.t "delete")
        (DerivesSeq.cons (Derives.t ";") DerivesSeq.nil)))
  · have h := hs s (by simp [DeletedFunctionBody.message])
    exact Derives.nt (by decide : rule_declarations_78 ∈ rules) rfl
      (by decide : [Sym.t "=", Sym.t "delete", Sym.t "(", Sym.nt "unevaluated-string",
        Sym.t ")", Sym.t ";"] ∈ rule_declarations_78.alts)
      (DerivesSeq.cons (Derives.t "=") (DerivesSeq.cons (Derives.t "delete")
        (DerivesSeq.cons (Derives.t "(") (DerivesSeq.cons h
          (DerivesSeq.cons (Derives.t ")") (DerivesSeq.cons (Derives.t ";") DerivesSeq.nil))))))

/-- A derived sequence beginning with a terminal starts with that terminal. -/
theorem DerivesSeq_cons_t {g : Grammar} {interp : String → List String → Prop}
    {a : String} {ss : List Sym} {w : List String}
    (h : DerivesSeq g interp (.t a :: ss) w) :
    ∃ ws, w = [a] ++ ws ∧ DerivesSeq g interp ss ws := by
  cases h with
  | cons h1 h2 =>
    rename_i w₁ ws₁
    cases h1
    exact ⟨ws₁, rfl, h2⟩

/-- A derived sequence beginning with a nonterminal starts with a word derived
from that nonterminal. -/
theorem DerivesSeq_cons_nt {g : Grammar} {interp : String → List String → Prop}
    {n : String} {ss : List Sym} {w : List String}
    (h : DerivesSeq g interp (.nt n :: ss) w) :
    ∃ ws u, w = u ++ ws ∧ Derives g interp (.nt n) u ∧ DerivesSeq g interp ss ws := by
  cases h with
  | cons h1 h2 =>
    rename_i w₁ ws₁
    exact ⟨ws₁, w₁, rfl, h1, h2⟩

/-- Only the empty word derives the empty symbol sequence. -/
theorem DerivesSeq_nil {g : Grammar} {interp : String → List String → Prop} {w : List String}
    (h : DerivesSeq g interp [] w) : w = [] := by
  cases h with
  | nil => rfl

/-- Soundness: a word derived for `deleted-function-body` by the draft's
grammar is `= delete ;`, or `= delete ( u ) ;` where `u` is derived for
`unevaluated-string`. -/
theorem deleted_function_body_derives_inv (interp : String → List String → Prop)
    {w : List String} (h : Derives rules interp (.nt "deleted-function-body") w) :
    w = DeletedFunctionBody.tokens .plain ∨
      ∃ u, w = ["=", "delete", "("] ++ u ++ [")", ";"] ∧
        Derives rules interp (.nt "unevaluated-string") u := by
  have hf : rules.filter (·.name == "deleted-function-body") = [rule_declarations_78] := by
    decide
  have hr : ∀ r ∈ rules, r.name = "deleted-function-body" → r = rule_declarations_78 := by
    intro r hmem hn
    have hin : r ∈ rules.filter (·.name == "deleted-function-body") :=
      List.mem_filter.mpr ⟨hmem, by simp [hn]⟩
    rw [hf, List.mem_singleton] at hin
    exact hin
  cases h with
  | nt hmem hn hmem' hseq =>
    rw [hr _ hmem hn] at hmem'
    simp only [rule_declarations_78, List.mem_cons] at hmem'
    rcases hmem' with alt_eq | hmem'
    · rw [alt_eq] at hseq
      obtain ⟨ws₁, hw₁, h₂⟩ := DerivesSeq_cons_t hseq
      obtain ⟨ws₂, hw₂, h₃⟩ := DerivesSeq_cons_t h₂
      obtain ⟨ws₃, hw₃, h₄⟩ := DerivesSeq_cons_t h₃
      rw [DerivesSeq_nil h₄] at hw₃
      simp only [List.append_nil] at hw₃
      exact Or.inl (by simp [DeletedFunctionBody.tokens, hw₃, hw₂, hw₁])
    · simp at hmem'
      rw [hmem'] at hseq
      obtain ⟨ws₁, hw₁, h₂⟩ := DerivesSeq_cons_t hseq
      obtain ⟨ws₂, hw₂, h₃⟩ := DerivesSeq_cons_t h₂
      obtain ⟨ws₃, hw₃, h₄⟩ := DerivesSeq_cons_t h₃
      obtain ⟨ws₄, u, hu, hu_der, h₅⟩ := DerivesSeq_cons_nt h₄
      obtain ⟨ws₅, hw₅, h₆⟩ := DerivesSeq_cons_t h₅
      obtain ⟨ws₆, hw₆, h₇⟩ := DerivesSeq_cons_t h₆
      rw [DerivesSeq_nil h₇] at hw₆
      simp only [List.append_nil] at hw₆
      exact Or.inr ⟨u, by simp [hu, hw₅, hw₆, hw₃, hw₂, hw₁], hu_der⟩

/-- With the fact ([lex.string.uneval], not reproduced here) that an
`unevaluated-string` derives a single token, the derived word is the token
sequence of exactly one `DeletedFunctionBody`. -/
theorem deleted_function_body_derives_inv_single (interp : String → List String → Prop)
    (single : ∀ u, Derives rules interp (.nt "unevaluated-string") u → ∃ s, u = [s])
    {w : List String} (h : Derives rules interp (.nt "deleted-function-body") w) :
    ∃ b : DeletedFunctionBody, w = b.tokens := by
  rcases deleted_function_body_derives_inv interp h with h' | ⟨u, hw, hd⟩
  · exact ⟨.plain, h'⟩
  · obtain ⟨s, hs⟩ := single u hd
    exact ⟨.withMessage s, by rw [hw, hs]; simp [DeletedFunctionBody.tokens]⟩

/-! ## Function definitions -/

/-- A `parameter-declaration` ([dcl.fct.param], [dcl.fct.default]): an
optional name (unused parameters need not be named, [dcl.fct.def.general]/6)
and a type. -/
structure ParamDecl where
  name : Option String
  ty : QualType
  /-- The parameter has a default argument. -/
  hasDefaultArg : Bool := false
  deriving Inhabited

/-- The declarator of a function together with what [dcl.fct] needs to decide
whether `declarator ;` is a well-formed function declaration. -/
structure FunctionDeclarator where
  name : String
  /-- Return type ([dcl.fct]). -/
  ret : QualType
  params : List ParamDecl := []
  /-- The parameter-declaration-clause ends with an ellipsis. -/
  variadic : Bool := false
  cv : CV := {}
  ref : RefQualifier := none
  isNoexcept : Bool := false
  /-- A constructor ([class.ctor]). -/
  isConstructor : Bool := false
  /-- Declares a templated function ([temp]). -/
  isTemplate : Bool := false
  /-- Is a `member-declaration` ([class.mem]). -/
  isMemberDeclaration : Bool := false
  deriving Inhabited

/-- [dcl.fct.def.general]/1: the two forms of `function-definition`. -/
structure FunctionDefinition where
  /-- `attribute-specifier-seq` appertaining to the function. -/
  attributes : List String := []
  /-- `decl-specifier-seq` (`void` or absent in the `void f();` test). -/
  declSpecifiers : List String := []
  declarator : FunctionDeclarator := default
  /-- `virt-specifier-seq` -/
  virtSpecifiers : List String := []
  /-- The definition has a `requires-clause`. -/
  requiresClause : Bool := false
  /-- `function-contract-specifier-seq` -/
  contracts : List String := []
  body : FunctionBody := .compound false
  deriving Inhabited

/-- Kinds of scope a declaration can inhabit ([basic.scope]). -/
inductive ScopeKind where
  /-- Namespace scope, including the global scope ([basic.scope.namespace]/1). -/
  | namespace
  | class_
  | block
  | functionParameter
  | function
  /-- Any other scope (template parameter scope, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Status of a class type at a point of the program ([class], [class.abstract]). -/
inductive ClassStatus where
  | complete | incomplete | abstract
  deriving Repr, DecidableEq, Inhabited

/-- Facts about the program that the rules of [dcl.fct.def.general] refer to. -/
structure DefinitionEnv where
  /-- Status of each class type within the function body. -/
  classStatus : EntityId → ClassStatus := fun _ => .complete
  /-- Scope the definition inhabits. -/
  scope : ScopeKind := .namespace
  /-- Whether `declarator ;` is a well-formed function declaration ([dcl.fct]),
  i.e. the rule owned by [dcl.fct]/... that a definition's declarator must
  satisfy. -/
  declWellFormed : FunctionDeclarator → Bool := fun _ => true
  deriving Inhabited

/-- [dcl.fct.def.general]/2: the type of a parameter or the return type for a
function definition shall not be a (possibly cv-qualified) class type that is
incomplete or abstract within the function body, unless the function is
deleted. -/
def typeAllowedInDefinition (env : DefinitionEnv) (deleted : Bool) (q : QualType) : Bool :=
  deleted || !(match q.ty with
    | .class_ e => env.classStatus e != .complete
    | _ => false)

/-- [dcl.fct.def.general]/2: `void declarator ;` or `declarator ;` shall be a
well-formed function declaration; a function shall be defined only in
namespace or class scope. -/
def FunctionDefinition.wellFormedAsDeclaration (env : DefinitionEnv) (fd : FunctionDefinition) : Bool :=
  env.declWellFormed fd.declarator && (env.scope == .namespace || env.scope == .class_)

/-- [dcl.fct.def.general]/2: parameter and return types of a definition. -/
def FunctionDefinition.typesAllowed (env : DefinitionEnv) (fd : FunctionDefinition) : Bool :=
  typeAllowedInDefinition env fd.body.isDeleted fd.declarator.ret &&
    fd.declarator.params.all (fun p => typeAllowedInDefinition env fd.body.isDeleted p.ty)

/-- [dcl.fct.def.general]/4: a `ctor-initializer` is used only in a
constructor; see [class.ctor] and [class.init]. -/
def FunctionDefinition.ctorInitializerAllowed (fd : FunctionDefinition) : Bool :=
  match fd.body with
  | .compound true => fd.declarator.isConstructor
  | _ => true

/-- [dcl.fct.def.general]/1: a `function-definition` with a
`virt-specifier-seq` shall be a `member-declaration`; a `function-definition`
with a `requires-clause` shall define a templated function. -/
def FunctionDefinition.virtAndRequiresAllowed (fd : FunctionDefinition) : Bool :=
  (fd.virtSpecifiers.isEmpty || fd.declarator.isMemberDeclaration) &&
    (!fd.requiresClause || fd.declarator.isTemplate)

/-- The conformance of a function definition to [dcl.fct.def.general]/1–2, 4. -/
def FunctionDefinition.conformance (env : DefinitionEnv) (fd : FunctionDefinition) : Conformance :=
  if !fd.virtAndRequiresAllowed then .illFormed
  else if !fd.wellFormedAsDeclaration env then .illFormed
  else if !fd.typesAllowed env then .illFormed
  else if !fd.ctorInitializerAllowed then .illFormed
  else .wellFormed

/-- A definition satisfying every rule is well-formed. -/
theorem FunctionDefinition.conformance_wellFormed (env : DefinitionEnv) (fd : FunctionDefinition)
    (h₁ : fd.virtAndRequiresAllowed) (h₂ : fd.wellFormedAsDeclaration env)
    (h₃ : fd.typesAllowed env) (h₄ : fd.ctorInitializerAllowed) :
    fd.conformance env = .wellFormed := by
  simp [conformance, h₁, h₂, h₃, h₄]

/-- A definition violating a rule is ill-formed. -/
theorem FunctionDefinition.conformance_illFormed_of_violation (env : DefinitionEnv)
    (fd : FunctionDefinition) (h : ¬fd.wellFormedAsDeclaration env) :
    fd.conformance env = .illFormed := by
  simp [conformance, h]

/-! ### Examples and notes of [dcl.fct.def.general]/3, 6, 8 -/

/-- The example of [dcl.fct.def.general]/3: `int max(int a, int b, int c) {
... }`. -/
def intT : QualType := QualType.unqual (CppType.fundamental Fundamental.int)

def maxDeclarator : FunctionDeclarator :=
  FunctionDeclarator.mk "max" intT
    [ParamDecl.mk (some "a") intT false, ParamDecl.mk (some "b") intT false,
      ParamDecl.mk (some "c") intT false]
    false {} none false false false false

def maxDefinition : FunctionDefinition :=
  FunctionDefinition.mk ["int"] [] maxDeclarator [] false [] (.compound false)

/-- The example of [dcl.fct.def.general]/6: unused parameters need not be
named: `void print(int a, int)`. -/
def printDefinition : FunctionDefinition :=
  FunctionDefinition.mk ["void"] []
    (FunctionDeclarator.mk "print" (QualType.unqual (CppType.fundamental Fundamental.void))
      [ParamDecl.mk (some "a") intT false, ParamDecl.mk none intT false]
      false {} none false false false false)
    [] false [] (.compound false)

#guard printDefinition.declarator.params[1]!.name.isNone
#guard printDefinition.conformance {} = .wellFormed

/-! ## Function-local predefined variables -/

/-- [dcl.fct.def.general]/7: a *function-local predefined variable* is a
variable with static storage duration that is implicitly defined in a
function parameter scope. -/
structure PredefinedVariable where
  name : String
  ty : QualType
  storageDuration : StorageDuration := .static
  scope : ScopeKind := .functionParameter
  deriving Inhabited

/-- [dcl.fct.def.general]/8: the implementation-defined string resulting from
`__func__` (a function name). -/
structure FuncNameChoice where
  /-- The string a function name designates in `__func__`. -/
  name : FunctionDeclarator → String
  deriving Inhabited

/-- [dcl.fct.def.general]/8: `__func__` is defined as if
`static const char __func__[] = "<function-name>";` had been provided in the
function parameter scope. -/
def funcVariable (choice : FuncNameChoice) (d : FunctionDeclarator) : PredefinedVariable :=
  let s := choice.name d
  { name := "__func__", ty := QualType.mk {} (CppType.array (QualType.mk CV.c (CppType.fundamental Fundamental.char)) (some (s.length + 1))) }

#guard (funcVariable { name := fun _ => "S" } default).ty ==
  QualType.mk {} (CppType.array (QualType.mk CV.c (CppType.fundamental Fundamental.char)) (some 2))

/-- It is unspecified whether such a variable has an address distinct from that
of any other object in the program. -/
def funcVariableAddressDistinct : BehaviorClass := .unspecified

/-- Program points at which the draft's example of [dcl.fct.def.general]/8
mentions `__func__`. -/
inductive ProgramPoint where
  /-- A `mem-initializer` of a constructor. -/
  | ctorInitializer
  /-- The function body. -/
  | body
  /-- A default argument, which is parsed in the scope enclosing the function
  ([dcl.fct.default]). -/
  | defaultArgument
  deriving Repr, DecidableEq

/-- Whether a name of the function parameter scope is visible at a point. -/
def visibleAt : ProgramPoint → Bool
  | .ctorInitializer => true
  | .body => true
  | .defaultArgument => false

/-- The example: `S() : s(__func__) { }` is well-formed; `void f(const char*
s = __func__);` is ill-formed because `__func__` is undeclared there. -/
def useOfFunc (p : ProgramPoint) : Conformance :=
  if visibleAt p then .wellFormed else .illFormed

#guard useOfFunc .ctorInitializer = .wellFormed
#guard useOfFunc .defaultArgument = .illFormed

end CppStd.Declarations.Part04
