import CppStd.Templates.Part01.Arg

/-!
# [temp.pre] Templates — general
-/

namespace CppStd.Templates.Part01

/-! ## Grammar ([temp.pre]/1) -/

open CppStd.Grammar

private def t (s : String) : Sym := .t s
private def nt (n : String) : Sym := .nt n
private def opt (s : Sym) : Sym := .opt s

/-- The productions of [temp.pre]/1 as grammar data (template-declaration,
template-head, requires-clause and the declarations they may prefix). -/
def tempPreGrammar : Grammar :=
  [⟨"template-declaration", "temp.pre",
    [[nt "template-head", nt "declaration"], [nt "template-head", nt "concept-definition"]]⟩,
   ⟨"template-head", "temp.pre", [[t "template", t "<", nt "template-parameter-list", t ">", opt (nt "requires-clause")]]⟩,
   ⟨"requires-clause", "temp.pre",
    [[t "requires", nt "constraint-expression"], [t "requires", t "(", nt "parameter-declaration-list", t ")", nt "constraint-expression"]]⟩,
   ⟨"template-parameter-list", "temp.pre",
    [[nt "template-parameter"], [nt "template-parameter-list", t ",", nt "template-parameter"]]⟩,
   ⟨"constraint-expression", "temp.pre", [[nt "logical-or-expression"]]⟩,
   ⟨"concept-definition", "temp.pre",
    [[t "concept", opt (nt "concept-name"), nt "concept-name", t "=", nt "constraint-expression", t ";"]]⟩]

#guard (tempPreGrammar.find? "template-head").map (·.alts.length) = some 1
#guard (tempPreGrammar.find? "requires-clause").map (·.alts.length) = some 2
#guard tempPreGrammar.duplicates = []

/-! ## Template declarations ([temp.pre]/2–3) -/

/-- The scope in which a template is declared. -/
inductive DeclScope where
  /-- Namespace scope (including global scope). -/
  | namespace
  /-- Class scope: a member template. -/
  | class_
  /-- Function scope or block scope: only function templates may be declared here. -/
  | block
  deriving Repr, DecidableEq, Inhabited

/--
[temp.pre]/2: a *template declaration*: a template-head followed by a
declaration (class, function, variable or alias template) or a concept
definition. The template-head's `requires-clause` introduces a
constraint-expression ([temp.constr.decl]/3).
-/
structure TemplateDeclaration where
  /-- What the declaration declares. -/
  kind : TemplateKind
  /-- The declared name. -/
  name : String
  /-- The template-parameter-list of the template-head. -/
  params : List TemplateParameter
  /-- The requires-clause of the template-head, if any. -/
  requiresClause : Option CExpr := none
  /-- Whether the declaration is a friend declaration. -/
  isFriend : Bool := false
  /-- Whether the declaration is a definition. -/
  isDefinition : Bool := true
  /-- Linkage of the name. -/
  linkage : CppStd.Linkage := .external
  /-- Whether a C language linkage specification applies. -/
  cLinkage : Bool := false
  /-- Scope of the declaration. -/
  scope : DeclScope := .namespace
  deriving Repr, Inhabited

/-- [temp.pre]/2: a declaration whose template-head has an empty
template-parameter-list (`template<>`) is an explicit specialization
([temp.explicit]). -/
def TemplateDeclaration.isExplicitSpecialization (d : TemplateDeclaration) : Bool :=
  d.params.isEmpty && d.kind != .deductionGuide

/-- [temp.pre]/3: a template declaration whose declaration is a
concept-definition is a concept; otherwise a class/function/alias/variable
template according to the declaration. -/
def TemplateDeclaration.isConcept (d : TemplateDeclaration) : Bool := d.kind == .concept

/-- The constraint-expression introduced by the template-head's requires-clause. -/
def TemplateDeclaration.headConstraint (d : TemplateDeclaration) : List CExpr := d.requiresClause.toList

/-- [temp.pre]/2 (note): a requires-clause that contains a
parameter-declaration-list (`requires (T x) ...`) declares anonymous parameters
usable in the constraint-expression; they are not template parameters. -/
def requiresWithParameters (params : Nat) (e : CExpr) : Bool := params > 0 && e.params.any (·.length > 0)

#guard requiresWithParameters 1 (.atom 1 ["x"]) = true
#guard requiresWithParameters 0 (.atom 1 ["x"]) = false

/-! ## Scope, linkage and redeclaration rules -/

/-- [temp.pre]/4: a template shall be declared in namespace scope or class
scope; a function template may additionally be declared within a function or
block scope. -/
def scopeOk (d : TemplateDeclaration) : Bool :=
  match d.scope with
  | .namespace | .class_ => true
  | .block => d.kind == .functionTemplate

def scopeRequirement (d : TemplateDeclaration) : CppStd.Requirement :=
  { holds := scopeOk d = true, onViolation := .illFormed }

/-- [temp.pre]/5: a template, a template explicit specialization and a class
template partial specialization shall not have C linkage. -/
def linkageRequirement (d : TemplateDeclaration) : CppStd.Requirement :=
  { holds := d.cLinkage = false, onViolation := .illFormed }

/-- [temp.pre]/6: a template name has linkage: a non-member function template
declared at namespace scope has external linkage unless `static`, a variable
template at namespace scope has external linkage, and a member template has
the linkage of its class. -/
def linkageConsistent (d : TemplateDeclaration) : Bool :=
  match d.scope, d.linkage with
  | .namespace, .external | .namespace, .internal | .namespace, .module => true
  | .class_, _ => true
  | .block, _ => d.linkage == .none
  | .namespace, .none => d.kind == .functionTemplate

#guard scopeOk { kind := .classTemplate, name := "X", params := [tT] } = true
#guard scopeOk { kind := .classTemplate, name := "X", params := [tT], scope := .block } = false
#guard scopeOk { kind := .functionTemplate, name := "f", params := [tT], scope := .block } = true
#guard scopeOk { kind := .aliasTemplate, name := "A", params := [tT], scope := .block } = false

/-- [temp.pre]/7: a declaration of a template shall be reachable... two
declarations of the same template shall declare the same kind of template and
agree on the number and kinds of template parameters. -/
def redeclarationConsistent (a b : TemplateDeclaration) : Bool :=
  a.name == b.name → (a.kind == b.kind && (a.params.map (·.kind)) == (b.params.map (·.kind)) &&
    (a.params.map (·.isPack)) == (b.params.map (·.isPack)) &&
    (a.params.zip b.params).all (fun p => p.1.name == p.2.name || p.2.name == ""))

def redeclarationRequirement (a b : TemplateDeclaration) : CppStd.Requirement :=
  { holds := redeclarationConsistent a b = true, onViolation := .illFormed }

#guard redeclarationConsistent { kind := .classTemplate, name := "X", params := [tT] }
    { kind := .classTemplate, name := "X", params := [tT] } = true
-- `template<class T> struct X; template<int N> struct X;` is ill-formed
#guard redeclarationConsistent { kind := .classTemplate, name := "X", params := [tT] }
    { kind := .classTemplate, name := "X", params := [{ kind := .constant, name := "N" }] } = false
-- `template<class T> struct X; template<class T> void X();` is ill-formed
#guard redeclarationConsistent { kind := .classTemplate, name := "X", params := [tT] }
    { kind := .functionTemplate, name := "X", params := [tT] } = false

/-- [temp.pre]/8: a class template ... `template<class T> struct X` names
the same template in every declaration. -/
def sameTemplate (a b : TemplateDeclaration) : Bool :=
  a.name == b.name && a.kind == b.kind && a.scope == b.scope

/-- [temp.pre]/9: "A template ... member of an enclosing class" — member
templates: `template<class T> struct A { template<class U> struct B; };`
the inner `B` is a member template. -/
def MemberTemplate (outer : TemplateDeclaration) (inner : TemplateDeclaration) : Prop :=
  inner.scope = .class_ ∧ inner.name ≠ outer.name

/-! ## The template-head as introducing constraints ([temp.constr.decl]/3) -/

/-- The constraint-expressions introduced by a template-head: the type
constraints of its parameters, in order, and the requires-clause, if any. -/
def TemplateDeclaration.introducedConstraints (d : TemplateDeclaration) : List CExpr :=
  d.params.flatMap introducedByTypeParameter ++ d.requiresClause.toList

/-- The associated constraints of a template declaration ([temp.constr.decl]/3). -/
def TemplateDeclaration.associated (env : ConceptEnv) (d : TemplateDeclaration) : Option Constraint :=
  match associatedConstraints env
    { typeConstraintsInParams := d.params.flatMap introducedByTypeParameter, requiresClauseAfterHead := d.requiresClause } with
  | some (some c) => some c
  | _ => none

/-- A template with an unconstrained parameter list and no requires-clause has
no associated constraints. -/
def unconstrainedDecl : TemplateDeclaration := { kind := .functionTemplate, name := "f", params := [tT] }

#guard unconstrainedDecl.introducedConstraints = []
#guard ({ unconstrainedDecl with requiresClause := cT }).introducedConstraints = [cT]

/-- A template declaration whose requires-clause is `C<int>` (with `C` a
concept) has the associated constraint `C<int>`; one whose parameters have a
type-constraint `C` has the immediately-declared constraint of `C`. -/
def constrainedDecl : TemplateDeclaration :=
  { unconstrainedDecl with params := [{ kind := .type, name := "T", typeConstraint := some { concept := .named 3 } }] }

#guard constrainedDecl.introducedConstraints = [.conceptId ⟨.named 3, [.param "T"]⟩]

/-- [temp.constr.decl]/1 note: the constraint-expression of a requires-clause
shall be a constant-expression of type `bool`; `isBoolConstant` is the
implementation's verdict. -/
def requiresClauseRequirement (isBoolConstant : Bool) : CppStd.Requirement :=
  { holds := isBoolConstant = true, onViolation := .illFormed }

-- a requires-clause with a parameter-declaration-list declares parameters that
-- are not template parameters ([temp.pre]/2 note).
#guard (requiresWithParameters 1 (.atom 1 ["x"])) = true

end CppStd.Templates.Part01
