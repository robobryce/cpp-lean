/-
Declaration-level vocabulary shared by the formalization of
[temp.type]–[temp.concept]: template kinds, class keys, scopes, class and
function templates. The semantic model (types, expressions, patterns,
constraints, template parameters) lives in `CppStd.Templates.Part02.Model`.
-/
import CppStd.Templates.Part02.Model

namespace CppStd.Templates.Part02

/-! ## Kinds of templates -/

/-- The kind of entity a `template-declaration` declares ([temp.pre],
[temp.decls], [temp.fct], [temp.alias], [temp.concept]). -/
inductive TemplateKind where
  /-- A class template ([temp.class]). -/
  | class_
  /-- A function template ([temp.fct]). -/
  | function
  /-- A variable template. -/
  | variable
  /-- An alias template ([temp.alias]). -/
  | alias
  /-- A concept ([temp.concept]). -/
  | concept
  deriving Repr, DecidableEq, Inhabited

/-- The `class-key` ([class.name], [dcl.type.elab]). -/
inductive ClassKey where
  /-- `struct` -/
  | struct_
  /-- `class` -/
  | class_
  /-- `union` -/
  | union_
  deriving Repr, DecidableEq, Inhabited

/-- [temp.decls.general]/2: a template declaration in which the name of the
template is followed by a `template-argument-list` is a partial
specialization, which shall be a class or variable template. -/
def mayBePartiallySpecialized (k : TemplateKind) : Bool :=
  match k with
  | .class_ | .variable => true
  | .function | .alias | .concept => false

/-- [temp.expl.spec], [temp.alias]/1, [temp.concept]/5: explicit specializations
are possible for class, function and variable templates; an alias-declaration
cannot declare a `template-id`, so an alias template cannot be specialized,
and a concept cannot be explicitly instantiated, specialized or partially
specialized. -/
def mayBeExplicitlySpecialized (k : TemplateKind) : Bool :=
  match k with
  | .class_ | .function | .variable => true
  | .alias | .concept => false

/-- Requirement form of [temp.decls.general]/2: the template partially
specialized shall be a class or variable template. -/
def partialSpecializationKindRequirement (k : TemplateKind) : Requirement :=
  { holds := mayBePartiallySpecialized k = true }

/-- [temp.class.general]/4: in a partial specialization, explicit
specialization or explicit instantiation of a class template, the `class-key`
shall agree in kind with the original class template declaration. -/
def classKeyRequirement (orig key : ClassKey) : Requirement := { holds := orig = key }

/-- [temp.mem.class]/1, [temp.static]/1, [temp.mem.enum]/1, [temp.mem]/1: an
out-of-class definition of a member shall be in a scope enclosing the class
template definition. -/
def enclosingScopeRequirement (classScope defScope : Nat) : Requirement := { holds := classScope ≤ defScope }

/-! ## Scopes and access -/

/-- The kind of a scope ([basic.scope]). -/
inductive ScopeKind where
  /-- Namespace scope ([basic.scope.namespace]). -/
  | namespace
  /-- Class scope ([basic.scope.class]). -/
  | class_
  /-- Function (block) scope ([basic.scope.block]). -/
  | block
  /-- Function parameter scope ([basic.scope.param]). -/
  | parameter
  deriving Repr, DecidableEq, Inhabited

/-- A scope, identified by a number; scopes nest with increasing numbers.
`encloses s s'` holds if `s'` is `s` or nested within it. -/
structure Scope where
  /-- Nesting order. -/
  num : Nat
  /-- Kind of scope. -/
  kind : ScopeKind
  deriving Repr, DecidableEq, Inhabited

/-- `s` is `s'` itself or encloses it. -/
def Scope.encloses (s s' : Scope) : Prop := s.num ≤ s'.num

/-- The access of a member ([class.access]). -/
inductive Access where
  /-- `public` (spelled `publ`, since the obvious spelling is a Lean keyword) -/
  | publ
  /-- `protected` (spelled `prot`, since the obvious spelling is a Lean keyword) -/
  | prot
  /-- `private` (spelled `priv`, since the obvious spelling is a Lean keyword) -/
  | priv
  deriving Repr, DecidableEq, Inhabited

/-! ## Function templates -/

/-- A function template ([temp.fct.general]/1): a name, a `template-head`,
function parameter types and a return type, written in the pattern language so
that template parameters can be referenced. -/
structure FunctionTemplate where
  /-- The function's name. -/
  name : String
  /-- The `template-head`. -/
  head : TemplateHead
  /-- The function parameter types. -/
  paramTypes : List TypePattern
  /-- The return type. -/
  retType : TypePattern
  /-- Default argument counts: parameter `i` has a default argument iff
  `hasDefault i`. -/
  hasDefault : Nat → Bool
  /-- Trailing ellipsis (`...`). -/
  variadic : Bool
  deriving Inhabited

/-- A signature of a function: return type and parameter types ([intro.defs]). -/
structure FunctionSignature where
  /-- Return type. -/
  ret : QualType
  /-- Parameter types. -/
  params : List QualType
  deriving DecidableEq, Inhabited

/-- [temp.fct.general]/1, [temp.over.link]/1: the type of the function
specialization obtained for the given template arguments: each parameter
pattern is a function parameter type. Two different function templates can
produce specializations of the same type. -/
def FunctionTemplate.functionType (f : FunctionTemplate) : CppType :=
  .function (QualType.unqual (.fundamental .void)) [] f.variadic {} none false

/-- [temp.fct.general]/2: a non-template function is never related to a
function template: it is not a specialization of it, even if it has the same
name and type as a potentially generated specialization. -/
structure NonTemplateFunction where
  /-- The function's name. -/
  name : String
  /-- The function's type. -/
  ftype : CppType
  deriving DecidableEq, Inhabited

/-- Is `g` a specialization of the function template `f`? A non-template
function never is. -/
def NonTemplateFunction.isSpecializationOf (_g : NonTemplateFunction) (_f : FunctionTemplate) : Prop :=
  False

/-- [temp.fct.general]/1: the set of functions defined by a function template
is indexed by the template argument lists accepted by its `template-head`. -/
def FunctionTemplate.accepts (f : FunctionTemplate) (args : List TemplateArgument) : Prop :=
  args.length = f.head.params.length

/-! ## Class templates and their members -/

/-- What kind of member a class template has ([temp.class.general],
[temp.mem]). -/
inductive MemberKind where
  /-- A non-static data member of type `ty`. -/
  | data (ty : QualType)
  /-- A non-template member function with parameter types `ps`, return type
  `ret` and optional trailing `requires-clause`. -/
  | function (ps : List QualType) (ret : QualType) (req : Option Constraint)
  /-- A member function template (its inner `template-head` is
  `inner`), optional `requires-clause` `req`. -/
  | functionTemplate (inner : TemplateHead) (ps : List QualType) (ret : QualType)
      (req : Option Constraint)
  /-- A member class; `isTemplate` records whether it is a member class
  template. -/
  | class_ (isTemplate : Bool)
  /-- An enumeration member with fixed underlying type `some ty` or none. -/
  | enum (underlying : Option QualType)
  /-- A static data member of type `ty`; `isTemplate` records whether it is a
  static data member template ([temp.static]). -/
  | staticData (ty : QualType) (isTemplate : Bool)
  /-- A `friend` declaration ([temp.friend]). -/
  | friend
  deriving Inhabited

/-- A member of a class template. -/
structure Member where
  /-- The member's name. -/
  name : String
  /-- Its kind. -/
  kind : MemberKind
  /-- Its access. -/
  access : Access
  deriving Inhabited

/-- A class template ([temp.class.general]/1): a name, a `template-head`,
a `class-key` and a list of members. -/
structure ClassTemplate where
  /-- The template's name. -/
  name : String
  /-- The entity the template names. -/
  id : EntityId
  /-- The `class-key` of the declaration. -/
  key : ClassKey
  /-- The `template-head`. -/
  head : TemplateHead
  /-- The members. -/
  members : List Member
  deriving Inhabited

/-- [temp.class.general]/1: a class template defines the layout and operations
for an unbounded set of related types: one class type for every argument list
accepted by the template head. -/
def ClassTemplate.specialization (c : ClassTemplate) (args : List TemplateArgument) : Option TemplateId :=
  if args.length = c.head.params.length then some ⟨c.id, args⟩ else none

/-- The class type named by a specialization of a class template. -/
def ClassTemplate.specializationType (c : ClassTemplate) (args : List TemplateArgument) : Option QualType :=
  (c.specialization args).map fun id => QualType.unqual (.class_ id.template)

/-- [temp.decls.general]/2: the `template-argument-list` of the primary
template is that of its `template-head`: the template parameters, as
argument patterns. -/
def TemplateParam.argument (p : TemplateParam) (i : Nat) : ArgPattern :=
  match p with
  | .constant _ _ _ => .constParam i
  | .type_ _ _ _ | .tt _ _ _ _ => .type (.param i)

/-- [temp.decls.general]/2: the `template-argument-list` of a primary template
is the `template-argument-list` of its `template-head`: for each template
parameter, the argument naming that parameter (used, e.g., when a member is
defined outside the class template: `A<T2, T1>::f1`). -/
def TemplateHead.argumentList (h : TemplateHead) : List ArgPattern :=
  h.params.zipIdx.map fun (p, i) => p.argument i

end CppStd.Templates.Part02
