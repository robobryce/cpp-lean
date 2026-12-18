import CppStd.Core
import CppStd.Templates.Part03.Syntax
import CppStd.Templates.Part03.Lookup
import CppStd.Templates.Part03.Dependence

/-!
# [temp.dep.general] Dependent names — general, and [temp.dep.type] Dependent
types
-/

namespace CppStd.Templates.Part03

/-! ## [temp.dep.general]/1: what "depends on the template parameters" means -/

/-- The semantics of constructs of type `A`, given per instantiation
(identified by its template argument list). -/
abbrev InstanceSemantics (Sem : Type) := List TemplateArg → Sem

/-- [temp.dep.general]/1: inside a template, a construct *depends on the
template parameters* if its semantics may differ from one instantiation to
another. -/
def DependsOnTemplateParameters {Sem : Type} [DecidableEq Sem] (sem : InstanceSemantics Sem) :
    Prop :=
  ∃ a₁ a₂ : List TemplateArg, sem a₁ ≠ sem a₂

/-- [temp.dep.general]/1: an expression is *type-dependent* if its type may
depend on a template parameter. -/
def TypeDependentExpr {Sem : Type} [DecidableEq Sem] (typeOf : List TemplateArg → Expr → Sem)
    (e : Expr) : Prop :=
  DependsOnTemplateParameters (fun a => typeOf a e)

/-- [temp.dep.general]/1: an expression is *value-dependent* if its value when
evaluated as a constant expression ([expr.const.const]) may depend on a
template parameter. -/
def ValueDependentExpr {Sem : Type} [DecidableEq Sem] (valueOf : List TemplateArg → Expr → Sem)
    (e : Expr) : Prop :=
  DependsOnTemplateParameters (fun a => valueOf a e)

/-- If the semantics ignores the template arguments, nothing depends on them. -/
theorem not_depends_of_const {Sem : Type} [DecidableEq Sem] {sem : InstanceSemantics Sem}
    (h : ∀ a₁ a₂, sem a₁ = sem a₂) : ¬ DependsOnTemplateParameters sem := by
  rintro ⟨a₁, a₂, hne⟩
  exact hne (h a₁ a₂)

/-- A semantics that reads a template argument depends on the template
parameters. -/
theorem depends_of_read {Sem : Type} [DecidableEq Sem] {sem : InstanceSemantics Sem}
    {a₁ a₂ : List TemplateArg} (h : sem a₁ ≠ sem a₂) : DependsOnTemplateParameters sem :=
  ⟨a₁, a₂, h⟩

/-- The context in which a name is looked up ([temp.res.general]/1,
[temp.dep.general]/1). -/
inductive LookupContext where
  /-- From an unspecified declaration of the template (the definition). -/
  | definitionContext
  /-- For each specialization, after substitution. -/
  | perSpecialization
  deriving Repr, DecidableEq, Inhabited

/-- [temp.dep.general]/1: types and expressions depending on the template
parameters determine the context for name lookup for certain names: a
dependent name is looked up for each specialization, otherwise from the
definition. -/
def lookupContextOf (isDependent : Name → Bool) (n : Name) : LookupContext :=
  if isDependent n then .perSpecialization else .definitionContext

theorem lookupContextOf_dependent (isDependent : Name → Bool) {n : Name} (h : isDependent n = true) :
    lookupContextOf isDependent n = .perSpecialization := by
  simp [lookupContextOf, h]

theorem lookupContextOf_notDependent (isDependent : Name → Bool) {n : Name}
    (h : isDependent n = false) : lookupContextOf isDependent n = .definitionContext := by
  simp [lookupContextOf, h]

/-! ## [temp.dep.general]/2: dependent calls and dependent component names -/

/- The rules `isDependentCall` and `componentNameDependent` are defined in
`Dependence.lean`; the draft's examples are checked here. -/
namespace ExampleGeneral2

/-- Context of `template<class T> void g(T t) { f(1); f(T(1)); f(t); dd++; }`
with `void f(char);`. -/
def ctx : Ctx :=
  { declsOf := fun n => if n = "t" then [.entity (.param 0)] else []
    nameDependent := fun n => n = "operator=" }

/- `f(1)`: not a dependent call. -/
#guard isDependentCall ctx 10 (.unqualified "f" false false []) [.expr (.literal "1")] == false
/- `f(T(1))`: the expression-list contains a type-dependent expression. -/
#guard exprTypeDependent ctx 10 (.typeConstruct (.simple (.param 0)) [.expr (.literal "1")]) == true
#guard isDependentCall ctx 10 (.unqualified "f" false false [])
    [.expr (.typeConstruct (.simple (.param 0)) [.expr (.literal "1")])] == true
/- `f(t)`: `t` is declared with a dependent type. -/
#guard exprTypeDependent ctx 10 (.id (.unqualified "t" false false [])) == true
#guard isDependentCall ctx 10 (.unqualified "f" false false []) [.expr (.id (.unqualified "t" false false []))] == true
/- `dd++`: not dependent (`dd` is declared with a non-dependent type). -/
#guard exprTypeDependent ctx 10 (.unary "++" (.id (.unqualified "dd" false false []))) == false
/- A call of a template-id with a dependent template argument is a dependent
call even without arguments. -/
#guard isDependentCall ctx 10 (.unqualified "h" true false [.type (.param 0)]) [] == true
/- A pack expansion in the expression-list makes the call dependent. -/
#guard isDependentCall ctx 10 (.unqualified "g" false false []) [.expr (.packExpansion (.literal "1"))] == true

end ExampleGeneral2

/- Example [temp.res.general]/1 (first example): in `T get() { return operator T(); }`
the `conversion-function-id` `operator T` is dependent. -/
#guard componentNameDependent {} 10 (.conversionFunction [] (.param 0)) == true
#guard componentNameDependent {} 10 (.conversionFunction [] (.named (.unqualified "int" false false []))) == false

/- Example [temp.dep.general]/3: `B<T>`, `T::A`, `B<T>::i` and `pb->j` explicitly
depend on the `template-parameter`. -/
namespace ExampleGeneral3

/-- Context of `template<class T> struct X : B<T> { typename T::A* pa; void f(B<T>* pb) { static int i = B<T>::i; pb->j++; } }`. -/
def ctx : Ctx :=
  { contextDependent := fun ns => ns == ["T"] || ns == ["B"]
    memberOfTypeDependent := fun e _ => synEq e (.id (.unqualified "pb" false false [])) }

#guard typeDependent ctx 10 (.templateId (.named [] "B") [.type (.param 0)]) == true
-- `T::A`: a dependent qualified name.
#guard typeDependent ctx 10 (.named (.qualified ["T"] "A" false false [])) == true
-- `B<T>::i` and `pb->j`.
#guard exprTypeDependent ctx 10 (.memberAccess (.id (.unqualified "pb" false false []))
    (some (.unqualified "j" false false []))) == true

end ExampleGeneral3

/-! ## [temp.dep.type]/1: the current instantiation -/

/-- The templated entity in whose definition a name appears. -/
structure EnclosingEntity where
  /-- The class template (or class template partial specialization) or the
  templated function. -/
  template : Name
  /-- Kind of enclosing entity. -/
  kind : EntityKind
  /-- The template argument list of its `template-head` (primary template)
  or of the partial specialization. -/
  headArgs : List TemplateArg
  /-- Names whose injected-class-name is the injected-class-name of the class
  template or of a nested class of it. -/
  injectedNames : List Name
  /-- Nested classes declared in the current instantiation. -/
  nestedClasses : List Name
  /-- Names of local classes declared in the templated function. -/
  localClasses : List Name
  deriving Repr, Inhabited

/-- A reference to a template or class by name. -/
inductive TemplateRef where
  /-- An injected-class-name ([class.pre]). -/
  | injectedClassName (cls : Name)
  /-- The name of the class template followed by a template argument list. -/
  | templateId (name : Name) (args : List TemplateArg)
  /-- The name of a nested class referenced as a member of the current
  instantiation `outer`. -/
  | memberOf (outer : TemplateRef) (name : Name)
  /-- The name of a local class. -/
  | localClass (name : Name)
  deriving Repr, Inhabited

/-- Syntactic equality of two template argument lists. -/
def argsEqual (a b : List TemplateArg) : Bool := synEq a b

/-- [temp.dep.type]/1: a name or `template-id` refers to the *current
instantiation* in the listed cases. -/
def refersToCurrentInstantiation (e : EnclosingEntity) : TemplateRef → Bool
  | .injectedClassName cls => e.injectedNames.contains cls
  | .templateId name args => e.template == name && argsEqual args e.headArgs
  | .memberOf outer name => refersToCurrentInstantiation e outer && e.nestedClasses.contains name
  | .localClass name => e.kind == .function && e.localClasses.contains name

namespace ExampleCurrentInstantiation

/- `template <class T> class A { ... class B { ... } }`. -/
def A : EnclosingEntity :=
  { template := "A", kind := .classTemplate, headArgs := [.type (.param 0)],
    injectedNames := ["A", "B"], nestedClasses := ["B"], localClasses := [] }

/- `template <class T> class A<T*> { ... }`. -/
def APtr : EnclosingEntity :=
  { template := "A", kind := .classTemplate, headArgs := [.type (.pointer (.param 0))],
    injectedNames := ["A", "B"], nestedClasses := ["B"], localClasses := [] }

/- `template <class T1, class T2, int I> struct B { ... }`. -/
def B : EnclosingEntity :=
  { template := "B", kind := .classTemplate,
    headArgs := [.type (.param 0), .type (.param 1), .constant (.id (.unqualified "I" false false []))],
    injectedNames := ["B"], nestedClasses := [], localClasses := [] }

/-- A type template argument for a type parameter. -/
def ty (i : Nat) : TemplateArg := .type (.param i)
/-- A constant template argument naming a variable. -/
def cn (n : Name) : TemplateArg := .constant (.id (.unqualified n false false []))

end ExampleCurrentInstantiation

namespace ExampleCurrentInstantiation

-- `A* p1;` and `A<T>* p2;` and `::A<T>* p4;` refer to the current instantiation.
#guard refersToCurrentInstantiation A (.injectedClassName "A") == true
#guard refersToCurrentInstantiation A (.templateId "A" [ty 0]) == true
-- `A<T*> p3;` does not.
#guard refersToCurrentInstantiation A (.templateId "A" [ty 0, ty 1]) == false
#guard refersToCurrentInstantiation A (.templateId "A" [.type (.pointer (.param 0))]) == false
-- `B* p1`, `A<T>::B* p2` refer to it; `A<T*>::B* p3` does not.
#guard refersToCurrentInstantiation A (.injectedClassName "B") == true
#guard refersToCurrentInstantiation A (.memberOf (.templateId "A" [ty 0]) "B") == true
#guard refersToCurrentInstantiation A (.memberOf (.templateId "A" [.type (.pointer (.param 0))]) "B") == false
-- In the partial specialization `A<T*>`, `A<T*>` is the current instantiation
-- and `A<T>` is not.
#guard refersToCurrentInstantiation APtr (.templateId "A" [.type (.pointer (.param 0))]) == true
#guard refersToCurrentInstantiation APtr (.templateId "A" [ty 0]) == false
-- `B<T1, T2, I>* b1;` refers to the current instantiation; `B<T2, T1, I>` does not.
#guard refersToCurrentInstantiation B (.templateId "B" [ty 0, ty 1, cn "I"]) == true
#guard refersToCurrentInstantiation B (.templateId "B" [ty 1, ty 0, cn "I"]) == false

end ExampleCurrentInstantiation

/-! ## [temp.dep.type]/2: template arguments equivalent to template parameters -/

/-- The initializer of a variable, as far as equivalence needs to know. -/
inductive Initializer where
  /-- A single `identifier`. -/
  | singleIdent (n : Name)
  /-- Anything else (e.g. a parenthesized name, `I + 0`). -/
  | other (spelling : String)
  deriving Repr, DecidableEq, Inhabited

/-- A variable: its declared type and its initializer. -/
structure Var where
  ty : TypeExpr
  init : Initializer
  deriving Repr, Inhabited

/-- Strip top-level cv-qualification of a written type. -/
def stripCV : TypeExpr → TypeExpr
  | .cv _ t => stripCV t
  | t => t

/-- Resolve typedef-names to the types they refer to ([dcl.typedef],
[temp.dep.type]/11 note: a typedef simply refers to another type), following
chains of typedefs up to `fuel` steps. -/
def denotesType (typedef : Name → Option TypeExpr) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | fuel + 1, .named (.unqualified n false false []) =>
      match typedef n with
      | some t => denotesType typedef fuel t
      | none => .named (.unqualified n false false [])
  | _, t => t

/-- A template parameter denotes itself. -/
@[simp] theorem denotesType_param (typedef : Name → Option TypeExpr) (fuel : Nat) (p : Nat) :
    denotesType typedef fuel (.param p) = .param p := by cases fuel <;> rfl

/-- [temp.dep.type]/2: a *variable* is equivalent to a constant template
parameter `p` (of type `pty`) if it has the same type as the template parameter
(ignoring cv-qualification) and its initializer consists of a single
`identifier` that names the template parameter or, recursively, such a
variable. A parenthesized variable name breaks the equivalence. -/
def variableEquivalentToParam (vars : Name → Option Var) (p : Name) (pty : TypeExpr) :
    Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, v =>
      match vars v with
      | some w =>
          synEq (stripCV w.ty) (stripCV pty) &&
            (match w.init with
              | .singleIdent n => n == p || variableEquivalentToParam vars p pty fuel n
              | .other _ => false)
      | none => false

/-- [temp.dep.type]/2: a *type* template argument is equivalent to a type
template parameter if it denotes the same type. -/
def typeArgEquivalentToParam (typedef : Name → Option TypeExpr) (a : TypeExpr) (p : Nat) : Bool :=
  synEq (denotesType typedef 20 a) (.param p)

/-- [temp.dep.type]/2: a *constant* template argument is equivalent to a
constant template parameter if it is an `identifier` that names a variable
that is equivalent to the template parameter. -/
def constantArgEquivalentToParam (vars : Name → Option Var) (p : Name) (pty : TypeExpr)
    (fuel : Nat) (a : TemplateArg) : Bool :=
  match a with
  | .constant (.id (.unqualified v false false [])) =>
      v == p || variableEquivalentToParam vars p pty fuel v
  | _ => false

/-- [temp.dep.type]/2: a template argument equivalent to a template parameter
can be used in place of that template parameter in a reference to the current
instantiation. -/
def argEquivalentToParam (typedef : Name → Option TypeExpr) (vars : Name → Option Var)
    (_e : EnclosingEntity) (fuel : Nat) (a b : TemplateArg) : Bool :=
  match a, b with
  | .type t₁, .type (.param p) => typeArgEquivalentToParam typedef t₁ p
  | .constant _, .constant (.id (.unqualified p false false [])) =>
      constantArgEquivalentToParam vars p (.named (.unqualified "int" false false [])) fuel a
  | _, _ => synEq a b

/-- [temp.dep.type]/1–2: a `template-id` refers to the current instantiation
also when each of its template arguments is equivalent to the corresponding
one of the template-head. -/
def refersToCurrentInstantiation' (typedef : Name → Option TypeExpr) (vars : Name → Option Var)
    (e : EnclosingEntity) (fuel : Nat) (name : Name) (args : List TemplateArg) : Bool :=
  e.template == name && args.length == e.headArgs.length &&
    (args.zip e.headArgs).all (fun (a, b) => argEquivalentToParam typedef vars e fuel a b)

namespace ExampleEquivalence
open ExampleCurrentInstantiation

/- `typedef T1 my_T1;` and the variables of the example. -/
def typedef : Name → Option TypeExpr := fun n => if n = "my_T1" then some (.param 0) else none

/- `template <class T1, class T2, int I> struct B { static const int my_I = I; ... }`. -/
def vars : Name → Option Var := fun n =>
  match n with
  | "my_I" => some { ty := .named (.unqualified "int" false false []), init := .singleIdent "I" }
  | "my_I2" => some { ty := .named (.unqualified "int" false false []), init := .other "I + 0" }
  | "my_I3" => some { ty := .named (.unqualified "int" false false []), init := .singleIdent "my_I" }
  | "my_I4" => some { ty := .named (.unqualified "long" false false []), init := .singleIdent "I" }
  | "my_I5" => some { ty := .named (.unqualified "int" false false []), init := .other "(I)" }
  | _ => none

/-- A variable equivalent to `I` by a chain of definitions. -/
def varsChain : Name → Option Var := fun n =>
  match n with
  | "a" => some { ty := .named (.unqualified "int" false false []), init := .singleIdent "b" }
  | "b" => some { ty := .named (.unqualified "int" false false []), init := .singleIdent "I" }
  | _ => none

end ExampleEquivalence

namespace ExampleEquivalence
open ExampleCurrentInstantiation

-- `my_T1` denotes the same type as `T1`.
#guard typeArgEquivalentToParam typedef (.named (.unqualified "my_T1" false false [])) 0 == true
#guard typeArgEquivalentToParam typedef (.param 1) 0 == false
-- `my_I` and `my_I3` are equivalent to `I`; `my_I2`, `my_I4`, `my_I5` are not.
#guard constantArgEquivalentToParam vars "I" (.named (.unqualified "int" false false [])) 5 (cn "my_I") == true
#guard constantArgEquivalentToParam vars "I" (.named (.unqualified "int" false false [])) 5 (cn "my_I3") == true
#guard constantArgEquivalentToParam vars "I" (.named (.unqualified "int" false false [])) 5 (cn "my_I2") == false
#guard constantArgEquivalentToParam vars "I" (.named (.unqualified "int" false false [])) 5 (cn "my_I4") == false
#guard constantArgEquivalentToParam vars "I" (.named (.unqualified "int" false false [])) 5 (cn "my_I5") == false
-- A parenthesized name breaks the equivalence (the initializer is not a single identifier).
#guard constantArgEquivalentToParam vars "I" (.named (.unqualified "int" false false [])) 5 (.constant (.id (.unqualified "(I)" false false []))) == false
-- Recursion through a chain of variables: `a` -> `b` -> `I`.
#guard variableEquivalentToParam varsChain "I" (.named (.unqualified "int" false false [])) 5 "a" == true
-- `B<my_T1, T2, my_I>` and `B<my_T1, T2, my_I3>` refer to the current instantiation.
#guard refersToCurrentInstantiation' typedef vars B 5 "B" [ty 0, ty 1, cn "my_T1"] == false
#guard refersToCurrentInstantiation' typedef vars B 5 "B" [.type (.named (.unqualified "my_T1" false false [])), ty 1, cn "my_I"] == true
#guard refersToCurrentInstantiation' typedef vars B 5 "B" [.type (.named (.unqualified "my_T1" false false [])), ty 1, cn "my_I3"] == true
#guard refersToCurrentInstantiation' typedef vars B 5 "B" [.type (.named (.unqualified "my_T1" false false [])), ty 1, cn "my_I2"] == false
#guard refersToCurrentInstantiation' typedef vars B 5 "B" [.type (.named (.unqualified "my_T1" false false [])), ty 1, cn "my_I4"] == false
#guard refersToCurrentInstantiation' typedef vars B 5 "B" [.type (.named (.unqualified "my_T1" false false [])), ty 1, cn "my_I5"] == false

-- A template parameter used as the template argument for itself is
-- equivalent to it, so a reference with the template-head's own arguments
-- refers to the current instantiation.
#guard refersToCurrentInstantiation' typedef vars A 5 "A" [ty 0] == true
#guard refersToCurrentInstantiation' typedef vars A 5 "A" [ty 1] == false
#guard refersToCurrentInstantiation' typedef vars B 5 "B" [ty 0, ty 1, cn "I"] == true

end ExampleEquivalence

/-! ## [temp.dep.type]/3: dependent base classes -/

/-- Whether a written type is a reference to the current instantiation. -/
def typeRefersToCurrentInstantiation (e : EnclosingEntity) : TypeExpr → Bool
  | .templateId (.named [] n) args => refersToCurrentInstantiation e (.templateId n args)
  | .named (.unqualified n false false []) => refersToCurrentInstantiation e (.injectedClassName n)
  | _ => false

/-- [temp.dep.type]/3: a *dependent base class* is a base class that is a
dependent type and is not the current instantiation. -/
def isDependentBaseClass (c : Ctx) (fuel : Nat) (e : EnclosingEntity) (base : TypeExpr) : Bool :=
  typeDependent c fuel base && !typeRefersToCurrentInstantiation e base

namespace ExampleDependentBase

/-- `template<class T> struct A { typedef int M; struct B { typedef void M; struct C; } };`
and `template<class T> struct A<T>::B::C : A<T> { M m; }`. -/
def enclosing : EnclosingEntity :=
  { template := "A", kind := .classTemplate, headArgs := [.type (.param 0)], injectedNames := ["A", "B", "C"],
    nestedClasses := ["B", "C"], localClasses := [] }

/-- Members of `A<T>` and of `B`, and of `C` itself. -/
def scopes : List Scope :=
  [ { name := "C", entities := [] },
    { name := "A", entities := [⟨"A", "M", .typedef⟩, ⟨"A", "B", .classType⟩] },
    { name := "A::B", entities := [⟨"A::B", "M", .typedef⟩] } ]

/-- Look a member name up in the class itself and then its non-dependent
base classes ([class.member.lookup]). -/
def lookupThroughBases (bases : List (TypeExpr × Name)) (n : Name) : Option Entity :=
  match unqualifiedLookup scopes n with
  | some e => some e
  | none =>
      bases.find? (fun (b, _) => !typeDependent {} 10 b) |>.bind (fun (_, s) =>
        (scopes.find? (·.name == s)).bind (·.find? n))

-- The base class `A<T>` of `C` is the current instantiation (of the nested
-- class naming an enclosing class as a base), so it is not a dependent base
-- class although `A<T>` is a dependent type.
#guard typeDependent {} 10 (.templateId (.named [] "A") [.type (.param 0)]) == true
#guard isDependentBaseClass {} 10 enclosing (.templateId (.named [] "A") [.type (.param 0)]) == false
-- A base that is a template parameter is a dependent base class.
#guard isDependentBaseClass {} 10 enclosing (.param 0) == true
-- `M m;` therefore finds `A<T>::M` (the `int` typedef, not `B::M`).
#guard (lookupThroughBases [((TypeExpr.templateId (.named [] "A") [.type (.param 0)]), "A")] "M").map (·.owner) == some "A"

end ExampleDependentBase

/-! ## [temp.dep.type]/4: members of the current instantiation -/

/-- [temp.dep.type]/4: a qualified or unqualified name is a *member of the
current instantiation* if its lookup context (if qualified) is the current
instantiation and lookup for it finds any member of a class that is the
current instantiation. -/
def memberOfCurrentInstantiation (c : Ctx) (i : IdExpr) : Bool :=
  (i.nested == [] || c.contextIsCurrentInst i.nested) &&
    (c.memberLookup (i.ident?.getD "")).any (fun d => d matches .member)

/-- [temp.dep.type]/4: a name names a *dependent member of the current
instantiation* if it is a member of the current instantiation that, when
looked up, refers to at least one member declaration (including a
`using-declarator` whose terminal name is dependent) of a class that is the
current instantiation. -/
def dependentMemberOfCurrentInstantiation (c : Ctx) (i : IdExpr) : Bool :=
  memberOfCurrentInstantiation c i &&
    (c.memberLookup (i.ident?.getD "")).any (fun d =>
      d matches .member || d matches .usingDeclarator true)

namespace ExampleMemberOfCurrent

/-- `template <class T> class A { static const int i = 5; ... int f(); }`:
lookup for `i` finds a member of the current instantiation. -/
def ctx : Ctx :=
  { memberLookup := fun n => if n = "i" then [.member] else []
    contextIsCurrentInst := fun ns => ns == ["A"] || ns == ["A", "int"] }

-- `i`, `A::i` and `A<T>::i` refer to a member of the current instantiation.
#guard memberOfCurrentInstantiation ctx (.unqualified "i" false false []) == true
#guard memberOfCurrentInstantiation ctx (.qualified ["A"] "i" false false []) == true
#guard memberOfCurrentInstantiation ctx (.qualified ["A", "int"] "i" false false []) == true
-- `T::i` would be a member of a dependent type, not of the current instantiation.
#guard memberOfCurrentInstantiation ctx (.qualified ["T"] "i" false false []) == false

end ExampleMemberOfCurrent

/-! ## [temp.dep.type]/5: dependent qualified names -/

/- `qualifiedNameDependent` is defined in `Dependence.lean`; its example: -/

namespace ExampleQualifiedDependent

/-- `struct A { using B = int; A f(); }; struct C : A {};` and
`decltype(t.A::f())::B i;` in `template<class T> void g(T t)`: the lookup
context `decltype(t.A::f())` is dependent and is not the current
instantiation, so the name is dependent — even though `A` is `::A` in the
instantiation `g(C)`. -/
def ctx : Ctx :=
  { contextDependent := fun ns => ns == ["decltype(t.A::f())"] }

#guard qualifiedNameDependent ctx 10 (.qualified ["decltype(t.A::f())"] "B" false false []) == true
-- `A::B` itself is not dependent: its lookup context is not a dependent type.
#guard qualifiedNameDependent ctx 10 (.qualified ["A"] "B" false false []) == false
-- A conversion-function-id with a dependent conversion-type-id.
#guard qualifiedNameDependent ctx 10 (.conversionFunction [] (.param 0)) == true
-- `operator=` in a class that is the current instantiation: every
-- instantiation of a class template declares a different set of assignment
-- operators.
#guard qualifiedNameDependent { currentClassTemplated := true, contextIsCurrentInst := fun _ => true } 10
    (.qualified ["A"] "operator=" false false []) == true
-- A name not found in a current instantiation with a dependent base class.
#guard qualifiedNameDependent
    ({ contextIsCurrentInst := fun _ => true, contextHasDependentBase := fun _ => true,
       qualifiedLookupFindsNothing := fun _ _ => true } : Ctx) 10 (.qualified ["A"] "x" false false []) == true

end ExampleQualifiedDependent

/-! ## [temp.dep.type]/6: lookup in the instantiation context -/

/-- The two lookup contexts of [temp.dep.type]/6: the template definition
context and the template instantiation context. -/
structure MemberLookupContexts where
  inDefinition : IdExpr → List Entity
  inInstantiation : IdExpr → List Entity

/-- Resolution of a member name in the two contexts. -/
inductive MemberResolution where
  | notFound
  | one (e : Entity)
  | ambiguous
  deriving Repr, Inhabited

/-- [temp.dep.type]/6: if a specialization refers to a member of the current
instantiation with a qualified name (or through `this->`, whose lookup context
is the current instantiation), the name is looked up in the template
instantiation context; if that differs from the result in the template
definition context, name lookup is ambiguous. -/
def qualifiedMemberResolution (c : Ctx) (m : MemberLookupContexts)
    (qualifiedOrMemberAccess : Bool) (i : IdExpr) : MemberResolution :=
  if qualifiedOrMemberAccess && memberOfCurrentInstantiation c i then
    if synEq (m.inDefinition i) (m.inInstantiation i) then
      match m.inInstantiation i with
      | [e] => MemberResolution.one e
      | es => MemberResolution.ambiguous
    else MemberResolution.ambiguous
  else match m.inDefinition i with
    | [e] => MemberResolution.one e
    | [] => MemberResolution.notFound
    | es => MemberResolution.ambiguous

/-- Conformance of a specialization that refers to the member: ill-formed if
the resolution is ambiguous. -/
def memberResolutionConformance (c : Ctx) (m : MemberLookupContexts) (qualifiedOrMemberAccess : Bool)
    (i : IdExpr) : Conformance :=
  if qualifiedMemberResolution c m qualifiedOrMemberAccess i matches MemberResolution.ambiguous then .illFormed
  else .wellFormed

namespace ExampleInstantiationLookup

/-- `struct A { int m; }; struct B { int m; }; template<typename T> struct C : A, T { int f() { return this->m; } int g() { return m; } };` -/
def a_m : Entity := ⟨"A", "m", .variable⟩
def b_m : Entity := ⟨"B", "m", .variable⟩

/-- `C<B>`: in the template definition context only `A::m` is found (`T` is a
dependent base); in the instantiation context both are found. -/
def contexts : MemberLookupContexts :=
  { inDefinition := fun _ => [a_m]
    inInstantiation := fun _ => [a_m, b_m] }

/-- `this->m` refers to a member of the current instantiation (through the
implicit class member access). -/
def ctx : Ctx :=
  { memberLookup := fun n => if n = "m" then [.member] else []
    contextIsCurrentInst := fun ns => ns == ["C", "f"] }

-- `template int C<B>::f();`: error, the lookup in the instantiation context
-- finds both `A::m` and `B::m`.
#guard memberResolutionConformance ctx contexts true (.qualified ["C", "f"] "m" false false []) == .illFormed
-- `template int C<B>::g();` is OK: `m` is unqualified (not a class member
-- access in the definition context), so the rule does not apply and the
-- definition-context result stands.
#guard memberResolutionConformance ctx contexts false (.unqualified "m" false false []) == .wellFormed
#guard (match qualifiedMemberResolution ctx contexts false (.unqualified "m" false false []) with
  | MemberResolution.one e => e | _ => a_m) == a_m

end ExampleInstantiationLookup

/-! ## [temp.dep.type]/7–8: dependent initializers and placeholders -/

/-- [temp.dep.type]/7: an initializer is dependent if any constituent
expression of the initializer is type-dependent (`initTypeDependent`). -/
theorem initTypeDependent_expr (c : Ctx) (fuel : Nat) (e : Expr) :
    initTypeDependent c (fuel + 1) (.expr e) = exprTypeDependent c fuel e := by
  simp [initTypeDependent]

/- [temp.dep.type]/7: a placeholder type is dependent if it designates a
type deduced from a dependent initializer (`typeDependent_placeholderFrom`,
`Dependence.lean`). -/

/-- [temp.dep.type]/8: a placeholder for a deduced class type is dependent
if it has a dependent initializer, refers to a type template template
parameter, or refers to an alias template that is a member of the current
instantiation whose defining-type-id is dependent after class template
argument deduction and substitution (`placeholderDependent`). -/
theorem placeholder_aliasMember_iff (c : Ctx) (fuel : Nat) (n : Name) (t : TypeExpr) :
    typeDependent c (fuel + 1) (.deducedClass (.aliasMember n t)) =
      (c.aliasIsMemberOfCurrentInst n && typeDependent c fuel t) := by
  simp [typeDependent]

namespace ExampleDeducedClass

/-- `template<class T, class V> struct S { S(T); }; template<class U> struct A { template<class T> using X = S<T, U>; template<class T> using Y = S<T, int>; void f() { new X(1); new Y(1); } };` -/
def ctx : Ctx := { aliasIsMemberOfCurrentInst := fun n => n == "X" || n == "Y" }

/-- `X`'s defining-type-id after substituting `A`'s parameter `U` (the
argument `T` of `X` is deduced as `int`). -/
def xDef : TypeExpr := .templateId (.named [] "S") [.type (.named (.unqualified "int" false false [])), .type (.param 0)]
/-- `Y`'s defining-type-id after substitution. -/
def yDef : TypeExpr := .templateId (.named [] "S") [.type (.named (.unqualified "int" false false [])), .type (.named (.unqualified "int" false false []))]

/-- `new X(1)`. -/
def newX : Expr := .new_ (.typename_ (.deducedClass (.aliasMember "X" xDef))) [.expr (.literal "1")]
/-- `new Y(1)`. -/
def newY : Expr := .new_ (.typename_ (.deducedClass (.aliasMember "Y" yDef))) [.expr (.literal "1")]

-- `new X(1)` is dependent; `new Y(1)` is not.
#guard typeDependent ctx 10 (.deducedClass (.aliasMember "X" xDef)) == true
#guard typeDependent ctx 10 (.deducedClass (.aliasMember "Y" yDef)) == false
#guard exprTypeDependent ctx 10 newX == true
#guard exprTypeDependent ctx 10 newY == false
-- A deduced class type placeholder referring to a type template template
-- parameter is dependent.
#guard typeDependent ctx 10 (.deducedClass (.templateTemplateParam 0)) == true

end ExampleDeducedClass

/-! ## [temp.dep.type]/10–11: dependent types -/

namespace ExampleDependentTypes

/-- Context with a dependent name `N` and a dependent expression `t`. -/
def ctx : Ctx :=
  { declsOf := fun n => if n = "t" then [.entity (.param 0)] else [] }

-- A template parameter.
#guard typeDependent ctx 10 (.param 0) == true
-- A nested class that is a direct member of a class that is the current instantiation.
#guard typeDependent ctx 10 (.directMember "B") == true
-- A cv-qualified type whose cv-unqualified type is dependent.
#guard typeDependent ctx 10 (.cv .c (.param 0)) == true
#guard typeDependent ctx 10 (.cv .c (.named (.unqualified "int" false false []))) == false
-- A compound type constructed from a dependent type.
#guard typeDependent ctx 10 (.pointer (.param 0)) == true
#guard typeDependent ctx 10 (.reference .lvalue (.param 0)) == true
-- An array type whose element type is dependent or whose bound is value-dependent.
#guard typeDependent ctx 10 (.array (.named (.unqualified "int" false false [])) (some (.id (.unqualified "t" false false [])))) == true
#guard typeDependent ctx 10 (.array (.param 0) none) == true
-- A function type whose parameters include a function parameter pack, or
-- whose exception specification is value-dependent.
#guard typeDependent ctx 10 (.function (.named (.unqualified "void" false false [])) [(.named (.unqualified "int" false false []), true)] none) == true
#guard typeDependent ctx 10 (.function (.named (.unqualified "void" false false [])) [] (some (.id (.unqualified "t" false false [])))) == true
-- A dependent placeholder type.
#guard typeDependent ctx 10 (.placeholderFrom (.id (.unqualified "t" false false []))) == true
-- A simple-template-id in which the template name is a template parameter
-- or any template argument is dependent.
#guard typeDependent ctx 10 (.templateId (.param 0) []) == true
#guard typeDependent ctx 10 (.templateId (.named [] "S") [.type (.param 1)]) == true
#guard typeDependent ctx 10 (.templateId (.named [] "S") []) == false
-- A pack-index-specifier.
#guard typeDependent ctx 10 (.packIndex (.unqualified "t" false false [])) == true
-- `decltype(expression)` where the expression is type-dependent.
#guard typeDependent ctx 10 (.decltype (.id (.unqualified "t" false false []))) == true
-- A splice-type-specifier whose splice-specifier is dependent.
#guard typeDependent ctx 10 (.splice (.splice (.id (.unqualified "t" false false [])))) == true

-- [temp.dep.type]/11 (note): because typedefs do not introduce new types but
-- simply refer to other types, a name that refers to a typedef that is a
-- member of the current instantiation is dependent only if the type referred
-- to is dependent (checked at fuel 5).
#guard typeDependent { declsOf := fun n => if n = "M" then [.typedefMemberOfCurrentInst (.param 0)] else [] } 5
    (.named (.unqualified "M" false false [])) == true
#guard typeDependent { declsOf := fun n => if n = "M" then [.typedefMemberOfCurrentInst (.named (.unqualified "int" false false []))] else [] } 5
    (.named (.unqualified "M" false false [])) == false
-- A type named by a dependent qualified name is dependent.
#guard typeDependent { contextDependent := fun ns => ns == ["T"], contextIsCurrentInst := fun _ => false } 5
    (.named (.qualified ["T"] "A" false false [])) == true

end ExampleDependentTypes

end CppStd.Templates.Part03
