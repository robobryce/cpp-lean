import CppStd.Core
import CppStd.Meta.Part03.Operators

/-!
# Semantic model for clause [meta]

This module fixes the vocabulary on which the rest of the unit is stated:

* what a value of `std::meta::info` represents (`Reflection`), following the list of
  representable constructs of [meta.reflection.queries];
* a program model (`Program`, `Entity`) giving each represented entity the
  properties the queries of [meta.reflection.queries] ask for;
* scopes and program points (`Scope`, `Point`), which [meta.reflection.scope]
  and the "reachable from the evaluation context" rules of
  [meta.reflection.queries] need.

Notions owned by other subclauses ([dcl.fct], [class.access], [basic.link],
[basic.stc], [temp.arg.nontype], [dcl.typedef], ...) are modelled here by
minimal local definitions named after them.
-/

namespace CppStd.Meta.Part03

/- Comparability of types from [CppStd.Core], needed by every model type
below. -/
deriving instance BEq, Repr for CppStd.QualType
deriving instance BEq, Repr for CppStd.CppType

/-! ## Access and language linkage -/

/-- Member and base class access ([class.access]). -/
inductive Access where
  | pub | prot | priv
  deriving Repr, DecidableEq, Inhabited

/-- Language linkage ([dcl.link]): C++ language linkage, C language linkage,
or another language linkage. -/
inductive LanguageLinkage where
  | cpp | c | other (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-! ## Values and objects -/

mutual
  /-- A constant value in this model. -/
  inductive Value where
    /-- An integer value. -/
    | int (v : Int)
    /-- A character value. -/
    | char (c : Char)
    /-- A value of class type `cls` with the given member values. -/
    | aggregate (cls : EntityId) (members : ValueList)
    /-- An array value. -/
    | array (elems : ValueList)
    /-- A pointer value: `none` is the null pointer. -/
    | pointer (target : Option Nat)
    deriving Repr, DecidableEq
  /-- A list of values (mutual so that `DecidableEq` can be derived). -/
  inductive ValueList where
    | nil | cons (head : Value) (tail : ValueList)
    deriving Repr, DecidableEq
end

instance : Inhabited Value := ⟨.int 0⟩
instance : Inhabited ValueList := ⟨.nil⟩

/- A hash of a value, used to identify template parameter objects. -/
mutual
  def Value.hash : Value → Nat
    | .int v => v.toNat % 1000003
    | .char c => c.toNat + 1
    | .aggregate cls m => (cls.id + 7) * 31 + m.hash
    | .array a => a.hash + 3
    | .pointer p => (p.getD 0) + 5
  def ValueList.hash : ValueList → Nat
    | .nil => 0
    | .cons v vs => v.hash + 31 * vs.hash
end

/-- Build a `ValueList` from a list. -/
def ValueList.ofList : List Value → ValueList
  | [] => .nil
  | v :: vs => .cons v (ValueList.ofList vs)

/-- The elements of a `ValueList`. -/
def ValueList.toList : ValueList → List Value
  | .nil => []
  | .cons v vs => v :: ValueList.toList vs

theorem ValueList.toList_ofList (vs : List Value) : ValueList.toList (ValueList.ofList vs) = vs := by
  induction vs <;> simp [ValueList.ofList, ValueList.toList, *]

/-- The integer elements of a list of values (for array values of integer
type). -/
def ValueList.ints : ValueList → List Int
  | .nil => []
  | .cons (.int v) vs => v :: ValueList.ints vs
  | .cons _ vs => ValueList.ints vs

/-- An object ([intro.object]) in this model. -/
structure Object where
  /-- Identity of the object. -/
  id : Nat
  /-- Its type. -/
  ty : QualType
  /-- Storage duration ([basic.stc.general]). -/
  storage : StorageDuration := .automatic
  /-- A reference to the object is usable in constant expressions
  ([expr.const.init]). -/
  usableInConstExpr : Bool := false
  /-- The object's lifetime began within the core constant expression
  currently under evaluation. -/
  lifetimeBeganInExpr : Bool := false
  /-- The value of the object, when constant evaluation is possible. -/
  value : Option Value := none
  /-- Whether the object is a template parameter object ([temp.param]). -/
  isTemplateParameterObject : Bool := false
  /-- [intro.object]: whether the object is potentially non-unique: a string
  literal object ([lex.string]), the backing array of an initializer list
  ([dcl.init.ref]), a template parameter object of array type
  ([meta.define.static]), or a subobject thereof. -/
  potentiallyNonUnique : Bool := false
  deriving Repr, BEq, Inhabited

/-! ## Template arguments -/

/-- A template argument ([temp.arg]). The cases follow [meta.reflection.queries]
(`template_arguments_of`), which determines the reflection of each argument by
what it denotes. -/
inductive TemplateArg where
  /-- `A` denotes a type or type alias: the underlying entity, a type. -/
  | type_ (underlying : QualType)
  /-- `A` denotes a type alias: the underlying entity of `A`, a type (never
  an alias). -/
  | aliasType (underlying : QualType)
  /-- `A` denotes a class template, variable template, concept, or alias
  template. -/
  | template (id : EntityId)
  /-- Constant template argument whose template parameter has reference type:
  the object referred to by `A`. -/
  | refObject (o : Object)
  /-- Constant template argument whose template parameter has reference type:
  the function referred to by `A`. -/
  | refFunction (fn : EntityId)
  /-- Constant template argument whose template parameter has class type: the
  corresponding template parameter object. -/
  | classObject (o : Object)
  /-- Constant template argument of other kinds: the value of `A`, of type
  `ty`. -/
  | value (ty : QualType) (v : Value)
  deriving Repr, BEq, Inhabited

/-! ## Scopes and program points

A scope ([basic.scope]) as a chain of enclosing scopes. The constructors
follow the vocabulary of [basic.scope.param], [basic.scope.class],
[basic.scope.ns] and [meta.reflection.scope]. -/
mutual
  inductive Scope where
    /-- The global namespace. -/
    | global
    /-- Namespace scope of the namespace entity `id`. -/
    | namespace (id : EntityId) (parent : Scope)
    /-- Class scope of the class entity `id`; `templated` if `id` is a
    templated entity ([temp.dep.constexpr], [meta.reflection.scope]). -/
    | class_ (id : EntityId) (templated : Bool) (parent : Scope)
    /-- Function parameter scope introduced by the declaration of the
    function entity `id`; `templated` if that entity is a templated entity. -/
    | function (id : EntityId) (templated : Bool) (parent : Scope)
    /-- Lambda scope of a lambda whose closure type is `closure`, whose call
    operator is the function entity `callOp`, and whose `lambda-introducer`
    appears at point `introducer`. -/
    | lambda (closure : EntityId) (callOp : EntityId) (introducer : Point)
      (parent : Scope)
    /-- Function parameter scope introduced by a `consteval-block-declaration`
    ([dcl.pre]). -/
    | constevalBlock (parent : Scope)
    /-- A block scope. -/
    | block (parent : Scope)
    /-- A template parameter scope. -/
    | templateParam (parent : Scope)
    deriving Repr, DecidableEq, Inhabited

  /-- How a default member initializer is being used, when a point appears in
  one of its potentially-evaluated subexpressions ([meta.reflection.scope]/3). -/
  inductive DefaultMemberInitializerUse where
    /-- An aggregate initialization is using it, appearing at `at`. -/
    | aggregateInitialization (site : Point)
    /-- An initialization by an inherited constructor of class `cls` is using
    it. -/
    | inheritedConstructor (cls : EntityId)
    /-- The constructor definition of function `fn` is using it. -/
    | constructorDefinition (fn : EntityId)
    deriving Repr, DecidableEq, Inhabited

  /-- The situation of a program point, as far as [meta.reflection.scope]/3
  distinguishes. -/
  inductive PointUse where
    /-- None of the special cases. -/
    | plain
    /-- A potentially-evaluated subexpression of a default member initializer
    appears at the point. -/
    | inDefaultMemberInitializer (use : DefaultMemberInitializerUse)
    /-- A potentially-evaluated subexpression of a default argument appears at
    the point; the invocation using the default argument appears at
    `callSite`. -/
    | inDefaultArgument (callSite : Point)
    /-- The point appears in the declaration of the function whose parameter
    scope is its immediate scope, either before the locus of the declaration
    (`true`) or within its trailing requires-clause (`false`). -/
    | inDeclaration (beforeLocus : Bool)
    /-- The point appears within the trailing return type (`false`) or the
    trailing requires-clause (`true`) of a lambda whose introducer appears at
    `introducer`. -/
    | inLambda (introducer : Point) (inTrailingRequires : Bool)
    /-- The point appears within a `consteval-block-declaration`. -/
    | inConstevalBlock
    deriving Repr, DecidableEq, Inhabited

  /-- A program point together with the facts about the evaluation context
  that the queries of this clause depend on. -/
  inductive Point where
    | mk (scope : Scope) (use : PointUse) (complete : List EntityId)
        (inEnumSpecifier : Option EntityId) (reachableDecls : List (EntityId × Nat))
        (reachableEntities : List EntityId)
    deriving Repr, DecidableEq, Inhabited
end

/-- The immediate scope of a point ([basic.scope]). -/
def Point.scope : Point → Scope | .mk s _ _ _ _ _ => s
/-- Which special case of [meta.reflection.scope]/3 applies. -/
def Point.use : Point → PointUse | .mk _ u _ _ _ _ => u
/-- Class and enumeration types complete at the point. -/
def Point.complete : Point → List EntityId | .mk _ _ c _ _ _ => c
/-- The entity whose `enum-specifier` contains the point, if any. -/
def Point.inEnumSpecifier : Point → Option EntityId | .mk _ _ _ e _ _ => e
/-- Declarations reachable from the point: a function entity and the index
of one of its declarations. -/
def Point.reachableDecls : Point → List (EntityId × Nat) | .mk _ _ _ _ d _ => d
/-- Entities whose declarations are reachable from the point. -/
def Point.reachableEntities : Point → List EntityId | .mk _ _ _ _ _ e => e

/-- A point in the given scope with no special case and no reachable
declarations. -/
def Point.at (scope : Scope) : Point := .mk scope .plain [] none [] []

/-- The same point situated in the scope `s`, with no special case: used for
the "a point whose immediate scope is ..." cases of [meta.reflection.scope]/3.
The facts about the evaluation context (completeness, reachability) are those
of the original point. -/
def Point.inScope : Point → Scope → Point
  | .mk _ _ c e d r, s => .mk s .plain c e d r

theorem Point.inScope_scope (p : Point) (s : Scope) : (p.inScope s).scope = s := by
  cases p; rfl

/-- The parent (enclosing) scope; `none` for the global namespace. -/
def Scope.parent : Scope → Option Scope
  | .global => none
  | .namespace _ p | .class_ _ _ p | .function _ _ p | .lambda _ _ _ p
  | .constevalBlock p | .block p | .templateParam p => some p

/-- The entity whose class scope, function parameter scope or namespace scope
this is, if any. -/
def Scope.entity? : Scope → Option EntityId
  | .namespace id _ | .class_ id _ _ | .function id _ _ => some id
  | .lambda closure _ _ _ => some closure
  | _ => none

/-- The entity introducing this scope: a namespace, class, function or the
call operator of a lambda's closure type. -/
def Scope.introducer? : Scope → Option EntityId
  | .namespace id _ | .class_ id _ _ | .function id _ _ => some id
  | .lambda _ callOp _ _ => some callOp
  | _ => none

/-- Whether the scope is enclosed by a scope corresponding to a templated
entity ([temp.dep.constexpr]): some enclosing class scope or function
parameter scope is that of a templated entity. -/
def Scope.inTemplatedEntity : Scope → Bool
  | .global => false
  | .namespace _ p | .constevalBlock p | .block p | .templateParam p
  | .lambda _ _ _ p => p.inTemplatedEntity
  | .class_ _ t p | .function _ t p => t || p.inTemplatedEntity

/-- [meta.reflection.scope]/7: an invocation at `p` is value-dependent if
`eval-point(p)` is enclosed by a scope corresponding to a templated entity. -/
def Point.enclosedByTemplate (p : Point) : Bool := p.scope.inTemplatedEntity

/-! ## Data member descriptions and base class relationships -/

/-- A data member description $(T, N, A, W, \mathit{NUA}, \mathit{ANN})$
([class.mem.general], [meta.reflection.define.aggregate]). -/
structure DataMemberDesc where
  /-- $T$: the type. -/
  T : QualType
  /-- $N$: the name, or $\bot$. -/
  N : Option String
  /-- $A$: the access. -/
  A : Access := .pub
  /-- $W$: the width if a bit-field, or $\bot$. -/
  W : Option Nat := none
  /-- $\mathit{NUA}$: `no_unique_address`. -/
  NUA : Bool := false
  /-- $\mathit{ANN}$: the underlying constants of the annotations. -/
  ANN : List Value := []
  deriving Repr, BEq, Inhabited

/-- A direct base class relationship $(D, B)$: `derived` is $D$ and this
record describes $B$ as a base of $D$. -/
structure BaseSpec where
  /-- $B$: the base class type. -/
  base : QualType
  /-- Access of $B$ as a base of $D$. -/
  access : Access := .pub
  /-- Whether $B$ is a virtual base of $D$. -/
  virtual : Bool := false
  deriving Repr, BEq, Inhabited

/-! ## What a reflection represents -/

/-- What a value of type `std::meta::info` represents ([basic.fundamental],
[meta.reflection.queries]). -/
inductive Reflection where
  /-- A value, the result of a constant expression, of type `ty`. -/
  | value (ty : QualType) (v : Value)
  /-- An annotation whose underlying constant is represented by `underlying`. -/
  | annotation (underlying : Reflection)
  /-- An object. -/
  | object (o : Object)
  /-- An entity (variable, function, namespace, alias, enumerator, non-static
  data member, structured binding, template, concept, ...) with the given
  identity in the program. -/
  | entity (id : EntityId)
  /-- A type. -/
  | type_ (t : QualType)
  /-- A direct base class relationship $(D, B)$ where `derived` is $D$. -/
  | base (derived : EntityId) (b : BaseSpec)
  /-- An unnamed bit-field declared in the member-specification of class
  `owner`. -/
  | unnamedBitField (owner : EntityId) (width : Nat) (ty : QualType)
  /-- A data member description. -/
  | dataMemberDescription (d : DataMemberDesc)
  /-- The `i`-th parameter of the function (or function specialization) whose
  reflection is `fn`. -/
  | parameter (fn : Reflection) (i : Nat)
  /-- The parameter variable corresponding to the `i`-th parameter of the
  function (or function specialization) whose reflection is `fn`
  ([meta.reflection.queries] `variable_of`). -/
  | paramVariable (fn : Reflection) (i : Nat)
  /-- A specialization of the template entity `templ` with arguments `args`. -/
  | specialization (templ : EntityId) (args : List TemplateArg)
  /-- An implementation-specific construct ([meta.syn]/3). -/
  | implSpecific (id : Nat)
  deriving Repr, BEq, Inhabited

instance : Inhabited TemplateArg := ⟨.template ⟨0⟩⟩

/-! ## Declarations and entities -/

/-- A parameter of a function declaration ([dcl.fct]). -/
structure Parameter where
  /-- The name introduced by the declaration for this parameter. -/
  name : Option String := none
  /-- Its type. -/
  ty : QualType
  /-- Whether it is an explicit object parameter ([dcl.fct]). -/
  isExplicitObject : Bool := false
  /-- Whether this declaration specifies a default argument for it
  ([dcl.fct.default]). -/
  hasDefaultArgument : Bool := false
  /-- Whether the parameter would be instantiated from a pack ([temp.variadic]). -/
  fromPack : Bool := false
  deriving Repr, BEq, Inhabited

/-- One declaration of a function. -/
structure FunctionDecl where
  /-- Whether it is an explicit instantiation ([temp.explicit]). -/
  isExplicitInstantiation : Bool := false
  /-- The parameters, in order. -/
  params : List Parameter := []
  deriving Repr, BEq, Inhabited

/-- Kinds of function ([over.oper], [over.literal], [special], [class.conv.fct]). -/
inductive FunctionKind where
  | ordinary
  /-- A conversion function. -/
  | conversion
  /-- An operator function for the given operator. -/
  | operator (op : Operators)
  /-- A literal operator with the given `ud-suffix`. -/
  | literalOperator (suffix : String)
  /-- A constructor (neither default, copy nor move constructor). -/
  | constructor
  | defaultConstructor | copyConstructor | moveConstructor
  | destructor | copyAssignment | moveAssignment
  deriving Repr, DecidableEq, Inhabited

/-- A function: the entity declared by one or more declarations. -/
structure Function where
  /-- The identifier introduced by its declaration. -/
  name : Option String := none
  /-- Its kind. -/
  kind : FunctionKind := .ordinary
  /-- Its type: a function type. -/
  ty : CppType
  /-- Whether its type contains an undeduced placeholder type. -/
  hasPlaceholder : Bool := false
  /-- Its declarations. -/
  decls : List FunctionDecl := []
  isVirtual : Bool := false
  isPureVirtual : Bool := false
  isOverride : Bool := false
  isFinal : Bool := false
  /-- Deleted function ([dcl.fct.def.delete]). -/
  isDeleted : Bool := false
  /-- Defaulted function ([dcl.fct.def.default]). -/
  isDefaulted : Bool := false
  /-- User-provided function ([dcl.fct.def.default]). -/
  isUserProvided : Bool := false
  /-- User-declared function ([dcl.fct.def.default]). -/
  isUserDeclared : Bool := false
  /-- Declared `explicit` ([dcl.fct.spec]). -/
  isExplicit : Bool := false
  /-- Has a non-throwing exception specification ([except.spec]). -/
  isNoexcept : Bool := false
  /-- A static member function. -/
  isStaticMember : Bool := false
  /-- The function call operator of a closure type for a
  `consteval-block-declaration` ([dcl.pre]). -/
  isConstevalBlockClosureOp : Bool := false
  /-- Access as a class member. -/
  access : Access := .pub
  /-- The target scope of its declarations. -/
  scope : Scope := .global
  /-- Linkage of its name ([basic.link]). -/
  nameLinkage : Option Linkage := none
  /-- Its language linkage ([dcl.link]). -/
  languageLinkage : LanguageLinkage := .cpp
  /-- If it is a specialization of a templated function, that template and
  the template arguments ([temp.fct.spec]). -/
  isSpecOf : Option (EntityId × List TemplateArg) := none
  deriving Repr, BEq, Inhabited

/-- A variable ([basic.def]); a reference is a variable of reference type. -/
structure Variable where
  /-- The identifier introduced by its declaration. -/
  name : Option String := none
  /-- Its declared type (a reference type for references). -/
  ty : QualType
  /-- The object it declares, if it is not a reference. -/
  object : Option Object := none
  /-- The object it refers to, if it is a reference. -/
  refersTo : Option Object := none
  /-- The target scope of its declaration. -/
  scope : Scope := .global
  /-- Whether it is a static data member. -/
  isStaticMember : Bool := false
  /-- Linkage of its name. -/
  nameLinkage : Option Linkage := none
  /-- Its language linkage. -/
  languageLinkage : LanguageLinkage := .cpp
  /-- Whether its declaration was instantiated from a function parameter
  pack. -/
  fromParameterPack : Bool := false
  /-- If it is a specialization of a variable template, that template and
  the template arguments. -/
  isSpecOf : Option (EntityId × List TemplateArg) := none
  deriving Repr, BEq, Inhabited

/-- A non-static data member ([class.mem.general]). -/
structure DataMember where
  /-- Its name, or `none` if unnamed. -/
  name : Option String := none
  /-- The class of which it is a direct member. -/
  owner : EntityId
  /-- The anonymous union of which it is a direct member, if any. -/
  anonymousUnion : Option EntityId := none
  /-- Its type. -/
  ty : QualType
  /-- The width, if it is a bit-field. -/
  width : Option Nat := none
  /-- Declared `mutable`. -/
  isMutable : Bool := false
  /-- Has a default member initializer ([class.mem.general]). -/
  hasDefaultMemberInitializer : Bool := false
  /-- Access as a class member. -/
  access : Access := .priv
  /-- The target scope of its declaration: the class scope of `owner`
  ([basic.scope.class]). -/
  scope : Scope := .global
  deriving Repr, BEq, Inhabited

/-- A class type ([class]). -/
structure Class where
  /-- Its name, or `none` if unnamed. -/
  name : Option String := none
  /-- Its typedef name for linkage purposes ([dcl.typedef]), if any. -/
  typedefName : Option String := none
  isUnion : Bool := false
  isAnonymousUnion : Bool := false
  /-- Declared `final` ([class.final]). -/
  isFinal : Bool := false
  /-- Its direct base classes. -/
  bases : List BaseSpec := []
  /-- Linkage of its name ([basic.link]). -/
  nameLinkage : Option Linkage := none
  /-- The target scope of its declaration. -/
  scope : Scope := .global
  deriving Repr, BEq, Inhabited

/-- An enumeration type ([dcl.enum]). -/
structure Enum where
  /-- Its name, or `none` if unnamed. -/
  name : Option String := none
  /-- Its typedef name for linkage purposes, if any. -/
  typedefName : Option String := none
  /-- A scoped enumeration. -/
  isScoped : Bool := false
  /-- Its enumerators. -/
  enumerators : List EntityId := []
  /-- The type of each enumerator prior to the closing brace of the
  `enum-specifier` ([dcl.enum]). -/
  enumeratorTypeInSpecifier : QualType := .unqual (CppType.fundamental .int)
  /-- Linkage of its name ([basic.link]). -/
  nameLinkage : Option Linkage := none
  /-- The target scope of its declaration. -/
  scope : Scope := .global
  deriving Repr, BEq, Inhabited

/-- Kinds of template ([temp], [meta.reflection.queries]). -/
inductive TemplateKind where
  | function | variable | class_ | alias
  /-- A conversion function template ([class.conv.fct]). -/
  | conversionFunction
  /-- An operator function template. -/
  | operatorFunction (op : Operators)
  /-- A literal operator template ([over.literal]). -/
  | literalOperator (suffix : String)
  /-- A constructor template. -/
  | constructor
  deriving Repr, DecidableEq, Inhabited

/-- An entity of the program ([basic.pre]), as declared. -/
inductive Entity where
  | variable (v : Variable)
  | function (f : Function)
  /-- A namespace; the global one has `isGlobal`. `parent` is the scope
  enclosing its definition (`global` for the global namespace). -/
  | namespace (isGlobal : Bool) (linkage : Option Linkage) (parent : Scope)
  /-- A type alias whose underlying entity is represented by `underlying`
  ([dcl.typedef], [basic.def]); a specialization of an alias template has
  `isSpecOf`. -/
  | typeAlias (name : Option String) (underlying : Reflection) (scope : Scope)
      (isSpecOf : Option (EntityId × List TemplateArg))
  /-- A namespace alias whose target is the namespace `target`. -/
  | namespaceAlias (name : Option String) (target : EntityId) (scope : Scope)
  /-- An enumerator of the enumeration `enum`, declared in the scope
  containing the `enum-specifier` ([basic.scope.enum]). -/
  | enumerator (name : Option String) (enum : EntityId) (scope : Scope)
  /-- A non-static data member. -/
  | dataMember (m : DataMember)
  /-- A structured binding ([dcl.struct.bind]), instantiated from a
  structured binding pack if `fromPack`. -/
  | structuredBinding (fromPack : Bool)
  /-- A template ([temp]) with the identifier introduced by its declaration,
  or `none` if unnamed (a template with a typedef name for linkage purposes
  has that name). -/
  | template (name : Option String) (kind : TemplateKind) (linkage : Option Linkage)
      (scope : Scope)
  /-- A concept ([temp.concept]); a concept's name has no linkage. -/
  | concept (name : Option String) (scope : Scope)
  /-- A class type. -/
  | class_ (c : Class)
  /-- An enumeration type. -/
  | enum_ (e : Enum)
  deriving Repr, BEq, Inhabited

instance : Inhabited Entity := ⟨.concept none .global⟩

/-! ## The program and the evaluation context -/

/-- A program: the entities a reflection can refer to, indexed by `EntityId`. -/
structure Program where
  entities : List Entity := []
  /-- The global namespace. -/
  global : EntityId := ⟨0⟩
  /-- The identity, in `entities`, of the instantiated declaration
  ([temp.inst]) of a templated entity `T` for template arguments `args`: the
  specialization of `T` that a `Reflection.specialization T args` represents.
  `none` if `T` is not a template or `args` do not match its parameter
  list. -/
  instantiate : EntityId → List TemplateArg → Option EntityId := fun _ _ => none

instance : Inhabited Program := ⟨{}⟩
instance : Repr Program := ⟨fun _ _ => "Program"⟩

/-- The entity with the given identity. -/
def Program.entity? (P : Program) (id : EntityId) : Option Entity :=
  P.entities[id.id]?

/-- The global namespace is a namespace entity. -/
def Program.globalIsNamespace (P : Program) : Prop :=
  ∃ s l, P.entity? P.global = some (.namespace true l s)

/-- [support.srcloc]: `std::source_location`. -/
structure SourceLocation where
  file : String := ""
  line : Nat := 0
  column : Nat := 0
  function : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- `source_location{}` ([support.srcloc.cons]). -/
def SourceLocation.none : SourceLocation := {}

/-- A declaration of a function: the function entity and the index of one of
its declarations. -/
abbrev DeclRef := EntityId × Nat

/-- The evaluation context ([intro.execution], [basic.def]): the set of
program points from which declarations are reachable. -/
structure EvalContext where
  points : List Point := []
  /-- Specializations of class templates that have been instantiated (and
  are therefore complete, [temp.inst], [meta.syn]/4): the template and its
  arguments. -/
  completeSpecializations : List (EntityId × List TemplateArg) := []
  deriving Repr, BEq, Inhabited

/-- Whether a declaration is reachable from a point in the evaluation
context. -/
def EvalContext.reachable (C : EvalContext) (d : DeclRef) : Bool :=
  C.points.any (fun p => d ∈ p.reachableDecls)

/-- Whether an entity's declaration is reachable from a point in the
evaluation context. -/
def EvalContext.reachableEntity (C : EvalContext) (e : EntityId) : Bool :=
  C.points.any (fun p => e ∈ p.reachableEntities)

/-- The points of the evaluation context. -/
def EvalContext.somePoint (C : EvalContext) (p : Point) : Prop := p ∈ C.points

end CppStd.Meta.Part03
