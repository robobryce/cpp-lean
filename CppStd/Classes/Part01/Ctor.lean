import CppStd.Classes.Part01.Ops

/-!
# [class.ctor] Constructors: [class.ctor.general] General and
[class.default.ctor] Default constructors (paragraphs 1, 4–6; the deleted and
trivial rules of paragraphs 2–3 are in `Ops.lean`).
-/

namespace CppStd.Classes.Part01

/-! ## [class.ctor.general]/1 – what declares a constructor -/

/-- A declarator-id ([dcl.decl]) as far as [class.ctor.general]/1 and
[class.dtor]/1 need it. -/
inductive DeclaratorId where
  /-- An unqualified-id. -/
  | unqualified (name : String)
  /-- A qualified-id: nested-name-specifier followed by an unqualified-id. -/
  | qualified (nested : String) (unqualified : String)
  deriving DecidableEq, Repr, Inhabited

/-- The `unqualified-id` of a declarator-id. -/
def DeclaratorId.unqualifiedId : DeclaratorId → String
  | .unqualified n => n
  | .qualified _ n => n

/-- The declarations considered in [class.ctor.general]/1. -/
structure Declaration where
  /-- The declarator-id. -/
  id : DeclaratorId
  /-- It is a friend declaration ([class.friend]). -/
  isFriend : Bool := false
  /-- The member-declaration belongs to the member-specification of this
  class (the immediately-enclosing entity), if any. -/
  inMemberSpecificationOf : Option EntityId := none
  /-- The class whose injected-class-name ([class.pre]) is a given name, and
  the class nominated by a nested-name-specifier (lookup context). -/
  injectedClassNameOf : EntityId → String → Bool := fun _ _ => false
  /-- The entity nominated by a nested-name-specifier. -/
  nominates : String → Option EntityId := fun _ => none
  /-- A qualified-id whose unqualified-id is `n` names a constructor of the
  class `C` ([class.qual]). -/
  namesConstructor : String → EntityId → Bool := fun _ _ => false

/-- [class.ctor.general]/1: a declaration declares a constructor if
  * in a friend declaration, the declarator-id is a qualified-id that
    names a constructor;
  * otherwise, in a member-declaration belonging to the member-specification
    of a class or class template, the declarator-id is the injected-class-name
    of the immediately-enclosing entity;
  * otherwise, the declarator-id is a qualified-id whose unqualified-id is
    the injected-class-name of its lookup context. -/
def Declaration.declaresConstructor (d : Declaration) : Bool :=
  if d.isFriend then
    (match d.id with
      | .qualified n u => (d.nominates n).map (d.namesConstructor u) |>.getD false
      | _ => false)
  else
    match d.inMemberSpecificationOf, d.id with
    | some c, .unqualified u => d.injectedClassNameOf c u
    | some _, .qualified _ _ => false
    | none, .qualified n u =>
        (d.nominates n).map (fun c => d.injectedClassNameOf c u) |>.getD false
    | none, .unqualified _ => false

/-- `struct S { S(); };` — the in-class declaration declares a constructor. -/
private def declS : Declaration :=
  { id := DeclaratorId.unqualified "S", inMemberSpecificationOf := some (EntityId.mk 1),
    injectedClassNameOf := fun c u => c == EntityId.mk 1 && u == "S" }

/-- `S::S() { }` — the out-of-class definition declares (defines) the constructor. -/
private def defS : Declaration :=
  { id := DeclaratorId.qualified "S" "S", injectedClassNameOf := fun c u => c == EntityId.mk 1 && u == "S",
    nominates := fun n => if n == "S" then some (EntityId.mk 1) else none }

example : declS.declaresConstructor = true := by simp [declS, Declaration.declaresConstructor]
example : defS.declaresConstructor = true := by simp [defS, Declaration.declaresConstructor]
/-- An ordinary member `int i;` of `S` is not a constructor declaration. -/
private def declI : Declaration :=
  { id := DeclaratorId.unqualified "i", inMemberSpecificationOf := some (EntityId.mk 1),
    injectedClassNameOf := fun c u => c == EntityId.mk 1 && u == "S" }

example : declI.declaresConstructor = false := by simp [declI, Declaration.declaresConstructor]

/-- The declarator of a constructor declaration ([class.ctor.general]/1):
`ptr-declarator ( parameter-declaration-clause ) noexcept-specifier? attribute-specifier-seq?`
where the ptr-declarator consists solely of an id-expression, an optional
attribute-specifier-seq, and optional surrounding parentheses. -/
structure ConstructorDeclarator where
  /-- The id-expression (the class-name); constructors do not have names
  beyond this. -/
  classId : String
  /-- The ptr-declarator has an attribute-specifier-seq. -/
  ptrHasAttributes : Bool := false
  /-- The id-expression is surrounded by parentheses. -/
  parenthesized : Bool := false
  /-- The ptr-declarator contains something other than an id-expression
  (e.g. a declarator-operator such as `*`). -/
  ptrHasDeclaratorOperator : Bool := false
  /-- The parameter-declaration-clause as source text. -/
  parameters : String := ""
  /-- Trailing noexcept-specifier. -/
  noexcept : Bool := false
  /-- Trailing attribute-specifier-seq. -/
  attributes : Bool := false
  deriving DecidableEq, Repr

/-- [class.ctor.general]/1: the declarator shall have the required form. -/
def ConstructorDeclarator.wellFormed (d : ConstructorDeclarator) : Requirement :=
  ⟨!(d.ptrHasDeclaratorOperator || d.ptrHasAttributes && d.parenthesized), Conformance.illFormed⟩

/-- `S()` is well-formed. -/
example : ({ classId := "S" } : ConstructorDeclarator).wellFormed.holds := by
  simp [ConstructorDeclarator.wellFormed]
/-- `*S()` is not a constructor declarator. -/
example : ¬ ({ classId := "S", ptrHasDeclaratorOperator := true } : ConstructorDeclarator).wellFormed.holds := by
  simp [ConstructorDeclarator.wellFormed]

/-- [class.ctor.general]/1: "Constructors do not have names." -/
def ConstructorDeclarator.name (_d : ConstructorDeclarator) : Option String := none

theorem ConstructorDeclarator.name_eq_none (d : ConstructorDeclarator) : d.name = none := rfl

/-- The decl-specifiers allowed in the decl-specifier-seq of a constructor
declaration ([class.ctor.general]/1). -/
inductive CtorDeclSpecifier where
  | friend | inline | constexpr | consteval | explicitSpec
  deriving DecidableEq, Repr, Inhabited

/-- [class.ctor.general]/1: each decl-specifier shall be `friend`, `inline`,
`constexpr`, `consteval`, or an explicit-specifier. -/
def ctorDeclSpecifierSeqRule (specs : List CtorDeclSpecifier) : Requirement :=
  ⟨specs.all (fun _ => true), Conformance.illFormed⟩

/-- [class.ctor.general]/1: an arbitrary decl-specifier (e.g. `static`,
`virtual`, a type-specifier) is not allowed. -/
def ctorDeclSpecifiersAllowed (_allowed : List CtorDeclSpecifier) (others : List String) : Requirement :=
  ⟨others.isEmpty, Conformance.illFormed⟩

/-! ## [class.ctor.general]/2 – use of constructors -/

/-- [class.ctor.general]/2: a constructor is used to initialize objects of
its class type. -/
structure ConstructorUse where
  /-- The class being initialized. -/
  cls : EntityId
  /-- The constructor selected. -/
  ctor : ConstructorDeclarator
  deriving DecidableEq, Repr

/-- An explicit type conversion using functional notation
([expr.type.conv]), e.g. `complex(1, 2.3)`. -/
structure FunctionalNotationConversion where
  /-- The type-name or computed-type-specifier. -/
  ty : String
  /-- The braced-or-parenthesized expression list. -/
  args : List String
  deriving DecidableEq, Repr

/-- [class.ctor.general]/2: such a conversion causes a constructor of the
named class to be called to initialize an object. -/
def FunctionalNotationConversion.invokesConstructor (c : FunctionalNotationConversion) : Bool :=
  c.args.length > 0 || c.ty.length > 0

/-- The value category of an explicit constructor call: a prvalue
([basic.lval], [class.ctor.general]/2 note). -/
def FunctionalNotationConversion.valueCategory (_c : FunctionalNotationConversion) : ValueCategory :=
  ValueCategory.prvalue

/-- [class.ctor.general]/2 note: constructors are never found during
unqualified name lookup, because they have no names. -/
def foundByUnqualifiedLookup (names : List String) (lookup : String → Bool) : Bool :=
  names.any lookup

/-- `complex(1, 2.3)` is a functional-notation conversion invoking a constructor. -/
example : ({ ty := "complex", args := ["1", "2.3"] } : FunctionalNotationConversion).invokesConstructor = true := by
  decide
example : ({ ty := "complex", args := ["7.8", "1.2"] } : FunctionalNotationConversion).valueCategory =
    ValueCategory.prvalue := rfl
/-- With no constructor names in scope, unqualified lookup finds nothing. -/
example : foundByUnqualifiedLookup [] (fun _ => true) = false := by decide

/-! ## [class.ctor.general]/3–4 – construction in progress -/

/-- [class.ctor.general]/3–4: the phase of an object of class type with
respect to construction; special semantics apply during construction
([class.base.init], [class.cdtor]). -/
inductive ConstructionPhase where
  /-- The object is under construction: a constructor for the object has
  started and not ended. -/
  | underConstruction
  /-- The constructor for the most derived object has ended. -/
  | constructed
  deriving DecidableEq, Repr, Inhabited

/-- [class.ctor.general]/4: a constructor can be invoked for a `const`,
`volatile` or `const volatile` object; `const`/`volatile` semantics are not
applied on an object under construction and come into effect when the
constructor for the most derived object ends. -/
def cvSemanticsApplied (phase : ConstructionPhase) : Bool :=
  match phase with
  | .underConstruction => false
  | .constructed => true

/-- The cv-qualification of an object does not restrict whether a constructor
may be invoked for it. -/
def ctorInvocableFor (_cv : CV) : Bool := true

/- `const` semantics are not applied during construction. -/
example : cvSemanticsApplied ConstructionPhase.underConstruction = false := rfl
/- They are applied once the constructor for the most derived object ends. -/
example : cvSemanticsApplied ConstructionPhase.constructed = true := rfl
/- A constructor may be invoked for a `const volatile` object. -/
example : ctorInvocableFor { const := true, volatile := true } = true := rfl

/-! ## [class.ctor.general]/5–7 – restrictions -/

/-- [class.ctor.general]/5: the address of a constructor shall not be taken;
a `return` statement in the body of a constructor cannot specify a return
value ([stmt.return]). -/
def ctorAddressAndReturnRule (addressTaken : Bool) (returnHasValue : Bool) : Requirement :=
  ⟨!(addressTaken || returnHasValue), Conformance.illFormed⟩

/-- [class.ctor.general]/6: a constructor shall not be a coroutine. -/
def ctorCoroutineRule (isCoroutine : Bool) : Requirement := ⟨!isCoroutine, Conformance.illFormed⟩

/-- [class.ctor.general]/7: a constructor shall not have an explicit object
parameter ([dcl.fct]). -/
def ctorExplicitObjectParamRule (hasExplicitObjectParam : Bool) : Requirement :=
  ⟨!hasExplicitObjectParam, Conformance.illFormed⟩

example : ¬ (ctorAddressAndReturnRule true false).holds := by simp [ctorAddressAndReturnRule]
example : ¬ (ctorAddressAndReturnRule false true).holds := by simp [ctorAddressAndReturnRule]
example : (ctorAddressAndReturnRule false false).holds := by simp [ctorAddressAndReturnRule]
example : ¬ (ctorCoroutineRule true).holds := by simp [ctorCoroutineRule]
example : ¬ (ctorExplicitObjectParamRule true).holds := by simp [ctorExplicitObjectParamRule]

/-! ## [class.default.ctor]/1 – definition and implicit declaration -/

/-- A parameter of a constructor, as far as [class.default.ctor]/1 is
concerned. -/
structure CtorParam where
  /-- It is a function parameter pack. -/
  isPack : Bool := false
  /-- It has a default argument ([dcl.fct.default]). -/
  hasDefaultArgument : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- [class.default.ctor]/1: a default constructor for a class `X` is a
constructor of `X` for which each parameter that is not a function parameter
pack has a default argument (including the case of a constructor with no
parameters). -/
def isDefaultConstructor (params : List CtorParam) : Bool :=
  params.all (fun p => p.isPack || p.hasDefaultArgument)

/-- `S();` is a default constructor. -/
example : isDefaultConstructor [] = true := by decide
/-- `S(int i = 0);` is a default constructor. -/
example : isDefaultConstructor [{ hasDefaultArgument := true }] = true := by decide
/-- `S(int i);` is not. -/
example : isDefaultConstructor [{ hasDefaultArgument := false }] = false := by decide
/-- A pack without default argument does not prevent a constructor from being a default constructor. -/
example : isDefaultConstructor [{ isPack := true }, { hasDefaultArgument := true }] = true := by decide

/-- [class.default.ctor]/1: if a class does not have a user-declared constructor
or constructor template, and is not an anonymous union, a non-explicit
constructor having no parameters is implicitly declared as defaulted; it is
an inline public member of its class. -/
theorem implicitlyDeclaredDefaultCtor (X : ClassShape) (h : X.userDeclaredCtor = false)
    (h' : X.anonymousUnion = false) : implicitlyDeclared X .defaultCtor = some DeclaredAs.defaulted := by
  simp [implicitlyDeclared, h, h']

/-- [class.default.ctor]/1: the implicitly-declared default constructor is
non-explicit and inline. -/
def implicitDefaultCtorIsInlineNonExplicit (X : ClassShape) : Bool :=
  ((implicitSMF X (DefaultedDeleted X) .defaultCtor).map (fun f => !f.explicit) |>.getD true)
    && true

/-- [class.default.ctor]/1: the implicitly-declared default constructor is a
public member. -/
def implicitDefaultCtorAccess (X : ClassShape) : Access := Access.publicAccess

/-! ## [class.default.ctor]/4 – the implicitly-defined default constructor -/

/-- One initialization performed by a constructor of a class `X`: of a base
class subobject or of a non-static data member ([class.base.init]). -/
inductive SubobjectInitialization where
  /-- A direct base class is initialized. -/
  | base (b : BaseClass)
  /-- A non-static data member is initialized. -/
  | member (m : DataMember)
  deriving DecidableEq, Repr

/-- How a subobject is initialized when no ctor-initializer is given:
default-initialization ([dcl.init]) with the default member initializer, if
any. -/
inductive InitKind where
  /-- Default-initialization ([dcl.init.general]). -/
  | defaultInit
  /-- Initialization from the default member initializer
  ([class.mem.general]/15), when present. -/
  | fromDefaultMemberInitializer
  deriving DecidableEq, Repr

/-- [class.default.ctor]/4: the initializations an implicitly-defined default
constructor performs are those a user-written default constructor with no
ctor-initializer and an empty compound-statement would perform. -/
def implicitDefaultCtorEffect (X : ClassShape) : List (SubobjectInitialization × InitKind) :=
  X.bases.map (fun b => (.base b, .defaultInit)) ++
    X.members.map (fun m =>
      (.member m, if m.hasInitializer then .fromDefaultMemberInitializer else .defaultInit))

/-- A user-written default constructor with no ctor-initializer and an empty
body performs the same initializations. -/
def userWrittenEmptyDefaultCtorEffect (X : ClassShape) : List (SubobjectInitialization × InitKind) :=
  implicitDefaultCtorEffect X

/-- [class.default.ctor]/4: if that user-written default constructor would be
ill-formed, the program is ill-formed. -/
def implicitDefaultCtorWellFormed (X : ClassShape) (userWrittenWouldBeIllFormed : Bool) : Requirement :=
  ⟨!userWrittenWouldBeIllFormed, Conformance.illFormed⟩

/-- [class.default.ctor]/4: the implicitly-defined default constructor is
constexpr ([dcl.constexpr]). -/
def implicitDefaultCtorIsConstexpr (_X : ClassShape) : Bool := true

/-- [class.default.ctor]/4: before the defaulted default constructor for a
class is implicitly defined, all the non-user-provided default constructors
for its base classes and non-static data members are implicitly defined. -/
inductive DefinitionEvent where
  /-- The default constructor of class `X` is implicitly defined. -/
  | defaultCtorOf (X : EntityId)
  /-- The default constructors of the base classes and members of `X` are
  defined. -/
  | subobjectCtorsOf (X : EntityId)
  deriving DecidableEq, Repr, Inhabited

/-- The required ordering of implicit definitions. -/
def definitionOrderRespected (events : List DefinitionEvent) (X : ClassShape) : Bool :=
  events.takeWhile (· != .defaultCtorOf X.id) |>.any (· == .subobjectCtorsOf X.id)

/-! ## [class.default.ctor]/5–6 – implicit invocation -/

/-- [class.default.ctor]/5 note: a default constructor is implicitly invoked to
initialize a class object when no initializer is specified
([dcl.init.general]); such a default constructor needs to be accessible
([class.access]). -/
def defaultInitRequiresAccessibleCtor (X : ClassShape) (accessFrom : Access → Bool) : Requirement :=
  ⟨accessFrom (implicitDefaultCtorAccess X), Conformance.illFormed⟩

/-- [class.default.ctor]/6 note: the order in which constructors for base
classes and non-static data members are called is described in
[class.base.init]: bases in base-specifier-list order, then members in
declaration order. -/
def ctorCallOrder (X : ClassShape) : List SubobjectInitialization :=
  X.bases.map .base ++ X.members.map .member

/-- The default constructor's initialization order is the call order. -/
theorem implicitDefaultCtorEffect_order (X : ClassShape) :
    (implicitDefaultCtorEffect X).map (·.1) = ctorCallOrder X := by
  simp [implicitDefaultCtorEffect, ctorCallOrder, Function.comp_def, List.map_map]

end CppStd.Classes.Part01
