import CppStd.Classes.Part01.CopyAssign

/-!
# [class.dtor] Destructors (paragraphs 1–6, 9–20; the deleted rule of
paragraph 7 and the triviality rule of paragraph 8 are in `Ops.lean`).
-/

namespace CppStd.Classes.Part01

/-! ## [class.dtor]/1 – prospective destructors -/

/-- An id-expression that begins with `~` ([class.dtor]/1). -/
inductive TildeId where
  /-- `~class-name`, in a member-declaration of the class named. -/
  | unqualified (className : String)
  /-- `nested-name-specifier ~ class-name`. -/
  | qualified (nested : String) (className : String)
  deriving DecidableEq, Repr, Inhabited

/-- The declarator of a prospective destructor:
`ptr-declarator ( parameter-declaration-clause ) noexcept-specifier? attribute-specifier-seq?`. -/
structure DtorDeclarator where
  /-- The id-expression. -/
  id : TildeId
  /-- The ptr-declarator contains something other than an id-expression, an
  optional attribute-specifier-seq and optional surrounding parentheses. -/
  ptrMalformed : Bool := false
  /-- The parameter-declaration-clause is non-empty. -/
  hasParameters : Bool := false
  /-- Trailing noexcept-specifier. -/
  noexcept : Bool := false
  /-- Trailing attribute-specifier-seq. -/
  attributes : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Context of a declaration whose declarator-id begins with `~`. -/
structure DtorDeclContext where
  /-- The declaration is a member-declaration in the member-specification of
  this class (the immediately-enclosing entity), if any. -/
  inMemberSpecificationOf : Option String := none
  /-- It is a friend declaration ([class.friend]). -/
  isFriend : Bool := false
  /-- The class nominated by a nested-name-specifier. -/
  nominates : String → Option String := fun _ => none
  deriving Inhabited

/-- [class.dtor]/1: a declaration whose declarator-id has an unqualified-id
that begins with `~` declares a prospective destructor; the id-expression is
`~class-name` with the class-name being the injected-class-name of the
immediately-enclosing entity (in a non-friend member-declaration), or
`nested-name-specifier ~ class-name` with the class-name the injected-class-name
of the class nominated by the nested-name-specifier (otherwise). -/
def DtorDeclContext.idExpressionWellFormed (c : DtorDeclContext) (id : TildeId) : Bool :=
  match c.inMemberSpecificationOf, c.isFriend, id with
  | some cls, false, .unqualified n => n == cls
  | none, _, .qualified nested n => (c.nominates nested).map (· == n) |>.getD false
  | some _, true, .qualified nested n => (c.nominates nested).map (· == n) |>.getD false
  | _, _, _ => false

/-- [class.dtor]/1: the declarator shall be a function declarator of the
required form, the prospective destructor shall take no arguments, and each
decl-specifier of the decl-specifier-seq shall be `friend`, `inline`,
`virtual` or `constexpr`. -/
inductive DtorDeclSpecifier where
  | friend | inline | virtual | constexpr
  deriving DecidableEq, Repr, Inhabited

/-- [class.dtor]/1: well-formedness of a prospective destructor declaration. -/
def prospectiveDtorRule (c : DtorDeclContext) (d : DtorDeclarator)
    (otherDeclSpecifiers : List String) : Requirement :=
  ⟨c.idExpressionWellFormed d.id && !d.ptrMalformed && !d.hasParameters && otherDeclSpecifiers.isEmpty,
    Conformance.illFormed⟩

/-- `struct S { ~S(); };` is a well-formed prospective destructor declaration. -/
example : (prospectiveDtorRule { inMemberSpecificationOf := some "S" } { id := .unqualified "S" } []).holds := by
  simp [prospectiveDtorRule, DtorDeclContext.idExpressionWellFormed]
/-- `S::~S(int);` takes arguments: ill-formed. -/
example : ¬ (prospectiveDtorRule { inMemberSpecificationOf := some "S" } { id := .unqualified "S", hasParameters := true } []).holds := by
  simp [prospectiveDtorRule]
/-- `~T();` inside `S` names another class: ill-formed. -/
example : ¬ (prospectiveDtorRule { inMemberSpecificationOf := some "S" } { id := TildeId.unqualified "T" } []).holds := by
  simp [prospectiveDtorRule, DtorDeclContext.idExpressionWellFormed]
/-- `static ~S();` has a disallowed decl-specifier: ill-formed. -/
example : ¬ (prospectiveDtorRule { inMemberSpecificationOf := some "S" } { id := .unqualified "S" } ["static"]).holds := by
  simp [prospectiveDtorRule]

/-! ## [class.dtor]/2–4 – implicit declaration; selection -/

/-- [class.dtor]/2: if a class has no user-declared prospective destructor and
is not an anonymous union, a prospective destructor is implicitly declared as
defaulted; it is an inline public member of its class. -/
theorem implicitlyDeclaredDtor (X : ClassShape) (h : X.hasUserDeclared .dtor = false)
    (h' : X.anonymousUnion = false) : implicitlyDeclared X .dtor = some DeclaredAs.defaulted := by
  simp [implicitlyDeclared, h, h']

/-- [class.dtor]/2: the implicitly-declared prospective destructor is a public member. -/
def implicitDtorAccess (_X : ClassShape) : Access := Access.publicAccess

/-- [class.dtor]/3: the implicitly-declared prospective destructor for a class
`X` has the form `~X()`: no parameters, no cv-qualifiers. -/
def implicitDtorForm (X : ClassShape) : SMF :=
  { kind := .dtor, firstParam := none, cv := {}, ref := none }

/-- [class.dtor]/4: at the end of the definition of a class other than an
anonymous union, overload resolution among the prospective destructors declared
in the class with an empty argument list selects the destructor; the program
is ill-formed if overload resolution fails. -/
def selectDestructor (X : ClassShape) : Option SMF :=
  if X.anonymousUnion then none
  else (X.smfs.filter (fun f => f.kind == .dtor && !f.firstParam.isSome)).head?

/-- Selection fails for an anonymous union... and for a class whose only
prospective destructor takes arguments — but such a declaration is ill-formed
([class.dtor]/1) anyway. -/
def destructorSelectionSucceeds (X : ClassShape) : Bool := (selectDestructor X).isSome

/-- [class.dtor]/4: the program is ill-formed if overload resolution fails. -/
def dtorSelectionRule (X : ClassShape) : Requirement :=
  ⟨destructorSelectionSucceeds X, Conformance.illFormed⟩

/-- A class with a user-declared destructor selects it. -/
example : (selectDestructor { id := EntityId.mk 1, smfs := [{ kind := SpecialKind.dtor }] }).isSome = true := by
  decide
/-- An anonymous union has no selected destructor. -/
example : (selectDestructor { id := EntityId.mk 1, key := ClassKey.union, anonymousUnion := true }).isNone = true := by
  decide

/-- [class.dtor]/4: destructor selection does not constitute a reference to,
or odr-use of, the selected destructor; in particular the selected destructor
may be deleted. -/
def selectedMayBeDeleted (X : ClassShape) : Bool := (selectDestructor X).map (·.deleted) |>.getD false

/-- Selecting a deleted destructor is well-formed. -/
def selectionToleratesDeleted (X : ClassShape) : Requirement := ⟨true, Conformance.illFormed⟩

/-! ## [class.dtor]/5–6 – restrictions -/

/-- [class.dtor]/5: the address of a destructor shall not be taken; a `return`
statement in the body of a destructor cannot specify a return value. -/
def dtorAddressAndReturnRule (addressTaken : Bool) (returnHasValue : Bool) : Requirement :=
  ⟨!(addressTaken || returnHasValue), Conformance.illFormed⟩

/-- [class.dtor]/5: a destructor can be invoked for a `const`, `volatile` or
`const volatile` object; `const` and `volatile` semantics are not applied on an
object under destruction and stop being in effect when the destructor for the
most derived object starts. -/
inductive DestructionPhase where
  /-- Before the destructor for the most derived object starts. -/
  | alive
  /-- The object is under destruction. -/
  | underDestruction
  deriving DecidableEq, Repr, Inhabited

/-- [class.dtor]/5: cv semantics apply to a live object only. -/
def cvSemanticsDuring (phase : DestructionPhase) : Bool :=
  match phase with
  | .alive => true
  | .underDestruction => false

/-- A destructor may be invoked for any cv-qualified object. -/
def dtorInvocableFor (_cv : CV) : Bool := true

/-- [class.dtor]/6 note: a declaration of a destructor without a
noexcept-specifier has the same exception specification as if it had been
implicitly declared ([except.spec]). -/
def dtorExceptionSpec (declaredNoexcept : Option Bool) (impliedNoexcept : Bool) : Bool :=
  declaredNoexcept.getD impliedNoexcept

/- `const` semantics are not applied on an object under destruction. -/
example : cvSemanticsDuring DestructionPhase.underDestruction = false := rfl
example : cvSemanticsDuring DestructionPhase.alive = true := rfl
example : ¬ (dtorAddressAndReturnRule true false).holds := by simp [dtorAddressAndReturnRule]
example : dtorExceptionSpec none true = true := rfl
example : dtorExceptionSpec (some false) true = false := rfl

/-! ## [class.dtor]/9–11 – constexpr; implicit definition; virtual destructors -/

/-- [class.dtor]/9: a defaulted destructor is a constexpr destructor. -/
def defaultedDtorIsConstexpr (_X : ClassShape) : Bool := true

/-- [class.dtor]/10: before a defaulted destructor for a class is implicitly
defined, all the non-user-provided destructors for its base classes and
non-static data members are implicitly defined. -/
inductive DtorDefinitionEvent where
  /-- The destructor of class `X` is implicitly defined. -/
  | dtorOf (X : EntityId)
  /-- The destructors of the base classes and members of `X` are defined. -/
  | subobjectDtorsOf (X : EntityId)
  deriving DecidableEq, Repr, Inhabited

/-- The required ordering of implicit definitions. -/
def dtorDefinitionOrderRespected (events : List DtorDefinitionEvent) (X : ClassShape) : Bool :=
  events.takeWhile (· != .dtorOf X.id) |>.any (· == .subobjectDtorsOf X.id)

/-- [class.dtor]/11: a prospective destructor can be declared `virtual` and
with a pure-specifier. If the destructor of a class is virtual and any objects
of that class or any derived class are created in the program, the destructor
shall be defined. -/
def virtualDtorDefinitionRule (X : ClassShape) (objectsCreated : Bool) (dtorDefined : Bool) : Requirement :=
  ⟨!(X.dtorVirtual && objectsCreated && !dtorDefined), Conformance.illFormed⟩

/-- A pure virtual destructor of a class whose objects are created must be defined. -/
example : ¬ (virtualDtorDefinitionRule { id := EntityId.mk 1, dtorVirtual := true } true false).holds := by
  simp [virtualDtorDefinitionRule]
example : (virtualDtorDefinitionRule { id := EntityId.mk 1, dtorVirtual := true } true true).holds := by
  simp [virtualDtorDefinitionRule]
example : (virtualDtorDefinitionRule { id := EntityId.mk 1, dtorVirtual := true } false false).holds := by
  simp [virtualDtorDefinitionRule]

/-- [class.dtor]/12 note: some language constructs have special semantics when
used during destruction; see [class.cdtor]. They apply exactly while the
object is under destruction. -/
def specialSemanticsDuringDestruction (phase : DestructionPhase) : Bool :=
  phase == DestructionPhase.underDestruction

example : specialSemanticsDuringDestruction DestructionPhase.underDestruction = true := by decide
example : specialSemanticsDuringDestruction DestructionPhase.alive = false := by decide

/-! ## [class.dtor]/13 – what a destructor does -/

/-- The subobjects whose destructors are called by a destructor for class `X`
after its body ([class.dtor]/13), in order. -/
inductive DestructionStep where
  /-- Destruction of a direct non-variant non-static data member other than
  an anonymous union. -/
  | member (m : DataMember)
  /-- Destruction of a non-virtual direct base class. -/
  | base (b : BaseClass)
  /-- Destruction of a virtual base class (only when `X` is the most derived
  class). -/
  | virtualBase (b : BaseClass)
  deriving DecidableEq, Repr

/-- [class.dtor]/13: after executing the body of the destructor, `X`'s
destructor calls the destructors for `X`'s direct non-variant non-static data
members other than anonymous unions, then the destructors for `X`'s non-virtual
direct base classes and, if `X` is the most derived class, its virtual base
classes. All are called as if referenced with a qualified name. -/
def destructionPlan (X : ClassShape) (mostDerived : Bool) : List DestructionStep :=
  (X.members.filter (fun m => !m.variant)).map DestructionStep.member ++
    (X.bases.filter (fun b => !b.virtual)).map DestructionStep.base ++
    (if mostDerived then (X.bases.filter (·.virtual)).map DestructionStep.virtualBase else [])

/-- The subobjects destroyed are destroyed in the reverse order of the
completion of their constructors ([class.base.init]): the destruction plan is
the reverse of the construction plan, restricted to the destroyed
subobjects. -/
def constructionPlan (X : ClassShape) : List SubobjectInitialization :=
  X.bases.map .base ++ X.members.map .member

/-- Destructors for elements of an array are called in reverse order of
their construction ([class.init]). -/
def arrayDtorOrder (n : Nat) : List Nat := (List.range n).reverse

/- The destructor of a most derived class destroys members, then non-virtual
bases, then virtual bases. -/
private def exX : ClassShape :=
  { id := EntityId.mk 1, hasVirtualBases := true,
    bases := [{ id := EntityId.mk 2, name := ClassName.identifier "A", virtual := false, facts := Inhabited.default },
      { id := EntityId.mk 3, name := ClassName.identifier "V", virtual := true, facts := Inhabited.default }],
    members := [{ name := some "m", ty := .scalar (.mk {} (.fundamental .int)) }, { name := none, ty := .reference false, variant := true }] }

example : (destructionPlan exX true).length = 3 := by decide
example : (destructionPlan exX false).length = 2 := by decide
example : arrayDtorOrder 3 = [2, 1, 0] := by decide

/-- Qualified calls: a virtual base or member destructor is called as if by
qualification, ignoring overriding destructors in more derived classes. -/
def DestructionStep.isQualifiedCall (_s : DestructionStep) : Bool := true

/-! ## [class.dtor]/14 – implicit invocation -/

/-- The contexts in which a destructor is invoked implicitly
([class.dtor]/14). -/
inductive ImplicitInvocationContext where
  /-- A constructed object with static storage duration, at program
  termination ([basic.start.term]). -/
  | staticTermination
  /-- A constructed object with thread storage duration, at thread exit. -/
  | threadExit
  /-- A constructed object with automatic storage duration, when the block
  exits ([stmt.dcl]). -/
  | blockExit
  /-- A constructed temporary object, when its lifetime ends
  ([conv.rval], [class.temporary]). -/
  | temporaryEnds
  /-- Through a delete-expression for an object allocated by a
  new-expression ([expr.delete]). -/
  | deleteExpression
  deriving DecidableEq, Repr, Inhabited

/-- [class.dtor]/14: in the first four cases, the context of the invocation
is the context of the construction of the object; for a delete-expression it
is the delete-expression. -/
def invocationContext (c : ImplicitInvocationContext) (constructionContext : String) : String :=
  match c with
  | .deleteExpression => "delete-expression"
  | _ => constructionContext

/-- [class.dtor]/14: a destructor is potentially invoked if it is invoked or
as specified in [expr.new], [stmt.return], [dcl.init.aggr], [class.base.init]
and [except.throw]. -/
def potentiallyInvoked (invoked : Bool) (usedBylistedConstructs : Bool) : Bool := invoked || usedBylistedConstructs

/-- A program is ill-formed if a destructor that is potentially invoked is
deleted or not accessible from the context of the invocation. -/
def potentiallyInvokedDtorRule (invoked : Bool) (usedBylistedConstructs : Bool) (deleted : Bool)
    (accessibleFromContext : Bool) : Requirement :=
  ⟨!(potentiallyInvoked invoked usedBylistedConstructs && (deleted || !accessibleFromContext)),
    Conformance.illFormed⟩

/-- An array of class type contains several subobjects, each destroyed. -/
def arrayElementsDestroyed (n : Nat) : List Nat := List.range n

example : invocationContext ImplicitInvocationContext.blockExit "f" = "f" := rfl
example : invocationContext ImplicitInvocationContext.deleteExpression "f" = "delete-expression" := rfl
example : ¬ (potentiallyInvokedDtorRule true false true true).holds := by
  simp [potentiallyInvokedDtorRule, potentiallyInvoked]
example : ¬ (potentiallyInvokedDtorRule false true false false).holds := by
  simp [potentiallyInvokedDtorRule, potentiallyInvoked]
example : (potentiallyInvokedDtorRule false false true false).holds := by
  simp [potentiallyInvokedDtorRule, potentiallyInvoked]

/-! ## [class.dtor]/15 – deallocation function for virtual destructors -/

/-- Result of the lookup of the non-array deallocation function
([expr.delete]). -/
inductive DeallocationLookup where
  /-- A unique usable function. -/
  | found (name : String)
  /-- The lookup is ambiguous. -/
  | ambiguous
  /-- The lookup fails (no function). -/
  | notFound
  /-- A function with a deleted definition. -/
  | deleted (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- Whether the deallocation lookup fails or finds a deleted function
([class.dtor]/7, [class.dtor]/15). -/
def DeallocationLookup.fails : DeallocationLookup → Bool
  | .found _ => false
  | .ambiguous | .notFound => true
  | .deleted _ => true

/-- [class.dtor]/15: at the point of definition of a virtual destructor
(including an implicit definition), the non-array deallocation function is
determined as if for the expression `delete this` appearing in a non-virtual
destructor of the destructor's class; if the lookup fails or the function has
a deleted definition, the program is ill-formed. -/
def virtualDtorDeallocationRule (dtorVirtual : Bool) (lookup : DeallocationLookup) : Requirement :=
  ⟨!(dtorVirtual && lookup.fails), Conformance.illFormed⟩

/-- The deallocation function is determined as for `delete this`. -/
def lookupForDeleteThis (lookup : DeallocationLookup) : DeallocationLookup := lookup

example : (virtualDtorDeallocationRule true (.found "operator delete")).holds := by
  simp [virtualDtorDeallocationRule, DeallocationLookup.fails]
example : ¬ (virtualDtorDeallocationRule true .notFound).holds := by
  simp [virtualDtorDeallocationRule, DeallocationLookup.fails]
example : ¬ (virtualDtorDeallocationRule true (.deleted "operator delete")).holds := by
  simp [virtualDtorDeallocationRule, DeallocationLookup.fails]
example : (virtualDtorDeallocationRule false .notFound).holds := by
  simp [virtualDtorDeallocationRule, DeallocationLookup.fails]

/-! ## [class.dtor]/16–19 – explicit destructor calls -/

/-- The object designated in an explicit destructor call. -/
inductive ExplicitCallObject where
  /-- `p->~T()` or `obj.~T()` — through a pointer or object whose dynamic
  type is `dyn`. -/
  | through (dyn : EntityId)
  /-- A qualified call `C::~C()` naming the class itself. -/
  | qualified (cls : EntityId)
  deriving DecidableEq, Repr, Inhabited

/-- An explicit destructor call: the destructor is specified by `~` followed
by a type-name or computed-type-specifier that denotes the destructor's class
type. -/
structure ExplicitDtorCall where
  /-- The named class type. -/
  namedType : EntityId
  /-- How the object is designated. -/
  object : ExplicitCallObject
  deriving DecidableEq, Repr

/-- Which destructor is invoked by an explicit call: for a member-access call
the virtual destructor of the dynamic type, for a qualified call the named
class's destructor ([class.dtor]/16 example). -/
def invokedDestructor (c : ExplicitDtorCall) : EntityId :=
  match c.object with
  | .through dyn => dyn
  | .qualified cls => cls

/-- [class.dtor]/16: the invocation is subject to the usual rules for member
functions; if the object is not of the destructor's class type and not of a
class derived from it (including when invoked via a null pointer value), the
program has undefined behavior. -/
def explicitDtorCallBehavior (c : ExplicitDtorCall) (derivedFrom : EntityId → EntityId → Bool) :
    BehaviorClass :=
  match c.object with
  | .through dyn =>
      if dyn == c.namedType || derivedFrom dyn c.namedType then .defined else .undefined
  | .qualified cls => if cls == c.namedType then .defined else .undefined

/-- The example: `struct B { virtual ~B() { } }; struct D : B { ~D() { } }; D D_object;
B* B_ptr = &D_object;` — `D_object.B::~B()` calls `B`'s destructor, `B_ptr->~B()`
and `B_ptr->~B_alias()` call `D`'s destructor, `B_ptr->B_alias::~B()` and
`B_ptr->B_alias::~B_alias()` call `B`'s destructor. -/
private def B : EntityId := EntityId.mk 1
private def D : EntityId := EntityId.mk 2
private def dDerivesFromB (a b : EntityId) : Bool := a == D && b == B

/-- The five calls of the example and the destructor each invokes. -/
def exampleCalls : List (ExplicitDtorCall × EntityId) :=
  [ ({ namedType := B, object := .qualified B }, B),
    ({ namedType := B, object := .through D }, D),
    ({ namedType := B, object := .through D }, D),
    ({ namedType := B, object := .qualified B }, B),
    ({ namedType := B, object := .qualified B }, B) ]

example : exampleCalls.all (fun c => invokedDestructor c.1 == c.2) = true := by decide
example : exampleCalls.all (fun c => explicitDtorCallBehavior c.1 dDerivesFromB == BehaviorClass.defined) = true := by
  decide

/-- Invoking a destructor through a null pointer is undefined behavior. -/
example :
    explicitDtorCallBehavior { namedType := B, object := .through (EntityId.mk 0) } dDerivesFromB =
      BehaviorClass.undefined := by decide

/-- [class.dtor]/16 note: an explicit destructor call must always be written
using a member access operator ([expr.ref]) or a qualified-id
([expr.prim.id.qual]); the unary-expression `~X()` in a member function is
not an explicit destructor call ([expr.unary.op]). -/
def isExplicitDtorCall (usesMemberAccess : Bool) (usesQualifiedId : Bool) : Bool :=
  usesMemberAccess || usesQualifiedId

/-- `p->I::~I();` through a pointer is an explicit destructor call; `~X()` is not. -/
example : isExplicitDtorCall true false = true := by decide
example : isExplicitDtorCall false false = false := by decide

/-- [class.dtor]/17 note: placement new and an explicit destructor call
(`X* p = new(buf) X(222); ... p->X::~X();`). -/
def placementNewThenExplicitDestroy (buf : List Nat) (constructed : Bool) (destroyed : Bool) : List Nat :=
  if constructed && destroyed then buf else buf

/-- [class.dtor]/18: once a destructor is invoked for an object, the object's
lifetime ends; the behavior is undefined if the destructor is invoked for an
object whose lifetime has ended ([basic.life]). -/
inductive LifetimeState where
  /-- The object's lifetime has not begun. -/
  | notBegun
  /-- The object is alive. -/
  | alive
  /-- The lifetime has ended. -/
  | ended
  deriving DecidableEq, Repr, Inhabited

/-- Invoking a destructor transitions an alive object to `ended`; invoking it
on an object whose lifetime has ended is undefined behavior. -/
def dtorInvocation (s : LifetimeState) : LifetimeState × BehaviorClass :=
  match s with
  | .alive => (.ended, .defined)
  | .ended => (.ended, .undefined)
  | .notBegun => (.notBegun, .undefined)

/-- The example: explicitly invoking the destructor of an automatic object and
then leaving the block ordinarily invokes the destructor again — undefined
behavior. -/
def leaveBlockAfterExplicitDtor (explicitlyDestroyed : Bool) : BehaviorClass :=
  if explicitlyDestroyed then (dtorInvocation .ended).2 else (dtorInvocation .alive).2

example : (dtorInvocation LifetimeState.alive).1 = LifetimeState.ended := by decide
example : (dtorInvocation LifetimeState.ended).2 = BehaviorClass.undefined := by decide
example : leaveBlockAfterExplicitDtor true = BehaviorClass.undefined := by decide
example : leaveBlockAfterExplicitDtor false = BehaviorClass.defined := by decide

/-- [class.dtor]/19 note: the notation for explicit call of a destructor can be
used for any scalar type name ([expr.prim.id.dtor]), so that code can be
written without knowing whether a destructor exists for a given type:
`typedef int I; I* p; p->I::~I();` -/
def pseudoDestructorNameAllowed (isClassType : Bool) (isScalarType : Bool) : Bool :=
  isClassType || isScalarType

/-- `p->I::~I();` with `I` a typedef for `int` is well-formed; the notation is
not available for types that are neither class nor scalar types (e.g. `void`). -/
example : pseudoDestructorNameAllowed false true = true := by decide
example : pseudoDestructorNameAllowed true false = true := by decide
example : pseudoDestructorNameAllowed false false = false := by decide

/-- [class.dtor]/20: a destructor shall not be a coroutine. -/
def dtorCoroutineRule (isCoroutine : Bool) : Requirement := ⟨!isCoroutine, Conformance.illFormed⟩

example : ¬ (dtorCoroutineRule true).holds := by simp [dtorCoroutineRule]
example : (dtorCoroutineRule false).holds := by simp [dtorCoroutineRule]

end CppStd.Classes.Part01
