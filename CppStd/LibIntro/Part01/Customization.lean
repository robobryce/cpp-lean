import CppStd.Core
import CppStd.LibIntro.Part01.Conventions

/-!
# [customization.point.object], [alg.func.obj], [functions.within.classes],
# [objects.within.classes], [freestanding.item]

Draft: `source/lib-intro.tex`.
-/

namespace CppStd.LibIntro.Part01

/-! ## [customization.point.object] -/

/-- [customization.point.object]/1: a *customization point object* is a
function object ([function.objects]) with a literal class type that
interacts with program-defined types while enforcing semantic requirements on
that interaction. -/
structure CustomizationPointObject where
  /-- The type `T` of the object. -/
  ty : QualType
  /-- `T` is a literal class type. -/
  isLiteralClass : ty.ty.isClass = true
  /-- Program-defined types the object interacts with. -/
  programTypes : List QualType
  /-- The semantic requirements enforced on the interaction, as predicates on
  the argument types of a call. -/
  requirements : List (List QualType → Prop)

instance : Inhabited CustomizationPointObject :=
  ⟨.unqual (.class_ default), rfl, [], []⟩

/-- The four ref-qualified forms of `T` that must be invocable
([customization.point.object]/4). -/
inductive CpoRefForm where
  /-- `T&`. -/
  | lvalue : CpoRefForm
  /-- `const T&`. -/
  | constLvalue : CpoRefForm
  /-- `T`. -/
  | rvalue : CpoRefForm
  /-- `const T`. -/
  | constRvalue : CpoRefForm
  deriving Repr, DecidableEq, Inhabited

/-- The ref-qualifier and cv-qualifiers of a form. -/
def CpoRefForm.form : CpoRefForm → RefKind × CV
  | .lvalue => (.lvalue, CV.none)
  | .constLvalue => (.lvalue, CV.c)
  | .rvalue => (.rvalue, CV.none)
  | .constRvalue => (.rvalue, CV.c)

/-- The four forms are pairwise distinct. -/
theorem CpoRefForm.form_inj {a b : CpoRefForm} (h : a.form = b.form) : a = b := by
  cases a <;> cases b <;> simp only [CpoRefForm.form, Prod.mk.injEq] at h
  all_goals first
    | rfl
    | exact absurd h.2 (by decide)
    | exact absurd h.1 (by decide)

/-- The cv-unqualified type of every form is `T`. -/
theorem CpoRefForm.removeCV_typed (T : QualType) (f : CpoRefForm) :
    ((QualType.mk f.form.2 T.ty).removeCV).ty = T.ty := rfl

/-- [customization.point.object]/2: requirements on the type `T` of a
customization point object, ignoring cv-qualifiers. -/
structure CpoTypeRequirements (T : QualType) where
  /-- `T` models `semiregular` ([concepts.object]). -/
  modelsSemiregular : Prop
  /-- `T` is a structural type ([temp.param]). -/
  structural : Prop
  /-- `T` is a trivially copyable type ([class.prop]). -/
  triviallyCopyable : Prop
  /-- Every constructor of `T` has a non-throwing exception specification
  ([except.spec]). -/
  constructorsNothrow : Prop

/-- A constructor with its exception specification. -/
structure CtorSpec where
  /-- Whether the constructor is `noexcept`. -/
  isNoexcept : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [customization.point.object]/2: all constructors have non-throwing
exception specifications. -/
def allConstructorsNothrow (ctors : List CtorSpec) : Bool :=
  ctors.all (·.isNoexcept)

#guard allConstructorsNothrow [{ isNoexcept := true }, { isNoexcept := true }]
#guard !allConstructorsNothrow [{ isNoexcept := true }, { isNoexcept := false }]

/-- A constructor that is not `noexcept` fails the requirement. -/
theorem not_allConstructorsNothrow_of_not_nothrow (c : CtorSpec) (cs : List CtorSpec)
    (h : c.isNoexcept = false) : ¬ allConstructorsNothrow (c :: cs) = true := by
  simp [allConstructorsNothrow, h]

/-- [customization.point.object]/3: all instances of a customization point
object type are equal ([concepts.equality]) and invoking different instances
on the same arguments has equivalent effects. -/
structure CpoInstances (T Args Effect : Type) where
  /-- Equality on `T`. -/
  eq : T → T → Bool
  /-- The effects of a call. -/
  invoke : T → Args → Effect
  /-- All instances are equal. -/
  allEqual : ∀ a b : T, eq a b = true
  /-- The effects of invoking different instances on the same arguments are
  equivalent. -/
  effectsEquivalent : ∀ (a b : T) (args : Args), invoke a args = invoke b args

/-- [customization.point.object]/4: `T` models `invocable<T&, Args...>`,
`invocable<const T&, Args...>`, `invocable<T, Args...>` and
`invocable<const T, Args...>` ([concept.invocable]) when the types in
`Args...` meet the requirements; otherwise `T` has no function call operator
that participates in overload resolution. -/
structure CpoInvocability (T : QualType) (Args : Type) where
  /-- Whether the argument types meet the customization point object's
  requirements. -/
  argsMeet : Args → Prop
  /-- Whether `T` is invocable in the given form with the arguments. -/
  invocable : CpoRefForm → Args → Prop
  /-- Some call operator of `T` participates in overload resolution for the
  arguments. -/
  participates : Args → Prop
  /-- When the requirements are met, `T` is invocable in every form. -/
  invocable_when_meet : ∀ args : Args, argsMeet args → ∀ f : CpoRefForm, invocable f args
  /-- When they are not met, no call operator participates. -/
  not_participates_when_not_meet : ∀ args : Args, ¬ argsMeet args → ¬ participates args

/-- Being invocable requires a participating call operator, so a type that
meets [customization.point.object]/4 is invocable exactly when the
requirements are met. -/
theorem CpoInvocability.not_invocable_of_not_meet {T : QualType} {Args : Type}
    (C : CpoInvocability T Args) (inv : ∀ f : CpoRefForm, ∀ args : Args, C.invocable f args → C.participates args)
    (args : Args) (h : ¬ C.argsMeet args) (f : CpoRefForm) : ¬ C.invocable f args :=
  fun hi => C.not_participates_when_not_meet args h (inv f args hi)

/-- [customization.point.object]/5: the expressions whose effects are
equivalent to `o(args...)` for a copy `p` of `o`. -/
inductive CpoExpression where
  /-- `p(args...)`. -/
  | p : CpoExpression
  /-- `as_const(p)(args...)`. -/
  | as_const_p : CpoExpression
  /-- `std::move(p)(args...)`. -/
  | move_p : CpoExpression
  /-- `std::move(as_const(p))(args...)`. -/
  | move_as_const_p : CpoExpression
  deriving Repr, DecidableEq, Inhabited

/-- The four expressions of [customization.point.object]/5. -/
def cpoExpressions : List CpoExpression :=
  [.p, .as_const_p, .move_p, .move_as_const_p]

/-- There are exactly four of them, and they are distinct. -/
theorem cpoExpressions_length_nodup : cpoExpressions.length = 4 ∧ cpoExpressions.Nodup := by
  constructor <;> decide

/-- Every expression of the clause is one of the four listed. -/
theorem cpoExpressions_complete (e : CpoExpression) : e ∈ cpoExpressions := by
  cases e <;> decide

/-- [customization.point.object]/5: for a customization point object `o` and
`p` initialized as if by `auto p = o;`, each of the four expressions has
effects equivalent to `o(args...)`. -/
structure CpoCopies (T Args Effect : Type) where
  /-- The copy `auto p = o`. -/
  copy : T → T
  /-- The effects of invoking an object on arguments. -/
  invoke : T → Args → Effect
  /-- The expression applied to the copy `p` of `o`. -/
  effects : CpoExpression → T → Args → Effect
  /-- Every expression on the copy has the effects of `o(args...)`. -/
  equivalent : ∀ (e : CpoExpression) (o : T) (args : Args), effects e (copy o) args = invoke o args

/-- In particular `p(args...)` has the effects of `o(args...)`. -/
theorem CpoCopies.p_equivalent {T Args Effect : Type} (C : CpoCopies T Args Effect) (o : T) (args : Args) :
    C.effects .p (C.copy o) args = C.invoke o args := C.equivalent .p o args

/-- In particular `std::move(as_const(p))(args...)` has the effects of `o(args...)`. -/
theorem CpoCopies.move_as_const_p_equivalent {T Args Effect : Type} (C : CpoCopies T Args Effect) (o : T) (args : Args) :
    C.effects .move_as_const_p (C.copy o) args = C.invoke o args := C.equivalent .move_as_const_p o args

/-! ## [alg.func.obj]: algorithm function objects -/

/-- [alg.func.obj]/1: an *algorithm function object* is a customization point
object specified as one or more overloaded function templates; the name of
these function templates designates the object. -/
structure AlgorithmFunctionObject extends CustomizationPointObject where
  /-- The corresponding set of overloaded function templates. -/
  overloads : List String
  /-- The name that designates the object. -/
  name : String

/-- The overload set `S` of an algorithm function object. -/
abbrev AlgorithmFunctionObject.S (o : AlgorithmFunctionObject) : List String := o.overloads

/-- A call expression and what it denotes. -/
structure CallExpr where
  /-- The name looked up. -/
  callee : String
  /-- The arguments. -/
  args : List String
  deriving Repr, DecidableEq, Inhabited

/-- Two expressions are *expression-equivalent* ([defns.expression]) when
they have the same type, value category and effects. -/
def ExpressionEquivalent (e f : CallExpr → Prop) : Prop := e = f

/-- [alg.func.obj]/2: `o(args...)` is expression-equivalent to `s(args...)`,
where the result of name lookup for `s` is the overload set `S`. -/
def AlgorithmFunctionObject.callEquivalent (o : AlgorithmFunctionObject)
    (resolve : String → List String) (args : List String) : Prop :=
  ExpressionEquivalent (fun c => c.callee = o.name && c.args = args)
    (fun c => resolve c.callee = o.S ∧ c.args = args ∧ c.callee ∈ o.S)

/-- [alg.func.obj]/2 note: a declaration in some namespace. -/
structure Declaration where
  /-- The namespace, outermost first. -/
  ns : List String
  /-- The name. -/
  name : String
  /-- Whether it is an algorithm function object. -/
  isCpo : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Unqualified name lookup finds the visible declarations of a name. -/
def unqualifiedLookup (visible : Declaration → Bool) (name : String) (decls : List Declaration) :
    List Declaration :=
  decls.filter fun d => visible d && d.name == name

/-- Argument-dependent name lookup is inhibited when unqualified lookup of the
*postfix-expression* finds an algorithm function object
([alg.func.obj]/2 note). -/
def adlInhibited (found : List Declaration) : Bool := found.any (·.isCpo)

/-- The declarations of the example of [alg.func.obj]/2. -/
def exampleDeclarations : List Declaration :=
  [ { ns := ["std"], name := "find", isCpo := false },
    { ns := ["std", "ranges"], name := "find", isCpo := true },
    { ns := ["std", "ranges"], name := "begin", isCpo := true },
    { ns := ["std", "ranges"], name := "end", isCpo := true }]

/-- `using namespace std::ranges;` makes `std::ranges::find` visible for
unqualified lookup; `std::find` is not visible. -/
def exampleVisible (d : Declaration) : Bool := d.ns ≠ ["std"]

/-- In the example, unqualified lookup of `find` yields `std::ranges::find`
only. -/
theorem example_lookup_find :
    (unqualifiedLookup exampleVisible "find" exampleDeclarations).map (·.ns) = [["std", "ranges"]] := by
  decide

/-- Hence the call at `#1` invokes `std::ranges::find`, not `std::find`. -/
theorem example_find_is_ranges (d : Declaration)
    (h : d ∈ unqualifiedLookup exampleVisible "find" exampleDeclarations) : d.ns = ["std", "ranges"] := by
  have hns : d.ns ∈ (unqualifiedLookup exampleVisible "find" exampleDeclarations).map (·.ns) :=
    List.mem_map_of_mem h
  rw [example_lookup_find] at hns
  simp only [List.mem_singleton] at hns
  exact hns

/-- Argument-dependent lookup is inhibited, so `std::find` cannot be found
through the arguments either. -/
theorem example_adlInhibited :
    adlInhibited (unqualifiedLookup exampleVisible "find" exampleDeclarations) = true := by
  decide

/-! ## [functions.within.classes]: functions within classes -/

/-- [functions.within.classes]/1: the member functions that are not described
when they have the same apparent semantics as those that can be generated by
default ([class.copy.ctor], [class.copy.assign], [class.dtor]). -/
inductive DefaultedMember where
  /-- Copy constructor. -/
  | copyCtor : DefaultedMember
  /-- Move constructor. -/
  | moveCtor : DefaultedMember
  /-- Copy assignment operator. -/
  | copyAssign : DefaultedMember
  /-- Move assignment operator. -/
  | moveAssign : DefaultedMember
  /-- Non-virtual destructor. -/
  | dtor : DefaultedMember
  /-- Virtual destructor that can be generated by default. -/
  | virtualDtor : DefaultedMember
  deriving Repr, DecidableEq, Inhabited

/-- [functions.within.classes]/1: it is unspecified whether the implementation
provides explicit definitions for such member function signatures. -/
def explicitlyDefined (m : DefaultedMember) : BehaviorClass := .unspecified

/-- Such members are not described in the library clauses. -/
def isDescribed (m : DefaultedMember) : Bool := false

/-! ## [objects.within.classes]: private members -/

/-- [objects.within.classes]/1: the representation of a class is not
specified; an implementation may define static or non-static members as
needed to implement the semantics of the specified member functions. -/
structure ClassImplementation where
  /-- Private static data members, each with a type. -/
  staticMembers : List QualType
  /-- Private non-static data members, each with a type. -/
  nonStaticMembers : List QualType
  deriving Inhabited

/-- [objects.within.classes]/2: a representative declaration of a private
member, followed by a comment ending in "exposition only". -/
structure RepresentativeMember where
  /-- The declaration, e.g. `streambuf* sb;`. -/
  declaration : String
  /-- Its comment ends with `exposition only`. -/
  comment : String
  /-- The comment marks it as exposition only. -/
  isExpo : isExpositionOnly comment = true
  deriving Repr

/-- Example of [objects.within.classes]/2: `streambuf* sb;  // exposition only`. -/
def streambufMember : RepresentativeMember :=
  { declaration := "streambuf* sb;", comment := "  // exposition only", isExpo := by decide }

/-- A technique for implementing a class: what is observable of an object for
each input. -/
structure Technique (Input Output : Type) where
  /-- The observable behavior. -/
  observable : Input → Output
  deriving Inhabited

/-- [objects.within.classes]/3: an implementation may use any technique that
provides observable behavior equivalent to the specification's. -/
def EquivalentObservable (impl spec : Technique Input Output) : Prop :=
  ∀ input, impl.observable input = spec.observable input

/-- Equivalence of observable behavior is reflexive and transitive. -/
theorem EquivalentObservable.refl (t : Technique Input Output) : EquivalentObservable t t := fun _ => rfl

theorem EquivalentObservable.trans {a b c : Technique Input Output} (hab : EquivalentObservable a b)
    (hbc : EquivalentObservable b c) : EquivalentObservable a c := fun i => hab i ▸ hbc i

/-! ## [freestanding.item]: freestanding items -/

/-- [freestanding.item]/1: the kinds of items: a declaration, an entity, or a
macro. -/
inductive ItemKind where
  /-- A declaration. -/
  | declaration : ItemKind
  /-- An entity. -/
  | entity : ItemKind
  /-- A macro. -/
  | macro : ItemKind
  deriving Repr, DecidableEq, Inhabited

/-- [freestanding.item]/1: a *freestanding item* is a declaration, entity or
macro that is required to be present in a freestanding implementation and a
hosted implementation. -/
structure FreestandingItem where
  /-- The kind of item. -/
  kind : ItemKind
  /-- Its name. -/
  name : String
  /-- Required to be present in a freestanding implementation. -/
  presentFreestanding : Prop
  /-- Required to be present in a hosted implementation. -/
  presentHosted : Prop
  deriving Repr, Inhabited

/-- [freestanding.item]/2: unless otherwise specified, the requirements on
freestanding items in a freestanding implementation are the same as for a
hosted implementation, except that not all members are required to be
present. -/
structure FreestandingItemRequirements where
  /-- The members required in a hosted implementation. -/
  hostedMembers : List String
  /-- The members required in a freestanding implementation: a subset. -/
  freestandingMembers : List String
  /-- Not all members are required to be present. -/
  subset : freestandingMembers ⊆ hostedMembers
  /-- Unless otherwise specified, the requirements on each present member are
  the same. -/
  otherwiseSpecified : String → Bool
  sameRequirements : ∀ m ∈ freestandingMembers, ¬ otherwiseSpecified m

/-- The comment that follows a declaration in a synopsis. -/
inductive ItemTag where
  /-- No comment. -/
  | none : ItemTag
  /-- Followed by a comment that includes *freestanding*. -/
  | freestanding : ItemTag
  /-- Followed by a comment that includes *freestanding-deleted*. -/
  | freestandingDeleted : ItemTag
  /-- Followed by a comment that includes *hosted*. -/
  | hosted : ItemTag
  deriving Repr, DecidableEq, Inhabited

/-- The comment at the beginning of a header synopsis. -/
inductive HeaderTag where
  /-- No such comment. -/
  | none : HeaderTag
  /-- The synopsis begins with *all freestanding*. -/
  | allFreestanding : HeaderTag
  /-- The synopsis begins with *mostly freestanding*. -/
  | mostlyFreestanding : HeaderTag
  deriving Repr, DecidableEq, Inhabited

/-- [freestanding.item]/4: a declaration in a synopsis is a freestanding item
if it is followed by *freestanding*, by *freestanding-deleted*, or the header
synopsis begins with *freestanding* and the declaration is not followed by
*hosted*. -/
def declIsFreestandingItem (headerTag : HeaderTag) (tag : ItemTag) : Bool :=
  tag == .freestanding || tag == .freestandingDeleted ||
    (headerTag == .allFreestanding && tag != .hosted)

#guard declIsFreestandingItem .none .freestanding
#guard declIsFreestandingItem .none .freestandingDeleted
#guard declIsFreestandingItem .allFreestanding .none
#guard !declIsFreestandingItem .allFreestanding .hosted
#guard !declIsFreestandingItem .none .none
#guard !declIsFreestandingItem .mostlyFreestanding .none

/-- Declarations followed by *hosted* in freestanding headers are not
freestanding items, so their names may be looked up differently in hosted
and freestanding implementations. -/
theorem declIsFreestandingItem_hosted (headerTag : HeaderTag) :
    declIsFreestandingItem headerTag .hosted = false := by
  cases headerTag <;> decide

/-- [freestanding.item]/3: a function or function template declaration
followed by *freestanding-deleted* is *freestanding deleted*. -/
structure FreestandingDeletedFunction where
  /-- The function's name. -/
  name : String
  /-- Its declaration is followed by *freestanding-deleted*. -/
  tag : ItemTag := .freestandingDeleted
  deriving Repr, Inhabited

/-- Example of [freestanding.item]/3: `double abs(double j);  // freestanding-deleted`. -/
def absFreestandingDeleted : FreestandingDeletedFunction := { name := "abs" }

/-- [freestanding.item]/3: on freestanding implementations it is
implementation-defined whether each entity introduced by a freestanding
deleted function is a deleted function or has the requirements of a hosted
implementation. -/
inductive FreestandingDeletedBehavior where
  /-- The entity is a deleted function ([dcl.fct.def.delete]). -/
  | deletedFunction : FreestandingDeletedBehavior
  /-- The requirements are the same as for a hosted implementation. -/
  | hostedRequirements : FreestandingDeletedBehavior
  deriving Repr, DecidableEq, Inhabited

/-- The implementation-defined choice of a freestanding implementation. -/
structure FreestandingImplementationChoices where
  /-- Whether the implementation is hosted or freestanding
  ([intro.compliance]). -/
  kind : ImplementationKind
  /-- For each freestanding deleted function, the behavior on this
  implementation. -/
  freestandingDeleted : FreestandingDeletedFunction → FreestandingDeletedBehavior
  deriving Inhabited

/-- [freestanding.item]/5: how an entity or deduction guide relates to the
freestanding item it belongs to. -/
inductive EntityOrigin where
  /-- Introduced by a declaration. -/
  | introducedByDeclaration : EntityOrigin
  /-- A member of an item other than a namespace. -/
  | member : EntityOrigin
  /-- An enumerator of an item. -/
  | enumerator : EntityOrigin
  /-- A deduction guide of an item. -/
  | deductionGuide : EntityOrigin
  /-- An enclosing namespace of an item. -/
  | enclosingNamespace : EntityOrigin
  /-- A friend of an item. -/
  | friend : EntityOrigin
  /-- Denoted by a type alias that is an item. -/
  | typeAlias : EntityOrigin
  /-- Denoted by an alias template that is an item. -/
  | aliasTemplate : EntityOrigin
  deriving Repr, DecidableEq, Inhabited

/-- [freestanding.item]/5: an entity or deduction guide is a freestanding item
if its introducing declaration is not followed by *hosted* and it is related to
a freestanding item in one of the listed ways. -/
def entityIsFreestandingItem (introTag : ItemTag) (relatedItemIsFreestanding : EntityOrigin → Bool) : Bool :=
  introTag != .hosted && relatedItemIsFreestanding .introducedByDeclaration

/-- An entity whose introducing declaration is followed by *hosted* is not a
freestanding item. -/
theorem entityIsFreestandingItem_hosted (rel : EntityOrigin → Bool) :
    entityIsFreestandingItem .hosted rel = false := by simp [entityIsFreestandingItem]

/-- Example of [freestanding.item]/5: an enumerator of an enumeration
introduced by a freestanding declaration. -/
def enumeratorOfFreestandingEnum : EntityOrigin → Bool
  | .introducedByDeclaration => true
  | .enumerator => true
  | _ => false

#guard entityIsFreestandingItem .none enumeratorOfFreestandingEnum
#guard !entityIsFreestandingItem .hosted enumeratorOfFreestandingEnum

/-- [freestanding.item]/6: a macro defined in a header synopsis is a
freestanding item if the definition is followed by *freestanding*, or the
synopsis begins with *freestanding* and the definition is not followed by
*hosted*. -/
def macroIsFreestandingItem (headerTag : HeaderTag) (defTag : ItemTag) : Bool :=
  defTag == .freestanding || (headerTag == .allFreestanding && defTag != .hosted)

#guard macroIsFreestandingItem .none .freestanding
#guard !macroIsFreestandingItem .allFreestanding .hosted

/-- The macros and declarations of a header synopsis follow the same rule. -/
theorem macroIsFreestandingItem_eq_decl (headerTag : HeaderTag) (tag : ItemTag) :
    macroIsFreestandingItem headerTag tag = declIsFreestandingItem headerTag tag ∨ tag = .freestandingDeleted := by
  cases headerTag <;> cases tag <;> decide

/-- Example of [freestanding.item]/6: `#define NULL ...  // freestanding`. -/
def nullMacroFreestanding : Bool := macroIsFreestandingItem .none .freestanding

/-- A declaration in a synopsis with its comment. -/
structure SynopsisEntry where
  /-- The declaration. -/
  declaration : String
  /-- The comment following it. -/
  tag : ItemTag
  deriving Repr, DecidableEq, Inhabited

/-- [freestanding.item]/7 note: the exposition conventions. A synopsis
beginning with *all freestanding* contains no hosted items and no
freestanding-deleted functions; one beginning with *mostly freestanding*
contains at least one; a class or class template followed by *partly
freestanding* contains at least one. -/
def synopsisConsistent (headerTag : HeaderTag) (entries : List SynopsisEntry) : Prop :=
  match headerTag with
  | .allFreestanding => ∀ e ∈ entries, e.tag != .hosted && e.tag != .freestandingDeleted
  | .mostlyFreestanding => ∃ e ∈ entries, e.tag == .hosted || e.tag == .freestandingDeleted
  | .none => True

/-- An *all freestanding* header: every declaration is a freestanding item. -/
theorem allFreestanding_items (entries : List SynopsisEntry)
    (h : synopsisConsistent .allFreestanding entries) :
    ∀ e ∈ entries, declIsFreestandingItem .allFreestanding e.tag = true := by
  intro e he
  have hne := h e he
  cases ht : e.tag with
  | hosted => rw [ht] at hne; simp at hne
  | none => simp [declIsFreestandingItem]
  | freestanding => simp [declIsFreestandingItem]
  | freestandingDeleted => rw [ht] at hne; simp at hne

/-- A *mostly freestanding* header contains at least one hosted item or
freestanding-deleted function. -/
theorem mostlyFreestanding_exists (entries : List SynopsisEntry)
    (h : synopsisConsistent .mostlyFreestanding entries) :
    ∃ e ∈ entries, e.tag == .hosted || e.tag == .freestandingDeleted := h

/-- [compliance]/4: for each header of Table [headers.cpp.fs], a freestanding
implementation provides at least the freestanding items declared in it. -/
def providesAtLeastFreestandingItems (provided : List String) (declared : List (String × ItemTag)) : Prop :=
  ∀ d ∈ declared, declIsFreestandingItem .allFreestanding d.2 = true → d.1 ∈ provided

end CppStd.LibIntro.Part01
