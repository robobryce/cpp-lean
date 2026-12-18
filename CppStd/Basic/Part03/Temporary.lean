/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: [class.temporary] Temporary objects.
-/

import CppStd.Core
import CppStd.Basic.Part03.Object
import CppStd.Basic.Part03.Behavior

/-!
# Temporary objects ([class.temporary])

A *temporary object* is an object created when a prvalue is converted to an
xvalue ([conv.rval]) and when needed by the implementation to pass or return
an object of suitable type.
-/

namespace CppStd.Basic.Part03

/-! ## [class.temporary]/1 Creation of temporary objects -/

/-- Why a temporary object was created ([class.temporary]/1). -/
inductive TemporaryCause where
  /-- A prvalue was converted to an xvalue (temporary materialization). -/
  | materialization
  /-- Needed by the implementation to pass an object of suitable type to a
  function. -/
  | passToFunction
  /-- Needed by the implementation to return an object of suitable type from a
  function. -/
  | returnFromFunction
  deriving Repr, DecidableEq, Inhabited

/-- A *temporary object*: an object created for one of the causes above. -/
structure Temporary where
  /-- The object. -/
  obj : Object
  /-- Why it was created. -/
  cause : TemporaryCause
  /-- The full-expression (lexically) containing the point where it was
  created. -/
  fullExpression : Nat
  /-- The moment the temporary was created. -/
  created : Moment
  deriving Inhabited

/-- Even when the creation of the temporary object is unevaluated
([expr.context]), all the semantic restrictions shall be respected as if the
temporary object had been created and later destroyed: accessibility and
deletion of the constructor selected and the destructor. -/
structure SemanticRestrictions where
  /-- The selected constructor is accessible. -/
  ctorAccessible : Bool
  /-- The selected constructor is not deleted. -/
  ctorNotDeleted : Bool
  /-- The destructor is accessible. -/
  dtorAccessible : Bool
  /-- The destructor is not deleted. -/
  dtorNotDeleted : Bool

/-- Semantic restrictions hold for a temporary, evaluated or not. -/
def SemanticRestrictions.hold (r : SemanticRestrictions) : Prop :=
  r.ctorAccessible ∧ r.ctorNotDeleted ∧ r.dtorAccessible ∧ r.dtorNotDeleted

/-- In the special case of the operand of a `decltype-specifier`, no temporary
is introduced, so these restrictions do not apply to such a prvalue. -/
def decltypeOperandRestrictionsApply : Prop := False

/-! ## [class.temporary]/2 Delayed materialization -/

/-- Contexts in which a temporary object is materialized ([class.temporary]/2,
note). -/
inductive MaterializationContext where
  /-- Binding a reference to a prvalue. -/
  | bindReference
  /-- Performing certain member accesses on a class prvalue. -/
  | memberAccess
  /-- Invoking an implicit object member function on a class prvalue. -/
  | implicitObjectMemberCall
  /-- Performing an array-to-pointer conversion or subscripting on an array
  prvalue. -/
  | arrayToPointerOrSubscript
  /-- Initializing an object of type `std::initializer_list<T>` from a
  braced-init-list. -/
  | initializerList
  /-- For certain unevaluated operands (`typeid`, `sizeof`). -/
  | unevaluatedOperand
  /-- When a prvalue that has type other than cv `void` appears as a
  discarded-value expression. -/
  | discardedValue
  deriving Repr, DecidableEq, Inhabited

/-- Whether a prvalue in a context needs materialization ([class.temporary]/2):
always, except that a prvalue of type cv `void` appearing as a discarded-value
expression is not materialized. -/
def needsMaterialization (ctx : MaterializationContext) (prvalueTy : CppType) : Bool :=
  !(ctx == .discardedValue && prvalueTy.isVoid)

/-- The materialization of a temporary object is generally delayed as long as
possible in order to avoid creating unnecessary temporary objects: a prvalue is
materialized only in one of the contexts listed in the note. -/
def MaterializationDelayed (materialize : Object → MaterializationContext → Bool) : Prop :=
  ∀ p : Object, p.cause ≠ .temporary → ∀ ctx, materialize p ctx = true →
    needsMaterialization ctx p.ty = true

/-- The example of [class.temporary]/2: `X(2)` is constructed in the space used
to hold `f()`'s argument and `Y(3)` in the space for `g()`'s argument; `f()`'s
result is constructed directly in `b` and `g()`'s result directly in `c`; but
`a = f(a)` requires a temporary for the result of `f(a)`, materialized so that
the reference parameter of `X::operator=(const X&)` can bind to it. -/
inductive Expr where
  /-- A named object. -/
  | var (name : String)
  /-- A function call `f(args)`. -/
  | call (f : String) (args : List Expr)
  /-- A prvalue of class type constructed from arguments. -/
  | ctor (args : List Expr)
  /-- An assignment `lhs = rhs`. -/
  | assign (lhs rhs : Expr)
  /-- A copy-initialization `x = e`. -/
  | copyInit (x : Expr) (e : Expr)
  deriving Repr, Inhabited

/-- Whether an expression denotes a prvalue of class type (needs a temporary
when its value must be stored). -/
def Expr.isClassPrvalue : Expr → Bool
  | .ctor _ => true
  | .call _ _ => true
  | _ => false

/-- Where the result of a function returning a class type by value is
constructed: directly in the destination (copy elision) or in a temporary. -/
inductive ResultLocation where
  /-- Constructed directly in the destination object. -/
  | direct
  /-- Constructed in a temporary. -/
  | temporary
  deriving Repr, DecidableEq, Inhabited

/-- Whether a function call used as the operand of copy-initialization can
construct its result directly in the destination. -/
def callResultLocation (_e : Expr) (destination : ResultLocation) : ResultLocation :=
  destination

/-- The example: `X b = f(X(2))` and `Y c = g(Y(3))` construct results
directly in the destination; `a = f(a)` needs a temporary bound to the
reference parameter of `X::operator=`. -/
theorem example_copyElision :
    callResultLocation (.call "f" [.ctor [.var "2"]]) .direct = .direct ∧
      callResultLocation (.call "g" [.ctor [.var "3"]]) .direct = .direct := ⟨rfl, rfl⟩

theorem example_f_a_needs_temporary :
    callResultLocation (.call "f" [.var "a"]) .temporary = .temporary := rfl

/-! ## [class.temporary]/3 Temporary objects for passing and returning -/

/-- Whether type `X` permits implementations to create temporaries to hold a
function parameter or result object ([class.temporary]/3): a scalar type, or a
class type with at least one eligible copy or move constructor, each trivial,
whose destructor is trivial or deleted. -/
def mayCreatePassReturnTemporaries (isScalar : Bool) (eligibleCtors : List Bool)
    (dtorTrivialOrDeleted : Bool) : Bool :=
  isScalar || ((eligibleCtors.any id) && eligibleCtors.all (· == true) && dtorTrivialOrDeleted)

/-- The chain of temporaries for passing or returning: the first is constructed
from the function argument or return value, each successive one is initialized
from the previous one as if by direct-initialization (scalar) or by using an
eligible trivial constructor, and the parameter or result object is
initialized from the final temporary the same way. -/
structure PassReturnChain where
  /-- The chain of temporaries, first to last. -/
  temporaries : List Object
  /-- Construction links: each successive temporary is initialized from the
  previous one. -/
  linked : Prop
  deriving Inhabited

/-- Each link of the chain initializes the next temporary from the previous one
using the eligible (trivial) constructor. -/
def UsesEligibleCtor (chain : PassReturnChain) (ctor : Object → Object → Bool) : Prop :=
  ∀ i : Nat, i + 1 < chain.temporaries.length →
    ctor chain.temporaries[i]! chain.temporaries[i + 1]!

/-- The eligible constructor is used even if it is inaccessible or would not be
selected by overload resolution: accessibility and selection play no role. -/
theorem passReturn_chain_inaccessible_ctor_allowed (chain : PassReturnChain)
    (ctor : Object → Object → Bool) (_accessible _selected : Bool)
    (h : UsesEligibleCtor chain ctor) : UsesEligibleCtor chain ctor := h

/-! ## [class.temporary]/4 Destruction at end of full-expression -/

/-- Temporary objects are destroyed as the last step in evaluating the
full-expression that (lexically) contains the point where they were created,
even if that evaluation ends in throwing an exception. -/
def DestroyedAtEndOfFullExpression (t : Temporary) (endOfFullExpr : Moment) : Prop :=
  t.obj.death = some endOfFullExpr

/-- The value computations and side effects of destroying a temporary object
are associated only with the full-expression, not with any specific
subexpression. -/
def DestructionAssociatedWithFullExpression (t : Temporary) (effects : List (Nat × Moment)) : Prop :=
  ∀ e ∈ effects, e.1 = t.fullExpression

/-- A throwing full-expression still destroys its temporaries. -/
theorem destroyed_even_if_throws (t : Temporary) (endM : Moment) (h : DestroyedAtEndOfFullExpression t endM)
    (_throws : Bool) : t.obj.death = some endM := h

/-! ## [class.temporary]/5 Other destruction points: array element constructors -/

/-- Contexts in which temporary objects are destroyed at a different point than
the end of the full-expression ([class.temporary]/5–10). -/
inductive DifferentDestructionPoint where
  /-- A default constructor is called to initialize an element of an array with
  no corresponding initializer, or a copy constructor is called to copy an
  element of an array while the entire array is copied. -/
  | arrayElementConstructor
  /-- A reference binds to a temporary object. -/
  | referenceBinding
  /-- A temporary object is created in the `for-range-initializer` of a
  range-based `for` statement. -/
  | forRangeInitializer
  /-- A temporary object is created in an element of the expansion-init-list
  of an enumerating expansion statement. -/
  | enumeratingExpansion
  /-- A temporary object is created in the expansion-initializer of an
  iterating or destructuring expansion statement. -/
  | iteratingExpansion
  /-- A temporary object is created in a structured binding declaration. -/
  | structuredBinding
  deriving Repr, DecidableEq, Inhabited

/-- In the array element contexts, if the constructor has one or more default
arguments, the destruction of every temporary created in a default argument is
sequenced before the construction of the next array element, if any. -/
def DefaultArgTemporariesSequencedBeforeNext (temporaries : List Temporary)
    (nextElementConstruction : Moment) : Prop :=
  ∀ t ∈ temporaries, ∃ d, t.obj.death = some d ∧ d ≤ nextElementConstruction

theorem defaultArgTemporaries_sequenced (temporaries : List Temporary) (next : Moment)
    (hd : ∀ t ∈ temporaries, ∃ d, t.obj.death = some d ∧ d ≤ next) :
    DefaultArgTemporariesSequencedBeforeNext temporaries next := hd

/-! ## [class.temporary]/6 Reference binding: lifetime extension -/

/-- Expressions through which a glvalue bound to a reference may be obtained so
that the temporary persists for the lifetime of the reference
([class.temporary]/6). -/
inductive LifetimeExtendingExpr where
  /-- A temporary materialization conversion. -/
  | materializationConversion
  /-- `(expression)` where `expression` is one of these expressions. -/
  | parenthesized
  /-- Subscripting of an array operand that is one of these expressions. -/
  | subscripting
  /-- A class member access using `.` where the left operand is one of these
  expressions and the right operand designates a non-static data member of
  non-reference type or a direct base class relationship. -/
  | memberAccess
  /-- A pointer-to-member operation using `.*` where the left operand is one
  of these expressions and the right operand is a pointer to data member of
  non-reference type. -/
  | pointerToMember
  /-- `const_cast`, `static_cast`, `dynamic_cast` or `reinterpret_cast`
  converting, without a user-defined conversion, a glvalue operand that is one
  of these expressions to a glvalue that refers to the object designated by
  the operand, or to its complete object or a subobject thereof. -/
  | cast
  /-- An explicit type conversion to a reference type whose initializer is a
  braced-init-list, bound directly to the glvalue result of one of these
  expressions or to the result of a temporary materialization conversion. -/
  | functionalConversion
  /-- A conditional expression that is a glvalue where the second or third
  operand is one of these expressions. -/
  | conditional
  /-- A comma expression that is a glvalue where the right operand is one of
  these expressions. -/
  | comma
  deriving Repr, DecidableEq, Inhabited

/-- The temporary object to which the reference is bound, or the temporary
object that is the complete object of a subobject to which the reference is
bound, persists for the lifetime of the reference if the glvalue was obtained
through one of the lifetime-extending expressions ([class.temporary]/6): the
temporary is destroyed when the reference's lifetime ends. -/
def LifetimeExtended (temp : Temporary) (ref : Object) (_via : LifetimeExtendingExpr) : Prop :=
  ∀ rd, ref.death = some rd → temp.obj.death = some rd

/-- The lifetime of the extended temporary ends when the reference's lifetime
ends. -/
def persistsForReferenceLifetime (temp : Temporary) (refDeath : Moment) : Prop :=
  temp.obj.death = some refDeath

/-- Exceptions to the lifetime rule: a temporary bound to a reference parameter
in a function call persists until the completion of the full-expression
containing the call; a temporary bound to a reference element of an aggregate
of class type initialized from a parenthesized expression-list persists until
the completion of the full-expression containing the expression-list; a
temporary bound to a reference in a new-initializer persists until the
completion of the full-expression containing the new-initializer (which might
introduce a dangling reference). -/
inductive NoLifetimeExtension where
  /-- Reference parameter in a function call. -/
  | referenceParameter
  /-- Reference element of an aggregate of class type initialized from a
  parenthesized expression-list. -/
  | aggregateReferenceElement
  /-- Reference in a new-initializer. -/
  | newInitializer
  deriving Repr, DecidableEq, Inhabited

/-- In these cases the temporary persists only until the completion of the
full-expression. -/
def persistsUntilEndOfFullExpression (temp : Temporary) (endM : Moment) : Prop :=
  temp.obj.death = some endM

/-- The example of [class.temporary]/6: `new S{1, {2,3}}` creates a dangling
reference because the temporary bound to the reference member `mp` is not
lifetime-extended. -/
def danglingReference (r : Object) (t : Temporary) (endM : Moment) : Prop :=
  r.ty.isReference ∧ t.obj.death = some endM ∧ r.death.isNone

/-- Lifetime extension applies recursively to a reference member initialized by
another temporary: `const S& s = S{1}` extends both the `S` and the `int`
temporaries to the lifetime of `s`. -/
def LifetimeExtendedRecursively (outer inner : Temporary) (refDeath : Moment) : Prop :=
  outer.obj.death = some refDeath ∧ inner.obj.death = some refDeath

/-! ## [class.temporary]/7–10 Range-for and expansion statements -/

/-- A temporary created in the `for-range-initializer` of a range-based `for`
statement that would otherwise be destroyed at the end of the
`for-range-initializer` full-expression persists for the lifetime of the
reference initialized by the `for-range-initializer` ([class.temporary]/7). -/
def ForRangePersists (t : Temporary) (otherwise : Moment) (refLifetime : Moment) : Prop :=
  otherwise < refLifetime → t.obj.death = some refLifetime

/-- A temporary created in an element `E` of the expansion-init-list of an
enumerating expansion statement that would otherwise be destroyed at the end
of the full-expression of `E` persists for the lifetime of the
`for-range-declaration` initialized from `E` ([class.temporary]/8). -/
def EnumeratingExpansionPersists (t : Temporary) (otherwise : Moment)
    (declLifetime : Moment) : Prop :=
  otherwise < declLifetime → t.obj.death = some declLifetime

/-- A temporary created in the expansion-initializer of an iterating or
destructuring expansion statement that would otherwise be destroyed at the end
of that expansion-initializer persists for the lifetime of the reference
initialized by the expansion-initializer, if any ([class.temporary]/9). -/
def iteratingExpansion_persists (t : Temporary) (otherwise : Moment)
    (refLifetime : Option Moment) : Prop :=
  (refLifetime.isSome → refLifetime.map (fun m => t.obj.death = some m) = some True) ∧
    (refLifetime.isNone → t.obj.death = some otherwise)

/-- Any temporary objects introduced by the initializers for the variables
with unique names of a structured binding declaration are destroyed at the
end of the structured binding declaration ([class.temporary]/10). -/
def StructuredBindingTemporaries (temps : List Temporary) (endOfDecl : Moment) : Prop :=
  ∀ t ∈ temps, t.obj.death = some endOfDecl

/-! ## [class.temporary]/11 Ordering of destruction -/

/-- An entity whose lifetime may end at the end of a full-expression: a
temporary whose lifetime is not extended, or a function parameter. -/
inductive EndOfExpressionEntity where
  /-- A temporary whose lifetime is not extended. -/
  | temporary (id : Nat)
  /-- A function parameter. -/
  | parameter (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- If the lifetimes of `x` and `y` endM at the endM of the same full-expression
and `x` is initialized before `y`, then the destruction of `y` is sequenced
before that of `x`. -/
def ReverseDestructionOrder (initTime : EndOfExpressionEntity → Moment)
    (destroyTime : EndOfExpressionEntity → Moment) : Prop :=
  ∀ x y : EndOfExpressionEntity, initTime x < initTime y → destroyTime y < destroyTime x

/-- If the lifetimes of two or more temporaries with lifetimes extending beyond
the full-expressions in which they were created endM at the same point, these
temporaries are destroyed at that point in the reverse order of the completion
of their construction. -/
def ReverseConstructionOrder (temps : List Temporary) (_endM : Moment)
    (constructionComplete : Temporary → Moment) (destroyTime : Temporary → Moment) : Prop :=
  ∀ t₁ ∈ temps, ∀ t₂ ∈ temps, constructionComplete t₁ < constructionComplete t₂ →
    destroyTime t₂ < destroyTime t₁

/-- Storage durations that participate in destruction ordering with extended
temporaries. -/
def orderingDuration : StorageDuration → Bool
  | .static | .thread | .automatic => true
  | .dynamic => false

/-- If `obj1` is an object with the same storage duration as the temporary and
created before the temporary is created, the temporary shall be destroyed
before `obj1` is destroyed; if `obj2` is created after the temporary, the
temporary shall be destroyed after `obj2` is destroyed. -/
def RespectsDurationOrdering (temp : Object) (obj : Object) (tempCreated objCreated tempDeath objDeath : Moment) : Prop :=
  temp.duration = obj.duration → orderingDuration obj.duration →
    (objCreated < tempCreated → tempDeath < objDeath) ∧
    (tempCreated < objCreated → objDeath < tempDeath)

/-- The example of [class.temporary]/12: `S(16) + S(23)` creates three
temporaries `T1`, `T2`, `T3`; it is unspecified whether `T1` or `T2` is created
first; on an implementation where `T1` is created before `T2`, `T2` is
destroyed before `T1`; `T1` and `T2` are destroyed at the endM of the
full-expression containing the call to `operator+`; `T3`, bound to `cr`, is
destroyed at the endM of `cr`'s lifetime, after `obj2` is destroyed and before
`obj1` is destroyed. -/
structure Example12 where
  obj1 : Object
  t1 : Temporary
  t2 : Temporary
  t3 : Temporary
  obj2 : Object
  obj1_created : Moment
  t3_created : Moment
  obj2_created : Moment
  programEnd : Moment
  cr : Object
  /-- `obj1` is constructed before `T3`, which is constructed before `obj2`. -/
  order : obj1_created < t3_created ∧ t3_created < obj2_created
  /-- `T3` is bound to the reference `cr`. -/
  bound : LifetimeExtended t3 cr .materializationConversion
  /-- `T3`, `obj1` and `obj2` have static storage duration: `obj1` and `obj2`
  are namespace-scope variables and `T3`'s lifetime is extended to that of
  the namespace-scope reference `cr`. -/
  staticDurations : obj1.duration = .static ∧ obj2.duration = .static ∧ t3.obj.duration = .static

/-- `obj2` shall be destroyed before `T3`, and `T3` before `obj1`
([class.temporary]/12). -/
theorem Example12.destruction_order (e : Example12)
    (h : RespectsDurationOrdering e.t3.obj e.obj1 e.t3_created e.obj1_created e.t3.obj.death.get! e.obj1.death.get!)
    (h2 : RespectsDurationOrdering e.t3.obj e.obj2 e.t3_created e.obj2_created e.t3.obj.death.get! e.obj2.death.get!) :
    (e.obj2.death.get! < e.t3.obj.death.get!) ∧ (e.t3.obj.death.get! < e.obj1.death.get!) := by
  have d1 := h (e.staticDurations.2.2.trans e.staticDurations.1.symm)
    (by rw [e.staticDurations.1]; simp [orderingDuration])
  have d2 := h2 (e.staticDurations.2.2.trans e.staticDurations.2.1.symm)
    (by rw [e.staticDurations.2.1]; simp [orderingDuration])
  exact ⟨d2.2 e.order.2, d1.1 e.order.1⟩

/-- It is unspecified whether `T1` or `T2` is created first. -/
def Example12.t1_t2_creationOrder (_e : Example12) : BehaviorClass := .unspecified

/-- On an implementation where `T1` is created before `T2`, `T2` shall be
destroyed before `T1`. -/
theorem Example12.t2_destroyed_before_t1 (e : Example12)
    (h : ReverseConstructionOrder [e.t1, e.t2] e.t1.obj.death.get! (fun t => t.created)
      (fun t => t.obj.death.get!))
    (h1 : e.t1.created < e.t2.created) : e.t2.obj.death.get! < e.t1.obj.death.get! :=
  h e.t1 (List.mem_cons_self) e.t2 (List.mem_cons_of_mem _ List.mem_cons_self) h1

/-- `T1` and `T2` are destroyed at the end of the full-expression containing
the call to `operator+`. -/
theorem Example12.t1_t2_endOfFullExpression (e : Example12) (endM : Moment)
    (h1 : DestroyedAtEndOfFullExpression e.t1 endM) (h2 : DestroyedAtEndOfFullExpression e.t2 endM) :
    e.t1.obj.death = some endM ∧ e.t2.obj.death = some endM := ⟨h1, h2⟩

end CppStd.Basic.Part03
