import CppStd.Core

/-!
# [mem.composite.types] Types for composite class design — shared vocabulary

`indirect` ([indirect]) and `polymorphic` ([polymorphic]) are specified by the
draft in parallel.  This module holds what both share:

* the *static* vocabulary: type traits and allocator traits (owned by other
  subclauses, so parameters here), and the rules of [indirect.general] /
  [polymorphic.general], which are word-for-word the same for both templates;
* the *dynamic* model: allocators, owned objects, the abstract state of an
  `indirect`/`polymorphic` object, the trace of `allocator_traits` calls, and
  the operations whose specification is identical for both templates.
-/

namespace CppStd.Memory.Part04

/-! ## Consequences of violating a rule -/

/-- What follows when a library rule is violated: either a translation-time
status ([intro.compliance.general]) or a class of run-time behavior
([defns.undefined] etc.). Used for the "shall", *Mandates* and *Preconditions*
elements of [indirect] and [polymorphic] ([structure.specifications]/3). -/
inductive Consequence where
  | conformance (c : Conformance)
  | behavior (b : BehaviorClass)
  deriving Repr, DecidableEq

/-- A library requirement with its consequence; the library analogue of
`CppStd.Requirement` whose violation may also be undefined behavior
([structure.specifications]/3, [res.on.functions]/2). -/
structure LibRequirement where
  holds : Prop
  onViolation : Consequence

/-- The consequence of a requirement in a program in which it is known whether
the requirement holds. -/
def LibRequirement.consequence (r : LibRequirement) [Decidable r.holds] : Consequence :=
  if r.holds then .conformance .wellFormed else r.onViolation

/-! ## Types and traits owned by other subclauses -/

/-- `remove_cvref_t<U>` ([meta.trans.other]): strip a reference, then the
top-level cv-qualifiers. Minimal local definition. -/
def removeCvref (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => r.removeCV
  | _ => q.removeCV

/-- `T&` for a (possibly cv-qualified) `T` ([dcl.ref]). -/
def lref (q : QualType) : QualType := .unqual (.reference .lvalue q)

/-- `T&&` for a (possibly cv-qualified) `T` ([dcl.ref]). -/
def rref (q : QualType) : QualType := .unqual (.reference .rvalue q)

/-- `const T` ([basic.type.qualifier]). -/
def constQ (q : QualType) : QualType := q.addCV .c

/-- Comparison categories ([cmp.categories]) that
*`synth-three-way-result`* ([expos.only.entity]) can denote. -/
inductive CmpCategory where
  | strongOrdering | weakOrdering | partialOrdering
  deriving Repr, DecidableEq

/-- The type-level facts of the program that [indirect] and [polymorphic]
consult but that are defined elsewhere. Each field names the owning
subclause. -/
structure TypeEnv where
  /-- Whether a type is complete at the point of use ([basic.types.general]/5). -/
  isComplete : QualType → Prop
  /-- `is_default_constructible_v` ([meta.unary.prop]). -/
  isDefaultConstructible : QualType → Prop
  /-- `is_copy_constructible_v` ([meta.unary.prop]). -/
  isCopyConstructible : QualType → Prop
  /-- `is_move_constructible_v` ([meta.unary.prop]). -/
  isMoveConstructible : QualType → Prop
  /-- `is_copy_assignable_v` ([meta.unary.prop]). -/
  isCopyAssignable : QualType → Prop
  /-- `is_constructible_v<T, Args...>` ([meta.unary.prop]). -/
  isConstructible : QualType → List QualType → Prop
  /-- `is_assignable_v<T, U>` ([meta.unary.prop]). -/
  isAssignable : QualType → QualType → Prop
  /-- `derived_from<Derived, Base>` ([concept.derived]). -/
  derivedFrom : QualType → QualType → Prop
  /-- The type `in_place_t` ([utility.syn]). -/
  inPlaceT : CppType
  /-- `in_place_type_t<U>` ([utility.syn]). -/
  inPlaceTypeT : QualType → CppType
  /-- Whether a type is a specialization of `in_place_type_t` ([utility.syn]). -/
  isInPlaceTypeSpec : CppType → Prop
  /-- Every `in_place_type_t<U>` is a specialization of `in_place_type_t`. -/
  inPlaceTypeT_spec : ∀ U, isInPlaceTypeSpec (inPlaceTypeT U)
  /-- The type `allocator_arg_t` ([allocator.tag]). -/
  allocatorArgT : CppType
  /-- `initializer_list<I>` ([support.initlist]). -/
  initializerList : QualType → CppType
  /-- `allocator<T>` ([default.allocator]), the default `Allocator` argument. -/
  stdAllocator : QualType → QualType
  /-- `allocator_traits<Allocator>::rebind_alloc<Value>` ([allocator.traits.types]). -/
  rebindAlloc : QualType → QualType → QualType
  /-- For operands of types `X` and `Y`, the expression `x == y` is
  well-formed and its result is convertible to `bool` ([expr.eq], [conv]). -/
  eqConvertibleToBool : QualType → QualType → Prop
  /-- `noexcept(bool(x == y))` for operands of types `X`, `Y` ([expr.unary.noexcept]). -/
  eqNoexcept : QualType → QualType → Prop
  /-- *`synth-three-way-result`*`<T, U>` ([expos.only.entity]). -/
  synthThreeWayResult : QualType → QualType → QualType
  /-- Whether `hash<T>` is enabled ([unord.hash]). -/
  hashEnabled : QualType → Prop

/-- `allocator_traits<Allocator>` ([allocator.traits]) for the `Allocator`
template argument, and the named requirements it meets. -/
structure AllocTraits where
  /-- The `Allocator` template argument. -/
  allocator : QualType
  /-- `allocator_traits<Allocator>::value_type`. -/
  valueType : QualType
  /-- `allocator_traits<Allocator>::pointer`. -/
  pointer : QualType
  /-- `allocator_traits<Allocator>::const_pointer`. -/
  constPointer : QualType
  /-- `propagate_on_container_copy_assignment::value`. -/
  pocca : Bool
  /-- `propagate_on_container_move_assignment::value`. -/
  pocma : Bool
  /-- `propagate_on_container_swap::value`. -/
  pocs : Bool
  /-- `is_always_equal::value`. -/
  isAlwaysEqual : Bool
  /-- `Allocator` meets the *Cpp17Allocator* requirements ([allocator.requirements]). -/
  meetsCpp17Allocator : Prop
  /-- `Allocator` meets the *Cpp17Swappable* requirements ([swappable.requirements]). -/
  swappable : Prop

/-- A specialization `indirect<T, Allocator>` or `polymorphic<T, Allocator>`
in a program: the template arguments, the facts about them, and the type the
specialization itself denotes. -/
structure Ctx where
  env : TypeEnv
  alloc : AllocTraits
  /-- The template argument `T`. -/
  T : QualType
  /-- The class type `indirect<T, Allocator>` / `polymorphic<T, Allocator>`. -/
  self : CppType

/-- The specialization as an unqualified type. -/
def Ctx.selfQ (c : Ctx) : QualType := .unqual c.self

/-! ## [indirect.general], [polymorphic.general]: rules on the template arguments -/

/-- [indirect.general]/2, [polymorphic.general]/2: if
`allocator_traits<Allocator>::value_type` is not the same type as `T`, the
program is ill-formed. -/
def valueTypeRule (c : Ctx) : LibRequirement :=
  { holds := c.alloc.valueType = c.T, onViolation := .conformance .illFormed }

/-- [indirect.general]/5, [polymorphic.general]/5: the types for which
instantiating the definition of the template is ill-formed: a non-object type,
an array type, `in_place_t`, a specialization of `in_place_type_t`, or a
cv-qualified type. -/
def ForbiddenT (env : TypeEnv) (T : QualType) : Prop :=
  T.ty.isObjectType = false ∨ T.ty.isArray = true ∨ T.ty = env.inPlaceT ∨
    env.isInPlaceTypeSpec T.ty ∨ T.cv ≠ CV.none

/-- [indirect.general]/5, [polymorphic.general]/5 as a requirement. -/
def elementTypeRule (c : Ctx) : LibRequirement :=
  { holds := ¬ ForbiddenT c.env c.T, onViolation := .conformance .illFormed }

/-- [indirect.general]/7, [polymorphic.general]/7: `Allocator` shall meet the
*Cpp17Allocator* requirements; a template argument that does not meet a
library requirement gives undefined behavior ([res.on.functions]/2). -/
def allocatorRule (c : Ctx) : LibRequirement :=
  { holds := c.alloc.meetsCpp17Allocator, onViolation := .behavior .undefined }

/-- [indirect.general]/2,5,7, [polymorphic.general]/2,5,7: everything
required of the template arguments for the class definition to be
instantiated. -/
def instantiationRules (c : Ctx) : List LibRequirement :=
  [valueTypeRule c, elementTypeRule c, allocatorRule c]

/-- [indirect.general]/2,5, [polymorphic.general]/2,5: instantiating the
class definition is well-formed. -/
def InstantiationWellFormed (c : Ctx) : Prop :=
  c.alloc.valueType = c.T ∧ ¬ ForbiddenT c.env c.T

/-- [indirect.general]/6, [polymorphic.general]/6: `T` may be an incomplete
type — whether instantiating the class definition is well-formed does not
depend on which types are complete. (Completeness is only demanded by the
*Mandates* of individual members, e.g. the destructor.) -/
theorem instantiation_ignores_completeness (c : Ctx) (complete : QualType → Prop) :
    InstantiationWellFormed { c with env := { c.env with isComplete := complete } } ↔
      InstantiationWellFormed c := Iff.rfl

/-- [indirect.general]/5, [polymorphic.general]/5: a cv-qualified `T` is forbidden. -/
theorem forbidden_of_const (env : TypeEnv) (t : CppType) : ForbiddenT env (.mk .c t) := by
  exact .inr (.inr (.inr (.inr (by decide : CV.c ≠ CV.none))))

/-- [indirect.general]/5, [polymorphic.general]/5: `in_place_type_t<U>` is forbidden. -/
theorem forbidden_inPlaceType (env : TypeEnv) (U : QualType) :
    ForbiddenT env (.unqual (env.inPlaceTypeT U)) :=
  .inr (.inr (.inr (.inl (env.inPlaceTypeT_spec U))))

/-- [indirect.general]/5, [polymorphic.general]/5: array types are forbidden. -/
theorem forbidden_array (env : TypeEnv) (e : QualType) (n : Option Nat) :
    ForbiddenT env (.unqual (.array e n)) := .inr (.inl rfl)

/-- [indirect.general]/5, [polymorphic.general]/5: reference, function and
`void` types are not object types and hence forbidden. -/
theorem forbidden_of_not_object (env : TypeEnv) (T : QualType)
    (h : T.ty.isObjectType = false) : ForbiddenT env T := .inl h

/-- [indirect.general]/8, [polymorphic.general]/8: if a program declares an
explicit or partial specialization of `indirect` / `polymorphic`, the behavior
is undefined. -/
def specializationBehavior (declaresExplicitOrPartialSpecialization : Bool) : BehaviorClass :=
  if declaresExplicitOrPartialSpecialization then .undefined else .defined

/-- [indirect.general]/4, [polymorphic.general]/4: the operations that could
replace the allocator *`alloc`*. -/
inductive AllocOp where
  | copyAssignment | moveAssignment | swap
  /-- Any other member function. -/
  | other
  deriving Repr, DecidableEq

/-- [indirect.general]/4, [polymorphic.general]/4: allocator replacement is
performed only via assignment or `swap()`, and only if the corresponding
`propagate_on_container_*::value` is `true`. -/
def AllocOp.mayReplaceAllocator (pocca pocma pocs : Bool) : AllocOp → Bool
  | .copyAssignment => pocca
  | .moveAssignment => pocma
  | .swap => pocs
  | .other => false

/-- The two class templates of [mem.composite.types]. -/
inductive Template where
  | indirect | polymorphic
  deriving Repr, DecidableEq

/-! ## Member signatures ([indirect.syn], [polymorphic.syn]) -/

/-- The shape of a member declaration in a synopsis. -/
structure Signature where
  /-- Parameter types, in order. -/
  params : List QualType
  /-- Return type; `none` for constructors and the destructor. -/
  ret : Option QualType
  /-- cv-qualifier-seq of a non-static member function. -/
  thisCV : CV := {}
  /-- ref-qualifier of a non-static member function. -/
  thisRef : RefQualifier := none
  /-- Declared `explicit`. -/
  explicit : Bool := false
  /-- Declared as a hidden `friend` rather than a member. -/
  friend : Bool := false

/-! ## Dynamic model -/

/-- Addresses of allocated storage; the exposition-only *`p`*. -/
abbrev Ptr := Nat

/-- One argument of the expression pack `args...` passed to
`allocator_traits<Allocator>::construct` or the right operand of an
assignment to the owned object. `V` is the type of object values, `Γ` the
type of other argument values. -/
inductive Arg (V Γ : Type) where
  /-- An owned object as a (const) lvalue, e.g. `*other`. -/
  | lvalue (v : V)
  /-- An owned object as an rvalue, e.g. `*std::move(other)`. -/
  | rvalue (v : V)
  /-- A forwarded argument `std::forward<U>(u)`. -/
  | fwd (g : Γ)
  /-- An `initializer_list<I>` argument `ilist`. -/
  | ilist (l : List Γ)
  deriving Repr, DecidableEq

/-- The owned object of an indirect or polymorphic object
([indirect.general]/1, [polymorphic.general]/1): its storage, its (dynamic)
type and its value. -/
structure Owned (Ty V : Type) where
  ptr : Ptr
  ty : Ty
  value : V
  deriving Repr, DecidableEq

/-- Calls that the members make, in order: the observable effects named by
the *Effects* elements. -/
inductive Event (A Ty V Γ : Type) where
  /-- `allocator_traits<Allocator>::allocate` on `a` returned `p`, storage
  suitable for an object of type `ty`. -/
  | allocate (a : A) (ty : Ty) (p : Ptr)
  /-- `allocator_traits<Allocator>::construct(a, p, args...)` constructing a `ty`. -/
  | construct (a : A) (p : Ptr) (ty : Ty) (args : List (Arg V Γ))
  /-- `allocator_traits<Allocator>::destroy(a, p)` with `p` a `ty*`. -/
  | destroy (a : A) (p : Ptr) (ty : Ty)
  /-- `allocator_traits<Allocator>::deallocate` of `p` on `a`. -/
  | deallocate (a : A) (p : Ptr)
  /-- An assignment to the owned object at `p` (`**this = arg`). -/
  | assign (p : Ptr) (arg : Arg V Γ)
  /-- `swap` called on two allocators ([swappable.requirements]). -/
  | swapAllocators (a b : A)
  deriving Repr, DecidableEq

/-- The part of the program state outside the objects themselves: the next
fresh address and the calls made so far. -/
structure World (A Ty V Γ : Type) where
  next : Ptr := 0
  trace : List (Event A Ty V Γ) := []
  deriving Repr, DecidableEq

/-- Run-time behavior of the `Allocator` type and of the owned type(s),
which the draft delegates to [allocator.requirements], [allocator.traits] and
to the user's types. `A` is the type of allocator values, `Ty` of types of
owned objects, `V` of object values, `Γ` of argument values, `E` of
exceptions. -/
structure Model (A Ty V Γ E : Type) where
  /-- The value of `Allocator()`, the default member initializer of *`alloc`*. -/
  defaultAlloc : A
  /-- `a == b` on allocators. -/
  allocEq : A → A → Bool
  /-- `allocator_traits<Allocator>::select_on_container_copy_construction`. -/
  selectOnCopy : A → A
  /-- `allocator_traits<Allocator>::allocate`: `some e` if it throws `e`. -/
  allocate : A → Ty → Option E
  /-- `allocator_traits<Allocator>::construct(a, p, args...)`: the value of
  the constructed object, or the exception thrown. -/
  construct : A → Ty → List (Arg V Γ) → Except E V
  /-- Assignment to an owned object: its value afterwards, and the exception
  thrown if any (the value is then as given by the exception safety guarantee
  of the assignment operator). -/
  assign : V → Arg V Γ → V × Option E
  /-- The valid but unspecified value of an object after it was the rvalue
  argument of a construction ([lib.types.movedfrom]). -/
  movedFrom : V → V
  /-- `propagate_on_container_copy_assignment::value`. -/
  pocca : Bool
  /-- `propagate_on_container_move_assignment::value`. -/
  pocma : Bool
  /-- `propagate_on_container_swap::value`. -/
  pocs : Bool
  /-- `is_always_equal::value`. -/
  isAlwaysEqual : Bool
  /-- [allocator.requirements]: `a == a`. -/
  allocEq_refl : ∀ a, allocEq a a = true
  /-- [allocator.requirements]: if `is_always_equal`, any two allocators
  compare equal. -/
  alwaysEqual : isAlwaysEqual = true → ∀ a b, allocEq a b = true

/-- Abstract state of an `indirect<T, Allocator>` or
`polymorphic<T, Allocator>` object: the owned object, if any, and the
exposition-only member *`alloc`* ([indirect.syn], [polymorphic.syn]). -/
structure State (A Ty V : Type) where
  owned : Option (Owned Ty V)
  alloc : A
  deriving Repr, DecidableEq

section
variable {A Ty V Γ E : Type}

/-- [indirect.general]/1, [polymorphic.general]/1: an indirect (polymorphic)
object is *valueless* if it has no owned object. -/
def State.valueless (s : State A Ty V) : Bool := s.owned.isNone

/-- [indirect.general]/3, [polymorphic.general]/3: *constructing an owned
object (of type `ty`) with `args...` using the allocator `a`*: obtain `p` from
`allocator_traits<Allocator>::allocate`, then call
`allocator_traits<Allocator>::construct(a, p, args...)`. Either call may
throw; then there is no owned object and no net effect. -/
def constructOwned (m : Model A Ty V Γ E) (a : A) (ty : Ty) (args : List (Arg V Γ))
    (w : World A Ty V Γ) : Except E (Owned Ty V × World A Ty V Γ) :=
  match m.allocate a ty with
  | some e => .error e
  | none =>
    match m.construct a ty args with
    | .error e => .error e
    | .ok v =>
      .ok (⟨w.next, ty, v⟩,
        ⟨w.next + 1, w.trace ++ [.allocate a ty w.next, .construct a w.next ty args]⟩)

/-- [indirect.dtor]/2, [polymorphic.dtor]/2, [indirect.assign], [polymorphic.assign]:
the owned object is destroyed using `allocator_traits<Allocator>::destroy`
(through a pointer to its own type) and then the storage is deallocated. -/
def destroyOwned (a : A) (o : Owned Ty V) (w : World A Ty V Γ) : World A Ty V Γ :=
  { w with trace := w.trace ++ [.destroy a o.ptr o.ty, .deallocate a o.ptr] }

/-- "The owned object, if any, is destroyed ... and then the storage is
deallocated" ([indirect.assign]/2, [polymorphic.assign]/2). -/
def destroyOpt (a : A) (o : Option (Owned Ty V)) (w : World A Ty V Γ) : World A Ty V Γ :=
  match o with
  | none => w
  | some o => destroyOwned a o w

/-- [indirect.ctor]/2, [polymorphic.ctor]/2: the allocator and the owned
type never throw from `allocate` or `construct`. -/
def Model.NoThrow (m : Model A Ty V Γ E) : Prop :=
  (∀ a ty, m.allocate a ty = none) ∧ (∀ a ty args, ∃ v, m.construct a ty args = .ok v)

/-- [indirect.general]/3: what a successful construction produces: fresh
storage, the requested type, and the value `construct` gave. -/
theorem constructOwned_ok {m : Model A Ty V Γ E} {a ty args} {w : World A Ty V Γ} {o w'}
    (h : constructOwned m a ty args w = .ok (o, w')) :
    o.ptr = w.next ∧ o.ty = ty ∧ m.construct a ty args = .ok o.value ∧
      w'.next = w.next + 1 ∧
      w'.trace = w.trace ++ [.allocate a ty w.next, .construct a w.next ty args] := by
  unfold constructOwned at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i v hv
      cases h
      exact ⟨rfl, rfl, hv, rfl, rfl⟩

/-- [indirect.ctor]/2, [polymorphic.ctor]/2: constructing an owned object
throws nothing unless `allocate` or `construct` throws, and then it throws
that exception. -/
theorem constructOwned_error {m : Model A Ty V Γ E} {a ty args} {w : World A Ty V Γ} {e}
    (h : constructOwned m a ty args w = .error e) :
    m.allocate a ty = some e ∨ m.construct a ty args = .error e := by
  unfold constructOwned at h
  split at h
  · rename_i e' he; cases h; exact .inl he
  · split at h
    · rename_i e' he; cases h; exact .inr he
    · cases h

/-- [indirect.ctor]/2, [polymorphic.ctor]/2: if neither `allocate` nor
`construct` throws, constructing an owned object succeeds. -/
theorem constructOwned_noThrow {m : Model A Ty V Γ E} (hm : m.NoThrow) (a ty args)
    (w : World A Ty V Γ) : ∃ r, constructOwned m a ty args w = .ok r := by
  cases h : constructOwned m a ty args w with
  | ok r => exact ⟨r, rfl⟩
  | error e =>
    rcases constructOwned_error h with h' | h'
    · rw [hm.1] at h'; cases h'
    · obtain ⟨v, hv⟩ := hm.2 a ty args; rw [hv] at h'; cases h'

/-! ### Operations specified identically for `indirect` and `polymorphic` -/

/-- [indirect.dtor]/2, [polymorphic.dtor]/2: *Effects* of the destructor: if
`*this` is not valueless, destroys the owned object using
`allocator_traits<Allocator>::destroy` (via a pointer to the owned object's
own type `U`) and then the storage is deallocated. -/
def dtor (s : State A Ty V) (w : World A Ty V Γ) : World A Ty V Γ :=
  destroyOpt s.alloc s.owned w

/-- [indirect.dtor]/2, [polymorphic.dtor]/2: destroying a valueless object
makes no allocator calls. -/
theorem dtor_valueless (s : State A Ty V) (w : World A Ty V Γ) (h : s.valueless = true) :
    dtor s w = w := by
  cases s with | mk o a => cases o <;> simp_all [dtor, destroyOpt, State.valueless]

/-- [indirect.dtor]/2, [polymorphic.dtor]/2: destroying a non-valueless
object calls `destroy` with the owned object's type, then `deallocate`. -/
theorem dtor_owned (s : State A Ty V) (w : World A Ty V Γ) (o : Owned Ty V)
    (h : s.owned = some o) :
    (dtor s w).trace = w.trace ++ [.destroy s.alloc o.ptr o.ty, .deallocate s.alloc o.ptr] := by
  simp [dtor, destroyOpt, destroyOwned, h]

/-- [indirect.obs]/7, [polymorphic.obs]/5: `valueless_after_move()` returns
`true` if `*this` is valueless, otherwise `false`. -/
def valuelessAfterMove (s : State A Ty V) : Bool := s.valueless

/-- [indirect.obs]/8, [polymorphic.obs]/6: `get_allocator()` returns *`alloc`*. -/
def getAllocator (s : State A Ty V) : A := s.alloc

/-- [indirect.obs]/1,3,5, [polymorphic.obs]/1,3: the precondition of
`operator*` and `operator->`: `*this` is not valueless. Violating a
*Preconditions* element is undefined behavior ([structure.specifications]/3). -/
def derefBehavior (s : State A Ty V) : BehaviorClass :=
  if s.valueless then .undefined else .defined

/-- [indirect.obs]/2,4, [polymorphic.obs]/2: `operator*` returns (a reference
to) the owned object `*p`, given the precondition. -/
def deref (s : State A Ty V) (h : s.valueless = false) : Owned Ty V :=
  match s, h with
  | ⟨some o, _⟩, _ => o

/-- [indirect.obs]/6, [polymorphic.obs]/4: `operator->` returns *`p`*, a
pointer to the owned object, given the precondition. -/
def arrow (s : State A Ty V) (h : s.valueless = false) : Ptr := (deref s h).ptr

/-- [indirect.obs]/2, [polymorphic.obs]/2: the object `operator*` denotes is
the owned object. -/
theorem deref_owned (s : State A Ty V) (h : s.valueless = false) :
    s.owned = some (deref s h) := by
  cases s with | mk o a =>
  cases o with
  | none => simp [State.valueless] at h
  | some o => rfl

/-- [indirect.obs]/1, [polymorphic.obs]/1: dereferencing is defined exactly
for non-valueless objects. -/
theorem derefBehavior_defined (s : State A Ty V) :
    derefBehavior s = .defined ↔ s.valueless = false := by
  unfold derefBehavior; cases s.valueless <;> simp

/-- How an implementation resolves the freedom the draft leaves when moving
from another object ([polymorphic.ctor]/10,11, [polymorphic.assign]/6):
whether it takes ownership of the source's owned object when allowed to, and
whether a source whose owned object was the rvalue argument of a construction
is left valueless or keeps that (moved-from) object. `indirect` leaves no such
freedom: both are `true` ([indirect.ctor]/14–17, [indirect.assign]/7). -/
structure MoveChoice where
  steal : Bool
  resetSource : Bool
  deriving Repr, DecidableEq

/-- The state of `other` after its owned object `o` was the rvalue argument
of a construction: valueless (the object destroyed with `other`'s allocator)
or still owning the moved-from object. -/
def sourceAfterMove (m : Model A Ty V Γ E) (ch : MoveChoice) (other : State A Ty V)
    (o : Owned Ty V) (w : World A Ty V Γ) : State A Ty V × World A Ty V Γ :=
  if ch.resetSource then (⟨none, other.alloc⟩, destroyOwned other.alloc o w)
  else (⟨some { o with value := m.movedFrom o.value }, other.alloc⟩, w)

/-- [indirect.ctor]/16–17, [polymorphic.ctor]/10–11: *Effects* of the move
constructors, with *`alloc`* initialized to `a`. If `other` is valueless,
`*this` is valueless. Otherwise, if `alloc == other.alloc` (and the
implementation so chooses), `*this` takes ownership of the owned object of
`other`, which becomes valueless; otherwise constructs an owned object of the
type of `other`'s owned object from that object as an rvalue, using `a`.
Returns `*this`, `other` and the world afterwards, or the exception. -/
def moveConstruct (m : Model A Ty V Γ E) (ch : MoveChoice) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) : Except E (State A Ty V × State A Ty V × World A Ty V Γ) :=
  match other.owned with
  | none => .ok (⟨none, a⟩, other, w)
  | some o =>
    if m.allocEq a other.alloc && ch.steal then
      .ok (⟨some o, a⟩, ⟨none, other.alloc⟩, w)
    else
      match constructOwned m a o.ty [.rvalue o.value] w with
      | .error e => .error e
      | .ok (n, w') =>
        .ok (⟨some n, a⟩, sourceAfterMove m ch other o w')

/-- The outcome of an assignment: both operands and the world afterwards, and
the exception thrown, if any. -/
structure AssignResult (A Ty V Γ E : Type) where
  this : State A Ty V
  other : State A Ty V
  world : World A Ty V Γ
  thrown : Option E

/-- The right operand of a copy or move assignment: `*this` itself
(`addressof(other) == this`) or a distinct object. -/
inductive Rhs (S : Type) where
  | self
  | distinct (other : S)

/-- [indirect.assign]/6, [polymorphic.assign]/6: *Effects* of move
assignment from a distinct object. The allocator needs updating if
`propagate_on_container_move_assignment::value`. If `other` is valueless,
`*this` becomes valueless. Otherwise, if the allocator needs updating or
`alloc == other.alloc`, `*this` takes ownership of the owned object of
`other`. Otherwise constructs a new owned object (of the type of `other`'s)
with the owned object of `other` as an rvalue, using the allocator in
`*this`. The previously owned object, if any, is destroyed and deallocated.
If the allocator needs updating, it is replaced with a copy of `other`'s.
[indirect.assign]/9, [polymorphic.assign]/8: if an exception is thrown there
are no effects on `*this` or `other`. -/
def moveAssignDistinct (m : Model A Ty V Γ E) (ch : MoveChoice) (this other : State A Ty V)
    (w : World A Ty V Γ) : AssignResult A Ty V Γ E :=
  match other.owned with
  | none =>
    ⟨⟨none, if m.pocma then other.alloc else this.alloc⟩, other,
      destroyOpt this.alloc this.owned w, none⟩
  | some oo =>
    if m.pocma || m.allocEq this.alloc other.alloc then
      ⟨⟨some oo, if m.pocma then other.alloc else this.alloc⟩, ⟨none, other.alloc⟩,
        destroyOpt this.alloc this.owned w, none⟩
    else
      match constructOwned m this.alloc oo.ty [.rvalue oo.value] w with
      | .error e => ⟨this, other, w, some e⟩
      | .ok (n, w') =>
        let r := sourceAfterMove m ch other oo (destroyOpt this.alloc this.owned w')
        ⟨⟨some n, if m.pocma then other.alloc else this.alloc⟩, r.1, r.2, none⟩

/-- [indirect.assign]/6, [polymorphic.assign]/6: move assignment; if
`addressof(other) == this` there are no effects. -/
def moveAssign (m : Model A Ty V Γ E) (ch : MoveChoice) (this : State A Ty V)
    (rhs : Rhs (State A Ty V)) (w : World A Ty V Γ) : AssignResult A Ty V Γ E :=
  match rhs with
  | .self => ⟨this, this, w, none⟩
  | .distinct other => moveAssignDistinct m ch this other w

/-- [indirect.assign]/9, [polymorphic.assign]/8: if any exception is thrown
by move assignment, there are no effects on `*this` or `other`. -/
theorem moveAssignDistinct_thrown (m : Model A Ty V Γ E) (ch this other) (w : World A Ty V Γ)
    (h : (moveAssignDistinct m ch this other w).thrown ≠ none) :
    (moveAssignDistinct m ch this other w).this = this ∧
    (moveAssignDistinct m ch this other w).other = other ∧
    (moveAssignDistinct m ch this other w).world = w := by
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [moveAssignDistinct] at h
  | some oo =>
    by_cases hc : (m.pocma || m.allocEq this.alloc oa) = true
    · simp [moveAssignDistinct, hc] at h
    · cases hco : constructOwned m this.alloc oo.ty [.rvalue oo.value] w with
      | error e => simp [moveAssignDistinct, hc, hco]
      | ok r => simp [moveAssignDistinct, hc, hco] at h

/-- [indirect.assign]/5, [polymorphic.assign]/5: move assignment is
`noexcept` when `propagate_on_container_move_assignment::value ||
is_always_equal::value`: then no exception is thrown. -/
theorem moveAssignDistinct_noexcept (m : Model A Ty V Γ E) (ch this other) (w : World A Ty V Γ)
    (h : (m.pocma || m.isAlwaysEqual) = true) :
    (moveAssignDistinct m ch this other w).thrown = none := by
  have h' : (m.pocma || m.allocEq this.alloc other.alloc) = true := by
    cases hp : m.pocma
    · simp [hp] at h; simp [m.alwaysEqual h]
    · simp
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [moveAssignDistinct]
  | some oo => simp [moveAssignDistinct, h']

/-- [indirect.general]/4, [polymorphic.general]/4: move assignment replaces
the allocator only if `propagate_on_container_move_assignment::value`, and
then with (a copy of) the allocator of `other`. -/
theorem moveAssignDistinct_alloc (m : Model A Ty V Γ E) (ch this other) (w : World A Ty V Γ) :
    (moveAssignDistinct m ch this other w).this.alloc =
      (if m.pocma && (moveAssignDistinct m ch this other w).thrown.isNone
        then other.alloc else this.alloc) := by
  cases other with | mk oo oa =>
  cases oo with
  | none => cases hp : m.pocma <;> simp [moveAssignDistinct, hp]
  | some oo =>
    by_cases hc : (m.pocma || m.allocEq this.alloc oa) = true
    · cases hp : m.pocma <;> simp_all [moveAssignDistinct]
    · cases hco : constructOwned m this.alloc oo.ty [.rvalue oo.value] w with
      | error e => simp [moveAssignDistinct, hc, hco]
      | ok r => cases hp : m.pocma <;> simp_all [moveAssignDistinct]

/-- [indirect.assign]/6, [polymorphic.assign]/6: if `other` is valueless,
`*this` becomes valueless and its previously owned object is destroyed. -/
theorem moveAssignDistinct_valueless (m : Model A Ty V Γ E) (ch this other)
    (w : World A Ty V Γ) (h : other.valueless = true) :
    (moveAssignDistinct m ch this other w).this.valueless = true ∧
    (moveAssignDistinct m ch this other w).world = dtor this w := by
  cases other with | mk o a =>
  cases o <;> simp_all [moveAssignDistinct, State.valueless, dtor]

/-- [indirect.assign]/6, [polymorphic.assign]/6: if `other` owns `o` and the
allocator needs updating or the allocators are equal, `*this` takes ownership
of `o` itself (no construction), `other` is left valueless, and the previously
owned object is destroyed. -/
theorem moveAssignDistinct_takes_ownership (m : Model A Ty V Γ E) (ch this other)
    (w : World A Ty V Γ) (o : Owned Ty V) (ho : other.owned = some o)
    (h : (m.pocma || m.allocEq this.alloc other.alloc) = true) :
    (moveAssignDistinct m ch this other w).this.owned = some o ∧
    (moveAssignDistinct m ch this other w).other.valueless = true ∧
    (moveAssignDistinct m ch this other w).world = dtor this w := by
  simp [moveAssignDistinct, ho, h, State.valueless, dtor]

/-- [indirect.swap]/1, [polymorphic.swap]/1: *Preconditions* of `swap`: if
`propagate_on_container_swap::value`, `Allocator` meets the *Cpp17Swappable*
requirements; otherwise `get_allocator() == other.get_allocator()`. Violation
is undefined behavior. -/
def swapPrecondition (m : Model A Ty V Γ E) (allocSwappable : Prop)
    (this other : State A Ty V) : LibRequirement :=
  { holds := if m.pocs then allocSwappable
      else m.allocEq (getAllocator this) (getAllocator other) = true,
    onViolation := .behavior .undefined }

/-- [indirect.swap]/2, [polymorphic.swap]/2: *Effects* of `swap`: swaps the
states of `*this` and `other`, exchanging owned objects or valueless states.
If `propagate_on_container_swap::value`, the allocators are exchanged by
calling `swap` ([swappable.requirements]); otherwise they are not swapped.
Returns `*this` and `other` afterwards. -/
def swap (m : Model A Ty V Γ E) (this other : State A Ty V) (w : World A Ty V Γ) :
    State A Ty V × State A Ty V × World A Ty V Γ :=
  if m.pocs then
    (⟨other.owned, other.alloc⟩, ⟨this.owned, this.alloc⟩,
      { w with trace := w.trace ++ [.swapAllocators this.alloc other.alloc] })
  else
    (⟨other.owned, this.alloc⟩, ⟨this.owned, other.alloc⟩, w)

/-- [indirect.swap]/3, [polymorphic.swap]/3: the non-member `swap(lhs, rhs)`
is equivalent to `lhs.swap(rhs)`. -/
def swapFriend (m : Model A Ty V Γ E) (lhs rhs : State A Ty V) (w : World A Ty V Γ) :
    State A Ty V × State A Ty V × World A Ty V Γ := swap m lhs rhs w

/-- [indirect.swap]/2, [polymorphic.swap]/2: `swap` exchanges the owned
objects (the very same objects: same storage, type and value) and hence the
valueless states. -/
theorem swap_owned (m : Model A Ty V Γ E) (this other : State A Ty V) (w : World A Ty V Γ) :
    (swap m this other w).1.owned = other.owned ∧
    (swap m this other w).2.1.owned = this.owned := by
  unfold swap; split <;> simp

/-- [indirect.swap]/2, [polymorphic.swap]/2 and [indirect.general]/4: the
allocators are exchanged if and only if `propagate_on_container_swap::value`. -/
theorem swap_alloc (m : Model A Ty V Γ E) (this other : State A Ty V) (w : World A Ty V Γ) :
    (swap m this other w).1.alloc = (if m.pocs then other.alloc else this.alloc) ∧
    (swap m this other w).2.1.alloc = (if m.pocs then this.alloc else other.alloc) := by
  unfold swap; split <;> simp_all

/-- [indirect.swap]/2 note, [polymorphic.swap]/2 note: `swap` does not call
`swap` on the owned objects, nor construct, assign or destroy anything: the
only call it can add to the trace is the allocator swap. -/
theorem swap_trace (m : Model A Ty V Γ E) (this other : State A Ty V) (w : World A Ty V Γ) :
    (swap m this other w).2.2.trace =
      w.trace ++ (if m.pocs then [.swapAllocators this.alloc other.alloc] else []) ∧
    (swap m this other w).2.2.next = w.next := by
  unfold swap; split <;> simp_all

/-- [indirect.swap]/2, [polymorphic.swap]/2: swapping twice restores both
objects. -/
theorem swap_swap (m : Model A Ty V Γ E) (this other : State A Ty V) (w w' : World A Ty V Γ) :
    let r := swap m this other w
    (swap m r.1 r.2.1 w').1 = this ∧ (swap m r.1 r.2.1 w').2.1 = other := by
  unfold swap; split <;> simp_all

/-- [indirect.swap], [polymorphic.swap]: `swap` is
`noexcept(propagate_on_container_swap::value || is_always_equal::value)`.
When that holds, the *Preconditions* reduce to `Allocator` being swappable
or hold outright. -/
theorem swapPrecondition_of_noexcept (m : Model A Ty V Γ E) (allocSwappable : Prop)
    (this other : State A Ty V) (hs : allocSwappable)
    (h : (m.pocs || m.isAlwaysEqual) = true) :
    (swapPrecondition m allocSwappable this other).holds := by
  unfold swapPrecondition
  cases hp : m.pocs
  · simp [hp] at h; simp [m.alwaysEqual h]
  · simpa using hs

end

end CppStd.Memory.Part04
