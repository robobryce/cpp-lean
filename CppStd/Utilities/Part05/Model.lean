import CppStd.Utilities.Part05.Types

/-!
# [expected.expected], [expected.void]: abstract state

The abstract state of `expected<T, E>` objects, the exposition-only
representation (`has_val`, `val`, `unex`), and the vocabulary used to state
effects that may exit via an exception.
-/

namespace CppStd.Utilities.Part05
open CppStd

/-! ## Abstract state -/

/-- [expected.object.general]/1: an object of type `expected<T, E>` either
contains a value of type `T` or a value of type `E` nested within it. -/
inductive Expected (T E : Type) where
  /-- The object contains a value of type `T` (*has_val* is `true`). -/
  | val (v : T)
  /-- The object contains a value of type `E` (*has_val* is `false`). -/
  | unex (e : E)
  deriving Repr, DecidableEq

/-- [expected.object.general] synopsis: the exposition-only members
`bool has_val; union { remove_cv_t<T> val; E unex; };`. A union member whose
lifetime has not begun (or has ended) is `none`. This is the state the
*Effects* code of [expected.object.assign] and [expected.object.swap]
(`destroy_at`, `construct_at`) manipulates. -/
structure Rep (T E : Type) where
  /-- *has_val*. -/
  hasVal : Bool
  /-- *val*, if within its lifetime. -/
  val : Option T
  /-- *unex*, if within its lifetime. -/
  unex : Option E
  deriving Repr, DecidableEq

/-- [expected.void.general]/1: an object of type `expected<T, E>` with
`T` *cv* `void` either represents a value of type `T` or contains a value of
type `E` nested within it. -/
inductive VoidExpected (E : Type) where
  /-- The object represents a value of type *cv* `void`. -/
  | val
  /-- The object contains a value of type `E`. -/
  | unex (e : E)
  deriving Repr, DecidableEq

/-- [expected.void.general] synopsis: the exposition-only members
`bool has_val; union { E unex; };`. -/
structure VoidRep (E : Type) where
  /-- *has_val*. -/
  hasVal : Bool
  /-- *unex*, if within its lifetime. -/
  unex : Option E
  deriving Repr, DecidableEq

namespace Expected
variable {T E : Type}

/-- [expected.object.obs]/7: `has_value()` returns *has_val*, which
([expected.object.general]/1) indicates whether the object contains an object
of type `T`. -/
def hasValue : Expected T E → Bool
  | val _ => true
  | unex _ => false

/-- [expected.object.general]/1: The exposition-only representation of an abstract state. -/
def toRep : Expected T E → Rep T E
  | val v => ⟨true, some v, none⟩
  | unex e => ⟨false, none, some e⟩

/-- [expected.object.general]/1: `has_val` of the representation indicates
whether the object contains a `T`. -/
theorem toRep_hasVal (x : Expected T E) : x.toRep.hasVal = x.hasValue := by
  cases x <;> rfl

end Expected

namespace Rep
variable {T E : Type}

/-- [expected.object.general]/1: the class invariant. Exactly one union member
is within its lifetime and *has_val* tells which one. -/
def WF (r : Rep T E) : Prop :=
  (r.hasVal = true ∧ r.val.isSome = true ∧ r.unex = none) ∨
  (r.hasVal = false ∧ r.val = none ∧ r.unex.isSome = true)

/-- [expected.object.general]/1: The abstract state denoted by a representation that satisfies the
invariant. -/
def view : Rep T E → Option (Expected T E)
  | ⟨true, some v, none⟩ => some (.val v)
  | ⟨false, none, some e⟩ => some (.unex e)
  | _ => none

/-- [expected.object.general]/1: Round trip: the view of the representation of `x` is `x`. -/
theorem view_toRep (x : Expected T E) : x.toRep.view = some x := by
  cases x <;> rfl

/-- [expected.object.general]/1: the representations that satisfy the
invariant are exactly those of the abstract states. -/
theorem wf_iff (r : Rep T E) : r.WF ↔ ∃ x : Expected T E, r = x.toRep := by
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · obtain ⟨hv, v, u⟩ := r
      cases v with
      | none => simp at h2
      | some v => exact ⟨.val v, by simp_all [Expected.toRep]⟩
    · obtain ⟨hv, v, u⟩ := r
      cases u with
      | none => simp at h3
      | some e => exact ⟨.unex e, by simp_all [Expected.toRep]⟩
  · rintro ⟨x, rfl⟩
    cases x
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩

/-- [expected.object.general]/1: The representation of an abstract state satisfies the invariant. -/
theorem wf_toRep (x : Expected T E) : x.toRep.WF := (wf_iff _).2 ⟨x, rfl⟩

end Rep

namespace VoidExpected
variable {E : Type}

/-- [expected.void.obs]/1: `has_value()` returns *has_val*. -/
def hasValue : VoidExpected E → Bool
  | val => true
  | unex _ => false

/-- [expected.void.general]/1: The exposition-only representation of an abstract state. -/
def toRep : VoidExpected E → VoidRep E
  | val => ⟨true, none⟩
  | unex e => ⟨false, some e⟩

/-- [expected.void.general]/1: `has_val` of the representation indicates
whether the object represents a value of type `T`. -/
theorem toRep_hasVal (x : VoidExpected E) : x.toRep.hasVal = x.hasValue := by
  cases x <;> rfl

/-- [expected.void.general]/1: `expected<void, E>` has the same abstract states as an `expected` whose
value type has exactly one value. -/
def toExpected : VoidExpected E → Expected Unit E
  | val => .val ()
  | unex e => .unex e

/-- [expected.void.general]/1: Inverse of `toExpected`. -/
def ofExpected : Expected Unit E → VoidExpected E
  | .val _ => val
  | .unex e => unex e

/-- [expected.void.general]/1: `toExpected` and `ofExpected` are mutually inverse (one direction). -/
theorem ofExpected_toExpected (x : VoidExpected E) : ofExpected x.toExpected = x := by
  cases x <;> rfl

/-- [expected.void.general]/1: `toExpected` and `ofExpected` are mutually inverse (other direction). -/
theorem toExpected_ofExpected (x : Expected Unit E) : (ofExpected x).toExpected = x := by
  cases x <;> rfl

/-- [expected.void.general]/1: `toExpected` preserves `has_value()`. -/
theorem toExpected_hasValue (x : VoidExpected E) : x.toExpected.hasValue = x.hasValue := by
  cases x <;> rfl

end VoidExpected

namespace VoidRep
variable {E : Type}

/-- [expected.void.general]/1: the class invariant: *unex* is within its
lifetime exactly when *has_val* is `false`. -/
def WF (r : VoidRep E) : Prop := r.hasVal = !r.unex.isSome

/-- [expected.void.general]/1: The abstract state denoted by a representation satisfying the invariant. -/
def view : VoidRep E → Option (VoidExpected E)
  | ⟨true, none⟩ => some .val
  | ⟨false, some e⟩ => some (.unex e)
  | _ => none

/-- [expected.void.general]/1: Round trip: the view of the representation of `x` is `x`. -/
theorem view_toRep (x : VoidExpected E) : x.toRep.view = some x := by
  cases x <;> rfl

/-- [expected.void.general]/1: the representations satisfying the invariant
are exactly those of the abstract states. -/
theorem wf_iff (r : VoidRep E) : r.WF ↔ ∃ x : VoidExpected E, r = x.toRep := by
  constructor
  · intro h
    obtain ⟨hv, u⟩ := r
    cases u with
    | none => exact ⟨.val, by simp_all [WF, VoidExpected.toRep]⟩
    | some e => exact ⟨.unex e, by simp_all [WF, VoidExpected.toRep]⟩
  · rintro ⟨x, rfl⟩
    cases x <;> rfl

end VoidRep

/-- "`X` is a specialization of `expected`" with `value_type` `T` (`Unit` for
*cv* `void`) and `error_type` `E`, at the level of abstract states: the
*Mandates* of [expected.object.monadic]/3, /11 and [expected.void.monadic]/3,
/10 require the callable's result to be such a type, and the *Effects*
construct it with `X(unexpect, e)`, `X(in_place, v)` or `X()`. -/
class ExpectedSpec (X : Type) (T E : outParam Type) where
  /-- `X(in_place, v)` (or `X()` when the value type is `void`). -/
  ofVal : T → X
  /-- `X(unexpect, e)`. -/
  ofUnex : E → X
  /-- The contained value or error. -/
  toSum : X → T ⊕ E
  /-- Construction with `in_place` yields an object holding that value. -/
  toSum_ofVal : ∀ v, toSum (ofVal v) = .inl v
  /-- Construction with `unexpect` yields an object holding that error. -/
  toSum_ofUnex : ∀ e, toSum (ofUnex e) = .inr e

/-- `expected<T, E>` is a specialization of `expected`
([expected.object.general]). -/
instance {T E : Type} : ExpectedSpec (Expected T E) T E where
  ofVal := .val
  ofUnex := .unex
  toSum | .val v => .inl v | .unex e => .inr e
  toSum_ofVal _ := rfl
  toSum_ofUnex _ := rfl

/-- `expected<cv void, E>` is a specialization of `expected`
([expected.void.general]). -/
instance {E : Type} : ExpectedSpec (VoidExpected E) Unit E where
  ofVal _ := .val
  ofUnex := .unex
  toSum | .val => .inl () | .unex e => .inr e
  toSum_ofVal _ := rfl
  toSum_ofUnex _ := rfl

/-! ## Effects that may throw -/

/-- [except.throw]: decidable equality of outcomes (normal completion with a
result, or exit via an exception), used to check the *Effects* and *Throws*
elements on examples. -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse (fun h' => h (by cases h'; rfl))
  | .error a, .error b =>
      if h : a = b then isTrue (by rw [h]) else isFalse (fun h' => h (by cases h'; rfl))
  | .ok _, .error _ => isFalse (fun h => by cases h)
  | .error _, .ok _ => isFalse (fun h => by cases h)

/-- [except.throw], [res.on.exception.handling]: an operation on argument `a`
that either completes with a result or exits via an exception, and in both
cases leaves behind some state `γ` (e.g. the moved-from source). The operation
never throws ("`is_nothrow_…_v` is `true`" honoured at run time) when the
first component is always `.ok`. -/
def NoThrow {Exn α β γ : Type} (f : α → Except Exn β × γ) : Prop :=
  ∀ a, ∃ b, (f a).1 = .ok b

/-- [expected.bad]: the exception object `bad_expected_access<E>` thrown by
`value()` ([expected.object.obs]/11, /14, [expected.void.obs]/5, /7); it
stores the error with which it was constructed. -/
structure BadExpectedAccess (E : Type) where
  /-- The stored *unex*, returned by `bad_expected_access<E>::error()`. -/
  error : E
  deriving Repr, DecidableEq

/-- [structure.specifications]/3.4 (*Hardened preconditions*): the outcome of
calling a function with a hardened precondition. If the precondition holds
the function returns; otherwise the call is a contract violation in a
hardened implementation ([basic.contract.eval]) and undefined behavior
otherwise. -/
inductive HardenedResult (α : Type) where
  | returns (a : α)
  | contractViolation
  | undefinedBehavior
  deriving Repr, DecidableEq

/-- [structure.specifications]/3.4: evaluate a function whose hardened
precondition is `pre` and whose result, when the precondition holds, is given
by `result`. -/
def hardenedCall {α : Type} (hardenedImpl : Bool) (pre : Bool) (result : pre = true → α) :
    HardenedResult α :=
  if h : pre = true then .returns (result h)
  else if hardenedImpl then .contractViolation
  else .undefinedBehavior

/-- [structure.specifications]/3.4: classification of the behavior of a call
with a hardened precondition; a violated one is undefined behavior unless the
implementation is hardened. -/
def HardenedResult.behavior {α : Type} : HardenedResult α → BehaviorClass
  | .undefinedBehavior => .undefined
  | _ => .defined

/-! ## Synopsis vocabulary -/

/-- Names of the members declared in the synopses of
[expected.object.general] and [expected.void.general]. -/
inductive MemberName where
  | ctor | dtor | assign | emplace | swap | friendSwap
  | arrow | star | operatorBool | hasValue | hasError | value | error
  | valueOr | errorOr | andThen | orElse | transform | transformError | eq
  deriving Repr, DecidableEq

/-- [expected.object.general] synopsis: Parameter shapes that distinguish the overloads in the synopses. -/
inductive ParamShape where
  /-- `()`. -/
  | none
  /-- `(const expected&)`. -/
  | copy
  /-- `(expected&&)`. -/
  | move
  /-- `(const expected<U, G>&)`. -/
  | convCopy
  /-- `(expected<U, G>&&)`. -/
  | convMove
  /-- `(U&&)`. -/
  | forward
  /-- `(const unexpected<G>&)`. -/
  | unexCopy
  /-- `(unexpected<G>&&)`. -/
  | unexMove
  /-- `(in_place_t, Args&&...)` or `(in_place_t)`. -/
  | inPlace
  /-- `(in_place_t, initializer_list<U>, Args&&...)`. -/
  | inPlaceIl
  /-- `(unexpect_t, Args&&...)`. -/
  | unexpect
  /-- `(unexpect_t, initializer_list<U>, Args&&...)`. -/
  | unexpectIl
  /-- `(Args&&...)`. -/
  | args
  /-- `(initializer_list<U>, Args&&...)`. -/
  | ilArgs
  /-- `(expected&)`. -/
  | self
  /-- `(expected& x, expected& y)`. -/
  | selfSelf
  /-- `(F&& f)`. -/
  | callable
  /-- `(const expected& x, const expected<T2, E2>& y)`. -/
  | eqExpected
  /-- `(const expected& x, const T2& v)`. -/
  | eqValue
  /-- `(const expected& x, const unexpected<E2>& e)`. -/
  | eqUnexpected
  deriving Repr, DecidableEq

/-- The cv- and ref-qualification of a member function declaration
([dcl.fct]); `none` for non-member (friend) and unqualified functions. -/
inductive ThisQual where
  | none | const | lref | constLref | rref | constRref
  deriving Repr, DecidableEq

/-- [expected.object.general] synopsis: How an `explicit`-specifier or `noexcept`-specifier appears in a synopsis
declaration: absent, unconditional, or dependent ("see below" or an
expression of the template parameters). -/
inductive SpecKind where
  | absent | always | conditional
  deriving Repr, DecidableEq

/-- One declaration of a synopsis. Every member of both synopses is
`constexpr`; `freestandingDeleted` records the `// freestanding-deleted`
comment ([freestanding.item]). -/
structure MemberDecl where
  name : MemberName
  params : ParamShape
  qual : ThisQual := .none
  explicit : SpecKind := .absent
  noexcept : SpecKind := .absent
  constexpr : Bool := true
  freestandingDeleted : Bool := false
  deriving Repr, DecidableEq

end CppStd.Utilities.Part05
