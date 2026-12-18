import CppStd.Classes.Part03.InhCtor

/-!
# [class.cdtor] Construction and destruction
-/

namespace CppStd.Classes.Part03

open Program

/-! ## Member access before construction and after destruction -/

/-- [class.cdtor]/1: for an object with a non-trivial constructor, referring to
any non-static member or base class of the object before the constructor
begins execution has undefined behavior (`class.cdtor.before.ctor`). -/
def memberAccessBeforeCtor (nonTrivialCtor : Bool) (refersBeforeStart : Bool) : BehaviorClass :=
  if nonTrivialCtor && refersBeforeStart then .undefined else .defined

/-- [class.cdtor]/1: for an object with a non-trivial destructor, referring to
any non-static member or base class of the object after the destructor
finishes execution has undefined behavior (`class.cdtor.after.dtor`). -/
def memberAccessAfterDtor (nonTrivialDtor : Bool) (refersAfterEnd : Bool) : BehaviorClass :=
  if nonTrivialDtor && refersAfterEnd then .undefined else .defined

@[simp] theorem memberAccessBeforeCtor_ub :
    memberAccessBeforeCtor true true = .undefined := by decide
@[simp] theorem memberAccessBeforeCtor_trivial :
    memberAccessBeforeCtor false true = .defined := by decide
@[simp] theorem memberAccessAfterDtor_ub : memberAccessAfterDtor true true = .undefined := by decide
@[simp] theorem memberAccessAfterDtor_trivial : memberAccessAfterDtor false true = .defined := by decide

/-- [class.cdtor]/2: during the initialization of an object, if the value of
any of its subobjects or any element of its object representation is accessed
through a glvalue that is not obtained, directly or indirectly, from the
constructor's `this` pointer, the value thus obtained is unspecified. -/
def accessDuringInitialization (viaThis : Bool) : BehaviorClass :=
  if viaThis then .defined else .unspecified

@[simp] theorem accessDuringInitialization_via_this : accessDuringInitialization true = .defined := by
  decide
@[simp] theorem accessDuringInitialization_other : accessDuringInitialization false = .unspecified := by
  decide

/-- [class.cdtor]/2 (note): the example `struct C; void no_opt(C*); struct C {
int c; C() : c(1) { no_opt(this); } }` has unspecified value if `no_opt`
inspects `c` through `this` during the mem-initializer evaluation. -/
def note_example_c : BehaviorClass := accessDuringInitialization false

theorem note_example_c_unspecified : note_example_c = .unspecified := by decide

/-! ## Base class conversions during construction -/

/-- The construction state of a subobject. -/
inductive ConstructionState where
  /-- Not yet begun. -/
  | notBegun
  /-- Construction in progress. -/
  | inProgress
  /-- Construction complete. -/
  | complete
  deriving Repr, DecidableEq, Inhabited

/-- [class.cdtor]/3: to explicitly or implicitly convert a pointer (glvalue)
referring to an object of class `X` to a pointer (reference) to a direct or
indirect base class `B` of `X`, the construction of `B` must have completed,
otherwise the conversion has undefined behavior. -/
def baseConversionBehavior (state : ConstructionState) : BehaviorClass :=
  match state with
  | .complete => .defined
  | .notBegun | .inProgress => .undefined

/-- The resulting pointer points to the base class subobject of the object
under construction (when the conversion is well-defined). -/
def baseConversionResult (state : ConstructionState) (x : EntityId) : Option EntityId :=
  if state = .complete then some x else none

@[simp] theorem baseConversion_complete : baseConversionBehavior .complete = .defined := rfl
@[simp] theorem baseConversion_inProgress : baseConversionBehavior .inProgress = .undefined := rfl
@[simp] theorem baseConversion_notBegun : baseConversionBehavior .notBegun = .undefined := rfl

/-- If the construction state is not complete the conversion yields no
well-defined result and is undefined behavior. -/
theorem baseConversion_incomplete (s : ConstructionState) (h : s ≠ .complete) (x : EntityId) :
    baseConversionBehavior s = .undefined ∧ baseConversionResult s x = none := by
  cases s
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd rfl h

/-! ## Virtual calls during construction and destruction ([class.cdtor]/4) -/

/-- How a virtual function call names its object. -/
inductive CallForm where
  /-- Called on `this` implicitly, or through a pointer derived from `this`. -/
  | viaThis
  /-- Explicit class member access `p->f()` / qualification. -/
  | explicitMemberAccess (objectIsUnderConstruction : Bool)
  /-- `dynamic_cast` / `typeid` style use of an operand not derived from `this`. -/
  | foreignOperand (isBaseOfCtorClass : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- The function called is the final overrider in the constructor's or
destructor's class, not one overriding it in a more-derived class. -/
def finalOverrider (ctorClass : EntityId) (_overriderInDerived : EntityId) : EntityId := ctorClass

@[simp] theorem finalOverrider_ctor_class (c d : EntityId) : finalOverrider c d = c := rfl

/-- [class.cdtor]/4: if a virtual function is called during construction or
destruction and the object is the object under construction or destruction,
the final overrider in the constructor's/destructor's class is called; with
explicit class member access and an object expression that does not refer to
the object under construction or destruction (or a base of it), or via a
`dynamic_cast`/`typeid` operand that is not the object or a base of it, the
program has undefined behavior. -/
def virtualCallDuringConstruction : CallForm → BehaviorClass
  | .viaThis => .defined
  | .explicitMemberAccess true => .defined
  | .explicitMemberAccess false => .undefined
  | .foreignOperand true => .defined
  | .foreignOperand false => .undefined

@[simp] theorem virtualCall_viaThis : virtualCallDuringConstruction .viaThis = .defined := rfl
@[simp] theorem virtualCall_explicitSelf : virtualCallDuringConstruction (.explicitMemberAccess true) = .defined := rfl
@[simp] theorem virtualCall_explicitForeign : virtualCallDuringConstruction (.explicitMemberAccess false) = .undefined := rfl

/-- [class.cdtor]/5: if the operand of `typeid` refers to the object under
construction or destruction and the static type of the operand is a (possibly
cv-qualified) base class of the constructor's or destructor's class,
`typeid` yields the `std::type_info` object representing the constructor or
destructor's class. -/
def typeidDuringConstruction (operandIsUnderConstruction : Bool) (staticTypeIsBase : Bool)
    (ctorClass : EntityId) : Option EntityId :=
  if operandIsUnderConstruction && staticTypeIsBase then some ctorClass else none

@[simp] theorem typeid_ctor_class (c : EntityId) : typeidDuringConstruction true true c = some c := by
  simp [typeidDuringConstruction]

/-- Likewise `dynamic_cast`, when used in a constructor or destructor (or a
function called from one) with the operand pointing to the object under
construction or destruction, refers to the constructor or destructor's class. -/
def dynamicCastDuringConstruction (operandIsUnderConstruction : Bool) (ctorClass : EntityId) :
    Option EntityId :=
  if operandIsUnderConstruction then some ctorClass else none

/-- The example of [class.cdtor]/4: `struct V { virtual void f(); }; struct A : virtual V
{ virtual void f(); }; struct B : virtual V { virtual void g(); void h(); };
struct D : A, B { void h(); };` — calls in `D::h` through `this`-derived
pointers call `B::g`/the `V`-base `f`, never `D::g`. -/
def note_example_h (form : CallForm) : BehaviorClass := virtualCallDuringConstruction form

theorem note_example_h_via_this : note_example_h .viaThis = .defined := rfl

/-- Example ([class.cdtor]/4): a call through a pointer whose type is not a
base of the constructor's class, e.g. `a->f()` where `a` points to an `A`
subobject used as a `B`, has undefined behavior. -/
theorem note_example_a_f_undefined : note_example_h (.explicitMemberAccess false) = .undefined := rfl

/-! ## [class.cdtor]/6: example (`V`, `A`, `B`, `D`) -/

/-- Example ([class.cdtor]/6): `struct V { virtual void f(); }; struct A :
virtual V { }; struct B : virtual V { B(V*, A*); }; struct D : A, B
{ D() : B((A*)this, this) { } };` — in `B::B(V* v, A* a)` the operands
derived from `this` of the object under construction (`*v`, the `V` base of
`B`) yield well-defined results for `typeid` and `dynamic_cast`, while `*a`
and `a` (an `A*` whose `A` is not a base of `B`) give undefined behavior. -/
inductive ExOperand where
  /-- `*this` / `this`. -/
  | this
  /-- `*v`: `v` points to the `V` virtual base of the object under construction. -/
  | vBase
  /-- `*a`: `a` points to an `A` that is not a base of the constructor's class `B`. -/
  | aForeign
  deriving Repr, DecidableEq, Inhabited

def example_typeid (o : ExOperand) : BehaviorClass :=
  match o with
  | .this | .vBase => .defined
  | .aForeign => .undefined

/-- `typeid(*v)` yields `type_info` for `B`, the constructor's class, since
`V` is a base of `B` and `*v` designates the object under construction. -/
theorem example_typeid_v (b : EntityId) : typeidDuringConstruction true true b = some b := by
  simp [typeidDuringConstruction]

/-- `typeid(*a)` has undefined behavior: `A` is not a base of `B`. -/
theorem example_typeid_a_undefined : example_typeid .aForeign = .undefined := rfl

/-- `dynamic_cast<B*>(v)` is well-defined and yields `B*` (the constructor's
class); `dynamic_cast<B*>(a)` has undefined behavior. -/
def example_dynamic_cast (o : ExOperand) : BehaviorClass := example_typeid o

theorem example_dynamic_cast_v_defined : example_dynamic_cast .vBase = .defined := rfl
theorem example_dynamic_cast_a_undefined : example_dynamic_cast .aForeign = .undefined := rfl

end CppStd.Classes.Part03
