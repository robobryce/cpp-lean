import CppStd.Ub.Part01.StmtDcl

/-!
# Annex [ub.class]: undefined behavior in [class]
-/

namespace CppStd.Ub.Part01

/-- The hierarchy of the examples of [ub:class.cdtor.*]:
`V` is a virtual base of `A` and of `B`; `D : A, B`. -/
def hierV : ClassHierarchy :=
  .mk' [{ derived := ⟨1⟩, base := ⟨0⟩, virtual := true },   -- A : virtual V
         { derived := ⟨2⟩, base := ⟨0⟩, virtual := true },   -- B : virtual V
         { derived := ⟨3⟩, base := ⟨1⟩, virtual := false },  -- D : A
         { derived := ⟨3⟩, base := ⟨2⟩, virtual := false }]  -- D : B
    (fun e => match e.id with | 3 => 2 | 1 | 2 => 1 | _ => 0) (by decide)

/-- Class ids of the example: `V = 0`, `A = 1`, `B = 2`, `D = 3`. -/
def V : EntityId := ⟨0⟩
def A : EntityId := ⟨1⟩
def B : EntityId := ⟨2⟩
def D : EntityId := ⟨3⟩

/-- `V` is a base of `B`, `A` is not. -/
example : isBaseOrSelf hierV B V = true := by decide

example : isBaseOrSelf hierV B A = false := by decide

/-- `V` is a virtual base of `B`. -/
example : isVirtualBaseOf hierV B V = true := by decide

/-- `A` is a base of `D`. -/
example : isBaseOrSelf hierV D A = true := by decide

/-! ## [ub:class.dtor.no.longer.exists] and [ub:class.abstract.pure.virtual] -/

/-- [ub:class.dtor.no.longer.exists]/1: once a destructor is invoked for an
object its lifetime has ended; invoking the destructor for an object whose
lifetime has ended is undefined. -/
def dtorTwiceUndefined (o : Object) (dtorInvoked : Bool) : Bool :=
  o.lifetime == .ended && dtorInvoked

/-- The example of [ub:class.dtor.no.longer.exists]/2: `a.~A()` followed by the
implicit destructor call at the end of `main`. -/
example : dtorTwiceUndefined
    { id := 1, ty := .class_ A, cv := {}, storage := { addr := 0, size := 1 }, align := 1, lifetime := .ended, nestedIn := none } true = true := by decide

/-- The first destructor call happens while the object is within its lifetime
and is defined. -/
example : dtorTwiceUndefined
    { id := 1, ty := .class_ A, cv := {}, storage := { addr := 0, size := 1 }, align := 1, lifetime := .within, nestedIn := none } true = false := by decide

/-- [ub:class.abstract.pure.virtual]/1: calling a pure virtual function from a
constructor or destructor of an abstract class is undefined. -/
def pureVirtualCallUndefined (isPure fromCtorOrDtor : Bool) : Bool :=
  isPure && fromCtorOrDtor

/-- The example of [ub:class.abstract.pure.virtual]/2: `B()` calls `f()` where
`f` is pure virtual. -/
example : pureVirtualCallUndefined true true = true := by decide

/-- A non-pure virtual call from a constructor is defined ([class.cdtor]). -/
example : pureVirtualCallUndefined false true = false := by decide

/-! ## [ub:class.base.init.mem.fun] Member functions during base initialization -/

/-- [ub:class.base.init.mem.fun]/1: calling a member function before all the
mem-initializers for base classes have completed, or after base classes have
been destroyed, is undefined; this includes calls in precondition assertions of
the constructor and postcondition assertions of the destructor. -/
def memberCallDuringBaseInitUndefined (phase : Phase) : Bool := !phase.basesReady

/-- The example of [ub:class.base.init.mem.fun]/2: `B() pre(this->f())` runs
before construction starts. -/
example : memberCallDuringBaseInitUndefined .notStarted = true := by decide

/-- `: A(f())` runs while the base `A` is being initialized. -/
example : memberCallDuringBaseInitUndefined .constructingBases = true := by decide

/-- `, j(f())` runs after all base mem-initializers completed: defined. -/
example : memberCallDuringBaseInitUndefined .constructingMembers = false := by decide

/-- `~B() post(this->f())` runs after the bases have been destroyed. -/
example : memberCallDuringBaseInitUndefined .destroyed = true := by decide

/-- In the constructor body the call is defined. -/
example : memberCallDuringBaseInitUndefined .constructed = false := by decide

/-! ## [ub:class.cdtor.before.ctor], [ub:class.cdtor.after.dtor] -/

/-- [ub:class.cdtor.before.ctor]/1: for an object with a non-trivial
constructor, referring to any non-static member or base class of the object
before the constructor begins execution is undefined. -/
def referBeforeCtorUndefined (trivialCtor : Bool) (phase : Phase) (referred : Bool) : Bool :=
  !trivialCtor && phase == .notStarted && referred

/-- The example of [ub:class.cdtor.before.ctor]/2: `Y() : p(&x.j)` where `x`
is a member of non-trivial class type `X`. -/
example : referBeforeCtorUndefined false .notStarted true = true := by decide

/-- A trivially constructible object's members may be referred to before its
constructor would run. -/
example : referBeforeCtorUndefined true .notStarted true = false := by decide

/-- [ub:class.cdtor.after.dtor]/1: for an object with a non-trivial destructor,
referring to any non-static member or base class after the destructor finishes
execution is undefined. -/
def referAfterDtorUndefined (trivialDtor : Bool) (phase : Phase) (referred : Bool) : Bool :=
  !trivialDtor && phase.destructionFinished && referred

/-- The example of [ub:class.cdtor.after.dtor]/2: `px->~X()` then `px->i`. -/
example : referAfterDtorUndefined false .destroyed true = true := by decide

/-- During the destructor body, members still exist. -/
example : referAfterDtorUndefined false .destructorBody true = false := by decide

/-! ## [ub:class.cdtor.convert.pointer], [ub:class.cdtor.form.pointer] -/

/-- [ub:class.cdtor.convert.pointer]/1: converting a pointer to a base class of
an object when construction of that object has not started or destruction has
finished is undefined. -/
def baseConversionDuringCtorUndefined (phase : Phase) : Bool :=
  !phase.constructionStarted || phase.destructionFinished

/-- The example of [ub:class.cdtor.convert.pointer]/2: `E() : D(this)` converts
`E*` to `A*` through the not-yet-constructed `D` subobject. -/
example : baseConversionDuringCtorUndefined .notStarted = true := by decide

/-- After construction started and before destruction finished, the conversion
is defined. -/
example : baseConversionDuringCtorUndefined .constructed = false := by decide

example : baseConversionDuringCtorUndefined .destroyed = true := by decide

/-- [ub:class.cdtor.form.pointer]/1: when forming a pointer to a direct
non-static member of a class, construction must have started and destruction
must not have finished; otherwise undefined. -/
def formMemberPointerUndefined (phase : Phase) : Bool := !phase.membersAlive

/-- The example of [ub:class.cdtor.form.pointer]/2: `B() : p(&a.i)`. -/
example : formMemberPointerUndefined .constructingMembers = false := by decide

/-- Before the constructor starts the pointer may not be formed. -/
example : formMemberPointerUndefined .notStarted = true := by decide

/-! ## [ub:class.cdtor.virtual.not.x] Virtual calls during construction and destruction -/

/-- [ub:class.cdtor.virtual.not.x]/1: a virtual function called from a
constructor or destructor of class `C` on the object `x` under construction or
destruction resolves to the final overrider in `C`. If the call uses an
explicit class member access whose object expression denotes an object that is
neither `x` nor one of its base class subobjects, the behavior is undefined. -/
def virtualCallFromCtorUndefined (_C : EntityId) (objectExprIsXOrBaseOfX : Bool) (viaMemberAccess : Bool) : Bool :=
  viaMemberAccess && !objectExprIsXOrBaseOfX

/-- In the example of [ub:class.cdtor.virtual.not.x]/2, inside `B::B` for a
complete `D` object, `v->g()` has object expression a `V` subobject of the
`B` object `x`: `V` is a base of `B`, so the call is defined and calls
`B::g`. -/
example : virtualCallFromCtorUndefined B (isBaseOrSelf hierV B V) true = false := by decide

/-- `a->f()` has object expression an `A` subobject of the complete `D` object;
`A` is not `B` nor a base of `B`: undefined. -/
example : virtualCallFromCtorUndefined B (isBaseOrSelf hierV B A) true = true := by decide

/-- The functions called are the final overriders in `B`, not in the more
derived `D` ([class.cdtor]/4): the dynamic type of `x` is taken to be the
constructor's class. -/
def effectiveDynamicType (ctorClass : EntityId) (_completeType : EntityId) : EntityId := ctorClass

example : effectiveDynamicType B D = B := rfl

/-- [ub:class.cdtor.typeid]/1: if the operand of `typeid` refers to the object
under construction or destruction and the static type of the operand is neither
the constructor or destructor's class nor one of its bases, the behavior is
undefined. -/
def typeidFromCtorUndefined (ctorClass staticType : EntityId) (refersToX : Bool) : Bool :=
  refersToX && !isBaseOrSelf hierV ctorClass staticType

/-- `typeid(*this)` in `B::B`: the static type is `B`. -/
example : typeidFromCtorUndefined B B true = false := by decide

/-- `typeid(*v)` with static type `V`, a base of `B`: defined, and yields the
`type_info` for the most derived class. -/
example : typeidFromCtorUndefined B V true = false := by decide

/-- `typeid(*a)` with static type `A`, not a base of `B`: undefined. -/
example : typeidFromCtorUndefined B A true = true := by decide

/-- [ub:class.cdtor.dynamic.cast]/1: if the operand of `dynamic_cast` refers to
the object under construction or destruction and the static type of the operand
is not a pointer to or object of the constructor or destructor's own class or
one of its bases, the `dynamic_cast` is undefined. -/
def dynCastFromCtorUndefined (ctorClass staticType : EntityId) (refersToX : Bool) : Bool :=
  refersToX && !isBaseOrSelf hierV ctorClass staticType

/-- `dynamic_cast<B*>(v)`: `V` is a base of `B`: defined, yields `B*`. -/
example : dynCastFromCtorUndefined B V true = false := by decide

/-- `dynamic_cast<B*>(a)`: `A` is not a base of `B`: undefined. -/
example : dynCastFromCtorUndefined B A true = true := by decide

/-- `typeid` and `dynamic_cast` share the same condition on the operand's
static type. -/
theorem typeid_dynCast_same (c t : EntityId) (r : Bool) :
    typeidFromCtorUndefined c t r = dynCastFromCtorUndefined c t r := rfl

/-! ## The entries of [ub.class] -/

/-- The entries of [ub.class]. -/
def classEntries : List UBEntry :=
  [ub "class.dtor.no.longer.exists" "ub.class" (dtorTwiceUndefined
      { id := 1, ty := .class_ A, cv := {}, storage := { addr := 0, size := 1 }, align := 1, lifetime := .ended, nestedIn := none } true = true),
   ub "class.abstract.pure.virtual" "ub.class" (pureVirtualCallUndefined true true = true),
   ub "class.base.init.mem.fun" "ub.class" (memberCallDuringBaseInitUndefined .constructingBases = true),
   ub "class.cdtor.before.ctor" "ub.class" (referBeforeCtorUndefined false .notStarted true = true),
   ub "class.cdtor.after.dtor" "ub.class" (referAfterDtorUndefined false .destroyed true = true),
   ub "class.cdtor.convert.pointer" "ub.class" (baseConversionDuringCtorUndefined .notStarted = true),
   ub "class.cdtor.form.pointer" "ub.class" (formMemberPointerUndefined .notStarted = true),
   ub "class.cdtor.virtual.not.x" "ub.class" (virtualCallFromCtorUndefined B (isBaseOrSelf hierV B A) true = true),
   ub "class.cdtor.typeid" "ub.class" (typeidFromCtorUndefined B A true = true),
   ub "class.cdtor.dynamic.cast" "ub.class" (dynCastFromCtorUndefined B A true = true)]

theorem classEntries_section : ∀ e ∈ classEntries, e.annexSection = "ub.class" := by
  intro e he
  simp only [classEntries, List.mem_cons] at he
  repeat' (rcases he with rfl | he)
  all_goals first | rfl | simp_all

end CppStd.Ub.Part01
