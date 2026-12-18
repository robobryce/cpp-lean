import CppStd.Core
import CppStd.Threads.Part08.Exec
import CppStd.Threads.Part08.Protectable

/-!
# Class template `rcu_obj_base` ([saferecl.rcu.base])

The abstract state of an `rcu_obj_base<T, D>` base subobject is its private
`D deleter` plus whether `retire` has already been invoked on the complete
object (the precondition says "at most once"). Deleters are modelled by the
operations the draft requires of them ([func.require],
[cpp17.defaultconstructible], [cpp17.moveassignable], [cpp17.moveconstructible]).
-/

namespace CppStd.Threads.Part08

/-- A pointer value (`T*`, `addressof(x)`), modelled as an object identity. -/
abbrev Pointer := Nat

/-- Exceptions that can escape an evaluation, modelled as tags
([except.handle]); `bad_alloc` ([new.bad.alloc]). -/
inductive Exception where
  | bad_alloc
  /-- Any other exception, identified by a tag. -/
  | other (tag : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Result of an evaluation that may exit via an exception. -/
inductive Outcome (α : Type) where
  | ok (a : α)
  | throws (e : Exception)
  deriving Repr

/-- Identity of a domain's queue of scheduled evaluations; the scheduled
evaluation of `deleter(addressof(x))` is modelled by the pointer and the
deleter value used ([saferecl.rcu.base]/9). -/
structure ScheduledEval (D : Type) where
  /-- `addressof(x)`. -/
  ptr : Pointer
  /-- The `deleter` member at the time of the evaluation. -/
  del : D
  deriving Repr

/-- [saferecl.rcu.base]/9, [saferecl.rcu.domain.func]: "may invoke scheduled
evaluations in `dom`": any subset of the pending evaluations may be removed
(and each is evaluated at most once), the rest stay pending in order. -/
def MayInvoke (D : Type) (before after : List (ScheduledEval D)) : Prop :=
  after.Sublist before

/-- The operations that `D` must provide ([saferecl.rcu.base]/5–/6):
a function object type for which `d(ptr)` is valid, meeting
`Cpp17DefaultConstructible` and `Cpp17MoveAssignable`; and for `rcu_retire`,
`Cpp17MoveConstructible` and `Cpp17Destructible`. Move operations may exit
via an exception; the preconditions of `retire` exclude that. -/
structure DeleterOps (D : Type) where
  /-- `D()` ([cpp17.defaultconstructible]). -/
  default : D
  /-- Move construction `D(std::move(d))` ([cpp17.moveconstructible]). -/
  moveCtor : D → Outcome D
  /-- Move assignment `target = std::move(source)` yielding the new value of
  the target ([cpp17.moveassignable]). -/
  moveAssign : D → D → Outcome D
  /-- The call `d(ptr)`. -/
  call : D → Pointer → Outcome Unit

namespace Outcome

/-- The evaluation did not exit via an exception. -/
def isOk : Outcome α → Bool
  | ok _ => true
  | throws _ => false

theorem isOk_eq_true_iff {α : Type} {o : Outcome α} : o.isOk = true ↔ ∃ a, o = ok a := by
  cases o with
  | ok a => simp [Outcome.isOk]
  | throws e => simp [Outcome.isOk]

end Outcome

namespace DeleterOps

/-- `D` is trivially copyable: move operations are the identity and never
throw (a leaf fact for the trivial-copyability model of `Protectable.lean`). -/
def Trivial (ops : DeleterOps D) : Prop :=
  (∀ d, ops.moveCtor d = .ok d) ∧ (∀ a b, ops.moveAssign a b = .ok b)

end DeleterOps

/-- [saferecl.rcu.base]/5: `D` shall meet the requirements for
`Cpp17DefaultConstructible` and `Cpp17MoveAssignable`: default-constructibility
is owned by the library clauses and is a parameter; move-assignment is
modelled by the total `moveAssign` of `DeleterOps`. -/
structure RcuDeleterTypeReqs (D : Type) (ops : DeleterOps D) : Type where
  /-- [cpp17.defaultconstructible] for `D`: `D()` is valid. -/
  defaultConstructible : Prop
  /-- [cpp17.moveassignable]: `d = std::move(d2)` is valid. -/
  moveAssignable : ∀ target source : D, ∃ o, ops.moveAssign target source = o

/-- The move-assignment requirement holds for every `DeleterOps`. -/
theorem rcuDeleterMoveAssignable (D : Type) (ops : DeleterOps D) :
    ∀ target source : D, ∃ o, ops.moveAssign target source = o :=
  fun _ _ => ⟨_, rfl⟩

/-! ## [saferecl.rcu.base]/1: synopsis -/

/-- Abstract state of an `rcu_obj_base<T, D>` subobject: the private
`D deleter` and whether `retire` has been invoked on the complete object. -/
structure RcuObjBaseState (D : Type) where
  /-- `D @exposid{deleter}@` (exposition only). -/
  deleter : D
  /-- Whether `retire` has been invoked on the complete object `x` of which
  `*this` is a base class subobject. -/
  retired : Bool := false
  deriving Repr

/-- The special member functions of `rcu_obj_base<T, D>` (synopsis): the
default constructor, copy/move constructors, copy/move assignments and
destructor are all defaulted; `rcu_obj_base` has no other public members
than `retire`. -/
structure RcuObjBaseMembers where
  /-- `rcu_obj_base() = default` -/
  defaultCtor : Bool := true
  /-- `rcu_obj_base(const rcu_obj_base&) = default` -/
  copyCtor : Bool := true
  /-- `rcu_obj_base(rcu_obj_base&&) = default` -/
  moveCtor : Bool := true
  /-- `rcu_obj_base& operator=(const rcu_obj_base&) = default` -/
  copyAssign : Bool := true
  /-- `rcu_obj_base& operator=(rcu_obj_base&&) = default` -/
  moveAssign : Bool := true
  /-- `~rcu_obj_base() = default` -/
  dtor : Bool := true
  /-- The `deleter` member is private. -/
  deleterPrivate : Bool := true
  deriving Repr, DecidableEq

/-- [saferecl.rcu.base]/1 synopsis: all special members defaulted. -/
def rcuObjBaseMembers : RcuObjBaseMembers where

/-- [saferecl.rcu.base]/2: the behavior of a program that adds specializations
for `rcu_obj_base` is undefined. -/
def rcuObjBaseProgramBehavior (addsSpecializations : Bool) : BehaviorClass :=
  if addsSpecializations then .undefined else .defined

example : rcuObjBaseProgramBehavior true = .undefined := by simp [rcuObjBaseProgramBehavior]

/-- [saferecl.rcu.base]/4: `T` may be an incomplete type; it shall be complete
before any member of the resulting specialization is referenced. -/
def CompleteBeforeMemberReference (_T : ClassType) (complete : Bool) (memberReferenced : Bool) :
    Prop := memberReferenced → complete = true

/-! ## `rcu_obj_base<T, D>::retire` ([saferecl.rcu.base]/7–/9) -/

/-- A base class subobject reference: `*this` together with the complete
object `x` of type `T` that contains it. -/
structure BaseSubobject (T : ClassType) where
  /-- The complete object. -/
  complete : Pointer
  /-- `x` is of type `T` and `*this` is a base class subobject of `x`. -/
  isBaseOf : Pointer → Prop

/-- [saferecl.rcu.base]/7–/8: Mandates and Preconditions of `retire(d, dom)`
on the subobject `this` with state `s`. -/
structure RetirePre (T : ClassType) (D : Type) (ops : DeleterOps D)
    (this : BaseSubobject T) (s : RcuObjBaseState D) (d : D) : Prop where
  /-- Mandates: `T` is an rcu-protectable type. -/
  protectable : isRcuProtectable T = true
  /-- `*this` is a base class subobject of an object `x` of type `T`. -/
  isBase : this.isBaseOf this.complete
  /-- `retire` was not invoked on `x` before. -/
  notRetired : s.retired = false
  /-- The assignment to `deleter` does not exit via an exception. -/
  assignNoThrow : (ops.moveAssign s.deleter d).isOk = true

/-- [saferecl.rcu.base]/9: Effects of `retire` with preconditions `pre` on
state `s` and domain queue `q`: evaluates `deleter = std::move(d)`, schedules
the evaluation of `deleter(addressof(x))` in `dom`, and may invoke scheduled
evaluations in `dom`. -/
structure RetireEffect (D : Type) (ops : DeleterOps D) (x : Pointer)
    (s s' : RcuObjBaseState D) (q q' : List (ScheduledEval D)) (d : D) : Prop where
  /-- `deleter = std::move(d)` was evaluated without exiting via an exception. -/
  deleter' : ops.moveAssign s.deleter d = .ok s'.deleter
  /-- `x` is now retired. -/
  retired' : s'.retired = true
  /-- The evaluation of `deleter(addressof(x))` is scheduled in the domain,
  and some scheduled evaluations (possibly including the new one) may have
  been invoked. -/
  scheduled : MayInvoke D (q ++ [{ ptr := x, del := s'.deleter }]) q'

/-- [saferecl.rcu.base]/9: the behavior is undefined if the scheduled
evaluation exits via an exception. -/
def scheduledEvalBehavior (D : Type) (ops : DeleterOps D) (e : ScheduledEval D) : BehaviorClass :=
  match ops.call e.del e.ptr with
  | .ok _ => .defined
  | .throws _ => .undefined

theorem scheduledEvalBehavior_undefined_iff (D : Type) (ops : DeleterOps D) (e : ScheduledEval D) :
    scheduledEvalBehavior D ops e = .undefined ↔ (ops.call e.del e.ptr).isOk = false := by
  rw [scheduledEvalBehavior]
  cases ops.call e.del e.ptr with
  | ok _ => simp [Outcome.isOk]
  | throws _ => simp [Outcome.isOk]

/-- The note in [saferecl.rcu.base]/9: if scheduled evaluations acquire
resources held across an invocation of `retire` on `dom`, deadlock can occur.
Modelled as a program property with the behavior class the draft attaches to
it (a possibility, not a guarantee). -/
def DeadlockPossible (acquires : Bool) : BehaviorClass :=
  if acquires then .unspecified else .defined

end CppStd.Threads.Part08
