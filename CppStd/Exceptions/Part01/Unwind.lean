import CppStd.Core
import CppStd.Exceptions.Part01.Types
import CppStd.Exceptions.Part01.Grammar

/-!
# [except.ctor] Stack unwinding
-/

namespace CppStd.Exceptions.Part01

open CppType QualType

/-! ## Sequencing ([except.pre]/5) -/

/-- [except.pre]/5: in Clause [except], "before" and "after" refer to the
"sequenced before" relation of [intro.execution], here a parameter of the
statements that use it. -/
structure Sequencing (α : Type) where
  /-- `before x y`: `x` is sequenced before `y`. -/
  before : α → α → Prop
  /-- Irreflexive ([intro.execution]/3). -/
  irrefl : ∀ x, ¬ before x x
  /-- Transitive ([intro.execution]/3). -/
  trans : ∀ x y z, before x y → before y z → before x z

namespace Sequencing

/-- The empty sequencing relation on `α`: nothing is sequenced before anything. -/
def empty (α : Type) : Sequencing α where
  before _ _ := False
  irrefl _ := id
  trans _ _ _ h := h.elim

end Sequencing

/-! ## Objects destroyed by unwinding ([except.ctor]/1–2) -/

/-- An object with automatic storage duration that was constructed since the
try block was entered. -/
structure LiveObject where
  /-- Identity of the object. -/
  id : Nat
  /-- Order of completion of the object's construction among the live objects. -/
  completedAt : Nat
  /-- Whether the object has been constructed ([except.ctor]/2). -/
  constructed : Bool
  /-- Whether the object has already been destroyed ([except.ctor]/2). -/
  destroyed : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [except.ctor]/1: as control passes from the point where an exception is
thrown to a handler, objects are destroyed by a process called stack
unwinding. [except.ctor]/2: each object with automatic storage duration is
destroyed if it has been constructed, but not yet destroyed, since the try
block was entered; the objects are destroyed in the reverse order of the
completion of their construction. -/
def isLive (o : LiveObject) : Bool := o.constructed && !o.destroyed

def unwindOrder (objects : List LiveObject) : List LiveObject :=
  (objects.filter isLive).reverse

/-- Only constructed, not-yet-destroyed objects are destroyed, and the list is
the reversal of the live objects in order of completion. -/
theorem unwindOrder_mem (objects : List LiveObject) (o : LiveObject) :
    o ∈ unwindOrder objects ↔ o.constructed = true ∧ o.destroyed = false ∧ o ∈ objects := by
  simp only [unwindOrder, List.mem_reverse, List.mem_filter, isLive, Bool.and_eq_true, Bool.not_eq_true',
    and_comm (a := o.constructed = true), and_assoc, and_left_comm]

/-- The unwinding order is the reverse of the completion order: applying it
twice recovers the live objects in order of completion. -/
theorem unwindOrder_reverse (objects : List LiveObject) :
    (unwindOrder objects).reverse = objects.filter isLive := by
  simp [unwindOrder]

/-- The situation of [except.ctor]/2: the destruction of temporaries or local
variables for a `return` statement ([stmt.return]) or the evaluation of
postcondition assertions of the enclosing function ([expr.call]) exits via an
exception; then the destructor for the returned object (if any) is also
invoked. -/
structure UnwindContext where
  /-- Automatic objects constructed since the try block was entered, in order
  of completion of construction; those already destroyed are marked so. -/
  live : List LiveObject
  /-- The returned object, if its destruction sequence exited via an
  exception; its construction completed last. -/
  returnedObject : Option LiveObject

/-- The objects destroyed by the unwinding of [except.ctor]/2, in order. -/
def unwind (c : UnwindContext) : List LiveObject :=
  match c.returnedObject with
  | some r => if isLive r then r :: (c.live.filter isLive).reverse else (c.live.filter isLive).reverse
  | none => (c.live.filter isLive).reverse

/-- The unwinding is the reverse-order destruction of the live objects, with
the returned object (whose construction completed last) first. -/
theorem unwind_eq_unwindOrder (c : UnwindContext) :
    unwind c = unwindOrder (c.live ++ c.returnedObject.toList) := by
  simp only [unwind, unwindOrder]
  cases c.returnedObject with
  | none => simp
  | some r =>
      cases hr : isLive r <;>
        simp [List.filter_append, List.reverse_append, hr]

/-- A returned object still constructed and not destroyed is destroyed first by
the unwinding, since its construction completed last. -/
theorem unwind_returnedFirst (r : LiveObject) (hlive : isLive r = true) :
    (unwind ⟨[], some r⟩).head? = some r := by
  simp [unwind, hlive]

/-- The other live objects follow the returned object in the unwinding order. -/
theorem unwind_returned_cons (c : UnwindContext) (r : LiveObject) (hlive : isLive r = true) :
    unwind ⟨c.live, some r⟩ = r :: (c.live.filter isLive).reverse := by
  simp [unwind, hlive]

/-! ## Examples of [except.ctor]/2 -/

/-- `A a;` -/
def objA : LiveObject := ⟨1, 0, true, false⟩
/-- `Y y;` -/
def objY : LiveObject := ⟨2, 1, true, false⟩
/-- `A b;` -/
def objB : LiveObject := ⟨3, 2, true, false⟩
/-- the returned object of `return {};` at `#1` -/
def objR : LiveObject := ⟨4, 3, true, false⟩

/-- The example of [except.ctor]/2: at `#1` the returned object is constructed;
then `b` is destroyed by the `return` statement, then `y`, whose destructor
throws and causes stack unwinding. The unwinding destroys the returned object,
then `a`. -/
example : unwind ⟨[objA, objY, objB, objR], none⟩ = [objR, objB, objY, objA] := by decide

/-- Once `b` and `y` have been (partially) destroyed, the unwinding destroys
`r` and then `a`. -/
example :
    unwind ⟨[objA, { objY with destroyed := true }, { objB with destroyed := true }, objR], none⟩
      = [objR, objA] := by decide

/-! ## Failed initialization and failed destruction ([except.ctor]/3) -/

/-- Where the initialization of a subobject is specified; the list of
[except.ctor]/3 that makes a subobject "known to be initialized". -/
inductive InitSpecification where
  /-- [class.base.init]: initialization by constructor. -/
  | byConstructor
  /-- [class.copy.ctor]: defaulted copy/move constructor. -/
  | byDefaultedCopyMove
  /-- [class.inhctor.init]: inherited constructor. -/
  | byInheritedConstructor
  /-- [dcl.init.aggr]: aggregate initialization. -/
  | aggregate
  /-- [expr.prim.lambda.capture]: the closure object of a lambda-expression. -/
  | lambdaCapture
  /-- [dcl.init.general]: default-, value- or direct-initialization of an array. -/
  | arrayDefault
  /-- Anything else: not covered by the list. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A subobject of an object being initialized. -/
structure Subobject where
  /-- Whether the subobject is an anonymous union member ([class.anonymous.union-]). -/
  isAnonymousUnionMember : Bool
  /-- Where its initialization is specified. -/
  initSpec : InitSpecification
  /-- Whether its initialization has completed ([dcl.init]). -/
  initCompleted : Bool
  /-- Order of completion of its initialization among the subobjects. -/
  completedAt : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [except.ctor]/3: a subobject is *known to be initialized* if it is not an
anonymous union member and its initialization is specified in one of the
clauses listed. -/
def knownToBeInitialized (s : Subobject) : Bool :=
  !s.isAnonymousUnionMember && s.initSpec != InitSpecification.other

/-- How an object's initialization was performed. -/
inductive InitKind where
  /-- By a delegating constructor ([class delegating.ctor]): excluded from [except.ctor]/3's first rule. -/
  | delegating
  /-- Any other initialization. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [except.ctor]/3: if the initialization of an object other than by a
delegating constructor is terminated by an exception, the destructor is
invoked for each of the object's subobjects that were known to be initialized
and whose initialization has completed; the subobjects are destroyed in the
reverse order of the completion of their construction. -/
def destroyOnFailedInit (kind : InitKind) (subs : List Subobject) : List Subobject :=
  if kind == InitKind.delegating then []
  else (subs.filter fun s => knownToBeInitialized s && s.initCompleted).reverse

/-- The destructors invoked on a failed initialization are exactly the
subobjects known to be initialized whose initialization completed. -/
theorem mem_destroyOnFailedInit (kind : InitKind) (subs : List Subobject) (s : Subobject) :
    s ∈ destroyOnFailedInit kind subs ↔
      kind ≠ InitKind.delegating ∧ knownToBeInitialized s ∧ s.initCompleted = true ∧ s ∈ subs := by
  simp only [destroyOnFailedInit, beq_iff_eq]
  cases kind <;> simp [List.mem_filter, and_comm (a := knownToBeInitialized s), and_assoc, and_left_comm]

/-- Reverse order of completion: if two destroyed subobjects have distinct
completion times, the one completed later is destroyed first. -/
theorem destroyOnFailedInit_reverse_order (kind : InitKind) (subs : List Subobject) :
    kind ≠ InitKind.delegating →
      (destroyOnFailedInit kind subs).reverse = subs.filter fun s => knownToBeInitialized s && s.initCompleted := by
  intro h
  simp [destroyOnFailedInit, h]

/-! ## Destructors terminated by an exception ([except.ctor]/3) -/

/-- One destructor invocation of an object and its subobjects. -/
inductive DtorInvocation where
  /-- The body of the object's destructor ([class.dtor]). -/
  | body
  /-- The destructor of a subobject. -/
  | subobject (s : Subobject)
  deriving Repr, DecidableEq, Inhabited

/-- The destructor invocations performed for an object with subobjects `subs`
(in order of completion of construction): the body, then the subobjects'
destructors in reverse order of completion ([class.dtor]/?). -/
def destructorInvocations (subs : List Subobject) : List DtorInvocation :=
  [.body] ++ subs.reverse.map DtorInvocation.subobject

/-- [except.ctor]/3: if the destructor of an object is terminated by an
exception, each destructor invocation that would be performed after executing
the body of the destructor and that has not yet begun execution is performed:
the invocations following the one that exited via the exception. -/
def invocationsRemaining (subs : List Subobject) (failed : Nat) : List DtorInvocation :=
  (destructorInvocations subs).drop (failed + 1)

/-- If the body exits via an exception, every subobject destructor is performed. -/
theorem invocationsRemaining_body (subs : List Subobject) :
    invocationsRemaining subs 0 = subs.reverse.map DtorInvocation.subobject := by
  simp [invocationsRemaining, destructorInvocations]

/-- The remaining invocations are a suffix of the full sequence, so they are
performed in the reverse order of the completion of construction. -/
theorem invocationsRemaining_suffix (subs : List Subobject) (failed : Nat) :
    ∃ pre, pre ++ invocationsRemaining subs failed = destructorInvocations subs :=
  ⟨(destructorInvocations subs).take (failed + 1), List.take_append_drop _ _⟩

/-- [except.ctor]/3: such destruction is sequenced before entering a handler
of the function-try-block of the constructor or destructor, if any. -/
inductive UnwindEvent where
  /-- A subobject's destructor is invoked. -/
  | destroys (s : Subobject)
  /-- The body of the object's destructor is executed. -/
  | body
  /-- A handler of the function-try-block is entered. -/
  | entersHandler
  deriving Repr, DecidableEq, Inhabited

/-- All destruction performed because an initialization or a destructor was
terminated by an exception is sequenced before entering a handler of the
function-try-block. -/
def destructionBeforeHandler (S : Sequencing UnwindEvent) (subs : List Subobject) : Prop :=
  (∀ s ∈ destroyOnFailedInit InitKind.other subs, S.before (.destroys s) .entersHandler) ∧
    (∀ i ∈ invocationsRemaining subs 0, match i with
      | .subobject s => S.before (.destroys s) .entersHandler
      | .body => S.before .body .entersHandler)

/-! ## Delegating constructors ([except.ctor]/4) -/

/-- [except.ctor]/4: if the compound-statement of the function-body of a
delegating constructor for an object exits via an exception, the object's
destructor is invoked, and this destruction is sequenced before entering a
handler of the function-try-block of the delegating constructor for that
object, if any. -/
structure DelegatingCtorFailure where
  /-- Whether the compound-statement exited via an exception. -/
  bodyExitsViaException : Bool

/-- The object's destructor is invoked exactly when the body exits via an exception. -/
def delegatingDestructorInvoked (f : DelegatingCtorFailure) : Bool := f.bodyExitsViaException

/-- [except.ctor]/5 (note): if the object was allocated by a new-expression
([expr.new]), the matching deallocation function
([basic.stc.dynamic.deallocation]), if any, is called to free the storage. -/
def deallocationOnFailedConstruction (allocatedByNew : Bool)
    (matchingDeallocation : Option EntityId) : Option EntityId :=
  if allocatedByNew then matchingDeallocation else none

example : deallocationOnFailedConstruction true (some (.mk 3)) = some (.mk 3) := by decide
example : deallocationOnFailedConstruction false (some (.mk 3)) = none := by decide
example : deallocationOnFailedConstruction true none = none := by decide

/-! ## Checks ([except.ctor]/3) -/

/-- A subobject initialized by a constructor, fully initialized. -/
def sub1 : Subobject := ⟨false, .byConstructor, true, 0⟩
/-- A defaulted-copy-initialized subobject, fully initialized. -/
def sub2 : Subobject := ⟨false, .byDefaultedCopyMove, true, 1⟩
/-- A subobject whose initialization did not complete. -/
def sub3 : Subobject := ⟨false, .aggregate, false, 2⟩
/-- An anonymous union member, fully initialized: not known to be initialized. -/
def sub4 : Subobject := ⟨true, .lambdaCapture, true, 3⟩
/-- A subobject with no listed initialization. -/
def sub5 : Subobject := ⟨false, .other, true, 4⟩

example : knownToBeInitialized sub1 = true := by decide
example : knownToBeInitialized sub3 = true := by decide -- known, but not completed
example : knownToBeInitialized sub4 = false := by decide
example : knownToBeInitialized sub5 = false := by decide

/-- The destructors invoked when the initialization of `[sub1..sub5]` is
terminated by an exception: `sub2` then `sub1` (reverse order of completion). -/
example : destroyOnFailedInit .other [sub1, sub2, sub3, sub4, sub5] = [sub2, sub1] := by decide

/-- No destruction for a failed delegating initialization. -/
example : destroyOnFailedInit .delegating [sub1, sub2, sub3, sub4, sub5] = [] := by decide

/-- If the destructor body throws, all subobject destructors are performed. -/
example : invocationsRemaining [sub1, sub2] 0 = [.subobject sub2, .subobject sub1] := by decide

/-- If the first subobject destructor (`sub2`) throws, `sub1`'s is still performed. -/
example : invocationsRemaining [sub1, sub2] 1 = [.subobject sub1] := by decide

/-- Virtual base class subobjects ([except.ctor]/3 note) are included when the
initialization is for a complete object: here `vb` initialized by constructor. -/
def vb : Subobject := ⟨false, .byConstructor, true, 0⟩
example : destroyOnFailedInit .other [vb, sub1] = [sub1, vb] := by decide

end CppStd.Exceptions.Part01
