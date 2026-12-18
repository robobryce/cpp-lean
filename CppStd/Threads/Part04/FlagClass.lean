import CppStd.Threads.Part04.FlagSync

/-!
# [atomics.flag]/3–5, /28 and the class synopsis: lock-freedom, class properties, `ATOMIC_FLAG_INIT`
-/

set_option linter.unusedSectionVars false

namespace CppStd.Threads.Part04

/-! ## [atomics.flag]/3: lock-free -/

/-- What an implementation does for a thread executing an operation on an
`atomic_flag` object. -/
inductive StepResult where
  /-- The executing thread is blocked by the implementation
  ([intro.progress]/...: operations that are not lock-free are considered to
  potentially block). -/
  | blocked
  /-- The operation completed with the resulting state and return value. -/
  | done (result : FlagState × Option Bool)

/-- An implementation of the `atomic_flag` operations: for each operation,
object address and state, the outcome for the executing thread. -/
structure FlagImplementation where
  /-- The outcome of executing `op` on the object at address `addr` in state `s`. -/
  step : FlagOp → Nat → FlagState → StepResult
  /-- Whether a thread executing `wait(old, order)` on the object can make
  progress (it may still block by the semantics of `wait` until unblocked). -/
  waitStep : Bool → MemoryOrder → Nat → FlagState → Bool

/-- [atomics.flag]/3: *Operations on an object of type `atomic_flag` shall be
lock-free*: the thread executing the operation is never blocked by the
implementation, so an execution of the operation in the only thread that is
not blocked completes ([intro.progress]/..., lock-free execution). -/
def LockFree (I : FlagImplementation) (op : FlagOp) : Prop := ∀ addr s, ∃ r, I.step op addr s = .done r

/-- Lock-freedom of `wait`: the implementation can always step the waiting
thread; it blocks only by its own effects ([atomics.flag]/20). -/
def LockFreeWait (I : FlagImplementation) : Prop := ∀ old order addr s, I.waitStep old order addr s = true

/-- [atomics.flag]/3: *The operations should also be address-free*
([atomics.lockfree]/7): their outcome does not depend on the address of the
object. -/
def AddressFree (I : FlagImplementation) : Prop :=
  (∀ op addr₁ addr₂ s, I.step op addr₁ s = I.step op addr₂ s) ∧
  (∀ old order addr₁ addr₂ s, I.waitStep old order addr₁ s = I.waitStep old order addr₂ s)

/-- The implementation agrees with the specifications of [atomics.flag]/10,
/13 and /16. -/
def SatisfiesSpec (I : FlagImplementation) : Prop :=
  ∀ op addr s, op.pre → I.step op addr s = .done (op.run s)

/-- Every operation of `atomic_flag` is lock-free, for every memory order. -/
def AllOpsLockFree (I : FlagImplementation) : Prop :=
  LockFreeWait I ∧ ∀ order, LockFree I (test order) ∧ LockFree I (test_and_set order) ∧ LockFree I (clear order)

/-- The implementation that computes the specification: it never blocks and
its result is the specified one. -/
def specImplementation : FlagImplementation :=
  { step := fun op _ s => .done (op.run s), waitStep := fun _ _ _ _ => true }

theorem specImplementation_satisfies : SatisfiesSpec specImplementation := fun _ _ _ _ => rfl

theorem specImplementation_lockFree (op : FlagOp) : LockFree specImplementation op :=
  fun _ s => ⟨op.run s, rfl⟩

theorem specImplementation_lockFreeWait : LockFreeWait specImplementation := fun _ _ _ _ => rfl

theorem specImplementation_addressFree : AddressFree specImplementation :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- The requirements of [atomics.flag]/3 are consistent with the
specifications: an implementation exists that satisfies every specification,
is lock-free (every operation, `wait` included) and address-free. -/
theorem exists_lock_free_address_free_implementation :
    ∃ I : FlagImplementation, SatisfiesSpec I ∧ AllOpsLockFree I ∧ AddressFree I :=
  ⟨specImplementation, specImplementation_satisfies,
    ⟨specImplementation_lockFreeWait, fun _ => ⟨specImplementation_lockFree _, specImplementation_lockFree _, specImplementation_lockFree _⟩⟩,
    specImplementation_addressFree⟩

/-- A lock-free implementation never returns `blocked` for any operation. -/
theorem LockFree.not_blocked {I : FlagImplementation} {op : FlagOp} (h : LockFree I op) (addr s) :
    I.step op addr s ≠ .blocked := by
  obtain ⟨r, hr⟩ := h addr s
  rw [hr]; simp

/-! ## [atomics.flag]/4: standard-layout struct, trivial destructor -/

/-- Access control of a member ([class.access]). -/
inductive Access where
  | pub | prot | priv
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Minimal description of a class: what [class.prop] (standard-layout) and
[class.dtor] (trivial destructor) need. A member whose type is not a class
type, or is an array of such a type, is described by `otherType`. The
`access` field (`pub`, `prot`, `priv` for public, protected, private) is the access control under which the member with this type
was declared in the enclosing class (irrelevant for the class itself). -/
structure ClassInfo where
  /-- Access control of this member in the enclosing class. -/
  access : Access
  /-- Declared with class-key `union`. -/
  isUnion : Bool
  /-- Has virtual functions or virtual base classes. -/
  hasVirtual : Bool
  /-- Direct base classes. -/
  bases : List ClassInfo
  /-- Non-static data members and bit-fields first declared in this class:
  their types, each carrying its access control. -/
  members : List ClassInfo
  /-- The destructor is user-provided. -/
  dtorUserProvided : Bool
  deriving Inhabited

/-- The description of a non-class, non-array type, or of an array of such
types: nothing in it prevents a class from being standard-layout or having a
trivial destructor. -/
def otherType (access : Access) : ClassInfo := ⟨access, false, false, [], [], false⟩

/-- Whether all members of a list were declared with the same access control. -/
def Access.allSame : List ClassInfo → Bool
  | [] => true
  | m :: ms => ms.all (fun x => x.access == m.access)

theorem Access.allSame_eq_true_nil : Access.allSame [] = true := rfl

/-- [class.dtor]/...: a destructor is trivial if it is not user-provided, the
class has no virtual base classes, and all direct base classes and all
non-static data members (or arrays thereof) have trivial destructors. -/
inductive TrivialDtor : ClassInfo → Prop where
  | intro (c : ClassInfo) : c.dtorUserProvided = false → c.hasVirtual = false →
      (∀ b ∈ c.bases, TrivialDtor b) → (∀ m ∈ c.members, TrivialDtor m) → TrivialDtor c

/-- [class.prop]/2, for a class whose base-class subobjects (if any) declare
no members: a class `S` is a *standard-layout class* if it has no
non-standard-layout base classes, no virtual functions and no virtual base
classes, all non-static data members and bit-fields first declared in the
same class have the same access control, and all non-static data member
types are standard-layout. -/
inductive StandardLayout : ClassInfo → Prop where
  | intro (c : ClassInfo) : c.hasVirtual = false → (∀ b ∈ c.bases, StandardLayout b) →
      (∀ m ∈ c.members, StandardLayout m) → (c.members.isEmpty ∨ Access.allSame c.members) →
      StandardLayout c

/-- A standard-layout class has no virtual functions or virtual base classes. -/
theorem StandardLayout.not_virtual {c : ClassInfo} (h : StandardLayout c) : c.hasVirtual = false := by
  cases h; assumption

/-- A class with a trivial destructor has no user-provided destructor. -/
theorem TrivialDtor.not_user_provided {c : ClassInfo} (h : TrivialDtor c) : c.dtorUserProvided = false := by
  cases h; assumption

/-- `std::atomic_flag` as a class ([atomics.flag]/1): declared with
class-key `struct`, no virtual functions or base classes, no user-provided
destructor; its non-static data members (unspecified by the draft) are
`members`, each with its access control. -/
def atomicFlagClass (members : List ClassInfo) : ClassInfo :=
  ⟨.pub, false, false, [], members, false⟩

/-- A *standard-layout struct*: a standard-layout class defined with
class-key `struct` ([class.prop]/3). -/
def IsStandardLayoutStruct (c : ClassInfo) : Prop := StandardLayout c ∧ c.isUnion = false

/-- [atomics.flag]/4: `atomic_flag` is a standard-layout struct. Its members
being unspecified, this is the condition on them under which the class
description of `atomic_flag` is standard-layout. -/
theorem atomicFlagClass_standardLayout (members : List ClassInfo)
    (hm : ∀ m ∈ members, StandardLayout m) (ha : Access.allSame members) :
    IsStandardLayoutStruct (atomicFlagClass members) :=
  ⟨StandardLayout.intro _ rfl (fun b hb => absurd hb (by simp [atomicFlagClass]))
    (fun m hm' => hm m hm') (Or.inr ha), rfl⟩

/-- [atomics.flag]/4: `atomic_flag` has a trivial destructor: its destructor is
not user-provided, it has no bases or virtual functions, and every member
type is trivially destructible. -/
theorem atomicFlagClass_trivialDtor (members : List ClassInfo)
    (hm : ∀ m ∈ members, TrivialDtor m) : TrivialDtor (atomicFlagClass members) :=
  TrivialDtor.intro _ rfl rfl (fun b hb => absurd hb (by simp [atomicFlagClass])) (fun m hm' => hm m hm')

/-- A flag with no non-static data members is a standard-layout struct with a
trivial destructor. -/
theorem atomicFlagClass_no_members : IsStandardLayoutStruct (atomicFlagClass []) ∧
    TrivialDtor (atomicFlagClass []) :=
  ⟨atomicFlagClass_standardLayout [] (by simp) (by simp [Access.allSame]),
   atomicFlagClass_trivialDtor [] (by simp)⟩

/-- A non-class type has a trivial destructor and is standard-layout. -/
theorem otherType_props (a : Access) : TrivialDtor (otherType a) ∧ StandardLayout (otherType a) := by
  refine ⟨TrivialDtor.intro _ rfl rfl (by simp [otherType]) (by simp [otherType]),
    StandardLayout.intro _ rfl (by simp [otherType]) (by simp [otherType]) (Or.inl rfl)⟩

/-! ## [atomics.flag]/5 and /28: initialization -/

/-- *Effects* of `constexpr atomic_flag() noexcept` ([atomics.flag]/5):
initializes `*this` to the clear state. -/
def defaultInit : FlagState := .clear

/-- A default-constructed flag is clear, so `test` returns `false` and
`test_and_set` returns `false` and sets the flag. -/
theorem defaultInit_test : (test .seq_cst).run defaultInit = (defaultInit, some false) := by
  decide

theorem defaultInit_test_and_set : (test_and_set .seq_cst).run defaultInit = (.set, some false) := by
  decide

/-- The initialization of an `atomic_flag` object by `ATOMIC_FLAG_INIT`. -/
structure FlagInit where
  /-- Storage duration of the object ([basic.stc]). -/
  duration : StorageDuration
  /-- Whether the initialization is static ([basic.start.static]: constant
  initialization, no dynamic initialization). -/
  isStatic : Bool
  /-- The state of the object after initialization. -/
  state : FlagState
  deriving Repr, DecidableEq

/-- [atomics.flag]/28 (Remarks): the macro `ATOMIC_FLAG_INIT` is defined so
that it can be used to initialize an object of type `atomic_flag` to the
clear state (`atomic_flag guard = ATOMIC_FLAG_INIT;`), and for a complete
static-duration object that initialization shall be static. -/
def ATOMIC_FLAG_INIT_spec (i : FlagInit) : Prop := i.state = .clear ∧ (i.duration = .static → i.isStatic = true)

/-- It is unspecified whether the macro can be used in other initialization
contexts. -/
def ATOMIC_FLAG_INIT_otherContexts : BehaviorClass := .unspecified

theorem ATOMIC_FLAG_INIT_otherContexts_class : ATOMIC_FLAG_INIT_otherContexts = .unspecified := rfl

/-- A static-duration object initialized by the macro is statically
initialized: a dynamic (non-static) initialization violates the rule. -/
example : ¬ ATOMIC_FLAG_INIT_spec ⟨.static, false, .clear⟩ := by simp [ATOMIC_FLAG_INIT_spec]
example : ATOMIC_FLAG_INIT_spec ⟨.static, true, .clear⟩ := by simp [ATOMIC_FLAG_INIT_spec]
/-- For an automatic-duration object the rule does not require static
initialization. -/
example : ATOMIC_FLAG_INIT_spec ⟨.automatic, false, .clear⟩ := by simp [ATOMIC_FLAG_INIT_spec]
example : ATOMIC_FLAG_INIT_spec ⟨.automatic, true, .clear⟩ := by simp [ATOMIC_FLAG_INIT_spec]

/-- A flag initialized by the macro is clear, whichever its storage duration. -/
theorem ATOMIC_FLAG_INIT_clear (i : FlagInit) (h : ATOMIC_FLAG_INIT_spec i) : i.state = .clear := h.1

/-- After `atomic_flag guard = ATOMIC_FLAG_INIT;`, `guard.test_and_set()`
returns `false` and sets the flag. -/
theorem ATOMIC_FLAG_INIT_test_and_set (i : FlagInit) (h : ATOMIC_FLAG_INIT_spec i) :
    (test_and_set .seq_cst).run i.state = (.set, some false) := by
  rw [h.1]; rfl

/-- Static-duration initialization by the macro is static. -/
theorem ATOMIC_FLAG_INIT_static (i : FlagInit) (h : ATOMIC_FLAG_INIT_spec i) (d : i.duration = .static) :
    i.isStatic = true := h.2 d

/-! ## [atomics.flag]/1: the synopsis -/

/-- cv-qualification of a member function of `atomic_flag`. -/
inductive MemberCV where
  /-- Neither `const` nor `volatile`. -/
  | none
  /-- `const`. -/
  | const_
  /-- `const volatile`. -/
  | constVolatile
  | volatile_
  deriving Repr, DecidableEq, Inhabited

/-- One member function of the class synopsis ([atomics.flag]/1). -/
structure FlagMember where
  /-- The member's name. -/
  name : String
  /-- cv-qualification. -/
  cv : MemberCV
  /-- Whether it is declared `constexpr`. -/
  constexpr : Bool
  /-- Whether it has a `memory_order` parameter with default
  `memory_order::seq_cst`. -/
  hasOrder : Bool
  /-- Whether it is a deleted function. -/
  deleted : Bool := false
  deriving Repr, DecidableEq

/-- The class synopsis of `atomic_flag` ([atomics.flag]/1), member by member. -/
def atomicFlagSynopsis : List FlagMember :=
  [⟨"atomic_flag", .none, true, false, false⟩,
   ⟨"atomic_flag", .none, false, false, true⟩,
   ⟨"operator=", .none, false, false, true⟩,
   ⟨"operator=", .volatile_, false, false, true⟩,
   ⟨"test", .constVolatile, false, true, false⟩,
   ⟨"test", .const_, true, true, false⟩,
   ⟨"test_and_set", .volatile_, false, true, false⟩,
   ⟨"test_and_set", .none, true, true, false⟩,
   ⟨"clear", .volatile_, false, true, false⟩,
   ⟨"clear", .none, true, true, false⟩,
   ⟨"wait", .constVolatile, false, true, false⟩,
   ⟨"wait", .const_, true, true, false⟩,
   ⟨"notify_one", .volatile_, false, false, false⟩,
   ⟨"notify_one", .none, true, false, false⟩,
   ⟨"notify_all", .volatile_, false, false, false⟩,
   ⟨"notify_all", .none, true, false, false⟩]

/-- The synopsis has sixteen member functions. -/
theorem atomicFlagSynopsis_length : atomicFlagSynopsis.length = 16 := by decide

/-- Exactly three members are deleted: the copy constructor and the two copy
assignment operators; `atomic_flag` is neither copy-constructible nor
copy-assignable. -/
theorem atomicFlagSynopsis_deleted : (atomicFlagSynopsis.filter (·.deleted)).length = 3 := by decide

/-- The deleted members are the copy constructor and the two copy assignment
operators: `atomic_flag` is neither copy-constructible nor copy-assignable. -/
theorem atomicFlagSynopsis_deleted_names :
    (atomicFlagSynopsis.filter (·.deleted)).map (·.name) = ["atomic_flag", "operator=", "operator="] := by
  decide

/-- Every deleted member of the synopsis is the copy constructor or a copy
assignment operator. -/
theorem atomicFlagSynopsis_deleted_members (m : FlagMember) (hm : m ∈ atomicFlagSynopsis) :
    m.deleted = true → m.name = "atomic_flag" ∨ m.name = "operator=" := by
  simp only [atomicFlagSynopsis, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

/-- Every value-reading or value-writing member (and `wait`) takes a
`memory_order` argument with default `memory_order::seq_cst`. -/
theorem atomicFlagSynopsis_hasOrder (m : FlagMember) (hm : m ∈ atomicFlagSynopsis) :
    (m.name = "test" ∨ m.name = "test_and_set" ∨ m.name = "clear" ∨ m.name = "wait") ↔ m.hasOrder = true := by
  simp only [atomicFlagSynopsis, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end CppStd.Threads.Part04
