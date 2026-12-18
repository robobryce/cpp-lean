import CppStd.Core

/-!
# [atomics.lockfree] Lock-free property

The `ATOMIC_..._LOCK_FREE` macros, the implementation choices they record, and
the consequences the draft draws from them (hosted implementations, consistency
of the lock-free query, blocking, address-freedom).

This file also holds `CppStd.Threads.Part02.AtomicImpl`, the structure of
implementation-defined choices that the rest of the `atomic_ref` specification
parametrizes over.
-/

namespace CppStd.Threads.Part02

/-! ### The macros -/

/-- [atomics.lockfree]/1: the value of an `ATOMIC_..._LOCK_FREE` macro. -/
inductive LockFreeProperty where
  /-- 0: the types are never lock-free. -/
  | never
  /-- 1: the types are sometimes lock-free. -/
  | sometimes
  /-- 2: the types are always lock-free. -/
  | always
  deriving Repr, DecidableEq, Inhabited

/-- The macro values as the draft states them. -/
def LockFreeProperty.toNat : LockFreeProperty → Nat
  | .never => 0 | .sometimes => 1 | .always => 2

/-- The `ATOMIC_..._LOCK_FREE` macros of the [atomics.lockfree] block. -/
inductive LockFreeMacro where
  | bool | char | char8T | char16T | char32T | wcharT
  | short | int | long | longLong | pointer
  deriving Repr, DecidableEq, Inhabited

/-- Spelling of the macro. -/
def LockFreeMacro.name : LockFreeMacro → String
  | .bool => "ATOMIC_BOOL_LOCK_FREE"
  | .char => "ATOMIC_CHAR_LOCK_FREE"
  | .char8T => "ATOMIC_CHAR8_T_LOCK_FREE"
  | .char16T => "ATOMIC_CHAR16_T_LOCK_FREE"
  | .char32T => "ATOMIC_CHAR32_T_LOCK_FREE"
  | .wcharT => "ATOMIC_WCHAR_T_LOCK_FREE"
  | .short => "ATOMIC_SHORT_LOCK_FREE"
  | .int => "ATOMIC_INT_LOCK_FREE"
  | .long => "ATOMIC_LONG_LOCK_FREE"
  | .longLong => "ATOMIC_LLONG_LOCK_FREE"
  | .pointer => "ATOMIC_POINTER_LOCK_FREE"

/-- The macros in the order of the [atomics.lockfree] synopsis. -/
def lockFreeMacros : List LockFreeMacro :=
  [.bool, .char, .char8T, .char16T, .char32T, .wcharT, .short, .int, .long, .longLong, .pointer]

/-- [atomics.lockfree]/1: each macro indicates the lock-free property of the
corresponding atomic types, "with the signed and unsigned variants grouped
together". `pointer` covers `atomic<T*>` for every object pointer type `T`,
hence has no fundamental-type row. -/
def lockFreeMacroTypes : LockFreeMacro → List Fundamental
  | .bool => [.bool]
  | .char => [.char, .signedChar, .unsignedChar]
  | .char8T => [.char8T]
  | .char16T => [.char16T]
  | .char32T => [.char32T]
  | .wcharT => [.wcharT]
  | .short => [.short, .unsignedShort]
  | .int => [.int, .unsignedInt]
  | .long => [.long, .unsignedLong]
  | .longLong => [.longLong, .unsignedLongLong]
  | .pointer => []

/-- The macro that reports the property of a standard integral type, if any. -/
def lockFreeMacroOf? (t : Fundamental) : Option LockFreeMacro :=
  lockFreeMacros.find? (fun m => t ∈ lockFreeMacroTypes m)

#guard lockFreeMacros.length = 11
#guard lockFreeMacroOf? .unsignedShort = some .short
#guard lockFreeMacroOf? .signedChar = some .char
#guard lockFreeMacroOf? .float = none
#guard lockFreeMacros.all (fun m => (lockFreeMacroTypes m).all (fun t => lockFreeMacroOf? t = some m))

/-! ### Implementation choices -/

/-- Implementation-defined quantities of [atomics] that the `atomic_ref`
specification depends on. -/
structure AtomicImpl where
  /-- [atomics.lockfree]/1: value of each `ATOMIC_..._LOCK_FREE` macro. -/
  lockFree : LockFreeMacro → LockFreeProperty
  /-- Whether the implementation is hosted ([intro.compliance]). -/
  hosted : Bool
  /-- [atomics.lockfree]/2: a signed integral specialization of `atomic` that
  is always lock-free on a hosted implementation. -/
  signedAlwaysLockFree : Fundamental
  /-- It is a signed integral type. -/
  signedAlwaysLockFree_integral : signedAlwaysLockFree.isSignedInteger = true
  /-- On a hosted implementation it is always lock-free, and so is the
  specialization for the corresponding unsigned type ([basic.fundamental]/2). -/
  signedAlwaysLockFree_lockFree : hosted = true →
    lockFree (lockFreeMacroOf? signedAlwaysLockFree).get! = .always ∧
    lockFree (lockFreeMacroOf? signedAlwaysLockFree.toUnsigned).get! = .always
  /-- [atomics.ref.ops] `required_alignment`: the alignment required for an
  object to be referenced by `atomic_ref<T>`. -/
  requiredAlignment : QualType → Nat
  /-- `alignof(T)` for a type. -/
  alignof : QualType → Nat
  /-- [atomics.ref.ops]/1: `required_alignment` is at least `alignof(T)`. -/
  requiredAlignment_ge : ∀ T, alignof T ≤ requiredAlignment T
  /-- [atomics.ref.ops]/1: the value does not depend on top-level
  cv-qualification (it is the same as for `atomic_ref<remove_cv_t<U>>`). -/
  requiredAlignment_cv : ∀ T, requiredAlignment T = requiredAlignment T.removeCV
  /-- [atomics.ref.ops]/3: `atomic_ref<T>::is_always_lock_free`. -/
  refAlwaysLockFree : QualType → Bool
  /-- [atomics.ref.ops]/3: does not depend on top-level cv-qualification. -/
  refAlwaysLockFree_cv : ∀ T, refAlwaysLockFree T = refAlwaysLockFree T.removeCV
  /-- The lock-free property of `atomic<T>` per type ([atomics.types.operations]
  `is_always_lock_free`), as a function of the type; see `LockFreeQuery` for the
  per-object form demanded by [atomics.lockfree]/3. -/
  atomicAlwaysLockFree : Fundamental → Bool
  /-- [atomics.lockfree]/1: for a type covered by a macro, "always lock-free"
  (`is_always_lock_free` is `true`) holds exactly when the macro is 2. -/
  alwaysLockFree_iff_macro : ∀ t : Fundamental, (lockFreeMacroOf? t).isSome →
    (atomicAlwaysLockFree t = true ↔ ((lockFreeMacroOf? t).map lockFree) = some .always)

/-- The lock-free property of the specializations of `atomic` for a standard
integral type, as reported by the macro for that type ([atomics.lockfree]/1). -/
def AtomicImpl.lockFreeOf (I : AtomicImpl) (t : Fundamental) : LockFreeProperty :=
  ((lockFreeMacroOf? t).map I.lockFree).getD .never

/-! ### [atomics.lockfree]/3: the lock-free query -/

/-- The lock-free query `atomic<T>::is_lock_free` / `atomic_is_lock_free`
([atomics.types.operations]) applied to objects, in one program execution.
[atomics.lockfree]/3: "In any given program execution, the result of the
lock-free query is the same for all atomic objects of the same type." -/
structure LockFreeQuery (Ty : Type) (Obj : Type) [DecidableEq Ty] (typeOf : Obj → Ty) where
  /-- Result of the query for an atomic object. -/
  isLockFree : Obj → Bool
  /-- The result depends only on the type of the object. -/
  same_type : ∀ o₁ o₂, typeOf o₁ = typeOf o₂ → isLockFree o₁ = isLockFree o₂

/-- [atomics.lockfree]/3: the query factors through the type of the object:
there is a function on types giving the result for every object. -/
theorem LockFreeQuery.factors_through_type {Ty Obj : Type} [DecidableEq Ty] (typeOf : Obj → Ty)
    (Q : LockFreeQuery Ty Obj typeOf) :
    ∃ f : Ty → Bool, ∀ o, Q.isLockFree o = f (typeOf o) := by
  open Classical in
  refine ⟨fun t => if h : ∃ o, typeOf o = t then Q.isLockFree h.choose else false, ?_⟩
  intro o
  have h : ∃ o', typeOf o' = typeOf o := ⟨o, rfl⟩
  simp only [h]
  exact (Q.same_type h.choose o (Exists.choose_spec h)).symm

/-! ### [atomics.lockfree]/4: blocking -/

/-- [atomics.lockfree]/4: "Atomic operations that are not lock-free are
considered to potentially block" ([intro.progress]). An atomic operation is
described by the lock-free property of its type: `always` lock-free operations
never block; otherwise the operation may block. -/
def potentiallyBlocks (property : LockFreeProperty) : Prop :=
  property ≠ .always

/-- Always lock-free operations do not potentially block. -/
theorem not_potentiallyBlocks_always : ¬ potentiallyBlocks .always := fun h => h rfl

/-- Never and sometimes lock-free operations potentially block. -/
theorem potentiallyBlocks_never : potentiallyBlocks .never := fun h => LockFreeProperty.noConfusion h
theorem potentiallyBlocks_sometimes : potentiallyBlocks .sometimes := fun h => LockFreeProperty.noConfusion h

/-! ### [atomics.lockfree]/5: address-free operations (recommended) -/

/-- An implementation of atomic operations that may consult per-process
state: the effect (on the state of a location) of performing an operation
through an address, given the process state `ps`. -/
structure AddressOps (ProcessState Addr Loc : Type) where
  /-- The memory location an address denotes. -/
  location : Addr → Loc
  /-- Effect of performing an atomic operation through address `a` on a
  location in state `l`, as seen from process state `ps`. -/
  perform : ProcessState → Addr → Loc → Loc

/-- [atomics.lockfree]/5 (recommended): lock-free operations are *address-free*:
atomic operations on the same memory location via two different addresses
communicate atomically, i.e., the effect of an operation is determined by the
location, not the address. -/
def AddressOps.addressFree (A : AddressOps ProcessState Addr Loc) : Prop :=
  ∀ ps a b, A.location a = A.location b → ∀ l, A.perform ps a l = A.perform ps b l

/-- [atomics.lockfree]/5 (recommended): "The implementation of these operations
should not depend on any per-process state": the effect does not depend on the
process state, i.e. it factors through a state-independent effect function. -/
def AddressOps.processIndependent (A : AddressOps ProcessState Addr Loc) : Prop :=
  ∃ f : Addr → Loc → Loc, ∀ ps, A.perform ps = f

/-- Process independence holds exactly when all process states give the same
effect. -/
theorem AddressOps.processIndependent_iff [Inhabited ProcessState] (A : AddressOps ProcessState Addr Loc) :
    A.processIndependent ↔ ∀ ps ps' a l, A.perform ps a l = A.perform ps' a l := by
  constructor
  · intro ⟨f, hf⟩ ps ps' a l
    have h1 : A.perform ps a l = f a l := by rw [hf ps]
    have h2 : A.perform ps' a l = f a l := by rw [hf ps']
    rw [h1, h2]
  · intro h
    refine ⟨fun a l => A.perform default a l, fun ps => ?_⟩
    apply funext
    intro a
    apply funext
    intro l
    exact (h default ps a l).symm

/-- An address-free implementation restricted to a process state is independent
of the address. -/
theorem AddressOps.addressFree_apply (A : AddressOps ProcessState Addr Loc)
    (h : A.addressFree) (ps) (a b : Addr) (l : Loc) (hl : A.location a = A.location b) :
    A.perform ps a l = A.perform ps b l := h ps a b hl l

end CppStd.Threads.Part02
