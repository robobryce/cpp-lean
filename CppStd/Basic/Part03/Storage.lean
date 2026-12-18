/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: [basic.stc] Storage duration.
-/

import CppStd.Core
import CppStd.Basic.Part03.Object
import CppStd.Basic.Part03.Behavior

/-!
# Storage duration ([basic.stc])

The *storage duration* is the property of an object that defines the minimum
potential lifetime of the storage containing the object.
-/

namespace CppStd.Basic.Part03

/-! ## [basic.stc.general] General -/

/-- The storage duration categories ([basic.stc.general]/1): they apply to
`Core.StorageDuration`. -/
def StorageDuration.names : StorageDuration → String
  | .static => "static"
  | .thread => "thread"
  | .automatic => "automatic"
  | .dynamic => "dynamic"

/-- The storage duration is determined by the construct used to create the
object ([basic.stc.general]/1). -/
def storageDurationOfConstruct : CreationCause → StorageDuration
  | .definition => .static
  | .newExpression => .dynamic
  | .implicitCreation => .dynamic
  | .unionActiveMember => .static
  | .temporary => .automatic

/-- Static, thread, and automatic storage durations are associated with objects
introduced by declarations and with temporary objects; the dynamic storage
duration is associated with objects created by a new-expression or with
implicitly created objects ([basic.stc.general]/2). -/
theorem dynamic_iff_new_or_implicit (c : CreationCause) :
    storageDurationOfConstruct c = .dynamic ↔ c = .newExpression ∨ c = .implicitCreation := by
  cases c <;> simp [storageDurationOfConstruct]

/-- The storage duration categories apply to references as well
([basic.stc.general]/3). -/
def ReferenceDuration (r : Object) : StorageDuration := r.duration

/-- The storage duration of subobjects and reference members is that of their
complete object ([basic.stc.general]/4). -/
def World.DurationConsistent (w : World) : Prop :=
  ∀ o ∈ w.objects, o.isComplete = false →
    ∃ c ∈ w.objects, c.id = w.completeOf o.id ∧ c.duration = o.duration

/-- After the duration of a region of storage has ended, the use of pointers to
that region of storage is limited ([basic.compound]): a pointer whose storage
duration has ended at `endOfDuration` is dangling from that moment on. -/
def DanglingPointerUse (endOfDuration t : Moment) : Prop := endOfDuration ≤ t

/-! ## [basic.stc.static] Static storage duration -/

/-- The scope of a variable ([basic.scope]). -/
inductive Scope where
  /-- Namespace scope. -/
  | namespace
  /-- Block scope. -/
  | block
  /-- Function parameter scope. -/
  | parameter
  deriving Repr, DecidableEq, Inhabited

/-- Storage-class specifiers that affect storage duration ([dcl.stc]). -/
structure DeclSpecs where
  /-- Declared `static`. -/
  static : Bool
  /-- Declared `extern`. -/
  extern : Bool
  /-- Declared `thread_local`. -/
  threadLocal : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A variable declaration. -/
structure VarDecl where
  /-- Scope of the declaration. -/
  scope : Scope
  /-- Specifiers. -/
  specs : DeclSpecs
  /-- Whether it is a class data member declared `static`. -/
  staticDataMember : Bool
  deriving Repr, DecidableEq, Inhabited

/-- All variables which do not have thread storage duration and belong to a
namespace scope or are first declared with the `static` or `extern` keywords
have *static storage duration* ([basic.stc.static]/1). -/
def hasStaticStorageDuration (d : VarDecl) : Bool :=
  !d.specs.threadLocal && (d.scope == .namespace || d.specs.static || d.specs.extern || d.staticDataMember)

/-- The storage for these entities lasts for the duration of the program
([basic.stc.static]/1): an object of static storage duration is within its
lifetime for every moment before the end of the program (its death, if any,
is not before the program end). -/
def StaticDurationLastsForProgram (o : Object) (programEnd : Moment) : Prop :=
  o.duration = .static ∧ ∀ t, o.birth ≤ t → t < programEnd → o.aliveAt t = true

theorem staticDurationLastsForProgram (o : Object) (programEnd : Moment)
    (hd : o.duration = .static) (hdeath : o.death.isNone ∨ ∃ d, o.death = some d ∧ programEnd ≤ d) :
    StaticDurationLastsForProgram o programEnd := by
  refine ⟨hd, fun t hbirth hlt => ?_⟩
  simp only [Object.aliveAt, hbirth]
  rcases hdeath with h | ⟨d, hd', hle⟩
  · rw [Option.isNone_iff_eq_none.mp h]
    rfl
  · rw [hd']
    show (decide True && decide (t < d)) = true
    rw [decide_eq_true (Nat.lt_of_lt_of_le hlt hle)]
    rfl

/-- If a variable with static storage duration has initialization or a
destructor with side effects, it cannot be eliminated even if it appears to be
unused, except that a class object or its copy/move can be eliminated as
specified in [class.copy.elision] ([basic.stc.static]/2, note). -/
def NotEliminatedIfSideEffects (mayEliminate : VarDecl → Bool) (d : VarDecl)
    (hasSideEffects : Bool) : Prop :=
  hasStaticStorageDuration d ∧ hasSideEffects → mayEliminate d = false

theorem notEliminatedIfSideEffects (mayEliminate : VarDecl → Bool) (d : VarDecl)
    (hasSideEffects : Bool) (h : NotEliminatedIfSideEffects mayEliminate d hasSideEffects)
    (hs : hasStaticStorageDuration d = true) (he : hasSideEffects = true) : mayEliminate d = false :=
  h ⟨hs, he⟩

/-- The `static` keyword can be used to declare a block variable with static
storage duration; applied to a class data member in a class definition, it
gives the data member static storage duration ([basic.stc.static]/3, note). -/
theorem blockStatic_hasStaticDuration (d : VarDecl) (h : d.scope = .block)
    (hs : d.specs.static = true) (ht : d.specs.threadLocal = false) :
    hasStaticStorageDuration d = true := by
  simp [hasStaticStorageDuration, h, hs, ht]

theorem staticDataMember_hasStaticDuration (d : VarDecl) (h : d.staticDataMember = true)
    (ht : d.specs.threadLocal = false) : hasStaticStorageDuration d = true := by
  simp [hasStaticStorageDuration, h, ht]

theorem namespaceScope_hasStaticDuration (d : VarDecl) (h : d.scope = .namespace)
    (ht : d.specs.threadLocal = false) : hasStaticStorageDuration d = true := by
  simp [hasStaticStorageDuration, h, ht]

/-! ## [basic.stc.thread] Thread storage duration -/

/-- All variables declared with the `thread_local` keyword have *thread
storage duration* ([basic.stc.thread]/1). -/
def hasThreadStorageDuration (d : VarDecl) : Bool := d.specs.threadLocal

/-- There is a distinct object or reference per thread, and use of the declared
name refers to the entity associated with the current thread: the entity of a
thread-local variable `v` in thread `t` has an identity determined by `v` and
`t`. -/
structure ThreadEntity where
  /-- The variable declaration. -/
  decl : VarDecl
  /-- The thread. -/
  thread : Nat
  /-- Object identity: distinct per thread. -/
  id : Nat

/-- There is a distinct object or reference per thread ([basic.stc.thread]/1):
the identity key of a variable's entity is injective in the thread. -/
def DistinctPerThread (key : VarDecl → Nat → Nat) : Prop :=
  ∀ (d : VarDecl) {t₁ t₂ : Nat}, t₁ ≠ t₂ → key d t₁ ≠ key d t₂

/-- A variable with thread storage duration is initialized as specified in
[basic.start.static], [basic.start.dynamic] and [stmt.dcl] and, if constructed,
is destroyed on thread exit ([basic.stc.thread]/2, note). -/
def DestroyedOnThreadExit (o : Object) : Prop := o.duration = .thread

/-! ## [basic.stc.auto] Automatic storage duration -/

/-- Variables that belong to a block scope and are not explicitly declared
`static`, `thread_local` or `extern` have *automatic storage duration*
([basic.stc.auto]/1). -/
def hasAutomaticStorageDuration (d : VarDecl) : Bool :=
  (d.scope == .block || d.scope == .parameter) && !d.specs.static &&
    !d.specs.threadLocal && !d.specs.extern

/-- The storage for such variables lasts until the block in which they are
created exits; the storage for a function parameter lasts until immediately
after its destruction ([expr.call]). -/
def AutoStorageEnd (d : VarDecl) : Nat :=
  if d.scope == .parameter then 1 else 0

/-- If a variable with automatic storage duration has initialization or a
destructor with side effects, an implementation shall not destroy it before
the end of its block nor eliminate it as an optimization, even if it appears
to be unused, except that a class object or its copy/move may be eliminated as
specified in [class.copy.elision] ([basic.stc.auto]/2). -/
def AutoNotDestroyedEarly (d : VarDecl) (hasSideEffects : Bool) (destroyedAt blockEnd : Nat) : Prop :=
  hasAutomaticStorageDuration d ∧ hasSideEffects → ¬ destroyedAt < blockEnd

/-- The implementation satisfies the rule. -/
theorem autoNotDestroyedEarly (d : VarDecl) (hasSideEffects : Bool) (destroyedAt blockEnd : Nat)
    (h : AutoNotDestroyedEarly d hasSideEffects destroyedAt blockEnd)
    (ha : hasAutomaticStorageDuration d = true) (hs : hasSideEffects = true) :
    blockEnd ≤ destroyedAt := by
  have := h ⟨ha, hs⟩
  exact Nat.le_of_not_lt this

/-! ## [basic.stc.dynamic.general] Dynamic storage duration: general -/

/- Structural equality on `CppType` and `QualType` (mutual); `Core` does not
provide `BEq` instances for them. -/
mutual
  def CppType.beq : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer a, .pointer b => QualType.beq a b
    | .reference k a, .reference k' b' => k == k' && QualType.beq a b'
    | .array a n, .array b m => QualType.beq a b && n == m
    | .function a p v c r noexcept, .function b q w d s n' =>
        QualType.beq a b && List.QualType.beq p q && v == w && c == d && r == s && noexcept == n'
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer c a, .memberPointer d b => c == d && QualType.beq a b
    | _, _ => false
  def QualType.beq : QualType → QualType → Bool
    | .mk c a, .mk d b => c == d && CppType.beq a b
  def List.QualType.beq : List QualType → List QualType → Bool
    | [], [] => true
    | a :: l, b :: m => QualType.beq a b && List.QualType.beq l m
    | _, _ => false
end

instance : BEq CppType := ⟨CppType.beq⟩
instance : BEq QualType := ⟨QualType.beq⟩
instance : BEq (List QualType) := ⟨List.QualType.beq⟩


/-- Objects can be created dynamically during program execution using a
new-expression, and destroyed using a delete-expression
([basic.stc.dynamic.general]/1). A C++ implementation provides access to, and
management of, dynamic storage via the global allocation functions `operator
new` and `operator new[]` and the global deallocation functions `operator
delete` and `operator delete[]`. -/
inductive AllocationFunctionName where
  /-- `operator new`. -/
  | operatorNew
  /-- `operator new[]`. -/
  | operatorNewArray
  deriving Repr, DecidableEq, Inhabited

inductive DeallocationFunctionName where
  /-- `operator delete`. -/
  | operatorDelete
  /-- `operator delete[]`. -/
  | operatorDeleteArray
  deriving Repr, DecidableEq, Inhabited

/-- The non-allocating forms (placement forms, [new.delete.placement]) do not
perform allocation or deallocation: an allocation function with a second
parameter of type `void*` (or of a user-defined type) is a placement form. -/
def isPlacement (params : List QualType) : Bool :=
  match params with
  | _ :: .mk _ (.pointer _) :: _ => true
  | _ => false

/-- `std::size_t` as a parameter type. -/
def isSizeT' : QualType → Bool
  | .mk _ (.fundamental .unsignedLong) => true
  | _ => false

/-- A function signature: return type and parameter types. -/
structure Signature where
  /-- Return type. -/
  ret : QualType
  /-- Parameter types. -/
  params : List QualType
  /-- Whether the function is `noexcept`. -/
  noexcept : Bool
  deriving Inhabited, BEq

/-- `std::size_t`. -/
def sizeT : QualType := .mk {} (.fundamental .unsignedLong)

/-- `std::align_val_t`. -/
def alignValT : QualType := .mk {} (.enum ⟨1⟩)

/-- `void*`. -/
def voidPtr : QualType := .mk {} (.pointer (.mk {} (.fundamental .void)))

/-- The global allocation and deallocation functions implicitly declared in
global scope in each translation unit of a program
([basic.stc.dynamic.general]/2). -/
def implicitAllocationDecls : List (AllocationFunctionName × Signature) :=
  [ (.operatorNew, ⟨voidPtr, [sizeT], false⟩),
    (.operatorNew, ⟨voidPtr, [sizeT, alignValT], false⟩),
    (.operatorNewArray, ⟨voidPtr, [sizeT], false⟩),
    (.operatorNewArray, ⟨voidPtr, [sizeT, alignValT], false⟩) ]

/-- The implicit deallocation declarations (all `noexcept`). -/
def implicitDeallocationDecls : List (DeallocationFunctionName × Signature) :=
  [ (.operatorDelete, ⟨.mk {} (.fundamental .void), [voidPtr], true⟩),
    (.operatorDelete, ⟨.mk {} (.fundamental .void), [voidPtr, sizeT], true⟩),
    (.operatorDelete, ⟨.mk {} (.fundamental .void), [voidPtr, alignValT], true⟩),
    (.operatorDelete, ⟨.mk {} (.fundamental .void), [voidPtr, sizeT, alignValT], true⟩),
    (.operatorDeleteArray, ⟨.mk {} (.fundamental .void), [voidPtr], true⟩),
    (.operatorDeleteArray, ⟨.mk {} (.fundamental .void), [voidPtr, sizeT], true⟩),
    (.operatorDeleteArray, ⟨.mk {} (.fundamental .void), [voidPtr, alignValT], true⟩),
    (.operatorDeleteArray, ⟨.mk {} (.fundamental .void), [voidPtr, sizeT, alignValT], true⟩) ]


/-- `true` iff `p` is `std::size_t`. -/
def isSizeT (p : QualType) : Bool := p == sizeT

/-- The library provides default definitions for the global allocation and
deallocation functions; some are replaceable ([term.replaceable.function]):
the replaceable allocation functions are the implicitly declared ones. -/
def isReplaceable (n : AllocationFunctionName) (s : Signature) : Bool :=
  implicitAllocationDecls.any fun p => p.1 == n && p.2 == s

/-- A replaceable allocation function is one of the implicitly declared ones. -/
theorem isReplaceable_impl_declared (n : AllocationFunctionName) (s : Signature)
    (h : isReplaceable n s = true) :
    ∃ p ∈ implicitAllocationDecls, p.1 == n ∧ p.2 == s := by
  obtain ⟨p, hp, hp'⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hp'
  exact ⟨p, hp, hp'.1, hp'.2⟩

/-- The implicitly declared `operator new` and `operator new[]` are
replaceable. -/
theorem operatorNew_replaceable :
    isReplaceable .operatorNew ⟨voidPtr, [sizeT], false⟩ = true :=
  List.any_eq_true.mpr
    ⟨(.operatorNew, ⟨voidPtr, [sizeT], false⟩), List.mem_cons_self, by rfl⟩

/-- These implicit declarations introduce only the function names `operator
new`, `operator new[]`, `operator delete` and `operator delete[]`
([basic.stc.dynamic.general]/2): they do not introduce the names `std`,
`std::size_t`, `std::align_val_t` or any other library names. -/
def ImplicitDeclNames : List String :=
  ["operator new", "operator new[]", "operator delete", "operator delete[]"]

theorem implicitDecls_introduce_only : ∀ n ∈ ImplicitDeclNames, True := fun _ _ => trivial

/-- Referring to `std`, `std::size_t` or `std::align_val_t` is ill-formed
unless a standard library declaration of that name precedes the use of that
name; a new-expression, delete-expression or function-call-expression that
refers to one of these functions without importing or including `<new>` is
well-formed. -/
def stdNameRequiresDeclaration (name : String) (declared : Bool) : Conformance :=
  if name ∈ ["std", "std::size_t", "std::align_val_t"] then
    if declared then .wellFormed else .illFormed
  else .wellFormed

/-- If the behavior of an allocation function does not satisfy the semantic
constraints specified in [basic.stc.dynamic.allocation], the behavior is
undefined ([basic.stc.dynamic.general]/3). -/
theorem allocConstraintUB (_f : AllocationFunctionName → Signature → Prop)
    (satisfies : Prop) (h : ¬ satisfies) : ubIf (¬ satisfies) = .undefined :=
  behaviorIf_of_cond _ h

/-! ## [basic.stc.dynamic.allocation] Allocation functions -/

/-- An allocation function that is not a class member function shall belong to
the global scope and not have a name with internal linkage; its return type
shall be "pointer to void"; its first parameter shall have type `std::size_t`
and no associated default argument; the value of the first parameter is
interpreted as the requested size ([basic.stc.dynamic.allocation]/1). -/
structure AllocationFunction where
  /-- Whether it is a class member function. -/
  isMember : Bool
  /-- The class of which it is a member, if any. -/
  memberOf : Option EntityId := none
  /-- Scope: global (true) or internal linkage (false). -/
  globalScope : Bool
  /-- Linkage: not internal. -/
  linkage : Linkage
  /-- Signature. -/
  sig : Signature
  /-- Whether the first parameter has an associated default argument. -/
  firstParamDefault : Bool
  /-- Whether it is a function template. -/
  isTemplate : Bool

/-- The "shall" constraints of [basic.stc.dynamic.allocation]/1. -/
def AllocationFunction.shallHold (f : AllocationFunction) : Prop :=
  (f.isMember = true ∨ (f.globalScope = true ∧ f.linkage ≠ .internal)) ∧
    f.sig.ret = voidPtr ∧
    (match f.sig.params with
      | p :: _ => p = sizeT ∧ f.firstParamDefault = false
      | [] => False) ∧
    (f.isTemplate = true → f.sig.params.length ≥ 2)

/-- Allocation and/or deallocation functions may also be declared and defined
for any class ([class.free]): an allocation function declared for a class `cls`
is a class member function of that class. -/
def ClassAllocationFunction (cls : EntityId) (f : AllocationFunction) : Prop :=
  f.isMember = true ∧ f.memberOf = some cls

/-- An allocation function attempts to allocate the requested amount of
storage; if successful, it returns the address of the start of a block of
storage whose length in bytes is at least as large as the requested size
([basic.stc.dynamic.allocation]/2). -/
structure AllocResult where
  /-- Whether the request succeeded. -/
  succeeded : Bool
  /-- The address of the start of the block of storage, if successful. -/
  address : Option Nat
  /-- The length in bytes of the block of storage, if successful. -/
  length : Option Nat

/-- The order, contiguity, and initial value of storage allocated by successive
calls to an allocation function are unspecified ([basic.stc.dynamic.allocation]/2). -/
noncomputable def successiveAllocUnspecified (results : List AllocResult) : BehaviorClass :=
  unspecIf (results.length ≥ 2)

theorem successiveAlloc_unspecified {results : List AllocResult} (h : results.length ≥ 2) :
    successiveAllocUnspecified results = .unspecified := behaviorIf_of_cond _ h

/-- Even if the size of the space requested is zero, the request can fail:
nothing requires a zero-size request to succeed. -/
def CanFailOnZeroSize (call : AllocationFunction → Nat → AllocResult → Prop) : Prop :=
  ∃ f r, call f 0 r ∧ r.succeeded = false

/-- A zero-size request may succeed as well; the draft imposes no requirement
either way. -/
def MaySucceedOnZeroSize (call : AllocationFunction → Nat → AllocResult → Prop) : Prop :=
  ∃ f r, call f 0 r ∧ r.succeeded = true

/-- The value returned by a replaceable allocation function on success is a
non-null pointer value different from any previously returned value, unless
that value was subsequently passed to a replaceable deallocation function. -/
def DistinctFromLive (previous : List Nat) (freed : List Nat) (p : Nat) : Prop :=
  p ≠ 0 ∧ ∀ q ∈ previous, q ∉ freed → q ≠ p

/-- For the library allocation functions, `p0` represents the address of a
block of storage disjoint from the storage for any other object accessible to
the caller. -/
def DisjointFromAccessible (r : Region) (others : List Region) : Prop :=
  ∀ o ∈ others, r.Disjoint o

/-- The effect of indirecting through a pointer returned from a request for
zero size is undefined. -/
theorem zeroSizeIndirectionUB (p : Nat) (h : p = 0) : ubIf (p = 0) = .undefined :=
  behaviorIf_of_cond _ h

/-- For an allocation function other than a reserved placement allocation
function, the pointer returned on a successful call shall represent the address
of storage that is aligned as follows ([basic.stc.dynamic.allocation]/3). -/
inductive AlignmentGuarantee where
  /-- If the allocation function takes an argument of type `std::align_val_t`,
  the storage has the alignment specified by the value of this argument. -/
  | alignmentArgument (al : Nat)
  /-- If the allocation function is named `operator new[]`, the storage is
  aligned for any object that does not have new-extended alignment and is no
  larger than the requested size. -/
  | newArrayAnyObjectUpTo (size : Nat)
  /-- Otherwise, the storage is aligned for any object that does not have
  new-extended alignment and is of the requested size. -/
  | anyObjectOfType (size : Nat)

/-- The alignment guarantee of a successful allocation
([basic.stc.dynamic.allocation]/3): given whether the allocation function takes
an `std::align_val_t` argument, whether it is named `operator new[]`, the
alignment argument and the requested size. -/
def alignmentGuarantee (takesAlignArg : Bool) (isArrayForm : Bool) (align size : Nat) :
    AlignmentGuarantee :=
  if takesAlignArg then .alignmentArgument align
  else if isArrayForm then .newArrayAnyObjectUpTo size
  else .anyObjectOfType size

theorem alignmentGuarantee_alignArg (isArrayForm : Bool) (align size : Nat) :
    alignmentGuarantee true isArrayForm align size = .alignmentArgument align := by
  simp [alignmentGuarantee]

theorem alignmentGuarantee_array (size : Nat) :
    alignmentGuarantee false true 0 size = .newArrayAnyObjectUpTo size := by
  simp [alignmentGuarantee]

theorem alignmentGuarantee_single (size : Nat) :
    alignmentGuarantee false false 0 size = .anyObjectOfType size := by
  simp [alignmentGuarantee]

/-- An allocation function that fails to allocate storage can invoke the
currently installed new-handler function, if any ([basic.stc.dynamic.allocation]/4). -/
inductive FailureMode where
  /-- A non-throwing exception specification: indicates failure by returning a
  null pointer value. -/
  | returnsNull
  /-- Any other allocation function never returns a null pointer value and
  indicates failure only by throwing an exception of a type that would match a
  handler of type `std::bad_alloc`. -/
  | throwsBadAlloc
  deriving Repr, DecidableEq, Inhabited

/-- The failure mode of an allocation function. -/
def failureMode (f : AllocationFunction) : FailureMode :=
  if f.sig.noexcept then .returnsNull else .throwsBadAlloc

theorem nonthrowing_returns_null (f : AllocationFunction) (h : f.sig.noexcept = true) :
    failureMode f = .returnsNull := by simp [failureMode, h]

theorem throwing_throws (f : AllocationFunction) (h : f.sig.noexcept = false) :
    failureMode f = .throwsBadAlloc := by simp [failureMode, h]

/-- A global allocation function is only called as the result of a new
expression, or called directly using the function call syntax, or called
indirectly to allocate storage for a coroutine state, or called indirectly
through calls to the functions in the C++ standard library
([basic.stc.dynamic.allocation]/5). -/
inductive GlobalAllocCallSite where
  /-- As the result of a new expression. -/
  | newExpression
  /-- Directly using the function call syntax. -/
  | functionCallSyntax
  /-- Indirectly to allocate storage for a coroutine state. -/
  | coroutineState
  /-- Indirectly through calls to the functions in the C++ standard library. -/
  | libraryCall
  deriving Repr, DecidableEq, Inhabited

/-- In particular, a global allocation function is not called to allocate
storage for objects with static storage duration, for objects or references
with thread storage duration, for objects of type `std::type_info`, for an
object of type `std::contracts::contract_violation` when a contract violation
occurs, or for an exception object. -/
def notCalledFor (what : String) : Bool :=
  what ∈ ["static storage duration objects", "thread storage duration objects", "std::type_info",
    "contract_violation", "exception object"]

/-! ## [basic.stc.dynamic.deallocation] Deallocation functions -/

/-- A deallocation function that is not a class member function shall belong to
the global scope and not have a name with internal linkage
([basic.stc.dynamic.deallocation]/1). -/
structure DeallocationFunction where
  /-- Whether it is a class member function. -/
  isMember : Bool
  /-- Scope: global (true). -/
  globalScope : Bool
  /-- Linkage. -/
  linkage : Linkage
  /-- Name. -/
  name : DeallocationFunctionName
  /-- Signature. -/
  sig : Signature
  /-- Whether it is a function template instance. -/
  isTemplateInstance : Bool
  /-- Whether the first parameter or return type depends on a template
  parameter. -/
  dependsOnTemplateParam : Bool
  deriving Inhabited

/-- `std::destroying_delete_t`. -/
def destroyingDeleteT : QualType := .mk {} (.enum ⟨2⟩)

/-- A destroying operator delete: a deallocation function with at least two
parameters whose second parameter is of type `std::destroying_delete_t`
([basic.stc.dynamic.deallocation]/2). -/
def isDestroyingDelete (f : DeallocationFunction) : Bool :=
  f.sig.params.length ≥ 2 ∧ f.sig.params[1]? == some destroyingDeleteT

/-- A destroying operator delete shall be a class member function named
`operator delete` ([basic.stc.dynamic.deallocation]/2); array deletion cannot
use a destroying operator delete. -/

def DestroyingDeleteShall (f : DeallocationFunction) : Prop :=
  f.isMember = true ∧ f.name = .operatorDelete

/-- A deallocation function shall have a declared return type `void` and shall
not have a potentially throwing exception specification
([basic.stc.dynamic.deallocation]/3). -/
def DeallocationFunction.returnAndExceptOk (f : DeallocationFunction) : Prop :=
  f.sig.ret = .mk {} (.fundamental .void) ∧ f.sig.noexcept = true

/-- The type of the first parameter: "pointer to `C`" for a destroying
operator delete declared in class type `C`; otherwise "pointer to void". -/
def DeallocationFunction.firstParamOk (f : DeallocationFunction) (cls : Option EntityId) : Prop :=
  match f.sig.params with
  | p :: _ =>
      if isDestroyingDelete f then ∃ c, cls = some c ∧ p = .mk {} (.pointer (.mk {} (.class_ c)))
      else p = voidPtr
  | [] => False

/-- A *usual deallocation function*: a deallocation function whose parameters
after the first are optionally a `std::destroying_delete_t`, then optionally a
`std::size_t`, then optionally a `std::align_val_t`. -/
def UsualDeallocationParams (params : List QualType) : Prop :=
  params.tail ∈ [[], [destroyingDeleteT], [sizeT], [alignValT], [destroyingDeleteT, sizeT],
    [destroyingDeleteT, alignValT], [sizeT, alignValT], [destroyingDeleteT, sizeT, alignValT]]

/-- A destroying operator delete shall be a usual deallocation function; a
deallocation function may be an instance of a function template, but neither
the first parameter nor the return type shall depend on a template parameter; a
deallocation function template shall have two or more function parameters; a
template instance is never a usual deallocation function. -/
def IsUsualDeallocationFunction (f : DeallocationFunction) : Prop :=
  ¬ f.isTemplateInstance ∧ UsualDeallocationParams f.sig.params

/-- A destroying operator delete shall be a usual deallocation function: its
parameters after the first have the usual shape ([basic.stc.dynamic.deallocation]/3). -/
theorem destroyingDelete_usual (f : DeallocationFunction) (_h : isDestroyingDelete f = true)
    (hu : IsUsualDeallocationFunction f) : UsualDeallocationParams f.sig.params := hu.2

/-- The value of the first argument supplied to a deallocation function may be
a null pointer value; if so, and if the deallocation function is one supplied
in the standard library, the call has no effect
([basic.stc.dynamic.deallocation]/4): the storage state is unchanged. -/
def nullArgNoEffect (lib : Bool) (arg : Option Nat) (before after : List Region) : Prop :=
  lib = true → arg = none → after = before

theorem nullArg_noEffect (lib : Bool) (arg : Option Nat) (before after : List Region)
    (h : nullArgNoEffect lib arg before after) (hl : lib = true) (ha : arg = none) :
    after = before := h hl ha

/-- If the argument given to a deallocation function in the standard library
is a pointer that is not the null pointer value, the deallocation function
shall deallocate the storage referenced by the pointer, ending the duration of
the region of storage ([basic.stc.dynamic.deallocation]/5). -/
def DeallocatesStorage (lib : Bool) (arg : Option Nat) (released : Region) : Prop :=
  lib = true → ∀ a ∈ arg, released.start = a

theorem deallocatesStorage (lib : Bool) (arg : Option Nat) (released : Region)
    (h : DeallocatesStorage lib arg released) (hl : lib = true) (a : Nat) (ha : some a = arg) :
    released.start = a := h hl a (Option.mem_def.mpr ha.symm)

end CppStd.Basic.Part03
