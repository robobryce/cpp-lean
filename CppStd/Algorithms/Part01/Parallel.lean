import CppStd.Algorithms.Part01.Requirements
import CppStd.Algorithms.Part01.Policy

/-!
# [algorithms.parallel]: parallel algorithms

Draft source: `source/algorithms.tex`, lines 276–618
([algorithms.parallel.defns], [algorithms.parallel.user],
[algorithms.parallel.exec], [algorithms.parallel.exceptions]).
-/

namespace CppStd.Algorithms.Part01

/-! ## [algorithms.parallel.defns] -/

/-- [algorithms.parallel.defns]/2: a template parameter of a function
template: its name and, if constrained by a concept, the concept's name. -/
structure TemplateParam where
  /-- The parameter's name. -/
  name : String
  /-- The concept constraining it, if any. -/
  constraint : Option String := none
  deriving Repr, DecidableEq

/-- [algorithms.parallel.overloads]/1: the type of a function parameter, as far
as the rules on parallel overloads need it. -/
inductive ParamType where
  /-- `T&&` for the template parameter named `T`. -/
  | forwardingRef (tparam : String)
  /-- Any other parameter type, by its spelling. -/
  | other (spelling : String)
  deriving Repr, DecidableEq

/-- [algorithms.parallel.defns]/2: a function template listed in this
document. -/
structure AlgorithmDecl where
  /-- The algorithm's name. -/
  name : String
  /-- The template parameters. -/
  tparams : List TemplateParam
  /-- The function parameter types. -/
  params : List ParamType
  deriving Repr, DecidableEq

/-- [algorithms.parallel.defns]/2: a template parameter is an *execution
policy template parameter* if it is named `ExecutionPolicy` or constrained by
the exposition-only concept *execution-policy*. -/
def TemplateParam.isExecutionPolicyParam (t : TemplateParam) : Bool :=
  t.name == "ExecutionPolicy" || t.constraint == some "execution-policy"

/-- [algorithms.parallel.defns]/2: the execution policy template parameter of
a function template, if it has one. -/
def AlgorithmDecl.policyParam (d : AlgorithmDecl) : Option TemplateParam :=
  d.tparams.find? (·.isExecutionPolicyParam)

/-- [algorithms.parallel.defns]/2: a *parallel algorithm* is a function
template listed in this document with a template parameter named
`ExecutionPolicy` or constrained by *execution-policy*. -/
def AlgorithmDecl.isParallelAlgorithm (d : AlgorithmDecl) : Bool :=
  d.policyParam.isSome

/-- [algorithms.parallel.defns]/3: the four kinds of function through which a
parallel algorithm accesses objects indirectly accessible via its arguments. -/
inductive ElementAccessKind where
  /-- Operations of the categories of the iterators, sentinels, or `mdspan`
  types that the algorithm is instantiated with. -/
  | iteratorOperation
  /-- Operations on the sequence elements that are required by the
  algorithm's specification. -/
  | elementOperation
  /-- User-provided invocable objects to be applied during the execution of
  the algorithm, if required by the specification. -/
  | userInvocable
  /-- Operations on those invocable objects required by the specification. -/
  | invocableOperation
  deriving Repr, DecidableEq

/-- [algorithms.parallel.defns]/3: a function a parallel algorithm might
invoke, described by the facts the definition of *element access function*
depends on. -/
structure InvokedFunction where
  /-- Description of the function. -/
  name : String
  /-- Which of the four kinds of the list it is, if any. -/
  kind : Option ElementAccessKind
  /-- Whether the algorithm's specification (or, for iterator operations, the
  category of the type it is instantiated with) requires it. -/
  requiredBySpecification : Bool
  deriving Repr, DecidableEq

/-- [algorithms.parallel.defns]/3: the *element access functions* are the
functions of the four listed kinds that the instantiation's categories or the
algorithm's specification require. A parallel algorithm accesses objects
indirectly accessible via its arguments only by invoking these. -/
def InvokedFunction.isElementAccessFunction (f : InvokedFunction) : Bool :=
  f.kind.isSome && f.requiredBySpecification

/-- [algorithms.parallel.defns]/3: an implementation's indirect accesses
conform when every function used for them is an element access function. -/
def accessesOnlyViaElementAccessFunctions (used : List InvokedFunction) : Bool :=
  used.all (·.isElementAccessFunction)

/-- [algorithms.parallel.defns]/4 (example): the element access functions the
`sort` function may invoke. -/
def sortElementAccessFunctions : List InvokedFunction := [
  ⟨"operations of the random-access iterator of the actual template argument",
    some .iteratorOperation, true⟩,
  ⟨"swap on the elements of the sequence", some .elementOperation, true⟩,
  ⟨"the user-provided Compare function object", some .userInvocable, true⟩]

/-- [algorithms.parallel.defns]/4 (example): each function in the example is
an element access function, and the template parameter name
`RandomAccessIterator` is what implies the iterator operations
([algorithms.requirements]/4). -/
theorem sort_example :
    accessesOnlyViaElementAccessFunctions sortElementAccessFunctions = true ∧
    iteratorParamCategory "RandomAccessIterator" = some .randomAccess := by decide

-- An operation on the elements that `sort`'s specification does not require
-- (e.g. calling a member function of an element) is not an element access function.
#guard !(InvokedFunction.mk "element.frobnicate()" (some .elementOperation) false).isElementAccessFunction
#guard !(InvokedFunction.mk "global helper" none true).isElementAccessFunction

/-- [algorithms.parallel.defns]/5: a standard library function, described by
the facts the definition of *vectorization-unsafe* depends on. -/
structure StdLibFunction where
  /-- Name of the function. -/
  name : String
  /-- It is specified to synchronize with another function invocation. -/
  synchronizesWithAnother : Bool
  /-- Another function invocation is specified to synchronize with it. -/
  anotherSynchronizesWithIt : Bool
  /-- It is a memory allocation or deallocation function. -/
  isAllocationOrDeallocation : Bool
  /-- It is a lock-free atomic modify-write operation ([atomics.order]). -/
  isLockFreeAtomicModifyWrite : Bool
  deriving Repr, DecidableEq

/-- [algorithms.parallel.defns]/5: a standard library function is
*vectorization-unsafe* if it is specified to synchronize with another function
invocation, or another function invocation is specified to synchronize with
it, and if it is not a memory allocation or deallocation function or lock-free
atomic modify-write operation. -/
def StdLibFunction.vectorizationUnsafe (f : StdLibFunction) : Bool :=
  (f.synchronizesWithAnother || f.anotherSynchronizesWithIt) &&
    !(f.isAllocationOrDeallocation || f.isLockFreeAtomicModifyWrite)

/-- [algorithms.parallel.defns]/5 (example): `mutex::lock`, called by the
constructor of `lock_guard`; it synchronizes with prior `unlock` calls
([thread.mutex.requirements.mutex]). -/
def mutexLock : StdLibFunction := ⟨"std::mutex::lock", true, true, false, false⟩

/-- [algorithms.parallel.defns]/5: `operator new`, a memory allocation
function (it synchronizes with other allocations, [new.delete.dataraces]). -/
def operatorNew : StdLibFunction := ⟨"operator new", true, true, true, false⟩

/-- [algorithms.parallel.defns]/5: a lock-free `atomic<int>::fetch_add`. -/
def lockFreeFetchAdd : StdLibFunction := ⟨"std::atomic<int>::fetch_add", true, true, false, true⟩

/-- [algorithms.parallel.defns]/5: a function with no specified
synchronization. -/
def stdAbs : StdLibFunction := ⟨"std::abs", false, false, false, false⟩

#guard mutexLock.vectorizationUnsafe
#guard !operatorNew.vectorizationUnsafe
#guard !lockFreeFetchAdd.vectorizationUnsafe
#guard !stdAbs.vectorizationUnsafe

/-- [algorithms.parallel.defns]/5: memory allocation and deallocation
functions and lock-free atomic modify-write operations are never
vectorization-unsafe. -/
theorem not_vectorizationUnsafe_of_exempt (f : StdLibFunction)
    (h : f.isAllocationOrDeallocation = true ∨ f.isLockFreeAtomicModifyWrite = true) :
    f.vectorizationUnsafe = false := by
  cases h with
  | inl h => simp [StdLibFunction.vectorizationUnsafe, h]
  | inr h => simp [StdLibFunction.vectorizationUnsafe, h]

/-! ## [algorithms.parallel.user] -/

/-- [algorithms.parallel.user]/1: the template parameter names whose
arguments are subject to the paragraph: `Predicate`, `BinaryPredicate`,
`Compare`, `UnaryOperation`, `BinaryOperation`, `BinaryOperation1`,
`BinaryOperation2`, `BinaryDivideOp`. -/
def parallelUserParamNames : List FunctionObjectParam :=
  [.predicate, .binaryPredicate, .compare, .unaryOperation, .binaryOperation,
   .binaryOperation1, .binaryOperation2, .binaryDivideOp]

/-- [algorithms.parallel.user]/1: every function-object parameter name of this
Clause is in the list. -/
theorem parallelUserParamNames_complete (p : FunctionObjectParam) :
    p ∈ parallelUserParamNames := by
  cases p <;> simp [parallelUserParamNames]

/-- [algorithms.parallel.user]/1: how an invocable object (or operator) comes
to be used by a parallel algorithm. -/
inductive UserCallableSource where
  /-- Passed as an object of a type denoted by a template parameter with one
  of the listed names. -/
  | namedParam (p : FunctionObjectParam)
  /-- Passed as an object of a type constrained by a concept;
  `requiresRegularInvocable` says the concept's semantic requirements include
  that the type models `regular_invocable`. -/
  | constrained (requiresRegularInvocable : Bool)
  /-- An operator used by the analogous overload that is formed by an
  invocation with the specified default predicate or operation (e.g. `==`
  for `find`, `<` for `sort`, `+` for `reduce`). -/
  | defaultOperator
  /-- Anything else (e.g. the function of `for_each`, named `Function`). -/
  | otherParam
  deriving Repr, DecidableEq

/-- [algorithms.parallel.user]/1: whether the paragraph applies to a callable
from this source. -/
def UserCallableSource.subjectToRule : UserCallableSource → Bool
  | .namedParam _ => true
  | .constrained r => r
  | .defaultOperator => true
  | .otherParam => false

/-- [algorithms.parallel.user]/1: a callable used by a parallel algorithm,
with what it does through its arguments. -/
structure UserCallable where
  /-- How it is supplied. -/
  source : UserCallableSource
  /-- It directly or indirectly modifies objects via its arguments. -/
  modifiesViaArguments : Bool
  /-- It relies on the identity of the provided objects. -/
  reliesOnIdentity : Bool
  /-- The algorithm's specification says otherwise ("unless otherwise
  specified"). -/
  otherwiseSpecified : Bool := false
  deriving Repr, DecidableEq

/-- [algorithms.parallel.user]/1: unless otherwise specified, the callables
subject to the rule shall not directly or indirectly modify objects via their
arguments, nor shall they rely on the identity of the provided objects. -/
def UserCallable.meetsRequirement (c : UserCallable) : Bool :=
  c.otherwiseSpecified || !c.source.subjectToRule ||
    (!c.modifiesViaArguments && !c.reliesOnIdentity)

-- A pure predicate; a comparison that mutates its arguments; the `Function`
-- of `for_each`, which may modify its argument.
#guard (UserCallable.mk (.namedParam .predicate) false false false).meetsRequirement
#guard !(UserCallable.mk (.namedParam .compare) true false false).meetsRequirement
#guard !(UserCallable.mk (.constrained true) false true false).meetsRequirement
#guard !(UserCallable.mk .defaultOperator true false false).meetsRequirement
#guard (UserCallable.mk .otherParam true false false).meetsRequirement
#guard (UserCallable.mk (.namedParam .binaryOperation) true false true).meetsRequirement

/-- [algorithms.parallel.user]/1: for a callable subject to the rule, the
requirement is exactly: no modification via arguments and no reliance on
identity. -/
theorem UserCallable.meetsRequirement_iff (c : UserCallable)
    (hs : c.source.subjectToRule = true) (ho : c.otherwiseSpecified = false) :
    c.meetsRequirement = true ↔ c.modifiesViaArguments = false ∧ c.reliesOnIdentity = false := by
  simp [UserCallable.meetsRequirement, hs, ho]

/-! ## [algorithms.parallel.exec]: executions -/

/-- [algorithms.parallel.exec]/2, [intro.races]: an access to an object made
during an element access function invocation or by the algorithm itself. -/
structure Access where
  /-- The object accessed. -/
  obj : Nat
  /-- The access is specified as modifying the object (/2: "the modifying
  element access functions are those which are specified as modifying the
  object", e.g. `swap`, `++`, `--`, `@=`, assignments, for their left
  operand). -/
  modifies : Bool
  /-- The access is synchronized (performed under a lock or as an atomic
  operation). -/
  synchronized : Bool
  deriving Repr, DecidableEq

/-- [algorithms.parallel.exec]/4–/7: one invocation of an element access
function during the execution of a parallel algorithm: the thread of
execution it runs in, the half-open interval `[start, finish)` of abstract
time during which it executes, the accesses it makes, and the standard
library functions that user code called from it invokes. -/
structure Invocation where
  /-- The thread of execution. -/
  thread : Nat
  /-- Start of execution. -/
  start : Nat
  /-- End of execution. -/
  finish : Nat
  /-- Accesses to objects. -/
  accesses : List Access := []
  /-- Standard library functions invoked from user code in this invocation. -/
  userCalls : List StdLibFunction := []
  deriving Repr, DecidableEq

/-- [algorithms.parallel.exec]/5, /7 (notes), [intro.execution]: two
invocations overlap (are interleaved) if their execution intervals
intersect. -/
def Invocation.overlaps (a b : Invocation) : Bool :=
  a.start < b.finish && b.start < a.finish

/-- [algorithms.parallel.exec]: an execution of a parallel algorithm. -/
structure Execution where
  /-- The calling (invoking) thread of execution. -/
  invokingThread : Nat
  /-- Threads of execution implicitly created by the library to support
  parallel algorithm execution. -/
  libraryThreads : List Nat := []
  /-- The invocations of element access functions. -/
  invocations : List Invocation
  /-- Accesses the algorithm itself makes outside element access functions. -/
  algorithmAccesses : List Access := []
  deriving Repr, DecidableEq

/-- Helper for [algorithms.parallel.exec]/4, /6: `p x y` holds for every pair
of elements `x` before `y` in the list. -/
def pairwiseAll {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (p x) && pairwiseAll p xs

/-- Helper for [algorithms.parallel.exec]/4, /6: `pairwiseAll` holds when the property holds for all pairs of
members. -/
theorem pairwiseAll_of_forall {α : Type} (p : α → α → Bool) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, p a b = true) : pairwiseAll p l = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairwiseAll, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun b hb => h x (by simp) b (by simp [hb]),
      ih fun a ha b hb => h a (by simp [ha]) b (by simp [hb])⟩

namespace Execution

/-- [algorithms.parallel.exec]/4, /5: all invocations of element access
functions occur in the calling thread of execution. -/
def allInCallingThread (e : Execution) : Bool :=
  e.invocations.all fun i => i.thread == e.invokingThread

/-- [algorithms.parallel.exec]/6, /7: every invocation executes either in the
invoking thread of execution or in a thread of execution implicitly created
by the library. -/
def allInInvokingOrLibraryThreads (e : Execution) : Bool :=
  e.invocations.all fun i => i.thread == e.invokingThread || e.libraryThreads.contains i.thread

/-- [algorithms.parallel.exec]/4 (note), /6: invocations executing in the same
thread of execution are indeterminately sequenced with respect to each other:
they do not overlap ([intro.execution]). -/
def sameThreadSequenced (e : Execution) : Bool :=
  pairwiseAll (fun a b => a.thread != b.thread || !a.overlaps b) e.invocations

/-- [algorithms.parallel.exec]/4–/7: the executions each standard policy
permits.
* `sequenced_policy` (/4): all invocations occur in the calling thread, not
  interleaved.
* `unsequenced_policy` (/5): in the calling thread, in an unordered fashion,
  unsequenced with respect to one another (may interleave).
* `parallel_policy` (/6): in the invoking thread or a library-created thread;
  invocations in the same thread are indeterminately sequenced.
* `parallel_unsequenced_policy` (/7): in an unordered fashion in unspecified
  threads, each the invoking thread or a library-created one, unsequenced
  with respect to one another within each thread. -/
def permittedBy (e : Execution) : StdPolicy → Bool
  | .seq => e.allInCallingThread && e.sameThreadSequenced
  | .unseq => e.allInCallingThread
  | .par => e.allInInvokingOrLibraryThreads && e.sameThreadSequenced
  | .parUnseq => e.allInInvokingOrLibraryThreads

/-- Helper for [algorithms.parallel.exec]/8: the calling thread is among the
threads the parallel policies allow. -/
theorem allInInvokingOrLibraryThreads_of_calling (e : Execution)
    (h : e.allInCallingThread = true) : e.allInInvokingOrLibraryThreads = true := by
  simp only [allInCallingThread, allInInvokingOrLibraryThreads, List.all_eq_true,
    Bool.or_eq_true] at *
  exact fun i hi => Or.inl (h i hi)

/-- [algorithms.parallel.exec]/8 (note): the semantics of invocation with
`unsequenced_policy`, `parallel_policy` or `parallel_unsequenced_policy` allow
the implementation to fall back to sequential execution: every execution
permitted by `sequenced_policy` is permitted by each of the others. -/
theorem sequential_fallback (e : Execution) (p : StdPolicy) (h : e.permittedBy .seq = true) :
    e.permittedBy p = true := by
  simp only [permittedBy, Bool.and_eq_true] at h
  cases p <;>
    simp [permittedBy, h.1, h.2, allInInvokingOrLibraryThreads_of_calling e h.1]

/-- [algorithms.parallel.exec]/5–/7: `parallel_unsequenced_policy` is the
least restrictive standard policy: it permits whatever `unsequenced_policy` or
`parallel_policy` permits. -/
theorem parUnseq_most_permissive (e : Execution) (p : StdPolicy) (h : e.permittedBy p = true) :
    e.permittedBy .parUnseq = true := by
  cases p <;> simp only [permittedBy, Bool.and_eq_true] at h ⊢
  · exact allInInvokingOrLibraryThreads_of_calling e h.1
  · exact h.1
  · exact h
  · exact allInInvokingOrLibraryThreads_of_calling e h

/-- [execpol.seq]/1, [execpol.unseq]/1 with [algorithms.parallel.exec]/4, /5:
a policy that does not allow parallelization keeps every element access
function in the calling thread. -/
theorem calling_thread_of_not_parallel (e : Execution) (p : StdPolicy)
    (hp : p.mayParallelize = false) (h : e.permittedBy p = true) :
    e.allInCallingThread = true := by
  cases p <;> simp_all [permittedBy, StdPolicy.mayParallelize]

/-- [execpol.seq]/1, [execpol.par]/1 with [algorithms.parallel.exec]/4, /6:
a policy that does not allow vectorization never interleaves element access
functions on one thread of execution. -/
theorem sequenced_of_not_vectorized (e : Execution) (p : StdPolicy)
    (hp : p.mayVectorize = false) (h : e.permittedBy p = true) :
    e.sameThreadSequenced = true := by
  cases p <;> simp_all [permittedBy, StdPolicy.mayVectorize]

/-! ### /2: objects modified by element access functions -/

/-- [algorithms.parallel.exec]/2: the objects modified by element access
functions in this execution. -/
def modifiedObjects (e : Execution) : List Nat :=
  e.invocations.flatMap fun i => (i.accesses.filter (·.modifies)).map (·.obj)

/-- [algorithms.parallel.exec]/2: if an object is modified by an element
access function, the algorithm will perform no other unsynchronized accesses
to that object. -/
def noOtherUnsynchronizedAccess (e : Execution) : Bool :=
  e.algorithmAccesses.all fun a => a.synchronized || !e.modifiedObjects.contains a.obj

/-- [algorithms.parallel.exec]/2: when no element access function modifies
anything (a non-modifying algorithm with non-modifying callables), the rule
places no restriction on the algorithm's own accesses. -/
theorem noOtherUnsynchronizedAccess_of_readonly (e : Execution)
    (h : ∀ i ∈ e.invocations, ∀ a ∈ i.accesses, a.modifies = false) :
    e.noOtherUnsynchronizedAccess = true := by
  have hm : e.modifiedObjects = [] := by
    simp only [modifiedObjects, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
      List.filter_eq_nil_iff]
    intro i hi a ha
    simp [h i hi a ha]
  simp [noOtherUnsynchronizedAccess, hm]

/-! ### /5, /7: vectorization-unsafe functions -/

/-- [algorithms.parallel.exec]/5, /7: whether user code called from the
algorithm invokes a vectorization-unsafe standard library function. -/
def callsVectorizationUnsafe (e : Execution) : Bool :=
  e.invocations.any fun i => i.userCalls.any (·.vectorizationUnsafe)

/-- [algorithms.parallel.exec]/5, /7: the behavior of a program is undefined
if it invokes a vectorization-unsafe standard library function from user code
called from an `execution::unsequenced_policy` or
`execution::parallel_unsequenced_policy` algorithm. -/
def userCodeBehavior (e : Execution) (p : StdPolicy) : BehaviorClass :=
  if (p == .unseq || p == .parUnseq) && e.callsVectorizationUnsafe then .undefined else .defined

/-- [algorithms.parallel.exec]/5, /7: the rule applies exactly to the
policies that allow vectorization, i.e. interleaving on one thread. -/
theorem userCodeBehavior_undefined_iff (e : Execution) (p : StdPolicy) :
    e.userCodeBehavior p = .undefined ↔
      p.mayVectorize = true ∧ e.callsVectorizationUnsafe = true := by
  cases p <;> simp [userCodeBehavior, StdPolicy.mayVectorize]

/-! ### /6: data races are the caller's responsibility -/

/-- [intro.races]: two accesses conflict in a way that can race: same object,
at least one modifies it, and they are not both synchronized. -/
def conflicting (a b : Access) : Bool :=
  a.obj == b.obj && (a.modifies || b.modifies) && !(a.synchronized && b.synchronized)

/-- [algorithms.parallel.exec]/6 (note), [intro.races]: the execution contains
a data race between element access function invocations: two invocations in
different threads of execution make conflicting accesses. -/
def hasDataRace (e : Execution) : Bool :=
  !pairwiseAll
    (fun i j => i.thread == j.thread ||
      !(i.accesses.any fun x => j.accesses.any fun y => conflicting x y))
    e.invocations

/-- [algorithms.parallel.exec]/6 (third example): if every access to shared
objects is synchronized, no execution has a data race, whatever threads the
implementation uses. -/
theorem no_race_of_synchronized (e : Execution)
    (h : ∀ i ∈ e.invocations, ∀ a ∈ i.accesses, a.synchronized = true) :
    e.hasDataRace = false := by
  unfold hasDataRace
  rw [pairwiseAll_of_forall]
  · rfl
  · intro i hi j hj
    have : (i.accesses.any fun x => j.accesses.any fun y => conflicting x y) = false := by
      simp only [List.any_eq_false, List.any_eq_true, not_exists, not_and]
      intro x hx y hy
      simp [conflicting, h i hi x hx, h j hj y hy]
    simp [this]

/-- [algorithms.parallel.exec]/4, /5 with [intro.races]: with a policy that
does not allow parallelization there is only one thread of execution, hence no
data race between element access functions. -/
theorem no_race_of_calling_thread (e : Execution) (h : e.allInCallingThread = true) :
    e.hasDataRace = false := by
  unfold hasDataRace
  rw [pairwiseAll_of_forall]
  · rfl
  · intro i hi j hj
    simp only [allInCallingThread, List.all_eq_true, beq_iff_eq] at h
    simp [h i hi, h j hj]

end Execution

/-! ### Examples of [algorithms.parallel.exec]/6 and [algorithms.parallel.defns]/5 -/

/-- [algorithms.parallel.exec]/6 (first example): `for_each(par, …)` over
`a[] = {0,1}` whose function object does `v.push_back(i*2+1)`: two
invocations, each an unsynchronized modification of the container `v`
(object 0), here run in the invoking thread 0 and a library thread 1. -/
def pushBackExample : Execution where
  invokingThread := 0
  libraryThreads := [1]
  invocations := [
    { thread := 0, start := 0, finish := 2, accesses := [⟨0, true, false⟩] },
    { thread := 1, start := 0, finish := 2, accesses := [⟨0, true, false⟩] }]

/-- [algorithms.parallel.exec]/6 (first example): the execution is one that
`parallel_policy` permits, and it has a data race because of the
unsynchronized access to the container `v`; `sequenced_policy` does not permit
it. -/
theorem pushBackExample_race :
    pushBackExample.permittedBy .par = true ∧ pushBackExample.hasDataRace = true ∧
    pushBackExample.permittedBy .seq = false := by decide

/-- [algorithms.parallel.exec]/6 (third example): the same shape, but the
function object takes a `lock_guard` on a mutex around `++x`: the accesses to
`x` (object 0) are synchronized, and user code calls `mutex::lock`. -/
def lockedIncrementExample (thread2 start2 : Nat) : Execution where
  invokingThread := 0
  libraryThreads := [1]
  invocations := [
    { thread := 0, start := 0, finish := 2, accesses := [⟨0, true, true⟩],
      userCalls := [mutexLock] },
    { thread := thread2, start := start2, finish := start2 + 2, accesses := [⟨0, true, true⟩],
      userCalls := [mutexLock] }]

/-- [algorithms.parallel.exec]/6 (third example): under `parallel_policy` the
example "synchronizes access to object `x` ensuring that it is incremented
correctly": the execution on two threads is permitted, has no data race, and
the behavior is defined. -/
theorem lockedIncrement_par :
    (lockedIncrementExample 1 0).permittedBy .par = true ∧
    (lockedIncrementExample 1 0).hasDataRace = false ∧
    (lockedIncrementExample 1 0).userCodeBehavior .par = .defined := by decide

/-- [algorithms.parallel.defns]/5 (example): the same function object passed
to `for_each(execution::par_unseq, …)`. The policy permits the two
applications to be interleaved on the same thread of execution (which may
result in two consecutive calls to `m.lock()` on that thread, i.e. deadlock),
and because the `lock_guard` constructor calls the vectorization-unsafe
`m.lock()`, the behavior is undefined. Under `parallel_policy` the interleaved
single-thread execution is not permitted. -/
theorem lockGuard_parUnseq :
    (lockedIncrementExample 0 1).permittedBy .parUnseq = true ∧
    (lockedIncrementExample 0 1).sameThreadSequenced = false ∧
    (lockedIncrementExample 0 1).permittedBy .par = false ∧
    (lockedIncrementExample 0 1).userCodeBehavior .parUnseq = .undefined := by decide

/-- [algorithms.parallel.exec]/6 (second example): the function object does
`x.fetch_add(1)` and then spin-waits `while (x.load() == 1) { }` for another
iteration to change `x`. This is the state of one application: the value of
the atomic `x`, and whether this application has finished. -/
structure SpinState where
  /-- Value of `x`. -/
  x : Nat
  /-- The current application has left its spin loop. -/
  done : Bool
  deriving Repr, DecidableEq

/-- [algorithms.parallel.exec]/6 (second example): one step of the first
application when both iterations are executed sequentially on the same thread
of execution: no other application can run until this one returns (same-thread
invocations are indeterminately sequenced), so `x` keeps its value and the
loop exits only if `x != 1`. -/
def spinStepSequential (s : SpinState) : SpinState :=
  if s.x == 1 then s else { s with done := true }

/-- [algorithms.parallel.exec]/6 (second example): the example "depends on the
order of execution of the iterations, and will not terminate if both
iterations are executed sequentially on the same thread of execution": after
the first application's `fetch_add`, `x` is 1 and no number of steps leaves
the loop. -/
theorem spin_never_terminates_sequentially (n : Nat) :
    (stepN spinStepSequential n ⟨0 + 1, false⟩).done = false := by
  have h : ∀ n, stepN spinStepSequential n ⟨1, false⟩ = ⟨1, false⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [stepN, spinStepSequential] using ih
  simp [h n]

/-- [algorithms.parallel.exec]/6 (second example): if instead the other
application's `fetch_add` runs concurrently (in another thread) while the first
spins, `x` becomes 2 and the first application leaves its loop. -/
theorem spin_terminates_if_other_runs :
    (spinStepSequential ⟨1 + 1, false⟩).done = true := by decide

/-! ## [algorithms.parallel.exec]/3: copies of elements -/

/-- [algorithms.parallel.exec]/3: the properties of an element type `T` that
the paragraph tests ([meta.unary.prop]). -/
structure ElementTypeTraits where
  /-- `is_trivially_copy_constructible_v<T>`. -/
  triviallyCopyConstructible : Bool
  /-- `is_trivially_destructible_v<T>`. -/
  triviallyDestructible : Bool
  deriving Repr, DecidableEq

/-- [algorithms.parallel.exec]/3: unless otherwise stated, implementations may
make arbitrary copies of elements (with type `T`) from sequences where
`is_trivially_copy_constructible_v<T>` and `is_trivially_destructible_v<T>`
are `true`. -/
def mayMakeArbitraryCopies (t : ElementTypeTraits) (otherwiseStated : Bool := false) : Bool :=
  !otherwiseStated && t.triviallyCopyConstructible && t.triviallyDestructible

/-- [algorithms.parallel.exec]/3 (note): the address (identity) of the
argument a user-supplied function object is applied to, for the element at
`elementAddr`: the element itself when no copy may be made, otherwise the
element or any copy the implementation chose (`copyAddr`). -/
def argumentIdentities (t : ElementTypeTraits) (elementAddr copyAddr : Nat) : List Nat :=
  if mayMakeArbitraryCopies t then [elementAddr, copyAddr] else [elementAddr]

/-- [algorithms.parallel.exec]/3 (note): user-supplied function objects cannot
rely on object identity of arguments for such input sequences: for a
trivially copyable, trivially destructible element type the argument need not
be the element. -/
theorem identity_not_guaranteed (elementAddr copyAddr : Nat) :
    copyAddr ∈ argumentIdentities ⟨true, true⟩ elementAddr copyAddr := by
  simp [argumentIdentities, mayMakeArbitraryCopies]

/-- [algorithms.parallel.exec]/3: for other element types this paragraph gives
no license to copy: the argument is the element. -/
theorem identity_guaranteed (t : ElementTypeTraits)
    (h : t.triviallyCopyConstructible = false ∨ t.triviallyDestructible = false)
    (elementAddr copyAddr : Nat) : argumentIdentities t elementAddr copyAddr = [elementAddr] := by
  cases h with
  | inl h => simp [argumentIdentities, mayMakeArbitraryCopies, h]
  | inr h => simp [argumentIdentities, mayMakeArbitraryCopies, h]

/-! ## [algorithms.parallel.exec]/6, /7: forward progress of library threads -/

/-- [intro.progress]: the forward progress guarantees a thread of execution
can provide. -/
inductive ForwardProgress where
  | concurrent
  | parallel
  | weaklyParallel
  deriving Repr, DecidableEq

/-- [intro.progress]: strength of a guarantee (concurrent is stronger than
parallel, which is stronger than weakly parallel). -/
def ForwardProgress.strength : ForwardProgress → Nat
  | .concurrent => 2
  | .parallel => 1
  | .weaklyParallel => 0

/-- [algorithms.parallel.exec]/6, /9, /10 and [execpol.type]/2: the
implementation-defined aspects of parallel algorithm execution. -/
structure ParallelImpl extends PolicyTypes where
  /-- Whether threads of execution created by `thread` or `jthread` provide
  concurrent forward progress guarantees ([intro.progress]). -/
  threadsProvideConcurrentProgress : Bool
  /-- [algorithms.parallel.exec]/6: the implementation-defined forward
  progress guarantee of implicitly created threads when `thread` does not
  provide concurrent forward progress guarantees. -/
  implicitThreadProgressOtherwise : ForwardProgress
  /-- [algorithms.parallel.exec]/10: the implementation-defined semantics of
  parallel algorithms invoked with an execution policy object of
  implementation-defined type: the executions permitted. -/
  implDefinedPermits : EntityId → Execution → Bool

/-- [algorithms.parallel.exec]/6, /7: the forward progress guarantee provided
by a thread of execution implicitly created by the library, per policy.
`parallel_policy`: parallel forward progress guarantees if `thread`/`jthread`
threads provide concurrent ones, otherwise implementation-defined.
`parallel_unsequenced_policy`: weakly parallel. The other two policies create
no threads. -/
def ParallelImpl.libraryThreadProgress (I : ParallelImpl) : StdPolicy → Option ForwardProgress
  | .par =>
    some (if I.threadsProvideConcurrentProgress then .parallel
          else I.implicitThreadProgressOtherwise)
  | .parUnseq => some .weaklyParallel
  | .seq | .unseq => none

/-- [algorithms.parallel.exec]/6, /7: library threads exist exactly for the
policies that allow parallelization. -/
theorem ParallelImpl.libraryThreadProgress_isSome (I : ParallelImpl) (p : StdPolicy) :
    (I.libraryThreadProgress p).isSome = p.mayParallelize := by
  cases p <;> rfl

/-- [algorithms.parallel.exec]/6, /7: on an implementation whose `thread`s
provide concurrent forward progress, `parallel_policy`'s library threads give
a guarantee at least as strong as `parallel_unsequenced_policy`'s. -/
theorem ParallelImpl.par_progress_ge (I : ParallelImpl)
    (h : I.threadsProvideConcurrentProgress = true) :
    I.libraryThreadProgress .par = some .parallel ∧
    ForwardProgress.weaklyParallel.strength ≤ ForwardProgress.parallel.strength := by
  simp [ParallelImpl.libraryThreadProgress, h, ForwardProgress.strength]

/-- [algorithms.parallel.exec]/4–/7, /10: the executions permitted for any
execution policy; for implementation-defined policies the semantics are
implementation-defined. -/
def ParallelImpl.permits (I : ParallelImpl) : ExecutionPolicy → Execution → Bool
  | .std p, e => e.permittedBy p
  | .implDefined cls, e => I.implDefinedPermits cls e

/-- [algorithms.parallel.exec]/1: an execution policy template parameter
describes the manner in which the execution of a parallel algorithm may be
parallelized and the manner in which it applies the element access functions:
the policy is determined by the deduced type of that parameter, and with it
the set of permitted executions. `none` if the type is not an execution
policy. -/
def ParallelImpl.permitsForParam (I : ParallelImpl) (Ep : QualType) (e : Execution) :
    Option Bool :=
  (I.policyOfType (PolicyTypes.removeCvref Ep)).map fun p => I.permits p e

/-- [algorithms.parallel.exec]/1: for the deduced type `const P&` of a
standard policy object, the manner of execution is that of the policy `P`. -/
theorem ParallelImpl.permitsForParam_std (I : ParallelImpl) (p : StdPolicy) (cv : CV)
    (k : RefKind) (e : Execution) :
    I.permitsForParam (.mk {} (.reference k (.mk cv (I.typeOf p)))) e =
      some (e.permittedBy p) := by
  simp [ParallelImpl.permitsForParam, PolicyTypes.removeCvref, QualType.ty,
    PolicyTypes.policyOfType_typeOf, ParallelImpl.permits]

/-! ## [algorithms.parallel.exec]/9: the invoking thread -/

/-- [algorithms.parallel.exec]/9: what the invoking thread of execution is
doing at a point of an algorithm invocation that uses library-created
threads. -/
inductive InvokerActivity where
  /-- Temporarily blocked with forward progress guarantee delegation
  ([intro.progress]) on the completion of the library-managed threads. -/
  | blockedWithDelegation
  /-- Executing an element access function. -/
  | executingElementAccess
  /-- Anything else (e.g. scheduling work). -/
  | other
  deriving Repr, DecidableEq

/-- [algorithms.parallel.exec]/9: if an invocation of a parallel algorithm
uses threads of execution implicitly created by the library, then the invoking
thread will either temporarily block with forward progress guarantee
delegation, or eventually execute an element access function; it continues to
do so until the algorithm is finished. `trace` is the invoking thread's
activity from the call until the algorithm finishes: at every point it is
blocked with delegation, or it executes an element access function at that
point or later. -/
def invokerMakesProgress : List InvokerActivity → Bool
  | [] => true
  | a :: rest =>
    (a == .blockedWithDelegation || (a :: rest).any (· == .executingElementAccess)) &&
      invokerMakesProgress rest

/-- [algorithms.parallel.exec]/9: the requirement on an execution; it applies
only if library-created threads are used. -/
def invokerRequirement (usesLibraryThreads : Bool) (trace : List InvokerActivity) : Bool :=
  !usesLibraryThreads || invokerMakesProgress trace

-- Blocks until the workers are done; works alongside them; mixes both.
#guard invokerRequirement true [.blockedWithDelegation, .blockedWithDelegation]
#guard invokerRequirement true [.other, .executingElementAccess, .other, .executingElementAccess]
#guard invokerRequirement true [.other, .executingElementAccess, .blockedWithDelegation]
-- Stops participating without blocking with delegation before the end: not allowed.
#guard !invokerRequirement true [.executingElementAccess, .other]
#guard !invokerRequirement true [.other, .other]
-- No library threads: the paragraph does not apply.
#guard invokerRequirement false [.other, .other]

/-- [algorithms.parallel.exec]/9: an invoking thread that only ever blocks
with delegation satisfies the requirement. -/
theorem invokerMakesProgress_blocked (n : Nat) :
    invokerMakesProgress (List.replicate n .blockedWithDelegation) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, invokerMakesProgress, ih]

/-- [algorithms.parallel.exec]/9: the requirement fails for any trace that
ends in an activity that is neither blocking with delegation nor an element
access function ("will continue to do so until the algorithm is finished"). -/
theorem invokerMakesProgress_ends_other (trace : List InvokerActivity) :
    invokerMakesProgress (trace ++ [.other]) = false := by
  induction trace with
  | nil => rfl
  | cons a rest ih => simp [invokerMakesProgress, ih]

/-! ## [algorithms.parallel.exceptions] -/

/-- [algorithms.parallel.exceptions]/1, /2: conditions arising during the
execution of a parallel algorithm. -/
structure RunConditions where
  /-- Temporary memory resources are required for parallelization. -/
  needsTemporaryMemory : Bool
  /-- (Such) temporary memory resources are available. -/
  temporaryMemoryAvailable : Bool
  /-- The invocation of an element access function exits via an uncaught
  exception. -/
  elementAccessThrows : Bool
  deriving Repr, DecidableEq

/-- [algorithms.parallel.exceptions]: a way a parallel algorithm invocation
can end. -/
inductive AlgorithmExit where
  /-- Returns normally. -/
  | returns
  /-- Throws a `bad_alloc` exception. -/
  | throwsBadAlloc
  /-- Determined by the policy for an escaping element-access exception. -/
  | byPolicy (d : ExceptionDisposition)
  deriving Repr, DecidableEq

/-- [algorithms.parallel.exceptions]/1, /2: the exits that the two paragraphs
prescribe for a run: if temporary memory resources are required for
parallelization and none are available, the algorithm throws `bad_alloc`; if
the invocation of an element access function exits via an uncaught exception,
the behavior is determined by the execution policy. (If both conditions
arise, either rule may apply first.) Otherwise the algorithm returns. -/
def prescribedExits (p : ExecutionPolicy) (r : RunConditions) : List AlgorithmExit :=
  let oom := if r.needsTemporaryMemory && !r.temporaryMemoryAvailable then [.throwsBadAlloc] else []
  let exc := if r.elementAccessThrows then [.byPolicy p.onElementAccessException] else []
  if (oom ++ exc).isEmpty then [.returns] else oom ++ exc

#guard prescribedExits (.std .par) ⟨true, false, false⟩ == [.throwsBadAlloc]
#guard prescribedExits (.std .par) ⟨true, true, false⟩ == [.returns]
#guard prescribedExits (.std .parUnseq) ⟨false, false, true⟩ == [.byPolicy .terminate]
#guard prescribedExits (.std .seq) ⟨true, false, true⟩ == [.throwsBadAlloc, .byPolicy .terminate]
#guard prescribedExits (.implDefined ⟨9⟩) ⟨false, true, true⟩ == [.byPolicy (.implDefined ⟨9⟩)]

/-- [algorithms.parallel.exceptions]/2 with [execpol.seq]/2–[execpol.unseq]/2:
with a standard policy, an exception escaping an element access function never
reaches the caller of the algorithm: the only exception the algorithm itself
can exit with is `bad_alloc`, and otherwise `terminate` is invoked. -/
theorem std_exits (p : StdPolicy) (r : RunConditions) :
    ∀ x ∈ prescribedExits (.std p) r,
      x = .returns ∨ x = .throwsBadAlloc ∨ x = .byPolicy .terminate := by
  intro x hx
  cases p <;> rcases r with ⟨a, b, c⟩ <;> cases a <;> cases b <;> cases c <;>
    simp [prescribedExits, ExecutionPolicy.onElementAccessException,
      StdPolicy.onElementAccessException] at hx <;> simp [hx]

/-- [algorithms.parallel.exceptions]/1: `bad_alloc` is prescribed exactly when
temporary memory is required and none is available. -/
theorem badAlloc_iff (p : ExecutionPolicy) (r : RunConditions) :
    AlgorithmExit.throwsBadAlloc ∈ prescribedExits p r ↔
      r.needsTemporaryMemory = true ∧ r.temporaryMemoryAvailable = false := by
  rcases r with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [prescribedExits]

end CppStd.Algorithms.Part01
