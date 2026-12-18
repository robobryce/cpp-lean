import CppStd.Algorithms.Part01.Parallel
import CppStd.Algorithms.Part01.Overloads

/-!
# Scope paragraphs and the inputs of the definitions they introduce

Draft source: `source/algorithms.tex`, lines 6–8 ([algorithms.general]/1) and
288–367 ([algorithms.parallel.defns]/1, /3, /5).
-/

namespace CppStd.Algorithms.Part01

/-! ## [algorithms.general]/1: algorithmic operations on sequences -/

/-- [algorithms.general]/1: where a sequence operated on by the components of
this Clause comes from: a container ([containers]), or any other sequence (an
iterator range `[first, last)`, an array, an `mdspan`, …). -/
inductive SequenceOrigin where
  /-- The elements of a container. -/
  | container
  /-- The elements of a sequence that is not a container. -/
  | otherSequence
  deriving Repr, DecidableEq

/-- [algorithms.general]/1: a sequence as the components of this Clause see
it: its origin and its elements in order. The elements are reached through an
iterator type the algorithm is parameterized by ([algorithms.requirements]/1);
`ofRange` below shows how a range of `n` steps yields such a sequence. -/
structure Sequence (α : Type) where
  /-- Whether the sequence is a container or another sequence. -/
  origin : SequenceOrigin
  /-- The elements of the sequence, in order. -/
  elements : List α
  deriving Repr

/-- [algorithms.general]/1: the sequence of a container ([containers]): its
elements. -/
def Sequence.fromContainer (xs : List α) : Sequence α where
  origin := .container
  elements := xs

/-- [algorithms.general]/1: an "other sequence": the range `[first, last)` of
`n` iterator steps, whose element at offset `k` is `deref k` ([input.iterators]
`*i`, then `++i`). -/
def Sequence.ofRange (n : Nat) (deref : Nat → α) : Sequence α where
  origin := .otherSequence
  elements := List.map deref (List.range n)

/-- [algorithms.general]/1: splitting a sequence at its `n`-th element into a
first and a second part; the two parts are disjoint in their elements, which
is what lets an operation on the sequence be spread over the parts. -/
def Sequence.split (s : Sequence α) (n : Nat) : Sequence α × Sequence α :=
  (⟨s.origin, s.elements.take n⟩, ⟨s.origin, s.elements.drop n⟩)

/-- [algorithms.general]/1: an algorithmic operation on a sequence, in the
form every operation of this Clause has at bottom: a fold over the elements
from an initial value (`count`, `accumulate`, `reduce`, … all compute such a
fold, or several). -/
def Sequence.fold (f : β → α → β) (init : β) (s : Sequence α) : β :=
  s.elements.foldl f init

/-- [algorithms.general]/1: performing the operation over the first part of a
split sequence and then over the second part computes the same result as
performing it over the whole sequence. -/
theorem Sequence.fold_split (f : β → α → β) (init : β) (s : Sequence α) (n : Nat) :
    (s.split n).2.fold f ((s.split n).1.fold f init) = s.fold f init := by
  simp only [Sequence.split, Sequence.fold]
  rw [← List.foldl_append, List.take_append_drop]

/-- [algorithms.general]/1: the parts of a split sequence concatenate back to
the sequence. -/
theorem Sequence.split_append (s : Sequence α) (n : Nat) :
    (s.split n).1.elements ++ (s.split n).2.elements = s.elements := by
  simp [Sequence.split, List.take_append_drop]

/-- [algorithms.general]/1: the operation on a container formed by
concatenating two containers is the operation on the first followed by the
operation on the second. -/
theorem Sequence.fromContainer_append_fold (xs ys : List α) (f : β → α → β) (init : β) :
    (Sequence.fromContainer (ys)).fold f ((Sequence.fromContainer xs).fold f init) =
    (Sequence.fromContainer (xs ++ ys)).fold f init := by
  simp [Sequence.fromContainer, Sequence.fold, List.foldl_append]

/- [algorithms.general]/1 (check): summing the elements of the container
`{1, 2, 3, 4}` in two parts gives the same result as summing it whole, and the
sequence of the range of 3 steps starting at 10 is `{10, 11, 12}`. -/
#guard (Sequence.fromContainer [1, 2, 3, 4]).split 2 |>.1.elements = [1, 2]
#guard (Sequence.fromContainer [1, 2, 3, 4]).fold (· + ·) 0 = 10
#guard (Sequence.fromContainer [1, 2, 3, 4]).split 2 |>.2.fold (· + ·)
    ((Sequence.fromContainer [1, 2, 3, 4]).split 2 |>.1.fold (· + ·) 0) = 10
#guard (Sequence.ofRange 3 (· + 10)).elements = [10, 11, 12]
#guard (Sequence.ofRange 3 (· + 10)).origin == SequenceOrigin.otherSequence

/-- [algorithms.general]/1, /2: a component of this Clause is available to a
C++ program through the header that declares the subclause describing it, as
printed in the summary table ([tab:algorithms.summary]). -/
def componentAvailableToPrograms (subclause : String) : Bool :=
  (headerOfSubclause subclause).isSome

/-- [algorithms.general]/1: every subclause of the summary table is described
in a block with a header, so each component the Clause describes may be used
by a program (the components are not mandatory to use). -/
theorem summary_components_available :
    algorithmsSummary.all (fun r => componentAvailableToPrograms r.subclause) = true := by
  decide

/-- [algorithms.general]/1: the Clause covers the subclauses listed in the
summary table and nothing else. -/
def algorithmsClauseSubclauses : List String := algorithmsSummary.map (·.subclause)

#guard algorithmsClauseSubclauses.length == 10
#guard algorithmsClauseSubclauses.contains "algorithms.parallel"
#guard !algorithmsClauseSubclauses.contains "containers"

/-! ## [algorithms.parallel.defns]/1: operations on sequences in parallel -/

/-- [algorithms.parallel.defns]/1: "in parallel": an execution of an algorithm
in which at least one element access function is invoked in a thread of
execution other than the calling thread. -/
def Execution.leavesCallingThread (e : Execution) : Bool :=
  e.invocations.any fun i => i.thread != e.invokingThread

/-- [algorithms.parallel.defns]/1: a *parallel* execution is one that leaves the
calling thread. -/
def Execution.isParallel (e : Execution) : Bool := e.leavesCallingThread

/-- [algorithms.parallel.defns]/1: an execution that runs in parallel cannot be
an execution permitted by a policy that does not allow parallelization
(`sequenced_policy`, `unsequenced_policy`: [algorithms.parallel.exec]/4, /5
keep every invocation in the calling thread). -/
theorem Execution.isParallel_of_permitted {e : Execution} {p : StdPolicy}
    (hp : p.mayParallelize = false) (h : e.permittedBy p = true) : e.isParallel = false := by
  have hc : e.allInCallingThread = true := calling_thread_of_not_parallel e p hp h
  simp only [allInCallingThread, List.all_eq_true, beq_iff_eq] at hc
  simp only [isParallel, leavesCallingThread, List.any_eq_false]
  intro i hi
  simp [hc i hi]

/-- [algorithms.parallel.defns]/1, [algorithms.parallel.exec]/6: a parallel
execution permitted by `parallel_policy` runs element access functions in a
thread implicitly created by the library. -/
theorem Execution.isParallel_permitted_par_uses_library_thread (e : Execution)
    (h : e.isParallel = true) (hp : e.permittedBy .par = true) : e.libraryThreads ≠ [] := by
  intro hc
  simp only [permittedBy, Bool.and_eq_true] at hp
  have hl := hp.1
  simp only [allInInvokingOrLibraryThreads, List.all_eq_true, Bool.or_eq_true, hc] at hl
  simp only [isParallel, leavesCallingThread, List.any_eq_true] at h
  let ⟨i, hi, ht⟩ := h
  have hm := hl i hi
  cases hm with
  | inl he => simp only [beq_iff_eq] at he; simp [he] at ht
  | inr hm => simp at hm

/- [algorithms.parallel.defns]/1 (check): interleaving two invocations on the
calling thread is not "in parallel", although the execution is permitted by
`parallel_unsequenced_policy`; the `push_back` example runs in parallel, hence
is permitted by no policy that does not allow parallelization. -/
#guard (lockedIncrementExample 0 1).isParallel = false
#guard pushBackExample.isParallel = true
#guard pushBackExample.permittedBy .seq = false
#guard pushBackExample.permittedBy .unseq = false
#guard pushBackExample.permittedBy .par = true

theorem pushBackExample_not_sequential :
    pushBackExample.isParallel = true ∧ pushBackExample.permittedBy .seq = false ∧
    pushBackExample.permittedBy .unseq = false := by decide

/-- [algorithms.parallel.defns]/1: the components that subclause
[algorithms.parallel] describes for performing operations on sequences in
parallel. -/
inductive ParallelComponent where
  /-- An execution policy type ([execpol.seq], [execpol.par],
  [execpol.parunseq], [execpol.unseq]) or an execution policy object
  ([execpol.objects]), declared in `<execution>`. -/
  | executionPolicy (p : ExecutionPolicy)
  /-- A parallel algorithm ([algorithms.parallel.defns]/2), invoked with a
  policy, performing an operation on the sequences denoted by its arguments. -/
  | parallelAlgorithm (d : AlgorithmDecl)
  deriving Repr

/-- [algorithms.parallel.defns]/1, /2: a component of the subclause is
well-formed exactly when a policy is an execution policy and an algorithm is a
parallel algorithm. -/
def ParallelComponent.isValid : ParallelComponent → Bool
  | .executionPolicy _ => true
  | .parallelAlgorithm d => d.isParallelAlgorithm

/-- [algorithms.parallel.defns]/1: the standard components: the four standard
policy types and objects and the parallel overloads of `sort` listed in this
document. -/
def standardParallelComponents : List ParallelComponent :=
  StdPolicy.all.map (fun p => .executionPolicy (.std p)) ++
    [.parallelAlgorithm sortParDecl, .parallelAlgorithm rangesSortParDecl]

/-- [algorithms.parallel.defns]/1: every standard component is well-formed,
and the subclause is declared in `<execution>` ([tab:algorithms.summary]). -/
theorem standardParallelComponents_valid :
    standardParallelComponents.all (·.isValid) = true ∧
    componentAvailableToPrograms "algorithms.parallel" = true ∧
    headerOfSubclause "algorithms.parallel" = some "<execution>" := by
  decide

/- [algorithms.parallel.defns]/1: a function template without an execution
policy template parameter is not a component of this subclause: it has no
parallel overload ([algorithms.parallel.overloads]). -/
#guard !(ParallelComponent.parallelAlgorithm sortDecl).isValid
#guard (ParallelComponent.parallelAlgorithm sortParDecl).isValid

/-- [algorithms.parallel.defns]/1: performing an operation on a sequence "in
parallel": the sequence is split into parts, each part is operated on from the
initial value (possibly in different threads of execution, since the parts
share no element), and the intermediate results are combined. For a fold, the
combination of the result of the first part with the operation on the second
part is the operation on the second part starting from that result; it equals
the sequential result. -/
def Sequence.foldParts (f : β → α → β) (init : β) (s : Sequence α) (n : Nat) : β × β :=
  ((s.split n).1.fold f init, (s.split n).2.fold f init)

/-- [algorithms.parallel.defns]/1: the first intermediate result, continued over the
second part, is the result of the sequential operation on the whole sequence. -/
theorem Sequence.foldParts_continue (f : β → α → β) (init : β) (s : Sequence α) (n : Nat) :
    (s.split n).2.fold f (s.foldParts f init n).1 = s.fold f init := by
  exact Sequence.fold_split f init s n

/- [algorithms.parallel.defns]/1 (check): the parts of `{1, 2, 3, 4}` split at
2 sum to `3` and `7`, and continuing `3` over the second part gives `10`. -/
#guard (Sequence.fromContainer [1, 2, 3, 4]).foldParts (· + ·) 0 2 = (3, 7)
#guard [3, 4].foldl (· + ·) 3 = 10

/-! ## [algorithms.parallel.defns]/3: which operations the iterator categories require -/

/-- [algorithms.parallel.defns]/3 (first item), [algorithms.requirements]/4:
an operation of an iterator category, i.e. one that iterators of the categories
in question support. -/
inductive IterOpKind where
  /-- `*i`, `++i`: operations of every iterator category ([input.iterators],
  [output.iterators]). -/
  | traversal
  /-- `*r = o`: writing through an output iterator ([output.iterators]). -/
  | write
  /-- `--i`: only bidirectional iterators ([bidirectional.iterators]). -/
  | backward
  /-- `i + n`, `i - n`, `i[n]`, `i - j`, `i < j`: random-access iterators
  ([random.access.iterators]). -/
  | randomAccess
  deriving Repr, DecidableEq

/-- [input.iterators]–[random.access.iterators]: which operations an iterator
of a category supports. The categories are cumulative (forward, bidirectional
and random-access iterators are input iterators; bidirectional and random-access
iterators are forward iterators; …), and output iterators support traversal and
writing. -/
def IterCategory.supportsOperation : IterCategory → IterOpKind → Bool
  | .input, .traversal => true
  | .input, _ => false
  | .output, .traversal => true
  | .output, .write => true
  | .output, _ => false
  | .forward, .traversal => true
  | .forward, _ => false
  | .bidirectional, .traversal => true
  | .bidirectional, .backward => true
  | .bidirectional, _ => false
  | .randomAccess, _ => true

/-- [algorithms.parallel.defns]/3 (first item): random-access iterators, the
strongest category, support every operation. -/
theorem IterCategory.randomAccess_supports_all (k : IterOpKind) :
    IterCategory.randomAccess.supportsOperation k = true := by cases k <;> rfl

/-- [algorithms.parallel.defns]/3 (first item), note ("See [algorithms.requirements]"):
an iterator operation is required for an iterator argument whose template
parameter is named `tparamName` exactly when the category that the name
implies ([algorithms.requirements]/4) supports the operation. -/
def iteratorOperationRequired (tparamName : String) (k : IterOpKind) : Bool :=
  Option.any (fun c => c.supportsOperation k) (iteratorParamCategory tparamName)

/-- [algorithms.parallel.defns]/3 (first item): the operation `k` of the
iterator type the algorithm is instantiated with, as a function the algorithm
invokes: an element access function exactly when the parameter's category
requires it. -/
def iteratorOperation (tparamName : String) (k : IterOpKind) : InvokedFunction :=
  { name := tparamName ++ " operation", kind := some .iteratorOperation,
    requiredBySpecification := iteratorOperationRequired tparamName k }

/-- [algorithms.parallel.defns]/3: an iterator operation is an element access
function exactly when it is required by the parameter's category. -/
theorem iteratorOperation_isElementAccessFunction (tparamName : String) (k : IterOpKind) :
    (iteratorOperation tparamName k).isElementAccessFunction =
      iteratorOperationRequired tparamName k := by
  simp [iteratorOperation, InvokedFunction.isElementAccessFunction]

/-- [algorithms.parallel.defns]/3: if an operation is required for a category,
it is required for every parameter name that implies the category. -/
theorem iteratorOperationRequired_of_category {c : IterCategory} {tparamName : String}
    (hc : iteratorParamCategory tparamName = some c) {k : IterOpKind}
    (hk : c.supportsOperation k = true) : iteratorOperationRequired tparamName k = true := by
  simp [iteratorOperationRequired, hc, hk]

/-- [algorithms.parallel.defns]/4 (example, first item): for `sort`, whose
iterator parameter is named `RandomAccessIterator`, all operations of a
random-access iterator are element access functions. -/
theorem sort_iterator_operations (k : IterOpKind) :
    (iteratorOperation "RandomAccessIterator" k).isElementAccessFunction = true := by
  rw [iteratorOperation_isElementAccessFunction]
  exact iteratorOperationRequired_of_category rfl (IterCategory.randomAccess_supports_all k)

/- [algorithms.parallel.defns]/3: `--i` on an argument whose parameter is
named `InputIterator` or `ForwardIterator` is not required by the category,
so it is not an element access function. -/
#guard !(iteratorOperation "InputIterator" .backward).isElementAccessFunction
#guard !(iteratorOperation "ForwardIterator" .backward).isElementAccessFunction
#guard (iteratorOperation "BidirectionalIterator" .backward).isElementAccessFunction
#guard !(iteratorOperation "InputIterator" .write).isElementAccessFunction
#guard (iteratorOperation "OutputIterator" .write).isElementAccessFunction
#guard (iteratorOperation "OutputIterator" .traversal).isElementAccessFunction
#guard (iteratorOperation "NoThrowForwardIterator" .traversal).isElementAccessFunction
-- A parameter name that implies no category requires nothing.
#guard !(iteratorOperation "NotAnIterator" .traversal).isElementAccessFunction

/-- [algorithms.parallel.defns]/3 (first item): all iterator operations
required by the category the parameter's name implies, as element access
functions. -/
def requiredIteratorOperations (tparamName : String) : List InvokedFunction :=
  ([IterOpKind.traversal, .write, .backward, .randomAccess].filter
    (iteratorOperationRequired tparamName)).map (iteratorOperation tparamName)

/-- [algorithms.parallel.defns]/3: the iterator operations required by a
parameter's category are all element access functions. -/
theorem requiredIteratorOperations_access_only_via (tparamName : String) :
    accessesOnlyViaElementAccessFunctions (requiredIteratorOperations tparamName) = true := by
  simp [accessesOnlyViaElementAccessFunctions, requiredIteratorOperations,
    iteratorOperation_isElementAccessFunction]

/-- [algorithms.parallel.defns]/3: the list contains an iterator operation
exactly when the parameter's category requires it. -/
theorem mem_requiredIteratorOperations_iff (tparamName : String) (k : IterOpKind) :
    iteratorOperation tparamName k ∈ requiredIteratorOperations tparamName ↔
      iteratorOperationRequired tparamName k = true := by
  constructor
  · intro h
    simp only [requiredIteratorOperations, List.mem_map] at h
    let ⟨a, ha, heq⟩ := h
    have hf := congrArg InvokedFunction.requiredBySpecification heq
    simp only [iteratorOperation] at hf
    simp only [List.mem_filter] at ha
    exact hf ▸ ha.2
  · intro h
    have hk : k ∈ [IterOpKind.traversal, .write, .backward, .randomAccess] := by
      cases k <;> simp
    exact List.mem_map.mpr ⟨k, by simp [List.mem_filter, hk, h], rfl⟩

/- [algorithms.parallel.defns]/4 (example, first item): `sort` requires all
four kinds of iterator operation; an `InputIterator` argument requires only
traversal. -/
#guard (requiredIteratorOperations "RandomAccessIterator").length == 4
#guard requiredIteratorOperations "InputIterator" == [iteratorOperation "InputIterator" .traversal]

/-! ## [algorithms.parallel.defns]/5: the synchronization specification -/

/-- [algorithms.parallel.defns]/5, [intro.races]: the specification's
"synchronizes with" relation between function invocations, restricted to the
standard library functions named here: a pair `(f, g)` means `f` is specified
to synchronize with `g`. -/
structure SyncSpec where
  /-- Pairs of function names `(f, g)` with `f` specified to synchronize with `g`. -/
  synchronizesWith : List (String × String)
  deriving Repr, DecidableEq

/-- [algorithms.parallel.defns]/5: under the specification `spec`, `f` is
specified to synchronize with another function invocation, or another function
invocation is specified to synchronize with it. -/
def StdLibFunction.specifiedToSynchronize (spec : SyncSpec) (f : StdLibFunction) : Bool :=
  spec.synchronizesWith.any (fun p => p.1 == f.name) || spec.synchronizesWith.any (fun p => p.2 == f.name)

/-- [algorithms.parallel.defns]/5: being specified to synchronize is membership
of the function's name in a pair of the specification, on either side. -/
theorem StdLibFunction.specifiedToSynchronize_iff (spec : SyncSpec) (f : StdLibFunction) :
    f.specifiedToSynchronize spec = true ↔
      ∃ p ∈ spec.synchronizesWith, p.1 = f.name ∨ p.2 = f.name := by
  simp only [StdLibFunction.specifiedToSynchronize, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  constructor
  · intro h
    cases h with
    | inl h => let ⟨p, hp, heq⟩ := h; exact ⟨p, hp, Or.inl heq⟩
    | inr h => let ⟨p, hp, heq⟩ := h; exact ⟨p, hp, Or.inr heq⟩
  · intro ⟨p, hp, h⟩
    cases h with
    | inl h => exact Or.inl ⟨p, hp, h⟩
    | inr h => exact Or.inr ⟨p, hp, h⟩

/-- [algorithms.parallel.defns]/5: the record of a standard library function
as the definition of *vectorization-unsafe* needs it, with the two
synchronization facts read off the specification `spec` instead of being
supplied. -/
def StdLibFunction.ofSpec (spec : SyncSpec) (name : String) (alloc lockFree : Bool) :
    StdLibFunction :=
  ⟨name, spec.synchronizesWith.any (fun p => p.1 == name),
    spec.synchronizesWith.any (fun p => p.2 == name), alloc, lockFree⟩

/-- [algorithms.parallel.defns]/5: for a function built from the
specification, the two synchronization fields are the two directions of the
specification relation, and their disjunction is `specifiedToSynchronize`. -/
theorem StdLibFunction.ofSpec_specifiedToSynchronize (spec : SyncSpec) (name : String)
    (alloc lockFree : Bool) :
    (StdLibFunction.ofSpec spec name alloc lockFree).specifiedToSynchronize spec =
      ((StdLibFunction.ofSpec spec name alloc lockFree).synchronizesWithAnother ||
        (StdLibFunction.ofSpec spec name alloc lockFree).anotherSynchronizesWithIt) := by
  rfl

/-- [algorithms.parallel.defns]/5: a function built from the specification is
vectorization-unsafe exactly when it is specified to synchronize (in either
direction) and is neither a memory allocation or deallocation function nor a
lock-free atomic modify-write operation. -/
theorem StdLibFunction.ofSpec_vectorizationUnsafe (spec : SyncSpec) (name : String)
    (alloc lockFree : Bool) :
    (StdLibFunction.ofSpec spec name alloc lockFree).vectorizationUnsafe =
      ((StdLibFunction.ofSpec spec name alloc lockFree).specifiedToSynchronize spec &&
        !(alloc || lockFree)) := by
  rfl

/-- [algorithms.parallel.defns]/5, [thread.mutex.requirements.mutex],
[new.delete.dataraces], [atomics.order]: the synchronization facts the draft
specifies for the functions of the examples in this subclause:
`mutex::lock` and `mutex::unlock` synchronize with each other, allocation and
deallocation functions synchronize with each other, and a lock-free atomic
modify-write operation synchronizes with other operations on the same object.
Nothing is specified about `std::abs`. -/
def stdSyncSpec : SyncSpec where
  synchronizesWith :=
    [("std::mutex::lock", "std::mutex::unlock"), ("std::mutex::unlock", "std::mutex::lock"),
     ("operator new", "operator delete"), ("operator delete", "operator new"),
     ("std::atomic<int>::fetch_add", "std::atomic<int>::fetch_add")]

/-- [algorithms.parallel.defns]/5: the functions of the examples are the ones
the specification yields: `mutex::lock` synchronizes (and is not exempt, so it
is vectorization-unsafe), `operator new` and the lock-free `fetch_add` are
specified to synchronize too but are exempt, `std::abs` is not specified to
synchronize. -/
theorem example_functions_of_stdSyncSpec :
    mutexLock = StdLibFunction.ofSpec stdSyncSpec "std::mutex::lock" false false ∧
    operatorNew = StdLibFunction.ofSpec stdSyncSpec "operator new" true false ∧
    lockFreeFetchAdd = StdLibFunction.ofSpec stdSyncSpec "std::atomic<int>::fetch_add" false true ∧
    stdAbs = StdLibFunction.ofSpec stdSyncSpec "std::abs" false false ∧
    mutexLock.specifiedToSynchronize stdSyncSpec = true ∧
    operatorNew.specifiedToSynchronize stdSyncSpec = true ∧
    lockFreeFetchAdd.specifiedToSynchronize stdSyncSpec = true ∧
    stdAbs.specifiedToSynchronize stdSyncSpec = false := by
  decide

/-- [algorithms.parallel.defns]/5: the definition is symmetric in the two
directions of "synchronizes with": reversing every pair of the specification
leaves which functions are specified to synchronize, and hence which functions
are vectorization-unsafe, unchanged. -/
def SyncSpec.reversed (spec : SyncSpec) : SyncSpec where
  synchronizesWith := spec.synchronizesWith.map fun p => (p.2, p.1)

/-- [algorithms.parallel.defns]/5: reversing the pairs of the specification
does not change which functions are specified to synchronize. -/
theorem SyncSpec.specifiedToSynchronize_reversed (spec : SyncSpec) (name : String)
    (alloc lockFree : Bool) :
    (StdLibFunction.ofSpec spec.reversed name alloc lockFree).specifiedToSynchronize spec.reversed =
      (StdLibFunction.ofSpec spec name alloc lockFree).specifiedToSynchronize spec := by
  simp only [StdLibFunction.specifiedToSynchronize, StdLibFunction.ofSpec, SyncSpec.reversed,
    List.any_map, Function.comp_def]
  rw [Bool.or_comm]

/-- [algorithms.parallel.defns]/5: reversing the pairs of the specification
does not change which functions are vectorization-unsafe. -/
theorem StdLibFunction.vectorizationUnsafe_reversed (spec : SyncSpec) (name : String)
    (alloc lockFree : Bool) :
    (StdLibFunction.ofSpec spec.reversed name alloc lockFree).vectorizationUnsafe =
      (StdLibFunction.ofSpec spec name alloc lockFree).vectorizationUnsafe := by
  simp only [StdLibFunction.ofSpec_vectorizationUnsafe]
  rw [SyncSpec.specifiedToSynchronize_reversed]

/-! ### /5 (note): internal synchronization and forward progress -/

/-- [algorithms.parallel.defns]/5 (note), [intro.progress]: what happens to a
thread of execution with the given forward progress guarantee when it calls a
standard library function that synchronizes internally (i.e. outside of what
its specification states). -/
inductive InternalSyncOutcome where
  /-- The call returns to the caller: the calling thread makes progress. -/
  | returns
  /-- The call never returns: the internal synchronization prevents the
  calling thread's forward progress. -/
  | blocksForever
  deriving Repr, DecidableEq

/-- [algorithms.parallel.defns]/5 (note): an implementation's behavior for
calls from a thread of execution with each forward progress guarantee into
each standard library function. -/
structure ImplInternalSync where
  /-- Outcome of a call to the function from a thread with the guarantee. -/
  outcome : StdLibFunction → ForwardProgress → InternalSyncOutcome

/-- [algorithms.parallel.defns]/5 (note): the implementation obligation:
internal synchronization inside standard library functions must not prevent
forward progress of threads of execution with weakly parallel forward progress
guarantees, i.e. every call from such a thread returns. -/
def ImplInternalSync.meetsNote (impl : ImplInternalSync) : Prop :=
  ∀ f, impl.outcome f .weaklyParallel = .returns

/-- [algorithms.parallel.defns]/5 (note), [algorithms.parallel.exec]/7: the
threads of execution with weakly parallel forward progress guarantees are the
library threads of `parallel_unsequenced_policy`. An implementation meeting
the note lets each such thread return from every standard library call. -/
theorem ImplInternalSync.weaklyParallel_threads_progress (I : ParallelImpl)
    (impl : ImplInternalSync) (h : impl.meetsNote) (f : StdLibFunction) :
    impl.outcome f ((I.libraryThreadProgress .parUnseq).getD .concurrent) = .returns := by
  simp only [ParallelImpl.libraryThreadProgress] at *
  exact h f

/-- [algorithms.parallel.defns]/5 (note): an implementation that returns from
every call meets the obligation, whatever the caller's guarantee; the note
itself constrains only callers with weakly parallel guarantees, so an
implementation that never returns from calls made with parallel guarantees
also meets the note. -/
def ImplInternalSync.returnsAlways : ImplInternalSync where
  outcome := fun _ _ => .returns

def ImplInternalSync.blocksParallelCallers : ImplInternalSync where
  outcome := fun _ p => if p = .parallel then .blocksForever else .returns

example : ImplInternalSync.returnsAlways.meetsNote := by intro f; rfl
example : ImplInternalSync.blocksParallelCallers.meetsNote := by intro f; rfl
example : ¬ (ImplInternalSync.mk (fun _ _ => InternalSyncOutcome.blocksForever)).meetsNote := by
  intro h
  have := h (StdLibFunction.mk "f" false false false false)
  contradiction

end CppStd.Algorithms.Part01
