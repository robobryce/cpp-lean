import CppStd.Core
import CppStd.Basic.Part05.Execution

/-! # [intro.multithread]: Multi-threaded executions and data races
(in [intro.multithread.general]; the data races and forward progress
subclauses are in `Races.lean` and `Progress.lean`). -/

namespace CppStd.Basic.Part05

/-- Implementation kind ([intro.multithread.general]/1, [intro.compliance]). -/
inductive ImplementationKind where
  | hosted
  | freestanding
  deriving Repr, DecidableEq, Inhabited

/-- The reason for which a signal handler is executed ([intro.execution]/15,
[intro.multithread.general]/2). -/
inductive SignalCause where
  /-- Executed as a result of a call to `std::raise`. -/
  | stdRaise
  /-- Executed for any other reason (an asynchronous signal). -/
  | asynchronous
  deriving Repr, DecidableEq, Inhabited

/-- A thread of execution ([intro.multithread.general]/1): a single flow of
control within a program, consisting of the initial invocation of a top-level
function and, recursively, every function invocation subsequently executed by
the thread. -/
structure Thread (E : Type) where
  /-- Identifier of the thread. -/
  id : Nat
  /-- The top-level function whose invocation starts the thread. -/
  topLevel : Fn
  /-- The thread that created this one, if any (`none` for the main thread). -/
  creator : Option Nat
  /-- Every evaluation performed by the thread. -/
  evaluations : List E
  /-- The sequencing constraints of the thread ([intro.execution]/3). -/
  sequencing : Sequencing E
  /-- A thread is not created by itself. -/
  creator_ne : creator = some id → False
  /-- Only evaluations performed by the thread belong to it. -/
  contained : ∀ (threadOf : E → Nat), ∀ e ∈ evaluations, threadOf e = id

/-- A program as a set of threads ([intro.multithread.general]/1). -/
structure ThreadedProgram (E : Type) where
  /-- The threads of the program. -/
  threads : List (Thread E)
  /-- Distinct threads have distinct identifiers. -/
  distinct : ∀ t ∈ threads, ∀ t' ∈ threads, t.id = t'.id → t = t'

/-- Thread `t` creates thread `t'` ([intro.multithread.general]/1 note). -/
def creates (E : Type) (t t' : Thread E) : Prop := t'.creator = some t.id

/-- [intro.multithread.general]/1 note: when one thread creates another, the
initial call to the top-level function of the new thread is executed by the
new thread, not by the creating thread. -/
theorem creates_topLevel_not_in_creator (t t' : Thread E) (h : creates E t t') (threadOf : E → Nat)
    (e : E) (he : e ∈ t.evaluations) : threadOf e ≠ t'.id := by
  rw [t.contained threadOf e he]
  intro hid
  exact t'.creator_ne (by rw [h, hid])

/-- A list of evaluations is a subsequence of another if it can be obtained by
deleting elements. -/
inductive Subseq : List E → List E → Prop where
  | nil : Subseq [] []
  | delete : Subseq l m → Subseq (a :: l) m
  | keep : Subseq l m → Subseq (a :: l) (a :: m)

/-- [intro.multithread.general]/1: usually the execution of the entire program
can be viewed as an interleaving of all its threads: a sequence of evaluations
in which each thread's evaluations appear in order. (Executions inconsistent
with a simple interleaving arise from atomic operations; see `Races.lean`.) -/
def ThreadedProgram.Interleaving (p : ThreadedProgram E) (steps : List E) : Prop :=
  ∀ t ∈ p.threads, Subseq t.evaluations steps

theorem interleaving_of_sequential_threads (p : ThreadedProgram E) (t : Thread E)
    (ht : p.threads = [t]) : p.Interleaving t.evaluations := by
  intro t' ht'
  rw [ht] at ht'
  simp only [List.mem_singleton] at ht'
  rw [ht']
  induction t.evaluations with
  | nil => exact Subseq.nil
  | cons a l ih => exact Subseq.keep ih

/-- [intro.multithread.general]/1: every thread in a program can potentially
use every object and function in the program. -/
def Thread.canUse (_t : Thread E) (_f : Fn) : Bool := true

theorem canUse_all (t : Thread E) (f : Fn) : t.canUse f := by
  simp [Thread.canUse]

/-- [intro.multithread.general]/1 footnote: an object with automatic or thread
storage duration is associated with one specific thread and can be accessed
by a different thread only indirectly through a pointer or reference. -/
inductive Access where
  | direct
  /-- Access through a pointer or reference. -/
  | indirect
  deriving Repr, DecidableEq

def ThreadLocalObject.accessFrom (owner : Nat) (accessing : Nat) (a : Access) : Prop :=
  owner = accessing ∨ a = .indirect

/-- [intro.multithread.general]/1: under a hosted implementation a program can
have more than one thread running concurrently; under a freestanding
implementation it is implementation-defined whether a program can have more
than one thread of execution. -/
def mayHaveMultipleThreads (k : ImplementationKind) (freestandingThreads : Implementation → Bool)
    (I : Implementation) : Bool :=
  match k with
  | .hosted => true
  | .freestanding => freestandingThreads I

/-- Whether a program with more than one thread is permitted. -/
def multipleThreadsAllowed (k : ImplementationKind) (I : Implementation) : Bool :=
  mayHaveMultipleThreads k (fun _ => false) I

theorem hosted_multipleThreadsAllowed : multipleThreadsAllowed .hosted I = true := rfl

/-- [intro.multithread.general]/1: the execution of the entire program
consists of an execution of all its threads. -/
def ThreadedProgram.execution (p : ThreadedProgram E) : List (List E) :=
  p.threads.map (·.evaluations)

theorem execution_mem (p : ThreadedProgram E) (t : Thread E) (ht : t ∈ p.threads) :
    t.evaluations ∈ p.execution := by
  simp [ThreadedProgram.execution, List.mem_map_of_mem ht]

/-- A signal handler invocation ([intro.execution]/15, [intro.multithread.general]/2). -/
structure SignalHandlerInvocation (E : Type) where
  /-- The cause of the execution. -/
  cause : SignalCause
  /-- The thread containing the invocation. -/
  thread : Nat
  /-- The evaluations of the invocation. -/
  evaluations : List E

/-- [intro.multithread.general]/2: for a signal handler that is not executed
as a result of a call to `std::raise`, it is unspecified which thread of
execution contains the signal handler invocation. -/
def handlerThreadChoices (p : ThreadedProgram E) (h : SignalHandlerInvocation E) : List Nat :=
  match h.cause with
  | .stdRaise => [h.thread]
  | .asynchronous => p.threads.map (·.id)

theorem handlerThreadChoices_mem (p : ThreadedProgram E) (h : SignalHandlerInvocation E)
    (ht : h.thread ∈ p.threads.map (·.id)) : h.thread ∈ handlerThreadChoices p h := by
  rcases h with ⟨cause, thread, evals⟩
  cases cause with
  | stdRaise => exact List.mem_singleton.mpr rfl
  | asynchronous => simpa [handlerThreadChoices] using ht

/-- For an asynchronous handler the thread is not determined: every thread is
an equally allowed choice. -/
theorem handlerThreadChoices_asynchronous (p : ThreadedProgram E)
    (h : SignalHandlerInvocation E) (t : Thread E) (ht : t ∈ p.threads)
    (hc : h.cause = .asynchronous) : t.id ∈ handlerThreadChoices p h := by
  simp [handlerThreadChoices, hc, List.mem_map_of_mem ht]

theorem handlerThreadChoices_stdRaise (p : ThreadedProgram E) (h : SignalHandlerInvocation E)
    (hc : h.cause = .stdRaise) : handlerThreadChoices p h = [h.thread] := by
  simp [handlerThreadChoices, hc]

/-- Two distinct threads give two distinct choices for an asynchronous
handler: the thread really is unspecified. -/
theorem asynchronous_handler_unspecified (p : ThreadedProgram E) (h : SignalHandlerInvocation E)
    (t₁ t₂ : Thread E) (h₁ : t₁ ∈ p.threads) (h₂ : t₂ ∈ p.threads) (hne : t₁.id ≠ t₂.id)
    (hc : h.cause = .asynchronous) :
    ∃ x ∈ handlerThreadChoices p h, ∃ y ∈ handlerThreadChoices p h, x ≠ y :=
  ⟨t₁.id, handlerThreadChoices_asynchronous p h t₁ h₁ hc,
    t₂.id, handlerThreadChoices_asynchronous p h t₂ h₂ hc, hne⟩

end CppStd.Basic.Part05
