import CppStd.Exec.Part02.LetReceiver

/-!
# Execution policies and the behaviour of the bulk algorithms

[exec.bulk]/7 specifies the `complete` member of `impls-for<bulk_chunked_t>`
with a `TRY-EVAL` whose exception specification is `noexcept(f(shape, shape,
args...))`; [algorithms.parallel.exec] fixes where the invocations of the
element access function may execute for each execution policy. This file
gives the policies, their permissions over a sequence of invocations (trace
of the operation), and the `TRY-EVAL` behaviour as a predicate on traces.
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## Execution policies ([execpol.general], [algorithms.parallel.exec]) -/

/-- The four execution policy types. -/
inductive ExecutionPolicy where
  | sequenced
  | unsequenced
  | parallel
  | parallelUnsequenced
  deriving Repr, DecidableEq, Inhabited

/-- An invocation of the element access function: the index it was invoked
with and the thread of execution it ran on. The calling thread is `0`. -/
structure Invocation where
  /-- The index passed to `f`. -/
  index : Nat
  /-- The thread of execution: `0` is the calling thread, anything else a
  thread implicitly created by the library. -/
  thread : Nat
  deriving Repr, DecidableEq

/-- Every index of the index space is invoked at least once: the common
requirement of every policy. -/
def ExecutesAllIndices (shape : Nat) (invocations : List Invocation) : Prop :=
  ∀ i, i < shape → invocations.any (fun v => v.index == i) = true

/-- [algorithms.parallel.exec]/4: with `sequenced_policy` all invocations
occur in the calling thread of execution, in index order and not interleaved:
the indices visited are exactly `0..shape-1` in order. -/
def SequencedExecution (shape : Nat) (invocations : List Invocation) : Prop :=
  (∀ i ∈ invocations, i.thread = 0) ∧
    ∃ n, n = shape ∧ invocations.map (·.index) = List.range n

/-- [algorithms.parallel.exec]/5: with `unsequenced_policy` all invocations
occur in the calling thread of execution, unordered and unsequenced with
respect to one another. -/
def UnsequencedExecution (shape : Nat) (invocations : List Invocation) : Prop :=
  ExecutesAllIndices shape invocations ∧ ∀ i ∈ invocations, i.thread = 0

/-- [algorithms.parallel.exec]/6: with `parallel_policy` each invocation is
permitted to execute either in the invoking thread or in a thread implicitly
created by the library; no ordering across threads is imposed. -/
def ParallelExecution (shape : Nat) (invocations : List Invocation) : Prop :=
  ExecutesAllIndices shape invocations

/-- The permission granted by a policy: which traces of invocations the
algorithm may produce for an index space of the given shape. -/
def PermittedBy (p : ExecutionPolicy) (shape : Nat) (invocations : List Invocation) : Prop :=
  match p with
  | .sequenced => SequencedExecution shape invocations
  | .unsequenced => UnsequencedExecution shape invocations
  | .parallel | .parallelUnsequenced => ParallelExecution shape invocations

/-- [exec.bulk]/7: `bulk_unchunked` with `sequenced_policy` runs `f` on each
index `0..shape-1` once, in index order, in the calling thread. -/
def sequencedBulkInvocations (shape : Nat) : List Invocation :=
  (List.range shape).map (fun i => ⟨i, 0⟩)

theorem sequencedBulkInvocations_permitted (shape : Nat) :
    PermittedBy .sequenced shape (sequencedBulkInvocations shape) := by
  refine ⟨?_, ⟨shape, rfl, ?_⟩⟩
  · intro i hi
    simp only [sequencedBulkInvocations, List.mem_map] at hi
    obtain ⟨j, _, rfl⟩ := hi
    rfl
  · simp [sequencedBulkInvocations, List.map_map, Function.comp_def]

/-- The shape-indexed loop of [exec.bulk]/7 invokes `f` exactly `shape` times. -/
theorem sequencedBulkInvocations_length (shape : Nat) :
    (sequencedBulkInvocations shape).length = shape := by
  simp [sequencedBulkInvocations]

/-- A sequenced trace visits every index of the index space. -/
theorem sequenced_executesAllIndices {shape : Nat} {invocations : List Invocation}
    (h : SequencedExecution shape invocations) : ExecutesAllIndices shape invocations := by
  intro i hi
  obtain ⟨n, hn, hm⟩ := h.2
  have hmem : i ∈ List.range n := List.mem_range.mpr (hn ▸ hi)
  rw [← hm] at hmem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
  simp only [List.any_eq_true]
  exact ⟨a, ha, by simp⟩

/-- Every trace permitted by `sequenced_policy` is permitted by
`unsequenced_policy`: not interleaving is a stronger requirement than
being unsequenced. -/
theorem sequenced_permits_unsequenced {shape : Nat} {invocations : List Invocation}
    (h : PermittedBy .sequenced shape invocations) : PermittedBy .unsequenced shape invocations :=
  ⟨sequenced_executesAllIndices h, h.1⟩

/-- Every trace permitted by `unsequenced_policy` is permitted by
`parallel_policy`: the calling thread is one of the permitted threads. -/
theorem unsequenced_permits_parallel {shape : Nat} {invocations : List Invocation}
    (h : PermittedBy .unsequenced shape invocations) : PermittedBy .parallel shape invocations :=
  h.1

theorem sequenced_permits_parallel {shape : Nat} {invocations : List Invocation}
    (h : PermittedBy .sequenced shape invocations) : PermittedBy .parallel shape invocations :=
  unsequenced_permits_parallel (sequenced_permits_unsequenced h)

/-- A trace permitted by `parallel_policy` may run on a library thread:
the index-`0` invocation alone on thread `1` is not permitted by
`unsequenced_policy` but is by `parallel_policy` (for shape `1`). -/
theorem parallel_libraryThread_notUnsequenced :
    ¬ PermittedBy .unsequenced 1 [{ index := 0, thread := 1 }] ∧
      PermittedBy .parallel 1 [{ index := 0, thread := 1 }] := by
  refine ⟨?_, ?_⟩
  · intro h
    have := h.2 ⟨0, 1⟩ (List.mem_singleton_self _)
    simp at this
  · intro i hi
    simp only [List.any_cons, List.any_nil]
    have : i = 0 := Nat.lt_one_iff.mp hi
    subst this
    simp

/-! ## The `complete` member of `impls-for<bulk_chunked_t>` ([exec.bulk]/7) -/

/-- [exec.bulk]/7: `nothrow` is `noexcept(f(shape, shape, args...))`. -/
def bulkChunkedNothrow (nothrowCall : Bool) : Bool := nothrowCall

/-- [exec.bulk]/7: on `set_value`, `bulk_chunked` invokes `f(0, shape,
args...)` and then completes with `set_value(args...)`; if `f` throws, the
exception is propagated by `TRY-EVAL` unless `nothrow` is `true`, in which
case the lambda is `noexcept` and the invocation cannot throw. Other
completions are forwarded. -/
def bulkChunkedComplete' (tag : CompletionTag) (shapeVal : Val) (args : List Val) (nothrow : Bool)
    (o : Outcome Unit) : Trace :=
  if tag = .setValue then
    match o with
    | .returned _ => [chunkedCall shapeVal args, .completion .setValue args]
    | .threw _ =>
        if nothrow then [chunkedCall shapeVal args, .completion .setValue args]
        else tryEval o [chunkedCall shapeVal args, .completion .setValue args]
  else [.completion tag args]

theorem bulkChunkedComplete'_returned {shapeVal : Val} {args : List Val} {nothrow : Bool} :
    bulkChunkedComplete' .setValue shapeVal args nothrow (.returned ()) =
      [chunkedCall shapeVal args, .completion .setValue args] := by
  simp [bulkChunkedComplete']

/-- If `f` cannot throw (`nothrow` is `true`), a thrown outcome is not
observable: the completion is the value completion. -/
theorem bulkChunkedComplete'_threw_nothrow {shapeVal : Val} {args : List Val} (h : nothrow = true)
    (_e : Exn) :
    bulkChunkedComplete' .setValue shapeVal args nothrow (.threw e) =
      [chunkedCall shapeVal args, .completion .setValue args] := by
  simp [bulkChunkedComplete', h]

/-- If `f` may throw and does throw, the completion is `set_error` with the
current exception: the `noexcept(false)` lambda body propagates it. -/
theorem bulkChunkedComplete'_threw_throwing {shapeVal : Val} {args : List Val} (h : nothrow = false)
    (e : Exn) :
    bulkChunkedComplete' .setValue shapeVal args nothrow (.threw e) =
      [.completion .setError [.exn e]] := by
  simp [bulkChunkedComplete', h, tryEval_threw]

theorem bulkChunkedComplete'_other {tag : CompletionTag} (h : tag ≠ .setValue) (shapeVal : Val)
    (args : List Val) (nothrow : Bool) (o : Outcome Unit) :
    bulkChunkedComplete' tag shapeVal args nothrow o = [.completion tag args] := by
  simp [bulkChunkedComplete', h]

/-- Connection with the trace-level `bulkChunkedComplete` of the existing
development: when the call may throw, the two agree (the existing definition
is the `nothrow = false` instance of the draft's lambda). -/
theorem bulkChunkedComplete'_eq (shapeVal : Val) (args : List Val) (o : Outcome Unit) :
    bulkChunkedComplete' .setValue shapeVal args false o = bulkChunkedComplete .setValue shapeVal args o := by
  simp only [bulkChunkedComplete', ite_true]
  cases o with
  | returned a => cases a; simp [bulkChunkedComplete, tryEval_returned]
  | threw e => simp [bulkChunkedComplete, tryEval_threw]

end CppStd.Exec.Part02
