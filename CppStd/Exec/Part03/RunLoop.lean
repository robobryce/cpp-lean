import CppStd.Exec.Part03.Types
import CppStd.Exec.Part03.Signatures
import CppStd.Exec.Part03.Traits

/-!
# [exec.ctx] Execution contexts: [exec.run.loop] `execution::run_loop`

A `run_loop` is modelled as a first-in-first-out queue of work items together
with a state (`starting`, `running`, `finishing` or `finished`). Blocking is
made explicit: `popFront` reports whether it would block, finished the loop,
or produced an item. `run` is given a fuel so that it is structurally
recursive; the theorem `run_finish_drains` shows that once `finish` has been
called and no further work is pushed, `run` drains the queue and leaves the
loop in the `finished` state.
-/

namespace CppStd.Exec.Part03

/-! ## [exec.run.loop.general] General -/

/-- The state of a `run_loop` instance ([exec.run.loop.general]/2). -/
inductive RunLoopState where
  /-- The state of a freshly constructed loop. -/
  | starting
  /-- The state while `run` is executing work items. -/
  | running
  /-- The state after `finish` has been called. -/
  | finishing
  /-- The state after `pop-front` observed an empty queue in the finishing
  state. -/
  | finished
  deriving Repr, DecidableEq, Inhabited

/-- The completion an operation state's `execute()` performs on its receiver:
  `set_value` unless a stop was requested, in which case `set_stopped`
  ([exec.run.loop.types]/10). -/
inductive RunLoopCompletion where
  | setValue
  | setStopped
  deriving Repr, DecidableEq, Inhabited

/-- `run-loop-opstate-base`: a work item. Its `execute()` consults the stop
token of the receiver's environment. -/
structure RunLoopOpState where
  /-- `get_stop_token(REC(o)).stop_requested()` at the time of execution. -/
  stopRequested : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `o.execute()` ([exec.run.loop.types]/10). -/
def RunLoopOpState.execute (o : RunLoopOpState) : RunLoopCompletion :=
  if o.stopRequested then .setStopped else .setValue

/-- A `run_loop` instance: the queue of work items and the state. The count of
the instance ([exec.run.loop.general]/2) is the number of queued items. -/
structure RunLoop where
  /-- The FIFO queue, front first. -/
  queue : List RunLoopOpState
  /-- The associated state. -/
  state : RunLoopState
  deriving Repr, DecidableEq, Inhabited

/-- The `run_loop` instance's count: the number of work items in its queue. -/
def RunLoop.count (l : RunLoop) : Nat := l.queue.length

/-- [exec.run.loop.ctor]/1: `run_loop()` has count 0 and state `starting`. -/
def RunLoop.new : RunLoop := ⟨[], .starting⟩

@[simp] theorem RunLoop.new_count : RunLoop.new.count = 0 := rfl

@[simp] theorem RunLoop.new_state : RunLoop.new.state = .starting := rfl

/-- The result of `pop-front` ([exec.run.loop.members]/1): it either has to
block (nothing to pop and the loop is not finishing), finishes the loop
(count 0 and state `finishing`, returning `nullptr`), or removes and returns
the front item. -/
inductive PopResult where
  /-- Neither termination condition holds: `pop-front` blocks. -/
  | wouldBlock
  /-- Count is 0 and state is `finishing`: the state becomes `finished` and
  `nullptr` is returned. -/
  | finished (l : RunLoop)
  /-- An item is removed from the front of the queue, the count is
  decremented, and the item is returned. -/
  | popped (item : RunLoopOpState) (l : RunLoop)
  deriving Repr, Inhabited

/-- `pop-front()` ([exec.run.loop.members]/1). -/
def RunLoop.popFront (l : RunLoop) : PopResult :=
  match l.queue with
  | [] => if l.state = .finishing then .finished { l with state := .finished }
          else .wouldBlock
  | item :: rest => .popped item { l with queue := rest }

/-- `pop-front` on a loop with a non-empty count removes the front item and
decrements the count. -/
theorem RunLoop.popFront_popped {l : RunLoop} (h : 0 < l.count) :
    ∃ item l', l.popFront = .popped item l' ∧ l'.count + 1 = l.count := by
  match hq : l.queue with
  | item :: rest =>
    simp only [RunLoop.popFront, hq]
    exact ⟨item, { l with queue := rest }, rfl, by simp [RunLoop.count, hq]⟩
  | [] => simp [RunLoop.count, hq] at h

/-- `pop-front` finishes the loop exactly when the count is 0 and the state is
`finishing`. -/
theorem RunLoop.popFront_finished_iff {l : RunLoop} (h : l.count = 0) :
    (∃ l', l.popFront = .finished l' ∧ l'.state = .finished) ↔ l.state = .finishing := by
  match hq : l.queue with
  | item :: rest => simp [RunLoop.count, hq] at h
  | [] =>
    simp only [RunLoop.popFront, hq]
    constructor
    · rintro ⟨l', hl⟩; split at hl <;> simp_all
    · intro hs; simp [hs]

/-- `push-back(item)` ([exec.run.loop.members]/2): adds `item` to the back of
the queue and increments the count by 1. -/
def RunLoop.pushBack (item : RunLoopOpState) (l : RunLoop) : RunLoop :=
  { l with queue := l.queue ++ [item] }

@[simp] theorem RunLoop.pushBack_count (item : RunLoopOpState) (l : RunLoop) :
    (l.pushBack item).count = l.count + 1 := by
  simp [RunLoop.pushBack, RunLoop.count, List.length_append]

/-- The `run()` loop body: repeatedly `pop-front` and `execute` while items
are produced. Structural on the fuel. -/
def RunLoop.runSteps : Nat → RunLoop → RunLoop
  | 0, l => l
  | fuel + 1, l =>
      match l.popFront with
      | .popped _ l' => l'.runSteps fuel
      | .finished l' => l'
      | .wouldBlock => l

/-- `run()` ([exec.run.loop.members]/3): expects state `starting` or
`finishing`; sets the state to `running` if it was `starting`, then loops
`while (auto* op = pop-front()) op->execute();`. -/
def RunLoop.run (fuel : Nat) (l : RunLoop) : RunLoop :=
  (if l.state = .starting then { l with state := .running } else l).runSteps fuel

/-- The precondition of `run`: the state is `starting` or `finishing`. -/
def RunLoop.runExpects (l : RunLoop) : Bool := l.state == .starting || l.state == .finishing

/-- `finish()` ([exec.run.loop.members]/4): expects state `starting` or
`running`, changes the state to `finishing`. -/
def RunLoop.finish (l : RunLoop) : RunLoop := { l with state := .finishing }

/-- The precondition of `finish`: the state is `starting` or `running`. -/
def RunLoop.finishExpects (l : RunLoop) : Bool := l.state == .starting || l.state == .running

/-- The destructor ([exec.run.loop.ctor]/2) invokes `terminate` if the count
is not 0 or the state is `running`; otherwise it has no effects. -/
def RunLoop.destructorTerminates (l : RunLoop) : Bool := l.count ≠ 0 || l.state = .running

/-- In the `finishing` state with a fixed queue, `runSteps` with more fuel
than queued items executes every item and leaves the loop `finished` with an
empty queue. -/
theorem RunLoop.runSteps_finishing (queue : List RunLoopOpState) (fuel : Nat)
    (h : queue.length < fuel) :
    ((⟨queue, .finishing⟩ : RunLoop).runSteps fuel).state = .finished ∧
      ((⟨queue, .finishing⟩ : RunLoop).runSteps fuel).queue = [] := by
  induction queue generalizing fuel with
  | nil =>
    match hf : fuel with
    | 0 => simp at h
    | fuel' + 1 =>
      rw [RunLoop.runSteps]
      exact ⟨rfl, rfl⟩
  | cons item rest ih =>
    match hf : fuel with
    | 0 => simp at h
    | fuel' + 1 =>
      rw [RunLoop.runSteps]
      simp only [RunLoop.popFront]
      have h' : rest.length < fuel' := by simpa using h
      exact ih fuel' h'

/-- After `finish`, `run` drains the queue with `count` items and leaves the
loop `finished` with an empty queue, given enough fuel. -/
theorem RunLoop.run_finish_drains (l : RunLoop) (fuel : Nat) (h : l.count < fuel) :
    ((l.finish).run fuel).state = .finished ∧ ((l.finish).run fuel).queue = [] := by
  rw [RunLoop.run, RunLoop.finish, ite_eq_right (by simp)]
  simp only [RunLoop.count] at h
  exact RunLoop.runSteps_finishing l.queue fuel h

/-- `run` on a `finishing` loop with an empty queue finishes it. -/
theorem RunLoop.run_finish_empty (l : RunLoop) (h : l.count = 0) :
    (l.finish.run 1).state = .finished := by
  have := RunLoop.run_finish_drains l 1 (by simp [h])
  exact this.1

/-! ## [exec.run.loop.types] Associated types -/

/-- `run-loop-scheduler`: identifies the `run_loop` it schedules work onto. -/
structure RunLoopScheduler where
  /-- The loop instance. -/
  loop : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [exec.run.loop.types]/3: two schedulers compare equal if and only if they
were obtained from the same `run_loop` instance. -/
theorem RunLoopScheduler.eq_iff (s s' : RunLoopScheduler) : s = s' ↔ s.loop = s'.loop := by
  cases s; cases s'; simp

/-- The `run_loop` instance a scheduler was obtained from. -/
def RunLoop.id : RunLoop → Nat := fun _ => 0

/-- `get_scheduler()` ([exec.run.loop.members]/5): a scheduler that schedules
work onto this loop. -/
def RunLoop.getScheduler (l : RunLoop) : RunLoopScheduler := ⟨l.id⟩

/-- `get_scheduler` on the same loop yields equal schedulers ([exec.run.loop.types]/3). -/
theorem RunLoop.getScheduler_eq (l : RunLoop) : l.getScheduler = l.getScheduler := rfl

/-- [exec.run.loop.types]/6: the completion signatures of `schedule(sch)`
depend on whether the receiver's environment has an unstoppable stop token. -/
def runLoopSenderSigs (unstoppable : Bool) : CompletionSignatures :=
  if unstoppable then ⟨[⟨.setValue, []⟩]⟩ else ⟨[⟨.setValue, []⟩, ⟨.setStopped, []⟩]⟩

/-- The sender's completion signatures never include `set_error`. -/
theorem runLoopSenderSigs_no_error (unstoppable : Bool) :
    (runLoopSenderSigs unstoppable).sigs.all (fun s => s.tag != .setError) := by
  simp [runLoopSenderSigs]; split <;> decide

/-! ## Synchronization -/

/-- Events of a `run_loop` that take part in `synchronizes with` relations. -/
inductive RunLoopEvent where
  /-- `push-back(item)`. -/
  | push (item : RunLoopOpState)
  /-- `pop-front` returning `item`. -/
  | pop (item : RunLoopOpState)
  /-- `pop-front` returning `nullptr`. -/
  | popNull
  /-- `finish()`. -/
  | finish
  deriving Repr, DecidableEq

/-- `synchronizes with` between `run_loop` operations ([exec.run.loop.members]/2,
[exec.run.loop.members]/4). -/
def RunLoop.synchronizesWith : RunLoopEvent → RunLoopEvent → Prop
  | .push i, .pop i' => i = i'
  | .finish, .popNull => True
  | _, _ => False

/-- `push-back(item)` synchronizes with the `pop-front` that obtains `item`. -/
theorem RunLoop.pushBack_sync (item : RunLoopOpState) :
    RunLoop.synchronizesWith (.push item) (.pop item) := rfl

/-- `finish` synchronizes with the `pop-front` that returns `nullptr`. -/
theorem RunLoop.finish_sync : RunLoop.synchronizesWith .finish .popNull := trivial

end CppStd.Exec.Part03
