import CppStd.Threads.Part01.Threads.Id

/-!
# [thread.thread.constr], [thread.thread.destr], [thread.thread.assign],
# [thread.thread.member], [thread.thread.static], [thread.thread.algorithm]
-/

namespace CppStd.Threads.Part01

/-! ## Basic members -/

/-- [thread.thread.member]/12: `id get_id() const noexcept;` Returns a default
constructed `id` object if `*this` does not represent a thread, otherwise
`this_thread::get_id()` for the thread of execution represented by `*this`. -/
def Thread.get_id (t : Thread) : ThreadId := t.id

/-- [thread.thread.member]/2: `bool joinable() const noexcept;` Returns
`get_id() != id()`. -/
def Thread.joinable (t : Thread) : Bool := t.id != ThreadId.none

theorem Thread.joinable_iff (t : Thread) : t.joinable = true ↔ t.id ≠ ThreadId.none := by
  simp [Thread.joinable]

/-- [thread.thread.member]/13: `this_thread::get_id()` for the thread of
execution `n` ([thread.thread.this]/1). -/
def ThisThread.getId (n : Nat) : ThreadId := .thread n

theorem ThisThread.getId_ne_none (n : Nat) : ThisThread.getId n ≠ ThreadId.none := ThreadId.thread_ne_none n

theorem Thread.get_id_spec (t : Thread) :
    (t.id = ThreadId.none ∧ t.get_id = ThreadId.ctor) ∨
      (∃ n, t.represents n ∧ t.get_id = ThisThread.getId n) := by
  simp only [Thread.get_id]
  cases h : t.id with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | thread n => exact Or.inr ⟨n, h, rfl⟩

/-! ## Heap-level operations -/

/-- [thread.thread.constr]/1-2: `thread() noexcept;` The object does not
represent a thread of execution; `get_id() == id()`. -/
def Thread.ctor : Thread := default

theorem Thread.ctor_spec : Thread.ctor.get_id = ThreadId.ctor := rfl

/-- [thread.thread.member]/1: `void swap(thread& x) noexcept;` Swaps the state
of `*this` (at address `i`) and `x` (at address `j`). -/
def Thread.swapHeap (h : ThreadHeap) (i j : Nat) : ThreadHeap :=
  fun n => if n = i then h j else if n = j then h i else h n

theorem Thread.swapHeap_swap (h : ThreadHeap) (i j : Nat) :
    Thread.swapHeap (Thread.swapHeap h i j) i j = h := by
  funext n
  simp only [Thread.swapHeap]
  by_cases h1 : n = i <;> by_cases h2 : n = j <;> simp_all

theorem Thread.swapHeap_symm (h : ThreadHeap) (i j : Nat) :
    Thread.swapHeap h i j = Thread.swapHeap h j i := by
  funext n
  simp only [Thread.swapHeap]
  by_cases h1 : n = i <;> by_cases h2 : n = j <;> simp_all

theorem Thread.swapHeap_at (h : ThreadHeap) (i j : Nat) (hij : i ≠ j) :
    Thread.swapHeap h i j i = h j ∧ Thread.swapHeap h i j j = h i := by
  constructor
  · simp [Thread.swapHeap]
  · simp [Thread.swapHeap, Ne.symm hij]

/-- [thread.thread.class.general]/1: swapping preserves unique representation. -/
theorem Thread.swapHeap_unique (h : ThreadHeap) (hU : UniqueRepresentation h) (i j : Nat) :
    UniqueRepresentation (Thread.swapHeap h i j) := by
  intro a b n ha hb
  simp only [Thread.swapHeap] at ha hb
  by_cases h1 : a = i <;> by_cases h2 : a = j <;> by_cases h3 : b = i <;> by_cases h4 : b = j <;>
    simp_all <;> (have hu := hU _ _ _ ha hb) <;> omega

/-- [thread.thread.constr]/8: `thread(thread&& x) noexcept;` The new object at
the fresh address `k` represents the thread `x` (at address `i`) represented,
and `x` is left in the default constructed state. -/
def Thread.moveCtorHeap (h : ThreadHeap) (i k : Nat) : ThreadHeap :=
  fun n => if n = k then h i else if n = i then default else h n

theorem Thread.moveCtorHeap_new (h : ThreadHeap) (i k : Nat) : Thread.moveCtorHeap h i k k = h i := by
  simp [Thread.moveCtorHeap]

theorem Thread.moveCtorHeap_from (h : ThreadHeap) (i k : Nat) (hk : k ≠ i) :
    Thread.moveCtorHeap h i k i = default := by
  simp [Thread.moveCtorHeap, Ne.symm hk]

/-- `default` is the state representing no thread. -/
theorem Thread.default_def : (default : Thread) = ⟨ThreadId.none⟩ := rfl

/-- [thread.thread.constr]/8 Ensures: `get_id()` returns the value of
`x.get_id()` prior to the start of construction. -/
theorem Thread.moveCtorHeap_ensures (h : ThreadHeap) (i k : Nat) (hk : k ≠ i) :
    Thread.moveCtorHeap h i k k = h i ∧ Thread.moveCtorHeap h i k i = default :=
  ⟨Thread.moveCtorHeap_new h i k, Thread.moveCtorHeap_from h i k hk⟩

/-- [thread.thread.class.general]/1: moving preserves unique representation. -/
theorem Thread.moveCtorHeap_unique (h : ThreadHeap) (hU : UniqueRepresentation h) (i k : Nat) :
    UniqueRepresentation (Thread.moveCtorHeap h i k) := by
  intro a b n ha hb
  simp only [Thread.moveCtorHeap, Thread.default_def] at ha hb
  by_cases h1 : a = k <;> by_cases h2 : a = i <;> by_cases h3 : b = k <;> by_cases h4 : b = i <;>
    simp_all <;> (have hu := hU _ _ _ ha hb) <;> omega

/-! ## [thread.thread.constr]/3-11: the thread-starting constructor -/

/-- [thread.thread.constr]/6-8: the data needed to start a new thread: a
thread id that no `thread` object currently represents. -/
structure ThreadStart (h : ThreadHeap) where
  /-- The id of the newly started thread of execution. -/
  newId : Nat
  /-- The thread attributes passed to the constructor. -/
  attrs : List ThreadAttribute
  /-- `newId` is not represented by any existing `thread` object. -/
  fresh : IsDetached h newId

/-- [thread.thread.constr]/7, /8: Effects: the new thread of execution is
started; the object at address `k` represents it. -/
def Thread.startCtorHeap (h : ThreadHeap) (s : ThreadStart h) (k : Nat) : ThreadHeap :=
  fun n => if n = k then ⟨.thread s.newId⟩ else h n

theorem Thread.startCtorHeap_new (h : ThreadHeap) (s : ThreadStart h) (k : Nat) :
    Thread.startCtorHeap h s k k = ⟨.thread s.newId⟩ := by
  simp [Thread.startCtorHeap]

/-- [thread.thread.constr]/8: `get_id() != id()`; `*this` represents the newly
started thread. -/
theorem Thread.startCtorHeap_represents (h : ThreadHeap) (s : ThreadStart h) (k : Nat) :
    (Thread.startCtorHeap h s k k).represents s.newId ∧
      (Thread.startCtorHeap h s k k).joinable = true := by
  simp [Thread.represents, Thread.joinable, Thread.startCtorHeap_new]

/-- [thread.thread.class.general]/1: starting a thread with a fresh id preserves
unique representation. -/
theorem Thread.startCtorHeap_unique (h : ThreadHeap) (hU : UniqueRepresentation h)
    (s : ThreadStart h) (k : Nat) : UniqueRepresentation (Thread.startCtorHeap h s k) := by
  intro a b n ha hb
  simp only [Thread.startCtorHeap] at ha hb
  by_cases h1 : a = k <;> by_cases h2 : b = k
  · exact h1.trans h2.symm
  · rw [ite_eq_right h2] at hb
    rw [ite_eq_left h1] at ha
    exact absurd (hb.trans ha.symm) (s.fresh b)
  · rw [ite_eq_right h1] at ha
    rw [ite_eq_left h2] at hb
    exact absurd (ha.trans hb.symm) (s.fresh a)
  · rw [ite_eq_right h1] at ha
    rw [ite_eq_right h2] at hb
    exact hU a b n ha hb

/-- [thread.thread.constr]/4 Constraints: `Args` is not an empty pack, and
`remove_cvref_t<Args...[0]>` is not the same type as `thread`. -/
def Thread.startConstraints (tt : TypeTraits) (args : List CppType) : Requirement :=
  ⟨args ≠ [] ∧ tt.sameAsThread (CppType.removeCVRef args[0]!) = false,
    Conformance.illFormed⟩

/-- [thread.thread.constr]/5: the split of the argument pack at the first
argument whose decay type is not a thread attribute type: `Attrs`, `F`, `FArgs`. -/
structure ArgPackSplit (tt : TypeTraits) where
  /-- `Attrs`: types before `F`. -/
  attrs : List CppType
  /-- `F`: the first non-attribute argument type. -/
  F : CppType
  /-- `FArgs`: the remaining argument types. -/
  FArgs : List CppType

/-- [thread.thread.constr]/6 Mandates: `i` exists, `is_constructible_v<decay_t<F>, F>`,
`(is_constructible_v<decay_t<FArgs>, FArgs> && ...)`,
`is_invocable_v<decay_t<F>, decay_t<FArgs>...>`, and no type is present more
than once in the pack `remove_cvref_t<Attrs>`. -/
def Thread.startMandates (tt : TypeTraits) (p : ArgPackSplit tt) : Requirement :=
  ⟨tt.isConstructible (CppType.decay p.F) [p.F] = true ∧
    p.FArgs.all (fun A => tt.isConstructible (CppType.decay A) [A]) ∧
    tt.isInvocable (CppType.decay p.F) (p.FArgs.map CppType.decay) ∧
    (p.attrs.map CppType.removeCVRef).Pairwise (fun x y => x ≠ y),
    Conformance.illFormed⟩

/-- [thread.thread.constr]/7 Effects: the new thread of execution executes
`invoke(auto(std::forward<F>(f)), auto(std::forward<FArgs>(fargs))...)` with the
`auto` values materialized in the constructing thread; the invocation either
returns a value (ignored) or exits with an exception. -/
def Thread.newThreadRuns (invoke : α → List β → Except Exception γ) (f : α) (fargs : List β) :
    Except Exception γ :=
  invoke f fargs

/-- [thread.thread.constr]/7: if the invocation of `invoke` terminates with an
uncaught exception, `terminate` is invoked. -/
def Thread.terminateIfUncaught (r : Except Exception γ) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

theorem Thread.terminateIfUncaught_ok (γ : Type) (a : γ) :
    Thread.terminateIfUncaught (Except.ok (α := γ) (ε := Exception) a : Except Exception γ) = false := rfl

theorem Thread.terminateIfUncaught_error (γ : Type) (e : Exception) :
    Thread.terminateIfUncaught (Except.error (α := γ) e : Except Exception γ) = true := rfl

/-- [thread.thread.constr]/9 Synchronization: the completion of the invocation
of the constructor synchronizes with the beginning of the invocation of the
copy of `f`. -/
inductive SyncEvent where
  /-- The constructor at address `k` completed. -/
  | ctorCompletes (k : Nat)
  /-- The copy of `f` began being invoked in the new thread `n`. -/
  | copyOfFStarts (n : Nat)
  /-- The thread `n` completed. -/
  | threadCompletes (n : Nat)
  /-- A successful `join()` returned on the object at address `k`. -/
  | joinReturns (k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [intro.multithread]/3: "synchronizes with" edges of this subclause. -/
inductive SynchronizesWith : SyncEvent → SyncEvent → Prop where
  /-- [thread.thread.constr]/9 -/
  | ctor (k n : Nat) : SynchronizesWith (.ctorCompletes k) (.copyOfFStarts n)
  /-- [thread.thread.member]/4 -/
  | join (k n : Nat) : SynchronizesWith (.threadCompletes n) (.joinReturns k)

/-- [thread.thread.constr]/10-11: `Throws: system_error` if unable to start the
new thread. Errors: `resource_unavailable_try_again`. -/
def Thread.startOutcome (detected : Option ErrCondition) (storageFailure : Bool)
    (newThread : Thread) : OutcomeS Thread Unit :=
  match systemErrorBehavior [.resource_unavailable_try_again] detected none storageFailure () with
  | .ok _ a => .ok newThread a
  | .throws _ e => .throws default e

theorem Thread.startOutcome_spec (detected : Option ErrCondition) (storageFailure : Bool)
    (newThread : Thread) (hd : ∀ c, detected = some c → c = .resource_unavailable_try_again) :
    ∀ e, Thread.startOutcome detected storageFailure newThread = .throws default e →
      e = .badAlloc ∨ ReportsSpecified [.resource_unavailable_try_again] e := by
  intro e h
  cases hr : systemErrorBehavior [.resource_unavailable_try_again] detected none storageFailure () with
  | ok _ _ => simp only [Thread.startOutcome, hr] at h; cases h
  | throws _ e' =>
      simp only [Thread.startOutcome, hr] at h
      cases h
      have := systemErrorBehavior_spec [.resource_unavailable_try_again] detected none storageFailure ()
        (fun c hc => by have h := hd c hc; rw [← h]; exact List.mem_cons_self)
        (fun c hc => absurd hc (by simp)) _ hr
      rcases this with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2

theorem Thread.startOutcome_ok (newThread : Thread) :
    Thread.startOutcome none false newThread = .ok newThread () := by
  simp [Thread.startOutcome, systemErrorBehavior]

/-! ## [thread.thread.destr] Destructor -/

/-- The observable effect of `~thread()`. -/
inductive DtorEffect where
  /-- `terminate` was invoked ([except.terminate]). -/
  | terminates
  /-- The destructor had no effects on the represented thread. -/
  | noEffect
  deriving Repr, DecidableEq, Inhabited

/-- [thread.thread.destr]/1: `~thread();` If `joinable()`, invokes `terminate`;
otherwise has no effects. -/
def Thread.dtor (t : Thread) : DtorEffect :=
  if t.joinable then .terminates else .noEffect

theorem Thread.dtor_terminates (t : Thread) (hj : t.joinable = true) :
    Thread.dtor t = .terminates := by
  simp [Thread.dtor, hj]

theorem Thread.dtor_noEffect (t : Thread) (hj : t.joinable = false) :
    Thread.dtor t = .noEffect := by
  simp [Thread.dtor, hj]

/-! ## [thread.thread.assign] Assignment -/

/-- [thread.thread.assign]/1: `thread& operator=(thread&& x) noexcept;` If
`joinable()`, invokes `terminate`. Otherwise, assigns the state of `x` (at
address `j`) to `*this` (at address `i`) and sets `x` to a default constructed
state. -/
def Thread.moveAssignHeap (h : ThreadHeap) (i j : Nat) : ThreadHeap × DtorEffect :=
  if (h i).joinable then (h, .terminates)
  else (fun n => if n = i then h j else if n = j then default else h n, .noEffect)

theorem Thread.moveAssignHeap_terminates (h : ThreadHeap) (i j : Nat) (hj : (h i).joinable = true) :
    Thread.moveAssignHeap h i j = (h, .terminates) := by
  simp [Thread.moveAssignHeap, hj]

/-- [thread.thread.assign]/1: self-assignment (`i = j`) leaves the heap
unchanged when `*this` is not joinable. -/
theorem Thread.moveAssignHeap_self (h : ThreadHeap) (i : Nat) (hj : (h i).joinable = false) :
    Thread.moveAssignHeap h i i = (h, .noEffect) := by
  rw [Thread.moveAssignHeap, ite_eq_right (by simp [hj])]
  have hid : (fun n => if n = i then h i else if n = i then default else h n) = h := by
    funext n; by_cases hni : n = i <;> simp [hni]
  rw [hid]

/-- [thread.thread.assign]/2 Ensures: `x.get_id() == id()` and `get_id()`
returns the value of `x.get_id()` prior to the assignment. -/
theorem Thread.moveAssignHeap_ensures (h : ThreadHeap) (i j : Nat) (hij : i ≠ j)
    (hj : (h i).joinable = false) :
    (Thread.moveAssignHeap h i j).1 i = h j ∧ (Thread.moveAssignHeap h i j).1 j = default := by
  rw [Thread.moveAssignHeap, ite_eq_right (by simp [hj])]
  constructor
  · simp
  · simp [Ne.symm hij]

/-- [thread.thread.class.general]/1: move assignment preserves unique
representation when it does not terminate. -/
theorem Thread.moveAssignHeap_unique (h : ThreadHeap) (hU : UniqueRepresentation h) (i j : Nat)
    (hij : i ≠ j) (hj : (h i).joinable = false) :
    UniqueRepresentation (Thread.moveAssignHeap h i j).1 := by
  rw [Thread.moveAssignHeap, ite_eq_right (by simp [hj])]
  intro a b n ha hb
  simp only [Thread.default_def] at ha hb
  by_cases h1 : a = i <;> by_cases h2 : a = j <;> by_cases h3 : b = i <;> by_cases h4 : b = j <;>
    simp_all <;> (have hu := hU _ _ _ ha hb) <;> omega

/-! ## [thread.thread.member] Members: `join`, `detach` -/

/-- [thread.thread.member]/3-6: the implementation's detection of the error
conditions of `join()` and `detach()`. -/
structure ThreadErrorDetection where
  /-- Whether deadlock is detected. -/
  deadlockDetected : Bool
  /-- Whether the thread is valid. -/
  valid : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [thread.thread.member]/6 Errors: `resource_deadlock_would_occur` (deadlock
detected or `get_id() == this_thread::get_id()`), `no_such_process` (thread not
valid), `invalid_argument` (not joinable). -/
def Thread.joinErrorCondition (cur : ThreadId) (d : ThreadErrorDetection) (t : Thread) :
    Option ErrCondition :=
  if d.deadlockDetected ∨ t.id = cur then some .resource_deadlock_would_occur
  else if !d.valid then some .no_such_process
  else if !t.joinable then some .invalid_argument
  else none

theorem Thread.joinErrorCondition_spec (cur : ThreadId) (d : ThreadErrorDetection) (t : Thread) :
    ∀ c, Thread.joinErrorCondition cur d t = some c →
      c ∈ [ErrCondition.resource_deadlock_would_occur, .no_such_process, .invalid_argument] := by
  intro c h
  simp only [Thread.joinErrorCondition] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp
    · split at h
      · simp only [Option.some.injEq] at h; subst h; simp
      · simp at h

/-- [thread.thread.member]/3-6: `void join();` Blocks until the thread
represented by `*this` has completed. -/
def Thread.join (cur : ThreadId) (d : ThreadErrorDetection) (api : Option ErrCondition)
    (storageFailure : Bool) (t : Thread) : OutcomeS Thread Unit :=
  systemErrorBehavior [.resource_deadlock_would_occur, .no_such_process, .invalid_argument]
    (Thread.joinErrorCondition cur d t) api storageFailure () |>.mapState (fun _ => default)

/-- [thread.thread.member]/3-5: `join()` throws `system_error` if an error
condition is detected (or an API error or storage failure occurs); the reported
code is one of the function's error conditions. -/
theorem Thread.join_throws_spec (cur : ThreadId) (d : ThreadErrorDetection) (api : Option ErrCondition)
    (storageFailure : Bool) (t : Thread) (hapi : ∀ c, api = some c →
      c ∈ [ErrCondition.resource_deadlock_would_occur, .no_such_process, .invalid_argument]) :
    ∀ e, Thread.join cur d api storageFailure t = .throws (default : Thread) e →
      e = .badAlloc ∨ ReportsSpecified [.resource_deadlock_would_occur, .no_such_process, .invalid_argument] e := by
  intro e h
  rw [Thread.join] at h
  obtain ⟨s, hs, _⟩ := OutcomeS.mapState_throws_inv h
  exact systemErrorBehavior_spec _ _ api storageFailure () (Thread.joinErrorCondition_spec cur d t) hapi e hs

/-- [thread.thread.member]/5 Ensures: after a successful `join()` the thread
has completed and `get_id() == id()`. -/
theorem Thread.join_ensures (cur : ThreadId) (d : ThreadErrorDetection) (t : Thread)
    (hd : d.deadlockDetected = false) (hv : d.valid = true) (hj : t.joinable = true)
    (hc : t.id ≠ cur) :
    Thread.join cur d none false t = .ok default () := by
  have hnone : Thread.joinErrorCondition cur d t = none := by
    simp [Thread.joinErrorCondition, hd, hv, hj, hc]
  rw [Thread.join, hnone]
  simp only [systemErrorBehavior, OutcomeS.mapState_ok]

/-- [thread.thread.member]/6: a non-joinable thread causes `invalid_argument`
when no other error condition applies. -/
theorem Thread.join_notJoinable (cur : ThreadId) (d : ThreadErrorDetection) (t : Thread)
    (hcur : cur ≠ ThreadId.none) (hd : d.deadlockDetected = false) (hv : d.valid = true)
    (hj : t.joinable = false) :
    Thread.join cur d none false t = .throws default (.systemError .invalid_argument) := by
  have hnone : t.id = ThreadId.none := by simpa [Thread.joinable] using hj
  have hcond : Thread.joinErrorCondition cur d t = some .invalid_argument := by
    simp [Thread.joinErrorCondition, hd, hv, hnone, hj, Ne.symm hcur]
  rw [Thread.join, hcond]
  simp only [systemErrorBehavior, OutcomeS.mapState_throws]

/-- [thread.thread.member]/6: joining the current thread causes
`resource_deadlock_would_occur`. -/
theorem Thread.join_self (cur : ThreadId) (d : ThreadErrorDetection) (t : Thread)
    (hc : t.id = cur) :
    Thread.join cur d none false t = .throws default (.systemError .resource_deadlock_would_occur) := by
  have hcond : Thread.joinErrorCondition cur d t = some .resource_deadlock_would_occur := by
    simp [Thread.joinErrorCondition, hc]
  rw [Thread.join, hcond]
  simp only [systemErrorBehavior, OutcomeS.mapState_throws]

/-- [thread.thread.member]/6: deadlock detection causes
`resource_deadlock_would_occur`. -/
theorem Thread.join_deadlock (cur : ThreadId) (d : ThreadErrorDetection) (t : Thread)
    (hd : d.deadlockDetected = true) :
    Thread.join cur d none false t = .throws default (.systemError .resource_deadlock_would_occur) := by
  have hcond : Thread.joinErrorCondition cur d t = some .resource_deadlock_would_occur := by
    simp [Thread.joinErrorCondition, hd]
  rw [Thread.join, hcond]
  simp only [systemErrorBehavior, OutcomeS.mapState_throws]

/-- [thread.thread.member]/4 Synchronization: the completion of the thread
represented by `*this` synchronizes with the corresponding successful
`join()` return. -/
theorem Thread.join_synchronizes (k n : Nat) : SynchronizesWith (.threadCompletes n) (.joinReturns k) :=
  .join k n

/-- [thread.thread.member]/10 Errors of `detach()`: `no_such_process` (thread
not valid), `invalid_argument` (not joinable). -/
def Thread.detachErrorCondition (d : ThreadErrorDetection) (t : Thread) : Option ErrCondition :=
  if !d.valid then some .no_such_process
  else if !t.joinable then some .invalid_argument
  else none

theorem Thread.detachErrorCondition_spec (d : ThreadErrorDetection) (t : Thread) :
    ∀ c, Thread.detachErrorCondition d t = some c → c ∈ [ErrCondition.no_such_process, .invalid_argument] := by
  intro c h
  simp only [Thread.detachErrorCondition] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp
    · simp at h

/-- [thread.thread.member]/7-11: `void detach();` The thread represented by
`*this` continues execution without the calling thread blocking; when
`detach()` returns, `*this` no longer represents the thread. -/
def Thread.detach (d : ThreadErrorDetection) (api : Option ErrCondition) (storageFailure : Bool)
    (t : Thread) : OutcomeS Thread Unit :=
  systemErrorBehavior [.no_such_process, .invalid_argument] (Thread.detachErrorCondition d t) api
    storageFailure () |>.mapState (fun _ => default)

/-- [thread.thread.member]/8 Ensures `get_id() == id()` after a successful
`detach()`. -/
theorem Thread.detach_ensures (d : ThreadErrorDetection) (t : Thread) (hv : d.valid = true)
    (hj : t.joinable = true) : Thread.detach d none false t = .ok default () := by
  have hnone : Thread.detachErrorCondition d t = none := by
    simp [Thread.detachErrorCondition, hv, hj]
  rw [Thread.detach, hnone]
  simp only [systemErrorBehavior, OutcomeS.mapState_ok]

/-- [thread.thread.member]/9: a non-joinable thread causes `invalid_argument`
in `detach()` when no other error condition applies. -/
theorem Thread.detach_notJoinable (d : ThreadErrorDetection) (t : Thread)
    (hv : d.valid = true) (hj : t.joinable = false) :
    Thread.detach d none false t = .throws default (.systemError .invalid_argument) := by
  have hcond : Thread.detachErrorCondition d t = some .invalid_argument := by
    simp [Thread.detachErrorCondition, hv, hj]
  rw [Thread.detach, hcond]
  simp only [systemErrorBehavior, OutcomeS.mapState_throws]

/-- [thread.thread.member]/7: after `detach()` returns, the previously
represented thread is detached: no `thread` object represents it. -/
theorem Thread.detach_detaches (h : ThreadHeap) (hU : UniqueRepresentation h) (n k : Nat)
    (hk : h n = ⟨.thread k⟩) : IsDetached (fun m => if m = n then default else h m) k := by
  intro m hm
  simp only at hm
  by_cases hmn : m = n
  · simp only [ite_eq_left hmn, Thread.default_def] at hm
    cases hm
  · simp only [ite_eq_right hmn] at hm
    exact absurd (hU n m k hk hm) (Ne.symm hmn)

/-! ## [thread.thread.static] Static members -/

/-- [thread.thread.static]/1: `static unsigned hardware_concurrency() noexcept;`
Returns the number of hardware thread contexts; if not computable or
well-defined, `0` is returned (recommended). -/
def Thread.hardwareConcurrency (hw : Option Nat) : Nat := hw.getD 0

theorem Thread.hardwareConcurrency_of_some (n : Nat) : Thread.hardwareConcurrency (some n) = n := rfl

theorem Thread.hardwareConcurrency_of_none : Thread.hardwareConcurrency none = 0 := rfl

/-- [thread.thread.static]/1 Recommended: `0` is returned when the value is not
computable or well-defined. -/
def Thread.hardwareConcurrency_zeroRecommended (computable : Option Nat → Prop) : Recommendation :=
  ⟨∀ hw, ¬ computable hw → Thread.hardwareConcurrency hw = 0⟩

/-! ## [thread.thread.algorithm] Specialized algorithms -/

/-- [thread.thread.algorithm]/1: `void swap(thread& x, thread& y) noexcept;`
Effects: as if by `x.swap(y)`. -/
def Thread.swapAlgorithm (h : ThreadHeap) (i j : Nat) : ThreadHeap := Thread.swapHeap h i j

theorem Thread.swapAlgorithm_spec (h : ThreadHeap) (i j : Nat) :
    Thread.swapAlgorithm h i j = Thread.swapHeap h i j := rfl

theorem Thread.swapAlgorithm_symm (h : ThreadHeap) (i j : Nat) :
    Thread.swapAlgorithm h i j = Thread.swapAlgorithm h j i := Thread.swapHeap_symm h i j

/-! ## [thread.req.native]/1: `native_handle_type` and `native_handle()` -/

/-- [thread.thread.class.general]/2, [thread.req.native]/1: `thread` has
member types `native_handle_type` and a member function `native_handle()` if
and only if the implementation provides them; their meaning is
implementation-defined. -/
def Thread.nativeHandleType (h : NativeHandles Thread) : Type := h.handleType

/-- [thread.req.native]/1: `native_handle_type native_handle();` Returns the
implementation-defined handle of the represented thread; available only when
the implementation provides the members. -/
def Thread.native_handle (h : NativeHandles Thread) (t : Thread) : h.handleType := h.native_handle t

theorem Thread.native_handle_present (h : NativeHandles Thread) (hp : h.present = true) :
    HasNativeHandle Thread h := hp

end CppStd.Threads.Part01
