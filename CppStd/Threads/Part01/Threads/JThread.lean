import CppStd.Threads.Part01.Threads.Thread

/-!
# [thread.jthread.class] Class `jthread`
-/

namespace CppStd.Threads.Part01

/-! ## [thread.jthread.class.general]/1-2 -/

/-- [thread.jthread.class.general]/1: `jthread` is a `thread` with the
additional abilities to provide a `stop_token` to the new thread of execution,
make stop requests, and automatically join. Its exposition-only member
`ssource` is a `stop_source`. -/
structure JThread (CB : Type) where
  /-- The represented thread of execution, as for `thread`. -/
  id : ThreadId
  /-- `exposid{ssource}`. -/
  ssource : StopSource CB

/-- [thread.jthread.class.general]/2: `jthread::id` is `thread::id`; objects
of type `jthread::id` behave as specified for `thread::id`. -/
abbrev JThread.Id := ThreadId

/-- [thread.jthread.mem]/6: `id get_id() const noexcept;` Returns a default
constructed `id` object if `*this` does not represent a thread, otherwise
`this_thread::get_id()` for the represented thread. -/
def JThread.get_id (j : JThread CB) : ThreadId := j.id

/-- [thread.jthread.mem]/2: `bool joinable() const noexcept;` Returns
`get_id() != id()`. -/
def JThread.joinable (j : JThread CB) : Bool := j.id != ThreadId.none

theorem JThread.joinable_iff (j : JThread CB) : j.joinable = true ↔ j.id ≠ ThreadId.none := by
  simp [JThread.joinable]

theorem JThread.get_id_spec (j : JThread CB) :
    (j.id = ThreadId.none ∧ j.get_id = ThreadId.ctor) ∨
      (∃ n, j.id = .thread n ∧ j.get_id = ThisThread.getId n) := by
  simp only [JThread.get_id]
  cases h : j.id with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | thread n => exact Or.inr ⟨n, rfl, rfl⟩

/-! ## [thread.jthread.cons] Constructors, move, and assignment -/

/-- [thread.jthread.cons]/1-2: `jthread() noexcept;` Constructs a `jthread`
object that does not represent a thread of execution; `get_id() == id()` and
`ssource.stop_possible()` is `false`. -/
def JThread.ctor (CB : Type) : JThread CB := ⟨ThreadId.none, ⟨none⟩⟩

theorem JThread.ctor_spec (σ : Store CB) :
    (JThread.ctor CB).get_id = ThreadId.ctor ∧
      StoppableSource.sPossible (StopToken CB) CB σ (JThread.ctor CB).ssource = false := by
  exact ⟨rfl, by rw [StoppableSource.sPossible_stopSource]; rfl⟩

instance : Inhabited (JThread CB) := ⟨JThread.ctor CB⟩

/-- [thread.jthread.cons]/3 Constraints: `Args` is not an empty pack, and
`remove_cvref_t<Args...[0]>` is not the same type as `jthread`. -/
def JThread.startConstraints (tt : TypeTraits) (args : List CppType) : Requirement :=
  ⟨args ≠ [] ∧ tt.sameAsThread (CppType.removeCVRef args[0]!) = false, Conformance.illFormed⟩

/-- [thread.jthread.cons]/6 Mandates: as for `thread`, except that
`is_invocable_v<decay_t<F>, decay_t<FArgs>...> || is_invocable_v<decay_t<F>, stop_token, decay_t<FArgs>...>`
suffices. -/
def JThread.startMandates (tt : TypeTraits) (stopToken : CppType) (p : ArgPackSplit tt) : Requirement :=
  ⟨tt.isConstructible (CppType.decay p.F) [p.F] = true ∧
    p.FArgs.all (fun A => tt.isConstructible (CppType.decay A) [A]) ∧
    (tt.isInvocable (CppType.decay p.F) (p.FArgs.map CppType.decay) ∨
      tt.isInvocable (CppType.decay p.F) (stopToken :: p.FArgs.map CppType.decay)) ∧
    (p.attrs.map CppType.removeCVRef).Pairwise (fun x y => x ≠ y),
    Conformance.illFormed⟩

/-- [thread.jthread.cons]/7 Effects: the new thread of execution executes
`invoke(auto(f), get_stop_token(), auto(fargs)...)` if that expression is
well-formed, otherwise `invoke(auto(f), auto(fargs)...)`; any return value is
ignored and an exception causes `terminate` to be called. -/
def JThread.newThreadRuns (takesStopToken : Bool)
    (invokeWithToken : α → StopToken CB → List β → Except Exception γ)
    (invoke : α → List β → Except Exception γ) (f : α) (tok : StopToken CB) (fargs : List β) :
    Except Exception γ :=
  if takesStopToken then invokeWithToken f tok fargs else invoke f fargs

theorem JThread.newThreadRuns_withToken
    (invokeWithToken : α → StopToken CB → List β → Except Exception γ)
    (invoke : α → List β → Except Exception γ) (f : α) (tok : StopToken CB) (fargs : List β) :
    JThread.newThreadRuns true invokeWithToken invoke f tok fargs = invokeWithToken f tok fargs := by
  simp [JThread.newThreadRuns]

theorem JThread.newThreadRuns_withoutToken
    (invokeWithToken : α → StopToken CB → List β → Except Exception γ)
    (invoke : α → List β → Except Exception γ) (f : α) (tok : StopToken CB) (fargs : List β) :
    JThread.newThreadRuns false invokeWithToken invoke f tok fargs = invoke f fargs := by
  simp [JThread.newThreadRuns]

/-- [thread.jthread.cons]/7-9: the `jthread` object produced by the starting
constructor at address `k`, with a fresh stop state at address `p`. -/
def JThread.started (CB : Type) (s : ThreadStart h) (p : Nat) : JThread CB :=
  ⟨.thread s.newId, ⟨some p⟩⟩

/-- [thread.jthread.cons]/7: Effects: initializes `ssource` and starts the new
thread of execution; the object at address `k` represents it. -/
def JThread.startCtorHeap (h : ThreadHeap) (s : ThreadStart h) (k : Nat) : ThreadHeap :=
  Thread.startCtorHeap h s k

/-- [thread.jthread.cons]/9 Ensures: `get_id() != id()`, `ssource.stop_possible()`
is `true` and `*this` represents the newly started thread. -/
theorem JThread.started_spec (s : ThreadStart h) (p : Nat) (σ : Store CB) :
    (JThread.started CB s p).joinable = true ∧
      StoppableSource.sPossible (StopToken CB) CB σ (JThread.started CB s p).ssource = true ∧
      (JThread.started CB s p).id = .thread s.newId := by
  refine ⟨by simp [JThread.joinable]; exact ThreadId.thread_ne_none _, ?_, rfl⟩
  rw [StoppableSource.sPossible_stopSource]
  rfl

/-- [thread.jthread.cons]/10 Synchronization: the completion of the invocation
of the constructor synchronizes with the beginning of the invocation of the
copy of `f`. -/
theorem JThread.ctor_synchronizes (k n : Nat) :
    SynchronizesWith (.ctorCompletes k) (.copyOfFStarts n) := .ctor k n

/-- [thread.jthread.cons]/11-12: `Throws: system_error` if unable to start the
new thread; errors: `resource_unavailable_try_again`. -/
def JThread.startOutcome (detected : Option ErrCondition) (storageFailure : Bool) (j : JThread CB) :
    OutcomeS (JThread CB) Unit :=
  match systemErrorBehavior [.resource_unavailable_try_again] detected none storageFailure () with
  | .ok _ a => .ok j a
  | .throws _ e => .throws default e

theorem JThread.startOutcome_ok (j : JThread CB) : JThread.startOutcome none false j = .ok j () := by
  simp [JThread.startOutcome, systemErrorBehavior]

theorem JThread.startOutcome_spec (detected : Option ErrCondition) (storageFailure : Bool) (j : JThread CB)
    (hd : ∀ c, detected = some c → c = .resource_unavailable_try_again) :
    ∀ e, JThread.startOutcome detected storageFailure j = .throws default e →
      e = .badAlloc ∨ ReportsSpecified [.resource_unavailable_try_again] e := by
  intro e h
  cases hr : systemErrorBehavior [.resource_unavailable_try_again] detected none storageFailure () with
  | ok _ _ => simp only [JThread.startOutcome, hr] at h; cases h
  | throws _ e' =>
      simp only [JThread.startOutcome, hr] at h
      cases h
      exact systemErrorBehavior_spec _ _ none storageFailure ()
        (fun c hc => by have h := hd c hc; rw [← h]; exact List.mem_cons_self)
        (fun c hc => absurd hc (by simp)) e hr

/-- [thread.jthread.cons]/13: `jthread(jthread&& x) noexcept;` Ensures:
`x.get_id() == id()`, `get_id()` returns the value of `x.get_id()` prior to the
start of construction, `ssource` has the value of `x.ssource` prior to the
start of construction and `x.ssource.stop_possible()` is `false`. -/
def JThread.moveCtor (x : JThread CB) : JThread CB × JThread CB :=
  (⟨x.id, ⟨x.ssource.stopState⟩⟩, ⟨ThreadId.none, ⟨none⟩⟩)

theorem JThread.moveCtor_spec (x : JThread CB) (σ : Store CB) :
    (JThread.moveCtor x).1.id = x.id ∧ (JThread.moveCtor x).1.ssource.stopState = x.ssource.stopState ∧
      (JThread.moveCtor x).2.id = ThreadId.none ∧
      StoppableSource.sPossible (StopToken CB) CB σ (JThread.moveCtor x).2.ssource = false := by
  exact ⟨rfl, rfl, rfl, by rw [StoppableSource.sPossible_stopSource]; rfl⟩

/-! ## [thread.jthread.mem] Members -/

/-- [thread.jthread.mem]/1: `void swap(jthread& x) noexcept;` Exchanges the
values of `*this` and `x`. -/
def JThread.swap (j k : JThread CB) : JThread CB × JThread CB := (k, j)

theorem JThread.swap_swap (j k : JThread CB) :
    JThread.swap (JThread.swap j k).1 (JThread.swap j k).2 = (j, k) := rfl

/-- [thread.jthread.mem]/3-5: `void join();` Same as `thread::join()`: blocks
until the thread has completed; errors as in [thread.thread.member]/6. -/
def JThread.join (cur : ThreadId) (d : ThreadErrorDetection) (api : Option ErrCondition)
    (storageFailure : Bool) (j : JThread CB) : OutcomeS (JThread CB) Unit :=
  Thread.join cur d api storageFailure ⟨j.id⟩ |>.mapState (fun t => ⟨t.id, j.ssource⟩)

/-- [thread.jthread.mem]/5 Ensures: after a successful `join()` the thread has
completed and `get_id() == id()`; the stop source is unchanged. -/
theorem JThread.join_ensures (cur : ThreadId) (d : ThreadErrorDetection) (j : JThread CB)
    (hd : d.deadlockDetected = false) (hv : d.valid = true) (hj : j.joinable = true)
    (hc : j.id ≠ cur) :
    JThread.join cur d none false j = .ok ⟨ThreadId.none, j.ssource⟩ () := by
  have := Thread.join_ensures cur d (⟨j.id⟩ : Thread) hd hv (by simpa [Thread.joinable, JThread.joinable] using hj) hc
  rw [JThread.join, this]
  rfl

/-- [thread.jthread.mem]/7-9: `void detach();` The thread continues execution
without the calling thread blocking; errors as in [thread.thread.member]/9. -/
def JThread.detach (d : ThreadErrorDetection) (api : Option ErrCondition) (storageFailure : Bool)
    (j : JThread CB) : OutcomeS (JThread CB) Unit :=
  Thread.detach d api storageFailure ⟨j.id⟩ |>.mapState (fun t => ⟨t.id, j.ssource⟩)

theorem JThread.detach_ensures (d : ThreadErrorDetection) (j : JThread CB) (hv : d.valid = true)
    (hj : j.joinable = true) :
    JThread.detach d none false j = .ok ⟨ThreadId.none, j.ssource⟩ () := by
  have := Thread.detach_ensures d (⟨j.id⟩ : Thread) hv (by simpa [Thread.joinable, JThread.joinable] using hj)
  rw [JThread.detach, this]
  rfl

/-! ## [thread.jthread.stop] Stop token handling -/

/-- [thread.jthread.stop]/1: `stop_source get_stop_source() noexcept;`
Effects: equivalent to `return ssource;`. -/
def JThread.get_stop_source (j : JThread CB) : StopSource CB := j.ssource

theorem JThread.get_stop_source_spec (j : JThread CB) : JThread.get_stop_source j = j.ssource := rfl

/-- [thread.jthread.stop]/2: `stop_token get_stop_token() const noexcept;`
Effects: equivalent to `return ssource.get_token();`. -/
def JThread.get_stop_token (j : JThread CB) : StopToken CB := ⟨j.ssource.stopState⟩

theorem JThread.get_stop_token_spec (σ : Store CB) (j : JThread CB) :
    JThread.get_stop_token j = StopSource.getToken σ j.ssource := by
  cases j with
  | mk _ s =>
      rw [JThread.get_stop_token, StopSource.getToken]
      cases s with
      | mk st => cases st <;> rfl

/-- [thread.jthread.stop]/3: `bool request_stop() noexcept;` Effects:
equivalent to `return ssource.request_stop();`. -/
def JThread.requestStop (σ : Store CB) (j : JThread CB) : Bool × Store CB :=
  ((StopSource.requestStop σ j.ssource).1, (StopSource.requestStop σ j.ssource).2.1)

theorem JThread.requestStop_spec (σ : Store CB) (j : JThread CB) :
    JThread.requestStop σ j = ((StopSource.requestStop σ j.ssource).1, (StopSource.requestStop σ j.ssource).2.1) := rfl

/-- [thread.jthread.cons]/9 note: the calling thread can make a stop request
only once, because it cannot replace the stop token. -/
theorem JThread.requestStop_second (σ : Store CB) (j : JThread CB) (p : Nat)
    (h : j.ssource.stopState = some p) (hr : (σ.states p).requested = false) :
    (JThread.requestStop (JThread.requestStop σ j).2 j).1 = false := by
  simp only [JThread.requestStop]
  rw [StopSource.requestStop_second σ j.ssource p h hr]

/-! ## Destructor and assignment -/

/-- [thread.jthread.cons]/15: `~jthread();` If `joinable()` is `true`, calls
`request_stop()` and then `join()`. The result records whether the stop request
was newly made and the outcome of the `join()`. -/
def JThread.dtor (σ : Store CB) (cur : ThreadId) (d : ThreadErrorDetection) (j : JThread CB) :
    Bool × OutcomeS (JThread CB) Unit :=
  if j.joinable then ((JThread.requestStop σ j).1, JThread.join cur d none false j)
  else (false, .ok j ())

/-- [thread.jthread.cons]/15: for a joinable `jthread` the destructor makes a
stop request and then joins. -/
theorem JThread.dtor_joinable (σ : Store CB) (cur : ThreadId) (d : ThreadErrorDetection) (j : JThread CB)
    (hj : j.joinable = true) :
    JThread.dtor σ cur d j = ((JThread.requestStop σ j).1, JThread.join cur d none false j) := by
  rw [JThread.dtor, ite_eq_left hj]

/-- [thread.jthread.cons]/15: for a non-joinable `jthread` the destructor has
no effects. -/
theorem JThread.dtor_notJoinable (σ : Store CB) (cur : ThreadId) (d : ThreadErrorDetection) (j : JThread CB)
    (hj : j.joinable = false) : JThread.dtor σ cur d j = (false, .ok j ()) := by
  rw [JThread.dtor, ite_eq_right (by rw [hj]; simp)]

/-- [thread.jthread.cons]/16-18: `jthread& operator=(jthread&& x) noexcept;`
If `&x == this` there are no effects. Otherwise, if `joinable()` calls
`request_stop()` and then `join()`, then assigns the state of `x` to `*this`
and sets `x` to a default constructed state. -/
def JThread.moveAssign (σ : Store CB) (cur : ThreadId) (d : ThreadErrorDetection) (self x : JThread CB)
    (isSelf : Bool) : Bool × OutcomeS (JThread CB × JThread CB) Unit :=
  if isSelf then (false, .ok (self, x) ())
  else
    let req : Bool := if self.joinable then (JThread.requestStop σ self).1 else false
    let pre : OutcomeS (JThread CB) Unit :=
      if self.joinable then JThread.join cur d none false self else .ok self ()
    (req, pre.mapState (fun t =>
      if t.id = ThreadId.none then (⟨x.id, ⟨x.ssource.stopState⟩⟩, ⟨ThreadId.none, ⟨none⟩⟩) else (t, x)))

theorem JThread.moveAssign_self (σ : Store CB) (cur : ThreadId) (d : ThreadErrorDetection) (self x : JThread CB) :
    JThread.moveAssign σ cur d self x true = (false, .ok (self, x) ()) := by
  simp [JThread.moveAssign]

/-- [thread.jthread.cons]/17 Ensures: `get_id()` returns the value of
`x.get_id()` prior to the assignment and `ssource` has the value of
`x.ssource` prior to the assignment; `x` is in a default constructed state. -/
theorem JThread.moveAssign_notJoinable (σ : Store CB) (cur : ThreadId) (d : ThreadErrorDetection)
    (self x : JThread CB) (hj : self.joinable = false) :
    JThread.moveAssign σ cur d self x false =
      (false, .ok (⟨x.id, ⟨x.ssource.stopState⟩⟩, ⟨ThreadId.none, ⟨none⟩⟩) ()) := by
  have hn : self.id = ThreadId.none := by simpa [JThread.joinable] using hj
  simp [JThread.moveAssign, hj, hn, OutcomeS.mapState]

/-- [thread.jthread.cons]/16: if `*this` is joinable, `request_stop()` is
called before the state of `x` is assigned. -/
theorem JThread.moveAssign_joinable_requestsStop (σ : Store CB) (cur : ThreadId) (d : ThreadErrorDetection)
    (self x : JThread CB) (hj : self.joinable = true) :
    (JThread.moveAssign σ cur d self x false).1 = (JThread.requestStop σ self).1 := by
  simp [JThread.moveAssign, hj]

/-! ## [thread.jthread.special] Specialized algorithms -/

/-- [thread.jthread.special]/1: `friend void swap(jthread& x, jthread& y) noexcept;`
Effects: equivalent to `x.swap(y)`. -/
def JThread.swapAlgorithm (x y : JThread CB) : JThread CB × JThread CB := JThread.swap x y

theorem JThread.swapAlgorithm_spec (x y : JThread CB) :
    JThread.swapAlgorithm x y = JThread.swap x y := rfl

/-! ## [thread.jthread.static] Static members -/

/-- [thread.jthread.static]/1: `static unsigned int hardware_concurrency() noexcept;`
Returns `thread::hardware_concurrency()`. -/
def JThread.hardwareConcurrency (hw : Option Nat) : Nat := Thread.hardwareConcurrency hw

theorem JThread.hardwareConcurrency_spec (hw : Option Nat) :
    JThread.hardwareConcurrency hw = Thread.hardwareConcurrency hw := rfl

end CppStd.Threads.Part01
