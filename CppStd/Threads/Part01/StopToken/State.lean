import CppStd.Threads.Part01.Lockable

/-!
# Stop states

The *stop state* of [stoptoken.concepts]/2 is modeled by `StopState CB`
(for a callback type `CB`): whether a stop request has been made, the list of
registered callback invocations and the number of associated `stop_source`
objects. Stop states that are shared by reference (`shared_ptr<stop-state>`)
live in a `Store CB`, an append-only heap; a `stop_token` or `stop_source`
object refers to one by its address.
-/

namespace CppStd.Threads.Part01

/-- [stoptoken.concepts]/2: a logical stop state shared by stop tokens,
sources and callbacks. -/
structure StopState (CB : Type) where
  /-- Whether a stop request has been made on this stop state. -/
  requested : Bool
  /-- The registered callback invocations, in registration order. -/
  callbacks : List CB
  /-- The number of associated `stop_source` objects that share ownership
  of this stop state ([stoptoken.general]/1). -/
  owners : Nat
  deriving Repr, Inhabited

/-- A store of stop states addressed by `Nat`; new states are allocated at
`next`. -/
structure Store (CB : Type) where
  next : Nat
  states : Nat → StopState CB
  deriving Inhabited

namespace Store

@[ext] theorem ext : ∀ {CB : Type} {σ σ' : Store CB}, σ.next = σ'.next → σ.states = σ'.states → σ = σ' := by
  intro CB σ σ' h1 h2
  cases σ; cases σ'; congr

/-- Allocate a fresh stop state; returns its address and the new store. -/
def alloc (σ : Store CB) (s : StopState CB) : Nat × Store CB :=
  (σ.next, ⟨σ.next + 1, fun q => if q = σ.next then s else σ.states q⟩)

theorem alloc_next (σ : Store CB) (s : StopState CB) (q : Nat) (h : q ≠ σ.next) :
    ((σ.alloc s).2.states q) = σ.states q := by
  simp [alloc, h]

theorem alloc_new (σ : Store CB) (s : StopState CB) : (σ.alloc s).2.states σ.next = s := by
  simp [alloc]

theorem alloc_addr (σ : Store CB) (s : StopState CB) : (σ.alloc s).1 = σ.next := rfl

theorem alloc_increases (σ : Store CB) (s : StopState CB) : σ.next < (σ.alloc s).2.next := by
  simp [alloc]

/-- Update the stop state at address `p`. -/
def modify (σ : Store CB) (p : Nat) (f : StopState CB → StopState CB) : Store CB :=
  ⟨σ.next, fun q => if q = p then f (σ.states q) else σ.states q⟩

theorem modify_self (σ : Store CB) (p : Nat) (f : StopState CB → StopState CB) :
    (σ.modify p f).states p = f (σ.states p) := by
  simp [modify]

theorem modify_other (σ : Store CB) (p : Nat) (f : StopState CB → StopState CB) (q : Nat) (h : q ≠ p) :
    (σ.modify p f).states q = σ.states q := by
  simp [modify, h]

theorem modify_next (σ : Store CB) (p : Nat) (f : StopState CB → StopState CB) :
    (σ.modify p f).next = σ.next := rfl

end Store

/-! ## The stop request operation ([stoptoken.concepts]/12) -/

/-- Execution of the registered callback invocations: `run` is the
invocation of a callback; if one exits via an exception, `terminate` is
invoked ([stoptoken.concepts]/12). The order of invocation is
unconstrained, so the result is the first exception in the chosen order. -/
def executeCallbacks (run : CB → Option Exception) : List CB → Option Exception
  | [] => none
  | cb :: rest => match run cb with
    | some e => some e
    | none => executeCallbacks run rest

/-- The exception that makes `terminate` be invoked is thrown by one of the
registered callbacks. -/
theorem executeCallbacks_eq_some (run : CB → Option Exception) (l : List CB) (e : Exception)
    (h : executeCallbacks run l = some e) : ∃ cb ∈ l, run cb = some e := by
  induction l with
  | nil => simp [executeCallbacks] at h
  | cons cb rest ih =>
    rw [executeCallbacks] at h
    cases hr : run cb with
    | some e' =>
      rw [hr] at h
      exact ⟨cb, List.mem_cons_self .., by rw [Option.some.inj h] at hr; exact hr⟩
    | none =>
      rw [hr] at h
      obtain ⟨cb', hc, hr'⟩ := ih h
      exact ⟨cb', List.mem_cons_of_mem _ hc, hr'⟩

/-- If no registered callback throws, no exception arises from executing them. -/
theorem executeCallbacks_all_none (run : CB → Option Exception) (l : List CB)
    (h : ∀ c ∈ l, run c = none) : executeCallbacks run l = none := by
  induction l with
  | nil => rfl
  | cons cb rest ih =>
    rw [executeCallbacks, h cb (List.mem_cons_self ..)]
    exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- If some registered callback throws, executing them yields an exception. -/
theorem executeCallbacks_some (run : CB → Option Exception) (l : List CB) (e : Exception)
    (h : ∃ cb ∈ l, run cb = some e) : ∃ e', executeCallbacks run l = some e' := by
  induction l with
  | nil => obtain ⟨cb, hc, _⟩ := h; cases hc
  | cons cb rest ih =>
    rw [executeCallbacks]
    cases hr : run cb with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      obtain ⟨cb', hc, hr'⟩ := h
      cases hc with
      | head => rw [hr] at hr'; exact absurd hr' (by simp)
      | tail _ hc' => exact ih ⟨cb', hc', hr'⟩

/-- [stoptoken.concepts]/12: executing the registered callbacks invokes
`terminate` exactly when some of them exits via an exception, whatever the
order of execution ("no constraint is placed on the order"). -/
theorem executeCallbacks_ne_none (run : CB → Option Exception) (l : List CB) :
    executeCallbacks run l ≠ none ↔ ∃ cb ∈ l, run cb ≠ none := by
  constructor
  · intro h
    cases hr : executeCallbacks run l with
    | none => exact absurd hr h
    | some e =>
      obtain ⟨cb, hc, hr'⟩ := executeCallbacks_eq_some run l e hr
      exact ⟨cb, hc, by intro h0; rw [h0] at hr'; cases hr'⟩
  · rintro ⟨cb, hc, hr⟩ h
    cases hr' : run cb with
    | some e =>
      obtain ⟨e', he'⟩ := executeCallbacks_some run l e ⟨cb, hc, hr'⟩
      rw [he'] at h
      cases h
    | none => exact absurd hr' hr


def terminateInvoked (run : CB → Option Exception) (l : List CB) : Prop :=
  executeCallbacks run l ≠ none

theorem terminateInvoked_iff (run : CB → Option Exception) (l : List CB) :
    terminateInvoked run l ↔ ∃ cb ∈ l, run cb ≠ none := executeCallbacks_ne_none run l

/-- [stoptoken.concepts]/12: a stop request operation determines whether the
stop state has received a stop request and, if not, makes one; the
determination and making happen atomically, as-if by a read-modify-write
operation. Returns whether the request was made, the new store and the
registered callback invocations to execute synchronously. -/
def stopRequestOp (σ : Store CB) (p : Nat) : Bool × Store CB × List CB :=
  if (σ.states p).requested then (false, σ, [])
  else (true, σ.modify p (fun s => ⟨true, s.callbacks, s.owners⟩), (σ.states p).callbacks)

theorem stopRequestOp_made (σ : Store CB) (p : Nat) (h : (σ.states p).requested = false) :
    stopRequestOp σ p = (true, σ.modify p (fun s => ⟨true, s.callbacks, s.owners⟩), (σ.states p).callbacks) := by
  simp [stopRequestOp, h]

theorem stopRequestOp_already (σ : Store CB) (p : Nat) (h : (σ.states p).requested = true) :
    stopRequestOp σ p = (false, σ, []) := by
  simp [stopRequestOp, h]

/-- [stoptoken.intro]/3: "Once a stop request has been made it cannot be
withdrawn (a subsequent stop request has no effect)". -/
theorem stopRequestOp_second (σ : Store CB) (p : Nat) :
    stopRequestOp (σ.modify p (fun s => ⟨true, s.callbacks, s.owners⟩)) p =
      (false, σ.modify p (fun s => ⟨true, s.callbacks, s.owners⟩), []) := by
  have h : ((σ.modify p (fun s => ⟨true, s.callbacks, s.owners⟩)).states p).requested = true := by
    rw [Store.modify_self]
  exact stopRequestOp_already _ _ h

/-- The stop request operation leaves every other stop state unchanged. -/
theorem stopRequestOp_other (σ : Store CB) (p q : Nat) (h : q ≠ p) :
    (stopRequestOp σ p).2.1.states q = σ.states q := by
  by_cases hr : (σ.states p).requested = true
  · rw [stopRequestOp_already σ p hr]
  · rw [stopRequestOp_made σ p (Bool.not_eq_true _ |>.mp hr)]
    exact Store.modify_other σ p (fun s => ⟨true, s.callbacks, s.owners⟩) q h


/-- A stop request operation marks the stop state as requested. -/
theorem stopRequestOp_requested (σ : Store CB) (p : Nat) :
    ((stopRequestOp σ p).2.1.states p).requested = true := by
  by_cases hr : (σ.states p).requested = true
  · rw [stopRequestOp_already σ p hr]; exact hr
  · rw [stopRequestOp_made σ p (Bool.not_eq_true _ |>.mp hr), Store.modify_self]

/-- A stop request operation returns `true` iff the state was not already
requested. -/
theorem stopRequestOp_bool (σ : Store CB) (p : Nat) :
    (stopRequestOp σ p).1 = !(σ.states p).requested := by
  by_cases hr : (σ.states p).requested
  · rw [stopRequestOp_already σ p (by simpa using hr)]; simp [hr]
  · rw [stopRequestOp_made σ p (by simpa using hr)]; simp [hr]

/-- The owners count and callback list are not changed by a stop request. -/
theorem stopRequestOp_preserves (σ : Store CB) (p : Nat) :
    ((stopRequestOp σ p).2.1.states p).owners = (σ.states p).owners ∧
      ((stopRequestOp σ p).2.1.states p).callbacks = (σ.states p).callbacks := by
  by_cases hr : (σ.states p).requested = true
  · rw [stopRequestOp_already σ p hr]; exact ⟨rfl, rfl⟩
  · rw [stopRequestOp_made σ p (Bool.not_eq_true _ |>.mp hr), Store.modify_self]; exact ⟨rfl, rfl⟩

end CppStd.Threads.Part01
