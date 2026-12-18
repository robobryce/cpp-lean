import CppStd.Exec.Part04.AsAwaitable

/-!
# Proxies and backends: vocabulary of [exec.par.scheduler] and
[exec.parschedrepl.recvproxy], used by [exec.task.scheduler] as well
-/

namespace CppStd.Exec.Part04

/-! ## Proxies -/

/-- An effect a proxy has on the receiver it represents: a completion
operation, or (for bulk proxies) a call of the user's callable `f(i, j, args...)`. -/
inductive ProxyEffect (V E : Type) where
  /-- A completion operation invoked on the represented receiver. -/
  | complete (c : Completion V E)
  /-- `f(i, j, args...)`: the callable with indices `i`, `j`. -/
  | call (i j : Nat)
  deriving Repr, DecidableEq

/-- Whether an effect is a call of the user's callable. -/
def ProxyEffect.isCall : ProxyEffect V E → Bool
  | .call _ _ => true
  | _ => false

/-- `parallel_scheduler_replacement::receiver_proxy` as an interface
([exec.parschedrepl.recvproxy]/1): three pure virtual completion functions, each
given by the effects it has. -/
structure ReceiverProxy (V E : Type) where
  /-- Effects of `r.set_value()`. -/
  setValue : List (ProxyEffect V E)
  /-- Effects of `r.set_error(eptr)`. -/
  setError : ExceptionPtr → List (ProxyEffect V E)
  /-- Effects of `r.set_stopped()`. -/
  setStopped : List (ProxyEffect V E)

/-- `bulk_item_receiver_proxy` ([exec.parschedrepl.recvproxy]): a
`receiver_proxy` with `execute(size_t, size_t)`. -/
structure BulkItemReceiverProxy (V E : Type) extends ReceiverProxy V E where
  /-- Effects of `r.execute(b, e)`. -/
  execute : Nat → Nat → List (ProxyEffect V E)

/-- A *proxy for `rcvr`* ([exec.par.scheduler]/5): `set_value()` is
`set_value(std::move(rcvr))`, `set_error(e)` is `set_error(std::move(rcvr), std::move(e))`
and `set_stopped()` is `set_stopped(std::move(rcvr))`. -/
def proxyFor (_rcvr : Receiver Rcvr V) : ReceiverProxy V ExceptionPtr :=
  ⟨[.complete <| .value none], fun e => [.complete <| .error e], [.complete .stopped]⟩

/-- The relation "r is a proxy for rcvr" ([exec.par.scheduler]/5). -/
def IsProxyFor (r : ReceiverProxy V ExceptionPtr) (_rcvr : Receiver Rcvr V) : Prop :=
  r.setValue = [.complete (.value none)] ∧
    (∀ e, r.setError e = [.complete (.error e)]) ∧
    r.setStopped = [.complete .stopped]

theorem proxyFor_isProxyFor (rcvr : Receiver Rcvr V) :
    IsProxyFor (proxyFor rcvr) rcvr := ⟨rfl, fun _ => rfl, rfl⟩

/-- `r` is a proxy for `rcvr` iff it agrees with `proxyFor rcvr` on all three
completion functions. -/
theorem IsProxyFor.iff_eq (r : ReceiverProxy V ExceptionPtr) (rcvr : Receiver Rcvr V) :
    IsProxyFor r rcvr ↔ r = proxyFor rcvr := by
  constructor
  · intro h
    obtain ⟨h1, h2e, h3⟩ := h
    cases r
    simp only [h1, h3, proxyFor]
    congr 1
    funext e
    exact h2e e
  · intro h
    cases r
    unfold IsProxyFor
    rw [h]
    exact ⟨rfl, fun _ => rfl, rfl⟩

/-- A proxy for `rcvr` completes with `set_value` without datums. -/
theorem IsProxyFor_setValue (r : ReceiverProxy V ExceptionPtr) (rcvr : Receiver Rcvr V)
    (h : IsProxyFor r rcvr) : r.setValue = [.complete (.value none)] := h.1

/-- A proxy for `rcvr` never calls a user callable. -/
theorem IsProxyFor_no_calls (r : ReceiverProxy V ExceptionPtr) (rcvr : Receiver Rcvr V)
    (h : IsProxyFor r rcvr) : r.setValue.all (fun e => ¬ e.isCall) := by
  simp [ProxyEffect.isCall, h.1]

/-- A proxy for `rcvr` forwards an error unchanged. -/
theorem IsProxyFor_setError (r : ReceiverProxy V ExceptionPtr) (rcvr : Receiver Rcvr V)
    (h : IsProxyFor r rcvr) (e : ExceptionPtr) : r.setError e = [.complete (.error e)] :=
  h.2.1 e

/-- A bulk proxy for `rcvr` with callable `f`: a proxy whose `execute(b, e)`
calls `f(b, e)` on the forwarded datums. -/
def bulkProxyFor (rcvr : Receiver Rcvr V) (f : Nat → Nat → List (ProxyEffect V ExceptionPtr)) :
    BulkItemReceiverProxy V ExceptionPtr :=
  { proxyFor rcvr with execute := fun b e => f b e }

theorem bulkProxyFor_isProxyFor (rcvr : Receiver Rcvr V)
    (f : Nat → Nat → List (ProxyEffect V ExceptionPtr)) :
    IsProxyFor (bulkProxyFor rcvr f).toReceiverProxy rcvr :=
  ⟨rfl, fun _ => rfl, rfl⟩

theorem bulkProxyFor_execute (rcvr : Receiver Rcvr V)
    (f : Nat → Nat → List (ProxyEffect V ExceptionPtr)) (b e : Nat) :
    (bulkProxyFor rcvr f).execute b e = f b e := rfl

/-- A *preallocated backend storage for a proxy `r`* ([exec.par.scheduler]/6):
a byte range that remains valid and may be overwritten until one of
`set_value`, `set_error` or `set_stopped` is called on `r`. -/
structure PreallocatedStorage (V E : Type) where
  /-- The bytes of the `span<byte>`. -/
  bytes : List Nat

/-- The position, in a trace of effects on a proxy, of the first completion
operation on it; `none` if it never completes. -/
def firstCompletion : List (ProxyEffect V E) → Option Nat
  | [] => none
  | .complete _ :: _ => some 0
  | _ :: t => (firstCompletion t).map (· + 1)

/-- The storage `s` is valid at step `n` of the trace of effects on `r`:
before `r`'s first completion (always, if `r` never completes). -/
def PreallocatedStorage.validAt (_s : PreallocatedStorage V E)
    (trace : List (ProxyEffect V E)) (n : Nat) : Prop :=
  match firstCompletion trace with
  | none => True
  | some k => n < k

theorem PreallocatedStorage.validAt_complete (s : PreallocatedStorage V E)
    (c : Completion V E) (t : List (ProxyEffect V E)) :
    ¬ s.validAt (.complete c :: t) 0 := by simp [PreallocatedStorage.validAt, firstCompletion]

theorem PreallocatedStorage.validAt_before (s : PreallocatedStorage V E)
    (i j : Nat) (t : List (ProxyEffect V E)) (_h : ∀ n, s.validAt t n) :
    s.validAt (.call i j :: t) 0 := by
  cases hc : firstCompletion t <;>
    simp [PreallocatedStorage.validAt, firstCompletion, hc]

theorem PreallocatedStorage.validAt_never (s : PreallocatedStorage V E) :
    s.validAt [] n := by simp [PreallocatedStorage.validAt, firstCompletion]

theorem PreallocatedStorage.validAt_cons (s : PreallocatedStorage V E)
    (i j : Nat) (t : List (ProxyEffect V E)) (n : Nat) :
    s.validAt (.call i j :: t) (n + 1) ↔ s.validAt t n := by
  cases hc : firstCompletion t <;>
    simp [PreallocatedStorage.validAt, firstCompletion, hc]

/-- Once the proxy has completed the storage is no longer valid. -/
theorem PreallocatedStorage.not_validAt_after (s : PreallocatedStorage V E)
    (c : Completion V E) (t : List (ProxyEffect V E)) :
    ¬ s.validAt (.complete c :: t) 1 := by
  simp [PreallocatedStorage.validAt, firstCompletion]

/-! ## Shared ownership and the backend interface -/

/-- `shared_ptr<T>` as used here: an owner identity (for `owner_equal`) and
the pointed-to object. -/
structure SharedPtr (T : Type) where
  /-- Owner identity; two shared pointers are `owner_equal` iff equal. -/
  owner : Nat
  /-- `p.get()`. -/
  ptr : T

/-- `q.owner_equal(p)`. -/
def SharedPtr.ownerEqual (p q : SharedPtr T) : Bool := p.owner == q.owner

/-- `p == nullptr`. -/
def SharedPtr.isNull (p : SharedPtr T) : Bool := p.owner == 0

/-- `parallel_scheduler_backend` ([exec.parschedrepl.psb], class synopsis): an abstract
class with three pure virtual functions, given by the effects they cause on the
proxy and on the storage. -/
structure ParallelSchedulerBackend (V : Type) where
  /-- `schedule(r, s)`: the trace of calls on `r` and uses of `s`. -/
  schedule : ReceiverProxy V ExceptionPtr → PreallocatedStorage V ExceptionPtr →
    List (ProxyEffect V ExceptionPtr)
  /-- `schedule_bulk_chunked(n, r, s)`. -/
  scheduleBulkChunked : Nat → BulkItemReceiverProxy V ExceptionPtr →
    PreallocatedStorage V ExceptionPtr → List (ProxyEffect V ExceptionPtr)
  /-- `schedule_bulk_unchunked(n, r, s)`. -/
  scheduleBulkUnchunked : Nat → BulkItemReceiverProxy V ExceptionPtr →
    PreallocatedStorage V ExceptionPtr → List (ProxyEffect V ExceptionPtr)

/-! ## Bulk senders -/

/-- Which bulk algorithm a sender was created by: `bulk_chunked(child, policy, shape, fn)`
or `bulk_unchunked(child, policy, shape, fn)`. -/
inductive BulkKind where
  /-- `bulk_chunked_t`. -/
  | chunked
  /-- `bulk_unchunked_t`. -/
  | unchunked
  deriving Repr, DecidableEq, Inhabited

/-- A `bulk(sender, policy, shape, fn)` sender as used in this unit: the
child sender, the execution policy, the shape and the callable that maps an
index to the work performed. -/
structure BulkSender (Sndr : Type) where
  /-- The child sender whose datums are forwarded to `fn`. -/
  child : Sndr
  /-- The execution policy. -/
  policy : ExecutionPolicy
  /-- `shape`. -/
  shape : Nat
  /-- `f(i, j, args...)`: the effects of the callable applied to the indices
  `i`, `j` and the datums of the child sender. -/
  fn : Nat → Nat → List (ProxyEffect Unit ExceptionPtr)

end CppStd.Exec.Part04
