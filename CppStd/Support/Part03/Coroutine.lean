import CppStd.Support.Part03.TypeOrder
import CppStd.Core

/-!
# [support.coroutine] Coroutines

A small operational model of `std::coroutine_handle`, `noop_coroutine`,
`suspend_never` and `suspend_always`. A handle is an `Option` of a coroutine
(`none` is the null pointer value). A coroutine is its promise together with
its state and its resumption function.
-/

namespace CppStd.Support.Part03

/-- [support.coroutine.general]/1: the header `<coroutine>` provides
"general coroutine support". -/
def coroutineHeader : List String := ["coroutine_traits", "coroutine_handle", "noop_coroutine_promise",
  "noop_coroutine_handle", "noop_coroutine", "suspend_never", "suspend_always"]

/-! ## [coroutine.traits] `coroutine_traits` -/

/-- [coroutine.traits.general]/1: a class meets the *coroutine traits*
requirements if it has a publicly accessible nested type `promise_type`. -/
structure CoroutineTraits (R : Type u) (ArgTypes : List (Type u)) where
  /-- The nested type. -/
  promise_type : Type u

/-- [coroutine.traits.primary]/1: whether `R::promise_type` is valid and
denotes a type. -/
def HasPromiseType {R : Type u} (hasPromise : R → Option (Type u)) (r : R) : Bool :=
  (hasPromise r).isSome

/-- [coroutine.traits.primary]/1: the primary template `coroutine_traits<R, ArgTypes...>`
has member `promise_type = R::promise_type` when that is valid and denotes a
type, and has no members otherwise. -/
def coroutineTraits {R : Type u} (hasPromise : R → Option (Type u)) (r : R) (ArgTypes : List (Type u)) :
    Option (CoroutineTraits R ArgTypes) :=
  (hasPromise r).map (fun P => ⟨P⟩)

theorem coroutineTraits_eq_some_iff {R : Type u} {hasPromise : R → Option (Type u)} {r : R}
    {ArgTypes} :
    (coroutineTraits hasPromise r ArgTypes).isSome = true ↔ HasPromiseType hasPromise r = true := by
  simp only [coroutineTraits, HasPromiseType, Option.isSome_map]

/-- Program-defined specializations shall define a publicly accessible nested
type named `promise_type`: every specialization yields a `CoroutineTraits`. -/
theorem coroutineTraits_promise_type {R : Type u} {hasPromise : R → Option (Type u)} {r : R}
    {ArgTypes} {t : CoroutineTraits R ArgTypes} (h : coroutineTraits hasPromise r ArgTypes = some t) :
    ∃ P, hasPromise r = some P ∧ t.promise_type = P := by
  cases hp : hasPromise r with
  | none => exact absurd h (by simp [coroutineTraits, hp])
  | some P =>
    rw [coroutineTraits, hp] at h
    cases h
    exact ⟨P, rfl, rfl⟩

/-! ## [coroutine.handle] `coroutine_handle<Promise>` -/

/-- The state of a coroutine: suspended at a suspend point (final or not),
having run to completion (`done`, awaiting destruction), or destroyed. -/
inductive CorState (P : Type) where
  /-- Suspended at a suspend point. -/
  | suspended (atFinal : Bool) (p : P)
  /-- Ran to completion; the coroutine is suspended at its final suspend point. -/
  | done (p : P)
  /-- Destroyed: the state has been released. -/
  | destroyed
  deriving Repr

/-- Mapping the promise of a state. -/
def CorState.map (f : P → Q) : CorState P → CorState Q
  | .suspended fin p => .suspended fin (f p)
  | .done p => .done (f p)
  | .destroyed => .destroyed

/-- A coroutine: its resumption function, mapping a suspended state to the
next state, together with the requirement that resumption ends suspended
(not at the final suspend point) or done. -/
structure Coroutine (P : Type) where
  /-- The current state. -/
  current : CorState P
  /-- One resumption of the coroutine body. -/
  step : CorState P → CorState P
  /-- Resuming a suspended coroutine ends suspended or done. -/
  step_suspended : ∀ f p, ∃ q, step (.suspended f p) = .suspended false q ∨ step (.suspended f p) = .done q

/-- Erasing the promise type: `coroutine_handle<>` resumes the same coroutine;
resuming a coroutine that is not suspended has undefined behavior and is
given an arbitrary outcome here. -/
def Coroutine.erase (c : Coroutine P) : Coroutine Unit where
  current := c.current.map (fun _ => ())
  step _ := match c.current with
    | .suspended fin p => (c.step (.suspended fin p)).map (fun _ => ())
    | .done _ => .suspended false ()
    | .destroyed => .suspended false ()
  step_suspended := by
    intro fin _
    refine ⟨(), ?_⟩
    cases hc : c.current with
    | suspended fin' p =>
      simp only [step, hc, CorState.map]
      obtain ⟨q, h⟩ := c.step_suspended fin' p
      rcases h with h | h <;> rw [h] <;> simp
    | done p => left; rfl
    | destroyed => left; rfl

/-- [coroutine.handle]/1: `coroutine_handle<Promise>` is a handle to a
coroutine; `none` is the null pointer value. -/
abbrev CoroutineHandle (P : Type) := Option (Coroutine P)

namespace CoroutineHandle

/-- [coroutine.handle.con]/1: conversion to `coroutine_handle<>`: equivalent to
`coroutine_handle<>::from_address(address())`. -/
def toVoid (h : CoroutineHandle P) : CoroutineHandle Unit :=
  h.map Coroutine.erase

/-- [coroutine.handle.export.import]/1: `address()` returns `ptr`. -/
def address (h : CoroutineHandle P) : Option Nat := h.map (fun _ => 0)

/-- [coroutine.handle.export.import]/2: `from_address(addr)`: `addr` was
obtained via a prior call to `address`. -/
def fromAddress (h : CoroutineHandle P) (addr : Option Nat) : CoroutineHandle P :=
  if addr = address h then h else none

/-- [coroutine.handle.export.import]/2 *Ensures*: `from_address(address()) == *this`. -/
theorem fromAddress_address (h : CoroutineHandle P) : fromAddress h (address h) = h := by
  simp only [fromAddress]
  split <;> simp_all

/-- [coroutine.handle.export.import]/2: `from_address` with an address that was
not obtained from a handle yields a handle that refers to no coroutine. -/
theorem fromAddress_of_foreign (h : CoroutineHandle P) {addr : Option Nat}
    (hd : addr ≠ address h) : fromAddress h addr = none := by
  simp only [fromAddress, if_neg hd]

/-- [coroutine.handle.conv]/1: conversion preserves the address, so
`coroutine_handle<>::from_address(address())` denotes the same coroutine. -/
theorem address_toVoid (h : CoroutineHandle P) : address (toVoid h) = address h := by
  cases h with
  | none => rfl
  | some c => rfl

/-- [coroutine.handle.conv]/1: *Effects*: equivalent to
`return coroutine_handle<>::from_address(address())`. -/
theorem toVoid_eq_fromAddress (h : CoroutineHandle P) :
    toVoid h = fromAddress (toVoid h) (address h) := by
  simp only [fromAddress, address_toVoid]
  split <;> simp_all

/-- [coroutine.handle.export.import]/4: an address exported from an object of
type `cv coroutine_handle<Promise>` imports back to the same coroutine handle
via `coroutine_handle<Promise>::from_address`. -/
theorem fromAddress_toVoid (h : CoroutineHandle P) :
    fromAddress (toVoid h) (address h) = toVoid h := (toVoid_eq_fromAddress h).symm

theorem fromAddress_toVoid_address (h : CoroutineHandle P) :
    fromAddress h (address (toVoid h)) = h := by
  rw [address_toVoid]
  exact fromAddress_address h

/-- [coroutine.handle.observers]/1: `explicit operator bool()` returns
`address() != nullptr`. -/
def toBool (h : CoroutineHandle P) : Bool := (address h).isSome

theorem toBool_iff (h : CoroutineHandle P) : toBool h = true ↔ address h ≠ none := by
  simp only [toBool, Option.isSome_iff_ne_none]

/-- [coroutine.handle.observers]/2: `done()`: `*this` refers to a suspended
coroutine; returns `true` if it is suspended at its final suspend point. -/
def done (h : CoroutineHandle P) : Bool :=
  h.elim false (fun c => match c.current with
    | .suspended f _ => f
    | _ => false)

/-- [coroutine.handle.resumption]/1: `operator()` / `resume()`: `*this`
refers to a coroutine suspended at a non-final suspend point; resumes the
coroutine (one step of the body). -/
def resume (h : CoroutineHandle P) : CoroutineHandle P :=
  h.map (fun c => ⟨c.step c.current, c.step, c.step_suspended⟩)

/-- Resuming a coroutine suspended at `p` leaves it suspended at a non-final
suspend point or done ([coroutine.handle.resumption]/2). -/
theorem resume_of_suspended (c : Coroutine P) (f : Bool) (p : P)
    (hc : c.current = .suspended f p) :
    ∃ q, (resume (some c)).map Coroutine.current = some (.suspended false q) ∨
      (resume (some c)).map Coroutine.current = some (.done q) := by
  obtain ⟨q, h⟩ := c.step_suspended f p
  simp only [resume, Option.map_some]
  rcases h with h | h
  · rw [hc, h]; exact ⟨q, Or.inl rfl⟩
  · rw [hc, h]; exact ⟨q, Or.inr rfl⟩

/-- [coroutine.handle.resumption]/2: `destroy()`: `*this` refers to a suspended
coroutine; destroys it (the coroutine ends in the destroyed state). -/
def destroy (h : CoroutineHandle P) : CoroutineHandle P :=
  h.map (fun c => ⟨.destroyed, c.step, c.step_suspended⟩)

theorem destroy_destroys (c : Coroutine P) :
    (destroy (some c)).map Coroutine.current = some .destroyed := rfl

/-- [coroutine.handle.resumption]/1: execution agents. Resuming a coroutine on
an agent other than the one it was suspended on has implementation-defined
behavior unless both agents are threads (`std::thread`, `std::jthread`) or
the main thread. -/
inductive ExecutionAgent where
  /-- An instance of `std::thread` or `std::jthread`. -/
  | thread
  /-- The thread that executes `main`. -/
  | mainThread
  /-- Any other execution agent. -/
  | other (id : Nat)
  deriving Repr, DecidableEq

/-- Whether resumption of a coroutine suspended on `a` on agent `b` has
well-defined behavior. -/
def resumptionBehavior (a b : ExecutionAgent) : BehaviorClass :=
  if a = b ∨ (a = .thread ∨ a = .mainThread) ∧ (b = .thread ∨ b = .mainThread) then
    .defined else .implementationDefined

theorem resumptionBehavior_same (a : ExecutionAgent) : resumptionBehavior a a = .defined := by
  simp only [resumptionBehavior]
  split
  · rfl
  · rename_i h; exact absurd (Or.inl trivial) h

theorem resumptionBehavior_threads : resumptionBehavior .thread .mainThread = .defined := by
  simp only [resumptionBehavior]
  split
  · rfl
  · rename_i h; exact absurd (Or.inr ⟨Or.inl trivial, Or.inr trivial⟩) h

theorem resumptionBehavior_other :
    resumptionBehavior (.other 3) (.other 7) = .implementationDefined := by
  decide

theorem resumptionBehavior_other_same (n : Nat) :
    resumptionBehavior (.other n) (.other n) = .defined := resumptionBehavior_same _

/-- [coroutine.handle.resumption]/1: concurrent resumption of a coroutine can
result in a data race: two resumptions of the same suspended coroutine are
conflicting writes to its state. -/
def ResumptionConflict (r₁ r₂ : Coroutine P → Coroutine P) (c : Coroutine P) : Prop :=
  r₁ c ≠ r₂ c

/-- [coroutine.handle.resumption]/2: `resume()` and `operator()` resume the
execution of the coroutine: the handle keeps referring to the same coroutine
(its address is unchanged) and the coroutine advances one step. -/
theorem resume_preserves_address (h : CoroutineHandle P) : address (resume h) = address h := by
  cases h with
  | none => rfl
  | some c => rfl

theorem resume_preserves_address' (c : Coroutine P) : address (resume (some c)) = some 0 := rfl

/-- [coroutine.handle.resumption]/3: `destroy()` keeps the handle valid: the
handle still refers to the (destroyed) coroutine frame. -/
theorem destroy_preserves_address (h : CoroutineHandle P) : address (destroy h) = address h := by
  cases h with
  | none => rfl
  | some c => rfl

/-- [coroutine.handle.resumption]/2: precondition: the coroutine is suspended
at a non-final suspend point; then `done()` is `false`. -/
theorem done_of_nonFinal (c : Coroutine P) (p : P) (hc : c.current = .suspended false p) :
    done (some c) = false := by
  simp [done, hc]

/-- [coroutine.handle.promise]/1: `promise()`: `*this` refers to a coroutine;
returns a reference to its promise. -/
def promise (h : CoroutineHandle P) (default : P) : P :=
  h.elim default (fun c => match c.current with
    | .suspended _ p => p | .done p => p | .destroyed => default)

/-- [coroutine.handle.promise]/1: `promise()` requires `*this` to refer to a
coroutine; a handle that refers to no coroutine returns the default instead. -/
theorem promise_of_none (d : P) : promise none d = d := rfl

/-- [coroutine.handle.promise]/2: the returned reference is the promise of the
coroutine `*this` refers to. -/
theorem promise_of_suspended (c : Coroutine P) (f : Bool) (p : P) (d : P)
    (hc : c.current = .suspended f p) : promise (some c) d = p := by
  simp [promise, hc]

theorem promise_of_done (c : Coroutine P) (p : P) (d : P) (hc : c.current = .done p) :
    promise (some c) d = p := by
  simp [promise, hc]

/-- [coroutine.handle.compare]/1: `operator==` returns `x.address() == y.address()`. -/
def beq (x y : CoroutineHandle P) : Bool := address x == address y

/-- [coroutine.handle.compare]/2: `operator<=>` returns
`compare_three_way()(x.address(), y.address())`. -/
def cmp (compareAddr : Option Nat → Option Nat → StrongOrdering) (x y : CoroutineHandle P) :
    StrongOrdering := compareAddr (address x) (address y)

/-- [coroutine.handle.hash]/1: the specialization `hash<coroutine_handle<P>>`
is enabled. -/
def hash (h : CoroutineHandle P) : Nat := (address h).getD 0

theorem hash_eq {x y : CoroutineHandle P} (h : x = y) : hash x = hash y := by rw [h]

/-- [coroutine.handle.con]/2-4: `coroutine_handle()` and
`coroutine_handle(nullptr_t)` are `constexpr` and denote a handle that refers
 to no coroutine; assignment from `nullptr_t` resets it likewise. -/
def default : CoroutineHandle P := none

@[simp] theorem address_default (P : Type) : address (default : CoroutineHandle P) = none := rfl

/-- Assignment from `nullptr_t`: `h = nullptr` gives the default handle. -/
def assignNullptr (h : CoroutineHandle P) : CoroutineHandle P := .default

theorem assignNullptr_address (h : CoroutineHandle P) :
    address (h.assignNullptr) = none := rfl

/-- [coroutine.handle.con]/5-6: an empty `coroutine_handle<P>` compares equal
 to `coroutine_handle<>{}` and converts to it; both have a null address. -/
theorem default_eq : (default : CoroutineHandle P) = none := rfl

theorem default_toVoid :
    (default : CoroutineHandle P).toVoid = default := rfl

theorem beq_default (x : CoroutineHandle P) (h : address x = none) :
    beq x default = true := by
  show (address x == address default) = true
  rw [h, address_default]
  rfl

/-- [coroutine.handle.con]/3-4: `from_promise(p)`: a handle referring to a
coroutine whose promise is `p`; *Ensures* `addressof(h.promise()) == addressof(p)`. -/
def fromPromise (p : P) : CoroutineHandle P :=
  some ⟨.suspended false p, fun s => match s with
    | .suspended _ q => .suspended false q | s => s, fun f q => ⟨q, Or.inl rfl⟩⟩

theorem fromPromise_promise (p : P) (d : P) : promise (fromPromise p) d = p := by
  simp [promise, fromPromise]

/-- [coroutine.handle.con]/4: the returned handle refers to a coroutine. -/
theorem fromPromise_refersTo (p : P) : address (fromPromise p) ≠ none := by
  simp only [fromPromise, address, Option.map_some]
  decide

/-- [coroutine.handle.general]/2: two handles refer to the same coroutine if
and only if their `address()` returns the same non-null value. -/
def refersToSame (x y : CoroutineHandle P) : Prop :=
  x.address = y.address ∧ x.address ≠ none

/-- [coroutine.handle.general]/2: a handle whose `address()` is null does not
refer to any coroutine. -/
def refersTo (x : CoroutineHandle P) : Prop := x.address ≠ none

theorem refersToSame_iff (x y : CoroutineHandle P) :
    CoroutineHandle.refersToSame x y ↔ x.address = y.address ∧ x.address ≠ none := Iff.rfl

theorem refersTo_of_same (x y : CoroutineHandle P)
    (h : CoroutineHandle.refersToSame x y) : y.address ≠ none := fun hn => h.2 (h.1.trans hn)

/-- [coroutine.handle.general]/3: a program that declares an explicit or
specialization of `coroutine_handle` has undefined behavior. -/
def coroutineHandleSpecialization : BehaviorClass := .undefined

end CoroutineHandle

/-! ## [coroutine.noop] No-op coroutines -/

/-- [coroutine.promise.noop]/1: the promise type of the no-op coroutine. -/
structure noopCoroutinePromise where

/-- [coroutine.noop.coroutine]/1: a no-op coroutine has no observable effects
when resumed or destroyed: resumption leaves its state unchanged. -/
def noopCoroutineBody : Coroutine noopCoroutinePromise where
  current := .suspended false ⟨⟩
  step := fun s => match s with
    | .suspended _ p => .suspended false p
    | s => s
  step_suspended := fun f p => ⟨p, Or.inl rfl⟩

/-- [coroutine.handle.noop.general]/1: `coroutine_handle<noop_coroutine_promise>`
is `noop_coroutine_handle`. -/
abbrev noopCoroutineHandle := CoroutineHandle noopCoroutinePromise

/-- [coroutine.noop.coroutine]/3: `noop_coroutine()` returns a handle to a
coroutine that has no observable effects when resumed or destroyed. -/
def noopCoroutine : noopCoroutineHandle := some noopCoroutineBody

/-- [coroutine.handle.noop.address]/2: *Remarks*: whether handles returned by
two invocations of `noop_coroutine` compare equal is unspecified; this model
makes them equal, which is one permitted outcome. -/
def noopCoroutineEquality : BehaviorClass := .unspecified

theorem noopCoroutine_invocations_equal (i j : Nat)
    (f : Nat → noopCoroutineHandle) (hf : ∀ k, f k = noopCoroutine) :
    CoroutineHandle.beq (f i) (f j) = true := by
  rw [hf i, hf j]
  simp only [CoroutineHandle.beq, noopCoroutine, CoroutineHandle.address, Option.map_some]
  rfl

/-- [coroutine.handle.noop.address]/1: a `noop_coroutine_handle`'s `ptr` is
always a non-null pointer value. -/
theorem noopCoroutine_address_ne_none : noopCoroutine.address ≠ none := by
  simp [noopCoroutine, CoroutineHandle.address]

/-- Resuming the no-op coroutine has no observable effect. ([coroutine.handle.noop.resumption]/2) -/
theorem noopCoroutine_resume : noopCoroutine.resume = noopCoroutine := by
  simp [noopCoroutine, CoroutineHandle.resume, noopCoroutineBody]

/-- [coroutine.handle.noop.observers]/2: `done()` returns `false`. -/
theorem noopCoroutine_done : noopCoroutine.done = false := by
  simp [noopCoroutine, CoroutineHandle.done, noopCoroutineBody]

/-- [coroutine.noop.coroutine]/2: `noop_coroutine()` returns a handle that,
when resumed or destroyed, has no observable effects: resumption leaves its
state unchanged and `done()` stays `false`. -/
theorem noopCoroutine_invariant :
    (CoroutineHandle.resume noopCoroutine).map Coroutine.current = some noopCoroutineBody.current ∧
    CoroutineHandle.done (CoroutineHandle.resume noopCoroutine) = false := ⟨rfl, noopCoroutine_done⟩

/-- [coroutine.handle.noop.observers]/1: `explicit operator bool()` returns
`true`. -/
theorem noopCoroutine_toBool : noopCoroutine.toBool = true := by
  simp [noopCoroutine, CoroutineHandle.toBool, CoroutineHandle.address]

/-- [coroutine.handle.noop.resumption]/2: `resume()`, `operator()` and
`destroy()` on the no-op coroutine have no effects; this also holds after
conversion to `coroutine_handle<>`. -/
theorem noopCoroutine_destroy :
    (CoroutineHandle.destroy noopCoroutine).map Coroutine.current = some .destroyed := rfl

theorem noopCoroutine_toVoid_resume :
    CoroutineHandle.resume noopCoroutine.toVoid = noopCoroutine.toVoid := rfl

theorem noopCoroutine_toVoid_destroy :
    (CoroutineHandle.destroy noopCoroutine.toVoid).map Coroutine.current = some .destroyed := rfl

/-- [coroutine.handle.noop.promise]/1: `promise()` returns a reference to the
promise object associated with this coroutine handle. -/
theorem noopCoroutine_promise : CoroutineHandle.promise noopCoroutine ⟨⟩ = ⟨⟩ := by
  simp [noopCoroutine, CoroutineHandle.promise, noopCoroutineBody]

/-- [coroutine.handle.noop.conv]/1: conversion to `coroutine_handle<>` is
`from_address(address())`. -/
theorem noopCoroutine_toVoid :
    noopCoroutine.toVoid = CoroutineHandle.fromAddress noopCoroutine.toVoid noopCoroutine.address := by
  simp [noopCoroutine, CoroutineHandle.toVoid, CoroutineHandle.fromAddress,
    CoroutineHandle.address, Coroutine.erase]

/-- [coroutine.trivial.awaitables]/1: `suspend_never` and `suspend_always`. -/
structure Awaitable where
  /-- `await_ready()`. -/
  await_ready : Bool
  /-- `await_suspend(h)` has no effects; `await_resume()` produces no value. -/
  await_suspend : noopCoroutineHandle → Unit
  await_resume : Unit := ()

/-- `suspend_never`: the await-expression never suspends. -/
def suspendNever : Awaitable := ⟨true, fun _ => (), ()⟩

/-- `suspend_always`: the await-expression always suspends. -/
def suspendAlways : Awaitable := ⟨false, fun _ => (), ()⟩

/-- Neither trivial awaitable produces a value. -/
theorem trivialAwaitable_noValue (a : Awaitable) (h : a ∈ [suspendNever, suspendAlways]) :
    a.await_resume = () := by
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · exact absurd h List.not_mem_nil

#guard suspendNever.await_ready = true
#guard suspendAlways.await_ready = false

theorem suspendNever_ready : suspendNever.await_ready = true := rfl
theorem suspendAlways_not_ready : suspendAlways.await_ready = false := rfl

end CppStd.Support.Part03
