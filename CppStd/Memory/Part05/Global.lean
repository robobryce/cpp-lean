import CppStd.Memory.Part05.MemoryResource

/-!
# [mem.res.global]: access to program-wide `memory_resource` objects

The two static-duration resources and the default memory resource pointer are
program-wide state. Their behaviour through the `memory_resource` interface is
specified over the world's operations `ResourceOps W`; `::operator new` and
`::operator delete` ([new.delete]) are parameters.
-/

namespace CppStd.Memory.Part05

variable {W : Type}

/-- A memory resource object at address `p` that answers `is_equal(r)` with
`&r == p` ([mem.res.global]/1-2). -/
def AnswersOnlyForItself (ops : ResourceOps W) (p : Nat) : Prop :=
  ∀ w r, ops.isEqual p r w = decide (r == p)

/-- [mem.res.global]/1: `new_delete_resource()` returns a pointer to a
static-duration object of a type derived from `memory_resource` that can serve
as a resource for allocating memory using `::operator new` and
`::operator delete`; the same value is returned every time. -/
structure NewDeleteResource (ops : ResourceOps W) (p : Nat)
    (globalNew : Nat → Nat → W → Throws (Block × W)) (globalDelete : Nat → Nat → Nat → W → W)
    : Prop where
  /-- Allocation goes through `::operator new(size, align)`. -/
  allocates : ∀ bytes alignment w, ops.allocate p bytes alignment w = globalNew bytes alignment w
  /-- Deallocation goes through `::operator delete(p, size, align)`. -/
  deallocates : ∀ q bytes alignment w,
      ops.deallocate p q bytes alignment w = globalDelete q bytes alignment w
  /-- `p->is_equal(r)` returns `&r == p`. -/
  is_equal : AnswersOnlyForItself ops p

/-- [mem.res.global]/2: `null_memory_resource()` returns a pointer to a
static-duration object of a type derived from `memory_resource` for which
`allocate()` always throws `bad_alloc` and `deallocate()` has no effect; the
same value is returned every time. -/
structure NullMemoryResource (ops : ResourceOps W) (p : Nat) : Prop where
  /-- `allocate()` always throws `std::bad_alloc`. -/
  allocates : ∀ bytes alignment w, ops.allocate p bytes alignment w = Except.error .badAlloc
  /-- `deallocate()` has no effect. -/
  deallocates : ∀ q bytes alignment w, ops.deallocate p q bytes alignment w = w
  /-- `p->is_equal(r)` returns `&r == p`. -/
  is_equal : AnswersOnlyForItself ops p

/-- [mem.res.global]/2: the two functions return the same value every time,
so they are constant functions of the program state. -/
def newDeleteResource (p : Nat) : W → Nat := fun _ => p
/-- See `newDeleteResource`. -/
def nullMemoryResource (p : Nat) : W → Nat := fun _ => p

/-- [mem.res.global]/3: the program-wide *default memory resource pointer*,
whose initial value is the return value of `new_delete_resource()`. -/
structure DefaultResourceState where
  /-- Address of the `new_delete_resource()` object. -/
  newDelete : Nat
  /-- Current value of the default memory resource pointer. -/
  default : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [mem.res.global]/3: the default memory resource pointer at program start. -/
def DefaultResourceState.initial (newDelete : Nat) : DefaultResourceState :=
  ⟨newDelete, newDelete⟩

/-- [mem.res.global]/4: `set_default_resource(r)`: if `r` is non-null, sets
the default memory resource pointer to `r`, otherwise sets it to
`new_delete_resource()`; returns the previous value. -/
def DefaultResourceState.set (d : DefaultResourceState) (r : Nat) : Nat × DefaultResourceState :=
  (d.default, { d with default := if r = null then d.newDelete else r })

/-- [mem.res.global]/6: `get_default_resource()` returns the current value of
the default memory resource pointer. -/
def DefaultResourceState.get (d : DefaultResourceState) : Nat := d.default

/-- [mem.res.global]/4-5: `set_default_resource` returns the previous value. -/
theorem DefaultResourceState.set_returns_previous (d : DefaultResourceState) (r : Nat) :
    (d.set r).1 = d.default := rfl

/-- [mem.res.global]/4: after `set_default_resource(r)` with non-null `r`,
`get_default_resource()` returns `r`. -/
theorem DefaultResourceState.set_get (d : DefaultResourceState) {r : Nat} (h : r ≠ null) :
    (d.set r).2.get = r := by
  unfold DefaultResourceState.set DefaultResourceState.get
  simp [h]

/-- [mem.res.global]/4: after `set_default_resource(nullptr)`,
`get_default_resource()` returns `new_delete_resource()`. -/
theorem DefaultResourceState.set_null_get (d : DefaultResourceState) :
    (d.set null).2.get = d.newDelete := by
  unfold DefaultResourceState.set DefaultResourceState.get
  simp

/-- [mem.res.global]/3: the initial default memory resource pointer is the
`new_delete_resource()` object. -/
theorem DefaultResourceState.initial_get (newDelete : Nat) :
    (DefaultResourceState.initial newDelete).get = newDelete := rfl

/-! ## Thread safety ([mem.res.global]/5) -/

/-- A call to one of the two functions accessing the default memory resource
pointer. -/
inductive GlobalCall where
  /-- `set_default_resource(r)`. -/
  | set (r : Nat)
  /-- `get_default_resource()`. -/
  | get
  deriving Repr, DecidableEq, Inhabited

/-- The value of the default memory resource pointer after a sequence of
calls, in order. -/
def DefaultResourceState.run (d : DefaultResourceState) : List GlobalCall → DefaultResourceState
  | [] => d
  | .set r :: rest => (d.set r).2.run rest
  | .get :: rest => d.run rest

/-- The results returned by the `get` calls of a sequential list of calls. -/
def DefaultResourceState.annotate (d : DefaultResourceState) :
    List GlobalCall → List (GlobalCall × Option Nat)
  | [] => []
  | .set r :: rest => (.set r, none) :: (d.set r).2.annotate rest
  | .get :: rest => (.get, some d.get) :: d.annotate rest

/-- A sequential list of calls with recorded results agrees with the
specification of [mem.res.global]/4, /6 if every `get` returned the value of
the pointer produced by the preceding `set`s. -/
def DefaultCallsAgree (d : DefaultResourceState) : List (GlobalCall × Option Nat) → Prop
  | [] => True
  | (.set r, _) :: rest => DefaultCallsAgree (d.set r).2 rest
  | (.get, some v) :: _rest => v = d.get ∧ DefaultCallsAgree d _rest
  | (.get, none) :: _rest => False

/-- [mem.res.global]/5: calls to `set_default_resource` and
`get_default_resource` shall not incur a data race ([intro.races]) and a call
to `set_default_resource` synchronizes with subsequent calls. Modelled as a
linearizability requirement: there is a sequential order of the recorded calls
(a permutation of the concurrent history) that agrees with the specification. -/
def DefaultPointerThreadSafety (d : DefaultResourceState)
    (history : List (GlobalCall × Option Nat)) : Prop :=
  ∃ order, order.Perm history ∧ DefaultCallsAgree d order

/-- The annotated sequential run of a list of calls agrees with the
specification. -/
theorem DefaultResourceState.annotate_agrees (d : DefaultResourceState)
    (history : List GlobalCall) : DefaultCallsAgree d (d.annotate history) := by
  induction history generalizing d with
  | nil => exact True.intro
  | cons call rest ih =>
    cases call with
    | set r => exact ih _
    | get =>
      exact ⟨rfl, ih _⟩

/-- [mem.res.global]/5: a sequential history, executed in program order,
satisfies the thread-safety requirement. -/
theorem DefaultResourceState.threadSafety_sequential (d : DefaultResourceState)
    (history : List GlobalCall) : DefaultPointerThreadSafety d (d.annotate history) :=
  ⟨d.annotate history, List.Perm.refl _, d.annotate_agrees history⟩

end CppStd.Memory.Part05
