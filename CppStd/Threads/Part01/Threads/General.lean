import CppStd.Threads.Part01.StopToken.Intro

/-!
# [thread.threads] Threads: general, header synopsis, class `thread` general
-/

namespace CppStd.Threads.Part01

/-! ## [thread.threads.general]/1 -/

/-! ## [thread.syn] Header `<thread>` synopsis -/

/-- [thread.syn]: header `<thread>` includes `<compare>` and declares
`std::thread`, `std::swap(thread&, thread&)`, `std::jthread` and the
namespace `std::this_thread`. -/
def threadSynopsis : List SynopsisEntry :=
  [⟨.class_, "thread", "thread.thread.class"⟩,
   ⟨.variable, "swap(thread&, thread&)", "thread.thread.algorithm"⟩,
   ⟨.class_, "jthread", "thread.jthread.class"⟩,
   ⟨.variable, "this_thread::get_id", "thread.thread.this"⟩,
   ⟨.variable, "this_thread::yield", "thread.thread.this"⟩,
   ⟨.variable, "this_thread::sleep_until", "thread.thread.this"⟩,
   ⟨.variable, "this_thread::sleep_for", "thread.thread.this"⟩]

#guard threadSynopsis.map SynopsisEntry.name ==
  ["thread", "swap(thread&, thread&)", "jthread", "this_thread::get_id", "this_thread::yield",
   "this_thread::sleep_until", "this_thread::sleep_for"]

/-! ## [thread.thread.class.general]/1: threads of execution -/

/-- [thread.thread.id]/1: an object of type `thread::id` provides a unique
identifier for each thread of execution and a single distinct value for all
`thread` objects that do not represent a thread of execution. -/
inductive ThreadId where
  /-- The default-constructed value: represents no thread of execution. -/
  | none
  /-- The identifier of the thread of execution number `n`. -/
  | thread (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [thread.thread.class.general]/1: a `thread` object represents at most one
thread of execution, given by its `thread::id`. -/
structure Thread where
  /-- The thread of execution represented by the object, if any. -/
  id : ThreadId
  deriving Repr, DecidableEq

/-- The default constructed state ([thread.thread.constr]/1): represents no
thread. -/
instance : Inhabited Thread := ⟨⟨.none⟩⟩

/-- [thread.thread.class.general]/1: a `thread` object represents a thread of
execution when its id is not the default one. -/
def Thread.represents (t : Thread) (n : Nat) : Prop := t.id = .thread n

/-- [thread.thread.class.general]/1: a `thread` object does not represent a
thread of execution after default construction, after being moved from, or
after a successful call to `detach` or `join`. -/
def Thread.representsNone (t : Thread) : Prop := t.id = ThreadId.none

/-- [thread.thread.class.general]/1: the program state is a family of `thread`
objects indexed by their address. -/
abbrev ThreadHeap := Nat → Thread

/-- [thread.thread.class.general]/1: no two `thread` objects simultaneously
represent the same thread of execution. -/
def UniqueRepresentation (h : ThreadHeap) : Prop :=
  ∀ i j n, h i = ⟨.thread n⟩ → h j = ⟨.thread n⟩ → i = j

/-- [thread.thread.class.general]/1: a thread of execution is *detached* when
no `thread` object represents that thread. -/
def IsDetached (h : ThreadHeap) (n : Nat) : Prop :=
  ∀ i, h i ≠ ⟨.thread n⟩

/-- [thread.thread.class.general]/1: a `thread` object that does not represent
a thread of execution is in the default constructed state
([thread.thread.constr]/1-2). -/
def Thread.isDefault (t : Thread) : Bool := t.id == ThreadId.none

theorem Thread.isDefault_iff (t : Thread) : t.isDefault = true ↔ t = default := by
  cases t with
  | mk id =>
    cases id with
    | none => exact ⟨fun _ => rfl, fun _ => by simp [Thread.isDefault]⟩
    | thread n =>
      rw [Thread.isDefault]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd h (by cases h)

/-! ## [thread.thread.class.general]/2: synopsis -/

/-- [thread.thread.class.general]/2: the members of class `thread`. -/
def threadClassSynopsis : List SynopsisEntry :=
  [⟨.class_, "thread::id", "thread.thread.id"⟩,
   ⟨.classTemplate, "thread::name_hint", "thread.attributes.hint"⟩,
   ⟨.class_, "thread::stack_size_hint", "thread.attributes.size"⟩,
   ⟨.alias, "thread::native_handle_type", "thread.req.native"⟩,
   ⟨.variable, "thread()", "thread.thread.constr"⟩,
   ⟨.variable, "thread(Args&&...)", "thread.thread.constr"⟩,
   ⟨.variable, "~thread()", "thread.thread.destr"⟩,
   ⟨.variable, "thread(thread&&)", "thread.thread.constr"⟩,
   ⟨.variable, "operator=(thread&&)", "thread.thread.assign"⟩,
   ⟨.variable, "swap(thread&)", "thread.thread.member"⟩,
   ⟨.variable, "joinable()", "thread.thread.member"⟩,
   ⟨.variable, "join()", "thread.thread.member"⟩,
   ⟨.variable, "detach()", "thread.thread.member"⟩,
   ⟨.variable, "get_id()", "thread.thread.member"⟩,
   ⟨.variable, "native_handle()", "thread.req.native"⟩,
   ⟨.variable, "hardware_concurrency()", "thread.thread.static"⟩]

#guard threadClassSynopsis.length == 16

end CppStd.Threads.Part01
