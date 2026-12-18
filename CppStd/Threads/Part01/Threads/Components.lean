import CppStd.Threads.Part01.Threads.Thread

/-!
# [thread.threads.general] Components to create and manage threads
-/

namespace CppStd.Threads.Part01

/-! ## [thread.threads.general]/1: the components and their roles -/

/-- [thread.threads.general]/1: the role of a component described by
[thread.threads]: it is used to *create* threads of execution, or to *manage*
them (act on or observe an existing thread of execution, a `thread` object, or
the calling thread). -/
inductive ComponentRole where
  /-- Starts a new thread of execution. -/
  | creates
  /-- Acts on or observes existing threads of execution. -/
  | manages
  deriving Repr, DecidableEq, Inhabited

/-- [thread.threads.general]/1: a component described by [thread.threads],
given by its declaration in the header synopsis [thread.syn] or the class
synopsis [thread.thread.class.general]/2. -/
structure ThreadsComponent where
  /-- The declaration. -/
  entry : SynopsisEntry
  /-- Whether the component creates or manages threads. -/
  role : ComponentRole
  deriving Repr, DecidableEq, Inhabited

/-- [thread.threads.general]/1: the components described by [thread.threads]
that can be used to create and manage threads. -/
def threadComponents : List ThreadsComponent :=
  [⟨⟨.class_, "thread", "thread.thread.class"⟩, .creates⟩,
   ⟨⟨.class_, "thread::id", "thread.thread.id"⟩, .manages⟩,
   ⟨⟨.classTemplate, "thread::name_hint", "thread.attributes.hint"⟩, .manages⟩,
   ⟨⟨.class_, "thread::stack_size_hint", "thread.attributes.size"⟩, .manages⟩,
   ⟨⟨.alias, "thread::native_handle_type", "thread.req.native"⟩, .manages⟩,
   ⟨⟨.variable, "thread()", "thread.thread.constr"⟩, .manages⟩,
   ⟨⟨.variable, "thread(thread&&)", "thread.thread.constr"⟩, .manages⟩,
   ⟨⟨.variable, "~thread()", "thread.thread.destr"⟩, .manages⟩,
   ⟨⟨.variable, "operator=(thread&&)", "thread.thread.assign"⟩, .manages⟩,
   ⟨⟨.variable, "swap(thread&)", "thread.thread.member"⟩, .manages⟩,
   ⟨⟨.variable, "joinable()", "thread.thread.member"⟩, .manages⟩,
   ⟨⟨.variable, "join()", "thread.thread.member"⟩, .manages⟩,
   ⟨⟨.variable, "detach()", "thread.thread.member"⟩, .manages⟩,
   ⟨⟨.variable, "get_id()", "thread.thread.member"⟩, .manages⟩,
   ⟨⟨.variable, "native_handle()", "thread.req.native"⟩, .manages⟩,
   ⟨⟨.variable, "hardware_concurrency()", "thread.thread.static"⟩, .manages⟩,
   ⟨⟨.variable, "thread(Args&&...)", "thread.thread.constr"⟩, .creates⟩,
   ⟨⟨.variable, "swap(thread&, thread&)", "thread.thread.algorithm"⟩, .manages⟩,
   ⟨⟨.class_, "jthread", "thread.jthread.class"⟩, .creates⟩,
   ⟨⟨.variable, "jthread(Args&&...)", "thread.jthread.cons"⟩, .creates⟩,
   ⟨⟨.variable, "this_thread::get_id", "thread.thread.this"⟩, .manages⟩,
   ⟨⟨.variable, "this_thread::yield", "thread.thread.this"⟩, .manages⟩,
   ⟨⟨.variable, "this_thread::sleep_until", "thread.thread.this"⟩, .manages⟩,
   ⟨⟨.variable, "this_thread::sleep_for", "thread.thread.this"⟩, .manages⟩]

/-- [thread.threads.general]/1: every declaration of the header synopsis
[thread.syn] and every member of the class synopsis
[thread.thread.class.general]/2 is one of the described components. -/
theorem synopsis_entries_described : threadSynopsis.all (fun e => threadComponents.any (fun c => c.entry == e)) = true :=
  by decide

theorem threadClassSynopsis_described : threadClassSynopsis.all (fun e => threadComponents.any (fun c => c.entry == e)) = true :=
  by decide

/-- [thread.threads.general]/1: every declaration of the header synopsis
[thread.syn] is one of the described components. -/
theorem threadSynopsis_described (e : SynopsisEntry) (he : e ∈ threadSynopsis) :
    ∃ c, c ∈ threadComponents ∧ c.entry = e := by
  have hb := List.all_eq_true.mp synopsis_entries_described e he
  simp only [List.any_eq_true, beq_iff_eq] at hb
  obtain ⟨c, hc, hce⟩ := hb
  exact ⟨c, hc, hce⟩

/-- [thread.threads.general]/1: every member of the class synopsis
[thread.thread.class.general]/2 is one of the described components. -/
theorem threadClassSynopsis_member_described (e : SynopsisEntry) (he : e ∈ threadClassSynopsis) :
    ∃ c, c ∈ threadComponents ∧ c.entry = e := by
  have hb := List.all_eq_true.mp threadClassSynopsis_described e he
  simp only [List.any_eq_true, beq_iff_eq] at hb
  obtain ⟨c, hc, hce⟩ := hb
  exact ⟨c, hc, hce⟩

/-- [thread.threads.general]/1: each described component either creates or
manages threads, and exactly the `thread` and `jthread` classes and their
thread-starting constructors create threads. -/
theorem threadComponents_creates (c : ThreadsComponent) (hc : c ∈ threadComponents)
    (hr : c.role = .creates) :
    c.entry.name = "thread" ∨ c.entry.name = "jthread" ∨
      c.entry.name = "thread(Args&&...)" ∨ c.entry.name = "jthread(Args&&...)" := by
  decide +revert

/-! ## Creating and managing, in terms of the `thread` model -/

/-- [thread.threads.general]/1: an operation on `thread` objects *creates* a
thread of execution when it can leave an object representing a thread that no
`thread` object represented before (the thread of execution is *detached*
before the operation, see [thread.thread.class.general]/1). -/
def StartsThread (op : ThreadHeap → Nat → ThreadHeap) : Prop :=
  ∃ h k n, op h k k = ⟨.thread n⟩ ∧ IsDetached h n

/-- [thread.threads.general]/1: an operation *manages* threads when it never
creates one: whichever thread an object represents after the operation was
already represented by some `thread` object before it. -/
def ManagesThreads (op : ThreadHeap → Nat → ThreadHeap) : Prop :=
  ∀ h k n, op h k k = ⟨.thread n⟩ → ∃ m, h m = ⟨.thread n⟩

theorem managesThreads_iff_not_starts (op : ThreadHeap → Nat → ThreadHeap) :
    ManagesThreads op ↔ ¬ StartsThread op := by
  constructor
  · intro hm ⟨h, k, n, hop, hdet⟩
    obtain ⟨m, hm'⟩ := hm h k n hop
    exact hdet m hm'
  · intro hstart h k n hop
    refine Classical.byContradiction fun hcon => ?_
    exact hstart ⟨h, k, n, hop, fun i hi => hcon ⟨i, hi⟩⟩

/-- [thread.thread.constr]/6-8: the thread-starting constructor as an operation
on the heap: at every heap `h` it starts the thread described by `s h` at the
address of the object under construction. -/
def Thread.startOp (s : (h : ThreadHeap) → ThreadStart h) (h : ThreadHeap) (k : Nat) : ThreadHeap :=
  Thread.startCtorHeap h (s h) k

/-- [thread.thread.constr]/6-8, [thread.threads.general]/1: the thread-starting
constructor of `thread` creates a thread of execution. -/
theorem Thread.startOp_startsThread (s : (h : ThreadHeap) → ThreadStart h) :
    StartsThread (Thread.startOp s) := by
  have h : ThreadHeap := fun _ => default
  exact ⟨h, 0, (s h).newId, Thread.startCtorHeap_new h (s h) 0, (s h).fresh⟩

/-- [thread.thread.constr]/8, [thread.threads.general]/1: the move constructor
does not create a thread of execution; the new object represents the thread
`x` represented. -/
theorem Thread.moveCtorHeap_managesThreads (i : Nat) :
    ManagesThreads (fun h k => Thread.moveCtorHeap h i k) := by
  intro h k n hop
  simp only [Thread.moveCtorHeap] at hop
  exact ⟨i, hop⟩

/-- [thread.thread.member]/1, [thread.threads.general]/1: `swap` does not
create a thread of execution. -/
theorem Thread.swapHeap_managesThreads (i j : Nat) :
    ManagesThreads (fun h _ => Thread.swapHeap h i j) := by
  intro h k n hop
  simp only [Thread.swapHeap] at hop
  split at hop
  · exact ⟨j, hop⟩
  · split at hop
    · exact ⟨i, hop⟩
    · exact ⟨k, hop⟩

/-- [thread.thread.assign]/1, [thread.threads.general]/1: move assignment does
not create a thread of execution. -/
theorem Thread.moveAssignHeap_managesThreads (i j : Nat) :
    ManagesThreads (fun h _ => (Thread.moveAssignHeap h i j).1) := by
  intro h k n hop
  simp only [Thread.moveAssignHeap] at hop
  split at hop
  · exact ⟨k, hop⟩
  · simp only [] at hop
    split at hop
    · exact ⟨j, hop⟩
    · split at hop
      · exact absurd hop (by simp [Thread.default_def])
      · exact ⟨k, hop⟩

/-- [thread.threads.general]/1: the creating component creates threads and
the managing components of `thread` never do. -/
example (s : (h : ThreadHeap) → ThreadStart h) (i j : Nat) :
    StartsThread (Thread.startOp s) ∧
    ManagesThreads (fun h k => Thread.moveCtorHeap h i k) ∧
    ManagesThreads (fun h _ => Thread.swapHeap h i j) ∧
    ManagesThreads (fun h _ => (Thread.moveAssignHeap h i j).1) := by
  exact ⟨Thread.startOp_startsThread s, Thread.moveCtorHeap_managesThreads i,
    Thread.swapHeap_managesThreads i j, Thread.moveAssignHeap_managesThreads i j⟩

/-! ## [thread.threads.general]/1 note: one-to-one mapping to OS threads -/

/-- An operating system thread of the host platform ([thread.threads.general]/1
note). -/
structure OsThread where
  /-- The platform's identifier of the operating system thread. -/
  handle : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [thread.threads.general]/1 note: the implementation maps each thread of
execution (by its `thread::id`) to the operating system thread that runs it,
if the platform distinguishes them. -/
structure OsMapping where
  /-- The operating system thread running the thread of execution whose id
  is `x`, if any. -/
  osThread : ThreadId → Option OsThread

/-- [thread.threads.general]/1 note: the mapping is *one-to-one* when distinct
threads of execution run on distinct operating system threads. -/
def OsMapping.OneToOne (m : OsMapping) : Prop :=
  ∀ x y, (m.osThread x).isSome = true → (m.osThread y).isSome = true →
    m.osThread x = m.osThread y → x = y

/-- [thread.threads.general]/1 note: every thread of execution runs on an
operating system thread. -/
def OsMapping.Total (m : OsMapping) : Prop :=
  ∀ x, x ≠ ThreadId.none → (m.osThread x).isSome = true

/-- The identity mapping: thread of execution number `n` runs on operating
system thread `n`; non-representing ids map to nothing. -/
def identityOsMapping : OsThread × OsMapping := ⟨⟨0⟩, { osThread := fun
  | .thread n => some ⟨n⟩
  | .none => none }⟩

theorem identityOsMapping_oneToOne : identityOsMapping.2.OneToOne := by
  intro x y _ _ h
  cases x <;> cases y <;> simp [identityOsMapping] at h ⊢ <;> exact h

theorem identityOsMapping_total : identityOsMapping.2.Total := by
  intro x hx
  cases x with
  | none => exact absurd rfl hx
  | thread n => rfl

/-- [thread.threads.general]/1 note, [thread.thread.this]/1: the implementation
derives `this_thread::get_id()` from the calling operating system thread; the
id obtained for the operating system thread running a thread of execution is
that thread's `thread::id`. -/
def OsMapping.IdOf (m : OsMapping) : OsThread → ThreadId := fun o =>
  match m.osThread (.thread o.handle) with
  | some _ => .thread o.handle
  | none => .none

/-- [thread.threads.general]/1: with a one-to-one mapping, two `thread` objects
represent threads of execution running on the same operating system thread only
if they represent the same thread of execution. -/
theorem OsMapping.unique_of_oneToOne (m : OsMapping) (h1 : m.OneToOne) (ht : m.Total)
    (h : ThreadHeap) (i j n k : Nat) (_hi : h i = ⟨.thread n⟩) (_hj : h j = ⟨.thread k⟩)
    (ho : m.osThread (.thread n) = m.osThread (.thread k)) : n = k := by
  have hn := ht (.thread n) (ThreadId.thread_ne_none n)
  have hk := ht (.thread k) (ThreadId.thread_ne_none k)
  have heq := h1 (.thread n) (.thread k) hn hk ho
  simp only [ThreadId.thread.injEq] at heq
  exact heq

/-- [thread.threads.general]/1 note: the identity mapping is one-to-one and
total, and the id derived from an operating system thread running a thread of
execution is that thread's id (`this_thread::get_id()` round trip). -/
theorem identityOsMapping_getIdRoundTrip (n : Nat) :
    identityOsMapping.2.IdOf ⟨n⟩ = ThisThread.getId n := rfl

/-- [thread.threads.general]/1 note: on the identity mapping, the uniqueness
of `thread::id` ([thread.thread.id]/1) follows from the one-to-one mapping. -/
theorem identityOsMapping_unique (h : ThreadHeap) (i j n k : Nat) (hi : h i = ⟨.thread n⟩)
    (hj : h j = ⟨.thread k⟩) (ho : identityOsMapping.2.osThread (.thread n)
      = identityOsMapping.2.osThread (.thread k)) : n = k :=
  identityOsMapping.2.unique_of_oneToOne identityOsMapping_oneToOne identityOsMapping_total h i j n k
    hi hj ho

end CppStd.Threads.Part01
