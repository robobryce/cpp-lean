import CppStd.Threads.Part02.General
import CppStd.Threads.Part02.Order

/-!
# [atomics.wait] Waiting and notifying

Atomic waiting operations, atomic notifying operations, and the relation
"eligible to be unblocked".
-/

namespace CppStd.Threads.Part02

/-- [atomics.wait]/1: an *atomic waiting operation* on an atomic object `M`:
an atomic operation on `M` that may block until it is unblocked by an atomic
notifying operation on `M` (or spuriously), according to its function's
effects. -/
def AtomicModel.IsAtomicWaitingOperation (E : AtomicModel) (w : E.Op) : Prop :=
  E.isAtomic w ∧ E.mayBlock w ∧
    ∀ M, E.objOf w = some M → ∀ n, E.unblocks n w → E.objOf n = some M ∧ E.isAtomic n

/-- [atomics.wait]/1: an *atomic notifying operation* on an atomic object `M`:
an atomic operation on `M` whose call unblocks atomic waiting operations on
`M` that are eligible to be unblocked by it. -/
def AtomicModel.IsAtomicNotifyingOperation (E : AtomicModel) (n : E.Op) : Prop :=
  E.isAtomic n ∧ ∃ M, E.objOf n = some M ∧
    ∀ w, E.unblocks n w → E.IsAtomicWaitingOperation w ∧ E.objOf w = some M

/-- [atomics.wait]/4: a call to an atomic waiting operation `w` on `M` is
*eligible to be unblocked* by a call to an atomic notifying operation `n` on
`M` if there exist side effects `X` and `Y` on `M` such that `w` has blocked
after observing the result of `X`, `X` precedes `Y` in the modification order
of `M`, and `Y` happens before the call to `n`. -/
def AtomicModel.EligibleToBeUnblocked (E : AtomicModel) (n w : E.Op) : Prop :=
  ∃ M, E.objOf w = some M ∧ E.objOf n = some M ∧
    ∃ X Y, E.isSideEffect X ∧ E.isSideEffect Y ∧ E.objOf X = some M ∧ E.objOf Y = some M ∧
      E.blocksAfter w X ∧ E.modBefore M X Y ∧ E.happensBefore Y n

/-- Eligibility relates operations on the same atomic object. -/
theorem AtomicModel.EligibleToBeUnblocked_sameObj (E : AtomicModel) (n w : E.Op)
    (h : E.EligibleToBeUnblocked n w) : ∃ M, E.objOf w = some M ∧ E.objOf n = some M := by
  rcases h with ⟨M, hw, hn, _⟩
  exact ⟨M, hw, hn⟩

/-- The side effects `X` and `Y` of eligibility are distinct (the modification
order is irreflexive) and on the same object as the waiting operation. -/
theorem AtomicModel.EligibleToBeUnblocked_XY (E : AtomicModel) (n w : E.Op)
    (h : E.EligibleToBeUnblocked n w) :
    ∃ M X Y, E.objOf w = some M ∧ E.objOf X = some M ∧ E.objOf Y = some M ∧ X ≠ Y ∧
      E.blocksAfter w X ∧ E.happensBefore Y n := by
  rcases h with ⟨M, hw, _, X, Y, hsX, hsY, hX, hY, hb, hm, hh⟩
  refine ⟨M, X, Y, hw, hX, hY, ?_, hb, hh⟩
  intro e
  exact E.modBefore_irrefl M Y (e ▸ hm)

/-- [atomics.wait]/2 (note): the atomic waiting operations of the library. -/
def atomicWaitingOperations : List String :=
  ["atomic<T>::wait", "atomic_flag::wait", "atomic_wait", "atomic_wait_explicit",
   "atomic_flag_wait", "atomic_flag_wait_explicit", "atomic_ref<T>::wait"]

/-- [atomics.wait]/3 (note): the atomic notifying operations of the library. -/
def atomicNotifyingOperations : List String :=
  ["atomic<T>::notify_one", "atomic<T>::notify_all", "atomic_flag::notify_one",
   "atomic_flag::notify_all", "atomic_notify_one", "atomic_notify_all",
   "atomic_flag_notify_one", "atomic_flag_notify_all", "atomic_ref<T>::notify_one",
   "atomic_ref<T>::notify_all"]

#guard atomicWaitingOperations.length = 7
#guard atomicNotifyingOperations.length = 10

/-- Every non-member waiting operation of [atomics.wait]/2 is declared in the
synopsis with its `_explicit` variant ([atomics.syn]). -/
example : ["atomic_wait", "atomic_wait_explicit", "atomic_flag_wait",
    "atomic_flag_wait_explicit"].all (fun n => (synopsisOf n).length = 2) := by decide

/-- Every non-member notifying operation of [atomics.wait]/3 is declared in
the synopsis ([atomics.syn]). -/
example : ["atomic_notify_one", "atomic_notify_all", "atomic_flag_notify_one",
    "atomic_flag_notify_all"].all (fun n => (synopsisOf n).length = 2) := by decide

/-- The effect of `notify_one` ([atomics.ref.ops]): unblock at least one atomic
waiting operation on the object that is eligible to be unblocked by this call,
if any such operations exist. -/
def AtomicModel.NotifyOneEffect (E : AtomicModel) (n : E.Op) : Prop :=
  ∃ M, E.objOf n = some M ∧
    ((∀ w, E.objOf w = some M → ¬ E.EligibleToBeUnblocked n w) ∨
      ∃ w, E.objOf w = some M ∧ E.EligibleToBeUnblocked n w ∧ E.unblocks n w)

/-- The effect of `notify_all` ([atomics.ref.ops]): unblock all atomic waiting
operations on the object that are eligible to be unblocked by this call. -/
def AtomicModel.NotifyAllEffect (E : AtomicModel) (n : E.Op) : Prop :=
  ∃ M, E.objOf n = some M ∧
    ∀ w, E.objOf w = some M → E.EligibleToBeUnblocked n w → E.unblocks n w

/-- `notify_all` unblocks some eligible waiting operation whenever one exists. -/
theorem AtomicModel.NotifyAllEffect_includes_one (E : AtomicModel) (n : E.Op)
    (h : E.NotifyAllEffect n) : E.NotifyOneEffect n := by
  rcases h with ⟨M, hn, hall⟩
  refine ⟨M, hn, ?_⟩
  by_cases hex : ∃ w, E.objOf w = some M ∧ E.EligibleToBeUnblocked n w
  · rcases hex with ⟨w, hw, he⟩
    exact Or.inr ⟨w, hw, he, hall w hw he⟩
  · exact Or.inl (fun w hw he => hex ⟨w, hw, he⟩)

end CppStd.Threads.Part02
