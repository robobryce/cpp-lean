import CppStd.Threads.Part04.MemoryOrder
import CppStd.Threads.Part04.Exec
import CppStd.Threads.Part04.Flag
import CppStd.Threads.Part04.FlagSync
import CppStd.Threads.Part04.FlagClass
import CppStd.Threads.Part04.Fences
import CppStd.Threads.Part04.Stdatomic

/-!
# Unit threads-04: [atomics.flag], [atomics.fences], [stdatomic.h.syn]

This module collects the formalization of `threads.tex` lines 7041–7498 of the
C++ working draft.

* `CppStd.Threads.Part04.MemoryOrder` — `std::memory_order` ([atomics.order]).
* `CppStd.Threads.Part04.Exec` — the execution model used by the fence rules:
  actions, evaluations, sequenced before, modification order, release
  sequences, *synchronizes with* ([atomics.fences]/2–4) and *happens before*.
* `CppStd.Threads.Part04.Flag` — the operations of `atomic_flag` as state
  transitions with their *Effects*, *Returns*, *Preconditions* and undefined
  behaviour ([atomics.flag]/5–16).
* `CppStd.Threads.Part04.FlagSync` — waiting and notifying operations
  ([atomics.flag]/17–27) and the eligibility rule of [atomics.wait]/5.
* `CppStd.Threads.Part04.FlagClass` — the class synopsis, the lock-free rule
  ([atomics.flag]/3), the standard-layout and trivial-destructor rule (/4)
  and `ATOMIC_FLAG_INIT` (/28).
* `CppStd.Threads.Part04.Fences` — `atomic_thread_fence` and
  `atomic_signal_fence` ([atomics.fences]) and the fence rules they take part in.
* `CppStd.Threads.Part04.Stdatomic` — the synopsis of `<stdatomic.h>` and the
  rules about its declarations ([stdatomic.h.syn]).
-/

set_option linter.unusedSectionVars false

namespace CppStd.Threads.Part04

/-! ## [atomics.flag]: the class as a whole -/

/-- Everything [atomics.flag] requires of `atomic_flag` beyond the individual
operation specifications: there is an implementation that satisfies every
specification, is lock-free (every operation, `wait` included) and
address-free (/3); the class is a standard-layout struct with a trivial
destructor for the member types given (/4); the synopsis has sixteen members
of which three are deleted (/1); and `ATOMIC_FLAG_INIT` initializes the flag
to the clear state, statically for a static-duration object (/28). -/
structure FlagClassConformance (members : List ClassInfo) (init : FlagInit) : Prop where
  /-- [atomics.flag]/3: an implementation that satisfies the specifications
  and is lock-free and address-free exists. -/
  implementation : ∃ I : FlagImplementation, SatisfiesSpec I ∧ AllOpsLockFree I ∧ AddressFree I
  /-- [atomics.flag]/4: `atomic_flag` is a standard-layout struct. -/
  standardLayout : IsStandardLayoutStruct (atomicFlagClass members)
  /-- [atomics.flag]/4: `atomic_flag` has a trivial destructor. -/
  trivialDestructor : TrivialDtor (atomicFlagClass members)
  /-- [atomics.flag]/1: the synopsis has sixteen members. -/
  synopsisLength : atomicFlagSynopsis.length = 16
  /-- [atomics.flag]/1: the copy constructor and the copy assignment
  operators are deleted. -/
  synopsisDeleted : (atomicFlagSynopsis.filter (·.deleted)).map (·.name) =
    ["atomic_flag", "operator=", "operator="]
  /-- [atomics.flag]/28: `ATOMIC_FLAG_INIT` initializes the flag to the clear
  state, statically for a static-duration object. -/
  initSpec : ATOMIC_FLAG_INIT_spec init

/-- The requirements of [atomics.flag] are consistent: for member types that
are standard-layout and trivially destructible there is a flag class and an
initialization that meet every requirement of the subclause. -/
theorem flagClassConformance_exists (members : List ClassInfo)
    (hsl : ∀ m ∈ members, StandardLayout m) (ha : Access.allSame members)
    (htd : ∀ m ∈ members, TrivialDtor m) (init : FlagInit) (hi : init.state = .clear) :
    FlagClassConformance members { init with isStatic := true } :=
  ⟨exists_lock_free_address_free_implementation,
   atomicFlagClass_standardLayout members hsl ha,
   atomicFlagClass_trivialDtor members htd,
   atomicFlagSynopsis_length,
   atomicFlagSynopsis_deleted_names,
   ⟨by rw [hi], fun _ => rfl⟩⟩

/-- In particular, a flag class with no non-static data members (all state
held by the implementation) satisfies every requirement. -/
theorem flagClassConformance_no_members (init : FlagInit) (hi : init.state = .clear) :
    FlagClassConformance [] { init with isStatic := true } :=
  flagClassConformance_exists [] (by simp) (by simp [Access.allSame]) (by simp) init hi

/-! ## [atomics.fences]: the two functions -/

/-- The fences of the library ([atomics.fences]/5, /7): both functions are
`extern "C"`, `noexcept` and `constexpr`, and each performs a fence whose
effect depends only on its `memory_order` argument. -/
structure FenceFunction where
  /-- The fence action the function performs for a given order. -/
  action : MemoryOrder → Action
  /-- The function is declared `extern "C"`. -/
  linkage : Linkage
  /-- The function is `noexcept`. -/
  isNoexcept : Bool

/-- The effect of the fence is determined by the order ([atomics.fences]/6, /8). -/
def FenceFunction.effect (f : FenceFunction) (order : MemoryOrder) : FenceEffect :=
  (f.action order).fenceEffect?.getD .none

/-- [atomics.fences]/6: the effect of `atomic_thread_fence(order)` is the
effect named by `order`; it is an acquire fence exactly when `order`
performs an acquire operation and a release fence exactly when `order`
performs a release operation. -/
def ThreadFenceSpec (f : FenceFunction) : Prop :=
  f.linkage = .external ∧ f.isNoexcept = true ∧
    (∀ order, (f.action order).isFence = true ∧ (f.action order).isSignalFence = false ∧
      (f.action order).isAcquireFence = order.performsAcquire ∧
      (f.action order).isReleaseFence = order.performsRelease ∧
      ((f.action order).isSeqCstOp = true ↔ order = .seq_cst))

/-- [atomics.fences]/8: `atomic_signal_fence(order)` has the same effect as
`atomic_thread_fence(order)` except that the resulting ordering constraints
are established only between a thread and a signal handler executed in the
same thread: its fences are signal fences, and the synchronizes-with edges
through them are edges through the equivalent thread fences. -/
def SignalFenceSpec (f g : FenceFunction) : Prop :=
  f.linkage = .external ∧ f.isNoexcept = true ∧
    (∀ order, (f.action order).isFence = true ∧ (f.action order).isSignalFence = true ∧
      (f.action order).fenceEffect? = (g.action order).fenceEffect?)

/-- The function `atomic_thread_fence` meets the specification of
[atomics.fences]/5–6. -/
theorem atomic_thread_fence_spec : ThreadFenceSpec
    { action := atomic_thread_fence, linkage := atomic_thread_fence_linkage, isNoexcept := atomic_thread_fence_isNoexcept } := by
  refine ⟨rfl, rfl, fun order => ⟨atomic_thread_fence_isFence order, ?_, atomic_thread_fence_isAcquireFence order,
    atomic_thread_fence_isReleaseFence order, ?_⟩⟩
  · simp [atomic_thread_fence, Action.isSignalFence]
  · exact atomic_thread_fence_isSeqCst_iff order

/-- The functions `atomic_signal_fence` and `atomic_thread_fence` meet the
specification of [atomics.fences]/7–8. -/
theorem atomic_signal_fence_spec : SignalFenceSpec
    { action := atomic_signal_fence, linkage := atomic_signal_fence_linkage, isNoexcept := atomic_signal_fence_isNoexcept }
    { action := atomic_thread_fence, linkage := atomic_thread_fence_linkage, isNoexcept := atomic_thread_fence_isNoexcept } := by
  refine ⟨rfl, rfl, fun order => ⟨?_, ?_, atomic_signal_fence_effect order⟩⟩
  · simp [atomic_signal_fence, Action.isFence]
  · simp [atomic_signal_fence, Action.isSignalFence]

/-! ## [stdatomic.h.syn]: the header as a whole -/

/-- [stdatomic.h.syn]/3: for a typedef-name that the implementation does not
declare in `<atomic>`, the corresponding using-declaration is not provided
by `<stdatomic.h>`. -/
theorem undeclared_intN_not_provided (I : StdatomicImplementation) :
    ∀ n ∈ intNNames.filter (fun n => !I.declaresTypedef n),
      .usingDecl n ∉ stdatomicDeclarations I := by
  intro n hn hmem
  have h₁ := List.mem_filter.mp hn
  have h₂ := List.mem_filter.mp hmem
  simp only [headerDeclares, h₁.1, ite_true] at h₂
  rw [h₂.2] at h₁
  rw [Bool.not_eq_true'] at h₁
  exact Bool.noConfusion h₁.2

/-- [stdatomic.h.syn]/3: for a typedef-name that the implementation declares
in `<atomic>`, the corresponding using-declaration is provided. -/
theorem declared_intN_provided (I : StdatomicImplementation) {n : String}
    (hn : n ∈ intNNames) (hd : I.declaresTypedef n = true) :
    .usingDecl n ∈ stdatomicDeclarations I :=
  List.mem_filter.mpr ⟨intNNames_memSynopsis n hn, by simp [headerDeclares, hn, hd]⟩

end CppStd.Threads.Part04
