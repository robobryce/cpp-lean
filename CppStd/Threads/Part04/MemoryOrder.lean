import CppStd.Core

/-!
# `std::memory_order` — local copy of [atomics.order]/1

The enumeration `memory_order` is specified in [atomics.order], which is not
part of this unit. Every operation on `atomic_flag` ([atomics.flag]), every
fence ([atomics.fences]) and the `using`-declarations of `<stdatomic.h>`
([stdatomic.h.syn]) are parameterized by it, so a minimal local copy lives
here. `CppStd.Core` does not provide it.
-/

namespace CppStd.Threads.Part04

/-- `std::memory_order` ([atomics.order]/1). The underlying type is
unspecified; the draft fixes the enumerator values. -/
inductive MemoryOrder where
  /-- `memory_order::relaxed`: no operation orders memory. -/
  | relaxed
  /-- `memory_order::acquire`. -/
  | acquire
  /-- `memory_order::release`. -/
  | release
  /-- `memory_order::acq_rel`. -/
  | acq_rel
  /-- `memory_order::seq_cst`. -/
  | seq_cst
  deriving Repr, DecidableEq, Inhabited

namespace MemoryOrder

/-- Enumerator values ([atomics.order]/1): `relaxed = 0, acquire = 2,
release = 3, acq_rel = 4, seq_cst = 5`. -/
def value : MemoryOrder → Nat
  | relaxed => 0 | acquire => 2 | release => 3 | acq_rel => 4 | seq_cst => 5

/-- Spelling of the enumerator. -/
def name : MemoryOrder → String
  | relaxed => "relaxed" | acquire => "acquire" | release => "release"
  | acq_rel => "acq_rel" | seq_cst => "seq_cst"

/-- [atomics.order]/1: a store operation with one of these orders performs a
release operation on the affected memory location. -/
def performsRelease (o : MemoryOrder) : Bool :=
  o = release || o = acq_rel || o = seq_cst

/-- [atomics.order]/1: a load operation with one of these orders performs an
acquire operation on the affected memory location. -/
def performsAcquire (o : MemoryOrder) : Bool :=
  o = acquire || o = acq_rel || o = seq_cst

/-- [atomics.order]/4: the operation is a `memory_order::seq_cst`
operation, which participates in the single total order `S`. -/
def isSeqCst (o : MemoryOrder) : Bool := o = seq_cst

/-- The orders a load may name: [atomics.flag] `test` and `wait`
preconditions. -/
def isLoadOrder (o : MemoryOrder) : Bool := o = relaxed || o = acquire || o = seq_cst

/-- The orders a store may name: [atomics.flag] `clear` precondition. -/
def isStoreOrder (o : MemoryOrder) : Bool := o = relaxed || o = release || o = seq_cst

/-- Every order a read-modify-write may name: [atomics.flag] `test_and_set`
states no precondition. -/
def isRmwOrder (_o : MemoryOrder) : Bool := true

@[simp] theorem acq_rel_performs_both : performsRelease acq_rel = true ∧ performsAcquire acq_rel = true := by
  simp [performsRelease, performsAcquire]

@[simp] theorem relaxed_performs_none :
    performsRelease relaxed = false ∧ performsAcquire relaxed = false := by
  simp [performsRelease, performsAcquire]

/-- Every order that performs an acquire operation or a release operation is
`memory_order::acq_rel` or `memory_order::seq_cst`. -/
theorem both_or_seq_cst {o : MemoryOrder} (h₁ : performsAcquire o = true)
    (h₂ : performsRelease o = true) : o = acq_rel ∨ o = seq_cst := by
  cases o <;> simp_all [performsAcquire, performsRelease]

/-- The enumerator values are distinct. -/
theorem value_injective {a b : MemoryOrder} (h : a.value = b.value) : a = b := by
  cases a <;> cases b <;> simp_all [value]

/-- The five enumerators, in the order of [atomics.order]/1. -/
def all : List MemoryOrder := [relaxed, acquire, release, acq_rel, seq_cst]

theorem mem_all (o : MemoryOrder) : o ∈ all := by
  cases o <;> simp [all]

theorem all_nodup : all.Nodup := by
  simp [all]

/-- Each enumerator appears exactly once in `all`. -/
theorem all_count (o : MemoryOrder) : all.count o = 1 := by
  cases o <;> simp [all]

end MemoryOrder

/-- The `std` names of [atomics.syn] that denote a `memory_order` value:
the enumeration and its five `inline constexpr` variables. -/
def memoryOrderNames : List String :=
  ["memory_order"] ++ MemoryOrder.all.map (fun o => "memory_order_" ++ o.name)

end CppStd.Threads.Part04
