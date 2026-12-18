import CppStd.Threads.Part02.LockFree
import CppStd.Threads.Part02.General
import CppStd.Threads.Part02.Order
import CppStd.Threads.Part02.Wait
import CppStd.Threads.Part02.RefGeneral
import CppStd.Threads.Part02.RefOps
import CppStd.Threads.Part02.RefInt
import CppStd.Threads.Part02.RefFloat
import CppStd.Threads.Part02.RefPtr
import CppStd.Threads.Part02.RefMemOp

/-!
# [atomics] Atomic operations (unit threads-02)

Formalization of [atomics.general]–[atomics.ref.memop] of the C++ working
draft (`threads.tex` lines 2595–4671). Helper modules, one per group of
subclauses, are imported above; everything lives in the namespace
`CppStd.Threads.Part02`.

| Subclause | Module | Content |
|---|---|---|
| [atomics.general], [atomics.syn], [atomics.alias] | `Threads.Part02.General` | `atomic<T>` synopsis as signatures, alias templates |
| [atomics.lockfree] | `Threads.Part02.LockFree` | `LockFreeProperty`, `AtomicImpl`, address properties |
| [atomics.order] | `Threads.Part02.Order` | `MemoryOrder`, `AtomicModel` (happens-before, synchronizes-with, coherence, seq_cst order), out-of-thin-air |
| [atomics.wait] | `Threads.Part02.Wait` | atomic waiting/notifying operations, effects of `notify_one`/`notify_all` |
| [atomics.ref.generic], [atomics.ref.generic.general] | `Threads.Part02.RefGeneral` | `AtomicRef`, lifetime, volatile rule |
| [atomics.ref.ops] | `Threads.Part02.RefOps` | store/load/exchange/compare_exchange/wait/notify/address specifications |
| [atomics.ref.int] | `Threads.Part02.RefInt` | integer `fetch_key`/`store_key`/`operator op=` with two's complement wraparound |
| [atomics.ref.float] | `Threads.Part02.RefFloat` | `FloatModel`, `FPResult` for `max`/`min`/`fmaximum_num`/... |
| [atomics.ref.pointer] | `Threads.Part02.RefPtr` | `PointerRepr`, pointer arithmetic and the invalid-address rule |
| [atomics.ref.memop] | `Threads.Part02.RefMemOp` | `operator++`/`--` in terms of `fetch_add`/`fetch_sub` |
-/

namespace CppStd.Threads.Part02

/-- The subclause labels of the unit, in draft order. -/
def unitLabels : List String :=
  ["atomics.general", "atomics.syn", "atomics.alias", "atomics.order", "atomics.lockfree",
   "atomics.wait", "atomics.ref.generic", "atomics.ref.generic.general", "atomics.ref.ops",
   "atomics.ref.int", "atomics.ref.float", "atomics.ref.pointer", "atomics.ref.memop"]

#guard unitLabels.length == 13

/- Memory orders of [atomics.order] enumerated: `relaxed`, `consume`, `acquire`,
`release`, `acq_rel`, `seq_cst`. -/
#guard MemoryOrder.acquire.isLoadOrder = true
#guard MemoryOrder.release.isStoreOrder = true
#guard MemoryOrder.seqCst.isLoadOrder && MemoryOrder.seqCst.isStoreOrder

/- The synopsis lists 108 `noexcept` signatures: 23 `atomic` families and 6
`atomic_flag` families plus the fence functions. -/
#guard synopsisSignatures.all (fun s => s.noexcept == true)

/- The lock-free macros map to the `atomic` specializations of the
corresponding integral types ([atomics.lockfree]/2, Table [tab:atomic.lockfree]). -/
#guard lockFreeMacroOf? .unsignedShort == some .short
#guard intNAliasesConsistentBool exampleEnv == true

end CppStd.Threads.Part02
