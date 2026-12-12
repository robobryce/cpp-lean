import CppStd.U.Containers05.Common
import CppStd.U.Containers05.ListClass
import CppStd.U.Containers05.ListOps
import CppStd.U.Containers05.Vector
import CppStd.U.Containers05.VectorBool
import CppStd.U.Containers05.VectorSyn
import CppStd.U.Containers05.InplaceVector
import CppStd.U.Containers05.ListCons
import CppStd.U.Containers05.ListOpsRemarks
import CppStd.U.Containers05.VectorCons
import CppStd.U.Containers05.VectorCapacity
import CppStd.U.Containers05.VectorBoolPspc
import CppStd.U.Containers05.InplaceVectorModifiers

/-!
# Unit containers-05: [list], [vector], [vector.bool], [inplace_vector]

- `Common`: shared vocabulary (allocators, exceptions, complexity, member and
  constructor specifications, insertion concepts, strict weak orders).
- `ListClass`, `ListOps`: [list.overview], [list.cons], [list.capacity],
  [list.modifiers], [list.ops], [list.erasure].
- `Vector`, `VectorBool`, `VectorSyn`: [vector.syn], [vector.overview],
  [vector.cons], [vector.capacity], [vector.data], [vector.modifiers],
  [vector.erasure], [vector.bool.pspc], [vector.bool.fmt].
- `InplaceVector`: [inplace.vector.syn], [inplace.vector.overview],
  [inplace.vector.cons], [inplace.vector.capacity], [inplace.vector.data],
  [inplace.vector.modifiers], [inplace.vector.erasure].
- Gap-closing helpers: `ListCons` ([list.cons]), `ListOpsRemarks`
  ([list.ops] splice/merge remarks), `VectorCons` ([vector.cons] deduction
  guides), `VectorCapacity` ([vector.capacity] remarks), `VectorBoolPspc`
  ([vector.bool.pspc] bit packing, iterators, constexpr table),
  `InplaceVectorModifiers` ([inplace.vector.modifiers] `try_emplace`, `insert`,
  `insert_range`, `try_insert_range`, `erase`).
-/
