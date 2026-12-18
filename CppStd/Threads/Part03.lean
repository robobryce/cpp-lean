import CppStd.Threads.Part03.Common
import CppStd.Threads.Part03.Generic
import CppStd.Threads.Part03.Int
import CppStd.Threads.Part03.Float
import CppStd.Threads.Part03.Pointer
import CppStd.Threads.Part03.Memop
import CppStd.Threads.Part03.Smartptr

/-!
# Atomics: `atomic<T>` and its specializations (threads-03)

Formalization of the C++ working draft Clause [threads], subclauses
[atomics.types.generic] through [atomics.nonmembers] (the generic `atomic<T>`,
its operations, the specializations for integral, floating-point and pointer
types, the member operators common to integers and pointers, the smart
pointer specializations and the non-member functions), in module
`CppStd.Threads.Part03`, namespace `CppStd.Threads.Part03`.

The unit is organized into helper modules:

- `Threads.Part03.Common`: memory orders and `fail_order`, operation kinds,
  preconditions, type-trait oracles, class properties, implementation
  choices, value-representation equality, the `wait` loop and the
  notifying operations ([atomics.types.operations], [atomics.order],
  [atomics.wait]).
- `Threads.Part03.Generic`: members and overloads, the synopsis of the primary
  template `atomic<T>` ([atomics.types.generic], [atomics.types.generic.general]),
  and the specification structure `AtomicOps` of all its operations with their
  Effects/Returns/Remarks as laws ([atomics.types.operations]).
- `Threads.Part03.Int`: the integral specializations ([atomics.types.int]): keys,
  Table [atomic.types.int.comp], two's-complement arithmetic on the object
  representation and the `fetch_key`/`store_key` members.
- `Threads.Part03.Float`: the floating-point specializations ([atomics.types.float]):
  keys, the `fmaximum`/`fminimum`/`fmaximum_num`/`fminimum_num` computations and
  the `fetch_max`/`fetch_min` exceptions.
- `Threads.Part03.Pointer`: `atomic<T*>` ([atomics.types.pointer]): pointer
  arithmetic, Table [atomic.types.pointer.comp], undefined addresses and
  `fetch_max`/`fetch_min`.
- `Threads.Part03.Memop`: `operator++`/`operator--` ([atomics.types.memop]) and the
  non-member function templates ([atomics.nonmembers]).
- `Threads.Part03.Smartptr`: `atomic<shared_ptr<T>>` and `atomic<weak_ptr<T>>`
  ([util.smartptr.atomic.general], [util.smartptr.atomic.shared],
  [util.smartptr.atomic.weak]).
-/
