import CppStd.Core
import CppStd.U.Containers03.Unord.Model
import CppStd.U.Containers03.Unord.Groups
import CppStd.U.Containers03.Unord.Ops
import CppStd.U.Containers03.Unord.Preserve
import CppStd.U.Containers03.Unord.Ctors
import CppStd.U.Containers03.Unord.Reqs
import CppStd.U.Containers03.Unord.Except
import CppStd.U.Containers03.Unord.Merge
import CppStd.U.Containers03.Unord.Types
import CppStd.U.Containers03.Unord.Complexity
import CppStd.U.Containers03.Unord.NodeHandle
import CppStd.U.Containers03.Unord.MergeIters
import CppStd.U.Containers03.Unord.Hint
import CppStd.U.Containers03.Unord.Transparent
import CppStd.U.Containers03.Seq
import CppStd.U.Containers03.Array
import CppStd.U.Containers03.Deque

/-!
# Unit `containers-03`: [unord.req], [sequences], [array], [deque.syn]

Formalization of `containers.tex` lines 4130–6491 of the C++ working draft:

- `CppStd.Containers03.Unord.*`: the unordered associative container
  requirements ([unord.req], [unord.req.general], [unord.req.except]) — an
  abstract model `UState` of an unordered container with buckets, hashing,
  equivalent-key groups, iterator stability, complexity bounds, exception
  safety and container equality. `Unord/NodeHandle.lean`, `MergeIters.lean`,
  `Hint.lean` and `Transparent.lean` add the node-handle state after
  `insert(nh)`, the iterator invalidation of `merge`, the hint-dependent
  complexity and the type-level constraints on the `a_tran` overloads.
- `CppStd.Containers03.Sequences`: the sequence container headers and the
  `iter-value-type` alias ([sequences], [sequences.general]).
- `CppStd.Containers03.Array`: the class template `array<T, N>`
  ([array.syn] … [array.tuple]).
- `CppStd.Containers03.Deque`: the `<deque>` synopsis ([deque.syn]).
-/
