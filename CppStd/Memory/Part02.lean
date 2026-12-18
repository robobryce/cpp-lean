import CppStd.Memory.Part02.Types
import CppStd.Memory.Part02.Model
import CppStd.Memory.Part02.Deleter
import CppStd.Memory.Part02.SingleSpec
import CppStd.Memory.Part02.Single
import CppStd.Memory.Part02.Runtime
import CppStd.Memory.Part02.Create
import CppStd.Memory.Part02.Special
import CppStd.Memory.Part02.Notes

/-!
# [unique.ptr] Class template `unique_ptr`

Formalization of `source/memory.tex` lines 2590–3832 of the C++ working
draft: [unique.ptr.general] through [unique.ptr.io].

* `Memory.Part02.Types` — type-level vocabulary: type traits used by the
  subclause, the parameters `TypeEnv`/`ReqEnv` for facts owned by other
  clauses, and `FnSpec` ([structure.specifications]).
* `Memory.Part02.Model` — the abstract state: `UniquePtr` (stored pointer and
  stored deleter), `State`, deleter semantics `Sem`, ownership and
  disposal ([unique.ptr.general]).
* `Memory.Part02.Deleter` — [unique.ptr.dltr]: `default_delete<T>` and
  `default_delete<T[]>` over a model of the free store.
* `Memory.Part02.SingleSpec`, `Memory.Part02.Single` — [unique.ptr.single]:
  synopsis, translation-time specifications and run-time semantics.
* `Memory.Part02.Runtime` — [unique.ptr.runtime]: `unique_ptr<T[], D>`.
* `Memory.Part02.Create` — [unique.ptr.create]: `make_unique`,
  `make_unique_for_overwrite`.
* `Memory.Part02.Special` — [unique.ptr.special] and [unique.ptr.io].
-/

namespace CppStd.Memory.Part02

/-- [unique.ptr]: the subclauses of [unique.ptr] in the order of the
draft, each with the number of numbered paragraphs it contains (the
structure of the subclause, used by the coverage accounting). -/
def subclauses : List (String × Nat) :=
  [ ("unique.ptr", 0), ("unique.ptr.general", 5), ("unique.ptr.dltr", 0),
    ("unique.ptr.dltr.general", 2), ("unique.ptr.dltr.dflt", 4),
    ("unique.ptr.dltr.dflt1", 5), ("unique.ptr.single", 0),
    ("unique.ptr.single.general", 5), ("unique.ptr.single.ctor", 22),
    ("unique.ptr.single.dtor", 2), ("unique.ptr.single.asgn", 13),
    ("unique.ptr.single.observers", 10), ("unique.ptr.single.modifiers", 7),
    ("unique.ptr.runtime", 0), ("unique.ptr.runtime.general", 3),
    ("unique.ptr.runtime.ctor", 6), ("unique.ptr.runtime.asgn", 2),
    ("unique.ptr.runtime.observers", 2), ("unique.ptr.runtime.modifiers", 3),
    ("unique.ptr.create", 10), ("unique.ptr.special", 18), ("unique.ptr.io", 3) ]

/-- [unique.ptr]: the unit has 22 subclauses and 122 numbered paragraphs. -/
example : subclauses.length = 22 ∧ (subclauses.map (·.2)).foldl (· + ·) 0 = 122 := by decide

end CppStd.Memory.Part02

