import CppStd.Utilities.Part03.Types
import CppStd.Utilities.Part03.Object
import CppStd.Utilities.Part03.Assign
import CppStd.Utilities.Part03.Observe
import CppStd.Utilities.Part03.Ref
import CppStd.Utilities.Part03.Compare

/-!
# [optional] Optional objects

Formalization of `source/utilities.tex` lines 3481–5975 of the C++ working
draft: the header `<optional>` ([optional.syn]), the class template
`optional<T>` ([optional.optional]), its partial specialization for
reference types ([optional.optional.ref]), `nullopt_t` ([optional.nullopt]),
`bad_optional_access` ([optional.bad.access]), the comparison operators
([optional.relops], [optional.nullops], [optional.comp.with.t]), the
specialized algorithms ([optional.specalg]) and hash support
([optional.hash]).

* `Types`   — type-level environment, synopses, valid contained types.
* `Object`  — abstract state, constructors, destructor.
* `Assign`  — assignment, `emplace`, `swap`, `reset`.
* `Observe` — iterators, observers, monadic operations.
* `Ref`     — `optional<T&>`.
* `Compare` — `nullopt_t`, `bad_optional_access`, comparisons, `swap`,
  `make_optional`, `hash`.
-/

namespace CppStd.Utilities.Part03

/-- [optional.general]/1: an engaged optional object owns exactly one
contained value and a disengaged one none — the round trip between the
abstract state and the range view ([optional.iterators]) is lossless. -/
theorem optional_state_roundtrip {α : Type} (o : Optional α) :
    (rangeValues o).head? = containedValue o := by
  cases o <;> rfl

end CppStd.Utilities.Part03
