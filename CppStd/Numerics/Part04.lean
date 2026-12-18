import CppStd.Numerics.Part04.Basic
import CppStd.Numerics.Part04.Subset
import CppStd.Numerics.Part04.Members
import CppStd.Numerics.Part04.Store
import CppStd.Numerics.Part04.RefArrays
import CppStd.Numerics.Part04.Extra
import CppStd.Numerics.Part04.Iterators

/-!
# [numarray] Numeric arrays (numerics.tex lines 6973-9203)

* `Basic`: outcomes, element-type operations, the abstract value of a
  `valarray`, the `<valarray>` synopsis and replacement types ([valarray.syn]).
* `Subset`: `slice`, `gslice`, masks, indirection and index selection.
* `Members`: constructors, assignment, unary/compound/binary/logical
  operators, member functions, transcendentals, `swap`.
* `Store`: array objects, element references, addresses, iterators.
* `RefArrays`: subset operations and the four reference templates.
* `Extra`: conversions, complexity requirements and worked examples.
* `Iterators`: [valarray.range]/1 — the Cpp17RandomAccessIterator and `contiguous_iterator`
  requirements as laws on positions (traits, operations, `to_address`, `iter_swap`).
-/
