import CppStd.U.Numerics08.Basic
import CppStd.U.Numerics08.Syn
import CppStd.U.Numerics08.Traits
import CppStd.U.Numerics08.Flags
import CppStd.U.Numerics08.Iterator
import CppStd.U.Numerics08.Class
import CppStd.U.Numerics08.Ctor
import CppStd.U.Numerics08.Subscr
import CppStd.U.Numerics08.ComplexAccess
import CppStd.U.Numerics08.Unary

/-!
# Numerics unit 08: [simd.syn], [simd.traits], [simd.flags], [simd.iterator],
[simd.class], [simd.ctor], [simd.subscr], [simd.complex.access], [simd.unary]

The unit is split by subclause group:

* `CppStd.U.Numerics08.Basic` — the vocabulary shared by the unit: vectorizable
  element types, ABI tags, the implementation choices (`SimdImpl`), and the
  abstract state of a data-parallel object (`Vec`, `Mask`).
* `CppStd.U.Numerics08.Syn` — the [simd.syn] synopsis as data and its
  consistency with the using-declarations.
* `CppStd.U.Numerics08.Traits` — [simd.traits]: `alignment_v`, `rebind_t`, `resize_t`.
* `CppStd.U.Numerics08.Flags` — [simd.flags]: the flag types and their OR.
* `CppStd.U.Numerics08.Iterator` — [simd.iterator]: the exposition-only iterator.
* `CppStd.U.Numerics08.Class` — [simd.class], [simd.overview]: `basic_vec`
  itself, `real-type` and `resize`.
* `CppStd.U.Numerics08.Ctor` — [simd.ctor]: constructors and deduction guides.
* `CppStd.U.Numerics08.Subscr` — [simd.subscr]: `operator[]`.
* `CppStd.U.Numerics08.ComplexAccess` — [simd.complex.access]: `real`/`imag`.
* `CppStd.U.Numerics08.Unary` — [simd.unary]: unary operators.
-/

namespace CppStd.Numerics08

/-- The synopsis entries specified in this unit, with the Lean declaration
that specifies them. -/
def modeledDecls : List (String × String × Lean.Name) :=
  [ ("alignment", "simd.traits", ``CppStd.Numerics08.alignmentValue),
    ("alignment_v", "simd.traits", ``CppStd.Numerics08.alignmentValue),
    ("rebind", "simd.traits", ``CppStd.Numerics08.rebindType),
    ("rebind_t", "simd.traits", ``CppStd.Numerics08.rebindType),
    ("resize", "simd.traits", ``CppStd.Numerics08.resizeType),
    ("resize_t", "simd.traits", ``CppStd.Numerics08.resizeType),
    ("flags", "simd.flags", ``CppStd.Numerics08.Flags),
    ("flag_default", "simd.flags", ``CppStd.Numerics08.flagDefault),
    ("flag_convert", "simd.flags", ``CppStd.Numerics08.flagConvert),
    ("flag_aligned", "simd.flags", ``CppStd.Numerics08.flagAligned),
    ("flag_overaligned", "simd.flags", ``CppStd.Numerics08.flagOveraligned?),
    ("simd-iterator", "simd.iterator", ``CppStd.Numerics08.SimdIterator),
    ("basic_vec", "simd.class", ``CppStd.Numerics08.BasicVec),
    ("vec", "simd.class", ``CppStd.Numerics08.vecTag) ]

/-- The members of `basic_vec` specified in this unit: the member name, the
subclause that specifies it, and the Lean declaration that specifies it.
(The synopsis [simd.syn] lists the class, not its members.) -/
def modeledMembers : List (String × String × Lean.Name) :=
  [ ("simd-iterator", "simd.class", ``CppStd.Numerics08.BasicVec.Iterator),
    ("basic_vec", "simd.ctor", ``CppStd.Numerics08.FromDesc.construct),
    ("basic_vec", "simd.ctor", ``CppStd.Numerics08.ConvDesc.construct),
    ("basic_vec", "simd.ctor", ``CppStd.Numerics08.generateLogged),
    ("basic_vec", "simd.ctor", ``CppStd.Numerics08.RangeDesc.load),
    ("basic_vec", "simd.ctor", ``CppStd.Numerics08.rangeDeduction),
    ("basic_vec", "simd.ctor", ``CppStd.Numerics08.maskDeduction),
    ("basic_vec", "simd.ctor", ``CppStd.Numerics08.ComplexElem.construct),
    ("operator[]", "simd.subscr", ``CppStd.Numerics08.Vec.subscript),
    ("operator[]", "simd.subscr", ``CppStd.Numerics08.Vec.permute),
    ("real", "simd.complex.access", ``CppStd.Numerics08.ComplexElem.real),
    ("imag", "simd.complex.access", ``CppStd.Numerics08.ComplexElem.imag),
    ("real", "simd.complex.access", ``CppStd.Numerics08.ComplexElem.setReal),
    ("imag", "simd.complex.access", ``CppStd.Numerics08.ComplexElem.setImag),
    ("operator++", "simd.unary", ``CppStd.Numerics08.UnaryOps.preInc?),
    ("operator++", "simd.unary", ``CppStd.Numerics08.UnaryOps.postInc?),
    ("operator--", "simd.unary", ``CppStd.Numerics08.UnaryOps.preDec?),
    ("operator--", "simd.unary", ``CppStd.Numerics08.UnaryOps.postDec?),
    ("operator!", "simd.unary", ``CppStd.Numerics08.UnaryOps.not?),
    ("operator~", "simd.unary", ``CppStd.Numerics08.UnaryOps.bnot?),
    ("operator+", "simd.unary", ``CppStd.Numerics08.UnaryOps.uplus?),
    ("operator-", "simd.unary", ``CppStd.Numerics08.UnaryOps.neg?) ]

set_option maxRecDepth 10000 in
/-- Every modeled member is specified by a subclause of this unit, and the
class whose members they are (`basic_vec`) is a synopsis entry of
[simd.class]. -/
theorem modeledMembers_owner_in_unit : ∀ m ∈ modeledMembers,
    m.2.1 ∈ ["simd.class", "simd.ctor", "simd.subscr", "simd.complex.access", "simd.unary"] ∧
      ∃ e ∈ simdSynopsis, e.name = "basic_vec" ∧ e.owner = "simd.class" := by decide

end CppStd.Numerics08
