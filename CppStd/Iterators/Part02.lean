import CppStd.Iterators.Part02.Types
import CppStd.Iterators.Part02.TypeEq
import CppStd.Iterators.Part02.Lang
import CppStd.Iterators.Part02.Traits
import CppStd.Iterators.Part02.Concepts
import CppStd.Iterators.Part02.Semantics
import CppStd.Iterators.Part02.Winc
import CppStd.Iterators.Part02.General
import CppStd.Iterators.Part02.IndirectCallable
import CppStd.Iterators.Part02.Cust
import CppStd.Iterators.Part02.AlgReq
import CppStd.Iterators.Part02.Cpp17

/-!
# cppstd: iterators-02 — [iterators] (C++ working draft, `iterators.tex` lines 529–2756)

Formalization of the [iterators] clause: the general iterator requirements
([iterator.requirements.general]), the associated types ([iterator.assoc.types],
[incrementable.traits], [readable.traits], [iterator.traits]), the
customization point objects ([iterator.cust.move], [iterator.cust.swap]), the
iterator concepts ([iterator.concepts]), the C++17 iterator requirements
([iterator.cpp17]), the indirect callables ([indirectcallable]) and the
algorithm requirements ([alg.req]).

## Structure of the formalization

* `Types.lean`    — type-level metafunctions (`remove_reference_t`, `decay_t`,
  `make-signed_t`, …) as functions on `CppStd.QualType`.
* `TypeEq.lean`   — syntactic type equality (`same_as`) and its laws.
* `Lang.lean`     — the requires-expression language (`Expr`, `Req`), the
  `Lang` oracle for facts owned by other clauses ([over.match], [conv], …) and
  the concepts of [concepts] that the iterator concepts build on.
* `Traits.lean`   — [incrementable.traits], [readable.traits], [iterator.traits]
  and the C++17 iterator traits/`iterator_category` machinery.
* `Concepts.lean` — [iterator.concepts]: the concepts from `indirectly_readable`
  to `contiguous_iterator`, with the category implications.
* `Semantics.lean`— the "models only if" semantic conditions as predicates on
  an abstract iterator state machine `IterModel`.
* `Winc.lean`     — integer-class types ([iterator.concept.winc]/2–12).
* `General.lean`  — [iterator.requirements.general]: categories, ranges,
  validity, constant time, contiguous replacement, constexpr iterators.
* `IndirectCallable.lean`, `Cust.lean`, `AlgReq.lean` — [indirectcallable],
  [projected], [iterator.cust.swap] and [alg.req].
* `Cpp17.lean`    — the C++17 requirement tables.

## Summary theorems

The main consequences proved across the helper modules are collected here.
-/

namespace CppStd.Iterators.Part02

/-- Every `sortable` type is a forward iterator ([alg.req.sortable]/1 via
[alg.req.permutable]/1). -/
theorem sortable_forward {L : Lang} {I Compare Proj : QualType} (h : sortable L I Compare Proj = true) :
    forwardIterator L I = true := by
  have hp := sortable_permutable h
  simp only [permutable, Bool.and_eq_true] at hp
  exact hp.1.1

/-- Every `mergeable` input is a weakly incrementable type with a signed
integer-like difference type. -/
theorem mergeable_winc {L : Lang} {I1 I2 Out R P1 P2 : QualType}
    (h : mergeable L I1 I2 Out R P1 P2 = true) : weaklyIncrementable L I1 = true :=
  inputOrOutput_weaklyIncrementable (input_inputOrOutput (mergeable_inputs h).1)

/-- The C++17 category hierarchy inside `iterator_traits`: a type whose
`iterator_category` is `random_access_tag`-derived and whose trait reports a
C++17 random access iterator is also a C++17 input iterator. -/
theorem cpp17_hierarchy {L : Lang} {I : QualType} (h : cpp17RandomAccessIterator L I = true) :
    cpp17InputIterator L I = true :=
  cpp17Forward_input (cpp17Bidirectional_forward (cpp17RandomAccess_bidirectional h))

/-- The category hierarchy: a contiguous iterator is an input iterator. -/
theorem contiguous_input {L : Lang} {I : QualType} (h : contiguousIterator L I = true) :
    inputIterator L I = true := forward_input (bidirectional_forward (randomAccess_bidirectional (contiguous_randomAccess h)))

/-- `ranges::iter_swap(i1, i1)` is well-formed for a `permutable` iterator type
([alg.req.permutable]/1 via [alg.req.ind.swap]/1). -/
theorem permutable_iter_swap {L : Lang} {I : QualType} (h : permutable L I = true) :
    L.wf [lval "i1" (I.addCV CV.c), lval "i2" (I.addCV CV.c)] (.call .rangesIterSwap [.var "i1", .var "i1"]) = true := by
  have hs := (permutable_parts h).2.2
  simp only [indirectlySwappable, Bool.and_eq_true] at hs
  obtain ⟨_, hsat⟩ := hs
  have h' := (L.satisfiesAll_iff _ _).1 hsat (Req.valid (.call .rangesIterSwap [.var "i1", .var "i1"])) (List.mem_cons_self (a := Req.valid (.call .rangesIterSwap [.var "i1", .var "i1"])))
  simp only [Lang.satisfies] at h'
  exact h'

/-- `mergeable` implies `weakly_incrementable<Out>` ([alg.req.mergeable]/1). -/
theorem mergeable_out {L : Lang} {I1 I2 Out R P1 P2 : QualType} (h : mergeable L I1 I2 Out R P1 P2 = true) :
    weaklyIncrementable L Out = true := mergeable_out_winc h

/-- A type satisfying the C++17 input iterator requirements with its four
member types gets the primary `iterator_traits` ([iterator.traits]/3, first
bullet). -/
theorem cpp17_input_primary_traits {L : Lang} {X : QualType} (h : hasFourMemberTypes L X = true)
    (hs : L.iteratorTraitsSpec (QualType.removeCV X) = none) (hp : ¬ isObjectPointer X = true) :
    iteratorTraitsFor L X = iteratorTraitsPrimary L X := by
  simp only [iteratorTraitsFor, hs, reduceIte]
  have hp' : isObjectPointer X = false := by simpa using hp
  rw [hp']
  simp

end CppStd.Iterators.Part02
