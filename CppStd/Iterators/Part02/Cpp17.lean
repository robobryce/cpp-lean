import CppStd.Iterators.Part02.Semantics
import CppStd.Iterators.Part02.AlgReq

/-!
# [iterator.cpp17]: the C++17 iterator requirements
-/

namespace CppStd.Iterators.Part02

open CppStd

/-- A row of a C++17 iterator requirements table: an expression, its required
return type, its operational semantics and an assertion/note, each optional. -/
structure Row17 where
  /-- The expression. -/
  expr : Expr
  /-- The required return type. -/
  type : Option TypePred
  /-- Operational semantics: the expression is equivalent to this expression. -/
  semantics : Option Expr
  /-- Assertion or note on the expression's domain. -/
  note : Option String
  deriving Inhabited

/-- All rows of a table hold for a context: every expression is valid and has
its required type; the operational semantics and notes are prose. -/
def rowsHold (L : Lang) (ctx : Ctx) (rows : List Row17) : Bool :=
  rows.all (fun r => L.wf ctx r.expr && (r.type.map (L.modelsPred ctx r.expr)).getD true)

/-! ## [iterator.iterators]: cpp17-iterator -/

/-- [iterator.iterators]/1: a type `X` satisfies *cpp17-iterator* if `X` is
`Cpp17Copyable` and the expressions `*a`, `++a` (with type `X&`), and `a++`
(convertible to `const X&`) are valid for objects `a` of type `X`. -/
def cpp17IteratorRows (X : QualType) : List Row17 :=
  [ { expr := .un .deref (.var "a"), type := none, semantics := none, note := some "pre: a is dereferenceable" }
  , { expr := .un .preInc (.var "a"), type := some (.sameAs (lref X)), semantics := none, note := none }
  , { expr := .un .postInc (.var "a"), type := some (.convertibleTo (lref (X.addCV CV.c))), semantics := none, note := none } ]

/-- A type models *cpp17-iterator* iff all rows of its table hold. -/
def modelsCpp17Iterator (L : Lang) (X : QualType) : Bool :=
  Lang.copyable L X && rowsHold L [lval "a" X] (cpp17IteratorRows X)

/-- The exposition-only concept `cpp17-iterator<I>` ([iterator.concepts] and
[iterator.cpp17.general]): `requires(I i) { { *i } -> can-reference; { ++i } -> same_as<I&>;
{ *i++ } -> can-reference; } && copyable<I>`. -/
def cpp17IteratorConcept (L : Lang) (I : QualType) : Bool :=
  Lang.copyable L I && L.satisfiesAll [lval "i" I]
    [ .yields (.un .deref (.var "i")) .canReference
    , .yields (.un .preInc (.var "i")) (.sameAs (lref I))
    , .yields (.un .deref (.un .postInc (.var "i"))) .canReference ]

/-- [iterator.cpp17.general]/1: the notation of the C++17 requirement tables:
`a`, `b` denote values of type `X` or `const X`, `u` a value of type `X`,
`r` an lvalue of type `X`, `t`, `s`, `o` values of other types. -/
def cpp17Ctx (X T : QualType) : Ctx :=
  [lval "a" (X.addCV CV.c), lval "b" (X.addCV CV.c), xval "u" X, lval "r" X, xval "t" T, xval "s" T, xval "o" T]

/-- Every `cpp17-iterator` is copyable. -/
theorem cpp17IteratorConcept_copyable {L : Lang} {I : QualType} (h : cpp17IteratorConcept L I = true) :
    Lang.copyable L I = true := by
  simp only [cpp17IteratorConcept, Bool.and_eq_true] at h
  exact h.1

/-- [iterator.iterators]/2: a value-initialized iterator of a type satisfying
cpp17-iterator compares equal to other value-initialized iterators of the
same type and behaves as a past-the-end iterator of an empty sequence; this
is a semantic requirement (on the implementation). -/
def valueInitPastTheEnd {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) (d : α) : Prop :=
  ∀ d', m.pos d' = m.pos d → m.eq d d' = some true

/-- [iterator.iterators]/2: in a model whose `==` compares positions, a
value-initialized (singular) iterator compares equal to every other
value-initialized iterator. -/
theorem valueInitPastTheEnd_of_eqByPos {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) (d : α)
    (hd : m.pos d = none) : valueInitPastTheEnd { m with eq := IterModel.eqByPos m } d := by
  intro d' hd'
  rw [hd] at hd'
  exact IterModel.valueInitEqualSem_of_eqByPos m d hd d' hd'

/-! ## [input.iterators]: Table [cpp17inputiterator] -/

/-- [input.iterators]/1 (the *Iterator* requirements): `X` meets the
`Cpp17CopyConstructible`, `Cpp17CopyAssignable`, `Cpp17Swappable` and
`Cpp17Destructible` requirements, `iterator_traits<X>::difference_type` is a
signed integer type or `void`, and the expressions of Table [iterator] are valid. -/
def cpp17IteratorRequirements (L : Lang) (X : QualType) : Bool :=
  Lang.copyable L X && L.swappable X && L.constructibleFrom X [lref (X.addCV CV.c)] &&
    (L.isSignedIntegerLike ((iteratorTraitsFor L X).differenceType.getD X) ||
      (iteratorTraitsFor L X).differenceType == some voidType) &&
    rowsHold L [lval "a" X] (cpp17IteratorRows X)

/-- [input.iterators]/3: the domain of `==` is the set of values over which it is
defined and can change over time; `find(a, b, x)` is defined only if `a` has
the property `p`: `b` has `p`, and `i` has `p` if `*i == x` or (`*i != x` and
`++i` has `p`). -/
def hasPropertyP (m : CppStd.Iterators.Part02.IterModel α β) (x : β) [BEq β] [LawfulBEq β] : Nat → α → Prop
  | 0, _ => False
  | n + 1, i =>
    (match m.read i with | some v => (v == x) = true | none => false) ∨
    ((match m.read i with | some v => (v == x) = false | none => false) ∧
      ∃ i', m.preInc i = some i' ∧ hasPropertyP m x n i')

/-- [input.iterators]/3: `find(a, b, x)` is defined on `[a, b)` when `a` has the
property `p` of the example (and `b` has it). -/
def findDefined (m : CppStd.Iterators.Part02.IterModel α β) [BEq β] [LawfulBEq β] (x : β) (a b : α) : Prop :=
  ∃ n, hasPropertyP m x n a ∧ m.eq a b ≠ none

/-- [input.iterators]/3 example, first step: if `*a == x` then `a` has property `p`. -/
theorem hasPropertyP_of_hit {α β : Type} {m : CppStd.Iterators.Part02.IterModel α β} [BEq β] [LawfulBEq β] {x : β} {a : α}
    (h : m.read a = some x) : hasPropertyP m x 1 a := Or.inl (by rw [h]; exact beq_self_eq_true x)

/-- [input.iterators]/3 example: if `*a != x` and `++a` has property `p` (with
fuel `n`), then `a` has property `p` (with fuel `n + 1`). -/
theorem hasPropertyP_of_miss {α β : Type} {m : CppStd.Iterators.Part02.IterModel α β} [BEq β] [LawfulBEq β] {x v : β} {a a' : α} {n : Nat}
    (h : m.read a = some v) (hv : BEq.beq v x = false) (hi : m.preInc a = some a') (hp : hasPropertyP m x n a') :
    hasPropertyP m x (n + 1) a := Or.inr ⟨by rw [h]; exact hv, ⟨a', hi, hp⟩⟩

/-! ## [input.iterators]: Table [cpp17inputiterator] -/

/-- Table [cpp17inputiterator]: `*a` (reference, convertible to value_type),
`a->m`, `*a++`, `a++`. -/
def cpp17InputIteratorRows (L : Lang) (X : QualType) : List Row17 :=
  [ { expr := .un .deref (.var "a"), type := some (.convertibleTo (lref ((iterValueT L X).getD X))), semantics := none, note := some "pre: a is dereferenceable" }
  , { expr := .un .deref (.var "a"), type := none, semantics := none, note := some "a->m: pre: a is dereferenceable; equivalent to (*a).m" }
  , { expr := .un .deref (.un .postInc (.var "a")), type := some (.convertibleTo (lref ((iterValueT L X).getD X))), semantics := none, note := some "pre: a is dereferenceable" }
  , { expr := .un .postInc (.var "a"), type := some (.sameAs X), semantics := none, note := some "pre: a is dereferenceable; returns the previous value" } ]

/-- Table [cpp17inputiterator] holds for `X`. -/
def cpp17InputIteratorTable (L : Lang) (X : QualType) : Bool := rowsHold L [lval "a" X, lval "m" voidType] (cpp17InputIteratorRows L X)

/-- [input.iterators]/2: a class or pointer type `X` satisfies the *cpp17-input-iterator*
requirements if `X` satisfies *cpp17-iterator* and the table holds, the
typedef-names are provided and `iterator_category` is derived from
`input_iterator_tag`. -/
def cpp17InputIteratorFull (L : Lang) (X : QualType) : Bool :=
  modelsCpp17Iterator L X && cpp17InputIteratorTable L X && cpp17InputIterator L X

/-- [input.iterators]/2 note: in the C++17 requirements, `a++` is required to
return the prior value and `*a` to be convertible to `value_type`; the
C++20 `input_iterator` concept keeps these requirements as semantic ones. -/
theorem input_table_length (L : Lang) (X : QualType) : (cpp17InputIteratorRows L X).length = 4 := rfl

/-- [input.iterators]/2: a class or pointer type `X` meets the requirements of an
input iterator for value type `T` if `X` meets the Iterator and
`EqualityComparable` requirements and the expressions of Table [inputiterator]
are valid with the indicated semantics. -/
def cpp17InputIteratorMeets (L : Lang) (X : QualType) : Bool :=
  cpp17IteratorRequirements L X && L.equalityComparable X && rowsHold L [lval "a" X, lval "m" voidType] (cpp17InputIteratorRows L X) &&
    sameQualType ((iterValueT L X).getD voidType) ((iteratorTraitsFor L X).valueType.getD voidType)

/-- [input.iterators]/2: meeting the input iterator requirements implies meeting
the Iterator requirements. -/
theorem cpp17InputIteratorMeets_iterator {L : Lang} {X : QualType} (h : cpp17InputIteratorMeets L X = true) :
    cpp17IteratorRequirements L X = true := by
  simp only [cpp17InputIteratorMeets, Bool.and_eq_true] at h
  exact h.1.1.1


/-! ## [output.iterators]: Table [cpp17outputiterator] -/

/-- Table [cpp17outputiterator]: `*a = o`, `++a`, `a++`, `*a++ = o`. -/
def cpp17OutputIteratorRows (L : Lang) (X Out : QualType) : List Row17 :=
  [ { expr := .bin .assign (.un .deref (.var "a")) (.var "o"), type := none, semantics := none, note := some "pre: a is dereferenceable; result is unused" }
  , { expr := .un .preInc (.var "a"), type := some (.sameAs (lref X)), semantics := none, note := none }
  , { expr := .un .postInc (.var "a"), type := some (.sameAs X), semantics := none, note := none }
  , { expr := .bin .assign (.un .deref (.un .postInc (.var "a"))) (.var "o"), type := none, semantics := none, note := some "equivalent to *a = o; ++a" } ]

/-- Table [cpp17outputiterator] holds for `X` writing values of type `Out`. -/
def cpp17OutputIteratorTable (L : Lang) (X Out : QualType) : Bool :=
  rowsHold L [lval "a" X, xval "o" Out] (cpp17OutputIteratorRows L X Out)

/-- [output.iterators]/2: a class or pointer type `X` satisfies the
*cpp17-output-iterator* requirements if `X` satisfies *cpp17-iterator* and the
table holds; `X` may be a singular type: `X` need not be `EqualityComparable`. -/
def cpp17OutputIteratorFull (L : Lang) (X Out : QualType) : Bool :=
  modelsCpp17Iterator L X && cpp17OutputIteratorTable L X Out

/-- [output.iterators]/3: expressions listed need not be equality-preserving;
`*a = o` has the same domain as `*a`. -/
def outputWriteSameDomain (L : Lang) (X Out : QualType) : Prop :=
  ∀ ctx, L.wf ctx (.bin .assign (.un .deref (.var "a")) (.var "o")) = true ↔ L.wf ctx (.un .deref (.var "a")) = true

/-- [output.iterators]/2: in Table [cpp17outputiterator] the result of `*r = o`
is not used and `r` is not required to be dereferenceable afterwards; these
are notes of the table, i.e. permissions of the implementation: the row
carries no type requirement (`type = none`). -/
theorem output_assign_no_type_requirement (L : Lang) (X Out : QualType) :
    (cpp17OutputIteratorRows L X Out).head?.bind (·.type) = none := by
  simp [cpp17OutputIteratorRows]

/-- [output.iterators]/2 note: output iterators are single-pass; `*r++ = o`
is equivalent to `*r = o; ++r` (`OutputSem`). -/
def cpp17OutputSinglePass {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) : Prop := IterModel.OutputSem m

/-- [output.iterators]/3 note: after `*a = o` `a` is not required to be
dereferenceable (the single-pass nature of output iterators). -/
def outputMayInvalidateAfterWrite {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) : Prop :=
  CppStd.Iterators.Part02.IterModel.mayLoseDerefAfterWrite m

/-! ## [forward.iterators]: Table [cpp17forwarditerator] -/

/-- Table [cpp17forwarditerator] adds no expressions; the requirements are
that `X` is `Cpp17DefaultConstructible`, `*a` returns `reference`, the
multi-pass guarantee holds and the category is derived from `forward_iterator_tag`. -/
def cpp17ForwardIteratorRequirements (L : Lang) (X : QualType) : Bool :=
  cpp17InputIteratorFull L X && L.defaultInitializable X &&
    L.satisfiesAll [lval "a" X] [.yields (.un .deref (.var "a")) (.sameAs ((L.iterReferenceT X).getD X))] &&
    L.derivedFrom ((L.memberTypeNamed X "iterator_category").getD voidType) Tag.forward

/-- [forward.iterators]/1: a class or pointer type `X` meets the
*cpp17-forward-iterator* requirements if it meets the input iterator
requirements, `X` is `Cpp17DefaultConstructible`, `X::reference` is
`iter_reference_t<X>`, and the category derives from `forward_iterator_tag`. -/
def cpp17ForwardIteratorMeets (L : Lang) (X : QualType) : Bool :=
  cpp17InputIteratorMeets L X && L.defaultInitializable X &&
    L.satisfiesAll [lval "a" X] [.yields (.un .deref (.var "a")) (.sameAs ((L.iterReferenceT X).getD X))] &&
    L.derivedFrom ((L.memberTypeNamed X "iterator_category").getD voidType) Tag.forward

/-- [forward.iterators]/2: the multi-pass guarantee: two dereferenceable
iterators `a`, `b` with `a == b` yield the same values and `++a == ++b`
(`MultiPassSem` in `Semantics.lean`). -/
def forwardMultipass {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) : Prop := CppStd.Iterators.Part02.IterModel.MultiPassSem m

/-- [forward.iterators]/2, /5, /6: the domain of `==` and the "same object"
characterization (`ForwardDomainSem`), and equality of value-initialized
iterators (`ValueInitEqualSem`). -/
def cpp17ForwardDomain {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) : Prop := IterModel.ForwardDomainSem m

/-- [forward.iterators]/2 note: `a == b` implies `++a == ++b` is the
defining property of forward iterators that input iterators lack. -/
theorem forward_multipass_eq {α β : Type} {m : IterModel α β} (h : CppStd.Iterators.Part02.IterModel.MultiPassSem m) {a b a' b' : α}
    (hab : m.eq a b = some true) (ha : m.preInc a = some a') (hb : m.preInc b = some b') :
    m.eq a' b' = some true := h.1 a b a' b' hab ha hb

/-! ## [bidirectional.iterators]: Table [cpp17bidirectionaliterator] -/

/-- Table [cpp17bidirectionaliterator]: `--a` (`X&`), `a--` (`X`), `*a--`. -/
def cpp17BidirectionalIteratorRows (L : Lang) (X : QualType) : List Row17 :=
  [ { expr := .un .preDec (.var "a"), type := some (.sameAs (lref X)), semantics := none, note := some "pre: there exists b such that a == ++b" }
  , { expr := .un .postDec (.var "a"), type := some (.sameAs X), semantics := none, note := none }
  , { expr := .un .deref (.un .postDec (.var "a")), type := some (.convertibleTo (lref ((iterValueT L X).getD X))), semantics := none, note := none } ]

/-- [bidirectional.iterators]/1: a class or pointer type `X` satisfies the
*cpp17-bidirectional-iterator* requirements if it satisfies the forward
iterator requirements and the table holds. -/
def cpp17BidirectionalIteratorFull (L : Lang) (X : QualType) : Bool :=
  cpp17ForwardIteratorRequirements L X && rowsHold L [lval "a" X] (cpp17BidirectionalIteratorRows L X)

/-! ## [random.access.iterators]: Table [cpp17randomaccessiterator] -/

/-- Table [cpp17randomaccessiterator] with difference type `D`:
`a + n`, `n + a`, `a - n`, `b - a`, `a[n]`, and the comparisons `a < b`, `a > b`, `a <= b`, `a >= b`. -/
def cpp17RandomAccessIteratorRows (X D : QualType) : List Row17 :=
  [ { expr := .bin .add (.var "a") (.var "n"), type := some (.sameAs X), semantics := none, note := none }
  , { expr := .bin .add (.var "n") (.var "a"), type := some (.sameAs X), semantics := none, note := none }
  , { expr := .bin .sub (.var "a") (.var "n"), type := some (.sameAs X), semantics := none, note := none }
  , { expr := .bin .sub (.var "b") (.var "a"), type := some (.sameAs D), semantics := none, note := some "pre: b is reachable from a" }
  , { expr := .index (.var "a") (.var "n"), type := some (.convertibleTo (lref X)), semantics := none, note := some "equivalent to *(a + n)" }
  , { expr := .bin .eq (.var "a") (.var "b"), type := some .booleanTestable, semantics := none, note := some "a < b, a > b, a <= b, a >= b are defined via b - a (see IterModel.lt)" } ]

/-- [random.access.iterators]/1: a class or pointer type `X` satisfies the
*cpp17-random-access-iterator* requirements if it satisfies the bidirectional
iterator requirements and the table holds. -/
def cpp17RandomAccessIteratorFull (L : Lang) (X : QualType) : Bool :=
  cpp17BidirectionalIteratorFull L X &&
    rowsHold L [lval "a" X, lval "b" X, xval "n" ((cpp17DifferenceType L X).getD voidType)] (cpp17RandomAccessIteratorRows X ((cpp17DifferenceType L X).getD voidType))

/-- [random.access.iterators]/2: the operational semantics of the random
access expressions with `D = difference_type`: `(a + n) + m == a + (n + m)`,
`(a + (n + m)) == ((a + n) + m)`, `a + 0 == a`, `a - n == a + (-n)`, `a[b] == *(a + b)`,
and the comparisons are total. -/
def cpp17RandomAccessSemantics {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) : Prop := CppStd.Iterators.Part02.IterModel.RandomAccessSem m

/-- [random.access.iterators]/2: `a < b` is `b - a > 0`; the other comparisons
are defined from it (`a > b` is `b < a`, `a <= b` is `!(b < a)`, `a >= b` is
`!(a < b)`). -/
theorem lt_def {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) (a b : α) : m.lt a b = decide ((m.sub b a).getD 0 > 0) := rfl

/-- [random.access.iterators]/2: in a model satisfying the random access
semantics, a reachable `b == a + n` is also reachable by `n` increments, and
`b + (-n) == a`. -/
theorem add_reach {α β : Type} {m : IterModel α β} (h : CppStd.Iterators.Part02.IterModel.RandomAccessSem m) (a b : α) (n : Nat)
    (hr : m.iterPreInc n (some a) = some b) : m.add a (Int.ofNat n) = some b ∧ m.add b (-(Int.ofNat n)) = some a :=
  ⟨(h.1 a b n hr).1, (h.1 a b n hr).2.2.1⟩

end CppStd.Iterators.Part02
