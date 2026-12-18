import CppStd.Iterators.Part02.Cust
import CppStd.Iterators.Part02.IndirectCallable
import CppStd.Iterators.Part02.Semantics

/-!
# [alg.req]: algorithm requirements — `indirectly_movable`, `indirectly_copyable`,
`indirectly_swappable`, `indirectly_comparable`, `permutable`, `mergeable`, `sortable`
-/

namespace CppStd.Iterators.Part02

open CppStd

/-- [alg.req.general]/1: several algorithms require the types of objects to
satisfy the concepts in this subclause; they are `CppStd.Requirement`s on
program-supplied types and are checked at compile time (ill-formed on failure). -/
def algReqRequirement (L : Lang) (holds : Bool) : CppStd.Requirement :=
  { holds := holds = true, onViolation := .illFormed }

/-- [alg.req.indirectmove]/1.1: the concept `indirectly_movable<I, Out>`:
`indirectly_readable<I>`, `indirectly_writable<Out, iter_rvalue_reference_t<I>>`. Covers [alg.req.ind.move]/1. -/
def indirectlyMovable (L : Lang) (I Out : QualType) : Bool :=
  indirectlyReadable L I && indirectlyWritable L Out ((iterRvalueReferenceT L I).getD I)

/-- [alg.req.indirectmove]/2: the concept `indirectly_movable_storable<I, Out>`:
`indirectly_movable`, `indirectly_writable<Out, iter_value_t<I>>` and
`movable<iter_value_t<I>>`. -/
def indirectlyMovableStorable (L : Lang) (I Out : QualType) : Bool :=
  indirectlyMovable L I Out && indirectlyWritable L Out ((iterValueT L I).getD I) &&
    Lang.movable L ((iterValueT L I).getD I) &&
    L.constructibleFrom ((iterValueT L I).getD I) [(iterRvalueReferenceT L I).getD I]

/-- [alg.req.indirectcopy]/1.1: `indirectly_copyable<I, Out>`:
  Covers [alg.req.ind.copy]/1.
`indirectly_readable<I>`, `indirectly_writable<Out, iter_reference_t<I>>`. -/
def indirectlyCopyable (L : Lang) (I Out : QualType) : Bool :=
  indirectlyReadable L I && indirectlyWritable L Out ((L.iterReferenceT I).getD I)

/-- [alg.req.indirectcopy]/2: `indirectly_copyable_storable<I, Out>`:
`indirectly_copyable`, `indirectly_writable<Out, iter_value_t<I>>` and
`copyable<iter_value_t<I>>`. -/
def indirectlyCopyableStorable (L : Lang) (I Out : QualType) : Bool :=
  indirectlyCopyable L I Out && indirectlyWritable L Out (lref ((iterValueT L I).getD I)) &&
    indirectlyWritable L Out ((lref ((iterValueT L I).getD I)).addCV CV.c) &&
    Lang.copyable L ((iterValueT L I).getD I) &&
    L.constructibleFrom ((iterValueT L I).getD I) [(L.iterReferenceT I).getD I] &&
    L.constructibleFrom ((iterValueT L I).getD I) [((L.iterReferenceT I).getD I).addCV CV.c]

/-- [alg.req.ind.swap]/1: `indirectly_swappable<I1, I2 = I1>`:
`indirectly_readable<I1, I2>` and
`requires(const I1 i1, const I2 i2) { ranges::iter_swap(i1, i1); ranges::iter_swap(i2, i2);
ranges::iter_swap(i1, i2); ranges::iter_swap(i2, i1); }`. -/
def indirectlySwappable (L : Lang) (I1 I2 : QualType) : Bool :=
  indirectlyReadable L I1 && indirectlyReadable L I2 &&
    L.satisfiesAll [lval "i1" (I1.addCV CV.c), lval "i2" (I2.addCV CV.c)]
      [ .valid (.call .rangesIterSwap [.var "i1", .var "i1"])
      , .valid (.call .rangesIterSwap [.var "i2", .var "i2"])
      , .valid (.call .rangesIterSwap [.var "i1", .var "i2"])
      , .valid (.call .rangesIterSwap [.var "i2", .var "i1"]) ]

/-- [alg.req.ind.swap]/1: a type swappable with itself is indirectly readable. -/
theorem indirectlySwappable_self {L : Lang} {I : QualType} (h : indirectlySwappable L I I = true) :
    indirectlyReadable L I = true := by
  simp only [indirectlySwappable, Bool.and_eq_true] at h
  exact h.1.1

/-- [alg.req.indirectswap]/2: `ranges::iter_swap` is the primitive by which
algorithms exchange the elements denoted by two iterators: under the second
bullet of [iterator.cust.swap]/3 it is `ranges::swap(*E1, *E2)`. -/
theorem iterSwapExpand_swap_bullet {L : Lang} {moveBullet : QualType → QualType → Bool} {ctx : Ctx} {E1 E2 : Expr}
    (ha : iterSwapAdlOk L ctx E1 E2 = false) (hs : iterSwapSwapBullet L ctx E1 E2 = true) :
    iterSwapExpand L moveBullet ctx E1 E2 = some (.call .rangesSwap [.un .deref E1, .un .deref E2]) := by
  unfold iterSwapExpand
  rw [ha, hs]
  simp

/-- [iterator.cust.swap]/3, third bullet: when neither the ADL nor the swap
bullet applies but `moveBullet` holds, the expression is the single
assignment `*E1 = iter_move(E2)` (with the old value of `*E1` saved first by
`iter-exchange-move`). -/
theorem iterSwapExpand_move_bullet {L : Lang} {moveBullet : QualType → QualType → Bool} {ctx : Ctx} {E1 E2 : Expr}
    (ha : iterSwapAdlOk L ctx E1 E2 = false) (hs : iterSwapSwapBullet L ctx E1 E2 = false)
    (hm : moveBullet ((L.typeOf ctx E1).getD voidType) ((L.typeOf ctx E2).getD voidType) = true) :
    iterSwapExpand L moveBullet ctx E1 E2 = some (.bin .assign (.un .deref E1) (.call .rangesIterMove [E2])) := by
  unfold iterSwapExpand
  rw [ha, hs, hm]
  simp

/-- [alg.req.indirectcomp]/1: `indirectly_comparable<I1, I2, Pred, Proj1, Proj2>`:
`indirect_binary_predicate<Pred, projected<I1, Proj1>, projected<I2, Proj2>>`. -/
def indirectlyComparable (L : Lang) (I1 I2 Pred Proj1 Proj2 : QualType) : Bool :=
  indirectBinaryPredicateProjected L Pred I1 I2 Proj1 Proj2

/-- `indirect_strict_weak_order<R, projected<I1, P1>, projected<I2, P2>>`: a
strict weak order on the two projected reference types. -/
def indirectStrictWeakOrderProjected (L : Lang) (R I1 I2 P1 P2 : QualType) : Bool :=
  L.strictWeakOrder R (lref (removeCVRef P1)) (lref (removeCVRef P2))

/-- [alg.req.permutable]/1: `permutable<I>`:
`forward_iterator<I> && indirectly_movable_storable<I, I> && indirectly_swappable<I, I>`. -/
def permutable (L : Lang) (I : QualType) : Bool :=
  forwardIterator L I && indirectlyMovableStorable L I I && indirectlySwappable L I I

/-- [alg.req.mergeable]/1: `mergeable<I1, I2, Out, R = ranges::less, P1 = identity, P2 = identity>`:
input iterators `I1`, `I2`, `weakly_incrementable<Out>`, `indirectly_copyable<I1, Out>`,
`indirectly_copyable<I2, Out>` and `indirect_strict_weak_order<R, projected<I1, P1>, projected<I2, P2>>`. -/
def mergeable (L : Lang) (I1 I2 Out R P1 P2 : QualType) : Bool :=
  inputIterator L I1 && inputIterator L I2 && weaklyIncrementable L Out &&
    indirectlyCopyable L I1 Out && indirectlyCopyable L I2 Out &&
    indirectStrictWeakOrderProjected L R I1 I2 P1 P2

/-- [alg.req.sortable]/1: `sortable<I, R = ranges::less, P = identity>`:
`permutable<I> && indirect_strict_weak_order<R, projected<I, P>>`. -/
def sortable (L : Lang) (I R P : QualType) : Bool :=
  permutable L I && indirectStrictWeakOrderProjected L R I I P P

/-- [alg.req.general]/2 note: `ranges::less` imposes `totally_ordered` on the
projected value types in addition to the constraints visible in the concepts'
bodies; this is a property of the library's `ranges::less` ([range.cmp]). -/
def rangesLessTotalOrder (L : Lang) (less : QualType) (I P : QualType) : Prop :=
  L.totallyOrdered (removeCVRef P) = true ∧
    ∀ a b : QualType, L.invokeResult less [lref (removeCVRef P), lref (removeCVRef P)] = some a →
      L.booleanTestable a = true

/-- Under that property of `ranges::less`, `sortable<I, ranges::less, P>` amounts to
`permutable<I>` plus the order on the projected values. -/
theorem sortable_ranges_less {L : Lang} {less I P : QualType} (hl : rangesLessTotalOrder L less I P)
    (hs : L.strictWeakOrder less (lref (removeCVRef P)) (lref (removeCVRef P)) = true)
    (hp : permutable L I = true) : sortable L I less P = true := by
  unfold sortable indirectStrictWeakOrderProjected
  simp only [hp, hs, Bool.and_true]

/-- [alg.req.ind.move]/2: `In` and `Out` model `indirectly_movable_storable<In, Out>` only if
after `iter_value_t<In> obj(ranges::iter_move(i));` `obj` equals the value
previously denoted by `*i`; if `iter_rvalue_reference_t<In>` is an rvalue
  Covers [alg.req.ind.move]/3.
reference type, the value denoted by `*i` is left valid but unspecified. -/
def MovableStorableSem {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) : Prop :=
  ∀ i v, m.read i = some v → ∀ o', m.write i v = some o' → m.read o' = some v ∧ m.derefable o' = m.derefable i

/-- [alg.req.ind.copy]/2: the same condition for a copy through an intermediate
  Covers [alg.req.ind.copy]/3.
object `iter_value_t<In> obj(*i);`; the source is unchanged. -/
def CopyableStorableSem {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) : Prop :=
  ∀ i v, m.read i = some v → ∀ o', m.write i v = some o' → m.read o' = some v ∧ m.read i = some v

/-- Copying through an intermediate object preserves the source; moving does not. -/
theorem copyable_storable_of_copy {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) (h : CopyableStorableSem m) (i : α) (v : β) (hr : m.read i = some v) :
    ∀ o', m.write i v = some o' → m.read i = some v := fun o' hw => (h i v hr o' hw).2

/-! ### Consequences among the [alg.req] concepts -/

/-- [alg.req.ind.move]/2: storable implies movable. -/
theorem indirectlyMovableStorable_movable {L : Lang} {I Out : QualType} (h : indirectlyMovableStorable L I Out = true) :
    indirectlyMovable L I Out = true := by
  simp only [indirectlyMovableStorable, Bool.and_eq_true] at h
  exact h.1.1.1

/-- [alg.req.ind.move]/2: storable implies `constructible_from<iter_value_t<In>, iter_rvalue_reference_t<In>>`. -/
theorem indirectlyMovableStorable_constructible {L : Lang} {I Out : QualType} (h : indirectlyMovableStorable L I Out = true) :
    L.constructibleFrom ((iterValueT L I).getD I) [(iterRvalueReferenceT L I).getD I] = true := by
  simp only [indirectlyMovableStorable, Bool.and_eq_true] at h
  exact h.2

/-- [alg.req.ind.copy]/2: storable implies copyable. -/
theorem indirectlyCopyableStorable_copyable {L : Lang} {I Out : QualType} (h : indirectlyCopyableStorable L I Out = true) :
    indirectlyCopyable L I Out = true := by
  simp only [indirectlyCopyableStorable, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- [alg.req.ind.copy]/2: storable implies writable with `const iter_value_t<In>&`. -/
theorem indirectlyCopyableStorable_const_writable {L : Lang} {I Out : QualType} (h : indirectlyCopyableStorable L I Out = true) :
    indirectlyWritable L Out ((lref ((iterValueT L I).getD I)).addCV CV.c) = true := by
  simp only [indirectlyCopyableStorable, Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- [alg.req.sortable]/1: sortable implies permutable. -/
theorem sortable_permutable {L : Lang} {I R P : QualType} (h : sortable L I R P = true) :
    permutable L I = true := by
  simp only [sortable, Bool.and_eq_true] at h
  exact h.1

/-- [alg.req.permutable]/1: permutable implies forward iterator, movable-storable and swappable with itself. -/
theorem permutable_parts {L : Lang} {I : QualType} (h : permutable L I = true) :
    forwardIterator L I = true ∧ indirectlyMovableStorable L I I = true ∧ indirectlySwappable L I I = true := by
  simp only [permutable, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- [alg.req.mergeable]/1: mergeable implies both inputs are input iterators and `Out` is weakly incrementable. -/
theorem mergeable_inputs {L : Lang} {I1 I2 Out R P1 P2 : QualType} (h : mergeable L I1 I2 Out R P1 P2 = true) :
    inputIterator L I1 = true ∧ inputIterator L I2 = true := by
  simp only [mergeable, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩

theorem mergeable_out_winc {L : Lang} {I1 I2 Out R P1 P2 : QualType} (h : mergeable L I1 I2 Out R P1 P2 = true) :
    weaklyIncrementable L Out = true := by
  simp only [mergeable, Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- [alg.req.ind.cmp]/1: `indirectly_comparable` is a binary predicate on the projected references. -/
theorem indirectlyComparable_predicate {L : Lang} {I1 I2 R P1 P2 : QualType} (h : indirectlyComparable L I1 I2 R P1 P2 = true) :
    indirectBinaryPredicateProjected L R I1 I2 P1 P2 = true := h

/-- [alg.req.sortable]/1 note: `ranges::sort` requires `sortable<I, ranges::less, identity>`. -/
def sortableWithLess (L : Lang) (less I : QualType) : Bool := sortable L I less voidType

/-- [iterator.cust.swap]/3, third bullet: `T1`, `T2` model
`indirectly_movable_storable<T1, T2>` and `indirectly_movable_storable<T2, T1>`. -/
def iterSwapMoveBullet (L : Lang) (T1 T2 : QualType) : Bool :=
  indirectlyMovableStorable L T1 T2 && indirectlyMovableStorable L T2 T1

/-- `ranges::iter_swap` with the third bullet's condition from [alg.req.ind.move]. -/
def iterSwapExpandAlg (L : Lang) (ctx : Ctx) (E1 E2 : Expr) : Option Expr :=
  iterSwapExpand L (iterSwapMoveBullet L) ctx E1 E2

end CppStd.Iterators.Part02
