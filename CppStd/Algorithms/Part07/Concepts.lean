import CppStd.Core

/-!
# [special.mem.concepts] Special memory concepts

The exposition-only `nothrow-*` concepts. Each has a syntactic part (the
*constraint-expression* of the concept definition) and semantic
requirements ("models ... only if no exceptions are thrown from ...").
The standard iterator and range concepts they build on are owned by
[iterator.concepts] and [range.req]; they are parameters here.
-/

namespace CppStd.Algorithms.Part07

/-- `remove_reference_t<T>` ([meta.trans.ref], owning subclause): the
referred-to (possibly cv-qualified) type, or `T` itself. -/
def removeReference : CppType → QualType
  | .reference _ q => q
  | t => .unqual t

/-- `remove_cvref_t<T>` ([meta.trans.other], owning subclause): remove a
reference, then top-level cv-qualifiers. -/
def removeCvref (t : CppType) : CppType := (removeReference t).ty

/-- `is_lvalue_reference_v<T>` ([meta.unary.cat], owning subclause). -/
def isLvalueReference : CppType → Bool
  | .reference .lvalue _ => true
  | _ => false

/-- Operations on iterators that the semantic requirements of
[special.mem.concepts] mention. -/
inductive IterOp where
  | increment | copyConstruct | moveConstruct | copyAssign | moveAssign | indirection
  | decrement
  | comparison | minus | plus | minusAssign | plusAssign | subscript
  deriving Repr, DecidableEq

/-- Operations on a sentinel/iterator pair that [special.mem.concepts]/4
and /6 mention. -/
inductive SentOp where
  | copyConstruct | moveConstruct | copyAssign | moveAssign | comparison
  | minus
  deriving Repr, DecidableEq

/-- What [special.mem.concepts] needs to know about a pair of types `S`,
`I`: whether the standard concepts of [iterator.concept.sentinel] and
[iterator.concept.sizedsentinel] hold (parameters owned there), and which
operations on valid values may throw. -/
structure SentinelModel where
  /-- `sentinel_for<S, I>`. -/
  sentinelFor : Prop
  /-- `sized_sentinel_for<S, I>`. -/
  sizedSentinelFor : Prop
  mayThrow : SentOp → Prop

/-- What [special.mem.concepts] needs to know about an iterator type `I`:
the standard iterator concepts it models ([iterator.concepts], owning
subclause), `iter_reference_t<I>`, `iter_value_t<I>`, which operations on
valid iterators may throw, and `I` used as its own sentinel. -/
structure IterModel where
  inputIterator : Prop
  forwardIterator : Prop
  bidirectionalIterator : Prop
  randomAccessIterator : Prop
  /-- `iter_reference_t<I>`. -/
  reference : CppType
  /-- `iter_value_t<I>`. -/
  value : CppType
  mayThrow : IterOp → Prop
  /-- The pair `<I, I>`. -/
  self : SentinelModel

/-- What [special.mem.concepts] needs to know about a range type `R`
([range.range], [range.sized], owning subclauses). -/
structure RangeModel where
  /-- `range<R>`. -/
  range : Prop
  /-- `sized_range<R>`. -/
  sizedRange : Prop
  /-- `iterator_t<R>`. -/
  iter : IterModel
  /-- The pair `<sentinel_t<R>, iterator_t<R>>`. -/
  sent : SentinelModel
  beginMayThrow : Prop
  endMayThrow : Prop
  sizeMayThrow : Prop

/-- The operations [special.mem.concepts]/2 requires not to throw. -/
def nothrowInputIteratorOps : List IterOp :=
  [.increment, .copyConstruct, .moveConstruct, .copyAssign, .moveAssign, .indirection]

/-- The operations [special.mem.concepts]/4 requires not to throw. -/
def nothrowSentinelOps : List SentOp :=
  [.copyConstruct, .moveConstruct, .copyAssign, .moveAssign, .comparison]

/-- The operations [special.mem.concepts]/10 requires not to throw. -/
def nothrowRandomAccessOps : List IterOp :=
  [.comparison, .minus, .plus, .minusAssign, .plusAssign, .subscript]

/-- [special.mem.concepts]/1: the *constraint-expression* of
*`nothrow-input-iterator`*:
`input_iterator<I> && is_lvalue_reference_v<iter_reference_t<I>> &&
same_as<remove_cvref_t<iter_reference_t<I>>, iter_value_t<I>>`. -/
def NothrowInputIterator.Satisfied (I : IterModel) : Prop :=
  I.inputIterator ∧ isLvalueReference I.reference = true ∧ removeCvref I.reference = I.value

/-- [special.mem.concepts]/1–2: `I` models *`nothrow-input-iterator`*:
the constraints hold and no exceptions are thrown from increment, copy
construction, move construction, copy assignment, move assignment, or
indirection through valid iterators. -/
def NothrowInputIterator (I : IterModel) : Prop :=
  NothrowInputIterator.Satisfied I ∧ ∀ op ∈ nothrowInputIteratorOps, ¬ I.mayThrow op

/-- [special.mem.concepts]/4: `S` and `I` model *`nothrow-sentinel-for`*:
`sentinel_for<S, I>`, and no exceptions are thrown from copy construction,
move construction, copy assignment, move assignment, or comparisons
between valid values of type `I` and `S`. -/
def NothrowSentinelFor (S : SentinelModel) : Prop :=
  S.sentinelFor ∧ ∀ op ∈ nothrowSentinelOps, ¬ S.mayThrow op

/-- [special.mem.concepts]/6: *`nothrow-sized-sentinel-for`*:
*`nothrow-sentinel-for`*`<S, I> && sized_sentinel_for<S, I>`, and no
exceptions are thrown from the `-` operator. -/
def NothrowSizedSentinelFor (S : SentinelModel) : Prop :=
  NothrowSentinelFor S ∧ S.sizedSentinelFor ∧ ¬ S.mayThrow .minus

/-- [special.mem.concepts]/8: *`nothrow-input-range`*:
`range<R> && `*`nothrow-input-iterator`*`<iterator_t<R>> &&
`*`nothrow-sentinel-for`*`<sentinel_t<R>, iterator_t<R>>`, and no
exceptions are thrown from calls to `ranges::begin` and `ranges::end`. -/
def NothrowInputRange (R : RangeModel) : Prop :=
  R.range ∧ NothrowInputIterator R.iter ∧ NothrowSentinelFor R.sent ∧
    ¬ R.beginMayThrow ∧ ¬ R.endMayThrow

/-- [special.mem.concepts]/9: *`nothrow-forward-iterator`*:
*`nothrow-input-iterator`*`<I> && forward_iterator<I> &&
`*`nothrow-sentinel-for`*`<I, I>`. No further semantic requirement. -/
def NothrowForwardIterator (I : IterModel) : Prop :=
  NothrowInputIterator I ∧ I.forwardIterator ∧ NothrowSentinelFor I.self

/-- [special.mem.concepts] (after /9, no paragraph number): *`nothrow-forward-range`*:
*`nothrow-input-range`*`<R> && `*`nothrow-forward-iterator`*`<iterator_t<R>>`. -/
def NothrowForwardRange (R : RangeModel) : Prop :=
  NothrowInputRange R ∧ NothrowForwardIterator R.iter

/-- [special.mem.concepts]/10: *`nothrow-bidirectional-iterator`*:
*`nothrow-forward-iterator`*`<I> && bidirectional_iterator<I>`, and no
exceptions are thrown from decrementing valid iterators. -/
def NothrowBidirectionalIterator (I : IterModel) : Prop :=
  NothrowForwardIterator I ∧ I.bidirectionalIterator ∧ ¬ I.mayThrow .decrement

/-- [special.mem.concepts] (after /10): *`nothrow-bidirectional-range`*. -/
def NothrowBidirectionalRange (R : RangeModel) : Prop :=
  NothrowForwardRange R ∧ NothrowBidirectionalIterator R.iter

/-- [special.mem.concepts]/11: *`nothrow-random-access-iterator`*:
*`nothrow-bidirectional-iterator`*`<I> && random_access_iterator<I> &&
`*`nothrow-sized-sentinel-for`*`<I, I>`, and no exceptions are thrown from
comparisons of valid iterators, or the `-`, `+`, `-=`, `+=`, `[]`
operators on valid values of type `I` and `iter_difference_t<I>`. -/
def NothrowRandomAccessIterator (I : IterModel) : Prop :=
  NothrowBidirectionalIterator I ∧ I.randomAccessIterator ∧ NothrowSizedSentinelFor I.self ∧
    ∀ op ∈ nothrowRandomAccessOps, ¬ I.mayThrow op

/-- [special.mem.concepts] (after /11): *`nothrow-random-access-range`*. -/
def NothrowRandomAccessRange (R : RangeModel) : Prop :=
  NothrowBidirectionalRange R ∧ NothrowRandomAccessIterator R.iter

/-- [special.mem.concepts]/12: *`nothrow-sized-random-access-range`*:
*`nothrow-random-access-range`*`<R> && sized_range<R>`, and no exceptions
are thrown from the call to `ranges::size`. -/
def NothrowSizedRandomAccessRange (R : RangeModel) : Prop :=
  NothrowRandomAccessRange R ∧ R.sizedRange ∧ ¬ R.sizeMayThrow

/-! ### Consequences -/

/-- [special.mem.concepts]/1: a *`nothrow-input-iterator`*'s reference type
is an lvalue reference to (possibly cv-qualified) `iter_value_t<I>`. -/
theorem NothrowInputIterator.reference_eq {I : IterModel} (h : NothrowInputIterator I) :
    ∃ cv, I.reference = .reference .lvalue (.mk cv I.value) := by
  obtain ⟨⟨_, hl, hv⟩, _⟩ := h
  cases hr : I.reference with
  | reference k q =>
    rw [hr] at hl hv
    cases k with
    | lvalue =>
      cases q with
      | mk cv ty => exact ⟨cv, by simp [removeCvref, removeReference, QualType.ty] at hv; rw [hv]⟩
    | rvalue => simp [isLvalueReference] at hl
  | _ => rw [hr] at hl; simp [isLvalueReference] at hl

/-- [special.mem.concepts]/1: a *`nothrow-input-iterator`* is an
`input_iterator`. -/
theorem NothrowInputIterator.inputIterator {I : IterModel} (h : NothrowInputIterator I) :
    I.inputIterator := h.1.1

/-- [special.mem.concepts]/6: subsumption. -/
theorem NothrowSizedSentinelFor.toSentinel {S : SentinelModel} (h : NothrowSizedSentinelFor S) :
    NothrowSentinelFor S := h.1

/-- [special.mem.concepts]/9: subsumption. -/
theorem NothrowForwardIterator.toInput {I : IterModel} (h : NothrowForwardIterator I) :
    NothrowInputIterator I := h.1

/-- [special.mem.concepts]/10: subsumption. -/
theorem NothrowBidirectionalIterator.toForward {I : IterModel}
    (h : NothrowBidirectionalIterator I) : NothrowForwardIterator I := h.1

/-- [special.mem.concepts]/11: subsumption. -/
theorem NothrowRandomAccessIterator.toBidirectional {I : IterModel}
    (h : NothrowRandomAccessIterator I) : NothrowBidirectionalIterator I := h.1

/-- [special.mem.concepts]/11: a *`nothrow-random-access-iterator`* is, in
particular, a *`nothrow-input-iterator`*. -/
theorem NothrowRandomAccessIterator.toInput {I : IterModel}
    (h : NothrowRandomAccessIterator I) : NothrowInputIterator I := h.1.1.1

/-- [special.mem.concepts]: the range concepts form the same chain. -/
theorem NothrowSizedRandomAccessRange.toInputRange {R : RangeModel}
    (h : NothrowSizedRandomAccessRange R) : NothrowInputRange R := h.1.1.1.1

/-- [special.mem.concepts]: a *`nothrow-forward-range`*'s iterator is a
*`nothrow-forward-iterator`*, and likewise up the chain. -/
theorem NothrowSizedRandomAccessRange.iter {R : RangeModel}
    (h : NothrowSizedRandomAccessRange R) : NothrowRandomAccessIterator R.iter := h.1.2

/-- [special.mem.concepts]/11 with /2, /4, /6, /10: the complete set of
iterator operations that a *`nothrow-random-access-iterator`* guarantees
not to throw: every `IterOp`. -/
theorem NothrowRandomAccessIterator.no_throw {I : IterModel}
    (h : NothrowRandomAccessIterator I) (op : IterOp) : ¬ I.mayThrow op := by
  obtain ⟨⟨⟨⟨_, hi⟩, _, _⟩, _, hd⟩, _, _, hr⟩ := h
  cases op
  case decrement => exact hd
  case increment | copyConstruct | moveConstruct | copyAssign | moveAssign | indirection =>
    exact hi _ (by simp [nothrowInputIteratorOps])
  all_goals exact hr _ (by simp [nothrowRandomAccessOps])

/-! ### Examples -/

/-- Sentinel model of a pair of object pointers `<T*, T*>`: nothing throws. -/
def pointerSentinel : SentinelModel :=
  { sentinelFor := True, sizedSentinelFor := True, mayThrow := fun _ => False }

/-- Iterator model of the object pointer `T*`, with `iter_reference_t` =
`T&` and `iter_value_t` = `T`: a contiguous iterator none of whose
operations throws. -/
def pointerIter (T : CppType) : IterModel :=
  { inputIterator := True, forwardIterator := True, bidirectionalIterator := True,
    randomAccessIterator := True,
    reference := .reference .lvalue (.unqual T), value := T,
    mayThrow := fun _ => False, self := pointerSentinel }

/-- [special.mem.concepts]: `T*` models every `nothrow-*-iterator` concept. -/
theorem pointerIter_nothrowRandomAccess (T : CppType) :
    NothrowRandomAccessIterator (pointerIter T) := by
  have hs : NothrowSentinelFor pointerSentinel := ⟨trivial, fun _ _ h => h⟩
  have hi : NothrowInputIterator (pointerIter T) := ⟨⟨trivial, rfl, rfl⟩, fun _ _ h => h⟩
  exact ⟨⟨⟨hi, trivial, hs⟩, trivial, id⟩, trivial, ⟨hs, trivial, id⟩, fun _ _ h => h⟩

/-- An iterator whose `iter_reference_t` is a prvalue type (a proxy
iterator such as `iota_view`'s) is an `input_iterator` but does not satisfy
*`nothrow-input-iterator`* ([special.mem.concepts]/1), whatever it
throws. -/
theorem prvalueIter_not_nothrowInput (I : IterModel)
    (h : isLvalueReference I.reference = false) : ¬ NothrowInputIterator I := by
  intro hn
  have := hn.1.2.1
  rw [h] at this
  cases this

/-- An iterator whose increment may throw does not model
*`nothrow-input-iterator`* ([special.mem.concepts]/2), although the
concept's constraints may be satisfied. -/
theorem throwingIncrement_not_nothrowInput (I : IterModel) (h : I.mayThrow .increment) :
    ¬ NothrowInputIterator I :=
  fun hn => hn.2 .increment (by simp [nothrowInputIteratorOps]) h

/-- [special.mem.concepts]/3 (note; likewise /5, /7, /9): the concept
"allows some `input_iterator` operations to throw exceptions": an iterator
whose comparison may throw still models *`nothrow-input-iterator`*. -/
theorem nothrowInput_allows_throwing_comparison (T : CppType) :
    ∃ I : IterModel, NothrowInputIterator I ∧ I.mayThrow .comparison :=
  ⟨{ pointerIter T with mayThrow := fun op => op = .comparison },
    ⟨⟨trivial, rfl, rfl⟩, fun op hop h => by subst h; simp [nothrowInputIteratorOps] at hop⟩,
    rfl⟩

end CppStd.Algorithms.Part07
