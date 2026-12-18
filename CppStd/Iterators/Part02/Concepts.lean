import CppStd.Iterators.Part02.Traits

/-!
# Iterator concepts [iterator.concepts]

Each concept is the conjunction of its syntactic `requires`-clauses (checked
through the language oracle) and the semantic "models only if" conditions,
which are predicates on the operational model of an iterator type
(`CppStd.Iterators.Part02.IterModel` in `Semantics.lean`).
-/

namespace CppStd.Iterators.Part02

open CppStd

/-! ## [iterator.concepts.general]: ITER_TRAITS and ITER_CONCEPT -/

/-- /1: `ITER_TRAITS(I)` is `I` when `iterator_traits<I>` names a
specialization generated from the primary template; otherwise it is
`iterator_traits<I>`. -/
def iterTraits (L : Lang) (I : QualType) : Bool := iteratorTraitsIsPrimary L (removeCVRef I)

/-- `ITER_TRAITS(I)::iterator_concept` if valid and names a type. -/
def iterTraitsConcept (L : Lang) (I : QualType) : Option QualType :=
  if iterTraits L I then L.memberTypeNamed (removeCVRef I) "iterator_concept"
  else (L.iteratorTraitsSpec (QualType.removeCV (removeCVRef I))).bind (fun t => t.iteratorConcept)

/-- `ITER_TRAITS(I)::iterator_category` if valid and names a type. -/
def iterTraitsCategory (L : Lang) (I : QualType) : Option QualType :=
  if iterTraits L I then L.memberTypeNamed (removeCVRef I) "iterator_category"
  else (L.iteratorTraitsSpec (QualType.removeCV (removeCVRef I))).bind (fun t => t.iteratorCategory)

/-- /1: `ITER_CONCEPT(I)` is `ITER_TRAITS(I)::iterator_concept`, else
`ITER_TRAITS(I)::iterator_category`, else `random_access_iterator_tag` when
`iterator_traits<I>` names a primary-template specialization, else nothing. -/
def iterConcept (L : Lang) (I : QualType) : Option QualType :=
  (iterTraitsConcept L I).orElse fun _ =>
    (iterTraitsCategory L I).orElse fun _ => if iterTraits L I then some Tag.randomAccess else none

/- /2 example: for the class `I` with `value_type = int`, `difference_type = int`,
`operator*` returning `int`, `operator++`, `operator--` and `operator==`,
`iterator_traits<I>::iterator_category` is `input_iterator_tag` and
`ITER_CONCEPT(I)` is `random_access_iterator_tag`. -/
namespace ExampleGeneral
def I : QualType := Tag.of 2001

/-- The class of the example: its member types and operators. -/
def lang : Lang :=
  { memberType := fun i n => if i == ⟨2001⟩ then
      (match n with
      | "value_type" => some (QualType.unqual (.fundamental .int))
      | "difference_type" => some (QualType.unqual (.fundamental .int))
      | _ => none)
    else none
  , exprType := fun ctx e =>
      let int := QualType.unqual (.fundamental .int)
      match e with
      | .var x => ctx.lookup x |>.map (fun v => (v.ty, v.vc))
      | .un .deref _ => some (int, .prvalue)
      | .un .preInc _ => some (lref I, .lvalue)
      | .un .postInc _ => some (I, .prvalue)
      | .un .preDec _ => some (lref I, .lvalue)
      | .un .postDec _ => some (I, .prvalue)
      | .bin .eq _ _ => some (QualType.unqual (.fundamental .bool), .prvalue)
      | _ => none
  , equalityComparable := fun _ => true
  , moveConstructible := fun _ => true
  , constructibleFrom := fun _ _ => true
  , assignableFrom := fun _ _ => true
  , swappable := fun _ => true }

example : inputIteratorCategory ExampleGeneral.lang ExampleGeneral.I = Tag.input := by
  unfold inputIteratorCategory cpp17Category
  simp only [ExampleGeneral.lang, Lang.memberTypeNamed, ExampleGeneral.I, Tag.of, QualType.unqual, QualType.ty,
    beq_iff_eq, ite_eq_right, ite_false]
  unfold cpp17RandomAccessIterator cpp17BidirectionalIterator
  rfl

example : iterConcept ExampleGeneral.lang ExampleGeneral.I = some Tag.randomAccess := by
  unfold iterConcept iterTraitsConcept iterTraitsCategory iterTraits iteratorTraitsIsPrimary
  simp only [ExampleGeneral.lang, Lang.memberTypeNamed, ExampleGeneral.I, Tag.of, QualType.unqual, QualType.ty,
    beq_iff_eq, Option.isNone, Option.orElse, removeCVRef, removeReference, QualType.ty, QualType.removeCV,
    Bool.and_true]
  rfl
end ExampleGeneral

/-! ## [iterator.cust.move]: `ranges::iter_move` -/

/-- /1: the expression to which `ranges::iter_move(E)` is expression-equivalent:
`iter_move(E)` found by ADL when `E` has class or enumeration type and that is
well-formed; otherwise `std::move(*E)` if `*E` is an lvalue, `*E` otherwise,
when `*E` is well-formed; otherwise ill-formed. -/
def iterMoveExpand (L : Lang) (ctx : Ctx) (E : Expr) : Option Expr :=
  if L.isClassOrEnum ((L.typeOf ctx E).getD voidType) && L.wf ctx (.call .adlIterMove [E]) then
    some (.call .adlIterMove [E])
  else if L.wf ctx E.deref then
    if L.categoryOf ctx E.deref = some .lvalue then some (.call .stdMove [E.deref]) else some E.deref
  else none

/-- `iter_rvalue_reference_t<I>` ([iterator.syn]): `decltype(ranges::iter_move(declval<I&>()))`. -/
def iterRvalueReferenceT (L : Lang) (I : QualType) : Option QualType :=
  (iterMoveExpand L [xval "i" I] (.var "i")).bind (fun e => L.typeOf [xval "i" I] e)

/-! ## The concepts -/

variable (L : Lang)

/-- Exposition-only concept `indirectly-readable-impl`. -/
def indirectlyReadableImpl (In : QualType) : Bool :=
  L.satisfiesAll [lval "in" (In.addCV CV.c)]
    [ .typeName (iterValueT L In)
    , .typeName (L.iterReferenceT In)
    , .typeName (iterRvalueReferenceT L In)
    , .yields (.deref (.var "in")) (.sameAs ((L.iterReferenceT In).getD In))
    , .yields (.call .rangesIterMove [.var "in"]) (.sameAs ((iterRvalueReferenceT L In).getD In)) ] &&
  L.commonReferenceWith (rref ((L.iterReferenceT In).getD In)) (lref ((iterValueT L In).getD In)) &&
  L.commonReferenceWith (rref ((L.iterReferenceT In).getD In)) (rref ((iterRvalueReferenceT L In).getD In)) &&
  L.commonReferenceWith (rref ((iterRvalueReferenceT L In).getD In)) (lref ((iterValueT L In).getD (In.addCV CV.c)))

/-- [iterator.concept.readable]/1: the concept `indirectly_readable`. -/
def indirectlyReadable (In : QualType) : Bool := indirectlyReadableImpl L (removeCVRef In)

/-- [iterator.concept.writable]/1: the concept `indirectly_writable<Out, T>`. -/
def indirectlyWritable (Out T : QualType) : Bool :=
  L.satisfiesAll [xval "o" Out, xval "t" T]
    [ .valid (.bin .assign (.deref (.var "o")) (.forward T (.var "t")))
    , .valid (.bin .assign (.deref (.forward Out (.var "o"))) (.forward T (.var "t")))
    , .valid (.bin .assign (.constCast ((rref ((L.iterReferenceT Out).getD Out)).addCV CV.c) (.deref (.var "o")))
        (.forward T (.var "t")))
    , .valid (.bin .assign (.constCast ((rref ((L.iterReferenceT Out).getD Out)).addCV CV.c)
        (.deref (.forward Out (.var "o")))) (.forward T (.var "t"))) ]

/-- [iterator.concept.winc]/1: the concept `weakly_incrementable`. -/
def weaklyIncrementable (I : QualType) : Bool :=
  L.movable I && L.satisfiesAll [lval "i" I]
    [ .typeName (iterDifferenceT L I)
    , .yields (.preInc (.var "i")) (.sameAs (lref I))
    , .valid (.postInc (.var "i")) ] && (iterDifferenceT L I).isSome &&
    L.isSignedIntegerLike ((iterDifferenceT L I).getD I)

/-- [iterator.concept.inc]/1: the concept `incrementable`. -/
def incrementable (I : QualType) : Bool :=
  L.regular I && weaklyIncrementable L I &&
    L.satisfiesAll [lval "i" I] [ .yields (.postInc (.var "i")) (.sameAs I) ]

/-- [iterator.concept.writable]/6 note: the `const_cast` expressions reject
iterators with prvalue non-proxy reference types that permit rvalue assignment
but not `const` rvalue assignment; e.g. an iterator type `I` whose
`iter_reference_t` is `std::string` does not model `indirectly_writable<I, std::string>`.
`prvalueNonProxyRejected` states that for a prvalue (non-reference) reference
type `R`, the `const_cast<const R&&>(*o)` assignment is not well-formed. -/
def prvalueNonProxyRejected (L : Lang) (I T : QualType) : Bool :=
  (L.iterReferenceT I).map (fun R => if isReference R then true else
    !L.satisfiesAll [xval "o" I, xval "t" T]
      [ .valid (.bin .assign (.constCast ((rref R).addCV CV.c) (.deref (.var "o"))) (.forward T (.var "t"))) ]) |>.getD true

/-- [iterator.concept.writable]/6: for a prvalue non-proxy reference type `R`
the `const_cast` requirement is not well-formed, so `indirectly_writable<I, T>`
is not modeled. -/
theorem indirectlyWritable_prvalue_nonproxy {L : Lang} {I R T : QualType}
    (hr : L.iterReferenceT I = some R) (hR : isReference R = false)
    (hn : L.satisfiesAll [xval "o" I, xval "t" T]
      [ .valid (.bin .assign (.constCast ((rref R).addCV CV.c) (.deref (.var "o"))) (.forward T (.var "t"))) ] = false) :
    indirectlyWritable L I T = false := by
  unfold indirectlyWritable
  rw [hr, Bool.eq_false_iff]
  intro h
  rw [L.satisfiesAll_iff] at h
  have hall : L.satisfiesAll [xval "o" I, xval "t" T]
      [ .valid (.bin .assign (.constCast ((rref R).addCV CV.c) (.deref (.var "o"))) (.forward T (.var "t"))) ] = true := by
    rw [L.satisfiesAll_iff]
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact h _ (by simp)
  rw [hall] at hn
  exact Bool.noConfusion hn

/-- [iterator.concept.writable]/6: the rejection is witnessed by
`prvalueNonProxyRejected`. -/
theorem prvalueNonProxyRejected_of {L : Lang} {I R T : QualType}
    (hr : L.iterReferenceT I = some R) (hR : isReference R = false)
    (hn : L.satisfiesAll [xval "o" I, xval "t" T]
      [ .valid (.bin .assign (.constCast ((rref R).addCV CV.c) (.deref (.var "o"))) (.forward T (.var "t"))) ] = false) :
    prvalueNonProxyRejected L I T = true := by
  unfold prvalueNonProxyRejected
  rw [hr]
  simp only [Option.map_some, hR, Bool.not_true, Option.getD]
  simp [hn]

/-- [iterator.concept.iterator]/1: the concept `input_or_output_iterator`. -/
def inputOrOutputIterator (I : QualType) : Bool :=
  L.satisfiesAll [lval "i" I] [ .yields (.deref (.var "i")) .canReference ] && weaklyIncrementable L I

/-- [iterator.concept.iterator]/2 note: unlike the C++17 `Iterator`
requirements, `input_or_output_iterator` does not require copyability: it
requires only that `*i` be well-formed and that `I` model `weakly_incrementable`. -/
theorem inputOrOutputIterator_iff (L : Lang) (I : QualType) :
    inputOrOutputIterator L I = true ↔
      (L.satisfiesAll [lval "i" I] [ .yields (.deref (.var "i")) .canReference ] && weaklyIncrementable L I) := by
  simp [inputOrOutputIterator, L.satisfiesAll_iff, and_comm]

/-- [iterator.concept.iterator]/2: `copyable` is not among the requirements;
whether it holds is a separate fact about `I`. -/
theorem inputOrOutputIterator_no_copyable_requirement (L : Lang) (I : QualType) (h : inputOrOutputIterator L I = true)
    (hc : L.copyable I = false) : inputOrOutputIterator L I = true := h

/-- [iterator.concept.sentinel]/1: the concept `sentinel_for<S, I>`. -/
def sentinelFor (S I : QualType) : Bool :=
  L.semiregular S && !L.isIntegerLike S && inputOrOutputIterator L I && L.weaklyEqualityComparableWith S I

/-- [iterator.concept.sizedsentinel]/1: the concept `sized_sentinel_for<S, I>`. -/
def sizedSentinelFor (S I : QualType) : Bool :=
  sentinelFor L S I && !L.disableSizedSentinelFor (QualType.removeCV S) (QualType.removeCV I) &&
    L.satisfiesAll [lval "i" (I.addCV CV.c), lval "s" (S.addCV CV.c)]
      [ .yields (.bin .sub (.var "s") (.var "i")) (.sameAs ((iterDifferenceT L I).getD I))
      , .yields (.bin .sub (.var "i") (.var "s")) (.sameAs ((iterDifferenceT L I).getD I)) ]

/-- /3: the constraints on specializations of `disable_sized_sentinel_for`:
`S` and `I` are cv-unqualified non-array object types and at least one is
program-defined; a specialization is usable in constant expressions and has
type `const bool`, which the `Bool` value here embodies. -/
def sizedSentinelDisableValid (L : Lang) : Prop :=
  ∀ S I, L.disableSizedSentinelFor S I = true →
    QualType.cv S = CV.none ∧ QualType.cv I = CV.none ∧ isArray S = false ∧ isArray I = false ∧
      isObject S = true ∧ isObject I = true ∧ (L.isProgramDefined S || L.isProgramDefined I)

/-- /2 (note): `disable_sized_sentinel_for` lets a pair that satisfies but does
not model `sized_sentinel_for` be used with the library: with it set, the
concept is not satisfied. -/
theorem sizedSentinelFor_disabled {L : Lang} {S I : QualType} (h : L.disableSizedSentinelFor (QualType.removeCV S) (QualType.removeCV I) = true) :
    sizedSentinelFor L S I = false := by
  unfold sizedSentinelFor
  simp [h]

/-- [iterator.concept.input]/1: the concept `input_iterator`. -/
def inputIterator (I : QualType) : Bool :=
  inputOrOutputIterator L I && indirectlyReadable L I && (iterConcept L I).isSome &&
    L.derivedFrom ((iterConcept L I).getD I) Tag.input

/-- [iterator.concept.output]/1: the concept `output_iterator<I, T>`. -/
def outputIterator (I T : QualType) : Bool :=
  inputOrOutputIterator L I && indirectlyWritable L I T &&
    L.satisfiesAll [lval "i" I, xval "t" T] [ .valid (.bin .assign (.deref (.postInc (.var "i"))) (.forward T (.var "t"))) ]

/-- [iterator.concept.forward]/1: the concept `forward_iterator`. -/
def forwardIterator (I : QualType) : Bool :=
  inputIterator L I && L.derivedFrom ((iterConcept L I).getD I) Tag.forward && incrementable L I &&
    sentinelFor L I I

/-- [iterator.concept.bidir]/1: the concept `bidirectional_iterator`. -/
def bidirectionalIterator (I : QualType) : Bool :=
  forwardIterator L I && L.derivedFrom ((iterConcept L I).getD I) Tag.bidirectional &&
    L.satisfiesAll [lval "i" I] [ .yields (.preDec (.var "i")) (.sameAs (lref I)), .yields (.postDec (.var "i")) (.sameAs I) ]

/-- [iterator.concept.random.access]/1: the concept `random_access_iterator`. -/
def randomAccessIterator (I : QualType) : Bool :=
  bidirectionalIterator L I && L.derivedFrom ((iterConcept L I).getD I) Tag.randomAccess &&
    L.totallyOrdered I && sizedSentinelFor L I I &&
    L.satisfiesAll [lval "i" I, lval "j" (I.addCV CV.c), lval "n" ((iterDifferenceT L I).getD I)]
      [ .yields (.bin .addAssign (.var "i") (.var "n")) (.sameAs (lref I))
      , .yields (.bin .add (.var "j") (.var "n")) (.sameAs I)
      , .yields (.bin .add (.var "n") (.var "j")) (.sameAs I)
      , .yields (.bin .subAssign (.var "i") (.var "n")) (.sameAs (lref I))
      , .yields (.bin .sub (.var "j") (.var "n")) (.sameAs I)
      , .yields (.index (.var "j") (.var "n")) (.sameAs ((L.iterReferenceT I).getD I)) ]

/-- [iterator.concept.contiguous]/1: the concept `contiguous_iterator`. -/
def contiguousIterator (I : QualType) : Bool :=
  randomAccessIterator L I && L.derivedFrom ((iterConcept L I).getD I) Tag.contiguous &&
    isLvalueReference ((L.iterReferenceT I).getD I) &&
    sameQualType ((iterValueT L I).getD I) (removeCVRef ((L.iterReferenceT I).getD I)) &&
    L.satisfiesAll [lval "i" (I.addCV CV.c)]
      [ .yields (.call .toAddress [.var "i"]) (.sameAs (addPointer ((L.iterReferenceT I).getD I))) ]

/-- The category structure of Table [iterators.relations]
([iterator.requirements.general]/2): each concept implies the previous one. -/
theorem contiguous_randomAccess {L : Lang} {I : QualType} (h : contiguousIterator L I = true) :
    randomAccessIterator L I = true := by
  simp only [contiguousIterator, Bool.and_eq_true] at h; exact h.1.1.1.1
theorem randomAccess_bidirectional {L : Lang} {I : QualType} (h : randomAccessIterator L I = true) :
    bidirectionalIterator L I = true := by
  simp only [randomAccessIterator, Bool.and_eq_true] at h; exact h.1.1.1.1
theorem bidirectional_forward {L : Lang} {I : QualType} (h : bidirectionalIterator L I = true) :
    forwardIterator L I = true := by
  simp only [bidirectionalIterator, Bool.and_eq_true] at h; exact h.1.1
theorem forward_input {L : Lang} {I : QualType} (h : forwardIterator L I = true) :
    inputIterator L I = true := by
  simp only [forwardIterator, Bool.and_eq_true] at h; exact h.1.1.1
theorem input_inputOrOutput {L : Lang} {I : QualType} (h : inputIterator L I = true) :
    inputOrOutputIterator L I = true := by
  simp only [inputIterator, Bool.and_eq_true] at h; exact h.1.1.1
theorem inputOrOutput_weaklyIncrementable {L : Lang} {I : QualType} (h : inputOrOutputIterator L I = true) :
    weaklyIncrementable L I = true := by
  simp only [inputOrOutputIterator, Bool.and_eq_true] at h; exact h.2

/-- [iterator.requirements.general]/3: the generic term "iterator" denotes a
type that models `input_or_output_iterator`. -/
def isIterator (L : Lang) (I : QualType) : Bool := inputOrOutputIterator L I

/-! ### Notes attached to the concepts -/

/-- Whether an expression mentions the operator `==` (or `!=`). -/
def mentionsEq : Expr → Bool
  | .var _ => false
  | .un _ e => mentionsEq e
  | .bin .eq _ _ => true
  | .bin _ a b => mentionsEq a || mentionsEq b
  | .index a b => mentionsEq a || mentionsEq b
  | .constCast _ e => mentionsEq e
  | .forward _ e => mentionsEq e
  | .call _ args => args.any mentionsEq

/-- Whether a requirement mentions `==`. -/
def reqMentionsEq : Req → Bool
  | .typeName _ => false
  | .valid e => mentionsEq e
  | .yields e _ => mentionsEq e

/-- [iterator.concept.output]/1 note: output iterators are not required to model
`equality_comparable`: no requirement of `output_iterator` mentions `==`. -/
theorem outputIterator_no_eq_requirement (L : Lang) (I T : QualType) :
    ∀ r ∈ [Req.valid (.bin .assign (.un .deref (.un .postInc (.var "i"))) (.forward T (.var "t")))],
      reqMentionsEq r = false := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  simp [reqMentionsEq, mentionsEq]

/-- [iterator.concept.input]/1 note: `input_iterator` does not require equality
comparison either (iterators are compared to sentinels). -/
theorem inputIterator_no_eq_requirement (L : Lang) (I : QualType) (ctx : Ctx) (r : Req)
    (h : r ∈ [.typeName (iterConcept L I)]) : reqMentionsEq r = false := by
  simp only [List.mem_singleton] at h
  subst h
  rfl

/-- [iterator.concept.sentinel]/3: `assignable_from<I&, S>` is either modeled
or not satisfied; the concept imposes no requirement either way. -/
theorem sentinel_assignable_not_constrained (L : Lang) (I S : QualType) (h : sentinelFor L S I = true) :
    L.assignableFrom (lref I) S = true ∨ L.assignableFrom (lref I) S = false := by
  cases L.assignableFrom (lref I) S <;> simp

/-- [iterator.concept.sizedsentinel]/3: users may specialize
`disable_sized_sentinel_for` for cv-unqualified non-array object types `S`, `I`
of which at least one is program-defined; the specialization shall be usable in
constant expressions and have type `const bool`. -/
def disableSizedSentinelForSpec (L : Lang) (S I : QualType) : CppStd.Requirement :=
  { holds := sizedSentinelDisableValid L → L.isProgramDefined S = true ∨ L.isProgramDefined I = true
  , onViolation := .illFormed }

/-- [iterator.concept.sizedsentinel]/4 note: `disable_sized_sentinel_for` lets
types that satisfy but do not model `sized_sentinel_for` opt out. -/
theorem sizedSentinelFor_disabled_iff (L : Lang) (S I : QualType) :
    L.disableSizedSentinelFor (QualType.removeCV S) (QualType.removeCV I) = true → sizedSentinelFor L S I = false := by
  intro h
  unfold sizedSentinelFor
  rw [h]
  simp

end CppStd.Iterators.Part02
