import CppStd.Iterators.Part02.Lang

/-!
# Associated types: [incrementable.traits], [readable.traits], [iterator.traits]

The traits templates are computed from the language oracle: member lookup,
expression typing and the C++17 iterator concepts of [iterator.traits]/2.
Program-defined specializations are oracles; the primary templates and the
partial specializations written in the draft are computed here, in the
order in which the draft lists them.
-/

namespace CppStd.Iterators.Part02

open CppStd

/-! ## Placeholders: tags ([iterator.syn]) and fundamental members -/

/- Entity ids reserved for the standard iterator tag classes. -/
namespace Tag
def of (n : Nat) : QualType := QualType.unqual (.class_ ⟨n⟩)
/-- `input_iterator_tag`. -/
def input : QualType := of 1001
/-- `output_iterator_tag`. -/
def output : QualType := of 1002
/-- `forward_iterator_tag`. -/
def forward : QualType := of 1003
/-- `bidirectional_iterator_tag`. -/
def bidirectional : QualType := of 1004
/-- `random_access_iterator_tag`. -/
def randomAccess : QualType := of 1005
/-- `contiguous_iterator_tag`. -/
def contiguous : QualType := of 1006

/-- The tag hierarchy of [iterator.syn]: each tag derives from the previous
one, so `derived_from<ITER_CONCEPT(I), input_iterator_tag>` holds for every
category ([iterator.concept.input], [iterator.concept.forward], …). This
is the `derived_from` oracle restricted to the tag classes. -/
def derivesFrom (L : Lang) : QualType → QualType → Bool := fun a b =>
  L.derivedFrom a b || sameQualType a b
  || sameQualType a forward && sameQualType b input
  || sameQualType a bidirectional && (sameQualType b forward || sameQualType b input)
  || sameQualType a randomAccess &&
    (sameQualType b bidirectional || sameQualType b forward || sameQualType b input)
  || sameQualType a contiguous &&
    (sameQualType b randomAccess || sameQualType b bidirectional || sameQualType b forward || sameQualType b input)
end Tag

/-- `ptrdiff_t` under the implementation. -/
def Lang.ptrdiff (L : Lang) : QualType := QualType.unqual (.fundamental L.ptrdiffT)

/-- `void`. -/
def voidType : QualType := QualType.unqual (.fundamental .void)

/-- `T&`. -/
def lref (T : QualType) : QualType := QualType.unqual (.reference .lvalue T)

/-- `T&&`. -/
def rref (T : QualType) : QualType := QualType.unqual (.reference .rvalue T)

/-- `T*` where `T` is an object type: the argument form of the pointer partial
specializations of the traits templates. -/
def isObjectPointer (T : QualType) : Bool :=
  match QualType.ty T with
  | .pointer p => isObject p
  | _ => false

/-- The pointee of a pointer type. -/
def pointee (T : QualType) : QualType :=
  match QualType.ty T with
  | .pointer p => p
  | _ => T

/-! ## [incrementable.traits] -/

/-- `incrementable_traits<T>::difference_type` for a cv-unqualified `T`, from
the partial specializations in the order of the synopsis: `T*` (with
`is_object_v<T>`), then `T` with `T::difference_type`, then `T` with `a - b`
of integral type (giving `make_signed_t<decltype(a - b)>`). -/
def incrementableTraitsBody (L : Lang) (T : QualType) : Option QualType :=
  if isObjectPointer T then
    some L.ptrdiff
  else
    match L.memberTypeNamed T "difference_type" with
    | some d => some d
    | none =>
      match L.exprType [lval "a" T, lval "b" T] (.bin .sub (.var "a") (.var "b")) with
      | some (r, _) => if isIntegral r then makeSigned r else none
      | none => none

/-- `incrementable_traits<U>::difference_type` for a cv-unqualified `U`: a
program-defined specialization ([incrementable.traits]/3), else the partial
specializations of the synopsis. -/
def incrementableTraitsUnqualified (L : Lang) (U : QualType) : Option QualType :=
  (L.incrementableTraitsSpec U).orElse fun _ => incrementableTraitsBody L U

/-- `incrementable_traits<T>::difference_type` ([incrementable.traits]/1):
program-defined specializations win; a cv-qualified `T` selects the
`const I` partial specialization, which inherits from `incrementable_traits<I>`. -/
def incrementableTraitsDifference (L : Lang) (T : QualType) : Option QualType :=
  (L.incrementableTraitsSpec T).orElse fun _ =>
    if QualType.cv T != CV.none then incrementableTraitsUnqualified L T.removeCV
    else incrementableTraitsBody L T

/-- [incrementable.traits]/1: for a type `WI` that models
`weakly_incrementable`, `iter_difference_t<WI>` is defined and is the
difference type; this is witnessed by the computation above for every
type whose difference type exists. -/
theorem incrementableTraitsDifference_const {L : Lang} {T : QualType} (hc : QualType.cv T != CV.none)
    (hs : L.incrementableTraitsSpec T = none) :
    incrementableTraitsDifference L T = incrementableTraitsUnqualified L T.removeCV := by
  unfold incrementableTraitsDifference
  rw [hs]
  simp only [Option.orElse]
  rw [ite_eq_left hc]

/-! ## [readable.traits] -/

/-- The exposition-only `cond-value-type<T>`: has `value_type = remove_cv_t<T>`
iff `is_object_v<T>`. -/
def condValueType (T : QualType) : Option QualType := if isObject T then some T.removeCV else none

theorem condValueType_strips_cv {T v : QualType} (h : condValueType T = some v) : QualType.cv v = CV.none := by
  unfold condValueType at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact cv_removeCV T
  · simp at h

/-- The exposition-only concept `has-member-value-type<T>`: `typename T::value_type` is valid. -/
def hasMemberValueType (L : Lang) (T : QualType) : Bool := (L.memberTypeNamed T "value_type").isSome

/-- The exposition-only concept `has-member-element-type<T>`. -/
def hasMemberElementType (L : Lang) (T : QualType) : Bool := (L.memberTypeNamed T "element_type").isSome

/-- `indirectly_readable_traits<T>::value_type` for a `T` that is not an array
or pointer: the member-type partial specializations in the synopsis's order.
When both members exist, the partial specialization requiring
`same_as<remove_cv_t<T::element_type>, remove_cv_t<T::value_type>` is the most
specialized and is chosen when it holds; otherwise the unconstrained
"both members" specialization is chosen and has no member. -/
def readableTraitsMembers (L : Lang) (T : QualType) : Option QualType :=
  match L.memberTypeNamed T "value_type", L.memberTypeNamed T "element_type" with
  | some v, none => condValueType v
  | none, some e => condValueType e
  | some v, some e => if sameQualType v.removeCV e.removeCV then condValueType v else none
  | none, none => none

/-- `indirectly_readable_traits<U>::value_type` for a cv-unqualified `U`: a
program-defined specialization ([readable.traits]/3), else the partial
specializations of the synopsis: `T*` (giving `cond-value-type<T>`), arrays
(`remove_cv_t<remove_extent_t<I>>`), then the member forms. -/
def readableTraitsUnqualified (L : Lang) (U : QualType) : Option QualType :=
  (L.indirectlyReadableTraitsSpec U).orElse fun _ =>
    match QualType.ty U with
    | .pointer p => condValueType p
    | .array _ _ => some (removeExtent U).removeCV
    | _ => readableTraitsMembers L U

/-- `indirectly_readable_traits<T>::value_type` ([readable.traits]/1): a
cv-qualified `T` selects the `const I` specialization, which inherits from
`indirectly_readable_traits<I>`. -/
def indirectlyReadableTraitsValue (L : Lang) (T : QualType) : Option QualType :=
  (L.indirectlyReadableTraitsSpec T).orElse fun _ =>
    if QualType.cv T != CV.none then readableTraitsUnqualified L T.removeCV
    else
      match QualType.ty T with
      | .pointer p => condValueType p
      | .array _ _ => some (removeExtent T).removeCV
      | _ => readableTraitsMembers L T

/-- [readable.traits]/4 (note): a legacy output iterator declaring `value_type`
as an alias for `void` has no associated value type: `cond-value-type<void>`
has no member, so it is not `indirectly_readable`. -/
theorem condValueType_void : condValueType voidType = none := by
  unfold condValueType isObject voidType; rfl

/-- A program-defined type whose only member type is `value_type = void`
([readable.traits]/4) has no value type; one with `element_type = int`
([readable.traits]/5, a smart pointer to `int`) has value type `int`. -/
def langWithMembers (members : List (String × QualType)) (id : EntityId) : Lang :=
  { memberType := fun i n => if i == id then members.lookup n else none }

example : readableTraitsMembers (langWithMembers [("value_type", voidType)] (EntityId.mk 7)) (Tag.of 7) = none ∧
    readableTraitsMembers (langWithMembers [("element_type", QualType.unqual (.fundamental .int))] (EntityId.mk 7))
      (Tag.of 7) = some (QualType.unqual (.fundamental .int)) := by
  refine ⟨?_, ?_⟩
  · unfold readableTraitsMembers langWithMembers
    simp only [Lang.memberTypeNamed, Tag.of, QualType.unqual, QualType.ty, beq_iff_eq, ite_eq_left rfl, List.lookup,
      condValueType_void]
    rfl
  · unfold readableTraitsMembers langWithMembers
    simp only [Lang.memberTypeNamed, Tag.of, QualType.unqual, QualType.ty, beq_iff_eq, ite_eq_left rfl, List.lookup,
      condValueType, isObject, QualType.removeCV, CppType.isObjectType, CppType.isFunction, CppType.isReference,
      CppType.isVoid, ite_eq_left]
    rfl

/-- [readable.traits]/5 (note): a smart pointer to `void` declares
`element_type = void`, so `cond-value-type<void>` has no member and the
type is not `indirectly_readable`. -/
example : readableTraitsMembers (langWithMembers [("element_type", voidType)] (EntityId.mk 7)) (Tag.of 7) = none := by
  unfold readableTraitsMembers langWithMembers
  simp only [Lang.memberTypeNamed, Tag.of, QualType.unqual, QualType.ty, beq_iff_eq, ite_eq_left rfl, List.lookup,
    condValueType_void]
  rfl

/-! ## [iterator.traits]/2: the C++17 iterator concepts -/

/-- Exposition-only concept `cpp17-iterator`. -/
def cpp17Iterator (L : Lang) (I : QualType) : Bool :=
  L.copyable I && L.satisfiesAll [lval "i" I]
    [ .yields (.deref (.var "i")) .canReference
    , .yields (.preInc (.var "i")) (.sameAs (lref I))
    , .yields (.deref (.postInc (.var "i"))) .canReference ]

/-- Exposition-only concept `cpp17-input-iterator`. -/
def cpp17InputIterator (L : Lang) (I : QualType) : Bool :=
  cpp17Iterator L I && L.equalityComparable I &&
    (incrementableTraitsDifference L I).isSome && (indirectlyReadableTraitsValue L I).isSome &&
    (L.iterReferenceT I).isSome &&
    (L.commonReference (rref ((L.iterReferenceT I).getD I))
      (lref ((indirectlyReadableTraitsValue L I).getD I))).isSome &&
    (L.commonReference (rref ((L.typeOf [lval "i" I] (.deref (.postInc (.var "i")))).getD I))
      (lref ((indirectlyReadableTraitsValue L I).getD I))).isSome &&
    signedIntegral ((incrementableTraitsDifference L I).getD I)

/-- Exposition-only concept `cpp17-forward-iterator`. -/
def cpp17ForwardIterator (L : Lang) (I : QualType) : Bool :=
  cpp17InputIterator L I && L.constructibleFrom I [] &&
    isLvalueReference ((L.iterReferenceT I).getD I) &&
    sameQualType (removeCVRef ((L.iterReferenceT I).getD I)) ((indirectlyReadableTraitsValue L I).getD I) &&
    L.satisfiesAll [lval "i" I]
      [ .yields (.postInc (.var "i")) (.convertibleTo (lref (I.addCV CV.c)))
      , .yields (.deref (.postInc (.var "i"))) (.sameAs ((L.iterReferenceT I).getD I)) ]

/-- Exposition-only concept `cpp17-bidirectional-iterator`. -/
def cpp17BidirectionalIterator (L : Lang) (I : QualType) : Bool :=
  cpp17ForwardIterator L I && L.satisfiesAll [lval "i" I]
    [ .yields (.preDec (.var "i")) (.sameAs (lref I))
    , .yields (.postDec (.var "i")) (.convertibleTo (lref (I.addCV CV.c)))
    , .yields (.deref (.postDec (.var "i"))) (.sameAs ((L.iterReferenceT I).getD I)) ]

/-- Exposition-only concept `cpp17-random-access-iterator`. -/
def cpp17RandomAccessIterator (L : Lang) (I : QualType) : Bool :=
  cpp17BidirectionalIterator L I && L.totallyOrdered I &&
    L.satisfiesAll [lval "i" I, lval "n" ((incrementableTraitsDifference L I).getD I)]
      [ .yields (.bin .addAssign (.var "i") (.var "n")) (.sameAs (lref I))
      , .yields (.bin .subAssign (.var "i") (.var "n")) (.sameAs (lref I))
      , .yields (.bin .add (.var "i") (.var "n")) (.sameAs I)
      , .yields (.bin .add (.var "n") (.var "i")) (.sameAs I)
      , .yields (.bin .sub (.var "i") (.var "n")) (.sameAs I)
      , .yields (.bin .sub (.var "i") (.var "i")) (.sameAs ((incrementableTraitsDifference L I).getD I))
      , .yields (.index (.var "i") (.var "n")) (.convertibleTo ((L.iterReferenceT I).getD I)) ]

/-- The C++17 concepts are ordered by strength, as their names suggest. -/
theorem cpp17RandomAccess_bidirectional {L : Lang} {I : QualType} (h : cpp17RandomAccessIterator L I = true) :
    cpp17BidirectionalIterator L I = true := by
  simp only [cpp17RandomAccessIterator, Bool.and_eq_true] at h
  exact h.1.1
theorem cpp17Bidirectional_forward {L : Lang} {I : QualType} (h : cpp17BidirectionalIterator L I = true) :
    cpp17ForwardIterator L I = true := by
  simp only [cpp17BidirectionalIterator, Bool.and_eq_true] at h; exact h.1
theorem cpp17Forward_input {L : Lang} {I : QualType} (h : cpp17ForwardIterator L I = true) :
    cpp17InputIterator L I = true := by
  simp only [cpp17ForwardIterator, Bool.and_eq_true] at h; exact h.1.1.1.1
theorem cpp17Input_iterator {L : Lang} {I : QualType} (h : cpp17InputIterator L I = true) :
    cpp17Iterator L I = true := by
  simp only [cpp17InputIterator, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1

/-! ## [iterator.traits]/3–5: members of the specializations -/

/-- /3, first bullet: `I` has valid member types `difference_type`,
`value_type`, `reference` and `iterator_category`. -/
def hasFourMemberTypes (L : Lang) (I : QualType) : Bool :=
  (L.memberTypeNamed I "difference_type").isSome && (L.memberTypeNamed I "value_type").isSome &&
    (L.memberTypeNamed I "reference").isSome && (L.memberTypeNamed I "iterator_category").isSome

/-- `I::pointer` if it is valid, otherwise `void`. -/
def pointerOrVoid (L : Lang) (I : QualType) : QualType := (L.memberTypeNamed I "pointer").getD voidType

/-- The `iterator_category` of the second bullet of /3 when `I::iterator_category`
is invalid: the tag of the strongest C++17 concept `I` satisfies. -/
def cpp17Category (L : Lang) (I : QualType) : QualType :=
  if cpp17RandomAccessIterator L I then Tag.randomAccess
  else if cpp17BidirectionalIterator L I then Tag.bidirectional
  else if cpp17ForwardIterator L I then Tag.forward
  else Tag.input

/-- The `iterator_category` of the second bullet of /3: `I::iterator_category`
when valid, otherwise `cpp17Category`. -/
def inputIteratorCategory (L : Lang) (I : QualType) : QualType :=
  (L.memberTypeNamed I "iterator_category").getD (cpp17Category L I)

/-- The members of a specialization `iterator_traits<I>` generated from the
primary template ([iterator.traits]/3). An absent member is `none`; the
"otherwise" case of the last bullet has no members at all. -/
def iteratorTraitsPrimary (L : Lang) (I : QualType) : IteratorTraits :=
  if hasFourMemberTypes L I then
    { iteratorCategory := L.memberTypeNamed I "iterator_category"
    , valueType := L.memberTypeNamed I "value_type"
    , differenceType := L.memberTypeNamed I "difference_type"
    , pointer := some (pointerOrVoid L I)
    , reference := L.memberTypeNamed I "reference" }
  else if cpp17InputIterator L I then
    { iteratorCategory := some (inputIteratorCategory L I)
    , valueType := indirectlyReadableTraitsValue L I
    , differenceType := incrementableTraitsDifference L I
    , pointer := some ((L.memberTypeNamed I "pointer").getD
        ((L.typeOf [lval "i" I] (.call .arrow [.var "i"])).getD voidType))
    , reference := some ((L.memberTypeNamed I "reference").getD ((L.iterReferenceT I).getD I)) }
  else if cpp17Iterator L I then
    { iteratorCategory := some Tag.output
    , valueType := some voidType
    , differenceType := some ((incrementableTraitsDifference L I).getD voidType)
    , pointer := some voidType
    , reference := some voidType }
  else {}

/-- /5: `iterator_traits<T*>` for object types `T`. -/
def iteratorTraitsPointer (L : Lang) (T : QualType) : IteratorTraits :=
  { iteratorConcept := some Tag.contiguous
  , iteratorCategory := some Tag.randomAccess
  , valueType := some T.removeCV
  , differenceType := some L.ptrdiff
  , pointer := some (QualType.unqual (.pointer T))
  , reference := some (lref T) }

/-- `iterator_traits<I>`: a program-defined explicit or partial specialization
([iterator.traits]/4), else the pointer partial specialization (/5), else the
primary template (/3). -/
def iteratorTraitsFor (L : Lang) (I : QualType) : IteratorTraits :=
  match L.iteratorTraitsSpec (QualType.removeCV I) with
  | some t => t
  | none =>
    if isObjectPointer I then iteratorTraitsPointer L (pointee I)
    else iteratorTraitsPrimary L I

/-- Whether `iterator_traits<I>` names a specialization generated from the
primary template of [iterator.traits]/3 (no program-defined specialization
and not the pointer partial specialization of /5). -/
def iteratorTraitsIsPrimary (L : Lang) (I : QualType) : Bool :=
  (L.iteratorTraitsSpec (QualType.removeCV I)).isNone && !isObjectPointer I

/-- For a pointer to an object type without a program-defined specialization,
`iterator_traits<T*>` is the pointer partial specialization. -/
theorem iteratorTraitsFor_pointer {L : Lang} {T : QualType} (ho : isObject T = true)
    (hs : L.iteratorTraitsSpec (QualType.removeCV (QualType.unqual (.pointer T))) = none) :
    iteratorTraitsFor L (QualType.unqual (.pointer T)) = iteratorTraitsPointer L T := by
  unfold iteratorTraitsFor
  rw [hs]
  simp only [isObjectPointer, pointee, QualType.ty, QualType.unqual, ho, ite_eq_left]

/-- `iter_difference_t<I>` ([incrementable.traits]/2): with `R = remove_cvref_t<I>`,
`incrementable_traits<R>::difference_type` when `iterator_traits<R>` names a
specialization generated from the primary template, and
`iterator_traits<R>::difference_type` otherwise. -/
def iterDifferenceT (L : Lang) (I : QualType) : Option QualType :=
  if iteratorTraitsIsPrimary L (removeCVRef I) then incrementableTraitsDifference L (removeCVRef I)
  else (iteratorTraitsFor L (removeCVRef I)).differenceType

/-- `iter_value_t<I>` ([readable.traits]/2): with `R = remove_cvref_t<I>`,
`indirectly_readable_traits<R>::value_type` when `iterator_traits<R>` is
primary, otherwise `iterator_traits<R>::value_type`. -/
def iterValueT (L : Lang) (I : QualType) : Option QualType :=
  if iteratorTraitsIsPrimary L (removeCVRef I) then indirectlyReadableTraitsValue L (removeCVRef I)
  else (iteratorTraitsFor L (removeCVRef I)).valueType

/-- [incrementable.traits]/3: a program-defined `incrementable_traits`
specialization supplies `iter_difference_t` when `iterator_traits` is primary. -/
theorem iterDifferenceT_spec {L : Lang} {I d : QualType} (h : L.incrementableTraitsSpec (removeCVRef I) = some d)
    (hp : iteratorTraitsIsPrimary L (removeCVRef I) = true) : iterDifferenceT L I = some d := by
  unfold iterDifferenceT incrementableTraitsDifference
  rw [ite_eq_left hp, h]
  rfl

/-- [readable.traits]/3: a program-defined `indirectly_readable_traits`
specialization supplies `iter_value_t` when `iterator_traits` is primary. -/
theorem iterValueT_spec {L : Lang} {I v : QualType} (h : L.indirectlyReadableTraitsSpec (removeCVRef I) = some v)
    (hp : iteratorTraitsIsPrimary L (removeCVRef I) = true) : iterValueT L I = some v := by
  unfold iterValueT indirectlyReadableTraitsValue
  rw [ite_eq_left hp, h]
  rfl

/-- A program-defined `iterator_traits` specialization ([iterator.traits]/4)
supplies both associated types. -/
theorem iterDifferenceT_of_spec {L : Lang} {I : QualType} {t : IteratorTraits}
    (h : L.iteratorTraitsSpec (removeCVRef I) = some t) : iterDifferenceT L I = t.differenceType := by
  unfold iterDifferenceT iteratorTraitsIsPrimary iteratorTraitsFor
  rw [show QualType.removeCV (removeCVRef I) = removeCVRef I from removeCV_idem _, h]
  simp only [Option.isNone, Bool.false_and, Bool.false_eq_true, ite_false]

theorem iterValueT_of_spec {L : Lang} {I : QualType} {t : IteratorTraits}
    (h : L.iteratorTraitsSpec (removeCVRef I) = some t) : iterValueT L I = t.valueType := by
  unfold iterValueT iteratorTraitsIsPrimary iteratorTraitsFor
  rw [show QualType.removeCV (removeCVRef I) = removeCVRef I from removeCV_idem _, h]
  simp only [Option.isNone, Bool.false_and, Bool.false_eq_true, ite_false]

/-- [iterator.traits]/4: an explicit or partial specialization may have a member
`iterator_concept` indicating conformance to the iterator concepts. -/
def iteratorConcept (L : Lang) (I : QualType) : Option QualType :=
  (L.iteratorTraitsSpec (removeCVRef I)).bind (fun t => t.iteratorConcept)

/-- The member types `iterator_traits<X>::difference_type` and
`::reference` named in [iterator.cpp17.general]/1. -/
def cpp17DifferenceType (L : Lang) (X : QualType) : Option QualType := (iteratorTraitsFor L X).differenceType
def cpp17Reference (L : Lang) (X : QualType) : Option QualType := (iteratorTraitsFor L X).reference

/-- [iterator.traits]/1: `iterator_traits<I>::pointer` is `void` for an
iterator of class type `I` that does not support `operator->`
(second bullet of /3). -/
theorem pointer_void_if_no_arrow {L : Lang} {I : QualType} (h₁ : ¬ hasFourMemberTypes L I = true)
    (hi : cpp17InputIterator L I = true) (hp : L.memberTypeNamed I "pointer" = none)
    (ha : L.typeOf [lval "i" I] (.call .arrow [.var "i"]) = none) :
    (iteratorTraitsPrimary L I).pointer = some voidType := by
  unfold iteratorTraitsPrimary
  rw [ite_eq_right h₁, ite_eq_left hi]
  simp [hp, ha]

/-- /1: `iterator_traits<I>::pointer` names `I::pointer` when that qualified-id
is valid and denotes a type (second bullet of /3). -/
theorem pointer_of_member {L : Lang} {I p : QualType} (h₁ : ¬ hasFourMemberTypes L I = true)
    (hi : cpp17InputIterator L I = true) (hp : L.memberTypeNamed I "pointer" = some p) :
    (iteratorTraitsPrimary L I).pointer = some p := by
  unfold iteratorTraitsPrimary
  rw [ite_eq_right h₁, ite_eq_left hi]
  simp [hp]

/-- The last bullet of /3: a type that is not a C++17 iterator gets a
specialization without members. -/
theorem no_members_if_not_iterator {L : Lang} {I : QualType} (h₁ : ¬ hasFourMemberTypes L I = true)
    (hi : ¬ cpp17InputIterator L I = true) (hc : ¬ cpp17Iterator L I = true) :
    iteratorTraitsPrimary L I = {} := by
  unfold iteratorTraitsPrimary
  rw [ite_eq_right h₁, ite_eq_right hi, ite_eq_right hc]

/-- [iterator.traits]/5: the pointer partial specialization has the six listed
members. -/
example (L : Lang) (T : QualType) :
    (iteratorTraitsPointer L T).iteratorCategory = some Tag.randomAccess ∧
    (iteratorTraitsPointer L T).valueType = some T.removeCV ∧
    (iteratorTraitsPointer L T).differenceType = some L.ptrdiff ∧
    (iteratorTraitsPointer L T).pointer = some (QualType.unqual (.pointer T)) ∧
    (iteratorTraitsPointer L T).reference = some (lref T) ∧
    (iteratorTraitsPointer L T).iteratorConcept = some Tag.contiguous :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### [readable.traits]/5 and [iterator.traits]/3,/6: examples on pointers -/

/-- The object type `T` is its own `cond-value-type`. -/
theorem condValueType_object {T : QualType} (ho : isObject T = true) : condValueType T = some T.removeCV := by
  simp [condValueType, ho]

/-- [readable.traits]/5 (example): for a pointer type `T*` to an object type,
`iter_value_t<T*>` is `remove_cv_t<T>` and `iter_difference_t<T*>` is
`ptrdiff_t`, since `iterator_traits<T*>` is the pointer specialization
(`iteratorTraitsFor_pointer`). -/
theorem iterValueT_pointer {L : Lang} {T : QualType} (ho : isObject T = true)
    (hs : L.iteratorTraitsSpec (QualType.removeCV (QualType.unqual (.pointer T))) = none) :
    (iteratorTraitsFor L (QualType.unqual (.pointer T))).valueType = some T.removeCV := by
  rw [iteratorTraitsFor_pointer ho hs]
  rfl

/-- [iterator.traits]/6 note: `iterator_traits<T*>` (the pointer specialization) has
`iterator_category = random_access_iterator_tag`, `reference = T&`,
`pointer = T*` and `difference_type = ptrdiff_t`. -/
theorem iteratorTraitsFor_pointer_members {L : Lang} {T : QualType} (ho : isObject T = true)
    (hs : L.iteratorTraitsSpec (QualType.removeCV (QualType.unqual (.pointer T))) = none) :
    (iteratorTraitsFor L (QualType.unqual (.pointer T))).iteratorCategory = some Tag.randomAccess ∧
      (iteratorTraitsFor L (QualType.unqual (.pointer T))).reference = some (lref T) ∧
      (iteratorTraitsFor L (QualType.unqual (.pointer T))).differenceType = some L.ptrdiff := by
  rw [iteratorTraitsFor_pointer ho hs]
  exact ⟨rfl, rfl, rfl⟩

/-- [iterator.traits]/6: implementations may add members of type `constexpr bool`
named `is_*` to `iterator_traits` specializations; the primary template has
none. -/
def extraTraitMembers (L : Lang) (X : QualType) : List String :=
  (L.iteratorTraitsSpec (QualType.removeCV X)).map (fun _ => []) |>.getD []

/-- [iterator.traits]/3 last bullet: a type `X` with no nested types and no
`iterator_traits` specialization, that is not a pointer, has an
`iterator_traits<X>` with no members (the empty class) unless it satisfies
the cpp17 input iterator exposition concept; in that case the members are
computed as in [iterator.traits]/3.1. -/
theorem no_members_if_not_iterator_primary (L : Lang) {X : QualType}
    (hn : hasFourMemberTypes L X = false) (hi : cpp17InputIterator L X = false)
    (hc : cpp17Iterator L X = false) : iteratorTraitsPrimary L X = default := by
  simp only [iteratorTraitsPrimary, hn, hi, hc, reduceIte]
  rfl

end CppStd.Iterators.Part02
