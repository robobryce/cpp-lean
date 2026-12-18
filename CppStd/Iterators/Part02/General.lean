import CppStd.Iterators.Part02.Semantics

/-!
# [iterator.requirements.general]: general iterator requirements
-/

namespace CppStd.Iterators.Part02

open CppStd

/-! ## /1–/3: categories, value type, writable types, difference type -/

/-- The six iterator categories ([iterator.requirements.general]/2). -/
inductive Category where
  | input | output | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

/-- Table [iterators.relations]: the containment among the categories,
"Contiguous → Random Access → Bidirectional → Forward → Input" and
"Forward → Output". -/
def relations : List (Category × Category) :=
  [(.contiguous, .randomAccess), (.randomAccess, .bidirectional), (.bidirectional, .forward),
    (.forward, .input), (.forward, .output)]

/-- /3: the concept corresponding to each category. -/
def Category.concept (L : Lang) : Category → QualType → Bool
  | .input => inputIterator L
  | .output => fun I => outputIterator L I ((L.iterReferenceT I).getD I)
  | .forward => forwardIterator L
  | .bidirectional => bidirectionalIterator L
  | .randomAccess => randomAccessIterator L
  | .contiguous => contiguousIterator L

/-- /1: the value type of an input iterator `I`: the object type `T` of `*i`. -/
def valueType (L : Lang) (I : QualType) : Option QualType := iterValueT L I

/-- /1: the types writable to an output iterator `I`: those `T` for which
`*i = o` is valid for values `o` of type `T`. -/
def writableType (L : Lang) (I T : QualType) : Bool := indirectlyWritable L I T

/-- /1: the difference type of an iterator `X`: the signed integer-like type
`iter_difference_t<X>`. -/
def differenceType (L : Lang) (X : QualType) : Option QualType := iterDifferenceT L X

/-- /1: an input iterator's value type is defined (it is computed by
`iter_value_t` from `indirectly_readable_traits`). -/
theorem value_type_defined {L : Lang} {I : QualType} (h : indirectlyReadable L I = true) :
    (iterValueT L (removeCVRef I)).isSome = true := by
  simp only [indirectlyReadable, indirectlyReadableImpl, Bool.and_eq_true] at h
  obtain ⟨h, _⟩ := h
  obtain ⟨h1, _⟩ := h
  have h₁ := (L.satisfiesAll_iff _ _).1 h1.1 (Req.typeName (iterValueT L (removeCVRef I))) (List.mem_cons_self (a := Req.typeName (iterValueT L (removeCVRef I))))
  simp only [Lang.satisfies] at h₁
  exact h₁

/-- /1: a weakly incrementable type's difference type is signed integer-like. -/
theorem difference_type_signed {L : Lang} {I : QualType} (h : weaklyIncrementable L I = true) :
    ∃ d, iterDifferenceT L I = some d ∧ L.isSignedIntegerLike d = true := by
  simp only [weaklyIncrementable, Bool.and_eq_true] at h
  cases hi : iterDifferenceT L I with
  | none => rw [hi] at h; simp at h
  | some d => rw [hi] at h; exact ⟨d, rfl, h.2⟩

/-! ## /4–/5: the category hierarchy, mutable and constant iterators -/

/-- /4: forward iterators meet all the requirements of input iterators,
bidirectional iterators those of forward iterators, random access iterators
those of bidirectional iterators and contiguous iterators those of random
access iterators: they can be used wherever the weaker category is specified. -/
theorem meets_weaker {L : Lang} {I : QualType} (c : Category) (h : c.concept L I = true) :
    ∀ c', (c, c') ∈ relations → c' ≠ Category.output → c'.concept L I = true := by
  cases c with
  | contiguous =>
    intro c' hc _
    cases c' <;> simp only [Category.concept] at h
    case input => exact forward_input (bidirectional_forward (randomAccess_bidirectional (contiguous_randomAccess h)))
    case output => exact absurd hc (by decide)
    case forward => exact bidirectional_forward (randomAccess_bidirectional (contiguous_randomAccess h))
    case bidirectional => exact randomAccess_bidirectional (contiguous_randomAccess h)
    case randomAccess => exact contiguous_randomAccess h
    case contiguous => exact absurd hc (by decide)
  | randomAccess =>
    intro c' hc _
    cases c' <;> simp only [Category.concept] at h
    case input => exact forward_input (bidirectional_forward (randomAccess_bidirectional h))
    case output => exact absurd hc (by decide)
    case forward => exact bidirectional_forward (randomAccess_bidirectional h)
    case bidirectional => exact randomAccess_bidirectional h
    case randomAccess => exact absurd hc (by decide)
    case contiguous => exact absurd hc (by decide)
  | bidirectional =>
    intro c' hc _
    cases c' <;> simp only [Category.concept] at h
    case input => exact forward_input (bidirectional_forward h)
    case output => exact absurd hc (by decide)
    case forward => exact bidirectional_forward h
    case bidirectional => exact absurd hc (by decide)
    case randomAccess => exact absurd hc (by decide)
    case contiguous => exact absurd hc (by decide)
  | forward =>
    intro c' hc hout
    cases c' <;> simp only [Category.concept] at h
    case input => exact forward_input h
    case output => exact absurd rfl hout
    case forward => exact absurd hc (by decide)
    case bidirectional => exact absurd hc (by decide)
    case randomAccess => exact absurd hc (by decide)
    case contiguous => exact absurd hc (by decide)
  | input | output =>
    intro c' hc
    cases c' <;> exact absurd hc (by decide)

/-- Table [iterators.relations], the arrow Forward → Output: a forward iterator
that is also writable models `output_iterator` with its reference type. -/
theorem mutable_forward_output {L : Lang} {I : QualType} (h : forwardIterator L I = true)
    (hw : indirectlyWritable L I ((L.iterReferenceT I).getD I) = true)
    (hs : L.satisfiesAll [lval "i" I, xval "t" ((L.iterReferenceT I).getD I)]
      [.valid (.bin .assign (.deref (.postInc (.var "i")))
        (.forward ((L.iterReferenceT I).getD I) (.var "t")))] = true) :
    outputIterator L I ((L.iterReferenceT I).getD I) = true := by
  simp only [outputIterator, Bool.and_eq_true]
  exact ⟨⟨input_inputOrOutput (forward_input h), hw⟩, hs⟩

/-- /5: an iterator that also meets the output iterator requirements is a
mutable iterator. -/
def mutableIterator (L : Lang) (I : QualType) : Prop := isIterator L I = true ∧ ∃ T, outputIterator L I T = true

/-- /5: a nonmutable iterator is a constant iterator. -/
def constantIterator (L : Lang) (I : QualType) : Prop := isIterator L I = true ∧ ¬ mutableIterator L I

theorem constant_iff_not_mutable {L : Lang} {I : QualType} (h : isIterator L I = true) :
    constantIterator L I ↔ ¬ mutableIterator L I := ⟨fun hc hm => hc.2 hm, fun hm => ⟨h, hm⟩⟩

/-! ## /6: the nested typedef-names -/

/-- /6: in addition to the requirements of this subclause, the nested
`typedef-name`s of [iterator.traits] shall be provided for the iterator type;
a violation is ill-formed. -/
def typedefsProvided (L : Lang) (X : QualType) : Bool :=
  ((iteratorTraitsFor L X).differenceType).isSome && ((iteratorTraitsFor L X).valueType).isSome &&
    ((iteratorTraitsFor L X).reference).isSome

/-- /6 as a requirement with its consequence. -/
def typedefRequirement (L : Lang) (X : QualType) : CppStd.Requirement :=
  { holds := typedefsProvided L X = true, onViolation := .illFormed }

/-- /6 note: the `typedef-name`s are provided either directly by the iterator
type (then `iterator_traits` picks them up: the first bullet of
[iterator.traits]/3) or by an `iterator_traits` specialization (/4). -/
theorem typedefs_direct {L : Lang} {X : QualType} (h : hasFourMemberTypes L X = true)
    (hs : L.iteratorTraitsSpec (QualType.removeCV X) = none) (hp : ¬ isObjectPointer X) :
    typedefsProvided L X = true := by
  simp only [typedefsProvided, iteratorTraitsFor, hs, ite_eq_right hp, ite_eq_left h, Bool.and_eq_true]
  have h4 : hasFourMemberTypes L X = true := h
  simp only [hasFourMemberTypes, Bool.and_eq_true] at h
  have hp' : isObjectPointer X = false := by simpa using hp
  simp only [hp', reduceIte, iteratorTraitsPrimary, h4, reduceIte, Bool.and_eq_true]
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2⟩

/-! ## /7–/8: dereferenceable, past-the-end and singular values -/

section Model

variable {α β : Type} (m : IterModel α β)

/-- /7: a past-the-end value is designated as the end of a range; the library
never assumes a past-the-end value is dereferenceable, nor that forming a
range with it and a dereferenceable value yields a valid range. -/
def pastTheEnd (s : α) : Prop := m.derefable s = false


/-- /7: a dereferenceable value is non-singular and never past-the-end. -/
theorem dereferenceable_not_past_the_end (i : α) (h : m.derefable i = true) :
    ¬ pastTheEnd m i := fun hp => by unfold pastTheEnd at hp; rw [show m.derefable i = true from h] at hp; exact Bool.noConfusion hp

/-- /8: the kinds of expression whose results are defined on singular values. -/
inductive ExprKind where
  | destroy
  | assignNonSingular
  | copyMoveFromValueInit
  | other
  deriving Repr, DecidableEq, Inhabited

/-- /8: results of most expressions are undefined for singular values; the only
exceptions are destroying an iterator holding a (possibly singular) value,
assigning a non-singular value to an iterator holding a singular value, and,
for value-initializable types, using a value-initialized iterator as the
source of a copy or move. -/
def definedOnSingular : ExprKind → Bool
  | .destroy | .assignNonSingular | .copyMoveFromValueInit => true
  | .other => false

/-- /8: any other expression on a singular value has undefined behaviour. -/
def singular_other_undefined (k : ExprKind) (h : definedOnSingular k = false) : BehaviorClass := .undefined

/-- /8 note: destroying an iterator holding a value into an unnamed object is
well-defined regardless of the value. -/
theorem destroy_defined_on_singular : definedOnSingular .destroy = true := rfl

/-! ## /9–/11: ranges, reachable values, valid and counted ranges -/

/-- /9: a range `[i, s)`: the elements `e` for which there is some `n ≥ 0` with
`i + n` referring to `e` and `i + k != s` for all `k < n`. -/
structure Range (α : Type) where
  first : α
  bound : α

/-- /9: the elements referred to by a range. -/
def Range.contains (r : Range α) (e : β) : Prop :=
  ∃ n i, m.iterPreInc n (some r.first) = some i ∧ m.read i = some e ∧
    ∀ k, k < n → ∀ j, m.iterPreInc k (some r.first) = some j → m.eq j r.bound ≠ some true

/-- /9: an empty range: `i == s`; otherwise `[i, s)` refers to the elements in
`*i` and the elements following `*i` until `i == s`. -/
def Range.isEmpty (r : Range α) : Bool := m.eq r.first r.bound == some true

/-- /10: `s` is reachable from `i` iff there is a finite sequence of
applications of `++i` making `i == s`. -/
def reachable (i s : α) : Prop := m.reachableFrom i s

/-- /10: a range `[i, s)` is valid iff `s` is reachable from `i`; the latter
is in turn valid iff `*i` refers to an object. -/
def Range.valid (r : Range α) : Prop := reachable m r.first r.bound

/-- /10: the range `[i, i)` is valid for every `i`: it is empty. -/
theorem empty_range_valid (i : α) : Range.valid m ⟨i, i⟩ := by
  unfold Range.valid reachable IterModel.reachableFrom IterModel.iterPreInc
  exact ⟨0, rfl⟩

/-! ### [iterator.requirements.general]/10, /12: counted ranges -/

/-- /10, /12: a counted range `[i, n)` is valid iff `n == 0`, or `n` is positive,
`i` is dereferenceable and `[++i, --n)` is valid. -/
def countedValid {α β : Type} (m : IterModel α β) : Nat → α → Prop
  | 0, _ => True
  | n + 1, i => m.dereferenceable i = true ∧ ∃ i', m.preInc i = some i' ∧ countedValid m n i'

/-- /10: an empty counted range is valid. -/
theorem counted_empty_valid {α β : Type} (m : IterModel α β) (i : α) : countedValid m 0 i := trivial

/-- /10: a positive counted range requires a dereferenceable `i`. -/
theorem counted_positive_deref {α β : Type} (m : IterModel α β) {n : Nat} {i : α} (h : countedValid m (n + 1) i) :
    m.dereferenceable i = true := h.1

/-! ### [iterator.requirements.general]/12: counted ranges -/

/-- /12: a counted range `[i, n)`: an iterator and a count; it is valid iff
`n == 0`, or `n` is positive, `i` is dereferenceable and `[++i, --n)` is valid
(`countedValid`). -/
structure CountedRange (α : Type) where
  first : α
  count : Nat

/-- /12: `[i, n)` refers to the `n` elements starting with `*i` and up to but
not including the element denoted by `n` applications of `++i`. -/
def CountedRange.contains {α β : Type} (m : IterModel α β) (r : CountedRange α) (e : β) : Prop :=
  ∃ k i, k < r.count ∧ m.iterPreInc k (some r.first) = some i ∧ m.read i = some e

/-- /12: the empty counted range refers to no elements. -/
theorem countedRange_empty {α β : Type} (m : IterModel α β) (i : α) :
    ∀ e, ¬ CountedRange.contains m (⟨i, 0⟩ : CountedRange α) e := by
  intro e ⟨k, _, _, _⟩
  simp at ‹k < 0›

/-- /12: validity of a counted range. -/
def CountedRange.valid {α β : Type} (m : IterModel α β) (r : CountedRange α) : Prop :=
  countedValid m r.count r.first

/-- /12: a nonempty counted range is valid iff the first iterator is
dereferenceable and the range obtained by incrementing it and decreasing the
count is valid. -/
theorem CountedRange.valid_succ {α β : Type} (m : IterModel α β) (n : Nat) (i i' : α)
    (hi : m.preInc i = some i') :
    (⟨i, n + 1⟩ : CountedRange α).valid m ↔ m.dereferenceable i = true ∧ countedValid m n i' := by
  simp [CountedRange.valid, countedValid, hi, and_assoc, exists_eq_left]

/-- /12 corollary: the empty counted range is always valid. -/
theorem CountedRange.valid_zero {α β : Type} (m : IterModel α β) (i : α) :
    (⟨i, 0⟩ : CountedRange α).valid m := counted_empty_valid m i

/-- /11: results are undefined if an algorithm's range is invalid. -/
def invalidRangeBehavior : BehaviorClass := .undefined

theorem invalid_range_undefined (r : Range α) (h : ¬ Range.valid m r) : invalidRangeBehavior = .undefined := rfl

/-! ## /12: constant time -/

/-- /12: a function meeting the complexity requirement of constant time
(possibly amortized) has its cost bounded by a constant. -/
def ConstantTime (cost : List Nat → Nat) : Prop := ∃ c, ∀ input, cost input ≤ c

/-- The cost of a function with constant cost is constant time. -/
theorem const_cost_constant (c : Nat) : ConstantTime (fun _ => c) := ⟨c, fun _ => Nat.le_refl c⟩

/-! ## /13: contiguous iterators -/

/-- /13: since contiguous iterators guarantee their elements are stored
contiguously, the library may replace a range `[i, s)` of such iterators with
a range `[to_address(i), to_address(i) + (s - i))`, and a counted range
`[i, n)` with `[to_address(i), to_address(i) + n)`. -/
def replacedRange (i s : α) : Option (Nat × Nat) :=
  (m.toAddress i).bind fun a => (m.sub s i).map fun d => (a, a + d.toNat)

/-- /13: the replacement is permitted exactly when both addresses and the
distance are well-defined. -/
theorem replacedRange_isSome {i s : α} :
    (replacedRange m i s).isSome = ((m.toAddress i).isSome && (m.sub s i).isSome) := by
  unfold replacedRange
  cases m.toAddress i with
  | none => simp
  | some a => cases m.sub s i with
    | none => simp
    | some d => simp

/-- /13 notes: in some cases, replacement by raw pointers can interfere with
pointer identity-based ordering or with the semantics of `to_address` on
" fancy" pointers; the permission is therefore conditional on the iterator's
`to_address` being the address of the referenced object. -/
def replacementPermitted (i : α) : Prop :=
  m.derefable i = true → m.toAddress i = m.addressOf i

/-! ## /14–/15: invalidation and invalid iterators -/

/-- /13 note: a program cannot rely on side effects of dereferencing or
incrementing a contiguous iterator: library functions may operate on
`to_address(i)` instead (`AddressObservable`). -/
def cannotRelyOnSideEffects {α β : Type} (f : IterModel α β → α → α → β) : Prop := IterModel.AddressObservable f

/-- /14: destroying or move-assigning an iterator may invalidate other
iterators referring to the same sequence; a `forward_iterator`'s copies
remain valid after increments of other copies (the multi-pass guarantee). -/
def mayInvalidateOnDestruction (L : Lang) (I : QualType) : Prop := ¬ forwardIterator L I = true

/-- /15: an invalid iterator is one that may be singular ([iterator.requirements.general]/8);
results are undefined unless the expression is one of the exceptions listed there. -/
def Invalid (m : IterModel α β) (i : α) : Prop := m.singular i = true

/-- /15: a value-initialized iterator is valid and equal to other
value-initialized iterators of the same type. -/
theorem value_init_not_singular (d : α) (h : m.pos d = some 0) : ¬ Invalid m d := by
  unfold Invalid IterModel.singular
  rw [h]; simp

/-- /15: dereferencing or applying any operation other than the listed
exceptions to an invalid iterator has undefined behaviour. -/
def invalid_other_undefined {i : α} (h : Invalid m i) (k : ExprKind) (hk : definedOnSingular k = false) :
    BehaviorClass := .undefined

end Model

/-! ## /16: constexpr iterators -/

/-- /16: a constexpr iterator is an iterator of a literal type
([term.literal.type]) whose operations are constexpr; `isLiteral` and
`constexprOp` are supplied by the implementation. -/
def constexprIterator (L : Lang) (isLiteral : QualType → Bool) (constexprOp : Ctx → Expr → Bool) (I : QualType) : Bool :=
  isIterator L I && isLiteral I && constexprOp [lval "i" I] (.deref (.var "i")) &&
    constexprOp [lval "i" I] (.preInc (.var "i")) && constexprOp [lval "i" I] (.postInc (.var "i"))

/-- /16 note: a mutable constexpr iterator (one that is also an output
iterator) models the C++17 forward iterator requirements; an immutable one
models the C++17 input iterator requirements. -/
def constexpr_mutable (L : Lang) (isLiteral : QualType → Bool) (constexprOp : Ctx → Expr → Bool) (I : QualType) : Prop :=
  constexprIterator L isLiteral constexprOp I = true ∧ mutableIterator L I

def constexpr_immutable (L : Lang) (isLiteral : QualType → Bool) (constexprOp : Ctx → Expr → Bool) (I : QualType) : Prop :=
  constexprIterator L isLiteral constexprOp I = true ∧ ¬ mutableIterator L I

end CppStd.Iterators.Part02
