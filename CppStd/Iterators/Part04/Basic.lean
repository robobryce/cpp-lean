import CppStd.Core

/-!
# Shared local vocabulary for [move.iterators] … [ostreambuf.iterator]

Minimal local models of entities owned by other subclauses of [iterators],
[concepts] and [library] that the iterator adaptors and stream iterators of
this unit are specified in terms of.
-/

namespace CppStd.Iterators.Part04

/-! ## Outcomes of library calls -/

/-- [structure.specifications]/3: result of calling a library function whose
specification has a *Preconditions* or *Hardened preconditions* element.
`hardenedViolation` records that a hardened precondition does not hold;
`undefined` that an ordinary precondition does not hold. -/
inductive Outcome (α : Type) where
  | ok (a : α)
  | hardenedViolation
  | undefined
  deriving Repr, DecidableEq

namespace Outcome

/-- [structure.specifications]/3.3–3.4: a violated *Preconditions* element is
undefined behavior; a violated *Hardened preconditions* element is a contract
violation in a hardened implementation (so the behavior is defined: the
contract-violation handler runs) and undefined behavior otherwise. -/
def behavior {α : Type} (hardenedImpl : Bool) : Outcome α → BehaviorClass
  | ok _ => .defined
  | hardenedViolation => if hardenedImpl then .defined else .undefined
  | undefined => .undefined

/-- [structure.specifications]/3.4: whether the call is a contract violation
([basic.contract.eval]) in the given implementation. -/
def isContractViolation {α : Type} (hardenedImpl : Bool) : Outcome α → Bool
  | hardenedViolation => hardenedImpl
  | _ => false

/-- The value of a successful call. -/
def value? {α : Type} : Outcome α → Option α
  | ok a => some a
  | _ => none

/-- The value of a call, or `d` when a precondition was violated. -/
def getD {α : Type} (o : Outcome α) (d : α) : α := (o.value?).getD d

/-- Functorial action on the returned value. -/
def map {α β : Type} (f : α → β) : Outcome α → Outcome β
  | ok a => ok (f a)
  | hardenedViolation => hardenedViolation
  | undefined => undefined

/-- [structure.specifications]/3: a call whose preconditions hold has defined
behavior whether or not the implementation is hardened. -/
theorem behavior_ok {α : Type} (h : Bool) (a : α) : (ok a).behavior h = .defined := rfl

/-- [structure.specifications]/3.4: in a hardened implementation no hardened
precondition violation is undefined behavior. -/
theorem hardened_not_undefined {α : Type} (o : Outcome α) (h : o ≠ undefined) :
    o.behavior true = .defined := by
  cases o <;> first | rfl | exact absurd rfl h

end Outcome

/-! ## Iterator tags and concepts -/

/-- [std.iterator.tags]: the standard iterator category tag types. -/
inductive IterTag where
  | input | output | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

namespace IterTag

/-- [std.iterator.tags]: position in the inheritance chain
`input ← forward ← bidirectional ← random_access ← contiguous`
(`output_iterator_tag` is unrelated to the chain). -/
def rank : IterTag → Nat
  | input => 0 | output => 0 | forward => 1 | bidirectional => 2
  | randomAccess => 3 | contiguous => 4

/-- [std.iterator.tags], [concept.derived]: `derived_from<a, b>` for the
standard tag types. -/
def derivedFrom (a b : IterTag) : Bool :=
  match a, b with
  | output, output => true
  | output, _ => false
  | _, output => false
  | a, b => decide (b.rank ≤ a.rank)

/-- [concept.derived]: `derived_from` is reflexive on the tags. -/
theorem derivedFrom_refl (a : IterTag) : a.derivedFrom a = true := by
  cases a <;> decide

/-- [std.iterator.tags]: `derived_from` is transitive on the tags. -/
theorem derivedFrom_trans (a b c : IterTag) :
    a.derivedFrom b = true → b.derivedFrom c = true → a.derivedFrom c = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- [std.iterator.tags]: a tag not derived from `random_access_iterator_tag`
is not derived from `contiguous_iterator_tag`. -/
theorem not_contiguous_of_not_randomAccess (a : IterTag) :
    a.derivedFrom randomAccess = false → a.derivedFrom contiguous = false := by
  cases a <;> decide

end IterTag

/-- [std.iterator.tags], [iterator.traits]: a type usable as an iterator
category: a standard tag, or a program-defined class derived from one. -/
inductive CategoryType where
  | std (t : IterTag)
  | user (id : EntityId) (base : IterTag)
  deriving Repr, DecidableEq

namespace CategoryType

/-- The standard tag a category type is, or most-derived standard tag it
derives from. -/
def base : CategoryType → IterTag
  | std t => t
  | user _ b => b

/-- [concept.derived]: `derived_from<c, t>` for a standard tag `t`. -/
def derivedFrom (c : CategoryType) (t : IterTag) : Bool := c.base.derivedFrom t

end CategoryType

/-- [iterator.concepts]: the strongest of the C++20 iterator concepts a type
models. `weak` is `input_or_output_iterator` ([iterator.concept.iterator])
without `input_iterator`. -/
inductive Traversal where
  | weak | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

namespace Traversal

/-- [iterator.concepts]: each concept subsumes the previous one. -/
def rank : Traversal → Nat
  | weak => 0 | input => 1 | forward => 2 | bidirectional => 3
  | randomAccess => 4 | contiguous => 5

/-- A type whose strongest concept is `t` models concept `c`. -/
def models (t c : Traversal) : Bool := decide (c.rank ≤ t.rank)

/-- [iterator.concepts]: subsumption is transitive. -/
theorem models_trans (a b c : Traversal) :
    a.models b = true → b.models c = true → a.models c = true := by
  cases a <;> cases b <;> cases c <;> decide

end Traversal

/-- Compile-time facts about an iterator type `I` that the adaptors of this
unit consult; each field is owned by the cited subclause. -/
structure IterInfo where
  /-- The type `I` itself. -/
  type : CppType
  /-- [iterator.concepts]: strongest C++20 iterator concept modelled. -/
  models : Traversal
  /-- [iterator.cpp17]: strongest *Cpp17* iterator requirement set met, if
  any (`weak` stands for *Cpp17Iterator*). -/
  cpp17 : Option Traversal
  /-- [readable.traits]: `iter_value_t<I>`; present iff `I` models
  `indirectly_readable`. -/
  valueType : Option CppType
  /-- [incrementable.traits]: `iter_difference_t<I>`. -/
  differenceType : CppType
  /-- [iterator.traits]: `iter_reference_t<I>`. -/
  reference : CppType
  /-- [iterator.cust.move]: `iter_rvalue_reference_t<I>`. -/
  rvalueReference : CppType
  /-- [iterator.traits]: `iterator_traits<I>::iterator_category`, if that
  qualified-id is valid and denotes a type. -/
  traitsCategory : Option CategoryType
  /-- `I::iterator_concept`, if valid and denoting a type. -/
  memberConcept : Option CategoryType
  /-- `I::iterator_category`, if valid and denoting a type. -/
  memberCategory : Option CategoryType
  /-- [iterator.concepts.general]: whether *ITER_TRAITS*`(I)` is
  `iterator_traits<I>`. -/
  iterTraitsIsIteratorTraits : Bool

/-- The nested typedef-names of an iterator class or of an
`iterator_traits` specialization ([iterator.traits]); `none` means the
member is not declared. -/
structure MemberTypes where
  iteratorConcept : Option CategoryType
  iteratorCategory : Option CategoryType
  valueType : Option CppType
  differenceType : CppType
  pointer : CppType
  reference : CppType

/-- `const T&` ([dcl.ref]). -/
def constLRef (t : CppType) : CppType := .reference .lvalue (.mk CV.c t)

/-- `T&` ([dcl.ref]). -/
def lref (t : CppType) : CppType := .reference .lvalue (.mk CV.none t)

/-- `const T*` ([dcl.ptr]). -/
def constPtr (t : CppType) : CppType := .pointer (.mk CV.c t)

/-- [meta.trans.ptr]: `add_pointer_t<T>`: for a reference type, a pointer to
the referred-to type; otherwise a pointer to `T`. -/
def addPointer : CppType → CppType
  | .reference _ q => .pointer q
  | t => .pointer (.unqual t)

/-- `void`. -/
def voidT : CppType := .fundamental .void

/-- [concepts]: the type relations used in *Constraints* of this unit, as
decided by the translation unit in which the adaptor is instantiated. -/
structure ConceptEnv where
  /-- [meta.rel]: `is_same_v<A, B>`. -/
  sameAs : CppType → CppType → Bool
  /-- [concept.convertible]: `convertible_to<From, To>`. -/
  convertibleTo : CppType → CppType → Bool
  /-- [concept.assignable]: `assignable_from<LHS, RHS>`. -/
  assignableFrom : CppType → CppType → Bool
  /-- [meta.rel]: every type is the same as itself. -/
  sameAs_refl : ∀ t, sameAs t t = true

/-- Run-time operations of an underlying iterator type `I` with
`iter_reference_t<I> = Ref` and `iter_rvalue_reference_t<I> = RRef`
([iterator.requirements], [iterator.cust.move]). Iterators are modelled as
values; each operation returns the new value. -/
structure IterOps (I Ref RRef : Type) where
  /-- `*i` ([iterator.concept.readable]). -/
  deref : I → Ref
  /-- `ranges::iter_move(i)` ([iterator.cust.move]). -/
  iterMove : I → RRef
  /-- `++i` ([iterator.concept.winc]). -/
  next : I → I
  /-- `--i` ([iterator.concept.bidir]). -/
  prev : I → I
  /-- `i + n` / `i += n` ([iterator.concept.random.access]). -/
  add : I → Int → I
  /-- `i - n` / `i -= n` ([iterator.concept.random.access]). -/
  sub : I → Int → I
  /-- The (valid but unspecified, [lib.types.movedfrom]) value left in an
  object of type `I` after it has been moved from. -/
  movedFrom : I → I
  /-- `noexcept(ranges::iter_move(i))`. -/
  iterMoveNoexcept : Bool

/-- Operations between two possibly different types `A` and `B`; `none`
means the corresponding expression is not well-formed (or its result is not
convertible to the required type). -/
structure CrossOps (A B : Type) where
  /-- `a == b`, convertible to `bool` ([concept.equalitycomparable]). -/
  eq? : Option (A → B → Bool)
  /-- `a < b`, convertible to `bool`. -/
  lt? : Option (A → B → Bool)
  /-- `compare_three_way_result_t<A, B>` ([cmp.result]). -/
  Cat : Type
  /-- `a <=> b` when `three_way_comparable_with<A, B>` ([cmp.concept]). -/
  cmp? : Option (A → B → Cat)
  /-- `a - b` ([iterator.concept.sizedsentinel]). -/
  diff? : Option (A → B → Int)

/-- [iterator.requirements.general]/(range definition), [iterator.concept.sentinel]:
`[i, s)` denotes a range of exactly `n` elements: `s` is reached from `i`
after `n` applications of `++`, and not before. -/
inductive DenotesRange {I S : Type} (next : I → I) (eq : I → S → Bool) : I → S → Nat → Prop where
  | nil {i : I} {s : S} : eq i s = true → DenotesRange next eq i s 0
  | cons {i : I} {s : S} {n : Nat} : eq i s = false → DenotesRange next eq (next i) s n →
      DenotesRange next eq i s (n + 1)

/-- [iterator.requirements.general]: the length of a range is unique. -/
theorem DenotesRange.unique {I S : Type} {next : I → I} {eq : I → S → Bool} {i : I} {s : S}
    {n m : Nat} (h₁ : DenotesRange next eq i s n) (h₂ : DenotesRange next eq i s m) : n = m := by
  induction h₁ generalizing m with
  | nil h =>
    cases h₂ with
    | nil _ => rfl
    | cons h' _ => rw [h] at h'; cases h'
  | cons h _ ih =>
    cases h₂ with
    | nil h' => rw [h] at h'; cases h'
    | cons _ h₂' => rw [ih h₂']

/-- An adaptor that commutes with `++` and preserves `==` preserves the
range denoted ([iterator.concept.sentinel]). -/
theorem DenotesRange.map {I S I' S' : Type} {next : I → I} {eq : I → S → Bool}
    {next' : I' → I'} {eq' : I' → S' → Bool} (f : I → I') (g : S → S')
    (hnext : ∀ i, next' (f i) = f (next i)) (heq : ∀ i s, eq' (f i) (g s) = eq i s)
    {i : I} {s : S} {n : Nat} (h : DenotesRange next eq i s n) :
    DenotesRange next' eq' (f i) (g s) n := by
  induction h with
  | nil h => exact .nil (by rw [heq]; exact h)
  | cons h _ ih => exact .cons (by rw [heq]; exact h) (by rw [hnext]; exact ih)

end CppStd.Iterators.Part04
