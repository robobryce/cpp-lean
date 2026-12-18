import CppStd.Iterators.Part03.Primitives

/-!
# [predef.iterators], [reverse.iterators]: `reverse_iterator`
-/

set_option linter.deprecated false

namespace CppStd.Iterators.Part03

/-! ## [reverse.iterator]: class template `reverse_iterator` -/

/-- [reverse.iterator] (synopsis): the abstract state of a
`reverse_iterator<Iterator>` object is its protected data member
`Iterator current`. -/
structure ReverseIterator (I : Type) where
  current : I
  deriving Repr, DecidableEq

/-- [reverse.iterator]/1: the member `iterator_concept` denotes
`random_access_iterator_tag` if `Iterator` models `random_access_iterator`,
and `bidirectional_iterator_tag` otherwise. -/
def ReverseIterator.iteratorConcept {I : Type} (M : IterOps I) : IteratorTag :=
  if M.concept_.models .randomAccess then .randomAccess else .bidirectional

/-- [reverse.iterator]/2: the member `iterator_category` denotes
`random_access_iterator_tag` if
`iterator_traits<Iterator>::iterator_category` models
`derived_from<random_access_iterator_tag>`, and
`iterator_traits<Iterator>::iterator_category` otherwise. Here the
underlying category is given as a tag. -/
def ReverseIterator.iteratorCategory (underlying : IteratorTag) : IteratorTag :=
  if underlying.derivedFrom .randomAccess then .randomAccess else underlying

/-- [reverse.iterator]/2 for an arbitrary category type: `derivesFromRA`
decides `derived_from<C, random_access_iterator_tag>` ([concept.derived],
owner) for the underlying `iterator_category`. -/
def ReverseIterator.iteratorCategoryType (E : TagEntities) (tr : IteratorTraits)
    (derivesFromRA : Bool) : CppType :=
  if derivesFromRA then E.type .randomAccess else tr.iteratorCategory

/-- [reverse.iterator]/2: `contiguous_iterator_tag` is demoted to
`random_access_iterator_tag`; every other tag is preserved. -/
theorem ReverseIterator.iteratorCategory_eq (t : IteratorTag) :
    ReverseIterator.iteratorCategory t = if t = .contiguous then .randomAccess else t := by
  cases t <;> decide

/-- [reverse.iterator]/2: the category is never `contiguous_iterator_tag`
and is idempotent. -/
theorem ReverseIterator.iteratorCategory_idem (t : IteratorTag) :
    ReverseIterator.iteratorCategory (ReverseIterator.iteratorCategory t) =
      ReverseIterator.iteratorCategory t ∧
    ReverseIterator.iteratorCategory t ≠ .contiguous := by
  cases t <;> decide

/-- [reverse.iterator] (synopsis): the member types of
`reverse_iterator<Iterator>`. -/
structure ReverseMemberTypes where
  /-- `iterator_type = Iterator`. -/
  iteratorType : CppType
  /-- `iterator_concept` (/1). -/
  iteratorConcept : CppType
  /-- `iterator_category` (/2). -/
  iteratorCategory : CppType
  /-- `value_type = iter_value_t<Iterator>`. -/
  valueType : CppType
  /-- `difference_type = iter_difference_t<Iterator>`. -/
  differenceType : CppType
  /-- `pointer = iterator_traits<Iterator>::pointer`. -/
  pointer : CppType
  /-- `reference = iter_reference_t<Iterator>`. -/
  reference : CppType

/-- [reverse.iterator] (synopsis), /1, /2: the member types computed from the
underlying iterator type `it`, its `iterator_traits` specialization, and the
associated types `iter_value_t`, `iter_difference_t`, `iter_reference_t`
([readable.traits], [incrementable.traits], [iterator.synopsis], owners). -/
def ReverseIterator.memberTypes {I : Type} (E : TagEntities) (M : IterOps I) (it : CppType)
    (tr : IteratorTraits) (derivesFromRA : Bool)
    (iterValue iterDifference iterReference : CppType) : ReverseMemberTypes where
  iteratorType := it
  iteratorConcept := E.type (ReverseIterator.iteratorConcept M)
  iteratorCategory := ReverseIterator.iteratorCategoryType E tr derivesFromRA
  valueType := iterValue
  differenceType := iterDifference
  pointer := tr.pointer
  reference := iterReference

/-! ## [reverse.iter.requirements] -/

/-- [reverse.iter.requirements]/1: "The template parameter `Iterator` shall
either meet the requirements of a *Cpp17BidirectionalIterator* or model
`bidirectional_iterator`." -/
def ReverseIterator.BaseRequirement {I : Type} (M : IterOps I) : Prop :=
  M.isCpp17Bidirectional = true ∨ M.concept_.models .bidirectional = true

/-- [reverse.iter.requirements]: the requirement is decidable. -/
instance {I : Type} (M : IterOps I) : Decidable (ReverseIterator.BaseRequirement M) := by
  unfold ReverseIterator.BaseRequirement; infer_instance

/-- [reverse.iterator] (synopsis), [reverse.iter.cmp], [reverse.iter.nonmember]:
the members and non-member functions of `reverse_iterator` that can be
instantiated. -/
inductive ReverseMember where
  | defaultCtor | explicitCtor | convertingCtor | convertingAssign
  | base | deref | arrow
  | preInc | postInc | preDec | postDec
  | plus | plusAssign | minus | minusAssign | subscript
  | opEq | opNe | opLt | opGt | opLe | opGe | opSpaceship
  | difference | plusNonMember | iterMove | iterSwap | makeReverseIterator
  deriving Repr, DecidableEq

/-- [reverse.iter.requirements]/2: the members whose instantiation
additionally requires a random access iterator: the members `operator+`,
`operator-`, `operator+=`, `operator-=`, `operator[]`, and the non-member
operators `operator<`, `operator>`, `operator<=`, `operator>=`, `operator-`,
`operator+`. -/
def ReverseMember.needsRandomAccess : ReverseMember → Bool
  | .plus | .minus | .plusAssign | .minusAssign | .subscript
  | .opLt | .opGt | .opLe | .opGe | .difference | .plusNonMember => true
  | _ => false

/-- [reverse.iter.requirements]/2: "`Iterator` shall either meet the
requirements of a *Cpp17RandomAccessIterator* or model
`random_access_iterator`". -/
def ReverseIterator.RandomAccessRequirement {I : Type} (M : IterOps I) : Prop :=
  M.isCpp17RandomAccess = true ∨ M.concept_.models .randomAccess = true

/-- [reverse.iter.requirements]: the requirement is decidable. -/
instance {I : Type} (M : IterOps I) : Decidable (ReverseIterator.RandomAccessRequirement M) := by
  unfold ReverseIterator.RandomAccessRequirement; infer_instance

/-- [reverse.iter.requirements]/1–2: the requirements on `Iterator` for a
program that instantiates the members `used` of `reverse_iterator<Iterator>`. -/
def ReverseIterator.RequirementsMet {I : Type} (M : IterOps I) (used : List ReverseMember) : Prop :=
  ReverseIterator.BaseRequirement M ∧
    ((∃ m ∈ used, m.needsRandomAccess = true) → ReverseIterator.RandomAccessRequirement M)

/-- [reverse.iter.requirements]: the requirement is decidable. -/
instance {I : Type} (M : IterOps I) (used : List ReverseMember) :
    Decidable (ReverseIterator.RequirementsMet M used) := by
  unfold ReverseIterator.RequirementsMet; infer_instance

/-- [reverse.iter.requirements]: the consequence of violating a "shall"
requirement on a template argument of a library template is undefined
behavior ([res.on.functions], owner). -/
def ReverseIterator.instantiationBehavior {I : Type} (M : IterOps I) (used : List ReverseMember) :
    BehaviorClass :=
  if ReverseIterator.RequirementsMet M used then .defined else .undefined

/-- [reverse.iter.requirements]/2: instantiating more members never weakens
the requirements. -/
theorem ReverseIterator.RequirementsMet.mono {I : Type} {M : IterOps I}
    {used used' : List ReverseMember} (hsub : ∀ m ∈ used, m ∈ used')
    (h : ReverseIterator.RequirementsMet M used') : ReverseIterator.RequirementsMet M used :=
  ⟨h.1, fun ⟨m, hm, hr⟩ => h.2 ⟨m, hsub m hm, hr⟩⟩

namespace ReverseIterator
variable {I : Type}

/-! ## [reverse.iter.cons] -/

/-- [reverse.iter.cons]/1: `reverse_iterator()`: "Value-initializes
`current`." `valueInit` is the value-initialized `Iterator`
([dcl.init.general], owner). -/
def default (valueInit : I) : ReverseIterator I := ⟨valueInit⟩

/-- [reverse.iter.cons]/2: `explicit reverse_iterator(Iterator x)`:
"Initializes `current` with `x`." -/
def ofIter (x : I) : ReverseIterator I := ⟨x⟩

/-- [reverse.iter.cons]/3, /5: the type-level facts about a source iterator
type `U` that the constraints of the converting constructor and assignment
refer to. -/
structure ConvFacts (U I : Type) where
  /-- `is_same_v<U, Iterator>`. -/
  isSame : Bool
  /-- `const U&` models `convertible_to<Iterator>`: the conversion, if any. -/
  convert : Option (U → I)
  /-- `assignable_from<Iterator&, const U&>` is modeled: the assignment
  `current = u` as a function of the old and the assigned value, if any. -/
  assign : Option (I → U → I)

/-- [reverse.iter.cons]/3: *Constraints* of the converting constructor:
"`is_same_v<U, Iterator>` is `false` and `const U&` models
`convertible_to<Iterator>`." -/
def convCtorConstraint {U : Type} (F : ConvFacts U I) : Bool :=
  !F.isSame && F.convert.isSome

/-- [reverse.iter.cons]/3–4: `reverse_iterator(const reverse_iterator<U>& u)`:
"Initializes `current` with `u.current`." `none` when the constraints are not
satisfied (the constructor does not participate in overload resolution). -/
def ofReverse {U : Type} (F : ConvFacts U I) (u : ReverseIterator U) : Option (ReverseIterator I) :=
  if F.isSame then none else F.convert.map fun c => ⟨c u.current⟩

/-- [reverse.iter.cons]/3: the converting constructor is viable exactly when
its constraints are satisfied. -/
theorem ofReverse_isSome {U : Type} (F : ConvFacts U I) (u : ReverseIterator U) :
    (ofReverse F u).isSome = convCtorConstraint F := by
  unfold ofReverse convCtorConstraint
  cases F.isSame <;> cases F.convert <;> rfl

/-- [reverse.iter.cons]/5: *Constraints* of the converting assignment:
"`is_same_v<U, Iterator>` is `false`, `const U&` models
`convertible_to<Iterator>`, and `assignable_from<Iterator&, const U&>` is
modeled." -/
def convAssignConstraint {U : Type} (F : ConvFacts U I) : Bool :=
  !F.isSame && F.convert.isSome && F.assign.isSome

/-- [reverse.iter.cons]/5–7: `operator=(const reverse_iterator<U>& u)`:
"Assigns `u.current` to `current`. Returns `*this`." The result is the new
state of `*this`; `none` when the constraints are not satisfied. -/
def assignReverse {U : Type} (F : ConvFacts U I) (self : ReverseIterator I)
    (u : ReverseIterator U) : Option (ReverseIterator I) :=
  if convAssignConstraint F then F.assign.map fun a => ⟨a self.current u.current⟩ else none

/-- [reverse.iter.cons]/5: the assignment is viable exactly when its
constraints are satisfied. -/
theorem assignReverse_isSome {U : Type} (F : ConvFacts U I) (self : ReverseIterator I)
    (u : ReverseIterator U) : (assignReverse F self u).isSome = convAssignConstraint F := by
  unfold assignReverse convAssignConstraint
  cases F.isSame <;> cases F.convert <;> cases F.assign <;> rfl

/-- [reverse.iter.cons]/3, /5: the assignment's constraints imply the
constructor's. -/
theorem convAssign_imp_convCtor {U : Type} (F : ConvFacts U I)
    (h : convAssignConstraint F = true) : convCtorConstraint F = true := by
  unfold convAssignConstraint at h; unfold convCtorConstraint
  cases h1 : F.isSame <;> cases h2 : F.convert <;> simp [h1, h2] at h ⊢

/-! ## [reverse.iter.conv] -/

/-- [reverse.iter.conv]/1: `base()`: *Returns* `current`. -/
def base (r : ReverseIterator I) : I := r.current

/-- [reverse.iter.cons]/2, [reverse.iter.conv]/1: `reverse_iterator(x).base()`
is `x`, and `reverse_iterator(r.base())` is `r`. -/
theorem base_ofIter (x : I) : (ofIter x).base = x ∧ ∀ r : ReverseIterator I, ofIter r.base = r :=
  ⟨rfl, fun _ => rfl⟩

/-! ## [reverse.iter.elem] -/

/-- [reverse.iter.elem]: the element-access operations of the underlying
iterator type, with `R = iter_reference_t<Iterator>` and
`P = iterator_traits<Iterator>::pointer` ([iterator.cpp17], owner). -/
structure ElemOps (I R P : Type) where
  /-- `*i`. -/
  deref : I → Option R
  /-- `is_pointer_v<Iterator>`: then `pointer` is `Iterator` itself and this
  is the identity. -/
  asPointer : Option (I → P)
  /-- `requires(const Iterator i) { i.operator->(); }`: the member
  `operator->`, if any. -/
  arrow : Option (I → Option P)
  /-- `i[n]`. -/
  index : I → Int → Option R

/-- [reverse.iter.elem]/1: `operator*()`: "As if by:
`Iterator tmp = current; return *--tmp;`". -/
def deref {R P : Type} (M : IterOps I) (A : ElemOps I R P) (r : ReverseIterator I) : Option R :=
  (M.dec r.current).bind A.deref

/-- [reverse.iter.elem]: the *requires-clause* of `operator->`:
`is_pointer_v<Iterator> || requires(const Iterator i) { i.operator->(); }`. -/
def arrowConstraint {R P : Type} (A : ElemOps I R P) : Bool :=
  A.asPointer.isSome || A.arrow.isSome

/-- [reverse.iter.elem]/2: `operator->()`: if `Iterator` is a pointer type,
equivalent to `return prev(current);`; otherwise equivalent to
`return prev(current).operator->();`. The outer `none` means the
*requires-clause* is not satisfied; the inner one is undefined behavior. -/
def arrow {R P : Type} (M : IterOps I) (A : ElemOps I R P) (r : ReverseIterator I) :
    Option (Option P) :=
  match A.asPointer, A.arrow with
  | some p, _ => some ((Std.prev M r.current).map p)
  | none, some arr => some ((Std.prev M r.current).bind arr)
  | none, none => none

/-- [reverse.iter.elem]/2: `operator->` exists exactly when its
*requires-clause* is satisfied. -/
theorem arrow_isSome {R P : Type} (M : IterOps I) (A : ElemOps I R P) (r : ReverseIterator I) :
    (arrow M A r).isSome = arrowConstraint A := by
  unfold arrow arrowConstraint
  cases A.asPointer <;> cases A.arrow <;> rfl

/-- [reverse.iter.elem]/3: `operator[](n)`: *Returns* `current[-n - 1]`. -/
def index {R P : Type} (A : ElemOps I R P) (r : ReverseIterator I) (n : Int) : Option R :=
  A.index r.current (-n - 1)

/-! ## [reverse.iter.nav] -/

/-- [reverse.iter.nav]/1: `operator+(n)`: *Returns*
`reverse_iterator(current - n)`. -/
def plus (M : IterOps I) (r : ReverseIterator I) (n : Int) : Option (ReverseIterator I) :=
  (M.sub r.current n).map ofIter

/-- [reverse.iter.nav]/2: `operator-(n)`: *Returns*
`reverse_iterator(current + n)`. -/
def minus (M : IterOps I) (r : ReverseIterator I) (n : Int) : Option (ReverseIterator I) :=
  (M.add r.current n).map ofIter

/-- [reverse.iter.nav]/3–4: `operator++()`: "As if by: `--current;`",
*Returns* `*this` (the new state). -/
def preInc (M : IterOps I) (r : ReverseIterator I) : Option (ReverseIterator I) :=
  (M.dec r.current).map fun c => ⟨c⟩

/-- [reverse.iter.nav]/5: `operator++(int)`: "As if by:
`reverse_iterator tmp = *this; --current; return tmp;`". Result: the new
state and the returned copy. -/
def postInc (M : IterOps I) (r : ReverseIterator I) :
    Option (ReverseIterator I × ReverseIterator I) :=
  (M.dec r.current).map fun c => (⟨c⟩, r)

/-- [reverse.iter.nav]/6–7: `operator--()`: "As if by `++current`",
*Returns* `*this`. -/
def preDec (M : IterOps I) (r : ReverseIterator I) : Option (ReverseIterator I) :=
  (M.inc r.current).map fun c => ⟨c⟩

/-- [reverse.iter.nav]/8: `operator--(int)`: "As if by:
`reverse_iterator tmp = *this; ++current; return tmp;`". -/
def postDec (M : IterOps I) (r : ReverseIterator I) :
    Option (ReverseIterator I × ReverseIterator I) :=
  (M.inc r.current).map fun c => (⟨c⟩, r)

/-- [reverse.iter.nav]/9–10: `operator+=(n)`: "As if by: `current -= n;`",
*Returns* `*this`. -/
def plusAssign (M : IterOps I) (r : ReverseIterator I) (n : Int) : Option (ReverseIterator I) :=
  (M.sub r.current n).map fun c => ⟨c⟩

/-- [reverse.iter.nav]/11–12: `operator-=(n)`: "As if by: `current += n;`",
*Returns* `*this`. -/
def minusAssign (M : IterOps I) (r : ReverseIterator I) (n : Int) : Option (ReverseIterator I) :=
  (M.add r.current n).map fun c => ⟨c⟩

/-- [reverse.iter.nav]/5: the postfix increment returns the old value and
leaves the object in the state the prefix increment produces. -/
theorem postInc_eq (M : IterOps I) (r : ReverseIterator I) :
    postInc M r = (preInc M r).map fun r' => (r', r) := by
  unfold postInc preInc; cases M.dec r.current <;> rfl

/-- [reverse.iter.nav]/8: likewise for the postfix decrement. -/
theorem postDec_eq (M : IterOps I) (r : ReverseIterator I) :
    postDec M r = (preDec M r).map fun r' => (r', r) := by
  unfold postDec preDec; cases M.inc r.current <;> rfl

/-- [reverse.iter.nav]/1, /9: `r += n` leaves `r` equal to `r + n`;
/2, /11: `r -= n` leaves `r` equal to `r - n`. -/
theorem plusAssign_eq_plus (M : IterOps I) (r : ReverseIterator I) (n : Int) :
    plusAssign M r n = plus M r n ∧ minusAssign M r n = minus M r n := ⟨rfl, rfl⟩

/-! ## [reverse.iter.cmp] -/

/-- [reverse.iter.cmp]: the comparison expressions available between the
underlying iterator types `Iterator1` and `Iterator2`. A field is `none`
when the expression is not "well-formed and convertible to `bool`" (for
`<=>`: when `three_way_comparable_with<Iterator1>` is not modeled). -/
structure CmpOps (I₁ I₂ : Type) where
  eq : Option (I₁ → I₂ → Bool)
  ne : Option (I₁ → I₂ → Bool)
  lt : Option (I₁ → I₂ → Bool)
  gt : Option (I₁ → I₂ → Bool)
  le : Option (I₁ → I₂ → Bool)
  ge : Option (I₁ → I₂ → Bool)
  /-- `y <=> x` for `x : Iterator1`, `y : Iterator2`
  ([cmp.concept], owner). -/
  threeWayRev : Option (I₂ → I₁ → Ordering)

variable {I₁ I₂ : Type}

/-- [reverse.iter.cmp]/1–2: `operator==`. *Constraints*: `x.base() == y.base()`
is well-formed and convertible to `bool` (otherwise `none`). *Returns*
`x.base() == y.base()`. -/
def opEq (C : CmpOps I₁ I₂) : Option (ReverseIterator I₁ → ReverseIterator I₂ → Bool) :=
  C.eq.map fun f x y => f x.base y.base

/-- [reverse.iter.cmp]/3–4: `operator!=`. *Constraints*: `x.base() != y.base()`
is well-formed and convertible to `bool`. *Returns* `x.base() != y.base()`. -/
def opNe (C : CmpOps I₁ I₂) : Option (ReverseIterator I₁ → ReverseIterator I₂ → Bool) :=
  C.ne.map fun f x y => f x.base y.base

/-- [reverse.iter.cmp]/5–6: `operator<`. *Constraints*: `x.base() > y.base()`
is well-formed and convertible to `bool`. *Returns* `x.base() > y.base()`. -/
def opLt (C : CmpOps I₁ I₂) : Option (ReverseIterator I₁ → ReverseIterator I₂ → Bool) :=
  C.gt.map fun f x y => f x.base y.base

/-- [reverse.iter.cmp]/7–8: `operator>`. *Constraints*: `x.base() < y.base()`
is well-formed and convertible to `bool`. *Returns* `x.base() < y.base()`. -/
def opGt (C : CmpOps I₁ I₂) : Option (ReverseIterator I₁ → ReverseIterator I₂ → Bool) :=
  C.lt.map fun f x y => f x.base y.base

/-- [reverse.iter.cmp]/9–10: `operator<=`. *Constraints*: `x.base() >= y.base()`
is well-formed and convertible to `bool`. *Returns* `x.base() >= y.base()`. -/
def opLe (C : CmpOps I₁ I₂) : Option (ReverseIterator I₁ → ReverseIterator I₂ → Bool) :=
  C.ge.map fun f x y => f x.base y.base

/-- [reverse.iter.cmp]/11–12: `operator>=`. *Constraints*: `x.base() <= y.base()`
is well-formed and convertible to `bool`. *Returns* `x.base() <= y.base()`. -/
def opGe (C : CmpOps I₁ I₂) : Option (ReverseIterator I₁ → ReverseIterator I₂ → Bool) :=
  C.le.map fun f x y => f x.base y.base

/-- [reverse.iter.cmp]/13: `operator<=>`, constrained by
`three_way_comparable_with<Iterator1> Iterator2`. *Returns*
`y.base() <=> x.base()`; /14 (note): the argument order is reversed because
this is a reverse iterator. -/
def opSpaceship (C : CmpOps I₁ I₂) :
    Option (ReverseIterator I₁ → ReverseIterator I₂ → Ordering) :=
  C.threeWayRev.map fun f x y => f y.base x.base

/-- [reverse.iter.cmp]: the comparison operations of an iterator type whose
positions are totally ordered by `cmp` (as for random access iterators into
one sequence). -/
def CmpOps.ofCompare (cmp : I → I → Ordering) : CmpOps I I where
  eq := some fun a b => cmp a b == .eq
  ne := some fun a b => cmp a b != .eq
  lt := some fun a b => cmp a b == .lt
  gt := some fun a b => cmp a b == .gt
  le := some fun a b => cmp a b != .gt
  ge := some fun a b => cmp a b != .lt
  threeWayRev := some cmp

/-- [reverse.iter.cmp]/5–14: when the underlying comparisons all derive from
one three-way comparison whose swap is its reversal, each relational
operator of the reverse iterators agrees with the reverse iterators' own
`<=>`: the ordering of reverse iterators is the reversed ordering of the
underlying ones, consistently. -/
theorem cmp_consistent (cmp : I → I → Ordering)
    (hswap : ∀ a b, cmp b a = (cmp a b).swap) :
    let C := CmpOps.ofCompare cmp
    ∀ s, opSpaceship C = some s →
      opLt C = some (fun x y => s x y == .lt) ∧
      opGt C = some (fun x y => s x y == .gt) ∧
      opLe C = some (fun x y => s x y != .gt) ∧
      opGe C = some (fun x y => s x y != .lt) ∧
      opEq C = some (fun x y => s x y == .eq) ∧
      opNe C = some (fun x y => s x y != .eq) := by
  intro C s hs
  simp only [C, opSpaceship, CmpOps.ofCompare, Option.map_some, Option.some.injEq] at hs
  subst hs
  have key : ∀ a b : I, (cmp a b == .gt) = (cmp b a == .lt) ∧ (cmp a b == .lt) = (cmp b a == .gt)
      ∧ (cmp a b == .eq) = (cmp b a == .eq) := by
    intro a b; rw [hswap a b]; cases cmp a b <;> decide
  simp only [C, opLt, opGt, opLe, opGe, opEq, opNe, CmpOps.ofCompare, Option.map_some, base,
    Option.some.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext a b <;>
    simp only [bne, (key a.current b.current).1, (key a.current b.current).2.1,
      (key a.current b.current).2.2]

/-! ## [reverse.iter.nonmember] -/

/-- [reverse.iter.nonmember]/1: `operator-(x, y)`: *Returns*
`y.base() - x.base()`. `diff y x` is the underlying `y - x` between the two
iterator types; the return type is `decltype(y.base() - x.base())`. -/
def difference {D : Type} (diff : I₂ → I₁ → Option D) (x : ReverseIterator I₁)
    (y : ReverseIterator I₂) : Option D :=
  diff y.base x.base

/-- [reverse.iter.nonmember]/2: `operator+(n, x)`: *Returns*
`reverse_iterator<Iterator>(x.base() - n)`. -/
def plusNonMember (M : IterOps I) (n : Int) (x : ReverseIterator I) : Option (ReverseIterator I) :=
  (M.sub x.base n).map ofIter

/-- [reverse.iter.nav]/1, [reverse.iter.nonmember]/2: `n + x` is `x + n`. -/
theorem plusNonMember_eq_plus (M : IterOps I) (n : Int) (x : ReverseIterator I) :
    plusNonMember M n x = plus M x n := rfl

/-- [reverse.iter.nonmember]/3: `iter_move(i)`: "Equivalent to:
`auto tmp = i.base(); return ranges::iter_move(--tmp);`". `iterMove` is
`ranges::iter_move` on the underlying iterator ([iterator.cust.move], owner),
producing an `iter_rvalue_reference_t<Iterator>`. -/
def iterMove {RR : Type} (M : IterOps I) (iterMove : I → Option RR) (i : ReverseIterator I) :
    Option RR :=
  (M.dec i.base).bind iterMove

/-- [reverse.iter.nonmember]/4: the exception specification of `iter_move`
is equivalent to `is_nothrow_copy_constructible_v<Iterator> &&
noexcept(ranges::iter_move(--declval<Iterator&>()))`. -/
def iterMoveNoexcept (nothrowCopyConstructible : Bool) (noexceptIterMoveOfDec : Bool) : Bool :=
  nothrowCopyConstructible && noexceptIterMoveOfDec

/-- [reverse.iter.nonmember]/5: `iter_swap(x, y)`, constrained by
`indirectly_swappable<Iterator> Iterator2`: "Equivalent to:
`auto xtmp = x.base(); auto ytmp = y.base(); ranges::iter_swap(--xtmp, --ytmp);`".
`iterSwap` is `ranges::iter_swap` on the underlying iterators
([iterator.cust.swap], owner) as a transformer of the program state `σ`;
`none` for `iterSwap` means `indirectly_swappable` is not modeled and gives
the outer `none`. -/
def iterSwap {σ : Type} (M₁ : IterOps I₁) (M₂ : IterOps I₂)
    (iterSwap : Option (I₁ → I₂ → σ → Option σ)) (x : ReverseIterator I₁)
    (y : ReverseIterator I₂) (s : σ) : Option (Option σ) :=
  iterSwap.map fun sw =>
    (M₁.dec x.base).bind fun xtmp => (M₂.dec y.base).bind fun ytmp => sw xtmp ytmp s

/-- [reverse.iter.nonmember]/6: the exception specification of `iter_swap`
is equivalent to `is_nothrow_copy_constructible_v<Iterator> &&
is_nothrow_copy_constructible_v<Iterator2> &&
noexcept(ranges::iter_swap(--declval<Iterator&>(), --declval<Iterator2&>()))`. -/
def iterSwapNoexcept (nothrowCopy₁ nothrowCopy₂ noexceptIterSwapOfDecs : Bool) : Bool :=
  nothrowCopy₁ && nothrowCopy₂ && noexceptIterSwapOfDecs

/-- [reverse.iter.nonmember]/7: `make_reverse_iterator(i)`: *Returns*
`reverse_iterator<Iterator>(i)`. -/
def makeReverseIterator (i : I) : ReverseIterator I := ofIter i

/-! ## The adaptor as an iterator ([reverse.iterators.general]/1) -/

/-- [reverse.iterators.general]/1: "`reverse_iterator` is an iterator adaptor
that iterates from the end of the sequence defined by its underlying iterator
to the beginning of that sequence": the iterator operations of
`reverse_iterator<Iterator>`, assembled from [reverse.iterator]/1–2,
[reverse.iter.nav] and [reverse.iter.nonmember]/1. -/
def ops (M : IterOps I) : IterOps (ReverseIterator I) where
  cpp17 := iteratorCategory M.cpp17
  concept_ := if M.concept_.models .randomAccess then .randomAccess else .bidirectional
  inc := preInc M
  dec := preDec M
  add r n := plus M r n
  diff a b := difference (fun y x => M.diff y x) a b

/-- [reverse.iter.nav]/3: `n` increments of the adaptor are `n` decrements
of `current`. -/
theorem iterate_inc (M : IterOps I) (n : Nat) (i : I) :
    iterate (ops M).inc n ⟨i⟩ = (iterate M.dec n i).map ofIter := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, ops, preInc]
    cases h : M.dec i with
    | none => rfl
    | some j => exact ih j

/-- [reverse.iter.nav]/6: `n` decrements of the adaptor are `n` increments
of `current`. -/
theorem iterate_dec (M : IterOps I) (n : Nat) (i : I) :
    iterate (ops M).dec n ⟨i⟩ = (iterate M.inc n i).map ofIter := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, ops, preDec]
    cases h : M.inc i with
    | none => rfl
    | some j => exact ih j

/-- [reverse.iterators.general]/1: if the underlying iterator operations are
lawful, so are the adaptor's: `reverse_iterator` is itself a well-behaved
iterator over the same sequence, traversed backwards. -/
theorem ops_lawful (M : IterOps I) (L : M.Lawful) : (ops M).Lawful where
  add_ofNat := by
    rintro ⟨i⟩ n
    rw [iterate_inc]
    show (M.add i (-(n : Int))).map ofIter = _
    rw [L.add_neg]
  add_neg := by
    rintro ⟨i⟩ n
    rw [iterate_dec]
    show (M.add i (- -(n : Int))).map ofIter = _
    rw [Int.neg_neg, L.add_ofNat]
  dec_inc := by
    rintro ⟨i⟩ ⟨j⟩ h
    simp only [ops, preInc, preDec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨c, hc, he⟩ := h
    cases he
    exact ⟨i, L.inc_dec i j hc, rfl⟩
  inc_dec := by
    rintro ⟨i⟩ ⟨j⟩ h
    simp only [ops, preInc, preDec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨c, hc, he⟩ := h
    cases he
    exact ⟨i, L.dec_inc i j hc, rfl⟩
  diff_add := by
    rintro ⟨a⟩ ⟨b⟩ n h
    have h' : M.diff a b = some n := h
    have hadd := L.diff_add b a n h'
    show (M.add a (-n)).map ofIter = some ⟨b⟩
    by_cases hn : 0 ≤ n
    · have e := L.add_ofNat b n.toNat
      rw [Int.toNat_of_nonneg hn, hadd] at e
      have := L.iterate_dec_inc _ _ _ e.symm
      have e2 := L.add_neg a n.toNat
      rw [Int.toNat_of_nonneg hn, this] at e2
      rw [e2]; rfl
    · have e := L.add_neg b (-n).toNat
      rw [Int.toNat_of_nonneg (by omega), Int.neg_neg, hadd] at e
      have := L.iterate_inc_dec _ _ _ e.symm
      have e2 := L.add_ofNat a (-n).toNat
      rw [Int.toNat_of_nonneg (by omega), this] at e2
      rw [e2]; rfl

/-- [reverse.iter.cons]/2, [reverse.iter.conv]/1, [reverse.iter.nav]:
reversing twice restores the direction: an increment of
`reverse_iterator<reverse_iterator<Iterator>>` is an increment of the
innermost `current`. -/
theorem double_reverse_inc (M : IterOps I) (i : I) :
    (ops (ops M)).inc ⟨⟨i⟩⟩ = (M.inc i).map fun j => ⟨⟨j⟩⟩ := by
  simp only [ops, preInc, preDec]
  cases M.inc i <;> rfl

/-! ## Checks: reversing the sequence `[10, 20, 30, 40, 50]` -/

section Checks

/-- [reverse.iterator]: fixture for the checks below (examples in the sequence-position model). -/
private def xs : List Nat := [10, 20, 30, 40, 50]
/-- [reverse.iterator]: fixture for the checks below (examples in the sequence-position model). -/
private def M5 := seqIter 5
/-- [reverse.iterator]: fixture for the checks below (examples in the sequence-position model). -/
private def A5 : ElemOps Nat Nat Nat where
  deref p := xs[p]?
  asPointer := some id
  arrow := none
  index p n := if 0 ≤ (p : Int) + n then xs[((p : Int) + n).toNat]? else none

/-- `rbegin()` is `reverse_iterator(end())`. -/
private def rbegin : ReverseIterator Nat := makeReverseIterator 5
/-- [reverse.iterator]: fixture for the checks below (examples in the sequence-position model). -/
private def rend : ReverseIterator Nat := makeReverseIterator 0

-- [reverse.iterators.general]/1: iteration from the end to the beginning
#guard deref M5 A5 rbegin = some 50
#guard (preInc M5 rbegin).bind (deref M5 A5) = some 40
#guard (iterate (ops M5).inc 4 rbegin).bind (deref M5 A5) = some 10
#guard iterate (ops M5).inc 5 rbegin = some rend
#guard iterate (ops M5).inc 6 rbegin = none
#guard deref M5 A5 rend = none
-- [reverse.iter.elem]/2–3
#guard arrow M5 A5 rbegin = some (some 4)
#guard index A5 rbegin 0 = some 50
#guard index A5 rbegin 4 = some 10
#guard index A5 rbegin 5 = none
-- [reverse.iter.nav]
#guard plus M5 rbegin 2 = some ⟨3⟩
#guard minus M5 rend 2 = some ⟨2⟩
#guard postInc M5 rbegin = some (⟨4⟩, ⟨5⟩)
#guard postDec M5 rend = some (⟨1⟩, ⟨0⟩)
#guard preDec M5 rbegin = none
-- [reverse.iter.cmp]: `rbegin < rend`, although `end > begin`
#guard (opLt (CmpOps.ofCompare (compare : Nat → Nat → Ordering))).map (· rbegin rend) = some true
#guard (opSpaceship (CmpOps.ofCompare (compare : Nat → Nat → Ordering))).map (· rbegin rend)
  = some .lt
#guard (opEq (CmpOps.ofCompare (compare : Nat → Nat → Ordering))).map (· rbegin rbegin) = some true
-- [reverse.iter.nonmember]
#guard difference (fun y x => M5.diff y x) rend rbegin = some 5
#guard difference (fun y x => M5.diff y x) rbegin rend = some (-5)
#guard plusNonMember M5 5 rbegin = some rend
#guard iterMove M5 (fun p => xs[p]?) rbegin = some 50
#guard iterSwap M5 M5 (some fun a b (l : List Nat) =>
    (l[a]?).bind fun va => (l[b]?).map fun vb => (l.set a vb).set b va) rbegin ⟨1⟩ xs
  = some (some [50, 20, 30, 40, 10])
-- [reverse.iterator]/1–2
#guard iteratorConcept M5 = .randomAccess
#guard iteratorConcept (seqIter 5 .bidirectional .bidirectional) = .bidirectional
#guard iteratorCategory .contiguous = .randomAccess
#guard iteratorCategory .bidirectional = .bidirectional
-- [reverse.iter.requirements]
#guard decide (RequirementsMet (seqIter 5 .bidirectional .bidirectional) [.deref, .preInc])
#guard !decide (RequirementsMet (seqIter 5 .bidirectional .bidirectional) [.deref, .subscript])
#guard !decide (RequirementsMet (seqIter 5 .forward .forward) [])
#guard instantiationBehavior (seqIter 5 .forward .forward) [] = .undefined

end Checks

end ReverseIterator

end CppStd.Iterators.Part03
