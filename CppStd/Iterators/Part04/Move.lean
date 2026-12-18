import CppStd.Iterators.Part04.Basic

/-!
# [move.iterators] Move iterators and sentinels
-/

namespace CppStd.Iterators.Part04

/-- [move.iterator] synopsis: `move_iterator<Iterator>`; the exposition-only
member `current`. [move.iterators.general]/1: an adaptor with the same
behavior as the underlying iterator, except for indirection. -/
structure MoveIterator (I : Type) where
  current : I
  deriving Repr, DecidableEq

/-- [move.sentinel] synopsis: `move_sentinel<S>`; the exposition-only member
`last`. -/
structure MoveSentinel (S : Type) where
  last : S
  deriving Repr, DecidableEq

namespace MoveIterator

/-! ### [move.iterator]: member types -/

/-- [move.iterator]/1: the member typedef-name `iterator_concept`. -/
def iteratorConcept (info : IterInfo) : IterTag :=
  if info.models.models .randomAccess then .randomAccess
  else if info.models.models .bidirectional then .bidirectional
  else if info.models.models .forward then .forward
  else .input

/-- [move.iterator]/2: the member typedef-name `iterator_category`: declared
iff `iterator_traits<Iterator>::iterator_category` is valid and denotes a
type; then `random_access_iterator_tag` if that type is derived from it, and
that type otherwise. -/
def iteratorCategory (info : IterInfo) : Option CategoryType :=
  info.traitsCategory.map fun c =>
    if c.derivedFrom .randomAccess then .std .randomAccess else c

/-- [move.iterator] synopsis: the member types of `move_iterator<Iterator>`
(`iterator_type` is `info.type`, which is also `pointer`). -/
def memberTypes (info : IterInfo) : MemberTypes where
  iteratorConcept := some (.std (iteratorConcept info))
  iteratorCategory := iteratorCategory info
  valueType := info.valueType
  differenceType := info.differenceType
  pointer := info.type
  reference := info.rvalueReference

/-- [move.iterator]/1: `iterator_concept` is never `contiguous_iterator_tag`
(nor `output_iterator_tag`). -/
theorem iteratorConcept_ne_contiguous (info : IterInfo) :
    iteratorConcept info ≠ .contiguous ∧ iteratorConcept info ≠ .output := by
  unfold iteratorConcept
  repeat' split
  all_goals exact ⟨by decide, by decide⟩

/-- [move.iterator]/1: `iterator_concept` is `random_access_iterator_tag`
exactly when `Iterator` models `random_access_iterator`. -/
theorem iteratorConcept_randomAccess_iff (info : IterInfo) :
    iteratorConcept info = .randomAccess ↔ info.models.models .randomAccess = true := by
  unfold iteratorConcept
  constructor
  · intro h
    repeat' split at h
    all_goals first | assumption | cases h
  · intro h; simp [h]

/-- [move.iterator]/1: the concept tag never claims more than `Iterator`
models: if it is `t`, the iterator models the concept corresponding to `t`
(given that it models `input_iterator`, [move.iter.requirements]/1). -/
theorem iteratorConcept_sound (info : IterInfo) (hin : info.models.models .input = true) :
    match iteratorConcept info with
    | .randomAccess => info.models.models .randomAccess = true
    | .bidirectional => info.models.models .bidirectional = true
    | .forward => info.models.models .forward = true
    | _ => info.models.models .input = true := by
  unfold iteratorConcept
  by_cases h1 : info.models.models .randomAccess = true
  · simp [h1]
  · by_cases h2 : info.models.models .bidirectional = true
    · simp [h1, h2]
    · by_cases h3 : info.models.models .forward = true
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, hin]

/-- [move.iterator]/2: `iterator_category` is declared if and only if
`iterator_traits<Iterator>::iterator_category` is valid. -/
theorem iteratorCategory_isSome (info : IterInfo) :
    (iteratorCategory info).isSome = info.traitsCategory.isSome := by
  unfold iteratorCategory; cases info.traitsCategory <;> rfl

/-- [move.iterator]/2: the declared category is never derived from
`contiguous_iterator_tag`. -/
theorem iteratorCategory_not_contiguous (info : IterInfo) (c : CategoryType)
    (h : iteratorCategory info = some c) : c.derivedFrom .contiguous = false := by
  unfold iteratorCategory at h
  cases hc : info.traitsCategory with
  | none => rw [hc] at h; cases h
  | some d =>
    rw [hc] at h
    by_cases hd : d.derivedFrom .randomAccess = true
    · simp [hd] at h; subst h; rfl
    · simp [hd] at h; subst h
      exact IterTag.not_contiguous_of_not_randomAccess _ (by simpa [CategoryType.derivedFrom] using hd)

/-! ### [move.iter.requirements] -/

/-- [move.iterator] synopsis: the member functions of `move_iterator` that
can be instantiated. -/
inductive Member where
  | ctor | convCtor | convAssign | baseConst | baseRvalue
  | deref | subscript | preInc | postInc | preDec | postDec
  | plus | plusAssign | minus | minusAssign
  deriving Repr, DecidableEq

/-- [move.iter.requirements]/1: the traversal each member needs: the
bidirectional traversal functions need a bidirectional iterator, the random
access traversal functions a random access iterator, everything else an
input iterator. -/
def Member.required : Member → Traversal
  | .preDec | .postDec => .bidirectional
  | .plus | .plusAssign | .minus | .minusAssign | .subscript => .randomAccess
  | _ => .input

/-- [move.iter.requirements]/1: `Iterator` either meets the *Cpp17* iterator
requirements of level `t` or models the C++20 concept of level `t`. -/
def meetsLevel (info : IterInfo) (t : Traversal) : Bool :=
  info.models.models t || (info.cpp17.map (·.models t)).getD false

/-- [move.iter.requirements]/1: the requirement on the template parameter,
given the member functions that are instantiated. -/
def requirementsMet (info : IterInfo) (instantiated : List Member) : Bool :=
  meetsLevel info .input && instantiated.all fun m => meetsLevel info m.required

/-- [move.iter.requirements]/1, [res.on.functions]/2: violating a "shall"
requirement on a template argument is undefined behavior. -/
def requirementsBehavior (info : IterInfo) (instantiated : List Member) : BehaviorClass :=
  if requirementsMet info instantiated then .defined else .undefined

/-- [move.iter.requirements]/1: a random access iterator (old or new style)
suffices for every member. -/
theorem requirementsMet_of_randomAccess (info : IterInfo)
    (h : meetsLevel info .randomAccess = true) (ms : List Member) :
    requirementsMet info ms = true := by
  have key : ∀ t : Traversal, t.rank ≤ Traversal.randomAccess.rank → meetsLevel info t = true := by
    intro t ht
    have mono : ∀ a : Traversal, a.models .randomAccess = true → a.models t = true := by
      intro a; revert ht; cases a <;> cases t <;> decide
    unfold meetsLevel at h ⊢
    cases hm : info.models.models .randomAccess with
    | true => rw [mono _ hm]; rfl
    | false =>
      rw [hm] at h
      cases hc : info.cpp17 with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        have : c.models .randomAccess = true := by simpa using h
        simp [mono c this]
  unfold requirementsMet
  rw [key .input (by decide)]
  simp only [Bool.true_and, List.all_eq_true]
  intro m _
  apply key
  cases m <;> decide

/-! ### [move.iter.cons] Construction and assignment -/

variable {I U Ref RRef : Type}

/-- [move.iterator] synopsis: the defaulted default constructor
(`requires default_initializable<Iterator>`); the default member initializer
`current = Iterator()` value-initializes `current`. -/
def default (valueInit : I) : MoveIterator I := ⟨valueInit⟩

/-- [move.iter.cons]/1: `explicit move_iterator(Iterator i)`:
initializes `current` with `std::move(i)`. -/
def ofIter (i : I) : MoveIterator I := ⟨i⟩

/-- [move.iter.cons]/2: *Constraints* of the converting constructor:
`is_same_v<U, Iterator>` is false and `const U&` models
`convertible_to<Iterator>`. -/
def convCtorConstraints (E : ConceptEnv) (U Iterator : CppType) : Bool :=
  !E.sameAs U Iterator && E.convertibleTo (constLRef U) Iterator

/-- [move.iter.cons]/3: `move_iterator(const move_iterator<U>& u)`:
initializes `current` with `u.current` (converted by `conv`). -/
def convCtor (conv : U → I) (u : MoveIterator U) : MoveIterator I := ⟨conv u.current⟩

/-- [move.iter.cons]/4: *Constraints* of the converting assignment:
additionally `assignable_from<Iterator&, const U&>` is modeled. -/
def convAssignConstraints (E : ConceptEnv) (U Iterator : CppType) : Bool :=
  convCtorConstraints E U Iterator && E.assignableFrom (lref Iterator) (constLRef U)

/-- [move.iter.cons]/5–6: `operator=(const move_iterator<U>& u)`: assigns
`u.current` to `current` (by `assign`, the assignment `Iterator& = const U&`)
and returns `*this`, i.e. the updated object. -/
def convAssign (assign : I → U → I) (self : MoveIterator I) (u : MoveIterator U) :
    MoveIterator I := ⟨assign self.current u.current⟩

/-- [move.iter.cons]/2,4: neither converting member is a candidate for
`U = Iterator` (those cases are the copy operations). -/
theorem conv_not_same (E : ConceptEnv) (T : CppType) :
    convCtorConstraints E T T = false ∧ convAssignConstraints E T T = false := by
  simp [convCtorConstraints, convAssignConstraints, E.sameAs_refl]

/-- [move.iter.cons]/4: the assignment's constraints imply the
constructor's. -/
theorem convAssignConstraints_imp (E : ConceptEnv) (U T : CppType)
    (h : convAssignConstraints E U T = true) : convCtorConstraints E U T = true := by
  unfold convAssignConstraints at h
  cases hc : convCtorConstraints E U T
  · rw [hc] at h; cases h
  · rfl

/-! ### [move.iter.op.conv] Conversion -/

/-- [move.iter.op.conv]/1: `base() const & noexcept` returns `current`. -/
def base (x : MoveIterator I) : I := x.current

/-- [move.iter.op.conv]/2: `base() &&` returns `std::move(current)`: the
result, and the adaptor left holding a moved-from iterator. -/
def baseMove (ops : IterOps I Ref RRef) (x : MoveIterator I) : I × MoveIterator I :=
  (x.current, ⟨ops.movedFrom x.current⟩)

/-- [move.iter.op.conv]/1–2: both overloads of `base` return the same
value. -/
theorem baseMove_fst (ops : IterOps I Ref RRef) (x : MoveIterator I) :
    (x.baseMove ops).1 = x.base := rfl

/-- [move.iter.cons]/1, [move.iter.op.conv]/1: `base` inverts
construction. -/
theorem base_ofIter (i : I) : (ofIter i).base = i := rfl

/-! ### [move.iter.elem] Element access -/

/-- [move.iter.elem]/1: `operator*`: equivalent to
`return ranges::iter_move(current);`. [move.iterators.general]/1: the
result is an rvalue (`iter_rvalue_reference_t<Iterator>`). -/
def deref (ops : IterOps I Ref RRef) (x : MoveIterator I) : RRef := ops.iterMove x.current

/-- [move.iter.elem]/2: `operator[]`: equivalent to
`return ranges::iter_move(current + n);`. -/
def subscript (ops : IterOps I Ref RRef) (x : MoveIterator I) (n : Int) : RRef :=
  ops.iterMove (ops.add x.current n)

/-! ### [move.iter.nav] Navigation -/

/-- [move.iter.nav]/1–2: `operator++()`: as if by `++current`; returns
`*this`. -/
def preInc (ops : IterOps I Ref RRef) (x : MoveIterator I) : MoveIterator I :=
  ⟨ops.next x.current⟩

/-- [move.iter.nav]/3: `void operator++(int)`: equivalent to `++current`. -/
def postIncVoid (ops : IterOps I Ref RRef) (x : MoveIterator I) : MoveIterator I :=
  ⟨ops.next x.current⟩

/-- [move.iterator] synopsis: `move_iterator operator++(int) requires
forward_iterator<Iterator> = default;` ([over.inc]): returns a copy of the
old value and increments as if by `operator++()`. -/
def postInc (ops : IterOps I Ref RRef) (x : MoveIterator I) : MoveIterator I × MoveIterator I :=
  (x, preInc ops x)

/-- [move.iterator] synopsis: which postfix increment is selected: the
defaulted one iff `Iterator` models `forward_iterator` (it is more
constrained). -/
def postIncReturnsCopy (info : IterInfo) : Bool := info.models.models .forward

/-- [move.iter.nav]/4–5: `operator--()`: as if by `--current`; returns
`*this`. -/
def preDec (ops : IterOps I Ref RRef) (x : MoveIterator I) : MoveIterator I :=
  ⟨ops.prev x.current⟩

/-- [move.iterator] synopsis: `move_iterator operator--(int) = default;`:
returns a copy of the old value and decrements as if by `operator--()`. -/
def postDec (ops : IterOps I Ref RRef) (x : MoveIterator I) : MoveIterator I × MoveIterator I :=
  (x, preDec ops x)

/-- [move.iter.nav]/6: `operator+(n)` returns `move_iterator(current + n)`. -/
def add (ops : IterOps I Ref RRef) (x : MoveIterator I) (n : Int) : MoveIterator I :=
  ofIter (ops.add x.current n)

/-- [move.iter.nav]/7–8: `operator+=(n)`: as if by `current += n;` returns
`*this`. -/
def addAssign (ops : IterOps I Ref RRef) (x : MoveIterator I) (n : Int) : MoveIterator I :=
  ⟨ops.add x.current n⟩

/-- [move.iter.nav]/9: `operator-(n)` returns `move_iterator(current - n)`. -/
def sub (ops : IterOps I Ref RRef) (x : MoveIterator I) (n : Int) : MoveIterator I :=
  ofIter (ops.sub x.current n)

/-- [move.iter.nav]/10–11: `operator-=(n)`: as if by `current -= n;`
returns `*this`. -/
def subAssign (ops : IterOps I Ref RRef) (x : MoveIterator I) (n : Int) : MoveIterator I :=
  ⟨ops.sub x.current n⟩

/-- [move.iter.nav]/3 and synopsis: both postfix increments leave the
iterator in the state `operator++()` does. -/
theorem postInc_state (ops : IterOps I Ref RRef) (x : MoveIterator I) :
    (x.postInc ops).2 = x.preInc ops ∧ x.postIncVoid ops = x.preInc ops ∧
    (x.postInc ops).1 = x := ⟨rfl, rfl, rfl⟩

/-- [move.iter.elem]/2, [move.iter.nav]/6: `x[n]` is `*(x + n)`. -/
theorem subscript_eq (ops : IterOps I Ref RRef) (x : MoveIterator I) (n : Int) :
    x.subscript ops n = (x.add ops n).deref ops := rfl

/-- [move.iterators.general]/1: navigation has "the same behavior as the
underlying iterator": `base` commutes with every navigation operation. -/
theorem base_nav (ops : IterOps I Ref RRef) (x : MoveIterator I) (n : Int) :
    (x.preInc ops).base = ops.next x.base ∧ (x.preDec ops).base = ops.prev x.base ∧
    (x.add ops n).base = ops.add x.base n ∧ (x.addAssign ops n).base = ops.add x.base n ∧
    (x.sub ops n).base = ops.sub x.base n ∧ (x.subAssign ops n).base = ops.sub x.base n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### [move.iter.op.comp] Comparisons -/

variable {I₁ I₂ S : Type}

/-- [move.iter.op.comp]/1–2: `operator==` on two move iterators.
*Constraints*: `x.base() == y.base()` is well-formed and convertible to
`bool` (`none`: the overload does not participate). *Returns*:
`x.base() == y.base()`. -/
def eq (c : CrossOps I₁ I₂) (x : MoveIterator I₁) (y : MoveIterator I₂) : Option Bool :=
  c.eq?.map fun f => f x.base y.base

/-- [move.iter.op.comp]/1–2: the friend `operator==(const move_iterator&,
const move_sentinel<S>&)` for `sentinel_for<Iterator> S`: returns
`x.base() == y.base()`. -/
def eqSentinel (eq : I → S → Bool) (x : MoveIterator I) (y : MoveSentinel S) : Bool :=
  eq x.current y.last

/-- [move.iter.op.comp]/3–4: `operator<`. *Constraints*:
`x.base() < y.base()` well-formed and convertible to `bool`. *Returns*:
`x.base() < y.base()`. -/
def lt (c : CrossOps I₁ I₂) (x : MoveIterator I₁) (y : MoveIterator I₂) : Option Bool :=
  c.lt?.map fun f => f x.base y.base

/-- [move.iter.op.comp]/5–6: `operator>`. *Constraints*:
`y.base() < x.base()` well-formed and convertible to `bool`. *Returns*:
`y < x`. -/
def gt (c' : CrossOps I₂ I₁) (x : MoveIterator I₁) (y : MoveIterator I₂) : Option Bool :=
  lt c' y x

/-- [move.iter.op.comp]/7–8: `operator<=`. *Constraints*:
`y.base() < x.base()` well-formed and convertible to `bool`. *Returns*:
`!(y < x)`. -/
def le (c' : CrossOps I₂ I₁) (x : MoveIterator I₁) (y : MoveIterator I₂) : Option Bool :=
  (lt c' y x).map not

/-- [move.iter.op.comp]/9–10: `operator>=`. *Constraints*:
`x.base() < y.base()` well-formed and convertible to `bool`. *Returns*:
`!(x < y)`. -/
def ge (c : CrossOps I₁ I₂) (x : MoveIterator I₁) (y : MoveIterator I₂) : Option Bool :=
  (lt c x y).map not

/-- [move.iter.op.comp]/11: `operator<=>` for
`three_way_comparable_with<Iterator1> Iterator2`: returns
`x.base() <=> y.base()`, of type `compare_three_way_result_t`. -/
def cmp (c : CrossOps I₁ I₂) (x : MoveIterator I₁) (y : MoveIterator I₂) : Option c.Cat :=
  c.cmp?.map fun f => f x.base y.base

/-- [move.iter.op.comp]/5,7: `>` and `<=` participate under the same
constraint, and `x <= y` is `!(x > y)`. -/
theorem le_eq_not_gt (c' : CrossOps I₂ I₁) (x : MoveIterator I₁) (y : MoveIterator I₂) :
    le c' x y = (gt c' x y).map not := rfl

/-- [move.iter.op.comp]/3,9: `<` and `>=` participate under the same
constraint, and exactly one of `x < y`, `x >= y` is true. -/
theorem lt_xor_ge (c : CrossOps I₁ I₂) (x : MoveIterator I₁) (y : MoveIterator I₂) (b : Bool)
    (h : lt c x y = some b) : ge c x y = some (!b) := by
  unfold ge; rw [h]; rfl

/-- [move.iter.op.comp]/1,3: each relational operator participates in
overload resolution exactly when the underlying expression is available. -/
theorem participates (c : CrossOps I₁ I₂) (c' : CrossOps I₂ I₁) (x : MoveIterator I₁)
    (y : MoveIterator I₂) :
    (eq c x y).isSome = c.eq?.isSome ∧ (lt c x y).isSome = c.lt?.isSome ∧
    (gt c' x y).isSome = c'.lt?.isSome ∧ (le c' x y).isSome = c'.lt?.isSome ∧
    (ge c x y).isSome = c.lt?.isSome ∧ (cmp c x y).isSome = c.cmp?.isSome := by
  unfold le ge gt lt eq cmp
  cases c.eq? <;> cases c.lt? <;> cases c'.lt? <;> cases c.cmp? <;> simp

/-! ### [move.iter.nonmember] Non-member functions -/

/-- [move.iter.nonmember]/1: `operator-(move_iterator<Iterator1>,
move_iterator<Iterator2>) -> decltype(x.base() - y.base())`: returns
`x.base() - y.base()` (SFINAE on the trailing return type). -/
def diff (c : CrossOps I₁ I₂) (x : MoveIterator I₁) (y : MoveIterator I₂) : Option Int :=
  c.diff?.map fun f => f x.base y.base

/-- [move.iter.nonmember]/1: `operator-(const move_sentinel<S>& x, const
move_iterator& y)` for `sized_sentinel_for<Iterator> S`: returns
`x.base() - y.base()`. -/
def sentinelDiff (d : S → I → Int) (x : MoveSentinel S) (y : MoveIterator I) : Int :=
  d x.last y.current

/-- [move.iter.nonmember]/1: `operator-(const move_iterator& x, const
move_sentinel<S>& y)`: returns `x.base() - y.base()`. -/
def diffSentinel (d : I → S → Int) (x : MoveIterator I) (y : MoveSentinel S) : Int :=
  d x.current y.last

/-- [move.iter.nonmember]/2–3: `operator+(n, x)`. *Constraints*:
`x.base() + n` is well-formed and has type `Iterator` (`addHasTypeIterator`).
*Returns*: `x + n`. -/
def nPlus (addHasTypeIterator : Bool) (ops : IterOps I Ref RRef) (n : Int)
    (x : MoveIterator I) : Option (MoveIterator I) :=
  if addHasTypeIterator then some (x.add ops n) else none

/-- [move.iter.nonmember]/4: the friend `iter_move`: equivalent to
`return ranges::iter_move(i.current);`. -/
def iterMove (ops : IterOps I Ref RRef) (i : MoveIterator I) : RRef := ops.iterMove i.current

/-- [move.iter.nonmember]/4: the exception specification of `iter_move`:
`noexcept(noexcept(ranges::iter_move(i.current)))`. -/
def iterMoveNoexcept (ops : IterOps I Ref RRef) : Bool := ops.iterMoveNoexcept

/-- [move.iter.nonmember]/5: the friend `iter_swap` for
`indirectly_swappable<Iterator> Iterator2`: equivalent to
`ranges::iter_swap(x.current, y.current)` — the effect on the program state
`σ` is that of the underlying `ranges::iter_swap` ([iterator.cust.swap]),
and it is `noexcept` iff the underlying one is. -/
def iterSwap {σ : Type} (swap : I₁ → I₂ → σ → σ) (x : MoveIterator I₁) (y : MoveIterator I₂) :
    σ → σ := swap x.current y.current

/-- [move.iter.nonmember]/6: `make_move_iterator(i)` returns
`move_iterator<Iterator>(std::move(i))`. -/
def makeMoveIterator (i : I) : MoveIterator I := ofIter i

/-- [move.iter.nonmember]/4, [move.iter.elem]/1: `iter_move(i)` and `*i`
agree. -/
theorem iterMove_eq_deref (ops : IterOps I Ref RRef) (i : MoveIterator I) :
    iterMove ops i = i.deref ops := rfl

/-- [move.iter.nonmember]/2–3: when it participates, `n + x` is `x + n`. -/
theorem nPlus_eq (ops : IterOps I Ref RRef) (n : Int) (x : MoveIterator I) :
    nPlus true ops n x = some (x.add ops n) := rfl

end MoveIterator

namespace MoveSentinel

variable {S S2 I Ref RRef : Type}

/-! ### [move.sent.ops] Operations -/

/-- [move.sent.ops]/1: `move_sentinel()`: value-initializes `last`. -/
def default (valueInit : S) : MoveSentinel S := ⟨valueInit⟩

/-- [move.sent.ops]/1: the default constructor is a constexpr constructor
if `is_trivially_default_constructible_v<S>` is true (the draft gives no
converse; `none` records that nothing is said otherwise). -/
def defaultCtorIsConstexpr (isTriviallyDefaultConstructible : Bool) : Option Bool :=
  if isTriviallyDefaultConstructible then some true else none

/-- [move.sent.ops]/2: `explicit move_sentinel(S s)`: initializes `last`
with `std::move(s)`. -/
def ofSentinel (s : S) : MoveSentinel S := ⟨s⟩

/-- [move.sent.ops]/3: `move_sentinel(const move_sentinel<S2>& s)`
(`requires convertible_to<const S2&, S>`): initializes `last` with
`s.last`. -/
def convCtor (conv : S2 → S) (s : MoveSentinel S2) : MoveSentinel S := ⟨conv s.last⟩

/-- [move.sentinel] synopsis: the *requires-clause* of the converting
constructor. -/
def convCtorRequires (E : ConceptEnv) (S2 S : CppType) : Bool :=
  E.convertibleTo (constLRef S2) S

/-- [move.sent.ops]/4: `operator=(const move_sentinel<S2>& s)`
(`requires assignable_from<S&, const S2&>`): equivalent to
`last = s.last; return *this;`. -/
def convAssign (assign : S → S2 → S) (self : MoveSentinel S) (s : MoveSentinel S2) :
    MoveSentinel S := ⟨assign self.last s.last⟩

/-- [move.sentinel] synopsis: the *requires-clause* of the converting
assignment. -/
def convAssignRequires (E : ConceptEnv) (S2 S : CppType) : Bool :=
  E.assignableFrom (lref S) (constLRef S2)

/-- [move.sent.ops]/5: `base()` returns `last`. -/
def base (x : MoveSentinel S) : S := x.last

/-- [move.sent.ops]/2,5: `base` inverts construction. -/
theorem base_ofSentinel (s : S) : (ofSentinel s).base = s := rfl

/-- [move.sentinel]/1: when `S` and `I` model `sentinel_for<S, I>`,
`move_sentinel<S>` and `move_iterator<I>` model `sentinel_for` as well:
`[i, s)` denotes a range of `n` elements exactly when
`[move_iterator(i), move_sentinel(s))` does. -/
theorem sentinel_for (ops : IterOps I Ref RRef) (eq : I → S → Bool) (i : I) (s : S) (n : Nat) :
    DenotesRange ops.next eq i s n ↔
    DenotesRange (MoveIterator.preInc ops) (MoveIterator.eqSentinel eq)
      (MoveIterator.ofIter i) (ofSentinel s) n := by
  constructor
  · intro h
    exact h.map MoveIterator.ofIter ofSentinel (fun _ => rfl) (fun _ _ => rfl)
  · intro h
    exact h.map MoveIterator.current MoveSentinel.last (fun _ => rfl) (fun _ _ => rfl)

end MoveSentinel

/-! ### Examples -/

/-- A pointer-like random access iterator into a sequence: positions are
integers. Used for the examples of this unit. -/
def indexOps : IterOps Int Int Int where
  deref := id
  iterMove := id
  next := (· + 1)
  prev := (· - 1)
  add := (· + ·)
  sub := (· - ·)
  movedFrom := id
  iterMoveNoexcept := true

/-- Homogeneous comparison operations of `indexOps`. -/
def indexCross : CrossOps Int Int where
  eq? := some (· == ·)
  lt? := some (fun a b => decide (a < b))
  Cat := Ordering
  cmp? := some compare
  diff? := some (· - ·)

-- [move.iterators.general]/2 (example): `[make_move_iterator(begin), make_move_iterator(end))`
-- visits the same positions as `[begin, end)`.
example : DenotesRange (MoveIterator.preInc indexOps)
    (MoveIterator.eqSentinel (fun (a b : Int) => a == b))
    (MoveIterator.makeMoveIterator (0 : Int)) (MoveSentinel.ofSentinel (2 : Int)) 2 :=
  .cons rfl (.cons rfl (.nil rfl))

#guard ((MoveIterator.makeMoveIterator (3 : Int)).add indexOps 4).base == 7
#guard (MoveIterator.makeMoveIterator (3 : Int)).subscript indexOps 4 == 7
#guard MoveIterator.lt indexCross ⟨1⟩ ⟨2⟩ == some true
#guard MoveIterator.ge indexCross ⟨1⟩ ⟨2⟩ == some false
#guard MoveIterator.diff indexCross ⟨5⟩ ⟨2⟩ == some 3

end CppStd.Iterators.Part04
