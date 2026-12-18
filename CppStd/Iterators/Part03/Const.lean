import CppStd.Iterators.Part03.RangeOps
import CppStd.Iterators.Part03.Reverse

/-!
# [const.iterators]: `basic_const_iterator`, `const_iterator`, `const_sentinel`
-/

set_option linter.deprecated false

namespace CppStd.Iterators.Part03

/-! ## [const.iterators.alias]: alias templates (type level) -/

/-- [const.iterators.alias], [const.iterators.iterator]: the type-level
environment the alias templates are computed in. `T` is the set of types
(for instance `CppType` with a decision procedure for sameness); the fields
are the type functions owned by other subclauses. -/
structure ConstTypeEnv (T : Type) where
  /-- `input_iterator<X>` is modeled ([iterator.concept.input]). -/
  inputIterator : T → Bool
  /-- `iter_value_t<X>` ([readable.traits]). -/
  iterValue : T → T
  /-- `iter_reference_t<X>` ([iterator.synopsis]). -/
  iterReference : T → T
  /-- `iter_rvalue_reference_t<X>` ([iterator.synopsis]). -/
  iterRvalueReference : T → T
  /-- `const X&&` ([dcl.ref]). -/
  constRvalueRef : T → T
  /-- `common_reference_t<A, B>` ([meta.trans.other]). -/
  commonReference : T → T → T
  /-- The specialization `basic_const_iterator<X>`. -/
  basicConst : T → T
  /-- Whether a type is a specialization of `basic_const_iterator`. -/
  isBasicConst : T → Bool
  /-- `basic_const_iterator<X>` is such a specialization. -/
  basicConst_isBasicConst : ∀ x, isBasicConst (basicConst x) = true

namespace ConstTypeEnv
variable {T : Type} [DecidableEq T] (E : ConstTypeEnv T)

/-- [const.iterators.alias]: `iter_const_reference_t<It> =
common_reference_t<const iter_value_t<It>&&, iter_reference_t<It>>`. -/
def iterConstReference (it : T) : T :=
  E.commonReference (E.constRvalueRef (E.iterValue it)) (E.iterReference it)

/-- [const.iterators.alias]: the exposition-only concept
`constant-iterator<It> = input_iterator<It> &&
same_as<iter_const_reference_t<It>, iter_reference_t<It>>`. -/
def constantIterator (it : T) : Bool :=
  E.inputIterator it && decide (E.iterConstReference it = E.iterReference it)

/-- [const.iterators.alias]/1: `const_iterator<I>` (for `input_iterator I`):
"If `I` models *constant-iterator*, `I`. Otherwise,
`basic_const_iterator<I>`." -/
def constIterator (i : T) : T :=
  if E.constantIterator i then i else E.basicConst i

/-- [const.iterators.alias]/2: `const_sentinel<S>` (for `semiregular S`):
"If `S` models `input_iterator`, `const_iterator<S>`. Otherwise, `S`." -/
def constSentinel (s : T) : T :=
  if E.inputIterator s then E.constIterator s else s

/-- [const.iterators.iterator]/1: the exposition-only concept
*not-a-const-iterator*: "`false` if `I` is a specialization of
`basic_const_iterator` and `true` otherwise." -/
def notAConstIterator (i : T) : Bool := !E.isBasicConst i

/-- [const.iterators.iterator] (synopsis): the exposition-only alias
`iter-const-rvalue-reference-t<I> =
common_reference_t<const iter_value_t<I>&&, iter_rvalue_reference_t<I>>`. -/
def iterConstRvalueReference (i : T) : T :=
  E.commonReference (E.constRvalueRef (E.iterValue i)) (E.iterRvalueReference i)

omit [DecidableEq T] in
/-- [const.iterators.iterator]/1: a specialization of `basic_const_iterator`
does not model *not-a-const-iterator*. -/
theorem notAConstIterator_basicConst (i : T) : E.notAConstIterator (E.basicConst i) = false := by
  simp [notAConstIterator, E.basicConst_isBasicConst]

/-- [const.iterators.alias]/1: `const_iterator<I>` is `I` itself exactly for
constant iterators that are not `basic_const_iterator<I>`-shaped fixed
points; in particular for a constant iterator it is the identity. -/
theorem constIterator_of_constant (i : T) (h : E.constantIterator i = true) :
    E.constIterator i = i := by
  simp [constIterator, h]

/-- [const.iterators.alias]/1–2: for an input iterator, `const_sentinel` and
`const_iterator` agree, so an iterator/sentinel pair of the same type stays a
pair of the same type. -/
theorem constSentinel_of_input (s : T) (h : E.inputIterator s = true) :
    E.constSentinel s = E.constIterator s := by
  simp [constSentinel, h]

/-- [const.iterators.alias]/2: a sentinel that is not an iterator is
unchanged. -/
theorem constSentinel_of_not_input (s : T) (h : E.inputIterator s = false) :
    E.constSentinel s = s := by
  simp [constSentinel, h]

/-- [const.iterators.general]/2: "Specializations of `basic_const_iterator`
are constant iterators." The facts about `basic_const_iterator<I>` used are
those of its synopsis: it is an input iterator, its `value_type` is
`iter_value_t<I>`, and `operator*` returns `iter_const_reference_t<I>`; the
property of `common_reference_t` needed is that it is idempotent on its own
result ([meta.trans.other], owner). -/
theorem basicConst_constant (i : T)
    (hin : E.inputIterator (E.basicConst i) = true)
    (hval : E.iterValue (E.basicConst i) = E.iterValue i)
    (href : E.iterReference (E.basicConst i) = E.iterConstReference i)
    (hidem : E.commonReference (E.constRvalueRef (E.iterValue i)) (E.iterConstReference i)
      = E.iterConstReference i) :
    E.constantIterator (E.basicConst i) = true := by
  simp [constantIterator, hin, iterConstReference, hval, href] at hidem ⊢
  exact hidem

/-- [const.iterators.alias]/1, [const.iterators.general]/2: under the same
facts, `const_iterator<I>` always models *constant-iterator*, and
`const_iterator` is idempotent. -/
theorem constIterator_constant (i : T)
    (hin : E.inputIterator (E.basicConst i) = true)
    (hval : E.iterValue (E.basicConst i) = E.iterValue i)
    (href : E.iterReference (E.basicConst i) = E.iterConstReference i)
    (hidem : E.commonReference (E.constRvalueRef (E.iterValue i)) (E.iterConstReference i)
      = E.iterConstReference i) :
    E.constantIterator (E.constIterator i) = true ∧
      E.constIterator (E.constIterator i) = E.constIterator i := by
  have key : E.constantIterator (E.constIterator i) = true := by
    unfold constIterator
    by_cases h : E.constantIterator i = true
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact E.basicConst_constant i hin hval href hidem
  exact ⟨key, E.constIterator_of_constant _ key⟩

end ConstTypeEnv

/-! ## [const.iterators.iterator], [const.iterators.types] -/

/-- [const.iterators.iterator] (synopsis): the abstract state of a
`basic_const_iterator<Iterator>`: the exposition-only member
`Iterator current_`. -/
structure BasicConstIterator (I : Type) where
  current : I
  deriving Repr, DecidableEq

/-- [const.iterators.types]/1: `iterator_concept`: `contiguous_iterator_tag`
if `Iterator` models `contiguous_iterator`; otherwise
`random_access_iterator_tag` if it models `random_access_iterator`; otherwise
`bidirectional_iterator_tag` if it models `bidirectional_iterator`; otherwise
`forward_iterator_tag` if it models `forward_iterator`; otherwise
`input_iterator_tag`. -/
def BasicConstIterator.iteratorConcept (c : IterConcept) : IteratorTag :=
  if c.models .contiguous then .contiguous
  else if c.models .randomAccess then .randomAccess
  else if c.models .bidirectional then .bidirectional
  else if c.models .forward then .forward
  else .input

/-- [const.iterators.types]/2: "`iterator_category` is declared if and only
if `Iterator` models `forward_iterator`. In that case [it] denotes the type
`iterator_traits<Iterator>::iterator_category`." -/
def BasicConstIterator.iteratorCategory (c : IterConcept) (tr : IteratorTraits) : Option CppType :=
  if c.models .forward then some tr.iteratorCategory else none

/-- [const.iterators.types]/2: the member is present exactly for forward
iterators. -/
theorem BasicConstIterator.iteratorCategory_isSome (c : IterConcept) (tr : IteratorTraits) :
    (BasicConstIterator.iteratorCategory c tr).isSome = c.models .forward := by
  unfold BasicConstIterator.iteratorCategory; split <;> simp_all

/-- [const.iterators.types]/1: the chosen tag is the strongest one the
iterator's concept supports: it is the table below. -/
theorem BasicConstIterator.iteratorConcept_table :
    IterConcept.rec (motive := fun _ => IteratorTag) .input .input .forward .bidirectional
      .randomAccess .contiguous = BasicConstIterator.iteratorConcept := by
  funext c; cases c <;> rfl

/-- [const.iterators.iterator] (synopsis): the member types of
`basic_const_iterator<Iterator>`, including the exposition-only `reference`
and `rvalue-reference`. -/
structure ConstMemberTypes (T : Type) where
  /-- `iterator_type = Iterator`. -/
  iteratorType : T
  /-- `value_type = iter_value_t<Iterator>`. -/
  valueType : T
  /-- *reference* `= iter_const_reference_t<Iterator>`. -/
  reference : T
  /-- *rvalue-reference* `= iter-const-rvalue-reference-t<Iterator>`. -/
  rvalueReference : T
  /-- `difference_type = iter_difference_t<Iterator>`. -/
  differenceType : T
  /-- `iterator_concept` ([const.iterators.types]/1). -/
  iteratorConcept : IteratorTag
  /-- `iterator_category`, "not always present" ([const.iterators.types]/2). -/
  hasIteratorCategory : Bool

/-- [const.iterators.iterator] (synopsis), [const.iterators.types]: the member
types of `basic_const_iterator<it>`; `iterDifference` is
`iter_difference_t<Iterator>` ([incrementable.traits], owner). -/
def BasicConstIterator.memberTypes {T : Type} [DecidableEq T] (E : ConstTypeEnv T) (it : T)
    (c : IterConcept) (iterDifference : T) : ConstMemberTypes T where
  iteratorType := it
  valueType := E.iterValue it
  reference := E.iterConstReference it
  rvalueReference := E.iterConstRvalueReference it
  differenceType := iterDifference
  iteratorConcept := BasicConstIterator.iteratorConcept c
  hasIteratorCategory := c.models .forward

namespace BasicConstIterator
variable {I : Type}

/-! ## [const.iterators.ops] -/

/-- [const.iterators.iterator] (synopsis): the defaulted default constructor
`basic_const_iterator() requires default_initializable<Iterator> = default`
with the default member initializer `current_ = Iterator()`. `valueInit` is
`Iterator()` if `default_initializable<Iterator>` is modeled. -/
def default (valueInit : Option I) : Option (BasicConstIterator I) := valueInit.map (⟨·⟩)

/-- [const.iterators.ops]/1: `basic_const_iterator(Iterator current)`:
"Initializes `current_` with `std::move(current)`." -/
def ofIter (current : I) : BasicConstIterator I := ⟨current⟩

/-- [const.iterators.ops]/2: `basic_const_iterator(basic_const_iterator<U> current)`
for `convertible_to<Iterator> U`: "Initializes `current_` with
`std::move(current.current_)`." `conv` is the conversion from `U`; `none`
when `convertible_to<U, Iterator>` is not modeled. -/
def ofConst {U : Type} (conv : Option (U → I)) (current : BasicConstIterator U) :
    Option (BasicConstIterator I) :=
  conv.map fun c => ⟨c current.current⟩

/-- [const.iterators.ops]/3: `basic_const_iterator(T&& current)` for
`different-from<basic_const_iterator> T` with `convertible_to<T, Iterator>`:
"Initializes `current_` with `std::forward<T>(current)`." `none` when a
constraint is not satisfied. -/
def ofConvertible {T : Type} (differentFromSelf : Bool) (conv : Option (T → I)) (current : T) :
    Option (BasicConstIterator I) :=
  if differentFromSelf then conv.map fun c => ⟨c current⟩ else none

/-- [const.iterators.ops]/4: `base() const & noexcept`: "Equivalent to:
`return current_;`". -/
def base (i : BasicConstIterator I) : I := i.current

/-- [const.iterators.ops]/5: `base() &&`: "Equivalent to:
`return std::move(current_);`". The result is the returned iterator and the
state of `*this` afterwards; `movedFrom` gives the moved-from state of an
`Iterator` ([lib.types.movedfrom], owner). -/
def baseMove (movedFrom : I → I) (i : BasicConstIterator I) : I × BasicConstIterator I :=
  (i.current, ⟨movedFrom i.current⟩)

/-- [const.iterators.ops]: the element-access operations of the underlying
iterator: `R = iter_reference_t<Iterator>`, `CR` = *reference* =
`iter_const_reference_t<Iterator>`, `P` = the type of a pointer to const
`value_type`. -/
structure ConstElemOps (I R CR P : Type) where
  /-- `*i`. -/
  deref : I → Option R
  /-- `i[n]`. -/
  index : I → Int → Option R
  /-- `static_cast<reference>(r)`. -/
  cast : R → CR
  /-- `is_lvalue_reference_v<iter_reference_t<Iterator>>`. -/
  refIsLvalue : Bool
  /-- `same_as<remove_cvref_t<iter_reference_t<Iterator>>, value_type>`. -/
  refIsValue : Bool
  /-- `to_address(i)` ([pointer.conversion], owner), for contiguous
  iterators. -/
  toAddress : I → Option P
  /-- `addressof(r)` ([specialized.addressof], owner). -/
  addressOf : R → P

variable {R CR P : Type}

/-- [const.iterators.ops]/6: `operator*()`: "Equivalent to:
`return static_cast<reference>(*current_);`". -/
def deref (A : ConstElemOps I R CR P) (i : BasicConstIterator I) : Option CR :=
  (A.deref i.current).map A.cast

/-- [const.iterators.ops]/7: the *requires-clause* of `operator->`:
`is_lvalue_reference_v<iter_reference_t<Iterator>> &&
same_as<remove_cvref_t<iter_reference_t<Iterator>>, value_type>`. -/
def arrowConstraint (A : ConstElemOps I R CR P) : Bool := A.refIsLvalue && A.refIsValue

/-- [const.iterators.ops]/7: `operator->()`: *Returns*: "If `Iterator` models
`contiguous_iterator`, `to_address(current_)`; otherwise,
`addressof(*current_)`." -/
def arrow (M : IterOps I) (A : ConstElemOps I R CR P) (i : BasicConstIterator I) : Option P :=
  if M.concept_.models .contiguous then A.toAddress i.current
  else (A.deref i.current).map A.addressOf

/-- [const.iterators.ops]/8: `operator++()`: "Equivalent to:
`++current_; return *this;`". -/
def preInc (M : IterOps I) (i : BasicConstIterator I) : Option (BasicConstIterator I) :=
  (M.inc i.current).map (⟨·⟩)

/-- [const.iterators.ops]/9 and synopsis: `operator++(int)`. For a
`forward_iterator` the defaulted overload
`basic_const_iterator operator++(int) requires forward_iterator<Iterator> = default`
is more constrained and is selected: it returns the old value (`some old`).
Otherwise `void operator++(int)`: "Equivalent to: `++current_;`", returning
nothing. The result is the new state and the returned value, if any. -/
def postInc (M : IterOps I) (i : BasicConstIterator I) :
    Option (BasicConstIterator I × Option (BasicConstIterator I)) :=
  (M.inc i.current).map fun c =>
    (⟨c⟩, if M.concept_.models .forward then some i else none)

/-- [const.iterators.ops]/10: the *requires-clause* of `operator--()`:
`bidirectional_iterator<Iterator>`. -/
def decConstraint (M : IterOps I) : Bool := M.concept_.models .bidirectional

/-- [const.iterators.ops]/10: `operator--()`: "Equivalent to:
`--current_; return *this;`". -/
def preDec (M : IterOps I) (i : BasicConstIterator I) : Option (BasicConstIterator I) :=
  (M.dec i.current).map (⟨·⟩)

/-- [const.iterators.iterator] (synopsis): `operator--(int) = default`: the
defaulted postfix decrement copies `*this`, applies `--*this`, and returns
the copy ([over.inc], owner); it is usable only when `operator--()` is. -/
def postDec (M : IterOps I) (i : BasicConstIterator I) :
    Option (BasicConstIterator I × BasicConstIterator I) :=
  (preDec M i).map fun i' => (i', i)

/-- [const.iterators.ops]: the *requires-clause*
`random_access_iterator<Iterator>` shared by `+=`, `-=`, `[]`, the relational
operators and the arithmetic operators. -/
def randomAccessConstraint (M : IterOps I) : Bool := M.concept_.models .randomAccess

/-- [const.iterators.ops]/11: "Let *op* be the operator": the two compound
assignment operators specified together. -/
inductive CompoundOp where
  | plusAssign | minusAssign
  deriving Repr, DecidableEq

/-- [const.iterators.ops]/11–12: `operator+=(n)` and `operator-=(n)`:
"Equivalent to: `current_ op n; return *this;`". -/
def compoundAssign (M : IterOps I) (op : CompoundOp) (i : BasicConstIterator I) (n : Int) :
    Option (BasicConstIterator I) :=
  match op with
  | .plusAssign => (M.add i.current n).map (⟨·⟩)
  | .minusAssign => (M.sub i.current n).map (⟨·⟩)

/-- [const.iterators.ops]/13: `operator[](n)`: "Equivalent to:
`return static_cast<reference>(current_[n]);`". -/
def index (A : ConstElemOps I R CR P) (i : BasicConstIterator I) (n : Int) : Option CR :=
  (A.index i.current n).map A.cast

/-- [const.iterators.ops]/14: `operator==(const S& s)` for
`sentinel_for<Iterator> S`: "Equivalent to: `return current_ == s;`". -/
def eqSentinel {S : Type} (Sn : SentOps I S) (i : BasicConstIterator I) (s : S) : Bool :=
  Sn.eq i.current s

/-- [const.iterators.ops]/15–16: the constraints of the conversion operators
`operator CI() const &` and `operator CI() &&`: *not-a-const-iterator*`<CI>`,
*constant-iterator*`<CI>`, and `convertible_to<Iterator const&, CI>`
(respectively `convertible_to<Iterator, CI>`), the last given by the
presence of the conversion function. -/
def convConstraint {T : Type} [DecidableEq T] (E : ConstTypeEnv T) (ci : T)
    {CI : Type} (conv : Option (I → CI)) : Bool :=
  E.notAConstIterator ci && E.constantIterator ci && conv.isSome

/-- [const.iterators.ops]/15: `operator CI() const &`: *Returns* `current_`
(converted to `CI`). `none` when the constraints are not satisfied. -/
def toConstantIterator {T : Type} [DecidableEq T] (E : ConstTypeEnv T) (ci : T) {CI : Type}
    (conv : Option (I → CI)) (i : BasicConstIterator I) : Option CI :=
  if E.notAConstIterator ci && E.constantIterator ci then conv.map (· i.current) else none

/-- [const.iterators.ops]/16: `operator CI() &&`: *Returns*
`std::move(current_)` (converted to `CI`), leaving `*this` moved-from. -/
def toConstantIteratorMove {T : Type} [DecidableEq T] (E : ConstTypeEnv T) (ci : T) {CI : Type}
    (conv : Option (I → CI)) (movedFrom : I → I) (i : BasicConstIterator I) :
    Option (CI × BasicConstIterator I) :=
  (toConstantIterator E ci conv i).map fun r => (r, ⟨movedFrom i.current⟩)

/-- [const.iterators.ops]/15: the conversion exists exactly when its
constraints hold. -/
theorem toConstantIterator_isSome {T : Type} [DecidableEq T] (E : ConstTypeEnv T) (ci : T)
    {CI : Type} (conv : Option (I → CI)) (i : BasicConstIterator I) :
    (toConstantIterator E ci conv i).isSome = convConstraint E ci conv := by
  unfold toConstantIterator convConstraint
  cases E.notAConstIterator ci <;> cases E.constantIterator ci <;> cases conv <;> rfl

/-- [const.iterators.ops]/15: a `basic_const_iterator` never converts to
another specialization of `basic_const_iterator` through this operator. -/
theorem toConstantIterator_basicConst {T : Type} [DecidableEq T] (E : ConstTypeEnv T) (x : T)
    {CI : Type} (conv : Option (I → CI)) (i : BasicConstIterator I) :
    toConstantIterator E (E.basicConst x) conv i = none := by
  simp [toConstantIterator, E.notAConstIterator_basicConst]

/-- [const.iterators.ops]/17, /19, /21: "Let *op* be the operator": the
relational operators and `<=>` specified together. -/
inductive RelOp where
  | lt | gt | le | ge
  deriving Repr, DecidableEq

/-- [const.iterators.ops]/17–22: the comparison expressions of the underlying
iterator type against a type `J` (itself, or a type `I` it is
`totally_ordered_with`): `rel op a b` is `a op b`, `relRev op b a` is
`b op a`; `threeWay` is `a <=> b` when `three_way_comparable_with` is
modeled. `totallyOrdered` records `totally_ordered_with<Iterator, J>`. -/
structure ConstCmpOps (I J : Type) where
  totallyOrdered : Bool
  rel : RelOp → I → J → Bool
  relRev : RelOp → J → I → Bool
  threeWay : Option (I → J → Ordering)

/-- [const.iterators.ops]/17–18: the constraint of the relational operators
against another `basic_const_iterator`: `random_access_iterator<Iterator>`;
for `<=>` additionally `three_way_comparable<Iterator>`. -/
def relSelfConstraint (M : IterOps I) (C : ConstCmpOps I I) (spaceship : Bool) : Bool :=
  randomAccessConstraint M && (!spaceship || C.threeWay.isSome)

/-- [const.iterators.ops]/17–18: `operator<`, `>`, `<=`, `>=` against
`const basic_const_iterator& y`: "Equivalent to:
`return current_ op y.current_;`". -/
def relSelf (C : ConstCmpOps I I) (op : RelOp) (x y : BasicConstIterator I) : Bool :=
  C.rel op x.current y.current

/-- [const.iterators.ops]/17–18: `operator<=>` against
`const basic_const_iterator& y`: `current_ <=> y.current_`. -/
def spaceshipSelf (C : ConstCmpOps I I) (x y : BasicConstIterator I) : Option Ordering :=
  C.threeWay.map fun f => f x.current y.current

variable {J : Type}

/-- [const.iterators.ops]/19–20: the constraint of the relational operators
against `const I& y` for *different-from*`<basic_const_iterator> I`:
`random_access_iterator<Iterator> && totally_ordered_with<Iterator, I>`; for
`<=>` additionally `three_way_comparable_with<Iterator, I>`. -/
def relOtherConstraint (M : IterOps I) (C : ConstCmpOps I J) (differentFromSelf spaceship : Bool) :
    Bool :=
  differentFromSelf && randomAccessConstraint M && C.totallyOrdered &&
    (!spaceship || C.threeWay.isSome)

/-- [const.iterators.ops]/19–20: `operator op(const I& y)`: "Equivalent to:
`return current_ op y;`". -/
def relOther (C : ConstCmpOps I J) (op : RelOp) (x : BasicConstIterator I) (y : J) : Bool :=
  C.rel op x.current y

/-- [const.iterators.ops]/19–20: `operator<=>(const I& y)`:
`current_ <=> y`. -/
def spaceshipOther (C : ConstCmpOps I J) (x : BasicConstIterator I) (y : J) : Option Ordering :=
  C.threeWay.map fun f => f x.current y

/-- [const.iterators.ops]/21–22: the constraint of the friend relational
operators `operator op(const I& x, const basic_const_iterator<J>& y)`:
*not-a-const-iterator*`<I>`, `same_as<Iterator> J`,
`random_access_iterator<Iterator>` and `totally_ordered_with<Iterator, I>`. -/
def relFriendConstraint (M : IterOps I) (C : ConstCmpOps I J) (notAConstIterator : Bool) : Bool :=
  notAConstIterator && randomAccessConstraint M && C.totallyOrdered

/-- [const.iterators.ops]/21–22: the friend relational operators:
"Equivalent to: `return x op y.current_;`". -/
def relFriend (C : ConstCmpOps I J) (op : RelOp) (x : J) (y : BasicConstIterator I) : Bool :=
  C.relRev op x y.current

/-- [const.iterators.ops]/23: `operator+(i, n)` and `operator+(n, i)`:
"Equivalent to: `return basic_const_iterator(i.current_ + n);`". -/
def plus (M : IterOps I) (i : BasicConstIterator I) (n : Int) : Option (BasicConstIterator I) :=
  (M.add i.current n).map ofIter

/-- [const.iterators.ops]/23: `operator+(n, i)`, specified together with
`operator+(i, n)`. -/
def plusLeft (M : IterOps I) (n : Int) (i : BasicConstIterator I) : Option (BasicConstIterator I) :=
  plus M i n

/-- [const.iterators.ops]/24: `operator-(i, n)`: "Equivalent to:
`return basic_const_iterator(i.current_ - n);`". -/
def minus (M : IterOps I) (i : BasicConstIterator I) (n : Int) : Option (BasicConstIterator I) :=
  (M.sub i.current n).map ofIter

/-- [const.iterators.ops]/25: `operator-(const S& y)` for
`sized_sentinel_for<Iterator> S`: "Equivalent to: `return current_ - y;`".
`diff` is the underlying `i - s`. -/
def diffSentinel {S : Type} (diff : I → S → Option Int) (i : BasicConstIterator I) (y : S) :
    Option Int :=
  diff i.current y

/-- [const.iterators.ops]/26: the constraints of the friend
`operator-(const S& x, const basic_const_iterator& y)`:
*not-a-const-iterator*`<S>` and `sized_sentinel_for<S, Iterator>`. -/
def diffFriendConstraint {S : Type} (notAConstIterator : Bool) (Sn : SentOps I S) : Bool :=
  notAConstIterator && Sn.diff.isSome

/-- [const.iterators.ops]/26: `operator-(x, y)`: "Equivalent to:
`return x - y.current_;`". The outer `none`: `sized_sentinel_for<S, Iterator>`
is not modeled. -/
def diffFriend {S : Type} (Sn : SentOps I S) (x : S) (y : BasicConstIterator I) :
    Option (Option Int) :=
  Sn.diff.map fun d => d x y.current

/-- [const.iterators.iterator] (synopsis): the friend `iter_move`, defined in
the class body:
`return static_cast<rvalue-reference>(ranges::iter_move(i.current_));`.
`iterMove` is `ranges::iter_move` on the underlying iterator
([iterator.cust.move], owner) and `cast` the `static_cast`. -/
def iterMove {RR CRR : Type} (iterMove : I → Option RR) (cast : RR → CRR)
    (i : BasicConstIterator I) : Option CRR :=
  (iterMove i.current).map cast

/-- [const.iterators.iterator] (synopsis): `iter_move` is
`noexcept(noexcept(static_cast<rvalue-reference>(ranges::iter_move(i.current_))))`:
both the underlying `iter_move` and the conversion must be non-throwing. -/
def iterMoveNoexcept (noexceptIterMove noexceptCast : Bool) : Bool :=
  noexceptIterMove && noexceptCast

/-! ## [const.iterators.general]/1: same behavior as the underlying iterator -/

/-- [const.iterators.general]/1: the iterator operations of
`basic_const_iterator<Iterator>`, assembled from [const.iterators.types]/1
and [const.iterators.ops]/8, /10, /23, /25. `iterator_category` exists only
for forward iterators ([const.iterators.types]/2); for other iterators the
*Cpp17* category is kept as the underlying one. -/
def ops (M : IterOps I) : IterOps (BasicConstIterator I) where
  cpp17 := M.cpp17
  concept_ := M.concept_
  inc := preInc M
  dec := preDec M
  add i n := plus M i n
  diff a b := diffSentinel (fun i s => M.diff i s) a b.current

/-- [const.iterators.ops]/8: `n` increments of the adaptor are `n` increments
of `current_`. -/
theorem iterate_inc (M : IterOps I) (n : Nat) (i : I) :
    iterate (ops M).inc n ⟨i⟩ = (iterate M.inc n i).map ofIter := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, ops, preInc]
    cases h : M.inc i with
    | none => rfl
    | some j => exact ih j

/-- [const.iterators.ops]/10: `n` decrements of the adaptor are `n`
decrements of `current_`. -/
theorem iterate_dec (M : IterOps I) (n : Nat) (i : I) :
    iterate (ops M).dec n ⟨i⟩ = (iterate M.dec n i).map ofIter := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, ops, preDec]
    cases h : M.dec i with
    | none => rfl
    | some j => exact ih j

/-- [const.iterators.general]/1: "an iterator adaptor with the same behavior
as the underlying iterator": if the underlying operations are lawful, so are
the adaptor's. -/
theorem ops_lawful (M : IterOps I) (L : M.Lawful) : (ops M).Lawful where
  add_ofNat := by
    rintro ⟨i⟩ n
    rw [iterate_inc]
    show (M.add i (n : Int)).map ofIter = _
    rw [L.add_ofNat]
  add_neg := by
    rintro ⟨i⟩ n
    rw [iterate_dec]
    show (M.add i (-(n : Int))).map ofIter = _
    rw [L.add_neg]
  dec_inc := by
    rintro ⟨i⟩ ⟨j⟩ h
    simp only [ops, preInc, preDec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨c, hc, he⟩ := h
    cases he
    exact ⟨i, L.dec_inc i j hc, rfl⟩
  inc_dec := by
    rintro ⟨i⟩ ⟨j⟩ h
    simp only [ops, preInc, preDec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨c, hc, he⟩ := h
    cases he
    exact ⟨i, L.inc_dec i j hc, rfl⟩
  diff_add := by
    rintro ⟨a⟩ ⟨b⟩ n h
    show (M.add a n).map ofIter = some ⟨b⟩
    rw [L.diff_add a b n h]; rfl

/-- [const.iterators.general]/1: "its indirection operator implicitly
converts the value returned by the underlying iterator's indirection
operator": dereferencing after any navigation is the underlying dereference
followed by the conversion to *reference*; in particular it is defined
exactly when the underlying one is. -/
theorem deref_eq (A : ConstElemOps I R CR P) (i : BasicConstIterator I) :
    deref A i = (A.deref i.base).map A.cast ∧
      ((deref A i).isSome = (A.deref i.base).isSome) := by
  refine ⟨rfl, ?_⟩
  unfold deref base; cases A.deref i.current <;> rfl

/-- [const.iterators.ops]/11–12, /23–24: `i += n` leaves `i` equal to
`i + n`, and `i -= n` equal to `i - n`. -/
theorem compoundAssign_eq (M : IterOps I) (i : BasicConstIterator I) (n : Int) :
    compoundAssign M .plusAssign i n = plus M i n ∧
      compoundAssign M .minusAssign i n = minus M i n := ⟨rfl, rfl⟩

/-- [const.iterators.ops]/1, /4: `basic_const_iterator(x).base()` is `x`. -/
theorem base_ofIter (x : I) : (ofIter x).base = x := rfl

/-! ## Checks -/

section Checks

/-- A toy universe of types for the alias templates: `int*`, `const int*`,
a non-iterator sentinel type, their `basic_const_iterator` specializations,
and the reference/value types involved. -/
private inductive Ty where
  | intPtr | constIntPtr | sentinel | int | intRef | constIntRef | constIntRRef
  | basicConst (t : Ty)
  deriving Repr, DecidableEq

/-- [const.iterators.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def env : ConstTypeEnv Ty where
  inputIterator
    | .intPtr | .constIntPtr | .basicConst _ => true
    | _ => false
  iterValue _ := .int
  iterReference
    | .intPtr => .intRef
    | _ => .constIntRef
  iterRvalueReference _ := .constIntRRef
  constRvalueRef _ := .constIntRRef
  commonReference _ _ := .constIntRef
  basicConst := .basicConst
  isBasicConst
    | .basicConst _ => true
    | _ => false
  basicConst_isBasicConst _ := rfl

-- [const.iterators.alias]
#guard env.iterConstReference .intPtr = .constIntRef
#guard env.constantIterator .constIntPtr
#guard !env.constantIterator .intPtr
#guard env.constIterator .constIntPtr = .constIntPtr
#guard env.constIterator .intPtr = .basicConst .intPtr
#guard env.constIterator (env.constIterator .intPtr) = env.constIterator .intPtr
#guard env.constSentinel .sentinel = .sentinel
#guard env.constSentinel .intPtr = .basicConst .intPtr
-- [const.iterators.iterator]/1
#guard env.notAConstIterator .intPtr && !env.notAConstIterator (.basicConst .intPtr)
-- [const.iterators.types]
#guard iteratorConcept .contiguous = .contiguous
#guard iteratorConcept .inputOrOutput = .input
#guard (iteratorCategory .input (Inhabited.default : IteratorTraits)).isNone
#guard (iteratorCategory .forward (Inhabited.default : IteratorTraits)).isSome

/-- [const.iterators.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def xs : List Nat := [10, 20, 30, 40, 50]
/-- [const.iterators.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def M5 := seqIter 5
/-- [const.iterators.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def A5 : ConstElemOps Nat Nat Nat Nat where
  deref p := xs[p]?
  index p n := if 0 ≤ (p : Int) + n then xs[((p : Int) + n).toNat]? else none
  cast := id
  refIsLvalue := true
  refIsValue := true
  toAddress p := if p ≤ 5 then some p else none
  addressOf v := v / 10 - 1
/-- [const.iterators.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def cmpNat : ConstCmpOps Nat Nat where
  totallyOrdered := true
  rel
    | .lt, a, b => a < b | .gt, a, b => a > b | .le, a, b => a ≤ b | .ge, a, b => a ≥ b
  relRev
    | .lt, a, b => a < b | .gt, a, b => a > b | .le, a, b => a ≤ b | .ge, a, b => a ≥ b
  threeWay := some compare

-- [const.iterators.ops]
#guard deref A5 (ofIter 1) = some 20
#guard deref A5 (ofIter 5) = none
#guard arrow M5 A5 (ofIter 5) = none
#guard arrow (seqIter 5 .contiguous .contiguous) A5 (ofIter 5) = some 5
#guard arrow M5 A5 (ofIter 2) = some 2
#guard preInc M5 (ofIter 1) = some (ofIter 2)
#guard postInc M5 (ofIter 1) = some (ofIter 2, some (ofIter 1))
#guard postInc (seqIter 5 .input .input) (ofIter 1) = some (ofIter 2, none)
#guard postDec M5 (ofIter 1) = some (ofIter 0, ofIter 1)
#guard preDec M5 (ofIter 0) = none
#guard compoundAssign M5 .plusAssign (ofIter 1) 3 = some (ofIter 4)
#guard compoundAssign M5 .minusAssign (ofIter 1) 3 = none
#guard index A5 (ofIter 1) 2 = some 40
#guard eqSentinel (SentOps.self M5 true) (ofIter 5) 5
#guard relSelf cmpNat .lt (ofIter 1) (ofIter 2)
#guard spaceshipSelf cmpNat (ofIter 3) (ofIter 2) = some .gt
#guard relOther cmpNat .ge (ofIter 1) 1
#guard relFriend cmpNat .gt 4 (ofIter 1)
#guard relSelfConstraint M5 cmpNat true
#guard !relSelfConstraint (seqIter 5 .forward .forward) cmpNat false
#guard !relFriendConstraint M5 cmpNat false
#guard plusLeft M5 2 (ofIter 1) = some (ofIter 3)
#guard minus M5 (ofIter 3) 2 = some (ofIter 1)
#guard diffSentinel (fun i s => M5.diff i s) (ofIter 4) 1 = some 3
#guard diffFriend (SentOps.self M5 true) 5 (ofIter 1) = some (some 4)
#guard diffFriend (SentOps.unsized (I := Nat)) 5 (ofIter 1) = none
#guard toConstantIterator env .constIntPtr (some (id : Nat → Nat)) (ofIter 3) = some 3
#guard toConstantIterator env .intPtr (some (id : Nat → Nat)) (ofIter 3) = none
#guard iterMove (fun p => xs[p]?) id (ofIter 4) = some 50
#guard (baseMove (fun _ => 0) (ofIter 4)).1 = 4

end Checks

end BasicConstIterator

end CppStd.Iterators.Part03
