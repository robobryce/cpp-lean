import CppStd.Iterators.Part04.Basic

/-!
# [iterators.common] Common iterators, [default.sentinel] Default sentinel
-/

namespace CppStd.Iterators.Part04

/-- [common.iterator] synopsis: `common_iterator<I, S>`; the exposition-only
member `variant<I, S> v_`. `none` is the state in which
`v_.valueless_by_exception()` is true ([variant.status]).
[common.iterator]/1: it holds either an iterator or a sentinel. -/
structure CommonIterator (I S : Type) where
  v : Option (Sum I S)
  deriving Repr, DecidableEq

/-- [common.iterator] synopsis: compile-time facts the class template's
declaration constrains. -/
structure CommonIteratorArgs where
  /-- `input_or_output_iterator<I>`. -/
  iterIsIterator : Bool
  /-- `sentinel_for<S, I>`. -/
  sentinelFor : Bool
  /-- `same_as<I, S>`. -/
  sameAs : Bool
  /-- `copyable<I>`. -/
  iterCopyable : Bool

/-- [common.iterator] synopsis: the constraints on the template arguments:
`input_or_output_iterator I`, `sentinel_for<I> S`,
`requires (!same_as<I, S> && copyable<I>)`. -/
def CommonIteratorArgs.satisfied (a : CommonIteratorArgs) : Bool :=
  a.iterIsIterator && a.sentinelFor && !a.sameAs && a.iterCopyable

/-- [common.iterator] synopsis, [temp.constr.decl]: naming a specialization
whose constraints are not satisfied is ill-formed. -/
def CommonIteratorArgs.conformance (a : CommonIteratorArgs) : Conformance :=
  if a.satisfied then .wellFormed else .illFormed

/-- [common.iterator]/1: a common range needs distinct iterator and
sentinel types to adapt; `common_iterator<I, I>` is ill-formed. -/
theorem CommonIteratorArgs.same_illFormed (a : CommonIteratorArgs) (h : a.sameAs = true) :
    a.conformance = .illFormed := by
  simp [conformance, satisfied, h]

namespace CommonIterator

variable {I S I2 S2 Ref RRef Val R : Type}

/-- [variant.status]: `v_.index()` of a non-valueless variant<I, S>. -/
def altIndex : Sum I S → Nat
  | .inl _ => 0
  | .inr _ => 1

/-- [variant.status]: `v_.valueless_by_exception()`. -/
def valueless (x : CommonIterator I S) : Bool := x.v.isNone

/-- [variant.get]: `holds_alternative<I>(v_)`. -/
def holdsIter (x : CommonIterator I S) : Bool :=
  match x.v with
  | some (.inl _) => true
  | _ => false

/-- [variant.get]: `holds_alternative<I>` implies not valueless. -/
theorem holdsIter_not_valueless (x : CommonIterator I S) (h : x.holdsIter = true) :
    x.valueless = false := by
  unfold holdsIter at h; unfold valueless
  cases hv : x.v with
  | none => rw [hv] at h; cases h
  | some _ => rfl

/-! ### [common.iter.types] Associated types -/

/-- [common.iter.access]/3: the type-level inputs of `operator->`. -/
structure ArrowTraits where
  /-- `indirectly_readable<const I>`. -/
  indirectlyReadableConst : Bool
  /-- `I` is a pointer type. -/
  isPointer : Bool
  /-- `requires(const I& i) { i.operator->(); }`. -/
  hasMemberArrow : Bool
  /-- `is_reference_v<iter_reference_t<I>>`. -/
  referenceIsReference : Bool
  /-- `constructible_from<iter_value_t<I>, iter_reference_t<I>>`. -/
  valueConstructibleFromReference : Bool
  /-- [dcl.ptr]: a pointer type's `iter_reference_t` is a reference type. -/
  pointer_reference : isPointer = true → referenceIsReference = true

/-- [common.iter.access]/3: the expression in the *requires-clause* of
`operator->`. -/
def arrowRequires (t : ArrowTraits) : Bool :=
  t.indirectlyReadableConst &&
    (t.hasMemberArrow || t.referenceIsReference || t.valueConstructibleFromReference)

/-- [common.iter.access]/5: the three ways `operator->` produces its
result. -/
inductive ArrowKind where
  /-- (5.1) `return get<I>(v_);` -/
  | iterator
  /-- (5.2) `auto&& tmp = *get<I>(v_); return addressof(tmp);` -/
  | addressOfReferent
  /-- (5.3) `return proxy(*get<I>(v_));` -/
  | proxy
  deriving Repr, DecidableEq

/-- [common.iter.access]/5: which bullet applies. -/
def arrowKind (t : ArrowTraits) : ArrowKind :=
  if t.isPointer || t.hasMemberArrow then .iterator
  else if t.referenceIsReference then .addressOfReferent
  else .proxy

/-- [common.iter.access]/3,5: when `operator->` is available and returns the
exposition-only *proxy*, the proxy's `keep_` can indeed be constructed from
the reference. -/
theorem proxy_constructible (t : ArrowTraits) (hr : arrowRequires t = true)
    (hk : arrowKind t = .proxy) : t.valueConstructibleFromReference = true := by
  unfold arrowKind at hk
  unfold arrowRequires at hr
  cases h1 : t.hasMemberArrow <;> cases h2 : t.referenceIsReference <;>
    cases h3 : t.isPointer <;> simp_all

/-- [common.iter.access]/5: the return type of `operator->`: `I` itself
(5.1), a pointer to the referent (5.2), or the exposition-only class
*proxy* (5.3; its identity is supplied by the implementation). -/
def arrowType (info : IterInfo) (t : ArrowTraits) (proxyClass : EntityId) : CppType :=
  match arrowKind t with
  | .iterator => info.type
  | .addressOfReferent => addPointer info.reference
  | .proxy => .class_ proxyClass

/-- [common.iterator] synopsis: `incrementable_traits<common_iterator<I, S>>`:
`difference_type` is `iter_difference_t<I>`. -/
def incrementableTraitsDifferenceType (info : IterInfo) : CppType := info.differenceType

/-- [common.iter.types]/1: `iterator_category` of
`iterator_traits<common_iterator<I, S>>`: declared iff `iter_difference_t<I>`
is an integral type; then `forward_iterator_tag` if
`iterator_traits<I>::iterator_category` is valid and derived from
`forward_iterator_tag`, otherwise `input_iterator_tag`. -/
def traitsCategory (info : IterInfo) : Option IterTag :=
  if info.differenceType.isIntegral then
    some (match info.traitsCategory with
      | some c => if c.derivedFrom .forward then .forward else .input
      | none => .input)
  else none

/-- [common.iter.types]/2.1: `iterator_concept`: `forward_iterator_tag` if
`I` models `forward_iterator`, otherwise `input_iterator_tag`. -/
def traitsConcept (info : IterInfo) : IterTag :=
  if info.models.models .forward then .forward else .input

/-- [common.iter.types]/2.2: `pointer`: `decltype(a.operator->())` for a
const lvalue `a` if that expression is well-formed, otherwise `void`. -/
def traitsPointer (info : IterInfo) (t : ArrowTraits) (proxyClass : EntityId) : CppType :=
  if arrowRequires t then arrowType info t proxyClass else voidT

/-- [common.iterator] synopsis, [common.iter.types]:
`iterator_traits<common_iterator<I, S>>` for `input_iterator I`. -/
def iteratorTraits (info : IterInfo) (t : ArrowTraits) (proxyClass : EntityId) : MemberTypes where
  iteratorConcept := some (.std (traitsConcept info))
  iteratorCategory := (traitsCategory info).map .std
  valueType := info.valueType
  differenceType := info.differenceType
  pointer := traitsPointer info t proxyClass
  reference := info.reference

/-- [common.iter.types]/1–2: a `common_iterator` never advertises more than
`forward`. -/
theorem traits_at_most_forward (info : IterInfo) :
    (traitsConcept info = .forward ∨ traitsConcept info = .input) ∧
    ∀ c, traitsCategory info = some c → c = .forward ∨ c = .input := by
  constructor
  · unfold traitsConcept; split <;> simp
  · intro c h
    unfold traitsCategory at h
    split at h
    · injection h with h
      subst h
      split
      · split <;> simp
      · simp
    · cases h

/-- [common.iter.types]/1: `iterator_category` is declared iff the
difference type is integral. -/
theorem traitsCategory_isSome (info : IterInfo) :
    (traitsCategory info).isSome = info.differenceType.isIntegral := by
  unfold traitsCategory; split <;> simp_all

/-! ### [common.iter.const] Constructors and conversions -/

/-- [common.iterator] synopsis: the defaulted default constructor
(`requires default_initializable<I>`): `v_` holds a value-initialized
`I` ([variant.ctor]). -/
def default (valueInit : I) : CommonIterator I S := ⟨some (.inl valueInit)⟩

/-- [common.iter.const]/1: `common_iterator(I i)`: initializes `v_` as if by
`v_{in_place_type<I>, std::move(i)}`. -/
def ofIter (i : I) : CommonIterator I S := ⟨some (.inl i)⟩

/-- [common.iter.const]/2: `common_iterator(S s)`: initializes `v_` as if by
`v_{in_place_type<S>, std::move(s)}`. -/
def ofSentinel (s : S) : CommonIterator I S := ⟨some (.inr s)⟩

/-- [common.iterator] synopsis: the *requires-clause* of the converting
constructor. -/
def convCtorRequires (E : ConceptEnv) (I2 S2 I S : CppType) : Bool :=
  E.convertibleTo (constLRef I2) I && E.convertibleTo (constLRef S2) S

/-- [common.iter.const]/3–4: the converting constructor. *Hardened
preconditions*: `x.v_.valueless_by_exception()` is false. *Effects*:
initializes `v_` as if by `v_{in_place_index<i>, get<i>(x.v_)}` where `i`
is `x.v_.index()`. -/
def convCtor (ci : I2 → I) (cs : S2 → S) (x : CommonIterator I2 S2) :
    Outcome (CommonIterator I S) :=
  match x.v with
  | none => .hardenedViolation
  | some (.inl i) => .ok ⟨some (.inl (ci i))⟩
  | some (.inr s) => .ok ⟨some (.inr (cs s))⟩

/-- [common.iterator] synopsis: the *requires-clause* of the converting
assignment. -/
def convAssignRequires (E : ConceptEnv) (I2 S2 I S : CppType) : Bool :=
  convCtorRequires E I2 S2 I S &&
  E.assignableFrom (lref I) (constLRef I2) && E.assignableFrom (lref S) (constLRef S2)

/-- [common.iter.const]/5–7: the converting assignment. *Hardened
preconditions*: `x.v_.valueless_by_exception()` is false. *Effects*: if
`v_.index() == x.v_.index()`, `get<i>(v_) = get<i>(x.v_)` (assignment `ai` /
`as`); otherwise `v_.emplace<i>(get<i>(x.v_))` (conversion `ci` / `cs`).
*Returns*: `*this`. -/
def convAssign (ci : I2 → I) (cs : S2 → S) (ai : I → I2 → I) (as : S → S2 → S)
    (self : CommonIterator I S) (x : CommonIterator I2 S2) : Outcome (CommonIterator I S) :=
  match x.v, self.v with
  | none, _ => .hardenedViolation
  | some (.inl i2), some (.inl i) => .ok ⟨some (.inl (ai i i2))⟩
  | some (.inl i2), _ => .ok ⟨some (.inl (ci i2))⟩
  | some (.inr s2), some (.inr s) => .ok ⟨some (.inr (as s s2))⟩
  | some (.inr s2), _ => .ok ⟨some (.inr (cs s2))⟩

/-- [common.iter.const]/4,6: after a successful conversion the result holds
the same alternative as the source (and so is not valueless). -/
theorem conv_index (ci : I2 → I) (cs : S2 → S) (ai : I → I2 → I) (as : S → S2 → S)
    (self : CommonIterator I S) (x : CommonIterator I2 S2) (a : Sum I2 S2) (hx : x.v = some a) :
    (∃ b, convCtor ci cs x = .ok ⟨some b⟩ ∧ altIndex b = altIndex a) ∧
    (∃ b, convAssign ci cs ai as self x = .ok ⟨some b⟩ ∧ altIndex b = altIndex a) := by
  unfold convCtor convAssign
  rw [hx]
  cases a with
  | inl i =>
    refine ⟨⟨_, rfl, rfl⟩, ?_⟩
    cases hs : self.v with
    | none => exact ⟨_, rfl, rfl⟩
    | some b => cases b <;> exact ⟨_, rfl, rfl⟩
  | inr s =>
    refine ⟨⟨_, rfl, rfl⟩, ?_⟩
    cases hs : self.v with
    | none => exact ⟨_, rfl, rfl⟩
    | some b => cases b <;> exact ⟨_, rfl, rfl⟩

/-- [common.iter.const]/3,5: both converting members violate a hardened
precondition exactly when the source is valueless. -/
theorem conv_violation_iff (ci : I2 → I) (cs : S2 → S) (ai : I → I2 → I) (as : S → S2 → S)
    (self : CommonIterator I S) (x : CommonIterator I2 S2) :
    (convCtor ci cs x = .hardenedViolation ↔ x.valueless = true) ∧
    (convAssign ci cs ai as self x = .hardenedViolation ↔ x.valueless = true) := by
  unfold convCtor convAssign valueless
  cases hx : x.v with
  | none => simp
  | some a =>
    cases a <;> cases hs : self.v with
    | none => simp
    | some b => cases b <;> simp

/-! ### [common.iter.access] Accessors -/

/-- [common.iter.access]/1–2: `operator*` (both overloads; the const one
`requires dereferenceable<const I>`). *Hardened preconditions*:
`holds_alternative<I>(v_)`. *Effects*: equivalent to `return *get<I>(v_);`. -/
def deref (ops : IterOps I Ref RRef) (x : CommonIterator I S) : Outcome Ref :=
  match x.v with
  | some (.inl i) => .ok (ops.deref i)
  | _ => .hardenedViolation

/-- [common.iter.access]/5.3: the exposition-only class *proxy*: holds
`iter_value_t<I> keep_`, initialized from the reference by `std::move`. -/
structure ArrowProxy (Val : Type) where
  keep : Val
  deriving Repr, DecidableEq

/-- [common.iter.access]/5.3: *proxy*`::operator->() const noexcept` returns
`addressof(keep_)`; modelled by the object designated. -/
def ArrowProxy.arrow (p : ArrowProxy Val) : Val := p.keep

/-- [common.iter.access]/5: the result of `operator->`. -/
inductive ArrowResult (I Ref Val : Type) where
  /-- (5.1) the iterator itself. -/
  | iterator (i : I)
  /-- (5.2) the address of the object `*get<I>(v_)` refers to. -/
  | addressOf (referent : Ref)
  /-- (5.3) a *proxy* keeping a copy of the value. -/
  | proxy (p : ArrowProxy Val)
  deriving Repr, DecidableEq

/-- [common.iter.access]/4–5: `operator->`. *Hardened preconditions*:
`holds_alternative<I>(v_)`. `toVal` constructs an `iter_value_t<I>` from an
`iter_reference_t<I>&&`. -/
def arrow (t : ArrowTraits) (ops : IterOps I Ref RRef) (toVal : Ref → Val)
    (x : CommonIterator I S) : Outcome (ArrowResult I Ref Val) :=
  match x.v with
  | some (.inl i) =>
    .ok (match arrowKind t with
      | .iterator => .iterator i
      | .addressOfReferent => .addressOf (ops.deref i)
      | .proxy => .proxy ⟨toVal (ops.deref i)⟩)
  | _ => .hardenedViolation

/-- [common.iter.access]/1,4: `*` and `->` have the same hardened
precondition. -/
theorem deref_ok_iff (t : ArrowTraits) (ops : IterOps I Ref RRef) (toVal : Ref → Val)
    (x : CommonIterator I S) :
    ((x.deref ops).value?.isSome = x.holdsIter) ∧
    ((x.arrow t ops toVal).value?.isSome = x.holdsIter) := by
  unfold deref arrow holdsIter
  cases x.v with
  | none => exact ⟨rfl, rfl⟩
  | some a => cases a <;> exact ⟨rfl, rfl⟩

/-! ### [common.iter.nav] Navigation -/

/-- [common.iter.nav]/1–3: `operator++()`. *Hardened preconditions*:
`holds_alternative<I>(v_)`. *Effects*: `++get<I>(v_)`. *Returns*: `*this`. -/
def preInc (ops : IterOps I Ref RRef) (x : CommonIterator I S) : Outcome (CommonIterator I S) :=
  match x.v with
  | some (.inl i) => .ok ⟨some (.inl (ops.next i))⟩
  | _ => .hardenedViolation

/-- [common.iter.nav]/5: the type-level inputs of `operator++(int)`. -/
structure PostIncTraits where
  /-- `requires(I& i) { { *i++ } -> can-reference; }`. -/
  postIncDerefCanReference : Bool
  /-- `indirectly_readable<I>`. -/
  indirectlyReadable : Bool
  /-- `constructible_from<iter_value_t<I>, iter_reference_t<I>>`. -/
  valueConstructibleFromReference : Bool
  /-- `move_constructible<iter_value_t<I>>`. -/
  valueMoveConstructible : Bool

/-- [common.iter.nav]/5: whether `operator++(int)` is equivalent to
`return get<I>(v_)++;` (otherwise it returns a *postfix-proxy*). -/
def postIncUsesUnderlying (t : PostIncTraits) : Bool :=
  t.postIncDerefCanReference ||
    !(t.indirectlyReadable && t.valueConstructibleFromReference && t.valueMoveConstructible)

/-- [common.iter.nav]/5: the exposition-only class *postfix-proxy*: holds
`iter_value_t<I> keep_`, initialized from the reference by `std::forward`. -/
structure PostfixProxy (Val : Type) where
  keep : Val
  deriving Repr, DecidableEq

/-- [common.iter.nav]/5: *postfix-proxy*`::operator*() const noexcept`
returns `keep_`. -/
def PostfixProxy.deref (p : PostfixProxy Val) : Val := p.keep

/-- [common.iter.nav]/4–5: `decltype(auto) operator++(int)`. *Hardened
preconditions*: `holds_alternative<I>(v_)`. `postInc` is the underlying
`i++` (its result and the new iterator value). Returns the result (either
that of `get<I>(v_)++`, or `postfix-proxy p(**this)`) and the new state
(after `++*this`). -/
def postInc (t : PostIncTraits) (ops : IterOps I Ref RRef) (postInc : I → R × I)
    (toVal : Ref → Val) (x : CommonIterator I S) :
    Outcome (Sum R (PostfixProxy Val) × CommonIterator I S) :=
  match x.v with
  | some (.inl i) =>
    if postIncUsesUnderlying t then
      .ok (.inl (postInc i).1, ⟨some (.inl (postInc i).2)⟩)
    else
      .ok (.inr ⟨toVal (ops.deref i)⟩, ⟨some (.inl (ops.next i))⟩)
  | _ => .hardenedViolation

/-- [common.iterator] synopsis: `common_iterator operator++(int) requires
forward_iterator<I> = default;`: a copy of the old value, and the state
after `operator++()`. -/
def postIncForward (ops : IterOps I Ref RRef) (x : CommonIterator I S) :
    Outcome (CommonIterator I S × CommonIterator I S) :=
  (x.preInc ops).map fun x' => (x, x')

/-- [common.iter.nav]/5: when the proxy branch is taken, the value type can
be constructed from the reference and moved, so `postfix-proxy` is
well-formed and returnable. -/
theorem postfixProxy_wellFormed (t : PostIncTraits) (h : postIncUsesUnderlying t = false) :
    t.indirectlyReadable = true ∧ t.valueConstructibleFromReference = true ∧
    t.valueMoveConstructible = true ∧ t.postIncDerefCanReference = false := by
  unfold postIncUsesUnderlying at h
  cases h1 : t.postIncDerefCanReference <;> cases h2 : t.indirectlyReadable <;>
    cases h3 : t.valueConstructibleFromReference <;> cases h4 : t.valueMoveConstructible <;>
    simp_all

/-- [common.iter.nav]/5: in the proxy branch the proxy keeps the value the
iterator referred to before the increment, and the iterator is advanced as
by `operator++()`. -/
theorem postInc_proxy (t : PostIncTraits) (ops : IterOps I Ref RRef) (pinc : I → R × I)
    (toVal : Ref → Val) (i : I) (h : postIncUsesUnderlying t = false) :
    postInc t ops pinc toVal (ofIter i : CommonIterator I S) =
      .ok (.inr ⟨toVal (ops.deref i)⟩, ofIter (ops.next i)) := by
  simp [postInc, ofIter, h]

/-! ### [common.iter.cmp] Comparisons -/

/-- [common.iter.cmp]: the heterogeneous operations between the
alternatives of `common_iterator<I, S>` and `common_iterator<I2, S2>` that
the comparison operators' constraints guarantee (`sentinel_for<I> S2`,
`sentinel_for<S, I2>`, and their sized versions). -/
structure Cross (I S I2 S2 : Type) where
  /-- `i == s2`. -/
  eqIS : I → S2 → Bool
  /-- `s == i2`. -/
  eqSI : S → I2 → Bool
  /-- `i - i2` (`sized_sentinel_for<I> I2`). -/
  diffII : I → I2 → Int
  /-- `i - s2` (`sized_sentinel_for<I> S2`). -/
  diffIS : I → S2 → Int
  /-- `s - i2` (`sized_sentinel_for<S, I2>`). -/
  diffSI : S → I2 → Int

/-- [common.iter.cmp]/1–2: `operator==` when `I` and `I2` are not
`equality_comparable_with`. *Hardened preconditions*: neither operand is
valueless. *Returns*: `true` if `i == j`, otherwise
`get<i>(x.v_) == get<j>(y.v_)`. -/
def eqWeak (c : Cross I S I2 S2) (x : CommonIterator I S) (y : CommonIterator I2 S2) :
    Outcome Bool :=
  match x.v, y.v with
  | none, _ => .hardenedViolation
  | _, none => .hardenedViolation
  | some (.inl _), some (.inl _) => .ok true
  | some (.inr _), some (.inr _) => .ok true
  | some (.inl i), some (.inr s) => .ok (c.eqIS i s)
  | some (.inr s), some (.inl i) => .ok (c.eqSI s i)

/-- [common.iter.cmp]/3–4: `operator==` when additionally
`equality_comparable_with<I, I2>` (`eqII`). *Hardened preconditions*:
neither operand is valueless. *Returns*: `true` if `i` and `j` are each
`1`, otherwise `get<i>(x.v_) == get<j>(y.v_)`. -/
def eq (c : Cross I S I2 S2) (eqII : I → I2 → Bool) (x : CommonIterator I S)
    (y : CommonIterator I2 S2) : Outcome Bool :=
  match x.v, y.v with
  | none, _ => .hardenedViolation
  | _, none => .hardenedViolation
  | some (.inl i), some (.inl i2) => .ok (eqII i i2)
  | some (.inr _), some (.inr _) => .ok true
  | some (.inl i), some (.inr s) => .ok (c.eqIS i s)
  | some (.inr s), some (.inl i) => .ok (c.eqSI s i)

/-- [common.iter.cmp]/5–6: `operator-`. *Hardened preconditions*: neither
operand is valueless. *Returns*: `0` if `i` and `j` are each `1`, otherwise
`get<i>(x.v_) - get<j>(y.v_)`. -/
def diff (c : Cross I S I2 S2) (x : CommonIterator I S) (y : CommonIterator I2 S2) :
    Outcome Int :=
  match x.v, y.v with
  | none, _ => .hardenedViolation
  | _, none => .hardenedViolation
  | some (.inl i), some (.inl i2) => .ok (c.diffII i i2)
  | some (.inr _), some (.inr _) => .ok 0
  | some (.inl i), some (.inr s) => .ok (c.diffIS i s)
  | some (.inr s), some (.inl i) => .ok (c.diffSI s i)

/-- [common.iter.cmp]/1,3,5: the three operators have the same hardened
precondition: it fails exactly when an operand is valueless. -/
theorem cmp_violation_iff (c : Cross I S I2 S2) (eqII : I → I2 → Bool) (x : CommonIterator I S)
    (y : CommonIterator I2 S2) :
    (eqWeak c x y = .hardenedViolation ↔ (x.valueless || y.valueless) = true) ∧
    (eq c eqII x y = .hardenedViolation ↔ (x.valueless || y.valueless) = true) ∧
    (diff c x y = .hardenedViolation ↔ (x.valueless || y.valueless) = true) := by
  unfold eqWeak eq diff valueless
  cases hx : x.v with
  | none => simp
  | some a =>
    cases hy : y.v with
    | none => cases a <;> simp
    | some b => cases a <;> cases b <;> simp

/-- [common.iter.cmp]/2,4: the two `==` overloads differ only when both
operands hold iterators; in particular two sentinels always compare equal
and iterator/sentinel comparisons defer to the underlying `==`. -/
theorem eq_agree (c : Cross I S I2 S2) (eqII : I → I2 → Bool) (x : CommonIterator I S)
    (y : CommonIterator I2 S2) (h : (x.holdsIter && y.holdsIter) = false) :
    eq c eqII x y = eqWeak c x y := by
  unfold eq eqWeak
  unfold holdsIter at h
  cases hx : x.v with
  | none => rfl
  | some a =>
    cases hy : y.v with
    | none => rfl
    | some b => cases a <;> cases b <;> simp_all

/-- [common.iter.cmp]/4,6: two sentinels are equal and at distance `0`. -/
theorem sentinels (c : Cross I S I2 S2) (eqII : I → I2 → Bool) (s : S) (s2 : S2) :
    eq c eqII (ofSentinel s) (ofSentinel s2) = .ok true ∧
    eqWeak c (ofSentinel s) (ofSentinel s2) = .ok true ∧
    diff c (ofSentinel s) (ofSentinel s2) = .ok 0 := ⟨rfl, rfl, rfl⟩

/-- [common.iterator]/1: `common_iterator` represents the non-common range
`[i, s)` as the common range `[common_iterator(i), common_iterator(s))` with
the same number of elements. -/
theorem common_range (ops : IterOps I Ref RRef) (c : Cross I S I S) (eqII : I → I → Bool)
    (i : I) (s : S) (n : Nat) (h : DenotesRange ops.next c.eqIS i s n) :
    DenotesRange (fun x : CommonIterator I S => (x.preInc ops).getD x)
      (fun x y : CommonIterator I S => (eq c eqII x y).getD false)
      (ofIter i) (ofSentinel s) n :=
  h.map ofIter ofSentinel (fun _ => rfl) (fun _ _ => rfl)

/-! ### [common.iter.cust] Customizations -/

/-- [common.iter.cust]/1–2: the friend `iter_move` (`requires
input_iterator<I>`). *Hardened preconditions*: `holds_alternative<I>(i.v_)`.
*Effects*: equivalent to `return ranges::iter_move(get<I>(i.v_));`. -/
def iterMove (ops : IterOps I Ref RRef) (x : CommonIterator I S) : Outcome RRef :=
  match x.v with
  | some (.inl i) => .ok (ops.iterMove i)
  | _ => .hardenedViolation

/-- [common.iterator] synopsis: `iter_move` is
`noexcept(noexcept(ranges::iter_move(declval<const I&>())))`. -/
def iterMoveNoexcept (ops : IterOps I Ref RRef) : Bool := ops.iterMoveNoexcept

/-- [common.iter.cust]/3–4: the friend `iter_swap` (for
`indirectly_swappable<I> I2`). *Hardened preconditions*:
`holds_alternative<I>(x.v_)` and `holds_alternative<I2>(y.v_)`. *Effects*:
equivalent to `ranges::iter_swap(get<I>(x.v_), get<I2>(y.v_))`, acting on
the program state `σ`. -/
def iterSwap {σ : Type} (swap : I → I2 → σ → σ) (x : CommonIterator I S)
    (y : CommonIterator I2 S2) (st : σ) : Outcome σ :=
  match x.v, y.v with
  | some (.inl i), some (.inl i2) => .ok (swap i i2 st)
  | _, _ => .hardenedViolation

/-- [common.iter.cust]/3: `iter_swap`'s hardened precondition. -/
theorem iterSwap_ok_iff {σ : Type} (swap : I → I2 → σ → σ) (x : CommonIterator I S)
    (y : CommonIterator I2 S2) (st : σ) :
    (iterSwap swap x y st).value?.isSome = (x.holdsIter && y.holdsIter) := by
  unfold iterSwap holdsIter
  cases x.v with
  | none => rfl
  | some a =>
    cases a with
    | inr _ => rfl
    | inl _ =>
      cases y.v with
      | none => rfl
      | some b => cases b <;> rfl

end CommonIterator

/-! ## [default.sentinel] -/

/-- [default.sentinel]/1: `struct default_sentinel_t { };` — an empty type
used to denote the end of a range, for iterator types that know the bound of
their range. -/
inductive DefaultSentinel where
  /-- [iterator.synopsis]: the object `default_sentinel`. -/
  | defaultSentinel
  deriving Repr, DecidableEq, Inhabited

/-- [default.sentinel]/1: the class is empty: it has exactly one value. -/
theorem DefaultSentinel.eq_default (s : DefaultSentinel) : s = .defaultSentinel := by
  cases s; rfl

end CppStd.Iterators.Part04
