import CppStd.Iterators.Part04.Common

/-!
# [iterators.counted] Counted iterators, [unreachable.sentinel] Unreachable sentinel
-/

namespace CppStd.Iterators.Part04

/-- [structure.specifications]/3.3: a function with a *Preconditions*
element `p`: the result is `a` if `p` holds and the behavior is undefined
otherwise. -/
def Outcome.expects {α : Type} (p : Prop) [Decidable p] (a : α) : Outcome α :=
  if p then .ok a else .undefined

/-- [counted.iterator] synopsis: `counted_iterator<I>`; the exposition-only
members `current` and `length`. [counted.iterator]/1: an adaptor with the
behavior of the underlying iterator that also keeps track of the distance to
the end of its range. `iter_difference_t<I>` values are modelled by `Int`. -/
structure CountedIterator (I : Type) where
  current : I
  length : Int
  deriving Repr, DecidableEq

/-- [cmp.strongord], [expr.spaceship]/4: `a <=> b` for integers, as a
`strong_ordering`. -/
def strongOrder (a b : Int) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

namespace CountedIterator

variable {I I₁ I₂ I2 Ref RRef R ε P : Type}

/-! ### [counted.iterator] -/

/-- [counted.iterator]/3: two values `i1 : counted_iterator<I1>` and
`i2 : counted_iterator<I2>` refer to elements of the same sequence iff there
is an integer `n` such that `next(i1.base(), i1.count() + n)` and
`next(i2.base(), i2.count() + n)` refer to the same (possibly past-the-end)
element. `next₁`/`next₂` are `std::next` ([iterator.operations]) and
`sameElement` is "refer to the same element". -/
def SameSequence (next₁ : I₁ → Int → I₁) (next₂ : I₂ → Int → I₂)
    (sameElement : I₁ → I₂ → Prop) (x : CountedIterator I₁) (y : CountedIterator I₂) : Prop :=
  ∃ n : Int, sameElement (next₁ x.current (x.length + n)) (next₂ y.current (y.length + n))

/-- [counted.iterator] synopsis: the member types of `counted_iterator<I>`
(there is no `pointer` or `reference` member). -/
structure Members where
  iteratorType : CppType
  /-- Present only if `I` models `indirectly_readable`. -/
  valueType : Option CppType
  differenceType : CppType
  /-- Present only if `I::iterator_concept` is valid and denotes a type. -/
  iteratorConcept : Option CategoryType
  /-- Present only if `I::iterator_category` is valid and denotes a type. -/
  iteratorCategory : Option CategoryType

/-- [counted.iterator] synopsis: the member types, from the facts about
`I`. -/
def memberTypes (info : IterInfo) : Members where
  iteratorType := info.type
  valueType := info.valueType
  differenceType := info.differenceType
  iteratorConcept := info.memberConcept
  iteratorCategory := info.memberCategory

/-- [counted.iterator] synopsis: the partial specialization
`iterator_traits<counted_iterator<I>>` exists for `input_iterator I` with
`same_as<ITER_TRAITS(I), iterator_traits<I>>`; it derives from
`iterator_traits<I>` (`base`) and replaces `pointer` by
`conditional_t<contiguous_iterator<I>, add_pointer_t<iter_reference_t<I>>, void>`.
`none`: the specialization does not apply (the primary template is used). -/
def iteratorTraits (info : IterInfo) (base : MemberTypes) : Option MemberTypes :=
  if info.models.models .input && info.iterTraitsIsIteratorTraits then
    some { base with
      pointer := if info.models.models .contiguous then addPointer info.reference else voidT }
  else none

/-- [counted.iterator] synopsis: the specialization changes nothing of
`iterator_traits<I>` but `pointer`. -/
theorem iteratorTraits_inherits (info : IterInfo) (base t : MemberTypes)
    (h : iteratorTraits info base = some t) :
    t.iteratorConcept = base.iteratorConcept ∧ t.iteratorCategory = base.iteratorCategory ∧
    t.valueType = base.valueType ∧ t.differenceType = base.differenceType ∧
    t.reference = base.reference := by
  unfold iteratorTraits at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- [counted.iterator] synopsis: which members exist only under a
*requires-clause*, and the concept `I` must model for each. -/
inductive Member where
  | deref | arrow | preInc | postInc | preDec | postDec
  | plus | nPlus | plusAssign | minus | minusAssign | subscript | iterMove
  deriving Repr, DecidableEq

/-- [counted.iterator] synopsis: the *requires-clause* of each member. -/
def Member.required : Member → Traversal
  | .arrow => .contiguous
  | .preDec | .postDec => .bidirectional
  | .plus | .nPlus | .plusAssign | .minus | .minusAssign | .subscript => .randomAccess
  | .iterMove => .input
  | _ => .weak

/-- [counted.iterator] synopsis: whether a member is usable for `I`. -/
def Member.available (info : IterInfo) (m : Member) : Bool := info.models.models m.required

/-! ### [counted.iter.const] Constructors and conversions -/

/-- [counted.iterator] synopsis: the defaulted default constructor
(`requires default_initializable<I>`): `current = I()`, `length = 0`. -/
def default (valueInit : I) : CountedIterator I := ⟨valueInit, 0⟩

/-- [counted.iter.const]/1–2: `counted_iterator(I i, iter_difference_t<I> n)`.
*Hardened preconditions*: `n >= 0`. *Effects*: initializes `current` with
`std::move(i)` and `length` with `n`. -/
def ctor (i : I) (n : Int) : Outcome (CountedIterator I) :=
  if 0 ≤ n then .ok ⟨i, n⟩ else .hardenedViolation

/-- [counted.iter.const]/3: the converting constructor (`requires
convertible_to<const I2&, I>`): initializes `current` with `x.current` and
`length` with `x.length`. -/
def convCtor (conv : I2 → I) (x : CountedIterator I2) : CountedIterator I :=
  ⟨conv x.current, x.length⟩

/-- [counted.iter.const]/4–5: the converting assignment (`requires
assignable_from<I&, const I2&>`): assigns `x.current` to `current` and
`x.length` to `length`; returns `*this`. -/
def convAssign (assign : I → I2 → I) (self : CountedIterator I) (x : CountedIterator I2) :
    CountedIterator I := ⟨assign self.current x.current, x.length⟩

/-- [counted.iterator] synopsis: the *requires-clauses* of the converting
constructor and assignment. -/
def convRequires (E : ConceptEnv) (I2 I : CppType) : Bool × Bool :=
  (E.convertibleTo (constLRef I2) I, E.assignableFrom (lref I) (constLRef I2))

/-- [counted.iter.const]/1: the constructor succeeds exactly for
non-negative counts. -/
theorem ctor_ok_iff (i : I) (n : Int) : ctor i n = .ok ⟨i, n⟩ ↔ 0 ≤ n := by
  unfold ctor; split <;> simp_all

/-- [counted.iter.const]/3,5: conversions preserve the count. -/
theorem conv_length (conv : I2 → I) (assign : I → I2 → I) (self : CountedIterator I)
    (x : CountedIterator I2) :
    (convCtor conv x).length = x.length ∧ (convAssign assign self x).length = x.length :=
  ⟨rfl, rfl⟩

/-! ### [counted.iter.access] Accessors -/

/-- [counted.iter.access]/1: `base() const & noexcept`: equivalent to
`return current;`. -/
def base (x : CountedIterator I) : I := x.current

/-- [counted.iter.access]/2: `base() &&` returns `std::move(current)`: the
result, and the adaptor left with a moved-from `current`. -/
def baseMove (ops : IterOps I Ref RRef) (x : CountedIterator I) : I × CountedIterator I :=
  (x.current, ⟨ops.movedFrom x.current, x.length⟩)

/-- [counted.iter.access]/3: `count() const noexcept`: equivalent to
`return length;`. -/
def count (x : CountedIterator I) : Int := x.length

/-! ### [counted.iter.elem] Element access -/

/-- [counted.iter.elem]/1–2: `operator*` (both overloads). *Hardened
preconditions*: `length > 0`. *Effects*: equivalent to `return *current;`. -/
def deref (ops : IterOps I Ref RRef) (x : CountedIterator I) : Outcome Ref :=
  if 0 < x.length then .ok (ops.deref x.current) else .hardenedViolation

/-- [counted.iter.elem]/3: `operator->() const noexcept` (`requires
contiguous_iterator<I>`): equivalent to `return to_address(current);`
(`toAddress` is `std::to_address`, [pointer.conversion]). -/
def arrow (toAddress : I → P) (x : CountedIterator I) : P := toAddress x.current

/-- [counted.iter.elem]/4–5: `operator[]` (`requires
random_access_iterator<I>`). *Hardened preconditions*: `n < length`.
*Effects*: equivalent to `return current[n];` (`current[n]` is
`*(current + n)`, [iterator.concept.random.access]). -/
def subscript (ops : IterOps I Ref RRef) (x : CountedIterator I) (n : Int) : Outcome Ref :=
  if n < x.length then .ok (ops.deref (ops.add x.current n)) else .hardenedViolation

/-! ### [counted.iter.nav] Navigation -/

/-- [counted.iter.nav]/1–2: `operator++()`. *Hardened preconditions*:
`length > 0`. *Effects*: `++current; --length; return *this;`. -/
def preInc (ops : IterOps I Ref RRef) (x : CountedIterator I) : Outcome (CountedIterator I) :=
  if 0 < x.length then .ok ⟨ops.next x.current, x.length - 1⟩ else .hardenedViolation

/-- [counted.iter.nav]/3–4: `decltype(auto) operator++(int)`. *Hardened
preconditions*: `length > 0`. *Effects*:
`--length; try { return current++; } catch(...) { ++length; throw; }`.
`postInc` is the underlying `current++`: its result or the exception it
throws, together with the new value of `current`. -/
def postInc (postInc : I → Except ε R × I) (x : CountedIterator I) :
    Outcome (Except ε R × CountedIterator I) :=
  if 0 < x.length then
    match postInc x.current with
    | (.ok r, i') => .ok (.ok r, ⟨i', x.length - 1⟩)
    | (.error e, i') => .ok (.error e, ⟨i', x.length⟩)
  else .hardenedViolation

/-- [counted.iterator] synopsis: `counted_iterator operator++(int) requires
forward_iterator<I> = default;`: a copy of the old value and the state after
`operator++()`. -/
def postIncForward (ops : IterOps I Ref RRef) (x : CountedIterator I) :
    Outcome (CountedIterator I × CountedIterator I) :=
  (x.preInc ops).map fun x' => (x, x')

/-- [counted.iter.nav]/5: `operator--()` (`requires
bidirectional_iterator<I>`): `--current; ++length; return *this;`. -/
def preDec (ops : IterOps I Ref RRef) (x : CountedIterator I) : CountedIterator I :=
  ⟨ops.prev x.current, x.length + 1⟩

/-- [counted.iterator] synopsis: `counted_iterator operator--(int) =
default;`: a copy of the old value and the state after `operator--()`. -/
def postDec (ops : IterOps I Ref RRef) (x : CountedIterator I) :
    CountedIterator I × CountedIterator I := (x, x.preDec ops)

/-- [counted.iter.nav]/6: `operator+(n)`: equivalent to
`return counted_iterator(current + n, length - n);` — so the constructor's
hardened precondition ([counted.iter.const]/1) applies. -/
def add (ops : IterOps I Ref RRef) (x : CountedIterator I) (n : Int) :
    Outcome (CountedIterator I) := ctor (ops.add x.current n) (x.length - n)

/-- [counted.iter.nav]/7: the friend `operator+(n, x)`: equivalent to
`return x + n;`. -/
def nPlus (ops : IterOps I Ref RRef) (n : Int) (x : CountedIterator I) :
    Outcome (CountedIterator I) := x.add ops n

/-- [counted.iter.nav]/8–9: `operator+=(n)`. *Hardened preconditions*:
`n <= length`. *Effects*: `current += n; length -= n; return *this;`. -/
def addAssign (ops : IterOps I Ref RRef) (x : CountedIterator I) (n : Int) :
    Outcome (CountedIterator I) :=
  if n ≤ x.length then .ok ⟨ops.add x.current n, x.length - n⟩ else .hardenedViolation

/-- [counted.iter.nav]/10: `operator-(n)`: equivalent to
`return counted_iterator(current - n, length + n);`. -/
def sub (ops : IterOps I Ref RRef) (x : CountedIterator I) (n : Int) :
    Outcome (CountedIterator I) := ctor (ops.sub x.current n) (x.length + n)

/-- [counted.iter.nav]/12: `operator-(x, y)` on two counted iterators
(`common_with<I> I2`): the *Effects*: `return y.length - x.length;`. -/
def diff (x : CountedIterator I₁) (y : CountedIterator I₂) : Int := y.length - x.length

/-- [counted.iter.nav]/11–12: `operator-(x, y)` with its *Preconditions*:
`x` and `y` refer to elements of the same sequence (`same`, see
`SameSequence`); otherwise the behavior is undefined. -/
def diffChecked (same : Prop) [Decidable same] (x : CountedIterator I₁)
    (y : CountedIterator I₂) : Outcome Int := Outcome.expects same (diff x y)

/-- [counted.iter.nav]/13: `operator-(x, default_sentinel_t) noexcept`:
`return -x.length;`. -/
def diffDefault (x : CountedIterator I) (_ : DefaultSentinel) : Int := -x.length

/-- [counted.iter.nav]/14: `operator-(default_sentinel_t, y) noexcept`:
`return y.length;`. -/
def defaultDiff (_ : DefaultSentinel) (y : CountedIterator I) : Int := y.length

/-- [counted.iter.nav]/15–16: `operator-=(n)`. *Hardened preconditions*:
`-n <= length`. *Effects*: `current -= n; length += n; return *this;`. -/
def subAssign (ops : IterOps I Ref RRef) (x : CountedIterator I) (n : Int) :
    Outcome (CountedIterator I) :=
  if -n ≤ x.length then .ok ⟨ops.sub x.current n, x.length + n⟩ else .hardenedViolation

/-- [counted.iter.nav]/6,8: `x + n` and `x += n` succeed for the same `n`
(those with `n <= length`) and produce the same iterator. -/
theorem add_eq_addAssign (ops : IterOps I Ref RRef) (x : CountedIterator I) (n : Int) :
    x.add ops n = x.addAssign ops n ∧ (x.add ops n ≠ .hardenedViolation ↔ n ≤ x.length) := by
  unfold add addAssign ctor
  by_cases h : n ≤ x.length
  · simp [h]
  · simp [h]

/-- [counted.iter.nav]/10,15: `x - n` and `x -= n` succeed for the same `n`
(those with `-n <= length`) and produce the same iterator. -/
theorem sub_eq_subAssign (ops : IterOps I Ref RRef) (x : CountedIterator I) (n : Int) :
    x.sub ops n = x.subAssign ops n ∧ (x.sub ops n ≠ .hardenedViolation ↔ -n ≤ x.length) := by
  unfold sub subAssign ctor
  by_cases h : -n ≤ x.length
  · have : 0 ≤ x.length + n := by omega
    simp [h, this]
  · have : ¬ 0 ≤ x.length + n := by omega
    simp [h, this]

/-- [counted.iter.nav]/2,5: `--` undoes the effect of `++` on the count. -/
theorem preDec_preInc_length (ops : IterOps I Ref RRef) (x x' : CountedIterator I)
    (h : x.preInc ops = .ok x') : (x'.preDec ops).length = x.length := by
  unfold preInc at h
  split at h
  · injection h with h; subst h; simp [preDec]
  · cases h

/-- [counted.iter.nav]/4: postfix increment decrements the count exactly
when the underlying `current++` does not throw; on an exception `length` is
restored. -/
theorem postInc_length (pinc : I → Except ε R × I) (x : CountedIterator I)
    (res : Except ε R) (x' : CountedIterator I) (h : x.postInc pinc = .ok (res, x')) :
    x'.length = (match res with | .ok _ => x.length - 1 | .error _ => x.length) ∧
    x'.current = (pinc x.current).2 ∧ res = (pinc x.current).1 := by
  unfold postInc at h
  split at h
  · split at h <;> rename_i heq <;> injection h with h <;> injection h with h1 h2 <;>
      subst h1 <;> subst h2 <;> simp [heq]
  · cases h

/-- [counted.iter.nav]/13–14: the two sentinel differences are opposite. -/
theorem diffDefault_neg (x : CountedIterator I) (s : DefaultSentinel) :
    diffDefault x s = -defaultDiff s x := rfl

/-! ### [counted.iter.cmp] Comparisons -/

/-- [counted.iter.cmp]/2: `operator==(x, y)` on two counted iterators: the
*Effects*: `return x.length == y.length;`. -/
def eq (x : CountedIterator I₁) (y : CountedIterator I₂) : Bool := x.length == y.length

/-- [counted.iter.cmp]/1–2: `operator==` with its *Preconditions* (`x` and
`y` refer to elements of the same sequence). -/
def eqChecked (same : Prop) [Decidable same] (x : CountedIterator I₁)
    (y : CountedIterator I₂) : Outcome Bool := Outcome.expects same (eq x y)

/-- [counted.iter.cmp]/3: `operator==(x, default_sentinel_t) noexcept`:
`return x.length == 0;`. -/
def eqDefault (x : CountedIterator I) (_ : DefaultSentinel) : Bool := x.length == 0

/-- [counted.iter.cmp]/5–6: `operator<=>`: the *Effects*:
`return y.length <=> x.length;` — the argument order is reversed because
`length` counts down. -/
def cmp (x : CountedIterator I₁) (y : CountedIterator I₂) : Ordering :=
  strongOrder y.length x.length

/-- [counted.iter.cmp]/4–5: `operator<=>` with its *Preconditions* (`x` and
`y` refer to elements of the same sequence). -/
def cmpChecked (same : Prop) [Decidable same] (x : CountedIterator I₁)
    (y : CountedIterator I₂) : Outcome Ordering := Outcome.expects same (cmp x y)

/-- [counted.iter.cmp]/3, [counted.iter.nav]/14: `x == default_sentinel`
iff `default_sentinel - x == 0`. -/
theorem eqDefault_iff (x : CountedIterator I) (s : DefaultSentinel) :
    eqDefault x s = true ↔ defaultDiff s x = 0 := by
  simp [eqDefault, defaultDiff]

/-- [counted.iter.cmp]/2,5: `==` and `<=>` are consistent: equal iff the
ordering is `equal`, and the difference is zero. -/
theorem eq_iff_cmp (x : CountedIterator I₁) (y : CountedIterator I₂) :
    (eq x y = true ↔ cmp x y = .eq) ∧ (eq x y = true ↔ diff x y = 0) := by
  unfold eq cmp diff strongOrder
  constructor
  · constructor
    · intro h
      have : x.length = y.length := by simpa using h
      simp [this]
    · intro h
      split at h
      · cases h
      · split at h
        · simp_all
        · cases h
  · simp; omega

/-- [counted.iter.cmp]/5: `<=>` is antisymmetric: swapping the operands
swaps `less` and `greater`. -/
theorem cmp_swap (x : CountedIterator I₁) (y : CountedIterator I₂) :
    cmp y x = (cmp x y).swap := by
  unfold cmp strongOrder
  by_cases h1 : y.length < x.length
  · have : ¬ x.length < y.length := by omega
    have : ¬ x.length = y.length := by omega
    simp_all [Ordering.swap]
  · by_cases h2 : y.length = x.length
    · simp [h2, Ordering.swap]
    · have a : x.length < y.length := by omega
      have b : ¬ x.length = y.length := by omega
      simp [h1, h2, a, Ordering.swap]

/-! ### [counted.iter.cust] Customizations -/

/-- [counted.iter.cust]/1–2: the friend `iter_move` (`requires
input_iterator<I>`). *Hardened preconditions*: `i.length > 0`. *Effects*:
equivalent to `return ranges::iter_move(i.current);`. -/
def iterMove (ops : IterOps I Ref RRef) (i : CountedIterator I) : Outcome RRef :=
  if 0 < i.length then .ok (ops.iterMove i.current) else .hardenedViolation

/-- [counted.iterator] synopsis: `iter_move` is
`noexcept(noexcept(ranges::iter_move(i.current)))`. -/
def iterMoveNoexcept (ops : IterOps I Ref RRef) : Bool := ops.iterMoveNoexcept

/-- [counted.iter.cust]/3–4: the friend `iter_swap` (for
`indirectly_swappable<I> I2`). *Hardened preconditions*: `x.length > 0` and
`y.length > 0`. *Effects*: equivalent to
`ranges::iter_swap(x.current, y.current)`, acting on the program state `σ`. -/
def iterSwap {σ : Type} (swap : I₁ → I₂ → σ → σ) (x : CountedIterator I₁)
    (y : CountedIterator I₂) (st : σ) : Outcome σ :=
  if 0 < x.length ∧ 0 < y.length then .ok (swap x.current y.current st)
  else .hardenedViolation

/-- [counted.iter.elem]/1, [counted.iter.nav]/1, [counted.iter.cust]/1:
dereference, increment and `iter_move` share the hardened precondition
`length > 0`; in particular none is valid on an iterator equal to
`default_sentinel`. -/
theorem at_end_violations (ops : IterOps I Ref RRef) (x : CountedIterator I)
    (s : DefaultSentinel) (h : eqDefault x s = true) :
    x.deref ops = .hardenedViolation ∧ x.preInc ops = .hardenedViolation ∧
    x.iterMove ops = .hardenedViolation := by
  have h0 : x.length = 0 := by simpa [eqDefault] using h
  simp [deref, preInc, iterMove, h0]

/-! ### Range denoted with `default_sentinel` -/

/-- [counted.iterator]/1: `[counted_iterator(i, n), default_sentinel)` is a
range of exactly `n` elements, whatever the underlying iterator is. -/
theorem counted_range (ops : IterOps I Ref RRef) (n : Nat) (x : CountedIterator I)
    (h : x.length = n) :
    DenotesRange (fun x : CountedIterator I => (x.preInc ops).getD x) eqDefault
      x DefaultSentinel.defaultSentinel n := by
  induction n generalizing x with
  | zero => exact .nil (by simp [eqDefault, h])
  | succ k ih =>
    have hpos : 0 < x.length := by omega
    refine .cons (by simp [eqDefault]; omega) ?_
    have : (x.preInc ops).getD x = ⟨ops.next x.current, x.length - 1⟩ := by
      simp [preInc, hpos, Outcome.getD, Outcome.value?]
    rw [this]
    exact ih _ (by simp; omega)

/-! ### The same-sequence relation for pointer-like iterators -/

/-- [counted.iterator]/3 for iterators that are integer positions in one
sequence (`next(p, k) = p + k`): two counted iterators refer to the same
sequence iff their ranges end at the same position. -/
theorem sameSequence_index (x y : CountedIterator Int) :
    SameSequence (· + ·) (· + ·) Eq x y ↔ x.current + x.length = y.current + y.length := by
  unfold SameSequence
  constructor
  · rintro ⟨n, h⟩
    have h' : x.current + (x.length + n) = y.current + (y.length + n) := h
    omega
  · intro h
    refine ⟨0, ?_⟩
    show x.current + (x.length + 0) = y.current + (y.length + 0)
    omega

/-- [counted.iter.nav]/12, [counted.iter.cmp]/2,5: under the precondition,
the operations defined through `length` agree with the corresponding
operations on the underlying positions: `x - y` is `x.base() - y.base()`,
`x == y` iff the bases are equal, and `x <=> y` is `x.base() <=> y.base()`
(which is why the operands of `<=>` on `length` are reversed). -/
theorem length_ops_correct (x y : CountedIterator Int)
    (h : SameSequence (· + ·) (· + ·) Eq x y) :
    diff x y = x.current - y.current ∧ (eq x y = true ↔ x.current = y.current) ∧
    cmp x y = strongOrder x.current y.current := by
  have h' := (sameSequence_index x y).1 h
  refine ⟨by unfold diff; omega, by simp [eq]; omega, ?_⟩
  unfold cmp strongOrder
  by_cases h1 : y.length < x.length
  · have : x.current < y.current := by omega
    simp [h1, this]
  · by_cases h2 : y.length = x.length
    · have : x.current = y.current := by omega
      simp [h2, this]
    · have a : ¬ x.current < y.current := by omega
      have b : ¬ x.current = y.current := by omega
      simp [h1, h2, a, b]

end CountedIterator

/-! ### Examples -/

/-- Integer positions as a random access iterator (`*p` is the position). -/
def countedExampleOps : IterOps Int Int Int where
  deref := id
  iterMove := id
  next := (· + 1)
  prev := (· - 1)
  add := (· + ·)
  sub := (· - ·)
  movedFrom := id
  iterMoveNoexcept := true

-- [counted.iterator]/2 (example): `counted_iterator(s.begin(), 10)` with
-- `default_sentinel` denotes exactly 10 elements.
example : DenotesRange
    (fun x : CountedIterator Int => (x.preInc countedExampleOps).getD x)
    CountedIterator.eqDefault ⟨0, 10⟩ DefaultSentinel.defaultSentinel 10 :=
  CountedIterator.counted_range countedExampleOps 10 ⟨0, 10⟩ rfl

#guard CountedIterator.ctor (0 : Int) (-1) == .hardenedViolation
#guard CountedIterator.add countedExampleOps ⟨0, 10⟩ 4 == .ok ⟨4, 6⟩
#guard CountedIterator.add countedExampleOps ⟨0, 10⟩ 11 == .hardenedViolation
#guard CountedIterator.sub countedExampleOps ⟨4, 6⟩ 4 == .ok ⟨0, 10⟩
#guard CountedIterator.subscript countedExampleOps ⟨0, 10⟩ 9 == .ok 9
#guard CountedIterator.subscript countedExampleOps ⟨0, 10⟩ 10 == .hardenedViolation
#guard CountedIterator.diff (⟨4, 6⟩ : CountedIterator Int) (⟨0, 10⟩ : CountedIterator Int) == 4
#guard CountedIterator.cmp (⟨4, 6⟩ : CountedIterator Int) (⟨0, 10⟩ : CountedIterator Int) == .gt
#guard CountedIterator.defaultDiff .defaultSentinel (⟨4, 6⟩ : CountedIterator Int) == 6

/-! ## [unreachable.sentinel] -/

/-- [unreachable.sentinel] synopsis: `struct unreachable_sentinel_t`. -/
inductive UnreachableSentinel where
  /-- [iterator.synopsis]: the object `unreachable_sentinel`. -/
  | unreachableSentinel
  deriving Repr, DecidableEq, Inhabited

/-- [unreachable.sentinel] synopsis: the friend
`operator==(unreachable_sentinel_t, const I&) noexcept` for any
`weakly_incrementable I`: `{ return false; }`. -/
def UnreachableSentinel.eq {I : Type} (_ : UnreachableSentinel) (_ : I) : Bool := false

/-- [unreachable.sentinel]/1: `unreachable_sentinel` denotes the "upper
bound" of an unbounded interval: no finite number of increments of any
weakly incrementable value reaches it. -/
theorem UnreachableSentinel.unbounded {I : Type} (next : I → I) (i : I)
    (s : UnreachableSentinel) (n : Nat) :
    ¬ DenotesRange next (fun i s => UnreachableSentinel.eq s i) i s n := by
  intro h
  induction h with
  | nil h => cases h
  | cons _ _ ih => exact ih

/-- A linear search `find(first, last, value)` ([alg.find]) over a
pointer-like position `p` into `buf`, bounded by `fuel` loop iterations, with
the sentinel comparison `atEnd`. Returns the position found. -/
def findFrom {α : Type} [BEq α] (buf : List α) (atEnd : Nat → Bool) (value : α) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, p =>
    if atEnd p then some p
    else match buf[p]? with
      | some c => if c == value then some p else findFrom buf atEnd value fuel (p + 1)
      | none => none

-- [unreachable.sentinel]/2 (example): `find(p, unreachable_sentinel, '\n')`
-- finds the newline provided one exists in the buffer; the sentinel test is
-- constantly false.
#guard findFrom "ab\ncd".toList (fun p => UnreachableSentinel.eq .unreachableSentinel p) '\n' 100 0
  == some 2

end CppStd.Iterators.Part04
