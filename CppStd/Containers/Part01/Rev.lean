import CppStd.Containers.Part01.Reqmts

/-!
# [container.rev.reqmts], [container.opt.reqmts], [container.alloc.reqmts]/3–32,
# [container.requirements.dataraces]
-/

namespace CppStd.Containers.Part01

variable {T A : Type}

/-! ## [container.rev.reqmts] -/

/-- A `reverse_iterator<Iter>` type ([reverse.iterators]), described by the
iterator type it adapts. -/
structure ReverseIterType where
  base : IterType

/-- [container.rev.reqmts]/2–3: the additional member types of a reversible
container. -/
structure ReverseMemberTypes where
  reverseIterator : ReverseIterType
  constReverseIterator : ReverseIterType

/-- [container.rev.reqmts]/2–3: `X::reverse_iterator` is
`reverse_iterator<X::iterator>`, an iterator type whose value type is `T`;
`X::const_reverse_iterator` is `reverse_iterator<X::const_iterator>`, a
constant iterator type whose value type is `T`. -/
structure ReverseMemberTypes.Meets (Tty : CppType) (M : MemberTypes) (R : ReverseMemberTypes) :
    Prop where
  reverseIterator : R.reverseIterator.base = M.iterator ∧ M.iterator.valueType = Tty
  constReverseIterator : R.constReverseIterator.base = M.constIterator ∧
    M.constIterator.valueType = Tty ∧ M.constIterator.isConstant = true

/-- A value of type `reverse_iterator<...>`: it holds an iterator `base`
and refers to the element before it ([reverse.iter.elem]). -/
structure RevIter where
  base : Iter
  deriving Repr, DecidableEq

/-- [reverse.iter.elem]: `*r` is `*--tmp` where `tmp` is a copy of the base
iterator. -/
def CState.revDeref (s : CState T A) (r : RevIter) : Option T :=
  (s.index r.base.pos).bind fun k => if k = 0 then none else s.vals[k - 1]?

/-- [container.rev.reqmts]/4, /7: the type of `a.rbegin()` / `a.rend()`:
`const_reverse_iterator` if `a` is of type `const X`; `reverse_iterator`
otherwise. -/
def revIterResult (isConst : Bool) : Option ResultType :=
  some (if isConst then .constReverseIterator else .reverseIterator)

/-- [container.rev.reqmts]/4–6: `a.rbegin()`; input `(a, a is const)`.
*Returns*: `reverse_iterator(end())`. *Complexity*: constant. -/
def rbeginSpec : Spec (CState T A × Bool) RevIter where
  result := revIterResult
  ensures := fun (a, c) r => r = ⟨⟨a.end, c⟩⟩
  complexity := fun _ => some .constant

/-- [container.rev.reqmts]/7–9: `a.rend()`.
*Returns*: `reverse_iterator(begin())`. *Complexity*: constant. -/
def rendSpec : Spec (CState T A × Bool) RevIter where
  result := revIterResult
  ensures := fun (a, c) r => r = ⟨⟨a.begin, c⟩⟩
  complexity := fun _ => some .constant

/-- [container.rev.reqmts]/10–12: `a.crbegin()`.
*Result*: `const_reverse_iterator`.
*Returns*: `const_cast<X const&>(a).rbegin()`. *Complexity*: constant. -/
def crbeginSpec : Spec (CState T A) RevIter where
  result := fun _ => some .constReverseIterator
  ensures := fun a r => (rbeginSpec (T := T) (A := A)).ensures (a, true) r
  complexity := fun _ => some .constant

/-- [container.rev.reqmts]/13–15: `a.crend()`.
*Result*: `const_reverse_iterator`.
*Returns*: `const_cast<X const&>(a).rend()`. *Complexity*: constant. -/
def crendSpec : Spec (CState T A) RevIter where
  result := fun _ => some .constReverseIterator
  ensures := fun a r => (rendSpec (T := T) (A := A)).ensures (a, true) r
  complexity := fun _ => some .constant

/-- [container.rev.reqmts]/5: `*a.rbegin()` is the last element of `a`. -/
theorem revDeref_rbegin (a : CState T A) (c : Bool) (r : RevIter)
    (h : (rbeginSpec (T := T) (A := A)).ensures (a, c) r) : a.revDeref r = a.vals.getLast? := by
  simp only [rbeginSpec] at h
  subst h
  simp only [CState.revDeref, CState.index_end, Option.bind_some]
  rw [List.getLast?_eq_getElem?]
  by_cases h0 : a.size = 0
  · have : a.vals = [] := by
      have := a.vals_length; rw [h0] at this; exact List.eq_nil_of_length_eq_zero this
    simp [h0, this]
  · simp [h0]

/-- [container.rev.reqmts]/8: `a.rend()` is not dereferenceable: its base is
`begin()`. -/
theorem revDeref_rend (a : CState T A) (c : Bool) (r : RevIter)
    (h : (rendSpec (T := T) (A := A)).ensures (a, c) r) : a.revDeref r = none := by
  simp only [rendSpec] at h
  subst h
  simp [CState.revDeref, CState.index_begin]

/-- The observable behavior of the operations of [container.rev.reqmts]. -/
structure ReversibleBehavior (T A : Type) where
  types : ReverseMemberTypes
  rbegin : Behavior (CState T A × Bool) RevIter
  rend : Behavior (CState T A × Bool) RevIter
  crbegin : Behavior (CState T A) RevIter
  crend : Behavior (CState T A) RevIter

/-- [container.rev.reqmts]/1: a type `X` meets the *reversible container*
requirements if `X` meets the container requirements, the iterator type of
`X` belongs to the bidirectional or random access iterator categories, and
the types and expressions of the subclause are well-formed and have the
specified semantics. -/
structure MeetsReversibleContainerRequirements (I : Implementation) (E : Env T A)
    (Tty : CppType) (possible : CState T A → Prop) (B : ContainerBehavior T A)
    (R : ReversibleBehavior T A) : Prop where
  container : MeetsContainerRequirements I E Tty possible B
  category : IterCategory.bidirectional ≤ E.iterCat
  types : R.types.Meets Tty B.types
  rbegin : rbeginSpec.Meets R.rbegin
  rend : rendSpec.Meets R.rend
  crbegin : crbeginSpec.Meets R.crbegin
  crend : crendSpec.Meets R.crend

/-! ## [container.opt.reqmts] -/

/-- [expos.only.entity]: `synth-three-way`: `a <=> b` if `T` models
`three_way_comparable`; otherwise `a < b ? less : b < a ? greater :
equivalent`. -/
def synthThreeWay (E : Env T A) : T → T → Ordering :=
  match E.threeWay with
  | some f => f
  | none => fun a b => if E.lt a b then .lt else if E.lt b a then .gt else .eq

/-- [alg.three.way]: `lexicographical_compare_three_way(b1, e1, b2, e2,
comp)`: the first non-equal comparison of corresponding elements;
otherwise the shorter sequence is less. -/
def lexCompareThreeWay (comp : T → T → Ordering) : List T → List T → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match comp x y with
    | .eq => lexCompareThreeWay comp xs ys
    | o => o

#guard lexCompareThreeWay compare [1, 2, 3] [1, 2, 4] = .lt
#guard lexCompareThreeWay compare [1, 2, 3] [1, 2] = .gt
#guard lexCompareThreeWay compare [1, 2] [1, 2] = .eq
#guard lexCompareThreeWay compare ([] : List Nat) [0] = .lt

/-- [container.opt.reqmts]/3: `<` is a total ordering relationship. -/
structure LtTotalOrder (lt : T → T → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  total : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true

/-- [container.opt.reqmts]/2–5: `a <=> b`.
*Result*: `synth-three-way-result<X::value_type>`.
*Preconditions*: either `T` models `three_way_comparable`, or `<` is
defined for values of type (possibly const) `T` and `<` is a total ordering
relationship.
*Returns*: `lexicographical_compare_three_way(a.begin(), a.end(), b.begin(),
b.end(), synth-three-way)`. *Complexity*: linear. -/
def threeWaySpec (E : Env T A) : Spec (CState T A × CState T A) Ordering where
  result := fun _ => some .synthThreeWayResult
  expects := fun _ => some ((E.req.threeWayComparable ∧ E.threeWay.isSome = true) ∨ LtTotalOrder E.lt)
  ensures := fun (a, b) r => r = lexCompareThreeWay (synthThreeWay E) a.vals b.vals
  complexity := fun _ => some .linear
  measure := fun (a, b) => a.size + b.size

/-- [container.opt.reqmts]/4: comparing a sequence with itself gives
"equal" when the element comparison is reflexive. -/
theorem lexCompareThreeWay_self (comp : T → T → Ordering) (h : ∀ a, comp a a = .eq) :
    ∀ xs : List T, lexCompareThreeWay comp xs xs = .eq
  | [] => rfl
  | x :: xs => by simp [lexCompareThreeWay, h, lexCompareThreeWay_self comp h xs]

/-- [container.opt.reqmts]/4: if the element comparison is antisymmetric
(`comp b a` is the reverse of `comp a b`), so is `<=>` on containers. -/
theorem lexCompareThreeWay_swap (comp : T → T → Ordering)
    (h : ∀ a b, comp b a = (comp a b).swap) :
    ∀ xs ys : List T, lexCompareThreeWay comp ys xs = (lexCompareThreeWay comp xs ys).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    have ih := lexCompareThreeWay_swap comp h xs ys
    simp only [lexCompareThreeWay, h x y]
    cases comp x y <;> simp [Ordering.swap, ih]

/-- [container.opt.reqmts]/3–4: with a total `<`, `synth-three-way` is
reflexive, hence `a <=> a` is "equal". -/
theorem threeWay_self_of_lt (E : Env T A) (hn : E.threeWay = none) (h : LtTotalOrder E.lt)
    (a : CState T A) : lexCompareThreeWay (synthThreeWay E) a.vals a.vals = .eq := by
  apply lexCompareThreeWay_self
  intro x
  simp [synthThreeWay, hn, h.irrefl]

/-- The optional operations of [container.opt.reqmts], as provided (or not)
by a container type. -/
structure OptionalBehavior (T A : Type) where
  /-- `a <=> b`, if provided. -/
  threeWay : Option (Behavior (CState T A × CState T A) Ordering)
  /-- Whether `a <=> b` is implemented by a constexpr function. -/
  threeWayConstexpr : Bool

/-- [container.opt.reqmts]/1: the operations are provided for some types of
containers but not others; those containers for which the listed operations
are provided shall implement the semantics as described. If the iterators
passed to `lexicographical_compare_three_way` meet the constexpr iterator
requirements ([iterator.requirements.general]) then the operations are
implemented by constexpr functions. -/
structure MeetsOptionalContainerRequirements (E : Env T A) (constexprIterators : Bool)
    (O : OptionalBehavior T A) : Prop where
  threeWay : ∀ b, O.threeWay = some b → (threeWaySpec E).Meets b
  constexpr : O.threeWay.isSome = true → constexprIterators = true → O.threeWayConstexpr = true

/-! ## [container.alloc.reqmts]/3–32 -/

/-- [container.alloc.reqmts]/3: the operand conventions of the subclause:
`a`, `b` are non-const lvalues of type `X`; `c` is an lvalue of type
`const X`; `t` is an lvalue or a const rvalue of type `X`; `rv` is a
non-const rvalue of type `X`. -/
inductive AllocOperand where
  | a | c | t | rv
  deriving Repr, DecidableEq

/-- [container.alloc.reqmts]/3: which expressions of type (possibly const)
`X` each operand name denotes. -/
def AllocOperand.denotes : AllocOperand → XOperand → Bool
  | .a, o => o.cat == .lvalue && !o.isConst
  | .c, o => o.cat == .lvalue && o.isConst
  | .t, o => o.cat == .lvalue || (o.cat.isRvalue && o.isConst)
  | .rv, o => o.cat.isRvalue && !o.isConst

/-- [container.alloc.reqmts]/3: every expression of type (possibly const)
`X` is exactly one of `t` (copied) and `rv` (moved). -/
theorem AllocOperand.t_xor_rv (o : XOperand) :
    AllocOperand.denotes .t o = !AllocOperand.denotes .rv o := by
  rcases o with ⟨c, k⟩; cases c <;> cases k <;> rfl

/-- [container.alloc.reqmts]/3: the `t` of this subclause is the `v` of
[container.intro.reqmts]/1. -/
theorem AllocOperand.t_eq_v (o : XOperand) : AllocOperand.denotes .t o = o.isV := by
  rcases o with ⟨c, k⟩; cases c <;> cases k <;> rfl

/-- [container.alloc.reqmts]/4–5: `typename X::allocator_type`.
*Result*: `A`. *Mandates*: `allocator_type::value_type` is the same as
`X::value_type`. `allocatorType` and `A` identify types by an id;
`allocatorValueType` is `allocator_type::value_type`. -/
structure AllocatorTypeMeets (A_id allocatorType : EntityId) (allocatorValueType : CppType)
    (M : MemberTypes) : Prop where
  result : allocatorType = A_id
  mandates : allocatorValueType = M.valueType

/-- [container.alloc.reqmts]/5: a violated *Mandates* makes the program
ill-formed. -/
def allocatorTypeConformance (sameValueType : Bool) : Conformance :=
  if sameValueType then .wellFormed else .illFormed

/-- [container.alloc.reqmts]/6–7: `c.get_allocator()`. *Result*: `A`.
*Complexity*: constant. Returns the allocator in use
([container.reqmts]/64). -/
def getAllocatorSpec : Spec (CState T A) A where
  result := fun _ => some .allocatorType
  ensures := fun c r => r = c.alloc
  complexity := fun _ => some .constant

/-- [container.alloc.reqmts]/8–10: `X u;` / `X u = X();`.
*Preconditions*: `A` meets *Cpp17DefaultConstructible*.
*Postconditions*: `u.empty()` returns `true`, `u.get_allocator() == A()`.
*Complexity*: constant. -/
def aaDefaultCtorSpec (E : Env T A) : Spec Unit (CState T A) where
  expects := fun _ => some (E.req.allocDefaultConstructible)
  ensures := fun _ u => u.elems = [] ∧ E.traits.eq u.alloc E.traits.default = true
  complexity := fun _ => some .constant

/-- [container.alloc.reqmts]/11–12: `X u(m);`.
*Postconditions*: `u.empty()` returns `true`, `u.get_allocator() == m`.
*Complexity*: constant. -/
def aaAllocCtorSpec (E : Env T A) : Spec A (CState T A) where
  ensures := fun m u => u.elems = [] ∧ E.traits.eq u.alloc m = true
  complexity := fun _ => some .constant

/-- [container.alloc.reqmts]/13–15: `X u(t, m);`; input `(t, m)`.
*Preconditions*: `T` is *Cpp17CopyInsertable* into `X`.
*Postconditions*: `u == t`, `u.get_allocator() == m`.
*Complexity*: linear. -/
def aaCopyAllocCtorSpec (E : Env T A) : Spec (CState T A × A) (CState T A) where
  expects := fun _ => some (E.cm.CopyInsertable)
  ensures := fun (t, m) u => containerEq E u t = true ∧ E.traits.eq u.alloc m = true
  complexity := fun _ => some .linear
  measure := fun (t, _) => t.size

/-- [container.alloc.reqmts]/16–17: `X u(rv);`; outcome `(u, rv after)`.
*Postconditions*: `u` has the same elements as `rv` had before this
construction; the value of `u.get_allocator()` is the same as the value of
`rv.get_allocator()` before this construction. *Complexity*: constant. -/
def aaMoveCtorSpec : Spec (CState T A) (CState T A × CState T A) where
  ensures := fun rv (u, _) => u.elems = rv.elems ∧ u.alloc = rv.alloc
  complexity := fun _ => some .constant

/-- [container.alloc.reqmts]/16 with [container.reqmts]/64: the allocator of
`X u(rv)` is the one a move constructor obtains. -/
theorem aaMoveCtor_allocator (tr : AllocTraits A) (rv u rv' : CState T A) (arg : A)
    (h : (aaMoveCtorSpec (T := T) (A := A)).ensures rv (u, rv')) :
    u.alloc = ctorAllocator tr .move rv.alloc arg := h.2

/-- [container.alloc.reqmts]/18–20: `X u(rv, m);`; input `(rv, m)`.
*Preconditions*: `T` is *Cpp17MoveInsertable* into `X`.
*Postconditions*: `u` has the same elements, or copies of the elements,
that `rv` had before this construction, `u.get_allocator() == m`.
*Complexity*: constant if `m == rv.get_allocator()`, otherwise linear. -/
def aaMoveAllocCtorSpec (E : Env T A) : Spec (CState T A × A) (CState T A × CState T A) where
  expects := fun _ => some (E.cm.MoveInsertable)
  ensures := fun (rv, m) (u, _) =>
    (u.elems = rv.elems ∨ u.vals = rv.vals) ∧ E.traits.eq u.alloc m = true
  complexity := fun (rv, m) => some (if E.traits.eq m rv.alloc then .constant else .linear)
  measure := fun (rv, _) => rv.size

/-- [container.alloc.reqmts]/19: either way `u` holds the values `rv` held. -/
theorem aaMoveAllocCtor_vals (E : Env T A) (rv u rv' : CState T A) (m : A)
    (h : (aaMoveAllocCtorSpec E).ensures (rv, m) (u, rv')) : u.vals = rv.vals := by
  rcases h.1 with h | h
  · simp [CState.vals, h]
  · exact h

/-- [container.alloc.reqmts]/21–24: `a = t`; input `(a, t)`. *Result*: `X&`.
*Preconditions*: `T` is *Cpp17CopyInsertable* into `X` and
*Cpp17CopyAssignable*. *Postconditions*: `a == t` is `true`.
*Complexity*: linear. -/
def aaCopyAssignSpec (E : Env T A) : Spec (CState T A × CState T A) (CState T A) where
  result := fun _ => some .xRef
  expects := fun _ => some (E.cm.CopyInsertable ∧ E.req.copyAssignable)
  ensures := fun (_, t) a' => containerEq E a' t = true
  complexity := fun _ => some .linear
  measure := fun (a, t) => a.size + t.size

/-- [container.alloc.reqmts]/25–29: `a = rv`; input `(a, rv, same object)`.
*Result*: `X&`.
*Preconditions*: if
`allocator_traits<allocator_type>::propagate_on_container_move_assignment::value`
is `false`, `T` is *Cpp17MoveInsertable* into `X` and *Cpp17MoveAssignable*.
*Effects*: all existing elements of `a` are either move assigned to or
destroyed. *Postconditions*: if `a` and `rv` do not refer to the same
object, `a` is equal to the value that `rv` had before this assignment.
*Complexity*: linear. -/
def aaMoveAssignSpec (E : Env T A) :
    Spec (CState T A × CState T A × Bool) (MoveAssignOut T A) where
  result := fun _ => some .xRef
  expects := fun _ => some (E.traits.pocma = false → E.cm.MoveInsertable ∧ E.req.moveAssignable)
  ensures := fun (a, rv, same) o =>
    AllAssignedOrDestroyed a o ∧ (same = false → o.t'.vals = rv.vals)
  complexity := fun _ => some .linear
  measure := fun (a, rv, _) => a.size + rv.size

/-- [container.alloc.reqmts]/27–28: the effects of `a = rv` are those of
[container.reqmts]/21–22. -/
theorem aaMoveAssign_ensures (E : Env T A) :
    (aaMoveAssignSpec E).ensures = (moveAssignSpec (T := T) (A := A)).ensures := rfl

/-- [container.alloc.reqmts]/30–32: `a.swap(b)`. *Result*: `void`.
*Effects*: exchanges the contents of `a` and `b`. *Complexity*: constant. -/
def aaSwapSpec : Spec (CState T A × CState T A) (CState T A × CState T A) where
  result := fun _ => some .void
  ensures := fun (a, b) (a', b') => a'.vals = b.vals ∧ b'.vals = a.vals
  complexity := fun _ => some .constant

/-- The observable behavior of the operations of [container.alloc.reqmts]. -/
structure AllocatorAwareBehavior (T A : Type) where
  /-- Identity of the type `X::allocator_type`. -/
  allocatorType : EntityId
  /-- `allocator_type::value_type`. -/
  allocatorValueType : CppType
  getAllocator : Behavior (CState T A) A
  defaultCtor : Behavior Unit (CState T A)
  allocCtor : Behavior A (CState T A)
  copyAllocCtor : Behavior (CState T A × A) (CState T A)
  moveCtor : Behavior (CState T A) (CState T A × CState T A)
  moveAllocCtor : Behavior (CState T A × A) (CState T A × CState T A)
  copyAssign : Behavior (CState T A × CState T A) (CState T A)
  moveAssign : Behavior (CState T A × CState T A × Bool) (MoveAssignOut T A)
  swap : Behavior (CState T A × CState T A) (CState T A × CState T A)

/-- [container.alloc.reqmts]/3: a type `X` meets the allocator-aware
container requirements if `X` meets the container requirements and the
types, statements, and expressions of the subclause are well-formed and
have the specified semantics. `A_id` identifies the allocator type `A`. -/
structure MeetsAllocatorAwareRequirements (I : Implementation) (E : Env T A) (Tty : CppType)
    (possible : CState T A → Prop) (A_id : EntityId) (B : ContainerBehavior T A)
    (W : AllocatorAwareBehavior T A) : Prop where
  container : MeetsContainerRequirements I E Tty possible B
  allocatorType : AllocatorTypeMeets A_id W.allocatorType W.allocatorValueType B.types
  getAllocator : getAllocatorSpec.Meets W.getAllocator
  defaultCtor : (aaDefaultCtorSpec E).Meets W.defaultCtor
  allocCtor : (aaAllocCtorSpec E).Meets W.allocCtor
  copyAllocCtor : (aaCopyAllocCtorSpec E).Meets W.copyAllocCtor
  moveCtor : aaMoveCtorSpec.Meets W.moveCtor
  moveAllocCtor : (aaMoveAllocCtorSpec E).Meets W.moveAllocCtor
  copyAssign : (aaCopyAssignSpec E).Meets W.copyAssign
  moveAssign : (aaMoveAssignSpec E).Meets W.moveAssign
  swap : aaSwapSpec.Meets W.swap

/-! ## [container.requirements.dataraces] -/

/-- Associative and unordered associative containers
([associative], [unord]). -/
def StdContainer.isAssociativeOrUnordered : StdContainer → Bool
  | .map | .set | .multimap | .multiset
  | .unorderedMap | .unorderedSet | .unorderedMultimap | .unorderedMultiset => true
  | _ => false

/-- [container.requirements.dataraces]/1: for purposes of avoiding data
races ([res.on.data.races]), implementations shall consider the following
functions to be `const`: `begin`, `end`, `rbegin`, `rend`, `front`, `back`,
`data`, `find`, `lower_bound`, `upper_bound`, `equal_range`, `at` and,
except in associative or unordered associative containers, `operator[]`. -/
def consideredConstForDataRaces (kind : StdContainer) : MemberFn → Bool
  | .begin | .end | .rbegin | .rend | .front | .back | .data | .find
  | .lowerBound | .upperBound | .equalRange | .at => true
  | .subscript => !kind.isAssociativeOrUnordered
  | _ => false

#guard consideredConstForDataRaces .vector .subscript
#guard !consideredConstForDataRaces .map .subscript
#guard consideredConstForDataRaces .map .at
#guard !consideredConstForDataRaces .vector .pushBack

/-- [container.requirements.dataraces]/2: an access to the contents of the
contained object in one element of a container. -/
structure ElementAccess where
  /-- Index of the element accessed. -/
  element : Nat
  /-- The access modifies the contained object. -/
  modifies : Bool
  deriving Repr, DecidableEq

/-- [container.requirements.dataraces]/2: whether two concurrent accesses
to elements of the same container can result in a data race. Accesses to
the same element conflict if at least one modifies ([intro.races]);
implementations are required to avoid data races when the contents of the
contained object in *different* elements are modified concurrently —
excepting `vector<bool>`. -/
def canRace (kind : StdContainer) (x y : ElementAccess) : Bool :=
  (x.modifies || y.modifies) && (x.element == y.element || kind == .vectorBool)

/-- [container.requirements.dataraces]/2: modifications of different
elements of the same container, other than `vector<bool>`, do not race. -/
theorem no_race_different_elements (kind : StdContainer) (x y : ElementAccess)
    (hk : kind ≠ .vectorBool) (hd : x.element ≠ y.element) : canRace kind x y = false := by
  simp [canRace, hk, hd]

-- [container.requirements.dataraces]/3 (note): for a `vector<int> x` with size
-- greater than one, `x[1] = 5` and `*x.begin() = 10` can be executed concurrently
-- without a data race, but `x[0] = 5` and `*x.begin() = 10` can result in one.
#guard !canRace .vector ⟨1, true⟩ ⟨0, true⟩
#guard canRace .vector ⟨0, true⟩ ⟨0, true⟩
-- For a `vector<bool> y`, `y[0] = true` can race with `y[1] = true`.
#guard canRace .vectorBool ⟨0, true⟩ ⟨1, true⟩

end CppStd.Containers.Part01
