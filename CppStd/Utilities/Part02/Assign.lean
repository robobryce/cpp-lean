import CppStd.Utilities.Part02.Class

/-!
# [tuple.assign], [tuple.swap], [tuple.special]
-/

namespace CppStd.Utilities.Part02

open CppStd Ty

/-! ## [tuple.assign] Assignment -/

/-- The right-hand sides of the `operator=` overloads declared in the class
synopsis of [tuple.tuple.general]. Each comes in a non-const and a `const`
flavor (see `AssignOp`). -/
inductive AssignSrc where
  /-- `operator=(const tuple&)` — [tuple.assign]/2–4 and /5–7. -/
  | copy
  /-- `operator=(tuple&&)` — [tuple.assign]/8–11 and /12–14. -/
  | move
  /-- `operator=(const tuple<UTypes...>&)` — [tuple.assign]/15–17, /18–20. -/
  | tupleCopy (us : List Ty)
  /-- `operator=(tuple<UTypes...>&&)` — [tuple.assign]/21–23, /24–26. -/
  | tupleMove (us : List Ty)
  /-- `operator=(const pair<U1, U2>&)` — [tuple.assign]/27–29, /30–32. -/
  | pairCopy (u1 u2 : Ty)
  /-- `operator=(pair<U1, U2>&&)` — [tuple.assign]/33–35, /36–38. -/
  | pairMove (u1 u2 : Ty)
  /-- `template<tuple-like UTuple> operator=(UTuple&&)` with the deduced
  `UTuple` — [tuple.assign]/39–41, /42–44. -/
  | tupleLike (u : Ty)
  deriving DecidableEq, Repr

/-- An assignment operator of `tuple<Types...>`: a right-hand side form and
whether it is the `const`-qualified overload (returning `const tuple&`). -/
structure AssignOp where
  src : AssignSrc
  /-- The overload declared `... operator=(...) const`. -/
  constThis : Bool := false
  deriving DecidableEq, Repr

namespace AssignOp

variable (tr : Traits) (types : List Ty)

/-- `decltype(get<i>(*this))...`: `Tᵢ&` for the non-const overloads and
`const Tᵢ&` for the const overloads (with reference collapsing). -/
def targetTypes (op : AssignOp) : List Ty :=
  types.map fun t => if op.constThis then addLRef (addConst t) else addLRef t

/-- The `decltype` of the expression assigned to each element, per the
*Effects* paragraphs of [tuple.assign]:

* /2, /6: the corresponding element of `u` (a `const tuple&`): `const Tᵢ&`;
* /9, /13: `std::forward<Tᵢ>(get<i>(u))`: `Tᵢ&&`;
* /16, /19: the corresponding element of `u` (`const tuple<UTypes...>&`);
* /22, /25: `std::forward<Uᵢ>(get<i>(u))`: `Uᵢ&&`;
* /28, /31: `u.first`, `u.second` of a `const pair<U1, U2>&`;
* /34, /37: `std::forward<U1>(u.first)`, `std::forward<U2>(u.second)`;
* /40, /43: `get<i>(std::forward<UTuple>(u))`. -/
def sourceTypes (op : AssignOp) : List Ty :=
  match op.src with
  | .copy => types.map fun t => addLRef (addConst t)
  | .move => types.map addRRef
  | .tupleCopy us => us.map fun u => addLRef (addConst u)
  | .tupleMove us => us.map addRRef
  | .pairCopy u1 u2 => [addLRef (addConst u1), addLRef (addConst u2)]
  | .pairMove u1 u2 => [addRRef u1, addRRef u2]
  | .tupleLike u => getTypes (addRRef u)

/-- The three leading *Constraints* shared by the tuple-like overloads
([tuple.assign]/39, /42): `different-from<UTuple, tuple>`,
`remove_cvref_t<UTuple>` is not a specialization of `ranges::subrange`, and
`sizeof...(Types)` equals `tuple_size_v<remove_cvref_t<UTuple>>`. -/
def tupleLikeGuard (u : Ty) : Bool :=
  isTupleLike u && u.removeCVRef != tup types && !u.removeCVRef.isSubrangeSpec &&
    tupleSize u.removeCVRef == some types.length

/-- *Constraints* of each assignment operator.

Non-const overloads: /8 `is_move_assignable_v<Tᵢ>`; /15 same size and
`is_assignable_v<Tᵢ&, const Uᵢ&>`; /21 same size and
`is_assignable_v<Tᵢ&, Uᵢ>`; /27 size 2 and `is_assignable_v<T₀&, const U1&>`,
`is_assignable_v<T₁&, const U2&>`; /33 size 2 and
`is_assignable_v<T₀&, U1>`, `is_assignable_v<T₁&, U2>`; /39 the tuple-like
guard and `is_assignable_v<Tᵢ&, decltype(get<i>(std::forward<UTuple>(u)))>`.
The copy assignment operator has no *Constraints* (it is deleted instead,
/4).

Const overloads: /5 `(is_copy_assignable_v<const Types> && ...)`; /12
`(is_assignable_v<const Types&, Types> && ...)`; /18
`(is_assignable_v<const Types&, const UTypes&> && ...)`; /24
`(is_assignable_v<const Types&, UTypes> && ...)`; /30, /36, /42 as their
non-const counterparts with `const Tᵢ&` on the left. -/
def constraints (op : AssignOp) : Bool :=
  let lhs (t : Ty) : Ty := if op.constThis then addLRef (addConst t) else addLRef t
  match op.src, op.constThis with
  | .copy, false => true
  | .copy, true => types.all fun t => tr.isCopyAssignable (addConst t)
  | .move, false => types.all tr.isMoveAssignable
  | .move, true => types.all fun t => tr.isAssignable (addLRef (addConst t)) t
  | .tupleCopy us, _ =>
    all2 (fun t u => tr.isAssignable (lhs t) (addLRef (addConst u))) types us
  | .tupleMove us, _ => all2 (fun t u => tr.isAssignable (lhs t) u) types us
  | .pairCopy u1 u2, _ =>
    types.length == 2 &&
      all2 (fun t u => tr.isAssignable (lhs t) (addLRef (addConst u))) types [u1, u2]
  | .pairMove u1 u2, _ =>
    types.length == 2 && all2 (fun t u => tr.isAssignable (lhs t) u) types [u1, u2]
  | .tupleLike u, _ =>
    tupleLikeGuard types u &&
      all2 (fun t s => tr.isAssignable (lhs t) s) types (getTypes (addRRef u))

/-- [tuple.assign]/4: the copy assignment operator is defined as deleted
unless `is_copy_assignable_v<Tᵢ>` is `true` for all `i`. No other assignment
operator is specified as deleted. -/
def isDeleted (op : AssignOp) : Bool :=
  match op.src, op.constThis with
  | .copy, false => !types.all tr.isCopyAssignable
  | _, _ => false

/-- [tuple.assign]/11: the exception specification of the move assignment
operator is equivalent to the logical AND of
`is_nothrow_move_assignable_v<Tᵢ>`. `none` for the operators declared
without a *noexcept-specifier*. -/
def noexceptSpec (op : AssignOp) : Option Bool :=
  match op.src, op.constThis with
  | .move, false => some (types.all tr.isNothrowMoveAssignable)
  | _, _ => none

/-- The return type: `tuple&` for the non-const overloads and
`const tuple&` for the const overloads; every *Returns* paragraph of
[tuple.assign] (/3, /7, /10, /14, /17, /20, /23, /26, /29, /32, /35, /38,
/41, /44) says the returned reference is `*this`. -/
def returnType (op : AssignOp) : Ty :=
  if op.constThis then Ty.lref (addConst (tup types)) else Ty.lref (tup types)

/-- [tuple.assign]/15, /18, /21, /24: the converting assignments require
`sizeof...(Types)` to equal `sizeof...(UTypes)`. -/
theorem tupleCopy_size (us : List Ty) (c : Bool)
    (h : constraints tr types ⟨.tupleCopy us, c⟩ = true) : types.length = us.length := by
  simp [constraints, all2] at h
  exact h.1

theorem tupleMove_size (us : List Ty) (c : Bool)
    (h : constraints tr types ⟨.tupleMove us, c⟩ = true) : types.length = us.length := by
  simp [constraints, all2] at h
  exact h.1

/-- [tuple.assign]/27, /30, /33, /36: the `pair` assignments exist only if
`sizeof...(Types)` is 2. -/
theorem pairCopy_size (u1 u2 : Ty) (c : Bool)
    (h : constraints tr types ⟨.pairCopy u1 u2, c⟩ = true) : types.length = 2 := by
  simp [constraints] at h
  exact h.1

theorem pairMove_size (u1 u2 : Ty) (c : Bool)
    (h : constraints tr types ⟨.pairMove u1 u2, c⟩ = true) : types.length = 2 := by
  simp [constraints] at h
  exact h.1

end AssignOp

/-- The outcome of an operation that modifies `*this` element by element and
may be interrupted by an exception. -/
structure Outcome (V E : Type) where
  /-- The element values of `*this` afterwards. For an assignment that
  completes, this is the object the returned reference (`*this`) denotes. -/
  state : List V
  /-- The exception thrown, if any. -/
  thrown : Option E

/-- Assign element by element, in order ([tuple.assign]/1: `i` ranges over
`[0, sizeof...(Types))` in order). `f lhs rhs old v` performs one element
assignment. If an element assignment throws, the elements before it have
been assigned and the remaining ones are unchanged. -/
def assignAll {V E : Type} (f : Ty → Ty → V → V → Except E V) :
    List Ty → List Ty → List V → List V → List V × Option E
  | l :: ls, r :: rs, o :: os, v :: vs =>
    match f l r o v with
    | .error e => (o :: os, some e)
    | .ok n =>
      let (rest, ex) := assignAll f ls rs os vs
      (n :: rest, ex)
  | _, _, os, _ => (os, none)

/-- [tuple.assign]/1: for each `tuple` assignment operator, an exception is
thrown only if the assignment of one of the types in `Types` throws an
exception. -/
theorem assignAll_throws_only_if {V E : Type} (f : Ty → Ty → V → V → Except E V) :
    ∀ (ls rs : List Ty) (os vs : List V) (e : E),
      (assignAll f ls rs os vs).2 = some e →
      ∃ l r o v, l ∈ ls ∧ r ∈ rs ∧ o ∈ os ∧ v ∈ vs ∧ f l r o v = .error e
  | l :: ls, r :: rs, o :: os, v :: vs, e, h => by
    simp only [assignAll] at h
    split at h
    · rename_i e' he
      simp at h
      subst h
      exact ⟨l, r, o, v, by simp, by simp, by simp, by simp, he⟩
    · obtain ⟨l', r', o', v', h1, h2, h3, h4, h5⟩ :=
        assignAll_throws_only_if f ls rs os vs e h
      exact ⟨l', r', o', v', by simp [h1], by simp [h2], by simp [h3], by simp [h4], h5⟩
  | [], _, _, _, e, h => by simp [assignAll] at h
  | _ :: _, [], _, _, e, h => by simp [assignAll] at h
  | _ :: _, _ :: _, [], _, e, h => by simp [assignAll] at h
  | _ :: _, _ :: _, _ :: _, [], e, h => by simp [assignAll] at h

/-- Assignment never changes the number of elements ([tuple.general]/1). -/
theorem assignAll_length {V E : Type} (f : Ty → Ty → V → V → Except E V) :
    ∀ (ls rs : List Ty) (os vs : List V), (assignAll f ls rs os vs).1.length = os.length
  | l :: ls, r :: rs, o :: os, v :: vs => by
    simp only [assignAll]
    split
    · rfl
    · simp [assignAll_length f ls rs os vs]
  | [], _, _, _ => by simp [assignAll]
  | _ :: _, [], _, _ => by simp [assignAll]
  | _ :: _, _ :: _, [], _ => by simp [assignAll]
  | _ :: _, _ :: _, _ :: _, [] => by simp [assignAll]

/-- If every element assignment succeeds and stores the right-hand value
(as for scalar element types, [expr.assign]), the tuple afterwards holds the
source's element values: the *Effects* of [tuple.assign]/2 etc. -/
theorem assignAll_of_store {V E : Type} (f : Ty → Ty → V → V → Except E V)
    (hf : ∀ l r o v, f l r o v = .ok v) :
    ∀ (ls rs : List Ty) (os vs : List V), ls.length = os.length → rs.length = os.length →
      vs.length = os.length → assignAll f ls rs os vs = (vs, none)
  | l :: ls, r :: rs, o :: os, v :: vs, h1, h2, h3 => by
    simp only [assignAll, hf]
    rw [assignAll_of_store f hf ls rs os vs (by simpa using h1) (by simpa using h2)
      (by simpa using h3)]
  | [], _, [], [], _, _, _ => by simp [assignAll]
  | [], _, [], _ :: _, _, _, h3 => by simp at h3
  | [], _, _ :: _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _ :: _, _, _, h2, _ => by simp at h2
  | _ :: _, _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by simp at h3

namespace Sem

variable {V E : Type} (sem : Sem V E)

/-- *Effects* and *Returns* of `tuple<Types...>::operator=` for the given
overload ([tuple.assign]/2–3, /6–7, /9–10, /13–14, /16–17, /19–20, /22–23,
/25–26, /28–29, /31–32, /34–35, /37–38, /40–41, /43–44): assigns the `i`th
source expression to `get<i>(*this)` for all `i` in order. `self` are the
element values of `*this`, `src` those of `u`. -/
def assignTuple (types : List Ty) (op : AssignOp) (self src : List V) : Outcome V E :=
  let r := assignAll sem.assign (op.targetTypes types) (op.sourceTypes types) self src
  ⟨r.1, r.2⟩

/-- [tuple.assign]/1 for `assignTuple`: an exception is thrown only if the
assignment of one of the elements throws. -/
theorem assignTuple_throws_only_if (types : List Ty) (op : AssignOp) (self src : List V)
    (e : E) (h : (sem.assignTuple types op self src).thrown = some e) :
    ∃ l r o v, l ∈ op.targetTypes types ∧ o ∈ self ∧ v ∈ src ∧
      sem.assign l r o v = .error e := by
  obtain ⟨l, r, o, v, h1, _, h3, h4, h5⟩ :=
    assignAll_throws_only_if sem.assign _ _ self src e h
  exact ⟨l, r, o, v, h1, h3, h4, h5⟩

/-- Assignment preserves the tuple's size. -/
theorem assignTuple_length (types : List Ty) (op : AssignOp) (self src : List V) :
    (sem.assignTuple types op self src).state.length = self.length :=
  assignAll_length _ _ _ _ _

/-- The exposition-only *ignore-type* of [tuple.syn]:
`constexpr const ignore-type& operator=(const auto&) const noexcept
{ return *this; }` — assigning anything to `ignore` does nothing and cannot
throw. This is the law a semantics must satisfy for the object `ignore`. -/
def RespectsIgnore : Prop :=
  ∀ (rhs : Ty) (old v : V), sem.assign (Ty.lref (qual CV.c ignoreT)) rhs old v = .ok old

end Sem

/-- [tuple.syn]: `inline constexpr ignore-type ignore;` — the type of the
variable `ignore` (a constexpr variable is const, [dcl.constexpr]). -/
def ignoreObjectType : Ty := addConst ignoreT

/-- [tuple.syn]: the signature of *ignore-type*'s assignment operator: for
any right-hand side it is a `const`, `noexcept` member returning
`const ignore-type&`. -/
def ignoreAssignSignature : AssignOp × Ty × Bool :=
  (⟨.copy, true⟩, Ty.lref (addConst ignoreT), true)

/-! ## [tuple.swap] `swap` -/

/-- The two member `swap` overloads ([tuple.swap]): `swap(tuple&)` and
`swap(const tuple&) const`. `constThis` selects the second. -/
structure SwapOp where
  constThis : Bool := false
  deriving DecidableEq, Repr

namespace SwapOp

variable (tr : Traits) (types : List Ty)

/-- The type of the swapped element lvalues `get<i>(*this)`, `get<i>(rhs)`
(without the reference): `Tᵢ` for the first overload, `const Tᵢ` for the
second. -/
def elemTypes (op : SwapOp) : List Ty :=
  if op.constThis then types.map addConst else types

/-- [tuple.swap]/2: *Mandates*: `(is_swappable_v<Types> && ...)` for the
first overload, `(is_swappable_v<const Types> && ...)` for the second. -/
def mandates (op : SwapOp) : Conformance :=
  if (op.elemTypes types).all tr.isSwappable then .wellFormed else .illFormed

/-- [tuple.swap]/6: the exception specification is equivalent to
`(is_nothrow_swappable_v<Types> && ...)` for the first overload and
`(is_nothrow_swappable_v<const Types> && ...)` for the second. -/
def noexceptSpec (op : SwapOp) : Bool :=
  (op.elemTypes types).all tr.isNothrowSwappable

/-- [tuple.swap]/3: *Preconditions*: for all `i`, `get<i>(*this)` is
swappable with `get<i>(rhs)` ([swappable.requirements]); otherwise the
behavior is undefined. `swappableWith T a b` is that requirement for two
lvalues of type `T` with the given values. -/
def precondition {V : Type} (swappableWith : Ty → V → V → Bool) (op : SwapOp)
    (self rhs : List V) : BehaviorClass :=
  if all2 (fun t (p : V × V) => swappableWith t p.1 p.2) (op.elemTypes types) (self.zip rhs)
  then .defined else .undefined

end SwapOp

/-- Swap element by element, in order ([tuple.swap]/1, /4). If an
element-wise `swap` throws, earlier elements have been swapped and the
remaining ones are unchanged. Yields both tuples' new element values. -/
def swapAll {V E : Type} (f : Ty → V → V → Except E (V × V)) :
    List Ty → List V → List V → List V × List V × Option E
  | t :: ts, a :: as, b :: bs =>
    match f t a b with
    | .error e => (a :: as, b :: bs, some e)
    | .ok (a', b') =>
      let (ra, rb, ex) := swapAll f ts as bs
      (a' :: ra, b' :: rb, ex)
  | _, as, bs => (as, bs, none)

/-- [tuple.swap]/5: *Throws*: nothing unless one of the element-wise `swap`
calls throws an exception. -/
theorem swapAll_throws_only_if {V E : Type} (f : Ty → V → V → Except E (V × V)) :
    ∀ (ts : List Ty) (as bs : List V) (e : E), (swapAll f ts as bs).2.2 = some e →
      ∃ t a b, t ∈ ts ∧ a ∈ as ∧ b ∈ bs ∧ f t a b = .error e
  | t :: ts, a :: as, b :: bs, e, h => by
    simp only [swapAll] at h
    split at h
    · rename_i e' he
      simp at h
      subst h
      exact ⟨t, a, b, by simp, by simp, by simp, he⟩
    · obtain ⟨t', a', b', h1, h2, h3, h4⟩ := swapAll_throws_only_if f ts as bs e h
      exact ⟨t', a', b', by simp [h1], by simp [h2], by simp [h3], h4⟩
  | [], _, _, e, h => by simp [swapAll] at h
  | _ :: _, [], _, e, h => by simp [swapAll] at h
  | _ :: _, _ :: _, [], e, h => by simp [swapAll] at h

/-- [tuple.swap]/4: when every element-wise `swap` exchanges the two values
([swappable.requirements]/2) and does not throw, the two tuples exchange
their element values. -/
theorem swapAll_of_exchange {V E : Type} (f : Ty → V → V → Except E (V × V))
    (hf : ∀ t a b, f t a b = .ok (b, a)) :
    ∀ (ts : List Ty) (as bs : List V), ts.length = as.length → ts.length = bs.length →
      swapAll f ts as bs = (bs, as, none)
  | t :: ts, a :: as, b :: bs, h1, h2 => by
    simp only [swapAll, hf]
    rw [swapAll_of_exchange f hf ts as bs (by simpa using h1) (by simpa using h2)]
  | [], [], [], _, _ => by simp [swapAll]
  | [], _ :: _, _, h1, _ => by simp at h1
  | [], [], _ :: _, _, h2 => by simp at h2
  | _ :: _, [], _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

/-- The outcome of swapping two tuples. -/
structure SwapOutcome (V E : Type) where
  /-- Element values of `*this` (resp. `x`) afterwards. -/
  self : List V
  /-- Element values of `rhs` (resp. `y`) afterwards. -/
  rhs : List V
  /-- The exception thrown by an element-wise `swap`, if any. -/
  thrown : Option E

namespace Sem

variable {V E : Type} (sem : Sem V E)

/-- [tuple.swap]/4: *Effects* of the member `swap`: for each `i`, calls
`swap` for `get<i>(*this)` and `get<i>(rhs)`. -/
def memberSwap (types : List Ty) (op : SwapOp) (self rhs : List V) : SwapOutcome V E :=
  let r := swapAll sem.swap (op.elemTypes types) self rhs
  ⟨r.1, r.2.1, r.2.2⟩

/-- [tuple.swap]/5 for `memberSwap`. -/
theorem memberSwap_throws_only_if (types : List Ty) (op : SwapOp) (self rhs : List V) (e : E)
    (h : (sem.memberSwap types op self rhs).thrown = some e) :
    ∃ t a b, t ∈ op.elemTypes types ∧ a ∈ self ∧ b ∈ rhs ∧ sem.swap t a b = .error e :=
  swapAll_throws_only_if sem.swap _ self rhs e h

/-- [tuple.swap]/4: swapping with exchanging, non-throwing element swaps
exchanges the two tuples. -/
theorem memberSwap_of_exchange (types : List Ty) (op : SwapOp) (self rhs : List V)
    (hf : ∀ t a b, sem.swap t a b = .ok (b, a)) (h1 : self.length = types.length)
    (h2 : rhs.length = types.length) :
    sem.memberSwap types op self rhs = ⟨rhs, self, none⟩ := by
  have hl : (op.elemTypes types).length = types.length := by
    unfold SwapOp.elemTypes; split <;> simp
  simp only [memberSwap]
  rw [swapAll_of_exchange sem.swap hf _ self rhs (by omega) (by omega)]

/-! ## [tuple.special] Tuple specialized algorithms -/

/-- [tuple.special]/2: *Effects* of the non-member
`swap(tuple<Types...>& x, tuple<Types...>& y)` and its `const` sibling: as
if by `x.swap(y)`. -/
def freeSwap (types : List Ty) (op : SwapOp) (x y : List V) : SwapOutcome V E :=
  sem.memberSwap types op x y

end Sem

/-- [tuple.special]/1: *Constraints* of the non-member `swap`:
`(is_swappable_v<Types> && ...)` for the first overload and
`(is_swappable_v<const Types> && ...)` for the second. Unlike the member's
*Mandates* ([tuple.swap]/2) a violation removes the overload instead of
making the program ill-formed. -/
def freeSwapConstraints (tr : Traits) (types : List Ty) (op : SwapOp) : Bool :=
  (op.elemTypes types).all tr.isSwappable

/-- [tuple.special]/3: the exception specification of the non-member `swap`
is equivalent to `noexcept(x.swap(y))`. -/
def freeSwapNoexcept (tr : Traits) (types : List Ty) (op : SwapOp) : Bool :=
  op.noexceptSpec tr types

/-- [tuple.special]/1 and [tuple.swap]/2: whenever the non-member `swap` is
viable, the member `swap` it calls satisfies its *Mandates*. -/
theorem freeSwap_mandates (tr : Traits) (types : List Ty) (op : SwapOp)
    (h : freeSwapConstraints tr types op = true) : op.mandates tr types = .wellFormed := by
  simp [SwapOp.mandates, freeSwapConstraints] at *
  exact h

/-- [tuple.special]/2–3 with [tuple.swap]/5–6: the non-member `swap` throws
only if an element-wise `swap` throws. -/
theorem Sem.freeSwap_throws_only_if {V E : Type} (sem : Sem V E) (types : List Ty)
    (op : SwapOp) (x y : List V) (e : E) (h : (sem.freeSwap types op x y).thrown = some e) :
    ∃ t a b, t ∈ op.elemTypes types ∧ a ∈ x ∧ b ∈ y ∧ sem.swap t a b = .error e :=
  sem.memberSwap_throws_only_if types op x y e h

end CppStd.Utilities.Part02
