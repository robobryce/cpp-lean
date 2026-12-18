import CppStd.Utilities.Part01.Basic

/-!
# [utility.swap], [utility.exchange], [forward], [utility.as.const], [declval]
-/

namespace CppStd.Utilities.Part01

/-! ## Value model for move operations ([utility.arg.requirements]) -/

/-- The move operations of an object type whose values are modelled by `α`.
Owned by [utility.arg.requirements] (Tables [tab:cpp17.moveconstructible],
[tab:cpp17.moveassignable]). Each operation returns the new value of the
target together with the (valid but unspecified) state the source is left
in. -/
structure MoveOps (α : Type) where
  /-- "Equivalent value" of [utility.arg.requirements]. -/
  equiv : α → α → Prop
  /-- `T u = rv;` yields `(u, rv after)`. -/
  moveConstruct : α → α × α
  /-- `t = rv` with arguments `t`, `rv` yields `(t after, rv after)`. -/
  moveAssign : α → α → α × α

namespace MoveOps
variable {α : Type} (o : MoveOps α)

/-- Table [tab:cpp17.moveconstructible] (*Cpp17MoveConstructible*): after
`T u = rv;`, `u` is equivalent to the value of `rv` before the
construction. -/
def MoveConstructible : Prop := ∀ rv, o.equiv (o.moveConstruct rv).1 rv

/-- Table [tab:cpp17.moveassignable] (*Cpp17MoveAssignable*): after
`t = rv`, `t` is equivalent to the value of `rv` before the assignment. -/
def MoveAssignable : Prop := ∀ t rv, o.equiv (o.moveAssign t rv).1 rv

/-- The value-semantic instance: moving copies the value and leaves the
source unchanged. -/
def value (α : Type) : MoveOps α where
  equiv := Eq
  moveConstruct := fun rv => (rv, rv)
  moveAssign := fun _ rv => (rv, rv)

/-- [utility.swap]/2: value-semantic operations meet *Cpp17MoveConstructible*. -/
theorem value_moveConstructible (α : Type) : (value α).MoveConstructible := fun _ => rfl
/-- [utility.swap]/2: value-semantic operations meet *Cpp17MoveAssignable*. -/
theorem value_moveAssignable (α : Type) : (value α).MoveAssignable := fun _ _ => rfl

end MoveOps

/-! ## [utility.swap] -/

/-- [utility.swap]/1, /4: `template<class T> constexpr void swap(T& a, T& b)
noexcept(see below)`. *Constraints*: `is_move_constructible_v<T> &&
is_move_assignable_v<T>`. *Remarks*: the exception specification is
`is_nothrow_move_constructible_v<T> && is_nothrow_move_assignable_v<T>`. -/
def swapSpec (Tr : Traits) (T : QualType) : TemplateSpec where
  constraints := Tr.isMoveConstructible T && Tr.isMoveAssignable T
  noexcept := Tr.isNothrowMoveConstructible T && Tr.isNothrowMoveAssignable T

/-- [utility.syn], [utility.swap]: signature of `swap(T&, T&)`. -/
def swapSig (Tr : Traits) (T : QualType) : Signature where
  params := [lref T, lref T]
  ret := voidTy
  noexcept := (swapSpec Tr T).noexcept

/-- [utility.swap]/1, /4: whenever the exception specification is `true`
the function participates in overload resolution. -/
theorem swapSpec_noexcept_constraints (Tr : Traits) (T : QualType)
    (h : (swapSpec Tr T).noexcept = true) : (swapSpec Tr T).constraints = true := by
  simp only [swapSpec, Bool.and_eq_true] at *
  exact ⟨Tr.isMoveConstructible_of_nothrow h.1, Tr.isMoveAssignable_of_nothrow h.2⟩

/-- [utility.swap]/2 *Preconditions*: `T` meets the *Cpp17MoveConstructible*
and *Cpp17MoveAssignable* requirements. -/
def SwapPre {α : Type} (o : MoveOps α) : Prop := o.MoveConstructible ∧ o.MoveAssignable

/-- [utility.swap]/3 *Effects*: exchanges the values of `a` and `b`: the
final `a'` has the value `b` had and the final `b'` the value `a` had. -/
def SwapPost {α : Type} (o : MoveOps α) (a b a' b' : α) : Prop :=
  o.equiv a' b ∧ o.equiv b' a

/-- [utility.swap]/3: the canonical realization of the effects using only
the operations the *Constraints* guarantee: `T tmp = move(a); a = move(b);
b = move(tmp);`. Returns the final `(a, b)`. -/
def swapImpl {α : Type} (o : MoveOps α) (a b : α) : α × α :=
  let tmp := (o.moveConstruct a).1
  let a₁ := (o.moveConstruct a).2
  let a₂ := (o.moveAssign a₁ b).1
  let b₁ := (o.moveAssign a₁ b).2
  (a₂, (o.moveAssign b₁ tmp).1)

/-- [utility.swap]/2–3: under the *Preconditions* (and transitivity of
value equivalence) the three-move realization has the specified
*Effects*. -/
theorem swapImpl_post {α : Type} (o : MoveOps α)
    (trans : ∀ x y z, o.equiv x y → o.equiv y z → o.equiv x z)
    (pre : SwapPre o) (a b : α) :
    SwapPost o a b (swapImpl o a b).1 (swapImpl o a b).2 :=
  ⟨pre.2 _ _, trans _ _ _ (pre.2 _ _) (pre.1 a)⟩

/-- [utility.swap]/3: for value-semantic types `swap` is the exchange. -/
theorem swapImpl_value {α : Type} (a b : α) : swapImpl (MoveOps.value α) a b = (b, a) := rfl

#guard swapImpl (MoveOps.value Nat) 1 2 = (2, 1)

/-- [utility.swap]/5: `template<class T, size_t N> constexpr void
swap(T (&a)[N], T (&b)[N]) noexcept(is_nothrow_swappable_v<T>)`.
*Constraints*: `is_swappable_v<T>`. -/
def swapArraySpec (Tr : Traits) (T : QualType) : TemplateSpec where
  constraints := Tr.isSwappable T
  noexcept := Tr.isNothrowSwappable T

/-- [utility.syn], [utility.swap]: signature of the array overload of
`swap`. -/
def swapArraySig (Tr : Traits) (T : QualType) (N : Nat) : Signature where
  params := [lref (.mk {} (.array T (some N))), lref (.mk {} (.array T (some N)))]
  ret := voidTy
  noexcept := Tr.isNothrowSwappable T

/-- [utility.swap]/6 *Preconditions*: `a[i]` is swappable with `b[i]`
([swappable.requirements]) for all `i` in `[0, N)`. The element swap
`sw` is the operation selected by `swap(a[i], b[i])`; being "swappable
with" means that it exchanges the values. -/
def SwapArrayPre {α : Type} (sw : α → α → α × α) (a b : List α) : Prop :=
  a.length = b.length ∧ ∀ x ∈ a, ∀ y ∈ b, sw x y = (y, x)

/-- [alg.swap] `swap_ranges(first1, last1, first2)`: swaps corresponding
elements. Used by [utility.swap]/7. -/
def swapRanges {α : Type} (sw : α → α → α × α) : List α → List α → List α × List α
  | x :: xs, y :: ys =>
    ((sw x y).1 :: (swapRanges sw xs ys).1, (sw x y).2 :: (swapRanges sw xs ys).2)
  | xs, ys => (xs, ys)

/-- [utility.swap]/7 *Effects*: as if by `swap_ranges(a, a + N, b)`. -/
def swapArrays {α : Type} (sw : α → α → α × α) (a b : List α) : List α × List α :=
  swapRanges sw a b

/-- [utility.swap]/6–7: under the *Preconditions* the arrays' values are
exchanged. -/
theorem swapArrays_exchanges {α : Type} (sw : α → α → α × α) :
    ∀ (a b : List α), SwapArrayPre sw a b → swapArrays sw a b = (b, a)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [SwapArrayPre] at h
  | _ :: _, [], h => by simp [SwapArrayPre] at h
  | x :: xs, y :: ys, h => by
    have hxy : sw x y = (y, x) := h.2 x (by simp) y (by simp)
    have ih := swapArrays_exchanges sw xs ys
      ⟨by simpa [SwapArrayPre] using h.1,
       fun x' hx y' hy => h.2 x' (List.mem_cons_of_mem _ hx) y' (List.mem_cons_of_mem _ hy)⟩
    simp only [swapArrays] at ih
    simp [swapArrays, swapRanges, hxy, ih]

/-- [utility.swap]/7: the number of element swaps performed is `N`
(one per position, [alg.swap]). -/
theorem swapArrays_length {α : Type} (sw : α → α → α × α) :
    ∀ (a b : List α), a.length = b.length →
      (swapArrays sw a b).1.length = a.length ∧ (swapArrays sw a b).2.length = b.length
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: xs, _ :: ys, h => by
    have ih := swapArrays_length sw xs ys (by simpa using h)
    simp only [swapArrays] at ih
    simp [swapArrays, swapRanges, ih]

#guard swapArrays (fun (x y : Nat) => (y, x)) [1, 2, 3] [4, 5, 6] = ([4, 5, 6], [1, 2, 3])

/-! ## [utility.exchange] -/

/-- [utility.exchange]/1: the operations the *Effects* code uses on a `T`
(values `α`) and a `U&&` argument (values `υ`): move construction of `T`
and the assignment `obj = std::forward<U>(new_val)`, which returns the new
value of `obj` and the state `new_val` is left in. -/
structure ExchangeOps (α υ : Type) extends MoveOps α where
  assign : α → υ → α × υ

/-- [utility.exchange]/1 *Effects*: equivalent to
```
T old_val = std::move(obj);
obj = std::forward<U>(new_val);
return old_val;
```
Returns `(old_val, obj after, new_val after)`. -/
def exchange {α υ : Type} (o : ExchangeOps α υ) (obj : α) (newVal : υ) : α × α × υ :=
  let oldVal := (o.moveConstruct obj).1
  let obj₁ := (o.moveConstruct obj).2
  (oldVal, (o.assign obj₁ newVal).1, (o.assign obj₁ newVal).2)

/-- [utility.exchange]/2 *Remarks*: the exception specification is
`is_nothrow_move_constructible_v<T> && is_nothrow_assignable_v<T&, U>`. -/
def exchangeSpec (Tr : Traits) (T U : QualType) : TemplateSpec where
  noexcept := Tr.isNothrowMoveConstructible T && Tr.isNothrowAssignable (addLvalueRef T) U

/-- [utility.syn], [utility.exchange]: signature of
`exchange(T& obj, U&& new_val)`; `U` defaults to `T`. -/
def exchangeSig (Tr : Traits) (T : QualType) (U : QualType := T) : Signature where
  params := [lref T, addRvalueRef U]
  ret := T
  noexcept := (exchangeSpec Tr T U).noexcept

/-- [utility.exchange]/1: the returned value is equivalent to the old value
of `obj` when `T` is *Cpp17MoveConstructible*. -/
theorem exchange_returns_old {α υ : Type} (o : ExchangeOps α υ)
    (h : o.toMoveOps.MoveConstructible) (obj : α) (newVal : υ) :
    o.equiv (exchange o obj newVal).1 obj := h obj

/-- [utility.exchange]/1 for value-semantic `T` and `U = T`: returns the old
value, `obj` holds the new one. -/
def ExchangeOps.value (α : Type) : ExchangeOps α α :=
  { MoveOps.value α with assign := fun _ v => (v, v) }

/-- [utility.exchange]/2: for value-semantic operations, `exchange` returns the old value and stores the new one. -/
theorem exchange_value {α : Type} (obj newVal : α) :
    exchange (ExchangeOps.value α) obj newVal = (obj, newVal, newVal) := rfl

#guard exchange (ExchangeOps.value Nat) 7 9 = (7, 9, 9)

/-! ## [forward] -/

/-- [forward]/2–3: the two overloads of `forward`, selected by the kind of
reference the parameter is. -/
inductive ForwardOverload where
  /-- `forward(remove_reference_t<T>& t)`. -/
  | lvalue
  /-- `forward(remove_reference_t<T>&& t)`. -/
  | rvalue
  deriving Repr, DecidableEq

/-- [utility.syn], [forward]/1: signatures of
`template<class T> constexpr T&& forward(remove_reference_t<T>& t) noexcept`
and `... forward(remove_reference_t<T>&& t) noexcept`. Per [forward]/1 the
functions of the subclause are signal-safe. -/
def forwardSig (T : QualType) : ForwardOverload → Signature
  | .lvalue => { params := [lref (removeReference T)], ret := addRvalueRef T,
                 noexcept := true, signalSafe := true }
  | .rvalue => { params := [rref (removeReference T)], ret := addRvalueRef T,
                 noexcept := true, signalSafe := true }

/-- [forward]/2 *Mandates*: for the second overload,
`is_lvalue_reference_v<T>` is `false`. -/
def forwardSpec (T : QualType) : ForwardOverload → TemplateSpec
  | .lvalue => { noexcept := true }
  | .rvalue => { mandates := !isLvalueReference T, noexcept := true }

/-- Overload resolution between the two `forward` overloads: an lvalue
argument binds only to the first, an rvalue only to the second
([dcl.init.ref]). -/
def forwardOverloadFor (argCat : ValueCategory) : ForwardOverload :=
  if argCat = .lvalue then .lvalue else .rvalue

/-- [forward]/3 *Returns*: `static_cast<T&&>(t)`; the value category of the
result ([expr.static.cast], [basic.lval]). -/
def forwardResultCategory (T : QualType) : ValueCategory := callCategory (addRvalueRef T)

/-- [forward]/2–3: a call `std::forward<T>(e)` with `e` of category
`argCat`: conformance and the category of the result. -/
def forwardCall (T : QualType) (argCat : ValueCategory) : Option Conformance × ValueCategory :=
  ((forwardSpec T (forwardOverloadFor argCat)).select, forwardResultCategory T)

/-- [forward]/2: forwarding an rvalue as an lvalue is ill-formed. -/
theorem forward_rvalue_as_lvalue (X : QualType) (c : ValueCategory) (hc : c ≠ .lvalue) :
    (forwardCall (lref X) c).1 = some .illFormed := by
  simp [forwardCall, forwardOverloadFor, hc, forwardSpec, TemplateSpec.select,
    isLvalueReference, lref, QualType.ty]

/-- [forward]/3: `forward<X&>` yields an lvalue. -/
theorem forward_lref_category (X : QualType) : forwardResultCategory (lref X) = .lvalue := rfl

/-- `int`, for the examples of [forward]. -/
private def intTy : QualType := .mk {} (.fundamental .int)
/-- `double`, for the examples of [forward]. -/
private def doubleTy : QualType := .mk {} (.fundamental .double)
/-- `const double`, for the examples of [forward]. -/
private def constDoubleTy : QualType := .mk CV.c (.fundamental .double)

/-- [forward]/4 (example): in `factory<A>(2, 1.414)`, `A1` is deduced as
`int`, so `2` is forwarded as an rvalue, which does not bind to the `int&`
parameter of `A`'s constructor; in `factory<A>(i, 1.414)`, `A1` is `int&`
and `i` is forwarded as an lvalue. `1.414` is forwarded as an rvalue and
binds to `const double&` in both cases. -/
example :
    let a1 := deduceForwardingRef intTy .prvalue
    forwardResultCategory a1 = .xvalue ∧
    refBinds (lref intTy) (forwardResultCategory a1) = false := by decide
example :
    let a1 := deduceForwardingRef intTy .lvalue
    forwardResultCategory a1 = .lvalue ∧
    refBinds (lref intTy) (forwardResultCategory a1) = true := by decide
example :
    let a2 := deduceForwardingRef doubleTy .prvalue
    forwardResultCategory a2 = .xvalue ∧
    refBinds (lref constDoubleTy) (forwardResultCategory a2) = true := by decide

/-- [forward]/6.1: `COPY_CONST(A, B)` is `const B` if `A` is a const type,
otherwise `B`. -/
def copyConst (A B : QualType) : QualType := if isConst A then addConst B else B

/-- [forward]/6.2: `OVERRIDE_REF(A, B)` is `remove_reference_t<B>&&` if `A`
is an rvalue reference type, otherwise `B&`. -/
def overrideRef (A B : QualType) : QualType :=
  if isRvalueReference A then rref (removeReference B) else addLvalueRef B

/-- [forward]/6.3: `V` is `OVERRIDE_REF(T&&, COPY_CONST(remove_reference_t<T>,
remove_reference_t<U>))`. By [forward]/8 it is the return type of
`forward_like<T>(U&& x)`. -/
def forwardLikeType (T U : QualType) : QualType :=
  overrideRef (addRvalueRef T) (copyConst (removeReference T) (removeReference U))

/-- [forward]/5 *Mandates*: `T` is a referenceable type. -/
def forwardLikeSpec (T : QualType) : TemplateSpec where
  mandates := isReferenceable T
  noexcept := true

/-- [utility.syn], [forward]/7–8: `template<class T, class U> constexpr auto
forward_like(U&& x) noexcept -> V`; *Returns* `static_cast<V>(x)`. -/
def forwardLikeSig (T U : QualType) : Signature where
  params := [addRvalueRef U]
  ret := forwardLikeType T U
  noexcept := true
  signalSafe := true

/-- [forward]/7: value category of `static_cast<V>(x)`. -/
def forwardLikeResultCategory (T U : QualType) : ValueCategory :=
  callCategory (forwardLikeType T U)

/-- The class `accessor` of the example in [forward]/9. -/
private def accessorTy : QualType := .mk {} (.class_ ⟨1⟩)
/-- `const accessor` ([forward]/9 example). -/
private def constAccessorTy : QualType := .mk CV.c (.class_ ⟨1⟩)
/-- `std::string` ([forward]/9, [utility.as.const] examples). -/
private def stringTy : QualType := .mk {} (.class_ ⟨2⟩)
/-- `const std::string` ([forward]/9, [utility.as.const] examples). -/
private def constStringTy : QualType := .mk CV.c (.class_ ⟨2⟩)

/-- [forward]/9 (example): `std::forward_like<decltype(self)>((*container)[i])`
for the four forms of `self`: `a[0]` is `string&`, `std::move(a)[0]` is
`string&&`, `std::move(as_const(a))[1]` is `const string&&`, and
`as_const(a)[1]` is `const string&`, which does not bind to `string& w`. -/
example : forwardLikeType (lref accessorTy) (lref stringTy) = lref stringTy := rfl
example : forwardLikeType (rref accessorTy) (lref stringTy) = rref stringTy := rfl
example : forwardLikeType (rref constAccessorTy) (lref stringTy) = rref constStringTy := rfl
example : forwardLikeType (lref constAccessorTy) (lref stringTy) = lref constStringTy := rfl
example : forwardLikeResultCategory (rref constAccessorTy) (lref stringTy) = .xvalue := rfl
#guard isConst (removeReference (forwardLikeType (lref constAccessorTy) (lref stringTy)))

/-- [forward]/10 *Returns*: `static_cast<remove_reference_t<T>&&>(t)`; the
return type of `move`. -/
def moveType (T : QualType) : QualType := rref (removeReference T)

/-- [utility.syn], [forward]/10: `template<class T> constexpr
remove_reference_t<T>&& move(T&& t) noexcept`. -/
def moveSig (T : QualType) : Signature where
  params := [addRvalueRef T]
  ret := moveType T
  noexcept := true
  signalSafe := true

/-- [forward]/10: the result of `std::move` on an object is an xvalue
whatever `T` is deduced as. -/
theorem move_category (T : QualType) (h : (removeReference T).ty.isFunction = false) :
    callCategory (moveType T) = .xvalue := by
  show (if (removeReference T).ty.isFunction = true then ValueCategory.lvalue
    else ValueCategory.xvalue) = ValueCategory.xvalue
  simp [h]

/-- [forward]/11 (example): in `factory<A>(a)`, `A1` is deduced as `A&` and
`a` is forwarded as a non-const lvalue (binding to `A(const A&)` but not
to `A(A&&)`); in `factory<A>(std::move(a))`, `A1` is deduced as `A` and the
argument is forwarded as an rvalue, binding to `A(A&&)`. -/
example :
    let A : QualType := .mk {} (.class_ ⟨3⟩)
    let constA : QualType := .mk CV.c (.class_ ⟨3⟩)
    let a1 := deduceForwardingRef A .lvalue
    let a1' := deduceForwardingRef A (callCategory (moveType (lref A)))
    forwardResultCategory a1 = .lvalue ∧
    refBinds (rref A) (forwardResultCategory a1) = false ∧
    refBinds (lref constA) (forwardResultCategory a1) = true ∧
    forwardResultCategory a1' = .xvalue ∧
    refBinds (rref A) (forwardResultCategory a1') = true := by decide

/-- [utility.syn], [forward]/12: the return type of `move_if_noexcept(T& x)`:
`conditional_t<!is_nothrow_move_constructible_v<T> &&
is_copy_constructible_v<T>, const T&, T&&>`. -/
def moveIfNoexceptType (Tr : Traits) (T : QualType) : QualType :=
  if !Tr.isNothrowMoveConstructible T && Tr.isCopyConstructible T then lref (addConst T)
  else rref T

/-- [utility.syn], [forward]/12: signature of `move_if_noexcept`; *Returns*
`std::move(x)` (converted to the return type). -/
def moveIfNoexceptSig (Tr : Traits) (T : QualType) : Signature where
  params := [lref T]
  ret := moveIfNoexceptType Tr T
  noexcept := true
  signalSafe := true

/-- [forward]/12: value category of the result of `move_if_noexcept`. -/
def moveIfNoexceptCategory (Tr : Traits) (T : QualType) : ValueCategory :=
  callCategory (moveIfNoexceptType Tr T)

/-- [forward]/12: the result is an lvalue (so that it is copied) exactly
when moving could throw and copying is possible (for object types). -/
theorem moveIfNoexcept_lvalue_iff (Tr : Traits) (T : QualType)
    (h : T.ty.isFunction = false) :
    moveIfNoexceptCategory Tr T = .lvalue ↔
      (Tr.isNothrowMoveConstructible T = false ∧ Tr.isCopyConstructible T = true) := by
  unfold moveIfNoexceptCategory moveIfNoexceptType
  split
  · next hc =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨fun _ => hc, fun _ => rfl⟩
  · next hc =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    show (if T.ty.isFunction = true then ValueCategory.lvalue else ValueCategory.xvalue)
      = ValueCategory.lvalue ↔ _
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h' => (nomatch h'), fun h' => absurd h' hc⟩

/-- [forward]/1: all functions specified in [forward] are signal-safe
([support.signal]). -/
theorem forward_family_signalSafe (Tr : Traits) (T U : QualType) (o : ForwardOverload) :
    (forwardSig T o).signalSafe = true ∧ (forwardLikeSig T U).signalSafe = true ∧
    (moveSig T).signalSafe = true ∧ (moveIfNoexceptSig Tr T).signalSafe = true := by
  cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## [utility.as.const] -/

/-- [utility.syn], [utility.as.const]/1: `template<class T> constexpr
add_const_t<T>& as_const(T& t) noexcept`. -/
def asConstSig (T : QualType) : Signature where
  params := [lref T]
  ret := addLvalueRef (addConst T)
  noexcept := true

/-- [utility.syn]: `template<class T> void as_const(const T&&) = delete`. -/
def asConstDeletedSig (T : QualType) : Signature where
  params := [rref (addConst T)]
  ret := voidTy
  noexcept := false
  constexpr := false
  deleted := true

/-- [utility.syn], [utility.as.const]: a call `as_const(e)`: an lvalue
selects the first overload; an rvalue can only bind to `const T&&`
(deduction of `T&` from an rvalue fails), which is deleted, so the program
is ill-formed. -/
def asConstCall (argCat : ValueCategory) : Conformance :=
  if argCat = .lvalue then .wellFormed else .illFormed

/-- [utility.as.const]/1 *Returns*: `t`. The result denotes the same object
(same value), as an lvalue of type `add_const_t<T>`. -/
def asConst {α : Type} (t : α) : α := t

/-- [utility.as.const]/1: the result is an lvalue. -/
theorem asConst_category (T : QualType) (h : isReferenceable (addConst T) = true)
    (hr : T.ty.isReference = false) : callCategory (asConstSig T).ret = .lvalue := by
  have hr' : (addConst T).ty.isReference = false := by
    unfold addConst; split
    · exact hr
    · simpa [QualType.addCV, QualType.ty] using hr
  simp only [asConstSig, addLvalueRef]
  cases hty : (addConst T).ty <;> simp_all [callCategory, lref, QualType.ty, CppType.isReference]

/-- [utility.as.const]/1: the referent type of the result is const for
object types. -/
example : (asConstSig stringTy).ret = lref constStringTy := rfl

/-! ## [declval] -/

/-- [utility.syn], [declval]/2: `template<class T> add_rvalue_reference_t<T>
declval() noexcept`. -/
def declvalSig (T : QualType) : Signature where
  params := []
  ret := addRvalueRef T
  noexcept := true
  constexpr := false

/-- A use of `declval<T>`: whether the use is an odr-use
([term.odr.use]; i.e. not in an unevaluated operand,
[term.unevaluated.operand]) and whether `T` is complete at that point. -/
structure DeclvalUse where
  T : QualType
  odrUsed : Bool
  complete : Bool

/-- [declval]/2 *Mandates*: this function is not odr-used. [declval]/3
*Remarks*: `T` may be an incomplete type, so completeness of `T` is not
required. -/
def DeclvalUse.conformance (u : DeclvalUse) : Conformance :=
  if u.odrUsed then .illFormed else .wellFormed

/-- [declval]/3: the conformance of a use does not depend on whether `T` is
complete. -/
theorem declval_incomplete_ok (u : DeclvalUse) :
    u.conformance = { u with complete := false }.conformance := rfl

/-- [declval]/1: the type and value category of the unevaluated expression
`declval<T>()`. -/
def declvalExpr (T : QualType) : QualType × ValueCategory :=
  (removeReference (addRvalueRef T), callCategory (addRvalueRef T))

/-- [declval]: `declval<int>()` is an xvalue of type `int`,
`declval<int&>()` an lvalue, and `declval<void>()` a prvalue of type
`void` (`void` is not referenceable). -/
example : declvalExpr intTy = (intTy, .xvalue) := rfl
example : declvalExpr (lref intTy) = (intTy, .lvalue) := rfl
example : declvalExpr voidTy = (voidTy, .prvalue) := rfl

/-- [declval]/4 (example): `template<class To, class From>
decltype(static_cast<To>(declval<From>())) convert(From&&);` participates
in overload resolution only if `From` can be explicitly converted to `To`.
`explicitlyConvertible From' To` stands for validity of
`static_cast<To>(e)` for an expression `e` of type and category
`declvalExpr From` ([expr.static.cast]); on failure deduction fails
([temp.deduct]) and the declaration is not a candidate. -/
def declvalConvertExample (explicitlyConvertible : QualType × ValueCategory → QualType → Bool)
    (To From : QualType) : TemplateSpec where
  constraints := explicitlyConvertible (declvalExpr From) To

end CppStd.Utilities.Part01
