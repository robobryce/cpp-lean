import CppStd.Utilities.Part07.Wrap

/-!
# The wrapper templates of [func.wrap]

The generic `Wrapper` of `CppStd.Utilities.Part07.Wrap` is instantiated here for
each template: the constraints and mandates of `move_only_function`
([func.wrap.move.ctor]), `copyable_function` ([func.wrap.copy.ctor]) and
`function_ref` ([func.wrap.ref.ctor], [func.wrap.ref.deduct]), and the
`noexcept` invocation of the `noexcept` specializations.
-/

namespace CppStd.Utilities.Part07

/-! ## `is-callable-from` -/

/-- The invocability trait required by `is-callable-from<VT>`: the
nothrow variant when `operator()` is `noexcept` ([func.wrap.move.ctor]/1,
[func.wrap.copy.ctor]/1). -/
def invocableTrait (T : Traits) (w : WrapperSig) : LType → Prop :=
  if w.noex then fun VT => T.isNothrowInvocableR VT w.signature = true
  else fun VT => T.isInvocableR VT w.signature = true

/-- `is-callable-from<VT>` ([func.wrap.move.ctor]/1, [func.wrap.copy.ctor]/1):
`VT cv ref` and `VT inv-quals` are (nothrow-)invocable with the call
signature. -/
def isCallableFrom' (T : Traits) (w : WrapperSig) (VT : LType) : Prop :=
  invocableTrait T w (LType.qualify w.cv w.ref VT) ∧
    invocableTrait T w (LType.qualify w.cv (some .lvalue) VT)

/-- `is-callable-from` implies plain invocability of `VT cv&`
([meta.unary.prop]: nothrow-invocable implies invocable). -/
theorem isCallableFrom'_imp (T : Traits) (w : WrapperSig) (VT : LType)
    (h : isCallableFrom' T w VT) : isCallableFrom T w VT := by
  cases hn : w.noex with
  | true =>
      simp only [isCallableFrom', invocableTrait, hn, ite_true] at h
      exact ⟨T.nothrow_invocable h.2, Or.inr (T.nothrow_invocable h.1)⟩
  | false =>
      simp only [isCallableFrom', invocableTrait, hn, ite_false, Bool.false_eq_true] at h
      exact ⟨h.2, Or.inr h.1⟩

/-! ## Constraints shared by the templates -/

/-- Constraints of `operator=(F&&)` ([func.wrap.func.con]/27,
[func.wrap.move.ctor]/26, [func.wrap.copy.ctor]/30): `is_invocable_r_v<R,
decay_t<F>&, ArgTypes...>` for `function`; `is-callable-from<FD>` for the
cv- and ref-qualified wrappers. -/
def Wrapper.assignFConstraints (T : Traits) (k : WrapperKind) (w : WrapperSig) (F : LType) : Prop :=
  if k = .function then
    T.isInvocableR (LType.qualify CV.c (some .lvalue) F.decay) w.signature = true
  else isCallableFrom' T w F.decay

/-- For `std::function`, `operator=(F&&)` is constrained by
`is_invocable_r_v<R, decay_t<F>&, ArgTypes...>` only ([func.wrap.func.con]/27). -/
theorem Wrapper.assignFConstraints_function (T : Traits) (R : LType) (args : List LType)
    (F : LType) :
    Wrapper.assignFConstraints T .function (stdFunctionSig R args) F ↔
      T.isInvocableR (LType.qualify CV.c (some .lvalue) F.decay) ⟨R, args⟩ = true := by
  simp [Wrapper.assignFConstraints, stdFunctionSig, WrapperSig.signature]

/-- For the cv- and ref-qualified wrappers, `operator=(F&&)` is constrained by
`is-callable-from<FD>` ([func.wrap.move.ctor]/26, [func.wrap.copy.ctor]/30),
which is the same condition as the `F&&` constructor's. -/
theorem Wrapper.assignFConstraints_moveOnly (T : Traits) (w : WrapperSig) (F : LType) :
    Wrapper.assignFConstraints T .moveOnlyFunction w F ↔ isCallableFrom' T w F.decay := by
    simp [Wrapper.assignFConstraints]

theorem Wrapper.assignFConstraints_copyable (T : Traits) (w : WrapperSig) (F : LType) :
    Wrapper.assignFConstraints T .copyableFunction w F ↔ isCallableFrom' T w F.decay := by
    simp [Wrapper.assignFConstraints]

/-- Constraints of the in-place constructors ([func.wrap.move.ctor]/12,
[func.wrap.copy.ctor]/14): `VT` is constructible from the arguments and
`is-callable-from<VT>`. -/
def Wrapper.inPlaceConstraints (T : Traits) (_k : WrapperKind) (w : WrapperSig) (Ty : LType)
    (ArgTypes : List LType) : Prop :=
  T.isConstructible Ty.decay ArgTypes = true ∧ isCallableFrom' T w Ty.decay

/-- Constraints of the `initializer_list` variant ([func.wrap.move.ctor]/18,
[func.wrap.copy.ctor]/20): `VT` is constructible from
`initializer_list<U>&, Args...`. -/
def Wrapper.inPlaceListConstraints (T : Traits) (_k : WrapperKind) (w : WrapperSig) (Ty U : LType)
    (ArgTypes : List LType) : Prop :=
  T.isConstructible Ty.decay (LType.lvalueRef (.array U (some 0)) :: ArgTypes) = true ∧
    isCallableFrom' T w Ty.decay

/-- [func.wrap.copy.ctor]/9,15: the additional mandate of the copyable
wrapper: `VT` is copy-constructible. -/
def CfInPlaceMandates (T : Traits) (Ty : LType) : Prop := T.isCopyConstructible Ty.decay = true

/-! ## [func.wrap.move.ctor] `move_only_function` -/

/-- The signature of `move_only_function<R(Args...) cv ref noexcept(noex)>`. -/
def mofSig (R : LType) (args : List LType) (cv : CV) (ref : RefQualifier) (noex : Bool) : WrapperSig :=
  ⟨R, args, cv, ref, noex⟩

/-- Constraints of `move_only_function(F&& f)` ([func.wrap.move.ctor]/5):
`remove_cvref_t<F>` is neither `move_only_function` nor
`in_place_type_t`, and `is-callable-from<VT>` holds for `VT = decay_t<F>`. -/
def MofCtorConstraints (T : Traits) (w : WrapperSig) (F : LType) : Prop :=
  F.removeCVRef ≠ WrapperKind.moveOnlyFunction.libraryType w ∧
    (∀ Ty, F.removeCVRef ≠ .inPlace Ty) ∧
    isCallableFrom' T w F.decay

/-- Mandates of the `F&&` constructor: `VT` is constructible from `F`. -/
def MofCtorMandates (T : Traits) (_w : WrapperSig) (F : LType) : Prop :=
  T.isConstructible F.decay [F] = true

/-- The postcondition of `move_only_function(F&& f)`: `!*this` if `f` is a
null pointer value or an empty `move_only_function`; otherwise the target
is `VT` initialized from `f` ([func.wrap.move.ctor]/6–7). -/
theorem mof_ctorF_post (S : Semantics) (w : WrapperSig) (f : S.Val)
    (hn : S.isNullPtrValue f = false)
    (he : S.isEmptyWrapper f = false ∨
      WrapperKind.moveOnlyFunction.emptyKinds (S.typeOf f).removeCVRef = false)
    {v : S.Val} (hi : S.initDecay f = .ok v) :
    Wrapper.ctorF S .moveOnlyFunction w f = .ok ⟨.moveOnlyFunction, w, some v⟩ :=
  Wrapper.ctorF_ok S .moveOnlyFunction w f hi hn he

/-- `operator=(F&&)` ([func.wrap.move.ctor]/8–9): as if by
`move_only_function(std::forward<F>(f)).swap(*this)`; hence assigning a null
pointer value leaves `!*this`. -/
theorem mof_assignF_null (S : Semantics) (f : S.Val) (g : Wrapper S)
    (h : S.isNullPtrValue f = true) {g' : Wrapper S} (ha : Wrapper.assignF S g f = .ok g') :
    g'.state.hasTarget = false := by
  rw [Wrapper.assignF_state S g f ha (Wrapper.ctorF_null S g.kind g.sig h)]
  exact Wrapper.default_hasTarget S _ _

/-- The `in_place_type_t<T>` constructors ([func.wrap.move.ctor]/11–14). -/
theorem mof_ctorInPlace_throws (S : Semantics) (_w : WrapperSig) (Ty : LType) (init : Result S.Val)
    {e : Exn} (h : Wrapper.ctorInPlace S .moveOnlyFunction w Ty init = .throws e) :
    init = .throws e :=
  Wrapper.ctorInPlace_throws S _ w Ty init h

theorem mof_invoke_nothrow (S : Semantics) (w : Wrapper S) (_hn : w.sig.noex = true)
    {v : S.Val} (hst : w.state = some v) (hnt : NothrowTarget S w.sig.R v) (args : List S.Val) :
    Wrapper.invokeNoex w args = S.invokeR w.sig.R v args :=
  Wrapper.invokeNoex_nothrow w hst hnt args

/-- [func.wrap.move.util]/2–3: `swap` and the hidden `friend` `swap`
interchange targets; `operator==(const move_only_function&, nullptr_t)`
is `!f`. -/
theorem mof_eqNullptr {S : Semantics} (w : Wrapper S) : Wrapper.eqNullptr w = !w.toBool := by
  simp only [Wrapper.eqNullptr]

/-- [func.wrap.copy.class]/2 (note): `copyable_function` can apply the
small-object optimization only to target types `T` with
`is_nothrow_move_constructible_v<T>`; such a target is `SmallObjectOptimizable`. -/
theorem cf_smallObject_only_nothrowMove (T : Traits) (Ty : LType)
    (h : SmallObjectOptimizable T Ty) : T.isNothrowMoveConstructible Ty = true := h

/-! ## [func.wrap.copy.ctor] `copyable_function` -/

/-- Constraints of `copyable_function(F&& f)` ([func.wrap.copy.ctor]/5):
`remove_cvref_t<F>` is neither `copyable_function` nor `in_place_type_t`, and
`is-callable-from<VT>` holds. -/
def CfCtorConstraints (T : Traits) (w : WrapperSig) (F : LType) : Prop :=
  F.removeCVRef ≠ WrapperKind.copyableFunction.libraryType w ∧
    (∀ Ty, F.removeCVRef ≠ .inPlace Ty) ∧
    isCallableFrom' T w F.decay

/-- Mandates of `copyable_function(F&& f)`: `VT` is copy-constructible and
constructible from `F` ([func.wrap.copy.ctor]/6). -/
def CfCtorMandates (T : Traits) (_w : WrapperSig) (F : LType) : Prop :=
  T.isCopyConstructible F.decay = true ∧ T.isConstructible F.decay [F] = true

/-- The postcondition of `copyable_function(F&& f)`: `!*this` if `f` is a
null pointer value or an empty `copyable_function`; otherwise the target is
`VT` initialized from `f` ([func.wrap.copy.ctor]/7–8). -/
theorem cf_ctorF_post (S : Semantics) (w : WrapperSig) (f : S.Val)
    (hn : S.isNullPtrValue f = false)
    (he : S.isEmptyWrapper f = false ∨
      WrapperKind.copyableFunction.emptyKinds (S.typeOf f).removeCVRef = false)
    {v : S.Val} (hi : S.initDecay f = .ok v) :
    Wrapper.ctorF S .copyableFunction w f = .ok ⟨.copyableFunction, w, some v⟩ :=
  Wrapper.ctorF_ok S .copyableFunction w f hi hn he

/-- `copyable_function` is copy-constructible and copy-assignable
([func.wrap.copy.ctor]/3, /14): the copy constructor yields a copy of the
state. -/
theorem cf_copy (S : Semantics) (w : Wrapper S) (hk : w.kind = .copyableFunction) :
    Wrapper.copy S w = (WrapperState.copyFrom S w.state).map (fun st => { w with state := st }) := by
  rw [Wrapper.copy_eq_owning S w (hk ▸ rfl) (hk ▸ rfl)]

/-- The copy constructor of `copyable_function` gives `!*this` if `!f`. -/
theorem cf_copy_empty (S : Semantics) (w : Wrapper S) (hk : w.kind = .copyableFunction)
    (h : w.state.hasTarget = false) : Wrapper.copy S w = .ok w :=
  Wrapper.copy_empty S w h (hk ▸ rfl)

/-- The `noexcept` specialization's `operator()` never throws when the
target is nothrow-invocable ([func.wrap.copy.inv]/3). -/
theorem cf_invoke_nothrow (S : Semantics) (w : Wrapper S) (_hn : w.sig.noex = true)
    {v : S.Val} (hst : w.state = some v) (hnt : NothrowTarget S w.sig.R v) (args : List S.Val) :
    Wrapper.invokeNoex w args = S.invokeR w.sig.R v args :=
  Wrapper.invokeNoex_nothrow w hst hnt args

/-! ## [func.wrap.ref] `function_ref` -/

/-- The stored representation of a `function_ref` ([func.wrap.ref.class]/1):
a `thunk-ptr` of type `R(*)(BoundEntityType, Args&&...) noexcept(noex)` and
a trivially copyable `bound-entity` that can hold a pointer to object or
function. -/
structure FunctionRefStorage (S : Semantics) where
  /-- The `bound-entity`: a pointer to object or function value. -/
  boundEntity : S.Val
  /-- The `thunk-ptr`'s signature `R(BoundEntityType, Args&&...) noexcept(noex)`. -/
  thunkSig : WrapperSig

/-- `is-invocable-using<T...>` ([func.wrap.ref.ctor]/1): `R(Args...)` is
(nothrow-)invocable with `T..., ArgTypes...`. -/
def isInvocableUsing (T : Traits) (w : WrapperSig) (Ts : List LType) : Prop :=
  (if w.noex then T.isNothrowInvocableR else T.isInvocableR) (.placeholder 0)
    ⟨w.R, Ts ++ w.args⟩ = true

/-- `R(&)(Args...) noexcept(noex)`: the function type used by
`is-convertible-from-specialization` ([func.wrap.ref.ctor]/3). -/
def lvalueFnType (R : LType) (args : List LType) (noex : Bool) : LType :=
  .fun ⟨R, args⟩ {} (some .lvalue) noex

/-- `is-convertible-from-specialization<F>` ([func.wrap.ref.ctor]/3): `F` is
a `function_ref<R(Args...) cv2 noexcept(noex2)>` specialization whose
function type converts to `R(&)(Args...) noexcept(noex)` and whose `int cv2&`
converts to `int cv&`. -/
def isConvertibleFromSpecialization (T : Traits) (w : WrapperSig) (F : LType) : Prop :=
  ∃ s cv noex, F.removeCVRef = .fref s cv noex ∧ s = ⟨w.R, w.args⟩ ∧
    T.isConvertible (lvalueFnType w.R w.args noex) (lvalueFnType w.R w.args w.noex) = true ∧
    T.isConvertible (LType.qualify cv (some .lvalue) (.fund .int))
      (LType.qualify w.cv (some .lvalue) (.fund .int)) = true

/-- A `function_ref` specialization with the same signature, `noexcept` and
cv-qualifier is convertible from. -/
theorem isConvertibleFromSpecialization_refl (T : Traits) (w : WrapperSig)
    (hconv : ∀ t : LType, T.isConvertible t t = true) :
    isConvertibleFromSpecialization T w (WrapperKind.functionRef.libraryType w) := by
  refine ⟨⟨w.R, w.args⟩, w.cv, w.noex, rfl, rfl, hconv _, hconv _⟩

/-- Constraints of `function_ref(F* f) noexcept` ([func.wrap.ref.ctor]/3):
`F` is a function type and `is-invocable-using<F>` holds. -/
def FrefPtrCtorConstraints (T : Traits) (w : WrapperSig) (F : LType) : Prop :=
  F.isFunction = true ∧ isInvocableUsing T w [F]

/-- [func.wrap.ref.ctor]/5 (precondition): `f` is not a null pointer. -/
def FrefPtrCtorExpects (S : Semantics) (f : S.Val) : Prop := S.isNullPtrValue f = false

/-- `function_ref(F* f) noexcept`: the `bound-entity` is initialized with
`f` and the thunk invokes `INVOKE<R>(f, call-args...)`
([func.wrap.ref.ctor]/6). -/
def frefFromPtr (S : Semantics) (w : WrapperSig) (f : S.Val) : Wrapper S :=
  ⟨.functionRef, w, some f⟩

/-- The call of a `function_ref` constructed from a function pointer invokes
that function. -/
theorem frefFromPtr_invoke (S : Semantics) (w : WrapperSig) (f : S.Val) (args : List S.Val) :
    Wrapper.invoke (frefFromPtr S w f) args = S.invokeR w.R f args :=
  Wrapper.invoke_some _ _ rfl args

/-- Constraints of `function_ref(F&& f) noexcept` ([func.wrap.ref.ctor]/6):
`remove_cvref_t<F>` is not `function_ref`, `T` is not a member pointer and
`is-invocable-using<cv T&>` holds. -/
def FrefCtorConstraints (T : Traits) (w : WrapperSig) (F : LType) : Prop :=
  F.removeCVRef ≠ WrapperKind.functionRef.libraryType w ∧
    F.removeReference.isMemberPointer = false ∧
    isInvocableUsing T w [LType.qualify w.cv (some .lvalue) F.removeReference]

/-- `function_ref(F&& f)`: the `bound-entity` is `addressof(f)` (or, for a
`function_ref` source, the source's `bound-entity`) and the call invokes
`INVOKE<R>(static_cast<cv T&>(f), call-args...)`
([func.wrap.ref.ctor]/9); the `noexcept` constructor never throws. -/
def frefFromLvalue (S : Semantics) (w : WrapperSig) (f : S.Val) : Wrapper S :=
  ⟨.functionRef, w, some (S.addressOf f)⟩

/-- The call of a `function_ref` constructed from an lvalue `f` invokes the
callable `f` denotes: the `bound-entity` is `addressof(f)` and the thunk
dereferences it. -/
theorem frefFromLvalue_invoke (S : Semantics) (w : WrapperSig) (f : S.Val) (args : List S.Val) :
    Wrapper.invoke (frefFromLvalue S w f) args = S.invokeR w.R (S.addressOf f) args := by
  exact Wrapper.invoke_some _ _ rfl args

/-- `function_ref` is a non-owning, trivially copyable wrapper
([func.wrap.ref.class]/2): its copy constructor and copy assignment refer
to the same `bound-entity` and `thunk-ptr`. -/
theorem fref_copy_same (S : Semantics) (w : Wrapper S) (hk : w.kind = .functionRef)
    {w' : Wrapper S} (h : Wrapper.copy S w = .ok w') : w'.state = w.state := by
  simp only [Wrapper.copy, hk, WrapperKind.copyable, WrapperKind.owns] at h
  cases h
  rfl

/-- Copy assignment of `function_ref` rebinds to the source's target
([func.wrap.ref.ctor]/9). -/
theorem fref_assignCopy_same (S : Semantics) (w f : Wrapper S) (hk : w.kind = .functionRef)
    {w' : Wrapper S} (h : Wrapper.assignCopy S w f = .ok w') : w'.state = f.state := by
  simp only [Wrapper.assignCopy, hk, WrapperKind.copyable, WrapperKind.owns] at h
  cases h
  rfl

/-- The destructor of `function_ref` destroys nothing: `function_ref` does
not own its target ([func.wrap.ref.general]/1). -/
theorem fref_destroyedTarget {S : Semantics} (w : Wrapper S) :
    Wrapper.destroyedTarget w = w.state := by
  simp only [Wrapper.destroyedTarget]
  cases w.state <;> rfl

/-! ## `function_ref` constructors from `constant_wrapper` -/

/-- [func.wrap.ref.ctor]/11: constraints of
`function_ref(constant_wrapper<c, F> f) noexcept`: `is-invocable-using<const F&>`. -/
def FrefConstWrapperConstraints (T : Traits) (w : WrapperSig) (F : LType) : Prop :=
  isInvocableUsing T w [LType.qualify CV.c (some .lvalue) F]

/-- [func.wrap.ref.ctor]/12 (mandates): if `F` is a pointer or pointer to
member type, `f.value != nullptr`. -/
def FrefConstWrapperMandates (S : Semantics) (F : LType) (value : S.Val) : Prop :=
  F.isPointer || F.isMemberPointer → S.isNullPtrValue value = false

/-- [func.wrap.ref.ctor]/13: the `bound-entity` is a pointer to an
unspecified object or a null pointer value and the thunk invokes
`INVOKE<R>(f.value, call-args...)`; the stored callable is `f.value`. -/
def frefFromConstWrapper (S : Semantics) (w : WrapperSig) (value : S.Val) : CallWrapper S :=
  { call := S.invokeR w.R value }

theorem frefFromConstWrapper_call (S : Semantics) (w : WrapperSig) (value : S.Val) (args : List S.Val) :
    (frefFromConstWrapper S w value).call args = S.invokeR w.R value args := rfl

/-- [func.wrap.ref.ctor]/15: constraints of
`function_ref(constant_wrapper<c, F>, T&& obj)`: `obj` is not an rvalue and
`is-invocable-using<const F&, cv T&>`. -/
def FrefConstWrapperObjConstraints (T : Traits) (w : WrapperSig) (F U : LType) : Prop :=
  (match U with | .ref .rvalue _ => false | _ => true) ∧
    isInvocableUsing T w [LType.qualify CV.c (some .lvalue) F, LType.qualify w.cv (some .lvalue) U.removeReference]

/-- [func.wrap.ref.ctor]/17: the `bound-entity` is `addressof(obj)` and the
thunk invokes `INVOKE<R>(f.value, obj, call-args...)`. -/
def frefFromConstWrapperObj (S : Semantics) (w : WrapperSig) (value obj : S.Val) : CallWrapper S :=
  { call := fun args => S.invokeR w.R value (obj :: args) }

theorem frefFromConstWrapperObj_call (S : Semantics) (w : WrapperSig) (value obj : S.Val) (args : List S.Val) :
    (frefFromConstWrapperObj S w value obj).call args = S.invokeR w.R value (obj :: args) := rfl

/-- [func.wrap.ref.ctor]/18: constraints of
`function_ref(constant_wrapper<c, F>, T* obj)`: `is-invocable-using<const F&, cv T*>`. -/
def FrefConstWrapperPtrConstraints (T : Traits) (w : WrapperSig) (F U : LType) : Prop :=
  isInvocableUsing T w [LType.qualify CV.c (some .lvalue) F, LType.qualify w.cv none (.ptr U)]

/-- [func.wrap.ref.ctor]/20 (precondition): if `F` is a pointer to member,
`obj` is not a null pointer. -/
def FrefConstWrapperPtrExpects (S : Semantics) (F : LType) (obj : S.Val) : Prop :=
  F.isMemberPointer → S.isNullPtrValue obj = false

/-- [func.wrap.ref.ctor]/21: the `bound-entity` is `obj` and the thunk invokes
`INVOKE<R>(f.value, obj, call-args...)`. -/
def frefFromConstWrapperPtr (S : Semantics) (w : WrapperSig) (value obj : S.Val) : CallWrapper S :=
  frefFromConstWrapperObj S w value obj

/-- [func.wrap.ref.ctor]/22 (constraints of the deleted
`template<class T> operator=(T)`): `T` is not a `function_ref` specialization,
not a pointer and not a `constant_wrapper`. -/
def FrefAssignDeleted (T : Traits) (w : WrapperSig) (Ty : LType) : Prop :=
  ¬ isConvertibleFromSpecialization T w Ty ∧ Ty.isPointer = false ∧
    ∀ c f, Ty.removeCVRef ≠ .constantWrapper c f

/-! ## [func.wrap.ref.deduct] Deduction guides -/

/-- `template<class F> function_ref(F*) -> function_ref<F>`
([func.wrap.ref.deduct]/1): the call signature is the function type `F`. -/
def FunctionRefDeduction.ptr (F : LType) : Option WrapperSig :=
  match F with
  | .fun s cv _ref noex => some ⟨s.ret, s.args, cv, none, noex⟩
  | _ => none

/-- The deduction from a pointer to function `F` yields the call signature of
`F`. -/
theorem FunctionRefDeduction.ptr_function (s : Sig LType) (cv : CV) (_ref : RefQualifier) (noex : Bool) :
    FunctionRefDeduction.ptr (.fun s cv ref noex) = some ⟨s.ret, s.args, cv, none, noex⟩ := rfl

/-- Deduction from a non-function pointer type fails (the guide does not
apply). -/
theorem FunctionRefDeduction.ptr_not_function (t : LType) (h : ∀ s cv ref noex, t ≠ .fun s cv ref noex) :
    FunctionRefDeduction.ptr t = none := by
  cases t with
  | «fun» s cv ref noex => exact absurd rfl (h s cv ref noex)
  | _ => rfl

/-- `template<auto c, class F0> function_ref(constant_wrapper<c, F0>) ->
function_ref<F>` with `F = remove_pointer_t<F0>` ([func.wrap.ref.deduct]/3–5). -/
def FunctionRefDeduction.constantWrapper (F0 : LType) : Option WrapperSig :=
  match F0.removePointer? with
  | some F => FunctionRefDeduction.ptr F
  | none => none

/-- The deduction applies exactly when `F0` is a pointer to a function type
([func.wrap.ref.deduct]/4). -/
theorem FunctionRefDeduction.constantWrapper_iff (F0 : LType) :
    (FunctionRefDeduction.constantWrapper F0).isSome ↔ ∃ s cv ref noex, F0 = .ptr (.fun s cv ref noex) := by
  cases F0
  case ptr F =>
      cases F
      case «fun» s cv ref noex =>
          refine ⟨fun _ => ⟨_, _, _, _, rfl⟩, ?_⟩
          rintro ⟨_, _, _, _, h⟩
          cases h
          rfl
      all_goals
          refine ⟨fun h => Bool.noConfusion h, ?_⟩
          rintro ⟨_, _, _, _, h⟩
          cases h
  all_goals
      refine ⟨fun h => Bool.noConfusion h, ?_⟩
      rintro ⟨_, _, _, _, h⟩
      cases h

/-- `template<auto c, class F, class T> function_ref(constant_wrapper<c, F>, T&&)
-> function_ref<see below>` ([func.wrap.ref.deduct]/6–7): `F` is a pointer to
member function `R(G::*)(A...) cv & noexcept(E)`, a pointer to data member
`M G::*` (with `R = invoke_result_t<F, T&>`, no arguments, `E = true`) or a
pointer to function `R(*)(G, A...) noexcept(E)`; the deduced type is
`function_ref<R(A...) noexcept(E)>`. -/
def FunctionRefDeduction.constWrapperObj (invokeResult : LType → List LType → LType)
    (F U : LType) : Option WrapperSig :=
  match F with
  | .ptr (.memptr _ (.fun ⟨R, A⟩ _cv _ref noex)) => some ⟨R, A, ({} : CV), none, noex⟩
  | .memptr _ (.fun ⟨R, A⟩ _cv _ref noex) => some ⟨R, A, ({} : CV), none, noex⟩
  | .ptr (.fun ⟨R, _G :: A⟩ _cv _ref noex) => some ⟨R, A, ({} : CV), none, noex⟩
  | .memptr _ _M =>
      some ⟨invokeResult F [LType.lvalueRef U], [], ({} : CV), none, true⟩
  | _ => none

/-- Deduction from a pointer to member function yields `R(A...) noexcept(E)`
without cv- or ref-qualifiers. -/
theorem FunctionRefDeduction.constWrapperObj_memfn (G R : LType) (A : List LType) (cv : CV)
    (ref : RefQualifier) (noex : Bool) (U : LType) (ir : LType → List LType → LType) :
    FunctionRefDeduction.constWrapperObj ir (.ptr (.memptr G (.fun ⟨R, A⟩ cv ref noex))) U =
      some ⟨R, A, ({} : CV), none, noex⟩ := rfl

/-- Deduction from a pointer to function `R(*)(G, A...) noexcept(E)` drops
the first parameter `G`. -/
theorem FunctionRefDeduction.constWrapperObj_fn (G R : LType) (A : List LType) (cv : CV)
    (ref : RefQualifier) (noex : Bool) (U : LType) (ir : LType → List LType → LType) :
    FunctionRefDeduction.constWrapperObj ir (.ptr (.fun ⟨R, G :: A⟩ cv ref noex)) U =
      some ⟨R, A, ({} : CV), none, noex⟩ := rfl

end CppStd.Utilities.Part07
