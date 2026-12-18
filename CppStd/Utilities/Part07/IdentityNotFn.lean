import CppStd.Utilities.Part07.Common
import CppStd.Utilities.Part07.LogicalBitwise

/-!
# [func.identity], [func.not.fn], [func.bind.partial]

Call wrappers are observed through their call operation: a *call pattern*
([func.require]/6) defines the semantics of invoking a perfect forwarding call
wrapper, so a wrapper is modelled as its invocation function on a list of
argument values, together with the state entities ([func.def]/8) that the
pattern refers to.
-/

namespace CppStd.Utilities.Part07

/-! ## Call wrappers -/

/-- A call wrapper ([func.def]/5–8) as observed through its call operation:
`call args` is the result of a postfix call on the wrapper with the argument
values `args`; a `throws` result is an exception escaping the call. -/
structure CallWrapper (S : Semantics) where
  /-- The call pattern of the wrapper, evaluated on the arguments. -/
  call : List S.Val → Result S.Val

/-- Two call wrappers with the same call pattern are indistinguishable. -/
theorem CallWrapper.ext' {S : Semantics} (g h : CallWrapper S)
    (hc : ∀ args, g.call args = h.call args) : g = h := by
  cases g; cases h; simp only [CallWrapper.mk.injEq]; exact funext hc

/-- `std::forward<T>(t)` as a call-pattern ingredient ([utility.forward]):
the value is unchanged; it is an lvalue if `T` is an lvalue reference and an
xvalue otherwise. -/
def forwardCategory : LType → ValueCategory
  | .ref .lvalue _ => .lvalue
  | _ => .xvalue

theorem forwardCategory_lvalueRef (U : LType) : forwardCategory (LType.mkRef .lvalue U) = .lvalue := rfl
theorem forwardCategory_rvalueRef (U : LType) : forwardCategory (LType.mkRef .rvalue U) = .xvalue := rfl
theorem forwardCategory_notRef (U : LType) (h : ∀ k v, U ≠ LType.ref k v) : forwardCategory U = .xvalue := by
  cases U with
  | ref k t => exact absurd rfl (h k t)
  | _ => rfl

/-! ## [func.identity] Class `identity` -/

/-- `identity::operator()(T&& t)` is equivalent to `return std::forward<T>(t);`
([func.identity]/1): the value is returned unchanged. -/
def identity_apply {α : Type} (t : α) : α := t

/-- `identity` is a template with a `constexpr` `noexcept` call operator and
the member type `is_transparent` ([func.identity]). `identity` as a call
wrapper: nothing is thrown, the argument is returned. -/
def identity_wrapper (S : Semantics) [Inhabited S.Val] : CallWrapper S where
  call args := match args with
    | [t] => .ok t
    | _ => .ok default

instance (S : Semantics) [Inhabited S.Val] : Inhabited (CallWrapper S) := ⟨identity_wrapper S⟩

theorem identity_wrapper_call (S : Semantics) [Inhabited S.Val] (t : S.Val) :
    (identity_wrapper S).call [t] = .ok t := rfl

/-- `identity::operator()` is `noexcept` ([func.identity]). -/
theorem identity_wrapper_nothrow (S : Semantics) [Inhabited S.Val] (args : List S.Val) :
    ((identity_wrapper S).call args).isOk = true := by
  cases args with
  | nil => rfl
  | cons t rest => cases rest <;> rfl

/-- `identity` preserves the value category of its argument: an lvalue
argument (deduced `T = U&`) is returned as an lvalue, an rvalue argument
(`T = U`) as an xvalue ([func.identity]/1, [utility.forward]). -/
example (U : LType) : forwardCategory (LType.mkRef .lvalue U) = .lvalue := rfl
example (U : LType) : forwardCategory (LType.mkRef .rvalue U) = .xvalue := rfl
example : forwardCategory (LType.fund .int) = .xvalue := rfl

/-! ## [func.not.fn] Function template `not_fn` -/

/-- Mandates of `not_fn(F&& f)` ([func.not.fn]/3):
`is_constructible_v<FD, F> && is_move_constructible_v<FD>` where
`FD = decay_t<F>`. -/
def NotFnMandates (T : Traits) (F : LType) : Prop :=
  T.isConstructible F.decay [F] = true ∧ T.isMoveConstructible F.decay = true

/-- Preconditions of `not_fn(F&& f)` ([func.not.fn]/4): `FD` meets the
\oldconcept{MoveConstructible} requirements, modelled as
`is_move_constructible_v<FD>`. -/
def NotFnExpects (T : Traits) (F : LType) : Prop := T.isMoveConstructible F.decay = true

/-- State of the wrapper returned by `not_fn(F&& f)`: the target object `fd`
of type `FD` direct-non-list-initialized with `std::forward<F>(f)`
([func.not.fn]/2). -/
structure NotFnState (S : Semantics) where
  /-- The target object `fd`. -/
  fd : S.Val

/-- The `bool` values of a program: the contextual conversion to `bool`
([conv.bool]) of a value and the value of type `bool` denoted by a Lean `Bool`. -/
structure BoolOps (S : Semantics) where
  /-- `static_cast<bool>(v)`. -/
  toBool : S.Val → Bool
  /-- The `bool` value `b`. -/
  ofBool : Bool → S.Val
  /-- Converting a `bool` value to `bool` is the identity. -/
  toBool_ofBool (b : Bool) : toBool (ofBool b) = b

/-- Construction of `not_fn`'s state entity: `fd` is initialized from `f`;
any exception of that initialization propagates ([func.not.fn]/6). -/
def notFnInit (S : Semantics) (f : S.Val) : Result (NotFnState S) :=
  (S.initDecay f).map NotFnState.mk

theorem notFnInit_throws (S : Semantics) (f : S.Val) (e : Exn) :
    notFnInit S f = .throws e ↔ S.initDecay f = .throws e := by
  unfold notFnInit
  cases h : S.initDecay f <;> simp [Result.map_ok, Result.map_throws]

/-- The call pattern of the wrapper: `!invoke(fd, call_args...)`
([func.not.fn]/5): the Boolean negation of the contextual conversion of the
target's result. -/
def notFnCall (S : Semantics) (ops : BoolOps S) (g : NotFnState S) (args : List S.Val) :
    Result S.Val :=
  (S.invoke g.fd args).map (fun v => ops.ofBool (!ops.toBool v))

/-- The wrapper returned by `not_fn(F&& f)` ([func.not.fn]/5): a perfect
forwarding call wrapper with call pattern `!invoke(fd, call_args...)`. -/
def notFn (S : Semantics) (ops : BoolOps S) (f : S.Val) : Result (CallWrapper S) :=
  (notFnInit S f).map fun g => { call := notFnCall S ops g }

/-- The second overload `template<auto f> constexpr unspecified not_fn() noexcept`
([func.not.fn]/7–10): the target is a copy of `cw<f>` and the call pattern is
`!invoke(f, call_args...)`. -/
def notFnConst (S : Semantics) (ops : BoolOps S) (f : S.Val) : CallWrapper S where
  call args := notFnCall S ops ⟨f⟩ args

/-- Mandates of the `not_fn()` overload ([func.not.fn]/9): if `F` (the type
of `f`) is a pointer or pointer to member, `f != nullptr`. -/
def NotFnConstMandates (S : Semantics) (f : S.Val) : Prop :=
  ((S.typeOf f).isPointer || (S.typeOf f).isMemberPointer) → S.isNullPtrValue f = false

/-- `not_fn()` is `noexcept`: the call itself never throws; any exception
comes from `invoke(f, call_args...)`. -/
theorem notFnConst_throws (S : Semantics) (ops : BoolOps S) (f : S.Val) (args : List S.Val)
    (e : Exn) (h : (notFnConst S ops f).call args = .throws e) : S.invoke f args = .throws e :=
  (Result.map_eq_throws_iff _ _ e).mp h

theorem notFnConst_ok (S : Semantics) (ops : BoolOps S) (f : S.Val) (args : List S.Val)
    {v : S.Val} (h : S.invoke f args = .ok v) :
    (notFnConst S ops f).call args = .ok (ops.ofBool (!ops.toBool v)) := by
  show Result.map _ (S.invoke f args) = _
  rw [h, Result.map_ok]

/-- Every exception of a call to the wrapper is an exception of the
underlying `INVOKE(fd, call_args...)`; nothing else can throw. -/
theorem notFn_call_throws (S : Semantics) (ops : BoolOps S) (f : S.Val) {g : CallWrapper S}
    (hg : notFn S ops f = .ok g) (args : List S.Val) {e : Exn}
    (h : g.call args = .throws e) :
    ∃ fd, S.initDecay f = .ok fd ∧ S.invoke fd args = .throws e := by
  obtain ⟨st, h₁, h₂⟩ := (Result.map_eq_ok_iff _ _ _).mp hg
  obtain ⟨fd, h₃, h₄⟩ := (Result.map_eq_ok_iff _ _ _).mp h₁
  cases h₄; cases h₂
  simp only [notFnCall] at h
  exact ⟨fd, h₃, (Result.map_eq_throws_iff _ _ e).mp h⟩

/-- The result of calling the wrapper is the negation of the `bool` conversion
of the target's result ([func.not.fn]/5). -/
theorem notFn_call_not (S : Semantics) (ops : BoolOps S) (f : S.Val) {g : CallWrapper S}
    (hg : notFn S ops f = .ok g) (args : List S.Val) {r : S.Val}
    (hc : g.call args = .ok r) :
    ∃ fd v, S.initDecay f = .ok fd ∧ S.invoke fd args = .ok v ∧
      ops.toBool r = !ops.toBool v := by
  obtain ⟨st, h₁, h₂⟩ := (Result.map_eq_ok_iff _ _ _).mp hg
  obtain ⟨fd, h₃, h₄⟩ := (Result.map_eq_ok_iff _ _ _).mp h₁
  cases h₄; cases h₂
  simp only [notFnCall] at hc
  obtain ⟨v, h₅, h₆⟩ := (Result.map_eq_ok_iff _ _ _).mp hc
  cases h₆
  exact ⟨fd, v, h₃, h₅, ops.toBool_ofBool _⟩

/-- `not_fn` of `not_fn` is (observationally) the identity on results:
`!!x` converts to `bool` twice ([expr.unary.op]). -/
theorem notFn_notFn (b : Bool) : (!(!b)) = b := by cases b <;> rfl

/-! ## [func.bind.partial] Function templates `bind_front` and `bind_back` -/

/-- Mandates of `bind_front`/`bind_back` ([func.bind.partial]/3):
`is_constructible_v<FD, F> && is_move_constructible_v<FD>` and, for every
bound argument type `TD = decay_t<Args>`, `is_constructible_v<TD, Args> &&
is_move_constructible_v<TD>`. -/
def BindMandates (T : Traits) (F : LType) (Args : List LType) : Prop :=
  T.isConstructible F.decay [F] = true ∧ T.isMoveConstructible F.decay = true ∧
    ∀ a ∈ Args, T.isConstructible a.decay [a] = true ∧ T.isMoveConstructible a.decay = true

/-- Preconditions of `bind_front`/`bind_back` ([func.bind.partial]/4): `FD`
meets the \oldconcept{MoveConstructible} requirements and so does every bound
argument type that is an object type. -/
def BindExpects (T : Traits) (F : LType) (Args : List LType) : Prop :=
  T.isMoveConstructible F.decay = true ∧
    ∀ a ∈ Args, a.decay.isObjectType → T.isMoveConstructible a.decay = true

/-- State of the wrapper returned by `bind_front`/`bind_back`: the target
object `fd` of type `FD` and the bound argument entities `bound_args` of
types `BoundArgs = decay_t<Args>` ([func.bind.partial]/2). -/
structure BindState (S : Semantics) where
  /-- The target object `fd`. -/
  fd : S.Val
  /-- The bound argument entities `bound_args`. -/
  bound : List S.Val

/-- Whether the bound arguments are placed before (`bind_front`) or after
(`bind_back`) the call arguments ([func.bind.partial]/5). -/
inductive Binding where
  /-- `bind_front`: `invoke(fd, bound_args..., call_args...)`. -/
  | front
  /-- `bind_back`: `invoke(fd, call_args..., bound_args...)`. -/
  | back
  deriving DecidableEq, Repr, Inhabited

/-- The argument list delivered to the target: bound arguments first or last. -/
def Binding.arguments {S : Semantics} : Binding → List S.Val → List S.Val → List S.Val
  | .front, bound, call => bound ++ call
  | .back, bound, call => call ++ bound

theorem Binding.arguments_front_empty {S : Semantics} (b : Binding) (call : List S.Val) :
    b.arguments [] call = call := by cases b <;> simp [Binding.arguments]

theorem Binding.arguments_back_empty {S : Semantics} (b : Binding) (bound : List S.Val) :
    b.arguments bound [] = bound := by cases b <;> simp [Binding.arguments]

/-- `bind_front(f, a)(x...)` delivers `a` before `x...`; `bind_back(f, a)(x...)`
delivers it after. -/
theorem Binding.front_arguments_cons {S : Semantics} (a x : S.Val) :
    Binding.front.arguments (S := S) [a] [x] = [a, x] := rfl

theorem Binding.back_arguments_cons {S : Semantics} (a x : S.Val) :
    Binding.back.arguments (S := S) [a] [x] = [x, a] := rfl

/-- The call pattern of `bind_front`/`bind_back` ([func.bind.partial]/5). -/
def bindCall (S : Semantics) (b : Binding) (g : BindState S) (args : List S.Val) : Result S.Val :=
  S.invoke g.fd (b.arguments g.bound args)

/-- Direct-non-list-initialization of each bound argument entity from its
argument ([func.bind.partial]/2). -/
def initAll (S : Semantics) : List S.Val → Result (List S.Val)
  | [] => .ok []
  | a :: rest => (S.initDecay a).seq (fun v => (initAll S rest).map (fun vs => v :: vs))

theorem initAll_nil (S : Semantics) : initAll S [] = .ok [] := rfl

theorem initAll_cons (S : Semantics) (a : S.Val) (rest : List S.Val) :
    initAll S (a :: rest) = (S.initDecay a).seq (fun v => (initAll S rest).map (fun vs => v :: vs)) := rfl

theorem initAll_throws (S : Semantics) (l : List S.Val) {e : Exn}
    (h : initAll S l = .throws e) : ∃ a ∈ l, S.initDecay a = .throws e := by
  induction l with
  | nil => simp [initAll] at h
  | cons a rest ih =>
      rw [initAll_cons] at h
      rcases Result.seq_throws h with h₁ | ⟨v, h₁, h₂⟩
      · exact ⟨a, List.mem_cons_self, h₁⟩
      · obtain ⟨b, hb, hb'⟩ := ih ((Result.map_eq_throws_iff _ _ e).mp h₂)
        exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

theorem initAll_length (S : Semantics) (l : List S.Val) {vs : List S.Val}
    (h : initAll S l = .ok vs) : vs.length = l.length := by
  induction l generalizing vs with
  | nil => simp [initAll] at h; subst h; rfl
  | cons a rest ih =>
      rw [initAll_cons] at h
      obtain ⟨v, h₁, h₂⟩ := (Result.seq_ok_iff).mp h
      obtain ⟨vs', h₃, h₄⟩ := (Result.map_eq_ok_iff _ _ _).mp h₂
      cases h₄
      simp only [List.length_cons]
      rw [ih h₃]

/-- Construction of the state entities: `fd` from `f`, each bound argument
from the corresponding `args`; any exception of these initializations
propagates ([func.bind.partial]/6). -/
def bindInit (S : Semantics) (f : S.Val) (args : List S.Val) : Result (BindState S) :=
  (S.initDecay f).seq (fun fd => (initAll S args).map (fun bound => ⟨fd, bound⟩))

theorem bindInit_ok_iff (S : Semantics) (f : S.Val) (args : List S.Val) {g : BindState S} :
    bindInit S f args = .ok g ↔ (S.initDecay f = .ok g.fd ∧ initAll S args = .ok g.bound) := by
  constructor
  · intro h
    obtain ⟨fd, h₁, h₂⟩ := (Result.seq_ok_iff).mp h
    obtain ⟨bound, h₃, h₄⟩ := (Result.map_eq_ok_iff _ _ _).mp h₂
    cases h₄
    exact ⟨h₁, h₃⟩
  · rintro ⟨h₁, h₂⟩
    show (S.initDecay f).seq _ = .ok g
    exact (Result.seq_ok_iff).mpr ⟨g.fd, h₁,
      (Result.map_eq_ok_iff _ _ _).mpr ⟨g.bound, h₂, rfl⟩⟩

theorem bindInit_empty (S : Semantics) (f : S.Val) :
    bindInit S f [] = (S.initDecay f).map (fun fd => ⟨fd, []⟩) := by
  cases h : S.initDecay f <;> rw [bindInit, h] <;> rfl

/-- Any exception thrown by `bind_front`/`bind_back` comes from the
initialization of one of the state entities. -/
theorem bindInit_throws (S : Semantics) (f : S.Val) (args : List S.Val) {e : Exn}
    (h : bindInit S f args = .throws e) :
    S.initDecay f = .throws e ∨ ∃ a ∈ args, S.initDecay a = .throws e := by
  rcases Result.seq_throws h with h₁ | ⟨fd, h₁, h₂⟩
  · exact Or.inl h₁
  · exact Or.inr (initAll_throws S args ((Result.map_eq_throws_iff _ _ e).mp h₂))

/-- `bind_front`/`bind_back` ([func.bind.partial]/1): a perfect forwarding
call wrapper whose call pattern is `invoke(fd, bound_args..., call_args...)`
or `invoke(fd, call_args..., bound_args...)`. -/
def bindPartial (S : Semantics) (b : Binding) (f : S.Val) (args : List S.Val) :
    Result (CallWrapper S) :=
  (bindInit S f args).map fun g => { call := bindCall S b g }

theorem bindPartial_call (S : Semantics) (b : Binding) (f : S.Val) (args : List S.Val)
    {g : CallWrapper S} (hg : bindPartial S b f args = .ok g) (call : List S.Val) :
    ∃ fd bound, g.call call = S.invoke fd (b.arguments bound call) := by
  obtain ⟨st, _, h⟩ := (Result.map_eq_ok_iff _ _ _).mp hg
  cases h
  exact ⟨st.fd, st.bound, rfl⟩

/-- The state of a successfully constructed wrapper has the target and one
bound entity per argument. -/
theorem bindInit_length (S : Semantics) (f : S.Val) (args : List S.Val) {g : BindState S}
    (h : bindInit S f args = .ok g) : g.bound.length = args.length :=
  initAll_length S args (bindInit_ok_iff S f args |>.mp h).2

/-- With no bound arguments, `bind_front` and `bind_back` are the same perfect
forwarding call wrapper: `invoke(fd, call_args...)`. -/
theorem bindPartial_empty (S : Semantics) (f : S.Val) (b₁ b₂ : Binding)
    {g₁ g₂ : CallWrapper S} (h₁ : bindPartial S b₁ f [] = .ok g₁)
    (h₂ : bindPartial S b₂ f [] = .ok g₂) : g₁ = g₂ := by
  apply CallWrapper.ext'
  intro call
  obtain ⟨st₁, hi₁, hc₁⟩ := (Result.map_eq_ok_iff _ _ _).mp h₁
  obtain ⟨st₂, hi₂, hc₂⟩ := (Result.map_eq_ok_iff _ _ _).mp h₂
  cases hc₁; cases hc₂
  have e₁ : st₁.bound = [] := List.nil_of_length_zero (bindInit_length S f [] hi₁)
  have e₂ : st₂.bound = [] := List.nil_of_length_zero (bindInit_length S f [] hi₂)
  have fdeq : st₂.fd = st₁.fd :=
    Result.ok.inj ((bindInit_ok_iff S f [] |>.mp hi₂).1.symm.trans (bindInit_ok_iff S f [] |>.mp hi₁).1)
  simp only [bindCall, e₁, e₂, Binding.arguments_front_empty]
  rw [fdeq]

/-- Any exception of a call is an exception of `invoke` on the target. -/
theorem bindPartial_call_throws (S : Semantics) (b : Binding) (f : S.Val) (args : List S.Val)
    {g : CallWrapper S} (hg : bindPartial S b f args = .ok g) (call : List S.Val)
    {e : Exn} (h : g.call call = .throws e) :
    ∃ fd bound, S.invoke fd (b.arguments bound call) = .throws e := by
  obtain ⟨fd, bound, e'⟩ := bindPartial_call S b f args hg call
  exact ⟨fd, bound, e' ▸ h⟩

/-- The overload `template<auto f, class... Args> bind_front(Args&&... args)`
([func.bind.partial]/8–10): the target is a copy of `cw<f>` and the call
pattern is `invoke(f, bound_args..., call_args...)`. -/
def bindPartialConst (S : Semantics) (b : Binding) (f : S.Val) (args : List S.Val) :
    Result (CallWrapper S) :=
  (bindInit S f args).map fun g => { call := bindCall S b { g with fd := f } }

/-- Mandates of the `auto f` overload ([func.bind.partial]/9): the bound
arguments are constructible and move-constructible, and `f != nullptr` if
`F` is a pointer or pointer to member. -/
def BindConstMandates (T : Traits) (S : Semantics) (f : S.Val) (Args : List LType) : Prop :=
  (∀ a ∈ Args, T.isConstructible a.decay [a] = true ∧ T.isMoveConstructible a.decay = true) ∧
    ((S.typeOf f).isPointer || (S.typeOf f).isMemberPointer → S.isNullPtrValue f = false)

/-- [func.bind.partial]/6: `bind_front`/`bind_back` throw exactly when the
initialization of a state entity throws. -/
theorem bindPartial_throws (S : Semantics) (b : Binding) (f : S.Val) (args : List S.Val)
    {e : Exn} (h : bindPartial S b f args = .throws e) : bindInit S f args = .throws e :=
  (Result.map_eq_throws_iff _ _ e).mp h

/-- [func.bind.partial]/5: the result is a call wrapper whose call pattern is
`invoke(fd, bound_args..., call_args...)` / `invoke(fd, call_args..., bound_args...)`. -/
theorem bindPartial_ok_iff (S : Semantics) (b : Binding) (f : S.Val) (args : List S.Val)
    {g : CallWrapper S} :
    bindPartial S b f args = .ok g ↔
      ∃ st, bindInit S f args = .ok st ∧ ∀ call, g.call call = S.invoke st.fd (b.arguments st.bound call) := by
  constructor
  · intro h
    obtain ⟨st, h₁, h₂⟩ := (Result.map_eq_ok_iff _ _ _).mp h
    cases h₂
    exact ⟨st, h₁, fun _ => rfl⟩
  · rintro ⟨st, h₁, h₂⟩
    refine (Result.map_eq_ok_iff _ _ _).mpr ⟨st, h₁, ?_⟩
    apply CallWrapper.ext'
    intro call
    exact (h₂ call).symm

/-- [func.bind.partial]/9: the `auto f` overload's precondition: each bound
argument type meets the \oldconcept{MoveConstructible} requirements. -/
def BindConstExpects (T : Traits) (Args : List LType) : Prop :=
  ∀ Ti ∈ Args, T.isMoveConstructible Ti.decay = true

/-- [func.bind.partial]/10: construction of the `auto f` overload throws
only through the initialization of the state entities. -/
theorem bindPartialConst_throws (S : Semantics) (b : Binding) (f : S.Val) (args : List S.Val)
    {e : Exn} (h : bindPartialConst S b f args = .throws e) : bindInit S f args = .throws e :=
  (Result.map_eq_throws_iff _ _ e).mp h

/-- [func.bind.partial]/10: the `auto f` wrapper is a perfect forwarding call
wrapper: with no bound arguments its call is `invoke(f, call...)` for both
`bind_front` and `bind_back`. -/
theorem bindPartialConst_empty (S : Semantics) (f : S.Val) (b₁ b₂ : Binding)
    {g₁ g₂ : CallWrapper S} (h₁ : bindPartialConst S b₁ f [] = .ok g₁)
    (h₂ : bindPartialConst S b₂ f [] = .ok g₂) : g₁ = g₂ := by
  apply CallWrapper.ext'
  intro call
  obtain ⟨st₁, hi₁, hc₁⟩ := (Result.map_eq_ok_iff _ _ _).mp h₁
  obtain ⟨st₂, hi₂, hc₂⟩ := (Result.map_eq_ok_iff _ _ _).mp h₂
  cases hc₁; cases hc₂
  have e₁ : st₁.bound = [] := List.nil_of_length_zero (bindInit_length S f [] hi₁)
  have e₂ : st₂.bound = [] := List.nil_of_length_zero (bindInit_length S f [] hi₂)
  simp only [bindCall, e₁, e₂, Binding.arguments_front_empty]

/-- The `auto f` overload calls `invoke(f, ...)` directly. -/
theorem bindPartialConst_call (S : Semantics) (b : Binding) (f : S.Val) (args : List S.Val)
    {g : CallWrapper S} (hg : bindPartialConst S b f args = .ok g) (call : List S.Val) :
    ∃ bound, g.call call = S.invoke f (b.arguments bound call) := by
  obtain ⟨st, _, h⟩ := (Result.map_eq_ok_iff _ _ _).mp hg
  cases h
  exact ⟨st.bound, rfl⟩

end CppStd.Utilities.Part07
