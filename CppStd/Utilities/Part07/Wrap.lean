import CppStd.Utilities.Part07.Common
import CppStd.Utilities.Part07.IdentityNotFn

/-!
# [func.wrap]: polymorphic function wrappers

A call wrapper ([func.def]/5) is a copy-constructible, copy-assignable object
whose call pattern ([func.def]/2]) is `INVOKE(f, t_1, ..., t_n)` with `f`
the target and `t_i` the stored bound arguments. All four wrapper templates
of [func.wrap] are modelled by one `Wrapper` type parameterized by a
`WrapperKind`: the wrapper stores a target (a `StateEntity`) or is empty;
copying, moving, swapping, assigning `nullptr`, invoking and target access
are the operations the subclauses specify. Where the templates differ, the
kind records the difference: which library wrapper types count as empty in
the `F&&` constructor, whether the target is copyable, and whether the
wrapper owns its target.
-/

namespace CppStd.Utilities.Part07

/-! ## [func.wrap.general] -/

/-- The call signature `R(ArgTypes...) cv ref noexcept(noex)` shared by the
wrapper templates; for `std::function` the `cv`, `ref` and `noex` parts are
fixed to `const`, empty and `false` ([func.wrap.func]/1). -/
structure WrapperSig where
  /-- Return type `R`. -/
  R : LType
  /-- Argument types. -/
  args : List LType
  /-- cv-qualifier of `operator()` (empty or `const`). -/
  cv : CV
  /-- Ref-qualifier of `operator()` (empty, `&` or `&&`). -/
  ref : RefQualifier
  /-- Whether `operator()` is `noexcept`. -/
  noex : Bool
  deriving Repr

/-- The `Signature` `R(ArgTypes...)` of a call signature. -/
def WrapperSig.signature (w : WrapperSig) : Signature := ⟨w.R, w.args⟩

/-- [func.wrap.move.general]/2, [func.wrap.copy.general]/2]: `inv-quals` is
`cv&` if `ref` is empty, otherwise `cv ref`. -/
def WrapperSig.invQuals (w : WrapperSig) : CV × RefQualifier :=
  (w.cv, match w.ref with | none => some .lvalue | r => r)

/-- [func.wrap.func.general]/1: `function<R(ArgTypes...)>` has call
signature `R(ArgTypes...) const`. -/
def stdFunctionSig (R : LType) (args : List LType) : WrapperSig :=
  { R, args, cv := CV.c, ref := none, noex := false }

/-- The library wrapper templates of [func.wrap]. -/
inductive WrapperKind where
  /-- `std::function` ([func.wrap.func]). -/
  | function
  /-- `std::move_only_function` ([func.wrap.move]). -/
  | moveOnlyFunction
  /-- `std::copyable_function` ([func.wrap.copy]). -/
  | copyableFunction
  /-- `std::function_ref` ([func.wrap.ref]). -/
  | functionRef
  deriving Repr, DecidableEq

/-- The library wrapper types whose empty objects are treated as null in
the `F&&` constructor: `function` for `std::function`
([func.wrap.func.con]/9), `move_only_function` for `move_only_function`
([func.wrap.move.ctor]), `copyable_function` for `copyable_function`
([func.wrap.copy.ctor]); `function_ref` has no such constructor. -/
def WrapperKind.emptyKinds : WrapperKind → LType → Bool
  | .function => fun t => match t with | .function _ => true | _ => false
  | .moveOnlyFunction => fun t => match t with | .mof _ _ => true | _ => false
  | .copyableFunction => fun t => match t with | .cf _ _ => true | _ => false
  | .functionRef => fun _ => false

/-- Whether the target is copied by the copy constructor and copy
assignment: `function` and `copyable_function` copy their target,
`move_only_function` has no copy operations ([func.wrap.move.ctor]) and
`function_ref` is a non-owning wrapper whose copy refers to the same target
([func.wrap.ref]). -/
def WrapperKind.copyable : WrapperKind → Bool
  | .function | .copyableFunction | .functionRef => true
  | .moveOnlyFunction => false

/-- Whether the wrapper owns (and destroys) its target: all but
`function_ref` ([func.wrap.ref.general]/1). -/
def WrapperKind.owns : WrapperKind → Bool
  | .functionRef => false
  | _ => true

/-- The library type of a wrapper of kind `k` with call signature `w`. -/
def WrapperKind.libraryType (k : WrapperKind) (w : WrapperSig) : LType :=
  match k with
  | .function => .function ⟨w.R, w.args⟩
  | .moveOnlyFunction => .mof ⟨w.R, w.args⟩ ⟨w.cv, w.ref, w.noex⟩
  | .copyableFunction => .cf ⟨w.R, w.args⟩ ⟨w.cv, w.ref, w.noex⟩
  | .functionRef => .fref ⟨w.R, w.args⟩ w.cv w.noex

/-- A polymorphic function wrapper: a call signature, a kind and the state
(a target or none). -/
structure Wrapper (S : Semantics) where
  /-- Which template this wrapper models. -/
  kind : WrapperKind
  /-- Call signature. -/
  sig : WrapperSig
  /-- The stored target, if any. -/
  state : WrapperState S

/-! ## Construction -/

/-- `function() noexcept` and `function(nullptr_t) noexcept`
([func.wrap.func.con]/1–4, [func.wrap.move.ctor]/1–2,
[func.wrap.copy.ctor]/1–2): postcondition `!*this`. -/
def Wrapper.default (S : Semantics) (k : WrapperKind) (w : WrapperSig) : Wrapper S :=
  ⟨k, w, WrapperState.ofNothing S⟩

theorem Wrapper.default_hasTarget (S : Semantics) (k : WrapperKind) (w : WrapperSig) :
    (Wrapper.default S k w).state.hasTarget = false := WrapperState.ofNothing_hasTarget S

/-- Whether the `F&&` constructor ([func.wrap.func.con]/5–12) participates in
overload resolution: `remove_cvref_t<F>` is not the wrapper itself and
`FD&` is invocable with the call signature (`is-callable-from<FD>` for the
move-only and copyable wrappers, [func.wrap.move.ctor]/9). -/
def WrapperKind.ctorFConstraints (T : Traits) (k : WrapperKind) (w : WrapperSig)
    (F : LType) : Prop :=
  F.removeCVRef ≠ k.libraryType w ∧
    T.isInvocableR (LType.qualify w.cv (some .lvalue) F.decay) w.signature = true ∧
    (w.ref = none ∨ T.isInvocableR (LType.qualify w.cv w.ref F.decay) w.signature = true)

/-- Mandates of the `F&&` constructor ([func.wrap.func.con]/6): `FD` is
copy-constructible and constructible from `F`. -/
def WrapperKind.ctorFMandates (T : Traits) (k : WrapperKind) (F : LType) : Prop :=
  (if k.copyable then T.isCopyConstructible F.decay = true else True) ∧
    T.isConstructible F.decay [F] = true

/-- The `F&&` constructor: `!*this` if `f` is a null pointer value or an
empty wrapper of the kind; otherwise the target is `FD`
direct-non-list-initialized from `f` ([func.wrap.func.con]/8–9). -/
def Wrapper.ctorF (S : Semantics) (k : WrapperKind) (w : WrapperSig) (f : S.Val) :
    Result (Wrapper S) :=
  (WrapperState.ctorF S k.emptyKinds f).map (fun st => ⟨k, w, st⟩)

/-- The postcondition: a null pointer value gives an empty wrapper. -/
theorem Wrapper.ctorF_null (S : Semantics) (k : WrapperKind) (w : WrapperSig) {f : S.Val}
    (h : S.isNullPtrValue f = true) : Wrapper.ctorF S k w f = .ok (Wrapper.default S k w) := by
  show (WrapperState.ctorF S k.emptyKinds f).map _ = _
  rw [WrapperState.ctorF_null _ _ h, Result.map_ok]
  rfl

/-- The postcondition: an empty wrapper of the kind gives an empty wrapper. -/
theorem Wrapper.ctorF_emptyWrapper (S : Semantics) (k : WrapperKind) (w : WrapperSig) {f : S.Val}
    (h : S.isEmptyWrapper f = true) (hk : k.emptyKinds (S.typeOf f).removeCVRef = true) :
    Wrapper.ctorF S k w f = .ok (Wrapper.default S k w) := by
  show (WrapperState.ctorF S k.emptyKinds f).map _ = _
  rw [WrapperState.ctorF_emptyWrapper _ _ h hk, Result.map_ok]
  rfl

/-- Otherwise, `*this` has a target of type `FD` initialized from `f`. -/
theorem Wrapper.ctorF_other (S : Semantics) (k : WrapperKind) (w : WrapperSig) (f : S.Val)
    (h : S.isNullPtrValue f = false) (he : S.isEmptyWrapper f = false) :
    Wrapper.ctorF S k w f = (S.initDecay f).map (fun v => ⟨k, w, some v⟩) := by
  show (WrapperState.ctorF S k.emptyKinds f).map _ = _
  rw [WrapperState.ctorF_other S k.emptyKinds f h (Or.inl he), Result.map_map]

/-- Nothing is thrown if `f` is a null pointer value or an empty wrapper of
the kind, or if the initialization of the target does not throw
([func.wrap.func.con]/10–11). -/
theorem Wrapper.ctorF_ok (S : Semantics) (k : WrapperKind) (w : WrapperSig) (f : S.Val)
    {v : S.Val} (h : S.initDecay f = .ok v)
    (hn : S.isNullPtrValue f = false)
    (he : S.isEmptyWrapper f = false ∨ k.emptyKinds (S.typeOf f).removeCVRef = false) :
    Wrapper.ctorF S k w f = .ok ⟨k, w, some v⟩ := by
  show (WrapperState.ctorF S k.emptyKinds f).map _ = _
  rw [WrapperState.ctorF_other S k.emptyKinds f hn he, h, Result.map_ok]
  rfl

/-- Any exception of the `F&&` constructor comes from the initialization of
the target object; a null pointer value or empty wrapper never throws
([func.wrap.func.con]/11). -/
theorem Wrapper.ctorF_throws (S : Semantics) (k : WrapperKind) (w : WrapperSig) (f : S.Val)
    {e : Exn} (h : Wrapper.ctorF S k w f = .throws e) :
    S.initDecay f = .throws e ∧ S.isNullPtrValue f = false ∧
      (S.isEmptyWrapper f = false ∨ k.emptyKinds (S.typeOf f).removeCVRef = false) := by
  have ht := WrapperState.ctorF_throws S k.emptyKinds f
    (show WrapperState.ctorF S k.emptyKinds f = .throws e from
      (Result.map_eq_throws_iff _ _ e).mp (by exact h))
  refine ⟨ht, ?_, ?_⟩
  · cases hn : S.isNullPtrValue f with
    | true => rw [Wrapper.ctorF_null S k w hn] at h; simp at h
    | false => rfl
  · cases he : S.isEmptyWrapper f with
    | true =>
        cases hk : k.emptyKinds (S.typeOf f).removeCVRef with
        | true => rw [Wrapper.ctorF_emptyWrapper S k w he hk] at h; simp at h
        | false => exact Or.inr rfl
    | false => exact Or.inl rfl

/-- A successfully constructed wrapper's target has type `decay_t<F>`
([func.wrap.func.con]/9). -/
theorem Wrapper.ctorF_ok_type (S : Semantics) (k : WrapperKind) (w : WrapperSig) (f : S.Val)
    {g : Wrapper S} (h : Wrapper.ctorF S k w f = .ok g) {v : S.Val}
    (hg : g.state = some v) : S.typeOf v = (S.typeOf f).decay := by
  obtain ⟨st, h₁, h₂⟩ := (Result.map_eq_ok_iff _ _ _).mp h
  cases h₂
  exact WrapperState.ctorF_ok_type S k.emptyKinds f h₁ hg

/-- The `in_place_type_t<T>` constructors ([func.wrap.move.ctor]/5–6,
[func.wrap.copy.ctor]/5–6): the target is a `T` direct-non-list-initialized
from `args...`; an empty `T` is an empty wrapper. -/
def Wrapper.ctorInPlace (S : Semantics) (k : WrapperKind) (w : WrapperSig) (_T : LType)
    (init : Result S.Val) : Result (Wrapper S) :=
  init.seq fun v =>
    if S.isEmptyWrapper v = true then .ok (Wrapper.default S k w)
    else .ok ⟨k, w, some v⟩

/-- Any exception of an in-place constructor comes from the initialization
of the target object ([func.wrap.move.ctor]/7). -/
theorem Wrapper.ctorInPlace_throws (S : Semantics) (k : WrapperKind) (w : WrapperSig) (T : LType)
    (init : Result S.Val) {e : Exn} (h : Wrapper.ctorInPlace S k w T init = .throws e) :
    init = .throws e := by
  rcases Result.seq_throws h with h₁ | ⟨v, h₁, h₂⟩
  · exact h₁
  · split at h₂ <;> simp at h₂

/-- Mandates of the in-place constructors: `T` is constructible from the
arguments and the resulting `T` is callable. -/
def Wrapper.inPlaceMandates (T : Traits) (_k : WrapperKind) (w : WrapperSig) (Ty : LType)
    (ArgTypes : List LType) : Prop :=
  T.isConstructible Ty ArgTypes = true ∧
    T.isInvocableR (LType.qualify CV.c (some .lvalue) Ty) w.signature = true

/-! ## Capacity -/

/-- `explicit operator bool() const noexcept` ([func.wrap.func.cap]/1,
[func.wrap.move.inv]/1): `true` iff `*this` has a target. -/
def Wrapper.toBool {S : Semantics} (w : Wrapper S) : Bool := w.state.hasTarget

/-- The default and `nullptr_t` constructors give `!*this`
([func.wrap.func.con]/1–4). -/
theorem Wrapper.default_toBool (S : Semantics) (k : WrapperKind) (w : WrapperSig) :
    (Wrapper.default S k w).toBool = false := rfl

/-- A wrapper constructed from a null pointer value or an empty wrapper of the
kind is empty. -/
theorem Wrapper.ctorF_null_toBool (S : Semantics) (k : WrapperKind) (w : WrapperSig) {f : S.Val}
    (h : S.isNullPtrValue f = true) : (Wrapper.ctorF S k w f).isOk = true := by
  rw [Wrapper.ctorF_null S k w h]; rfl

/-! ## Copy and move -/

/-- Copy construction ([func.wrap.func.con]/3): `!*this` if `!f`; otherwise
the target of `*this` is a copy of the target of `f`. For the
non-copyable `move_only_function` the copy constructor is not declared;
for `function_ref` the copy refers to the same target
([func.wrap.ref.ctor]/3). -/
def Wrapper.copy (S : Semantics) (w : Wrapper S) : Result (Wrapper S) :=
  if w.kind.copyable then
    if w.kind.owns then (WrapperState.copyFrom S w.state).map (fun st => { w with state := st })
    else .ok w
  else .throws (.other 1)

/-- For the owning, copyable wrappers (`function`, `copyable_function`) the
copy constructor is the copy of the state. -/
theorem Wrapper.copy_eq_owning (S : Semantics) (w : Wrapper S)
    (hk : w.kind.copyable = true) (ho : w.kind.owns = true) :
    Wrapper.copy S w = (WrapperState.copyFrom S w.state).map (fun st => { w with state := st }) := by
  simp only [Wrapper.copy, hk, ho, ite_true]

/-- `!*this` if `!f` (for the copyable wrappers). -/
theorem Wrapper.copy_empty (S : Semantics) (w : Wrapper S)
    (h : w.state.hasTarget = false) (hk : w.kind.copyable = true) : Wrapper.copy S w = .ok w := by
  obtain ⟨k, sig, st⟩ := w
  simp only [WrapperState.hasTarget] at h
  cases st with
  | none =>
      cases k with
      | function | copyableFunction | functionRef => rfl
      | moveOnlyFunction => simp [WrapperKind.copyable] at hk
  | some v => simp at h

/-- A copy has a target exactly if the original has one. -/
theorem Wrapper.copy_hasTarget (S : Semantics) (w : Wrapper S)
    {w' : Wrapper S} (h : Wrapper.copy S w = .ok w') :
    w'.state.hasTarget = w.state.hasTarget := by
  obtain ⟨k, sig, st⟩ := w
  cases k with
  | function | copyableFunction =>
      rw [Wrapper.copy_eq_owning S _ (by simp [WrapperKind.copyable]) (by simp [WrapperKind.owns])] at h
      obtain ⟨st', h₁, h₂⟩ := (Result.map_eq_ok_iff _ _ _).mp h
      cases h₂
      exact WrapperState.copyFrom_ok_hasTarget S st h₁
  | moveOnlyFunction => simp [Wrapper.copy, WrapperKind.copyable] at h
  | functionRef =>
      simp only [Wrapper.copy, WrapperKind.copyable, WrapperKind.owns, ite_true] at h
      cases h
      rfl

/-- Copy construction throws exactly if copying the target throws. -/
theorem Wrapper.copy_throws (S : Semantics) (w : Wrapper S) {e : Exn}
    (h : Wrapper.copy S w = .throws e) (hk : w.kind.copyable = true) (ho : w.kind.owns = true) :
    WrapperState.copyFrom S w.state = .throws e := by
  rw [Wrapper.copy_eq_owning S w hk ho] at h
  exact (Result.map_eq_throws_iff _ _ e).mp h

/-- Move construction ([func.wrap.func.con]/4, [func.wrap.move.ctor]/3):
`*this` has the target of `f` and `f` is left with no target
(`!f`), `noexcept`. -/
def Wrapper.move {S : Semantics} (w : Wrapper S) : Wrapper S × Wrapper S :=
  let r := WrapperState.moveFrom S w.state
  ({ w with state := r.1 }, { w with state := r.2 })

/-- The moved-from wrapper has no target. -/
theorem Wrapper.move_from_empty {S : Semantics} (w : Wrapper S) :
    (Wrapper.move w).2.state.hasTarget = false := by
  simp [Wrapper.move, WrapperState.moveFrom]
  rfl

/-- The moved-to wrapper has the target of `w`. -/
theorem Wrapper.move_to_state {S : Semantics} (w : Wrapper S) : (Wrapper.move w).1 = w := by
  simp [Wrapper.move, WrapperState.moveFrom]

/-- Copy assignment `operator=(const function&)` ([func.wrap.func.con]/13):
the state of `*this` becomes a copy of the state of `f`. -/
def Wrapper.assignCopy (S : Semantics) (w : Wrapper S) (f : Wrapper S) :
    Result (Wrapper S) :=
  if w.kind.copyable then
    if w.kind.owns then (WrapperState.assignCopy S f.state w.state).map (fun st => { w with state := st })
    else .ok { w with state := f.state }
  else .throws (.other 2)

/-- For the owning, copyable wrappers, copy assignment copies the state of
`f` ([func.wrap.func.con]/13). -/
theorem Wrapper.assignCopy_eq_owning (S : Semantics) (w f : Wrapper S)
    (hk : w.kind.copyable = true) (ho : w.kind.owns = true) :
    Wrapper.assignCopy S w f = (WrapperState.copyFrom S f.state).map (fun st => { w with state := st }) := by
  simp only [Wrapper.assignCopy, hk, ho, ite_true, WrapperState.assignCopy_eq]

/-- The state after copy assignment has a target iff `f` has one. -/
theorem Wrapper.assignCopy_hasTarget (S : Semantics) (w f : Wrapper S) {w' : Wrapper S}
    (h : Wrapper.assignCopy S w f = .ok w') (hk : w.kind.copyable = true) (ho : w.kind.owns = true) :
    w'.state.hasTarget = f.state.hasTarget := by
  rw [Wrapper.assignCopy_eq_owning S w f hk ho] at h
  obtain ⟨st', h₁, h₂⟩ := (Result.map_eq_ok_iff _ _ _).mp h
  cases h₂
  exact WrapperState.copyFrom_ok_hasTarget S f.state h₁

/-- Move assignment `operator=(function&&)` ([func.wrap.func.con]/13):
`*this` gets the target of `f`, `f` is left with no target. -/
def Wrapper.assignMove {S : Semantics} (w : Wrapper S) (f : Wrapper S) : Result (Wrapper S) :=
  .ok { w with state := (WrapperState.moveFrom S f.state).1 }

/-- After move assignment `*this` has the target of `f`
([func.wrap.func.con]/13). -/
theorem Wrapper.assignMove_state {S : Semantics} (w f : Wrapper S) {w' : Wrapper S}
    (h : Wrapper.assignMove w f = .ok w') : w'.state = f.state := by
  simp only [Wrapper.assignMove] at h
  cases h
  simp [WrapperState.moveFrom]

/-- `operator=(nullptr_t) noexcept` ([func.wrap.func.con]/13): `!*this`. -/
def Wrapper.assignNullptr {S : Semantics} (w : Wrapper S) : Wrapper S :=
  { w with state := WrapperState.assignNullptr S w.state }

theorem Wrapper.assignNullptr_hasTarget {S : Semantics} (w : Wrapper S) :
    (Wrapper.assignNullptr w).state.hasTarget = false := WrapperState.assignNullptr_hasTarget S w.state

/-- After `operator=(nullptr_t)`, `!*this`. -/
theorem Wrapper.assignNullptr_toBool {S : Semantics} (w : Wrapper S) :
    (Wrapper.assignNullptr w).toBool = false := WrapperState.assignNullptr_hasTarget S w.state

/-! ## Modifiers -/

/-- `void swap(function& other) noexcept` ([func.wrap.func.mod]/1,
[func.wrap.move.util]/1): interchanges the target objects. -/
def Wrapper.swap {S : Semantics} (a b : Wrapper S) : Wrapper S × Wrapper S :=
  let r := WrapperState.swap S a.state b.state
  ({ a with state := r.1 }, { b with state := r.2 })

theorem Wrapper.swap_states {S : Semantics} (a b : Wrapper S) :
    (Wrapper.swap a b).1.state = b.state ∧ (Wrapper.swap a b).2.state = a.state := by
  simp [Wrapper.swap, WrapperState.swap]

theorem Wrapper.swap_swap {S : Semantics} (a b : Wrapper S) : Wrapper.swap (Wrapper.swap a b).1 (Wrapper.swap a b).2 = (a, b) := by
  simp only [Wrapper.swap, WrapperState.swap_swap]

/-- `swap(f1, f2)` ([func.wrap.func.alg]/1): as if by `f1.swap(f2)`. -/
def Wrapper.swapFree {S : Semantics} (f₁ f₂ : Wrapper S) : Wrapper S × Wrapper S :=
  Wrapper.swap f₁ f₂

/-- `operator=(F&&)` ([func.wrap.func.con]/13, [func.wrap.move.ctor]/8):
as if by `function(std::forward<F>(f)).swap(*this)`. -/
def Wrapper.assignF (S : Semantics) (w : Wrapper S) (f : S.Val) : Result (Wrapper S) :=
  (Wrapper.ctorF S w.kind w.sig f).map fun g => Wrapper.swap w g |>.1

/-- After `operator=(F&&)` the wrapper's state is that of the wrapper
constructed from `f`. -/
theorem Wrapper.assignF_state (S : Semantics) (w : Wrapper S) (f : S.Val)
    {w' : Wrapper S} (h : Wrapper.assignF S w f = .ok w') {g : Wrapper S}
    (hg : Wrapper.ctorF S w.kind w.sig f = .ok g) : w'.state = g.state := by
  simp only [Wrapper.assignF] at h
  obtain ⟨g', h₁, h₂⟩ := (Result.map_eq_ok_iff _ _ _).mp h
  have heq : g = g' := Result.ok.inj (hg.symm.trans h₁)
  subst heq
  rw [← h₂]
  exact (Wrapper.swap_states w g).1

/-- The destructor `~function()` ([func.wrap.func.con]/14): if
`*this != nullptr`, destroys the target of `*this`; the destroyed entity is
the target. -/
def Wrapper.destroyedTarget {S : Semantics} (w : Wrapper S) : Option S.Val :=
  WrapperState.destroyedTarget S w.state

/-- The target is destroyed exactly when `*this` has a target. -/
theorem Wrapper.destroyedTarget_isSome {S : Semantics} (w : Wrapper S) :
    (Wrapper.destroyedTarget w).isSome = w.toBool :=
  WrapperState.destroyedTarget_isSome S w.state

/-! ## Invocation -/

/-- `R operator()(ArgTypes... args) const` ([func.wrap.func.inv]/1–2):
`INVOKE<R>(f, forward<ArgTypes>(args)...)`, where `f` is the target;
throws `bad_function_call` if `!*this`, otherwise any exception of the
target. -/
def Wrapper.invoke {S : Semantics} (w : Wrapper S) (args : List S.Val) : Result S.Val :=
  WrapperState.call S w.sig.R w.state args

/-- `!*this`: the call throws `bad_function_call`. -/
theorem Wrapper.invoke_empty {S : Semantics} (w : Wrapper S) (h : w.toBool = false) (args : List S.Val) :
    Wrapper.invoke w args = .throws .bad_function_call :=
  WrapperState.call_no_target_throws S w.sig.R h args

/-- With a target, the call is `INVOKE<R>` on the target. -/
theorem Wrapper.invoke_some {S : Semantics} (w : Wrapper S) (v : S.Val) (h : w.state = some v)
    (args : List S.Val) : Wrapper.invoke w args = S.invokeR w.sig.R v args := by
  rw [Wrapper.invoke, h]
  rfl

/-- Any exception other than `bad_function_call` is thrown by the target
([func.wrap.func.inv]/2). -/
theorem Wrapper.invoke_throws {S : Semantics} (w : Wrapper S) (args : List S.Val) {e : Exn}
    (h : Wrapper.invoke w args = .throws e) : w.toBool = true ∨ e = .bad_function_call := by
  simp only [Wrapper.invoke] at h
  cases hs : w.state with
  | none =>
      rw [hs, WrapperState.call_none] at h
      exact Or.inr (Result.throws.inj h).symm
  | some v =>
      rw [Wrapper.toBool, hs]
      exact Or.inl rfl

/-- The predicate "the target is nothrow-invocable": no call throws. -/
def NothrowTarget (S : Semantics) (R : LType) (v : S.Val) : Prop :=
  ∀ args : List S.Val, ∃ r : S.Val, S.invokeR R v args = .ok r

/-- The invocation of a wrapper whose `operator()` is
`noexcept(noex)`: an exception escaping the target terminates the program
([except.terminate]); with `noex = false` it is the plain invocation. -/
def Wrapper.invokeNoex {S : Semantics} (w : Wrapper S) (args : List S.Val) : Result S.Val :=
  if w.sig.noex then
    match Wrapper.invoke w args with
    | .ok v => .ok v
    | .throws _ => .throws .terminated
  else Wrapper.invoke w args

/-- With `noex = false` the invocation is the plain one. -/
theorem Wrapper.invokeNoex_not {S : Semantics} (w : Wrapper S) (h : w.sig.noex = false) (args : List S.Val) :
    Wrapper.invokeNoex w args = Wrapper.invoke w args := by
  simp [Wrapper.invokeNoex, h]

/-- If the target is nothrow-invocable, the `noexcept` invocation never
terminates ([func.wrap.move.inv]/3, [func.wrap.copy.inv]/3). -/
theorem Wrapper.invokeNoex_nothrow {S : Semantics} (w : Wrapper S) {v : S.Val} (hst : w.state = some v)
    (hnt : NothrowTarget S w.sig.R v) (args : List S.Val) :
    Wrapper.invokeNoex w args = S.invokeR w.sig.R v args := by
  obtain ⟨r, hr⟩ := hnt args
  have hi : Wrapper.invoke w args = .ok r := by
    rw [Wrapper.invoke_some w v hst args, hr]
  show (if w.sig.noex then match Wrapper.invoke w args with
      | .ok v => .ok v | .throws _ => .throws .terminated
    else Wrapper.invoke w args) = _
  cases hn : w.sig.noex with
  | true => rw [hi]; exact hr.symm
  | false => rw [hi]; exact hr.symm

/-- The exposed `is-callable-from<VT>` of [func.wrap.move.class]/3 (and
[func.wrap.copy.class]/3): `VT cv&` is invocable and, when `operator()` is
ref-qualified, so is `VT cv ref&`. -/
def isCallableFrom (T : Traits) (w : WrapperSig) (VT : LType) : Prop :=
  T.isInvocableR (LType.qualify w.cv (some .lvalue) VT) w.signature = true ∧
    (w.ref = none ∨ T.isInvocableR (LType.qualify w.cv w.ref VT) w.signature = true)

/-- `is-callable-from` implies invocability of `VT cv&`. -/
theorem isCallableFrom_lvalue {T : Traits} {w : WrapperSig} {VT : LType}
    (h : isCallableFrom T w VT) : T.isInvocableR (LType.qualify w.cv (some .lvalue) VT) w.signature = true :=
  h.1

/-! ## Target access -/

/-- `const std::type_info& target_type() const noexcept`
([func.wrap.func.targ]/1): `typeid(void)` if `!*this`, otherwise
`typeid(T)`. -/
def Wrapper.targetType {S : Semantics} (w : Wrapper S) : LType :=
  WrapperState.targetType S w.state

/-- The target type of an empty wrapper is `void`. -/
theorem Wrapper.targetType_empty {S : Semantics} (w : Wrapper S) (h : w.toBool = false) :
    Wrapper.targetType w = .fund .void := by
  simp only [Wrapper.targetType, Wrapper.toBool] at h ⊢
  cases hs : w.state with
  | none => rfl
  | some v =>
      rw [hs] at h
      simp only [WrapperState.hasTarget] at h
      exact Bool.noConfusion h

/-- `template<class T> T* target() noexcept` ([func.wrap.func.targ]/2):
a pointer to the target if `typeid(T) == target_type()`, otherwise null. -/
def Wrapper.target {S : Semantics} (w : Wrapper S) (Ty : LType) : Option S.Val :=
  WrapperState.target S Ty w.state

/-- The result of `target<T>()` is a target of type `T`. -/
theorem Wrapper.target_type {S : Semantics} (w : Wrapper S) (Ty : LType) {v : S.Val}
    (h : Wrapper.target w Ty = some v) : S.typeOf v = Ty := by
  cases hs : w.state with
  | none => rw [Wrapper.target, hs, WrapperState.target_none] at h; exact absurd h (by simp)
  | some u =>
      rw [Wrapper.target, hs, WrapperState.target] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        rw [← h, hc]
      · simp at h

/-- `target<T>()` yields a value iff `*this` has a target of type `T`. -/
theorem Wrapper.target_isSome {S : Semantics} (w : Wrapper S) (Ty : LType) :
    (Wrapper.target w Ty).isSome = true ↔ w.toBool = true ∧ Wrapper.targetType w = Ty :=
  WrapperState.target_isSome S Ty w.state

/-! ## [func.wrap.func.con]/17–18: deduction from a call wrapper -/

/-- The type of `&F::operator()` when `F::operator()` is a non-static member
function with signature `R(A...) cv ref noexcept`. -/
def FunctionDeduction.operatorType (F : LType) : Option (Sig LType) :=
  match F with
  | .memptr _ (.fun s _ _ _) => some s
  | _ => none

/-- `template<class F> function(F) -> function<R(A...)>` ([func.wrap.func.con]/17–18):
the deduced type is `function<R(A...)>` where `R(A...)` is the signature of
`F::operator()`. -/
def FunctionDeduction.fromOperator (F : LType) : Option WrapperSig :=
  (FunctionDeduction.operatorType F).map (fun s => stdFunctionSig s.ret s.args)

/-- The deduced type's library type is `function<R(A...)>`. -/
theorem FunctionDeduction.fromOperator_libraryType (C R : LType) (A : List LType) (cv : CV)
    (ref : RefQualifier) (noex : Bool) :
    (FunctionDeduction.fromOperator (.memptr C (.fun ⟨R, A⟩ cv ref noex))).map
      (WrapperKind.libraryType .function) = some (.function ⟨R, A⟩) := rfl

/-- [func.wrap.func.con]/17 (constraints): `&F::operator()` is well-formed
and `F::operator()` is a non-static member function. -/
def FunctionDeduction.operatorConstraints (F : LType) : Prop :=
  (FunctionDeduction.operatorType F).isSome = true

/-! ## Relation to [func.def] call wrappers -/

/-- [func.wrap.general]/2, [func.wrap.func.general]/2–3: every wrapper is a
call wrapper ([func.def]/5]) with call signature `R(ArgTypes...)`: the
target `x` is invoked with the arguments of the call, which the draft allows
to alias the arguments of the enclosing invocation. -/
def Wrapper.toCallWrapper {S : Semantics} (w : Wrapper S) : CallWrapper S :=
  { call := w.invoke }

theorem Wrapper.toCallWrapper_call {S : Semantics} (w : Wrapper S) (args : List S.Val) :
    w.toCallWrapper.call args = Wrapper.invoke w args := rfl

/-- [func.wrap.func.general]/3: the call signature of `function<R(ArgTypes...)>`
is `R(ArgTypes...)`. -/
theorem stdFunctionSig_signature (R : LType) (args : List LType) :
    (stdFunctionSig R args).signature = ⟨R, args⟩ := rfl

theorem stdFunctionSig_invQuals (R : LType) (args : List LType) :
    (stdFunctionSig R args).invQuals = (CV.c, some .lvalue) := rfl

/-- For `std::function` the constraints of the `F&&` constructor
([func.wrap.func.con]/10) reduce to: `F` is not `function` itself and
`is_invocable_r_v<R, FD&, ArgTypes...>`. -/
theorem WrapperKind.ctorFConstraints_function (T : Traits) (R : LType) (args : List LType)
    (F : LType) :
    WrapperKind.ctorFConstraints T .function (stdFunctionSig R args) F ↔
      F.removeCVRef ≠ .function ⟨R, args⟩ ∧
        T.isInvocableR (LType.qualify CV.c (some .lvalue) F.decay) ⟨R, args⟩ = true := by
  simp only [WrapperKind.ctorFConstraints, stdFunctionSig, WrapperKind.libraryType, WrapperSig.signature]
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h; exact ⟨h.1, h.2, Or.inl trivial⟩

/-! ## Further properties of the operations -/

/-- [func.wrap.func.con]/5: copying throws nothing if the target is a
`reference_wrapper` or a function pointer, provided copying such targets
never throws. -/
theorem Wrapper.copy_nothrow_small (S : Semantics) (w : Wrapper S)
    (hk : w.kind.copyable = true ∧ w.kind.owns = true) {v : S.Val} (hst : w.state = some v)
    (hsmall : (S.typeOf v).isReferenceWrapper || (S.typeOf v).isFunctionPointer)
    (hcopy : ∀ u : S.Val, (S.typeOf u).isReferenceWrapper || (S.typeOf u).isFunctionPointer →
      ∀ e : Exn, S.copy u ≠ .throws e) {e : Exn} : Wrapper.copy S w ≠ .throws e := by
  intro h
  have ht := Wrapper.copy_throws S w h hk.1 hk.2
  rw [hst] at ht
  simp only [WrapperState.copyFrom] at ht
  exact hcopy v hsmall e ((Result.map_eq_throws_iff _ _ e).mp ht)

/-- `operator=(function&&)` ([func.wrap.func.con]/21–22) and
`operator=(move_only_function&&)` ([func.wrap.move.ctor]/23–24): equivalent
to `X(std::move(f)).swap(*this)`, so the target of `*this` is replaced by
the target of `f`. -/
theorem Wrapper.assignMove_eq_swap {S : Semantics} (w f : Wrapper S) :
    Wrapper.assignMove w f = .ok (Wrapper.swap w (Wrapper.move f).1).1 := by
  simp only [Wrapper.assignMove, Wrapper.move, Wrapper.swap, WrapperState.moveFrom, WrapperState.swap]

/-- `operator=(const copyable_function&)` ([func.wrap.copy.ctor]/25–26) and
`operator=(const function&)` ([func.wrap.func.con]/20): equivalent to
`X(f).swap(*this)`. -/
theorem Wrapper.assignCopy_eq_swap (S : Semantics) (w f : Wrapper S)
    (hk : w.kind.copyable = true) (ho : w.kind.owns = true)
    (hkf : f.kind.copyable = true) (hof : f.kind.owns = true) :
    Wrapper.assignCopy S w f = (Wrapper.copy S f).map (fun f' => (Wrapper.swap w f').1) := by
  rw [Wrapper.assignCopy_eq_owning S w f hk ho, Wrapper.copy_eq_owning S f hkf hof, Result.map_map]
  congr 1

/-- `operator=(nullptr_t)` ([func.wrap.func.con]/24–25, [func.wrap.move.ctor]/25,
[func.wrap.copy.ctor]/29): if `*this != nullptr` the target is destroyed and
afterwards `!*this`. -/
theorem Wrapper.assignNullptr_destroys {S : Semantics} (w : Wrapper S) :
    (Wrapper.destroyedTarget w).isSome = w.toBool ∧
      (Wrapper.assignNullptr w).toBool = false :=
  ⟨Wrapper.destroyedTarget_isSome w, Wrapper.assignNullptr_toBool w⟩

/-- [func.wrap.move.ctor]/13, [func.wrap.copy.ctor]/15 (mandate): `VT` is
`T` itself, i.e. `T` has no cv-qualifiers and is not an array or function
type. -/
def Wrapper.inPlaceVTisT (Ty : LType) : Prop := Ty.decay = Ty

/-- [func.wrap.move.ctor]/14, [func.wrap.copy.ctor]/16 (expects): `VT` is
destructible and, if move-constructible, meets the
\oldconcept{MoveConstructible} requirements. -/
def CtorExpects (T : Traits) (VT : LType) : Prop :=
  T.isDestructible VT = true ∧ (T.isMoveConstructible VT = true → T.isMoveConstructible VT = true)

/-- [func.wrap.move.ctor]/15, [func.wrap.copy.ctor]/17: the in-place
constructor yields a target of type `VT` initialized from the arguments. -/
theorem Wrapper.ctorInPlace_ok (S : Semantics) (k : WrapperKind) (w : WrapperSig) (Ty : LType)
    {v : S.Val} (init : Result S.Val) (hi : init = .ok v) (hv : S.isEmptyWrapper v = false) :
    Wrapper.ctorInPlace S k w Ty init = .ok ⟨k, w, some v⟩ := by
  rw [Wrapper.ctorInPlace, hi, Result.seq_ok_iff]
  exact ⟨_, rfl, by simp [hv]⟩

/-- [func.wrap.move.ctor]/17–22, [func.wrap.copy.ctor]/19–24: the
`initializer_list<U>` in-place constructors; the target is initialized from
`ilist` and `args...`. -/
def Wrapper.ctorInPlaceList (S : Semantics) (k : WrapperKind) (w : WrapperSig) (Ty : LType)
    (_U : LType) (init : Result S.Val) : Result (Wrapper S) :=
  Wrapper.ctorInPlace S k w Ty init

/-- [func.wrap.copy.general]/2 (note): small-object optimization can only be
applied to a target type `T` that is nothrow-move-constructible. -/
def SmallObjectOptimizable (T : Traits) (Ty : LType) : Prop :=
  T.isNothrowMoveConstructible Ty = true

/-! ## Null comparison and `bad_function_call` -/

/-- `operator==(const function&, nullptr_t)`, `operator==(const move_only_function&, nullptr_t)`
and the `copyable_function` / `function_ref` equivalents ([func.wrap.func.nullptr]/1,
[func.wrap.move.class], [func.wrap.copy.class], [func.wrap.ref.class]):
`!f`. -/
def Wrapper.eqNullptr {S : Semantics} (w : Wrapper S) : Bool := !w.toBool

/-- `f == nullptr` iff `!f`. -/
theorem Wrapper.eqNullptr_iff {S : Semantics} (w : Wrapper S) :
    Wrapper.eqNullptr w = true ↔ w.toBool = false := by
  simp [Wrapper.eqNullptr]

/-- [func.wrap.badcall]/1: the type of the object thrown by the call wrappers
of [func.wrap] when they have no target is the class type
`bad_function_call`. -/
inductive bad_function_call where
  /-- `std::bad_function_call` is a class type deriving from `exception`. -/
  | deriving_exception : bad_function_call
  deriving Repr

/-- [func.wrap.badcall]/1, [func.wrap.func.inv]/2: the exception thrown when a
wrapper with no target is called is `bad_function_call`. -/
theorem Wrapper.invoke_empty_throws_bad_function_call {S : Semantics} (w : Wrapper S)
    (h : w.toBool = false) (args : List S.Val) :
    Wrapper.invoke w args = .throws .bad_function_call :=
  Wrapper.invoke_empty w h args

end CppStd.Utilities.Part07
