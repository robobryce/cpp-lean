import CppStd.Utilities.Part04.Basic

/-!
# [any]: storage for any type
-/

set_option autoImplicit false

namespace CppStd.Utilities.Part04

/-! ## [any.general], [any.class.general] -/

/-- [any.class.general]/1: the *state* of an `any` object: it either has no
value (`none`) or stores an instance — the *contained value* — of some type
(`some ⟨t, a⟩`). `Ty` is the universe of (decayed, copy constructible) types
and `Val t` the values of type `t`. [any.general]/1: this is the
"discriminated type" of the subclause; per the note in /2 the contained
value is held strictly as its own type (the type tag is part of the
state). -/
abbrev AnyState (Ty : Type) (Val : Ty → Type) := Option (Σ t : Ty, Val t)

/-- [any.class.general]/1: "Two states are equivalent if either they both
have no value, or they both have a value and the contained values are
equivalent." `equiv t` is equivalence of values of type `t`; contained
values of different types are not equivalent. -/
def AnyState.Equivalent {Ty : Type} {Val : Ty → Type} (equiv : ∀ t, Val t → Val t → Prop) :
    AnyState Ty Val → AnyState Ty Val → Prop
  | none, none => True
  | some ⟨t, a⟩, some ⟨u, b⟩ => ∃ h : t = u, equiv u (h ▸ a) b
  | _, _ => False

/-- [any.class.general]/1: state equivalence is reflexive when value
equivalence is. -/
theorem AnyState.Equivalent.refl {Ty : Type} {Val : Ty → Type}
    {equiv : ∀ t, Val t → Val t → Prop} (hr : ∀ t a, equiv t a a) (s : AnyState Ty Val) :
    AnyState.Equivalent equiv s s := by
  match s with
  | none => trivial
  | some ⟨t, a⟩ => exact ⟨rfl, hr t a⟩

/-- [any.class.general]/1: state equivalence is symmetric when value
equivalence is. -/
theorem AnyState.Equivalent.symm {Ty : Type} {Val : Ty → Type}
    {equiv : ∀ t, Val t → Val t → Prop} (hs : ∀ t a b, equiv t a b → equiv t b a)
    {s u : AnyState Ty Val} (h : AnyState.Equivalent equiv s u) :
    AnyState.Equivalent equiv u s := by
  match s, u, h with
  | none, none, _ => trivial
  | some ⟨t, a⟩, some ⟨_, b⟩, ⟨rfl, hab⟩ => exact ⟨rfl, hs t a b hab⟩

/-- [any.class.general]/1: state equivalence is transitive when value
equivalence is. -/
theorem AnyState.Equivalent.trans {Ty : Type} {Val : Ty → Type}
    {equiv : ∀ t, Val t → Val t → Prop} (ht : ∀ t a b c, equiv t a b → equiv t b c → equiv t a c)
    {s u w : AnyState Ty Val} (h₁ : AnyState.Equivalent equiv s u)
    (h₂ : AnyState.Equivalent equiv u w) : AnyState.Equivalent equiv s w := by
  match s, u, w, h₁, h₂ with
  | none, none, none, _, _ => trivial
  | some ⟨t, a⟩, some ⟨_, b⟩, some ⟨_, c⟩, ⟨rfl, hab⟩, ⟨rfl, hbc⟩ => exact ⟨rfl, ht t a b c hab hbc⟩

/-- [any.class.general]/3: an implementation's small-object optimization:
which contained types are stored in an internal buffer rather than in
dynamically allocated memory. "Any such small-object optimization shall only
be applied to types `T` for which `is_nothrow_move_constructible_v<T>` is
`true`." (That implementations *should* avoid dynamic allocation for small
values is a recommendation and imposes no constraint.) -/
structure AnyStorageImpl {Ty : Type} (T : Traits Ty) where
  /-- Whether a contained value of this type is stored in the internal buffer. -/
  storedInline : Ty → Bool
  /-- The normative restriction. -/
  inline_nothrow_move : ∀ t, storedInline t = true → T.isNothrowMoveConstructible t = true

/-- [any.class.general]/3: a type that is not nothrow move constructible is
never stored in the internal buffer. -/
theorem AnyStorageImpl.not_inline {Ty : Type} {T : Traits Ty} (I : AnyStorageImpl T) (t : Ty)
    (h : T.isNothrowMoveConstructible t = false) : I.storedInline t = false := by
  cases hs : I.storedInline t with
  | false => rfl
  | true => rw [I.inline_nothrow_move t hs] at h; cases h

/-! ## [any.bad.any.cast] -/

/-- [any.bad.any.cast]: `class bad_any_cast : public bad_cast`. -/
theorem badAnyCast_base : LibException.badAnyCast.base = some .badCast := rfl

/-- [any.bad.any.cast]/2: `bad_any_cast::what()` returns an
implementation-defined NTBS (it is `noexcept` and overrides
`exception::what`; unlike the `constexpr` `what` functions of this unit no
encoding is prescribed). -/
structure BadAnyCastImpl where
  what : Ntbs

/-- [any.bad.any.cast]: `const char* what() const noexcept override;` — not
`constexpr`. -/
def badAnyCastWhatProps : DeclProps where
  noexcept := true
  constexpr := false

/-! ## [any.cons], [any.assign], [any.modifiers]: declaration properties -/

section Props
variable {Ty : Type} [DecidableEq Ty] (T : Traits Ty)

/-- [any.cons]: `constexpr any() noexcept;`. -/
def anyDefaultCtorProps : DeclProps where
  noexcept := true

/-- [any.cons]: `any(const any& other);` — neither `noexcept` nor
`constexpr`. -/
def anyCopyCtorProps : DeclProps where
  constexpr := false

/-- [any.cons]: `any(any&& other) noexcept;`. -/
def anyMoveCtorProps : DeclProps where
  noexcept := true
  constexpr := false

/-- [any.cons]/5–6: `template<class T> any(T&& value)`. Let `VT` be
`decay_t<T>`. *Constraints*: `VT` is not the same type as `any`, `VT` is not
a specialization of `in_place_type_t`, and `is_copy_constructible_v<VT>` is
`true`. (`anyTy` is the type `any`.) -/
def anyValueCtorProps (anyTy argTy : Ty) : DeclProps where
  participates :=
    let vt := T.decay argTy
    vt != anyTy && !T.isInPlaceTypeSpec vt && T.isCopyConstructible vt
  constexpr := false

/-- [any.cons]/10–11, /16–17 and [any.modifiers]/1–2, /9–10: the in-place
constructors `explicit any(in_place_type_t<T>, Args&&...)`,
`explicit any(in_place_type_t<T>, initializer_list<U>, Args&&...)` and the
two `emplace` overloads. Let `VT` be `decay_t<T>`. *Constraints*:
`is_copy_constructible_v<VT>` and `is_constructible_v<VT, Args...>`
(resp. `is_constructible_v<VT, initializer_list<U>&, Args...>`; `il` is
`some U` for the `initializer_list` forms). -/
def anyInPlaceProps (isCtor : Bool) (t : Ty) (il : Option Ty) (args : List Ty) : DeclProps where
  participates :=
    let vt := T.decay t
    T.isCopyConstructible vt &&
      T.isConstructible vt (match il with
        | none => args
        | some u => T.initListLRef u :: args)
  explicit := isCtor
  constexpr := false

/-- [any.cons]/7, /12, /18, [any.assign]/9, [any.modifiers]/3, /11
(*Preconditions*): `VT` meets the *Cpp17CopyConstructible* requirements
([utility.arg.requirements]); violating a precondition is undefined
behavior ([structure.specifications]). -/
def anyVTPrecondition (meetsCpp17CopyConstructible : Ty → Bool) (t : Ty) : BehaviorClass :=
  if meetsCpp17CopyConstructible (T.decay t) then .defined else .undefined

/-- [any.assign]: `any& operator=(const any& rhs);`. -/
def anyCopyAssignProps : DeclProps where
  constexpr := false

/-- [any.assign]: `any& operator=(any&& rhs) noexcept;`. -/
def anyMoveAssignProps : DeclProps where
  noexcept := true
  constexpr := false

/-- [any.assign]/7–8: `template<class T> any& operator=(T&& rhs)`. Let `VT`
be `decay_t<T>`. *Constraints*: `VT` is not the same type as `any` and
`is_copy_constructible_v<VT>` is `true`. -/
def anyValueAssignProps (anyTy argTy : Ty) : DeclProps where
  participates :=
    let vt := T.decay argTy
    vt != anyTy && T.isCopyConstructible vt
  constexpr := false

/-- [any.cons]/6 vs [any.assign]/8: whenever the converting constructor
participates for an argument type, so does the converting assignment. -/
theorem anyValueAssign_of_valueCtor (anyTy argTy : Ty)
    (h : (anyValueCtorProps T anyTy argTy).participates = true) :
    (anyValueAssignProps T anyTy argTy).participates = true := by
  simp only [anyValueCtorProps, anyValueAssignProps, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.2⟩

/-- [any.modifiers], [any.observers], [any.nonmembers]: `reset`, member and
non-member `swap`, `has_value`, `type` are all `noexcept` (and not
`constexpr`). -/
def anyNoexceptMemberProps : DeclProps where
  noexcept := true
  constexpr := false

end Props

/-! ## Value-level model -/

/-- The operations on contained values that `any` performs
([any.cons]/2–4). `any` requires contained types to be copy constructible,
so both are available for every type. -/
structure AnyOps (ε : Type) {Ty : Type} (Val : Ty → Type) where
  /-- Direct-initialization of a `T` from `const T&`; may throw. -/
  copyConstruct : ∀ t, Val t → Except ε (Val t)
  /-- Construction of a `T` from the contained value considered as an
  rvalue ([any.cons]/4). Since `any(any&&)` is `noexcept`, an exception here
  would call `std::terminate` ([except.spec]); only the non-throwing outcome
  is modeled. -/
  moveConstruct : ∀ t, Val t → Val t

namespace AnyState
variable {Ty : Type} {Val : Ty → Type} {ε : Type}

/-- [any.observers]/1: `has_value()` returns `true` if `*this` contains an
object, otherwise `false`. -/
def hasValue (s : AnyState Ty Val) : Bool := s.isSome

/-- [any.observers]/2: `type()` returns `typeid(T)` if `*this` has a
contained value of type `T`, otherwise `typeid(void)`. The `type_info`
objects are represented by the type they describe, `none` standing for
`typeid(void)`. -/
def type (s : AnyState Ty Val) : Option Ty := s.map (·.1)

/-- [any.observers]/1–2: `type()` is `typeid(void)` exactly when
`has_value()` is `false`. -/
theorem type_eq_void_iff (s : AnyState Ty Val) : s.type = none ↔ s.hasValue = false := by
  cases s <;> simp [type, hasValue]

/-- [any.cons]/1: `constexpr any() noexcept;`. -/
def defaultCtor : AnyState Ty Val := none

/-- [any.cons]/1: *Postconditions*: `has_value()` is `false`. -/
theorem defaultCtor_ensures : (defaultCtor : AnyState Ty Val).hasValue = false := rfl

/-- [any.cons]/8–9, /13–15, /19–21: the converting and in-place
constructors: the new object contains an object of type `VT` initialized
from the arguments (`init` is the outcome of that initialization); throws
any exception thrown by the selected constructor of `VT`. -/
def initCtor (vt : Ty) (init : Except ε (Val vt)) : Except ε (AnyState Ty Val) :=
  init.map fun a => some ⟨vt, a⟩

/-- [any.cons]/14, /20: *Postconditions*: `*this` contains a value of type
`VT`. -/
theorem initCtor_ensures (vt : Ty) (init : Except ε (Val vt)) (s : AnyState Ty Val)
    (h : initCtor vt init = .ok s) : s.hasValue = true ∧ s.type = some vt := by
  cases init with
  | error e => simp [initCtor, Except.map] at h
  | ok a =>
    simp only [initCtor, Except.map, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩

/-- [any.cons]/9, /15, /21: the constructor throws exactly the exceptions
of the selected constructor of `VT`. -/
theorem initCtor_throws (vt : Ty) (init : Except ε (Val vt)) (e : ε) :
    initCtor (Ty := Ty) vt init = .error e ↔ init = .error e := by
  cases init <;> simp [initCtor, Except.map]

/-- [any.cons]/2–3: `any(const any& other)`: if `other.has_value()` is
`false`, constructs an object that has no value; otherwise equivalent to
`any(in_place_type<T>, any_cast<const T&>(other))` where `T` is the type of
the contained value. Throws any exception arising from the selected
constructor for the contained value. -/
def copyCtor (ops : AnyOps ε Val) : AnyState Ty Val → Except ε (AnyState Ty Val)
  | none => .ok none
  | some ⟨t, a⟩ => initCtor t (ops.copyConstruct t a)

/-- [any.cons]/2: a successful copy has the same type as the source, and no
value iff the source has none. -/
theorem copyCtor_type (ops : AnyOps ε Val) (other s : AnyState Ty Val)
    (h : copyCtor ops other = .ok s) : s.type = other.type := by
  match other with
  | none => simp [copyCtor] at h; subst h; rfl
  | some ⟨t, a⟩ => exact (initCtor_ensures t _ s h).2

/-- [any.cons]/2: if copy construction of each contained value yields an
equivalent value, the copy's state is equivalent to the source's. -/
theorem copyCtor_equivalent (ops : AnyOps ε Val) (equiv : ∀ t, Val t → Val t → Prop)
    (hc : ∀ t a b, ops.copyConstruct t a = .ok b → equiv t b a) (other s : AnyState Ty Val)
    (h : copyCtor ops other = .ok s) : Equivalent equiv s other := by
  match other with
  | none => simp [copyCtor] at h; subst h; trivial
  | some ⟨t, a⟩ =>
    cases hcc : ops.copyConstruct t a with
    | error e => simp [copyCtor, initCtor, Except.map, hcc] at h
    | ok b =>
      simp only [copyCtor, initCtor, Except.map, hcc, Except.ok.injEq] at h
      subst h; exact ⟨rfl, hc t a b hcc⟩

/-- [any.cons]/4: `any(any&& other) noexcept`: if `other.has_value()` is
`false`, constructs an object that has no value. Otherwise constructs an
object that contains either the contained value of `other`, or an object of
the same type constructed from the contained value of `other` considering
that contained value as an rvalue. (Which of the two is not specified; the
state `other` is left in is not specified either.) -/
def MoveCtorSpec (ops : AnyOps ε Val) (other result : AnyState Ty Val) : Prop :=
  match other with
  | none => result = none
  | some ⟨t, a⟩ => result = some ⟨t, a⟩ ∨ result = some ⟨t, ops.moveConstruct t a⟩

/-- [any.cons]/4: the choice between the two permitted results is
unspecified behavior when the contained value is present. -/
def moveCtorBehavior (other : AnyState Ty Val) : BehaviorClass :=
  if other.hasValue then .unspecified else .defined

/-- [any.cons]/4: the move-constructed object has the type of the source's
contained value. -/
theorem MoveCtorSpec.type_eq {ops : AnyOps ε Val} {other result : AnyState Ty Val}
    (h : MoveCtorSpec ops other result) : result.type = other.type := by
  match other with
  | none => simp [MoveCtorSpec] at h; subst h; rfl
  | some ⟨t, a⟩ => rcases h with h | h <;> (subst h; rfl)

/-- [any.cons]/4: the move-constructed state is equivalent to the source's
original state when move construction preserves value equivalence. -/
theorem MoveCtorSpec.equivalent {ops : AnyOps ε Val} {equiv : ∀ t, Val t → Val t → Prop}
    (hr : ∀ t a, equiv t a a) (hm : ∀ t a, equiv t (ops.moveConstruct t a) a)
    {other result : AnyState Ty Val} (h : MoveCtorSpec ops other result) :
    Equivalent equiv result other := by
  match other with
  | none => simp [MoveCtorSpec] at h; subst h; trivial
  | some ⟨t, a⟩ =>
    rcases h with h | h <;> subst h
    · exact ⟨rfl, hr t a⟩
    · exact ⟨rfl, hm t a⟩

/-- [any.modifiers]/17–18: `void reset() noexcept`. *Effects*: if
`has_value()` is `true`, destroys the contained value. Returns the new
state and the destroyed value, if any. -/
def reset (s : AnyState Ty Val) : AnyState Ty Val × Option (Σ t : Ty, Val t) := (none, s)

/-- [any.modifiers]/18: *Postconditions*: `has_value()` is `false`. -/
theorem reset_ensures (s : AnyState Ty Val) : s.reset.1.hasValue = false := rfl

/-- [any.modifiers]/17: `reset` destroys a value iff `has_value()` was
`true`, and it is the contained value. -/
theorem reset_destroys (s : AnyState Ty Val) : s.reset.2.isSome = s.hasValue ∧ s.reset.2 = s :=
  ⟨rfl, rfl⟩

/-- [any.cons]/22: `~any()`: *Effects*: as if by `reset()`; the destroyed
contained value, if any. -/
def dtorDestroys (s : AnyState Ty Val) : Option (Σ t : Ty, Val t) := s.reset.2

/-- [any.modifiers]/19: `void swap(any& rhs) noexcept`: exchanges the
states of `*this` and `rhs`. -/
def swap (self rhs : AnyState Ty Val) : AnyState Ty Val × AnyState Ty Val := (rhs, self)

/-- [any.modifiers]/19: swapping twice restores both states. -/
theorem swap_swap (a b : AnyState Ty Val) : swap (swap a b).1 (swap a b).2 = (a, b) := rfl

/-- [any.modifiers]/4–8, /12–16: `emplace<T>(args...)` (both overloads):
calls `reset()`, then direct-non-list-initializes the contained value of
type `VT` (`init` is the outcome). Returns the new state together with
either a reference to (here: the value of) the new contained value, or the
exception thrown by the selected constructor of `VT`. *Remarks*: if an
exception is thrown during the call to `VT`'s constructor, `*this` does not
contain a value, and any previously contained value has been destroyed. -/
def emplace (vt : Ty) (init : Except ε (Val vt)) (s : AnyState Ty Val) :
    AnyState Ty Val × Except ε (Val vt) :=
  match init with
  | .ok a => (some ⟨vt, a⟩, .ok a)
  | .error e => (s.reset.1, .error e)

/-- [any.modifiers]/5–6, /13–14: if `emplace` returns, `*this` contains a
value (of type `VT`), and the returned reference denotes it. -/
theorem emplace_ensures (vt : Ty) (init : Except ε (Val vt)) (s : AnyState Ty Val) (a : Val vt)
    (h : (emplace vt init s).2 = .ok a) :
    (emplace vt init s).1 = some ⟨vt, a⟩ ∧ (emplace vt init s).1.hasValue = true := by
  cases init with
  | error e => simp [emplace] at h
  | ok b => simp only [emplace, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩

/-- [any.modifiers]/8, /16: if `VT`'s constructor throws, `*this` does not
contain a value (whatever it contained before). -/
theorem emplace_throws (vt : Ty) (init : Except ε (Val vt)) (s : AnyState Ty Val) (e : ε)
    (h : (emplace vt init s).2 = .error e) :
    (emplace vt init s).1.hasValue = false ∧ init = .error e := by
  cases init with
  | ok b => simp [emplace] at h
  | error e' => simp only [emplace, Except.error.injEq] at h; subst h; exact ⟨rfl, rfl⟩

/-- [any.assign]/1–3: `any& operator=(const any& rhs)`: as if by
`any(rhs).swap(*this)`; no effects if an exception is thrown; throws any
exceptions arising from the copy constructor for the contained value.
Returns the new state of `*this` (to which the returned `*this` refers). -/
def copyAssign (ops : AnyOps ε Val) (self rhs : AnyState Ty Val) : Effect ε (AnyState Ty Val) :=
  match copyCtor ops rhs with
  | .ok tmp => ((swap tmp self).2, none)
  | .error e => (self, some e)

/-- [any.assign]/1: no effects if an exception is thrown. -/
theorem copyAssign_throws (ops : AnyOps ε Val) (self rhs : AnyState Ty Val) (e : ε)
    (h : (copyAssign ops self rhs).2 = some e) : (copyAssign ops self rhs).1 = self := by
  unfold copyAssign at h ⊢
  split <;> simp_all

/-- [any.assign]/1: after a successful copy assignment `*this` has the type
`rhs` has. -/
theorem copyAssign_type (ops : AnyOps ε Val) (self rhs : AnyState Ty Val)
    (h : (copyAssign ops self rhs).2 = none) : (copyAssign ops self rhs).1.type = rhs.type := by
  cases hc : copyCtor ops rhs with
  | error e => simp [copyAssign, hc] at h
  | ok tmp =>
    simp only [copyAssign, hc, swap]
    exact copyCtor_type ops rhs tmp hc

/-- [any.assign]/4, /6: `any& operator=(any&& rhs) noexcept`: as if by
`any(std::move(rhs)).swap(*this)`: `post` is the new state of `*this`. -/
def MoveAssignSpec (ops : AnyOps ε Val) (self rhs post : AnyState Ty Val) : Prop :=
  ∃ tmp, MoveCtorSpec ops rhs tmp ∧ post = (swap tmp self).2

/-- [any.assign]/5: *Postconditions*: the state of `*this` is equivalent to
the original state of `rhs`. -/
theorem MoveAssignSpec.ensures {ops : AnyOps ε Val} {equiv : ∀ t, Val t → Val t → Prop}
    (hr : ∀ t a, equiv t a a) (hm : ∀ t a, equiv t (ops.moveConstruct t a) a)
    {self rhs post : AnyState Ty Val} (h : MoveAssignSpec ops self rhs post) :
    Equivalent equiv post rhs := by
  obtain ⟨tmp, hmc, rfl⟩ := h
  exact hmc.equivalent hr hm

/-- [any.assign]/10–12: `template<class T> any& operator=(T&& rhs)`:
constructs an object `tmp` of type `any` that contains an object of type
`VT` direct-initialized with `std::forward<T>(rhs)`, and `tmp.swap(*this)`;
no effects if an exception is thrown; throws any exception thrown by the
selected constructor of `VT`. -/
def valueAssign (vt : Ty) (init : Except ε (Val vt)) (self : AnyState Ty Val) :
    Effect ε (AnyState Ty Val) :=
  match initCtor vt init with
  | .ok tmp => ((swap tmp self).2, none)
  | .error e => (self, some e)

/-- [any.assign]/10: on success `*this` contains the `VT` object; on an
exception there are no effects. -/
theorem valueAssign_spec (vt : Ty) (init : Except ε (Val vt)) (self : AnyState Ty Val) :
    (∀ a, init = .ok a → valueAssign vt init self = (some ⟨vt, a⟩, none)) ∧
    (∀ e, init = .error e → valueAssign vt init self = (self, some e)) := by
  constructor
  · rintro a rfl; simp [valueAssign, initCtor, Except.map, swap]
  · rintro e rfl; simp [valueAssign, initCtor, Except.map]

end AnyState

/-! ## [any.nonmembers] -/

section Nonmembers
variable {Ty : Type} [DecidableEq Ty] {Val : Ty → Type} {ε : Type}

/-- [any.nonmembers]/1: `void swap(any& x, any& y) noexcept`: equivalent to
`x.swap(y)`. -/
def anySwap (x y : AnyState Ty Val) : AnyState Ty Val × AnyState Ty Val := AnyState.swap x y

/-- [any.nonmembers]/2–3: `make_any<T>(args...)` and
`make_any<T>(il, args...)`: equivalent to
`return any(in_place_type<T>, std::forward<Args>(args)...);` resp.
`return any(in_place_type<T>, il, std::forward<Args>(args)...);`. `vt` is
`decay_t<T>` and `init` the outcome of initializing the `VT`. -/
def makeAny (vt : Ty) (init : Except ε (Val vt)) : Except ε (AnyState Ty Val) :=
  AnyState.initCtor vt init

/-- [any.nonmembers]/2–3: `make_any` is well-formed exactly when the
in-place constructor it calls participates in overload resolution (that
constructor is its only viable candidate for an `in_place_type_t<T>` first
argument). -/
def makeAnyConformance (T : Traits Ty) (t : Ty) (il : Option Ty) (args : List Ty) : Conformance :=
  if (anyInPlaceProps T true t il args).participates then .wellFormed else .illFormed

/-- [any.nonmembers]/9–10: `any_cast<T>(const any*)` / `any_cast<T>(any*)`
(both `noexcept`): if `operand != nullptr && operand->type() == typeid(T)`,
a pointer to the object contained by `operand`; otherwise `nullptr`. The
pointer operand is `none` for a null pointer; the result is `none` for
`nullptr`. -/
def anyCastPtr (operand : Option (AnyState Ty Val)) (t : Ty) : Option (Val t) :=
  match operand with
  | some (some ⟨u, a⟩) => if h : u = t then some (h ▸ a) else none
  | _ => none

/-- [any.nonmembers]/9: *Mandates* of the pointer overloads:
`is_void_v<T>` is `false`. -/
def anyCastPtrProps (T : Traits Ty) (t : Ty) : DeclProps where
  mandates := !T.isVoid t
  noexcept := true
  constexpr := false

/-- [any.nonmembers]/10, [any.observers]/3: the pointer `any_cast` returns
non-null iff the operand is non-null and its `type()` is `typeid(T)` — the
runtime query against a type that the note in [any.observers]/3 describes. -/
theorem anyCastPtr_isSome_iff (operand : Option (AnyState Ty Val)) (t : Ty) :
    (anyCastPtr operand t).isSome ↔ ∃ s, operand = some s ∧ s.type = some t := by
  match operand with
  | none => simp [anyCastPtr]
  | some none => simp [anyCastPtr, AnyState.type]
  | some (some ⟨u, a⟩) =>
    by_cases h : u = t
    · subst h; simp [anyCastPtr, AnyState.type]
    · simp [anyCastPtr, AnyState.type, h]

/-- The three reference `any_cast` overloads of [any.nonmembers]/4–7, by
operand type. -/
inductive AnyCastOverload where
  /-- `T any_cast(const any& operand)` -/
  | constLRef
  /-- `T any_cast(any& operand)` -/
  | lref
  /-- `T any_cast(any&& operand)` -/
  | rvalue
  deriving Repr, DecidableEq

/-- [any.nonmembers]/4–5: let `U` be `remove_cvref_t<T>`. *Mandates*: for
the first overload `is_constructible_v<T, const U&>`, for the second
`is_constructible_v<T, U&>`, for the third `is_constructible_v<T, U>`. -/
def anyCastProps (T : Traits Ty) (o : AnyCastOverload) (t : Ty) : DeclProps where
  mandates :=
    let u := T.removeCvref t
    T.isConstructible t [match o with
      | .constLRef => T.constLRef u
      | .lref => T.lref u
      | .rvalue => u]
  constexpr := false

/-- [any.nonmembers]/6–7: `any_cast<T>(operand)`. Let `U` be
`remove_cvref_t<T>` (`typeid(remove_reference_t<T>)` is `typeid(U)`, since
`typeid` ignores cv-qualification, [expr.typeid]). Throws `bad_any_cast` if
`operand.type() != typeid(remove_reference_t<T>)`; otherwise returns
`static_cast<T>(*any_cast<U>(&operand))` (or of `std::move` of it for the
third overload) — `cast` models that `static_cast<T>`. -/
def anyCast {R : Type} (u : Ty) (cast : Val u → R) (operand : AnyState Ty Val) :
    Except LibException R :=
  match anyCastPtr (some operand) u with
  | some a => .ok (cast a)
  | none => .error .badAnyCast

/-- [any.nonmembers]/7: `any_cast` throws (`bad_any_cast`) exactly when
`operand.type() != typeid(U)`. -/
theorem anyCast_throws_iff {R : Type} (u : Ty) (cast : Val u → R) (operand : AnyState Ty Val) :
    anyCast u cast operand = .error .badAnyCast ↔ operand.type ≠ some u := by
  have h := anyCastPtr_isSome_iff (some operand) u
  unfold anyCast
  cases hp : anyCastPtr (some operand) u with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, Option.some.injEq, exists_eq_left',
      false_iff] at h
    simp [h]
  | some a =>
    simp only [hp, Option.isSome_some, Option.some.injEq, exists_eq_left', true_iff] at h
    simp [h]

/-- [any.nonmembers]/6: when it does not throw, `any_cast<T>` returns the
cast of the object the pointer overload `any_cast<U>(&operand)` points
to. -/
theorem anyCast_ok_iff {R : Type} (u : Ty) (cast : Val u → R) (operand : AnyState Ty Val) (r : R) :
    anyCast u cast operand = .ok r ↔ ∃ a, anyCastPtr (some operand) u = some a ∧ cast a = r := by
  unfold anyCast
  cases anyCastPtr (some operand) u <;> simp

/-- [any.bad.any.cast]/1: objects of type `bad_any_cast` are thrown by a
failed `any_cast`: it is the only exception the reference `any_cast` itself
throws. -/
theorem anyCast_error {R : Type} (u : Ty) (cast : Val u → R) (operand : AnyState Ty Val)
    (e : LibException) (h : anyCast u cast operand = .error e) : e = .badAnyCast := by
  unfold anyCast at h
  split at h <;> simp_all

/-- [any.class.general]/2: the `any_cast` functions provide type-safe
access to the contained value: a successful pointer cast to `t` yields
exactly the contained value, and the state then holds type `t`. -/
theorem anyCastPtr_typeSafe (s : AnyState Ty Val) (t : Ty) (a : Val t) :
    anyCastPtr (some s) t = some a ↔ s = some ⟨t, a⟩ := by
  match s with
  | none => simp [anyCastPtr]
  | some ⟨u, b⟩ =>
    by_cases h : u = t
    · subst h; simp [anyCastPtr]
    · simp only [anyCastPtr, h, dite_false, Option.some.injEq]
      constructor
      · intro hh; cases hh
      · intro hh; exact absurd (congrArg Sigma.fst hh) h

end Nonmembers

/-! ## Examples ([any.general]/2, [any.nonmembers]/8, /11) -/

/-- The types used by the example in [any.nonmembers]/8. -/
inductive ExTy where
  | int | double | cstr | string
  deriving Repr, DecidableEq

/-- Values of the example types. -/
abbrev ExVal : ExTy → Type
  | .int => Int
  | .double => Int
  | .cstr => String
  | .string => String

/-- `any x(5);` — `x` holds `int`. -/
def exX5 : AnyState ExTy ExVal := some ⟨.int, (5 : Int)⟩

/-- [any.nonmembers]/8: `assert(any_cast<int>(x) == 5);` -/
example : anyCast (R := Int) .int id exX5 = .ok 5 := rfl

/-- [any.general]/2: `5` is held strictly as an `int`: it is not accessible
as another type. -/
example : anyCast (R := Int) .double id exX5 = .error .badAnyCast ∧
    anyCast (R := String) .string id exX5 = .error .badAnyCast := ⟨rfl, rfl⟩

/-- [any.nonmembers]/8: `any_cast<int&>(x) = 10; assert(any_cast<int>(x) == 10);`
— writing through the reference replaces the contained value. -/
example : anyCast (R := Int) .int id
    (exX5.bind fun _ => (some ⟨.int, (10 : Int)⟩ : AnyState ExTy ExVal)) = .ok 10 := rfl

/-- [any.nonmembers]/8: `x = "Meow";` — `x` holds `const char*`; then
`x = string("Meow")` — `x` holds `string`. -/
example :
    let x1 := (AnyState.valueAssign (ε := Empty) ExTy.cstr (.ok "Meow") exX5).1
    let x2 := (AnyState.valueAssign (ε := Empty) ExTy.string (.ok "Meow") x1).1
    x1.type = some .cstr ∧ anyCast (R := String) .cstr id x1 = .ok "Meow" ∧
    x2.type = some .string ∧ anyCast (R := String) .string id x2 = .ok "Meow" ∧
    anyCast (R := String) .cstr id x2 = .error .badAnyCast := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [any.nonmembers]/11: `is_string(operand)` is
`any_cast<string>(&operand) != nullptr`. -/
def exIsString (operand : AnyState ExTy ExVal) : Bool :=
  (anyCastPtr (some operand) ExTy.string).isSome

#guard exIsString (some ⟨.string, "Meow"⟩)
#guard !exIsString exX5
#guard !exIsString none
#guard (AnyState.type (none : AnyState ExTy ExVal)) == none
#guard (AnyState.emplace (ε := String) ExTy.int (.error "boom") exX5).1.hasValue == false

end CppStd.Utilities.Part04
