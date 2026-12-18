import CppStd.Utilities.Part03.Types

/-!
# [optional.optional] Class template `optional`: state, constructors, destructor

The abstract state of an `optional<T>` object is `Option α`, where `α` is the
type of abstract values of `T`. The operations of `T` that the draft invokes
(constructors, assignment, `swap`) are parameters: they may throw, and they
say what state they leave their operands in, so that the draft's statements
about exception safety can be stated and proved.
-/

namespace CppStd.Utilities.Part03

variable {ε α β ρ σ : Type}

/-! ## [optional.general], [optional.optional.general] -/

/-- [optional.general]/1, [optional.optional.general]/1: the abstract state
of an optional object: it either contains a value (its member *val* is
active, holding the *contained value*) or it does not. The initialization
state of the contained object is tracked by the optional object itself. -/
abbrev Optional (α : Type) := Option α

/-- [optional.optional.general]/1: an instance of `optional<T>` *contains a
value* when and only when its member *val* is active. -/
abbrev hasValue (o : Optional α) : Bool := o.isSome

/-- [optional.optional.general]/1: the *contained value* *val*, if any. -/
abbrev containedValue (o : Optional α) : Option α := o

/-- [optional.optional.general]/1: an optional object contains a value
exactly when there is a contained value. -/
theorem hasValue_iff (o : Optional α) : hasValue o = true ↔ ∃ a, containedValue o = some a := by
  cases o <;> simp

/-- [optional.general]/1: the optional object "contains the storage for
another object": the lifetime of the contained object is nested within
([intro.object]) that of the optional object. The events of that lifetime
are the calls recorded below. -/
inductive Obj where
  /-- `*this` (its *val*). -/
  | self
  /-- The other operand `rhs` (its *val*). -/
  | rhs
  deriving Repr, DecidableEq

/-- The operations of `T` an `optional<T>` member performs on a contained
value. -/
inductive Op where
  /-- Direct-non-list-initialization of *val* (a constructor of `T`). -/
  | construct
  /-- `val.T::~T()`. -/
  | destroy
  /-- Assignment to *val*. -/
  | assign
  /-- `swap(val, rhs.val)`. -/
  | swap
  deriving Repr, DecidableEq

/-- One operation on the contained value of one of the operands. -/
structure Call where
  op : Op
  target : Obj
  deriving Repr, DecidableEq

/-- The outcome of evaluating a member function: the operations on contained
values it performed, in order (*Effects*), the resulting state of its
operands (*Postconditions*, also on exceptional exit), and either its result
(*Returns*) or the exception it exits with (*Throws*). -/
structure Outcome (ε σ ρ : Type) where
  calls : List Call
  state : σ
  result : Except ε ρ

/-- The exception an evaluation exits with, if any. -/
def Outcome.threw (o : Outcome ε σ ρ) : Option ε :=
  match o.result with
  | .error e => some e
  | .ok _ => none

/-- The returned value, if the evaluation returned normally. -/
def Outcome.returned (o : Outcome ε σ ρ) : Option ρ :=
  match o.result with
  | .error _ => none
  | .ok r => some r

/-- [optional.optional.general]/3: two values `x` and `y` of type
`optional<T>` are template-argument-equivalent iff either both have no value
or both have one and the contained values are template-argument-equivalent
(`eqv`, owned by [temp.type]). -/
def templateArgumentEquivalent (eqv : α → α → Prop) : Optional α → Optional α → Prop
  | none, none => True
  | some a, some b => eqv a b
  | _, _ => False

/-- [optional.optional.general]/3, in the draft's wording. -/
theorem templateArgumentEquivalent_iff (eqv : α → α → Prop) (x y : Optional α) :
    templateArgumentEquivalent eqv x y ↔
      (hasValue x = false ∧ hasValue y = false) ∨
      (∃ a b, x = some a ∧ y = some b ∧ eqv a b) := by
  cases x <;> cases y <;> simp [templateArgumentEquivalent]

/-- [optional.optional.general]/3: template-argument-equivalence of
`optional<T>` is an equivalence relation whenever that of `T` is. -/
theorem templateArgumentEquivalent_equivalence {eqv : α → α → Prop} (h : Equivalence eqv) :
    Equivalence (templateArgumentEquivalent eqv) where
  refl x := by cases x <;> simp [templateArgumentEquivalent, h.refl]
  symm {x y} hxy := by
    cases x <;> cases y <;> simp_all [templateArgumentEquivalent]
    exact h.symm hxy
  trans {x y z} hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [templateArgumentEquivalent]
    exact h.trans hxy hyz

/-! ## [optional.ctor] Constructors -/

/-- [optional.ctor]/2–3: `optional() noexcept; optional(nullopt_t) noexcept;`
*Postconditions*: `*this` does not contain a value. *Remarks*: no contained
value is initialized. -/
def defaultCtor : Outcome ε Unit (Optional α) := ⟨[], (), .ok none⟩

/-- [optional.ctor]/2: `*this` does not contain a value. -/
theorem defaultCtor_ensures : (defaultCtor : Outcome ε Unit (Optional α)).returned = some none := rfl

/-- [optional.ctor]/3: no contained value is initialized. -/
theorem defaultCtor_calls : (defaultCtor : Outcome ε Unit (Optional α)).calls = [] := rfl

/-- [optional.ctor]/3: `optional()` and `optional(nullopt_t)` are `noexcept`
and, for every object type `T`, constexpr constructors. -/
def defaultCtorDecl : Decl := { noexcept := true, constexpr := true }

/-- [optional.ctor]/4, /9, /29, /34: construction from another optional
object `rhs` (of `optional<T>` or `optional<U>`). *Effects*: if `rhs`
contains a value, direct-non-list-initializes *val* from it. `init b` is
the selected constructor of `T` applied to the contained value `b` of `rhs`:
it yields the new value or throws, and says what state it leaves `b` in
(for the moving forms). The state component of the outcome is `rhs`
afterwards. -/
def ctorFromOptional (init : β → Except ε α × β) (rhs : Optional β) :
    Outcome ε (Optional β) (Optional α) :=
  match rhs with
  | none => ⟨[], none, .ok none⟩
  | some b =>
    match init b with
    | (.ok a, b') => ⟨[⟨.construct, .self⟩], some b', .ok (some a)⟩
    | (.error e, b') => ⟨[⟨.construct, .self⟩], some b', .error e⟩

/-- [optional.ctor]/4: `optional(const optional& rhs)`: the source is
`const`, so `rhs.val` is left unchanged by `T`'s copy constructor `copy`. -/
def copyCtor (copy : α → Except ε α) (rhs : Optional α) : Outcome ε (Optional α) (Optional α) :=
  ctorFromOptional (fun a => (copy a, a)) rhs

/-- [optional.ctor]/9: `optional(optional&& rhs)`: `move a` is `T`'s move
constructor applied to `std::move(rhs.val)`; it also yields the moved-from
state of `rhs.val`. -/
def moveCtor (move : α → Except ε α × α) (rhs : Optional α) :
    Outcome ε (Optional α) (Optional α) :=
  ctorFromOptional move rhs

/-- [optional.ctor]/29: `optional(const optional<U>& rhs)`: initializes from
`rhs.operator*()`, a `const U&`. -/
def convertingCopyCtor (conv : β → Except ε α) (rhs : Optional β) :
    Outcome ε (Optional β) (Optional α) :=
  ctorFromOptional (fun b => (conv b, b)) rhs

/-- [optional.ctor]/34: `optional(optional<U>&& rhs)`: initializes from
`std::move(rhs).operator*()`. -/
def convertingMoveCtor (conv : β → Except ε α × β) (rhs : Optional β) :
    Outcome ε (Optional β) (Optional α) :=
  ctorFromOptional conv rhs

/-- [optional.ctor]/5, /10, /30, /35 *Postconditions*:
`rhs.has_value() == this->has_value()`. -/
theorem ctorFromOptional_ensures (init : β → Except ε α × β) (rhs : Optional β)
    (o : Optional α) (h : (ctorFromOptional init rhs).result = .ok o) :
    hasValue rhs = hasValue o := by
  unfold ctorFromOptional at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

/-- [optional.ctor]/9, /34: "`rhs.has_value()` is unchanged" — also when the
constructor exits via an exception. -/
theorem ctorFromOptional_rhs_hasValue (init : β → Except ε α × β) (rhs : Optional β) :
    hasValue (ctorFromOptional init rhs).state = hasValue rhs := by
  unfold ctorFromOptional
  split
  · rfl
  · split <;> rfl

/-- [optional.ctor]/6, /11, /31, /36 *Throws*: any exception thrown by the
selected constructor of `T`, and nothing else. -/
theorem ctorFromOptional_throws (init : β → Except ε α × β) (rhs : Optional β) (e : ε) :
    (ctorFromOptional init rhs).threw = some e ↔ ∃ b, rhs = some b ∧ (init b).1 = .error e := by
  unfold ctorFromOptional
  cases rhs with
  | none => simp [Outcome.threw]
  | some b =>
    cases h : init b with
    | mk r b' => cases r <;> simp [Outcome.threw, h]

/-- [optional.ctor]/4, /9: *val* is initialized (one constructor call) iff
`rhs` contains a value. -/
theorem ctorFromOptional_calls (init : β → Except ε α × β) (rhs : Optional β) :
    (ctorFromOptional init rhs).calls =
      if hasValue rhs then [⟨.construct, .self⟩] else [] := by
  unfold ctorFromOptional
  split
  · rfl
  · split <;> rfl

/-- [optional.ctor]/4, /29: the copying forms take `rhs` by reference to
const and leave it unchanged. -/
theorem copyCtor_rhs_unchanged (copy : α → Except ε α) (rhs : Optional α) :
    (copyCtor copy rhs).state = rhs := by
  unfold copyCtor ctorFromOptional
  split
  · rfl
  · rename_i b
    cases h : copy b <;> simp [h]

/-- [optional.ctor]/4–5: when the copy constructor of `T` does not throw,
the new object is engaged iff `rhs` is and holds the copy. -/
theorem copyCtor_ok (copy : α → Except ε α) (rhs : Optional α)
    (h : ∀ a, ∃ a', copy a = .ok a') :
    ∃ o, (copyCtor copy rhs).result = .ok o ∧ hasValue o = hasValue rhs := by
  cases rhs with
  | none => exact ⟨none, rfl, rfl⟩
  | some a =>
    obtain ⟨a', ha⟩ := h a
    exact ⟨some a', by simp [copyCtor, ctorFromOptional, ha], rfl⟩

/-- [optional.ctor]/7: `optional(const optional&)` is defined as deleted
unless `is_copy_constructible_v<T>`; it is trivial if
`is_trivially_copy_constructible_v<T>`. -/
def copyCtorDecl (E : Env) (T : QualType) : Decl :=
  { deleted := !E.isCopyConstructible T
    trivial := E.isTriviallyCopyConstructible T }

/-- [optional.ctor]/8, /12: `optional(optional&&) noexcept(see below)`.
*Constraints*: `is_move_constructible_v<T>`. The exception specification is
`is_nothrow_move_constructible_v<T>`; trivial if
`is_trivially_move_constructible_v<T>`. -/
def moveCtorDecl (E : Env) (T : QualType) : Decl :=
  { participates := E.isMoveConstructible T
    noexcept := E.isNothrowMoveConstructible T
    trivial := E.isTriviallyMoveConstructible T }

/-- [optional.ctor]/14, /19, /24 (value forms): direct-non-list-initializes
*val* from the given arguments. `init` is the outcome of the selected
constructor of `T` on those arguments. -/
def ctorValue (init : Except ε α) : Outcome ε Unit (Optional α) :=
  match init with
  | .ok a => ⟨[⟨.construct, .self⟩], (), .ok (some a)⟩
  | .error e => ⟨[⟨.construct, .self⟩], (), .error e⟩

/-- [optional.ctor]/15, /20, /25 *Postconditions*: `*this` contains a
value. -/
theorem ctorValue_ensures (init : Except ε α) (o : Optional α)
    (h : (ctorValue init).result = .ok o) : hasValue o = true := by
  unfold ctorValue at h
  split at h <;> cases h; rfl

/-- [optional.ctor]/16, /21, /26 *Throws*: any exception thrown by the
selected constructor of `T`. -/
theorem ctorValue_throws (init : Except ε α) (e : ε) :
    (ctorValue init).threw = some e ↔ init = .error e := by
  cases init <;> simp [ctorValue, Outcome.threw]

/-- [optional.ctor]/14: the contained value is the one the selected
constructor produced. -/
theorem ctorValue_value (a : α) :
    (ctorValue (ε := ε) (.ok a)).returned = some (some a) := rfl

/-- [optional.ctor]/13, /17:
`template<class... Args> constexpr explicit optional(in_place_t, Args&&...)`.
*Constraints*: `is_constructible_v<T, Args...>`. *Remarks*: constexpr if
`T`'s selected constructor is. -/
def inPlaceCtorDecl (E : Env) (T : QualType) (Args : List QualType) : Decl :=
  { participates := E.isConstructible T Args
    explicit := true
    constexpr := E.ctorIsConstexpr T Args }

/-- [optional.ctor]/18, /22:
`optional(in_place_t, initializer_list<U> il, Args&&...)`. *Constraints*:
`is_constructible_v<T, initializer_list<U>&, Args...>`. -/
def inPlaceInitListCtorDecl (E : Env) (T U : QualType) (Args : List QualType) : Decl :=
  inPlaceCtorDecl E T (E.initListRef U :: Args)

/-- [optional.ctor]/23: default template argument of `optional(U&&)`:
`U = remove_cv_t<T>`. -/
def valueCtorDefaultArg (T : QualType) : QualType := removeCV T

/-- [optional.ctor]/23, /27:
`template<class U = remove_cv_t<T>> constexpr explicit(see below) optional(U&& v)`.
*Constraints*: `is_constructible_v<T, U>`; `remove_cvref_t<U>` is neither
`in_place_t` nor `optional`; and if `T` is *cv* `bool`, `remove_cvref_t<U>`
is not a specialization of `optional`. `explicit(!is_convertible_v<U, T>)`. -/
def valueCtorDecl (E : Env) (T U : QualType) : Decl :=
  { participates :=
      E.isConstructible T [U] &&
      !E.isInPlaceT (removeCVRef U) &&
      !sameQual (removeCVRef U) (E.optionalOf T) &&
      (!isCvBool T || !E.isOptionalSpec (removeCVRef U))
    explicit := !E.isConvertible U T
    constexpr := E.ctorIsConstexpr T [U] }

/-- [optional.ctor]/28, /32:
`template<class U> constexpr explicit(see below) optional(const optional<U>&)`.
*Constraints*: `is_constructible_v<T, const U&>`, and if `T` is not *cv*
`bool`, *converts-from-any-cvref*`<T, optional<U>>` is false.
`explicit(!is_convertible_v<const U&, T>)`. -/
def convertingCopyCtorDecl (E : Env) (T U : QualType) : Decl :=
  { participates :=
      E.isConstructible T [lref (addConst U)] &&
      (isCvBool T || !E.convertsFromAnyCvref T (E.optionalOf U))
    explicit := !E.isConvertible (lref (addConst U)) T }

/-- [optional.ctor]/33, /37:
`template<class U> constexpr explicit(see below) optional(optional<U>&&)`.
*Constraints*: `is_constructible_v<T, U>`, and if `T` is not *cv* `bool`,
*converts-from-any-cvref*`<T, optional<U>>` is false.
`explicit(!is_convertible_v<U, T>)`. -/
def convertingMoveCtorDecl (E : Env) (T U : QualType) : Decl :=
  { participates :=
      E.isConstructible T [U] &&
      (isCvBool T || !E.convertsFromAnyCvref T (E.optionalOf U))
    explicit := !E.isConvertible U T }

/-- [optional.ctor]/23: `optional<T>(in_place)` is never taken for the
converting constructor `optional(U&&)`. -/
theorem valueCtorDecl_inPlace (E : Env) (T U : QualType)
    (h : E.isInPlaceT (removeCVRef U) = true) : (valueCtorDecl E T U).participates = false := by
  simp [valueCtorDecl, h]

/-- [optional.ctor]/23: `optional(U&&)` does not hijack copy/move
construction. -/
theorem valueCtorDecl_self (E : Env) (T U : QualType)
    (h : sameQual (removeCVRef U) (E.optionalOf T) = true) :
    (valueCtorDecl E T U).participates = false := by
  simp [valueCtorDecl, h]

/-- [optional.ctor]/28, /33: for `optional<bool>` the
*converts-from-any-cvref* condition is waived. -/
theorem convertingCtorDecl_bool (E : Env) (T U : QualType) (h : isCvBool T = true) :
    (convertingCopyCtorDecl E T U).participates = E.isConstructible T [lref (addConst U)] ∧
    (convertingMoveCtorDecl E T U).participates = E.isConstructible T [U] := by
  simp [convertingCopyCtorDecl, convertingMoveCtorDecl, h]

/-! ## [optional.dtor] Destructor -/

/-- [optional.dtor]/1: `~optional()`. *Effects*: if
`is_trivially_destructible_v<T>` is false and `*this` contains a value,
calls `val.T::~T()`. -/
def destructorCalls (triviallyDestructible : Bool) (self : Optional α) : List Call :=
  if !triviallyDestructible && hasValue self then [⟨.destroy, .self⟩] else []

/-- [optional.dtor]/2: if `is_trivially_destructible_v<T>`, the destructor
is trivial. -/
def dtorDecl (E : Env) (T : QualType) : Decl :=
  { trivial := E.isTriviallyDestructible T, noexcept := true }

/-- [optional.dtor]/1–2: a trivial destructor performs no call. -/
theorem destructorCalls_trivial (self : Optional α) : destructorCalls true self = [] := rfl

/-- [optional.dtor]/1: an optional object without a value destroys
nothing. -/
theorem destructorCalls_none (t : Bool) : destructorCalls t (none : Optional α) = [] := by
  cases t <;> rfl

/-! ## Checks -/

section Checks

/-- A throwing "constructor" used in the checks below: fails on 0. -/
private def ctorNZ (n : Nat) : Except String Nat := if n = 0 then .error "zero" else .ok n

#guard (copyCtor ctorNZ (some 3)).returned = some (some 3)
#guard (copyCtor ctorNZ (some 3)).state = some 3
#guard (copyCtor ctorNZ none).returned = some none
#guard (copyCtor ctorNZ none).calls = []
#guard (copyCtor ctorNZ (some 0)).threw = some "zero"
#guard (copyCtor ctorNZ (some 0)).state = some 0
-- Move construction leaves `rhs` engaged, holding its moved-from state.
#guard (moveCtor (fun n => (ctorNZ n, 0)) (some 7)).returned = some (some 7)
#guard (moveCtor (fun n => (ctorNZ n, 0)) (some 7)).state = some 0
#guard (ctorValue (ctorNZ 5)).returned = some (some 5)
#guard (ctorValue (ctorNZ 0)).threw = some "zero"
#guard destructorCalls false (some 1) = [⟨.destroy, .self⟩]
#guard destructorCalls true (some 1) = []

end Checks

end CppStd.Utilities.Part03
