import CppStd.Utilities.Part03.Object

/-!
# [optional.assign], [optional.swap], [optional.mod]

Assignment, `emplace`, `swap` and `reset` of the primary template
`optional<T>`, with the four "effects" tables of [optional.assign] and the
table of [optional.swap] as data, and the draft's exception-safety remarks as
theorems.
-/

namespace CppStd.Utilities.Part03

variable {ε α β ρ σ : Type}

/-! ## `operator=(nullopt_t)`, `reset` -/

/-- [optional.assign]/1, [optional.mod]/1 *Effects*: if `*this` contains a
value, calls `val.T::~T()` to destroy the contained value; otherwise no
effect. -/
def resetCalls (self : Optional α) : List Call :=
  if hasValue self then [⟨.destroy, .self⟩] else []

/-- [optional.assign]/1–3: `optional<T>& operator=(nullopt_t) noexcept`.
The state is `*this` afterwards; *Returns*: `*this`. -/
def assignNullopt (self : Optional α) : Outcome ε (Optional α) Obj :=
  ⟨resetCalls self, none, .ok .self⟩

/-- [optional.mod]/1–2: `void reset() noexcept`. -/
def reset (self : Optional α) : Outcome ε (Optional α) Unit :=
  ⟨resetCalls self, none, .ok ()⟩

/-- [optional.assign]/2 *Postconditions*: `*this` does not contain a value. -/
theorem assignNullopt_ensures (self : Optional α) :
    hasValue (assignNullopt (ε := ε) self).state = false := rfl

/-- [optional.assign]/3 *Returns*: `*this`; `noexcept`: never throws. -/
theorem assignNullopt_returns (self : Optional α) :
    (assignNullopt (ε := ε) self).result = .ok .self := rfl

/-- [optional.mod]/2 *Postconditions*: `*this` does not contain a value. -/
theorem reset_ensures (self : Optional α) : hasValue (reset (ε := ε) self).state = false := rfl

/-- [optional.mod]/1: `reset()` has the effects of `*this = nullopt`. -/
theorem reset_eq_assignNullopt (self : Optional α) :
    (reset (ε := ε) self).calls = (assignNullopt (ε := ε) self).calls ∧
    (reset (ε := ε) self).state = (assignNullopt (ε := ε) self).state := ⟨rfl, rfl⟩

/-- [optional.assign]/1, [optional.mod]/1: "otherwise no effect". -/
theorem resetCalls_none : resetCalls (none : Optional α) = [] := rfl

/-- [optional.assign]/1–3, [optional.mod]: `operator=(nullopt_t)` and
`reset()` are `noexcept`. -/
def assignNulloptDecl : Decl := { noexcept := true }

/-! ## The effects tables of [optional.assign] -/

/-- A cell of Tables [tab:optional.assign.copy], [tab:optional.assign.move],
[tab:optional.assign.copy.templ], [tab:optional.assign.move.templ]. -/
inductive AssignEffect where
  /-- "assigns *src* to *val*". -/
  | assign
  /-- "direct-non-list-initializes *val* with *src*". -/
  | directInit
  /-- "destroys the contained value by calling `val.T::~T()`". -/
  | destroy
  /-- "no effect". -/
  | noEffect
  deriving Repr, DecidableEq

/-- The four assignment operators from an optional object. -/
inductive AssignVariant where
  /-- `operator=(const optional&)`, Table [tab:optional.assign.copy]. -/
  | copy
  /-- `operator=(optional&&)`, Table [tab:optional.assign.move]. -/
  | move
  /-- `operator=(const optional<U>&)`, Table [tab:optional.assign.copy.templ]. -/
  | copyTempl
  /-- `operator=(optional<U>&&)`, Table [tab:optional.assign.move.templ]. -/
  | moveTempl
  deriving Repr, DecidableEq

/-- The source expression *src* appearing in the cells of a table. -/
inductive SourceExpr where
  /-- `rhs.val`. -/
  | rhsVal
  /-- `std::move(rhs.val)`. -/
  | movedRhsVal
  /-- `rhs.operator*()`. -/
  | rhsStar
  /-- `std::move(rhs).operator*()`. -/
  | movedRhsStar
  deriving Repr, DecidableEq

/-- The source expression each table uses. -/
def AssignVariant.source : AssignVariant → SourceExpr
  | .copy => .rhsVal
  | .move => .movedRhsVal
  | .copyTempl => .rhsStar
  | .moveTempl => .movedRhsStar

/-- Whether the source expression is an rvalue, i.e. whether the operation
may modify `rhs`'s contained value. -/
def SourceExpr.isMove : SourceExpr → Bool
  | .rhsVal | .rhsStar => false
  | .movedRhsVal | .movedRhsStar => true

/-- Tables [tab:optional.assign.copy], [tab:optional.assign.move],
[tab:optional.assign.copy.templ], [tab:optional.assign.move.templ]: rows are
"`rhs` contains a value" / "does not", columns "`*this` contains a value" /
"does not". The four tables have the same cells up to the source
expression (`AssignVariant.source`). -/
def assignTable (rhsHas thisHas : Bool) : AssignEffect :=
  match rhsHas, thisHas with
  | true, true => .assign
  | true, false => .directInit
  | false, true => .destroy
  | false, false => .noEffect

/-- The call on a contained value that a table cell stands for. -/
def AssignEffect.calls : AssignEffect → List Call
  | .assign => [⟨.assign, .self⟩]
  | .directInit => [⟨.construct, .self⟩]
  | .destroy => [⟨.destroy, .self⟩]
  | .noEffect => []

/-- [optional.assign]/4, /9, /20, /25 *Effects*: assignment from an
optional object, generically over the four tables. `init b` is the
constructor of `T` applied to the source expression, `assign a b` the
assignment of the source expression to *val* (holding `a`). Each reports the
exception it throws, if any, and the states it leaves its operands in —
"determined by the exception safety guarantee" of the respective operation
of `T` ([optional.assign]/7, /13, /23, /28). The outcome state is
`(*this, rhs)`; *Returns*: `*this`. -/
def assignFrom (init : β → Except ε α × β) (assign : α → β → Option ε × α × β)
    (self : Optional α) (rhs : Optional β) : Outcome ε (Optional α × Optional β) Obj :=
  match rhs, self with
  | some b, some a =>
    match assign a b with
    | (none, a', b') => ⟨[⟨.assign, .self⟩], (some a', some b'), .ok .self⟩
    | (some e, a', b') => ⟨[⟨.assign, .self⟩], (some a', some b'), .error e⟩
  | some b, none =>
    match init b with
    | (.ok a, b') => ⟨[⟨.construct, .self⟩], (some a, some b'), .ok .self⟩
    | (.error e, b') => ⟨[⟨.construct, .self⟩], (none, some b'), .error e⟩
  | none, some _ => ⟨[⟨.destroy, .self⟩], (none, none), .ok .self⟩
  | none, none => ⟨[], (none, none), .ok .self⟩

/-- [optional.assign]/4: `operator=(const optional& rhs)`: `rhs` is const,
so `T`'s copy constructor and copy assignment leave `rhs.val` unchanged. -/
def copyAssign (copy : α → Except ε α) (assign : α → α → Option ε × α)
    (self rhs : Optional α) : Outcome ε (Optional α × Optional α) Obj :=
  assignFrom (fun b => (copy b, b)) (fun a b => ((assign a b).1, (assign a b).2, b)) self rhs

/-- [optional.assign]/9: `operator=(optional&& rhs)`. -/
def moveAssign (move : α → Except ε α × α) (assign : α → α → Option ε × α × α)
    (self rhs : Optional α) : Outcome ε (Optional α × Optional α) Obj :=
  assignFrom move assign self rhs

/-- [optional.assign]/20: `operator=(const optional<U>& rhs)`. -/
def convertingCopyAssign (conv : β → Except ε α) (assign : α → β → Option ε × α)
    (self : Optional α) (rhs : Optional β) : Outcome ε (Optional α × Optional β) Obj :=
  assignFrom (fun b => (conv b, b)) (fun a b => ((assign a b).1, (assign a b).2, b)) self rhs

/-- [optional.assign]/25: `operator=(optional<U>&& rhs)`. -/
def convertingMoveAssign (conv : β → Except ε α × β) (assign : α → β → Option ε × α × β)
    (self : Optional α) (rhs : Optional β) : Outcome ε (Optional α × Optional β) Obj :=
  assignFrom conv assign self rhs

section AssignFrom
variable (init : β → Except ε α × β) (assign : α → β → Option ε × α × β)
  (self : Optional α) (rhs : Optional β)

/-- [optional.assign]/4, /9, /20, /25: the operation performed is the one in
the table cell selected by the two initialization states. -/
theorem assignFrom_calls :
    (assignFrom init assign self rhs).calls = (assignTable (hasValue rhs) (hasValue self)).calls := by
  unfold assignFrom
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · rfl

/-- [optional.assign]/5, /10, /21, /26 *Postconditions*:
`rhs.has_value() == this->has_value()` (on normal return). -/
theorem assignFrom_ensures (h : (assignFrom init assign self rhs).threw = none) :
    hasValue (assignFrom init assign self rhs).state.1 = hasValue rhs := by
  unfold assignFrom at h ⊢
  split
  · split <;> rfl
  · split
    · rfl
    · rename_i h'; simp [h', Outcome.threw] at h
  · rfl
  · rfl

/-- [optional.assign]/6, /11, /22, /27 *Returns*: `*this`. -/
theorem assignFrom_returns (h : (assignFrom init assign self rhs).threw = none) :
    (assignFrom init assign self rhs).result = .ok .self := by
  unfold assignFrom at h ⊢
  split
  · split
    · rfl
    · rename_i h'; simp [h', Outcome.threw] at h
  · split
    · rfl
    · rename_i h'; simp [h', Outcome.threw] at h
  · rfl
  · rfl

/-- [optional.assign]/7, /13, /23, /28 *Remarks*: "If any exception is
thrown, the result of the expression `this->has_value()` remains
unchanged." -/
theorem assignFrom_exception_hasValue (e : ε)
    (h : (assignFrom init assign self rhs).threw = some e) :
    hasValue (assignFrom init assign self rhs).state.1 = hasValue self := by
  unfold assignFrom at h ⊢
  split
  · split <;> rfl
  · split
    · rename_i h'; simp [h', Outcome.threw] at h
    · rfl
  · simp [Outcome.threw] at h
  · rfl

/-- [optional.assign]/9, /25 *Effects*: "The result of the expression
`rhs.has_value()` remains unchanged" — on every exit. -/
theorem assignFrom_rhs_hasValue :
    hasValue (assignFrom init assign self rhs).state.2 = hasValue rhs := by
  unfold assignFrom
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · rfl

/-- *Throws* (implied by [optional.assign]/7, /13): an exception leaves the
operator exactly when the operation of `T` in the selected table cell
throws it. -/
theorem assignFrom_throws (e : ε) :
    (assignFrom init assign self rhs).threw = some e ↔
      (∃ a b, self = some a ∧ rhs = some b ∧ (assign a b).1 = some e) ∨
      (∃ b, self = none ∧ rhs = some b ∧ (init b).1 = .error e) := by
  unfold assignFrom
  cases rhs with
  | none => cases self <;> simp [Outcome.threw]
  | some b =>
    cases self with
    | none =>
      cases h : init b with
      | mk r b' => cases r <;> simp [Outcome.threw, h]
    | some a =>
      cases h : assign a b with
      | mk r p => cases r <;> simp [Outcome.threw, h]

/-- [optional.assign]/13, /23, /28: if an exception is thrown during the
call to `T`'s constructor, `*this` stays disengaged and the state of
`rhs.val` is the one determined by that constructor. -/
theorem assignFrom_ctor_exception (b : β) (e : ε) (hr : rhs = some b) (hs : self = none)
    (h : (init b).1 = .error e) :
    (assignFrom init assign self rhs).state = (none, some (init b).2) := by
  subst hr hs
  unfold assignFrom
  cases h' : init b with
  | mk r b' => cases r <;> simp_all

/-- [optional.assign]/7, /13, /23, /28: if an exception is thrown during the
call to `T`'s assignment, the states of *val* and `rhs.val` are the ones
determined by `T`'s assignment. -/
theorem assignFrom_assign_exception (a : α) (b : β) (hs : self = some a) (hr : rhs = some b) :
    (assignFrom init assign self rhs).state =
      (some (assign a b).2.1, some (assign a b).2.2) := by
  subst hr hs
  unfold assignFrom
  cases h' : assign a b with
  | mk r p => cases p; cases r <;> simp_all

/-- [optional.assign]/4, /20: when neither operand contains a value, or only
`*this` does, no operation of `T` other than (at most) the destructor
runs, so nothing can throw. -/
theorem assignFrom_rhs_none : (assignFrom init assign self none).threw = none := by
  unfold assignFrom; cases self <;> rfl

end AssignFrom

/-- [optional.assign]/4: copy assignment does not modify `rhs`. -/
theorem copyAssign_rhs_unchanged (copy : α → Except ε α) (assign : α → α → Option ε × α)
    (self rhs : Optional α) : (copyAssign copy assign self rhs).state.2 = rhs := by
  unfold copyAssign assignFrom
  cases rhs with
  | none => cases self <;> rfl
  | some b =>
    cases self with
    | none => cases h : copy b <;> simp [h]
    | some a =>
      cases h : assign a b with
      | mk r a' => cases r <;> simp [h]

/-- [optional.assign]/7: "If an exception is thrown during the call to
`T`'s copy constructor, no effect." -/
theorem copyAssign_ctor_exception_no_effect (copy : α → Except ε α)
    (assign : α → α → Option ε × α) (b : α) (e : ε) (h : copy b = .error e) :
    (copyAssign copy assign none (some b)).state = (none, some b) ∧
    (copyAssign copy assign none (some b)).threw = some e := by
  simp [copyAssign, assignFrom, h, Outcome.threw]

/-- [optional.assign]/7: `operator=(const optional&)` is defined as deleted
unless `is_copy_constructible_v<T> && is_copy_assignable_v<T>`; it is
trivial if `is_trivially_copy_constructible_v<T> &&
is_trivially_copy_assignable_v<T> && is_trivially_destructible_v<T>`. -/
def copyAssignDecl (E : Env) (T : QualType) : Decl :=
  { deleted := !(E.isCopyConstructible T && E.isCopyAssignable T)
    trivial := E.isTriviallyCopyConstructible T && E.isTriviallyCopyAssignable T &&
      E.isTriviallyDestructible T }

/-- [optional.assign]/8, /12, /13: `operator=(optional&&) noexcept(see
below)`. *Constraints*: `is_move_constructible_v<T> &&
is_move_assignable_v<T>`. Exception specification:
`is_nothrow_move_assignable_v<T> && is_nothrow_move_constructible_v<T>`.
Trivial if `is_trivially_move_constructible_v<T> &&
is_trivially_move_assignable_v<T> && is_trivially_destructible_v<T>`. -/
def moveAssignDecl (E : Env) (T : QualType) : Decl :=
  { participates := E.isMoveConstructible T && E.isMoveAssignable T
    noexcept := E.isNothrowMoveAssignable T && E.isNothrowMoveConstructible T
    trivial := E.isTriviallyMoveConstructible T && E.isTriviallyMoveAssignable T &&
      E.isTriviallyDestructible T }

/-- The four `is_assignable_v<T&, cv optional<U> &/&&>` conditions shared by
[optional.assign]/19 and /24. -/
def assignableFromAnyOptional (E : Env) (T U : QualType) : Bool :=
  let W := E.optionalOf U
  E.isAssignable (lref T) (lref W) || E.isAssignable (lref T) (rref W) ||
  E.isAssignable (lref T) (lref (addConst W)) || E.isAssignable (lref T) (rref (addConst W))

/-- [optional.assign]/19: `template<class U> optional<T>& operator=(const
optional<U>&)`. *Constraints*: `is_constructible_v<T, const U&>`,
`is_assignable_v<T&, const U&>`, *converts-from-any-cvref*`<T, optional<U>>`
is false, and `T&` is not assignable from any cv/ref form of
`optional<U>`. -/
def convertingCopyAssignDecl (E : Env) (T U : QualType) : Decl :=
  { participates :=
      E.isConstructible T [lref (addConst U)] &&
      E.isAssignable (lref T) (lref (addConst U)) &&
      !E.convertsFromAnyCvref T (E.optionalOf U) &&
      !assignableFromAnyOptional E T U }

/-- [optional.assign]/24: `template<class U> optional<T>&
operator=(optional<U>&&)`. *Constraints*: `is_constructible_v<T, U>`,
`is_assignable_v<T&, U>`, and the same exclusions as /19. -/
def convertingMoveAssignDecl (E : Env) (T U : QualType) : Decl :=
  { participates :=
      E.isConstructible T [U] &&
      E.isAssignable (lref T) U &&
      !E.convertsFromAnyCvref T (E.optionalOf U) &&
      !assignableFromAnyOptional E T U }

/-! ## `operator=(U&&)` -/

/-- [optional.assign]/15–17: `template<class U = remove_cv_t<T>> optional&
operator=(U&& v)`. *Effects*: if `*this` contains a value, assigns
`std::forward<U>(v)` to *val*; otherwise direct-non-list-initializes *val*
with it. The outcome state is `(*this, v)`. -/
def assignValue (init : β → Except ε α × β) (assign : α → β → Option ε × α × β)
    (self : Optional α) (v : β) : Outcome ε (Optional α × β) Obj :=
  match self with
  | some a =>
    match assign a v with
    | (none, a', v') => ⟨[⟨.assign, .self⟩], (some a', v'), .ok .self⟩
    | (some e, a', v') => ⟨[⟨.assign, .self⟩], (some a', v'), .error e⟩
  | none =>
    match init v with
    | (.ok a, v') => ⟨[⟨.construct, .self⟩], (some a, v'), .ok .self⟩
    | (.error e, v') => ⟨[⟨.construct, .self⟩], (none, v'), .error e⟩

/-- [optional.assign]/15: assigning a value behaves as the "`rhs` contains a
value" row of the assignment tables. -/
theorem assignValue_eq_assignFrom (init : β → Except ε α × β)
    (assign : α → β → Option ε × α × β) (self : Optional α) (v : β) :
    (assignValue init assign self v).calls = (assignFrom init assign self (some v)).calls ∧
    (assignValue init assign self v).state.1 = (assignFrom init assign self (some v)).state.1 ∧
    (assignValue init assign self v).threw = (assignFrom init assign self (some v)).threw := by
  unfold assignValue assignFrom
  cases self with
  | none =>
    cases h : init v with
    | mk r b' => cases r <;> simp_all [Outcome.threw]
  | some a =>
    cases h : assign a v with
    | mk r p => cases p; cases r <;> simp_all [Outcome.threw]

/-- [optional.assign]/16 *Postconditions*: `*this` contains a value. -/
theorem assignValue_ensures (init : β → Except ε α × β) (assign : α → β → Option ε × α × β)
    (self : Optional α) (v : β) (h : (assignValue init assign self v).threw = none) :
    hasValue (assignValue init assign self v).state.1 = true := by
  unfold assignValue at h ⊢
  split
  · split <;> rfl
  · split
    · rfl
    · rename_i h'; simp [h', Outcome.threw] at h

/-- [optional.assign]/18 *Remarks*: "If any exception is thrown, the result
of the expression `this->has_value()` remains unchanged." -/
theorem assignValue_exception_hasValue (init : β → Except ε α × β)
    (assign : α → β → Option ε × α × β) (self : Optional α) (v : β) (e : ε)
    (h : (assignValue init assign self v).threw = some e) :
    hasValue (assignValue init assign self v).state.1 = hasValue self := by
  unfold assignValue at h ⊢
  split
  · split <;> rfl
  · split
    · rename_i h'; simp [h', Outcome.threw] at h
    · rfl

/-- [optional.assign]/18 *Remarks*: on an exception from `T`'s constructor
the state of `v` is determined by that constructor; on an exception from
`T`'s assignment the states of *val* and `v` are determined by that
assignment. -/
theorem assignValue_states (init : β → Except ε α × β) (assign : α → β → Option ε × α × β)
    (v : β) :
    (assignValue init assign none v).state.2 = (init v).2 ∧
    ∀ a, (assignValue init assign (some a) v).state =
      (some (assign a v).2.1, (assign a v).2.2) := by
  constructor
  · unfold assignValue
    cases h : init v with
    | mk r v' => cases r <;> simp_all
  · intro a
    unfold assignValue
    cases h : assign a v with
    | mk r p => cases p; cases r <;> simp_all

/-- [optional.assign]/14: *Constraints* of `operator=(U&&)`:
`remove_cvref_t<U>` is not `optional`;
`conjunction_v<is_scalar<T>, is_same<T, decay_t<U>>>` is false;
`is_constructible_v<T, U>`; `is_assignable_v<T&, U>`. -/
def valueAssignDecl (E : Env) (T U : QualType) : Decl :=
  { participates :=
      !sameQual (removeCVRef U) (E.optionalOf T) &&
      !(T.ty.isScalar && sameQual T (E.decay U)) &&
      E.isConstructible T [U] &&
      E.isAssignable (lref T) U }

/-! ## `emplace` -/

/-- [optional.assign]/30, /36 *Effects*: `emplace(args...)` calls
`*this = nullopt`, then direct-non-list-initializes *val* with the
arguments (`init` is the outcome of the selected constructor of `T`).
*Returns*: *val*. -/
def emplace (init : Except ε α) (self : Optional α) : Outcome ε (Optional α) α :=
  match init with
  | .ok a => ⟨resetCalls self ++ [⟨.construct, .self⟩], some a, .ok a⟩
  | .error e => ⟨resetCalls self ++ [⟨.construct, .self⟩], none, .error e⟩

/-- [optional.assign]/31, /37, /32, /38: *Postconditions*: `*this` contains a
value; *Returns*: *val* — the returned reference denotes the new contained
value. -/
theorem emplace_ensures (init : Except ε α) (self : Optional α) (a : α)
    (h : (emplace init self).result = .ok a) :
    (emplace init self).state = some a := by
  unfold emplace at h ⊢
  split
  · simp_all
  · simp at h

/-- [optional.assign]/33, /39 *Throws*: any exception thrown by the selected
constructor of `T`. -/
theorem emplace_throws (init : Except ε α) (self : Optional α) (e : ε) :
    (emplace init self).threw = some e ↔ init = .error e := by
  cases init <;> simp [emplace, Outcome.threw]

/-- [optional.assign]/34, /40 *Remarks*: if an exception is thrown during
the call to `T`'s constructor, `*this` does not contain a value, and the
previous *val* (if any) has been destroyed. -/
theorem emplace_exception (self : Optional α) (e : ε) :
    (emplace (.error e) self).state = none ∧
    (hasValue self = true → ⟨.destroy, .self⟩ ∈ (emplace (.error e) self).calls) := by
  refine ⟨rfl, ?_⟩
  intro h
  simp [emplace, resetCalls, h]

/-- [optional.assign]/30: the previous value is destroyed before the new one
is constructed. -/
theorem emplace_calls (init : Except ε α) (self : Optional α) :
    (emplace init self).calls =
      (assignNullopt (ε := ε) self).calls ++ [⟨.construct, .self⟩] := by
  cases init <;> rfl

/-- [optional.assign]/29: `template<class... Args> T& emplace(Args&&...)`.
*Constraints*: `is_constructible_v<T, Args...>`. -/
def emplaceDecl (E : Env) (T : QualType) (Args : List QualType) : Decl :=
  { participates := E.isConstructible T Args }

/-- [optional.assign]/35: `emplace(initializer_list<U>, Args&&...)`.
*Constraints*: `is_constructible_v<T, initializer_list<U>&, Args...>`. -/
def emplaceInitListDecl (E : Env) (T U : QualType) (Args : List QualType) : Decl :=
  emplaceDecl E T (E.initListRef U :: Args)

/-! ## [optional.swap] -/

/-- A cell of Table [tab:optional.swap]. -/
inductive SwapEffect where
  /-- "calls `swap(val, rhs.val)`". -/
  | swapValues
  /-- "direct-non-list-initializes *val* with `std::move(rhs.val)`, followed
  by `rhs.val.T::~T()`; postcondition is that `*this` contains a value and
  `rhs` does not contain a value". -/
  | moveFromRhs
  /-- "direct-non-list-initializes `rhs.val` with `std::move(val)`, followed
  by `val.T::~T()`; postcondition is that `*this` does not contain a value
  and `rhs` contains a value". -/
  | moveToRhs
  /-- "no effect". -/
  | noEffect
  deriving Repr, DecidableEq

/-- Table [tab:optional.swap] (`optional::swap(optional&)` effects): rows
"`rhs` contains a value" / "does not", columns "`*this` contains a value" /
"does not". -/
def swapTable (rhsHas thisHas : Bool) : SwapEffect :=
  match rhsHas, thisHas with
  | true, true => .swapValues
  | true, false => .moveFromRhs
  | false, true => .moveToRhs
  | false, false => .noEffect

/-- The calls a cell of Table [tab:optional.swap] stands for when no
exception is thrown. -/
def SwapEffect.calls : SwapEffect → List Call
  | .swapValues => [⟨.swap, .self⟩]
  | .moveFromRhs => [⟨.construct, .self⟩, ⟨.destroy, .rhs⟩]
  | .moveToRhs => [⟨.construct, .rhs⟩, ⟨.destroy, .self⟩]
  | .noEffect => []

/-- [optional.swap]/3 *Effects*: `void swap(optional& rhs)`. `swapT a b` is
`swap` for lvalues of `T`, `move a` is `T`'s move constructor; each reports
the exception thrown, if any, and the states it leaves its operands in
([optional.swap]/6). The outcome state is `(*this, rhs)`. -/
def swap (swapT : α → α → Option ε × α × α) (move : α → Except ε α × α)
    (self rhs : Optional α) : Outcome ε (Optional α × Optional α) Unit :=
  match rhs, self with
  | some b, some a =>
    match swapT a b with
    | (none, a', b') => ⟨[⟨.swap, .self⟩], (some a', some b'), .ok ()⟩
    | (some e, a', b') => ⟨[⟨.swap, .self⟩], (some a', some b'), .error e⟩
  | some b, none =>
    match move b with
    | (.ok a, _) => ⟨[⟨.construct, .self⟩, ⟨.destroy, .rhs⟩], (some a, none), .ok ()⟩
    | (.error e, b') => ⟨[⟨.construct, .self⟩], (none, some b'), .error e⟩
  | none, some a =>
    match move a with
    | (.ok b, _) => ⟨[⟨.construct, .rhs⟩, ⟨.destroy, .self⟩], (none, some b), .ok ()⟩
    | (.error e, a') => ⟨[⟨.construct, .rhs⟩], (some a', none), .error e⟩
  | none, none => ⟨[], (none, none), .ok ()⟩

section Swap
variable (swapT : α → α → Option ε × α × α) (move : α → Except ε α × α)
  (self rhs : Optional α)

/-- [optional.swap]/3: on normal return the operations performed are those
of the selected cell of Table [tab:optional.swap]. -/
theorem swap_calls (h : (swap swapT move self rhs).threw = none) :
    (swap swapT move self rhs).calls = (swapTable (hasValue rhs) (hasValue self)).calls := by
  unfold swap at h ⊢
  split
  · split <;> rfl
  · split
    · rfl
    · rename_i h'; simp [h', Outcome.threw] at h
  · split
    · rfl
    · rename_i h'; simp [h', Outcome.threw] at h
  · rfl

/-- [optional.swap]/3 (table postconditions): on normal return the
initialization states of `*this` and `rhs` are exchanged. -/
theorem swap_ensures (h : (swap swapT move self rhs).threw = none) :
    hasValue (swap swapT move self rhs).state.1 = hasValue rhs ∧
    hasValue (swap swapT move self rhs).state.2 = hasValue self := by
  unfold swap at h ⊢
  split
  · split <;> exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · rename_i h'; simp [h', Outcome.threw] at h
  · split
    · exact ⟨rfl, rfl⟩
    · rename_i h'; simp [h', Outcome.threw] at h
  · exact ⟨rfl, rfl⟩

/-- [optional.swap]/6: "If any exception is thrown, the results of the
expressions `this->has_value()` and `rhs.has_value()` remain unchanged." -/
theorem swap_exception_hasValue (e : ε) (h : (swap swapT move self rhs).threw = some e) :
    hasValue (swap swapT move self rhs).state.1 = hasValue self ∧
    hasValue (swap swapT move self rhs).state.2 = hasValue rhs := by
  unfold swap at h ⊢
  split
  · split <;> exact ⟨rfl, rfl⟩
  · split
    · rename_i h'; simp [h', Outcome.threw] at h
    · exact ⟨rfl, rfl⟩
  · split
    · rename_i h'; simp [h', Outcome.threw] at h
    · exact ⟨rfl, rfl⟩
  · simp [Outcome.threw] at h

/-- [optional.swap]/4 *Throws*: any exceptions thrown by the operations in
the relevant part of Table [tab:optional.swap] — and only those. -/
theorem swap_throws (e : ε) :
    (swap swapT move self rhs).threw = some e ↔
      (∃ a b, self = some a ∧ rhs = some b ∧ (swapT a b).1 = some e) ∨
      (∃ b, self = none ∧ rhs = some b ∧ (move b).1 = .error e) ∨
      (∃ a, self = some a ∧ rhs = none ∧ (move a).1 = .error e) := by
  unfold swap
  cases rhs with
  | none =>
    cases self with
    | none => simp [Outcome.threw]
    | some a =>
      cases h : move a with
      | mk r a' => cases r <;> simp [Outcome.threw, h]
  | some b =>
    cases self with
    | none =>
      cases h : move b with
      | mk r b' => cases r <;> simp [Outcome.threw, h]
    | some a =>
      cases h : swapT a b with
      | mk r p => cases r <;> simp [Outcome.threw, h]

/-- [optional.swap]/6: the states of *val* and `rhs.val` after a call to
`swap` for lvalues of `T` (normal or exceptional) are those determined by
that `swap`. -/
theorem swap_both (a b : α) :
    (swap swapT move (some a) (some b)).state =
      (some (swapT a b).2.1, some (swapT a b).2.2) := by
  unfold swap
  cases h : swapT a b with
  | mk r p => cases p; cases r <;> simp_all

/-- [optional.swap]/6: if `T`'s move constructor throws, the state of the
moved-from value is the one determined by the move constructor, and the
other object stays disengaged. -/
theorem swap_move_exception (b : α) (e : ε) (h : (move b).1 = .error e) :
    (swap swapT move none (some b)).state = (none, some (move b).2) ∧
    (swap swapT move (some b) none).state = (some (move b).2, none) := by
  unfold swap
  cases h' : move b with
  | mk r b' => cases r <;> simp_all

/-- [optional.swap]/3: with a `swap` on `T` that exchanges its operands and
a move constructor that transfers the value, member `swap` exchanges the
two optional objects. -/
theorem swap_exchanges (moved : α → α) :
    (swap (ε := ε) (fun a b => (none, b, a)) (fun a => (.ok a, moved a)) self rhs).state =
      (rhs, self) := by
  cases self <;> cases rhs <;> rfl

end Swap

/-- [optional.swap]/1, /5: `void swap(optional&) noexcept(see below)`.
*Mandates*: `is_move_constructible_v<T>`. Exception specification:
`is_nothrow_move_constructible_v<T> && is_nothrow_swappable_v<T>`. -/
def swapDecl (E : Env) (T : QualType) : Decl :=
  { mandates := E.isMoveConstructible T
    noexcept := E.isNothrowMoveConstructible T && E.isNothrowSwappable T }

/-- [optional.swap]/2 *Preconditions*: `T` meets the *Cpp17Swappable*
requirements; otherwise the behavior is undefined ([structure.specifications],
[res.on.expects]). -/
def swapBehavior (E : Env) (T : QualType) : BehaviorClass :=
  if E.meetsSwappable T then .defined else .undefined

/-! ## Checks -/

section Checks

/-- A constructor of `T` that throws for `0` (test fixture for
[optional.assign]). -/
private def ctorNZ' (n : Nat) : Except String Nat := if n = 0 then .error "zero" else .ok n
/-- An assignment of `T` that throws for `0`, leaving `99` behind (test
fixture for [optional.assign]/7). -/
private def asgNZ (_a b : Nat) : Option String × Nat := if b = 0 then (some "zero", 99) else (none, b)

-- Table [tab:optional.assign.copy], cell by cell.
#guard (copyAssign ctorNZ' asgNZ (some 1) (some 2)).state = (some 2, some 2)
#guard (copyAssign ctorNZ' asgNZ (some 1) (some 2)).calls = [⟨.assign, .self⟩]
#guard (copyAssign ctorNZ' asgNZ none (some 2)).state = (some 2, some 2)
#guard (copyAssign ctorNZ' asgNZ none (some 2)).calls = [⟨.construct, .self⟩]
#guard (copyAssign ctorNZ' asgNZ (some 1) none).state = (none, none)
#guard (copyAssign ctorNZ' asgNZ (some 1) none).calls = [⟨.destroy, .self⟩]
#guard (copyAssign ctorNZ' asgNZ none none).state = (none, none)
#guard (copyAssign ctorNZ' asgNZ none none).calls = []
-- Exceptions: has_value() is unchanged; a failed assignment leaves the
-- state `T`'s assignment left.
#guard (copyAssign ctorNZ' asgNZ none (some 0)).state = (none, some 0)
#guard (copyAssign ctorNZ' asgNZ none (some 0)).threw = some "zero"
#guard (copyAssign ctorNZ' asgNZ (some 1) (some 0)).state = (some 99, some 0)
#guard (copyAssign ctorNZ' asgNZ (some 1) (some 0)).threw = some "zero"
-- emplace destroys, then constructs.
#guard (emplace (ctorNZ' 4) (some 1)).calls = [⟨.destroy, .self⟩, ⟨.construct, .self⟩]
#guard (emplace (ctorNZ' 4) (some 1)).state = some 4
#guard (emplace (ctorNZ' 0) (some 1)).state = none
-- Table [tab:optional.swap].
#guard (swap (ε := String) (fun a b => (none, b, a)) (fun a => (.ok a, 0)) (some 1) (some 2)).state
  = (some 2, some 1)
#guard (swap (ε := String) (fun a b => (none, b, a)) (fun a => (.ok a, 0)) none (some 2)).state
  = (some 2, none)
#guard (swap (ε := String) (fun a b => (none, b, a)) (fun a => (.ok a, 0)) (some 1) none).calls
  = [⟨.construct, .rhs⟩, ⟨.destroy, .self⟩]
#guard (swap (ε := String) (fun a b => (none, b, a)) (fun a => (ctorNZ' a, a)) (some 0) none).state
  = (some 0, none)
#guard [true, false].all fun r => [true, false].all fun t =>
  (assignTable r t == .noEffect) == (!r && !t) && (swapTable r t == .noEffect) == (!r && !t)

end Checks

end CppStd.Utilities.Part03
