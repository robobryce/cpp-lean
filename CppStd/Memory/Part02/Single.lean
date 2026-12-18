import CppStd.Memory.Part02.SingleSpec

/-!
# [unique.ptr.single] — run-time semantics

*Effects*, *Postconditions* and *Returns* of the members of the primary
template, as functions on the abstract state of
`CppStd.Memory.Part02.Model`, with the *Postconditions* proved from the
*Effects*.
-/

namespace CppStd.Memory.Part02
namespace Single

variable {W P Dl : Type}

/-! ## [unique.ptr.single.ctor] -/

/-- [unique.ptr.single.ctor]/3: *Effects:* "Constructs a `unique_ptr` object
that owns nothing, value-initializing the stored pointer and the stored
deleter." `none` when `D` cannot be value-initialized (the constructor is
then not viable, /1). -/
def mkDefault (M : Sem W P Dl) : Option (UniquePtr P Dl) :=
  M.valueInit.map fun d => ⟨M.null, d⟩

/-- [unique.ptr.single.ctor]/7: *Effects:* "Constructs a `unique_ptr` which
owns `p`, initializing the stored pointer with `p` and value-initializing
the stored deleter." -/
def mkFromPtr (M : Sem W P Dl) (p : P) : Option (UniquePtr P Dl) :=
  M.valueInit.map fun d => ⟨p, d⟩

/-- [unique.ptr.single.ctor]/11: *Effects:* "Constructs a `unique_ptr`
object which owns `p`, initializing the stored pointer with `p` and
initializing the deleter from `std::forward<decltype(d)>(d)`": copy
construction for the `const D&` overload, move construction for the
`remove_reference_t<D>&&` overload. Returns the new object and the argument
deleter afterwards. -/
def mkFromPtrDeleter (M : Sem W P Dl) (c : DeleterCtor) (p : P) (d : Dl) :
    UniquePtr P Dl × Dl :=
  match c with
  | .fromConstLvalue => (⟨p, M.copyD d⟩, d)
  | .fromRvalue => let r := M.moveD d; (⟨p, r.1⟩, r.2)

/-- Begin the lifetime of a unique pointer object with value `u` at address
`a` ([basic.life]); completes a constructor of [unique.ptr.single.ctor]. -/
def constructAt (a : Addr) (u : UniquePtr P Dl) (s : State W P Dl) : State W P Dl :=
  s.set a (some u)

/-- [unique.ptr.single.ctor]/17: `unique_ptr(unique_ptr&& u)`, constructing
the object at `this` from the object at `u`. *Effects:* "Constructs a
`unique_ptr` from `u`. If `D` is a reference type, this deleter is copy
constructed from `u`'s deleter; otherwise, this deleter is move constructed
from `u`'s deleter." Ownership is transferred (/18). -/
def moveConstruct (M : Sem W P Dl) (this u : Addr) (s : State W P Dl) :
    Result (State W P Dl) Unit :=
  match s.objs u with
  | none => .ub
  | some src =>
    let r := M.transferD src.d
    .ok () ((s.set u (some ⟨M.null, r.2⟩)).set this (some ⟨src.p, r.1⟩))

/-- What the converting operations of [unique.ptr.single.ctor]/19–/22 and
[unique.ptr.single.asgn]/6–/10 need to know about the source type
`unique_ptr<U, E>` (pointer values `PU`, deleters `DlU`). -/
structure Conv (W P Dl PU DlU : Type) where
  /-- The null value of `unique_ptr<U, E>::pointer`. -/
  nullU : PU
  /-- The implicit conversion from `unique_ptr<U, E>::pointer` to `pointer`
  ([unique.ptr.single.ctor]/19). -/
  convP : PU → P
  /-- Whether `E` is a reference type ([unique.ptr.single.ctor]/20). -/
  eIsRef : Bool
  /-- Deleter constructed from an lvalue of type `E`. -/
  copyE : DlU → Dl
  /-- Deleter constructed from an rvalue of type `E`, and the source
  afterwards. -/
  moveE : DlU → Dl × DlU
  /-- `get_deleter() = std::forward<E>(u.get_deleter())`
  ([unique.ptr.single.asgn]/8). -/
  assignE : Dl → DlU → W → (Dl × DlU) × W

/-- [unique.ptr.single.ctor]/21: `unique_ptr(unique_ptr<U, E>&& u)`.
*Effects:* "Constructs a `unique_ptr` from `u`. If `E` is a reference type,
this deleter is copy constructed from `u`'s deleter; otherwise, this
deleter is move constructed from `u`'s deleter." Returns the constructed
value and the value of `u` afterwards. -/
def convertConstruct {PU DlU : Type} (C : Conv W P Dl PU DlU) (u : UniquePtr PU DlU) :
    UniquePtr P Dl × UniquePtr PU DlU :=
  let r := if C.eIsRef then (C.copyE u.d, u.d) else C.moveE u.d
  (⟨C.convP u.p, r.1⟩, ⟨C.nullU, r.2⟩)

section CtorPost

/-- [unique.ptr.single.ctor]/3, /4: the default-constructed object owns
nothing: *Postconditions:* `get() == nullptr`; and `get_deleter()` refers
to the value-initialized stored deleter. -/
theorem mkDefault_post [DecidableEq P] (M : Sem W P Dl) (u : UniquePtr P Dl) (h : mkDefault M = some u) :
    u.p = M.null ∧ u.owned M = none ∧ M.valueInit = some u.d := by
  unfold mkDefault at h
  cases hv : M.valueInit with
  | none => simp [hv] at h
  | some d =>
    simp [hv] at h
    subst h
    simp [UniquePtr.owned]

/-- [unique.ptr.single.ctor]/8: *Postconditions:* `get() == p`;
`get_deleter()` refers to the value-initialized stored deleter. -/
theorem mkFromPtr_post (M : Sem W P Dl) (p : P) (u : UniquePtr P Dl)
    (h : mkFromPtr M p = some u) : u.p = p ∧ M.valueInit = some u.d := by
  unfold mkFromPtr at h
  cases hv : M.valueInit with
  | none => simp [hv] at h
  | some d =>
    simp [hv] at h
    subst h
    simp

/-- [unique.ptr.single.ctor]/12: *Postconditions:* `get() == p`. -/
theorem mkFromPtrDeleter_get (M : Sem W P Dl) (c : DeleterCtor) (p : P) (d : Dl) :
    (mkFromPtrDeleter M c p d).1.p = p := by
  cases c <;> rfl

/-- [unique.ptr.single.ctor]/12: "If `D` is a reference type then
`get_deleter()` returns a reference to the lvalue `d`" (first constructor;
the second is deleted for reference `D`, /13). -/
theorem mkFromPtrDeleter_ref (M : Sem W P Dl) (p : P) (d : Dl) (h : M.isRef = true) :
    (mkFromPtrDeleter M .fromConstLvalue p d).1.d = d ∧
    (mkFromPtrDeleter M .fromConstLvalue p d).2 = d := by
  simp [mkFromPtrDeleter, M.ref_copy h]

/-- [unique.ptr.single.ctor]/18: *Postconditions:* "`get()` yields the
value `u.get()` yielded before the construction. `u.get() == nullptr`."
The stored deleter is the one constructed from `u.get_deleter()`. -/
theorem moveConstruct_post (M : Sem W P Dl) (this u : Addr) (s : State W P Dl)
    (src : UniquePtr P Dl) (hu : s.objs u = some src) (hne : this ≠ u) :
    ∃ s', moveConstruct M this u s = .ok () s' ∧
      s'.get this = some src.p ∧ s'.get u = some M.null ∧
      s'.getDeleter this = some (M.transferD src.d).1 := by
  refine ⟨_, by simp only [moveConstruct, hu]; rfl, ?_, ?_, ?_⟩
  · simp [State.get]
  · simp [State.get, State.set, Ne.symm hne]
  · simp [State.getDeleter]

/-- [unique.ptr.single.ctor]/18: "If `D` is a reference type then
`get_deleter()` and `u.get_deleter()` both reference the same lvalue
deleter." -/
theorem moveConstruct_ref (M : Sem W P Dl) (this u : Addr) (s : State W P Dl)
    (src : UniquePtr P Dl) (hu : s.objs u = some src) (hne : this ≠ u)
    (href : M.isRef = true) :
    ∃ s', moveConstruct M this u s = .ok () s' ∧
      s'.getDeleter this = some src.d ∧ s'.getDeleter u = some src.d := by
  refine ⟨_, by simp only [moveConstruct, hu]; rfl, ?_, ?_⟩
  · simp [State.getDeleter, Sem.transferD, href, M.ref_copy href]
  · simp [State.getDeleter, State.set, Ne.symm hne, Sem.transferD, href]

/-- [unique.ptr.general]/1, /4 (strict ownership) with
[unique.ptr.single.ctor]/18: move construction into a fresh object
preserves the invariant that no two unique pointers own the same object. -/
theorem moveConstruct_uniquelyOwned (M : Sem W P Dl) (this u : Addr) (s s' : State W P Dl)
    (hfresh : s.objs this = none) (hinv : UniquelyOwned M s)
    (h : moveConstruct M this u s = .ok () s') : UniquelyOwned M s' := by
  unfold moveConstruct at h
  cases hu : s.objs u with
  | none => simp [hu] at h
  | some src =>
    simp only [hu, Result.ok.injEq, true_and] at h
    subst h
    have hne : this ≠ u := by intro e; rw [e, hu] at hfresh; cases hfresh
    intro a b ua ub ha hb hnn heq
    by_cases hat : a = this
    · by_cases hbt : b = this
      · rw [hat, hbt]
      · exfalso
        subst hat
        simp only [State.set_same, Option.some.injEq] at ha
        rw [State.set_other _ _ hbt] at hb
        by_cases hbu : b = u
        · subst hbu
          simp only [State.set_same, Option.some.injEq] at hb
          subst ha hb
          exact hnn heq
        · rw [State.set_other _ _ hbu] at hb
          subst ha
          exact hbu (hinv b u ub src hb hu (by rw [← heq]; exact hnn) heq.symm)
    · rw [State.set_other _ _ hat] at ha
      by_cases hau : a = u
      · exfalso
        subst hau
        simp only [State.set_same, Option.some.injEq] at ha
        subst ha
        exact hnn rfl
      · rw [State.set_other _ _ hau] at ha
        by_cases hbt : b = this
        · exfalso
          subst hbt
          simp only [State.set_same, Option.some.injEq] at hb
          subst hb
          exact hau (hinv a u ua src ha hu hnn heq)
        · rw [State.set_other _ _ hbt] at hb
          by_cases hbu : b = u
          · exfalso
            subst hbu
            simp only [State.set_same, Option.some.injEq] at hb
            subst hb
            exact hnn heq
          · rw [State.set_other _ _ hbu] at hb
            exact hinv a b ua ub ha hb hnn heq

/-- [unique.ptr.single.ctor]/22: *Postconditions:* "`get()` yields the
value `u.get()` yielded before the construction" (converted to `pointer`).
"`u.get() == nullptr`." -/
theorem convertConstruct_post {PU DlU : Type} (C : Conv W P Dl PU DlU)
    (u : UniquePtr PU DlU) :
    (convertConstruct C u).1.p = C.convP u.p ∧ (convertConstruct C u).2.p = C.nullU :=
  ⟨rfl, rfl⟩

/-- [unique.ptr.single.ctor]/21: for a reference `E` the new deleter is
copy constructed from `u`'s deleter, which is left alone. -/
theorem convertConstruct_ref {PU DlU : Type} (C : Conv W P Dl PU DlU)
    (u : UniquePtr PU DlU) (h : C.eIsRef = true) :
    (convertConstruct C u).1.d = C.copyE u.d ∧ (convertConstruct C u).2.d = u.d := by
  simp [convertConstruct, h]

end CtorPost

/-! ## [unique.ptr.single.observers] -/

/-- [unique.ptr.single.observers]/3, /5: *Preconditions:*
`get() != nullptr` (for `operator*` and `operator->`). -/
def DerefExpects (M : Sem W P Dl) (u : UniquePtr P Dl) : Prop := u.p ≠ M.null

/-- [unique.ptr.single.observers]/4: `operator*`. *Returns:* `*get()`,
where `deref` is the meaning of unary `*` on `pointer` ([expr.unary.op]). -/
def opStarValue {R : Type} (deref : P → R) (u : UniquePtr P Dl) : R := deref u.p

/-- [unique.ptr.single.observers]/6: `operator->`. *Returns:* `get()`. -/
def opArrow (u : UniquePtr P Dl) : P := u.p

/-- [unique.ptr.single.observers]/8: `get()`. *Returns:* the stored
pointer. -/
def get (u : UniquePtr P Dl) : P := u.p

/-- [unique.ptr.single.observers]/9: `get_deleter()`. *Returns:* a
reference to the stored deleter. -/
def getDeleter (u : UniquePtr P Dl) : Dl := u.d

/-- [unique.ptr.single.observers]/10: `explicit operator bool()`.
*Returns:* `get() != nullptr`. -/
def opBool [DecidableEq P] (M : Sem W P Dl) (u : UniquePtr P Dl) : Bool :=
  decide (u.p ≠ M.null)

/-- [unique.ptr.single.observers]/10 with [unique.ptr.general]/1: the
conversion to `bool` tells whether the unique pointer owns an object. -/
theorem opBool_iff_owns [DecidableEq P] (M : Sem W P Dl) (u : UniquePtr P Dl) :
    opBool M u = true ↔ ∃ q, u.Owns M q := by
  unfold opBool UniquePtr.Owns UniquePtr.owned
  by_cases h : u.p = M.null <;> simp [h]

/-- The call violates the *Preconditions* of `operator*`/`operator->`
([unique.ptr.single.observers]/3, /5): undefined behavior
([structure.specifications]/3.3). -/
def derefBehavior [DecidableEq P] (M : Sem W P Dl) (u : UniquePtr P Dl) : BehaviorClass :=
  if u.p = M.null then .undefined else .defined

/-! ## [unique.ptr.single.modifiers] -/

section Modifiers
variable [DecidableEq P]

/-- [unique.ptr.single.modifiers]/1, /2: `release()`. *Postconditions:*
`get() == nullptr`. *Returns:* the value `get()` had at the start of the
call. No deleter is invoked. -/
def release (M : Sem W P Dl) (this : Addr) (s : State W P Dl) : Result (State W P Dl) P :=
  match s.objs this with
  | none => .ub
  | some u => .ok u.p (s.set this (some ⟨M.null, u.d⟩))

/-- [unique.ptr.single.modifiers]/3, /5: `reset(pointer p = pointer())`.
*Effects:* "Assigns `p` to the stored pointer, and then, with the old value
of the stored pointer, `old_p`, evaluates `if (old_p) get_deleter()(old_p);`"
— in that order: the deleter runs in a state in which the stored pointer is
already `p`. *Remarks:* the behavior is undefined if the evaluation of
`get_deleter()(old_p)` throws an exception. -/
def reset (M : Sem W P Dl) (this : Addr) (p : P) (s : State W P Dl) :
    Result (State W P Dl) Unit :=
  match s.objs this with
  | none => .ub
  | some u =>
    let s₁ := s.set this (some ⟨p, u.d⟩)
    if u.p = M.null then .ok () s₁ else (M.invoke u.d u.p s₁).noThrow

/-- The default argument of `reset`: `pointer()`
([unique.ptr.single.modifiers] `reset(pointer p = pointer())`). -/
def resetDefault (M : Sem W P Dl) (this : Addr) (s : State W P Dl) :
    Result (State W P Dl) Unit :=
  reset M this M.null s

/-- [unique.ptr.single.modifiers]/7: `swap(unique_ptr& u)`. *Effects:*
"Invokes `swap` on the stored pointers and on the stored deleters of
`*this` and `u`." -/
def swap (M : Sem W P Dl) (this u : Addr) (s : State W P Dl) : Result (State W P Dl) Unit :=
  match s.objs this, s.objs u with
  | some a, some b =>
    let r := M.swapD a.d b.d s.world
    .ok () { objs := ((s.set this (some ⟨b.p, r.1.1⟩)).set u (some ⟨a.p, r.1.2⟩)).objs
             world := r.2 }
  | _, _ => .ub

omit [DecidableEq P] in
/-- [unique.ptr.single.modifiers]/1, /2: postcondition and return value of
`release`. -/
theorem release_post (M : Sem W P Dl) (this : Addr) (s : State W P Dl) (u : UniquePtr P Dl)
    (h : s.objs this = some u) :
    ∃ s', release M this s = .ok u.p s' ∧ s'.get this = some M.null ∧
      s'.getDeleter this = some u.d ∧ s'.world = s.world := by
  refine ⟨_, by simp only [release, h]; rfl, ?_, ?_, ?_⟩ <;> simp [State.get, State.getDeleter]

/-- [unique.ptr.single.modifiers]/4: *Postconditions:* `get() == p`,
provided the deleter does not destroy or modify `*this` (note to /4). -/
theorem reset_post (M : Sem W P Dl) (hframe : M.DeleterFrame) (this : Addr) (p : P)
    (s s' : State W P Dl) (h : reset M this p s = .ok () s') :
    s'.get this = some p := by
  unfold reset at h
  cases hu : s.objs this with
  | none => simp [hu] at h
  | some u =>
    simp only [hu] at h
    split at h
    · simp only [Result.ok.injEq, true_and] at h
      subst h
      simp [State.get]
    · rw [Result.noThrow_eq_ok] at h
      rw [State.get, hframe _ _ _ _ h]
      simp

/-- [unique.ptr.single.modifiers]/3: `reset` on a unique pointer that owns
nothing does not call the deleter. -/
theorem reset_of_null (M : Sem W P Dl) (this : Addr) (p : P) (s : State W P Dl)
    (u : UniquePtr P Dl) (h : s.objs this = some u) (hn : u.p = M.null) :
    reset M this p s = .ok () (s.set this (some ⟨p, u.d⟩)) := by
  simp [reset, h, hn]

/-- [unique.ptr.single.modifiers]/3: when the unique pointer owns `old_p`,
`reset` evaluates `get_deleter()(old_p)` after the stored pointer has been
assigned (the order the note calls significant). -/
theorem reset_of_owns (M : Sem W P Dl) (this : Addr) (p : P) (s : State W P Dl)
    (u : UniquePtr P Dl) (h : s.objs this = some u) (hn : u.p ≠ M.null) :
    reset M this p s = (M.invoke u.d u.p (s.set this (some ⟨p, u.d⟩))).noThrow := by
  simp [reset, h, hn]

/-- [unique.ptr.single.modifiers]/5: *Remarks:* "The behavior is undefined
if the evaluation of `get_deleter()(old_p)` throws an exception." -/
theorem reset_throw_ub (M : Sem W P Dl) (this : Addr) (p : P) (s s₂ : State W P Dl)
    (u : UniquePtr P Dl) (h : s.objs this = some u) (hn : u.p ≠ M.null)
    (ht : M.invoke u.d u.p (s.set this (some ⟨p, u.d⟩)) = .throws s₂) :
    (reset M this p s).behavior = .undefined := by
  rw [reset_of_owns M this p s u h hn, ht]
  rfl

omit [DecidableEq P] in
/-- [unique.ptr.single.modifiers]/7: after `swap` the stored pointers are
exchanged. -/
theorem swap_post (M : Sem W P Dl) (this u : Addr) (s : State W P Dl)
    (a b : UniquePtr P Dl) (ha : s.objs this = some a) (hb : s.objs u = some b)
    (hne : this ≠ u) :
    ∃ s', swap M this u s = .ok () s' ∧ s'.get this = some b.p ∧ s'.get u = some a.p := by
  refine ⟨_, by simp only [swap, ha, hb]; rfl, ?_, ?_⟩
  · simp [State.get, State.set, hne]
  · simp [State.get, State.set]

omit [DecidableEq P] in
/-- [unique.ptr.single.modifiers]/7 for a value deleter
(`Sem.ofValueDeleter`): `swap` exchanges the complete values of the two
unique pointers. -/
theorem swap_valueDeleter (null : P) (inv) (vi : Option Dl) (this u : Addr)
    (s : State W P Dl) (a b : UniquePtr P Dl) (ha : s.objs this = some a)
    (hb : s.objs u = some b) (hne : this ≠ u) :
    ∃ s', swap (Sem.ofValueDeleter null inv vi) this u s = .ok () s' ∧
      s'.objs this = some b ∧ s'.objs u = some a ∧ s'.world = s.world := by
  refine ⟨_, by simp only [swap, ha, hb]; rfl, ?_, ?_, ?_⟩
  · simp [State.set, hne, Sem.ofValueDeleter]
  · simp [State.set, Sem.ofValueDeleter]
  · simp [Sem.ofValueDeleter]

end Modifiers

/-! ## [unique.ptr.single.dtor] -/

section Dtor
variable [DecidableEq P]

/-- [unique.ptr.single.dtor]/1, /2: `~unique_ptr()`. *Effects:* equivalent
to `if (get()) get_deleter()(get());`, after which the lifetime of the
object has ended. *Remarks:* the behavior is undefined if the evaluation of
`get_deleter()(get())` throws an exception. -/
def destroy (M : Sem W P Dl) (this : Addr) (s : State W P Dl) : Result (State W P Dl) Unit :=
  match s.objs this with
  | none => .ub
  | some u => (u.dispose M s).bind fun _ s' => .ok () (s'.set this none)

/-- [unique.ptr.single.dtor]/1: destroying a unique pointer that owns
nothing invokes no deleter. -/
theorem destroy_of_null (M : Sem W P Dl) (this : Addr) (s : State W P Dl)
    (u : UniquePtr P Dl) (h : s.objs this = some u) (hn : u.p = M.null) :
    destroy M this s = .ok () (s.set this none) := by
  simp [destroy, h, UniquePtr.dispose, hn, Result.bind]

/-- [unique.ptr.single.dtor]/1 with [unique.ptr.general]/1: destroying a
unique pointer that owns an object disposes of it by invoking the deleter
on the stored pointer. -/
theorem destroy_of_owns (M : Sem W P Dl) (this : Addr) (s s₁ : State W P Dl)
    (u : UniquePtr P Dl) (h : s.objs this = some u) (hn : u.p ≠ M.null)
    (hi : M.invoke u.d u.p s = .ok () s₁) :
    destroy M this s = .ok () (s₁.set this none) := by
  simp [destroy, h, UniquePtr.dispose, hn, hi, Result.bind, Result.noThrow]

/-- [unique.ptr.single.dtor]/2: *Remarks:* "The behavior is undefined if
the evaluation of `get_deleter()(get())` throws an exception." -/
theorem destroy_throw_ub (M : Sem W P Dl) (this : Addr) (s s₁ : State W P Dl)
    (u : UniquePtr P Dl) (h : s.objs this = some u) (hn : u.p ≠ M.null)
    (hi : M.invoke u.d u.p s = .throws s₁) :
    (destroy M this s).behavior = .undefined := by
  simp [destroy, h, UniquePtr.dispose, hn, hi, Result.bind, Result.noThrow, Result.behavior]

end Dtor

/-! ## [unique.ptr.single.asgn] -/

section Asgn
variable [DecidableEq P]

/-- [unique.ptr.single.asgn]/3, /5: `operator=(unique_ptr&& u)`.
*Effects:* "Calls `reset(u.release())` followed by
`get_deleter() = std::forward<D>(u.get_deleter())`." *Returns:* `*this`
(its address). -/
def moveAssign (M : Sem W P Dl) (this u : Addr) (s : State W P Dl) :
    Result (State W P Dl) Addr :=
  (release M u s).bind fun p s₁ =>
  (reset M this p s₁).bind fun _ s₂ =>
  match s₂.objs this, s₂.objs u with
  | some t, some src =>
    let r := M.assignD t.d src.d s₂.world
    .ok this { objs := ((s₂.set u (some ⟨src.p, r.1.2⟩)).set this (some ⟨t.p, r.1.1⟩)).objs
               world := r.2 }
  | _, _ => .ub

/-- [unique.ptr.single.asgn]/8, /10: `operator=(unique_ptr<U, E>&& u)`.
*Effects:* "Calls `reset(u.release())` followed by
`get_deleter() = std::forward<E>(u.get_deleter())`." The source object has
a different type, so it cannot alias `*this`; its value is passed and
returned. *Returns:* `*this` (its address). -/
def convertAssign {PU DlU : Type} (M : Sem W P Dl) (C : Conv W P Dl PU DlU) (this : Addr)
    (u : UniquePtr PU DlU) (s : State W P Dl) :
    Result (State W P Dl) (Addr × UniquePtr PU DlU) :=
  (reset M this (C.convP u.p) s).bind fun _ s₂ =>
  match s₂.objs this with
  | some t =>
    let r := C.assignE t.d u.d s₂.world
    .ok (this, ⟨C.nullU, r.1.2⟩)
      { objs := (s₂.set this (some ⟨t.p, r.1.1⟩)).objs, world := r.2 }
  | none => .ub

/-- [unique.ptr.single.asgn]/11, /13: `operator=(nullptr_t)`. *Effects:*
"As if by `reset()`." *Returns:* `*this` (its address). -/
def nullptrAssign (M : Sem W P Dl) (this : Addr) (s : State W P Dl) :
    Result (State W P Dl) Addr :=
  (resetDefault M this s).bind fun _ s' => .ok this s'

/-- [unique.ptr.single.asgn]/4, second half: *Postconditions:* if
`this == addressof(u)`, "`u.get()` is unchanged": self-move-assignment
releases and re-adopts the same pointer without invoking the deleter.
/5: *Returns:* `*this`. -/
theorem moveAssign_self (M : Sem W P Dl) (u : Addr) (s : State W P Dl) (x : UniquePtr P Dl)
    (h : s.objs u = some x) :
    ∃ s', moveAssign M u u s = .ok u s' ∧ s'.get u = some x.p := by
  simp [moveAssign, release, reset, h, Result.bind, State.get]

/-- [unique.ptr.single.asgn]/4, first half: *Postconditions:* if
`this != addressof(u)`, `u.get() == nullptr`; moreover `*this` now holds
the pointer `u` held, and the function returns `*this` (/5). Requires that
the deleter does not touch the unique pointers themselves. -/
theorem moveAssign_post (M : Sem W P Dl) (hframe : M.DeleterFrame) (this u : Addr)
    (s s' : State W P Dl) (x : UniquePtr P Dl) (r : Addr) (hx : s.objs u = some x)
    (hne : this ≠ u) (h : moveAssign M this u s = .ok r s') :
    r = this ∧ s'.get u = some M.null ∧ s'.get this = some x.p := by
  unfold moveAssign at h
  simp only [release, hx, Result.bind] at h
  generalize hs1 : s.set u (some ⟨M.null, x.d⟩) = s₁ at h
  have h1u : s₁.objs u = some ⟨M.null, x.d⟩ := by rw [← hs1]; simp
  cases hr : reset M this x.p s₁ with
  | throws _ => simp [hr] at h
  | ub => simp [hr] at h
  | ok a s₂ =>
    simp only [hr] at h
    have hget := reset_post M hframe this x.p s₁ s₂ hr
    have hobjs : ∀ b, b ≠ this → s₂.objs b = s₁.objs b := by
      intro b hb
      unfold reset at hr
      cases ht : s₁.objs this with
      | none => simp [ht] at hr
      | some t =>
        simp only [ht] at hr
        split at hr
        · simp only [Result.ok.injEq, true_and] at hr
          subst hr
          simp [State.set, hb]
        · rw [Result.noThrow_eq_ok] at hr
          rw [hframe _ _ _ _ hr]
          simp [State.set, hb]
    have h2u : s₂.objs u = some ⟨M.null, x.d⟩ := by rw [hobjs u (Ne.symm hne), h1u]
    cases ht : s₂.objs this with
    | none => simp [ht] at h
    | some t =>
      have htp : t.p = x.p := by simpa [State.get, ht] using hget
      simp only [ht, h2u, Result.ok.injEq] at h
      obtain ⟨hr', hs'⟩ := h
      subst hs'
      refine ⟨hr'.symm, ?_, ?_⟩
      · simp [State.get, State.set, Ne.symm hne]
      · simp [State.get, State.set, htp]

/-- [unique.ptr.single.asgn]/9, /10: *Postconditions:* `u.get() == nullptr`;
*Returns:* `*this`; and `*this` holds the converted pointer. -/
theorem convertAssign_post {PU DlU : Type} (M : Sem W P Dl) (hframe : M.DeleterFrame)
    (C : Conv W P Dl PU DlU) (this : Addr) (u u' : UniquePtr PU DlU)
    (s s' : State W P Dl) (r : Addr) (h : convertAssign M C this u s = .ok (r, u') s') :
    r = this ∧ u'.p = C.nullU ∧ s'.get this = some (C.convP u.p) := by
  unfold convertAssign at h
  cases hr : reset M this (C.convP u.p) s with
  | throws _ => simp [hr, Result.bind] at h
  | ub => simp [hr, Result.bind] at h
  | ok a s₂ =>
    simp only [hr, Result.bind] at h
    have hget := reset_post M hframe this _ s s₂ hr
    cases ht : s₂.objs this with
    | none => simp [ht] at h
    | some t =>
      have htp : t.p = C.convP u.p := by simpa [State.get, ht] using hget
      simp only [ht, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hr', hu'⟩, hs'⟩ := h
      subst hs' hu'
      refine ⟨hr'.symm, rfl, ?_⟩
      simp [State.get, htp]

/-- [unique.ptr.single.asgn]/12, /13: *Postconditions:* `get() == nullptr`;
*Returns:* `*this`. -/
theorem nullptrAssign_post (M : Sem W P Dl) (hframe : M.DeleterFrame) (this r : Addr)
    (s s' : State W P Dl) (h : nullptrAssign M this s = .ok r s') :
    r = this ∧ s'.get this = some M.null := by
  unfold nullptrAssign at h
  rw [Result.bind_eq_ok] at h
  obtain ⟨a, s₁, h1, h2⟩ := h
  simp only [Result.ok.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨rfl, reset_post M hframe this M.null s s₁ h1⟩

end Asgn

end Single
end CppStd.Memory.Part02
