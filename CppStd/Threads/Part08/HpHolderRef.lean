import CppStd.Core
import CppStd.Threads.Part08.Hp

/-!
# `hazard_pointer::operator=(hazard_pointer&&)` returns `*this` ([saferecl.hp.holder.ctor]/4–/6)

The *Ensures* of the move assignment ([saferecl.hp.holder.ctor]/5) is stated
on `*this`, and paragraph 6 says the function *Returns* `*this`. To state what
that return value is, objects of type `hazard_pointer` get identities: a
`HolderStore` maps object identities to holders, and an lvalue of type
`hazard_pointer` is a reference to an object identity. The move assignment is
an explicit transition of the store (and of the hazard pointers' epochs), and
the returned reference is proved to denote `*this` in the post-state, so that
using the result of the assignment observes the assigned value; this is what
makes chained assignments `a = b = c` behave as `b = c` followed by `a = b`.
-/

namespace CppStd.Threads.Part08

/-- Identity of a `hazard_pointer` object ([basic.term.object]). -/
abbrev ObjectId := Nat

/-- All objects of type `hazard_pointer` of a program, by identity. -/
abbrev HolderStore := ObjectId → Holder

/-- An lvalue of type `hazard_pointer`: a reference to an object. -/
inductive HpRef where
  /-- A reference to the object with the given identity. -/
  | obj (id : ObjectId)
  deriving Repr, DecidableEq, Inhabited

/-- The object a reference refers to (`*r`). -/
def HolderStore.denotes (st : HolderStore) (r : HpRef) : Holder :=
  match r with
  | .obj id => st id

/-- The object identity a reference denotes. -/
def HpRef.denoteId (r : HpRef) : ObjectId :=
  match r with
  | .obj id => id

/-- Two references refer to the same object (`&r1 == &r2`). -/
def HpRef.sameObject (r₁ r₂ : HpRef) : Bool :=
  match r₁, r₂ with
  | .obj i, .obj j => i == j

theorem HpRef.sameObject_refl (r : HpRef) : r.sameObject r = true := by
  cases r; simp [HpRef.sameObject]

theorem HpRef.sameObject_denotes {st : HolderStore} {r₁ r₂ : HpRef}
    (h : r₁.sameObject r₂ = true) : st.denotes r₁ = st.denotes r₂ := by
  cases r₁; cases r₂; simp [HpRef.sameObject] at h; simp [HolderStore.denotes, h]

/-- `*this`: the reference returned by a non-static member function of class
`hazard_pointer` ([dcl.ref]/this). -/
def thisRef (this : ObjectId) : HpRef := .obj this

/-- [saferecl.hp.holder.ctor]/4–/6: the result of a call to
`hazard_pointer::operator=(hazard_pointer&& other)`: the objects and hazard
pointers after the call, and the reference returned. -/
structure MoveAssignResult where
  /-- The `hazard_pointer` objects after the assignment. -/
  store : HolderStore
  /-- The hazard pointers after the assignment. -/
  hp : HpState
  /-- The returned reference. -/
  result : HpRef

/-- [saferecl.hp.holder.ctor]/4–/6 `operator=(hazard_pointer&& other) noexcept`,
as a transition of the objects and hazard pointers, with `this` and `other`
given by object identity:
* if `this == &other`, no effect ([saferecl.hp.holder.ctor]/4);
* otherwise, if `*this` is not empty, the hazard pointer it owns is destroyed
  in evaluation `e`, ending its current protection epoch (/4);
* `*this` then owns the hazard pointer originally owned by `other`, and
  `other` is empty (/5);
* the call returns `*this` (/6). -/
def moveAssign (e : Eval) (st : HolderStore) (s : HpState) (this other : ObjectId) :
    MoveAssignResult :=
  if this = other then
    { store := st, hp := s, result := thisRef this }
  else
    { store := fun id => if id = this then ⟨(st other).owned⟩ else
        if id = other then ⟨none⟩ else st id,
      hp := match (st this).owned with
        | some p => s.destroy e p
        | none => s,
      result := thisRef this }

/-- [saferecl.hp.holder.ctor]/6: the call returns `*this`: a reference to the
object on which it was called. -/
theorem moveAssign_returns_this (e : Eval) (st : HolderStore) (s : HpState) (this other : ObjectId) :
    (moveAssign e st s this other).result = thisRef this := by
  unfold moveAssign
  split <;> rfl

/-- [saferecl.hp.holder.ctor]/5–/6: the returned reference denotes `*this` in
the state after the call, so an expression using the result of the assignment
observes the assigned value: the hazard pointer originally owned by `other`. -/
theorem moveAssign_returns_denotes_this (e : Eval) (st : HolderStore) (s : HpState)
    (this other : ObjectId) :
    (moveAssign e st s this other).store.denotes (moveAssign e st s this other).result =
      (moveAssign e st s this other).store this := by
  rw [moveAssign_returns_this]
  rfl

/-- [saferecl.hp.holder.ctor]/5: *Ensures*: if `other` was empty, `*this` is
empty; otherwise `*this` owns the hazard pointer originally owned by `other`;
if `this != &other`, `other` is empty. -/
theorem moveAssign_ensures (e : Eval) (st : HolderStore) (s : HpState) (this other : ObjectId) :
    MoveAssignEnsures (decide (this = other)) (st other)
      ((moveAssign e st s this other).store this) ((moveAssign e st s this other).store other) := by
  unfold moveAssign
  split
  · next h =>
      dsimp only
      refine ⟨by rw [h], fun hfalse => ?_⟩
      rw [decide_eq_false_iff_not] at hfalse
      exact absurd h hfalse
  · next h =>
      dsimp only
      refine ⟨?_, fun hfalse => ?_⟩
      · split
        · rfl
        · next h' => exact absurd rfl h'
      · rw [decide_eq_false_iff_not] at hfalse
        split
        · next h' => exact absurd h'.symm hfalse
        · split
          · rfl
          · next h' => exact absurd rfl h'

/-- [saferecl.hp.holder.ctor]/4: *Effects*: if `this == &other` is `true`, no
effect; otherwise, if `*this` is not empty, destroys the hazard pointer owned
by `*this`, thereby ending its current protection epoch (in evaluation `e`). -/
theorem moveAssign_effect (e : Eval) (st : HolderStore) (s : HpState) (this other : ObjectId) :
    MoveAssignEffect (decide (this = other)) (st this) (st other)
      (if this = other then none else some e) ∧
      (this = other → (moveAssign e st s this other).store = st ∧
        (moveAssign e st s this other).hp = s) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hself
    rw [decide_eq_true_eq] at hself
    split
    · rfl
    · next h => exact absurd hself h
  · intro hself hnonempty
    rw [decide_eq_false_iff_not] at hself
    split
    · next h => exact absurd h hself
    · next h =>
        cases h : (st this).owned with
        | none =>
            unfold Holder.isEmpty at hnonempty
            rw [h] at hnonempty
            simp at hnonempty
        | some p => exact ⟨p, h, rfl⟩
  · intro h
    unfold moveAssign
    split
    · next h' => refine ⟨rfl, rfl⟩
    · next h' => exact absurd h h'

/-- [saferecl.hp.holder.ctor]/4: on a real move assignment, a non-empty `*this`
ends the current protection epoch of its hazard pointer. -/
theorem moveAssign_ends_epoch (e : Eval) (st : HolderStore) (s : HpState) (this other : ObjectId)
    (hne : this ≠ other) (p : HpId) (hp : (st this).owns p) {E : ProtectionEpoch}
    (hE : s.current p = some E) :
    ∃ E' ∈ (moveAssign e st s this other).hp.past, E' = { E with stop := some e } := by
  unfold moveAssign
  split
  · next h => exact absurd h hne
  · next h =>
      rw [show (st this).owned = some p from hp]
      exact destructor_ends_epoch e (st this) p hp hE

/-- [saferecl.hp.holder.ctor]/6: chaining through the returned reference. After
`r1 = b.operator=(c)`, the returned reference denotes `b`; so `a = (b = c)`
assigns to `a` from the object denoted by `r1.result`, which is `b` in the
state produced by `r1`. -/
theorem moveAssign_chain (e e' : Eval) (st : HolderStore) (s : HpState) (a b c : ObjectId) :
    (moveAssign e' (moveAssign e st s b c).store (moveAssign e st s b c).hp
        a ((moveAssign e st s b c).result).denoteId).store =
      (moveAssign e' (moveAssign e st s b c).store (moveAssign e st s b c).hp a b).store := by
  rw [moveAssign_returns_this]
  rfl

/-! ### Checks -/

/-- A store of three objects: `a` owns hazard pointer 7, `b` owns 9, `c` is
empty; no hazard pointer has an epoch. -/
def exStore : HolderStore := fun id =>
  if id = 0 then ⟨some 7⟩ else if id = 1 then ⟨some 9⟩ else ⟨none⟩

/-- An empty hazard-pointer state. -/
def exState : HpState := { current := fun _ => none }

/-- `a = b`: `a` owns 9, `b` is empty, and the result denotes `a`. -/
example : (moveAssign 0 exStore exState 0 1).store 0 = ⟨some 9⟩ := by decide
example : (moveAssign 0 exStore exState 0 1).store 1 = ⟨none⟩ := by decide
example : (moveAssign 0 exStore exState 0 1).result = thisRef 0 := by decide
example : (moveAssign 0 exStore exState 0 1).store.denotes (moveAssign 0 exStore exState 0 1).result =
    ⟨some 9⟩ := by decide

/-- Self-assignment `a = a`: no effect. -/
example : (moveAssign 0 exStore exState 0 0).store = exStore := by
  funext id
  unfold moveAssign
  simp

/-- `b = c` with `c` empty: `b` becomes empty. -/
example : (moveAssign 0 exStore exState 1 2).store 1 = ⟨none⟩ := by decide

/-- `a = b = c` is `a = (b = c)`: assigning through the returned reference of
`b = c` (which denotes `b`, now empty) leaves `a` empty. -/
example : (moveAssign 1 (moveAssign 0 exStore exState 1 2).store (moveAssign 0 exStore exState 1 2).hp
    0 ((moveAssign 0 exStore exState 1 2).result).denoteId).store 0 = ⟨none⟩ := by decide
example : (moveAssign 1 (moveAssign 0 exStore exState 1 2).store (moveAssign 0 exStore exState 1 2).hp
    0 ((moveAssign 0 exStore exState 1 2).result).denoteId).store 1 = ⟨none⟩ := by decide

/-- The returned reference always refers to the assigned object. -/
example : ∀ this other : ObjectId,
    (moveAssign 0 exStore exState this other).result.sameObject (thisRef this) = true := by
  intro this other
  rw [moveAssign_returns_this]
  simp [HpRef.sameObject]

end CppStd.Threads.Part08
