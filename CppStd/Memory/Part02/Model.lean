import CppStd.Memory.Part02.Types

/-!
# [unique.ptr.general], [unique.ptr.single.dtor], [unique.ptr.single.modifiers]
# — abstract state and the operations on it

The abstract state of a unique pointer is the pair *u.p* (stored pointer) and
*u.d* (associated deleter) of [unique.ptr.general]/3. Unique pointer objects
live at addresses in a `State`, so that aliasing (`this == addressof(u)`) and
deleters that touch the unique pointer itself ([unique.ptr.single.modifiers]/3
note) can be expressed.
-/

namespace CppStd.Memory.Part02

/-- [unique.ptr.general]/1, /3: the abstract value of a unique pointer *u*:
the stored pointer *u.p* and the associated deleter *u.d*. For a deleter
type `D` that is a reference type, `Dl` is the identity of the referenced
lvalue. -/
structure UniquePtr (P Dl : Type) where
  /-- *u.p*: the pointer stored by *u* ([unique.ptr.general]/3). -/
  p : P
  /-- *u.d*: the associated deleter ([unique.ptr.general]/2, /3). -/
  d : Dl
  deriving Repr, DecidableEq

/-- Outcome of evaluating an expression in state `σ` ([intro.abstract],
[except.throw]): normal completion with a value, exit via an exception, or
undefined behavior. Used for deleter invocations
([unique.ptr.single.dtor]/2). -/
inductive Result (σ α : Type) where
  | ok (a : α) (s : σ)
  | throws (s : σ)
  | ub
  deriving Repr, DecidableEq

namespace Result
variable {σ α β : Type}

/-- [unique.ptr.single.dtor]/2, [unique.ptr.single.modifiers]/5: "The
behavior is undefined if the evaluation of `get_deleter()(…)` throws an
exception." -/
def noThrow : Result σ α → Result σ α
  | .throws _ => .ub
  | r => r

/-- Sequencing of evaluations ([intro.execution]): the continuation runs only
after normal completion ("followed by", [unique.ptr.single.asgn]/3). -/
def bind (r : Result σ α) (f : α → σ → Result σ β) : Result σ β :=
  match r with
  | .ok a s => f a s
  | .throws s => .throws s
  | .ub => .ub

/-- Classification of an outcome as a `CppStd.BehaviorClass`
([defns.undefined]). -/
def behavior : Result σ α → BehaviorClass
  | .ub => .undefined
  | _ => .defined

theorem noThrow_eq_ok {r : Result σ α} {a : α} {s : σ} :
    r.noThrow = .ok a s ↔ r = .ok a s := by
  cases r <;> simp [noThrow]

theorem bind_eq_ok {r : Result σ α} {f : α → σ → Result σ β} {b : β} {s' : σ} :
    r.bind f = .ok b s' ↔ ∃ a s, r = .ok a s ∧ f a s = .ok b s' := by
  cases r with
  | ok a s =>
    simp only [bind]
    constructor
    · intro h; exact ⟨a, s, rfl, h⟩
    · rintro ⟨a', s₁, h1, h2⟩; cases h1; exact h2
  | throws s => simp [bind]
  | ub => simp [bind]

/-- [unique.ptr.single.dtor]/2: an exception from the deleter is undefined
behavior. -/
theorem noThrow_behavior_of_throws (s : σ) :
    (Result.throws s : Result σ α).noThrow.behavior = .undefined := rfl

end Result

/-- Identity (address) of a unique pointer object ([intro.object]); two
glvalues denote the same object iff the addresses are equal, as in
`this != addressof(u)` of [unique.ptr.single.asgn]/4. -/
abbrev Addr := Nat

/-- Program state as far as [unique.ptr] is concerned: the unique pointer
objects of one type `unique_ptr<T, D>` that are within their lifetime, by
address, and the rest of the world `W` (on which deleters act). -/
structure State (W P Dl : Type) where
  /-- The unique pointer object at an address, if one is within its lifetime
  ([basic.life]). -/
  objs : Addr → Option (UniquePtr P Dl)
  /-- Everything else. -/
  world : W

namespace State
variable {W P Dl : Type}

/-- Replace (or end the lifetime of) the object at address `a`
([unique.ptr.general]/3 "replace"). -/
def set (s : State W P Dl) (a : Addr) (u : Option (UniquePtr P Dl)) : State W P Dl :=
  { s with objs := fun b => if b = a then u else s.objs b }

@[simp] theorem set_same (s : State W P Dl) (a u) : (s.set a u).objs a = u := by
  simp [set]

@[simp] theorem set_other (s : State W P Dl) {a b : Addr} (u) (h : b ≠ a) :
    (s.set a u).objs b = s.objs b := by
  simp [set, h]

@[simp] theorem set_world (s : State W P Dl) (a u) : (s.set a u).world = s.world := rfl

/-- `get()` ([unique.ptr.single.observers]/8) on the object at `a`:
"*Returns:* The stored pointer." `none` when there is no object at `a`
(the expression `this->get()` is not valid, [unique.ptr.single.modifiers]/4
note). -/
def get (s : State W P Dl) (a : Addr) : Option P := (s.objs a).map (·.p)

/-- `get_deleter()` ([unique.ptr.single.observers]/9) on the object at `a`:
"*Returns:* A reference to the stored deleter." -/
def getDeleter (s : State W P Dl) (a : Addr) : Option Dl := (s.objs a).map (·.d)

end State

/-- The semantic parameters of a specialization `unique_ptr<T, D>`: the
values of `pointer`, the null pointer value, and how the deleter type `D`
behaves. -/
structure Sem (W P Dl : Type) where
  /-- The null value of `pointer`: the value of a value-initialized object
  and of `pointer(nullptr)` ([nullablepointer.requirements], required by
  [unique.ptr.single.general]/4). -/
  null : P
  /-- Whether `D` is a reference type ([unique.ptr.single.general]/3). -/
  isRef : Bool
  /-- The effect of `d(ptr)` ([unique.ptr.single.general]/2). It acts on the
  whole state: it can run arbitrary code, including code that destroys the
  unique pointer ([unique.ptr.single.modifiers]/3 note). -/
  invoke : Dl → P → State W P Dl → Result (State W P Dl) Unit
  /-- A value-initialized deleter, when `D` is default constructible
  ([unique.ptr.single.ctor]/3). -/
  valueInit : Option Dl
  /-- The deleter copy constructed from a deleter
  ([unique.ptr.single.ctor]/11). -/
  copyD : Dl → Dl
  /-- The deleter move constructed from a deleter, and the state the source
  is left in ([unique.ptr.single.ctor]/17). -/
  moveD : Dl → Dl × Dl
  /-- `target = std::forward<D>(source)` ([unique.ptr.single.asgn]/3): the
  resulting stored deleters of target and source, and the effect on the rest
  of the world (for reference `D` the assignment acts on the referents). -/
  assignD : Dl → Dl → W → (Dl × Dl) × W
  /-- `swap` applied to the two stored deleters
  ([unique.ptr.single.modifiers]/7). -/
  swapD : Dl → Dl → W → (Dl × Dl) × W
  /-- Initializing a reference from an lvalue binds to that lvalue
  ([dcl.init.ref]); [unique.ptr.single.ctor]/12, /18. -/
  ref_copy : isRef = true → ∀ d, copyD d = d
  /-- A reference cannot be value-initialized ([dcl.init.general]). -/
  ref_noValueInit : isRef = true → valueInit = none

namespace Sem
variable {W P Dl : Type}

/-- A deleter of object type that is an ordinary value: copying and moving
yield an equal value, assignment replaces, swap exchanges, and none of them
touches the rest of the world. An instance of `Sem` for
[unique.ptr.single.general]/2 deleters such as `default_delete`. -/
def ofValueDeleter (null : P) (invoke : Dl → P → State W P Dl → Result (State W P Dl) Unit)
    (valueInit : Option Dl) : Sem W P Dl where
  null := null
  isRef := false
  invoke := invoke
  valueInit := valueInit
  copyD := id
  moveD := fun d => (d, d)
  assignD := fun _ src w => ((src, src), w)
  swapD := fun a b w => ((b, a), w)
  ref_copy := by intro h; cases h
  ref_noValueInit := by intro h; cases h

/-- Construction of this deleter from another unique pointer's deleter of
the same type ([unique.ptr.single.ctor]/17): "If `D` is a reference type,
this deleter is copy constructed from `u`'s deleter; otherwise, this deleter
is move constructed from `u`'s deleter." Returns the new deleter and the
source's deleter afterwards. -/
def transferD (M : Sem W P Dl) (d : Dl) : Dl × Dl :=
  if M.isRef then (M.copyD d, d) else M.moveD d

/-- A deleter that leaves the unique pointer objects alone: the situation
excluded by the notes of [unique.ptr.single.modifiers]/3 and /4 does not
arise. -/
def DeleterFrame (M : Sem W P Dl) : Prop :=
  ∀ d p s s', M.invoke d p s = .ok () s' → s'.objs = s.objs

end Sem

/-! ## [unique.ptr.general] -/

section General
variable {W P Dl : Type} [DecidableEq P]

/-- [unique.ptr.general]/1: the object owned by *u*, if any: the object
*u.p* points to; a unique pointer whose stored pointer is null "owns
nothing" ([unique.ptr.single.ctor]/3). -/
def UniquePtr.owned (M : Sem W P Dl) (u : UniquePtr P Dl) : Option P :=
  if u.p = M.null then none else some u.p

/-- [unique.ptr.general]/1: "*u* is said to own `p`". -/
def UniquePtr.Owns (M : Sem W P Dl) (u : UniquePtr P Dl) (q : P) : Prop :=
  u.owned M = some q

/-- [unique.ptr.general]/2: disposing of the owned object by the associated
deleter: `if (get()) get_deleter()(get());` ([unique.ptr.single.dtor]/1).
A deleter that throws gives undefined behavior
([unique.ptr.single.dtor]/2). -/
def UniquePtr.dispose (M : Sem W P Dl) (u : UniquePtr P Dl) (s : State W P Dl) :
    Result (State W P Dl) Unit :=
  if u.p = M.null then .ok () s else (M.invoke u.d u.p s).noThrow

/-- [unique.ptr.general]/3: "*u* can reset (replace) *u.p* and *u.d* with
another pointer and deleter, but properly disposes of its owned object via
the associated deleter before such replacement is considered completed." -/
def resetWith (M : Sem W P Dl) (a : Addr) (p : P) (d : Dl) (s : State W P Dl) :
    Result (State W P Dl) Unit :=
  match s.objs a with
  | none => .ub
  | some u => (u.dispose M (s.set a (some ⟨p, d⟩)))

/-- [unique.ptr.general]/1: a unique pointer that owns nothing disposes of
nothing. -/
theorem UniquePtr.dispose_of_owns_nothing (M : Sem W P Dl) (u : UniquePtr P Dl)
    (s : State W P Dl) (h : u.owned M = none) : u.dispose M s = .ok () s := by
  unfold UniquePtr.owned at h
  unfold UniquePtr.dispose
  split <;> simp_all

/-- [unique.ptr.general]/1: a unique pointer that owns `q` disposes of `q`
with its associated deleter. -/
theorem UniquePtr.dispose_of_owns (M : Sem W P Dl) (u : UniquePtr P Dl)
    (s : State W P Dl) (q : P) (h : u.Owns M q) :
    u.dispose M s = (M.invoke u.d q s).noThrow := by
  unfold UniquePtr.Owns UniquePtr.owned at h
  unfold UniquePtr.dispose
  split <;> simp_all

/-- [unique.ptr.general]/1: the strict ownership invariant: no two distinct
unique pointer objects own the same object. -/
def UniquelyOwned (M : Sem W P Dl) (s : State W P Dl) : Prop :=
  ∀ a b ua ub, s.objs a = some ua → s.objs b = some ub →
    ua.p ≠ M.null → ua.p = ub.p → a = b

/-- The special member functions of a class ([special]). -/
inductive SpecialMember where
  | copyConstructor | moveConstructor | copyAssignment | moveAssignment
  deriving Repr, DecidableEq

/-- [unique.ptr.general]/4: each `unique_ptr<T, D>` "is
*Cpp17MoveConstructible* and *Cpp17MoveAssignable*, but is not
*Cpp17CopyConstructible* nor *Cpp17CopyAssignable*"; the copy operations
are declared `= delete` in [unique.ptr.single.general]. `true` means the
operation is usable. -/
def specialMemberAvailable : SpecialMember → Bool
  | .moveConstructor | .moveAssignment => true
  | .copyConstructor | .copyAssignment => false

/-- [unique.ptr.general]/4: which named requirements `unique_ptr<T, D>`
itself meets. -/
def uniquePtrMeets : NamedReq → Option Bool
  | .moveConstructible => some true
  | .moveAssignable => some true
  | .copyConstructible => some false
  | .copyAssignable => some false
  | _ => none

end General

end CppStd.Memory.Part02
