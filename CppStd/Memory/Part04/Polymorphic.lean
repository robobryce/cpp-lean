import CppStd.Memory.Part04.Basic

/-!
# [polymorphic] Class template `polymorphic`

Static part: the members of the synopsis ([polymorphic.syn]) with their
signatures, *Constraints*, *Mandates* and exception specifications.
Dynamic part: every member as a function on the abstract state of
`CppStd.Memory.Part04.Basic`; the owned object carries its own (dynamic) type,
which may differ from `T` and change over the lifetime of the polymorphic
object ([polymorphic.general]/1).
-/

namespace CppStd.Memory.Part04

/-! ## [polymorphic.syn] Synopsis -/

/-- [polymorphic.syn]: the exposition-only data member: *`alloc`* of type
`Allocator` (default member initializer `Allocator()`). Unlike `indirect`
there is no exposition-only pointer. -/
def polymorphicDataMembers (c : Ctx) : List (String × QualType) :=
  [("alloc", c.alloc.allocator)]

/-- [polymorphic.syn]: the members and the hidden friend declared in the
synopsis of `polymorphic<T, Allocator>`. -/
inductive PolymorphicMember where
  /-- `explicit polymorphic();` -/
  | ctorDefault
  /-- `explicit polymorphic(allocator_arg_t, const Allocator& a);` -/
  | ctorAlloc
  /-- `polymorphic(const polymorphic& other);` -/
  | ctorCopy
  /-- `polymorphic(allocator_arg_t, const Allocator& a, const polymorphic& other);` -/
  | ctorAllocCopy
  /-- `polymorphic(polymorphic&& other) noexcept;` -/
  | ctorMove
  /-- `polymorphic(allocator_arg_t, const Allocator& a, polymorphic&& other) noexcept(see below);` -/
  | ctorAllocMove
  /-- `template<class U = T> explicit polymorphic(U&& u);` -/
  | ctorFwd (U : QualType)
  /-- `template<class U = T> explicit polymorphic(allocator_arg_t, const Allocator& a, U&& u);` -/
  | ctorAllocFwd (U : QualType)
  /-- `template<class U, class... Ts> explicit polymorphic(in_place_type_t<U>, Ts&&... ts);` -/
  | ctorInPlaceType (U : QualType) (Ts : List QualType)
  /-- `template<class U, class... Ts> explicit polymorphic(allocator_arg_t, const Allocator& a, in_place_type_t<U>, Ts&&... ts);` -/
  | ctorAllocInPlaceType (U : QualType) (Ts : List QualType)
  /-- `template<class U, class I, class... Us> explicit polymorphic(in_place_type_t<U>, initializer_list<I> ilist, Us&&... us);` -/
  | ctorInPlaceTypeIL (U I : QualType) (Us : List QualType)
  /-- `template<class U, class I, class... Us> explicit polymorphic(allocator_arg_t, const Allocator& a, in_place_type_t<U>, initializer_list<I> ilist, Us&&... us);` -/
  | ctorAllocInPlaceTypeIL (U I : QualType) (Us : List QualType)
  /-- `~polymorphic();` -/
  | dtor
  /-- `polymorphic& operator=(const polymorphic& other);` -/
  | assignCopy
  /-- `polymorphic& operator=(polymorphic&& other) noexcept(see below);` -/
  | assignMove
  /-- `const T& operator*() const noexcept;` -/
  | derefConst
  /-- `T& operator*() noexcept;` -/
  | deref
  /-- `const_pointer operator->() const noexcept;` -/
  | arrowConst
  /-- `pointer operator->() noexcept;` -/
  | arrow
  /-- `bool valueless_after_move() const noexcept;` -/
  | valuelessAfterMove
  /-- `allocator_type get_allocator() const noexcept;` -/
  | getAllocator
  /-- `void swap(polymorphic& other) noexcept(see below);` -/
  | swap
  /-- `friend void swap(polymorphic& lhs, polymorphic& rhs) noexcept(see below);` -/
  | swapFriend

namespace PolymorphicMember

/-- [polymorphic.syn]: the declaration of each member: parameter types,
return type, cv-qualifier, `explicit`, `friend`. A forwarding parameter
`U&& u` is recorded as `rref U` (before reference collapsing). -/
def signature (c : Ctx) : PolymorphicMember → Signature :=
  let allocArg : QualType := .unqual c.env.allocatorArgT
  let a : QualType := lref (constQ c.alloc.allocator)
  let ipt (U : QualType) : QualType := .unqual (c.env.inPlaceTypeT U)
  let constSelf : QualType := lref (constQ c.selfQ)
  let selfL : QualType := lref c.selfQ
  let selfR : QualType := rref c.selfQ
  let il (I : QualType) : QualType := .unqual (c.env.initializerList I)
  let bool : QualType := .unqual (.fundamental .bool)
  let void : QualType := .unqual (.fundamental .void)
  fun
  | ctorDefault => { params := [], ret := none, explicit := true }
  | ctorAlloc => { params := [allocArg, a], ret := none, explicit := true }
  | ctorCopy => { params := [constSelf], ret := none }
  | ctorAllocCopy => { params := [allocArg, a, constSelf], ret := none }
  | ctorMove => { params := [selfR], ret := none }
  | ctorAllocMove => { params := [allocArg, a, selfR], ret := none }
  | ctorFwd U => { params := [rref U], ret := none, explicit := true }
  | ctorAllocFwd U => { params := [allocArg, a, rref U], ret := none, explicit := true }
  | ctorInPlaceType U Ts => { params := ipt U :: Ts.map rref, ret := none, explicit := true }
  | ctorAllocInPlaceType U Ts =>
    { params := allocArg :: a :: ipt U :: Ts.map rref, ret := none, explicit := true }
  | ctorInPlaceTypeIL U I Us =>
    { params := ipt U :: il I :: Us.map rref, ret := none, explicit := true }
  | ctorAllocInPlaceTypeIL U I Us =>
    { params := allocArg :: a :: ipt U :: il I :: Us.map rref, ret := none, explicit := true }
  | dtor => { params := [], ret := none }
  | assignCopy => { params := [constSelf], ret := some selfL }
  | assignMove => { params := [selfR], ret := some selfL }
  | derefConst => { params := [], ret := some (lref (constQ c.T)), thisCV := .c }
  | deref => { params := [], ret := some (lref c.T) }
  | arrowConst => { params := [], ret := some c.alloc.constPointer, thisCV := .c }
  | arrow => { params := [], ret := some c.alloc.pointer }
  | valuelessAfterMove => { params := [], ret := some bool, thisCV := .c }
  | getAllocator => { params := [], ret := some c.alloc.allocator, thisCV := .c }
  | swap => { params := [selfL], ret := some void }
  | swapFriend => { params := [selfL, selfL], ret := some void, friend := true }

/-- *Constraints* of each member ([polymorphic.ctor]/3,12,14,16,18,20,22):
when not satisfied the member does not participate in overload resolution.
For the forwarding constructors `UU` is `remove_cvref_t<U>`. -/
def constraints (c : Ctx) : PolymorphicMember → Prop
  | ctorDefault => c.env.isDefaultConstructible c.alloc.allocator
  | ctorFwd U =>
    removeCvref U ≠ c.selfQ ∧ c.env.derivedFrom (removeCvref U) c.T ∧
      c.env.isConstructible (removeCvref U) [U] ∧ c.env.isCopyConstructible (removeCvref U) ∧
      ¬ c.env.isInPlaceTypeSpec (removeCvref U).ty ∧
      c.env.isDefaultConstructible c.alloc.allocator
  | ctorAllocFwd U =>
    removeCvref U ≠ c.selfQ ∧ c.env.derivedFrom (removeCvref U) c.T ∧
      c.env.isConstructible (removeCvref U) [U] ∧ c.env.isCopyConstructible (removeCvref U) ∧
      ¬ c.env.isInPlaceTypeSpec (removeCvref U).ty
  | ctorInPlaceType U Ts =>
    removeCvref U = U ∧ c.env.derivedFrom U c.T ∧ c.env.isConstructible U Ts ∧
      c.env.isCopyConstructible U ∧ c.env.isDefaultConstructible c.alloc.allocator
  | ctorAllocInPlaceType U Ts =>
    removeCvref U = U ∧ c.env.derivedFrom U c.T ∧ c.env.isConstructible U Ts ∧
      c.env.isCopyConstructible U
  | ctorInPlaceTypeIL U I Us =>
    removeCvref U = U ∧ c.env.derivedFrom U c.T ∧
      c.env.isConstructible U (lref (.unqual (c.env.initializerList I)) :: Us) ∧
      c.env.isCopyConstructible U ∧ c.env.isDefaultConstructible c.alloc.allocator
  | ctorAllocInPlaceTypeIL U I Us =>
    removeCvref U = U ∧ c.env.derivedFrom U c.T ∧
      c.env.isConstructible U (lref (.unqual (c.env.initializerList I)) :: Us) ∧
      c.env.isCopyConstructible U
  | _ => True

/-- *Mandates* of each member ([polymorphic.ctor]/4,6, [polymorphic.dtor]/1,
[polymorphic.assign]/1,5): when not met by a member that is used, the
program is ill-formed. -/
def mandates (c : Ctx) : PolymorphicMember → Prop
  | ctorDefault | ctorAlloc =>
    c.env.isDefaultConstructible c.T ∧ c.env.isCopyConstructible c.T
  | dtor => c.env.isComplete c.T
  | assignCopy => c.env.isComplete c.T
  | assignMove =>
    c.alloc.pocma = false ∧ c.alloc.isAlwaysEqual = false → c.env.isComplete c.T
  | _ => True

/-- The exception specification of each member ([polymorphic.syn],
[polymorphic.ctor], [polymorphic.assign], [polymorphic.swap]): the condition
under which it is non-throwing. -/
def isNoexcept (c : Ctx) : PolymorphicMember → Prop
  | ctorMove => True
  | ctorAllocMove => c.alloc.isAlwaysEqual = true
  | assignMove => (c.alloc.pocma || c.alloc.isAlwaysEqual) = true
  | derefConst | deref | arrowConst | arrow | valuelessAfterMove | getAllocator => True
  | swap | swapFriend => (c.alloc.pocs || c.alloc.isAlwaysEqual) = true
  | _ => False

/-- A use of a member that overload resolution selects is ill-formed when its
*Mandates* are not met ([structure.specifications]/3). -/
def IllFormedUse (c : Ctx) (m : PolymorphicMember) : Prop := constraints c m ∧ ¬ mandates c m

/-- [polymorphic.general]/4: the allocator-replacing operation a member is, if any. -/
def allocOp : PolymorphicMember → AllocOp
  | assignCopy => .copyAssignment
  | assignMove => .moveAssignment
  | swap | swapFriend => .swap
  | _ => .other

end PolymorphicMember

/-- [polymorphic.ctor]/12,14: with `U` deduced as `const polymorphic&` or
`polymorphic&&`, `remove_cvref_t<U>` is `polymorphic`, so the forwarding
constructors do not participate in overload resolution. -/
theorem polymorphic_fwd_excludes_self (c : Ctx) :
    ¬ PolymorphicMember.constraints c (.ctorFwd (lref (constQ c.selfQ))) ∧
    ¬ PolymorphicMember.constraints c (.ctorFwd (rref c.selfQ)) ∧
    ¬ PolymorphicMember.constraints c (.ctorAllocFwd (lref (constQ c.selfQ))) ∧
    ¬ PolymorphicMember.constraints c (.ctorAllocFwd (rref c.selfQ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact h.1 rfl

/-- [polymorphic.ctor]/12,14: with `U` deduced as `const in_place_type_t<X>&`,
`UU` is a specialization of `in_place_type_t`, so the forwarding constructors
do not participate, leaving the `in_place_type_t` constructors. -/
theorem polymorphic_fwd_excludes_inPlaceType (c : Ctx) (X : QualType) :
    ¬ PolymorphicMember.constraints c
      (.ctorFwd (lref (constQ (.unqual (c.env.inPlaceTypeT X))))) ∧
    ¬ PolymorphicMember.constraints c
      (.ctorAllocFwd (lref (constQ (.unqual (c.env.inPlaceTypeT X))))) := by
  refine ⟨?_, ?_⟩
  · intro h; exact h.2.2.2.2.1 (c.env.inPlaceTypeT_spec X)
  · intro h; exact h.2.2.2.2 (c.env.inPlaceTypeT_spec X)

/-- [polymorphic.ctor]/16–22: the `in_place_type_t<U>` constructors require
`is_same_v<remove_cvref_t<U>, U>`: a `U` that is an lvalue reference type is
rejected. -/
theorem polymorphic_inPlaceType_rejects_ref (c : Ctx) (X : CppType) (Ts : List QualType)
    (hX : X.isReference = false) :
    ¬ PolymorphicMember.constraints c (.ctorInPlaceType (lref (.unqual X)) Ts) := by
  intro h
  have h1 := h.1
  have : (removeCvref (lref (.unqual X))).ty = X := rfl
  rw [h1] at this
  have h2 : (lref (QualType.unqual X)).ty.isReference = true := rfl
  rw [this, hX] at h2
  cases h2

/-- [polymorphic.general]/6 with [polymorphic.dtor]/1 and
[polymorphic.assign]/1: for an incomplete `T`, using the destructor or copy
assignment is ill-formed although the class may be instantiated. -/
theorem polymorphic_incomplete (c : Ctx) (h : ¬ c.env.isComplete c.T) :
    PolymorphicMember.IllFormedUse c .dtor ∧ PolymorphicMember.IllFormedUse c .assignCopy :=
  ⟨⟨trivial, h⟩, ⟨trivial, h⟩⟩

/-! ## Dynamic semantics -/

namespace Polymorphic

section
variable {A Ty V Γ E : Type}

/-- [polymorphic.general]/1 with [polymorphic.ctor]/12–22: the owned object
of a `polymorphic<T, Allocator>` has a type `U` with `derived_from<U, T>`
(`derivedFromT`), not necessarily `T` itself. -/
def WF (derivedFromT : Ty → Prop) (s : State A Ty V) : Prop :=
  ∀ o, s.owned = some o → derivedFromT o.ty

/-- The dynamic type of the owned object, if any ([polymorphic.general]/1). -/
def ownedType (s : State A Ty V) : Option Ty := s.owned.map (·.ty)

/-! ### [polymorphic.ctor] -/

/-- [polymorphic.ctor]/5,7,13,15,17,19,21,23: *Effects* common to the
constructors that construct from arguments: *`alloc`* is `a`; constructs an
owned object of type `U` with `args...` using the allocator *`alloc`*. -/
def ctorTyped (m : Model A Ty V Γ E) (U : Ty) (a : A) (args : List (Arg V Γ))
    (w : World A Ty V Γ) : Except E (State A Ty V × World A Ty V Γ) :=
  match constructOwned m a U args w with
  | .error e => .error e
  | .ok (o, w') => .ok (⟨some o, a⟩, w')

/-- [polymorphic.ctor]/5: `polymorphic()`: constructs an owned object of type
`T` with an empty argument list using *`alloc`* (which is `Allocator()`). -/
def ctorDefault (m : Model A Ty V Γ E) (T : Ty) (w : World A Ty V Γ) :=
  ctorTyped m T m.defaultAlloc [] w

/-- [polymorphic.ctor]/7: `polymorphic(allocator_arg, a)`. -/
def ctorAlloc (m : Model A Ty V Γ E) (T : Ty) (a : A) (w : World A Ty V Γ) :=
  ctorTyped m T a [] w

/-- [polymorphic.ctor]/8,9: copy construction with *`alloc`* initialized to
`a`: if `other` is valueless, `*this` is valueless; otherwise constructs an
owned object of type `U`, where `U` is the type of the owned object in
`other`, with the owned object in `other`, using *`alloc`*. -/
def ctorCopyWith (m : Model A Ty V Γ E) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) : Except E (State A Ty V × World A Ty V Γ) :=
  match other.owned with
  | none => .ok (⟨none, a⟩, w)
  | some o => ctorTyped m o.ty a [.lvalue o.value] w

/-- [polymorphic.ctor]/8: `polymorphic(const polymorphic& other)`: *`alloc`*
is initialized with
`allocator_traits<Allocator>::select_on_container_copy_construction(other.alloc)`. -/
def ctorCopy (m : Model A Ty V Γ E) (other : State A Ty V) (w : World A Ty V Γ) :=
  ctorCopyWith m (m.selectOnCopy other.alloc) other w

/-- [polymorphic.ctor]/9: `polymorphic(allocator_arg, a, const polymorphic& other)`. -/
def ctorAllocCopy (m : Model A Ty V Γ E) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) := ctorCopyWith m a other w

/-- [polymorphic.ctor]/10: `polymorphic(polymorphic&& other) noexcept`:
*`alloc`* is initialized with `std::move(other.alloc)`. If `other` is
valueless, `*this` is valueless. Otherwise either `*this` takes ownership of
the owned object of `other`, or owns an object of the same type constructed
from the owned object of `other` as an rvalue, using *`alloc`* — the
implementation's choice `ch`. (An exception escaping this `noexcept`
function would call `std::terminate`, [except.spec].) -/
def ctorMove (m : Model A Ty V Γ E) (ch : MoveChoice) (other : State A Ty V)
    (w : World A Ty V Γ) : Except E (State A Ty V × State A Ty V × World A Ty V Γ) :=
  moveConstruct m ch other.alloc other w

/-- [polymorphic.ctor]/11: `polymorphic(allocator_arg, a, polymorphic&& other)`:
*`alloc`* is `a`. If `other` is valueless, `*this` is valueless. Otherwise, if
`alloc == other.alloc`, either owns the owned object of `other`, making
`other` valueless, or owns an object of the same type constructed from the
owned object of `other` as an rvalue. Otherwise (`alloc != other.alloc`)
constructs an owned object of type `U`, the type of the owned object in
`other`, with that object as an rvalue, using *`alloc`*. -/
def ctorAllocMove (m : Model A Ty V Γ E) (ch : MoveChoice) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) : Except E (State A Ty V × State A Ty V × World A Ty V Γ) :=
  moveConstruct m ch a other w

/-- [polymorphic.ctor]/13: `polymorphic(U&& u)`: constructs an owned object
of type `UU` (= `remove_cvref_t<U>`) with `std::forward<U>(u)`. -/
def ctorFwd (m : Model A Ty V Γ E) (UU : Ty) (u : Γ) (w : World A Ty V Γ) :=
  ctorTyped m UU m.defaultAlloc [.fwd u] w

/-- [polymorphic.ctor]/15: `polymorphic(allocator_arg, a, U&& u)`. -/
def ctorAllocFwd (m : Model A Ty V Γ E) (UU : Ty) (a : A) (u : Γ) (w : World A Ty V Γ) :=
  ctorTyped m UU a [.fwd u] w

/-- [polymorphic.ctor]/17: `polymorphic(in_place_type<U>, ts...)`: constructs
an owned object of type `U` with `std::forward<Ts>(ts)...`. -/
def ctorInPlaceType (m : Model A Ty V Γ E) (U : Ty) (ts : List Γ) (w : World A Ty V Γ) :=
  ctorTyped m U m.defaultAlloc (ts.map .fwd) w

/-- [polymorphic.ctor]/19: `polymorphic(allocator_arg, a, in_place_type<U>, ts...)`. -/
def ctorAllocInPlaceType (m : Model A Ty V Γ E) (U : Ty) (a : A) (ts : List Γ)
    (w : World A Ty V Γ) := ctorTyped m U a (ts.map .fwd) w

/-- [polymorphic.ctor]/21: `polymorphic(in_place_type<U>, ilist, us...)`:
constructs an owned object of type `U` with the arguments
`ilist, std::forward<Us>(us)...`. -/
def ctorInPlaceTypeIL (m : Model A Ty V Γ E) (U : Ty) (il : List Γ) (us : List Γ)
    (w : World A Ty V Γ) := ctorTyped m U m.defaultAlloc (.ilist il :: us.map .fwd) w

/-- [polymorphic.ctor]/23: `polymorphic(allocator_arg, a, in_place_type<U>, ilist, us...)`. -/
def ctorAllocInPlaceTypeIL (m : Model A Ty V Γ E) (U : Ty) (a : A) (il : List Γ)
    (us : List Γ) (w : World A Ty V Γ) := ctorTyped m U a (.ilist il :: us.map .fwd) w

/-- [polymorphic.ctor]/5–7,13–23 with [polymorphic.general]/1,3: a
constructor from arguments that returns yields a non-valueless object whose
owned object has exactly the type `U` named by the constructor, the value
`construct(alloc, p, args...)` produced, fresh storage, and *`alloc`* equal
to `a`; the calls made are `allocate` then `construct`. -/
theorem ctorTyped_ok {m : Model A Ty V Γ E} {U a args} {w : World A Ty V Γ} {s w'}
    (h : ctorTyped m U a args w = .ok (s, w')) :
    s.alloc = a ∧ s.valueless = false ∧ ownedType s = some U ∧
    (∃ o, s.owned = some o ∧ o.ptr = w.next ∧ m.construct a U args = .ok o.value) ∧
    w'.trace = w.trace ++ [.allocate a U w.next, .construct a w.next U args] := by
  unfold ctorTyped at h
  split at h
  · cases h
  · rename_i o w'' hc
    cases h
    have := constructOwned_ok hc
    exact ⟨rfl, rfl, by simp [ownedType, this.2.1], ⟨o, rfl, this.1, this.2.2.1⟩, this.2.2.2.2⟩

/-- [polymorphic.ctor]/2: *Throws*: nothing unless
`allocator_traits<Allocator>::allocate` or
`allocator_traits<Allocator>::construct` throws — and then that exception. -/
theorem ctorTyped_error {m : Model A Ty V Γ E} {U a args} {w : World A Ty V Γ} {e}
    (h : ctorTyped m U a args w = .error e) :
    m.allocate a U = some e ∨ m.construct a U args = .error e := by
  unfold ctorTyped at h
  split at h
  · rename_i e' he; cases h; exact constructOwned_error he
  · cases h

/-- [polymorphic.ctor]/2 for the copy constructors. -/
theorem ctorCopyWith_error {m : Model A Ty V Γ E} {a} {other : State A Ty V}
    {w : World A Ty V Γ} {e} (h : ctorCopyWith m a other w = .error e) :
    ∃ ty args, m.allocate a ty = some e ∨ m.construct a ty args = .error e := by
  unfold ctorCopyWith at h
  split at h
  · cases h
  · exact ⟨_, _, ctorTyped_error h⟩

/-- [polymorphic.ctor]/2 for the move constructors. -/
theorem moveConstruct_error {m : Model A Ty V Γ E} {ch a} {other : State A Ty V}
    {w : World A Ty V Γ} {e} (h : moveConstruct m ch a other w = .error e) :
    ∃ ty args, m.allocate a ty = some e ∨ m.construct a ty args = .error e := by
  unfold moveConstruct at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i e' he; cases h; exact ⟨_, _, constructOwned_error he⟩
      · cases h

/-- [polymorphic.ctor]/2: if `allocate` and `construct` never throw, no
constructor of `polymorphic` throws. -/
theorem ctors_noThrow {m : Model A Ty V Γ E} (hm : m.NoThrow) (ch : MoveChoice) (U : Ty) (a : A)
    (args : List (Arg V Γ)) (other : State A Ty V) (w : World A Ty V Γ) :
    (∃ r, ctorTyped m U a args w = .ok r) ∧ (∃ r, ctorCopyWith m a other w = .ok r) ∧
    (∃ r, moveConstruct m ch a other w = .ok r) := by
  have h1 : ∀ U args, ∃ r, ctorTyped m U a args w = .ok r := by
    intro U args
    cases h : ctorTyped m U a args w with
    | ok r => exact ⟨r, rfl⟩
    | error e =>
      rcases ctorTyped_error h with h' | h'
      · rw [hm.1] at h'; cases h'
      · obtain ⟨v, hv⟩ := hm.2 a U args; rw [hv] at h'; cases h'
  refine ⟨h1 U args, ?_, ?_⟩
  · unfold ctorCopyWith; split
    · exact ⟨_, rfl⟩
    · exact h1 _ _
  · cases h : moveConstruct m ch a other w with
    | ok r => exact ⟨r, rfl⟩
    | error e =>
      obtain ⟨ty, args, h' | h'⟩ := moveConstruct_error h
      · rw [hm.1] at h'; cases h'
      · obtain ⟨v, hv⟩ := hm.2 a ty args; rw [hv] at h'; cases h'

/-- [polymorphic.ctor]/8,9: a copy constructor that returns yields an object
that is valueless exactly when `other` is, with *`alloc`* equal to `a`, and
whose owned object has the same (dynamic) type `U` as `other`'s and was
constructed from `other`'s owned object as an lvalue; `other` is untouched. -/
theorem ctorCopyWith_ok {m : Model A Ty V Γ E} {a} {other : State A Ty V}
    {w : World A Ty V Γ} {s w'} (h : ctorCopyWith m a other w = .ok (s, w')) :
    s.alloc = a ∧ s.valueless = other.valueless ∧ ownedType s = ownedType other ∧
    (∀ oo, other.owned = some oo →
      ∃ o, s.owned = some o ∧ m.construct a oo.ty [.lvalue oo.value] = .ok o.value) := by
  unfold ctorCopyWith at h
  split at h
  · rename_i hn
    cases h
    refine ⟨rfl, by simp [State.valueless, hn], by simp [ownedType, hn], ?_⟩
    intro oo hoo; rw [hn] at hoo; cases hoo
  · rename_i o ho
    have := ctorTyped_ok h
    refine ⟨this.1, by rw [this.2.1]; simp [State.valueless, ho],
      by rw [this.2.2.1]; simp [ownedType, ho], ?_⟩
    intro oo hoo; rw [ho] at hoo; cases hoo
    obtain ⟨o', h1, _, h3⟩ := this.2.2.2.1
    exact ⟨o', h1, h3⟩

/-- [polymorphic.ctor]/10,11: a move constructor that returns yields an
object with *`alloc`* equal to `a` that is valueless exactly when `other`
was, and whose owned object has the same type as the one `other` owned
(whether ownership was taken or a new object was constructed). -/
theorem moveConstruct_ok {m : Model A Ty V Γ E} {ch a} {other : State A Ty V}
    {w : World A Ty V Γ} {s o' w'} (h : moveConstruct m ch a other w = .ok (s, o', w')) :
    s.alloc = a ∧ s.valueless = other.valueless ∧ ownedType s = ownedType other := by
  unfold moveConstruct at h
  split at h
  · rename_i hn; cases h; simp [State.valueless, ownedType, hn]
  · rename_i o ho
    split at h
    · cases h; simp [State.valueless, ownedType, ho]
    · split at h
      · cases h
      · rename_i n w'' hc
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [State.valueless, ownedType, ho, (constructOwned_ok hc).2.1]

/-- [polymorphic.ctor]/10,11: when the implementation takes ownership (it may
only when `alloc == other.alloc`), `*this` owns the very object `other`
owned, `other` is valueless, and no allocator call is made. -/
theorem moveConstruct_steal (m : Model A Ty V Γ E) (ch : MoveChoice) (a : A)
    (other : State A Ty V) (w : World A Ty V Γ) (he : m.allocEq a other.alloc = true)
    (hs : ch.steal = true) :
    moveConstruct m ch a other w = .ok (⟨other.owned, a⟩, ⟨none, other.alloc⟩, w) := by
  cases other with | mk oo oa =>
  cases oo <;> simp_all [moveConstruct]

/-- [polymorphic.ctor]/10: for `polymorphic(polymorphic&&)` the allocators
are always equal (`alloc` is initialized from `other.alloc`), so an
implementation that takes ownership never throws, as `noexcept` promises. -/
theorem ctorMove_steal (m : Model A Ty V Γ E) (ch : MoveChoice) (other : State A Ty V)
    (w : World A Ty V Γ) (hs : ch.steal = true) :
    ctorMove m ch other w = .ok (other, ⟨none, other.alloc⟩, w) :=
  moveConstruct_steal m ch other.alloc other w (m.allocEq_refl _) hs

/-- [polymorphic.ctor]/11: if `alloc != other.alloc` and `other` owns `oo`,
the new owned object has `oo`'s type `U`, is constructed with `oo` as an
rvalue using *`alloc`*, and lives in fresh storage — whatever the
implementation's choices. -/
theorem ctorAllocMove_constructs {m : Model A Ty V Γ E} {ch a} {other : State A Ty V}
    {w : World A Ty V Γ} {s o' w'} (h : ctorAllocMove m ch a other w = .ok (s, o', w'))
    (hne : m.allocEq a other.alloc = false) (oo : Owned Ty V) (hoo : other.owned = some oo) :
    ∃ o, s.owned = some o ∧ o.ptr = w.next ∧ o.ty = oo.ty ∧
      m.construct a oo.ty [.rvalue oo.value] = .ok o.value := by
  unfold ctorAllocMove moveConstruct at h
  rw [hoo] at h
  simp [hne] at h
  split at h
  · cases h
  · rename_i n w'' hc
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have := constructOwned_ok hc
    exact ⟨n, rfl, this.1, this.2.1, this.2.2.1⟩

/-- [polymorphic.ctor]: `polymorphic(allocator_arg, a, polymorphic&&)` is
`noexcept(is_always_equal::value)`: when that is `true` the allocators are
equal, and an implementation that takes ownership cannot throw. -/
theorem ctorAllocMove_noexcept (m : Model A Ty V Γ E) (ch : MoveChoice) (a : A)
    (other : State A Ty V) (w : World A Ty V Γ) (h : m.isAlwaysEqual = true)
    (hs : ch.steal = true) : ∃ r, ctorAllocMove m ch a other w = .ok r :=
  ⟨_, moveConstruct_steal m ch a other w (m.alwaysEqual h _ _) hs⟩

/-! ### [polymorphic.assign] -/

/-- [polymorphic.assign]/2: *Effects* of copy assignment from a distinct
object. The allocator needs updating if
`propagate_on_container_copy_assignment::value`. If `other` is not valueless,
a new owned object of type `U`, the type of the owned object in `other`, is
constructed in `*this` with the owned object from `other` as the argument,
using the allocator of `other` if the allocator needs updating and that of
`*this` otherwise. The previously owned object in `*this`, if any, is
destroyed and deallocated. If the allocator needs updating, it is replaced
with a copy of `other`'s. [polymorphic.assign]/4: if any exception is thrown,
there are no effects on `*this`. -/
def copyAssignDistinct (m : Model A Ty V Γ E) (this other : State A Ty V)
    (w : World A Ty V Γ) : AssignResult A Ty V Γ E :=
  match other.owned with
  | none =>
    ⟨⟨none, if m.pocca then other.alloc else this.alloc⟩, other,
      destroyOpt this.alloc this.owned w, none⟩
  | some oo =>
    match constructOwned m (if m.pocca then other.alloc else this.alloc) oo.ty
        [.lvalue oo.value] w with
    | .error e => ⟨this, other, w, some e⟩
    | .ok (n, w') =>
      ⟨⟨some n, if m.pocca then other.alloc else this.alloc⟩, other,
        destroyOpt this.alloc this.owned w', none⟩

/-- [polymorphic.assign]/2–3: copy assignment; if `addressof(other) == this`
there are no effects. (*Returns*: a reference to `*this`, i.e. the `this`
component.) -/
def copyAssign (m : Model A Ty V Γ E) (this : State A Ty V) (rhs : Rhs (State A Ty V))
    (w : World A Ty V Γ) : AssignResult A Ty V Γ E :=
  match rhs with
  | .self => ⟨this, this, w, none⟩
  | .distinct other => copyAssignDistinct m this other w

/-- [polymorphic.assign]/4: if any exception is thrown by copy assignment,
there are no effects on `*this` (nor on `other` or the world). -/
theorem copyAssignDistinct_thrown (m : Model A Ty V Γ E) (this other : State A Ty V)
    (w : World A Ty V Γ) (h : (copyAssignDistinct m this other w).thrown ≠ none) :
    (copyAssignDistinct m this other w).this = this ∧
    (copyAssignDistinct m this other w).world = w := by
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [copyAssignDistinct] at h
  | some oo =>
    simp only [copyAssignDistinct] at h ⊢
    generalize constructOwned m _ oo.ty _ w = r at h ⊢
    rcases r with e | ⟨n, w'⟩ <;> simp_all

/-- Copy assignment never modifies `other` ([polymorphic.assign]/2: `other`
is a `const polymorphic&`). -/
theorem copyAssignDistinct_other (m : Model A Ty V Γ E) (this other : State A Ty V)
    (w : World A Ty V Γ) : (copyAssignDistinct m this other w).other = other := by
  unfold copyAssignDistinct
  split
  · rfl
  · split <;> rfl

/-- [polymorphic.assign]/2 with [polymorphic.general]/1: if no exception is
thrown, afterwards `*this` is valueless exactly if `other` is, and its owned
object has the type of `other`'s owned object — so a polymorphic object may
own objects of different types at different points in its lifetime. -/
theorem copyAssignDistinct_ok (m : Model A Ty V Γ E) (this other : State A Ty V)
    (w : World A Ty V Γ) (h : (copyAssignDistinct m this other w).thrown = none) :
    (copyAssignDistinct m this other w).this.valueless = other.valueless ∧
    ownedType (copyAssignDistinct m this other w).this = ownedType other := by
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [copyAssignDistinct, State.valueless, ownedType]
  | some oo =>
    simp only [copyAssignDistinct] at h ⊢
    cases hc : constructOwned m (if m.pocca then oa else this.alloc) oo.ty
        [.lvalue oo.value] w with
    | error e => simp [hc] at h
    | ok r => simp [State.valueless, ownedType, (constructOwned_ok hc).2.1]

/-- [polymorphic.assign]/2: the previously owned object of `*this` is
destroyed only after the new one was constructed, using the allocator
`*this` had before the assignment. -/
theorem copyAssignDistinct_world (m : Model A Ty V Γ E) (this other : State A Ty V)
    (w : World A Ty V Γ) (oo : Owned Ty V) (ho : other.owned = some oo)
    (h : (copyAssignDistinct m this other w).thrown = none) :
    ∃ n w', constructOwned m (if m.pocca then other.alloc else this.alloc) oo.ty
        [.lvalue oo.value] w = .ok (n, w') ∧
      (copyAssignDistinct m this other w).this.owned = some n ∧
      (copyAssignDistinct m this other w).world = dtor this w' := by
  cases other with | mk oo' oa =>
  simp only at ho; subst ho
  simp only [copyAssignDistinct] at h ⊢
  cases hc : constructOwned m (if m.pocca then oa else this.alloc) oo.ty
      [.lvalue oo.value] w with
  | error e => simp [hc] at h
  | ok r => exact ⟨r.1, r.2, rfl, by simp, by simp [dtor]⟩

/-- [polymorphic.general]/4 with [polymorphic.assign]/2: copy assignment
replaces the allocator only if
`propagate_on_container_copy_assignment::value` (and no exception is thrown),
and then with a copy of `other`'s. -/
theorem copyAssignDistinct_alloc (m : Model A Ty V Γ E) (this other : State A Ty V)
    (w : World A Ty V Γ) :
    (copyAssignDistinct m this other w).this.alloc =
      (if m.pocca && (copyAssignDistinct m this other w).thrown.isNone
        then other.alloc else this.alloc) := by
  cases other with | mk oo oa =>
  cases oo with
  | none => cases hp : m.pocca <;> simp [copyAssignDistinct, hp]
  | some oo =>
    simp only [copyAssignDistinct]
    split
    · simp
    · cases hp : m.pocma <;> cases hp' : m.pocca <;> simp

/-- [polymorphic.assign]/6: if `*this` constructs rather than takes ownership
in a move assignment (allocator not propagated and unequal), the new owned
object has the type `U` of `other`'s owned object and is constructed from it
as an rvalue using the allocator in `*this`; in every non-throwing case the
owned type of `*this` afterwards is that of `other` before. -/
theorem moveAssign_type (m : Model A Ty V Γ E) (ch : MoveChoice) (this other : State A Ty V)
    (w : World A Ty V Γ) (h : (moveAssignDistinct m ch this other w).thrown = none) :
    ownedType (moveAssignDistinct m ch this other w).this = ownedType other ∧
    (moveAssignDistinct m ch this other w).this.valueless = other.valueless := by
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [moveAssignDistinct, ownedType, State.valueless]
  | some oo =>
    by_cases hc : (m.pocma || m.allocEq this.alloc oa) = true
    · simp [moveAssignDistinct, hc, ownedType, State.valueless]
    · cases hco : constructOwned m this.alloc oo.ty [.rvalue oo.value] w with
      | error e => simp [moveAssignDistinct, hc, hco] at h
      | ok r =>
        simp [moveAssignDistinct, hc, hco, ownedType, State.valueless,
          (constructOwned_ok hco).2.1]

/-- [polymorphic.assign]/6–7: move assignment of `polymorphic`: no effects
if `addressof(other) == this`; otherwise the *Effects* of
`moveAssignDistinct`, with the implementation's choice `ch` of what a
moved-from `other` keeps. (*Returns*: a reference to `*this`, the `this`
component.) -/
def moveAssign (m : Model A Ty V Γ E) (ch : MoveChoice) (this : State A Ty V)
    (rhs : Rhs (State A Ty V)) (w : World A Ty V Γ) : AssignResult A Ty V Γ E :=
  CppStd.Memory.Part04.moveAssign m ch this rhs w

/-- [polymorphic.assign]/2,6: self-assignment (`addressof(other) == this`)
has no effects, for copy and for move assignment. -/
theorem assign_self (m : Model A Ty V Γ E) (ch : MoveChoice) (this : State A Ty V)
    (w : World A Ty V Γ) :
    (copyAssign m this .self w).this = this ∧ (copyAssign m this .self w).world = w ∧
    (moveAssign m ch this .self w).this = this ∧ (moveAssign m ch this .self w).world = w :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- [polymorphic.dtor]/2: the destructor destroys the owned object through a
pointer of type `U*`, where `U` is the type of the owned object (not
necessarily `T`), using *`alloc`*, then deallocates the storage. -/
theorem dtor_dynamic_type (s : State A Ty V) (w : World A Ty V Γ) (U : Ty) (o : Owned Ty V)
    (h : s.owned = some o) (hU : ownedType s = some U) :
    (dtor s w).trace = w.trace ++ [.destroy s.alloc o.ptr U, .deallocate s.alloc o.ptr] := by
  have : o.ty = U := by simpa [ownedType, h] using hU
  rw [← this]; exact dtor_owned s w o h

/-- [polymorphic.obs]/1–2 with [polymorphic.general]/1: `operator*` denotes
the owned object, whose type is the dynamic type recorded in the state. -/
theorem deref_type (s : State A Ty V) (h : s.valueless = false) :
    ownedType s = some (deref s h).ty := by
  simp [ownedType, deref_owned s h]

/-- [polymorphic.swap]/2: `swap` exchanges the owned objects together with
their dynamic types. -/
theorem swap_type (m : Model A Ty V Γ E) (this other : State A Ty V) (w : World A Ty V Γ) :
    ownedType (swap m this other w).1 = ownedType other ∧
    ownedType (swap m this other w).2.1 = ownedType this := by
  simp [ownedType, (swap_owned m this other w).1, (swap_owned m this other w).2]

end

end Polymorphic

end CppStd.Memory.Part04
