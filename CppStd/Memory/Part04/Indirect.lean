import CppStd.Memory.Part04.Basic

/-!
# [indirect] Class template `indirect`

Static part: the members of the synopsis ([indirect.syn]) with their
signatures, *Constraints*, *Mandates* and exception specifications.
Dynamic part: every member as a function on the abstract state of
`CppStd.Memory.Part04.Basic`, with the properties the draft states about them.
-/

namespace CppStd.Memory.Part04

/-! ## [indirect.syn] Synopsis -/

/-- [indirect.syn]: the member types of `indirect<T, Allocator>`:
`value_type`, `allocator_type`, `pointer`, `const_pointer`. -/
structure MemberTypes where
  valueType : QualType
  allocatorType : QualType
  pointer : QualType
  constPointer : QualType

/-- [indirect.syn], [polymorphic.syn]: `value_type = T`,
`allocator_type = Allocator`, `pointer = allocator_traits<Allocator>::pointer`,
`const_pointer = allocator_traits<Allocator>::const_pointer`. -/
def memberTypes (c : Ctx) : MemberTypes :=
  { valueType := c.T, allocatorType := c.alloc.allocator,
    pointer := c.alloc.pointer, constPointer := c.alloc.constPointer }

/-- [indirect.syn]: the exposition-only data members: *`p`* of type `pointer`
and *`alloc`* of type `Allocator` (default member initializer `Allocator()`). -/
def indirectDataMembers (c : Ctx) : List (String × QualType) :=
  [("p", c.alloc.pointer), ("alloc", c.alloc.allocator)]

/-- [indirect.syn]: the members and hidden friends declared in the synopsis
of `indirect<T, Allocator>`. Template members carry their template arguments. -/
inductive IndirectMember where
  /-- `explicit indirect();` -/
  | ctorDefault
  /-- `explicit indirect(allocator_arg_t, const Allocator& a);` -/
  | ctorAlloc
  /-- `indirect(const indirect& other);` -/
  | ctorCopy
  /-- `indirect(allocator_arg_t, const Allocator& a, const indirect& other);` -/
  | ctorAllocCopy
  /-- `indirect(indirect&& other) noexcept;` -/
  | ctorMove
  /-- `indirect(allocator_arg_t, const Allocator& a, indirect&& other) noexcept(see below);` -/
  | ctorAllocMove
  /-- `template<class U = T> explicit indirect(U&& u);` -/
  | ctorFwd (U : QualType)
  /-- `template<class U = T> explicit indirect(allocator_arg_t, const Allocator& a, U&& u);` -/
  | ctorAllocFwd (U : QualType)
  /-- `template<class... Us> explicit indirect(in_place_t, Us&&... us);` -/
  | ctorInPlace (Us : List QualType)
  /-- `template<class... Us> explicit indirect(allocator_arg_t, const Allocator& a, in_place_t, Us&&... us);` -/
  | ctorAllocInPlace (Us : List QualType)
  /-- `template<class I, class... Us> explicit indirect(in_place_t, initializer_list<I> ilist, Us&&... us);` -/
  | ctorInPlaceIL (I : QualType) (Us : List QualType)
  /-- `template<class I, class... Us> explicit indirect(allocator_arg_t, const Allocator& a, in_place_t, initializer_list<I> ilist, Us&&... us);` -/
  | ctorAllocInPlaceIL (I : QualType) (Us : List QualType)
  /-- `~indirect();` -/
  | dtor
  /-- `indirect& operator=(const indirect& other);` -/
  | assignCopy
  /-- `indirect& operator=(indirect&& other) noexcept(see below);` -/
  | assignMove
  /-- `template<class U = T> indirect& operator=(U&& u);` -/
  | assignFwd (U : QualType)
  /-- `const T& operator*() const & noexcept;` -/
  | derefConstL
  /-- `T& operator*() & noexcept;` -/
  | derefL
  /-- `const T&& operator*() const && noexcept;` -/
  | derefConstR
  /-- `T&& operator*() && noexcept;` -/
  | derefR
  /-- `const_pointer operator->() const noexcept;` -/
  | arrowConst
  /-- `pointer operator->() noexcept;` -/
  | arrow
  /-- `bool valueless_after_move() const noexcept;` -/
  | valuelessAfterMove
  /-- `allocator_type get_allocator() const noexcept;` -/
  | getAllocator
  /-- `void swap(indirect& other) noexcept(see below);` -/
  | swap
  /-- `friend void swap(indirect& lhs, indirect& rhs) noexcept(see below);` -/
  | swapFriend
  /-- `template<class U, class AA> friend bool operator==(const indirect& lhs, const indirect<U, AA>& rhs) noexcept(see below);`
  `rhsSelf` is the type `indirect<U, AA>`. -/
  | eqIndirect (U : QualType) (rhsSelf : CppType)
  /-- `template<class U, class AA> friend auto operator<=>(const indirect& lhs, const indirect<U, AA>& rhs) -> synth-three-way-result<T, U>;` -/
  | cmpIndirect (U : QualType) (rhsSelf : CppType)
  /-- `template<class U> friend bool operator==(const indirect& lhs, const U& rhs) noexcept(see below);` -/
  | eqT (U : QualType)
  /-- `template<class U> friend auto operator<=>(const indirect& lhs, const U& rhs) -> synth-three-way-result<T, U>;` -/
  | cmpT (U : QualType)

namespace IndirectMember

/-- [indirect.syn]: the declaration of each member: parameter types, return
type, cv- and ref-qualifiers, `explicit`, `friend`. A forwarding parameter
`U&& u` is recorded as `rref U` (before reference collapsing). -/
def signature (c : Ctx) : IndirectMember → Signature :=
  let allocArg : QualType := .unqual c.env.allocatorArgT
  let a : QualType := lref (constQ c.alloc.allocator)
  let inPlace : QualType := .unqual c.env.inPlaceT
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
  | ctorInPlace Us => { params := inPlace :: Us.map rref, ret := none, explicit := true }
  | ctorAllocInPlace Us =>
    { params := allocArg :: a :: inPlace :: Us.map rref, ret := none, explicit := true }
  | ctorInPlaceIL I Us =>
    { params := inPlace :: il I :: Us.map rref, ret := none, explicit := true }
  | ctorAllocInPlaceIL I Us =>
    { params := allocArg :: a :: inPlace :: il I :: Us.map rref, ret := none, explicit := true }
  | dtor => { params := [], ret := none }
  | assignCopy => { params := [constSelf], ret := some selfL }
  | assignMove => { params := [selfR], ret := some selfL }
  | assignFwd U => { params := [rref U], ret := some selfL }
  | derefConstL =>
    { params := [], ret := some (lref (constQ c.T)), thisCV := .c, thisRef := some .lvalue }
  | derefL => { params := [], ret := some (lref c.T), thisRef := some .lvalue }
  | derefConstR =>
    { params := [], ret := some (rref (constQ c.T)), thisCV := .c, thisRef := some .rvalue }
  | derefR => { params := [], ret := some (rref c.T), thisRef := some .rvalue }
  | arrowConst => { params := [], ret := some c.alloc.constPointer, thisCV := .c }
  | arrow => { params := [], ret := some c.alloc.pointer }
  | valuelessAfterMove => { params := [], ret := some bool, thisCV := .c }
  | getAllocator => { params := [], ret := some c.alloc.allocator, thisCV := .c }
  | swap => { params := [selfL], ret := some void }
  | swapFriend => { params := [selfL, selfL], ret := some void, friend := true }
  | eqIndirect _ rhsSelf =>
    { params := [constSelf, lref (constQ (.unqual rhsSelf))], ret := some bool, friend := true }
  | cmpIndirect U rhsSelf =>
    { params := [constSelf, lref (constQ (.unqual rhsSelf))],
      ret := some (c.env.synthThreeWayResult c.T U), friend := true }
  | eqT U => { params := [constSelf, lref (constQ U)], ret := some bool, friend := true }
  | cmpT U =>
    { params := [constSelf, lref (constQ U)],
      ret := some (c.env.synthThreeWayResult c.T U), friend := true }

/-- *Constraints* of each member ([indirect.ctor]/3,18,20,22,24,26,
[indirect.assign]/10): when not satisfied the member does not participate in
overload resolution ([structure.specifications]/3). -/
def constraints (c : Ctx) : IndirectMember → Prop
  | ctorDefault => c.env.isDefaultConstructible c.alloc.allocator
  | ctorFwd U =>
    removeCvref U ≠ c.selfQ ∧ removeCvref U ≠ .unqual c.env.inPlaceT ∧
      c.env.isConstructible c.T [U] ∧ c.env.isDefaultConstructible c.alloc.allocator
  | ctorAllocFwd U =>
    removeCvref U ≠ c.selfQ ∧ removeCvref U ≠ .unqual c.env.inPlaceT ∧
      c.env.isConstructible c.T [U]
  | ctorInPlace Us =>
    c.env.isConstructible c.T Us ∧ c.env.isDefaultConstructible c.alloc.allocator
  | ctorAllocInPlace Us => c.env.isConstructible c.T Us
  | ctorInPlaceIL I Us =>
    c.env.isConstructible c.T (lref (.unqual (c.env.initializerList I)) :: Us) ∧
      c.env.isDefaultConstructible c.alloc.allocator
  | ctorAllocInPlaceIL I Us =>
    c.env.isConstructible c.T (lref (.unqual (c.env.initializerList I)) :: Us)
  | assignFwd U =>
    removeCvref U ≠ c.selfQ ∧ c.env.isConstructible c.T [U] ∧
      c.env.isAssignable (lref c.T) U
  | _ => True

/-- *Mandates* of each member ([indirect.ctor]/4,6,8,10,15, [indirect.dtor]/1,
[indirect.assign]/1,5, [indirect.relops]/1, [indirect.comp.with.t]/1): when
not met by a member that is used, the program is ill-formed. -/
def mandates (c : Ctx) : IndirectMember → Prop
  | ctorDefault | ctorAlloc => c.env.isDefaultConstructible c.T
  | ctorCopy | ctorAllocCopy => c.env.isCopyConstructible c.T
  | ctorAllocMove => c.alloc.isAlwaysEqual = false → c.env.isComplete c.T
  | dtor => c.env.isComplete c.T
  | assignCopy => c.env.isCopyAssignable c.T ∧ c.env.isCopyConstructible c.T
  | assignMove =>
    c.alloc.pocma = false ∧ c.alloc.isAlwaysEqual = false → c.env.isMoveConstructible c.T
  | eqIndirect U _ => c.env.eqConvertibleToBool (lref (constQ c.T)) (lref (constQ U))
  | eqT U => c.env.eqConvertibleToBool (lref (constQ c.T)) (lref (constQ U))
  | _ => True

/-- The exception specification of each member ([indirect.syn],
[indirect.ctor], [indirect.assign], [indirect.swap], [indirect.relops],
[indirect.comp.with.t]): the condition under which it is non-throwing. -/
def isNoexcept (c : Ctx) : IndirectMember → Prop
  | ctorMove => True
  | ctorAllocMove => c.alloc.isAlwaysEqual = true
  | assignMove => (c.alloc.pocma || c.alloc.isAlwaysEqual) = true
  | derefConstL | derefL | derefConstR | derefR | arrowConst | arrow
  | valuelessAfterMove | getAllocator => True
  | swap | swapFriend => (c.alloc.pocs || c.alloc.isAlwaysEqual) = true
  | eqIndirect U _ => c.env.eqNoexcept (lref (constQ c.T)) (lref (constQ U))
  | eqT U => c.env.eqNoexcept (lref (constQ c.T)) (lref (constQ U))
  | _ => False

/-- A use of a member that overload resolution selects is ill-formed when its
*Mandates* are not met ([structure.specifications]/3). -/
def IllFormedUse (c : Ctx) (m : IndirectMember) : Prop := constraints c m ∧ ¬ mandates c m

/-- [indirect.obs]/2,4: the value category of the result of each `operator*`
overload: `*p` is an lvalue, `std::move(*p)` an xvalue. -/
def derefCategory : IndirectMember → Option ValueCategory
  | derefConstL | derefL => some .lvalue
  | derefConstR | derefR => some .xvalue
  | _ => none

/-- [indirect.general]/4: the allocator-replacing operation a member is, if any. -/
def allocOp : IndirectMember → AllocOp
  | assignCopy => .copyAssignment
  | assignMove => .moveAssignment
  | swap | swapFriend => .swap
  | _ => .other

end IndirectMember

/-- [indirect.ctor]/18, [indirect.assign]/10: with `U` deduced as
`const indirect&` or `indirect&&` (copying or moving an `indirect`),
`remove_cvref_t<U>` is `indirect`, so the forwarding constructor and the
forwarding assignment do not participate in overload resolution. -/
theorem indirect_fwd_excludes_self (c : Ctx) :
    ¬ IndirectMember.constraints c (.ctorFwd (lref (constQ c.selfQ))) ∧
    ¬ IndirectMember.constraints c (.ctorFwd (rref c.selfQ)) ∧
    ¬ IndirectMember.constraints c (.ctorAllocFwd (lref (constQ c.selfQ))) ∧
    ¬ IndirectMember.constraints c (.assignFwd (lref (constQ c.selfQ))) ∧
    ¬ IndirectMember.constraints c (.assignFwd (rref c.selfQ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact h.1 rfl

/-- [indirect.ctor]/18: with `U` deduced as `const in_place_t&`, the forwarding
constructors do not participate, leaving the `in_place_t` constructors. -/
theorem indirect_fwd_excludes_inPlace (c : Ctx) :
    ¬ IndirectMember.constraints c (.ctorFwd (lref (constQ (.unqual c.env.inPlaceT)))) ∧
    ¬ IndirectMember.constraints c
      (.ctorAllocFwd (lref (constQ (.unqual c.env.inPlaceT)))) := by
  refine ⟨?_, ?_⟩ <;> intro h <;> exact h.2.1 rfl

/-- [indirect.general]/6 with [indirect.dtor]/1: for an incomplete `T`, using
the destructor is ill-formed although the class may be instantiated. -/
theorem indirect_dtor_incomplete (c : Ctx) (h : ¬ c.env.isComplete c.T) :
    IndirectMember.IllFormedUse c .dtor := ⟨trivial, h⟩

/-- [indirect.syn]: the arguments of the two deduction guides. -/
inductive GuideArgs where
  /-- `indirect(Value)` -/
  | value (Value : QualType)
  /-- `indirect(allocator_arg_t, Allocator, Value)` -/
  | allocValue (Allocator Value : QualType)

/-- [indirect.syn]: the deduction guides:
`indirect(Value) -> indirect<Value>` (i.e. `indirect<Value, allocator<Value>>`) and
`indirect(allocator_arg_t, Allocator, Value) ->
indirect<Value, allocator_traits<Allocator>::rebind_alloc<Value>>`.
Returns the template arguments `(T, Allocator)`. -/
def deduceIndirect (env : TypeEnv) : GuideArgs → QualType × QualType
  | .value v => (v, env.stdAllocator v)
  | .allocValue al v => (v, env.rebindAlloc al v)

/-! ## Dynamic semantics -/

namespace Indirect

section
variable {A Ty V Γ E : Type}

/-- [indirect.general]/1: the owned object of an `indirect<T, Allocator>` has
type `T`. -/
def WF (T : Ty) (s : State A Ty V) : Prop := ∀ o, s.owned = some o → o.ty = T

/-- `indirect` leaves no freedom when moving: it takes ownership when it may,
and the source ends valueless ([indirect.ctor]/14–17, [indirect.assign]/7). -/
def moveChoice : MoveChoice := ⟨true, true⟩

/-! ### [indirect.ctor] -/

/-- [indirect.ctor]/5,7,19,21,23,25,27,28: *Effects* common to the
constructors that construct from arguments: *`alloc`* is `a`; constructs an
owned object of type `T` with `args...` using the allocator *`alloc`*. -/
def ctorArgs (m : Model A Ty V Γ E) (T : Ty) (a : A) (args : List (Arg V Γ))
    (w : World A Ty V Γ) : Except E (State A Ty V × World A Ty V Γ) :=
  match constructOwned m a T args w with
  | .error e => .error e
  | .ok (o, w') => .ok (⟨some o, a⟩, w')

/-- [indirect.ctor]/5: `indirect()`: constructs an owned `T` with an empty
argument list, using *`alloc`* (which is `Allocator()`). -/
def ctorDefault (m : Model A Ty V Γ E) (T : Ty) (w : World A Ty V Γ) :=
  ctorArgs m T m.defaultAlloc [] w

/-- [indirect.ctor]/7: `indirect(allocator_arg, a)`: *`alloc`* is initialized
with `a`; constructs an owned `T` with an empty argument list. -/
def ctorAlloc (m : Model A Ty V Γ E) (T : Ty) (a : A) (w : World A Ty V Γ) :=
  ctorArgs m T a [] w

/-- [indirect.ctor]/9,11: copy construction with *`alloc`* initialized to
`a`: if `other` is valueless, `*this` is valueless; otherwise constructs an
owned object of type `T` with `*other`, using *`alloc`*. -/
def ctorCopyWith (m : Model A Ty V Γ E) (T : Ty) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) : Except E (State A Ty V × World A Ty V Γ) :=
  match other.owned with
  | none => .ok (⟨none, a⟩, w)
  | some o => ctorArgs m T a [.lvalue o.value] w

/-- [indirect.ctor]/9: `indirect(const indirect& other)`: *`alloc`* is
initialized with
`allocator_traits<Allocator>::select_on_container_copy_construction(other.alloc)`. -/
def ctorCopy (m : Model A Ty V Γ E) (T : Ty) (other : State A Ty V) (w : World A Ty V Γ) :=
  ctorCopyWith m T (m.selectOnCopy other.alloc) other w

/-- [indirect.ctor]/11: `indirect(allocator_arg, a, const indirect& other)`. -/
def ctorAllocCopy (m : Model A Ty V Γ E) (T : Ty) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) := ctorCopyWith m T a other w

/-- [indirect.ctor]/12–13: `indirect(indirect&& other) noexcept`: *`alloc`*
is initialized from `std::move(other.alloc)`; if `other` is valueless,
`*this` is valueless; otherwise `*this` takes ownership of the owned object
of `other`. *Postconditions*: `other` is valueless. Returns `(*this, other)`. -/
def ctorMove (other : State A Ty V) : State A Ty V × State A Ty V :=
  (⟨other.owned, other.alloc⟩, ⟨none, other.alloc⟩)

/-- [indirect.ctor]/15–17: `indirect(allocator_arg, a, indirect&& other)`:
*`alloc`* is `a`. If `other` is valueless, `*this` is valueless. Otherwise, if
`alloc == other.alloc`, takes ownership of the owned object of `other`.
Otherwise constructs an owned object with `*std::move(other)` using *`alloc`*
(and, for the postcondition, `other`'s owned object is destroyed). -/
def ctorAllocMove (m : Model A Ty V Γ E) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) : Except E (State A Ty V × State A Ty V × World A Ty V Γ) :=
  moveConstruct m moveChoice a other w

/-- [indirect.ctor]/19: `indirect(U&& u)`: constructs an owned `T` with
`std::forward<U>(u)`. -/
def ctorFwd (m : Model A Ty V Γ E) (T : Ty) (u : Γ) (w : World A Ty V Γ) :=
  ctorArgs m T m.defaultAlloc [.fwd u] w

/-- [indirect.ctor]/21: `indirect(allocator_arg, a, U&& u)`. -/
def ctorAllocFwd (m : Model A Ty V Γ E) (T : Ty) (a : A) (u : Γ) (w : World A Ty V Γ) :=
  ctorArgs m T a [.fwd u] w

/-- [indirect.ctor]/23: `indirect(in_place, us...)`: constructs an owned `T`
with `std::forward<Us>(us)...`. -/
def ctorInPlace (m : Model A Ty V Γ E) (T : Ty) (us : List Γ) (w : World A Ty V Γ) :=
  ctorArgs m T m.defaultAlloc (us.map .fwd) w

/-- [indirect.ctor]/25: `indirect(allocator_arg, a, in_place, us...)`. -/
def ctorAllocInPlace (m : Model A Ty V Γ E) (T : Ty) (a : A) (us : List Γ)
    (w : World A Ty V Γ) := ctorArgs m T a (us.map .fwd) w

/-- [indirect.ctor]/27: `indirect(in_place, ilist, us...)`: constructs an
owned `T` with the arguments `ilist, std::forward<Us>(us)...`. -/
def ctorInPlaceIL (m : Model A Ty V Γ E) (T : Ty) (il : List Γ) (us : List Γ)
    (w : World A Ty V Γ) := ctorArgs m T m.defaultAlloc (.ilist il :: us.map .fwd) w

/-- [indirect.ctor]/28: `indirect(allocator_arg, a, in_place, ilist, us...)`. -/
def ctorAllocInPlaceIL (m : Model A Ty V Γ E) (T : Ty) (a : A) (il : List Γ) (us : List Γ)
    (w : World A Ty V Γ) := ctorArgs m T a (.ilist il :: us.map .fwd) w

/-- [indirect.ctor]/5,7,19–28 with [indirect.general]/1,3: a constructor from
arguments that returns yields a non-valueless object owning a `T` whose value
is what `construct(alloc, p, args...)` produced, in fresh storage, with
*`alloc`* equal to `a`; the calls made are exactly `allocate` then
`construct`. -/
theorem ctorArgs_ok {m : Model A Ty V Γ E} {T a args} {w : World A Ty V Γ} {s w'}
    (h : ctorArgs m T a args w = .ok (s, w')) :
    s.alloc = a ∧ s.valueless = false ∧ WF T s ∧
    (∃ o, s.owned = some o ∧ o.ptr = w.next ∧ m.construct a T args = .ok o.value) ∧
    w'.trace = w.trace ++ [.allocate a T w.next, .construct a w.next T args] := by
  unfold ctorArgs at h
  split at h
  · cases h
  · rename_i o w'' hc
    cases h
    have := constructOwned_ok hc
    refine ⟨rfl, rfl, ?_, ⟨o, rfl, this.1, this.2.2.1⟩, this.2.2.2.2⟩
    intro o' ho'; cases ho'; exact this.2.1

/-- [indirect.ctor]/2: *Throws*: nothing unless
`allocator_traits<Allocator>::allocate` or
`allocator_traits<Allocator>::construct` throws — and then that exception. -/
theorem ctorArgs_error {m : Model A Ty V Γ E} {T a args} {w : World A Ty V Γ} {e}
    (h : ctorArgs m T a args w = .error e) :
    m.allocate a T = some e ∨ m.construct a T args = .error e := by
  unfold ctorArgs at h
  split at h
  · rename_i e' he; cases h; exact constructOwned_error he
  · cases h

/-- [indirect.ctor]/2 for the copy constructors. -/
theorem ctorCopyWith_error {m : Model A Ty V Γ E} {T a} {other : State A Ty V}
    {w : World A Ty V Γ} {e} (h : ctorCopyWith m T a other w = .error e) :
    ∃ args, m.allocate a T = some e ∨ m.construct a T args = .error e := by
  unfold ctorCopyWith at h
  split at h
  · cases h
  · exact ⟨_, ctorArgs_error h⟩

/-- [indirect.ctor]/2 for the allocator-extended move constructor. -/
theorem ctorAllocMove_error {m : Model A Ty V Γ E} {a} {other : State A Ty V}
    {w : World A Ty V Γ} {e} (h : ctorAllocMove m a other w = .error e) :
    ∃ ty args, m.allocate a ty = some e ∨ m.construct a ty args = .error e := by
  unfold ctorAllocMove moveConstruct at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i e' he; cases h; exact ⟨_, _, constructOwned_error he⟩
      · cases h

/-- [indirect.ctor]/9,11: a copy constructor that returns yields an object
that is valueless exactly when `other` is, with *`alloc`* equal to `a`, and
whose owned object (if any) is a `T` constructed from `*other`. -/
theorem ctorCopyWith_ok {m : Model A Ty V Γ E} {T a} {other : State A Ty V}
    {w : World A Ty V Γ} {s w'} (h : ctorCopyWith m T a other w = .ok (s, w')) :
    s.alloc = a ∧ s.valueless = other.valueless ∧ WF T s ∧
    (∀ oo, other.owned = some oo →
      ∃ o, s.owned = some o ∧ m.construct a T [.lvalue oo.value] = .ok o.value) := by
  unfold ctorCopyWith at h
  split at h
  · rename_i hn
    cases h
    refine ⟨rfl, by simp [State.valueless, hn], ?_, ?_⟩
    · intro o ho; cases ho
    · intro oo hoo; rw [hn] at hoo; cases hoo
  · rename_i o ho
    have := ctorArgs_ok h
    refine ⟨this.1, by rw [this.2.1]; simp [State.valueless, ho], this.2.2.1, ?_⟩
    intro oo hoo; rw [ho] at hoo; cases hoo
    obtain ⟨o', h1, _, h3⟩ := this.2.2.2.1
    exact ⟨o', h1, h3⟩

/-- [indirect.ctor]/9: the copy constructor's allocator is
`select_on_container_copy_construction(other.alloc)`. -/
theorem ctorCopy_alloc {m : Model A Ty V Γ E} {T} {other : State A Ty V}
    {w : World A Ty V Γ} {s w'} (h : ctorCopy m T other w = .ok (s, w')) :
    s.alloc = m.selectOnCopy other.alloc := (ctorCopyWith_ok h).1

/-- [indirect.ctor]/12–13: the move constructor takes ownership of the very
object `other` owned, takes `other`'s allocator, and leaves `other`
valueless; no allocator call is made (it is `noexcept`). -/
theorem ctorMove_spec (other : State A Ty V) :
    (ctorMove other).1 = other ∧ (ctorMove other).2.valueless = true ∧
    (ctorMove other).2.alloc = other.alloc := ⟨rfl, rfl, rfl⟩

/-- [indirect.ctor]/17: *Postconditions* of
`indirect(allocator_arg, a, indirect&& other)`: `other` is valueless; and
`*this` is valueless exactly if `other` was, with *`alloc`* equal to `a`. -/
theorem ctorAllocMove_ok {m : Model A Ty V Γ E} {a} {other : State A Ty V}
    {w : World A Ty V Γ} {s o' w'} (h : ctorAllocMove m a other w = .ok (s, o', w')) :
    o'.valueless = true ∧ s.valueless = other.valueless ∧ s.alloc = a := by
  unfold ctorAllocMove moveConstruct at h
  split at h
  · rename_i hn; cases h; simp [State.valueless, hn]
  · rename_i o ho
    split at h
    · cases h; simp [State.valueless, ho]
    · split at h
      · cases h
      · cases h; simp [State.valueless, ho]

/-- [indirect.ctor]/16: if `alloc == other.alloc`, the allocator-extended
move constructor takes ownership of `other`'s owned object and makes no
allocator calls. -/
theorem ctorAllocMove_takes_ownership (m : Model A Ty V Γ E) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) (h : m.allocEq a other.alloc = true) :
    ctorAllocMove m a other w = .ok (⟨other.owned, a⟩, ⟨none, other.alloc⟩, w) := by
  cases other with | mk oo oa =>
  cases oo <;> simp_all [ctorAllocMove, moveConstruct, moveChoice]

/-- [indirect.ctor]: `indirect(allocator_arg, a, indirect&&)` is
`noexcept(allocator_traits<Allocator>::is_always_equal::value)`: when that is
`true` it cannot throw. -/
theorem ctorAllocMove_noexcept (m : Model A Ty V Γ E) (a : A) (other : State A Ty V)
    (w : World A Ty V Γ) (h : m.isAlwaysEqual = true) :
    ∃ r, ctorAllocMove m a other w = .ok r :=
  ⟨_, ctorAllocMove_takes_ownership m a other w (m.alwaysEqual h _ _)⟩

/-- [indirect.ctor]/16: if `alloc != other.alloc` and `other` owns `oo`, the
new owned object is constructed from `oo` as an rvalue using *`alloc`*, in
fresh storage (ownership is not transferred). -/
theorem ctorAllocMove_constructs {m : Model A Ty V Γ E} {a} {other : State A Ty V}
    {w : World A Ty V Γ} {s o' w'} (h : ctorAllocMove m a other w = .ok (s, o', w'))
    (hne : m.allocEq a other.alloc = false) (oo : Owned Ty V) (hoo : other.owned = some oo) :
    ∃ o, s.owned = some o ∧ o.ptr = w.next ∧ o.ty = oo.ty ∧
      m.construct a oo.ty [.rvalue oo.value] = .ok o.value := by
  unfold ctorAllocMove moveConstruct at h
  rw [hoo] at h
  simp [hne] at h
  split at h
  · cases h
  · rename_i n w'' hc
    cases h
    have := constructOwned_ok hc
    exact ⟨n, rfl, this.1, this.2.1, this.2.2.1⟩

/-- [indirect.ctor]/2: if `allocate` and `construct` never throw, no
constructor of `indirect` throws. -/
theorem ctors_noThrow {m : Model A Ty V Γ E} (hm : m.NoThrow) (T : Ty) (a : A)
    (args : List (Arg V Γ)) (other : State A Ty V) (w : World A Ty V Γ) :
    (∃ r, ctorArgs m T a args w = .ok r) ∧ (∃ r, ctorCopyWith m T a other w = .ok r) ∧
    (∃ r, ctorAllocMove m a other w = .ok r) := by
  have h1 : ∀ args, ∃ r, ctorArgs m T a args w = .ok r := by
    intro args
    cases h : ctorArgs m T a args w with
    | ok r => exact ⟨r, rfl⟩
    | error e =>
      rcases ctorArgs_error h with h' | h'
      · rw [hm.1] at h'; cases h'
      · obtain ⟨v, hv⟩ := hm.2 a T args; rw [hv] at h'; cases h'
  refine ⟨h1 args, ?_, ?_⟩
  · unfold ctorCopyWith; split
    · exact ⟨_, rfl⟩
    · exact h1 _
  · cases h : ctorAllocMove m a other w with
    | ok r => exact ⟨r, rfl⟩
    | error e =>
      obtain ⟨ty, args, h' | h'⟩ := ctorAllocMove_error h
      · rw [hm.1] at h'; cases h'
      · obtain ⟨v, hv⟩ := hm.2 a ty args; rw [hv] at h'; cases h'

/-! ### [indirect.assign] -/

/-- [indirect.assign]/2: *Effects* of copy assignment from a distinct object.
The allocator needs updating if
`propagate_on_container_copy_assignment::value`. If `other` is valueless,
`*this` becomes valueless and its owned object, if any, is destroyed and
deallocated. Otherwise, if `alloc == other.alloc` and `*this` is not
valueless, equivalent to `**this = *other`. Otherwise a new owned object is
constructed from the owned object of `other`, using the allocator of `other`
if the allocator needs updating and that of `*this` otherwise; then the
previously owned object, if any, is destroyed and deallocated. If the
allocator needs updating, it is replaced with a copy of `other`'s.
[indirect.assign]/4: if construction throws, no effect; if `T`'s copy
assignment throws, the owned object's state is whatever that assignment
left. -/
def copyAssignDistinct (m : Model A Ty V Γ E) (T : Ty) (this other : State A Ty V)
    (w : World A Ty V Γ) : AssignResult A Ty V Γ E :=
  match other.owned with
  | none =>
    ⟨⟨none, if m.pocca then other.alloc else this.alloc⟩, other,
      destroyOpt this.alloc this.owned w, none⟩
  | some oo =>
    match (if m.allocEq this.alloc other.alloc then this.owned else none) with
    | some t =>
      let r := m.assign t.value (.lvalue oo.value)
      ⟨⟨some { t with value := r.1 },
          if m.pocca && r.2.isNone then other.alloc else this.alloc⟩, other,
        { w with trace := w.trace ++ [.assign t.ptr (.lvalue oo.value)] }, r.2⟩
    | none =>
      match constructOwned m (if m.pocca then other.alloc else this.alloc) T
          [.lvalue oo.value] w with
      | .error e => ⟨this, other, w, some e⟩
      | .ok (n, w') =>
        ⟨⟨some n, if m.pocca then other.alloc else this.alloc⟩, other,
          destroyOpt this.alloc this.owned w', none⟩

/-- [indirect.assign]/2–3: copy assignment; if `addressof(other) == this`
there are no effects. (*Returns*: a reference to `*this`, i.e. the `this`
component.) -/
def copyAssign (m : Model A Ty V Γ E) (T : Ty) (this : State A Ty V)
    (rhs : Rhs (State A Ty V)) (w : World A Ty V Γ) : AssignResult A Ty V Γ E :=
  match rhs with
  | .self => ⟨this, this, w, none⟩
  | .distinct other => copyAssignDistinct m T this other w

/-- [indirect.assign]/4: if any exception is thrown, the result of
`this->valueless_after_move()` remains unchanged. -/
theorem copyAssignDistinct_thrown_valueless (m : Model A Ty V Γ E) (T : Ty) (this other)
    (w : World A Ty V Γ) (h : (copyAssignDistinct m T this other w).thrown ≠ none) :
    valuelessAfterMove (copyAssignDistinct m T this other w).this = valuelessAfterMove this := by
  cases this with | mk to ta =>
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [copyAssignDistinct] at h
  | some oo =>
    by_cases he : m.allocEq ta oa = true
    · cases to with
      | some t => simp [copyAssignDistinct, he, valuelessAfterMove, State.valueless]
      | none =>
        simp only [copyAssignDistinct, he, ite_true] at h ⊢
        generalize constructOwned m _ T _ w = r at h ⊢
        rcases r with e | ⟨n, w'⟩ <;> simp_all
    · simp only [copyAssignDistinct, he] at h ⊢
      generalize constructOwned m _ T _ w = r at h ⊢
      rcases r with e | ⟨n, w'⟩ <;> simp_all

/-- [indirect.assign]/4: if an exception is thrown during the call to `T`'s
selected copy constructor (the construction path: `*this` valueless or the
allocators unequal), there is no effect. -/
theorem copyAssignDistinct_thrown_construct (m : Model A Ty V Γ E) (T : Ty) (this other)
    (w : World A Ty V Γ) (hp : this.valueless = true ∨ m.allocEq this.alloc other.alloc = false)
    (h : (copyAssignDistinct m T this other w).thrown ≠ none) :
    (copyAssignDistinct m T this other w).this = this ∧
    (copyAssignDistinct m T this other w).world = w := by
  cases this with | mk to ta =>
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [copyAssignDistinct] at h
  | some oo =>
    have hsel : (if m.allocEq ta oa = true then to else none) = none := by
      rcases hp with hp | hp
      · cases to <;> simp_all [State.valueless]
      · simp_all
    simp only [copyAssignDistinct, hsel] at h ⊢
    generalize constructOwned m _ T _ w = r at h ⊢
    rcases r with e | ⟨n, w'⟩ <;> simp_all

/-- [indirect.assign]/4: if an exception is thrown during the call to `T`'s
copy assignment, the state of the owned object is as defined by the exception
safety guarantee of `T`'s copy assignment (the model's `assign`); the object
stays in place and the allocator is not replaced. -/
theorem copyAssignDistinct_assign_path (m : Model A Ty V Γ E) (T : Ty) (this other)
    (w : World A Ty V Γ) (t oo : Owned Ty V) (ht : this.owned = some t)
    (ho : other.owned = some oo) (he : m.allocEq this.alloc other.alloc = true) :
    (copyAssignDistinct m T this other w).this.owned =
      some { t with value := (m.assign t.value (.lvalue oo.value)).1 } ∧
    (copyAssignDistinct m T this other w).thrown = (m.assign t.value (.lvalue oo.value)).2 ∧
    (copyAssignDistinct m T this other w).world.trace =
      w.trace ++ [.assign t.ptr (.lvalue oo.value)] ∧
    ((copyAssignDistinct m T this other w).thrown ≠ none →
      (copyAssignDistinct m T this other w).this.alloc = this.alloc) := by
  cases this with | mk to ta =>
  cases other with | mk oo' oa =>
  simp only at ht ho he
  subst ht ho
  simp [copyAssignDistinct, he]
  intro h; cases hr : (m.assign t.value (.lvalue oo.value)).2 <;> simp_all

/-- Copy assignment never modifies `other` ([indirect.assign]/2: `other` is a
`const indirect&`). -/
theorem copyAssignDistinct_other (m : Model A Ty V Γ E) (T : Ty) (this other)
    (w : World A Ty V Γ) : (copyAssignDistinct m T this other w).other = other := by
  unfold copyAssignDistinct
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- [indirect.assign]/2: if no exception is thrown, `*this` is valueless
afterwards exactly if `other` is. -/
theorem copyAssignDistinct_valueless (m : Model A Ty V Γ E) (T : Ty) (this other)
    (w : World A Ty V Γ) (h : (copyAssignDistinct m T this other w).thrown = none) :
    (copyAssignDistinct m T this other w).this.valueless = other.valueless := by
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [copyAssignDistinct, State.valueless]
  | some oo =>
    simp only [copyAssignDistinct] at h ⊢
    split
    · simp [State.valueless]
    · generalize constructOwned m _ T _ w = r at h ⊢
      rcases r with e | ⟨n, w'⟩ <;> simp_all [State.valueless]

/-- [indirect.general]/4 with [indirect.assign]/2: copy assignment replaces
the allocator only if `propagate_on_container_copy_assignment::value` (and no
exception is thrown), and then with a copy of `other`'s. -/
theorem copyAssignDistinct_alloc (m : Model A Ty V Γ E) (T : Ty) (this other)
    (w : World A Ty V Γ) :
    (copyAssignDistinct m T this other w).this.alloc =
      (if m.pocca && (copyAssignDistinct m T this other w).thrown.isNone
        then other.alloc else this.alloc) := by
  cases other with | mk oo oa =>
  cases oo with
  | none => cases hp : m.pocca <;> simp [copyAssignDistinct, hp]
  | some oo =>
    simp only [copyAssignDistinct]
    split
    · rfl
    · split
      · simp
      · cases hp : m.pocca <;> simp

/-- [indirect.assign]/2: when a new owned object is constructed, the
allocator used is `other`'s if the allocator needs updating and `*this`'s
otherwise, the argument is the owned object of `other`, and the previously
owned object is destroyed afterwards with the old allocator. -/
theorem copyAssignDistinct_construct_path (m : Model A Ty V Γ E) (T : Ty) (this other)
    (w : World A Ty V Γ) (oo : Owned Ty V) (ho : other.owned = some oo)
    (hp : this.valueless = true ∨ m.allocEq this.alloc other.alloc = false)
    (h : (copyAssignDistinct m T this other w).thrown = none) :
    ∃ n w', constructOwned m (if m.pocca then other.alloc else this.alloc) T
        [.lvalue oo.value] w = .ok (n, w') ∧
      (copyAssignDistinct m T this other w).this.owned = some n ∧
      (copyAssignDistinct m T this other w).world = dtor this w' := by
  cases this with | mk to ta =>
  cases other with | mk oo' oa =>
  simp only at ho; subst ho
  have hsel : (if m.allocEq ta oa = true then to else none) = none := by
    rcases hp with hp | hp
    · cases to <;> simp_all [State.valueless]
    · simp_all
  simp only [copyAssignDistinct, hsel] at h ⊢
  split at h
  · simp at h
  · rename_i n w' hc
    exact ⟨n, w', hc, by simp, by simp [dtor]⟩

/-- [indirect.assign]/6–9: move assignment of `indirect`. -/
def moveAssign (m : Model A Ty V Γ E) (this : State A Ty V) (rhs : Rhs (State A Ty V))
    (w : World A Ty V Γ) : AssignResult A Ty V Γ E :=
  CppStd.Memory.Part04.moveAssign m moveChoice this rhs w

/-- [indirect.assign]/7: *Postconditions* of move assignment from a distinct
object: if no exception is thrown, `other` is valueless. -/
theorem moveAssign_other_valueless (m : Model A Ty V Γ E) (this other : State A Ty V)
    (w : World A Ty V Γ) (h : (moveAssign m this (.distinct other) w).thrown = none) :
    (moveAssign m this (.distinct other) w).other.valueless = true := by
  cases other with | mk oo oa =>
  cases oo with
  | none => simp [moveAssign, CppStd.Memory.Part04.moveAssign, moveAssignDistinct, State.valueless]
  | some oo =>
    by_cases hc : (m.pocma || m.allocEq this.alloc oa) = true
    · simp [moveAssign, CppStd.Memory.Part04.moveAssign, moveAssignDistinct, hc, State.valueless]
    · cases hco : constructOwned m this.alloc oo.ty [.rvalue oo.value] w with
      | error e =>
        simp [moveAssign, CppStd.Memory.Part04.moveAssign, moveAssignDistinct, hc, hco] at h
      | ok r =>
        simp [moveAssign, CppStd.Memory.Part04.moveAssign, moveAssignDistinct, hc, hco,
          sourceAfterMove, moveChoice, State.valueless]

/-- [indirect.assign]/9: if any exception is thrown by move assignment, there
are no effects on `*this` or `other`. -/
theorem moveAssign_thrown (m : Model A Ty V Γ E) (this : State A Ty V)
    (other : State A Ty V) (w : World A Ty V Γ)
    (h : (moveAssign m this (.distinct other) w).thrown ≠ none) :
    (moveAssign m this (.distinct other) w).this = this ∧
    (moveAssign m this (.distinct other) w).other = other :=
  let r := moveAssignDistinct_thrown m moveChoice this other w h
  ⟨r.1, r.2.1⟩

/-- [indirect.assign]/11–12: `operator=(U&& u)`: if `*this` is valueless,
constructs an owned object of type `T` with `std::forward<U>(u)` using
*`alloc`*; otherwise equivalent to `**this = std::forward<U>(u)`. Returns
`*this` afterwards, the world, and the exception thrown, if any. -/
def assignFwd (m : Model A Ty V Γ E) (T : Ty) (this : State A Ty V) (u : Γ)
    (w : World A Ty V Γ) : State A Ty V × World A Ty V Γ × Option E :=
  match this.owned with
  | none =>
    match constructOwned m this.alloc T [.fwd u] w with
    | .error e => (this, w, some e)
    | .ok (o, w') => (⟨some o, this.alloc⟩, w', none)
  | some o =>
    let r := m.assign o.value (.fwd u)
    (⟨some { o with value := r.1 }, this.alloc⟩,
      { w with trace := w.trace ++ [.assign o.ptr (.fwd u)] }, r.2)

/-- [indirect.assign]/11 with [indirect.general]/4: `operator=(U&&)` never
replaces the allocator, and after it returns normally `*this` is not
valueless. -/
theorem assignFwd_spec (m : Model A Ty V Γ E) (T : Ty) (this : State A Ty V) (u : Γ)
    (w : World A Ty V Γ) :
    (assignFwd m T this u w).1.alloc = this.alloc ∧
    ((assignFwd m T this u w).2.2 = none → (assignFwd m T this u w).1.valueless = false) := by
  unfold assignFwd
  split
  · split <;> simp [State.valueless]
  · simp [State.valueless]

/-- [indirect.assign]/11: a non-valueless `*this` keeps its owned object's
storage: the value is assigned in place, nothing is allocated. -/
theorem assignFwd_in_place (m : Model A Ty V Γ E) (T : Ty) (this : State A Ty V) (u : Γ)
    (w : World A Ty V Γ) (o : Owned Ty V) (h : this.owned = some o) :
    (assignFwd m T this u w).1.owned = some { o with value := (m.assign o.value (.fwd u)).1 } ∧
    (assignFwd m T this u w).2.1.trace = w.trace ++ [.assign o.ptr (.fwd u)] := by
  simp [assignFwd, h]

/-! ### [indirect.relops], [indirect.comp.with.t] -/

end

/-- The result of a three-way comparison ([cmp.categories]): the values of
`partial_ordering`, of which `strong_ordering` and `weak_ordering` use the
first three. -/
inductive CmpResult where
  | less | equivalent | greater | unordered
  deriving Repr, DecidableEq

/-- `a <=> b` on `bool` operands ([expr.spaceship]/4: `false < true`). -/
def boolCmp : Bool → Bool → CmpResult
  | false, true => .less
  | true, false => .greater
  | _, _ => .equivalent

/-- *`synth-three-way`* ([expos.only.entity]) for a type compared by `<`
only: `less` if `a < b`, `greater` if `b < a`, otherwise `equivalent`.
Minimal local definition; for types with `<=>` the comparison itself is
passed to `cmp`. -/
def synthThreeWay {V W : Type} (lt : V → W → Bool) (gt : V → W → Bool) (a : V) (b : W) :
    CmpResult :=
  if lt a b then .less else if gt a b then .greater else .equivalent

section
variable {A A' Ty Ty' V W : Type}

/-- [indirect.relops]/2: `operator==(const indirect& lhs, const indirect<U, AA>& rhs)`:
if `lhs` is valueless or `rhs` is valueless,
`lhs.valueless_after_move() == rhs.valueless_after_move()`; otherwise
`*lhs == *rhs`. `eqV` is `==` on the owned values. -/
def eq (eqV : V → W → Bool) (lhs : State A Ty V) (rhs : State A' Ty' W) : Bool :=
  match lhs.owned, rhs.owned with
  | some a, some b => eqV a.value b.value
  | _, _ => valuelessAfterMove lhs == valuelessAfterMove rhs

/-- [indirect.relops]/3: `operator<=>(const indirect& lhs, const indirect<U, AA>& rhs)`:
if `lhs` is valueless or `rhs` is valueless,
`!lhs.valueless_after_move() <=> !rhs.valueless_after_move()`; otherwise
*`synth-three-way`*`(*lhs, *rhs)`. -/
def cmp (synth : V → W → CmpResult) (lhs : State A Ty V) (rhs : State A' Ty' W) : CmpResult :=
  match lhs.owned, rhs.owned with
  | some a, some b => synth a.value b.value
  | _, _ => boolCmp (!valuelessAfterMove lhs) (!valuelessAfterMove rhs)

/-- [indirect.comp.with.t]/2: `operator==(const indirect& lhs, const U& rhs)`:
if `lhs` is valueless, `false`; otherwise `*lhs == rhs`. -/
def eqT (eqV : V → W → Bool) (lhs : State A Ty V) (rhs : W) : Bool :=
  match lhs.owned with
  | none => false
  | some a => eqV a.value rhs

/-- [indirect.comp.with.t]/3: `operator<=>(const indirect& lhs, const U& rhs)`:
if `lhs` is valueless, `strong_ordering::less`; otherwise
*`synth-three-way`*`(*lhs, rhs)`. -/
def cmpT (synth : V → W → CmpResult) (lhs : State A Ty V) (rhs : W) : CmpResult :=
  match lhs.owned with
  | none => .less
  | some a => synth a.value rhs

/-- [indirect.relops]/2: two valueless objects compare equal; a valueless and
a non-valueless object compare unequal. -/
theorem eq_valueless (eqV : V → W → Bool) (lhs : State A Ty V) (rhs : State A' Ty' W)
    (h : lhs.valueless = true ∨ rhs.valueless = true) :
    eq eqV lhs rhs = (lhs.valueless == rhs.valueless) := by
  cases lhs with | mk lo la =>
  cases rhs with | mk ro ra =>
  cases lo <;> cases ro <;> simp_all [eq, State.valueless, valuelessAfterMove]

/-- [indirect.relops]/3: a valueless object is less than any non-valueless
one, and equivalent to any valueless one. -/
theorem cmp_valueless_left (synth : V → W → CmpResult) (lhs : State A Ty V)
    (rhs : State A' Ty' W) (h : lhs.valueless = true) :
    cmp synth lhs rhs = (if rhs.valueless then .equivalent else .less) := by
  cases lhs with | mk lo la =>
  cases rhs with | mk ro ra =>
  cases lo <;> cases ro <;> simp_all [cmp, State.valueless, valuelessAfterMove, boolCmp]

/-- [indirect.relops]/3: a non-valueless object is greater than a valueless one. -/
theorem cmp_valueless_right (synth : V → W → CmpResult) (lhs : State A Ty V)
    (rhs : State A' Ty' W) (h : rhs.valueless = true) :
    cmp synth lhs rhs = (if lhs.valueless then .equivalent else .greater) := by
  cases lhs with | mk lo la =>
  cases rhs with | mk ro ra =>
  cases lo <;> cases ro <;> simp_all [cmp, State.valueless, valuelessAfterMove, boolCmp]

/-- [indirect.relops]/2: `==` is reflexive if `==` on `T` is. -/
theorem eq_refl (eqV : V → V → Bool) (hr : ∀ v, eqV v v = true) (x : State A Ty V) :
    eq eqV x x = true := by
  cases x with | mk o a => cases o <;> simp [eq, hr]

/-- [indirect.relops]/2: `==` is symmetric if `==` on the owned values is
(also across different allocators). -/
theorem eq_symm (eqV : V → V → Bool) (hs : ∀ a b, eqV a b = eqV b a) (x : State A Ty V)
    (y : State A' Ty' V) : eq eqV x y = eq eqV y x := by
  cases x with | mk xo xa =>
  cases y with | mk yo ya =>
  cases xo <;> cases yo <;> simp [eq, hs, valuelessAfterMove, State.valueless]

/-- [indirect.relops]/2: `==` is transitive if `==` on the owned values is,
so with the two theorems above it is an equivalence relation whenever `==`
on `T` is one. -/
theorem eq_trans (eqV : V → V → Bool)
    (ht : ∀ a b c, eqV a b = true → eqV b c = true → eqV a c = true)
    (x y z : State A Ty V) (h1 : eq eqV x y = true) (h2 : eq eqV y z = true) :
    eq eqV x z = true := by
  cases x with | mk xo xa =>
  cases y with | mk yo ya =>
  cases z with | mk zo za =>
  cases xo <;> cases yo <;> cases zo <;>
    simp_all [eq, valuelessAfterMove, State.valueless]
  exact ht _ _ _ h1 h2

/-- [indirect.relops]/2–3: `<=>` yields `equivalent` exactly when `==` yields
`true`, provided that holds for the owned values. -/
theorem cmp_equivalent_iff_eq (eqV : V → W → Bool) (synth : V → W → CmpResult)
    (hc : ∀ a b, synth a b = .equivalent ↔ eqV a b = true)
    (x : State A Ty V) (y : State A' Ty' W) :
    cmp synth x y = .equivalent ↔ eq eqV x y = true := by
  cases x with | mk xo xa =>
  cases y with | mk yo ya =>
  cases xo <;> cases yo <;>
    simp [cmp, eq, hc, valuelessAfterMove, State.valueless, boolCmp]

/-- [indirect.relops]/3: "less" is transitive on indirect objects if it is
on the owned values: valueless objects sort before all others. -/
theorem cmp_less_trans (synth : V → V → CmpResult)
    (ht : ∀ a b c, synth a b = .less → synth b c = .less → synth a c = .less)
    (x y z : State A Ty V) (h1 : cmp synth x y = .less) (h2 : cmp synth y z = .less) :
    cmp synth x z = .less := by
  cases x with | mk xo xa =>
  cases y with | mk yo ya =>
  cases z with | mk zo za =>
  cases xo <;> cases yo <;> cases zo <;>
    simp_all [cmp, valuelessAfterMove, State.valueless, boolCmp]
  exact ht _ _ _ h1 h2

/-- [indirect.comp.with.t]/2: comparing with a `T` agrees with comparing
with a non-valueless `indirect` owning that value. -/
theorem eqT_eq (eqV : V → W → Bool) (lhs : State A Ty V) (o : Owned Ty' W) (a : A') :
    eqT eqV lhs o.value = eq eqV lhs (⟨some o, a⟩ : State A' Ty' W) := by
  cases lhs with | mk lo la =>
  cases lo <;> simp [eqT, eq, valuelessAfterMove, State.valueless]

/-- [indirect.comp.with.t]/3: likewise for `<=>`: a valueless `lhs` is
`less` than any value. -/
theorem cmpT_cmp (synth : V → W → CmpResult) (lhs : State A Ty V) (o : Owned Ty' W) (a : A') :
    cmpT synth lhs o.value = cmp synth lhs (⟨some o, a⟩ : State A' Ty' W) := by
  cases lhs with | mk lo la =>
  cases lo <;> simp [cmpT, cmp, valuelessAfterMove, State.valueless, boolCmp]

/-! ### [indirect.hash] -/

/-- [indirect.hash]/1: `hash<indirect<T, Allocator>>` is enabled if and only
if `hash<T>` is enabled. -/
def hashEnabled (c : Ctx) : Prop := c.env.hashEnabled c.T

/-- [indirect.hash]/1: `hash<indirect<T, Allocator>>()(i)` evaluates to the
same value as `hash<T>()(*i)` if `i` is not valueless, otherwise to an
implementation-defined value (`valuelessHash`). -/
def hash (hashT : V → Nat) (valuelessHash : Nat) (i : State A Ty V) : Nat :=
  match i.owned with
  | some o => hashT o.value
  | none => valuelessHash

/-- [indirect.hash]/1: for a non-valueless `i`, the hash is `hash<T>()(*i)`. -/
theorem hash_deref (hashT : V → Nat) (valuelessHash : Nat) (i : State A Ty V)
    (h : i.valueless = false) : hash hashT valuelessHash i = hashT (deref i h).value := by
  simp [hash, deref_owned i h]

/-- [indirect.hash]/1 with [indirect.relops]/2: if equal values of `T` have
equal hashes, then equal indirect objects have equal hashes ([hash.requirements]). -/
theorem hash_eq_of_eq (eqV : V → V → Bool) (hashT : V → Nat) (valuelessHash : Nat)
    (hh : ∀ a b, eqV a b = true → hashT a = hashT b) (x : State A Ty V) (y : State A' Ty' V)
    (h : eq eqV x y = true) : hash hashT valuelessHash x = hash hashT valuelessHash y := by
  cases x with | mk xo xa =>
  cases y with | mk yo ya =>
  cases xo <;> cases yo <;> simp_all [eq, hash, valuelessAfterMove, State.valueless]
  exact hh _ _ h

end

end Indirect

end CppStd.Memory.Part04
