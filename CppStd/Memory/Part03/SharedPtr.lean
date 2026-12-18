import CppStd.Memory.Part03.Owners
import CppStd.Memory.Part03.Types

/-!
# `shared_ptr` — general, constructors, destructor, assignment, modifiers, observers
([util.smartptr.shared.general], [util.smartptr.shared.const], [util.smartptr.shared.dest],
[util.smartptr.shared.assign], [util.smartptr.shared.mod], [util.smartptr.shared.obs])
-/

namespace CppStd.Memory.Part03
open World

/-- The result of one operation on the world: the new world, the outcome and
the actions performed on owned objects. -/
structure Step (α : Type) where
  world : World
  out : Outcome α
  events : List Action
  deriving Repr

/-- The kinds of exceptions a `shared_ptr` constructor may throw
([util.smartptr.shared.const]/6, /12: `bad_alloc`, or an implementation-defined
exception type when a resource other than memory cannot be obtained). -/
def CtorException (e : Exception) : Prop := e = .badAlloc ∨ ∃ k, e = .resource k

namespace SharedPtr

/-- The `shared_ptr` object at index `i` (an empty one if there is none). -/
def ptrAt (w : World) (i : Nat) : Ptr := (w.var? i).map Var.ptr |>.getD {}

/-- `use_count()` of the object `p` ([util.smartptr.shared.obs]/11): the number
of `shared_ptr` objects sharing ownership with it, `0` when it is empty. -/
def useCount (w : World) (p : Ptr) : Nat :=
  match p.ctrl with
  | some g => w.sharedOwners g
  | none => 0

/-- `get()`: the stored pointer ([util.smartptr.shared.obs]/1). -/
def get (p : Ptr) : Addr := p.stored

/-- `*get()` ([util.smartptr.shared.obs]/2): the object referred to.
Precondition: `get() != nullptr`. -/
def deref (w : World) (p : Ptr) : Obj := w.obj p.stored

/-- `operator->` returns `get()` ([util.smartptr.shared.obs]/3). -/
def arrow (p : Ptr) : Addr := p.stored

/-- `get()[i]` ([util.smartptr.shared.obs]/4): the `i`th element of the array.
Hard precondition: `i ≥ 0` and `i < N` when `T` is `U[N]`. -/
def subscript (w : World) (p : Ptr) (i : Nat) : Obj := w.obj (p.stored + i)

/-- `explicit operator bool` ([util.smartptr.shared.obs]/12). -/
def toBool (p : Ptr) : Bool := p.stored != 0

theorem toBool_iff (p : Ptr) : toBool p = true ↔ p.stored ≠ 0 := by
  simp [toBool]

/-- The precondition of `operator*`, `operator->` and `operator[]`
([util.smartptr.shared.obs]/2, /5, /8): `get() != nullptr`. -/
def nonNull (p : Ptr) : Bool := get p != 0

theorem nonNull_iff (p : Ptr) : nonNull p = true ↔ get p ≠ 0 := by
  simp [nonNull, bne_iff_ne]

/-- `i` is within bounds of the array `T`: `i >= 0` always holds for `Nat`, and
`i < N` when `T` is `U[N]` ([util.smartptr.shared.obs]/9). -/
def inBounds (T : QualType) (i : Nat) : Bool :=
  match arrayShape T with
  | .known _ n => decide (i < n)
  | _ => true

theorem inBounds_known {u : QualType} {n : Nat} {i : Nat} : inBounds (.mk {} (.array u (some n))) i = decide (i < n) := by
  simp [inBounds, arrayShape_known]

theorem inBounds_nonArray (T : QualType) (i : Nat) (h : arrayShape T = .nonArray) : inBounds T i = true := by
  simp [inBounds, h]

/-- Behavior of an element access `*p`, `p->`, `p[i]`: defined iff the stored
pointer is non-null and the index is in bounds; otherwise undefined behavior
([util.smartptr.shared.obs]/2, /5, /9). -/
def accessBehavior (p : Ptr) (T : QualType) (i : Nat) : BehaviorClass :=
  if nonNull p && inBounds T i then .defined else .undefined

theorem accessBehavior_null (p : Ptr) (T : QualType) (i : Nat) (h : get p = 0) :
    accessBehavior p T i = .undefined := by
  simp [accessBehavior, nonNull, h]

theorem accessBehavior_outOfBounds (p : Ptr) {u : QualType} {n : Nat} {i : Nat} (h : n ≤ i) :
    accessBehavior p (.mk {} (.array u (some n))) i = .undefined := by
  rw [show accessBehavior p _ i = if nonNull p && inBounds _ i then BehaviorClass.defined else BehaviorClass.undefined from rfl,
    inBounds_known, decide_eq_false (show ¬ i < n by omega)]
  simp

theorem accessBehavior_ok (p : Ptr) (T : QualType) (i : Nat) (h : nonNull p = true) (hb : inBounds T i = true) :
    accessBehavior p T i = .defined := by
  simp [accessBehavior, h, hb]

/-- The remarks of [util.smartptr.shared.obs]/4, /7, /11: whether `operator*`,
`operator->` and `operator[]` are declared for an array type (or `void`), and their
return type, are unspecified; each implementation fixes them. -/
structure ObserverDeclarations where
  /-- Whether `operator*` is declared (unspecified for array types and `void`). -/
  deref : Bool
  /-- Whether `operator->` is declared (unspecified for array types). -/
  arrow : Bool
  /-- Whether `operator[]` is declared (unspecified when `T` is not an array type). -/
  subscript : Bool
  deriving DecidableEq, Inhabited

/-! ## Whether `weak-this` is expired -/

/-- `expired()` of a `weak_ptr` object `q`: it is empty or no `shared_ptr`
shares ownership with it ([util.smartptr.weak.obs]/2). -/
def weakExpired (w : World) (q : Ptr) : Bool :=
  match q.ctrl with
  | none => true
  | some g => w.sharedOwners g == 0

/-- [util.smartptr.shared.const]/1: "enables `shared_from_this` with `p`" —
if `Y` has an unambiguous and accessible `enable_shared_from_this` base class,
`p != nullptr` and `p->weak-this` is expired, the statement
`p->weak-this = shared_ptr<remove_cv_t<Y>>(*this, const_cast<...>(p))` is
evaluated: an aliasing `shared_ptr` sharing ownership with `*this` (the
object being constructed, at index `i`) and storing `p`, converted to a
`weak_ptr` ([util.smartptr.weak.const]/5). -/
def enableSharedFromThis (w : World) (i : Nat) (p : Addr) (hasBase : Bool) : World :=
  if hasBase = true && p != 0 && weakExpired w (w.obj p).weakThis then
    w.setWeakThis p ⟨p, (ptrAt w i).ctrl⟩
  else w

/-- The assignment to `weak-this` is not atomic: concurrent access to the same
object is a data race ([intro.multithread]), which is undefined behavior. -/
def weakThisRaceBehavior (concurrent : Bool) : BehaviorClass :=
  if concurrent then .undefined else .defined

/-! ## Constructors ([util.smartptr.shared.const]) -/

/-- `constexpr shared_ptr() noexcept` ([util.smartptr.shared.const]/2–3). -/
def ctorDefault (w : World) (i : Nat) : Step Unit := ⟨w.setVar i (.shared {}), .ret (), []⟩

/-- The constructors `shared_ptr(Y* p)`, `shared_ptr(p, d)`,
`shared_ptr(p, d, a)`, `shared_ptr(nullptr, d)`, `shared_ptr(nullptr, d, a)`
([util.smartptr.shared.const]/7–17): the object constructed at index `i` owns
`p` with the release actions of `c`; `fail` is the exception thrown while
obtaining the control block (none if no exception). -/
def ctorOwns (w : World) (i : Nat) (p : Addr) (c : Ctrl) (fail : Option Exception) (enable : Bool) :
    Step Unit :=
  match fail with
  | some e => ⟨w, .exc e, c.release⟩
  | none =>
    let (w1, g) := w.addCtrl c
    let w2 := w1.setVar i (.shared ⟨p, some g⟩)
    ⟨enableSharedFromThis w2 i p enable, .ret (), []⟩

/-- `shared_ptr(const shared_ptr<Y>& r, element_type* p)` and the rvalue
overload ([util.smartptr.shared.const]/18–21). -/
def ctorAlias (w : World) (i r : Nat) (p : Addr) (move : Bool) : Step Unit :=
  let rp := ptrAt w r
  let w1 := w.setVar i (.shared ⟨p, rp.ctrl⟩)
  ⟨if move then w1.setVar r (.shared {}) else w1, .ret (), []⟩

/-- `shared_ptr(const shared_ptr<Y>& r)` ([util.smartptr.shared.const]/22–24). -/
def ctorCopy (w : World) (i r : Nat) : Step Unit := ⟨w.setVar i (.shared (ptrAt w r)), .ret (), []⟩

/-- `shared_ptr(shared_ptr<Y>&& r)` ([util.smartptr.shared.const]/25–27). -/
def ctorMove (w : World) (i r : Nat) : Step Unit :=
  ⟨(w.setVar i (.shared (ptrAt w r))).setVar r (.shared {}), .ret (), []⟩

/-- `explicit shared_ptr(const weak_ptr<Y>& r)` ([util.smartptr.shared.const]/28–31). -/
def ctorWeak (w : World) (i r : Nat) : Step Unit :=
  let rp := ptrAt w r
  if weakExpired w rp then ⟨w, .exc .badWeakPtr, []⟩
  else ⟨w.setVar i (.shared rp), .ret (), []⟩

/-- The `unique_ptr<Y, D>&& r` the last constructor takes: its stored pointer,
its deleter, and whether `D` is a reference type (then the deleter is bound
by reference rather than moved). -/
structure UniquePtr where
  /-- `r.get()` / `r.release()`. -/
  ptr : Addr
  /-- `r.get_deleter()`. -/
  deleter : Deleter
  /-- `D` is a reference type. -/
  refDeleter : Bool
  deriving Repr, DecidableEq

/-- The ownership group created from `r.release()` and `std::move(r.get_deleter())`
or `ref(r.get_deleter())`. -/
def UniquePtr.ctrl (u : UniquePtr) : Ctrl :=
  { Ctrl.ofDeleter u.ptr u.deleter with release := [.deleter { u.deleter with obj := if u.refDeleter then u.deleter.obj else 0 } u.ptr] }

/-- `shared_ptr(unique_ptr<Y, D>&& r)` ([util.smartptr.shared.const]/28–29): when
`r.get() == nullptr` it is `shared_ptr()`; otherwise the group owns `r.release()`
with a deleter moved from `r.get_deleter()`, or bound by reference when `D` is
a reference type (`ref(r.get_deleter())`). -/
def ctorUnique (w : World) (i : Nat) (u : UniquePtr) (fail : Option Exception) : Step Unit :=
  if u.ptr = 0 then ctorDefault w i
  else ctorOwns w i u.ptr u.ctrl fail false

/-! ## Destructor ([util.smartptr.shared.dest]) -/

/-- Store `p` in the object at `i` and release the ownership it had before. -/
def assignPtr (w : World) (i : Nat) (p : Ptr) : Step Unit :=
  let (w1, ev) := (w.setVar i (.shared p)).releaseOpt (ptrAt w i).ctrl
  ⟨w1, .ret (), ev⟩

/-- `constexpr ~shared_ptr()` ([util.smartptr.shared.dest]/1). -/
def destroy (w : World) (i : Nat) : Step Unit := assignPtr w i {}

/-! ## Assignment ([util.smartptr.shared.assign]) -/

/-- `operator=(const shared_ptr<Y>& r)`: equivalent to
`shared_ptr(r).swap(*this)` ([util.smartptr.shared.assign]/1–3). -/
def assignCopy (w : World) (i r : Nat) : Step Unit := assignPtr w i (ptrAt w r)

/-- `operator=(shared_ptr<Y>&& r)`: equivalent to
`shared_ptr(std::move(r)).swap(*this)` ([util.smartptr.shared.assign]/4–5). -/
def assignMove (w : World) (i r : Nat) : Step Unit :=
  let rp := ptrAt w r
  let (w1, ev) := (w.setVar i (.shared rp)).releaseOpt (ptrAt w i).ctrl
  ⟨w1.setVar r (.shared {}), .ret (), ev⟩

/-- `operator=(unique_ptr<Y, D>&& r)`: equivalent to
`shared_ptr(std::move(r)).swap(*this)` ([util.smartptr.shared.assign]/6–7). -/
def assignUnique (w : World) (i : Nat) (u : UniquePtr) (fail : Option Exception) : Step Unit :=
  if u.ptr = 0 then assignPtr w i {}
  else
    match ctorOwns w i u.ptr u.ctrl fail false with
    | ⟨w1, .ret (), []⟩ =>
      let (w2, ev) := w1.releaseOpt (ptrAt w i).ctrl
      ⟨w2, .ret (), ev⟩
    | s => s

/-! ## Modifiers ([util.smartptr.shared.mod]) -/

/-- `swap(shared_ptr& r)`: exchanges the contents of `*this` and `r`
([util.smartptr.shared.mod]/1). -/
def swap (w : World) (i j : Nat) : Step Unit :=
  let a := ptrAt w i
  let b := ptrAt w j
  ⟨(w.setVar i (.shared b)).setVar j (.shared a), .ret (), []⟩

/-- `reset()` ([util.smartptr.shared.mod]/2). -/
def reset (w : World) (i : Nat) : Step Unit := assignPtr w i {}

/-- `reset(Y* p)` ([util.smartptr.shared.mod]/3). -/
def resetPtr (w : World) (i : Nat) (p : Addr) (c : Ctrl) (fail : Option Exception) : Step Unit :=
  match ctorOwns w i p c fail false with
  | ⟨w1, .ret (), []⟩ =>
    let (w2, ev) := w1.releaseOpt (ptrAt w i).ctrl
    ⟨w2, .ret (), ev⟩
  | s => s

/-! ## Basic lemmas about the object at an index -/

theorem ptrAt_setVar_eq (w : World) (i : Nat) (v : Var) (h : i < w.vars.length) : ptrAt (w.setVar i v) i = v.ptr := by
  simp [ptrAt, var?_setVar_eq w i v h]

theorem ptrAt_setVar_ne (w : World) (i j : Nat) (v : Var) (h : i ≠ j) : ptrAt (w.setVar i v) j = ptrAt w j := by
  simp [ptrAt, var?_setVar_ne w i j v h]

theorem ptrAt_shared (w : World) (i : Nat) (p : Ptr) (h : w.var? i = some (.shared p)) : ptrAt w i = p := by
  simp only [ptrAt, h]
  rfl

/-- The object at a valid index is in the world. -/
theorem ptrAt_of_var? {w : World} {i : Nat} {v : Var} (h : w.var? i = some v) : ptrAt w i = v.ptr := by
  simp only [ptrAt, h]
  rfl

theorem var?_mem {w : World} {i : Nat} {v : Var} (h : w.var? i = some v) : v ∈ w.vars :=
  List.mem_of_getElem? h

theorem enableSharedFromThis_vars (w : World) (i : Nat) (p : Addr) (b : Bool) :
    (enableSharedFromThis w i p b).vars = w.vars := by
  unfold enableSharedFromThis
  split
  · exact setWeakThis_vars _ _ _
  · rfl

theorem enableSharedFromThis_var? (w : World) (i p : Nat) (b : Bool) (j : Nat) :
    (enableSharedFromThis w i p b).var? j = w.var? j := by
  unfold enableSharedFromThis
  split
  · exact setWeakThis_var _ _ _ _
  · rfl

/-- [util.smartptr.shared.general]/5: enabling `shared_from_this` touches only the
`weak-this` `weak_ptr` object inside the object `p` refers to. -/
theorem enableSharedFromThis_touches (w : World) (i p : Nat) (b : Bool) :
    Touches w (enableSharedFromThis w i p b) [] := by
  unfold enableSharedFromThis
  split
  · exact touches_setWeakThis _ _ _
  · exact touches_of_vars_objs rfl rfl

/-- `shared_from_this` is enabled with `p` when `Y` has the base class,
`p != nullptr` and `weak-this` was expired ([util.smartptr.shared.const]/1). -/
theorem enableSharedFromThis_effect (w : World) (i : Nat) (p : Addr) (hasBase : Bool)
    (hm : p ∈ w.objs.map Prod.fst)
    (h : hasBase = true ∧ p ≠ 0 ∧ weakExpired w (w.obj p).weakThis = true) :
    ((enableSharedFromThis w i p hasBase).obj p).weakThis = ⟨p, (ptrAt w i).ctrl⟩ := by
  unfold enableSharedFromThis
  rw [ite_eq_left (by simp [h.1, h.2.1, h.2.2]), setWeakThis_obj_self _ _ _ hm]

/-- ... and otherwise nothing changes. -/
theorem enableSharedFromThis_nothing (w : World) (i p : Nat) (hasBase : Bool)
    (h : ¬ (hasBase = true ∧ p ≠ 0 ∧ weakExpired w (w.obj p).weakThis = true)) :
    enableSharedFromThis w i p hasBase = w := by
  unfold enableSharedFromThis
  rw [ite_eq_right (by simpa using h)]

theorem ctorOwns_fail (w : World) (i : Nat) (p : Addr) (c : Ctrl) (e : Exception) (b : Bool) :
    ctorOwns w i p c (some e) b = ⟨w, .exc e, c.release⟩ := rfl

/-! ## The allocator overloads ([util.smartptr.shared.const]/9–13) -/

/-- The `allocator_traits<A>` operations the allocator overloads rely on
([util.smartptr.shared.const]/10, /13): `A` meets the Allocator requirements, so a
copy of `a` can allocate the memory for internal use (the control block) and
fails only by throwing an exception. -/
structure Allocator where
  /-- `a.allocate(n)` for the control block: `none` on success, or the exception
  thrown by `allocate`. -/
  allocate : Nat → Option Exception
  deriving Inhabited

/-- `shared_ptr(Y* p, D d, A a)` and `shared_ptr(nullptr_t p, D d, A a)`
([util.smartptr.shared.const]/11): the control block is allocated with a copy of
`a` before the object is owned; if that allocation (or the constructor) throws,
`d(p)` is called and nothing else changes. The ownership of `p` is otherwise
that of the two-argument overload. -/
def ctorOwnsAlloc (w : World) (i : Nat) (p : Addr) (c : Ctrl) (a : Allocator) (fail : Option Exception)
    (enable : Bool) : Step Unit :=
  match fail with
  | some e => ⟨w, .exc e, c.release⟩
  | none =>
    match a.allocate 1 with
    | some e => ⟨w, .exc e, c.release⟩
    | none => ctorOwns w i p c none enable

/-- If the allocator throws, the deleter is called and the constructor has no
other effect ([util.smartptr.shared.const]/11: "If an exception is thrown, d(p) is called"). -/
theorem ctorOwnsAlloc_alloc_fail (w : World) (i : Nat) (p : Addr) (c : Ctrl) (a : Allocator) (e : Exception)
    (b : Bool) (h : a.allocate 1 = some e) : ctorOwnsAlloc w i p c a none b = ⟨w, .exc e, c.release⟩ := by
  simp only [ctorOwnsAlloc, h]

theorem ctorOwnsAlloc_init_fail (w : World) (i : Nat) (p : Addr) (c : Ctrl) (a : Allocator) (e : Exception)
    (b : Bool) : ctorOwnsAlloc w i p c a (some e) b = ⟨w, .exc e, c.release⟩ := by
  simp only [ctorOwnsAlloc]

/-- The allocator is used only for the internal control block: when its allocation
succeeds, the resulting ownership, stored pointer, use count and
`shared_from_this` behaviour are those of `shared_ptr(Y* p, D d)`
([util.smartptr.shared.const]/11–12). -/
theorem ctorOwnsAlloc_eq_ctorOwns (w : World) (i : Nat) (p : Addr) (c : Ctrl) (a : Allocator) (b : Bool)
    (h : a.allocate 1 = none) : ctorOwnsAlloc w i p c a none b = ctorOwns w i p c none b := by
  simp only [ctorOwnsAlloc, h]

theorem ctorOwns_ok (w : World) (i : Nat) (p : Addr) (c : Ctrl) (b : Bool) :
    ctorOwns w i p c none b = ⟨enableSharedFromThis ((w.addCtrl c).1.setVar i (.shared ⟨p, some (w.addCtrl c).2⟩)) i p b, .ret (), []⟩ :=
  rfl

theorem length_setVar (w : World) (i : Nat) (v : Var) : (w.setVar i v).vars.length = w.vars.length := by
  simp [setVar]

/-! ## Specifications -/

/-- [util.smartptr.shared.const]/3: `use_count() == 0 && get() == nullptr`. -/
theorem eraseCtrl_vars (w : World) (g : Nat) : (w.eraseCtrl g).vars = w.vars := rfl

theorem retire_vars (w : World) (g : Nat) : (w.retire g).vars = w.vars := by
  unfold retire
  split
  · rfl
  · rfl

theorem release_vars (w : World) (g : Nat) : (w.release g).1.vars = w.vars := by
  unfold release
  split
  · split
    · split
      · split
        · rw [eraseCtrl_vars]
        · rfl
      · rw [retire_vars]
        split
        · rw [eraseCtrl_vars]
        · rfl
    · rfl
  · rfl

theorem releaseOpt_vars (w : World) (g : Option Nat) : (w.releaseOpt g).1.vars = w.vars := by
  cases g with
  | none => rfl
  | some g => exact release_vars w g

theorem ptrAt_release (w : World) (g : Nat) (i : Nat) : ptrAt (w.release g).1 i = ptrAt w i := by
  simp only [ptrAt, World.var?]
  rw [release_vars w g]

theorem ptrAt_releaseOpt (w : World) (g : Option Nat) (i : Nat) : ptrAt (w.releaseOpt g).1 i = ptrAt w i := by
  simp only [ptrAt, World.var?]
  rw [releaseOpt_vars w g]

theorem ctorDefault_spec (w : World) (i : Nat) (h : i < w.vars.length) :
    useCount (ctorDefault w i).world (ptrAt (ctorDefault w i).world i) = 0 ∧
      get (ptrAt (ctorDefault w i).world i) = 0 ∧
    (ctorDefault w i).out = .ret () ∧ (ctorDefault w i).events = [] := by
  simp only [ctorDefault]
  rw [ptrAt_setVar_eq w i _ h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

/-- [util.smartptr.shared.const]/32–33: `shared_ptr(unique_ptr<Y, D>&&)` is
`shared_ptr()` when `r.get() == nullptr`. -/
theorem ctorUnique_null (w : World) (i : Nat) (u : UniquePtr) (fail : Option Exception) (h : u.ptr = 0) :
    ctorUnique w i u fail = ctorDefault w i := by
  simp only [ctorUnique, h]
  rfl

/-- [util.smartptr.shared.const]/16 (note): the stored pointer of the aliasing
construction is independent of the ownership group it shares; destroying `r`
(and with it, when `r` was the last owner, the group's objects) leaves the
alias's stored pointer untouched — the pointer is not kept valid by the group. -/
theorem ctorAlias_stored_independent (w : World) (i r : Nat) (p : Addr) (hi : i ≠ r) (hi' : i < w.vars.length) :
    ptrAt (destroy (ctorAlias w i r p false).world r).world i = ⟨p, (ptrAt w r).ctrl⟩ := by
  rw [destroy, assignPtr]
  show ptrAt (((ctorAlias w i r p false).world.setVar r (Var.shared {})).releaseOpt _).1 i = _
  rw [ptrAt_releaseOpt, ptrAt_setVar_ne _ r _ _ (Ne.symm hi)]
  simp only [ctorAlias, Bool.false_eq_true, ite_false]
  rw [ptrAt_setVar_eq _ _ _ hi']
  rfl

/-- [util.smartptr.shared.const]/17 (note): aliasing from an empty `shared_ptr`
creates an empty `shared_ptr` with a non-null stored pointer. -/
theorem ctorAlias_empty (w : World) (i r : Nat) (p : Addr) (hr : ptrAt w r = {}) (hi' : i < w.vars.length) :
    ptrAt (ctorAlias w i r p false).world i = ⟨p, none⟩ ∧
      useCount (ctorAlias w i r p false).world (ptrAt (ctorAlias w i r p false).world i) = 0 ∧
      (p ≠ 0 → ptrAt (ctorAlias w i r p false).world i ≠ {}) := by
  have hw : (ctorAlias w i r p false).world = w.setVar i (Var.shared ⟨p, none⟩) := by
    simp [ctorAlias, hr]
  rw [hw]
  have hp : ptrAt (w.setVar i (Var.shared ⟨p, none⟩)) i = ⟨p, none⟩ := by
    show (((w.setVar i (Var.shared ⟨p, none⟩)).var? i).map Var.ptr |>.getD {}) = _
    rw [var?_setVar_eq _ _ _ hi']
    rfl
  rw [hp]
  refine ⟨rfl, rfl, fun hp0 h => ?_⟩
  have h2 : (⟨p, none⟩ : Ptr).stored = ({ } : Ptr).stored := congrArg Ptr.stored h
  simp at h2
  exact hp0 h2

/-- `shared_ptr(const shared_ptr<Y>& r)` ([util.smartptr.shared.const]/22–24):
`get() == r.get() && use_count() == r.use_count()`; both objects share
ownership. -/
theorem ctorCopy_spec (w : World) (i r : Nat) (hi : i < w.vars.length) (hne : i ≠ r) :
    get (ptrAt (ctorCopy w i r).world i) = get (ptrAt (ctorCopy w i r).world r) ∧
      useCount (ctorCopy w i r).world (ptrAt (ctorCopy w i r).world i) =
        useCount (ctorCopy w i r).world (ptrAt (ctorCopy w i r).world r) ∧
      ownerEqual (ptrAt (ctorCopy w i r).world i) (ptrAt (ctorCopy w i r).world r) = true ∧
      (ctorCopy w i r).out = .ret () ∧ (ctorCopy w i r).events = [] := by
  simp only [ctorCopy]
  rw [ptrAt_setVar_eq w i _ hi, ptrAt_setVar_ne w i r _ hne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp only [Var.ptr]
  · exact ownerEqual_refl _
  · trivial
  · trivial

/-- `shared_ptr(shared_ptr<Y>&& r)` ([util.smartptr.shared.const]/25–27):
`*this` contains the old value of `r`; `r` is empty and `r.get() == nullptr`. -/
theorem ctorMove_spec (w : World) (i r : Nat) (hi : i < w.vars.length) (hr : r < w.vars.length) (hne : i ≠ r) :
    ptrAt (ctorMove w i r).world i = ptrAt w r ∧ ptrAt (ctorMove w i r).world r = {} ∧
      get (ptrAt (ctorMove w i r).world r) = 0 ∧
      (ctorMove w i r).out = .ret () ∧ (ctorMove w i r).events = [] := by
  simp only [ctorMove]
  have hr' : r < (w.setVar i (Var.shared (ptrAt w r))).vars.length := by
    rw [length_setVar]; exact hr
  have e1 : ptrAt ((w.setVar i (Var.shared (ptrAt w r))).setVar r (Var.shared {})) i = ptrAt w r :=
    Eq.trans (ptrAt_setVar_ne _ r i _ (Ne.symm hne)) (ptrAt_setVar_eq w i _ hi)
  have e2 : ptrAt ((w.setVar i (Var.shared (ptrAt w r))).setVar r (Var.shared {})) r = ({} : Ptr) :=
    Eq.trans (ptrAt_setVar_eq _ r _ hr') rfl
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

/-- `explicit shared_ptr(const weak_ptr<Y>& r)` ([util.smartptr.shared.const]/28–31):
throws `bad_weak_ptr` when `r.expired()`; otherwise shares ownership with `r`,
stores a copy of `r`'s pointer and `use_count() == r.use_count()`; if an
exception is thrown the constructor has no effect. -/
theorem ctorWeak_spec (w : World) (i r : Nat) (hi : i < w.vars.length) :
    (weakExpired w (ptrAt w r) = true ∧ (ctorWeak w i r).world = w ∧ (ctorWeak w i r).out = .exc .badWeakPtr ∧
        (ctorWeak w i r).events = []) ∨
    (weakExpired w (ptrAt w r) = false ∧ get (ptrAt (ctorWeak w i r).world i) = get (ptrAt w r) ∧
      ownerEqual (ptrAt (ctorWeak w i r).world i) (ptrAt w r) = true ∧
      (ctorWeak w i r).out = .ret () ∧ (ctorWeak w i r).events = []) := by
  simp only [ctorWeak]
  split
  · rename_i h
    exact Or.inl ⟨h, rfl, rfl, rfl⟩
  · rename_i h
    simp only [Bool.not_eq_true] at h
    rw [ptrAt_setVar_eq w i _ hi]
    exact Or.inr ⟨h, rfl, ownerEqual_refl _, rfl, rfl⟩

/-! ## Destructor, assignment, modifiers -/

/-- [util.smartptr.shared.dest]/1, first bullet: if `*this` is empty or shares
ownership with another `shared_ptr` (`use_count() > 1`), there are no side
effects. -/
theorem destroy_no_effect (w : World) (i : Nat) (a : Ptr) (hl : i < w.vars.length)
    (h : w.var? i = some (.shared a)) (h2 : a.isEmpty = true ∨ 1 < w.sharedOwners a.ctrl.get!) :
    (destroy w i).events = [] ∧ ptrAt (destroy w i).world i = {} := by
  simp only [destroy, assignPtr]
  rw [ptrAt_shared w i a h]
  cases ac : a.ctrl with
  | none =>
    refine ⟨rfl, ?_⟩
    rw [ptrAt_releaseOpt, ptrAt_setVar_eq w i _ hl]
    rfl
  | some g =>
    rw [ac] at h2
    simp only [Option.get!_some] at h2
    have hg : (Var.shared a).ownsGroup g = true := by simp [Var.ownsGroup, ac]
    have hv : (w.var? i).any (·.ownsGroup g) = true := by simp only [h, Option.any_some, hg]
    have hg' : (Var.shared ({} : Ptr)).ownsGroup g = false := by simp [Var.ownsGroup]
    rcases h2 with h2 | h2
    · simp [Ptr.isEmpty, ac] at h2
    · show (((w.setVar i (Var.shared {})).release g).snd = [] ∧
          ptrAt ((w.setVar i (Var.shared {})).release g).fst i = {})
      unfold World.release at *
      rw [sharedOwners_setVar_drop _ i _ _ hv hg']
      split
      · rename_i hz
        exact absurd hz (by omega)
      · refine ⟨rfl, ?_⟩
        rw [ptrAt_setVar_eq w i _ hl]
        rfl

/-- `reset()` leaves an empty object ([util.smartptr.shared.mod]/2). -/
theorem reset_spec (w : World) (i : Nat) (hl : i < w.vars.length) :
    (ptrAt (reset w i).world i).isEmpty = true ∧ get (ptrAt (reset w i).world i) = 0 ∧
      (reset w i).out = .ret () := by
  simp only [reset, assignPtr]
  rw [ptrAt_releaseOpt, ptrAt_setVar_eq w i _ hl]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

/-- Restoring an entry of a list yields the original list. -/
theorem list_set_self {α : Type} : ∀ (l : List α) (j : Nat) (v : α), l[j]? = some v → l.set j v = l := by
  intro l
  induction l with
  | nil => intro j v h; simp at h
  | cons a l ih =>
    intro j v h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      rw [← h, List.set_cons_zero]
    | succ j =>
      rw [List.set_cons_succ]
      rw [List.getElem?_cons_succ] at h
      rw [ih j v h]

/-- Restoring two distinct entries of a list yields the original list. -/
theorem list_set_set_ne_restore {α : Type} :
    ∀ (l : List α) (i j : Nat) (u v : α), i ≠ j → l[i]? = some u → l[j]? = some v →
      (l.set j v).set i u = l := by
  intro l
  induction l with
  | nil => intro i j u v _ hi; simp at hi
  | cons a l ih =>
    intro i j u v hij hi hj
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hi hj
        simp only [List.set_cons_succ, List.set_cons_zero, ← Option.some.inj hi]
        congr 1
        exact list_set_self l j v hj
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hi hj
        simp only [List.set_cons_succ, List.set_cons_zero, ← Option.some.inj hj]
        congr 1
        exact list_set_self l i u hi
      | succ j =>
        simp only [List.set_cons_succ, List.getElem?_cons_succ] at hi hj ⊢
        rw [ih i j u v (by omega) hi hj]

/-- Two `shared_ptr` objects exchanged by `swap` are restored by a second `swap`. -/
theorem setVar_setVar_restore (w : World) (i j : Nat) (a b : Ptr) (hij : i ≠ j)
    (hi : w.var? i = some (.shared a)) (hj : w.var? j = some (.shared b)) :
    ((w.setVar j (.shared b)).setVar i (.shared a)) = w := by
  simp only [World.setVar]
  congr 1
  exact list_set_set_ne_restore w.vars i j _ _ hij hi hj

theorem setVar_setVar_ne (w : World) (i j : Nat) (v : Var) (hij : i ≠ j) (u : Var) :
    ((w.setVar j u).setVar i v) = (w.setVar i v).setVar j u := by
  simp only [World.setVar]
  congr 1
  exact (List.set_comm v u hij).symm

theorem setVar_setVar_same (w : World) (i : Nat) (v u : Var) : ((w.setVar i u).setVar i v) = w.setVar i v := by
  simp only [World.setVar]
  congr 1
  exact List.set_set u

/-- `swap` exchanges the contents of the two objects and is an involution
([util.smartptr.shared.mod]/1). -/
theorem swap_spec (w : World) (i j : Nat) (a b : Ptr) (hi : w.var? i = some (.shared a)) (hj : w.var? j = some (.shared b))
    (hij : i ≠ j) :
    ptrAt (swap w i j).world i = b ∧ ptrAt (swap w i j).world j = a ∧
      (swap (swap w i j).world i j).world = w := by
  have hli : i < w.vars.length := (List.getElem?_eq_some_iff.mp hi).1
  have hlj : j < w.vars.length := (List.getElem?_eq_some_iff.mp hj).1
  simp only [swap, ptrAt_shared w i a hi, ptrAt_shared w j b hj]
  have hrj : j < (w.setVar i (Var.shared b)).vars.length := by rw [length_setVar]; exact hlj
  have e1 : ptrAt ((w.setVar i (Var.shared b)).setVar j (Var.shared a)) i = b :=
    Eq.trans (ptrAt_setVar_ne _ j i _ (Ne.symm hij)) (ptrAt_setVar_eq w i _ hli)
  have e2 : ptrAt ((w.setVar i (Var.shared b)).setVar j (Var.shared a)) j = a :=
    Eq.trans (ptrAt_setVar_eq _ j _ hrj) rfl
  rw [e1, e2]
  refine ⟨rfl, rfl, ?_⟩
  show (((w.setVar i (Var.shared b)).setVar j (Var.shared a)).setVar i (Var.shared a)).setVar j (Var.shared b) = w
  rw [setVar_setVar_ne _ i j _ hij]
  rw [setVar_setVar_same w i (Var.shared a) (Var.shared b)]
  rw [setVar_setVar_same _ j (Var.shared b) (Var.shared a)]
  exact (setVar_setVar_ne w i j (Var.shared a) hij (Var.shared b)).symm.trans (setVar_setVar_restore w i j a b hij hi hj)


/-! ## Assignments read as a temporary plus swap -/

/-- Release depends only on the ownership counts and control blocks: the actions
performed and the resulting control blocks are the same in worlds that agree on
these. -/
theorem release_congr (w w' : World) (g : Nat)
    (h1 : ∀ g', w.sharedOwners g' = w'.sharedOwners g') (h2 : ∀ g', w.weakOwners g' = w'.weakOwners g')
    (h3 : w.ctrls = w'.ctrls) :
    (w.release g).2 = (w'.release g).2 ∧ (w.release g).1.ctrls = (w'.release g).1.ctrls := by
  simp only [release, ctrl?]
  rw [← h1 g, ← h2 g]
  have hc : List.lookup g w'.ctrls = List.lookup g w.ctrls := by rw [h3]
  refine ⟨?_, ?_⟩
  · rw [hc]; cases List.lookup g w.ctrls <;> simp [retire, ctrl?, eraseCtrl]    <;> (repeat split) <;> cases w.weakOwners g <;> simp
    <;> first
      | rfl
      | exact h3
      | (cases List.lookup g (List.filter (fun x : Nat × Ctrl => x.1 != g) w.ctrls) <;> first | rfl | exact h3)
      | (rw [← h3] <;> cases List.lookup g w.ctrls <;> first | rfl | exact h3)
  · rw [hc]; cases List.lookup g w.ctrls <;> simp [retire, ctrl?, eraseCtrl, ← h3]    <;> (repeat split) <;> cases w.weakOwners g <;> simp
    <;> first
      | rfl
      | exact h3
      | (cases List.lookup g (List.filter (fun x : Nat × Ctrl => x.1 != g) w.ctrls) <;> first | rfl | exact h3)
      | (rw [← h3] <;> cases List.lookup g w.ctrls <;> first | rfl | exact h3)

theorem releaseOpt_congr (w w' : World) (g : Option Nat)
    (h1 : ∀ g', w.sharedOwners g' = w'.sharedOwners g') (h2 : ∀ g', w.weakOwners g' = w'.weakOwners g')
    (h3 : w.ctrls = w'.ctrls) :
    (w.releaseOpt g).2 = (w'.releaseOpt g).2 ∧ (w.releaseOpt g).1.ctrls = (w'.releaseOpt g).1.ctrls := by
  cases g with
  | none => simp only [releaseOpt]; exact ⟨trivial, h3⟩
  | some g => exact release_congr w w' g h1 h2 h3

/-- Store the value `v` in the object at `i`, releasing what it owned before: the
direct reading of an assignment ([util.smartptr.shared.assign]/3, /6). -/
def assignVar (w : World) (i : Nat) (v : Var) : Step Unit :=
  let (w1, ev) := (w.setVar i v).releaseOpt (ptrAt w i).ctrl
  ⟨w1, .ret (), ev⟩

theorem assignVar_shared (w : World) (i : Nat) (p : Ptr) : assignVar w i (.shared p) = assignPtr w i p := rfl

/-- `X(r).swap(*this)` followed by the destruction of the temporary placed at the
fresh index `w.vars.length`: the literal reading of the copy and move assignments
([util.smartptr.shared.assign]/3, /6 and the remark /5 that the implementation may
meet the effects "via different means, without creating a temporary"). -/
def assignViaTemporary (mk : Ptr → Var) (sw : World → Nat → Nat → Step Unit) (w : World) (i : Nat)
    (p : Ptr) : Step Unit :=
  assignVar (sw (w.pushVar (mk p)) w.vars.length i).world w.vars.length (mk {})

theorem ptrAt_pushVar_ne (w : World) (v : Var) (j : Nat) (h : j ≠ w.vars.length) :
    ptrAt (w.pushVar v) j = ptrAt w j := by
  simp only [ptrAt, var?_pushVar_ne w v j h]

theorem ptrAt_pushVar (w : World) (v : Var) : ptrAt (w.pushVar v) w.vars.length = v.ptr := by
  simp only [ptrAt, var?_pushVar]
  rfl

theorem swap_pushVar_vars (mk : Ptr → Var) (sw : World → Nat → Nat → Step Unit) (_hmk : ∀ q, (mk q).ptr = q) (w : World) (i : Nat) (p : Ptr) (hi : i < w.vars.length)
    (h : (sw (w.pushVar (mk p)) w.vars.length i).world
      = ((w.pushVar (mk p)).setVar w.vars.length (mk (ptrAt w i))).setVar i (mk p)) :
    (sw (w.pushVar (mk p)) w.vars.length i).world.vars
      = (w.setVar i (mk p)).vars ++ [(mk (ptrAt w i) : Var)] := by
  rw [h]
  simp only [setVar, pushVar]
  rw [List.set_append_right _ _ (Nat.le_refl _), List.set_append_left _ _ hi]
  simp only [Nat.sub_self]
  rfl

/-- The temporary-based assignment stores the same value in `*this`, performs the
same release actions and leaves the same control blocks and ownership counts as
the direct assignment; the only difference is the trailing destroyed temporary,
which owns nothing ([util.smartptr.shared.assign]/5). -/
theorem assignViaTemporary_spec (mk : Ptr → Var) (sw : World → Nat → Nat → Step Unit)
    (hmk : ∀ q, (mk q).ptr = q)
    (hempty : ∀ g, (mk {}).ownsGroup g = false ∧ (mk {}).watchesGroup g = false)
    (hsw : ∀ W i j, (sw W i j).world = (W.setVar i (mk (ptrAt W j))).setVar j (mk (ptrAt W i)))
    (w : World) (i : Nat) (p : Ptr) (hi : i < w.vars.length) :
    ptrAt (assignViaTemporary mk sw w i p).world i = p ∧
      (assignViaTemporary mk sw w i p).events = (assignVar w i (mk p)).events ∧
      (assignViaTemporary mk sw w i p).world.ctrls = (assignVar w i (mk p)).world.ctrls ∧
      ∀ g, (assignViaTemporary mk sw w i p).world.sharedOwners g = (assignVar w i (mk p)).world.sharedOwners g ∧
        (assignViaTemporary mk sw w i p).world.weakOwners g = (assignVar w i (mk p)).world.weakOwners g := by
  have hlen : i ≠ w.vars.length := by omega
  have hl : i < (w.pushVar (mk p)).vars.length := by
    rw [show (w.pushVar (mk p)).vars = w.vars ++ [mk p] from rfl]
    simp only [List.length_append, List.length_singleton]
    omega
  have hp1 : ptrAt (w.pushVar (mk p)) i = ptrAt w i := ptrAt_pushVar_ne w _ i (by omega)
  have hp2 : ptrAt (w.pushVar (mk p)) w.vars.length = p := by
    rw [ptrAt_pushVar, hmk]
  -- the world after the swap
  have hswap : (sw (w.pushVar (mk p)) w.vars.length i).world
      = ((w.pushVar (mk p)).setVar w.vars.length (mk (ptrAt w i))).setVar i (mk p) := by
    rw [hsw (w.pushVar (mk p)) w.vars.length i, hp1, hp2]
  -- the world after the swap
  have hswap : (sw (w.pushVar (mk p)) w.vars.length i).world
      = ((w.pushVar (mk p)).setVar w.vars.length (mk (ptrAt w i))).setVar i (mk p) := by
    rw [hsw (w.pushVar (mk p)) w.vars.length i, hp1, hp2]
  have W2len : ptrAt (sw (w.pushVar (mk p)) w.vars.length i).world w.vars.length = ptrAt w i := by
    rw [hswap]
    rw [ptrAt_setVar_ne _ i _ _ hlen]
    have hl : w.vars.length < (w.pushVar (mk p)).vars.length := by
      rw [show (w.pushVar (mk p)).vars = w.vars ++ [mk p] from rfl]
      simp only [List.length_append, List.length_singleton]
      omega
    have hle := ptrAt_setVar_eq (w.pushVar (mk p)) w.vars.length (mk (ptrAt w i)) hl
    rw [hle, hmk]
  have W2i : ptrAt (sw (w.pushVar (mk p)) w.vars.length i).world i = p := by
    rw [hswap]
    have hl' : i < ((w.pushVar (mk p)).setVar w.vars.length (mk (ptrAt w i))).vars.length := by
      rw [show ((w.pushVar (mk p)).setVar w.vars.length (mk (ptrAt w i))).vars
        = (w.pushVar (mk p)).vars.set w.vars.length (mk (ptrAt w i)) from rfl, List.length_set]
      exact hl
    rw [ptrAt_setVar_eq _ _ _ hl']
    exact hmk p
  -- the pre-release worlds have the same counts and control blocks
  have hvars : ((sw (w.pushVar (mk p)) w.vars.length i).world.setVar w.vars.length (mk {})).vars
      = (w.setVar i (mk p)).vars ++ [(mk {} : Var)] := by
    have h := swap_pushVar_vars mk sw hmk w i p hi hswap
    show ((sw (w.pushVar (mk p)) w.vars.length i).world.vars).set w.vars.length (mk {}) = _
    simp only [setVar]
    rw [h, List.set_append_right _ _ (by
      show (w.vars.set i (mk p)).length ≤ w.vars.length
      rw [List.length_set]
      exact Nat.le_refl _)]
    simp [setVar, List.length_set]
  have hctrl : ((sw (w.pushVar (mk p)) w.vars.length i).world.setVar w.vars.length (mk {})).ctrls = (w.setVar i (mk p)).ctrls := by rw [hswap]; rfl
  have hso : ∀ g, ((sw (w.pushVar (mk p)) w.vars.length i).world.setVar w.vars.length (mk {})).sharedOwners g
      = (w.setVar i (mk p)).sharedOwners g := by
    intro g
    simp only [sharedOwners, hvars, List.countP_append, List.countP_singleton, (hempty g).1]
    simp
  have hwo : ∀ g, ((sw (w.pushVar (mk p)) w.vars.length i).world.setVar w.vars.length (mk {})).weakOwners g
      = (w.setVar i (mk p)).weakOwners g := by
    intro g
    simp only [weakOwners, hvars, List.countP_append, List.countP_singleton, (hempty g).2]
    simp
  -- unfold both steps
  have hvia : assignViaTemporary mk sw w i p
      = ⟨((sw (w.pushVar (mk p)) w.vars.length i).world.setVar w.vars.length (mk {})).releaseOpt (ptrAt w i).ctrl |>.1, .ret (),
          ((sw (w.pushVar (mk p)) w.vars.length i).world.setVar w.vars.length (mk {})).releaseOpt (ptrAt w i).ctrl |>.2⟩ := by
    simp only [assignViaTemporary, assignVar]
    rw [W2len]
  have hdirect : assignVar w i (mk p)
      = ⟨(w.setVar i (mk p)).releaseOpt (ptrAt w i).ctrl |>.1, .ret (),
          (w.setVar i (mk p)).releaseOpt (ptrAt w i).ctrl |>.2⟩ := by
    rfl
  rw [hvia, hdirect]
  have hrel := releaseOpt_congr _ _ (ptrAt w i).ctrl hso hwo hctrl
  have hrelvars : (((sw (w.pushVar (mk p)) w.vars.length i).world.setVar w.vars.length (mk {})).releaseOpt (ptrAt w i).ctrl).1.vars
      = ((w.setVar i (mk p)).releaseOpt (ptrAt w i).ctrl).1.vars ++ [(mk {} : Var)] := by
    rw [releaseOpt_vars _ (ptrAt w i).ctrl, releaseOpt_vars _ (ptrAt w i).ctrl, hvars]
  refine ⟨?_, hrel.1, hrel.2, ?_⟩
  · rw [ptrAt_releaseOpt]
    show ptrAt ((sw (w.pushVar (mk p)) w.vars.length i).world.setVar w.vars.length (mk {})) i = _
    rw [ptrAt_setVar_ne _ w.vars.length _ _ (by omega)]
    exact W2i
  · intro g
    simp only [sharedOwners, weakOwners, hrelvars, List.countP_append, List.countP_singleton, (hempty g).1,
      (hempty g).2]
    simp


theorem swap_shared (W : World) (i j : Nat) :
    (swap W i j).world = (W.setVar i (Var.shared (ptrAt W j))).setVar j (Var.shared (ptrAt W i)) := by
  simp only [swap]

/-- [util.smartptr.shared.assign]/5: the copy assignment read as
`shared_ptr(r).swap(*this)` with a temporary stores the same pointer in `*this`,
performs the same release actions and leaves the same control blocks and counts
as the direct assignment. -/
theorem assignCopy_viaTemporary (w : World) (i r : Nat) (hi : i < w.vars.length) :
    ptrAt (assignViaTemporary Var.shared swap w i (ptrAt w r)).world i = ptrAt w r ∧
      (assignViaTemporary Var.shared swap w i (ptrAt w r)).events = (assignCopy w i r).events ∧
      (assignViaTemporary Var.shared swap w i (ptrAt w r)).world.ctrls = (assignCopy w i r).world.ctrls ∧
      ∀ g, (assignViaTemporary Var.shared swap w i (ptrAt w r)).world.sharedOwners g = (assignCopy w i r).world.sharedOwners g ∧
        (assignViaTemporary Var.shared swap w i (ptrAt w r)).world.weakOwners g = (assignCopy w i r).world.weakOwners g :=
  assignViaTemporary_spec Var.shared swap (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) swap_shared w i _ hi

end SharedPtr
end CppStd.Memory.Part03
