import CppStd.Memory.Part03.Creation

/-!
# The allocator overloads `shared_ptr(Y* p, D d, A a)` / `shared_ptr(nullptr_t p, D d, A a)`
([util.smartptr.shared.const]/9–13) and the reference-deleter case of
`shared_ptr(unique_ptr<Y, D>&& r)` ([util.smartptr.shared.const]/29).

The Cpp17Allocator requirements that `A` has to meet ([allocator.requirements.general])
are modelled as an allocation model with an explicit heap, so that "shall use a
copy of `a` to allocate memory for internal use" has observable content: the copy
is used for the allocation and, being equal to `a`, the block can be released
through `a` as well.
-/

namespace CppStd.Memory.Part03

open World SharedPtr Creation

/-! ## The Cpp17Allocator requirements ([allocator.requirements.general]) -/

/-- The heap of an allocation model: the blocks `(p, n)` where `p` was obtained from
`allocate(n)` and has not been deallocated yet ([allocator.requirements.general],
`a.deallocate(p, n)` precondition: `p` has not been invalidated by an intervening
`deallocate`). -/
abbrev Heap (P : Type) := List (P × Nat)

/-- An allocator `X` for a value type `T` ([allocator.requirements.general]/1–2): `A` is
the allocator type and `P` its `X::pointer`. Only the operations the `shared_ptr`
allocator overloads rely on are modelled ([util.smartptr.shared.const]/10, /13). -/
structure CppAllocator (A P : Type) where
  /-- `a.allocate(n)`: memory is allocated for an array of `n` `X::value_type` objects
  and that array object is created, its elements are not constructed; `allocate` may
  throw an appropriate exception. The result is the pointer and the heap extended
  with the new block, or the exception thrown. -/
  allocate : A → Nat → Heap P → Except Exception (P × Heap P)
  /-- `a.deallocate(p, n)`: throws nothing; the block `(p, n)` is released.
  Precondition: `p` is a pointer value obtained from `allocate(n)` (through `a` or an
  allocator equal to `a`) and not invalidated since. -/
  deallocate : A → P → Nat → Heap P → Heap P
  /-- `a1 == a2`: `true` only if storage allocated from each can be deallocated via
  the other; `operator==` is reflexive, symmetric and transitive. -/
  beq : A → A → Bool
  /-- `X u(a)`: the copy constructor; throws nothing and `u == a`. -/
  copy : A → A
  /-- `X u(std::move(a))`: throws nothing; the value of `a` is unchanged and equal to `u`. -/
  move : A → A

/-- The rows of the table in [allocator.requirements.general] for the operations above. -/
structure CppAllocator.Requirements [DecidableEq P] (X : CppAllocator A P) : Prop where
  /-- `a.allocate(n)` creates an array object of `n` elements: the block `(p, n)` is live
  afterwards and every block live before still is. -/
  allocate_block : ∀ a n h p h', X.allocate a n h = .ok (p, h') → (p, n) ∈ h' ∧ ∀ b, b ∈ h → b ∈ h'
  /-- `a.deallocate(p, n)` releases the block: it is not live afterwards. -/
  deallocate_removes : ∀ a p n h, (p, n) ∉ X.deallocate a p n h
  /-- ... and nothing else: every other live block stays live. -/
  deallocate_keeps : ∀ a p n h b, b ≠ (p, n) → b ∈ h → b ∈ X.deallocate a p n h
  /-- Deallocating a block that is not live (a precondition violation) leaves the heap
  unchanged in the model. -/
  deallocate_absent : ∀ a p n h, (p, n) ∉ h → X.deallocate a p n h = h
  /-- `operator==` is reflexive. -/
  beq_refl : ∀ a, X.beq a a = true
  /-- `operator==` is symmetric. -/
  beq_symm : ∀ a b, X.beq a b = true → X.beq b a = true
  /-- `operator==` is transitive. -/
  beq_trans : ∀ a b c, X.beq a b = true → X.beq b c = true → X.beq a c = true
  /-- `a1 == a2` is `true` only if storage allocated from each can be deallocated via
  the other. -/
  beq_deallocate : ∀ a b p n h, X.beq a b = true → X.deallocate b p n h = X.deallocate a p n h
  /-- `X u(a)`: `u == a`. -/
  copy_beq : ∀ a, X.beq (X.copy a) a = true
  /-- `X u(std::move(a))`: `a` is unchanged and equal to `u`. -/
  move_beq : ∀ a, X.beq (X.move a) a = true

/-- `a1 != a2` is `!(a1 == a2)` ([allocator.requirements.general], `a1 != a2`). -/
def CppAllocator.bne (X : CppAllocator A P) (a b : A) : Bool := !(X.beq a b)

theorem CppAllocator.bne_iff (X : CppAllocator A P) (a b : A) : X.bne a b = true ↔ X.beq a b = false := by
  simp [CppAllocator.bne]

/-- `a.allocate(n, y)`: same effect as `a.allocate(n)`; the use of the locality hint `y` is
unspecified, and the default is `a.allocate(n)` ([allocator.requirements.general]). -/
def CppAllocator.allocateHint (X : CppAllocator A P) (_y : P) : A → Nat → Heap P → Except Exception (P × Heap P) :=
  X.allocate

/-- `a.allocate_at_least(n)` returns `allocation_result{ptr, count}` with memory for `count`
objects, `count >= n`; the default is `{a.allocate(n), n}` ([allocator.requirements.general]). -/
def CppAllocator.allocateAtLeast (X : CppAllocator A P) (a : A) (n : Nat) (h : Heap P) :
    Except Exception (P × Nat × Heap P) :=
  match X.allocate a n h with
  | .error e => .error e
  | .ok q => .ok (q.1, n, q.2)

theorem CppAllocator.allocateAtLeast_count (X : CppAllocator A P) (a : A) (n : Nat) (h : Heap P)
    {r} (hok : X.allocateAtLeast a n h = .ok r) : n ≤ r.2.1 := by
  unfold CppAllocator.allocateAtLeast at hok
  split at hok
  · exact absurd hok (by simp)
  · rename_i q
    simp only [Except.ok.injEq] at hok
    have hn := congrArg (fun t : P × Nat × Heap P => t.2.1) hok
    simp only at hn
    exact hn ▸ Nat.le_refl n

/-- `X::is_always_equal` ([allocator.requirements.general]): when all allocators of `X`
compare equal, every allocation can be released through any copy. -/
def CppAllocator.IsAlwaysEqual (X : CppAllocator A P) : Prop := ∀ a b, X.beq a b = true

theorem CppAllocator.isAlwaysEqual_deallocate (X : CppAllocator A P) [DecidableEq P] (heq : X.IsAlwaysEqual)
    (R : X.Requirements) (a b : A) (p : P) (n : Nat) (hp : Heap P) :
    X.deallocate b p n hp = X.deallocate a p n hp :=
  R.beq_deallocate a b p n hp (heq a b)

/-! ## The control block is allocated with a copy of `a` ([util.smartptr.shared.const]/11) -/

/-- The `Allocator` of `ctorOwnsAlloc` induced by an allocator object `a` with heap `h`:
the memory for internal use is obtained through a copy of `a` ([util.smartptr.shared.const]/11). -/
def Allocator.ofCppAllocator (X : CppAllocator A P) (a : A) (h : Heap P) : Allocator :=
  { allocate := fun n =>
      match X.allocate (X.copy a) n h with
      | .error e => some e
      | .ok _ => none }

/-- `shared_ptr(Y* p, D d, A a)` and `shared_ptr(nullptr_t p, D d, A a)`
([util.smartptr.shared.const]/9–13): `s` is bound to `smart`, the control block is
allocated through `allocate(copy a, 1, h)` — a copy of `a`, used only for that memory —,
then the object owns `p` with the deleter `d` exactly as `shared_ptr(Y* p, D d)` does.
If the allocation throws, `d(p)` is called (`c.release`) and nothing else changes. -/
def ctorOwnsAllocA (X : CppAllocator A P) (a : A) (h : Heap P) (w : World) (i : Nat) (p : Addr)
    (c : Ctrl) (enable : Bool) : Step Unit × Heap P :=
  match X.allocate (X.copy a) 1 h with
  | .error e => (⟨w, .exc e, c.release⟩, h)
  | .ok (_q, h') => (ctorOwns w i p c none enable, h')

/-- [util.smartptr.shared.const]/11: if the allocation of the control block throws, the
constructor has no effect other than calling `d(p)`: with `c = Ctrl.ofDeleter p d`, the
events are `[deleter d p]` and `*this` is not constructed. -/
theorem ctorOwnsAllocA_throws (X : CppAllocator A P) (a : A) (h : Heap P) (w : World) (i : Nat) (p : Addr)
    (c : Ctrl) (b : Bool) {e : Exception} (hth : X.allocate (X.copy a) 1 h = .error e) :
    ctorOwnsAllocA X a h w i p c b = (⟨w, .exc e, c.release⟩, h) := by
  simp only [ctorOwnsAllocA, hth]

theorem ctorOwnsAllocA_throws_deleter (X : CppAllocator A P) (a : A) (h : Heap P) (w : World) (i : Nat) (p : Addr)
    (d : Deleter) (b : Bool) {e : Exception} (hth : X.allocate (X.copy a) 1 h = .error e) :
    ctorOwnsAllocA X a h w i p (Ctrl.ofDeleter p d) b = (⟨w, .exc e, [.deleter d p]⟩, h) := by
  rw [ctorOwnsAllocA_throws X a h w i p _ b hth]
  rfl

/-- The allocation succeeds: the heap is the extended one and the ownership is that of
the two-argument overload ([util.smartptr.shared.const]/11–12). -/
theorem ctorOwnsAllocA_ok (X : CppAllocator A P) (a : A) (h : Heap P) (w : World) (i : Nat) (p : Addr)
    (c : Ctrl) (b : Bool) {q h'} (hok : X.allocate (X.copy a) 1 h = .ok (q, h')) :
    ctorOwnsAllocA X a h w i p c b = (ctorOwns w i p c none b, h') := by
  simp only [ctorOwnsAllocA, hok]

/-- [util.smartptr.shared.const]/11: the copy is used for the allocation only; since
`copy a == a` and storage allocated from one can be deallocated via the other, the block
can be released through `a` itself: using a copy instead of `a` leaves no trace on the
heap when the control block's memory is released. -/
theorem ctorOwnsAllocA_block (X : CppAllocator A P) [DecidableEq P] (R : X.Requirements) (a : A) (h : Heap P)
    (_w : World) (_i : Nat) (_p : Addr) (_c : Ctrl) (_b : Bool) {q h'} (hok : X.allocate (X.copy a) 1 h = .ok (q, h')) :
    (q, 1) ∈ h' ∧ X.deallocate a q 1 h' = X.deallocate (X.copy a) q 1 h' ∧ (q, 1) ∉ X.deallocate (X.copy a) q 1 h' := by
  have hb := R.allocate_block (X.copy a) 1 h q h' hok
  refine ⟨hb.1, ?_, ?_⟩
  · exact R.beq_deallocate (X.copy a) a q 1 h' (R.copy_beq a)
  · exact R.deallocate_removes (X.copy a) q 1 h'

/-- The one-block allocation and the abstract `Allocator` of `ctorOwnsAlloc` agree on
every world-level outcome: `ctorOwnsAllocA` refines `ctorOwnsAlloc`. -/
theorem ctorOwnsAllocA_fst (X : CppAllocator A P) (a : A) (h : Heap P) (w : World) (i : Nat) (p : Addr)
    (c : Ctrl) (b : Bool) :
    (ctorOwnsAllocA X a h w i p c b).1 = ctorOwnsAlloc w i p c (Allocator.ofCppAllocator X a h) none b := by
  simp only [ctorOwnsAllocA, ctorOwnsAlloc, Allocator.ofCppAllocator]
  cases X.allocate (X.copy a) 1 h with
  | error e => rfl
  | ok q => rfl

/-! ## The postcondition `use_count() == 1 && get() == p` of the owning constructors -/

/-- [util.smartptr.shared.const]/5, /12: after `shared_ptr(p)` or `shared_ptr(p, d)`
(with or without an allocator) the object owns `p` alone. -/
theorem ctorOwns_spec (w : World) (i : Nat) (p : Addr) (c : Ctrl) (b : Bool) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    get (ptrAt (ctorOwns w i p c none b).world i) = p ∧
      useCount (ctorOwns w i p c none b).world (ptrAt (ctorOwns w i p c none b).world i) = 1 ∧
      (ctorOwns w i p c none b).out = .ret () ∧ (ctorOwns w i p c none b).events = [] ∧
      ptrAt (ctorOwns w i p c none b).world i = ⟨p, some w.fresh⟩ := by
  have h := ctorOwns_ok w i p c b
  have hzero : (w.addCtrl c).1.sharedOwners w.fresh = 0 := (sharedOwners_not_mem w w.fresh (fresh_not_mem w) hwf).1
  have hv : ((w.addCtrl c).1.var? i).any (·.ownsGroup w.fresh) = false := hn _
  have hl' : i < (w.addCtrl c).1.vars.length := hl
  have hpi : ptrAt (ctorOwns w i p c none b).world i = ⟨p, some w.fresh⟩ := by
    rw [h, ptrAt_enableSharedFromThis, ptrAt_setVar_eq _ i _ hl']
    rfl
  have hout : (ctorOwns w i p c none b).out = .ret () := by rw [h]
  have hev : (ctorOwns w i p c none b).events = [] := by rw [h]
  rw [hpi]
  refine ⟨rfl, ?_, hout, hev, rfl⟩
  · simp only [useCount, sharedOwners, h]
    rw [enableSharedFromThis_vars]
    change ((w.addCtrl c).1.setVar i (Var.shared ⟨p, some w.fresh⟩)).sharedOwners w.fresh = 1
    rw [sharedOwners_setVar_vacant _ i _ _ hl' hv, hzero]
    simp [Var.ownsGroup]

/-- The postcondition of the allocator overloads when the control block was obtained
([util.smartptr.shared.const]/12). -/
theorem ctorOwnsAllocA_spec (X : CppAllocator A P) (a : A) (h : Heap P) (w : World) (i : Nat) (p : Addr)
    (c : Ctrl) (b : Bool) {q h'} (hok : X.allocate (X.copy a) 1 h = .ok (q, h')) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    get (ptrAt (ctorOwnsAllocA X a h w i p c b).1.world i) = p ∧
      useCount (ctorOwnsAllocA X a h w i p c b).1.world (ptrAt (ctorOwnsAllocA X a h w i p c b).1.world i) = 1 ∧
      (ctorOwnsAllocA X a h w i p c b).1.out = .ret () := by
  rw [ctorOwnsAllocA_ok X a h w i p c b hok]
  simp only
  exact ⟨(ctorOwns_spec w i p c b hl hn hwf).1, (ctorOwns_spec w i p c b hl hn hwf).2.1,
    (ctorOwns_spec w i p c b hl hn hwf).2.2.1⟩

/-- [util.smartptr.shared.const]/13 (throws): the exceptions are those of the control-block
allocation (the only operation that can fail here), through `Allocator.ofCppAllocator`. -/
theorem ctorOwnsAlloc_throws_of (w : World) (i : Nat) (p : Addr) (c : Ctrl) (X : CppAllocator A P) (a : A)
    (h : Heap P) (b : Bool) {e : Exception} (hth : X.allocate (X.copy a) 1 h = .error e) :
    ctorOwnsAlloc w i p c (Allocator.ofCppAllocator X a h) none b = ⟨w, .exc e, c.release⟩ := by
  simp only [ctorOwnsAlloc, Allocator.ofCppAllocator, hth]

/-! ## The reference-deleter case of `shared_ptr(unique_ptr<Y, D>&& r)` ([util.smartptr.shared.const]/29) -/

namespace SharedPtr

/-- The deleter `d` of the `shared_ptr(Y* p, D d)` overload that [util.smartptr.shared.const]/29
makes the `unique_ptr` constructor equivalent to. When `D` is not a reference type,
`std::move(r.get_deleter())` moves the deleter object of `r` into a new deleter object
allocated by the `shared_ptr` (at address `fresh`); when `D` is a reference type,
`ref(r.get_deleter())` wraps the deleter *object* `r` holds, so the deleter that is
called is `r.get_deleter()` itself, at its own address. -/
def UniquePtr.sharedDeleter (u : UniquePtr) (fresh : Addr) : Deleter :=
  if u.refDeleter then u.deleter else ⟨u.deleter.dtype, fresh⟩

/-- Whether the `shared_ptr` owns its deleter object (`false`: the deleter object is
`r.get_deleter()`, which the `shared_ptr` only refers to). -/
def UniquePtr.ownsDeleter (u : UniquePtr) : Bool := !u.refDeleter

/-- `r.get_deleter()` after the construction: unspecified (moved-from) when `D` is not a
reference type, and untouched when it is bound by reference. -/
def UniquePtr.deleterAfter (u : UniquePtr) : Option Deleter :=
  if u.refDeleter then some u.deleter else none

/-- The ownership group built from `r.release()` and the deleter above: the release action
calls the shared deleter with the owned pointer. -/
def UniquePtr.ctrlWith (u : UniquePtr) (fresh : Addr) : Ctrl :=
  { Ctrl.ofDeleter u.ptr u.deleter with
    release := [.deleter (u.sharedDeleter fresh) u.ptr] }


/-- The group of `ctorUnique` is the one with the moved-into deleter at the model's
placeholder address `0`: in the non-reference case the deleter is a new object (not
`r.get_deleter()`), in the reference case it is `r.get_deleter()` itself. -/
theorem UniquePtr.ctrl_eq (u : UniquePtr) : u.ctrl = u.ctrlWith 0 := by
  simp only [UniquePtr.ctrl, UniquePtr.ctrlWith, UniquePtr.sharedDeleter]
  cases u.refDeleter <;> rfl

/-- In the reference case the deleter called on release is the very object `r.get_deleter()`
(same type and address); in the non-reference case it is a different object of the same
type. -/
theorem UniquePtr.sharedDeleter_ref (u : UniquePtr) (h : u.refDeleter = true) (fresh : Addr) :
    (u.sharedDeleter fresh) = u.deleter := by
  simp [UniquePtr.sharedDeleter, h]

theorem UniquePtr.sharedDeleter_move (u : UniquePtr) (h : u.refDeleter = false) (fresh : Addr) :
    (u.sharedDeleter fresh).dtype = u.deleter.dtype ∧ (u.sharedDeleter fresh).obj = fresh := by
  simp [UniquePtr.sharedDeleter, h]

theorem UniquePtr.deleterAfter_ref (u : UniquePtr) (h : u.refDeleter = true) : u.deleterAfter = some u.deleter := by
  simp [UniquePtr.deleterAfter, h]

theorem UniquePtr.deleterAfter_move (u : UniquePtr) (h : u.refDeleter = false) : u.deleterAfter = none := by
  simp [UniquePtr.deleterAfter, h]

/-- [util.smartptr.shared.const]/28–29: the constraints. `Y*` compatible with `T*` and
`unique_ptr<Y, D>::pointer` convertible to `element_type*` in both cases; the
`is_move_constructible_v<D>` and `d(p)` well-formed requirements of the `(Y*, D)`
constructor ([util.smartptr.shared.const]/7) apply to the moved deleter in the
non-reference case only — with a reference-type `D` the stored deleter is a
`reference_wrapper`, which is move-constructible and callable whatever `D` is. -/
def CtorUniqueConstraintWith (F : TypeFacts) (Y T : QualType) (up : CppType) (u : UniquePtr) : Prop :=
  CtorUniqueConstraint F Y T up ∧
    (u.refDeleter = false → (F.isMoveConstructible u.deleter.dtype = true ∧ DeleterCallable F u.deleter.dtype))

theorem ctorUniqueConstraintWith_ref (F : TypeFacts) (Y T : QualType) (up : CppType) (u : UniquePtr)
    (h : u.refDeleter = true) : CtorUniqueConstraintWith F Y T up u ↔ CtorUniqueConstraint F Y T up := by
  simp [CtorUniqueConstraintWith, h]

theorem ctorUniqueConstraintWith_move (F : TypeFacts) (Y T : QualType) (up : CppType) (u : UniquePtr)
    (h : u.refDeleter = false) :
    CtorUniqueConstraintWith F Y T up u ↔
      CtorUniqueConstraint F Y T up ∧ F.isMoveConstructible u.deleter.dtype = true := by
  simp [CtorUniqueConstraintWith, h, DeleterCallable]

/-- [util.smartptr.shared.const]/29: in the reference case the constructor owns `r.release()`
with the deleter `r.get_deleter()` itself, whatever address a moved-into deleter would
have had: `ctorUnique` is the owning constructor on the group built from the shared
deleter. -/
theorem ctorUnique_with_ref (w : World) (i : Nat) (u : UniquePtr) (fail : Option Exception) (fresh : Addr)
    (h : u.refDeleter = true) (hp : u.ptr ≠ 0) :
    ctorUnique w i u fail = ctorOwns w i u.ptr (u.ctrlWith fresh) fail false := by
  simp only [ctorUnique, hp, UniquePtr.ctrl_eq, UniquePtr.ctrlWith, UniquePtr.sharedDeleter, h]
  rfl

/-- [util.smartptr.shared.const]/29: in the non-reference case the constructor is
`shared_ptr(r.release(), std::move(r.get_deleter()))`: the group's deleter is a new
object (the model's placeholder address `0`) of the deleter's type, moved from
`r.get_deleter()`, and the group is otherwise that of `shared_ptr(Y* p, D d)`. -/
theorem ctorUnique_with_move (w : World) (i : Nat) (u : UniquePtr) (fail : Option Exception)
    (h : u.refDeleter = false) (hp : u.ptr ≠ 0) :
    (u.ctrl).release = [.deleter ⟨u.deleter.dtype, 0⟩ u.ptr] ∧
      ctorUnique w i u fail = ctorOwns w i u.ptr ({ Ctrl.ofDeleter u.ptr u.deleter with release := [.deleter ⟨u.deleter.dtype, 0⟩ u.ptr] }) fail false := by
  simp only [ctorUnique, hp, UniquePtr.ctrl_eq, UniquePtr.ctrlWith, UniquePtr.sharedDeleter, h]
  refine ⟨rfl, ?_⟩
  rfl

/-- The control block created by the constructor stores the group built from `r.release()`
and the shared deleter (the stored deleter is `r.get_deleter()` itself in the reference
case, by `UniquePtr.sharedDeleter_ref`). -/
theorem ctorUnique_deleter (w : World) (_i : Nat) (u : UniquePtr) (_hp : u.ptr ≠ 0) :
    (w.addCtrl u.ctrl).1.ctrl? w.fresh = some u.ctrl :=
  ctrl?_addCtrl_self w u.ctrl

end SharedPtr

end CppStd.Memory.Part03
