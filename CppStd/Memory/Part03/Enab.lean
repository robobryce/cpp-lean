import CppStd.Memory.Part03.Creation
import CppStd.Memory.Part03.WeakPtr

/-!
# `enable_shared_from_this` ([util.smartptr.enab]) and smart pointer hash support
([util.smartptr.hash]).
-/

namespace CppStd.Memory.Part03

namespace Enab

open World SharedPtr

/-- `enable_shared_from_this<T>` has one member, `weak_this`
([util.smartptr.enab]/2), a `weak_ptr<T>` that refers to the ownership group
of the `shared_ptr` owning the object; it is empty until a `shared_ptr` takes
ownership ([util.smartptr.shared.const]/1). -/
def weakThis (o : Obj) : Ptr := o.weakThis

/-- The copy constructor of `enable_shared_from_this`
([util.smartptr.enab]/4–5): `weak_this` is initialized to empty in the copy. -/
def copy (o : Obj) : Obj := { o with weakThis := {} }

theorem copy_weakThis (o : Obj) : (copy o).weakThis = {} := rfl

/-- `shared_from_this()` ([util.smartptr.enab]/8–9): `shared_ptr<T>(weak_this)`,
which throws `bad_weak_ptr` when `weak_this` is empty or expired
([util.smartptr.shared.const]/28–31). -/
def sharedFromThis (w : World) (i : Nat) (p : Addr) : Step Unit :=
  let q := (w.obj p).weakThis
  if weakExpired w q then ⟨w, .exc .badWeakPtr, []⟩
  else ⟨w.setVar i (.shared q), .ret (), []⟩

/-- `weak_from_this()` ([util.smartptr.enab]/10–11): `weak_ptr<T>(weak_this)`. -/
def weakFromThis (w : World) (i : Nat) (p : Addr) : Step Unit :=
  ⟨w.setVar i (.weak (w.obj p).weakThis), .ret (), []⟩

/-- `shared_from_this()` returns a `shared_ptr` sharing ownership with the
`shared_ptr` that owns `*this`. -/
theorem sharedFromThis_spec (w : World) (i : Nat) (p : Addr) (hl : i < w.vars.length)
    (h : ¬ weakExpired w (w.obj p).weakThis = true) :
    (sharedFromThis w i p).out = .ret () ∧ (sharedFromThis w i p).events = [] ∧
      ptrAt (sharedFromThis w i p).world i = (w.obj p).weakThis ∧
      ownerEqual (ptrAt (sharedFromThis w i p).world i) ((w.obj p).weakThis) = true := by
  simp only [sharedFromThis, ite_eq_right h]
  rw [ptrAt_setVar_eq w i _ hl]
  exact ⟨trivial, trivial, rfl, ownerEqual_refl _⟩

/-- When the object is not owned by a `shared_ptr` (or was, and the ownership
ended), `shared_from_this()` throws `bad_weak_ptr` and has no effect. -/
theorem sharedFromThis_expired (w : World) (i : Nat) (p : Addr) (h : weakExpired w (w.obj p).weakThis = true) :
    (sharedFromThis w i p).out = .exc .badWeakPtr ∧ (sharedFromThis w i p).world = w ∧
      (sharedFromThis w i p).events = [] := by
  simp only [sharedFromThis, ite_eq_left h]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

/-- `weak_from_this()` returns a `weak_ptr` referring to the same group. -/
theorem weakFromThis_spec (w : World) (i : Nat) (p : Addr) (hl : i < w.vars.length) :
    (weakFromThis w i p).out = .ret () ∧ ptrAt (weakFromThis w i p).world i = (w.obj p).weakThis ∧
      ownerEqual (ptrAt (weakFromThis w i p).world i) ((w.obj p).weakThis) = true := by
  simp only [weakFromThis]
  rw [ptrAt_setVar_eq w i _ hl]
  exact ⟨trivial, rfl, ownerEqual_refl _⟩

/-- After a `shared_ptr<Y> r(p)` whose `Y` has an `enable_shared_from_this`
base class, `p->weak_this` refers to `r`'s ownership group
([util.smartptr.shared.const]/1); this is `SharedPtr.enableSharedFromThis_effect`. -/
theorem shared_ptr_sets_weakThis (w : World) (i : Nat) (p : Addr) (hasBase : Bool)
    (hm : p ∈ w.objs.map Prod.fst)
    (h : hasBase = true ∧ p ≠ 0 ∧ weakExpired w (w.obj p).weakThis = true) :
    ((SharedPtr.enableSharedFromThis w i p hasBase).obj p).weakThis = ⟨p, (ptrAt w i).ctrl⟩ :=
  SharedPtr.enableSharedFromThis_effect w i p hasBase hm h

/-- [util.smartptr.enab]/2 (example): for `struct X : enable_shared_from_this<X>`,
`auto p = make_shared<X>();` makes `p->shared_from_this()` a `shared_ptr<X>`
sharing ownership with `p` (same stored pointer and use count), and
`p->weak_from_this()` a `weak_ptr<X>` watching the same ownership group. -/
theorem example_shared_from_this (w : World) (i : Nat) (o : Obj) (ho : o.weakThis = {})
    (hl : i < w.vars.length) (hn : NotOwner (w.var? i)) (hwf : WF w) :
    let W1 := (Creation.makeShared w i (fun _ => o) none none true).world
    (Creation.makeShared w i (fun _ => o) none none true).out = .ret () ∧
      (sharedFromThis W1 i w.freshAddr).out = .ret () ∧
      ptrAt (sharedFromThis W1 i w.freshAddr).world i = ptrAt W1 i ∧
      useCount (sharedFromThis W1 i w.freshAddr).world (ptrAt (sharedFromThis W1 i w.freshAddr).world i)
        = useCount W1 (ptrAt W1 i) ∧
      ptrAt (weakFromThis W1 i w.freshAddr).world i = ⟨w.freshAddr, some w.fresh⟩ := by
  intro W1
  have h := Creation.make_shared_spec w i (fun _ => o) none true hl hn hwf
  have hwt : (W1.obj w.freshAddr).weakThis = ⟨w.freshAddr, some w.fresh⟩ := h.2.2.2.1 rfl ho
  have hp : ptrAt W1 i = ⟨w.freshAddr, some w.fresh⟩ := h.2.2.2.2.1
  have hv : W1.var? i = some (Var.shared ⟨w.freshAddr, some w.fresh⟩) := h.2.2.2.2.2
  have hc : W1.sharedOwners w.fresh = 1 := by
    have h1 := h.2.1
    rw [hp] at h1
    exact h1
  have hn' : ¬ weakExpired W1 (W1.obj w.freshAddr).weakThis = true := by
    rw [hwt]
    simp only [weakExpired]
    intro hexp
    rw [hc] at hexp
    exact Bool.noConfusion hexp
  have hl' : i < W1.vars.length := by
    show i < (Creation.makeShared w i (fun x => o) none none true).world.vars.length
    simp only [Creation.makeShared, Creation.make, enableSharedFromThis_vars, World.setVar]
    rw [List.length_set]
    exact hl
  have hn'' : ¬ weakExpired W1 ⟨w.freshAddr, some w.fresh⟩ = true := by
    simp only [weakExpired]
    intro hexp
    rw [hc] at hexp
    exact Bool.noConfusion hexp
  have hs := sharedFromThis_spec W1 i w.freshAddr hl' hn'
  rw [hwt] at hs
  have hset : (sharedFromThis W1 i w.freshAddr).world = W1.setVar i (Var.shared ⟨w.freshAddr, some w.fresh⟩) := by
    simp only [sharedFromThis]
    rw [hwt, ite_eq_right hn'']
  refine ⟨h.2.2.1, hs.1, ?_, ?_, ?_⟩
  · rw [hp]
    exact hs.2.2.1
  · rw [hs.2.2.1, hset, hp]
    simp only [useCount]
    show (W1.setVar i (Var.shared ⟨w.freshAddr, some w.fresh⟩)).sharedOwners w.fresh = W1.sharedOwners w.fresh
    rw [sharedOwners_setVar_keeps W1 i _ w.fresh (by rw [hv, any_some_ownsGroup, ownsGroup_shared_self])]
  · simp only [weakFromThis]
    rw [ptrAt_setVar_eq W1 i _ hl', hwt]
    rfl

end Enab

/-! ## Smart pointer hash support ([util.smartptr.hash]) -/

namespace Hash

open World SharedPtr WeakPtr

/-- `hash<shared_ptr<T>>` ([util.smartptr.hash]/1): `hash<p.get()>()`. -/
def hashShared (h : Addr → Nat) (p : Ptr) : Nat := h p.stored

/-- `hash<weak_ptr<T>>` ([util.smartptr.hash]/2): `hash<p.lock().get()>()`;
an expired `weak_ptr` locks to an empty `shared_ptr`, whose `get()` is null. -/
def hashWeak (w : World) (h : Addr → Nat) (q : Ptr) : Nat :=
  if expired w q then h 0 else h q.stored

/-- Equal stored pointers hash equally, so `shared_ptr` objects comparing equal
have equal hashes. -/
theorem hashShared_congr (h : Addr → Nat) {p q : Ptr} (heq : Compare.eq p q = true) :
    hashShared h p = hashShared h q := by
  simp only [hashShared, Compare.eq_iff] at *
  rw [show h p.stored = h (get p) from rfl, show h q.stored = h (get q) from rfl, heq]

/-- A `weak_ptr` and the `shared_ptr` it locks to have the same hash. -/
theorem hashWeak_lock (w : World) (h : Addr → Nat) {q : Ptr} (hl : ¬ expired w q = true) :
    hashWeak w h q = hashShared h q := by
  simp only [hashWeak, ite_eq_right hl, hashShared]

/-- An expired `weak_ptr` hashes like the empty `shared_ptr`. -/
theorem hashWeak_expired (w : World) (h : Addr → Nat) {q : Ptr} (he : expired w q = true) :
    hashWeak w h q = hashShared h {} := by
  simp only [hashWeak, ite_eq_left he, hashShared]

end Hash

end CppStd.Memory.Part03
