import CppStd.Memory.Part03.SharedPtr

/-!
# `weak_ptr` — general, constructors, destructor, assignment, modifiers, observers
([util.smartptr.weak.general], [util.smartptr.weak.const], [util.smartptr.weak.dest],
[util.smartptr.weak.assign], [util.smartptr.weak.mod], [util.smartptr.weak.obs],
[util.smartptr.weak.spec]) and `bad_weak_ptr` ([util.smartptr.weak.bad]).
-/

namespace CppStd.Memory.Part03

namespace WeakPtr

open World SharedPtr

/-- `expired()` ([util.smartptr.weak.obs]/1): `use_count() == 0`. -/
def expired (w : World) (q : Ptr) : Bool := SharedPtr.useCount w q = 0

theorem expired_iff (w : World) (q : Ptr) : expired w q = true ↔ SharedPtr.useCount w q = 0 := by
  simp [expired]

/-- `lock()` ([util.smartptr.weak.obs]/2): `expired() ? shared_ptr<T>() :
shared_ptr<T>(*this)`. The returned `shared_ptr` is appended to the list of
smart pointer objects (it is a fresh object that does not exist before the
call), at index `w.vars.length`. -/
def lock (w : World) (i : Nat) : Step (Option Nat) :=
  let q := ptrAt w i
  if expired w q then ⟨w, .ret none, []⟩
  else ⟨w.pushVar (.shared q), .ret (some w.vars.length), []⟩

/-! ## Constructors ([util.smartptr.weak.const]) -/

/-- `constexpr weak_ptr() noexcept` ([util.smartptr.weak.const]/1–2). -/
def ctorDefault (w : World) (i : Nat) : Step Unit := ⟨w.setVar i (.weak {}), .ret (), []⟩

/-- `weak_ptr(const weak_ptr<Y>& r)` ([util.smartptr.weak.const]/3–5): shares
ownership with `r`; `use_count() == r.use_count()`. -/
def ctorCopy (w : World) (i r : Nat) : Step Unit := ⟨w.setVar i (.weak (ptrAt w r)), .ret (), []⟩

/-- `weak_ptr(weak_ptr<Y>&& r)` ([util.smartptr.weak.const]/6–8): `*this`
contains the old value of `r`; `r` is empty. -/
def ctorMove (w : World) (i r : Nat) : Step Unit :=
  ⟨(w.setVar i (.weak (ptrAt w r))).setVar r (.weak {}), .ret (), []⟩

/-- `weak_ptr(const shared_ptr<Y>& r)` ([util.smartptr.weak.const]/9–11):
shares ownership with `r` and stores a copy of the pointer stored in `r`. -/
def ctorShared (w : World) (i r : Nat) : Step Unit := ⟨w.setVar i (.weak (ptrAt w r)), .ret (), []⟩

/-- Replacing the object in a slot that owns no group by a `weak_ptr` keeps
the number of shared owners of every group. -/
theorem useCount_setVar_weak (w : World) (i : Nat) (q : Ptr) (hl : i < w.vars.length) (hn : NotOwner (w.var? i)) :
    SharedPtr.useCount (w.setVar i (.weak q)) q = SharedPtr.useCount w q := by
  simp only [SharedPtr.useCount]
  cases qc : q.ctrl with
  | none => rfl
  | some g =>
    simp only [sharedOwners_setVar_vacant _ i _ _ hl (hn g), Var.ownsGroup]
    simp

/-- The constructors `weak_ptr(const weak_ptr<Y>& r)` and
`weak_ptr(const shared_ptr<Y>& r)` ([util.smartptr.weak.const]/3–11) leave
`use_count() == r.use_count()`; the object at `i` is freshly constructed in a
slot that owned no group. -/
theorem ctorCopy_spec (w : World) (i r : Nat) (hi : i < w.vars.length) (hn : NotOwner (w.var? i)) :
    ptrAt (ctorCopy w i r).world i = ptrAt w r ∧
      SharedPtr.useCount (ctorCopy w i r).world (ptrAt (ctorCopy w i r).world i) =
        SharedPtr.useCount w (ptrAt w r) := by
  simp only [ctorCopy]
  rw [ptrAt_setVar_eq w i _ hi]
  refine ⟨rfl, ?_⟩
  simp only [Var.ptr]
  exact useCount_setVar_weak w i _ hi hn

theorem ctorShared_spec (w : World) (i r : Nat) (hi : i < w.vars.length) (hn : NotOwner (w.var? i)) :
    ptrAt (ctorShared w i r).world i = ptrAt w r ∧
      SharedPtr.useCount (ctorShared w i r).world (ptrAt (ctorShared w i r).world i) =
        SharedPtr.useCount w (ptrAt w r) ∧ (ctorShared w i r).out = .ret () := by
  simp only [ctorShared]
  rw [ptrAt_setVar_eq w i _ hi]
  refine ⟨rfl, ?_, trivial⟩
  simp only [Var.ptr]
  exact useCount_setVar_weak w i _ hi hn

theorem ctorMove_spec (w : World) (i r : Nat) (hi : i < w.vars.length) (hr : r < w.vars.length) (hne : i ≠ r) :
    ptrAt (ctorMove w i r).world i = ptrAt w r ∧ ptrAt (ctorMove w i r).world r = {} ∧
      (ctorMove w i r).out = .ret () := by
  have hr' : r < (w.setVar i (Var.weak (ptrAt w r))).vars.length := by rw [length_setVar]; exact hr
  simp only [ctorMove]
  rw [Eq.trans (ptrAt_setVar_ne _ r i _ (Ne.symm hne)) (ptrAt_setVar_eq w i _ hi),
    Eq.trans (ptrAt_setVar_eq _ r _ hr') rfl]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

/-! ## Destructor and assignment -/

/-- `~weak_ptr()` ([util.smartptr.weak.dest]/1): releases ownership;
if `*this` was the last `weak_ptr` referring to a released group, the control
block is destroyed. -/
def destroy (w : World) (i : Nat) : Step Unit :=
  let (w1, ev) := (w.setVar i (.weak {})).releaseOpt (ptrAt w i).ctrl
  ⟨w1, .ret (), ev⟩

/-- `operator=(const weak_ptr& r)` ([util.smartptr.weak.assign]/1–2). -/
def assignCopy (w : World) (i r : Nat) : Step Unit :=
  let (w1, ev) := (w.setVar i (.weak (ptrAt w r))).releaseOpt (ptrAt w i).ctrl
  ⟨w1, .ret (), ev⟩

/-- `operator=(weak_ptr&& r)` ([util.smartptr.weak.assign]/3–4). -/
def assignMove (w : World) (i r : Nat) : Step Unit :=
  let (w1, ev) := (w.setVar i (.weak (ptrAt w r))).releaseOpt (ptrAt w i).ctrl
  ⟨w1.setVar r (.weak {}), .ret (), ev⟩

/-- `operator=(const shared_ptr<Y>& r)` ([util.smartptr.weak.assign]/5–6). -/
def assignShared (w : World) (i r : Nat) : Step Unit :=
  let (w1, ev) := (w.setVar i (.weak (ptrAt w r))).releaseOpt (ptrAt w i).ctrl
  ⟨w1, .ret (), ev⟩

/-- Assignment releases the old ownership and stores a copy of `r`'s pointer;
`use_count()` is that of `r` ([util.smartptr.weak.assign]/1–2). -/
theorem assignCopy_spec (w : World) (i r : Nat) (hi : i < w.vars.length) (hn : NotOwner (w.var? i)) :
    ptrAt (assignCopy w i r).world i = ptrAt w r ∧
      SharedPtr.useCount (assignCopy w i r).world (ptrAt (assignCopy w i r).world i) =
        SharedPtr.useCount w (ptrAt w r) ∧
      (assignCopy w i r).out = .ret () := by
  simp only [assignCopy]
  rw [SharedPtr.ptrAt_releaseOpt, ptrAt_setVar_eq w i _ hi]
  refine ⟨rfl, ?_, trivial⟩
  simp only [Var.ptr, SharedPtr.useCount]
  have h1 := useCount_setVar_weak w i (ptrAt w r) hi hn
  simp only [SharedPtr.useCount] at h1
  have hv : ∀ g, ((w.setVar i (Var.weak (ptrAt w r))).releaseOpt (ptrAt w i).ctrl).1.sharedOwners g
      = (w.setVar i (Var.weak (ptrAt w r))).sharedOwners g := fun g => congrArg _ (releaseOpt_vars _ _)
  simp only [hv]
  exact h1

/-! ## Modifiers ([util.smartptr.weak.mod]) -/

/-- `reset()` ([util.smartptr.weak.mod]/2): `*this` is empty afterwards. -/
def reset (w : World) (i : Nat) : Step Unit := destroy w i

/-- `swap(weak_ptr& r)` ([util.smartptr.weak.mod]/1). -/
def swap (w : World) (i j : Nat) : Step Unit :=
  let a := ptrAt w i
  let b := ptrAt w j
  ⟨(w.setVar i (.weak b)).setVar j (.weak a), .ret (), []⟩

theorem reset_spec (w : World) (i : Nat) (hl : i < w.vars.length) :
    (ptrAt (reset w i).world i).ctrl = none ∧ (reset w i).out = .ret () := by
  simp only [reset, destroy]
  rw [SharedPtr.ptrAt_releaseOpt, ptrAt_setVar_eq w i _ hl]
  exact ⟨rfl, trivial⟩

theorem swap_spec (w : World) (i j : Nat) (a b : Ptr) (hi : w.var? i = some (.weak a)) (hj : w.var? j = some (.weak b))
    (hij : i ≠ j) :
    ptrAt (swap w i j).world i = b ∧ ptrAt (swap w i j).world j = a := by
  have hli : i < w.vars.length := (List.getElem?_eq_some_iff.mp hi).1
  have hlj : j < w.vars.length := (List.getElem?_eq_some_iff.mp hj).1
  simp only [swap, ptrAt_of_var? hi, ptrAt_of_var? hj]
  have hrj : j < (w.setVar i (Var.weak b)).vars.length := by rw [length_setVar]; exact hlj
  simp only [Var.ptr]
  rw [Eq.trans (ptrAt_setVar_ne _ j i _ (Ne.symm hij)) (ptrAt_setVar_eq w i _ hli),
    Eq.trans (ptrAt_setVar_eq _ j _ hrj) rfl]
  exact ⟨rfl, rfl⟩

/-! ## Observers ([util.smartptr.weak.obs]) -/

/-- `lock()` on an expired object returns an empty `shared_ptr` and has no
effect ([util.smartptr.weak.obs]/2). -/
theorem lock_expired (w : World) (i : Nat) (h : expired w (ptrAt w i) = true) :
    lock w i = ⟨w, .ret none, []⟩ := by
  simp only [lock, ite_eq_left h]

/-- `lock()` on a non-expired object returns a `shared_ptr` that shares
ownership with `*this`, stores a copy of its pointer, and has
`use_count() == p.use_count() + 1` where `p` is `*this` before the call. -/
theorem useCount_pushVar_shared (w : World) (q : Ptr) {g : Nat} (hq : q.ctrl = some g) :
    SharedPtr.useCount (w.pushVar (.shared q)) q = SharedPtr.useCount w q + 1 := by
  simp only [SharedPtr.useCount, hq, sharedOwners_pushVar, Var.ownsGroup]
  simp

theorem ptrAt_pushVar (w : World) (v : Var) : ptrAt (w.pushVar v) w.vars.length = v.ptr := by
  simp only [ptrAt, World.var?, pushVar, List.getElem?_concat_length]
  rfl

/-- `lock()` on a non-expired object returns a `shared_ptr` that shares
ownership with `*this`, stores a copy of its pointer, and has
`use_count() == p.use_count() + 1` where `p` is `*this` before the call. -/
theorem lock_live (w : World) (i : Nat) (h : expired w (ptrAt w i) = false) :
    (lock w i).world = w.pushVar (.shared (ptrAt w i)) ∧ (lock w i).out = .ret (some w.vars.length) ∧
      ptrAt (lock w i).world w.vars.length = ptrAt w i ∧
      ownerEqual (ptrAt (lock w i).world w.vars.length) (ptrAt w i) = true ∧
      SharedPtr.useCount (lock w i).world (ptrAt (lock w i).world w.vars.length)
        = SharedPtr.useCount w (ptrAt w i) + 1 := by
  have h' : ¬ (expired w (ptrAt w i) = true) := by rw [h]; simp
  simp only [lock, ite_eq_right h']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · trivial
  · trivial
  · exact ptrAt_pushVar _ _
  · rw [ptrAt_pushVar]
    exact ownerEqual_refl _
  · rw [ptrAt_pushVar]
    cases qc : (ptrAt w i).ctrl with
    | none =>
      have h0 : SharedPtr.useCount w (ptrAt w i) = 0 := by simp only [SharedPtr.useCount, qc]
      have h1 : expired w (ptrAt w i) = true := by simp [expired, h0]
      rw [h1] at h
      exact absurd h (by simp)
    | some g => exact useCount_pushVar_shared w _ qc


theorem swap_weak (W : World) (i j : Nat) :
    (swap W i j).world = (W.setVar i (Var.weak (ptrAt W j))).setVar j (Var.weak (ptrAt W i)) := by
  simp only [swap]

/-- [util.smartptr.weak.assign]/3: the implementation may meet the effects of the
copy assignment "via different means, without creating a temporary": the literal
reading `weak_ptr(r).swap(*this)` with a temporary, the temporary being destroyed
afterwards, stores the same pointer in `*this`, performs the same release actions
and leaves the same control blocks and counts as the direct assignment. -/
theorem assignCopy_viaTemporary (w : World) (i r : Nat) (hi : i < w.vars.length) :
    ptrAt (SharedPtr.assignViaTemporary Var.weak swap w i (ptrAt w r)).world i = ptrAt w r ∧
      (SharedPtr.assignViaTemporary Var.weak swap w i (ptrAt w r)).events = (assignCopy w i r).events ∧
      (SharedPtr.assignViaTemporary Var.weak swap w i (ptrAt w r)).world.ctrls = (assignCopy w i r).world.ctrls ∧
      ∀ g, (SharedPtr.assignViaTemporary Var.weak swap w i (ptrAt w r)).world.sharedOwners g = (assignCopy w i r).world.sharedOwners g ∧
        (SharedPtr.assignViaTemporary Var.weak swap w i (ptrAt w r)).world.weakOwners g = (assignCopy w i r).world.weakOwners g :=
  SharedPtr.assignViaTemporary_spec Var.weak swap (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) swap_weak w i _ hi

end WeakPtr
end CppStd.Memory.Part03
