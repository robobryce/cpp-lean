import CppStd.Memory.Part03.SharedPtr

/-!
# Creation (`make_shared`, `allocate_shared`, `_for_overwrite`), `get_deleter`,
I/O, comparison, specialized algorithms and casts of `shared_ptr`
([util.smartptr.shared.create], [util.smartptr.getdeleter], [util.smartptr.shared.io],
[util.smartptr.shared.cmp], [util.smartptr.shared.spec], [util.smartptr.shared.cast]).
-/

namespace CppStd.Memory.Part03

namespace Creation

open World SharedPtr Creation

/-- The common part of `make_shared`, `allocate_shared`,
`make_shared_for_overwrite` and `allocate_shared_for_overwrite`
([util.smartptr.shared.create]/1–5): memory is allocated (`allocFail` is the
exception thrown by `allocate`, if any), the object `o` is initialized from the
arguments (`initFail` is the exception thrown by the initialization, if any),
and a new ownership group owning the new object is stored in the `shared_ptr`
object at index `i`. -/
def make (w : World) (i : Nat) (o : Obj) (allocFail initFail : Option Exception) (hasBase : Bool) : Step Unit :=
  match allocFail with
  | some e => ⟨w, .exc e, []⟩
  | none =>
    match initFail with
    | some e => ⟨w, .exc e, []⟩
    | none =>
      let a := w.freshAddr
      let (w1, g) := w.addCtrl { owned := a, release := [.destroy a] }
      let w2 := (w1.addObj o).1.setVar i (.shared ⟨a, some g⟩)
      ⟨enableSharedFromThis w2 i a hasBase, .ret (), []⟩

/-- The object constructed by `make_shared<T>(args)` has type `T` and is
initialized by `::new(pv) T(args)` ([util.smartptr.shared.create]/6–7);
`make_shared_for_overwrite<T>()` default-initializes / value-initializes. -/
def makeShared (w : World) (i : Nat) (init : Option Obj → Obj) (args : Option Obj) (fail : Option Exception)
    (hasBase : Bool) :
    Step Unit := make w i (init args) none fail hasBase

/-- `allocate_shared<T>(a, args)` uses a copy of the allocator `a` to allocate
memory; `allocate` may throw `bad_alloc` or an exception of the allocator's
choice. -/
def allocateShared (w : World) (i : Nat) (o : Obj) (allocFail initFail : Option Exception) (hasBase : Bool) :
    Step Unit := make w i o allocFail initFail hasBase

/-- `make_shared` for an array type `U[N]`: every element is a copy of the
corresponding element of `u` ([util.smartptr.shared.create]/6, third bullet). -/
abbrev arrayInit (n : Nat) (u : Obj) : List Obj := List.replicate n u

theorem arrayInit_length (n : Nat) (u : Obj) : (arrayInit n u).length = n := List.length_replicate

theorem arrayInit_get (n : Nat) (u : Obj) (k : Nat) (h : k < n) :
    (arrayInit n u)[k]'(by rw [arrayInit_length]; exact h) = u := List.getElem_replicate _

/-- If an exception is thrown, the creation functions have no effect
([util.smartptr.shared.create]/4). -/
theorem make_no_effect_alloc (w : World) (i : Nat) (o : Obj) (e : Exception) (initFail : Option Exception) (b : Bool) :
    make w i o (some e) initFail b = ⟨w, .exc e, []⟩ := by
  simp only [make]

theorem make_no_effect_init (w : World) (i : Nat) (o : Obj) (e : Exception) (b : Bool) :
    make w i o none (some e) b = ⟨w, .exc e, []⟩ := by
  simp only [make]

/-- The exceptions thrown by the creation functions are `bad_alloc` or
exceptions of `allocate` / the initialization ([util.smartptr.shared.create]/5). -/
theorem make_out (w : World) (i : Nat) (o : Obj) (allocFail initFail : Option Exception) (b : Bool) :
    (make w i o allocFail initFail b).out = .ret () ∨
      ∃ e, (make w i o allocFail initFail b).out = .exc e := by
  simp only [make]
  split
  · exact Or.inr ⟨_, rfl⟩
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl

/-- The postcondition of the creation functions
([util.smartptr.shared.create]/3, /5): `r.get() != nullptr && r.use_count() == 1`,
and the stored pointer is the address of the newly constructed object. -/
theorem enableSharedNothing (w : World) (i p : Nat) : enableSharedFromThis w i p false = w :=
  enableSharedFromThis_nothing w i p false (by simp)

theorem ptrAt_enableSharedFromThis (w : World) (i p : Nat) (b : Bool) (j : Nat) :
    ptrAt (enableSharedFromThis w i p b) j = ptrAt w j := by
  simp only [ptrAt, enableSharedFromThis_var?]

/-- The postcondition of the creation functions
([util.smartptr.shared.create]/3, /5): `r.get() != nullptr && r.use_count() == 1`,
and the stored pointer is the address of the newly constructed object. -/
theorem make_spec (w : World) (i : Nat) (o : Obj) (b : Bool) (hl : i < w.vars.length) (hn : NotOwner (w.var? i))
    (hwf : WF w) :
    (make w i o none none b).out = .ret () ∧ (make w i o none none b).events = [] ∧
      get (ptrAt (make w i o none none b).world i) = w.freshAddr ∧
      ptrAt (make w i o none none b).world i ≠ {} ∧
      useCount (make w i o none none b).world (ptrAt (make w i o none none b).world i) = 1 ∧
      (b = true → o.weakThis = {} →
        ((make w i o none none b).world.obj w.freshAddr).weakThis = ⟨w.freshAddr, some w.fresh⟩) ∧
      (b = false → (make w i o none none b).world.obj w.freshAddr = o) ∧
      ptrAt (make w i o none none b).world i = ⟨w.freshAddr, some w.fresh⟩ ∧
      (make w i o none none b).world.var? i = some (Var.shared ⟨w.freshAddr, some w.fresh⟩) := by
  simp only [make]
  have hzero : ((w.addCtrl { owned := w.freshAddr, release := [.destroy w.freshAddr] }).1.addObj o).1.sharedOwners
      w.fresh = 0 :=
    (sharedOwners_not_mem w w.fresh (fresh_not_mem w) hwf).1
  have hv : (((w.addCtrl { owned := w.freshAddr, release := [.destroy w.freshAddr] }).1.addObj o).1.var? i).any
      (fun x => x.ownsGroup w.fresh) = false := hn _
  have hl' : i < ((w.addCtrl { owned := w.freshAddr, release := [.destroy w.freshAddr] }).1.addObj o).1.vars.length :=
    hl
  have e2 : (w.addCtrl { owned := w.freshAddr, release := [.destroy w.freshAddr] }).2 = w.fresh := rfl
  rw [e2]
  rw [ptrAt_enableSharedFromThis]
  rw [ptrAt_setVar_eq _ i _ hl']
  refine ⟨trivial, trivial, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro h
    rw [show (Var.shared ⟨w.freshAddr, some w.fresh⟩).ptr = ⟨w.freshAddr, some w.fresh⟩ from rfl] at h
    exact absurd (congrArg Ptr.ctrl h) (by simp)
  · simp only [useCount, Var.ptr, sharedOwners]
    rw [enableSharedFromThis_vars]
    change (((w.addCtrl { owned := w.freshAddr, release := [.destroy w.freshAddr] }).1.addObj o).1.setVar i
        (Var.shared ⟨w.freshAddr, some w.fresh⟩)).sharedOwners w.fresh = 1
    rw [sharedOwners_setVar_vacant _ i _ _ hl' hv, hzero]
    simp [Var.ownsGroup]
  · intro hb how
    rw [hb]
    have hm : w.freshAddr ∈
        (((w.addCtrl { owned := w.freshAddr, release := [.destroy w.freshAddr] }).1.addObj o).1.setVar i
          (Var.shared ⟨w.freshAddr, some w.fresh⟩)).objs.map Prod.fst := by
      simp only [World.setVar, World.addObj]
      exact List.mem_cons.mpr (Or.inl rfl)
    rw [enableSharedFromThis_effect _ i _ true hm]
    · rw [ptrAt_setVar_eq _ i _ hl']
      rfl
    · rw [show (((w.addCtrl { owned := w.freshAddr, release := [.destroy w.freshAddr] }).1.addObj o).1.setVar i
          (Var.shared ⟨w.freshAddr, some w.fresh⟩)).obj w.freshAddr = o from obj_addObj_self _ _, how]
      simp [weakExpired, freshAddr_ne_zero]
  · intro hb
    rw [hb, enableSharedNothing]
    exact obj_addObj_self w o
  · rw [enableSharedFromThis_var?, var?_setVar_eq _ i _ hl']

/-- The postcondition of `make_shared<T>(args)`: `r.get() != nullptr`,
`r.use_count() == 1`, no exception, and `shared_from_this` is enabled for the
new object when `T` has the base class ([util.smartptr.shared.create]/10). -/
theorem make_shared_spec (w : World) (i : Nat) (init : Option Obj → Obj) (args : Option Obj) (b : Bool)
    (hl : i < w.vars.length) (hn : NotOwner (w.var? i)) (hwf : WF w) :
    ptrAt (makeShared w i init args none b).world i ≠ {} ∧
      useCount (makeShared w i init args none b).world (ptrAt (makeShared w i init args none b).world i) = 1 ∧
      (makeShared w i init args none b).out = .ret () ∧
      (b = true → (init args).weakThis = {} →
        ((makeShared w i init args none b).world.obj w.freshAddr).weakThis = ⟨w.freshAddr, some w.fresh⟩) ∧
      ptrAt (makeShared w i init args none b).world i = ⟨w.freshAddr, some w.fresh⟩ ∧
      (makeShared w i init args none b).world.var? i = some (Var.shared ⟨w.freshAddr, some w.fresh⟩) :=
  by
  have := make_spec w i (init args) b hl hn hwf
  simpa only [makeShared] using ⟨this.2.2.2.1, this.2.2.2.2.1, this.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2⟩

/-! ## The array forms and the `_for_overwrite` forms ([util.smartptr.shared.create]/8–29) -/

/-- [util.smartptr.shared.create]/8: `T` is not an array type. -/
def NonArray (T : QualType) : Prop := arrayShape T = .nonArray

/-- [util.smartptr.shared.create]/11: `T` is an array of unknown bound. -/
def UnknownBound (T : QualType) : Prop := ∃ u, arrayShape T = .unknown u

/-- [util.smartptr.shared.create]/14: `T` is an array of known bound. -/
def KnownBound (T : QualType) : Prop := ∃ u n, arrayShape T = .known u n

theorem knownBound_of_knownArray {u : QualType} {n : Nat} : KnownBound (.mk {} (.array u (some n))) :=
  ⟨u, n, arrayShape_known⟩

theorem unknownBound_of_unknownArray {u : QualType} : UnknownBound (.mk {} (.array u none)) :=
  ⟨u, arrayShape_unknown⟩

theorem nonArray_not_array (T : QualType) (h : NonArray T) : ¬ KnownBound T ∧ ¬ UnknownBound T := by
  refine ⟨fun ⟨u, n, e⟩ => ?_, fun ⟨u, e⟩ => ?_⟩ <;> rw [h] at e <;> exact ArrayShape.noConfusion e

/-- `make_shared<T>(N)` for `T` = `U[]` and `make_shared<T>()` for `T` = `U[N]`:
the elements are stored at consecutive addresses starting at the group's
owned address; `elems` are the initial values in ascending address order
([util.smartptr.shared.create]/12, /15, /17). `initFail` is the index of the
element whose initialization threw, together with the exception. -/
def makeArray (w : World) (i : Nat) (elems : List Obj) (allocFail : Option Exception)
    (initFail : Option (Nat × Exception)) (hasBase : Bool) : Step Unit :=
  match allocFail with
  | some e => ⟨w, .exc e, []⟩
  | none =>
    match initFail with
    | some (k, e) =>
      -- the initialized elements are destroyed in reverse order of construction
      ⟨w, .exc e, (List.range (min k elems.length)).reverse.map (fun j => .destroy (w.freshAddr + j))⟩
    | none =>
      let a := w.freshAddr
      let (w1, g) := w.addCtrl { owned := a, release := [.deleteArray a] }
      let w2 := w1.addObjs elems a
      ⟨enableSharedFromThis (w2.setVar i (.shared ⟨a, some g⟩)) i a hasBase, .ret (), []⟩

/-- If the initialization of element `k` throws, the `k` elements already
initialized are destroyed in reverse order of their construction
([util.smartptr.shared.create]/17, fifth bullet); the function has no other
effect ([util.smartptr.shared.create]/4). -/
theorem makeArray_initFail_events (w : World) (i : Nat) (elems : List Obj) (k : Nat) (e : Exception) (b : Bool) :
    (makeArray w i elems none (some (k, e)) b).events
      = (List.range (min k elems.length)).reverse.map (fun j => .destroy (w.freshAddr + j)) ∧
      (makeArray w i elems none (some (k, e)) b).world = w := by
  simp only [makeArray]
  refine ⟨?_, ?_⟩ <;> first | rfl | trivial

theorem makeArray_no_effect (w : World) (i : Nat) (elems : List Obj) (e : Exception) (f : Option (Nat × Exception))
    (b : Bool) : makeArray w i elems (some e) f b = ⟨w, .exc e, []⟩ := by
  simp only [makeArray]

/-- Postcondition of the array forms: `r.get() != nullptr && r.use_count() == 1`
([util.smartptr.shared.create]/3), and the elements are stored at consecutive
addresses in ascending order ([util.smartptr.shared.create]/17). -/
theorem makeArray_spec (w : World) (i : Nat) (elems : List Obj) (b : Bool) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    (makeArray w i elems none none b).out = .ret () ∧
      ptrAt (makeArray w i elems none none b).world i ≠ {} ∧
      useCount (makeArray w i elems none none b).world (ptrAt (makeArray w i elems none none b).world i) = 1 ∧
      get (ptrAt (makeArray w i elems none none b).world i) = w.freshAddr ∧
      ∀ j (_hj : j < elems.length), ((makeArray w i elems none none b).world.obj (w.freshAddr + j)).payload
        = (elems[j]!).payload := by
  simp only [makeArray]
  have e2 : (w.addCtrl { owned := w.freshAddr, release := [.deleteArray w.freshAddr] }).2 = w.fresh := rfl
  rw [e2]
  have hzero : (w.addCtrl { owned := w.freshAddr, release := [.deleteArray w.freshAddr] }).1.sharedOwners
      w.fresh = 0 :=
    (sharedOwners_not_mem w w.fresh (fresh_not_mem w) hwf).1
  have hv : Option.any (fun x => x.ownsGroup w.fresh)
      (((w.addCtrl { owned := w.freshAddr, release := [.deleteArray w.freshAddr] }).1.addObjs elems w.freshAddr).var? i)
      = false := by
    rw [var?_addObjs]
    exact hn _
  have hl' : i < ((w.addCtrl { owned := w.freshAddr, release := [.deleteArray w.freshAddr] }).1.addObjs elems w.freshAddr).vars.length := by
    rw [vars_addObjs]; exact hl
  rw [ptrAt_enableSharedFromThis, ptrAt_setVar_eq _ i _ hl']
  refine ⟨trivial, ?_, ?_, rfl, ?_⟩
  · intro h
    rw [show (Var.shared ⟨w.freshAddr, some w.fresh⟩).ptr = ⟨w.freshAddr, some w.fresh⟩ from rfl] at h
    exact absurd (congrArg Ptr.ctrl h) (by simp)
  · simp only [useCount, Var.ptr, sharedOwners]
    rw [enableSharedFromThis_vars]
    change (((w.addCtrl { owned := w.freshAddr, release := [.deleteArray w.freshAddr] }).1.addObjs elems w.freshAddr).setVar i _).sharedOwners
      w.fresh = 1
    rw [sharedOwners_setVar_vacant _ i _ _ hl' hv,
      sharedOwners_addObjs, hzero]
    simp [Var.ownsGroup]
  · intro j hj
    simp only [enableSharedFromThis]
    split
    · rw [setWeakThis_payload, obj_setVar, obj_addObjs_eq _ _ _ j hj]
    · rw [obj_setVar, obj_addObjs_eq _ _ _ j hj]

/-- `make_shared_for_overwrite<T>()` default-initializes the object (`::new(pv) U`),
whereas `make_shared<T>()` value-initializes it (`::new(pv) U()`)
([util.smartptr.shared.create]/17, bullets 1 and 3). -/
def forOverwriteInit (defaultInit : Bool) (u : Obj) : Obj := if defaultInit then { u with payload := 0 } else u

theorem forOverwriteInit_default : forOverwriteInit true u = { u with payload := 0 } := by
  simp [forOverwriteInit]

/-- `allocate_shared` initializes through `allocator_traits<A2>::construct(a2, pu)` with a
rebound copy of the allocator, and destroys through `destroy(a2, pu)`
([util.smartptr.shared.create]/17, bullets 2 and 7): the allocator's construct/destroy
are parameters. -/
structure AllocatorOps where
  /-- `allocator_traits<A2>::construct(a2, pu)` applied to the initial value. -/
  construct : Obj → Obj
  /-- `allocator_traits<A2>::destroy(a2, pu)`: the release action recorded for the group. -/
  destroy : Action

/-- `allocate_shared<T>(a, args)`: like `make`, with the allocator's `construct` applied to
the initial value and `destroy` as the release action. -/
def allocateShared' (w : World) (i : Nat) (o : Obj) (ops : AllocatorOps) (allocFail : Option Exception) (b : Bool) :
    Step Unit :=
  match allocFail with
  | some e => ⟨w, .exc e, []⟩
  | none =>
    let a := w.freshAddr
    let (w1, g) := w.addCtrl { owned := a, release := [ops.destroy] }
    ⟨enableSharedFromThis ((w1.addObj (ops.construct o)).1.setVar i (.shared ⟨a, some g⟩)) i a b, .ret (), []⟩

theorem allocateShared'_no_effect (w : World) (i : Nat) (o : Obj) (ops : AllocatorOps) (e : Exception) (b : Bool) :
    allocateShared' w i o ops (some e) b = ⟨w, .exc e, []⟩ := by
  simp only [allocateShared']

theorem allocateShared'_construct (w : World) (i : Nat) (o : Obj) (ops : AllocatorOps) (b : Bool) :
    ((allocateShared' w i o ops none b).world.obj w.freshAddr).payload = (ops.construct o).payload := by
  simp only [allocateShared']
  cases b with
  | false =>
    rw [enableSharedNothing]
    exact congrArg Obj.payload (obj_addObj_self w _)
  | true =>
    show (((enableSharedFromThis
        (((w.addCtrl { owned := w.freshAddr, release := [ops.destroy] }).1.addObj (ops.construct o)).1.setVar i
          (Var.shared ⟨w.freshAddr, some _⟩)) i w.freshAddr true).obj w.freshAddr).payload = _)
    simp only [enableSharedFromThis]
    split
    · rw [setWeakThis_payload, obj_setVar]
      exact congrArg Obj.payload (show ((w.addCtrl { owned := w.freshAddr, release := [ops.destroy] }).1.addObj (ops.construct o)).1.obj w.freshAddr = ops.construct o from obj_addObj_self _ _)
    · rw [obj_setVar]
      exact congrArg Obj.payload (show ((w.addCtrl { owned := w.freshAddr, release := [ops.destroy] }).1.addObj (ops.construct o)).1.obj w.freshAddr = ops.construct o from obj_addObj_self _ _)

end Creation

/-! ## `get_deleter` ([util.smartptr.getdeleter]) -/

namespace GetDeleter

open World SharedPtr Creation

/-- `get_deleter<D>(p)` ([util.smartptr.getdeleter]/1): the stored deleter of
the group owned by `p` if it is of type `D`, otherwise `nullptr`. -/
def getDeleter (w : World) (p : Ptr) (dtype : Nat) : Option Deleter :=
  match p.ctrl with
  | some g =>
    match w.ctrl? g with
    | some c => if c.deleter.any (fun d => d.dtype == dtype) then c.deleter else none
    | none => none
  | none => none

/-- `get_deleter<T, D>(sp)` ([util.smartptr.getdeleter]/3): `sp` must own an
object with a deleter of type `D`; the result is the stored deleter. -/
def getDeleterShared (w : World) (i : Nat) (dtype : Nat) : Option Deleter :=
  getDeleter w (ptrAt w i) dtype

theorem getDeleter_empty (w : World) (p : Ptr) (dtype : Nat) (h : p.ctrl = none) :
    getDeleter w p dtype = none := by
  simp only [getDeleter, h]

theorem getDeleter_of_stored (w : World) (p : Ptr) (g : Nat) (c : Ctrl) (d : Deleter) (dtype : Nat)
    (hg : p.ctrl = some g) (hc : w.ctrl? g = some c) (hd : c.deleter = some d) (ht : d.dtype = dtype) :
    getDeleter w p dtype = some d := by
  simp only [getDeleter, hg, hc, hd, ht, Option.any_some]
  simp

/-- A stored deleter of another type is not returned. -/
theorem getDeleter_of_other_type (w : World) (p : Ptr) (g : Nat) (c : Ctrl) (d : Deleter) (dtype : Nat)
    (hg : p.ctrl = some g) (hc : w.ctrl? g = some c) (hd : c.deleter = some d) (ht : d.dtype ≠ dtype) :
    getDeleter w p dtype = none := by
  simp only [getDeleter, hg, hc, hd, Option.any_some]
  rw [show (d.dtype == dtype) = false from by simpa using ht]
  simp

/-- A group without a stored deleter yields `nullptr`. -/
theorem getDeleter_of_no_deleter (w : World) (p : Ptr) (g : Nat) (c : Ctrl) (dtype : Nat)
    (hg : p.ctrl = some g) (hc : w.ctrl? g = some c) (hd : c.deleter = none) :
    getDeleter w p dtype = none := by
  simp only [getDeleter, hg, hc, hd, Option.any_none]
  simp

/-- The result is the deleter the group was created with, if its type matches
([util.smartptr.shared.const]/9, /11, /13, /15: `d` is stored in the control
block and is returned by `get_deleter`). -/
theorem getDeleter_of_ctorOwns (w : World) (i : Nat) (p : Addr) (d : Deleter) (dtype : Nat)
    (hl : i < w.vars.length) (ht : d.dtype = dtype) :
    getDeleterShared ((ctorOwns w i p (Ctrl.ofDeleter p d) none false).world) i dtype = some d := by
  have hf : enableSharedFromThis ((w.addCtrl (Ctrl.ofDeleter p d)).1.setVar i
      (Var.shared ⟨p, some (w.addCtrl (Ctrl.ofDeleter p d)).2⟩)) i p false =
      (w.addCtrl (Ctrl.ofDeleter p d)).1.setVar i (Var.shared ⟨p, some (w.addCtrl (Ctrl.ofDeleter p d)).2⟩) :=
    enableSharedFromThis_nothing _ _ _ _ (by simp)
  simp only [ctorOwns, getDeleterShared, hf]
  have hl' : i < ((w.addCtrl (Ctrl.ofDeleter p d)).1).vars.length := hl
  rw [ptrAt_setVar_eq _ i _ hl']
  refine getDeleter_of_stored _ _ _ (Ctrl.ofDeleter p d) d dtype rfl ?_ rfl ht
  simp only [World.ctrl?, World.addCtrl, World.setVar, List.lookup_cons, beq_self_eq_true]

end GetDeleter

/-! ## I/O ([util.smartptr.shared.io]) -/

namespace SharedPtrIO

open SharedPtr

/-- `operator<<(os, sp)` is `os << sp.get()` ([util.smartptr.shared.io]/1). -/
def output (p : Ptr) : Addr := get p

theorem output_eq_get (p : Ptr) : output p = get p := rfl

/-- `operator<<(os, sp)` is equivalent to `os << sp.get()`: the value printed
for an aliasing `shared_ptr(r, p)` is `p`, not `r.get()`
([util.smartptr.shared.io]/1). -/
theorem output_of_alias (w : World) (i r : Nat) (p : Addr) (move : Bool) (hl : i < w.vars.length) (hne : i ≠ r) :
    output (ptrAt (ctorAlias w i r p move).world i) = p := by
  simp only [ctorAlias]
  have e : ptrAt (w.setVar i (Var.shared { stored := p, ctrl := (ptrAt w r).ctrl })) i
      = { stored := p, ctrl := (ptrAt w r).ctrl } := ptrAt_setVar_eq w i _ hl
  split
  · rw [ptrAt_setVar_ne _ r i _ (Ne.symm hne), e]
    rfl
  · rw [e]
    rfl

end SharedPtrIO

/-! ## Comparison operators ([util.smartptr.shared.cmp]) -/

namespace Compare

open SharedPtr

/-- `operator==` ([util.smartptr.shared.cmp]/1): `a.get() == b.get()`. -/
def eq (p q : Ptr) : Bool := p.stored == q.stored

/-- `operator!=` is `!(a == b)`. -/
def ne (p q : Ptr) : Bool := !eq p q

/-- `operator<=>` ([util.smartptr.shared.cmp]/3): `compare_three_way()(a.get(), b.get())`. -/
inductive ThreeWay where
  | lt : ThreeWay
  | eq : ThreeWay
  | gt : ThreeWay
  deriving Repr, DecidableEq, Inhabited

def compareThreeWay (a b : Nat) : ThreeWay :=
  if a < b then .lt else if a = b then .eq else .gt

def compare (p q : Ptr) : ThreeWay := compareThreeWay p.stored q.stored

/-- `operator==(a, nullptr)` ([util.smartptr.shared.cmp]/2): `!a`. -/
def eqNullptr (p : Ptr) : Bool := !toBool p

theorem get_eq (p : Ptr) : get p = p.stored := rfl

theorem eq_iff (p q : Ptr) : eq p q = true ↔ get p = get q := by
  simp [eq, get_eq]

theorem ne_iff (p q : Ptr) : ne p q = true ↔ ¬ (get p = get q) := by
  simp [ne, eq, get_eq]

theorem eq_refl (p : Ptr) : eq p p = true := by simp [eq]

theorem eq_symm (p q : Ptr) : eq p q = true → eq q p = true := by
  simp only [eq, beq_iff_eq]
  exact fun h => h.symm

theorem eq_trans (p q r : Ptr) : eq p q = true → eq q r = true → eq p r = true := by
  simp only [eq, beq_iff_eq]
  exact fun h1 h2 => h1.trans h2

theorem eqNullptr_iff (p : Ptr) : eqNullptr p = true ↔ get p = 0 := by
  simp only [eqNullptr, get_eq]
  rw [show toBool p = (p.stored != 0) from rfl]
  simp

theorem compareThreeWay_eq_iff (a b : Nat) : compareThreeWay a b = .eq ↔ a = b := by
  unfold compareThreeWay
  split
  · rename_i h1
    simp
    omega
  · rename_i h1
    split
    · rename_i h2
      exact ⟨fun _ => h2, fun _ => rfl⟩
    · rename_i h2
      simp [h2]

theorem compareThreeWay_lt_iff (a b : Nat) : compareThreeWay a b = .lt ↔ a < b := by
  unfold compareThreeWay
  split
  · rename_i h1
    exact ⟨fun _ => h1, fun _ => rfl⟩
  · rename_i h1
    split
    · rename_i h2
      simp [h2]
    · rename_i h2
      simp [h1]

theorem compare_eq_iff (p q : Ptr) : compare p q = .eq ↔ get p = get q :=
  compareThreeWay_eq_iff p.stored q.stored

/-- `compare_three_way` is a strict weak order in its `lt` part. -/
theorem compare_lt_iff (p q : Ptr) : compare p q = .lt ↔ get p < get q :=
  compareThreeWay_lt_iff p.stored q.stored

/-- `a < b` for `shared_ptr` objects: the `lt` case of `operator<=>`. -/
def lt (p q : Ptr) : Bool := decide (compare p q = .lt)

theorem lt_iff (p q : Ptr) : lt p q = true ↔ get p < get q := by
  simp only [lt, decide_eq_true_eq]
  exact compare_lt_iff p q

/-- Equality of `shared_ptr` objects compares the stored pointers, so
aliasing pointers compare equal to the pointers they alias;
`owner_equal` is the ownership-aware comparison. -/
theorem eq_comm (p q : Ptr) : eq p q = eq q p := by
  simp only [eq]; exact Bool.beq_comm ..

/-- Comparison with `nullptr` agrees with `operator bool`. -/
theorem eqNullptr_not_toBool (p : Ptr) : eqNullptr p = !toBool p := rfl

/-- [util.smartptr.shared.cmp]/3: defining `operator<` through `compare_three_way`
on the stored pointers makes `shared_ptr` objects usable as keys in associative
containers: `lt` is a strict weak ordering (irreflexive, transitive, with
transitive incomparability). -/
theorem lt_strictWeakOrder : StrictWeakOrder lt := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [lt, decide_eq_false_iff_not, compare_lt_iff, get_eq]
    exact Nat.lt_irrefl _
  · intro a b c hab hbc
    simp only [lt, decide_eq_true_eq, compare_lt_iff, get_eq] at hab hbc ⊢
    exact Nat.lt_trans hab hbc
  · intro a b c hab hbc
    simp only [lt, decide_eq_false_iff_not, compare_lt_iff, get_eq, Nat.not_lt] at hab hbc ⊢
    omega

end Compare

/-! ## Specialized algorithms ([util.smartptr.shared.spec]) -/

namespace Spec

open World SharedPtr Creation

/-- `swap(a, b)` ([util.smartptr.shared.spec]/1): `a.swap(b)`. -/
def swap (w : World) (i j : Nat) : Step Unit := SharedPtr.swap w i j

theorem swap_eq_member (w : World) (i j : Nat) : swap w i j = SharedPtr.swap w i j := rfl

/-- `swap` exchanges the two objects ([util.smartptr.shared.spec]/1). -/
theorem swap_spec (w : World) (i j : Nat) (a b : Ptr) (hi : w.var? i = some (.shared a)) (hj : w.var? j = some (.shared b))
    (hij : i ≠ j) :
    ptrAt (swap w i j).world i = b ∧ ptrAt (swap w i j).world j = a ∧
      (swap (swap w i j).world i j).world = w :=
  SharedPtr.swap_spec w i j a b hi hj hij

end Spec

/-! ## Casts ([util.smartptr.shared.cast]) -/

namespace Cast

open World SharedPtr Creation

/-- `static_pointer_cast<T>(r)` ([util.smartptr.shared.cast]/2): shares
ownership with `r` and stores `p` converted to `T*`; `conv` is the pointer
conversion. -/
def staticCast (w : World) (r : Nat) (conv : Addr → Addr) : Step Ptr :=
  let p := ptrAt w r
  ⟨w, .ret ⟨conv p.stored, p.ctrl⟩, []⟩

/-- `dynamic_pointer_cast<T>(r)` ([util.smartptr.shared.cast]/4):
`dynamic_cast<T*>(r.get())` succeeds (`isDynamic`), then shares ownership;
otherwise returns an empty `shared_ptr`. -/
def dynamicCast (w : World) (r : Nat) (isDynamic : Addr → Bool) (conv : Addr → Addr) : Step Ptr :=
  let p := ptrAt w r
  if isDynamic p.stored then ⟨w, .ret ⟨conv p.stored, p.ctrl⟩, []⟩
  else ⟨w, .ret {}, []⟩

/-- `const_pointer_cast<T>(r)` ([util.smartptr.shared.cast]/6): shares ownership
and stores the converted pointer. -/
def constCast (w : World) (r : Nat) (conv : Addr → Addr) : Step Ptr :=
  staticCast w r conv

/-- `reinterpret_pointer_cast<T>(r)` ([util.smartptr.shared.cast]/8): shares
ownership and stores the converted pointer. -/
def reinterpretCast (w : World) (r : Nat) (conv : Addr → Addr) : Step Ptr :=
  staticCast w r conv

theorem staticCast_spec (w : World) (r : Nat) (conv : Addr → Addr) :
    (staticCast w r conv).out = .ret ⟨conv (ptrAt w r).stored, (ptrAt w r).ctrl⟩ ∧
      (staticCast w r conv).world = w ∧ (staticCast w r conv).events = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [staticCast]

theorem staticCast_shares (w : World) (r : Nat) (conv : Addr → Addr) :
    ownerEqual ((staticCast w r conv).out.orElse {}) (ptrAt w r) = true := by
  simp only [staticCast]
  exact ownerEqual_refl _

theorem dynamicCast_spec (w : World) (r : Nat) (isDynamic : Addr → Bool) (conv : Addr → Addr) :
    ((isDynamic (ptrAt w r).stored = true ∧
        (dynamicCast w r isDynamic conv).out = .ret ⟨conv (ptrAt w r).stored, (ptrAt w r).ctrl⟩) ∨
      (isDynamic (ptrAt w r).stored = false ∧ (dynamicCast w r isDynamic conv).out = .ret {})) ∧
      (dynamicCast w r isDynamic conv).world = w ∧ (dynamicCast w r isDynamic conv).events = [] := by
  simp only [dynamicCast]
  split
  · rename_i h
    refine ⟨Or.inl ⟨h, ?_⟩, ?_, ?_⟩ <;> first | rfl | trivial
  · rename_i h
    simp only [h]
    refine ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | rfl | trivial

/-- The control block created by the naive cast: it owns the converted pointer
and deletes it with `delete`. -/
def naiveCastCtrl (w : World) (r : Nat) (conv : Addr → Addr) : World × Nat :=
  (w.pushVar (.shared {})).addCtrl { owned := conv (ptrAt w r).stored, release := [.destroy (conv (ptrAt w r).stored)] }

/-- The stored variable of the naive cast: a new `shared_ptr` owning the converted
pointer through the fresh control block. -/
def naiveCastVar (w : World) (r : Nat) (conv : Addr → Addr) : Var :=
  .shared ⟨conv (ptrAt w r).stored, some (naiveCastCtrl w r conv).2⟩

/-- The world after the naive cast. -/
def naiveCastWorld (w : World) (r : Nat) (conv : Addr → Addr) : World :=
  (naiveCastCtrl w r conv).1.setVar w.vars.length (naiveCastVar w r conv)

/-- The "seemingly equivalent expression" `shared_ptr<T>(static_cast<T*>(r.get()))`
(and its `dynamic_cast`/`const_cast`/`reinterpret_cast` variants) of the notes
[util.smartptr.shared.cast]/3, /6, /9, /13: instead of sharing `r`'s ownership, it
constructs a new `shared_ptr` that *owns* the converted pointer. -/
def naiveCast (w : World) (r : Nat) (conv : Addr → Addr) : Step Unit :=
  ctorOwns (w.pushVar (.shared {})) w.vars.length (conv (ptrAt w r).stored)
    { owned := conv (ptrAt w r).stored, release := [.destroy (conv (ptrAt w r).stored)] } none false

theorem naiveCast_world (w : World) (r : Nat) (conv : Addr → Addr) :
    (naiveCast w r conv).world = naiveCastWorld w r conv := by
  simp only [naiveCast, ctorOwns_ok, naiveCastWorld, naiveCastVar, naiveCastCtrl]
  exact Creation.enableSharedNothing _ _ _

/-- The undefined behavior the notes of [util.smartptr.shared.cast]/3, /6, /9, /13
warn about: when `r` is the sole owner of an object at `a` (deleted by `delete a`)
and the cast converts `a` to itself, the naive construction makes a second,
independent owner of the same address; destroying both `shared_ptr` objects
calls `delete a` twice. -/
theorem naiveCast_doubleDelete (w : World) (r a g : Nat) (conv : Addr → Addr)
    (hr : w.var? r = some (.shared ⟨a, some g⟩)) (hc : w.ctrl? g = some { owned := a, release := [.destroy a] })
    (hs : w.sharedOwners g = 1) (hv : conv a = a) (hwf : WF w) :
    (destroy (naiveCastWorld w r conv) r).events = [.destroy a] ∧
      (destroy (destroy (naiveCastWorld w r conv) r).world w.vars.length).events = [.destroy a] := by
  have hr' : r < w.vars.length := (List.getElem?_eq_some_iff.mp hr).1
  have hpr : ptrAt w r = ⟨a, some g⟩ := ptrAt_shared w r _ hr
  have hi : r ≠ w.vars.length := by omega
  have hvarsA : (naiveCastCtrl w r conv).1.vars = w.vars ++ [Var.shared {}] := rfl
  have hlen : w.vars.length < (naiveCastCtrl w r conv).1.vars.length := by
    rw [hvarsA]
    simp only [List.length_append, List.length_singleton]
    omega
  -- the new group is fresh
  have hg'notmem : (naiveCastCtrl w r conv).2 ∉ w.ctrls.map Prod.fst := by
    rw [show (naiveCastCtrl w r conv).2 = w.fresh from rfl]
    exact fresh_not_mem w
  have hgne : g ≠ (naiveCastCtrl w r conv).2 := by
    intro h
    exact hg'notmem (h ▸ mem_of_ctrl? hc)
  have hgne' : (naiveCastCtrl w r conv).2 ≠ g := fun h => hgne h.symm
  have hc' : (naiveCastCtrl w r conv).1.ctrl? (naiveCastCtrl w r conv).2 =
      some { owned := conv (ptrAt w r).stored, release := [.destroy (conv (ptrAt w r).stored)] } :=
    ctrl?_addCtrl_self _ _
  have hcg : (naiveCastCtrl w r conv).1.ctrl? g = some { owned := a, release := [.destroy a] } := by
    rw [naiveCastCtrl]
    rw [ctrl?_addCtrl_ne _ _ _ (by
      rw [show (w.pushVar (.shared {})).fresh = (naiveCastCtrl w r conv).2 from rfl]
      exact hgne)]
    exact hc
  have hwfA : WF (naiveCastCtrl w r conv).1 := WF_addCtrl _ _ (WF_pushVar_empty w hwf)
  -- `r` still holds its original pointer in the world after the naive cast
  have hvar'r : (naiveCastWorld w r conv).var? r = some (.shared ⟨a, some g⟩) := by
    rw [naiveCastWorld, var?_setVar_ne _ w.vars.length r _ (Ne.symm hi)]
    show (w.pushVar (.shared {})).var? r = _
    exact (var?_pushVar_ne w _ r hi).trans hr
  have hp'r : ptrAt (naiveCastWorld w r conv) r = ⟨a, some g⟩ := ptrAt_of_var? hvar'r
  -- the world `R` in which `r`'s ownership is released
  have hRso : ((naiveCastWorld w r conv).setVar r (Var.shared {})).sharedOwners g = 0 := by
    rw [sharedOwners_setVar_drop (naiveCastWorld w r conv) r (Var.shared {}) g (by
      show ((naiveCastWorld w r conv).var? r).any (fun x => x.ownsGroup g) = true
      rw [hvar'r, any_some_ownsGroup]
      exact ownsGroup_shared_self a g) rfl]
    have hvac : ((naiveCastCtrl w r conv).1.var? w.vars.length).any (fun x => x.ownsGroup g) = false := by
      show ((w.pushVar (.shared {})).var? w.vars.length).any (fun x => x.ownsGroup g) = false
      rw [var?_pushVar, any_some_ownsGroup]
      exact ownsGroup_shared_empty g
    have h1 := sharedOwners_setVar_vacant ((naiveCastCtrl w r conv).1) w.vars.length (naiveCastVar w r conv) g hlen hvac
    rw [naiveCastWorld, h1]
    have : (naiveCastCtrl w r conv).1.sharedOwners g = w.sharedOwners g := by
      rw [sharedOwners, sharedOwners, hvarsA]
      rw [List.countP_append, List.countP_singleton, ownsGroup_shared_empty]
      rfl
    rw [this, hs, naiveCastVar, ownsGroup_shared_ne _ _ _ hgne]
    simp
  have hRctrl : ((naiveCastWorld w r conv).setVar r (Var.shared {})).ctrl? g = some { owned := a, release := [.destroy a] } := by
    rw [naiveCastWorld, ctrl?_setVar, ctrl?_setVar, hcg]
  have hrel1 := release_events _ g _ hRso hRctrl rfl
  have e1 : (destroy (naiveCastWorld w r conv) r).events = [.destroy a] := by
    show (((naiveCastWorld w r conv).setVar r (Var.shared {})).releaseOpt (ptrAt (naiveCastWorld w r conv) r).ctrl).2 = [.destroy a]
    rw [hp'r]
    show (((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).2 = [.destroy a]
    rw [hrel1]
  refine ⟨e1, ?_⟩
  have hdest : (destroy (naiveCastWorld w r conv) r).world =
      (((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1 := by
    have hp'r' : ptrAt (naiveCastWorld w r conv) r = ⟨a, some g⟩ := hp'r
    show (((naiveCastWorld w r conv).setVar r (Var.shared {})).releaseOpt (ptrAt (naiveCastWorld w r conv) r).ctrl).1 = _
    rw [hp'r]
    rfl
  rw [hdest]
  -- the world after the first release
  have hW2vars : (((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1.vars =
      ((naiveCastWorld w r conv).setVar r (Var.shared {})).vars := release_vars _ _
  have hW2ctrl : (((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1.ctrl? (naiveCastCtrl w r conv).2 =
      some { owned := conv (ptrAt w r).stored, release := [.destroy (conv (ptrAt w r).stored)] } := by
    rw [hrel1]
    by_cases hw : ((naiveCastWorld w r conv).setVar r (Var.shared {})).weakOwners g = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), naiveCastWorld, ctrl?_retire_ne _ _ _ hgne', ctrl?_eraseCtrl_ne _ _ _ hgne', ctrl?_setVar, ctrl?_setVar]
      exact hc'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw), naiveCastWorld, ctrl?_retire_ne _ _ _ hgne', ctrl?_setVar, ctrl?_setVar]
      exact hc'
  have hp'2 : ptrAt (((naiveCastWorld w r conv).setVar r (Var.shared {})).releaseOpt (some g)).1 w.vars.length =
      ⟨conv (ptrAt w r).stored, some (naiveCastCtrl w r conv).2⟩ := by
    rw [ptrAt_releaseOpt, ptrAt_setVar_ne _ r w.vars.length _ hi, naiveCastWorld, ptrAt_setVar_eq _ _ _ hlen]
    rfl
  have hR'so : ((((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1.setVar w.vars.length (Var.shared {})).sharedOwners
      (naiveCastCtrl w r conv).2 = 0 := by
    rw [sharedOwners_setVar_drop ((((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1) w.vars.length (Var.shared {}) (naiveCastCtrl w r conv).2 (by
      have hv2 : ((((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1).var? w.vars.length =
          ((naiveCastWorld w r conv).setVar r (Var.shared {})).var? w.vars.length := by
        simp only [var?, hW2vars]
      rw [hv2, naiveCastWorld, var?_setVar_ne _ r w.vars.length _ hi, var?_setVar_eq _ _ _ hlen, naiveCastVar]
      rw [any_some_ownsGroup]
      exact ownsGroup_shared_self _ _) rfl]
    have hso2 : (((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1.sharedOwners (naiveCastCtrl w r conv).2 =
        ((naiveCastWorld w r conv).setVar r (Var.shared {})).sharedOwners (naiveCastCtrl w r conv).2 := by
      rw [sharedOwners, sharedOwners, hW2vars]
    rw [hso2]
    rw [sharedOwners_setVar_keeps (naiveCastWorld w r conv) r (Var.shared {}) (naiveCastCtrl w r conv).2 (by
      show (Var.shared {}).ownsGroup (naiveCastCtrl w r conv).2 = ((naiveCastWorld w r conv).var? r).any (fun x => x.ownsGroup (naiveCastCtrl w r conv).2)
      rw [hvar'r, any_some_ownsGroup, ownsGroup_shared_ne _ _ _ hgne']
      exact ownsGroup_shared_empty _)]
    rw [naiveCastWorld, sharedOwners_setVar_vacant (naiveCastCtrl w r conv).1 w.vars.length (naiveCastVar w r conv) (naiveCastCtrl w r conv).2 hlen (by
      have hn : ((naiveCastCtrl w r conv).1.var? w.vars.length).any (fun x => x.ownsGroup (naiveCastCtrl w r conv).2) = false := by
        show ((w.pushVar (.shared {})).var? w.vars.length).any (fun x => x.ownsGroup (naiveCastCtrl w r conv).2) = false
        rw [var?_pushVar, any_some_ownsGroup]
        exact ownsGroup_shared_empty _
      exact hn)]
    rw [sharedOwners, hvarsA]
    rw [List.countP_append, List.countP_singleton, ownsGroup_shared_empty, naiveCastVar, ownsGroup_shared_self _ _]
    have h0 : List.countP (fun x => x.ownsGroup (naiveCastCtrl w r conv).2) w.vars = 0 := by
      rw [← sharedOwners]
      exact (sharedOwners_not_mem w _ hg'notmem hwf).1
    rw [h0]
    simp
  have hrel2 := release_events _ _ _ hR'so hW2ctrl rfl
  show (((((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1.setVar w.vars.length (Var.shared {})).releaseOpt (ptrAt (((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1 w.vars.length).ctrl |> Prod.snd) = [.destroy a]
  have hp'2' : ptrAt (((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1 w.vars.length = ⟨conv (ptrAt w r).stored, some (naiveCastCtrl w r conv).2⟩ := hp'2
  rw [hp'2']
  show (((((naiveCastWorld w r conv).setVar r (Var.shared {})).release g).1.setVar w.vars.length (Var.shared {})).release (naiveCastCtrl w r conv).2 |> Prod.snd) = [.destroy a]
  rw [hrel2]
  rw [show ptrAt w r = ⟨a, some g⟩ from hpr, hv]

end Cast

/-! ### The examples of [util.smartptr.shared.create] (/14, /17, /20, /23, /26, /29)
as checks of the creation functions. -/

namespace CreateExamples

open World SharedPtr Creation

/-- [util.smartptr.shared.create]/14 (example): `shared_ptr<int> p =
make_shared<int>();` — `p` owns a fresh, value-initialized `int` with use
count 1. -/
theorem example_make_shared_int (w : World) (i : Nat) (int : Obj) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    (makeShared w i (fun _ => int) none none false).out = .ret () ∧
      get (ptrAt (makeShared w i (fun _ => int) none none false).world i) = w.freshAddr ∧
      useCount (makeShared w i (fun _ => int) none none false).world (ptrAt (makeShared w i (fun _ => int) none none false).world i) = 1 ∧
      ((makeShared w i (fun _ => int) none none false).world.obj w.freshAddr).payload = int.payload := by
  have h := make_spec w i int false hl hn hwf
  simpa only [makeShared] using ⟨h.1, h.2.2.1, h.2.2.2.2.1, congrArg Obj.payload (h.2.2.2.2.2.2.1 rfl)⟩

/-- [util.smartptr.shared.create]/14 (example): `shared_ptr<vector<int>> q =
make_shared<vector<int>>(16, 1);` — `q` owns a `vector` initialized from the
argument list `(16, 1)`; the element count and value are arguments of the
initializer. -/
theorem example_make_shared_vector (w : World) (i : Nat) (vec : Obj → Obj) (args : Obj) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    (makeShared w i (fun a => vec (a.getD args)) (some args) none false).out = .ret () ∧
      get (ptrAt (makeShared w i (fun a => vec (a.getD args)) (some args) none false).world i) = w.freshAddr ∧
      useCount (makeShared w i (fun a => vec (a.getD args)) (some args) none false).world
        (ptrAt (makeShared w i (fun a => vec (a.getD args)) (some args) none false).world i) = 1 ∧
      ((makeShared w i (fun a => vec (a.getD args)) (some args) none false).world.obj w.freshAddr).payload = (vec args).payload := by
  have h := make_spec w i (vec args) false hl hn hwf
  simpa only [makeShared] using ⟨h.1, h.2.2.1, h.2.2.2.2.1, congrArg Obj.payload (h.2.2.2.2.2.2.1 rfl)⟩

/-- [util.smartptr.shared.create]/17 (example): `shared_ptr<double[]> p =
make_shared<double[]>(1024);` — `p` owns 1024 value-initialized `double`
elements at consecutive addresses. -/
theorem make_shared_array_replicate (w : World) (i : Nat) (double : Obj) (n : Nat) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    let elems : List Obj := List.replicate n double
    (makeArray w i elems none none false).out = .ret () ∧
      useCount (makeArray w i elems none none false).world (ptrAt (makeArray w i elems none none false).world i) = 1 ∧
      get (ptrAt (makeArray w i elems none none false).world i) = w.freshAddr ∧
      ∀ j (_hj : j < n), ((makeArray w i elems none none false).world.obj (w.freshAddr + j)).payload = double.payload := by
  intro elems
  have h := makeArray_spec w i elems false hl hn hwf
  refine ⟨h.1, h.2.2.1, h.2.2.2.1, fun j hj => ?_⟩
  have h2 := h.2.2.2.2 j (by simpa [elems] using hj)
  have hl : elems[j]! = double := by simp [elems, hj]
  rw [hl] at h2
  exact h2


/-- [util.smartptr.shared.create]/17 (example): `shared_ptr<double[]> p =
make_shared<double[]>(1024);` — `p` owns 1024 value-initialized `double`
elements at consecutive addresses. -/
theorem example_make_shared_double_array (w : World) (i : Nat) (double : Obj) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    let elems : List Obj := List.replicate 1024 double
    (makeArray w i elems none none false).out = .ret () ∧
      useCount (makeArray w i elems none none false).world (ptrAt (makeArray w i elems none none false).world i) = 1 ∧
      get (ptrAt (makeArray w i elems none none false).world i) = w.freshAddr ∧
      ∀ j (_hj : j < 1024), ((makeArray w i elems none none false).world.obj (w.freshAddr + j)).payload = double.payload :=
  make_shared_array_replicate w i double 1024 hl hn hwf

/-- [util.smartptr.shared.create]/20 (example): `shared_ptr<double[1024]> p =
make_shared<double[1024]>();` — the known-bound form creates the same 1024
value-initialized elements. -/
theorem example_make_shared_known_bound (w : World) (i : Nat) (double : Obj) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    let elems : List Obj := List.replicate 1024 double
    (makeArray w i elems none none false).out = .ret () ∧
      useCount (makeArray w i elems none none false).world (ptrAt (makeArray w i elems none none false).world i) = 1 ∧
      ∀ j (_hj : j < 1024), ((makeArray w i elems none none false).world.obj (w.freshAddr + j)).payload = double.payload := by
  intro elems
  have h := example_make_shared_double_array w i double hl hn hwf
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- [util.smartptr.shared.create]/23 (example): `make_shared<double[]>(1024, 1.0)`
and /26 `make_shared<double[][2][2]>(6, {1.0, 0.0})` — every element is
initialized from the same parenthesized argument list. -/
theorem example_make_shared_array_fill (w : World) (i : Nat) (one : Obj) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    let elems : List Obj := List.replicate 1024 one
    ∀ j (_hj : j < 1024), ((makeArray w i elems none none false).world.obj (w.freshAddr + j)).payload = one.payload := by
  intro elems
  have h := example_make_shared_double_array w i one hl hn hwf
  exact h.2.2.2

/-- [util.smartptr.shared.create]/29 (example): `make_shared<vector<int>[4]>({1, 2})`
— the per-element initializer list is passed to each of the 4 elements. -/
theorem example_make_shared_array_per_element (w : World) (i : Nat) (init : Obj → Obj) (args : Obj) (hl : i < w.vars.length)
    (hn : NotOwner (w.var? i)) (hwf : WF w) :
    let elems : List Obj := (List.range 4).map (fun _ => init args)
    (makeArray w i elems none none false).out = .ret () ∧
      ((makeArray w i elems none none false).world.obj w.freshAddr).payload = (init args).payload := by
  intro elems
  have h := makeArray_spec w i elems false hl hn hwf
  refine ⟨h.1, ?_⟩
  have h2 := h.2.2.2.2 0 (by simp [elems])
  simpa [elems] using h2

end CreateExamples

end CppStd.Memory.Part03
