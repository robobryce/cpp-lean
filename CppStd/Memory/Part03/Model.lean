import CppStd.Core

theorem mem_set_iff' {α : Type} {l : List α} {i : Nat} {v v' : α} (h : v' ∈ l.set i v) : v' ∈ l ∨ v' = v := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      rcases List.mem_cons.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ i =>
      simp only [List.set_cons_succ] at h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inl (h ▸ List.mem_cons_self)
      · rcases ih h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h


/-!
# Abstract model of `shared_ptr` and `weak_ptr` ([smartptr], [util.sharedptr])

The ownership of a `shared_ptr` is modelled by an *ownership group* (what the
draft calls the object and its "ownership", implemented as a control block).
Every smart pointer object in the model is a variable of the `World`; the
number of `shared_ptr` objects sharing ownership with a group is derived from
the variables, so `use_count()` is literally a count of owners.
Actions on owned objects (`delete p`, `d(p)`, destruction of array elements)
are recorded as events; their effect on other objects is outside this model.
-/

namespace CppStd.Memory.Part03

/-- Pointer values ([intro.memory]); `0` is the null pointer value
([conv.ptr]). -/
abbrev Addr : Type := Nat

/-- A deleter `d` owned by an ownership group: the identity of its
cv-unqualified type and the address of the deleter object
([util.smartptr.getdeleter]/1). -/
structure Deleter where
  dtype : Nat
  obj : Addr
  deriving Repr, DecidableEq, Inhabited

/-- Actions that the smart pointer components perform on owned objects. -/
inductive Action where
  /-- `delete p` ([expr.delete]). -/
  | delete (p : Addr)
  /-- `delete[] p`. -/
  | deleteArray (p : Addr)
  /-- `d(p)`: the owned deleter is called with the owned pointer. -/
  | deleter (d : Deleter) (p : Addr)
  /-- `pu->~U()`: an object created by `make_shared` and friends is destroyed. -/
  | destroy (p : Addr)
  deriving Repr, DecidableEq

/-- An ownership group: what a set of `shared_ptr` objects own together. -/
structure Ctrl where
  /-- The pointer the group owns: the `p` it was created with. -/
  owned : Addr
  /-- What is done when the last `shared_ptr` owner releases the group. -/
  release : List Action
  /-- Whether the owned object has already been released. -/
  released : Bool := false
  /-- The deleter owned by the group, if its release consists of a deleter
  call. -/
  deleter : Option Deleter := none
  deriving Repr, DecidableEq

/-- The control block of a group constructed from `p` and a deleter `d`. -/
def Ctrl.ofDeleter (p : Addr) (d : Deleter) : Ctrl where
  owned := p
  release := [.deleter d p]
  deleter := some d

/-- Exceptions the components throw ([util.smartptr.weak.bad],
[util.smartptr.shared.const], [util.smartptr.shared.create]). -/
inductive Exception where
  /-- `std::bad_alloc`. -/
  | badAlloc
  /-- `std::bad_weak_ptr`. -/
  | badWeakPtr
  /-- An implementation-defined exception type thrown when a resource other
  than memory cannot be obtained. -/
  | resource (id : Nat)
  /-- An exception thrown by `allocate` or by the initialization of an
  object ([util.smartptr.shared.create]/4). -/
  | init (id : Nat)
  deriving Repr, DecidableEq

/-- The result of an operation that may throw. -/
inductive Outcome (α : Type) where
  /-- Returned a value. -/
  | ret (a : α)
  /-- Threw an exception. -/
  | exc (e : Exception)
  deriving Repr, DecidableEq, Inhabited

/-- Abstract state of one `shared_ptr<T>` or `weak_ptr<T>` object
([util.smartptr.shared.general]/1, [util.smartptr.weak.general]/1): the stored
pointer and the ownership group it belongs to. -/
structure Ptr where
  /-- `get()`: the stored pointer. -/
  stored : Addr := 0
  /-- The ownership group shared with other smart pointers; `none` when the
  object is empty (does not own a pointer). -/
  ctrl : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- A smart pointer object is *empty* iff it owns no pointer
([util.smartptr.shared.general]/1). -/
def Ptr.isEmpty (p : Ptr) : Bool := p.ctrl.isNone

/-- `get() != nullptr`. -/
def Ptr.nonNull (p : Ptr) : Bool := p.stored != 0

/-- An object referred to by a stored pointer. -/
structure Obj where
  /-- The object's own state; member functions of the smart pointers never
  access or modify it ([util.smartptr.shared.general]/5). -/
  payload : Nat := 0
  /-- The `weak-this` member inherited from `enable_shared_from_this`
  ([util.smartptr.enab]); irrelevant for objects of other types. -/
  weakThis : Ptr := {}
  deriving Repr, DecidableEq, Inhabited

/-- Smart pointer objects ([util.smartptr.shared.general]/5: "the
`shared_ptr` and `weak_ptr` objects themselves"). -/
inductive Var where
  /-- A `shared_ptr` object. -/
  | shared (p : Ptr)
  /-- A `weak_ptr` object. -/
  | weak (p : Ptr)
  deriving Repr, DecidableEq

namespace Var

/-- The stored pointer and ownership group. -/
def ptr : Var → Ptr
  | shared p => p
  | weak p => p

/-- Whether this is a `shared_ptr` object owning group `g`. -/
def ownsGroup (v : Var) (g : Nat) : Bool :=
  match v with
  | shared p => p.ctrl == some g
  | weak _ => false

/-- Whether this is a `weak_ptr` object referring to group `g`. -/
def watchesGroup (v : Var) (g : Nat) : Bool :=
  match v with
  | shared _ => false
  | weak p => p.ctrl == some g

end Var

/-- Everything the specifications talk about: the smart pointer objects, the
ownership groups and the objects they refer to. -/
structure World where
  vars : List Var := []
  ctrls : List (Nat × Ctrl) := []
  objs : List (Addr × Obj) := []
  deriving Repr, DecidableEq, Inhabited

/-- The returned value, or `d` if an exception was thrown. -/
def Outcome.orElse [Inhabited α] : Outcome α → α → α
  | .ret a, _ => a
  | .exc _, d => d

namespace World

/-- The object at address `a` ([util.smartptr.shared.obs]: `*get()`). -/
def obj (w : World) (a : Addr) : Obj := (w.objs.lookup a).getD {}

/-- A set of smart pointer objects. -/
def var? (w : World) (i : Nat) : Option Var := w.vars[i]?

/-- Replace the smart pointer object at index `i`. -/
def setVar (w : World) (i : Nat) (v : Var) : World := { w with vars := w.vars.set i v }

/-- The number of `shared_ptr` objects that share ownership of group `g`. -/
def sharedOwners (w : World) (g : Nat) : Nat := w.vars.countP (·.ownsGroup g)

/-- The number of `weak_ptr` objects that refer to group `g`. -/
def weakOwners (w : World) (g : Nat) : Nat := w.vars.countP (·.watchesGroup g)

/-- An identifier not yet used by any group. -/
def fresh (w : World) : Nat := (w.ctrls.map Prod.fst).foldr max 0 + 1

/-- The control block of group `g`. -/
def ctrl? (w : World) (g : Nat) : Option Ctrl := w.ctrls.lookup g

/-- A fresh ownership group. -/
def addCtrl (w : World) (c : Ctrl) : World × Nat := ({ w with ctrls := (w.fresh, c) :: w.ctrls }, w.fresh)

/-- Remove the control block of group `g` (the stored deleter, if any, is
destroyed). -/
def eraseCtrl (w : World) (g : Nat) : World := { w with ctrls := w.ctrls.filter (·.1 != g) }

/-- Mark group `g` as released, and destroy its control block when no
`weak_ptr` refers to it any longer. -/
def retire (w : World) (g : Nat) : World :=
  match w.ctrl? g with
  | some c => { w with ctrls := (g, { c with released := true }) :: (w.eraseCtrl g).ctrls }
  | none => w

/-- [util.smartptr.shared.dest]/1: when no `shared_ptr` owns group `g`, the
group's release actions run (once); the control block is destroyed once no
`weak_ptr` refers to it either ([util.smartptr.getdeleter]/2 leaves the
earlier destruction unspecified; this model keeps the deleter until then). -/
def release (w : World) (g : Nat) : World × List Action :=
  if w.sharedOwners g = 0 then
    match w.ctrl? g with
    | some c =>
      if c.released then
        (if w.weakOwners g = 0 then w.eraseCtrl g else w, [])
      else
        ((if w.weakOwners g = 0 then w.eraseCtrl g else w).retire g, c.release)
    | none => (w, [])
  else (w, [])

/-- Release the group of a smart pointer object, if it has one. -/
def releaseOpt (w : World) (g : Option Nat) : World × List Action :=
  match g with
  | some g => w.release g
  | none => (w, [])

/-- Store `p` as the `weak-this` member of the object at address `a`
(the assignment of [util.smartptr.shared.const]/1). -/
def setWeakThis (w : World) (a : Addr) (p : Ptr) : World :=
  { w with objs := w.objs.map fun (a', o) => if a' = a then (a', { o with weakThis := p }) else (a', o) }

end World

/-! ## Counting owners after a variable is replaced -/

/-- Number of elements of an optional value satisfying `p`. -/
def optCount (p : α → Bool) : Option α → Nat
  | none => 0
  | some x => if p x then 1 else 0

theorem optCount_of_any {α : Type} (p : α → Bool) {o : Option α} (h : o.any p = true) :
    optCount p o = 1 := by
  cases o with
  | none => simp at h
  | some x => simp only [optCount, Option.any_some] at h ⊢; simp [h]

theorem optCount_of_not_any {α : Type} (p : α → Bool) {o : Option α} (h : o.any p = false) :
    optCount p o = 0 := by
  cases o with
  | none => rfl
  | some x => simp only [optCount, Option.any_some] at h ⊢; simp [h]

theorem optCount_any_eq {α : Type} (p : α → Bool) {o : Option α} (b : Bool) (h : o.any p = b) :
    optCount p o = if b then 1 else 0 := by
  cases o with
  | none => cases b <;> simp [optCount] at h ⊢
  | some x => cases b <;> simp only [optCount, Option.any_some] at h ⊢ <;> simp [h]

theorem optCount_of_any' {α : Type} (p : α → Bool) {o : Option α} (h : o.any p = b) : optCount p o = if b then 1 else 0 :=
  optCount_any_eq p b h

/-- Replacing the element at a valid index `i` of `l` by `v` changes the count
of elements satisfying `p` by `optCount p (some v) - optCount p l[i]?`. -/
theorem List.countP_set_of_lt {α : Type} (p : α → Bool) : ∀ (l : List α) (i : Nat) (v : α) (_h : i < l.length),
    (l.set i v).countP p + optCount p l[i]? = l.countP p + optCount p (some v) := by
  intro l
  induction l with
  | nil => intro i v h; simp at h
  | cons a l ih =>
    intro i v h
    cases i with
    | zero => simp [List.countP_cons, optCount]; omega
    | succ i =>
      simp only [List.countP_cons, List.set_cons_succ, List.length_cons, List.getElem?_cons_succ] at *
      simp only [optCount] at ih ⊢
      have h2 := ih i v (Nat.succ_lt_succ_iff.mp h)
      omega

/-- Setting an index past the end of a list changes nothing. -/
theorem List.countP_set_of_ge {α : Type} (p : α → Bool) : ∀ (l : List α) (i : Nat) (v : α) (_h : l.length ≤ i),
    (l.set i v).countP p = l.countP p := by
  intro l
  induction l with
  | nil => intro i v _; simp [List.countP_nil]
  | cons a l ih =>
    intro i v h
    cases i with
    | zero => simp at h
    | succ i =>
      simp only [List.countP_cons, List.set_cons_succ, List.length_cons, Nat.succ_le_succ_iff] at *
      rw [ih i v h]

namespace World

theorem lt_length_of_var_any {w : World} {i : Nat} {p : Var → Bool} (h : (w.var? i).any p = true) :
    i < w.vars.length := by
  cases Nat.lt_or_ge i w.vars.length with
  | inl h => exact h
  | inr hn =>
    have e : w.vars[i]? = none := List.getElem?_eq_none hn
    rw [show w.var? i = w.vars[i]? from rfl, e, Option.any_none] at h
    exact Bool.noConfusion h

/-- Replacing the object at index `i` by one with the same ownership keeps
the owner count of every group. -/
theorem sharedOwners_setVar_keeps (w : World) (i : Nat) (v : Var) (g : Nat)
    (h : v.ownsGroup g = (w.var? i).any (·.ownsGroup g)) : (w.setVar i v).sharedOwners g = w.sharedOwners g := by
  by_cases hl : i < w.vars.length
  · have raw := List.countP_set_of_lt (·.ownsGroup g) w.vars i v hl
    simp only [sharedOwners, setVar] at raw ⊢
    have hi : ((w.vars[i]?).any (·.ownsGroup g)) = v.ownsGroup g := h.symm
    rw [optCount_any_eq _ _ hi] at raw
    simp only [optCount] at raw
    omega
  · have hn : w.vars.length ≤ i := Nat.le_of_not_lt hl
    simp only [sharedOwners, setVar]
    exact List.countP_set_of_ge _ _ _ _ hn

theorem weakOwners_setVar_keeps (w : World) (i : Nat) (v : Var) (g : Nat)
    (h : v.watchesGroup g = (w.var? i).any (·.watchesGroup g)) : (w.setVar i v).weakOwners g = w.weakOwners g := by
  by_cases hl : i < w.vars.length
  · have raw := List.countP_set_of_lt (·.watchesGroup g) w.vars i v hl
    simp only [weakOwners, setVar] at raw ⊢
    have hi : ((w.vars[i]?).any (·.watchesGroup g)) = v.watchesGroup g := h.symm
    rw [optCount_any_eq _ _ hi] at raw
    simp only [optCount] at raw
    omega
  · have hn : w.vars.length ≤ i := Nat.le_of_not_lt hl
    simp only [weakOwners, setVar]
    exact List.countP_set_of_ge _ _ _ _ hn

theorem sharedOwners_setVar_drop (w : World) (i : Nat) (v : Var) (g : Nat)
    (hi : (w.var? i).any (·.ownsGroup g) = true) (hv : v.ownsGroup g = false) :
    (w.setVar i v).sharedOwners g = w.sharedOwners g - 1 := by
  have hl := lt_length_of_var_any hi
  have raw := List.countP_set_of_lt (·.ownsGroup g) w.vars i v hl
  simp only [sharedOwners, setVar] at raw ⊢
  have hi' : ((w.vars[i]?).any (·.ownsGroup g)) = true := hi
  rw [optCount_of_any _ hi'] at raw
  simp only [optCount] at raw
  simp [hv] at raw
  omega

theorem sharedOwners_setVar_add (w : World) (i : Nat) (v : Var) (g : Nat) (hl : i < w.vars.length)
    (hi : (w.var? i).any (·.ownsGroup g) = false) (hv : v.ownsGroup g = true) :
    (w.setVar i v).sharedOwners g = w.sharedOwners g + 1 := by
  have raw := List.countP_set_of_lt (·.ownsGroup g) w.vars i v hl
  simp only [sharedOwners, setVar] at raw ⊢
  have hi' : ((w.vars[i]?).any (·.ownsGroup g)) = false := hi
  rw [optCount_of_not_any _ hi'] at raw
  simp only [optCount] at raw
  simp [hv] at raw
  exact raw

/-- A slot whose object owns no group: a fresh object, or any `weak_ptr`
object. -/
def NotOwner (o : Option Var) : Prop := ∀ g, o.any (·.ownsGroup g) = false

/-- A slot that neither owns nor watches any group: a fresh object. -/
def Vacant (o : Option Var) : Prop := NotOwner o ∧ ∀ g, o.any (·.watchesGroup g) = false

theorem notOwner_of_weak {w : World} {i : Nat} {q : Ptr} (h : w.var? i = some (.weak q)) : NotOwner (w.var? i) := by
  intro g
  simp only [h, Option.any_some, Var.ownsGroup]

theorem vacant_of_none {w : World} {i : Nat} (h : w.var? i = none) : Vacant (w.var? i) := by
  refine ⟨fun g => ?_, fun g => ?_⟩ <;> simp only [h, Option.any_none]

theorem vacant_of_shared_empty {w : World} {i : Nat} (h : w.var? i = some (.shared {})) : Vacant (w.var? i) := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · simp only [h, Option.any_some, Var.ownsGroup]
    rfl
  · simp only [h, Option.any_some, Var.watchesGroup]

/-- Replacing the object in a slot that does not own `g`: the count of owners
of `g` changes only through the new object. -/
theorem sharedOwners_setVar_vacant (w : World) (i : Nat) (v : Var) (g : Nat) (hl : i < w.vars.length)
    (hv : (w.var? i).any (·.ownsGroup g) = false) :
    (w.setVar i v).sharedOwners g = w.sharedOwners g + (if v.ownsGroup g then 1 else 0) := by
  have raw := List.countP_set_of_lt (·.ownsGroup g) w.vars i v hl
  simp only [sharedOwners, setVar] at raw ⊢
  rw [show w.vars[i]? = w.var? i from rfl, optCount_of_not_any _ hv] at raw
  simp only [optCount] at raw
  cases hv' : v.ownsGroup g with
  | true => simp only [hv', ite_true] at raw ⊢; omega
  | false => simp only [hv'] at raw ⊢; omega

/-- Replacing the object in a slot that does not watch `g`: the count of
`weak_ptr` objects referring to `g` changes only through the new object. -/
theorem weakOwners_setVar_vacant (w : World) (i : Nat) (v : Var) (g : Nat) (hl : i < w.vars.length)
    (hv : (w.var? i).any (·.watchesGroup g) = false) :
    (w.setVar i v).weakOwners g = w.weakOwners g + (if v.watchesGroup g then 1 else 0) := by
  have raw := List.countP_set_of_lt (·.watchesGroup g) w.vars i v hl
  simp only [weakOwners, setVar] at raw ⊢
  rw [show w.vars[i]? = w.var? i from rfl, optCount_of_not_any _ hv] at raw
  simp only [optCount] at raw
  cases hv' : v.watchesGroup g with
  | true => simp only [hv', ite_true] at raw ⊢; omega
  | false => simp only [hv'] at raw ⊢; omega

theorem var?_setVar_eq (w : World) (i : Nat) (v : Var) (h : i < w.vars.length) : (w.setVar i v).var? i = some v := by
  simp [setVar, var?, h]

theorem var?_setVar_ne (w : World) (i j : Nat) (v : Var) (h : i ≠ j) :
    (w.setVar i v).var? j = w.var? j := by
  simp [setVar, var?]
  cases j <;> cases i <;> simp_all

/-! ## The data-race requirement of [util.smartptr.shared.general]/5 -/

/-- `w'` is reached from `w` touching only the smart pointer objects with
indices in `idxs` (and, inside the objects they refer to, only the `weak-this`
`weak_ptr` objects of [util.smartptr.shared.const]/1): no object's own state
is accessed or modified. -/
def Touches (w w' : World) (idxs : List Nat) : Prop :=
  (∀ a, (w.obj a).payload = (w'.obj a).payload) ∧ ∀ i, i ∉ idxs → w'.var? i = w.var? i

theorem obj_setVar (w : World) (i : Nat) (v : Var) (a : Addr) : (w.setVar i v).obj a = w.obj a := rfl

theorem setWeakThis_payload (w : World) (a : Addr) (p : Ptr) (b : Addr) :
    ((w.setWeakThis a p).obj b).payload = (w.obj b).payload := by
  simp only [setWeakThis, obj]
  induction w.objs with
  | nil => rfl
  | @cons head l ih =>
    obtain ⟨a', o⟩ := head
    simp only [List.map_cons]
    split
    · simp only [List.lookup_cons]
      split
      · rfl
      · exact ih
    · rename_i h
      simp only [List.lookup_cons]
      split
      · rfl
      · exact ih

theorem setWeakThis_var (w : World) (a : Addr) (p : Ptr) (i : Nat) :
    (w.setWeakThis a p).var? i = w.var? i := rfl

theorem touches_setWeakThis (w : World) (a : Addr) (p : Ptr) :
    Touches w (w.setWeakThis a p) [] := ⟨fun b => (setWeakThis_payload w a p b).symm, fun _ _ => rfl⟩

theorem setWeakThis_vars (w : World) (a : Addr) (p : Ptr) : (w.setWeakThis a p).vars = w.vars := rfl

/-- The stored `weak-this` of the object at `a` after the assignment. -/
theorem setWeakThis_obj_self (w : World) (a : Addr) (p : Ptr) (h : a ∈ w.objs.map Prod.fst) :
    (w.setWeakThis a p).obj a = { (w.obj a) with weakThis := p } := by
  simp only [setWeakThis, obj]
  revert h
  induction w.objs with
  | nil => intro h; cases h
  | @cons head l ih =>
    obtain ⟨a', o⟩ := head
    simp only [List.map_cons]
    intro h
    simp only [List.lookup_cons]
    split
    · rename_i h1
      simp [h1, eq_comm]
    · rename_i h1
      rcases List.mem_cons.mp h with h | h
      · exact absurd h (fun e => h1 e.symm)
      · have hb : (a == a') = false := by simpa using fun e => h1 e.symm
        simp only [List.lookup_cons, hb, ih h]

theorem touches_setVar (w : World) (i : Nat) (v : Var) (idxs : List Nat) (h : i ∈ idxs) :
    Touches w (w.setVar i v) idxs :=
  ⟨fun a => congrArg Obj.payload (obj_setVar w i v a),
    fun j hj => var?_setVar_ne w i j v (fun e => hj (e ▸ h))⟩

theorem touches_of_vars_objs {w w' : World} (h1 : w'.vars = w.vars) (h2 : w'.objs = w.objs) :
    Touches w w' [] := by
  refine ⟨fun a => ?_, fun i _ => ?_⟩
  · simp only [obj]; rw [← h2]
  · simp only [var?]; rw [← h1]

theorem touches_trans {u v w : World} (idxs₁ idxs₂ : List Nat) (h₁ : Touches u v idxs₁)
    (h₂ : Touches v w idxs₂) : Touches u w (idxs₁ ++ idxs₂) :=
  ⟨fun a => h₁.1 a ▸ h₂.1 a, fun i hi => h₂.2 i (fun e => hi (List.mem_append.mpr (Or.inr e))) ▸ h₁.2 i (fun e => hi (List.mem_append.mpr (Or.inl e)))⟩

theorem touches_addCtrl (w : World) (c : Ctrl) : Touches w (w.addCtrl c).1 [] :=
  touches_of_vars_objs rfl rfl

theorem touches_retire (w : World) (g : Nat) : Touches w (w.retire g) [] := by
  unfold retire
  split <;> exact touches_of_vars_objs rfl rfl

theorem touches_eraseCtrl (w : World) (g : Nat) : Touches w (w.eraseCtrl g) [] :=
  touches_of_vars_objs rfl rfl

theorem touches_release (w : World) (g : Nat) : Touches w (w.release g).1 [] := by
  unfold release
  split
  · split
    · split
      · split
        · exact touches_eraseCtrl w g
        · exact touches_of_vars_objs rfl rfl
      · split
        · exact touches_trans [] [] (touches_eraseCtrl w g) (touches_retire _ g)
        · exact touches_retire w g
    · exact touches_of_vars_objs rfl rfl
  · exact touches_of_vars_objs rfl rfl

theorem touches_releaseOpt (w : World) (g : Option Nat) : Touches w (w.releaseOpt g).1 [] := by
  cases g with
  | none => exact touches_of_vars_objs rfl rfl
  | some g => exact touches_release w g

/-! ## Well-formedness -/

/-- Every non-empty smart pointer object refers to an existing ownership
group. -/
def WF (w : World) : Prop :=
  ∀ v ∈ w.vars, ∀ k ∈ v.ptr.ctrl, k ∈ w.ctrls.map Prod.fst

theorem le_foldr_max : ∀ {l : List Nat} {x}, x ∈ l → x ≤ l.foldr max 0 := by
  intro l
  induction l with
  | nil => intro x h; cases h
  | cons a l ih =>
    intro x h
    simp only [List.foldr_cons]
    cases List.mem_cons.mp h with
    | inl e => rw [← e]; exact Nat.le_max_left _ _
    | inr e => exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem countP_eq_zero_of_all {α : Type} (p : α → Bool) : ∀ {l : List α}, (∀ v ∈ l, p v = false) → l.countP p = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp [h a (by simp), ih (fun v hv => h v (by simp [hv]))]


theorem fresh_not_mem (w : World) : w.fresh ∉ w.ctrls.map Prod.fst := by
  intro h
  have := le_foldr_max h
  have hf : w.fresh = (w.ctrls.map Prod.fst).foldr max 0 + 1 := rfl
  rw [hf] at this
  omega

theorem not_mem_of_fresh_lt {w : World} {g : Nat} (h : w.fresh ≤ g) : g ∉ w.ctrls.map Prod.fst := by
  intro hm
  have := le_foldr_max hm
  have hf : w.fresh = (w.ctrls.map Prod.fst).foldr max 0 + 1 := rfl
  rw [hf] at h
  omega

theorem ownsGroup_false_of_not_mem {w : World} {g : Nat} {v : Var} (hwf : WF w) (hv : v ∈ w.vars)
    (h : g ∉ w.ctrls.map Prod.fst) : v.ownsGroup g = false ∧ v.watchesGroup g = false := by
  have key : ∀ (v : Var), v ∈ w.vars → ∀ k, (v.ptr.ctrl = some k) → k ∈ w.ctrls.map Prod.fst := by
    intro v' hv' k hk
    exact hwf v' hv' k (by rw [hk]; simp)
  cases v with
  | shared p =>
    simp only [Var.ownsGroup, Var.watchesGroup]
    cases hq : p.ctrl with
    | none => exact ⟨by simp, trivial⟩
    | some k =>
      refine ⟨?_, trivial⟩
      by_cases hkg : k = g
      · exact absurd (key _ hv k hq) (hkg ▸ h)
      · simp [hkg]
  | weak p =>
    simp only [Var.ownsGroup, Var.watchesGroup]
    cases hq : p.ctrl with
    | none => exact ⟨trivial, by simp⟩
    | some k =>
      refine ⟨trivial, ?_⟩
      by_cases hkg : k = g
      · exact absurd (key _ hv k hq) (hkg ▸ h)
      · simp [hkg]

/-- [util.smartptr.shared.obs]/11: the owner count of a group that does not
exist is zero (in a well-formed world). -/
theorem sharedOwners_not_mem (w : World) (g : Nat) (h : g ∉ w.ctrls.map Prod.fst) (hwf : WF w) :
    w.sharedOwners g = 0 ∧ w.weakOwners g = 0 :=
  ⟨countP_eq_zero_of_all _ (fun _v hv => (ownsGroup_false_of_not_mem hwf hv h).1),
    countP_eq_zero_of_all _ (fun _v hv => (ownsGroup_false_of_not_mem hwf hv h).2)⟩

/-- A fresh group has no owners. -/
theorem sharedOwners_fresh_add (w : World) (_c : Ctrl) (g : Nat) (h : w.fresh ≤ g) (hwf : WF w) :
    w.sharedOwners g = 0 ∧ w.weakOwners g = 0 :=
  sharedOwners_not_mem w g (not_mem_of_fresh_lt h) hwf

theorem WF_setVar (w : World) (i : Nat) (v : Var) (hwf : WF w)
    (hv : ∀ k, k ∈ v.ptr.ctrl → k ∈ w.ctrls.map Prod.fst) : WF (w.setVar i v) := by
  intro v' hv' k hk'
  rcases mem_set_iff' hv' with h | h
  · exact hwf v' h k hk'
  · subst h
    exact hv k hk'

theorem WF_addCtrl (w : World) (c : Ctrl) (hwf : WF w) : WF (w.addCtrl c).1 := by
  intro v hv' k hk'
  simp only [addCtrl]
  exact List.mem_cons_of_mem _ (hwf v hv' k hk')

/-! ## When release actions run -/

/-- Releasing a group never touches the objects referred to
([util.smartptr.shared.general]/5). -/
theorem eraseCtrl_objs (w : World) (g : Nat) : (w.eraseCtrl g).objs = w.objs := rfl

theorem retire_objs (w : World) (g : Nat) : (w.retire g).objs = w.objs := by
  unfold retire
  split
  · rfl
  · rfl

theorem ctrl?_setVar (w : World) (i : Nat) (v : Var) (g : Nat) : (w.setVar i v).ctrl? g = w.ctrl? g := rfl

theorem vars_retire (w : World) (g : Nat) : (w.retire g).vars = w.vars := by
  unfold retire
  split <;> rfl

theorem vars_eraseCtrl (w : World) (g : Nat) : (w.eraseCtrl g).vars = w.vars := rfl

theorem lookup_filter_ne {α : Type} [BEq α] [LawfulBEq α] {β : Type} {l : List (α × β)} {a b : α} (h : a ≠ b) :
    List.lookup a (l.filter fun x => x.1 != b) = List.lookup a l := by

  induction l with
  | nil => rfl
  | cons p l ih =>
      obtain ⟨k, y⟩ := p
      by_cases hk : k = b
      · subst hk
        simp only [List.filter_cons]
        rw [show (k != k) = false from by simp]
        simp only [List.lookup_cons]
        simp only [Bool.false_eq_true, reduceIte]
        rw [show (a == k) = false from by simp [h]]
        exact ih
      · simp only [List.filter_cons]
        rw [show (k != b) = true from by simp_all]
        simp only [reduceIte, List.lookup_cons]
        by_cases hak : a = k
        · subst hak; simp
        · simp only [show (a == k) = false from by simp [hak]]
          exact ih

theorem ctrl?_retire_ne (w : World) (g g' : Nat) (h : g' ≠ g) : (w.retire g).ctrl? g' = w.ctrl? g' := by
  unfold retire
  split
  · show List.lookup g' ((g, _) :: List.filter _ w.ctrls) = List.lookup g' w.ctrls
    rw [List.lookup_cons, show (g' == g) = false from by simp [h]]
    simp only
    exact lookup_filter_ne h
  · rfl

theorem ctrl?_eraseCtrl_ne (w : World) (g g' : Nat) (h : g' ≠ g) : (w.eraseCtrl g).ctrl? g' = w.ctrl? g' :=
  lookup_filter_ne h

theorem ctrl?_addCtrl_ne (w : World) (c : Ctrl) (g : Nat) (h : g ≠ w.fresh) :
    (w.addCtrl c).1.ctrl? g = w.ctrl? g := by
  simp only [addCtrl, ctrl?, List.lookup_cons]
  rw [show (g == w.fresh) = false from by simp [h]]

theorem ctrl?_addCtrl_self (w : World) (c : Ctrl) : (w.addCtrl c).1.ctrl? w.fresh = some c := by
  simp [addCtrl, ctrl?]

/-- The release actions of a group run exactly once, when its last owner
releases it ([util.smartptr.shared.dest]/1). -/
theorem release_events (w : World) (g : Nat) (c : Ctrl) (h0 : w.sharedOwners g = 0)
    (hc : w.ctrl? g = some c) (hr : c.released = false) :
    w.release g = ((if w.weakOwners g = 0 then w.eraseCtrl g else w).retire g, c.release) := by
  simp [release, h0, hc, hr]

theorem release_objs (w : World) (g : Nat) : (w.release g).1.objs = w.objs := by
  unfold release
  split
  · split
    · split
      · split
        · rw [eraseCtrl_objs]
        · rfl
      · split
        · rw [retire_objs, eraseCtrl_objs]
        · rw [retire_objs]
    · rfl
  · rfl

theorem releaseOpt_objs (w : World) (g : Option Nat) : (w.releaseOpt g).1.objs = w.objs := by
  cases g with
  | none => rfl
  | some g => exact release_objs w g

theorem release_no_owners (w : World) (g : Nat) (h : 0 < w.sharedOwners g) : w.release g = (w, []) := by
  unfold release
  simp only [ite_eq_right (Nat.ne_of_gt h)]

/-- An address not yet occupied by any object. -/
def freshAddr (w : World) : Addr := (w.objs.map Prod.fst).foldr max 0 + 1

/-- Store a newly constructed object ([util.smartptr.shared.create]/2). -/
def addObj (w : World) (o : Obj) : World × Addr := ({ w with objs := (w.freshAddr, o) :: w.objs }, w.freshAddr)

/-- Store an object at a given (unused) address; used for the elements of an
array created by `make_shared<T[]>(N)` ([util.smartptr.shared.create]/12). -/
def addObjAt (w : World) (a : Addr) (o : Obj) : World := { w with objs := (a, o) :: w.objs }

theorem var?_addObjAt (w : World) (a : Addr) (o : Obj) (i : Nat) : (w.addObjAt a o).var? i = w.var? i := rfl

theorem obj_addObjAt_self (w : World) (a : Addr) (o : Obj) : (w.addObjAt a o).obj a = o := by
  simp [addObjAt, obj]

theorem obj_addObjAt_ne (w : World) (a : Addr) (o : Obj) (b : Addr) (h : b ≠ a) :
    (w.addObjAt a o).obj b = w.obj b := by
  simp only [addObjAt, obj, List.lookup_cons, show (b == a) = false from by simp [h]]

/-- Store the elements of an array at consecutive addresses `a`, `a + 1`, ...
([util.smartptr.shared.create]/12, /15). -/
def addObjs : List Obj → Addr → World → World
  | [], _, w => w
  | o :: l, a, w => addObjs l (a + 1) (w.addObjAt a o)

theorem vars_addObjs (l : List Obj) (a : Addr) (w : World) : (addObjs l a w).vars = w.vars := by
  induction l generalizing a w with
  | nil => rfl
  | cons o l ih => simp only [addObjs, ih]; rfl

theorem var?_addObjs (l : List Obj) (a : Addr) (w : World) (i : Nat) : (addObjs l a w).var? i = w.var? i := by
  simp only [var?, vars_addObjs]

theorem sharedOwners_addObjs (l : List Obj) (a : Addr) (w : World) (g : Nat) :
    (addObjs l a w).sharedOwners g = w.sharedOwners g := by
  simp only [sharedOwners, vars_addObjs]

/-- An address outside the range of the array is unaffected. -/
theorem obj_addObjs_ne (l : List Obj) (a : Addr) (w : World) (b : Addr)
    (h : ∀ k, k < l.length → b ≠ a + k) : (addObjs l a w).obj b = w.obj b := by
  induction l generalizing a w with
  | nil => rfl
  | cons o l ih =>
      simp only [addObjs, List.length_cons] at h ⊢
      by_cases h0 : b = a
      · exact absurd h0 (h 0 (by simp))
      · rw [ih (a + 1) _ (fun k hk => by
          intro hcon
          refine h (k + 1) (by omega) ?_
          rw [show b = a + 1 + k from hcon, Nat.add_assoc, Nat.add_comm 1 k])]
        exact obj_addObjAt_ne _ _ _ _ h0

/-- The `j`-th element is stored at address `a + j`. -/
theorem obj_addObjs_eq (l : List Obj) (a : Addr) (w : World) (j : Nat) :
    j < l.length → (addObjs l a w).obj (a + j) = l[j]! := by
  induction l generalizing a w j with
  | nil => intro h; simp at h
  | cons o l ih =>
      intro h
      simp only [addObjs, List.length_cons] at h ⊢
      cases j with
      | zero =>
          rw [show a + 0 = a from rfl]
          rw [obj_addObjs_ne l (a + 1) _ a (fun k hk => by
            intro hc
            rw [Nat.add_assoc, Nat.add_comm 1 k] at hc
            exact absurd (congrArg (fun x => x - a) hc) (by simp))]
          exact obj_addObjAt_self _ _ _
      | succ j =>
          rw [show a + (j + 1) = a + 1 + j from by rw [Nat.add_comm j 1, ← Nat.add_assoc],
            ih (a + 1) _ _ (by omega)]
          rfl

theorem freshAddr_ne_zero (w : World) : w.freshAddr ≠ 0 := by
  simp [freshAddr]

theorem freshAddr_not_mem (w : World) : w.freshAddr ∉ w.objs.map Prod.fst := by
  intro h
  have := le_foldr_max h
  have hf : w.freshAddr = (w.objs.map Prod.fst).foldr max 0 + 1 := rfl
  rw [hf] at this
  omega

theorem obj_addObj_self (w : World) (o : Obj) : (w.addObj o).1.obj (w.addObj o).2 = o := by
  simp [addObj, obj]

theorem obj_addObj_ne (w : World) (o : Obj) (a : Addr) (h : a ≠ w.freshAddr) : (w.addObj o).1.obj a = w.obj a := by
  simp only [addObj, obj]
  simp only [List.lookup_cons]
  rw [show (a == w.freshAddr) = false from by simpa using h]

theorem var?_addObj (w : World) (o : Obj) (i : Nat) : (w.addObj o).1.var? i = w.var? i := rfl

theorem sharedOwners_addObj (w : World) (o : Obj) (g : Nat) : (w.addObj o).1.sharedOwners g = w.sharedOwners g := rfl

/-- Append a smart pointer object (e.g. the result of `weak_ptr::lock()`,
which is a fresh `shared_ptr` not stored in any existing object). -/
def pushVar (w : World) (v : Var) : World := { w with vars := w.vars ++ [v] }

theorem mem_of_ctrl? {w : World} {g : Nat} {c : Ctrl} (h : w.ctrl? g = some c) : g ∈ w.ctrls.map Prod.fst := by
  obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (g, c) ∈ w.ctrls := by rw [e]; simp
  exact List.mem_map_of_mem hm

theorem pushVar_shared (w : World) (v : Var) (g : Nat) (h : v.ownsGroup g = false) :
    (w.pushVar v).sharedOwners g = w.sharedOwners g := by
  simp only [sharedOwners, pushVar, List.countP_append, List.countP_singleton, h]
  simp

theorem pushVar_weak (w : World) (v : Var) (g : Nat) (h : v.watchesGroup g = false) :
    (w.pushVar v).weakOwners g = w.weakOwners g := by
  simp only [weakOwners, pushVar, List.countP_append, List.countP_singleton, h]
  simp

theorem ownsGroup_shared_self (a g : Nat) : (Var.shared ⟨a, some g⟩).ownsGroup g = true := by
  simp [Var.ownsGroup]

theorem ownsGroup_shared_ne (a g g' : Nat) (h : g' ≠ g) : (Var.shared ⟨a, some g⟩).ownsGroup g' = false := by
  simp [Var.ownsGroup]
  exact h.symm

theorem ownsGroup_shared_empty (g : Nat) : (Var.shared {}).ownsGroup g = false := by
  simp [Var.ownsGroup]

theorem any_some_ownsGroup {v : Var} {g : Nat} : (some v).any (fun x => x.ownsGroup g) = v.ownsGroup g :=
  Option.any_some


theorem WF_pushVar_empty (w : World) (hwf : WF w) : WF (w.pushVar (.shared {})) := by
  intro v hv
  rw [show (w.pushVar (.shared {})).vars = w.vars ++ [Var.shared {}] from rfl] at hv
  rcases List.mem_append.mp hv with h | h
  · exact hwf v h
  · simp only [List.mem_singleton] at h
    subst h
    intro k hk
    cases hk

theorem var?_pushVar_ne (w : World) (v : Var) (j : Nat) (h : j ≠ w.vars.length) :
    (w.pushVar v).var? j = w.var? j := by
  simp only [pushVar, var?, List.getElem?_append]
  by_cases hj : j < w.vars.length
  · simp only [hj, reduceIte]
  · simp only [hj, reduceIte, List.getElem?_singleton,
      show j - w.vars.length ≠ 0 from by omega]
    exact (List.getElem?_eq_none (by simpa using hj)).symm

theorem var?_pushVar (w : World) (v : Var) : (w.pushVar v).var? w.vars.length = some v := by
  simp only [pushVar, var?, List.getElem?_concat_length]

theorem sharedOwners_pushVar (w : World) (v : Var) (g : Nat) :
    (w.pushVar v).sharedOwners g = w.sharedOwners g + (if v.ownsGroup g then 1 else 0) := by
  simp only [sharedOwners, pushVar, List.countP_append, List.countP_cons, List.countP_nil]
  cases v.ownsGroup g with
  | true => simp
  | false => simp
end World
end CppStd.Memory.Part03
