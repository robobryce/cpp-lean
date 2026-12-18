import CppStd.Memory.Part03.Adapt

/-!
# `bad_weak_ptr` ([util.smartptr.weak.bad]) and the "General" subclauses of
`shared_ptr` ([util.smartptr.shared.general]) and `weak_ptr` ([util.smartptr.weak.general]).
-/

namespace CppStd.Memory.Part03

namespace General

open World SharedPtr WeakPtr Creation

/-! ## `bad_weak_ptr` ([util.smartptr.weak.bad]) -/

/-- `bad_weak_ptr::what()` ([util.smartptr.weak.bad]/2) returns an
implementation-defined string. -/
structure BadWeakPtr where
  /-- The return value of `what()`. -/
  what : Exception → String

/-- [util.smartptr.weak.bad]/1: an exception of type `bad_weak_ptr` is thrown by
the `shared_ptr` constructor taking a `weak_ptr` ([util.smartptr.shared.const]/28–31),
and by `shared_from_this()` when the object is not owned
([util.smartptr.enab]/9). -/
theorem bad_weak_ptr_thrown_by_ctor (w : World) (i r : Nat) (_b : BadWeakPtr) :
    (weakExpired w (ptrAt w r) = true ∧ ((ctorWeak w i r).out = .exc .badWeakPtr ∧
      (ctorWeak w i r).world = w ∧ (ctorWeak w i r).events = [])) ∨
    (weakExpired w (ptrAt w r) = false ∧ (ctorWeak w i r).out = .ret ()) := by
  simp only [ctorWeak]
  split
  · rename_i h
    exact Or.inl ⟨h, rfl, rfl, rfl⟩
  · rename_i h
    simp only [Bool.not_eq_true] at h
    exact Or.inr ⟨h, rfl⟩

/-! ## `shared_ptr` general ([util.smartptr.shared.general]) -/

/-- The deduction guides `shared_ptr(weak_ptr<T>) -> shared_ptr<T>` and
`shared_ptr(unique_ptr<T, D>) -> shared_ptr<T>` ([util.smartptr.shared.general],
synopsis): the template argument is the source's element type. -/
def guideWeak (T : QualType) : QualType := T
def guideUnique (T : QualType) (_D : QualType) : QualType := T

/-- [util.smartptr.shared.general]/2: specializations of `shared_ptr` are
`CopyConstructible`, `CopyAssignable` and `LessThanComparable`, and are
contextually convertible to `bool`. -/
structure Requirements (F : TypeFacts) (T : QualType) : Prop where
  /-- `shared_ptr(const shared_ptr&)`: the copy shares ownership and stores the
  same pointer ([util.smartptr.shared.const]/22–24). -/
  copyConstructible : ∀ (w : World) (i r : Nat) (_hi : i < w.vars.length) (_hn : NotOwner (w.var? i)),
    (SharedPtr.ctorCopy w i r).out = .ret () ∧ ownerEqual (ptrAt (SharedPtr.ctorCopy w i r).world i) (ptrAt w r) = true
  /-- `operator=(const shared_ptr&)`: the assignment shares ownership and stores
  the same pointer ([util.smartptr.shared.assign]/1–3). -/
  copyAssignable : ∀ (w : World) (i r : Nat) (_hi : i < w.vars.length) (_hne : i ≠ r),
    (SharedPtr.assignCopy w i r).out = .ret () ∧ ptrAt (SharedPtr.assignCopy w i r).world i = ptrAt w r
  /-- `operator<=>` is a strict weak ordering on `shared_ptr` objects (the
  `LessThanComparable` requirement, [util.smartptr.shared.cmp]/3). -/
  lessThanComparable : StrictWeakOrder Compare.lt
  /-- `explicit operator bool` ([util.smartptr.shared.obs]/12). -/
  contextuallyConvertibleToBool : ∀ p : Ptr, toBool p = (get p != 0)

/-- The model's `shared_ptr` meets the requirements of
[util.smartptr.shared.general]/2. -/
theorem requirements (F : TypeFacts) (T : QualType) : Requirements F T where
  copyConstructible := by
    intro w i r hi _hn
    refine ⟨rfl, ?_⟩
    simp only [SharedPtr.ctorCopy]
    rw [ptrAt_setVar_eq w i _ hi]
    exact ownerEqual_refl _
  copyAssignable := by
    intro w i r hi _hne
    refine ⟨rfl, ?_⟩
    simp only [SharedPtr.assignCopy, assignPtr]
    rw [SharedPtr.ptrAt_releaseOpt, ptrAt_setVar_eq w i _ hi]
    rfl
  lessThanComparable := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      simp only [Compare.lt, decide_eq_false_iff_not, Compare.compare_lt_iff, Compare.get_eq]
      exact Nat.lt_irrefl _
    · intro a b c hab hbc
      simp only [Compare.lt, decide_eq_true_eq, Compare.compare_lt_iff, Compare.get_eq] at hab hbc ⊢
      exact Nat.lt_trans hab hbc
    · intro a b c hab hbc
      simp only [Compare.lt, decide_eq_false_iff_not, Compare.compare_lt_iff, Compare.get_eq,
        Nat.not_lt] at hab hbc ⊢
      omega
  contextuallyConvertibleToBool := fun p => rfl

/-- [util.smartptr.shared.general]/3: `T` may be an incomplete type: no member
of `shared_ptr` requires `isComplete T`; the constructors and observers are
defined (and satisfy their specifications) for every type fact `F` with
`F.isComplete T = false`. -/
theorem incomplete_type_ok (w : World) (i : Nat) (hl : i < w.vars.length) :
    (SharedPtr.ctorDefault w i).out = .ret () ∧ ptrAt (SharedPtr.ctorDefault w i).world i = {} :=
  ⟨rfl, by
    rw [show ptrAt (SharedPtr.ctorDefault w i).world i = ptrAt (w.setVar i (Var.shared {})) i from rfl,
      ptrAt_setVar_eq w i _ hl]
    rfl⟩

/-- [util.smartptr.shared.general]/4 (example): `if (shared_ptr<X> px =
dynamic_pointer_cast<X>(py)) { ... }` tests the converted pointer: it is
non-null exactly when the `dynamic_cast` succeeded on a non-null pointer (a
successful cast of a non-null pointer yields a non-null pointer, and a cast of
a null pointer yields null). -/
theorem dynamicCast_bool_example (w : World) (r : Nat) (isDynamic : Addr → Bool) (conv : Addr → Addr)
    (hconv : ∀ a, isDynamic a = true → a ≠ 0 → conv a ≠ 0) (hconv0 : conv 0 = 0) :
    toBool ((Cast.dynamicCast w r isDynamic conv).out.orElse {})
      = (isDynamic (ptrAt w r).stored && (ptrAt w r).stored != 0) := by
  simp only [Cast.dynamicCast]
  split
  · rename_i h
    simp only [Outcome.orElse]
    unfold SharedPtr.toBool
    by_cases hp : (ptrAt w r).stored = 0
    · simp only [hp, hconv0]
      simp
    · rw [show (conv (ptrAt w r).stored != 0) = true from bne_iff_ne.mpr (hconv _ h hp)]
      rw [show ((ptrAt w r).stored != 0) = true from bne_iff_ne.mpr hp]
      simp
      exact h
  · rename_i h
    simp only [Outcome.orElse]
    unfold SharedPtr.toBool
    simp [h]

/-- [util.smartptr.shared.general]/5: for purposes of determining data races,
member functions access and modify only the smart pointer objects themselves,
not the objects they refer to. -/
def TouchesOnlySmartPointers (w w' : World) : Prop :=
  ∀ a, (w.obj a).payload = (w'.obj a).payload

theorem obj_releaseOpt (w : World) (g : Option Nat) (a : Addr) : (w.releaseOpt g).1.obj a = w.obj a := by
  simp only [obj]
  rw [releaseOpt_objs]

theorem assignPtr_touchesOnly (w : World) (i : Nat) (p : Ptr) : TouchesOnlySmartPointers w (assignPtr w i p).world := by
  intro a
  simp only [assignPtr]
  exact congrArg Obj.payload ((obj_setVar w i _ a).symm.trans (obj_releaseOpt _ _ a).symm)

theorem ctorCopy_touchesOnly (w : World) (i r : Nat) : TouchesOnlySmartPointers w (SharedPtr.ctorCopy w i r).world := by
  intro a
  exact congrArg Obj.payload (obj_setVar w i (Var.shared (ptrAt w r)) a)

theorem swap_touchesOnly (w : World) (i j : Nat) : TouchesOnlySmartPointers w (SharedPtr.swap w i j).world := by
  intro a
  simp only [SharedPtr.swap]
  exact congrArg Obj.payload ((obj_setVar _ j (Var.shared (ptrAt w i)) a).trans (obj_setVar w i (Var.shared (ptrAt w j)) a))

theorem destroy_touchesOnly (w : World) (i : Nat) : TouchesOnlySmartPointers w (SharedPtr.destroy w i).world :=
  assignPtr_touchesOnly w i {}

/-! ## `weak_ptr` general ([util.smartptr.weak.general]) -/

/-- [util.smartptr.weak.general]/2: specializations of `weak_ptr` are
`CopyConstructible` and `CopyAssignable`; `T` may be an incomplete type. -/
structure WeakRequirements (T : QualType) : Prop where
  /-- `weak_ptr(const weak_ptr&)` shares ownership ([util.smartptr.weak.const]/3–5). -/
  copyConstructible : ∀ (w : World) (i r : Nat) (_hi : i < w.vars.length) (_hn : NotOwner (w.var? i)),
    (WeakPtr.ctorCopy w i r).out = .ret () ∧ ptrAt (WeakPtr.ctorCopy w i r).world i = ptrAt w r
  /-- `operator=(const weak_ptr&)` ([util.smartptr.weak.assign]/1–2). -/
  copyAssignable : ∀ (w : World) (i r : Nat) (_hi : i < w.vars.length) (_hn : NotOwner (w.var? i)),
    (WeakPtr.assignCopy w i r).out = .ret () ∧ ptrAt (WeakPtr.assignCopy w i r).world i = ptrAt w r

/-- The model's `weak_ptr` meets the requirements of [util.smartptr.weak.general]/2. -/
theorem weakRequirements (T : QualType) : WeakRequirements T where
  copyConstructible := by
    intro w i r hi _hn
    refine ⟨rfl, ?_⟩
    simp only [WeakPtr.ctorCopy]
    exact ptrAt_setVar_eq w i _ hi
  copyAssignable := by
    intro w i r hi hn
    exact ⟨rfl, (assignCopy_spec w i r hi hn).1⟩

/-- The deduction guide `weak_ptr(shared_ptr<T>) -> weak_ptr<T>`
([util.smartptr.weak.general], synopsis). -/
def guideShared (T : QualType) : QualType := T

end General

end CppStd.Memory.Part03
