import CppStd.Memory.Part03.Model

/-!
# Ownership-based ordering, hashing and equality
([util.smartptr.shared.obs], [util.smartptr.weak.obs], [util.smartptr.ownerless],
[util.smartptr.owner.hash], [util.smartptr.owner.equal])
-/

namespace CppStd.Memory.Part03

/-- The ownership of a smart pointer object: the group it belongs to, or
`none` when it is empty. Two objects *share ownership or are both empty*
exactly when their `Owner`s are equal. -/
abbrev Owner : Type := Option Nat

/-- `x.owner_equal(y)` ([util.smartptr.shared.obs]/17, [util.smartptr.weak.obs]/6):
`true` iff `x` and `y` share ownership or are both empty. -/
def ownerEqual (x y : Ptr) : Bool := x.ctrl == y.ctrl

/-- The ownership of `x`, for the order and hash below. -/
def Ptr.owner (x : Ptr) : Owner := x.ctrl

theorem ownerEqual_iff (x y : Ptr) : ownerEqual x y = true ↔ x.ctrl = y.ctrl := by
  simp [ownerEqual]

/-- `owner_equal` is an equivalence relation ([util.smartptr.shared.obs]/18,
[util.smartptr.weak.obs]/7). -/
theorem ownerEqual_refl (x : Ptr) : ownerEqual x x = true := by simp [ownerEqual]

theorem ownerEqual_symm (x y : Ptr) : ownerEqual x y = true → ownerEqual y x = true := by
  simp only [ownerEqual_iff]; exact fun h => h.symm

theorem ownerEqual_trans (x y z : Ptr) : ownerEqual x y = true → ownerEqual y z = true → ownerEqual x z = true := by
  simp only [ownerEqual_iff]
  exact fun h₁ h₂ => h₁.trans h₂

/-! ## Strict weak orderings ([alg.sorting]) -/

/-- A strict weak ordering as defined in [alg.sorting]: `lt` is irreflexive
and transitive, and incomparability (neither `lt a b` nor `lt b a`) is
transitive, so that it is an equivalence relation. -/
structure StrictWeakOrder {α : Type} (lt : α → α → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true
  incompTrans : ∀ {a b c}, lt a b = false ∧ lt b a = false → lt b c = false ∧ lt c b = false →
    lt a c = false ∧ lt c a = false

/-- The implementation's `owner_before` ([util.smartptr.shared.obs]/14,
[util.smartptr.weak.obs]/4): an unspecified value satisfying the two bullets. -/
structure OwnerOrder where
  /-- `x.owner_before(y)` -/
  before : Owner → Owner → Bool
  /-- Bullet 1: `owner_before` defines a strict weak ordering. -/
  swo : StrictWeakOrder before
  /-- Bullet 2: `!x.owner_before(y) && !y.owner_before(x)` is `true` iff
  `x.owner_equal(y)` is `true`. -/
  incomp_iff : ∀ a b, (before a b = false ∧ before b a = false) ↔ a = b

namespace OwnerOrder

/-- `x.owner_before(y)` of a smart pointer object. -/
def ownerBefore (O : OwnerOrder) (x y : Ptr) : Bool := O.before x.ctrl y.ctrl

/-- [util.smartptr.shared.obs]/14 bullet 1, for the member functions. -/
theorem ownerBefore_swo (O : OwnerOrder) : StrictWeakOrder O.ownerBefore :=
  ⟨fun a => O.swo.irrefl a.owner, fun h₁ h₂ => O.swo.trans h₁ h₂, fun h₁ h₂ => O.swo.incompTrans h₁ h₂⟩

/-- [util.smartptr.shared.obs]/14 bullet 2: `!owner_before(b) && !b.owner_before(*this)`
is `true` iff `owner_equal(b)` is `true`. -/
theorem ownerBefore_incomp_iff (O : OwnerOrder) (a b : Ptr) :
    (O.ownerBefore a b = false ∧ O.ownerBefore b a = false) ↔ ownerEqual a b = true := by
  rw [ownerEqual_iff]
  exact O.incomp_iff a.ctrl b.ctrl

end OwnerOrder

/-! ### A canonical implementation -/

/-- Rank of an ownership: empty pointers order before every group, groups are
ordered by identifier. -/
def Owner.rank : Owner → Nat
  | none => 0
  | some g => g + 1

theorem Owner.rank_inj {a b : Owner} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp [rank] at h ⊢
  omega

theorem Owner.rank_eq {a b : Owner} (h₁ : ¬ a.rank < b.rank) (h₂ : ¬ b.rank < a.rank) : a = b :=
  Owner.rank_inj (Nat.le_antisymm (Nat.le_of_not_gt h₂) (Nat.le_of_not_gt h₁))

/-- `x.owner_before(y)` comparing ranks: an unspecified value meeting both
bullets. -/
def Owner.rankBefore (a b : Owner) : Bool := a.rank < b.rank

theorem rankBefore_strictWeakOrder : StrictWeakOrder Owner.rankBefore := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp [Owner.rankBefore]
  · intro a b c h₁ h₂
    have h₁' : a.rank < b.rank := by simpa [Owner.rankBefore] using h₁
    have h₂' : b.rank < c.rank := by simpa [Owner.rankBefore] using h₂
    simpa [Owner.rankBefore] using Nat.lt_trans h₁' h₂'
  · intro a b c h₁ h₂
    rcases h₁ with ⟨h₁, h₁'⟩
    rcases h₂ with ⟨h₂, h₂'⟩
    have ha : ¬ a.rank < b.rank := by simpa [Owner.rankBefore] using h₁
    have hb : ¬ b.rank < a.rank := by simpa [Owner.rankBefore] using h₁'
    have hc : ¬ b.rank < c.rank := by simpa [Owner.rankBefore] using h₂
    have hd : ¬ c.rank < b.rank := by simpa [Owner.rankBefore] using h₂'
    constructor
    · simpa [Owner.rankBefore] using (show ¬ a.rank < c.rank by omega)
    · simpa [Owner.rankBefore] using (show ¬ c.rank < a.rank by omega)

theorem rankBefore_incomp_iff (a b : Owner) :
    (Owner.rankBefore a b = false ∧ Owner.rankBefore b a = false) ↔ a = b := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' : ¬ a.rank < b.rank := by simpa [Owner.rankBefore] using h₁
    have h₂' : ¬ b.rank < a.rank := by simpa [Owner.rankBefore] using h₂
    exact Owner.rank_eq h₁' h₂'
  · rintro rfl
    exact ⟨by simp [Owner.rankBefore], by simp [Owner.rankBefore]⟩

/-- The ordering by rank is a permitted implementation of `owner_before`. -/
def Owner.rankOrder : OwnerOrder where
  before := Owner.rankBefore
  swo := rankBefore_strictWeakOrder
  incomp_iff := rankBefore_incomp_iff

/-! ## Hashing -/

/-- The implementation's `owner_hash` ([util.smartptr.shared.obs]/15,
[util.smartptr.weak.obs]/5): an unspecified value that agrees on objects that
are `owner_equal`. -/
structure OwnerHash where
  /-- `x.owner_hash()` -/
  hash : Owner → Nat
  /-- For any `x` with `y.owner_equal(x)`, `y.owner_hash() == x.owner_hash()`. -/
  congr : ∀ a b, a = b → hash a = hash b

/-- The identity of ranks is a permitted implementation of `owner_hash`. -/
def Owner.rankHash : OwnerHash where
  hash := Owner.rank
  congr := fun _a _b h => h ▸ rfl

namespace OwnerHash

/-- `x.owner_hash()` of a smart pointer object. -/
def ownerHash (H : OwnerHash) (x : Ptr) : Nat := H.hash x.ctrl

/-- [util.smartptr.shared.obs]/15, [util.smartptr.weak.obs]/5: for any object
`x` where `*this.owner_equal(x)` is `true`, the hashes agree. -/
theorem ownerHash_congr (H : OwnerHash) (a b : Ptr) (h : ownerEqual a b = true) :
    H.ownerHash a = H.ownerHash b := H.congr _ _ ((ownerEqual_iff a b).mp h)

end OwnerHash

/-! ## The functors of [util.smartptr.ownerless], [util.smartptr.owner.hash], [util.smartptr.owner.equal] -/

/-- The kind of smart pointer an argument of the mixed ownership comparisons
has; the comparison itself ignores it. -/
inductive PtrKind where
  | shared | weak
  deriving Repr, DecidableEq, Inhabited

/-- A smart pointer object together with whether it is a `shared_ptr` or a
`weak_ptr`. -/
structure AnyPtr where
  kind : PtrKind
  ptr : Ptr
  deriving Repr, DecidableEq, Inhabited

namespace AnyPtr

/-- `owner_less<shared_ptr<T>>::operator()` etc. return `x.owner_before(y)`
([util.smartptr.ownerless]/2). -/
def ownerBefore (O : OwnerOrder) (x y : AnyPtr) : Bool := O.ownerBefore x.ptr y.ptr

/-- `owner_less::operator()` defines a strict weak ordering
([util.smartptr.ownerless]/2, note bullet 1). -/
theorem ownerBefore_swo (O : OwnerOrder) : StrictWeakOrder (O.ownerBefore · ·) := O.ownerBefore_swo

/-- `!operator()(a, b) && !operator()(b, a)` is `true` iff `a.owner_equal(b)`
is `true` ([util.smartptr.ownerless]/2, note bullet 2). -/
theorem ownerBefore_incomp_iff (O : OwnerOrder) (a b : AnyPtr) :
    (AnyPtr.ownerBefore O a b = false ∧ AnyPtr.ownerBefore O b a = false) ↔ ownerEqual a.ptr b.ptr = true :=
  O.ownerBefore_incomp_iff _ _

/-- `owner_equal::operator()(x, y)` returns `x.owner_equal(y)`
([util.smartptr.owner.equal]/2). -/
def ownerEq (x y : AnyPtr) : Bool := ownerEqual x.ptr y.ptr

/-- `owner_hash::operator()(x)` returns `x.owner_hash()` ([util.smartptr.owner.hash]/2). -/
def ownerHash (H : OwnerHash) (x : AnyPtr) : Nat := H.ownerHash x.ptr

/-- `owner_less<void>`, `owner_equal` and `owner_hash` are transparent
function objects: their `operator()` is templated on both argument types
(here: on `PtrKind` of either argument). -/
def isTransparent (f : AnyPtr → AnyPtr → Bool) : Prop :=
  ∀ (k₁ k₂ k₃ k₄ : PtrKind) (p q : Ptr),
    f ⟨k₁, p⟩ ⟨k₂, q⟩ = f ⟨k₃, p⟩ ⟨k₄, q⟩

theorem ownerBefore_transparent (O : OwnerOrder) : isTransparent (AnyPtr.ownerBefore O · ·) := fun _ _ _ _ _ _ => rfl

theorem ownerEq_transparent : isTransparent ownerEq := fun _ _ _ _ _ _ => rfl

/-- `x.owner_equal(y)` is `true` iff `x` and `y` share ownership or are both
empty ([util.smartptr.owner.equal]/2, note). -/
theorem ownerEq_iff (x y : AnyPtr) : ownerEq x y = true ↔ x.ptr.ctrl = y.ptr.ctrl := ownerEqual_iff _ _

end AnyPtr
end CppStd.Memory.Part03
