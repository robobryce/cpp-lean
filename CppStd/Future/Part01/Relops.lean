import CppStd.Future.Part01.Deprecation

/-!
# [depr.relops] Relational operators (`std::rel_ops`)
-/

namespace CppStd.Future.Part01

/-- [depr.relops]/1: the additions to `<utility>`, in namespace
`std::rel_ops`: four function templates. -/
inductive RelOpsFunction where
  | opNe | opGt | opLe | opGe
  deriving Repr, DecidableEq, Inhabited

/-- The synopsis of `std::rel_ops`. -/
def relOpsSynopsis : List RelOpsFunction := [.opNe, .opGt, .opLe, .opGe]

#guard relOpsSynopsis.length = 4

/-- [cpp17.equality.comparable]: `x == y` is an equivalence relation. -/
structure IsEquivalence {T : Type} (eq : T → T → Bool) : Prop where
  refl : ∀ x, eq x x = true
  symm : ∀ x y, eq x y = eq y x
  trans : ∀ x y z, eq x y = true → eq y z = true → eq x z = true

/-- Two values are incomparable under `<` if neither is less than the other. -/
def Incomparable {T : Type} (lt : T → T → Bool) (x y : T) : Prop :=
  lt x y = false ∧ lt y x = false

/-- [cpp17.less.than.comparable] (Table [cpp17.lessthancomparable]): `<` is a
strict weak ordering. -/
structure IsStrictWeakOrder {T : Type} (lt : T → T → Bool) : Prop where
  irrefl : ∀ x, lt x x = false
  trans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true
  /-- Incomparability is transitive. -/
  incomparability_trans : ∀ x y z, Incomparable lt x y → Incomparable lt x z → Incomparable lt y z

variable {T : Type}

/-- [depr.relops]/3–4: `operator!=(x, y)` returns `!(x == y)`. -/
def relOpsNe (eq : T → T → Bool) (x y : T) : Bool := Bool.not (eq x y)

/-- [depr.relops]/5–6: `operator>(x, y)` returns `y < x`. -/
def relOpsGt (lt : T → T → Bool) (x y : T) : Bool := lt y x

/-- [depr.relops]/7–8: `operator<=(x, y)` returns `!(y < x)`. -/
def relOpsLe (lt : T → T → Bool) (x y : T) : Bool := Bool.not (lt y x)

/-- [depr.relops]/9–10: `operator>=(x, y)` returns `!(x < y)`. -/
def relOpsGe (lt : T → T → Bool) (x y : T) : Bool := Bool.not (lt x y)

/-- The Expects clause of each operator: `T` meets the Cpp17 requirements. -/
def RelOpsFunction.expects (f : RelOpsFunction) (eq lt : T → T → Bool) : Prop :=
  match f with
  | .opNe => IsEquivalence eq
  | .opGt | .opLe | .opGe => IsStrictWeakOrder lt

/-- [depr.relops]/2: the specification of the four operators. -/
def RelOpsFunction.returns (f : RelOpsFunction) (eq lt : T → T → Bool) (x y : T) : Bool :=
  match f with
  | .opNe => relOpsNe eq x y
  | .opGt => relOpsGt lt x y
  | .opLe => relOpsLe lt x y
  | .opGe => relOpsGe lt x y

/-! ### Properties of the derived operators -/

/-- `!=` is the negation of `==`, so equality and inequality are exhaustive. -/
theorem relOpsNe_eq_false {eq : T → T → Bool} (x y : T) :
    relOpsNe eq x y = true ↔ eq x y = false := by
  simp [relOpsNe]

/-- Under an equivalence relation, `!=` is irreflexive and `==`/`!=` are
mutually exclusive. -/
theorem relOpsNe_irrefl {eq : T → T → Bool} (h : IsEquivalence eq) (x : T) :
    relOpsNe eq x x = false := by
  simp [relOpsNe, h.refl x]

/-- `x <= x` holds for any `<` that is irreflexive. -/
theorem relOpsLe_refl {lt : T → T → Bool} (h : ∀ x, lt x x = false) (x : T) :
    relOpsLe lt x x = true := by
  simp [relOpsLe, h x]

/-- `x >= x` holds likewise. -/
theorem relOpsGe_refl {lt : T → T → Bool} (h : ∀ x, lt x x = false) (x : T) :
    relOpsGe lt x x = true := by
  simp [relOpsGe, h x]

/-- If `<` is transitive, so is `>` (`y < x`). -/
theorem relOpsGt_trans {lt : T → T → Bool} (h : ∀ x y z, lt x y = true → lt y z = true → lt x z = true)
    (x y z : T) (hxy : relOpsGt lt x y = true) (hyz : relOpsGt lt y z = true) :
    relOpsGt lt x z = true := h z y x hyz hxy

/-- `>` is a strict weak order whenever `<` is. -/
theorem relOpsGt_swo {lt : T → T → Bool} (h : IsStrictWeakOrder lt) : IsStrictWeakOrder (relOpsGt lt) := by
  refine ⟨fun x => h.irrefl x, fun x y z hxy hyz => h.trans z y x hyz hxy, ?_⟩
  intro x y z hxy hxz
  change lt y x = false ∧ lt x y = false at hxy
  change lt z x = false ∧ lt x z = false at hxz
  have h := h.incomparability_trans x y z (⟨hxy.2, hxy.1⟩ : Incomparable lt x y) ⟨hxz.2, hxz.1⟩
  exact ⟨h.2, h.1⟩

/-- `<=` and `>=` are reflexive under a strict weak order. -/
theorem relOpsLeGe_refl {lt : T → T → Bool} (h : IsStrictWeakOrder lt) (x : T) :
    relOpsLe lt x x = true ∧ relOpsGe lt x x = true :=
  ⟨relOpsLe_refl h.irrefl x, relOpsGe_refl h.irrefl x⟩

/-- Exactly one of `x < y`, `x == y`-incomparability holds... rather: under a
strict weak order, `x <= y` and `y <= x` both hold exactly when `x` and `y`
are incomparable. -/
theorem relOpsLe_and_iff_incomparable {lt : T → T → Bool} (x y : T) :
    relOpsLe lt x y = true ∧ relOpsLe lt y x = true ↔ Incomparable lt x y := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [relOpsLe, Bool.not_eq_true'] at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    simp only [relOpsLe, Bool.not_eq_true']
    exact ⟨h2, h1⟩

/-- Example: on `Nat` with `<`, `3 > 2`, `2 <= 3`, `3 >= 2` and `2 != 3`. -/
def natLt (a b : Nat) : Bool := decide (a < b)

#guard relOpsGt natLt 3 2 = true
#guard relOpsLe natLt 2 3 = true
#guard relOpsGe natLt 3 2 = true
#guard relOpsNe (fun a b : Nat => a == b) 2 3 = true
#guard relOpsNe (fun a b : Nat => a == b) 3 3 = false

end CppStd.Future.Part01
