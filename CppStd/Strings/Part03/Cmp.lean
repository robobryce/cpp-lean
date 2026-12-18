import CppStd.Strings.Part03.Basic

/-!
# [string.cmp] Non-member comparison operator functions
-/

namespace CppStd.Strings.Part03

/-- The operator of a signature in [string.cmp]: `operator==` (returns
`bool`) or `operator<=>` (returns a comparison category). -/
inductive CmpOp where
  /-- `operator==` -/
  | eq
  /-- `operator<=>` -/
  | spaceship
  deriving Repr, DecidableEq, Inhabited

/-- Parameter types of the comparison functions. -/
inductive CmpOperandKind where
  /-- `const basic_string<charT, traits, Allocator>&` -/
  | strConst
  /-- `const charT*` -/
  | cstr
  deriving Repr, DecidableEq, Inhabited

/-- One signature of [string.cmp]. -/
structure CmpSignature where
  /-- The operator. -/
  op : CmpOp
  /-- Parameter type of `lhs`. -/
  lhs : CmpOperandKind
  /-- Parameter type of `rhs`. -/
  rhs : CmpOperandKind
  /-- Whether the declaration is `noexcept`. -/
  isNoexcept : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The four signatures of [string.cmp], in the order of the synopsis. -/
def cmpSignatures : List CmpSignature :=
  [{ op := .eq, lhs := .strConst, rhs := .strConst, isNoexcept := true },
   { op := .eq, lhs := .strConst, rhs := .cstr, isNoexcept := false },
   { op := .spaceship, lhs := .strConst, rhs := .strConst, isNoexcept := true },
   { op := .spaceship, lhs := .strConst, rhs := .cstr, isNoexcept := false }]

theorem cmpSignatures_length : cmpSignatures.length = 4 := by decide

/-- In every signature the left operand is a `basic_string`; the two
`basic_string`/`basic_string` comparisons are `noexcept`. -/
theorem cmpSignatures_facts : ∀ s ∈ cmpSignatures,
    s.lhs = .strConst ∧ (s.rhs = .strConst ∨ s.rhs = .cstr) ∧ (s.rhs = .strConst → s.isNoexcept = true) := by
  decide

/-- An argument of a comparison function: a `basic_string` object or the
characters of a null-terminated array ([char.traits] `length`). -/
inductive CmpOperand (α : Type u) where
  /-- `const basic_string&` -/
  | str (s : BasicString α)
  /-- `const charT*` -/
  | cstr (cs : List α)
  deriving Repr

/-- The characters of an argument: `basic_string_view<charT, traits>(x)`. -/
def CmpOperand.chars : CmpOperand α → List α
  | str s => s.chars
  | cstr cs => cs

/-- Whether an argument matches a parameter type. -/
def CmpOperand.matchesKind : CmpOperand α → CmpOperandKind → Bool
  | str _, .strConst => true
  | cstr _, .cstr => true
  | _, _ => false

/-- The value returned by `operator==` ([string.cmp]/1):
`basic_string_view(lhs) == basic_string_view(rhs)`, which is
`lhs.compare(rhs) == 0` ([string.view.comparison]/1). -/
def opEq [TraitsEq α] [CharTraits α] (x y : CmpOperand α) : Bool := viewEq x.chars y.chars

/-- The sign of the value returned by `operator<=>` ([string.cmp]/1):
`basic_string_view(lhs) <=> basic_string_view(rhs)`, which is
`static_cast<R>(lhs.compare(rhs) <=> 0)` ([string.view.comparison]/4). -/
def opCmp [TraitsEq α] [CharTraits α] (x y : CmpOperand α) : Ordering := viewCompare x.chars y.chars

/-! ### [string.cmp]/1: Effects -/

/-- A call to `operator==` on arguments matching a signature of the
subclause returns the view comparison of the characters. -/
theorem opEq_is_viewEq (s : CmpSignature) (x y : CmpOperand α) [TraitsEq α] [CharTraits α]
    (_hx : x.matchesKind s.lhs = true) (_hy : y.matchesKind s.rhs = true) (_h : s.op = .eq) :
    opEq x y = viewEq x.chars y.chars := rfl

/-- A call to `operator<=>` on arguments matching a signature of the
subclause returns the view three-way comparison of the characters. -/
theorem opCmp_is_viewCompare (s : CmpSignature) (x y : CmpOperand α) [TraitsEq α] [CharTraits α]
    (_hx : x.matchesKind s.lhs = true) (_hy : y.matchesKind s.rhs = true) (_h : s.op = .spaceship) :
    opCmp x y = viewCompare x.chars y.chars := rfl

/-! ### Properties of the comparisons ([string.view.comparison], [cmp.categories]) -/

section Properties
variable [TraitsEq α] [CharTraits α]

/-- `operator==` is reflexive. -/
theorem opEq_refl (x : CmpOperand α) : opEq x x = true := by
  simp [opEq, viewEq, viewCompare_refl]

/-- `operator==` is symmetric. -/
theorem opEq_symm {x y : CmpOperand α} (h : opEq x y = true) : opEq y x = true := by
  simp only [opEq, viewEq, decide_eq_true_eq] at h ⊢
  exact (viewCompare_eq_iff _ _).mpr (((viewCompare_eq_iff _ _).mp h).symm)

/-- `operator==` is transitive. -/
theorem opEq_trans {x y z : CmpOperand α} (h₁ : opEq x y = true) (h₂ : opEq y z = true) :
    opEq x z = true := by
  simp only [opEq, viewEq, decide_eq_true_eq] at h₁ h₂ ⊢
  exact (viewCompare_eq_iff _ _).mpr (((viewCompare_eq_iff _ _).mp h₁).trans ((viewCompare_eq_iff _ _).mp h₂))

/-- `operator<=>` is irreflexive in its "less" result. -/
theorem opCmp_irrefl (x : CmpOperand α) : opCmp x x ≠ .lt := viewCompare_irrefl x.chars

/-- `operator<=>` is transitive in its "less" result. -/
theorem opCmp_trans {x y z : CmpOperand α} (h₁ : opCmp x y = .lt) (h₂ : opCmp y z = .lt) :
    opCmp x z = .lt := viewCompare_trans h₁ h₂

/-- `operator<=>` is antisymmetric. -/
theorem opCmp_antisymm {x y : CmpOperand α} (h : opCmp x y = .lt) : opCmp y x = .gt :=
  viewCompare_antisymm h

/-- Trichotomy: exactly one of `lhs < rhs`, `lhs == rhs`, `rhs < lhs`. -/
theorem opCmp_trichotomy (x y : CmpOperand α) :
    opCmp x y = .lt ∨ opCmp x y = .eq ∨ opCmp y x = .lt := viewCompare_trichotomy _ _

/-- `operator<=>` reports "less" exactly when the reversed comparison reports
"greater". -/
theorem opCmp_lt_iff_gt {x y : CmpOperand α} : opCmp x y = .lt ↔ opCmp y x = .gt := by
  constructor
  · exact opCmp_antisymm
  · intro h
    simp only [opCmp] at h ⊢
    rcases viewCompare_trichotomy x.chars y.chars with h1 | h1 | h1
    · exact h1
    · rw [(viewCompare_eq_iff x.chars y.chars).mp h1, viewCompare_refl] at h
      exact Ordering.noConfusion h
    · rw [h] at h1; exact Ordering.noConfusion h1

/-- `operator==` agrees with `operator<=>`: equality holds iff the three-way
comparison is equal. -/
theorem opEq_iff_opCmp (x y : CmpOperand α) : opEq x y = true ↔ opCmp x y = .eq := by
  simp only [opEq, opCmp, viewEq, decide_eq_true_eq]

/-- Arguments that are `operator==` have the same characters. -/
theorem opEq_chars {x y : CmpOperand α} (h : opEq x y = true) : x.chars = y.chars :=
  (viewEq_iff _ _).mp h

/-- Conversely, equal characters compare equal. -/
theorem opEq_of_chars {x y : CmpOperand α} (h : x.chars = y.chars) : opEq x y = true :=
  (viewEq_iff _ _).mpr h

end Properties

/-! ### The return type of `operator<=>` ("see below") -/

/-- [string.view.comparison]/2–4: `R` is `traits::comparison_category` if that
is a type, otherwise `weak_ordering`; `R` denotes a comparison category type
([cmp.categories]), so a three-way result can be tested against zero.
`ofOrdering` is `static_cast<R>` on the sign of the `compare(rhs) <=> 0`
result. -/
structure ComparisonCategory where
  /-- The comparison category type `R`. -/
  R : Type
  /-- `x < 0` for a value of type `R`. -/
  isLt : R → Bool
  /-- `x == 0`. -/
  isEq : R → Bool
  /-- `x > 0`. -/
  isGt : R → Bool
  /-- `static_cast<R>` of the sign of an `int` result ([cmp.categories]: the
  conversion maps negative, zero and positive to `less`, `equal`, `greater`). -/
  ofOrdering : Ordering → R
  /-- The image of `.lt` is less than zero. -/
  lt_of_lt : isLt (ofOrdering .lt) = true
  /-- The image of `.eq` is equal to zero. -/
  eq_of_eq : isEq (ofOrdering .eq) = true
  /-- The image of `.gt` is greater than zero. -/
  gt_of_gt : isGt (ofOrdering .gt) = true
  /-- Exactly one of the three tests holds for every value. -/
  exactly_one (r : R) : (isLt r = true ↔ isEq r = false ∧ isGt r = false) ∧
    (isEq r = true ↔ isLt r = false ∧ isGt r = false)

/-- The value returned by `operator<=>` for a `basic_string` comparison:
`static_cast<R>(lhs.compare(rhs) <=> 0)`. -/
def spaceshipResult [TraitsEq α] [CharTraits α] (C : ComparisonCategory) (x y : CmpOperand α) : C.R :=
  C.ofOrdering (opCmp x y)

section ComparisonCategory

theorem ComparisonCategory.isEq_eq_false_of_isLt {R : ComparisonCategory} {r : R.R}
    (h : R.isLt r = true) : R.isEq r = false := by
  rw [Bool.eq_false_iff]; intro he
  have h1 := ((R.exactly_one r).2.mp he).1
  rw [h1] at h; exact Bool.noConfusion h

theorem ComparisonCategory.isGt_eq_false_of_isLt {R : ComparisonCategory} {r : R.R}
    (h : R.isLt r = true) : R.isGt r = false := ((R.exactly_one r).1.mp h).2

theorem ComparisonCategory.isLt_eq_false_of_isEq {R : ComparisonCategory} {r : R.R}
    (h : R.isEq r = true) : R.isLt r = false := by
  rw [Bool.eq_false_iff]; intro hl
  have h1 := ((R.exactly_one r).2.mp h).1
  rw [h1] at hl; exact Bool.noConfusion hl

theorem ComparisonCategory.isGt_eq_false_of_isEq {R : ComparisonCategory} {r : R.R}
    (h : R.isEq r = true) : R.isGt r = false := ((R.exactly_one r).2.mp h).2

theorem ComparisonCategory.isLt_eq_false_of_isGt {R : ComparisonCategory} {r : R.R}
    (h : R.isGt r = true) : R.isLt r = false := by
  rw [Bool.eq_false_iff]; intro hl
  rw [ComparisonCategory.isGt_eq_false_of_isLt hl] at h
  exact Bool.noConfusion h

theorem ComparisonCategory.isEq_eq_false_of_isGt {R : ComparisonCategory} {r : R.R}
    (h : R.isGt r = true) : R.isEq r = false := by
  rw [Bool.eq_false_iff]; intro he
  have h2 := ((R.exactly_one r).2.mp he).2
  rw [h2] at h; exact Bool.noConfusion h

/-- The result of `operator<=>` is less than zero iff `lhs.compare(rhs) < 0`. -/
theorem spaceshipResult_lt [TraitsEq α] [CharTraits α] (C : ComparisonCategory) (x y : CmpOperand α) :
    C.isLt (spaceshipResult C x y) = true ↔ opCmp x y = .lt := by
  simp only [spaceshipResult]
  cases opCmp x y with
  | lt => simp [C.lt_of_lt]
  | eq => simp [C.isLt_eq_false_of_isEq C.eq_of_eq]
  | gt => simp [C.isLt_eq_false_of_isGt C.gt_of_gt]

/-- The result of `operator<=>` is zero iff `lhs.compare(rhs) == 0`. -/
theorem spaceshipResult_eq [TraitsEq α] [CharTraits α] (C : ComparisonCategory) (x y : CmpOperand α) :
    C.isEq (spaceshipResult C x y) = true ↔ opCmp x y = .eq := by
  simp only [spaceshipResult]
  cases opCmp x y with
  | lt => simp [C.isEq_eq_false_of_isLt C.lt_of_lt]
  | eq => simp [C.eq_of_eq]
  | gt => simp [C.isEq_eq_false_of_isGt C.gt_of_gt]

/-- The result of `operator<=>` is greater than zero iff `lhs.compare(rhs) > 0`. -/
theorem spaceshipResult_gt [TraitsEq α] [CharTraits α] (C : ComparisonCategory) (x y : CmpOperand α) :
    C.isGt (spaceshipResult C x y) = true ↔ opCmp x y = .gt := by
  simp only [spaceshipResult]
  cases opCmp x y with
  | lt => simp [C.isGt_eq_false_of_isLt C.lt_of_lt]
  | eq => simp [C.isGt_eq_false_of_isEq C.eq_of_eq]
  | gt => simp [C.gt_of_gt]

end ComparisonCategory

/-! ### Example -/

section Examples

#guard opEq (.str ⟨"abc".toList⟩) (.cstr "abc".toList) = true
#guard opEq (.str ⟨"abc".toList⟩) (.cstr "abd".toList) = false
#guard opCmp (.str ⟨"ab".toList⟩) (.cstr "abc".toList) = .lt
#guard opCmp (.str ⟨"b".toList⟩) (.cstr "abc".toList) = .gt
#guard opCmp (.cstr "abc".toList) (.str ⟨"abc".toList⟩) = .eq

end Examples

end CppStd.Strings.Part03
