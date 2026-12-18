import CppStd.Support.Part03.Prelude

/-!
# [cmp.categories], [cmp.categories.pre]: comparison category types

The three comparison category types are modelled by their exposition-only
data members: an `int value` (and, for `partial_ordering`, `bool is-ordered`).
The operators that the draft writes with an anonymous parameter are modelled
as functions of the category value alone: the anonymous argument is always
literal `0`; supplying anything else has undefined behavior
([cmp.categories.pre]/3).
-/

namespace CppStd.Support.Part03

/-! ## [cmp.categories.pre] Preamble -/

/-- The comparison category types ([cmp.categories.pre]/1): `partial_ordering`,
`weak_ordering` and `strong_ordering`. -/
inductive ComparisonCategory where
  | partialOrd : ComparisonCategory
  | weakOrd : ComparisonCategory
  | strongOrd : ComparisonCategory
  deriving Repr, DecidableEq, Inhabited

/-- [cmp.categories.pre]/1: exposition-only enumeration `ord`.
`equivalent` is another name for the enumerator `equal` (value 0). -/
inductive Ord where
  | less | equal | greater
  deriving Repr, DecidableEq, Inhabited

/-- The integer value of an `ord` enumerator. -/
def Ord.int : Ord → Int
  | .less => -1
  | .equal => 0
  | .greater => 1

/-- Map `ord` enumerators to `Ordering`. -/
def Ord.toOrdering : Ord → Ordering
  | .less => .lt | .equal => .eq | .greater => .gt

/-- The enumerator of the sign of an integer, for values in `{-1, 0, 1}`. -/
def Ord.ofSign (i : Int) : Ord := if i < 0 then .less else if i <= 0 then .equal else .greater

theorem Ord.ofSign_int (o : Ord) : Ord.ofSign o.int = o := by cases o <;> decide

theorem Ord.ofSign_lt_iff (i : Int) : Ord.ofSign i = .less ↔ i < 0 := by
  unfold Ord.ofSign; split <;> (try split) <;> simp_all <;> omega

theorem Ord.ofSign_eq_iff (i : Int) : Ord.ofSign i = .equal ↔ i = 0 := by
  unfold Ord.ofSign; split <;> (try split) <;> simp_all <;> omega

theorem Ord.ofSign_gt_iff (i : Int) : Ord.ofSign i = .greater ↔ 0 < i := by
  unfold Ord.ofSign; split <;> (try split) <;> simp_all <;> omega

theorem Ord.ofSign_lt (i : Int) : (Ord.ofSign i = .less) = (i < 0 : Bool) := by simp [ofSign_lt_iff]

theorem Ord.ofSign_eq (i : Int) : (Ord.ofSign i = .equal) = (i == 0 : Bool) := by simp [ofSign_eq_iff]

theorem Ord.ofSign_gt (i : Int) : (Ord.ofSign i = .greater) = (i > 0 : Bool) := by simp [ofSign_gt_iff]

/-- Reversal of an `ord` value: swaps `less` and `greater`. -/
def Ord.swap : Ord → Ord
  | .less => .greater | .equal => .equal | .greater => .less

theorem Ord.swap_swap (o : Ord) : o.swap.swap = o := by cases o <;> rfl

/-- [cmp.categories.pre]/1: exposition-only enumeration `ncmp`; its single
enumerator `unordered` has value `-127`. -/
def ncmpUnordered : Int := -127

/-- [cmp.categories.pre]/3: the type of the anonymous parameter is unspecified;
the implementation shall select it so that literal `0` is a valid argument. -/
structure CmpParam where
  /-- The anonymous parameter type. -/
  ty : Type
  /-- The result of converting literal `0` to `ty`. -/
  lit0 : ty

/-- [cmp.categories.pre]/3: the implementation choice of anonymous parameter
type for the comparison operators of each category type. -/
structure CmpParamChoice where
  /-- The type selected for `partial_ordering`'s operators. -/
  forPartial : CmpParam
  /-- The type selected for `weak_ordering`'s operators. -/
  forWeak : CmpParam
  /-- The type selected for `strong_ordering`'s operators. -/
  forStrong : CmpParam

/-- [cmp.categories.pre]/3: behavior of a program that supplies an argument
other than literal `0` to a comparison operator. -/
def nonLiteralZeroBehavior : BehaviorClass := .undefined

/-- [cmp.categories.pre]/4: *substitutability*. `Substitutable eq fs` holds
when every `f` in `fs` (a function reading only comparison-salient state
accessible via the argument's public const members) satisfies
`f a == f b` whenever `a == b`. -/
def Substitutable (V : Type) (α : Type) (eq : V → V → Bool) (fs : List (V → α)) : Prop :=
  ∀ f ∈ fs, ∀ a b : V, eq a b = true → f a = f b

/-- Equality by a comparison-salient key is substitutable for every function
computed from that key. -/
theorem substitutable_of_key {V K : Type} (key : V → K) [DecidableEq K]
    (gs : List (K → Bool)) :
    Substitutable V Bool (fun a b => key a == key b) (gs.map fun g x => g (key x)) := by
  intro f hf a b hab
  simp only [decide_eq_true_eq, beq_iff_eq] at hab
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
  simp only [hab]

/-! ## [cmp.partialord] Class `partial_ordering` -/

/-- [cmp.partialord] `/1`: `partial_ordering` is typically the result type of
`<=>` for a type admitting all six two-way comparisons where equality need not
imply substitutability and two values may be incomparable. The class is
specified by the exposition-only members `int value` and `bool is-ordered`. -/
structure PartialOrdering where
  /-- Exposition-only member `value`. -/
  value : Int
  /-- Exposition-only member `is-ordered`. -/
  isOrdered : Bool
  deriving Repr, DecidableEq, Inhabited

namespace PartialOrdering

/-- Exposition-only constructor from an `ord` enumerator: `is-ordered` is `true`. -/
def ofOrd (o : Ord) : PartialOrdering := ⟨o.int, true⟩

/-- Exposition-only constructor from an `ncmp` enumerator: `is-ordered` is `false`. -/
def ofNcmp : PartialOrdering := ⟨ncmpUnordered, false⟩

/-- Valid value `partial_ordering::less`. -/
def less : PartialOrdering := ofOrd .less
/-- Valid value `partial_ordering::equivalent`. -/
def equivalent : PartialOrdering := ofOrd .equal
/-- Valid value `partial_ordering::greater`. -/
def greater : PartialOrdering := ofOrd .greater
/-- Valid value `partial_ordering::unordered`. -/
def unordered : PartialOrdering := ofNcmp

/-- [cmp.partialord]: the set of values produced by the exposition-only
constructors (the four valid values). -/
def Valid (v : PartialOrdering) : Prop :=
  v = less ∨ v = equivalent ∨ v = greater ∨ v = unordered

theorem valid_ofOrd (o : Ord) : Valid (ofOrd o) := by
  cases o <;> simp [ofOrd, less, equivalent, greater, Valid]

theorem valid_unordered : Valid unordered := Or.inr (Or.inr (Or.inr rfl))

theorem valid_iff (v : PartialOrdering) : Valid v ↔
    v.isOrdered = true ∧ (v.value = -1 ∨ v.value = 0 ∨ v.value = 1) ∨ v = unordered := by
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
    · exact Or.inr rfl
  · intro h
    rcases h with ⟨h1, h2⟩ | rfl
    · cases v with | mk val ord =>
      dsimp only [] at h1 h2 ⊢
      rcases h2 with e | e | e <;> rw [e, h1] <;>
        simp only [Valid, less, equivalent, greater, unordered, ofOrd, ofNcmp] <;> decide
    · simp [Valid, unordered]

/-- Classification of a `partial_ordering` value: `none` when unordered. -/
def classify (v : PartialOrdering) : Option Ord :=
  match v.isOrdered with
  | true => some (Ord.ofSign v.value)
  | false => none

theorem classify_ofOrd (o : Ord) : classify (ofOrd o) = some o := by
  simp [classify, ofOrd, Ord.ofSign_int]

theorem classify_unordered : classify unordered = none := by decide

/-- `operator==(v, @)` for the literal-`0` argument: `v.is-ordered && v.value == 0`. -/
def eq0 (v : PartialOrdering) : Bool := v.isOrdered && v.value == 0

/-- `operator<(v, @)`: `v.is-ordered && v.value < 0`. -/
def lt0 (v : PartialOrdering) : Bool := v.isOrdered && v.value < 0

/-- `operator>(v, @)`: `v.is-ordered && v.value > 0`. -/
def gt0 (v : PartialOrdering) : Bool := v.isOrdered && v.value > 0

/-- `operator<=(v, @)`: `v.is-ordered && v.value <= 0`. -/
def le0 (v : PartialOrdering) : Bool := v.isOrdered && v.value <= 0

/-- `operator>=(v, @)`: `v.is-ordered && v.value >= 0`. -/
def ge0 (v : PartialOrdering) : Bool := v.isOrdered && v.value >= 0

/-- `operator<(@, v)`: `v.is-ordered && 0 < v.value`. -/
def ltR (v : PartialOrdering) : Bool := v.isOrdered && 0 < v.value

/-- `operator>(@, v)`: `v.is-ordered && 0 > v.value`. -/
def gtR (v : PartialOrdering) : Bool := v.isOrdered && 0 > v.value

/-- `operator<=(@, v)`: `v.is-ordered && 0 <= v.value`. -/
def leR (v : PartialOrdering) : Bool := v.isOrdered && 0 <= v.value

/-- `operator>=(@, v)`: `v.is-ordered && 0 >= v.value`. -/
def geR (v : PartialOrdering) : Bool := v.isOrdered && 0 >= v.value

/-- `operator<=>(v, @)`: returns `v`. -/
def spaceshipLeft (v : PartialOrdering) : PartialOrdering := v

/-- `operator<=>(@, v)`: `v < 0 ? greater : v > 0 ? less : v`, where `v < 0`
and `v > 0` are `operator<(v, @)` and `operator>(v, @)`. -/
def spaceshipRight (v : PartialOrdering) : PartialOrdering :=
  if v.lt0 then greater else if v.gt0 then less else v

/-- Defaulted `operator==(v, w)`: compares `value` and `is-ordered`. -/
def eq (v w : PartialOrdering) : Bool := v.value == w.value && v.isOrdered == w.isOrdered

/-- `operator!=(v, w)`: `!(v == w)`. -/
def ne (v w : PartialOrdering) : Bool := !(v.eq w)

/-- The reversed-argument operators are the forward operators with `0` on the
left. -/
theorem ltR_eq_gt0 (v : PartialOrdering) : v.ltR = v.gt0 := by
  simp [ltR, gt0]

theorem gtR_eq_lt0 (v : PartialOrdering) : v.gtR = v.lt0 := by
  simp [gtR, lt0]

theorem leR_eq_ge0 (v : PartialOrdering) : v.leR = v.ge0 := by
  simp [leR, ge0]

theorem geR_eq_le0 (v : PartialOrdering) : v.geR = v.le0 := by
  simp [geR, le0]

/-- Every operator is decided by the classification: `v < @` iff `v` is `less`. -/
theorem lt0_iff (v : PartialOrdering) : v.lt0 = (v.classify = some .less) := by
  cases h : v.isOrdered <;> simp [lt0, classify, h, Ord.ofSign_lt]

theorem eq0_iff (v : PartialOrdering) : v.eq0 = (v.classify = some .equal) := by
  cases h : v.isOrdered <;> simp [eq0, classify, h, Ord.ofSign_eq]

theorem gt0_iff (v : PartialOrdering) : v.gt0 = (v.classify = some .greater) := by
  cases h : v.isOrdered <;> simp [gt0, classify, h, Ord.ofSign_gt]

theorem le0_eq_lt_or_eq (v : PartialOrdering) : v.le0 = (v.lt0 || v.eq0) := by
  unfold le0 lt0 eq0
  cases h : v.isOrdered
  · rfl
  · simp only [Bool.true_and]
    rcases Int.lt_or_eq_or_gt v.value with h | h | h
    · obtain ⟨p1, p2, p3, p4, _⟩ := Int.lt_zero_props v.value h
      simp [decide_eq_true_eq, CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
    · obtain ⟨p1, p2, p3, p4, _⟩ := Int.eq_zero_props v.value h
      simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p4]
    · obtain ⟨p1, p2, p3, p4, _⟩ := Int.gt_zero_props v.value h
      simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]

theorem ge0_eq_gt_or_eq (v : PartialOrdering) : v.ge0 = (v.gt0 || v.eq0) := by
  unfold ge0 gt0 eq0
  cases h : v.isOrdered
  · rfl
  · simp only [Bool.true_and]
    rcases Int.lt_or_eq_or_gt v.value with h | h | h
    · obtain ⟨p1, p2, p3, _, p5⟩ := Int.lt_zero_props v.value h
      simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p5]
    · obtain ⟨p1, p2, p3, _, p5⟩ := Int.eq_zero_props v.value h
      simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p5]
    · obtain ⟨p1, p2, p3, _, p5⟩ := Int.gt_zero_props v.value h
      simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p5]

/-- `v <= @` iff `v` is `less` or `equivalent`. -/
theorem le0_iff (v : PartialOrdering) : v.le0 = true ↔ v.classify = some .less ∨ v.classify = some .equal := by
  rw [le0_eq_lt_or_eq]; simp only [Bool.or_eq_true, lt0_iff, eq0_iff]

theorem ge0_iff (v : PartialOrdering) : v.ge0 = true ↔ v.classify = some .greater ∨ v.classify = some .equal := by
  rw [ge0_eq_gt_or_eq]; simp only [Bool.or_eq_true, gt0_iff, eq0_iff]

/-- Equality of two values implies equality of their classifications. -/
theorem classify_eq (v w : PartialOrdering) (h : v.eq w = true) : v.classify = w.classify := by
  simp only [eq, Bool.and_eq_true, decide_eq_true_eq, CppStd.Support.Part03.Int.beq_true_iff] at h
  obtain ⟨h1, h2⟩ := h
  cases hv : v.isOrdered <;> cases hw : w.isOrdered <;>
    simp only [classify, hv, hw] <;>
    first
      | rw [hv, hw] at h2; exact absurd h2 (by decide)
      | rw [h1]

/-- `v < @` is not the negation of `v >= @`: `unordered` satisfies neither. -/
example : PartialOrdering.unordered.lt0 = !(PartialOrdering.unordered.ge0) = false := by decide

/-- For an ordered value, `<` is the negation of `>=` and `<=` of `>`. -/
theorem lt0_not_ge0_of_ordered (v : PartialOrdering) (h : v.isOrdered = true) :
    v.lt0 = !v.ge0 := by simp [lt0, ge0, h, Int.lt_zero_not_ge]

theorem le0_not_gt0_of_ordered (v : PartialOrdering) (h : v.isOrdered = true) :
    v.le0 = !v.gt0 := by simp [le0, gt0, h, Int.le_zero_not_gt]

/-- Exactly one of `equivalent`, `less`, `greater`, `unordered` holds for a
valid value. -/
theorem valid_cases (v : PartialOrdering) (h : Valid v) :
    (v = unordered ∧ !v.eq0 ∧ !v.lt0 ∧ !v.gt0) ∨
    (v = less ∧ v.lt0) ∨ (v = equivalent ∧ v.eq0) ∨ (v = greater ∧ v.gt0) := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [eq0, lt0, gt0, unordered, less, equivalent, greater, ofOrd, ofNcmp] <;> decide

/-- A valid value that is not unordered is ordered with value in `{-1,0,1}`. -/
theorem valid_ordered_classify (v : PartialOrdering) (h : Valid v) (hu : v ≠ unordered) :
    ∃ o : Ord, v = ofOrd o := by
  rcases (valid_iff v).mp h with ⟨h1, hv⟩ | rfl
  · cases v with | mk val ord =>
    dsimp only [] at h1 hv ⊢
    rw [h1] at *; cases hv with
    | inl e => exact ⟨.less, by rw [e]; rfl⟩
    | inr e => cases e with
      | inl e => exact ⟨.equal, by rw [e]; rfl⟩
      | inr e => exact ⟨.greater, by rw [e]; rfl⟩
  · exact absurd rfl hu

/-- The valid values are pairwise distinct. -/
theorem less_ne_unordered : PartialOrdering.less ≠ PartialOrdering.unordered := by decide

/-- `operator<=>(@, v)` reverses `less` and `greater`. -/
theorem spaceshipRight_ofOrd (o : Ord) : spaceshipRight (ofOrd o) = ofOrd o.swap := by
  cases o <;> decide

theorem spaceshipRight_unordered : spaceshipRight unordered = unordered := by decide

/-- `operator<=>(@, v)` is an involution on valid values. -/
theorem spaceshipRight_involution (v : PartialOrdering) (h : Valid v) :
    spaceshipRight (spaceshipRight v) = v := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [less, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]
  · rw [equivalent, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]
  · rw [greater, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]
  · show spaceshipRight (spaceshipRight PartialOrdering.unordered) = PartialOrdering.unordered
    rw [spaceshipRight_unordered, spaceshipRight_unordered]

/-- `operator<=>(@, v)` agrees with `operator<=>(v, @)` exactly on
`equivalent` and `unordered`. -/
theorem spaceshipRight_eq_left_iff (v : PartialOrdering) (h : Valid v) :
    v.spaceshipRight = v.spaceshipLeft ↔ v = equivalent ∨ v = unordered := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [spaceshipRight, spaceshipLeft, less, equivalent, greater, unordered, lt0, gt0,
      ofOrd, ofNcmp] <;> decide

/-- A `PartialOrdering`-style result, as an `Option Ordering`: `none` for `unordered`. -/
def toOption (v : PartialOrdering) : Option Ordering := (v.classify).map Ord.toOrdering

end PartialOrdering

/-! ## [cmp.weakord] Class `weak_ordering` -/

/-- [cmp.weakord] `/1`: `weak_ordering` is typically the result type of `<=>`
for a type admitting all six two-way comparisons where equality need not imply
substitutability. Specified by the exposition-only member `int value`. -/
structure WeakOrdering where
  /-- Exposition-only member `value`. -/
  value : Int
  deriving Repr, DecidableEq, Inhabited

namespace WeakOrdering

/-- Exposition-only constructor from an `ord` enumerator. -/
def ofOrd (o : Ord) : WeakOrdering := ⟨o.int⟩

/-- Valid value `weak_ordering::less`. -/
def less : WeakOrdering := ofOrd .less
/-- Valid value `weak_ordering::equivalent`. -/
def equivalent : WeakOrdering := ofOrd .equal
/-- Valid value `weak_ordering::greater`. -/
def greater : WeakOrdering := ofOrd .greater

/-- The values produced by the exposition-only constructor. -/
def Valid (v : WeakOrdering) : Prop := v = less ∨ v = equivalent ∨ v = greater

theorem valid_ofOrd (o : Ord) : Valid (ofOrd o) := by
  cases o <;> simp [ofOrd, less, equivalent, greater, Valid]

theorem valid_iff (v : WeakOrdering) : Valid v ↔ v.value = -1 ∨ v.value = 0 ∨ v.value = 1 := by
  constructor
  · intro h
    rcases h with rfl | rfl | rfl <;> decide
  · intro h
    cases v with | mk val =>
    dsimp only [] at h ⊢
    rcases h with e | e | e
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inl rfl)
    · rw [e]; exact Or.inr (Or.inr rfl)

/-- Classification by the sign of `value`. -/
def classify (v : WeakOrdering) : Ord := Ord.ofSign v.value

theorem classify_ofOrd (o : Ord) : classify (ofOrd o) = o := by
  simp [classify, ofOrd, Ord.ofSign_int]

/-- `operator==(v, @)`: `v.value == 0`. -/
def eq0 (v : WeakOrdering) : Bool := v.value == 0
/-- `operator<(v, @)`: `v.value < 0`. -/
def lt0 (v : WeakOrdering) : Bool := v.value < 0
/-- `operator>(v, @)`: `v.value > 0`. -/
def gt0 (v : WeakOrdering) : Bool := v.value > 0
/-- `operator<=(v, @)`: `v.value <= 0`. -/
def le0 (v : WeakOrdering) : Bool := v.value <= 0
/-- `operator>=(v, @)`: `v.value >= 0`. -/
def ge0 (v : WeakOrdering) : Bool := v.value >= 0
/-- `operator<(@, v)`: `0 < v.value`. -/
def ltR (v : WeakOrdering) : Bool := 0 < v.value
/-- `operator>(@, v)`: `0 > v.value`. -/
def gtR (v : WeakOrdering) : Bool := 0 > v.value
/-- `operator<=(@, v)`: `0 <= v.value`. -/
def leR (v : WeakOrdering) : Bool := 0 <= v.value
/-- `operator>=(@, v)`: `0 >= v.value`. -/
def geR (v : WeakOrdering) : Bool := 0 >= v.value
/-- `operator<=>(v, @)`: returns `v`. -/
def spaceshipLeft (v : WeakOrdering) : WeakOrdering := v
/-- `operator<=>(@, v)`: `v < 0 ? greater : v > 0 ? less : v`. -/
def spaceshipRight (v : WeakOrdering) : WeakOrdering :=
  if v.lt0 then greater else if v.gt0 then less else v
/-- Defaulted `operator==(v, w)`. -/
def eq (v w : WeakOrdering) : Bool := v.value == w.value
/-- `operator!=(v, w)`. -/
def ne (v w : WeakOrdering) : Bool := !(v.eq w)
/-- Conversion `operator partial_ordering() const`. -/
def toPartial (v : WeakOrdering) : PartialOrdering :=
  if v.value == 0 then PartialOrdering.equivalent
  else if v.value < 0 then PartialOrdering.less else PartialOrdering.greater

theorem ltR_eq_gt0 (v : WeakOrdering) : v.ltR = v.gt0 := by
  simp [ltR, gt0]

theorem gtR_eq_lt0 (v : WeakOrdering) : v.gtR = v.lt0 := by
  simp [gtR, lt0]

theorem leR_eq_ge0 (v : WeakOrdering) : v.leR = v.ge0 := by
  simp [leR, ge0]

theorem geR_eq_le0 (v : WeakOrdering) : v.geR = v.le0 := by
  simp [geR, le0]

/-- Unlike `partial_ordering`, the comparisons with `0` are complementary. -/
theorem lt0_not_ge0 (v : WeakOrdering) : v.lt0 = !v.ge0 := by simp [lt0, ge0, Int.lt_zero_not_ge]

theorem gt0_not_le0 (v : WeakOrdering) : v.gt0 = !v.le0 := by simp [gt0, le0, Int.gt_zero_not_le]

theorem le0_not_gt0 (v : WeakOrdering) : v.le0 = !v.gt0 := by simp [le0, gt0, Int.le_zero_not_gt]

theorem ge0_not_lt0 (v : WeakOrdering) : v.ge0 = !v.lt0 := by simp [ge0, lt0, Int.ge_zero_not_lt]

/-- `v <= @` is `v < @` or `v == @`. -/
theorem le0_eq_lt_or_eq (v : WeakOrdering) : v.le0 = (v.lt0 || v.eq0) := by
  unfold le0 lt0 eq0
  rcases Int.lt_or_eq_or_gt v.value with h | h | h
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.lt_zero_props v.value h
    simp [decide_eq_true_eq, CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.eq_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p4]
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.gt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]

theorem ge0_eq_gt_or_eq (v : WeakOrdering) : v.ge0 = (v.gt0 || v.eq0) := by
  unfold ge0 gt0 eq0
  rcases Int.lt_or_eq_or_gt v.value with h | h | h
  · obtain ⟨p1, p2, p3, _, p5⟩ := Int.lt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p5]
  · obtain ⟨p1, p2, p3, _, p5⟩ := Int.eq_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p5]
  · obtain ⟨p1, p2, p3, _, p5⟩ := Int.gt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p5]

/-- Every operator is decided by the classification. -/
theorem lt0_iff (v : WeakOrdering) : v.lt0 = (v.classify = .less) := by
  simp [lt0, classify, Ord.ofSign_lt]

theorem eq0_iff (v : WeakOrdering) : v.eq0 = (v.classify = .equal) := by
  simp [eq0, classify, Ord.ofSign_eq]

theorem gt0_iff (v : WeakOrdering) : v.gt0 = (v.classify = .greater) := by
  simp [gt0, classify, Ord.ofSign_gt]

/-- Exactly one of `less`, `equivalent`, `greater` holds for a valid value. -/
theorem valid_cases (v : WeakOrdering) (h : Valid v) :
    (v = less ∧ v.lt0) ∨ (v = equivalent ∧ v.eq0) ∨ (v = greater ∧ v.gt0) := by
  rcases h with rfl | rfl | rfl <;>
    simp [eq0, lt0, gt0, less, equivalent, greater, ofOrd] <;> decide

/-- Defaulted equality on valid values is equality of values. -/
theorem eq_of_valid {v w : WeakOrdering} (hv : Valid v) (hw : Valid w) : v.eq w = true ↔ v = w := by
  simp only [eq, decide_eq_true_eq]
  rcases (valid_iff v).mp hv with e | e | e <;> rcases (valid_iff w).mp hw with e' | e' | e' <;>
    cases v <;> cases w <;> simp [e, e']

theorem spaceshipRight_ofOrd (o : Ord) : spaceshipRight (ofOrd o) = ofOrd o.swap := by
  cases o <;> decide

theorem spaceshipRight_involution (v : WeakOrdering) (h : Valid v) :
    spaceshipRight (spaceshipRight v) = v := by
  rcases h with rfl | rfl | rfl
  · rw [less, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]
  · rw [equivalent, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]
  · rw [greater, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]

/-- `operator<=>(@, v)` is the identity exactly for `equivalent`. -/
theorem spaceshipRight_eq_self_iff (v : WeakOrdering) (h : Valid v) :
    v.spaceshipRight = v ↔ v = equivalent := by
  rcases h with rfl | rfl | rfl <;>
    simp only [spaceshipRight_ofOrd, less, equivalent, greater, ofOrd, Ord.swap] <;> decide

/-- The total order on `weak_ordering` values induced by `value`. -/
def cmp (v w : WeakOrdering) : Ordering := Ord.toOrdering (Ord.ofSign (v.value - w.value))

/-- On valid values, `cmp` is a total order: trichotomy. -/
theorem cmp_trichotomy (v w : WeakOrdering) (hv : Valid v) (hw : Valid w) :
    cmp v w = .lt ∨ cmp v w = .eq ∨ cmp v w = .gt := by
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp only [cmp, less, equivalent, greater, ofOrd, Ord.int, Ord.ofSign, Ord.toOrdering] <;> decide

theorem cmp_antisymm (v w : WeakOrdering) (hv : Valid v) (hw : Valid w) :
    (cmp v w = .lt ∧ cmp w v = .lt) → False := by
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp only [cmp, less, equivalent, greater, ofOrd, Ord.int, Ord.ofSign, Ord.toOrdering] <;> decide

theorem cmp_refl (v : WeakOrdering) (hv : Valid v) : cmp v v = .eq := by
  rcases hv with rfl | rfl | rfl <;> decide

theorem toPartial_eq_ofOrd (v : WeakOrdering) : v.toPartial = PartialOrdering.ofOrd v.classify := by
  unfold toPartial classify
  rcases Int.lt_or_eq_or_gt v.value with h | h | h
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.lt_zero_props v.value h
    simp [decide_eq_true_eq, CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
    rw [(Ord.ofSign_lt_iff v.value).mpr p1]; rfl
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.eq_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p4]
    rfl
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.gt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
    rw [(Ord.ofSign_gt_iff v.value).mpr p1]; rfl

/-- The conversion to `partial_ordering` preserves all comparisons with `0`. -/
theorem toPartial_eq0 (v : WeakOrdering) : v.toPartial.eq0 = v.eq0 := by
  rw [toPartial_eq_ofOrd, ← Bool.coe_iff_coe, PartialOrdering.eq0_iff, PartialOrdering.classify_ofOrd,
    eq0_iff v, Option.some.injEq]

theorem toPartial_lt0 (v : WeakOrdering) : v.toPartial.lt0 = v.lt0 := by
  rw [toPartial_eq_ofOrd, ← Bool.coe_iff_coe, PartialOrdering.lt0_iff, PartialOrdering.classify_ofOrd,
    lt0_iff v, Option.some.injEq]

theorem toPartial_gt0 (v : WeakOrdering) : v.toPartial.gt0 = v.gt0 := by
  rw [toPartial_eq_ofOrd, ← Bool.coe_iff_coe, PartialOrdering.gt0_iff, PartialOrdering.classify_ofOrd,
    gt0_iff v, Option.some.injEq]

theorem toPartial_le0 (v : WeakOrdering) : v.toPartial.le0 = v.le0 := by
  rw [PartialOrdering.le0_eq_lt_or_eq v.toPartial, toPartial_lt0, toPartial_eq0, le0_eq_lt_or_eq v]

theorem toPartial_ge0 (v : WeakOrdering) : v.toPartial.ge0 = v.ge0 := by
  rw [PartialOrdering.ge0_eq_gt_or_eq v.toPartial, toPartial_gt0, toPartial_eq0, ge0_eq_gt_or_eq v]

theorem spaceshipRight_classify (v : WeakOrdering) : v.spaceshipRight.classify = v.classify.swap := by
  unfold spaceshipRight classify lt0 gt0
  rcases Int.lt_or_eq_or_gt v.value with h | h | h
  · obtain ⟨p1, p2, p3, p4, p5, _, _⟩ := Int.lt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4, p5,
      greater, less, equivalent, Ord.ofSign, Ord.swap] <;> decide
  · obtain ⟨p1, p2, p3, p4, p5, _, _⟩ := Int.eq_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p4, p5,
      greater, less, equivalent, Ord.ofSign, Ord.swap] <;> decide
  · obtain ⟨p1, p2, p3, p4, p5, _, _⟩ := Int.gt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4, p5,
      greater, less, equivalent, Ord.ofSign, Ord.swap] <;> decide

/-- `operator<=>(@, v)` commutes with the conversion. -/
theorem toPartial_spaceshipRight (v : WeakOrdering) :
    v.spaceshipRight.toPartial = v.toPartial.spaceshipRight := by
  rw [toPartial_eq_ofOrd, toPartial_eq_ofOrd, spaceshipRight_classify,
    PartialOrdering.spaceshipRight_ofOrd]

/-- The conversion never yields `unordered`. -/
theorem toPartial_ne_unordered (v : WeakOrdering) : v.toPartial ≠ PartialOrdering.unordered := by
  rw [toPartial_eq_ofOrd]
  cases v.classify <;> decide

end WeakOrdering

/-! ## [cmp.strongord] Class `strong_ordering` -/

/-- [cmp.strongord] `/1`: `strong_ordering` is typically the result type of
`<=>` for a type admitting all six two-way comparisons where equality implies
substitutability. Specified by the exposition-only member `int value`. -/
structure StrongOrdering where
  /-- Exposition-only member `value`. -/
  value : Int
  deriving Repr, DecidableEq, Inhabited

namespace StrongOrdering

/-- Exposition-only constructor from an `ord` enumerator. -/
def ofOrd (o : Ord) : StrongOrdering := ⟨o.int⟩

/-- Valid value `strong_ordering::less`. -/
def less : StrongOrdering := ofOrd .less
/-- Valid value `strong_ordering::equal` (same value as `equivalent`). -/
def equal : StrongOrdering := ofOrd .equal
/-- Valid value `strong_ordering::equivalent` (same value as `equal`). -/
def equivalent : StrongOrdering := ofOrd .equal
/-- Valid value `strong_ordering::greater`. -/
def greater : StrongOrdering := ofOrd .greater

/-- [cmp.strongord]: `equal` and `equivalent` denote the same value. -/
theorem equal_equiv : equal = equivalent := rfl

/-- The values produced by the exposition-only constructor. -/
def Valid (v : StrongOrdering) : Prop := v = less ∨ v = equivalent ∨ v = greater

theorem valid_ofOrd (o : Ord) : Valid (ofOrd o) := by
  cases o <;> simp [ofOrd, less, equivalent, greater, Valid]

theorem valid_iff (v : StrongOrdering) : Valid v ↔ v.value = -1 ∨ v.value = 0 ∨ v.value = 1 := by
  constructor
  · intro h
    rcases h with rfl | rfl | rfl <;> decide
  · intro h
    cases v with | mk val =>
    dsimp only [] at h ⊢
    rcases h with e | e | e
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inl rfl)
    · rw [e]; exact Or.inr (Or.inr rfl)

/-- Classification by the sign of `value`. -/
def classify (v : StrongOrdering) : Ord := Ord.ofSign v.value

theorem classify_ofOrd (o : Ord) : classify (ofOrd o) = o := by
  simp [classify, ofOrd, Ord.ofSign_int]

/-- `operator==(v, @)`: `v.value == 0`. -/
def eq0 (v : StrongOrdering) : Bool := v.value == 0
/-- `operator<(v, @)`: `v.value < 0`. -/
def lt0 (v : StrongOrdering) : Bool := v.value < 0
/-- `operator>(v, @)`: `v.value > 0`. -/
def gt0 (v : StrongOrdering) : Bool := v.value > 0
/-- `operator<=(v, @)`: `v.value <= 0`. -/
def le0 (v : StrongOrdering) : Bool := v.value <= 0
/-- `operator>=(v, @)`: `v.value >= 0`. -/
def ge0 (v : StrongOrdering) : Bool := v.value >= 0
/-- `operator<(@, v)`: `0 < v.value`. -/
def ltR (v : StrongOrdering) : Bool := 0 < v.value
/-- `operator>(@, v)`: `0 > v.value`. -/
def gtR (v : StrongOrdering) : Bool := 0 > v.value
/-- `operator<=(@, v)`: `0 <= v.value`. -/
def leR (v : StrongOrdering) : Bool := 0 <= v.value
/-- `operator>=(@, v)`: `0 >= v.value`. -/
def geR (v : StrongOrdering) : Bool := 0 >= v.value
/-- `operator<=>(v, @)`: returns `v`. -/
def spaceshipLeft (v : StrongOrdering) : StrongOrdering := v
/-- `operator<=>(@, v)`: `v < 0 ? greater : v > 0 ? less : v`. -/
def spaceshipRight (v : StrongOrdering) : StrongOrdering :=
  if v.lt0 then greater else if v.gt0 then less else v
/-- Defaulted `operator==(v, w)`. -/
def eq (v w : StrongOrdering) : Bool := v.value == w.value
/-- `operator!=(v, w)`. -/
def ne (v w : StrongOrdering) : Bool := !(v.eq w)
/-- Conversion `operator weak_ordering() const`. -/
def toWeak (v : StrongOrdering) : WeakOrdering :=
  if v.value == 0 then WeakOrdering.equivalent
  else if v.value < 0 then WeakOrdering.less else WeakOrdering.greater
/-- Conversion `operator partial_ordering() const`. -/
def toPartial (v : StrongOrdering) : PartialOrdering :=
  if v.value == 0 then PartialOrdering.equivalent
  else if v.value < 0 then PartialOrdering.less else PartialOrdering.greater

theorem ltR_eq_gt0 (v : StrongOrdering) : v.ltR = v.gt0 := by
  simp [ltR, gt0]

theorem gtR_eq_lt0 (v : StrongOrdering) : v.gtR = v.lt0 := by
  simp [gtR, lt0]

theorem leR_eq_ge0 (v : StrongOrdering) : v.leR = v.ge0 := by
  simp [leR, ge0]

theorem geR_eq_le0 (v : StrongOrdering) : v.geR = v.le0 := by
  simp [geR, le0]

theorem lt0_not_ge0 (v : StrongOrdering) : v.lt0 = !v.ge0 := by simp [lt0, ge0, Int.lt_zero_not_ge]

theorem gt0_not_le0 (v : StrongOrdering) : v.gt0 = !v.le0 := by simp [gt0, le0, Int.gt_zero_not_le]

theorem le0_not_gt0 (v : StrongOrdering) : v.le0 = !v.gt0 := by simp [le0, gt0, Int.le_zero_not_gt]

theorem ge0_not_lt0 (v : StrongOrdering) : v.ge0 = !v.lt0 := by simp [ge0, lt0, Int.ge_zero_not_lt]

theorem le0_eq_lt_or_eq (v : StrongOrdering) : v.le0 = (v.lt0 || v.eq0) := by
  unfold le0 lt0 eq0
  rcases Int.lt_or_eq_or_gt v.value with h | h | h
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.lt_zero_props v.value h
    simp [decide_eq_true_eq, CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.eq_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p4]
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.gt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]

theorem ge0_eq_gt_or_eq (v : StrongOrdering) : v.ge0 = (v.gt0 || v.eq0) := by
  unfold ge0 gt0 eq0
  rcases Int.lt_or_eq_or_gt v.value with h | h | h
  · obtain ⟨p1, p2, p3, _, p5⟩ := Int.lt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p5]
  · obtain ⟨p1, p2, p3, _, p5⟩ := Int.eq_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p5]
  · obtain ⟨p1, p2, p3, _, p5⟩ := Int.gt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p5]

/-- Every operator is decided by the classification. -/
theorem lt0_iff (v : StrongOrdering) : v.lt0 = (v.classify = .less) := by
  simp [lt0, classify, Ord.ofSign_lt]

theorem eq0_iff (v : StrongOrdering) : v.eq0 = (v.classify = .equal) := by
  simp [eq0, classify, Ord.ofSign_eq]

theorem gt0_iff (v : StrongOrdering) : v.gt0 = (v.classify = .greater) := by
  simp [gt0, classify, Ord.ofSign_gt]

/-- Exactly one of `less`, `equivalent`, `greater` holds for a valid value. -/
theorem valid_cases (v : StrongOrdering) (h : Valid v) :
    (v = less ∧ v.lt0) ∨ (v = equivalent ∧ v.eq0) ∨ (v = greater ∧ v.gt0) := by
  rcases h with rfl | rfl | rfl <;>
    simp [eq0, lt0, gt0, less, equivalent, greater, ofOrd] <;> decide

theorem eq_of_valid {v w : StrongOrdering} (hv : Valid v) (hw : Valid w) : v.eq w = true ↔ v = w := by
  simp only [eq, decide_eq_true_eq]
  rcases (valid_iff v).mp hv with e | e | e <;> rcases (valid_iff w).mp hw with e' | e' | e' <;>
    cases v <;> cases w <;> simp [e, e']

theorem spaceshipRight_ofOrd (o : Ord) : spaceshipRight (ofOrd o) = ofOrd o.swap := by
  cases o <;> decide

theorem spaceshipRight_involution (v : StrongOrdering) (h : Valid v) :
    spaceshipRight (spaceshipRight v) = v := by
  rcases h with rfl | rfl | rfl
  · rw [less, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]
  · rw [equivalent, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]
  · rw [greater, spaceshipRight_ofOrd, spaceshipRight_ofOrd, Ord.swap_swap]

/-- `operator<=>(@, v)` is the identity exactly for `equivalent`. -/
theorem spaceshipRight_eq_self_iff (v : StrongOrdering) (h : Valid v) :
    v.spaceshipRight = v ↔ v = equivalent := by
  rcases h with rfl | rfl | rfl <;>
    simp only [spaceshipRight_ofOrd, less, equivalent, greater, ofOrd, Ord.swap] <;> decide

theorem toWeak_eq_ofOrd (v : StrongOrdering) : v.toWeak = WeakOrdering.ofOrd v.classify := by
  unfold toWeak classify
  rcases Int.lt_or_eq_or_gt v.value with h | h | h
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.lt_zero_props v.value h
    simp [decide_eq_true_eq, CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
    rw [(Ord.ofSign_lt_iff v.value).mpr p1]; rfl
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.eq_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p4]
    exact congrArg _ rfl
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.gt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
    rw [(Ord.ofSign_gt_iff v.value).mpr p1]; rfl

theorem toPartial_eq_ofOrd (v : StrongOrdering) : v.toPartial = PartialOrdering.ofOrd v.classify := by
  unfold toPartial classify
  rcases Int.lt_or_eq_or_gt v.value with h | h | h
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.lt_zero_props v.value h
    simp [decide_eq_true_eq, CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
    rw [(Ord.ofSign_lt_iff v.value).mpr p1]; rfl
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.eq_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_true_iff, p1, p2, p3, p4]
    exact congrArg _ rfl
  · obtain ⟨p1, p2, p3, p4, _⟩ := Int.gt_zero_props v.value h
    simp [decide_eq_true_eq, decide_eq_false_iff', CppStd.Support.Part03.Int.beq_false_iff, p1, p2, p3, p4]
    rw [(Ord.ofSign_gt_iff v.value).mpr p1]; rfl

/-- The conversions commute: `strong_ordering` to `partial_ordering` is the
composition of the conversions to `weak_ordering` and from there. -/
theorem toPartial_eq_toWeak_toPartial (v : StrongOrdering) :
    v.toPartial = v.toWeak.toPartial := by
  rw [toPartial_eq_ofOrd, toWeak_eq_ofOrd, WeakOrdering.toPartial_eq_ofOrd, WeakOrdering.classify_ofOrd]

/-- All comparisons with `0` are preserved by both conversions. -/
theorem toWeak_lt0 (v : StrongOrdering) : v.toWeak.lt0 = v.lt0 := by
  rw [toWeak_eq_ofOrd, ← Bool.coe_iff_coe, WeakOrdering.lt0_iff, WeakOrdering.classify_ofOrd,
    lt0_iff v]

theorem toWeak_eq0 (v : StrongOrdering) : v.toWeak.eq0 = v.eq0 := by
  rw [toWeak_eq_ofOrd, ← Bool.coe_iff_coe, WeakOrdering.eq0_iff, WeakOrdering.classify_ofOrd,
    eq0_iff v]

theorem toWeak_gt0 (v : StrongOrdering) : v.toWeak.gt0 = v.gt0 := by
  rw [toWeak_eq_ofOrd, ← Bool.coe_iff_coe, WeakOrdering.gt0_iff, WeakOrdering.classify_ofOrd,
    gt0_iff v]

theorem toWeak_le0 (v : StrongOrdering) : v.toWeak.le0 = v.le0 := by
  rw [WeakOrdering.le0_eq_lt_or_eq v.toWeak, toWeak_lt0, toWeak_eq0, le0_eq_lt_or_eq v]

theorem toWeak_ge0 (v : StrongOrdering) : v.toWeak.ge0 = v.ge0 := by
  rw [WeakOrdering.ge0_eq_gt_or_eq v.toWeak, toWeak_gt0, toWeak_eq0, ge0_eq_gt_or_eq v]

theorem toPartial_lt0 (v : StrongOrdering) : v.toPartial.lt0 = v.lt0 := by
  rw [toPartial_eq_toWeak_toPartial, WeakOrdering.toPartial_lt0, toWeak_lt0]

theorem toPartial_eq0 (v : StrongOrdering) : v.toPartial.eq0 = v.eq0 := by
  rw [toPartial_eq_toWeak_toPartial, WeakOrdering.toPartial_eq0, toWeak_eq0]

theorem toPartial_gt0 (v : StrongOrdering) : v.toPartial.gt0 = v.gt0 := by
  rw [toPartial_eq_toWeak_toPartial, WeakOrdering.toPartial_gt0, toWeak_gt0]

theorem toPartial_le0 (v : StrongOrdering) : v.toPartial.le0 = v.le0 := by
  rw [toPartial_eq_toWeak_toPartial, WeakOrdering.toPartial_le0, toWeak_le0]

theorem toPartial_ge0 (v : StrongOrdering) : v.toPartial.ge0 = v.ge0 := by
  rw [toPartial_eq_toWeak_toPartial, WeakOrdering.toPartial_ge0, toWeak_ge0]

/-- [cmp.categories.pre]/2: `strong_ordering` corresponds to a total ordering.
On valid values, the order induced by `value` is a total order with
`equal` as its equality. -/
def cmp (v w : StrongOrdering) : Ordering := Ord.toOrdering (Ord.ofSign (v.value - w.value))

theorem cmp_trichotomy (v w : StrongOrdering) (hv : Valid v) (hw : Valid w) :
    cmp v w = .lt ∨ cmp v w = .eq ∨ cmp v w = .gt := by
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp only [cmp, less, equivalent, greater, ofOrd, Ord.int, Ord.ofSign, Ord.toOrdering] <;> decide

theorem cmp_eq_iff (v w : StrongOrdering) (hv : Valid v) (hw : Valid w) :
    cmp v w = .eq ↔ v = w := by
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp [cmp, less, equivalent, greater, Ord.ofSign, Ord.toOrdering, Ord.int,
      StrongOrdering.mk.injEq] <;> decide

theorem cmp_lt_iff (v w : StrongOrdering) (hv : Valid v) (hw : Valid w) :
    cmp v w = .lt ↔ v.value < w.value := by
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp [cmp, less, equivalent, greater, Ord.ofSign, Ord.toOrdering, Ord.int] <;> decide

theorem cmp_trans (a b c : StrongOrdering) (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (h1 : cmp a b = .lt) (h2 : cmp b c = .lt) : cmp a c = .lt := by
  have h3 := (cmp_lt_iff a b ha hb).mp h1
  have h4 := (cmp_lt_iff b c hb hc).mp h2
  exact (cmp_lt_iff a c ha hc).mpr (by omega)

/-- `equal` (equality of the total order) agrees with defaulted
`operator==` on valid values. -/
theorem cmp_eq_eq0_iff (v w : StrongOrdering) (hv : Valid v) (hw : Valid w) :
    cmp v w = .eq ↔ v.eq w = true := by
  rw [cmp_eq_iff v w hv hw]
  exact (eq_of_valid hv hw).symm

end StrongOrdering

end CppStd.Support.Part03
