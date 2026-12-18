import CppStd.Strings.Part01.StringView.Ops

/-!
# [string.view.comparison], [string.view.io], [string.view.hash],
# [string.view.literals]

Draft: `source/strings.tex`, lines 1622–1771.
-/

namespace CppStd.Strings.Part01

variable (X : Traits) (m : Mem X.char_type)

/-! ## [string.view.comparison] Non-member comparison functions -/

/-- The six comparison operators of [string.view.comparison]. -/
inductive CompareOp where
  /-- `operator==`. -/
  | eq
  /-- `operator!=`. -/
  | ne
  /-- `operator<`. -/
  | lt
  /-- `operator>`. -/
  | gt
  /-- `operator<=`. -/
  | le
  /-- `operator>=`. -/
  | ge
  deriving Repr, DecidableEq, Inhabited

/-- [string.view.comparison]/1–6: every operator is defined through
`lhs.compare(rhs)`: `==` is `compare == 0`, `!=` is `compare != 0`, `<` is
`compare < 0`, `>` is `compare > 0`, `<=` is `compare <= 0`, `>=` is
`compare >= 0`. All are `noexcept`. -/
def StringView.compareOp (op : CompareOp) (lhs rhs : StringView X.char_type) : Bool :=
  let r := lhs.compare X m rhs
  match op with
  | .eq => decide (r = 0)
  | .ne => decide (r ≠ 0)
  | .lt => decide (r < 0)
  | .gt => decide (0 < r)
  | .le => decide (r ≤ 0)
  | .ge => decide (0 ≤ r)

theorem StringView.compareOp_eq (lhs rhs : StringView X.char_type) :
    lhs.compareOp X m .eq rhs = (lhs.viewEq X m rhs) := by
  simp [StringView.compareOp, StringView.viewEq]

theorem StringView.compareOp_ne (lhs rhs : StringView X.char_type) :
    lhs.compareOp X m .ne rhs = !lhs.compareOp X m .eq rhs := by
  simp [StringView.compareOp]

theorem StringView.compareOp_lt_iff (lhs rhs : StringView X.char_type) :
    lhs.compareOp X m .lt rhs = true ↔ lhs.compare X m rhs < 0 := by
  simp [StringView.compareOp]

theorem StringView.compareOp_gt_iff (lhs rhs : StringView X.char_type) :
    lhs.compareOp X m .gt rhs = true ↔ 0 < lhs.compare X m rhs := by
  simp [StringView.compareOp]

theorem StringView.compareOp_le_iff (lhs rhs : StringView X.char_type) :
    lhs.compareOp X m .le rhs = true ↔ lhs.compare X m rhs ≤ 0 := by
  simp [StringView.compareOp]

theorem StringView.compareOp_ge_iff (lhs rhs : StringView X.char_type) :
    lhs.compareOp X m .ge rhs = true ↔ 0 ≤ lhs.compare X m rhs := by
  simp [StringView.compareOp]

/-- `operator==` is an equivalence relation on views with the same memory
(follows from `compare` being 0 on equal lengths and `traits::compare`
being 0 only on equal elements, [char.traits.req]). -/
theorem StringView.compareOp_eq_refl (hr : ∀ p n, X.compare m p p n = 0) (v : StringView X.char_type) :
    v.compareOp X m .eq v = true := by
  simp [StringView.compareOp, StringView.compare, hr]

/-- The result of the three-way comparison operator. -/
inductive Ordering where
  /-- `less`. -/
  | lt
  /-- `equal`. -/
  | eq
  /-- `greater`. -/
  | gt
  deriving Repr, DecidableEq, Inhabited

/-- A comparison category type ([cmp.concept]): `strong_ordering`,
`weak_ordering`, `partial_ordering`, ... The requirement is owned by
[cmp.concept] and modelled through `Lang`. -/
structure ComparisonCategoryType (L : Lang) where
  /-- The category type `R`. -/
  category : CppType
  /-- `R` denotes a comparison category type ([cmp.categories]). -/
  isCategory : L.isComparisonCategory category

/-- `traits::comparison_category` when it is valid and denotes a type;
`none` when it is not, in which case `weak_ordering` is used. The `mandates`
of [string.view.comparison] requires `R` to be a comparison category type. -/
def comparisonCategoryOf (L : Lang) (traitsCategory : Option CppType)
    (h : ∀ R, traitsCategory = some R → L.isComparisonCategory R) :
    ComparisonCategoryType L :=
  match traitsCategory with
  | some R => ⟨R, h R rfl⟩
  | none => ⟨L.weakOrdering, L.weakOrderingIsCategory⟩

theorem comparisonCategoryOf_npos (L : Lang) :
    comparisonCategoryOf L none (fun R h => absurd h (by simp)) =
      ⟨L.weakOrdering, L.weakOrderingIsCategory⟩ := by
  simp [comparisonCategoryOf]

/-- [string.view.comparison]/2: `operator<=>` returns
`static_cast<R>(lhs.compare(rhs) <=> 0)` where `R` is
`traits::comparison_category` if valid, otherwise `weak_ordering`. -/
def StringView.spaceship (lhs rhs : StringView X.char_type) : Ordering :=
  let r := lhs.compare X m rhs
  if r < 0 then .lt else if r = 0 then .eq else .gt

theorem StringView.spaceship_lt_iff (lhs rhs : StringView X.char_type) :
    lhs.spaceship X m rhs = .lt ↔ lhs.compare X m rhs < 0 := by
  simp only [StringView.spaceship]
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    constructor
    · intro hc
      split at hc <;> exact absurd hc (by simp)
    · intro hr; exact absurd hr h

theorem StringView.spaceship_eq_iff (lhs rhs : StringView X.char_type) :
    lhs.spaceship X m rhs = .eq ↔ lhs.compare X m rhs = 0 := by
  simp only [StringView.spaceship]
  split
  · rename_i h
    constructor
    · intro hc; exact absurd hc (by simp)
    · intro hr; exact absurd hr (Int.ne_of_lt h)
  · rename_i h
    split
    · rename_i h2; exact ⟨fun _ => h2, fun _ => rfl⟩
    · rename_i h2
      constructor
      · intro hc; exact absurd hc (by simp)
      · intro hr; exact absurd hr h2

theorem StringView.spaceship_gt_iff (lhs rhs : StringView X.char_type) :
    lhs.spaceship X m rhs = .gt ↔ 0 < lhs.compare X m rhs := by
  simp only [StringView.spaceship]
  split
  · rename_i h
    constructor
    · intro hc; exact absurd hc (by simp)
    · intro hr; omega
  · rename_i h
    split
    · rename_i h2
      constructor
      · intro hc; exact absurd hc (by simp)
      · intro hr; rw [h2] at hr; exact absurd hr (by simp)
    · rename_i h2; exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- The three-way operator agrees with the binary operators. -/
theorem StringView.spaceship_agrees (lhs rhs : StringView X.char_type) :
    (lhs.spaceship X m rhs = .lt ↔ lhs.compareOp X m .lt rhs = true) ∧
      (lhs.spaceship X m rhs = .eq ↔ lhs.compareOp X m .eq rhs = true) ∧
      (lhs.spaceship X m rhs = .gt ↔ lhs.compareOp X m .gt rhs = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [StringView.spaceship_lt_iff, StringView.compareOp_lt_iff]
  · rw [StringView.spaceship_eq_iff, StringView.compareOp_eq, StringView.viewEq, decide_eq_true_eq]
  · rw [StringView.spaceship_gt_iff, StringView.compareOp_gt_iff]

/-! ## [string.view.io] `operator<<` -/

/-- Padding for a formatted output function ([ostream.formatted.reqmts]): with
`adjustfield` the sequence is extended to the width `n`, either as a prefix or
a suffix. -/
structure Padding (C : Type) where
  /-- `pad n seq`: the padded sequence. -/
  pad : Nat → List C → List C
  /-- The padded sequence has length `max n (seq.length)`. -/
  length : ∀ n l, (pad n l).length = max n l.length
  /-- The padded sequence is `seq` with a prefix or a suffix of fill
  characters added. -/
  prefix_or_suffix : ∀ n l, (∃ pre, pad n l = pre ++ l) ∨ (∃ suf, pad n l = l ++ suf)

/-- An output stream `basic_ostream<charT, traits>` for the inserter: it has a
`width()` and an `sputn` on its stream buffer. -/
structure OutputStream (C : Type) where
  /-- `os.width()`. -/
  width : Nat
  /-- `os.rdbuf()->sputn(seq, n)`: returns the number of characters written. -/
  sputn : List C → Nat → Nat

/-- [string.view.io]/1: `operator<<` forms `seq` from `[str.begin(), str.end())`,
pads it, inserts it as if by `os.rdbuf()->sputn(seq, n)` with `n` the larger of
`os.width()` and `str.size()`, then calls `os.width(0)`. -/
def StringView.output (X : Traits) (m : Mem X.char_type) (p : Padding X.char_type)
    (os : OutputStream X.char_type) (v : StringView X.char_type) :
    OutputStream X.char_type × Nat :=
  let n := max os.width v.size
  let k := os.sputn (p.pad os.width (v.elements m)) n
  (⟨0, os.sputn⟩, k)

/-- The stream is left with `width() == 0` ([string.view.io]/1). -/
theorem StringView.output_width_zero (p : Padding X.char_type) (os : OutputStream X.char_type)
    (v : StringView X.char_type) : (StringView.output X m p os v).1.width = 0 := rfl

/-- The number of characters inserted is `n`, the larger of `os.width()` and
`str.size()`, and the sequence inserted is the padded `seq`. -/
theorem StringView.output_count (p : Padding X.char_type) (os : OutputStream X.char_type)
    (v : StringView X.char_type) :
    (StringView.output X m p os v).2 = os.sputn (p.pad os.width (v.elements m)) (max os.width v.size) := rfl

/-- The padded sequence has length `n`. -/
theorem StringView.output_length (p : Padding X.char_type) (os : OutputStream X.char_type)
    (v : StringView X.char_type) :
    (p.pad os.width (v.elements m)).length = max os.width v.size := by
  rw [← StringView.elements_length]
  exact p.length _ _

/-! ## [string.view.hash] Hash support -/

/-- Hash support for the five `basic_string_view` typedef-names: the
specializations `hash<string_view>`, ... are enabled ([unord.hash]), which is
modelled by the existence of this function object for each specialization. -/
structure ViewHash (C : Type) where
  /-- `hash<basic_string_view<C>>{}(v)`. -/
  hash : Mem C → StringView C → Nat

/-- The hash value of a string view object is equal to the hash value of the
corresponding string object ([basic.string.hash]): both are determined by the
element sequence. -/
def ViewHash.ofElements (h : List C → Nat) : ViewHash C where
  hash := fun m v => h (v.elements m)

theorem ViewHash.ofElements_eq (h : List C → Nat) (m : Mem C) (v w : StringView C)
    (heq : v.elements m = w.elements m) :
    (ViewHash.ofElements h).hash m v = (ViewHash.ofElements h).hash m w := by
  simp [ViewHash.ofElements, heq]

/-! ## [string.view.literals] Suffix for `basic_string_view` literals -/

/-- `operator""sv(const charT* str, size_t len)` returns
`basic_string_view<charT>{str, len}`; `noexcept` and `constexpr`. -/
def svLiteral (C : Type) (str : Addr) (len : Nat) : StringView C :=
  StringView.ofPtrLen (C := C) str len

theorem svLiteral_eq (C : Type) (str : Addr) (len : Nat) :
    svLiteral C str len = ⟨str, len⟩ := rfl

/-- The literal operators of [string.view.literals] for the five character
types, all `noexcept`. -/
def svLiterals : List (CharTraitsSpecialization × String) :=
  [(.char, "string_view operator\"\"sv(const char*, size_t)"),
   (.char8T, "u8string_view operator\"\"sv(const char8_t*, size_t)"),
   (.char16T, "u16string_view operator\"\"sv(const char16_t*, size_t)"),
   (.char32T, "u32string_view operator\"\"sv(const char32_t*, size_t)"),
   (.wcharT, "wstring_view operator\"\"sv(const wchar_t*, size_t)")]

theorem svLiterals_all :
    svLiterals.map Prod.fst = CharTraitsSpecialization.all := by
  decide

end CppStd.Strings.Part01
