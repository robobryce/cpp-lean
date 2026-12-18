import CppStd.Core
import CppStd.Text.Part01.Locale.Syn
import CppStd.Text.Part01.Locale.Locale

/-!
# [locale.operators]/4–5: comparator requirements and the `std::sort` example

A locale used as a comparator predicate induces a strict weak ordering
([algorithms.requirements]) when its `collate` facet's `compare` is a total
order; `std::sort(v.begin(), v.end(), loc)` then leaves `v` sorted. The
example is run on insertion sort as a model of `std::sort`.
-/

namespace CppStd.Text.Part01

/-! ## [algorithms.requirements]: comparator predicates -/

/-- [algorithms.requirements]: `comp` induces a strict weak ordering on
`Eq`: irreflexive, transitive, and with transitive incomparability. -/
structure ComparatorPredicate (α : Type) (lt : α → α → Bool) : Prop where
  /-- `comp(x, x)` is `false`. -/
  irrefl (a : α) : lt a a = false
  /-- Transitivity of `comp`. -/
  trans {a b c : α} : lt a b = true → lt b c = true → lt a c = true
  /-- Incomparability (`!comp(a, b) && !comp(b, a)`) is transitive. -/
  incompTrans {a b c : α} : ¬ lt a b = true → ¬ lt b a = true →
      ¬ lt b c = true → ¬ lt c b = true → ¬ lt a c = true ∧ ¬ lt c a = true

/-- Asymmetry follows from irreflexivity and transitivity. -/
theorem ComparatorPredicate.asym {α : Type} {lt : α → α → Bool} (h : ComparatorPredicate α lt)
    {a b : α} (hab : lt a b = true) : lt b a = false := by
  cases hba : lt b a with
  | false => rfl
  | true => exact absurd (h.trans hab hba) (by rw [h.irrefl a]; simp)

/-- [algorithms.requirements]: in a strict weak ordering, `a < c` implies
`a < b` or `b < c` for every `b`. -/
theorem ComparatorPredicate.lt_or_lt {α : Type} {lt : α → α → Bool} (h : ComparatorPredicate α lt)
    (a b c : α) (hac : lt a c = true) : lt a b = true ∨ lt b c = true := by
  by_cases h1 : lt a b = true
  · exact Or.inl h1
  by_cases h2 : lt b c = true
  · exact Or.inr h2
  have h3 : ¬ lt b a = true := fun e => h2 (h.trans e hac)
  have h4 : ¬ lt c b = true := fun e => h1 (h.trans hac e)
  exact absurd hac (h.incompTrans h1 h3 h2 h4).1

/-- [algorithms.requirements]: a sequence is sorted with respect to `comp`
when `comp(*(it + 1), *it)` is `false` for every adjacent pair. -/
def IsSorted (lt : α → α → Bool) (l : List α) : Prop := l.Pairwise (fun a b => lt b a = false)

/-- The empty sequence is sorted. -/
theorem isSorted_nil (lt : α → α → Bool) : IsSorted lt [] := List.Pairwise.nil

/-- A one-element sequence is sorted. -/
theorem isSorted_singleton (lt : α → α → Bool) (a : α) : IsSorted lt [a] := by
  simp only [IsSorted, List.pairwise_singleton]

/-- [algorithms.requirements]: in a sorted sequence every later element
does not precede the head (incomparability of non-comparable pairs is
used). -/
theorem IsSorted.head {α : Type} {lt : α → α → Bool} (h : ComparatorPredicate α lt) :
    ∀ (l : List α) (y : α), IsSorted lt (y :: l) → ∀ b ∈ l, lt b y = false := by
  intro l
  induction l with
  | nil => intro y _ b hb; simp at hb
  | cons z l ih =>
      intro y hs b hb
      obtain ⟨hadj, hs'⟩ := List.pairwise_cons.1 hs
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hadj _ List.mem_cons_self
      · have hbz : lt b z = false := ih z hs' b hb
        cases hby : lt b y with
        | false => rfl
        | true =>
            rcases h.lt_or_lt b z y hby with hlt | hlt
            · exact absurd hlt (by rw [hbz]; simp)
            · exact absurd hlt (by rw [hadj z (by simp)]; simp)

/-! ## A model of `std::sort`: insertion sort -/

/-- Insert `x` before the first element that does not precede it. -/
def insertBy (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

/-- [alg.sort]: sorting by repeatedly inserting each element. -/
def insertionSortBy (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (insertionSortBy lt xs)

/-- Membership is preserved by insertion. -/
theorem mem_insertBy {α : Type} {lt : α → α → Bool} {x : α} {l : List α} {a : α} :
    a ∈ insertBy lt x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp only [insertBy, List.mem_singleton, List.not_mem_nil, or_false]
  | cons y ys ih =>
      simp only [insertBy]
      split
      · simp only [List.mem_cons]
      · simp only [List.mem_cons, ih, or_left_comm]

/-- The length is preserved by insertion. -/
theorem length_insertBy {α : Type} {lt : α → α → Bool} {x : α} {l : List α} :
    (insertBy lt x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
      simp only [insertBy]
      split
      · simp only [List.length_cons]
      · simp only [List.length_cons, ih, Nat.add_assoc]

/-- Inserting into a sorted sequence with a comparator predicate yields a
sorted sequence. -/
theorem insertBy_sorted {α : Type} {lt : α → α → Bool} (h : ComparatorPredicate α lt) (x : α) :
    ∀ l : List α, IsSorted lt l → IsSorted lt (insertBy lt x l) := by
  intro l
  induction l with
  | nil => intro _; exact isSorted_singleton lt x
  | cons y ys ih =>
      intro hs
      obtain ⟨hhead, hs'⟩ := List.pairwise_cons.1 hs
      simp only [insertBy]
      split
      · rename_i hxy
        refine List.pairwise_cons.2 ⟨?_, hs⟩
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h.asym hxy
        · cases hbx : lt b x with
          | false => rfl
          | true =>
              rcases h.lt_or_lt b y x hbx with hlt | hlt
              · exact absurd hlt (by rw [hhead b hb]; simp)
              · exact absurd hlt (by rw [h.asym hxy]; simp)
      · rename_i hxy
        have hxy' : lt x y = false := by
          cases hb : lt x y with
          | false => rfl
          | true => exact absurd hb hxy
        refine List.pairwise_cons.2 ⟨?_, ih hs'⟩
        intro b hb
        have hm := (mem_insertBy).1 hb
        rcases hm with rfl | hb
        · exact hxy'
        · exact hhead b hb

/-- [alg.sort]: sorting with a comparator predicate yields a sorted
sequence. -/
theorem insertionSortBy_sorted {α : Type} {lt : α → α → Bool} (h : ComparatorPredicate α lt)
    (l : List α) : IsSorted lt (insertionSortBy lt l) := by
  induction l with
  | nil => exact isSorted_nil lt
  | cons x xs ih => exact insertBy_sorted h x _ ih

/-- [alg.sort]: the sorted sequence contains exactly the elements of the
original. -/
theorem mem_insertionSortBy {α : Type} {lt : α → α → Bool} {l : List α} {a : α} :
    a ∈ insertionSortBy lt l ↔ a ∈ l := by
  induction l with
  | nil => simp only [insertionSortBy, List.not_mem_nil]
  | cons x xs ih => simp only [insertionSortBy, mem_insertBy, ih, List.mem_cons]

/-- [alg.sort]: the sorted sequence has the length of the original. -/
theorem length_insertionSortBy {α : Type} {lt : α → α → Bool} (l : List α) :
    (insertionSortBy lt l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [insertionSortBy, length_insertBy, List.length_cons, ih]

/-- Sorting depends only on the comparator's values. -/
theorem insertionSortBy_congr {α : Type} {lt lt' : α → α → Bool} (h : ∀ a b, lt a b = lt' a b)
    (l : List α) : insertionSortBy lt l = insertionSortBy lt' l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [insertionSortBy, ih]
      have hi : ∀ (x : α) (l : List α), insertBy lt x l = insertBy lt' x l := by
        intro x l
        induction l with
        | nil => rfl
        | cons y ys ih' =>
            simp only [insertBy, h x y, ih']
      exact hi x _

/-! ## [locale.operators]/2–4: the locale as a comparator -/

/-- [locale.operators]/2: the comparator `loc(s1, s2)`; when the locale has
no `collate<charT>` facet `use_facet` throws `bad_cast`, here `false`. -/
def Locale.comparator (l : Locale ω) (c : CharKind) (s₁ s₂ : List Char) : Bool :=
  (l.less c s₁ s₂).getD false

/-- [locale.operators]/2–3: with a `collate<charT>` facet, `loc(s1, s2)` is
`use_facet<std::collate<charT>>(*this).compare(s1, s2) < 0`. -/
theorem Locale.comparator_eq_compare (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (s₁ s₂ : List Char) :
    l.comparator c s₁ s₂ = (cmp s₁ s₂ == Ordering.lt) := by
  simp only [comparator, less_eq_compare l c cmp h, Option.getD_some]

/-- A total order on `compare`: what [facet.collate.members] requires of
`collate<charT>::compare` for the remark of [locale.operators]/4 to hold. -/
structure CollateTotalOrder (cmp : List Char → List Char → Ordering) : Prop where
  /-- `compare(s, s)` is `0`. -/
  refl (s : List Char) : cmp s s = .eq
  /-- Transitivity of the strict part. -/
  lt_trans : ∀ s₁ s₂ s₃, cmp s₁ s₂ = .lt → cmp s₂ s₃ = .lt → cmp s₁ s₃ = .lt
  /-- `compare(a, b) > 0` iff `compare(b, a) < 0`. -/
  gt_symm : ∀ a b, cmp a b = .gt → cmp b a = .lt
  /-- Equality of `compare` is symmetric. -/
  eq_symm : ∀ a b, cmp a b = .eq → cmp b a = .eq
  /-- Equality of `compare` is transitive. -/
  eq_trans : ∀ a b c, cmp a b = .eq → cmp b c = .eq → cmp a c = .eq

/-- Under a total order, two strings are incomparable iff `compare` is `0`. -/
theorem CollateTotalOrder.incomp_iff_eq {cmp : List Char → List Char → Ordering}
    (ho : CollateTotalOrder cmp) (a b : List Char) :
    (¬ (cmp a b == Ordering.lt) = true ∧ ¬ (cmp b a == Ordering.lt) = true) ↔ cmp a b = .eq := by
  constructor
  · rintro ⟨h₁, h₂⟩
    cases h : cmp a b with
    | lt => exact absurd (by rw [h]; rfl) h₁
    | eq => rfl
    | gt =>
        have hlt := ho.gt_symm a b h
        rw [hlt] at h₂
        simp at h₂
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [heq]; decide
    · rw [ho.eq_symm a b heq]; decide

/-- [locale.operators]/3–4: a collate facet whose `compare` is a total order
makes the locale meet the requirements for a comparator predicate. -/
theorem Locale.comparatorPredicate (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (ho : CollateTotalOrder cmp) :
    ComparatorPredicate (List Char) (l.comparator c) := by
  have hcmp := l.comparator_eq_compare c cmp h
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [hcmp, ho.refl a]
    decide
  · intro a b c hab hbc
    simp only [hcmp, beq_iff_eq] at hab hbc ⊢
    exact ho.lt_trans a b c hab hbc
  · intro a b c h₁ h₂ h₃ h₄
    have h₁' : ¬ (cmp a b == Ordering.lt) = true := by rw [hcmp] at h₁; exact h₁
    have h₂' : ¬ (cmp b a == Ordering.lt) = true := by rw [hcmp] at h₂; exact h₂
    have h₃' : ¬ (cmp b c == Ordering.lt) = true := by rw [hcmp] at h₃; exact h₃
    have h₄' : ¬ (cmp c b == Ordering.lt) = true := by rw [hcmp] at h₄; exact h₄
    have hab := (ho.incomp_iff_eq a b).1 ⟨h₁', h₂'⟩
    have hbc := (ho.incomp_iff_eq b c).1 ⟨h₃', h₄'⟩
    obtain ⟨fac, fca⟩ := (ho.incomp_iff_eq a c).2 (ho.eq_trans a b c hab hbc)
    refine ⟨?_, ?_⟩
    · rw [hcmp]; exact fac
    · rw [hcmp]; exact fca

/-! ## [locale.operators]/5: the `std::sort` example -/

/-- [locale.operators]/5: `std::sort(v.begin(), v.end(), loc)` sorts `v`
with the locale as comparator; without a `collate<charT>` facet the
comparator throws `bad_cast` at the first comparison. -/
def Locale.sortWithLocale (l : Locale ω) (c : CharKind) (v : List (List Char)) :
    Except Locale.LocaleError (List (List Char)) :=
  match l.facet? (.collate c) with
  | some (.collate _ cmp) => .ok (insertionSortBy (fun a b => cmp a b == Ordering.lt) v)
  | _ => .error .badCast

/-- The sort of a locale with a `collate` facet is insertion sort with the
locale's comparator. -/
theorem Locale.sortWithLocale_eq (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (v : List (List Char)) :
    l.sortWithLocale c v = .ok (insertionSortBy (l.comparator c) v) := by
  simp only [sortWithLocale, h]
  exact congrArg _ (insertionSortBy_congr (fun a b => (l.comparator_eq_compare c cmp h a b).symm) v)

/-- [alg.sort], [locale.operators]/4–5: with a total-order `compare`, the
sorted vector is sorted by the locale. -/
theorem Locale.sortWithLocale_sorted (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (ho : CollateTotalOrder cmp)
    (v : List (List Char)) : ∃ v', l.sortWithLocale c v = .ok v' ∧ IsSorted (l.comparator c) v' :=
  ⟨_, l.sortWithLocale_eq c cmp h v, insertionSortBy_sorted (l.comparatorPredicate c cmp h ho) v⟩

/-- [alg.sort]: the sorted vector is a permutation of the original. -/
theorem Locale.sortWithLocale_mem (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (v : List (List Char)) (s : List Char) :
    ∃ v', l.sortWithLocale c v = .ok v' ∧ (s ∈ v' ↔ s ∈ v) :=
  ⟨_, l.sortWithLocale_eq c cmp h v, mem_insertionSortBy⟩

/-- [alg.sort]: the sorted vector has the size of the original. -/
theorem Locale.sortWithLocale_length (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (v : List (List Char)) :
    ∃ v', l.sortWithLocale c v = .ok v' ∧ v'.length = v.length :=
  ⟨_, l.sortWithLocale_eq c cmp h v, length_insertionSortBy v⟩

/-- Without a `collate<charT>` facet the comparator's `use_facet` throws. -/
theorem Locale.sortWithLocale_missing (l : Locale ω) (c : CharKind) (h : l.facet? (.collate c) = none)
    (v : List (List Char)) : l.sortWithLocale c v = .error .badCast := by
  simp only [sortWithLocale, h]

/-! ### The example's collate facet -/

/-- Comparison of `Nat` keys, the `compare` of a toy `collate` facet that
orders strings by a numeric key. -/
def natCompare : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | a + 1, b + 1 => natCompare a b

theorem natCompare_refl (a : Nat) : natCompare a a = .eq := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [natCompare, ih]

theorem natCompare_eq_symm : ∀ {a b : Nat}, natCompare a b = .eq → natCompare b a = .eq := by
  intro a
  induction a with
  | zero => intro b h; cases b with | zero => rfl | succ b => simp [natCompare] at h
  | succ a ih =>
      intro b h
      cases b with
      | zero => simp [natCompare] at h
      | succ b => simpa only [natCompare] using ih (by simpa only [natCompare] using h)

theorem natCompare_gt_symm : ∀ {a b : Nat}, natCompare a b = .gt → natCompare b a = .lt := by
  intro a
  induction a with
  | zero => intro b h; cases b with | zero => simp [natCompare] at h | succ b => simp [natCompare] at h
  | succ a ih =>
      intro b h
      cases b with
      | zero => simp [natCompare]
      | succ b => simpa only [natCompare] using ih (by simpa only [natCompare] using h)

theorem natCompare_lt_trans : ∀ {a b c : Nat}, natCompare a b = .lt → natCompare b c = .lt → natCompare a c = .lt := by
  intro a
  induction a with
  | zero =>
      intro b c h₁ h₂
      cases b with
      | zero => simp [natCompare] at h₁
      | succ b =>
          cases c with
          | zero => simp [natCompare] at h₂
          | succ c => rfl
  | succ a ih =>
      intro b c h₁ h₂
      cases b with
      | zero => simp [natCompare] at h₁
      | succ b =>
          cases c with
          | zero => simp [natCompare] at h₂
          | succ c => exact ih (by simpa only [natCompare] using h₁) (by simpa only [natCompare] using h₂)

theorem natCompare_eq_trans : ∀ {a b c : Nat}, natCompare a b = .eq → natCompare b c = .eq → natCompare a c = .eq := by
  intro a
  induction a with
  | zero =>
      intro b c h₁ h₂
      cases b with
      | zero => cases c with | zero => rfl | succ c => simp [natCompare] at h₂
      | succ b => simp [natCompare] at h₁
  | succ a ih =>
      intro b c h₁ h₂
      cases b with
      | zero => simp [natCompare] at h₁
      | succ b =>
          cases c with
          | zero => simp [natCompare] at h₂
          | succ c => exact ih (by simpa only [natCompare] using h₁) (by simpa only [natCompare] using h₂)

/-- A `collate` facet that orders strings by length. -/
def lengthCompare (s₁ s₂ : List Char) : Ordering := natCompare s₁.length s₂.length

/-- Ordering by a `Nat` key is a total order. -/
theorem keyCompare_totalOrder (key : List Char → Nat) :
    CollateTotalOrder (fun a b => natCompare (key a) (key b)) where
  refl s := natCompare_refl (key s)
  lt_trans _ _ _ h₁ h₂ := natCompare_lt_trans h₁ h₂
  gt_symm _ _ h := natCompare_gt_symm h
  eq_symm _ _ h := natCompare_eq_symm h
  eq_trans _ _ _ h₁ h₂ := natCompare_eq_trans h₁ h₂

/-- [locale.operators]/5: the locale `loc` of the example, with a collate
facet ordering strings by length. -/
def exampleLocale : Locale Unit :=
  ⟨[(.collate .char, .collate (.collate .char) lengthCompare)], none⟩

/-- [locale.operators]/5: `std::sort(v.begin(), v.end(), loc)` collates
`{"pear", "fig", "apple"}` by string length. -/
example : exampleLocale.sortWithLocale .char ["pear".toList, "fig".toList, "apple".toList]
    = .ok ["fig".toList, "pear".toList, "apple".toList] := by
  simp only [Locale.sortWithLocale, exampleLocale, Locale.facet?, Locale.lookupFacet, ite_true]
  rfl

/-- The example's sort leaves the vector sorted by the locale. -/
example : IsSorted (exampleLocale.comparator .char) ["fig".toList, "pear".toList, "apple".toList] := by
  refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, isSorted_singleton _ _⟩⟩
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · decide
    · obtain ⟨rfl⟩ := List.mem_singleton.1 hb
      decide
  · intro b hb
    obtain ⟨rfl⟩ := List.mem_singleton.1 hb
    decide

end CppStd.Text.Part01
