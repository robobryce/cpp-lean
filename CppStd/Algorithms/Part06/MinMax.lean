import CppStd.Algorithms.Part06.Common

/-!
# [alg.min.max] Minimum and maximum

`std::min`, `std::max`, `std::minmax` (two-argument and over a range),
`std::min_element`, `std::max_element`, `std::minmax_element`, and their
`ranges::` counterparts. A range `[first, last)` is modeled by the list of its
elements; an iterator into it by a position `k < length`.
-/

namespace CppStd.Algorithms.Part06

variable {α : Type}

/-! ## Synopsis entries -/

/-- Namespace of an overload. -/
inductive Ns where
  | std
  | ranges
  deriving Repr, DecidableEq, Inhabited

/-- Constraints named in the synopses of this unit; each is a library concept
or Cpp17 requirement owned by the subclause named in its docstring. -/
inductive Constraint where
  /-- [cpp17.lessthancomparable]. -/
  | lessThanComparable
  /-- [cpp17.copyconstructible]. -/
  | copyConstructible
  /-- [cpp17.copyassignable]. -/
  | copyAssignable
  /-- [cpp17.moveconstructible]. -/
  | moveConstructible
  /-- [cpp17.moveassignable]. -/
  | moveAssignable
  /-- [swappable.requirements] "ValueSwappable". -/
  | valueSwappable
  /-- `indirect_strict_weak_order<projected<I, Proj>>`. -/
  | indirectStrictWeakOrder
  /-- `indirect_strict_weak_order<projected<I1, Proj1>, projected<I2, Proj2>>`. -/
  | indirectStrictWeakOrder2
  /-- `sortable<I, Comp, Proj>`. -/
  | sortable
  /-- `copyable`. -/
  | copyable
  /-- `input_iterator`. -/
  | inputIterator
  /-- `input_range`. -/
  | inputRange
  /-- `forward_iterator`. -/
  | forwardIterator
  /-- `forward_range`. -/
  | forwardRange
  /-- `bidirectional_iterator`. -/
  | bidirectionalIterator
  /-- `bidirectional_range`. -/
  | bidirectionalRange
  /-- `random_access_iterator`. -/
  | randomAccessIterator
  /-- `sized_sentinel_for<I>`. -/
  | sizedSentinelFor
  /-- `sized_random_access_range`. -/
  | sizedRandomAccessRange
  /-- `indirectly_copyable_storable<iterator_t<R>, range_value_t<R>*>`. -/
  | indirectlyCopyableStorable
  /-- `input_or_output_iterator`. -/
  | inputOrOutputIterator
  /-- `sentinel_for<O>`. -/
  | sentinelFor
  /-- `weakly_incrementable`. -/
  | weaklyIncrementable
  /-- `indirectly_writable<O, const T&>`. -/
  | indirectlyWritable
  /-- `output_range<const T&>`. -/
  | outputRange
  deriving Repr, DecidableEq, Inhabited

/-- A template parameter of an overload with its constraint, if any. -/
structure TemplateParam where
  name : String
  constraint : Option Constraint
  deriving Repr, DecidableEq, Inhabited

/-- One overload of the synopsis: the signature of a specification. -/
structure Overload where
  ns : Ns
  params : List TemplateParam
  /-- Whether the overload takes an execution policy. -/
  exec : Bool := false
  /-- Whether the function is `constexpr`. -/
  isConstexpr : Bool := true
  /-- Whether `Compare`/`Comp` and `Proj` parameters are present. -/
  hasCompare : Bool := true
  hasProj : Bool := false
  deriving Repr, DecidableEq, Inhabited

def TemplateParam.t : TemplateParam := ⟨"T", none⟩
def TemplateParam.tLt : TemplateParam := ⟨"T", some .lessThanComparable⟩
def TemplateParam.tCopy : TemplateParam := ⟨"T", some .copyConstructible⟩
def TemplateParam.tCopyable : TemplateParam := ⟨"T", some .copyable⟩
def TemplateParam.cmp : TemplateParam := ⟨"Compare", none⟩
def TemplateParam.comp : TemplateParam := ⟨"Comp", some .indirectStrictWeakOrder⟩
def TemplateParam.proj : TemplateParam := ⟨"Proj", none⟩
def TemplateParam.forwardIt : TemplateParam := ⟨"ForwardIterator", none⟩
def TemplateParam.execPolicy : TemplateParam := ⟨"ExecutionPolicy", none⟩
/-- A constrained template parameter with the given name. -/
def TemplateParam.named (n : String) (c : Constraint) : TemplateParam := ⟨n, some c⟩

/-! ## Two-argument `min`, `max`, `minmax` ([alg.min.max]/1–4, /9–12, /17–20) -/

/-- `T` meets the Cpp17 `LessThanComparable` requirements ([cpp17.lessthancomparable]):
`a < b` yields a value convertible to `bool`; here the comparison is the
`Bool`-valued `lt`. -/
structure LessThanComparable (α : Type) : Type where
  lt : Comparator α

/-- `std::min(a, b)`, `std::min(a, b, comp)` ([alg.min.max]/2): "The smaller
value. Returns the first argument when the arguments are equivalent." -/
def min2 (comp : Comparator α) (a b : α) : α := if comp b a then b else a

/-- `std::max(a, b)`, `std::max(a, b, comp)` ([alg.min.max]/10): "The larger
value. Returns the first argument when the arguments are equivalent." -/
def max2 (comp : Comparator α) (a b : α) : α := if comp a b then b else a

/-- `std::minmax(a, b)` returns `pair<const T&, const T&>`; modeled by a pair. -/
abbrev Pair (α : Type) := α × α

/-- `std::minmax(a, b)`, `std::minmax(a, b, comp)` ([alg.min.max]/18):
`{b, a}` if `b` is smaller than `a`, and `{a, b}` otherwise. -/
def minmax2 (comp : Comparator α) (a b : α) : Pair α := if comp b a then (b, a) else (a, b)

/-- [alg.min.max]/3, /11, /19: "Exactly one comparison and two applications of
the projection, if any." Each of the two-argument algorithms is a single
`comp` application, which through a projection is two projections. -/
def twoArgComps : Nat := 1
def twoArgProjs : Nat := 2

theorem compareProj_two_projs (proj : Projection α β) (comp : Comparator β) (a b : α) :
    (compareProj proj comp a b = comp (proj a) (proj b)) ∧ twoArgProjs = 2 * twoArgComps :=
  ⟨rfl, rfl⟩

theorem min2_cases (comp : Comparator α) (a b : α) : min2 comp a b = a ∨ min2 comp a b = b := by
  unfold min2; split <;> simp

theorem min2_lt (comp : Comparator α) {a b : α} (h : comp b a = true) : min2 comp a b = b := by
  unfold min2; rw [h]; rfl

theorem min2_notLt (comp : Comparator α) {a b : α} (h : comp b a = false) : min2 comp a b = a := by
  unfold min2; rw [h]; rfl

/-- [alg.min.max]/2: nothing among the arguments is smaller than the result. -/
theorem min2_nothingSmaller (H : IsStrictWeakOrder comp) (a b : α) :
    comp a (min2 comp a b) = false ∧ comp b (min2 comp a b) = false := by
  cases h : comp b a with
  | true => rw [min2_lt comp h]; exact ⟨H.asymm h, IsStrictWeakOrder.irrefl H b⟩
  | false => rw [min2_notLt comp h]; exact ⟨IsStrictWeakOrder.irrefl H a, h⟩

/-- [alg.min.max]/2: "Returns the first argument when the arguments are equivalent." -/
theorem min2_equiv_first (_H : IsStrictWeakOrder comp) {a b : α} (h : Equiv comp a b) :
    min2 comp a b = a := min2_notLt comp h.2

/-- [alg.min.max]/2: the result is one of the arguments and, when the arguments
are not equivalent, it is the strictly smaller one. -/
theorem min2_smallest (comp : Comparator α) (a b : α) :
    min2 comp a b = a ∨ min2 comp a b = b := min2_cases comp a b

theorem max2_cases (comp : Comparator α) (a b : α) : max2 comp a b = a ∨ max2 comp a b = b := by
  unfold max2; split <;> simp

theorem max2_lt (comp : Comparator α) {a b : α} (h : comp a b = true) : max2 comp a b = b := by
  unfold max2; rw [h]; rfl

theorem max2_notLt (comp : Comparator α) {a b : α} (h : comp a b = false) : max2 comp a b = a := by
  unfold max2; rw [h]; rfl

/-- [alg.min.max]/10: nothing among the arguments is larger than the result. -/
theorem max2_nothingLarger (H : IsStrictWeakOrder comp) (a b : α) :
    comp (max2 comp a b) a = false ∧ comp (max2 comp a b) b = false := by
  cases h : comp a b with
  | true => rw [max2_lt comp h]; exact ⟨H.asymm h, IsStrictWeakOrder.irrefl H b⟩
  | false => rw [max2_notLt comp h]; exact ⟨IsStrictWeakOrder.irrefl H a, h⟩

theorem max2_equiv_first (_H : IsStrictWeakOrder comp) {a b : α} (h : Equiv comp a b) :
    max2 comp a b = a := max2_notLt comp h.1

theorem minmax2_lt (comp : Comparator α) {a b : α} (h : comp b a = true) :
    minmax2 comp a b = (b, a) := by unfold minmax2; rw [h]; rfl

theorem minmax2_notLt (comp : Comparator α) {a b : α} (h : comp b a = false) :
    minmax2 comp a b = (a, b) := by unfold minmax2; rw [h]; rfl

/-- [alg.min.max]/18: the pair is `{b, a}` if `b < a` and `{a, b}` otherwise. -/
theorem minmax2_spec (comp : Comparator α) (a b : α) :
    (comp b a = true ∧ minmax2 comp a b = (b, a)) ∨ (comp b a = false ∧ minmax2 comp a b = (a, b)) := by
  cases h : comp b a with
  | true => exact Or.inl ⟨rfl, minmax2_lt comp h⟩
  | false => exact Or.inr ⟨rfl, minmax2_notLt comp h⟩

/-- The first element of `minmax(a, b)` is `min(a, b)`. -/
theorem minmax2_fst (comp : Comparator α) (a b : α) : (minmax2 comp a b).1 = min2 comp a b := by
  cases h : comp b a with
  | true => rw [minmax2_lt comp h, min2_lt comp h]
  | false => rw [minmax2_notLt comp h, min2_notLt comp h]

/-- The second element of `minmax(a, b)` is `max(a, b)` when `a` and `b` are
not equivalent (when they are equivalent, `minmax` returns both arguments while
`min` and `max` both return the first). -/
theorem minmax2_snd (H : IsStrictWeakOrder comp) {a b : α} (h : ¬ Equiv comp a b) :
    (minmax2 comp a b).2 = max2 comp a b := by
  cases hb : comp b a with
  | true =>
    rw [minmax2_lt comp hb, max2_notLt comp (H.asymm hb)]
  | false =>
    rw [minmax2_notLt comp hb]
    cases hab : comp a b with
    | true => rw [max2_lt comp hab]
    | false => exact absurd ⟨hab, hb⟩ h

/-! ## Position-based helpers -/

variable {α : Type} [Inhabited α]

/-- `*i` for position `k` of the range `l` (junk beyond the end). -/
def nth (l : List α) (k : Nat) : α :=
  match l, k with
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nth xs k

/-- `ranges::min_element` / `std::min_element`: the scan of [alg.min.max]/24.
At each step the candidate `m` is compared with the element at position `k`;
on `comp *k *m` the candidate moves to `k`. -/
def minScan (comp : Comparator α) (l : List α) : Nat → List Nat → Nat
  | m, [] => m
  | m, k :: ks => minScan comp l (if comp (nth l k) (nth l m) then k else m) ks

/-- The number of comparisons `minScan` performs: one per examined position. -/
def minScanComps : List Nat → Nat
  | [] => 0
  | _ :: ks => 1 + minScanComps ks

/-- `std::min_element(first, last)` and `ranges::min_element(first, last)`:
the index of the result iterator (`last` is the length). -/
def minElementIdx (comp : Comparator α) (l : List α) : Nat :=
  minScan comp l 0 (List.range' 1 (l.length - 1))

/-- `comp(*p, *q)` for positions `p`, `q` of `l`. -/
def ltAt (comp : Comparator α) (l : List α) (p q : Nat) : Bool := comp (nth l p) (nth l q)
def equivAt (comp : Comparator α) (l : List α) (p q : Nat) : Prop := Equiv comp (nth l p) (nth l q)

/-- Invariant I2: nothing before `k` is smaller than `*m`. -/
def NoSmallerBefore (comp : Comparator α) (l : List α) (k m : Nat) : Prop :=
  ∀ q < k, ltAt comp l q m = false

/-- Invariant I3: every position `q` before `k` other than `m` either has
something smaller than `*q` in the range, or is equivalent to `*m` and lies
after `m`. -/
def SmallerOrEquivBefore (comp : Comparator α) (l : List α) (n k m : Nat) : Prop :=
  ∀ q < k, q ≠ m → (∃ p, p < n ∧ ltAt comp l p q = true) ∨ (equivAt comp l q m ∧ m < q)

/-- One step of the scan preserves the invariants: the new candidate
`m' = if *k < *m then k else m` satisfies I2 and I3 for the next position. -/
theorem minScan_step (H : IsStrictWeakOrder comp) (l : List α) (n k m : Nat) (hk : k < n) (hm : m < k)
    (h2 : NoSmallerBefore comp l k m) (h3 : SmallerOrEquivBefore comp l n k m) :
    let m' := if ltAt comp l k m = true then k else m
    NoSmallerBefore comp l (k + 1) m' ∧ SmallerOrEquivBefore comp l n (k + 1) m' := by
  by_cases hlt : ltAt comp l k m = true
  · rw [hlt]
    simp only [ite_true]
    refine ⟨?_, ?_⟩
    · intro q hq
      cases Nat.lt_or_ge q k with
      | inl hqk =>
        cases hc : ltAt comp l q k with
        | true =>
          have ht : ltAt comp l q m = true := IsStrictWeakOrder.trans H hc hlt
          exact absurd (h2 q hqk) (by rw [ht]; simp)
        | false => rfl
      | inr _ =>
        have hkq : q = k := by omega
        rw [hkq]; exact IsStrictWeakOrder.irrefl H (nth l k)
    · intro q hq hqr
      cases Nat.lt_or_ge q k with
      | inl hqk =>
        by_cases hqm : q = m
        · rw [hqm]; exact Or.inl ⟨k, hk, hlt⟩
        · obtain ⟨p, hp, hlt'⟩ | ⟨he, hm'⟩ := h3 q hqk hqm
          · exact Or.inl ⟨p, hp, hlt'⟩
          · exact Or.inl ⟨k, hk, H.compatLeft he hlt⟩
      | inr hqk =>
        have hkq : q = k := by omega
        rw [hkq] at hqr
        exact absurd hqr (by omega)
  · have hlt' : ltAt comp l k m = false := by
      cases hc : ltAt comp l k m with
      | true => exact absurd hc hlt
      | false => rfl
    rw [hlt']
    refine ⟨?_, ?_⟩
    · intro q hq
      cases Nat.lt_or_ge q k with
      | inl hqk => exact h2 q hqk
      | inr _ =>
        have hkq : q = k := by omega
        rw [hkq]; exact hlt'
    · intro q hq hqr
      cases Nat.lt_or_ge q k with
      | inl hqk => exact h3 q hqk hqr
      | inr hqk =>
        have hkq : q = k := by omega
        rw [hkq] at hq hqr ⊢
        cases hc : ltAt comp l m k with
        | true => exact Or.inl ⟨m, by omega, hc⟩
        | false => exact Or.inr ⟨⟨hlt', hc⟩, hm⟩

/-- The invariant of the scan: `m` is the candidate, `k` the next position and
`ks` the remaining positions `range' k fuel`. Given I2 and I3 at `(k, m)`, the
result `r` lies in `[m, k + fuel)` and satisfies I2 and I3 at `k + fuel`. -/
theorem minScan_invariant (H : IsStrictWeakOrder comp) (l : List α) (n : Nat) :
    ∀ (fuel k m r : Nat), k + fuel ≤ n → m < k →
    NoSmallerBefore comp l k m → SmallerOrEquivBefore comp l n k m →
    r = minScan comp l m (List.range' k fuel) →
    m ≤ r ∧ r < k + fuel ∧
    NoSmallerBefore comp l (k + fuel) r ∧ SmallerOrEquivBefore comp l n (k + fuel) r
  | 0, k, m, r, _, hm, h2, h3, hr => by
    rw [List.range'_zero, minScan] at hr
    exact ⟨Nat.le_of_eq hr.symm, by rw [hr]; exact hm, by rw [hr]; exact h2, by rw [hr]; exact h3⟩
  | fuel + 1, k, m, r, hk, hm, h2, h3, hr => by
    rw [List.range'_succ, minScan] at hr
    have hr' : r = minScan comp l (if ltAt comp l k m = true then k else m) (List.range' (k + 1) fuel) := hr
    obtain ⟨h2', h3'⟩ := minScan_step H l n k m (by omega) hm h2 h3
    obtain ⟨h1, h2r, h3r, h4r⟩ :=
      minScan_invariant H l n fuel (k + 1) (if ltAt comp l k m = true then k else m) r
        (by omega) (by
          by_cases hc : ltAt comp l k m = true
          · rw [ite_eq_left hc]; omega
          · rw [ite_eq_right hc]; omega) h2' h3' hr'
    have heq : k + 1 + fuel = k + (fuel + 1) := by rw [Nat.add_assoc k 1 fuel, Nat.add_comm 1 fuel]
    rw [heq] at h2r h3r h4r
    refine ⟨?_, h2r, h3r, h4r⟩
    cases hc : ltAt comp l k m with
    | true => rw [hc] at h1; simp at h1; exact Nat.le_trans (Nat.le_of_lt hm) h1
    | false => rw [hc] at h1; simp at h1; exact h1

/-- [alg.min.max]/22: `min_element` returns the first iterator `i` such that
for every `j`, `comp(*j, *i)` is `false`; `last` (the length) if empty. -/
theorem minElementIdx_spec (H : IsStrictWeakOrder comp) (l : List α) :
    (l ≠ [] → minElementIdx comp l < l.length) ∧
    (∀ q < l.length, ltAt comp l q (minElementIdx comp l) = false) ∧
    (∀ q < minElementIdx comp l, ∃ p, p < l.length ∧ ltAt comp l p q = true) := by
  cases l with
  | nil =>
    rw [minElementIdx]
    have h0 : List.range' 1 (List.length ([] : List α) - 1) = [] := List.range'_zero
    rw [h0, minScan]
    exact ⟨fun h => absurd h (by simp), fun q hq => absurd hq (by simp), fun q hq => absurd hq (by simp)⟩
  | cons a as =>
    rw [minElementIdx]
    have hlen : 1 + ((a :: as).length - 1) = (a :: as).length := by
      simp only [List.length_cons]; omega
    have hk1 : 1 + ((a :: as).length - 1) ≤ (a :: as).length := by rw [hlen]; exact Nat.le_refl _
    obtain ⟨h1, h2, h3, h4⟩ :=
      minScan_invariant H (a :: as) (a :: as).length ((a :: as).length - 1) 1 0
        (minScan comp (a :: as) 0 (List.range' 1 ((a :: as).length - 1))) hk1 (by omega) (by
        intro q hq
        have hq0 : q = 0 := by omega
        rw [hq0]
        exact IsStrictWeakOrder.irrefl H _) (by
        intro q hq hqr
        have hq0 : q = 0 := by omega
        exact absurd hqr (by rw [hq0]; simp)) rfl
    rw [hlen] at h2 h3 h4
    refine ⟨fun _ => h2, h3, ?_⟩
    intro q hq
    obtain ⟨p, hp, hlt⟩ | ⟨he, hr⟩ := h4 q (by omega) (by omega)
    · exact ⟨p, by omega, hlt⟩
    · exact absurd hr (by omega)

/-- Complexity of `min_element` ([alg.min.max]/23): exactly `max(last - first - 1, 0)`
comparisons and twice as many projections. -/
theorem minScanComps_length (ks : List Nat) : minScanComps ks = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [minScanComps, ih]; simp only [List.length_cons, Nat.add_comm]

omit [Inhabited α] in
/-- Exactly `max(n - 1, 0)` comparisons for a range of `n` elements. -/
theorem minElementIdx_comps (l : List α) : minScanComps (List.range' 1 (l.length - 1)) = max (l.length - 1) 0 := by
  rw [minScanComps_length]
  cases l with
  | nil => rfl
  | cons a as =>
    rw [List.length_cons]
    simp only [Nat.add_sub_cancel, Nat.max_zero]
    simp

/-- Two projections per comparison: with a projection `proj`, every comparison
`comp(*j, *i)` is `comp(proj *j, proj *i)`. -/
theorem minElementIdx_projs (l : List α) (proj : Projection α β) (comp : Comparator β) :
    let c := minScanComps (List.range' 1 (l.length - 1))
    (∀ k m, compareProj proj comp (nth l k) (nth l m) = comp (proj (nth l k)) (proj (nth l m))) ∧
      2 * c = 2 * minScanComps (List.range' 1 (l.length - 1)) :=
  ⟨fun _ _ => rfl, rfl⟩


/-! ## `max_element` ([alg.min.max]/25–27) -/

/-- The reversed comparator: `a <' b` iff `b < a`. -/
def flip (comp : Comparator α) : Comparator α := fun a b => comp b a

theorem flip_swo (H : IsStrictWeakOrder comp) : IsStrictWeakOrder (flip comp) := by
  refine ⟨fun a => IsStrictWeakOrder.irrefl H a, fun h₁ h₂ => IsStrictWeakOrder.trans H h₂ h₁, ?_⟩
  intro a b c hab hbc
  have h := IsStrictWeakOrder.incomprTrans H (⟨hab.2, hab.1⟩ : Equiv comp a b)
    (⟨hbc.2, hbc.1⟩ : Equiv comp b c)
  exact ⟨h.2, h.1⟩

theorem ltAt_flip (comp : Comparator α) (l : List α) (p q : Nat) :
    ltAt (flip comp) l p q = ltAt comp l q p := rfl

/-- `std::max_element(first, last)` and `ranges::max_element(first, last)`. -/
def maxElementIdx (comp : Comparator α) (l : List α) : Nat := minElementIdx (flip comp) l

/-- [alg.min.max]/26: `max_element` returns the first iterator `i` such that
for every `j`, `comp(*i, *j)` is `false`; `last` if the range is empty. -/
theorem maxElementIdx_spec (H : IsStrictWeakOrder comp) (l : List α) :
    (l ≠ [] → maxElementIdx comp l < l.length) ∧
    (∀ q < l.length, ltAt comp l (maxElementIdx comp l) q = false) ∧
    (∀ q < maxElementIdx comp l, ∃ p, p < l.length ∧ ltAt comp l q p = true) := by
  have h := minElementIdx_spec (flip_swo H) l
  simp only [ltAt_flip] at h
  rw [maxElementIdx]
  exact h

omit [Inhabited α] in
/-- [alg.min.max]/27: exactly `max(last - first - 1, 0)` comparisons. -/
theorem maxElementIdx_comps (l : List α) :
    minScanComps (List.range' 1 (l.length - 1)) = max (l.length - 1) 0 :=
  minElementIdx_comps l

/-! ## `minmax_element` ([alg.min.max]/28–29) -/

/-- The last position `M` in `l` such that no element of `l` is larger than
`*M` (`none` for an empty range). -/
def lastNoLarger? (comp : Comparator α) : List α → Option Nat
  | [] => none
  | x :: xs =>
      match lastNoLarger? comp xs with
      | none => some 0
      | some k => if comp (nth xs k) x = true then some 0 else some (k + 1)

/-- [alg.min.max]/28: `M` is the last iterator in the range such that no
iterator in the range refers to a larger element: nothing is larger than
`*M`, and every later (hence every other) position either has something
larger than its element or is equivalent to `*M` and lies before `M`. -/
theorem lastNoLarger?_spec (H : IsStrictWeakOrder comp) (l : List α) :
    (∀ M, lastNoLarger? comp l = some M → M < l.length ∧
      (∀ q < l.length, ltAt comp l M q = false) ∧
      (∀ q < l.length, q ≠ M → (∃ p, p < l.length ∧ ltAt comp l q p = true) ∨
        (equivAt comp l q M ∧ q < M))) ∧
    (l ≠ [] → ∃ M, lastNoLarger? comp l = some M) := by
  induction l with
  | nil => exact ⟨fun M h => absurd h (by simp [lastNoLarger?]), fun h => absurd h (fun hh => hh rfl)⟩
  | cons x xs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases hxs : xs = []
    · subst hxs
      rw [lastNoLarger?, lastNoLarger?]
      simp only [Option.some.injEq]
      refine ⟨fun M h => by
        subst h
        exact ⟨by simp, fun q hq => by
          cases q with
          | zero => exact IsStrictWeakOrder.irrefl H x
          | succ j => exact absurd hq (by simp), fun q hq hqr => by
          cases q with
          | zero => exact absurd hqr (by simp)
          | succ j => exact absurd hq (by simp)⟩, fun _ => ⟨0, rfl⟩⟩
    · obtain ⟨k, hk⟩ := ih2 hxs
      obtain ⟨hk1, hk2, hk3⟩ := ih1 k hk
      rw [lastNoLarger?, hk]
      dsimp only
      have hn : ∀ j, nth (x :: xs) (j + 1) = nth xs j := fun j => rfl
      have hx : nth (x :: xs) 0 = x := rfl
      have hlen : (x :: xs).length = xs.length + 1 := rfl
      rw [hlen]
      by_cases hlt : comp (nth xs k) x = true
      · rw [hlt, ite_eq_left rfl]
        simp only [Option.some.injEq]
        have hb : ∀ j, j < xs.length → comp x (nth xs j) = false := by
          intro j hj
          cases hc : comp x (nth xs j) with
          | true =>
            have this : ltAt comp xs k j = true := IsStrictWeakOrder.trans H hlt hc
            rw [hk2 j hj] at this
            exact absurd this (by simp)
          | false => rfl
        refine ⟨fun M h => by
          subst h
          refine ⟨by omega, fun q hq => by
            simp only [ltAt]
            cases q with
            | zero => exact IsStrictWeakOrder.irrefl H x
            | succ j => exact hb j (by omega), fun q hq hqr => by
            cases q with
            | zero => exact absurd hqr (by simp)
            | succ j =>
              simp only [ltAt, hn]
              refine Or.inl ⟨0, by omega, ?_⟩
              cases hcm : comp (nth xs j) x with
              | true => exact hcm
              | false =>
                have he : Equiv comp (nth xs j) x := ⟨hcm, hb j (by omega)⟩
                have := H.compatLeft he hlt
                have hk2' : comp (nth xs k) (nth xs j) = false := hk2 j (by omega)
                rw [hk2'] at this
                exact absurd this (by simp)⟩, fun _ => ⟨0, rfl⟩⟩
      · have hlt' : comp (nth xs k) x = false := by
          cases h : comp (nth xs k) x with
          | true => exact absurd h hlt
          | false => rfl
        rw [hlt', ite_eq_right (by simp)]
        simp only [Option.some.injEq]
        refine ⟨fun M h => by
          subst h
          refine ⟨by omega, fun q hq => by
            simp only [ltAt]
            cases q with
            | zero => exact hlt'
            | succ j => exact hk2 j (by omega), fun q hq hqr => by
            cases q with
            | zero =>
              simp only [ltAt, equivAt, hx]
              cases hc : comp x (nth xs k) with
              | true => exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk1, by rw [hn k]; exact hc⟩
              | false =>
                have he : Equiv comp x (nth xs k) := ⟨hc, hlt'⟩
                exact Or.inr ⟨he, Nat.zero_lt_succ k⟩
            | succ j =>
              simp only [ltAt, equivAt, hn]
              obtain ⟨p, hp, hlt2⟩ | ⟨he, hkj⟩ :=
                hk3 j (Nat.succ_lt_succ_iff.mp hq) (fun h => by rw [← h] at hqr; exact absurd rfl hqr)
              · exact Or.inl ⟨p + 1, Nat.succ_lt_succ hp, hlt2⟩
              · exact Or.inr ⟨he, Nat.succ_lt_succ hkj⟩⟩, fun _ => ⟨k + 1, rfl⟩⟩


/-- `ranges::minmax_result<I>` / `pair<I, I>`: the pair `{min, max}` of
iterators returned by `minmax_element`. -/
abbrev IdxPair : Type := Nat × Nat

/-- `std::minmax_element(first, last)` and `ranges::minmax_element`:
`{first, first}` if the range is empty, otherwise `{m, M}` ([alg.min.max]/28). -/
def lastNoLargerIdx (comp : Comparator α) (l : List α) : Nat := (lastNoLarger? comp l).getD 0

/-- `std::minmax_element(first, last)` and `ranges::minmax_element`:
`{first, first}` if the range is empty, otherwise `{m, M}` ([alg.min.max]/28). -/
def minmaxElementIdx (comp : Comparator α) (l : List α) : IdxPair :=
  (minElementIdx comp l, lastNoLargerIdx comp l)

/-- [alg.min.max]/28: `m` is the first iterator such that no iterator in the
range refers to a smaller element and `M` is the last iterator such that no
iterator refers to a larger element; `{first, first}` for an empty range. -/
theorem minmaxElementIdx_spec (H : IsStrictWeakOrder comp) (l : List α) :
    (l ≠ [] → (minmaxElementIdx comp l).1 < l.length ∧ (minmaxElementIdx comp l).2 < l.length) ∧
    (∀ q < l.length, ltAt comp l q (minmaxElementIdx comp l).1 = false) ∧
    (∀ q < (minmaxElementIdx comp l).1, ∃ p, p < l.length ∧ ltAt comp l p q = true) ∧
    (∀ q < l.length, ltAt comp l (minmaxElementIdx comp l).2 q = false) ∧
    (∀ q, (minmaxElementIdx comp l).2 < q → q < l.length →
      ∃ p, p < l.length ∧ ltAt comp l q p = true) := by
  obtain ⟨hm1, hm2, hm3⟩ := minElementIdx_spec H l
  obtain ⟨hM1, hM2⟩ := lastNoLarger?_spec H l
  rw [minmaxElementIdx, lastNoLargerIdx]
  by_cases hl : l = []
  · subst hl
    simp only [lastNoLarger?, Option.getD_none]
    refine ⟨fun h => absurd h (by simp), fun q hq => absurd hq (Nat.not_lt_zero q),
      fun q hq => absurd hq (Nat.not_lt_zero q), fun q hq => absurd hq (Nat.not_lt_zero q),
      fun q hq hql => absurd hql (Nat.not_lt_zero q)⟩
  · obtain ⟨M, hM⟩ := hM2 hl
    obtain ⟨hM1', hM2', hM3'⟩ := hM1 M hM
    rw [hM, Option.getD_some]
    refine ⟨fun _ => ⟨hm1 hl, hM1'⟩, hm2, fun q hq => ?_, fun q hq => hM2' q hq, ?_⟩
    · obtain ⟨p, hp, hlt⟩ := hm3 q hq
      exact ⟨p, hp, hlt⟩
    intro q hqM hql
    obtain ⟨p, hp, hlt⟩ | ⟨he, hqM'⟩ := hM3' q hql (by omega)
    · exact ⟨p, hp, hlt⟩
    · exact absurd hqM' (by omega)

/-- Number of comparisons of the pairwise algorithm for `minmax_element`: the
first pair costs one comparison, every further pair at most three. -/
def pairComps : List α → Nat
  | [] => 0
  | [_] => 0
  | _ :: _ :: xs => 3 + pairComps xs

/-- Total comparison count of the pairwise algorithm on a range. -/
def minmaxComps : List α → Nat
  | [] => 0
  | [_] => 0
  | _ :: _ :: xs => 1 + pairComps xs

omit [Inhabited α] in
theorem pairComps_eq (l : List α) : pairComps l = 3 * (l.length / 2) := by
  refine Nat.strongRecOn (motive := fun n => ∀ l : List α, l.length = n → pairComps l = 3 * (l.length / 2))
    l.length ?_ l rfl
  intro n ih l hl
  cases l with
  | nil => rw [show ([] : List α).length = 0 from rfl] at hl ⊢; rfl
  | cons x xs =>
    cases xs with
    | nil => rw [show ([x] : List α).length = 1 from rfl] at hl ⊢; rfl
    | cons y ys =>
      have hys : ys.length < n := by simp only [List.length_cons] at hl; omega
      rw [pairComps, ih ys.length hys ys rfl, List.length_cons, List.length_cons]
      omega

omit [Inhabited α] in
/-- [alg.min.max]/29: at most `max(⌊(3/2)(N - 1)⌋, 0)` comparisons and twice
as many applications of the projection, if any. -/
theorem minmaxComps_bound (l : List α) :
    minmaxComps l ≤ max (3 * (l.length - 1) / 2) 0 ∧
    2 * minmaxComps l ≤ 2 * max (3 * (l.length - 1) / 2) 0 := by
  cases l with
  | nil => simp; exact ⟨rfl, rfl⟩
  | cons a as =>
    cases as with
    | nil => rw [show ([a] : List α).length = 1 from rfl]; simp [minmaxComps]
    | cons b bs =>
      rw [minmaxComps, pairComps_eq, List.length_cons, List.length_cons]
      simp only [Nat.add_sub_cancel]
      have key : 1 + 3 * (bs.length / 2) ≤ max (3 * (bs.length + 1) / 2) 0 := by
        cases bs with
        | nil => simp
        | cons c cs =>
          rw [List.length_cons]
          omega
      exact ⟨key, by omega⟩

/-! ## Range versions of `min`, `max`, `minmax` ([alg.min.max]/5–8, /13–16, /21–24) -/

/-- `std::min(r)`, `std::ranges::min(r)`: the smallest value in the range `r`
(a copy of the leftmost such element). Precondition: `ranges::distance(r) > 0`. -/
def minList (comp : Comparator α) (l : List α) : α := nth l (minElementIdx comp l)

/-- [alg.min.max]/6: the smallest value in the input range; a copy of the
leftmost element when several elements are equivalent to the smallest. -/
theorem minList_spec (H : IsStrictWeakOrder comp) (l : List α) (_hne : l ≠ []) :
    (∀ q < l.length, comp (nth l q) (minList comp l) = false) ∧
    (∀ q, equivAt comp l q (minElementIdx comp l) → minElementIdx comp l ≤ q) ∧
    minScanComps (List.range' 1 (l.length - 1)) = max (l.length - 1) 0 := by
  rw [minList]
  obtain ⟨h1, h2, h3⟩ := minElementIdx_spec H l
  refine ⟨fun q hq => h2 q hq, fun q he => ?_, minElementIdx_comps l⟩
  cases Nat.lt_or_ge q (minElementIdx comp l) with
  | inl hq =>
    obtain ⟨p, hp, hlt⟩ := h3 q hq
    have hp2 : comp (nth l p) (nth l (minElementIdx comp l)) = false := h2 p hp
    exact absurd (IsStrictWeakOrder.compatLeft H (Equiv.symm comp he) hlt) (by rw [hp2]; simp)
  | inr hq => omega

/-- `std::max(r)`, `std::ranges::max(r)`: the largest value in the input range
(a copy of the leftmost such element). -/
def maxList (comp : Comparator α) (l : List α) : α := nth l (maxElementIdx comp l)

/-- [alg.min.max]/14: the largest value in the input range; a copy of the
leftmost element when several elements are equivalent to the largest. -/
theorem maxList_spec (H : IsStrictWeakOrder comp) (l : List α) (_hne : l ≠ []) :
    (∀ q < l.length, comp (maxList comp l) (nth l q) = false) ∧
    (∀ q, equivAt (flip comp) l q (maxElementIdx comp l) → maxElementIdx comp l ≤ q) ∧
    minScanComps (List.range' 1 (l.length - 1)) = max (l.length - 1) 0 := by
  rw [maxList]
  obtain ⟨h1, h2, h3⟩ := maxElementIdx_spec H l
  refine ⟨fun q hq => h2 q hq, fun q he => ?_, maxElementIdx_comps l⟩
  cases Nat.lt_or_ge q (maxElementIdx comp l) with
  | inl hq =>
    obtain ⟨p, hp, hlt⟩ := h3 q hq
    have hp2 : comp (nth l (maxElementIdx comp l)) (nth l p) = false := h2 p hp
    have he' : Equiv comp (nth l q) (nth l (maxElementIdx comp l)) := ⟨he.2, he.1⟩
    have hlt' : comp (nth l q) (nth l p) = true := hlt
    exact absurd (IsStrictWeakOrder.compatRight H he' hlt') (by rw [hp2]; simp)
  | inr hq => omega

/-- `std::minmax(r)` returns `pair<T, T>` / `ranges::minmax_result<T>`. -/
def minmaxList (comp : Comparator α) (l : List α) : Pair α :=
  (minList comp l, nth l (lastNoLargerIdx comp l))

/-- [alg.min.max]/22: `X{x, y}` where `x` is a copy of the leftmost element
with the smallest value and `y` a copy of the rightmost element with the
largest value in the input range. -/
theorem minmaxList_spec (H : IsStrictWeakOrder comp) (l : List α) (hne : l ≠ []) :
    minmaxList comp l = (minList comp l, nth l (lastNoLargerIdx comp l)) ∧
    (∀ q < l.length, comp (nth l q) (minmaxList comp l).1 = false) ∧
    (∀ q < l.length, comp (minmaxList comp l).2 (nth l q) = false) ∧
    (∀ q < l.length, equivAt comp l q (lastNoLargerIdx comp l) → q ≤ lastNoLargerIdx comp l) ∧
    minmaxComps l ≤ max (3 * (l.length - 1) / 2) 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := minmaxElementIdx_spec H l
  obtain ⟨hMall, hM2⟩ := lastNoLarger?_spec H l
  obtain ⟨M, hM⟩ := hM2 hne
  obtain ⟨hM1, hM2', hM3'⟩ := hMall M hM
  have hMidx : lastNoLargerIdx comp l = M := by
    unfold lastNoLargerIdx
    rw [hM, Option.getD_some]
  rw [hMidx]
  unfold minmaxElementIdx lastNoLargerIdx at h4
  rw [hM, Option.getD_some] at h4
  refine ⟨?_, ?_, ?_, ?_, (minmaxComps_bound l).1⟩
  · show minmaxList comp l = (minList comp l, nth l M)
    unfold minmaxList
    rw [hMidx]
  · show ∀ q < l.length, comp (nth l q) (minList comp l) = false
    exact fun q hq => h2 q hq
  · show ∀ q < l.length, comp (nth l (lastNoLargerIdx comp l)) (nth l q) = false
    rw [hMidx]
    exact fun q hq => h4 q hq
  intro q hql he
  cases Nat.lt_or_ge M q with
  | inl hq =>
    obtain ⟨p, hp, hlt⟩ | ⟨_, hq'⟩ := hM3' q hql (by omega)
    · have h4' : comp (nth l M) (nth l p) = false := h4 p hp
      have hlt' : comp (nth l q) (nth l p) = true := hlt
      exact absurd (IsStrictWeakOrder.compatRight H he hlt') (by rw [h4']; simp)
    · exact absurd hq' (by omega)
  | inr hq => omega

/-! ## Synopsis of [alg.min.max] -/

/-- Overloads of `min` ([alg.min.max]/1, /5). -/
def minOverloads : List Overload :=
  [ { ns := .std, params := [TemplateParam.tLt], hasCompare := false },
    { ns := .std, params := [TemplateParam.tLt, TemplateParam.cmp] },
    { ns := .ranges, params := [TemplateParam.t, TemplateParam.proj, TemplateParam.comp], hasProj := true },
    { ns := .std, params := [TemplateParam.tCopy], hasCompare := false },
    { ns := .std, params := [TemplateParam.tCopy, TemplateParam.cmp] },
    { ns := .ranges, params := [TemplateParam.tCopyable, TemplateParam.proj, TemplateParam.comp], hasProj := true },
    { ns := .ranges, params := [TemplateParam.named "R" .inputRange, TemplateParam.proj, TemplateParam.comp],
      hasProj := true },
    { ns := .ranges, params := [TemplateParam.execPolicy, TemplateParam.named "R" .sizedRandomAccessRange,
        TemplateParam.proj, TemplateParam.comp], exec := true, isConstexpr := false, hasProj := true } ]

/-- Overloads of `max` ([alg.min.max]/9, /13): the same shapes as `min`. -/
def maxOverloads : List Overload := minOverloads

/-- Overloads of `minmax` ([alg.min.max]/17, /21): the same shapes as `min`. -/
def minmaxOverloads : List Overload := minOverloads

/-- Overloads of `min_element`, `max_element` and `minmax_element`
([alg.min.max]/25, /28): the same shapes for each. -/
def elementOverloads : List Overload :=
  [ { ns := .std, params := [TemplateParam.forwardIt], hasCompare := false },
    { ns := .std, params := [TemplateParam.execPolicy, TemplateParam.forwardIt], exec := true, isConstexpr := false,
      hasCompare := false },
    { ns := .std, params := [TemplateParam.forwardIt, TemplateParam.cmp] },
    { ns := .std, params := [TemplateParam.execPolicy, TemplateParam.forwardIt, TemplateParam.cmp], exec := true,
      isConstexpr := false },
    { ns := .ranges, params := [TemplateParam.named "I" .forwardIterator,
        TemplateParam.named "S" .sentinelFor, TemplateParam.proj, TemplateParam.comp], hasProj := true },
    { ns := .ranges, params := [TemplateParam.named "R" .forwardRange, TemplateParam.proj, TemplateParam.comp],
      hasProj := true },
    { ns := .ranges, params := [TemplateParam.execPolicy, TemplateParam.named "I" .randomAccessIterator,
        TemplateParam.named "S" .sizedSentinelFor, TemplateParam.proj, TemplateParam.comp], exec := true,
      isConstexpr := false, hasProj := true },
    { ns := .ranges, params := [TemplateParam.execPolicy, TemplateParam.named "R" .sizedRandomAccessRange,
        TemplateParam.proj, TemplateParam.comp], exec := true, isConstexpr := false, hasProj := true } ]

/-! ## Checks on small inputs -/

/-! ## Expects paragraphs ([alg.min.max]/1, /5, /9, /13, /17, /21) -/

/-- [alg.min.max]/1 Expects: for the first form of `min` (and /9 for `max`, /17 for `minmax`),
`T` meets the Cpp17 `LessThanComparable` requirements: `<` is a strict weak ordering. -/
def twoValueExpects (lt : Comparator α) (c : TypeCaps) : Prop :=
  IsStrictWeakOrder lt ∧ c.lessThanComparable = true

/-- The decidable part of `twoValueExpects`: the type's `<` is declared comparable. -/
def twoValueExpectsOK (c : TypeCaps) : Bool := c.lessThanComparable

/-- [alg.min.max]/5, /13, /21 Expects: `ranges::distance(r) > 0`; for the `std` overloads
`T` meets `CopyConstructible`; for the first form `T` meets `LessThanComparable`. -/
def rangeExpects (lt : Comparator α) (c : TypeCaps) (l : List α) : Prop :=
  NonEmpty l ∧ CopyConstructible c ∧ c.lessThanComparable = true ∧ IsStrictWeakOrder lt

/-- The decidable part of `rangeExpects`: non-empty range, copy-constructible, comparable. -/
def rangeExpectsOK (c : TypeCaps) (l : List α) : Bool :=
  (!l.isEmpty) && c.copyConstructible && c.lessThanComparable

omit [Inhabited α] in
theorem rangeExpectsOK_true (lt : Comparator α) (c : TypeCaps) (l : List α) (h : rangeExpects lt c l) :
    rangeExpectsOK c l = true := by
  have h1 : c.copyConstructible = true := h.2.1
  have h2 : c.lessThanComparable = true := h.2.2.1
  unfold rangeExpectsOK
  rw [h1, h2]
  cases l with
  | nil => exact absurd rfl h.1
  | cons a t => rfl

omit [Inhabited α] in
theorem twoValueExpects_all (lt : Comparator α) (H : IsStrictWeakOrder lt) :
    twoValueExpects lt TypeCaps.all := ⟨H, rfl⟩

omit [Inhabited α] in
theorem rangeExpects_all (lt : Comparator α) (H : IsStrictWeakOrder lt) (l : List α) (h : l ≠ []) :
    rangeExpects lt TypeCaps.all l := ⟨h, rfl, rfl, H⟩

/-- [structure.specifications]/3: with the Expects satisfied the two-value `min` has defined
behavior (its Returns is `min2_lt`/`min2_notLt`); otherwise the behavior is undefined. -/
def minBehavior (c : TypeCaps) (_a _b : α) : BehaviorClass := behaviorIf (twoValueExpectsOK c)

def maxBehavior (c : TypeCaps) (_a _b : α) : BehaviorClass := behaviorIf (twoValueExpectsOK c)

def minmaxBehavior (c : TypeCaps) (_a _b : α) : BehaviorClass := behaviorIf (twoValueExpectsOK c)

omit [Inhabited α] in
theorem minBehavior_notComparable (c : TypeCaps) (h : c.lessThanComparable = false) (a b : α) :
    minBehavior (α := α) c a b = BehaviorClass.undefined := behaviorIf_not h

omit [Inhabited α] in
theorem maxBehavior_defined (c : TypeCaps) (h : c.lessThanComparable = true) (a b : α) :
    maxBehavior (α := α) c a b = BehaviorClass.defined := behaviorIf_of_holds h

/-- The range algorithms have defined behavior exactly on non-empty ranges of a copy-constructible
type with a strict weak order on `<`. -/
def minRangeBehavior (c : TypeCaps) (l : List α) : BehaviorClass := behaviorIf (rangeExpectsOK c l)

def maxRangeBehavior (c : TypeCaps) (l : List α) : BehaviorClass := behaviorIf (rangeExpectsOK c l)

def minmaxRangeBehavior (c : TypeCaps) (l : List α) : BehaviorClass := behaviorIf (rangeExpectsOK c l)

omit [Inhabited α] in
theorem minRangeBehavior_empty (c : TypeCaps) :
    minRangeBehavior (α := α) c [] = BehaviorClass.undefined := by
  unfold minRangeBehavior rangeExpectsOK
  simp only [List.isEmpty_nil, Bool.not_true]
  exact behaviorIf_not rfl

omit [Inhabited α] in
theorem maxRangeBehavior_nonempty (lt : Comparator α) (H : IsStrictWeakOrder lt) (l : List α)
    (h : l ≠ []) : maxRangeBehavior TypeCaps.all l = BehaviorClass.defined :=
  behaviorIf_of_holds (rangeExpectsOK_true lt TypeCaps.all l (rangeExpects_all lt H l h))

omit [Inhabited α] in
theorem minmaxRangeBehavior_empty (c : TypeCaps) :
    minmaxRangeBehavior (α := α) c [] = BehaviorClass.undefined := minRangeBehavior_empty (α := α) c

/-- Under the Expects, the range `minmax` returns the specified pair. -/
theorem minmaxList_spec_of_expects (lt : Comparator α) (H : IsStrictWeakOrder lt) (l : List α)
    (h : rangeExpects lt TypeCaps.all l) :
    minmaxList lt l = (minList lt l, nth l (lastNoLargerIdx lt l)) :=
  (minmaxList_spec H l h.1).1

/-- Under the Expects, the range `max` returns an element of the range that is not smaller than
any other and is the leftmost such. -/
theorem maxList_spec_of_expects (lt : Comparator α) (H : IsStrictWeakOrder lt) (l : List α)
    (h : rangeExpects lt TypeCaps.all l) :
    (∀ q < l.length, lt (maxList lt l) (nth l q) = false) ∧
    (∀ q, equivAt (flip lt) l q (maxElementIdx lt l) → maxElementIdx lt l ≤ q) :=
  ⟨(maxList_spec H l h.1).1, (maxList_spec H l h.1).2.1⟩

/-- Under the Expects, the range `min` returns an element of the range that is not larger than
any other and is the leftmost such. -/
theorem minList_spec_of_expects (lt : Comparator α) (H : IsStrictWeakOrder lt) (l : List α)
    (h : rangeExpects lt TypeCaps.all l) :
    (∀ q < l.length, lt (nth l q) (minList lt l) = false) :=
  (minList_spec H l h.1).1


#guard min2 lessNat 3 5 = 3
#guard min2 lessNat 5 3 = 3
#guard max2 lessNat 3 5 = 5
#guard max2 lessNat 3 3 = 3
#guard minmax2 lessNat 5 3 = (3, 5)
#guard minElementIdx lessNat [3, 1, 2, 1] = 1
#guard maxElementIdx lessNat [3, 1, 2, 1] = 0
#guard lastNoLarger? lessNat [1, 3, 2, 3] = some 3
#guard minmaxElementIdx lessNat [1, 3, 2, 3] = (0, 3)
#guard minList lessNat [3, 1, 2, 1] = 1
#guard maxList lessNat [3, 1, 2, 1] = 3
#guard minElementIdx lessNat [] = 0
#guard minmaxComps [1, 2, 3, 4, 5] = 4
#guard minmaxComps [1, 2, 3, 4] = 4
#guard pairComps [1, 2, 3, 4] = 6
#guard pairComps [1, 2, 3] = 3

end CppStd.Algorithms.Part06
