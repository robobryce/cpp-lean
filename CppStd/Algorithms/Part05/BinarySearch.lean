import CppStd.Algorithms.Part05.Sort

/-!
# Binary search: [alg.binary.search.general], [lower.bound], [upper.bound],
[equal.range], [binary.search]
-/

namespace CppStd.Algorithms.Part05

open List

/-! ## Partitioning with respect to a predicate -/

/-- [alg.partitions]/[alg.binary.search.general]/1: the elements of `l` are
partitioned with respect to `p`: every element that satisfies `p` comes before
every element that does not. -/
def PartitionedBy (p : α → Bool) (l : List α) : Prop :=
  l.Pairwise (fun a b => p b = true → p a = true)

theorem partitionedBy_nil (p : α → Bool) : PartitionedBy p [] := List.Pairwise.nil

theorem partitionedBy_iff_getElem (p : α → Bool) (l : List α) :
    PartitionedBy p l ↔ ∀ i j (_hi : i < l.length) (_hj : j < l.length), i < j →
      p l[j] = true → p l[i] = true :=
  List.pairwise_iff_getElem

/-- Partitioning is inherited by subsequences, in particular by `take` and
`drop`. -/
theorem partitioned_sublist {p : α → Bool} {l l' : List α} (hl : l' <+ l)
    (h : PartitionedBy p l) : PartitionedBy p l' := h.sublist hl

/-- Index form of partitioning. -/
theorem partitioned_getElem {p : α → Bool} {l : List α} (h : PartitionedBy p l) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hij : i < j) (hp : p l[j] = true) : p l[i] = true :=
  (partitionedBy_iff_getElem p l).1 h i j hi hj hij hp

/-! ## takeWhile lemmas -/

theorem takeWhile_all_eq {p : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.takeWhile_cons (p := p), h a (List.mem_cons_self), ite_true]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem mem_takeWhile {p : α → Bool} {l : List α} {x : α} (hx : x ∈ l.takeWhile p) :
    p x = true := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.takeWhile_cons (p := p)] at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · assumption
      · exact ih hx
    · cases hx

/-- `takeWhile` yields a prefix: the list splits into the `p`-prefix and the
rest. -/
theorem takeWhile_prefix (p : α → Bool) (l : List α) :
    l = l.takeWhile p ++ l.drop (l.takeWhile p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.takeWhile_cons (p := p)]
    cases hpa : p a with
    | false => simp only [hpa, Bool.false_eq_true, ite_false]; rfl
    | true =>
      simp only [hpa, ite_true, List.length_cons, List.drop_succ_cons, List.append_cons, List.nil_append]
      exact congrArg (List.cons a) ih

/-- The prefix `l.take k` consists of elements satisfying `p` if `k ≤ (l.takeWhile p).length`. -/
theorem all_of_le_takeWhile {p : α → Bool} : ∀ (l : List α) (k i : Nat) (hi : i < l.length), i < k →
    k ≤ (l.takeWhile p).length → p l[i] = true := by
  intro l
  induction l with
  | nil => intro k i hi hik hk; simp at hi
  | cons a l ih =>
    intro k i hi hik hk
    simp only [List.length_cons] at hi
    cases hpa : p a with
    | false =>
      simp only [List.takeWhile_cons (p := p), hpa, Bool.false_eq_true, ite_false] at hk
      simp at hk
      exact absurd hik (by omega)
    | true =>
      simp only [List.takeWhile_cons (p := p), hpa, ite_true, List.length_cons] at hk
      cases i with
      | zero => exact hpa
      | succ i =>
        rw [List.getElem_cons_succ]
        exact ih (k - 1) i (by omega) (by omega) (by omega)

/-- [lower.bound]/3: the lower bound is the furthermost iterator such that
every element before it satisfies `p`. -/
def lowerBound (p : α → Bool) (l : List α) : Nat := (l.takeWhile p).length

theorem lowerBound_le_length (p : α → Bool) (l : List α) : lowerBound p l ≤ l.length :=
  (List.takeWhile_sublist p).length_le

theorem lowerBound_all (p : α → Bool) (l : List α) {i : Nat} (hi : i < l.length)
    (h : i < lowerBound p l) : p l[i] = true :=
  all_of_le_takeWhile l (lowerBound p l) i hi h (Nat.le_refl _)

/-- On a partitioned range, every element satisfying `p` lies before the lower
bound. -/
theorem lowerBound_gt {p : α → Bool} : ∀ (l : List α), PartitionedBy p l → ∀ i (_hi : i < l.length),
    p l[i] = true → i < lowerBound p l := by
  intro l
  induction l with
  | nil => intro _ i hi; exact absurd hi (by simp)
  | cons a l ih =>
    intro hp i hi hp'
    simp only [List.length_cons] at hi
    have hp'eq := hp'
    have hpc := List.pairwise_cons.mp hp
    have hpp : l.Pairwise (fun a b => p b = true → p a = true) := hpc.2
    have hp1 : ∀ x ∈ l, p x = true → p a = true := hpc.1
    clear hp
    cases hpa : p a with
    | false =>
      have hnone : ∀ x ∈ l, p x = false := by
        intro x hx
        have := hp1 x hx
        cases hpx : p x with
        | false => rfl
        | true => exact absurd (this (by rw [hpx])) (by rw [hpa]; simp)
      simp only [lowerBound, List.takeWhile_cons (p := p), hpa, Bool.false_eq_true, ite_false, List.length_nil]
      cases i with
      | zero =>
        rw [List.getElem_cons_zero, hpa] at hp'eq
        exact absurd hp'eq (by simp)
      | succ i =>
        rw [List.getElem_cons_succ] at hp'eq
        have hmem : l[i] ∈ l := List.mem_iff_getElem.mpr ⟨i, by omega, rfl⟩
        rw [hnone _ hmem] at hp'eq
        simp at hp'eq
    | true =>
      simp only [lowerBound, List.takeWhile_cons (p := p), hpa, ite_true, List.length_cons]
      cases i with
      | zero => omega
      | succ i =>
        rw [List.getElem_cons_succ] at hp'eq
        have := ih hpp i (by omega) hp'eq
        rw [lowerBound] at this
        omega

/-- Under the precondition that the range is partitioned, no element from the
lower bound on satisfies `p`. -/
theorem lowerBound_none (p : α → Bool) (l : List α) (hp : PartitionedBy p l) {i : Nat}
    (hi : i < l.length) (h : lowerBound p l ≤ i) : p l[i] = false := by
  cases hp' : p l[i] with
  | false => rfl
  | true => exact absurd (lowerBound_gt l hp i hi hp') (by omega)

/-! ## Binary search implementation -/

/-- If the first `k` elements satisfy `p`, `takeWhile` passes them through. -/
theorem takeWhile_take_of_all {p : α → Bool} : ∀ (l : List α) (k : Nat), k ≤ l.length →
    (∀ i (hi : i < l.length), i < k → p l[i] = true) →
    l.takeWhile p = l.take k ++ (l.drop k).takeWhile p := by
  intro l
  induction l with
  | nil => intro k hk _; cases k with
    | zero => rfl
    | succ k => simp at hk
  | cons a l ih =>
    intro k hk hall
    cases k with
    | zero => rfl
    | succ k =>
      have hpa : p a = true := hall 0 (by simp) (by simp)
      have ih' := ih k (by simp at hk; omega)
        (fun i hi hik => hall (i + 1) (by omega) (by omega))
      simp only [List.takeWhile_cons (p := p), hpa, ite_true, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      rw [ih']

/-- If the `k`-th element fails `p`, `takeWhile` stops at or before `k`. -/
theorem takeWhile_stop {p : α → Bool} : ∀ (l : List α) (k : Nat) (hk : k < l.length),
    p l[k] = false → l.takeWhile p = (l.take k).takeWhile p := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons a l ih =>
    intro k hk hpf
    cases k with
    | zero =>
      rw [List.getElem_cons_zero] at hpf
      simp only [List.takeWhile_cons (p := p), hpf, Bool.false_eq_true, ite_false, List.take_zero,
        List.takeWhile_nil]
    | succ k =>
      rw [List.getElem_cons_succ] at hpf
      have ih' := ih k (by simp at hk; omega) hpf
      rw [List.take_succ_cons, List.takeWhile_cons (p := p), List.takeWhile_cons (p := p)]
      cases hpa : p a with
      | false => simp only [hpa, Bool.false_eq_true, ite_false]
      | true => simp only [hpa, ite_true, ih']

/-- Binary search for the lower bound of `p` in the first `n` elements of
`l`: the index of the first element failing `p` among the first `n` elements. -/
def bsLower (p : α → Bool) : (n : Nat) → (l : List α) → Nat
  | 0, _ => 0
  | n + 1, l =>
    match l.drop ((n + 1) / 2) with
    | [] => 0
    | m :: _ =>
      if p m then
        (n + 1) / 2 + 1 + bsLower p (n - (n + 1) / 2) (l.drop ((n + 1) / 2 + 1))
      else
        bsLower p ((n + 1) / 2) (l.take ((n + 1) / 2))
termination_by n _ => n

/-- The number of comparisons made by `bsLower` depends only on the window
size. -/
def bsCount : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + max (bsCount (n - (n + 1) / 2)) (bsCount ((n + 1) / 2))

theorem dropTakeWhile {p : α → Bool} {l : List α} {k : Nat}
    (hk : k ≤ (l.takeWhile p).length) : (l.drop k).takeWhile p = (l.takeWhile p).drop k := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases hpa : p a with
    | false =>
      have hw : (a :: l).takeWhile p = [] := by simp [List.takeWhile_cons (p := p), hpa]
      rw [hw] at hk ⊢
      simp at hk
      subst hk
      simp [hw]
    | true =>
      cases k with
      | zero => rfl
      | succ k =>
        have hw : (a :: l).takeWhile p = a :: l.takeWhile p := by
          simp only [List.takeWhile_cons (p := p), hpa, ite_true]
        rw [hw, List.length_cons] at hk
        rw [hw, List.drop_succ_cons, List.drop_succ_cons]
        rw [ih (by omega)]

theorem log2_div_two (n : Nat) (h : 2 ≤ n) : Nat.log2 (n / 2) = Nat.log2 n - 1 := by
  rw [Nat.log2_def n, ite_eq_left h]; omega

theorem log2_le_mono : ∀ {a b : Nat}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro hab
    by_cases hb : 2 ≤ b
    · rw [Nat.log2_def b, ite_eq_left hb]
      by_cases ha : 2 ≤ a
      · rw [Nat.log2_def a, ite_eq_left ha]
        have h1 : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
        have h2 : b / 2 < b := Nat.div_lt_self (by omega) (by omega)
        have := ih (b / 2) h2 h1
        omega
      · rw [Nat.log2_def a, ite_eq_right ha]; omega
    · have ha : a ≤ 1 := by omega
      have : Nat.log2 a = 0 := by rw [Nat.log2_def a, ite_eq_right (by omega)]
      rw [Nat.log2_def b, ite_eq_right hb]; omega

/-- [lower.bound]/3 Returns and /4 Complexity, for the executable binary
search: on a partitioned range it computes the lower bound. -/
theorem bsLower_correct (p : α → Bool) (fuel : Nat) : ∀ (n : Nat) (l : List α), n ≤ fuel →
    n ≤ l.length → PartitionedBy p l → bsLower p n l = ((l.takeWhile p).take n).length := by
  induction fuel with
  | zero =>
    intro n l hn _ _
    have hn0 : n = 0 := by omega
    simp only [hn0, bsLower, List.take_zero, List.length_nil]
  | succ fuel ih =>
    intro n l hn hl hp
    cases n with
    | zero => simp [bsLower]
    | succ n =>
      have hnf : n ≤ fuel := by omega
      have hhalf : (n + 1) / 2 < l.length :=
        Nat.lt_of_lt_of_le (Nat.div_lt_self (by omega) (by omega)) hl
      obtain ⟨k, hk⟩ : ∃ k, (n + 1) / 2 = k := ⟨_, rfl⟩
      have hkn : k ≤ n := by rw [← hk]; omega
      rw [hk] at hhalf
      simp only [bsLower]
      rw [hk]
      clear hk
      simp only [List.drop_eq_getElem_cons hhalf]
      split
      next hpm =>
        have h1 : n - k ≤ fuel := Nat.le_trans (Nat.sub_le n k) hnf
        have hlen : n - k ≤ (l.drop (k + 1)).length := by
          rw [List.length_drop, ← Nat.succ_sub_succ]
          exact Nat.sub_le_sub_right hl (k + 1)
        have hdp : PartitionedBy p (l.drop (k + 1)) :=
          partitioned_sublist (List.drop_sublist _ _) hp
        have hrec := ih (n - k) (l.drop (k + 1)) h1 hlen hdp
        rw [hrec, List.take_takeWhile, List.take_drop]
        have hs : k + 1 + (n - k) = n + 1 := by omega
        rw [hs]
        have hall : ∀ i (hi : i < (l.take (n + 1)).length), i < k + 1 →
            p (l.take (n + 1))[i] = true := by
          intro i hi hik
          simp only [List.getElem_take (h := hi)]
          by_cases hik' : i = k
          · subst hik'; exact hpm
          · exact partitioned_getElem hp (by have := List.length_take_le' (n + 1) l; omega) hhalf
              (by omega) hpm
        have htw := takeWhile_take_of_all (l.take (n + 1)) (k + 1)
          (by rw [List.length_take]; omega) hall
        rw [← List.take_takeWhile] at htw
        rw [htw, List.length_append, List.length_take, List.length_take, Nat.min_eq_left (by omega)]
      next hpm =>
        have hpf : p l[k] = false := by
          cases h : p l[k] with
          | false => rfl
          | true => exact absurd h hpm
        have h1 : k ≤ fuel := Nat.le_trans hkn hnf
        have hlen : k ≤ (l.take k).length := by
          rw [List.length_take]
          exact Nat.le_min.mpr ⟨Nat.le_refl k, Nat.le_of_lt hhalf⟩
        have hdp : PartitionedBy p (l.take k) := partitioned_sublist (List.take_sublist _ _) hp
        have hrec := ih k (l.take k) h1 hlen hdp
        rw [hrec, List.take_takeWhile, List.take_take, Nat.min_self]
        have hk' : k < (l.take (n + 1)).length := by
          rw [List.length_take]
          exact Nat.lt_min.mpr ⟨by omega, hhalf⟩
        have hstop : (l.take (n + 1)).takeWhile p = ((l.take (n + 1)).take k).takeWhile p :=
          takeWhile_stop _ _ hk' (by rw [List.getElem_take (h := hk')]; exact hpf)
        rw [← List.take_takeWhile, List.take_take, Nat.min_eq_left (by omega)] at hstop
        rw [← hstop]

/-- [lower.bound]/4 Complexity: the binary search evaluates the predicate at
most `log₂ n + 1` times on a range of `n` elements. -/
theorem bsCount_le (n : Nat) : bsCount n ≤ Nat.log2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [bsCount]
    | succ n =>
      cases n with
      | zero => simp [bsCount]
      | succ n =>
        have hbc : bsCount (n + 2) = 1 + max (bsCount (n + 1 - (n + 2) / 2)) (bsCount ((n + 2) / 2)) := by
          rw [bsCount]
        rw [hbc, show n + 1 + 1 = n + 2 from rfl]
        have h1 : n + 1 - (n + 2) / 2 < n + 2 := by omega
        have h2 : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
        have hle : n + 1 - (n + 2) / 2 ≤ (n + 2) / 2 := by omega
        have i1 := ih _ h1
        have i2 := ih _ h2
        have m1 := log2_le_mono hle
        have m2 := log2_le_mono (Nat.le_refl ((n + 2) / 2))
        have hlog : Nat.log2 ((n + 2) / 2) = Nat.log2 (n + 2) - 1 := log2_div_two (n + 2) (by omega)
        rw [hlog] at m1 m2
        have hpos : 1 ≤ Nat.log2 (n + 2) := by
          rw [Nat.log2_def (n + 2), ite_eq_left (by omega)]; omega
        omega

/-! ## Search keys -/

/-- The search key of the binary search algorithms: `value` together with the
comparison as applied in both directions, `lt e` being
`bool(invoke(comp, invoke(proj, e), value))` and `gt e` being
`bool(invoke(comp, value, invoke(proj, e)))`. -/
structure SearchKey (α : Type) where
  /-- `bool(invoke(comp, invoke(proj, e), value))` -/
  lt : α → Bool
  /-- `bool(invoke(comp, value, invoke(proj, e)))` -/
  gt : α → Bool

/-- The additional expectation of the `std` overloads of `equal_range` and
`binary_search`: `bool(comp(e, value))` implies `!bool(comp(value, e))`. -/
def SearchKey.Consistent (k : SearchKey α) : Prop := ∀ e, k.lt e = true → k.gt e = false

/-- [equal.range]/2, [binary.search]/2: the range is partitioned with respect
to both expressions formed by binding the search key. -/
def PartitionedForKey (k : SearchKey α) (l : List α) : Prop :=
  PartitionedBy k.lt l ∧ PartitionedBy (fun e => !k.gt e) l

/-- [alg.binary.search.general]/1: the search works on a partitioned sequence
and needs a logarithmic number of comparisons; the partitioning with respect
to the second expression follows from the first one under the consistency
condition only in the presence of an ordering, so it is assumed separately. -/
theorem partitionedForKey_of_consistent {k : SearchKey α} {l : List α}
    (h1 : PartitionedBy k.lt l) (h2 : PartitionedBy (fun e => !k.gt e) l) :
    PartitionedForKey k l := ⟨h1, h2⟩

/-! ## [lower.bound] -/

/-- A searching algorithm on `[first, last)`: it leaves the range unchanged
and returns an iterator into it. -/
structure BoundAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- Preconditions on the range. -/
  expects : List α → Prop
  /-- The offset from `first` of the returned iterator. -/
  result : List α → Nat
  /-- Complexity. -/
  complexity : Complexity

/-- The synopsis of [lower.bound], [upper.bound] and [binary.search] (and
the iterator/range pairs of [equal.range]): two `std` overloads with and
without `comp`, and the `ranges` iterator and range overloads with `comp`
and `proj` defaulted. -/
def searchOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, false, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩]

/-- [lower.bound]/2: the elements are partitioned with respect to
`bool(invoke(comp, invoke(proj, e), value))`. -/
def LowerBoundExpects (k : SearchKey α) (l : List α) : Prop := PartitionedBy k.lt l

/-- [lower.bound]/3: the furthermost iterator `i` in `[first, last]` such that
for every `j` in `[first, i)`, `bool(invoke(comp, invoke(proj, *j), value))`
is `true`; modelled as the length of the `lt`-prefix. -/
def lowerBoundKey (k : SearchKey α) (l : List α) : Nat := lowerBound k.lt l

theorem lowerBoundKey_all (k : SearchKey α) (l : List α) {i : Nat} (hi : i < l.length)
    (h : i < lowerBoundKey k l) : k.lt l[i] = true := lowerBound_all k.lt l hi h

theorem lowerBoundKey_furthest (k : SearchKey α) (l : List α) (hp : PartitionedBy k.lt l)
    {i : Nat} (hi : i < l.length) (h : ∀ j (hj : j < l.length), j < i → k.lt l[j] = true) :
    i ≤ lowerBoundKey k l := by
  rcases Nat.lt_or_ge (lowerBoundKey k l) i with hlt | hle
  · exfalso
    have hlen : lowerBoundKey k l < l.length := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt hi)
    have hnone := lowerBound_none k.lt l hp hlen (Nat.le_refl _)
    have hall := h (lowerBoundKey k l) hlen hlt
    rw [hall] at hnone
    simp at hnone
  · exact hle

/-- [lower.bound]/4 Complexity: at most `log₂(last − first) + O(1)`
comparisons and projections. -/
def lowerBoundComplexity : Complexity :=
  { comparisons := some (fun n => Nat.log2 n + 1), projections := some (fun n => Nat.log2 n + 1) }

/-- The specification of `std::lower_bound` / `ranges::lower_bound`. -/
def lowerBoundAlgorithm (k : SearchKey α) : BoundAlgorithm α :=
  { overloads := searchOverloads
    expects := LowerBoundExpects k
    result := lowerBoundKey k
    complexity := lowerBoundComplexity }

/-- The executable binary search computes the lower bound of the first `n`
elements, i.e. of the range `[first, first + n)`, with `log₂ n + 1`
evaluations of the predicate at most ([lower.bound]/3 and /4). -/
theorem bsLower_spec (p : α → Bool) (n : Nat) (l : List α) (hn : n ≤ l.length)
    (hp : PartitionedBy p l) : bsLower p n l = lowerBound p (l.take n) := by
  rw [bsLower_correct p n n l (Nat.le_refl n) hn hp, lowerBound, List.take_takeWhile]

theorem bsLower_full (p : α → Bool) (l : List α) (hp : PartitionedBy p l) :
    bsLower p l.length l = lowerBound p l := by
  rw [bsLower_spec p l.length l (Nat.le_refl _) hp, List.take_length]

/-! ## [upper.bound] -/

/-- [upper.bound]/2: the elements are partitioned with respect to
`!bool(invoke(comp, value, invoke(proj, e)))`. -/
def UpperBoundExpects (k : SearchKey α) (l : List α) : Prop := PartitionedBy (fun e => !k.gt e) l

/-- [upper.bound]/3: the furthermost iterator `i` in `[first, last]` such that
for every `j` in `[first, i)`, `!bool(invoke(comp, value, invoke(proj, *j)))`
is `true`; the lower bound of the negated reverse comparison. -/
def upperBoundKey (k : SearchKey α) (l : List α) : Nat := lowerBound (fun e => !k.gt e) l

theorem upperBoundKey_all (k : SearchKey α) (l : List α) {i : Nat} (hi : i < l.length)
    (h : i < upperBoundKey k l) : (!k.gt l[i]) = true := lowerBound_all _ l hi h

theorem upperBoundKey_none (k : SearchKey α) (l : List α) (hp : UpperBoundExpects k l)
    {i : Nat} (hi : i < l.length) (h : upperBoundKey k l ≤ i) : (!k.gt l[i]) = false :=
  lowerBound_none _ l hp hi h

/-- [upper.bound]/4 Complexity: at most `log₂(last − first) + O(1)`
comparisons and projections. -/
def upperBoundComplexity : Complexity := lowerBoundComplexity

/-- The specification of `std::upper_bound` / `ranges::upper_bound`. -/
def upperBoundAlgorithm (k : SearchKey α) : BoundAlgorithm α :=
  { overloads := searchOverloads
    expects := UpperBoundExpects k
    result := upperBoundKey k
    complexity := upperBoundComplexity }

/-- On a range partitioned for the key, the lower bound does not exceed the
upper bound: every element before the lower bound satisfies `lt`, hence (by
consistency) `!gt`, hence lies before the upper bound. -/
theorem lowerBoundKey_le_upperBoundKey {k : SearchKey α} (hc : k.Consistent) {l : List α}
    (h : PartitionedForKey k l) : lowerBoundKey k l ≤ upperBoundKey k l := by
  rcases Nat.lt_or_ge (upperBoundKey k l) (lowerBoundKey k l) with hlt | hle
  · exfalso
    have hi : upperBoundKey k l < l.length :=
      Nat.lt_of_lt_of_le hlt (lowerBound_le_length k.lt l)
    have h1 := lowerBound_all k.lt l hi hlt
    have h3 : k.gt l[upperBoundKey k l] = false := hc _ h1
    have h2 := upperBoundKey_none k l h.2 hi (Nat.le_refl _)
    rw [h3] at h2
    simp at h2
  · exact hle

/-! ## [equal.range] -/

/-- [equal.range]/2: the range is partitioned with respect to both
expressions; the `std` overloads additionally require consistency. -/
def EqualRangeExpects (o : Overload) (k : SearchKey α) (l : List α) : Prop :=
  PartitionedForKey k l ∧ (o.ns = Namespace.ranges ∨ k.Consistent)

/-- [equal.range]/3: `{lower_bound(first, last, value), upper_bound(first,
last, value)}`, with `comp` and `proj` for the `ranges` overloads. -/
def equalRangeKey (k : SearchKey α) (l : List α) : Nat × Nat :=
  (lowerBoundKey k l, upperBoundKey k l)

/-- [equal.range]/4 Complexity: at most `2 · log₂(last − first) + O(1)`
comparisons and projections. -/
def equalRangeComplexity : Complexity :=
  { comparisons := some (fun n => 2 * Nat.log2 n + 2), projections := some (fun n => 2 * Nat.log2 n + 2) }

/-- The specification of `std::equal_range` / `ranges::equal_range`: the
overloads of the synopsis, returning a pair of offsets. -/
structure EqualRangeAlgorithm (α : Type) where
  overloads : List Overload
  expects : Overload → List α → Prop
  result : List α → Nat × Nat
  complexity : Complexity

def equalRangeAlgorithm (k : SearchKey α) : EqualRangeAlgorithm α :=
  { overloads := searchOverloads
    expects := fun o => EqualRangeExpects o k
    result := equalRangeKey k
    complexity := equalRangeComplexity }

/-! ## [binary.search] -/

/-- The element `e` is equivalent to the key: `!bool(comp(e, value))` and
`!bool(comp(value, e))`. -/
def EquivalentToKey (k : SearchKey α) (e : α) : Prop := k.lt e = false ∧ k.gt e = false

/-- [binary.search]/3: `true` if and only if for some iterator `i` in
`[first, last)`, `!bool(invoke(comp, invoke(proj, *i), value)) &&
!bool(invoke(comp, value, invoke(proj, *i)))` is `true`. -/
def binarySearchKey (k : SearchKey α) (l : List α) : Bool :=
  l.any (fun e => !k.lt e && !k.gt e)

theorem binarySearchKey_iff (k : SearchKey α) (l : List α) :
    binarySearchKey k l = true ↔ ∃ (i : Nat) (_hi : i < l.length), EquivalentToKey k l[i] := by
  simp only [binarySearchKey, List.any_eq_true, EquivalentToKey, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_iff_getElem]
  constructor
  · intro hex
    obtain ⟨x, ⟨i, hi, rfl⟩, hlt, hgt⟩ := hex
    exact ⟨i, hi, hlt, hgt⟩
  · intro hex
    obtain ⟨i, hi, hlt, hgt⟩ := hex
    exact ⟨l[i], ⟨i, hi, rfl⟩, hlt, hgt⟩

/-- [binary.search]/2: the precondition is that of [equal.range]. -/
def BinarySearchExpects (o : Overload) (k : SearchKey α) (l : List α) : Prop :=
  EqualRangeExpects o k l

/-- [binary.search]/4 Complexity: at most `log₂(last − first) + O(1)`
comparisons and projections. -/
def binarySearchComplexity : Complexity := lowerBoundComplexity

/-- The specification of `std::binary_search` / `ranges::binary_search`. -/
structure BoolAlgorithm (α : Type) where
  overloads : List Overload
  expects : Overload → List α → Prop
  result : List α → Bool
  complexity : Complexity

def binarySearchAlgorithm (k : SearchKey α) : BoolAlgorithm α :=
  { overloads := searchOverloads
    expects := fun o => BinarySearchExpects o k
    result := binarySearchKey k
    complexity := binarySearchComplexity }

/-- On a range partitioned for the key, `binary_search` finds the key exactly
when the `[lower_bound, upper_bound)` subrange is non-empty. -/
theorem binarySearchKey_iff_bounds {k : SearchKey α} (l : List α) (h : PartitionedForKey k l) :
    binarySearchKey k l = true ↔ lowerBoundKey k l < upperBoundKey k l := by
  rw [binarySearchKey_iff]
  constructor
  · intro hex
    obtain ⟨i, hi, hlt, hgt⟩ := hex
    have h1 : lowerBoundKey k l ≤ i := by
      rcases Nat.lt_or_ge i (lowerBoundKey k l) with hlt' | hle
      · have := lowerBound_all k.lt l hi hlt'
        rw [this] at hlt; simp at hlt
      · exact hle
    have h2 : i < upperBoundKey k l := by
      rcases Nat.lt_or_ge i (upperBoundKey k l) with hlt' | hge
      · exact hlt'
      · exfalso
        have := upperBoundKey_none k l h.2 hi hge
        simp only [hgt, Bool.not_false] at this
        exact absurd this (by simp)
    omega
  · intro hne
    have hi : lowerBoundKey k l < l.length :=
      Nat.lt_of_lt_of_le hne (show upperBoundKey k l ≤ l.length from lowerBound_le_length _ l)
    refine ⟨lowerBoundKey k l, hi, ?_, ?_⟩
    · exact lowerBound_none k.lt l h.1 hi (Nat.le_refl _)
    · have h2 := upperBoundKey_all k l hi hne
      cases h3 : k.gt l[lowerBoundKey k l] with
      | false => rfl
      | true => rw [h3] at h2; simp at h2


end CppStd.Algorithms.Part05
