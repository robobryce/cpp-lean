import CppStd.Algorithms.Part06.LexCompare

/-!
# [alg.permutation.generators] Permutation generators
-/

namespace CppStd.Algorithms.Part06

variable {α : Type} [Inhabited α]

/-! ### Generic list lemmas -/

/-- The element at index `k` can be moved to the front. -/
theorem perm_cons_eraseIdx : ∀ (k : Nat) (l : List α), k < l.length →
    l.Perm (nth l k :: l.eraseIdx k) := by
  intro k
  induction k with
  | zero =>
    intro l hk
    cases l with
    | nil => exact absurd hk (by simp)
    | cons x xs => exact List.Perm.refl _
  | succ k' ih =>
    intro l hk
    cases l with
    | nil => exact absurd hk (by simp)
    | cons x xs =>
      have hk' : k' < xs.length := by simpa using hk
      rw [List.eraseIdx_cons_succ]
      show (x :: xs).Perm (nth xs k' :: (x :: xs.eraseIdx k'))
      exact (List.Perm.cons x (ih xs hk')).trans
        (List.perm_middle (l₁ := [nth xs k']) (a := x)).symm

omit [Inhabited α] in
/-- Replacing the element at index `k` yields a permutation of `a :: l.eraseIdx k`. -/
theorem set_perm_cons : ∀ (k : Nat) (l : List α) (a : α), k < l.length →
    (l.set k a).Perm (a :: l.eraseIdx k) := by
  intro k
  induction k with
  | zero =>
    intro l a hk
    cases l with
    | nil => exact absurd hk (by simp)
    | cons x xs => exact List.Perm.refl _
  | succ k' ih =>
    intro l a hk
    cases l with
    | nil => exact absurd hk (by simp)
    | cons x xs =>
      have hk' : k' < xs.length := by simpa using hk
      rw [List.set_cons_succ, List.eraseIdx_cons_succ]
      show (x :: xs.set k' a).Perm (a :: x :: xs.eraseIdx k')
      exact (List.Perm.cons x (ih xs a hk')).trans (List.perm_middle (l₁ := [x]) (a := a))

/-- Swapping the elements at `i` and `j` yields a permutation. -/
theorem swapPerm : ∀ (l : List α) (i j : Nat), i < l.length → j < l.length →
    ((l.set i (nth l j)).set j (nth l i)).Perm l := by
  intro l
  induction l with
  | nil => intro i j hi; exact absurd hi (by simp)
  | cons x xs ih =>
    intro i j hi hj
    cases i with
    | zero =>
      cases j with
      | zero => exact List.Perm.refl _
      | succ j' =>
        have hj' : j' < xs.length := by simpa using hj
        show (nth xs j' :: xs.set j' x).Perm (x :: xs)
        exact ((List.Perm.cons _ (set_perm_cons j' xs x hj')).trans
          (List.perm_middle (l₁ := [nth xs j']) (a := x))).trans
          (List.Perm.cons x (perm_cons_eraseIdx j' xs hj')).symm
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < xs.length := by simpa using hi
        show (nth xs i' :: xs.set i' x).Perm (x :: xs)
        exact ((List.Perm.cons _ (set_perm_cons i' xs x hi')).trans
          (List.perm_middle (l₁ := [nth xs i']) (a := x))).trans
          (List.Perm.cons x (perm_cons_eraseIdx i' xs hi')).symm
      | succ j' =>
        have hi' : i' < xs.length := by simpa using hi
        have hj' : j' < xs.length := by simpa using hj
        show (x :: ((xs.set i' (nth xs j')).set j' (nth xs i'))).Perm (x :: xs)
        exact List.Perm.cons x (ih i' j' hi' hj')

/-! ### The generators -/

/-- The indices `i` with `comp l[i] l[i+1]` (an "ascending" adjacent pair), in
decreasing order; its head is the rightmost such index. -/
def ascIdxs (comp : Comparator α) (l : List α) : List Nat :=
  (List.range (l.length - 1)).reverse.filter (fun i => comp (nth l i) (nth l (i + 1)))

/-- The rightmost index `j` with `j > i` and `l[i] < l[j]`; `i + 1` if there is none. -/
def lastLtIdx (comp : Comparator α) (l : List α) (i : Nat) : Nat :=
  ((List.range l.length).reverse.filter (fun j => decide (i < j) && comp (nth l i) (nth l j))).head?.getD (i + 1)

/-- `ranges::iter_swap` of positions `i` and `j`, followed by reversal of the suffix
starting at `i + 1` (which is descending, so it becomes ascending). -/
def swapReverse (l : List α) (i j : Nat) : List α :=
  ((l.set i (nth l j)).set j (nth l i)).take (i + 1) ++
    (((l.set i (nth l j)).set j (nth l i)).drop (i + 1)).reverse

/-- `std::ranges::next_permutation(first, last, comp)` ([alg.permutation.generators]/3):
returns `false` and transforms the range into the first (sorted) permutation if
the range is the last permutation, otherwise `true` and the next permutation. -/
def nextPerm (comp : Comparator α) (l : List α) : Bool × List α :=
  match (ascIdxs comp l).head? with
  | none => (false, l.reverse)
  | some i => (true, swapReverse l i (lastLtIdx comp l i))

/-- `std::ranges::prev_permutation(first, last, comp)` ([alg.permutation.generators]/3):
the dual of `next_permutation`, obtained by reversing the comparison. -/
def prevPerm (comp : Comparator α) (l : List α) : Bool × List α :=
  nextPerm (flip comp) l

/-- The descending analogue of `ascIdxs`: the indices `i` with `l[i] > l[i+1]`. -/
def descIdxs (comp : Comparator α) (l : List α) : List Nat := ascIdxs (flip comp) l

/-! ### `next_permutation` -/

/-- The sequence is the last permutation iff it has no ascending adjacent pair. -/
def IsLastPerm (comp : Comparator α) (l : List α) : Prop :=
  ∀ i, i + 1 < l.length → comp (nth l i) (nth l (i + 1)) = false

/-- The sequence is the first permutation iff it has no descending adjacent pair. -/
def IsFirstPerm (comp : Comparator α) (l : List α) : Prop := IsLastPerm (flip comp) l

theorem ascIdxs_eq_nil_iff (comp : Comparator α) (l : List α) :
    ascIdxs comp l = [] ↔ IsLastPerm comp l := by
  unfold ascIdxs IsLastPerm
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h i hi
    have hm : i ∈ (List.range (l.length - 1)).reverse :=
      List.mem_reverse.mpr (List.mem_range.mpr (by omega))
    rw [← Bool.not_eq_true]
    exact h i hm
  · intro h i hi
    have hr : i ∈ List.range (l.length - 1) := List.mem_reverse.mp hi
    rw [List.mem_range] at hr
    rw [Bool.not_eq_true]
    exact h i (by omega)

theorem ascIdxs_head_spec (comp : Comparator α) (l : List α) {i : Nat}
    (h : (ascIdxs comp l).head? = some i) : i + 1 < l.length ∧ comp (nth l i) (nth l (i + 1)) = true := by
  have hm : i ∈ ascIdxs comp l := List.mem_of_head? h
  rw [ascIdxs, List.mem_filter] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have : i ∈ List.range (l.length - 1) := List.mem_reverse.mp hm1
  rw [List.mem_range] at this
  exact ⟨by omega, hm2⟩

/-- [alg.permutation.generators]/5 Returns: `next_permutation` returns `false`
and transforms the sequence into the first permutation (the reversal of a
descending sequence) iff the sequence is the last permutation. -/
theorem nextPerm_isLast (comp : Comparator α) (l : List α) :
    nextPerm comp l = (false, l.reverse) ↔ IsLastPerm comp l := by
  unfold nextPerm
  split
  · rename_i h
    exact ⟨fun _ => (ascIdxs_eq_nil_iff comp l).mp (List.head?_eq_none_iff.mp h), fun _ => rfl⟩
  · rename_i i h
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · exact absurd hc (by simp)
    · have hl : (ascIdxs comp l).head? = none :=
        List.head?_eq_none_iff.mpr ((ascIdxs_eq_nil_iff comp l).mpr hc)
      rw [hl] at h
      exact absurd h (by simp)

/-- The "not last" case: the next permutation exists. -/
theorem nextPerm_notLast (comp : Comparator α) (l : List α) (h : ¬ IsLastPerm comp l) :
    ∃ i, i + 1 < l.length ∧ comp (nth l i) (nth l (i + 1)) = true ∧
      nextPerm comp l = (true, swapReverse l i (lastLtIdx comp l i)) := by
  have hne : ascIdxs comp l ≠ [] := fun hc => h ((ascIdxs_eq_nil_iff comp l).mp hc)
  cases hl : ascIdxs comp l with
  | nil => exact absurd hl hne
  | cons i is =>
    have hh : (ascIdxs comp l).head? = some i := by rw [hl]; rfl
    obtain ⟨h1, h2⟩ := ascIdxs_head_spec comp l hh
    refine ⟨i, h1, h2, ?_⟩
    unfold nextPerm
    rw [hh]

/-- Since `l[i] < l[i+1]`, the index `i + 1` is a candidate, so `lastLtIdx` returns
an index in range. -/
theorem lastLtIdx_lt (comp : Comparator α) (l : List α) {i : Nat} (h1 : i + 1 < l.length)
    (h2 : comp (nth l i) (nth l (i + 1)) = true) : lastLtIdx comp l i < l.length := by
  unfold lastLtIdx
  have hm : i + 1 ∈ (List.range l.length).reverse.filter
      (fun j => decide (i < j) && comp (nth l i) (nth l j)) := by
    rw [List.mem_filter]
    refine ⟨List.mem_reverse.mpr (List.mem_range.mpr h1), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_self i, h2⟩
  cases hf : (List.range l.length).reverse.filter (fun j => decide (i < j) && comp (nth l i) (nth l j)) with
  | nil => rw [hf] at hm; exact absurd hm (by simp)
  | cons j js =>
    show j < l.length
    have hm' : j ∈ (List.range l.length).reverse.filter
        (fun j => decide (i < j) && comp (nth l i) (nth l j)) := by
      rw [hf]; exact List.mem_cons_self
    rw [List.mem_filter] at hm'
    have := List.mem_reverse.mp hm'.1
    rw [List.mem_range] at this
    exact this

/-- [alg.permutation.generators]/5: the result is a permutation of the input. -/
theorem nextPerm_perm (comp : Comparator α) (l : List α) : (nextPerm comp l).2.Perm l := by
  unfold nextPerm
  split
  · show l.reverse.Perm l
    exact List.reverse_perm (α := α) l
  · rename_i i h
    obtain ⟨h1, h2⟩ := ascIdxs_head_spec comp l h
    show (swapReverse l i (lastLtIdx comp l i)).Perm l
    have hp : ((l.set i (nth l (lastLtIdx comp l i))).set (lastLtIdx comp l i) (nth l i)).Perm l :=
      swapPerm l i (lastLtIdx comp l i) (by omega) (lastLtIdx_lt comp l h1 h2)
    unfold swapReverse
    generalize hx : (l.set i (nth l (lastLtIdx comp l i))).set (lastLtIdx comp l i) (nth l i) = s at hp
    show (s.take (i + 1) ++ (s.drop (i + 1)).reverse).Perm l
    have hA : (s.take (i + 1) ++ (s.drop (i + 1)).reverse).Perm
        ((s.drop (i + 1)).reverse ++ s.take (i + 1)) := List.perm_append_comm
    have hB : ((s.drop (i + 1)).reverse ++ s.take (i + 1)).Perm (s.drop (i + 1) ++ s.take (i + 1)) :=
      List.Perm.append_right _ (List.reverse_perm (α := α) (s.drop (i + 1)))
    have hC : (s.drop (i + 1) ++ s.take (i + 1)).Perm (s.take (i + 1) ++ s.drop (i + 1)) :=
      List.perm_append_comm
    have hD : (s.take (i + 1) ++ s.drop (i + 1)).Perm l := by rw [List.take_append_drop]; exact hp
    exact hA.trans (hB.trans (hC.trans hD))

/-- [alg.permutation.generators]/6 Complexity: at most `(last - first) / 2` swaps:
one `iter_swap` plus `⌊m / 2⌋` swaps to reverse a suffix of length `m`. -/
def nextPermSwaps (comp : Comparator α) (l : List α) : Nat :=
  match (ascIdxs comp l).head? with
  | none => l.length / 2
  | some i => 1 + (l.length - i - 1) / 2

/-- The bound on the number of swaps; the last case reverses the whole sequence. -/
theorem nextPermSwaps_bound (comp : Comparator α) (l : List α) :
    nextPermSwaps comp l ≤ l.length / 2 + 1 := by
  unfold nextPermSwaps
  split
  · omega
  · rename_i i h
    obtain ⟨h1, _⟩ := ascIdxs_head_spec comp l h
    omega

/-- `prev_permutation` is `next_permutation` with the reversed comparison, so all
results transfer: it returns `false` and the last permutation iff the sequence is
the first permutation (sorted ascending), and the result is a permutation. -/
theorem prevPerm_isFirst (comp : Comparator α) (l : List α) :
    prevPerm comp l = (false, l.reverse) ↔ IsFirstPerm comp l := nextPerm_isLast (flip comp) l

theorem prevPerm_perm (comp : Comparator α) (l : List α) : (prevPerm comp l).2.Perm l :=
  nextPerm_perm (flip comp) l

/-! ### `is_permutation` -/

/-- Number of elements of `l` equivalent to `a` under `comp`. -/
def countEquiv (comp : Comparator α) (a : α) (l : List α) : Nat :=
  l.countP (fun b => comp a b = false ∧ comp b a = false)

/-- The specification of `is_permutation` ([alg.permutation.generators]/8 Returns):
same length, and every equivalence class occurs the same number of times in both
sequences. -/
def IsPermR (comp : Comparator α) (l1 l2 : List α) : Prop :=
  l1.length = l2.length ∧ ∀ a, countEquiv comp a l1 = countEquiv comp a l2

/-- `std::ranges::is_permutation(first1, last1, first2, last2, comp)`
([alg.permutation.generators]/8): the computable form of `IsPermR`, checking the
equivalence classes that occur in the sequences. -/
def isPerm (comp : Comparator α) (l1 l2 : List α) : Bool :=
  decide (l1.length = l2.length) &&
    List.all (l1 ++ l2) (fun a => decide (countEquiv comp a l1 = countEquiv comp a l2))

omit [Inhabited α] in
theorem isPerm_eq_true_iff (comp : Comparator α) (l1 l2 : List α) :
    isPerm comp l1 l2 = true ↔
      l1.length = l2.length ∧ ∀ a ∈ l1 ++ l2, countEquiv comp a l1 = countEquiv comp a l2 := by
  unfold isPerm
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_append, decide_eq_true_eq]

omit [Inhabited α] in
/-- Comparison with an element is unchanged when the element is replaced by an
equivalent one. -/
theorem comp_congr (H : IsStrictWeakOrder comp) {a b : α} (h : Equiv comp a b) (c : α) :
    (comp a c = false ↔ comp b c = false) ∧ (comp c a = false ↔ comp c b = false) := by
  constructor
  · constructor
    · intro hac
      cases hbc : comp b c with
      | true => exact absurd (H.compatRight h.symm hbc) (by rw [hac]; simp)
      | false => rfl
    · intro hbc
      cases hac : comp a c with
      | true => exact absurd (H.compatRight h hac) (by rw [hbc]; simp)
      | false => rfl
  · constructor
    · intro hca
      cases hcb : comp c b with
      | true => exact absurd (H.compatLeft h hcb) (by rw [hca]; simp)
      | false => rfl
    · intro hcb
      cases hca : comp c a with
      | true => exact absurd (H.compatLeft h.symm hca) (by rw [hcb]; simp)
      | false => rfl

omit [Inhabited α] in
/-- Equivalence classes have the same count: if `a ≡ b` then `a` and `b` count the
same elements of any sequence. -/
theorem countEquiv_congr (H : IsStrictWeakOrder comp) {a b : α} (h : Equiv comp a b) (l : List α) :
    countEquiv comp a l = countEquiv comp b l := by
  unfold countEquiv
  refine List.countP_congr (fun c _ => ?_)
  simp only [decide_eq_true_eq]
  obtain ⟨e1, e2⟩ := comp_congr H h c
  exact ⟨fun hc => ⟨e1.mp hc.1, e2.mp hc.2⟩, fun hc => ⟨e1.mpr hc.1, e2.mpr hc.2⟩⟩

omit [Inhabited α] in
/-- A positive count yields an element equivalent to `a`. -/
theorem exists_equiv_of_countEquiv_pos {comp : Comparator α} {a : α} {l : List α}
    (h : 0 < countEquiv comp a l) : ∃ b ∈ l, Equiv comp a b := by
  rw [countEquiv, List.countP_pos_iff] at h
  obtain ⟨b, hb, hb'⟩ := h
  simp only [decide_eq_true_eq] at hb'
  exact ⟨b, hb, hb'⟩

omit [Inhabited α] in
/-- Under a strict weak order, the computable `is_permutation` is equivalent to
the specification `IsPermR`: classes not occurring in either sequence have count
zero in both. -/
theorem isPerm_spec (H : IsStrictWeakOrder comp) (l1 l2 : List α) :
    isPerm comp l1 l2 = true ↔ IsPermR comp l1 l2 := by
  rw [isPerm_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a => ?_⟩
    by_cases hb1 : ∃ b ∈ l1, Equiv comp a b
    · obtain ⟨b, hb, hb'⟩ := hb1
      exact (countEquiv_congr H hb' l1).trans
        ((h2 b (List.mem_append.mpr (Or.inl hb))).trans (countEquiv_congr H hb'.symm l2))
    · by_cases hb2 : ∃ b ∈ l2, Equiv comp a b
      · obtain ⟨b, hb, hb'⟩ := hb2
        exact (countEquiv_congr H hb' l1).trans
          ((h2 b (List.mem_append.mpr (Or.inr hb))).trans (countEquiv_congr H hb'.symm l2))
      · -- no element equivalent to `a` occurs in either sequence
        have hz : ∀ (l : List α) (hl : ∀ b ∈ l, ¬ Equiv comp a b), countEquiv comp a l = 0 := by
          intro l hl
          rw [countEquiv, List.countP_eq_zero]
          intro b hb
          simp only [decide_eq_true_eq]
          rintro ⟨h1', h2'⟩
          exact hl b hb ⟨h1', h2'⟩
        rw [hz l1 (fun b hb h => hb1 ⟨b, hb, h⟩), hz l2 (fun b hb h => hb2 ⟨b, hb, h⟩)]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a _ => h2 a⟩

omit [Inhabited α] in
omit [Inhabited α] in
omit [Inhabited α] in
/-- `is_permutation` is reflexive, symmetric and transitive under a strict weak
order ([alg.permutation.generators]/8 Remarks). -/
theorem isPerm_refl (comp : Comparator α) (l : List α) : isPerm comp l l = true :=
  (isPerm_eq_true_iff _ _ _).mpr ⟨rfl, fun _ _ => rfl⟩

omit [Inhabited α] in
theorem IsPermR.symm {comp : Comparator α} {l1 l2 : List α} (h : IsPermR comp l1 l2) :
    IsPermR comp l2 l1 := ⟨h.1.symm, fun a => (h.2 a).symm⟩

omit [Inhabited α] in
theorem IsPermR.trans {comp : Comparator α} {l1 l2 l3 : List α} (e1 : IsPermR comp l1 l2)
    (e2 : IsPermR comp l2 l3) : IsPermR comp l1 l3 :=
  ⟨e1.1.trans e2.1, fun a => (e1.2 a).trans (e2.2 a)⟩

omit [Inhabited α] in
theorem isPerm_symm (H : IsStrictWeakOrder comp) {l1 l2 : List α} (h : isPerm comp l1 l2 = true) :
    isPerm comp l2 l1 = true := (isPerm_spec H _ _).mpr ((isPerm_spec H _ _).mp h).symm

omit [Inhabited α] in
theorem isPerm_trans (H : IsStrictWeakOrder comp) {l1 l2 l3 : List α} (h1 : isPerm comp l1 l2 = true)
    (h2 : isPerm comp l2 l3 = true) : isPerm comp l1 l3 = true :=
  (isPerm_spec H l1 l3).mpr (((isPerm_spec H l1 l2).mp h1).trans ((isPerm_spec H l2 l3).mp h2))

omit [Inhabited α] in
/-- A permutation preserves the equivalence-class counts. -/
theorem Perm.countEquiv (comp : Comparator α) (h : l1.Perm l2) (a : α) :
    countEquiv comp a l1 = countEquiv comp a l2 := h.countP_eq _

omit [Inhabited α] in
theorem Perm.isPerm (comp : Comparator α) (h : l1.Perm l2) : isPerm comp l1 l2 = true :=
  (isPerm_eq_true_iff _ _ _).mpr ⟨h.length_eq, fun a _ => Perm.countEquiv comp h a⟩

omit [Inhabited α] in
/-- For equality as the comparison, `is_permutation` holds iff `l1 ~ l2`
([alg.permutation.generators]/8 Returns: `is_permutation` generalizes permutation
to equivalence classes). -/
theorem isPerm_eq_perm [DecidableEq α] (l1 l2 : List α) :
    isPerm (fun a b => decide (a ≠ b)) l1 l2 = true ↔ l1.Perm l2 := by
  have hc : ∀ (l : List α) (a : α), countEquiv (fun a b => decide (a ≠ b)) a l = List.count a l := by
    intro l a
    unfold countEquiv
    show List.countP (fun b => decide (decide (a ≠ b) = false ∧ decide (b ≠ a) = false)) l =
      List.countP (fun b => b == a) l
    refine List.countP_congr (fun b _ => ?_)
    by_cases h : a = b
    · subst h; simp
    · have hb : b ≠ a := Ne.symm h
      simp [h, hb]
  constructor
  · intro h
    have e := (isPerm_eq_true_iff _ _ _).mp h
    refine List.perm_iff_count.mpr (fun a => ?_)
    by_cases ha : a ∈ l1 ++ l2
    · rw [← hc, ← hc]; exact e.2 a ha
    · have h1' : a ∉ l1 := fun hm => ha (by simp [hm])
      have h2' : a ∉ l2 := fun hm => ha (by simp [hm])
      rw [List.count_eq_zero_of_not_mem h1', List.count_eq_zero_of_not_mem h2']
  · intro h
    refine (isPerm_eq_true_iff _ _ _).mpr ⟨h.length_eq, fun a _ => ?_⟩
    rw [hc, hc]
    exact h.count a

/-- Overloads of `is_permutation` and the generators ([alg.permutation.generators]/1). -/
def permGeneratorOverloads : List Overload :=
  [ { ns := .std, params := [{ name := "BidirIt", constraint := none }], hasCompare := false },
    { ns := .std, params := [{ name := "BidirIt", constraint := none }, TemplateParam.comp] },
    { ns := .ranges, params := [TemplateParam.named "I" .bidirectionalIterator, TemplateParam.named "S" .sentinelFor,
        TemplateParam.comp, { name := "Proj", constraint := none }], hasProj := true },
    { ns := .ranges, params := [TemplateParam.named "R" .bidirectionalRange, TemplateParam.comp,
        { name := "Proj", constraint := none }], hasProj := true },
    { ns := .std, params := [{ name := "ForwardIt1", constraint := none }, { name := "ForwardIt2", constraint := none }],
      hasCompare := false },
    { ns := .std, params := [{ name := "ForwardIt1", constraint := none }, { name := "ForwardIt2", constraint := none },
        TemplateParam.cmp] },
    { ns := .ranges, params := [TemplateParam.named "I1" .forwardIterator, TemplateParam.named "S1" .sentinelFor,
        TemplateParam.named "I2" .forwardIterator, TemplateParam.named "S2" .sentinelFor, TemplateParam.comp,
        { name := "Proj1", constraint := none }, { name := "Proj2", constraint := none }], hasProj := true },
    { ns := .ranges, params := [TemplateParam.named "R1" .forwardRange, TemplateParam.named "R2" .forwardRange,
        TemplateParam.comp, { name := "Proj1", constraint := none }, { name := "Proj2", constraint := none }],
      hasProj := true } ]

#guard nextPerm lessNat [1, 2, 3] = (true, [1, 3, 2])
#guard nextPerm lessNat [3, 2, 1] = (false, [1, 2, 3])
#guard nextPerm lessNat [1, 1, 2] = (true, [1, 2, 1])
#guard prevPerm lessNat [1, 2, 3] = (false, [3, 2, 1])
#guard prevPerm lessNat [1, 3, 2] = (true, [1, 2, 3])
#guard isPerm lessNat [1, 2, 2] [2, 1, 2] = true
#guard isPerm lessNat [1, 2] [1, 2, 2] = false

end CppStd.Algorithms.Part06
