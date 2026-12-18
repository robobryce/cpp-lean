import CppStd.Algorithms.Part03.Scan
import CppStd.Algorithms.Part03.Quantifiers

/-!
# Generic building blocks for the algorithms of [alg.nonmodifying]

* `scan`/`scanLast`: a scan of `d` positions starting at `i` evaluating a
  condition once per position ([alg.find], [alg.find.last]).
* `matchN`: "for every `n < count`, the condition holds at `i + n`" with its
  cost ([alg.find.end], [alg.search], [alg.search] `search_n`).
* `anyN`: "for some `j < count`, the condition holds at `i + j`" with its
  cost ([alg.find.first.of]).
* `countN`: number of positions satisfying a condition ([alg.count]).
* `equalFrom`: "the condition holds at every one of `d` positions" with its
  cost ([alg.equal]).
-/

namespace CppStd.Algorithms.Part03

/-! ## Scans with unit cost -/

/-- Scan `d` positions from `i`, evaluating `E` once per position. -/
def scan (E : Nat → Bool) (d i : Nat) : Nat × Nat := findFrom (fun k => (E k, 1)) d i

/-- Scan `d` positions from `i` for the last position satisfying `E`,
evaluating `E` once per position. -/
def scanLast (E : Nat → Bool) (d i : Nat) : Nat × Nat := findLastFrom (fun k => (E k, 1)) d i

theorem scan_le (E : Nat → Bool) (d i : Nat) :
    i ≤ (scan E d i).1 ∧ (scan E d i).1 ≤ i + d := findFrom_le _ _ _

theorem scanLast_le (E : Nat → Bool) (d i : Nat) :
    i ≤ (scanLast E d i).1 ∧ (scanLast E d i).1 ≤ i + d := findLastFrom_le _ _ _

/-- [alg.find]/2: the scan returns the first position in `[i, i + d)` where
`E` holds, or `i + d`. -/
theorem scan_first (E : Nat → Bool) (d i : Nat) : FirstAt E (i + d) i (scan E d i).1 :=
  findFrom_first _ _ _

/-- [alg.find.last]/2: the scan returns the last position in `[i, i + d)`
where `E` holds, or `i + d`. -/
theorem scanLast_last (E : Nat → Bool) (d i : Nat) : LastAt E (i + d) i (scanLast E d i).1 :=
  findLastFrom_last _ _ _

/-- [alg.find]/3, [alg.adjacent.find]/3: the scan evaluates `E` once at every
position from `i` up to the result (inclusive, when the result is below
`last`), i.e. exactly `min (r - i + 1) d` times where `r` is the result. -/
theorem scan_cost (E : Nat → Bool) (d i : Nat) :
    (scan E d i).2 = (scan E d i).1 - i + if (scan E d i).1 < i + d then 1 else 0 :=
  findFrom_cost_one _ (fun _ => rfl) _ _

/-- [alg.find]/3: at most `d` evaluations. -/
theorem scan_cost_le (E : Nat → Bool) (d i : Nat) : (scan E d i).2 ≤ d := by
  exact Nat.le_trans (findFrom_cost_le (E := fun k => (E k, 1)) 1 (fun _ => Nat.le_refl _) d i)
    (Nat.le_of_eq (Nat.one_mul d))

/-- [alg.find.last]/3: at most `d` evaluations. -/
theorem scanLast_cost_le (E : Nat → Bool) (d i : Nat) : (scanLast E d i).2 ≤ d := by
  exact Nat.le_trans (findLastFrom_cost_le (E := fun k => (E k, 1)) 1 (fun _ => Nat.le_refl _) d i)
    (Nat.le_of_eq (Nat.one_mul d))

/-- The exact count of [alg.adjacent.find]/3 for a scan of `d` positions from
`0`: `min ((i - first) + 1) (d)` where `i` is the result. -/
theorem scan_cost_min (E : Nat → Bool) (d : Nat) (_hd : 0 < d) :
    (scan E d 0).2 = min ((scan E d 0).1 + 1) d := by
  rw [scan_cost]
  have h := scan_le E d 0
  obtain ⟨h1, h2⟩ := h
  rcases Nat.lt_or_ge (scan E d 0).1 d with hlt | hge
  · rw [if_pos (by omega), Nat.min_def]
    simp only [Nat.sub_zero]
    rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
    have : (scan E d 0).1 = d := by omega
    rw [this, Nat.min_def]
    simp only [Nat.sub_zero]
    rw [if_neg (by omega)]
    rfl

/-! ## "For every non-negative integer `n < count`" -/

/-- Whether the condition holds at the `m` positions `i, ..., i + m - 1`,
together with the number of evaluations (short-circuiting). -/
def matchN (c : Nat → Bool) (m i : Nat) : Bool × Nat :=
  match m with
  | 0 => (true, 0)
  | m + 1 => if c i then ((matchN c m (i + 1)).1, (matchN c m (i + 1)).2 + 1) else (false, 1)

theorem matchN_cost (c : Nat → Bool) (m i : Nat) : (matchN c m i).2 ≤ m := by
  induction m generalizing i with
  | zero => simp [matchN]
  | succ m ih =>
    rw [matchN]
    split
    · next h => dsimp only; have := ih (i + 1); omega
    · omega

theorem matchN_true {c : Nat → Bool} {m i : Nat} (h : ∀ n, n < m → c (i + n) = true) :
    (matchN c m i).1 = true := by
  induction m generalizing i with
  | zero => simp [matchN]
  | succ m ih =>
    rw [matchN, if_pos (by simpa using h 0 (Nat.succ_pos m))]
    refine ih (fun n hn => ?_)
    have := h (n + 1) (by omega)
    rw [Nat.add_assoc, Nat.add_comm 1 n]
    exact this

theorem matchN_false {c : Nat → Bool} {m i : Nat} (h : ∃ n, n < m ∧ c (i + n) = false) :
    (matchN c m i).1 = false := by
  rcases h with ⟨n, hn, hc⟩
  induction m generalizing i n with
  | zero => omega
  | succ m ih =>
    rw [matchN]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hc' : c i = false := hc
      simp [hc']
    · split
      · next hc0 =>
        rw [ih (n - 1) (by omega) (by rw [show i + 1 + (n - 1) = i + n from by omega]; exact hc)]
      · rfl

theorem matchN_all {c : Nat → Bool} {m i : Nat} (h : (matchN c m i).1 = true) :
    ∀ n, n < m → c (i + n) = true := by
  induction m generalizing i with
  | zero => intro n hn; omega
  | succ m ih =>
    by_cases hc : c i = true
    · rw [matchN, if_pos hc] at h
      dsimp only at h
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simpa using hc
      · have := ih h (n - 1) (by omega)
        rwa [show i + 1 + (n - 1) = i + n from by omega] at this
    · rw [matchN, if_neg hc] at h
      simp at h

theorem matchN_iff (c : Nat → Bool) (m i : Nat) :
    (matchN c m i).1 = true ↔ ∀ n, n < m → c (i + n) = true :=
  ⟨matchN_all, matchN_true⟩

/-- Whether the condition holds at some `j` among the `m` positions
`i, ..., i + m - 1`, together with the number of evaluations. -/
def anyN (p : Nat → Bool) (m i : Nat) : Bool × Nat :=
  match m with
  | 0 => (false, 0)
  | m + 1 => if p i then (true, 1) else ((anyN p m (i + 1)).1, (anyN p m (i + 1)).2 + 1)

theorem anyN_cost (p : Nat → Bool) (m i : Nat) : (anyN p m i).2 ≤ m := by
  induction m generalizing i with
  | zero => simp [anyN]
  | succ m ih =>
    rw [anyN]
    split
    · omega
    · dsimp only; have := ih (i + 1); omega

theorem anyN_true {p : Nat → Bool} {m i : Nat} (h : ∃ j, j < m ∧ p (i + j) = true) :
    (anyN p m i).1 = true := by
  rcases h with ⟨j, hj, hp⟩
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    rw [anyN]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · have hp' : p i = true := hp
      simp [hp']
    · split
      · rfl
      · next hc =>
        have hj' : j - 1 < m := by omega
        rw [ih (j - 1) hj' (by rw [show i + 1 + (j - 1) = i + j from by omega]; exact hp)]

theorem anyN_false {p : Nat → Bool} {m i : Nat} (h : ∀ j, j < m → p (i + j) = false) :
    (anyN p m i).1 = false := by
  induction m generalizing i with
  | zero => simp [anyN]
  | succ m ih =>
    have h0 : p i = false := h 0 (Nat.succ_pos m)
    rw [anyN, if_neg (by rw [h0]; simp)]
    refine ih (fun j hj => ?_)
    have := h (j + 1) (by omega)
    rw [Nat.add_comm j 1, ← Nat.add_assoc] at this
    exact this

theorem anyN_exists {p : Nat → Bool} {m i : Nat} (h : (anyN p m i).1 = true) :
    ∃ j, j < m ∧ p (i + j) = true := by
  induction m generalizing i with
  | zero => simp [anyN] at h
  | succ m ih =>
    rw [anyN] at h
    split at h
    · exact ⟨0, Nat.succ_pos m, by simpa using ‹p i = true›⟩
    · obtain ⟨j, hj, hp⟩ := ih h
      refine ⟨j + 1, by omega, ?_⟩
      rw [Nat.add_assoc, Nat.add_comm 1 j] at hp
      exact hp

theorem anyN_iff (p : Nat → Bool) (m i : Nat) :
    (anyN p m i).1 = true ↔ ∃ j, j < m ∧ p (i + j) = true :=
  ⟨anyN_exists, anyN_true⟩

/-! ## Counting -/

/-- Count the positions among `i, ..., i + d - 1` where `E` holds, together
with the number of evaluations. -/
def countN (E : Nat → Bool) (d i : Nat) : Nat × Nat :=
  match d with
  | 0 => (0, 0)
  | d + 1 =>
    ((countN E d (i + 1)).1 + if E i then 1 else 0, (countN E d (i + 1)).2 + 1)

/-- The number of positions in `[i, i + d)` where `E` holds. -/
def countOf (E : Nat → Bool) (d i : Nat) : Nat :=
  match d with
  | 0 => 0
  | d + 1 => (if E i then 1 else 0) + countOf E d (i + 1)

/-- Evaluations only depend on the positions in the scanned range. -/
theorem countN_congr {E E' : Nat → Bool} (d i : Nat) (h : ∀ k, i ≤ k → k < i + d → E k = E' k) :
    countN E d i = countN E' d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [countN, countN, h i (Nat.le_refl i) (by omega)]
    have := ih (i + 1) (fun k hk1 hk2 => h k (by omega) (by omega))
    try dsimp only at this ⊢
    rw [this]

/-- A scan of `d` positions from `i + 1` is a scan from `i` with the
condition shifted by one. -/
theorem countN_shift (E : Nat → Bool) (d i : Nat) :
    countN (fun k => E (k + 1)) d i = countN E d (i + 1) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    have := ih (i + 1)
    rw [countN, countN]
    try dsimp only at this ⊢
    rw [this]

/-- [alg.count]/2: the count is the number of iterators in the range for which
`E` holds. -/
theorem countN_count (E : Nat → Bool) (d i : Nat) : (countN E d i).1 = countOf E d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [countN, ih]
    dsimp only
    rw [countOf, Nat.add_comm (countOf E d (i + 1))]

/-- [alg.count]/3: exactly `d` applications. -/
theorem countN_cost (E : Nat → Bool) (d i : Nat) : (countN E d i).2 = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => rw [countN, ih]; try rfl

/-- The count of a list as the count of its positions: `countOf` over `[0, xs.length)`
agrees with `List.countP`. -/
theorem countOf_eq_countP (E : α → Bool) (xs : List α) :
    countOf (fun k => At E xs k) xs.length 0 = xs.countP E := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 : countN (fun k => At E (x :: xs) k) xs.length 1
        = countN (fun k => At E xs k) xs.length 0 := by
      rw [← countN_shift (fun k => At E (x :: xs) k) xs.length 0]
      exact congrArg (fun F => countN F xs.length 0) (funext (fun k => At_succ E x xs k))
    show countOf (fun k => At E (x :: xs) k) (xs.length + 1) 0 = List.countP E (x :: xs)
    rw [countOf, ← countN_count (fun k => At E (x :: xs) k) xs.length 1, h1, countN_count, ih,
      At_zero, List.countP_cons]
    simp only [Nat.add_comm]

/-! ## Equality of ranges -/

/-- Whether the condition holds at every one of the positions `i, ..., i + d - 1`,
together with the number of evaluations (short-circuiting). -/
def equalFrom (c : Nat → Bool) (d i : Nat) : Bool × Nat :=
  match d with
  | 0 => (true, 0)
  | d + 1 =>
    if c i then ((equalFrom c d (i + 1)).1, (equalFrom c d (i + 1)).2 + 1) else (false, 1)

theorem equalFrom_true {c : Nat → Bool} {d i : Nat} (h : ∀ n, n < d → c (i + n) = true) :
    (equalFrom c d i).1 = true := by
  induction d generalizing i with
  | zero => simp [equalFrom]
  | succ d ih =>
    rw [equalFrom, if_pos (by simpa using h 0 (Nat.succ_pos d))]
    refine ih (fun n hn => ?_)
    have := h (n + 1) (by omega)
    rw [Nat.add_assoc, Nat.add_comm 1 n]
    exact this

theorem equalFrom_false {c : Nat → Bool} {d i : Nat} (h : ∃ n, n < d ∧ c (i + n) = false) :
    (equalFrom c d i).1 = false := by
  rcases h with ⟨n, hn, hc⟩
  induction d generalizing i n with
  | zero => omega
  | succ d ih =>
    rw [equalFrom]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hc' : c i = false := hc
      simp [hc']
    · split
      · next hc0 =>
        rw [ih (n - 1) (by omega) (by rw [show i + 1 + (n - 1) = i + n from by omega]; exact hc)]
      · rfl

/-- [alg.equal]/3: at most `d` applications. -/
theorem equalFrom_cost (c : Nat → Bool) (d i : Nat) : (equalFrom c d i).2 ≤ d := by
  induction d generalizing i with
  | zero => simp [equalFrom]
  | succ d ih =>
    rw [equalFrom]
    split
    · next h => dsimp only; have := ih (i + 1); omega
    · omega

theorem equalFrom_all {c : Nat → Bool} {d i : Nat} (h : (equalFrom c d i).1 = true) :
    ∀ n, n < d → c (i + n) = true := by
  induction d generalizing i with
  | zero => intro n hn; omega
  | succ d ih =>
    by_cases hc : c i = true
    · rw [equalFrom, if_pos hc] at h
      try dsimp only at h
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simpa using hc
      · have := ih h (n - 1) (by omega)
        rwa [show i + 1 + (n - 1) = i + n from by omega] at this
    · rw [equalFrom, if_neg hc] at h
      simp at h

theorem equalFrom_iff (c : Nat → Bool) (d i : Nat) :
    (equalFrom c d i).1 = true ↔ ∀ n, n < d → c (i + n) = true :=
  ⟨equalFrom_all, equalFrom_true⟩

/-! ## Overloads of this unit with a `first2`-only variant -/

/-- `mkOverload` with an explicit `first2Only` flag. -/
def mkOverload2 (name : String) (ns : NS) (parallel : Bool) (category : IteratorCategory)
    (byRange first2Only hasPred hasProj : Bool) : Overload where
  name := name
  ns := ns
  parallel := parallel
  constexpr := !parallel
  category := category
  byRange := byRange
  first2Only := first2Only
  hasPred := hasPred
  hasProj := hasProj

theorem mkOverload2_wellFormed (name ns parallel category byRange first2Only hasPred hasProj)
    (h : byRange = true → ns = .ranges)
    (h' : parallel = true → category = .forward ∨ category = .randomAccess)
    (h'' : first2Only = true → ns = .std) :
    Overload.WellFormed (mkOverload2 name ns parallel category byRange first2Only hasPred hasProj) := by
  simp only [mkOverload2, Overload.WellFormed]
  refine ⟨?_, h', ?_, ?_⟩
  · simp
  · intro hb
    exact h hb
  · intro hf
    exact h'' hf

theorem mkOverload_eq (name ns parallel category byRange hasPred hasProj) :
    mkOverload name ns parallel category byRange hasPred hasProj =
      mkOverload2 name ns parallel category byRange false hasPred hasProj := rfl

instance overloadsDecidable (o : Overload) : Decidable (Overload.WellFormed o) := by
  unfold Overload.WellFormed
  infer_instance

/-- `true` iff every overload in the list is well-formed. -/
def allWellFormed (os : List Overload) : Bool := os.all (fun o => decide (Overload.WellFormed o))

theorem allWellFormed_iff (os : List Overload) : allWellFormed os = true ↔ Overload.WellFormedAll os := by
  simp only [allWellFormed, List.all_eq_true, Overload.WellFormedAll]
  constructor
  · intro h o ho
    have := h o ho
    rwa [decide_eq_true_eq (p := Overload.WellFormed o)] at this
  · intro h o ho
    rw [decide_eq_true_eq (p := Overload.WellFormed o)]
    exact h o ho

/-- Element access with independent positions in the two ranges
([alg.find.first.of], [alg.search], [alg.search] `search_n`): `E(*i, *j)`
where `i`, `j` range over the two lists; out-of-range positions give
`false`. -/
def AtIdx (c : α → β → Bool) (xs : List α) (ys : List β) (i j : Nat) : Bool :=
  At (fun x => At (fun y => c x y) ys j) xs i

theorem AtIdx_lt (c : α → β → Bool) (xs : List α) (ys : List β) (i j : Nat) (hi : i < xs.length)
    (hj : j < ys.length) : AtIdx c xs ys i j = c xs[i] ys[j] := by
  simp only [AtIdx, At_lt _ _ _ hj, At_lt _ _ _ hi]

theorem AtIdx_ge (c : α → β → Bool) (xs : List α) (ys : List β) (i j : Nat) (h : ¬ i < xs.length) :
    AtIdx c xs ys i j = false := At_ge _ _ _ h

end CppStd.Algorithms.Part03
