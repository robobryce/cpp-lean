import CppStd.Strings.Part01.StringView.Iter

/-!
# [string.view.find]: the searching operations of `basic_string_view`

Draft: `source/strings.tex`, lines 1334–1600.
-/

namespace CppStd.Strings.Part01

/-! ## Generic position searches -/

theorem boolFalseOfNot {b : Bool} (h : ¬ b = true) : b = false := by
  rw [← Bool.not_eq_true]; exact h

/-- The lowest `x ≥ start`, `x < start + n`, with `p x = true`; `none` if there
is none. Searches `n` candidates upward from `start`. -/
def findLowest (p : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if p start then some start else findLowest p (start + 1) n

/-- The highest `x ≤ k` with `p x = true`; `none` if there is none. -/
def findHighest (p : Nat → Bool) : Nat → Option Nat
  | 0 => if p 0 then some 0 else none
  | k + 1 => if p (k + 1) then some (k + 1) else findHighest p k

theorem findLowest_some {p : Nat → Bool} {start x : Nat} {n : Nat}
    (h : findLowest p start n = some x) :
    p x = true ∧ start ≤ x ∧ x < start + n ∧ ∀ y, start ≤ y → y < x → p y = false := by
  induction n generalizing start with
  | zero => simp [findLowest] at h
  | succ n ih =>
    rw [findLowest] at h
    by_cases hp : p start = true
    · rw [ite_eq_left hp, Option.some.injEq] at h
      subst h
      exact ⟨hp, Nat.le_refl _, by simp, fun y hy hyx => absurd hyx (by omega)⟩
    · rw [ite_eq_right hp] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨h1, by omega, by omega, fun y hy hyx => ?_⟩
      by_cases hy' : y = start
      · subst hy'; exact boolFalseOfNot hp
      · exact h4 y (by omega) hyx

theorem findLowest_none {p : Nat → Bool} {start : Nat} {n : Nat}
    (h : findLowest p start n = none) : ∀ y, start ≤ y → y < start + n → p y = false := by
  induction n generalizing start with
  | zero => intro y hy hy2; omega
  | succ n ih =>
    rw [findLowest] at h
    by_cases hp : p start = true
    · rw [ite_eq_left hp] at h; exact absurd h (by simp)
    · rw [ite_eq_right hp] at h
      intro y hy hy2
      by_cases hy1 : y = start
      · subst hy1; exact boolFalseOfNot hp
      · exact ih h y (by omega) (by omega)

theorem findHighest_some {p : Nat → Bool} {x : Nat} {k : Nat}
    (h : findHighest p k = some x) :
    p x = true ∧ x ≤ k ∧ ∀ y, x < y → y ≤ k → p y = false := by
  induction k with
  | zero =>
    rw [findHighest] at h
    by_cases hp : p 0 = true
    · rw [ite_eq_left hp, Option.some.injEq] at h
      subst h
      exact ⟨hp, Nat.le_refl _, fun y hy hyk => absurd hyk (by omega)⟩
    · rw [ite_eq_right hp] at h; exact absurd h (by simp)
  | succ k ih =>
    rw [findHighest] at h
    by_cases hp : p (k + 1) = true
    · rw [ite_eq_left hp, Option.some.injEq] at h
      subst h
      exact ⟨hp, Nat.le_refl _, fun y _ hyk => absurd hyk (by omega)⟩
    · rw [ite_eq_right hp] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨h1, by omega, fun y hy hyk => ?_⟩
      by_cases hy' : y = k + 1
      · subst hy'; exact boolFalseOfNot hp
      · exact h3 y hy (by omega)

theorem findHighest_none {p : Nat → Bool} {k : Nat}
    (h : findHighest p k = none) : ∀ y, y ≤ k → p y = false := by
  induction k with
  | zero =>
    rw [findHighest] at h
    by_cases hp : p 0 = true
    · rw [ite_eq_left hp] at h; exact absurd h (by simp)
    · intro y hy
      have : y = 0 := Nat.le_zero.mp hy
      subst this
      exact boolFalseOfNot hp
  | succ k ih =>
    rw [findHighest] at h
    by_cases hp : p (k + 1) = true
    · rw [ite_eq_left hp] at h; exact absurd h (by simp)
    · rw [ite_eq_right hp] at h
      intro y hy
      by_cases hy1 : y = k + 1
      · subst hy1; exact boolFalseOfNot hp
      · exact ih h y (by omega)

theorem findLowest_some_of_pred {p : Nat → Bool} (hx : p x = true) (h2 : start ≤ x)
    (h3 : x < start + n) (h4 : ∀ y, start ≤ y → y < x → p y = false) :
    findLowest p start n = some x := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [findLowest]
    by_cases hx' : x = start
    · subst hx'
      rw [ite_eq_left hx]
    · rw [ite_eq_right (fun hc => by rw [h4 start (Nat.le_refl _) (by omega)] at hc; simp at hc)]
      exact ih (Nat.lt_of_le_of_ne h2 (fun h => hx' h.symm)) (by omega) (fun y hy hyx => h4 y (by omega) hyx)

theorem findLowest_none_of_pred (h : ∀ y, start ≤ y → y < start + n → p y = false) :
    findLowest p start n = none := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [findLowest, ite_eq_right (fun hc => by rw [h start (Nat.le_refl _) (by simp)] at hc; simp at hc)]
    exact ih (fun y hy hy2 => h y (by omega) (by omega))

theorem findHighest_some_of_pred {p : Nat → Bool} (hx : p x = true) (h2 : x ≤ k)
    (h3 : ∀ y, x < y → y ≤ k → p y = false) : findHighest p k = some x := by
  induction k with
  | zero =>
    have : x = 0 := Nat.le_zero.mp h2
    subst this
    rw [findHighest, ite_eq_left hx]
  | succ k ih =>
    rw [findHighest]
    by_cases hx' : x = k + 1
    · subst hx'
      rw [ite_eq_left hx]
    · rw [ite_eq_right (fun hc => by rw [h3 (k + 1) (by omega) (Nat.le_refl _)] at hc; simp at hc)]
      refine ih (by omega) (fun y hy hyk => h3 y hy (by omega))

theorem findHighest_none_of_pred (h : ∀ y, y ≤ k → p y = false) : findHighest p k = none := by
  induction k with
  | zero => rw [findHighest, ite_eq_right (fun hc => by rw [h 0 (Nat.le_refl _)] at hc; simp at hc)]
  | succ k ih =>
    rw [findHighest, ite_eq_right (fun hc => by rw [h (k + 1) (Nat.le_refl _)] at hc; simp at hc)]
    exact ih (fun y hy => h y (by omega))

/-! ## Matching predicates -/

/-- Whether `traits::eq(data_[xpos + i], str[i])` for every `i < n`. -/
def allMatch (X : Traits) (m : Mem X.char_type) (v s : StringView X.char_type) (xpos : Nat) :
    Nat → Bool
  | 0 => true
  | i + 1 => X.eq (v.get m (xpos + i)) (s.get m i) && allMatch X m v s xpos i

theorem allMatch_iff (X : Traits) (m : Mem X.char_type) (v s : StringView X.char_type) (xpos n : Nat) :
    allMatch X m v s xpos n = true ↔ ∀ i < n, X.eq (v.get m (xpos + i)) (s.get m i) = true := by
  induction n with
  | zero => simp [allMatch]
  | succ n ih =>
    rw [allMatch, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hi' : i = n
      · subst hi'; exact h1
      · exact h2 i (by omega)
    · intro h
      exact ⟨h n (by simp), fun i hi => h i (by omega)⟩

/-- Whether `traits::eq(data_[xpos], str[i])` for some `i < n`. -/
def anyMatch (X : Traits) (m : Mem X.char_type) (v s : StringView X.char_type) (xpos : Nat) :
    Nat → Bool
  | 0 => false
  | i + 1 => X.eq (v.get m xpos) (s.get m i) || anyMatch X m v s xpos i

theorem anyMatch_iff (X : Traits) (m : Mem X.char_type) (v s : StringView X.char_type) (xpos n : Nat) :
    anyMatch X m v s xpos n = true ↔ ∃ i < n, X.eq (v.get m xpos) (s.get m i) = true := by
  induction n with
  | zero => simp [anyMatch]
  | succ n ih =>
    rw [anyMatch, Bool.or_eq_true, ih]
    constructor
    · rintro (h1 | ⟨i, hi, h2⟩)
      · exact ⟨n, by simp, h1⟩
      · exact ⟨i, by omega, h2⟩
    · rintro ⟨i, hi, h⟩
      by_cases hi' : i = n
      · subst hi'; exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩

/-- Whether `!traits::eq(data_[xpos], str[i])` for every `i < n`. -/
def noneMatch (X : Traits) (m : Mem X.char_type) (v s : StringView X.char_type) (xpos : Nat) :
    Nat → Bool
  | 0 => true
  | i + 1 => !X.eq (v.get m xpos) (s.get m i) && noneMatch X m v s xpos i

theorem noneMatch_iff (X : Traits) (m : Mem X.char_type) (v s : StringView X.char_type) (xpos n : Nat) :
    noneMatch X m v s xpos n = true ↔ ∀ i < n, X.eq (v.get m xpos) (s.get m i) = false := by
  induction n with
  | zero => simp [noneMatch]
  | succ n ih =>
    rw [noneMatch, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hi' : i = n
      · subst hi'; exact h1
      · exact h2 i (by omega)
    · intro h
      exact ⟨h n (by simp), fun i hi => h i (by omega)⟩

/-! ## The `find` family -/

variable (X : Traits) (m : Mem X.char_type)

/-- The predicate on a candidate `xpos` for `find`: `xpos + str.size() ≤ size()`
and `traits::eq(data_[xpos + i], str[i])` for all `i < str.size()`. -/
def findPred (v s : StringView X.char_type) (xpos : Nat) : Bool :=
    decide (xpos + s.size ≤ v.size) && allMatch X m v s xpos s.size

theorem findPred_iff (v s : StringView X.char_type) (xpos : Nat) :
    findPred X m v s xpos = true ↔
      xpos + s.size ≤ v.size ∧ ∀ i < s.size, X.eq (v.get m (xpos + i)) (s.get m i) = true := by
  rw [findPred, Bool.and_eq_true, decide_eq_true_eq, allMatch_iff]

/-- Number of candidates `x ≥ pos` with `x + len ≤ size`: `size + 1 - pos`. -/
def candidateCount (v : StringView X.char_type) (pos : Nat) : Nat := v.size + 1 - pos

theorem candidateCount_eq (v : StringView X.char_type) (pos : Nat) (h : pos ≤ v.size + 1) :
    pos + candidateCount X v pos = v.size + 1 := by
  simp only [candidateCount]; omega

/-- `find(str, pos)`: the lowest `xpos ≥ pos` with `xpos + str.size() ≤ size()`
and `traits::eq(data_[xpos + i], str[i])` for all `i < str.size()`; `npos` if
there is none. -/
def StringView.find (v s : StringView X.char_type) (pos : Nat) : NPos :=
  findLowest (findPred X m v s) pos (candidateCount X v pos)

theorem StringView.find_spec (v s : StringView X.char_type) (pos : Nat) (x : Nat)
    (hp : pos ≤ v.size + 1) :
    v.find X m s pos = some x ↔
      pos ≤ x ∧ x + s.size ≤ v.size ∧ (∀ i < s.size, X.eq (v.get m (x + i)) (s.get m i) = true) ∧
        ∀ y, pos ≤ y → y < x → ¬ (y + s.size ≤ v.size ∧ ∀ i < s.size, X.eq (v.get m (y + i)) (s.get m i) = true) := by
  rw [StringView.find]
  have hc : pos + candidateCount X v pos = v.size + 1 := candidateCount_eq X v pos hp
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := findLowest_some h
    rw [findPred_iff] at h1
    simp only [← Bool.not_eq_true, findPred_iff] at h4
    rw [hc] at h3
    exact ⟨h2, h1.1, h1.2, fun y hy hyx hy' => h4 y hy hyx ⟨hy'.1, hy'.2⟩⟩
  · rintro ⟨h2, h3, hmatch, hmin⟩
    refine findLowest_some_of_pred ((findPred_iff X m v s x).2 ⟨h3, hmatch⟩) h2 ?_ ?_
    · have := hc; omega
    · intro y hy hyx
      rw [← Bool.not_eq_true, findPred_iff]
      rintro ⟨hy2, hm⟩
      exact hmin y hy hyx ⟨hy2, hm⟩

theorem StringView.find_none (v s : StringView X.char_type) (pos : Nat) (hp : pos ≤ v.size + 1) :
    v.find X m s pos = none ↔
      ∀ x, pos ≤ x → x + s.size ≤ v.size → ¬ ∀ i < s.size, X.eq (v.get m (x + i)) (s.get m i) = true := by
  rw [StringView.find]
  have hc : pos + candidateCount X v pos = v.size + 1 := candidateCount_eq X v pos hp
  constructor
  · intro h x hx hx2 hmatch
    have hbound : x < pos + candidateCount X v pos := by
      rw [hc]; omega
    have hf := findLowest_none h x hx hbound
    rw [← Bool.not_eq_true, findPred_iff] at hf
    exact hf ⟨hx2, hmatch⟩
  · intro h
    refine findLowest_none_of_pred (fun y hy hy2 => ?_)
    rw [← Bool.not_eq_true, findPred_iff]
    rintro ⟨hy2, hmatch⟩
    exact h y hy hy2 hmatch

/-- `rfind(str, pos)`: the highest `xpos ≤ pos` (unbounded when `pos` is `npos`)
with `xpos + str.size() ≤ size()` and the match; `npos` if none. -/
def StringView.rfind (v s : StringView X.char_type) (pos : NPos) : NPos :=
  findHighest (findPred X m v s) (pos.orElse' v.size)

/-- When `pos` is `npos` the bound is `size()`: no `xpos` with a match can exceed it. -/
theorem StringView.rfind_npos_bound (v _s : StringView X.char_type) :
    (npos : NPos).orElse' v.size = v.size := rfl

theorem StringView.rfind_spec (v s : StringView X.char_type) (pos : NPos) (x : Nat) :
    v.rfind X m s pos = some x ↔
      x ≤ pos.orElse' v.size ∧ x + s.size ≤ v.size ∧
        (∀ i < s.size, X.eq (v.get m (x + i)) (s.get m i) = true) ∧
        ∀ y, x < y → y ≤ pos.orElse' v.size → ¬ (y + s.size ≤ v.size ∧ ∀ i < s.size, X.eq (v.get m (y + i)) (s.get m i) = true) := by
  rw [StringView.rfind]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := findHighest_some h
    rw [findPred_iff] at h1
    simp only [← Bool.not_eq_true, findPred_iff] at h3
    exact ⟨h2, h1.1, h1.2, fun y hyx hy hy' => h3 y hyx hy ⟨hy'.1, hy'.2⟩⟩
  · rintro ⟨h2, h3, hmatch, hmax⟩
    refine findHighest_some_of_pred ((findPred_iff X m v s x).2 ⟨h3, hmatch⟩) h2 ?_
    intro y hyx hy
    rw [← Bool.not_eq_true, findPred_iff]
    rintro ⟨hy2, hm⟩
    exact hmax y hyx hy ⟨hy2, hm⟩

theorem StringView.rfind_none (v s : StringView X.char_type) (pos : NPos) :
    v.rfind X m s pos = none ↔
      ∀ x, x ≤ pos.orElse' v.size → x + s.size ≤ v.size → ¬ ∀ i < s.size, X.eq (v.get m (x + i)) (s.get m i) = true := by
  rw [StringView.rfind]
  constructor
  · intro h x hx hx2 hmatch
    have hf := findHighest_none h x hx
    simp only [← Bool.not_eq_true, findPred_iff] at hf
    exact hf ⟨hx2, hmatch⟩
  · intro h
    refine findHighest_none_of_pred (fun y hy => ?_)
    rw [← Bool.not_eq_true, findPred_iff]
    rintro ⟨hy2, hm⟩
    exact h y hy hy2 hm

/-- The `find_first_of` predicate: `xpos < size()` and `traits::eq(data_[xpos], str[i])`
for some `i < str.size()`. -/
def firstOfPred (v s : StringView X.char_type) (xpos : Nat) : Bool :=
    decide (xpos < v.size) && anyMatch X m v s xpos s.size

theorem firstOfPred_iff (v s : StringView X.char_type) (xpos : Nat) :
    firstOfPred X m v s xpos = true ↔
      xpos < v.size ∧ ∃ i < s.size, X.eq (v.get m xpos) (s.get m i) = true := by
  rw [firstOfPred, Bool.and_eq_true, decide_eq_true_eq, anyMatch_iff]

/-- Number of candidates `x ≥ pos` with `x < size`: `size - pos`. -/
def candidateCountLt (v : StringView X.char_type) (pos : Nat) : Nat := v.size - pos

theorem candidateCountLt_eq (v : StringView X.char_type) (pos : Nat) (h : pos ≤ v.size) :
    pos + candidateCountLt X v pos = v.size := by
  simp only [candidateCountLt]; omega

/-- `find_first_of(str, pos)`: the lowest `xpos ≥ pos`, `xpos < size()` such that
`traits::eq(data_[xpos], str[i])` for some `i < str.size()`; `npos` if none. -/
def StringView.findFirstOf (v s : StringView X.char_type) (pos : Nat) : NPos :=
  findLowest (firstOfPred X m v s) pos (candidateCountLt X v pos)

theorem StringView.findFirstOf_spec (v s : StringView X.char_type) (pos : Nat) (x : Nat)
    (hp : pos ≤ v.size) :
    v.findFirstOf X m s pos = some x ↔
      pos ≤ x ∧ x < v.size ∧ (∃ i < s.size, X.eq (v.get m x) (s.get m i) = true) ∧
        ∀ y, pos ≤ y → y < x → ¬ (y < v.size ∧ ∃ i < s.size, X.eq (v.get m y) (s.get m i) = true) := by
  rw [StringView.findFirstOf]
  have hc : pos + candidateCountLt X v pos = v.size := candidateCountLt_eq X v pos hp
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := findLowest_some h
    rw [firstOfPred_iff] at h1
    simp only [← Bool.not_eq_true, firstOfPred_iff] at h4
    rw [hc] at h3
    exact ⟨h2, h1.1, h1.2, fun y hy hyx hy' => h4 y hy hyx ⟨hy'.1, hy'.2⟩⟩
  · rintro ⟨h2, h3, hmatch, hmin⟩
    refine findLowest_some_of_pred ((firstOfPred_iff X m v s x).2 ⟨h3, hmatch⟩) h2 ?_ ?_
    · have := hc; omega
    · intro y hy hyx
      rw [← Bool.not_eq_true, firstOfPred_iff]
      rintro ⟨hy2, hm⟩
      exact hmin y hy hyx ⟨hy2, hm⟩

/-- `find_last_of(str, pos)`: the highest `xpos ≤ pos` (unbounded for `npos`),
`xpos < size()`, with `traits::eq(data_[xpos], str[i])` for some `i < str.size()`. -/
def StringView.findLastOf (v s : StringView X.char_type) (pos : NPos) : NPos :=
  findHighest (firstOfPred X m v s) (pos.orElse' v.size)

theorem StringView.findLastOf_spec (v s : StringView X.char_type) (pos : NPos) (x : Nat) :
    v.findLastOf X m s pos = some x ↔
      x ≤ pos.orElse' v.size ∧ x < v.size ∧ (∃ i < s.size, X.eq (v.get m x) (s.get m i) = true) ∧
        ∀ y, x < y → y ≤ pos.orElse' v.size → ¬ (y < v.size ∧ ∃ i < s.size, X.eq (v.get m y) (s.get m i) = true) := by
  rw [StringView.findLastOf]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := findHighest_some h
    rw [firstOfPred_iff] at h1
    simp only [← Bool.not_eq_true, firstOfPred_iff] at h3
    exact ⟨h2, h1.1, h1.2, fun y hyx hy hy' => h3 y hyx hy ⟨hy'.1, hy'.2⟩⟩
  · rintro ⟨h2, h3, hmatch, hmax⟩
    refine findHighest_some_of_pred ((firstOfPred_iff X m v s x).2 ⟨h3, hmatch⟩) h2 ?_
    intro y hyx hy
    rw [← Bool.not_eq_true, firstOfPred_iff]
    rintro ⟨hy2, hm⟩
    exact hmax y hyx hy ⟨hy2, hm⟩

/-- The `find_first_not_of` predicate: `xpos < size()` and `!traits::eq(data_[xpos], str[i])`
for all `i < str.size()`. -/
def notOfPred (v s : StringView X.char_type) (xpos : Nat) : Bool :=
    decide (xpos < v.size) && noneMatch X m v s xpos s.size

theorem notOfPred_iff (v s : StringView X.char_type) (xpos : Nat) :
    notOfPred X m v s xpos = true ↔
      xpos < v.size ∧ ∀ i < s.size, X.eq (v.get m xpos) (s.get m i) = false := by
  rw [notOfPred, Bool.and_eq_true, decide_eq_true_eq, noneMatch_iff]

/-- `find_first_not_of(str, pos)`: the lowest `xpos ≥ pos`, `xpos < size()` such
that `!traits::eq(data_[xpos], str[i])` for every `i < str.size()`. -/
def StringView.findFirstNotOf (v s : StringView X.char_type) (pos : Nat) : NPos :=
  findLowest (notOfPred X m v s) pos (candidateCountLt X v pos)

theorem StringView.findFirstNotOf_spec (v s : StringView X.char_type) (pos : Nat) (x : Nat)
    (hp : pos ≤ v.size) :
    v.findFirstNotOf X m s pos = some x ↔
      pos ≤ x ∧ x < v.size ∧ (∀ i < s.size, X.eq (v.get m x) (s.get m i) = false) ∧
        ∀ y, pos ≤ y → y < x → ¬ (y < v.size ∧ ∀ i < s.size, X.eq (v.get m y) (s.get m i) = false) := by
  rw [StringView.findFirstNotOf]
  have hc : pos + candidateCountLt X v pos = v.size := candidateCountLt_eq X v pos hp
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := findLowest_some h
    rw [notOfPred_iff] at h1
    simp only [← Bool.not_eq_true, notOfPred_iff] at h4
    rw [hc] at h3
    exact ⟨h2, h1.1, h1.2, fun y hy hyx hy' => h4 y hy hyx ⟨hy'.1, fun i hi => (Bool.not_eq_true _).mpr (hy'.2 i hi)⟩⟩
  · rintro ⟨h2, h3, hmatch, hmin⟩
    refine findLowest_some_of_pred ((notOfPred_iff X m v s x).2 ⟨h3, hmatch⟩) h2 ?_ ?_
    · have := hc; omega
    · intro y hy hyx
      rw [← Bool.not_eq_true, notOfPred_iff]
      rintro ⟨hy2, hm⟩
      exact hmin y hy hyx ⟨hy2, hm⟩

/-- `find_last_not_of(str, pos)`: the highest `xpos ≤ pos` (unbounded for `npos`),
`xpos < size()`, with `!traits::eq(data_[xpos], str[i])` for all `i < str.size()`. -/
def StringView.findLastNotOf (v s : StringView X.char_type) (pos : NPos) : NPos :=
  findHighest (notOfPred X m v s) (pos.orElse' v.size)

theorem StringView.findLastNotOf_spec (v s : StringView X.char_type) (pos : NPos) (x : Nat) :
    v.findLastNotOf X m s pos = some x ↔
      x ≤ pos.orElse' v.size ∧ x < v.size ∧ (∀ i < s.size, X.eq (v.get m x) (s.get m i) = false) ∧
        ∀ y, x < y → y ≤ pos.orElse' v.size → ¬ (y < v.size ∧ ∀ i < s.size, X.eq (v.get m y) (s.get m i) = false) := by
  rw [StringView.findLastNotOf]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := findHighest_some h
    rw [notOfPred_iff] at h1
    simp only [← Bool.not_eq_true, notOfPred_iff] at h3
    exact ⟨h2, h1.1, h1.2, fun y hyx hy hy' => h3 y hyx hy ⟨hy'.1, fun i hi => (Bool.not_eq_true _).mpr (hy'.2 i hi)⟩⟩
  · rintro ⟨h2, h3, hmatch, hmax⟩
    refine findHighest_some_of_pred ((notOfPred_iff X m v s x).2 ⟨h3, hmatch⟩) h2 ?_
    intro y hyx hy
    rw [← Bool.not_eq_true, notOfPred_iff]
    rintro ⟨hy2, hm⟩
    exact hmax y hyx hy ⟨hy2, hm⟩

/-- The `const charT*` overloads are defined as the corresponding `basic_string_view`
overload applied to `basic_string_view(str, traits::length(str))`. -/
def StringView.findCStr (v : StringView X.char_type) (str : Addr) (pos : Nat) : NPos :=
  v.find X m (StringView.ofCStr X m str) pos

/-- The single-character overloads apply the view overload to `basic_string_view(addressof(c), 1)`. -/
def StringView.findOne (v : StringView X.char_type) (addrOf : X.char_type → Addr) (_c : X.char_type) (pos : Nat) : NPos :=
  v.find X m (StringView.ofPtrLen (C := X.char_type) (addrOf _c) 1) pos

/-- Cost of the searching operations: O(`size() * str.size()`): at most
`(size + 1) * str.size` element comparisons. -/
def searchCost (size strSize : Nat) : Nat := (size + 1) * strSize

theorem searchCost_le (size strSize : Nat) : searchCost size strSize = (size + 1) * strSize := rfl

/-! ## Examples -/

/-- A `Traits` over `Char` for illustration: only the fields used by the
searching operations are meaningful; the others are arbitrary. -/
def exampleTraits : Traits where
  char_type := Char
  int_type := Int
  off_type := Nat
  pos_type := Nat
  state_type := Unit
  charDefault := 'a'
  eq := fun a b => decide (a = b)
  lt := fun a b => decide (a.val < b.val)
  compare := fun _ _ _ _ => 0
  length := fun _ _ => none
  find := fun _ _ _ _ => none
  move := fun m s _ _ => (s, m)
  copy := fun m s _ _ => (s, m)
  assign := fun _ d => d
  assignN := fun m s _ _ => (s, m)
  not_eof := fun e => e
  to_char_type := fun _ => 'a'
  to_int_type := fun c => Int.ofNat (UInt32.toNat c.val)
  eq_int_type := fun a b => decide (a = b)
  eof := -1

theorem exampleTraits_char_type : exampleTraits.char_type = Char := rfl

/-- Memory over `Char` assembled from strings placed at given addresses;
earlier chunks take precedence and all other addresses hold a filler. -/
def memFrom : List (Nat × String) → Char → Mem Char
  | [], fill => fun _ => fill
  | (off, str) :: rest, fill => fun i =>
      if off ≤ i && i < off + str.length then str.toList[i - off]?.getD fill
      else memFrom rest fill i

/-- A view of the string `s` placed at address `off`. -/
def viewAt (off : Nat) (s : String) : StringView Char := ⟨off, s.length⟩

/-- Reading inside a chunk of the memory. -/
theorem memFrom_chunk (rest : List (Nat × String)) (fill : Char) (off : Nat) (str : String)
    (i : Nat) (hi : i < str.length) :
    memFrom ((off, str) :: rest) fill (off + i) = str.toList[i]'(by rw [String.length_toList]; exact hi) := by
  simp only [memFrom]
  have hcond : (decide (off ≤ off + i) && decide (off + i < off + str.length)) = true := by
    simp only [decide_eq_true_eq, Bool.and_eq_true]; omega
  rw [hcond]
  simp only [↓reduceIte]
  have hio : off + i - off = i := by omega
  rw [hio]
  have h' : i < str.toList.length := by rw [String.length_toList]; exact hi
  rw [List.getElem?_eq_some_iff.mpr ⟨h', rfl⟩]
  simp only [Option.getD_some]

/-- `"hello world"` at address 0; `"ll"`, `"l"`, `"hel"`, `"or"` at addresses 20–50. -/
def exMem : Mem Char :=
  memFrom [(0, "hello world"), (20, "ll"), (30, "l"), (40, "hel"), (50, "or")] 'x'

def exView : StringView Char := viewAt 0 "hello world"

/-- The first eleven characters of the example memory are those of `"hello world"`. -/
theorem exMem_hello (i : Nat) (hi : i < "hello world".length) :
    exMem i = "hello world".toList[i]'(by rw [String.length_toList]; exact hi) := by
  unfold exMem
  simpa using memFrom_chunk _ _ 0 _ i hi

/-- `find`: `"hello world".find("ll") == 2`. -/
example : StringView.find exampleTraits exMem exView (viewAt 20 "ll") 0 = some 2 := by
  decide

/-- `rfind`: `"hello world".rfind("l", 10) == 9`. -/
example : StringView.rfind exampleTraits exMem exView (viewAt 30 "l") (some 10) = some 9 := by
  decide

/-- `find_first_not_of`: `"hello world".find_first_not_of("hel") == 4`. -/
example : StringView.findFirstNotOf exampleTraits exMem exView (viewAt 40 "hel") 0 = some 4 := by
  decide

/-- `find_last_of`: `"hello world".find_last_of("or", npos) == 8`. -/
example : StringView.findLastOf exampleTraits exMem exView (viewAt 50 "or") npos = some 8 := by
  decide

/-- `find_first_of` with no match is `npos`. -/
example : StringView.findFirstOf exampleTraits exMem exView (viewAt 50 "or") 9 = npos := by
  decide

/-! ## [char.traits.general]/2 and [string.view.find]/1–2: overloads, complexity, dependence on `traits` -/

/-- The six searching member functions of [string.view.find]. -/
inductive FindOp where
  /-- `find`. -/
  | find
  /-- `rfind`. -/
  | rfind
  /-- `find_first_of`. -/
  | firstOf
  /-- `find_last_of`. -/
  | lastOf
  /-- `find_first_not_of`. -/
  | firstNotOf
  /-- `find_last_not_of`. -/
  | lastNotOf
  deriving Repr, DecidableEq, Inhabited

/-- The `basic_string_view` overload of each member function; the default
`pos` is `0` for the forward searches and `npos` for the reverse ones. -/
def StringView.findF (X : Traits) (m : Mem X.char_type) (op : FindOp)
    (v s : StringView X.char_type) (pos : NPos) : NPos :=
  match op with
  | .find => v.find X m s (pos.orElse' 0)
  | .rfind => v.rfind X m s pos
  | .firstOf => v.findFirstOf X m s (pos.orElse' 0)
  | .lastOf => v.findLastOf X m s pos
  | .firstNotOf => v.findFirstNotOf X m s (pos.orElse' 0)
  | .lastNotOf => v.findLastNotOf X m s pos

/-- [string.view.find]/2, bullet 1: `F(const charT* s, size_type pos)` is
`F(basic_string_view(s), pos)`. -/
def StringView.findFCStr (X : Traits) (m : Mem X.char_type) (op : FindOp)
    (v : StringView X.char_type) (str : Addr) (pos : NPos) : NPos :=
  v.findF X m op (StringView.ofCStr X m str) pos

/-- [string.view.find]/2, bullet 2: `F(const charT* s, size_type pos, size_type n)`
is `F(basic_string_view(s, n), pos)`. -/
def StringView.findFCStrLen (X : Traits) (m : Mem X.char_type) (op : FindOp)
    (v : StringView X.char_type) (str : Addr) (pos : NPos) (n : Nat) : NPos :=
  v.findF X m op (StringView.ofPtrLen (C := X.char_type) str n) pos

/-- [string.view.find]/2, bullet 3: `F(charT c, size_type pos)` is
`F(basic_string_view(addressof(c), 1), pos)`. -/
def StringView.findFChar (X : Traits) (m : Mem X.char_type) (op : FindOp)
    (v : StringView X.char_type) (addrOf : X.char_type → Addr) (c : X.char_type) (pos : NPos) : NPos :=
  v.findF X m op (StringView.ofPtrLen (C := X.char_type) (addrOf c) 1) pos

/-- The number of predicate evaluations of `findLowest` / `findHighest`: at most
one per candidate. -/
def findLowestCalls (p : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + (if p start then 0 else findLowestCalls p (start + 1) n)

def findHighestCalls (p : Nat → Bool) : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + (if p (k + 1) then 0 else findHighestCalls p k)

/-- [string.view.find]/1: at most `n` candidate positions are examined by a
forward search of `n` candidates. -/
theorem findLowestCalls_le (p : Nat → Bool) (start n : Nat) :
    findLowestCalls p start n ≤ n := by
  induction n generalizing start with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [findLowestCalls]
    split
    · omega
    · have := ih (start + 1)
      omega

theorem findHighestCalls_le (p : Nat → Bool) (k : Nat) : findHighestCalls p k ≤ k + 1 := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [findHighestCalls]
    split
    · omega
    · have := ih
      omega

/-- The number of element comparisons of `allMatch` over `n` elements: `n`. -/
def allMatchCalls (n : Nat) : Nat := n

/-- Cost of a forward search: candidates examined × comparisons per candidate. -/
def forwardSearchCost (p : Nat → Bool) (start n strSize : Nat) : Nat :=
  findLowestCalls p start n * allMatchCalls strSize

/-- [string.view.find]/1: O(`size() * str.size()`) at worst for `find`. -/
theorem forwardSearchCost_le (p : Nat → Bool) (start n strSize : Nat) :
    forwardSearchCost p start n strSize ≤ n * strSize := by
  have h := findLowestCalls_le p start n
  simp only [forwardSearchCost, allMatchCalls]
  exact Nat.mul_le_mul_right strSize h

/-- Cast a view along an equality of character types. -/
def StringView.cast {C C' : Type} (_h : C = C') (v : StringView C) : StringView C' :=
  ⟨v.data, v.size⟩

theorem StringView.cast_data {C C' : Type} (h : C = C') (v : StringView C) :
    (StringView.cast h v).data = v.data := rfl

theorem StringView.cast_size {C C' : Type} (h : C = C') (v : StringView C) :
    (StringView.cast h v).size = v.size := rfl

/-- [char.traits.general]/2: the searching operations are completed by the
`traits` parameter and depend on it only through `traits::eq`. -/
def Traits.withEq (X : Traits) (eq' : X.char_type → X.char_type → Bool) : Traits :=
  { X with eq := eq' }

theorem allMatch_congr (X : Traits) (eq' : X.char_type → X.char_type → Bool)
    (heq : ∀ a b, X.eq a b = eq' a b) (m : Mem X.char_type)
    (v s : StringView X.char_type) (xpos n : Nat) :
    allMatch X m v s xpos n = allMatch (X.withEq eq') m v s xpos n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allMatch, Traits.withEq]
    rw [heq, ih]
    rfl

/-- [char.traits.general]/2: `findLowest` depends on its predicate only. -/
theorem findLowest_congr (p q : Nat → Bool) (start n : Nat) (h : ∀ x, p x = q x) :
    findLowest p start n = findLowest q start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [findLowest, h start]
    split
    · rfl
    · rw [ih]

/-- [char.traits.general]/2: two traits with the same `traits::eq` on the same
`char_type` determine the same `find` results. -/
theorem StringView.find_congr_traits (X : Traits) (eq' : X.char_type → X.char_type → Bool)
    (heq : ∀ a b, X.eq a b = eq' a b) (m : Mem X.char_type)
    (v s : StringView X.char_type) (pos : Nat) :
    v.find X m s pos = v.find (X.withEq eq') m s pos := by
  simp only [StringView.find, Traits.withEq]
  refine findLowest_congr _ _ _ _ ?_
  intro x
  simp only [findPred]
  have hm := allMatch_congr X eq' heq m v s x s.size
  simp only [hm]
  rfl

end CppStd.Strings.Part01
