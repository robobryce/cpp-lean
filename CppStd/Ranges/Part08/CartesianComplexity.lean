import CppStd.Ranges.Part08.CartesianDigits

/-!
# Constant-time `operator+=` ([range.cartesian.iterator]/15, /19)

[range.cartesian.iterator]/15 defines `ret`, the value `*this` takes under
`operator+=(x)`, as the result of calling `next` (`x > 0`) or `prev`
(`x < 0`) `|x|` times; /19 requires the complexity to be constant.  The
constant-time evaluation is `addAssignConstant`: decode the mixed-radix
number `ordinal(*this) + x`.  This file proves that, for every reachable
iterator and every `x` satisfying the precondition /16, the two agree
(`addAssignConstant_eq_addAssign`), so the closed form is an implementation of
the /15 definition and not merely an approximation checked on samples.
-/

namespace CppStd.Ranges.Part08

open CartesianIterator

theorem getD_set_ne' {α : Type} (l : List α) (j M : Nat) {v d : α} (h : M ≠ j) :
    (l.set j v).getD M d = l.getD M d := getD_set_ne l j M v d h

theorem getD_set_self' {α : Type} (l : List α) (j : Nat) {v d : α} (h : j < l.length) :
    (l.set j v).getD j d = v := getD_set_self l j v d h

/-! ### `next<N>` and `prev<N>` leave the digits above `N` alone -/

theorem nextAt_getD_above (sizes : List Int) : ∀ (n : Nat) (cur : List Int) (M : Nat), n < M →
    (nextAt sizes cur n).getD M 0 = cur.getD M 0 := by
  intro n
  induction n with
  | zero =>
    intro cur M hM
    simp only [nextAt]
    rw [getD_set_ne' (l := cur) (j := 0) (h := (by omega : M ≠ 0))]
  | succ n ih =>
    intro cur M hM
    simp only [nextAt]
    split
    · rw [ih _ M (by omega), getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]
    · rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]

theorem prevAt_getD_above (sizes : List Int) : ∀ (n : Nat) (cur : List Int) (M : Nat), n < M →
    (prevAt sizes cur n).getD M 0 = cur.getD M 0 := by
  intro n
  induction n with
  | zero =>
    intro cur M hM
    simp only [prevAt]
    rw [getD_set_ne' (l := cur) (j := 0) (h := (by omega : M ≠ 0))]
  | succ n ih =>
    intro cur M hM
    simp only [prevAt]
    split
    · rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1)), ih _ M (by omega),
      getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]
    · rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]

/-! ### The ordinal of `next<N>` and `prev<N>` -/

/-- [range.cartesian.iterator]/4, /6: `next<N>()` increases the ordinal by
`scaled-size(N + 1)`, the weight of digit `N`: it either increments digit `N`
or zeroes digits `N', N' > M`, down to some `M ≤ N` and increments digit `M`. -/
theorem ordinal_nextAt (sizes : List Int) : ∀ (n : Nat) (cur : List Int), cur.length = sizes.length →
    n < sizes.length →
    ordinal sizes (nextAt sizes cur n) = ordinal sizes cur + scaledSize sizes (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro cur h _
    simp only [nextAt]
    rw [ordinal_set sizes cur h 0 _ (by omega)]
    rw [show cur.getD 0 0 + 1 - cur.getD 0 0 = 1 from by omega, Int.one_mul]
  | succ n ih =>
    intro cur h hn
    simp only [nextAt]
    split
    · rename_i heq
      have hX : (cur.set (n + 1) 0).length = sizes.length := by rw [List.length_set]; exact h
      rw [ih (cur.set (n + 1) 0) hX (by omega)]
      rw [ordinal_set sizes cur h (n + 1) 0 (by omega)]
      rw [show scaledSize sizes (n + 1 + 1) = scaledSize sizes (n + 2) from rfl]
      rw [scaledSize_split sizes n (by omega)]
      have h2 : (0 - cur.getD (n + 1) 0) * scaledSize sizes (n + 2)
          = scaledSize sizes (n + 2) - sizes.getD (n + 1) 0 * scaledSize sizes (n + 2) := by
        rw [show 0 - cur.getD (n + 1) 0 = -(sizes.getD (n + 1) 0 - 1) from by omega]
        rw [Int.neg_mul, Int.sub_mul, Int.one_mul, Int.neg_sub]
      omega
    · rw [ordinal_set sizes cur h (n + 1) _ (by omega)]
      rw [show cur.getD (n + 1) 0 + 1 - cur.getD (n + 1) 0 = 1 from by omega, Int.one_mul]

/-- [range.cartesian.iterator]/5, /6: `prev<N>()` decreases the ordinal by
`scaled-size(N + 1)`, the weight of digit `N`. -/
theorem ordinal_prevAt (sizes : List Int) : ∀ (n : Nat) (cur : List Int), cur.length = sizes.length →
    n < sizes.length →
    ordinal sizes (prevAt sizes cur n) = ordinal sizes cur - scaledSize sizes (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro cur h _
    simp only [prevAt]
    rw [ordinal_set sizes cur h 0 _ (by omega)]
    rw [show cur.getD 0 0 - 1 - cur.getD 0 0 = -1 from by omega, Int.neg_one_mul]
    omega
  | succ n ih =>
    intro cur h hn
    simp only [prevAt]
    split
    · rename_i heq
      have hX : (cur.set (n + 1) (sizes.getD (n + 1) 0)).length = sizes.length := by
        rw [List.length_set]; exact h
      have hYlen : (prevAt sizes (cur.set (n + 1) (sizes.getD (n + 1) 0)) n).length = sizes.length := by
        rw [prevAt_length]; exact hX
      rw [ordinal_set sizes _ hYlen (n + 1) _ (by omega)]
      have hY : (prevAt sizes (cur.set (n + 1) (sizes.getD (n + 1) 0)) n).getD (n + 1) 0
          = sizes.getD (n + 1) 0 := by
        rw [prevAt_getD_above sizes n _ (n + 1) (by omega)]
        exact getD_set_self' _ (n + 1) (by omega)
      rw [hY]
      rw [ih (cur.set (n + 1) (sizes.getD (n + 1) 0)) hX (by omega)]
      rw [ordinal_set sizes cur h (n + 1) (sizes.getD (n + 1) 0) (by omega)]
      rw [show scaledSize sizes (n + 1 + 1) = scaledSize sizes (n + 2) from rfl]
      rw [scaledSize_split sizes n (by omega)]
      rw [show sizes.getD (n + 1) 0 - 1 - sizes.getD (n + 1) 0 = -1 from by omega, Int.neg_one_mul]
      rw [heq, Int.sub_zero]
      omega
    · rw [ordinal_set sizes cur h (n + 1) _ (by omega)]
      rw [show cur.getD (n + 1) 0 - 1 - cur.getD (n + 1) 0 = -1 from by omega, Int.neg_one_mul]
      omega

/-- [range.cartesian.iterator]/12 with /4: `operator++()` (`next()`) raises the
ordinal of a reachable tuple by one. -/
theorem ordinal_next (s : Int) (rest : List Int) (cur : List Int)
    (h : cur.length = (s :: rest).length) :
    ordinal (s :: rest) ((next (s :: rest) ⟨cur⟩).current) = ordinal (s :: rest) cur + 1 := by
  have hl : cur.length = rest.length + 1 := h
  have hl' : cur.length - 1 = rest.length := by omega
  have h1 : scaledSize (s :: rest) (rest.length + 1) = 1 := scaledSize_length_add (s :: rest) 0
  show ordinal (s :: rest) (nextAt (s :: rest) cur (cur.length - 1)) = _
  rw [hl', ordinal_nextAt (s :: rest) rest.length cur h (by omega), h1]

/-- [range.cartesian.iterator]/14 with /5: `operator--()` (`prev()`) lowers the
ordinal of a reachable tuple by one. -/
theorem ordinal_prev (s : Int) (rest : List Int) (cur : List Int)
    (h : cur.length = (s :: rest).length) :
    ordinal (s :: rest) ((prev (s :: rest) ⟨cur⟩).current) = ordinal (s :: rest) cur - 1 := by
  have hl : cur.length = rest.length + 1 := h
  have hl' : cur.length - 1 = rest.length := by omega
  have h1 : scaledSize (s :: rest) (rest.length + 1) = 1 := scaledSize_length_add (s :: rest) 0
  show ordinal (s :: rest) (prevAt (s :: rest) cur (cur.length - 1)) = _
  rw [hl', ordinal_prevAt (s :: rest) rest.length cur h (by omega), h1]

/-! ### Validity of `next` and `prev` -/

/-- Digits `0..n` of a tuple lie in the ranges of [range.cartesian.iterator]/9,
/12, /29 (digit `0` in `[0, s₀]`, digits `1..n` in `[0, s_M)`). -/
def LowerDigits (sizes cur : List Int) (n : Nat) : Prop :=
  0 ≤ cur.getD 0 0 ∧ cur.getD 0 0 ≤ sizes.getD 0 0 ∧
    ∀ M, 0 < M → M ≤ n → 0 ≤ cur.getD M 0 ∧ cur.getD M 0 < sizes.getD M 0

/-- [range.cartesian.iterator]/4, /12: `next<N>()` maps a tuple whose digits
`0..N` are in range and whose digit `0` is below `s₀` to such a tuple. -/
theorem nextAt_valid (sizes : List Int) (hp : TailPositive sizes) :
    ∀ (n : Nat) (cur : List Int), cur.length = sizes.length → n < sizes.length →
      LowerDigits sizes cur n → cur.getD 0 0 < sizes.getD 0 0 →
      LowerDigits sizes (nextAt sizes cur n) n := by
  intro n
  induction n with
  | zero =>
    intro cur h hn hd h0
    have hd1 : 0 ≤ cur.getD 0 0 := hd.1
    simp only [nextAt]
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (cur.set 0 (cur.getD 0 0 + 1)).getD 0 0
      rw [getD_set_self' (l := cur) (j := 0) (h := (by omega : 0 < cur.length))]
      omega
    · show _ ≤ _
      rw [getD_set_self' (l := cur) (j := 0) (h := (by omega : 0 < cur.length))]
      omega
    · intro M hM0 _
      rw [getD_set_ne' (l := cur) (j := 0) (h := (by omega : M ≠ 0))]
      omega
  | succ n ih =>
    intro cur h hn hd h0
    simp only [nextAt]
    split
    · rename_i heq
      have hX : (cur.set (n + 1) 0).length = sizes.length := by rw [List.length_set]; exact h
      have hne : (0 : Nat) ≠ n + 1 := by omega
      have hdX : LowerDigits sizes (cur.set (n + 1) 0) n := by
        refine ⟨by rw [getD_set_ne' (l := cur) (j := n + 1) (h := hne)]; exact hd.1,
          by rw [getD_set_ne' (l := cur) (j := n + 1) (h := hne)]; exact hd.2.1, ?_⟩
        intro M hM0 hM
        rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]
        exact hd.2.2 M hM0 (by omega)
      have hdY := ih (cur.set (n + 1) 0) hX (by omega) hdX
        (by rw [getD_set_ne' (l := cur) (j := n + 1) (h := hne)]; exact h0)
      refine ⟨hdY.1, hdY.2.1, ?_⟩
      intro M hM0 hM
      by_cases hM1 : M = n + 1
      · subst hM1
        have hs : (cur.set (n + 1) 0).getD (n + 1) 0 = (0 : Int) :=
          getD_set_self' _ _ (by omega)
        rw [nextAt_getD_above sizes n _ (n + 1) (by omega), hs]
        exact ⟨Int.le_refl _, TailPositive_get sizes hp (n + 1) (by omega) hn⟩
      · exact hdY.2.2 M hM0 (Nat.le_of_lt_succ (show M < Nat.succ n from Nat.lt_of_le_of_ne hM hM1))
    · rename_i heq
      have hc := hd.2.2 (n + 1) (by omega) (by omega)
      have hc1 : 0 ≤ cur.getD (n + 1) 0 := hc.1
      have hc2 : cur.getD (n + 1) 0 < sizes.getD (n + 1) 0 := hc.2
      have h1 : (cur.set (n + 1) (cur.getD (n + 1) 0 + 1)).getD (n + 1) 0
          = cur.getD (n + 1) 0 + 1 :=
        getD_set_self' (l := cur) (j := n + 1) (h := (by omega : n + 1 < cur.length))
      refine ⟨by rw [getD_set_ne' (j := n + 1) (h := (by omega : 0 ≠ n + 1))]; exact hd.1,
        by rw [getD_set_ne' (j := n + 1) (h := (by omega : 0 ≠ n + 1))]; exact hd.2.1, ?_⟩
      intro M hM0 hM
      by_cases hM1 : M = n + 1
      · subst hM1
        rw [h1]
        exact ⟨by omega, by omega⟩
      · rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]
        exact hd.2.2 M hM0 (by omega)

/-- [range.cartesian.iterator]/5, /14: `prev<N>()` maps a tuple whose digits
`0..N` are in range and which is not `begin` (some digit is positive) to such
a tuple. -/
theorem prevAt_valid (sizes : List Int) (hp : TailPositive sizes) :
    ∀ (n : Nat) (cur : List Int), cur.length = sizes.length → n < sizes.length →
      LowerDigits sizes cur n →
      (0 < cur.getD 0 0 ∨ ∃ M, 0 < M ∧ M ≤ n ∧ 0 < cur.getD M 0) →
      LowerDigits sizes (prevAt sizes cur n) n := by
  intro n
  induction n with
  | zero =>
    intro cur h hn hd hpos
    have hd1 : 0 ≤ cur.getD 0 0 := hd.1
    have hd2 : cur.getD 0 0 ≤ sizes.getD 0 0 := hd.2.1
    simp only [prevAt]
    have h0 : 0 < cur.getD 0 0 := by
      rcases hpos with hpos | ⟨M, hM0, hM, _⟩
      · exact hpos
      · omega
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (cur.set 0 (cur.getD 0 0 - 1)).getD 0 0
      rw [getD_set_self' (l := cur) (j := 0) (h := (by omega : 0 < cur.length))]
      omega
    · show _ ≤ _
      rw [getD_set_self' (l := cur) (j := 0) (h := (by omega : 0 < cur.length))]
      omega
    · intro M hM0 _
      rw [getD_set_ne' (l := cur) (j := 0) (h := (by omega : M ≠ 0))]
      omega
  | succ n ih =>
    intro cur h hn hd hpos
    simp only [prevAt]
    split
    · rename_i heq
      have hX : (cur.set (n + 1) (sizes.getD (n + 1) 0)).length = sizes.length := by
        rw [List.length_set]; exact h
      have hne : (0 : Nat) ≠ n + 1 := by omega
      have hposX : 0 < (cur.set (n + 1) (sizes.getD (n + 1) 0)).getD 0 0 ∨
          ∃ M, 0 < M ∧ M ≤ n ∧ 0 < (cur.set (n + 1) (sizes.getD (n + 1) 0)).getD M 0 := by
        rcases hpos with hpos | ⟨M, hM0, hM, hMpos⟩
        · left; rw [getD_set_ne' (l := cur) (j := n + 1) (h := hne)]; exact hpos
        · right
          have hne' : M ≠ n + 1 := by
            intro h; subst h; rw [heq] at hMpos; omega
          refine ⟨M, hM0, Nat.le_of_lt_succ (show M < Nat.succ n from Nat.lt_of_le_of_ne hM hne'), ?_⟩
          rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]; exact hMpos
      have hdX : LowerDigits sizes (cur.set (n + 1) (sizes.getD (n + 1) 0)) n := by
        refine ⟨by rw [getD_set_ne' (l := cur) (j := n + 1) (h := hne)]; exact hd.1,
          by rw [getD_set_ne' (l := cur) (j := n + 1) (h := hne)]; exact hd.2.1, ?_⟩
        intro M hM0 hM
        rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]
        exact hd.2.2 M hM0 (by omega)
      have hdY := ih (cur.set (n + 1) (sizes.getD (n + 1) 0)) hX (by omega) hdX hposX
      have hs : 0 < sizes.getD (n + 1) 0 := TailPositive_get sizes hp (n + 1) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · show 0 ≤ _
        rw [getD_set_ne' (j := n + 1) (h := hne)]
        exact hdY.1
      · show _ ≤ _
        rw [getD_set_ne' (j := n + 1) (h := hne)]
        exact hdY.2.1
      intro M hM0 hM
      by_cases hM1 : M = n + 1
      · subst hM1
        have hs : (cur.set (n + 1) (sizes.getD (n + 1) 0)).getD (n + 1) 0 = sizes.getD (n + 1) 0 :=
          getD_set_self' _ _ (by omega)
        rw [prevAt_getD_above sizes n _ (n + 1) (by omega), hs]
        have hYlen : (prevAt sizes (cur.set (n + 1) (sizes.getD (n + 1) 0)) n).length = sizes.length := by
          rw [prevAt_length]; exact hX
        have hs2 : ((prevAt sizes (cur.set (n + 1) (sizes.getD (n + 1) 0)) n).set (n + 1)
            (sizes.getD (n + 1) 0 - 1)).getD (n + 1) 0 = sizes.getD (n + 1) 0 - 1 :=
          getD_set_self' _ _ (by rw [hYlen]; exact hn)
        rw [hs2]
        exact ⟨by omega, by omega⟩
      · rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]
        exact hdY.2.2 M hM0 (Nat.le_of_lt_succ (show M < Nat.succ n from Nat.lt_of_le_of_ne hM hM1))
    · rename_i heq
      have hc := hd.2.2 (n + 1) (by omega) (by omega)
      have hc1 : 0 ≤ cur.getD (n + 1) 0 := hc.1
      have hc2 : cur.getD (n + 1) 0 < sizes.getD (n + 1) 0 := hc.2
      have h1 : (cur.set (n + 1) (cur.getD (n + 1) 0 - 1)).getD (n + 1) 0
          = cur.getD (n + 1) 0 - 1 :=
        getD_set_self' (l := cur) (j := n + 1) (h := (by omega : n + 1 < cur.length))
      refine ⟨by rw [getD_set_ne' (j := n + 1) (h := (by omega : 0 ≠ n + 1))]; exact hd.1,
        by rw [getD_set_ne' (j := n + 1) (h := (by omega : 0 ≠ n + 1))]; exact hd.2.1, ?_⟩
      intro M hM0 hM
      by_cases hM1 : M = n + 1
      · subst hM1
        rw [h1]
        exact ⟨by omega, by omega⟩
      · rw [getD_set_ne' (j := n + 1) (h := (by omega : M ≠ n + 1))]
        exact hd.2.2 M hM0 (by omega)

/-- Two cartesian iterators are equal as soon as their `current_` agree. -/
theorem iterator_eq_of_current_eq {a b : CartesianIterator} (h : a.current = b.current) : a = b := by
  cases a; cases b
  simp only [CartesianIterator.mk.injEq]
  exact h

/-! ### From `LowerDigits` to `Digits`, and ordinal bounds on single digits -/

/-- [range.cartesian.iterator]/9, /12, /14: for a tuple with as many digits as
there are underlying ranges, "digits `0..sizeof...(Vs)` in range" is the
same as reachability ([range.cartesian.iterator]/9). -/
theorem lowerDigits_iff_digits (sizes : List Int) (cur : List Int)
    (hl : cur.length = sizes.length) :
    LowerDigits sizes cur (sizes.length - 1) ↔ Digits sizes cur := by
  rw [Digits_iff]
  constructor
  · intro ⟨h1, h2, h3⟩
    exact ⟨hl, h1, h2, fun M hM0 hM => h3 M hM0 (by omega)⟩
  · intro ⟨_, h1, h2, h3⟩
    exact ⟨h1, h2, fun M hM0 hM => h3 M hM0 (by omega)⟩

/-- A tuple whose digits are all zero is the tuple of zero offsets. -/
theorem eq_zerosTuple_of_digits_zero : ∀ (sizes cur : List Int), cur.length = sizes.length →
    (∀ M, M < sizes.length → cur.getD M 0 = 0) → cur = zerosTuple sizes := by
  intro sizes
  induction sizes with
  | nil =>
    intro cur h _
    cases cur with
    | nil => rfl
    | cons c cs => simp at h
  | cons s rest ih =>
    intro cur h hz
    match cur, h with
    | c :: cr, h =>
      simp only [List.length_cons] at h
      have h0 : c = 0 := by simpa using hz 0 (by simp)
      subst h0
      rw [show zerosTuple (s :: rest) = 0 :: zerosTuple rest from rfl, List.cons.injEq]
      have hcr : cr.length = rest.length :=
        Nat.add_right_cancel (by simpa only [List.length_cons] using h)
      refine ⟨rfl, ih cr hcr fun M hM => ?_⟩
      simpa using hz (M + 1) (by simp only [List.length_cons]; omega)

/-- [range.cartesian.iterator]/12 with /29: a reachable tuple strictly below
the `end-tuple` ordinal has a first digit strictly below `s₀`, so `next()`
does not run past the end. -/
theorem digit_zero_lt_of_ordinal_lt (s : Int) (rest : List Int) (cur : List Int)
    (hp : TailPositive (s :: rest)) (hl : cur.length = (s :: rest).length)
    (hd : Digits (s :: rest) cur) (ho : ordinal (s :: rest) cur < scaledSize (s :: rest) 0) :
    cur.getD 0 0 < (s :: rest).getD 0 0 := by
  match cur, hl with
  | c :: cr, hl =>
    have hd' := Digits_cons (rest := rest) hd
    have hp' : RadicesPositive rest := hp
    obtain ⟨ho0, _⟩ := ordinal_strict_bounds rest cr hd'.2.2 hp'
    have hs : scaledSize (s :: rest) 0 = s * scaledSize rest 0 := by
      simp only [scaledSize, List.drop_zero, List.foldr_cons]
    show c < s
    by_cases h : c < s
    · exact h
    · have hcs : c = s := Int.le_antisymm hd'.2.1 (by omega)
      have ho' : ordinal (s :: rest) (s :: cr) = s * scaledSize rest 0 + ordinal rest cr := rfl
      rw [hcs] at ho
      omega

/-- [range.cartesian.iterator]/14 with /29: a reachable tuple of positive
ordinal is not `begin`, so `prev()` does not run before the begin. -/
theorem pos_digit_of_ordinal_pos (sizes : List Int) (cur : List Int)
    (hl : cur.length = sizes.length) (hd : Digits sizes cur) (ho : 0 < ordinal sizes cur) :
    0 < cur.getD 0 0 ∨
      ∃ M, 0 < M ∧ M ≤ sizes.length - 1 ∧ 0 < cur.getD M 0 := by
  rw [Digits_iff] at hd
  obtain ⟨_, hn0, _, hpos⟩ := hd
  rcases Classical.em (0 < cur.getD 0 0) with h00 | h00
  · exact Or.inl h00
  · right
    rcases Classical.em (∃ M, 0 < M ∧ M ≤ sizes.length - 1 ∧ 0 < cur.getD M 0) with h | h
    · exact h
    · exfalso
      have hz : cur = zerosTuple sizes := by
        refine eq_zerosTuple_of_digits_zero sizes cur hl fun M hM => ?_
        rcases Nat.eq_zero_or_pos M with h0 | h0
        · subst h0
          omega
        · have hnn : ¬ 0 < cur.getD M 0 := fun hp => h ⟨M, h0, by omega, hp⟩
          have hp := (hpos M h0 hM).1
          omega
      subst hz
      rw [ordinal_zeros] at ho
      omega

/-! ### The general agreement of `ret` with its constant-time evaluation -/

/-- [range.cartesian.iterator]/15, /19: calling `next` `k` times from a
reachable tuple whose ordinal can absorb `k` steps yields the decoded ordinal
`ordinal + k`. -/
theorem applyN_next_eq_decode (s : Int) (rest : List Int) (hp : TailPositive (s :: rest)) :
    ∀ (k : Nat) (cur : List Int), cur.length = (s :: rest).length → Digits (s :: rest) cur →
      ordinal (s :: rest) cur + k ≤ scaledSize (s :: rest) 0 →
      (applyN (next (s :: rest)) k ⟨cur⟩).current
        = decodeOrdinal (s :: rest) (ordinal (s :: rest) cur + k) := by
  intro k
  induction k with
  | zero =>
    intro cur hl hd _
    show cur = decodeOrdinal (s :: rest) (ordinal (s :: rest) cur + (0 : Int))
    rw [Int.add_zero]
    exact (decodeOrdinal_ordinal (s :: rest) cur hl hd hp).symm
  | succ k ih =>
    intro cur hl hd hk
    have hl' : cur.length = rest.length + 1 := hl
    have hlt : cur.getD 0 0 < (s :: rest).getD 0 0 :=
      digit_zero_lt_of_ordinal_lt s rest cur hp hl hd (by omega)
    have hd' : Digits (s :: rest) ((next (s :: rest) ⟨cur⟩).current) := by
      show Digits (s :: rest) (nextAt (s :: rest) cur (cur.length - 1))
      rw [hl]
      rw [← lowerDigits_iff_digits (s :: rest) (nextAt (s :: rest) cur ((s :: rest).length - 1))
        ((nextAt_length (s :: rest) ((s :: rest).length - 1) cur).trans hl)]
      exact nextAt_valid (s :: rest) hp ((s :: rest).length - 1) cur hl (by omega)
        ((lowerDigits_iff_digits _ _ hl).2 hd) hlt
    have ho : ordinal (s :: rest) ((next (s :: rest) ⟨cur⟩).current)
        = ordinal (s :: rest) cur + 1 := ordinal_next s rest cur hl
    show (applyN (next (s :: rest)) k (next (s :: rest) ⟨cur⟩)).current = _
    rw [ih ((next (s :: rest) ⟨cur⟩).current)
        ((nextAt_length (s :: rest) (cur.length - 1) cur).trans hl) hd' (by omega), ho]
    congr 1
    omega

/-- [range.cartesian.iterator]/15, /19: calling `prev` `k` times from a
reachable tuple whose ordinal is at least `k` yields the decoded ordinal
`ordinal - k`. -/
theorem applyN_prev_eq_decode (s : Int) (rest : List Int) (hp : TailPositive (s :: rest)) :
    ∀ (k : Nat) (cur : List Int), cur.length = (s :: rest).length → Digits (s :: rest) cur →
      (k : Int) ≤ ordinal (s :: rest) cur →
      (applyN (prev (s :: rest)) k ⟨cur⟩).current
        = decodeOrdinal (s :: rest) (ordinal (s :: rest) cur - k) := by
  intro k
  induction k with
  | zero =>
    intro cur hl hd _
    show cur = decodeOrdinal (s :: rest) (ordinal (s :: rest) cur - 0)
    rw [Int.sub_zero]
    exact (decodeOrdinal_ordinal (s :: rest) cur hl hd hp).symm
  | succ k ih =>
    intro cur hl hd hk
    have hl' : cur.length = rest.length + 1 := hl
    have hpos := pos_digit_of_ordinal_pos (s :: rest) cur hl hd (by omega)
    have hd' : Digits (s :: rest) ((prev (s :: rest) ⟨cur⟩).current) := by
      show Digits (s :: rest) (prevAt (s :: rest) cur (cur.length - 1))
      rw [hl]
      rw [← lowerDigits_iff_digits (s :: rest) (prevAt (s :: rest) cur ((s :: rest).length - 1))
        ((prevAt_length (s :: rest) ((s :: rest).length - 1) cur).trans hl)]
      exact prevAt_valid (s :: rest) hp ((s :: rest).length - 1) cur hl (by omega)
        ((lowerDigits_iff_digits _ _ hl).2 hd) hpos
    have ho : ordinal (s :: rest) ((prev (s :: rest) ⟨cur⟩).current)
        = ordinal (s :: rest) cur - 1 := ordinal_prev s rest cur hl
    show (applyN (prev (s :: rest)) k (prev (s :: rest) ⟨cur⟩)).current = _
    rw [ih ((prev (s :: rest) ⟨cur⟩).current)
        ((prevAt_length (s :: rest) (cur.length - 1) cur).trans hl) hd' (by omega), ho]
    congr 1
    omega

/-- [range.cartesian.iterator]/19 *Complexity*: `operator+=(x)` takes constant
time. This holds because the value `ret` of /15 is a function of the ordinal
alone: for every reachable iterator and every `x` satisfying the /16
precondition, the closed-form evaluation `addAssignConstant` (which decodes the
mixed-radix number `ordinal + x` with a number of arithmetic operations that
depends only on `sizeof...(Vs)`) agrees with the /15 definition `addAssign`
(which applies `next`/`prev` `|x|` times). -/
theorem addAssignConstant_eq_addAssign {sizes : List Int} (hne : sizes ≠ [])
    (hp : TailPositive sizes) (i : CartesianIterator) (hl : i.current.length = sizes.length)
    (hd : Digits sizes i.current) (x : Int) (hx : addAssignPre sizes i x) :
    addAssignConstant sizes i x = addAssign sizes i x := by
    match sizes with
  | s :: rest =>
    rw [addAssignPre_iff _ (by simp) i hl] at hx
    have hcur : ordinal (s :: rest) i.current = distanceFrom (s :: rest) i (List.map (fun _ => (0 : Int)) (s :: rest)) :=
    (distanceFrom_zeros _ _ (Nat.le_of_eq hl)).symm
    obtain ⟨hx1, hx2⟩ := hx
    rw [addAssign]
    split
    · next hxpos =>
      have hk : ((x.toNat : Nat) : Int) = x := by
        rw [Int.ofNat_toNat, Int.max_eq_left (Int.le_of_lt hxpos)]
      have hb : ordinal (s :: rest) i.current + x ≤ scaledSize (s :: rest) 0 := by
        have h := Int.add_le_add_left hx2 (ordinal (s :: rest) i.current)
        rw [Int.add_comm (ordinal (s :: rest) i.current)
          (scaledSize (s :: rest) 0 - ordinal (s :: rest) i.current), Int.sub_add_cancel] at h
        exact h
      have h := applyN_next_eq_decode s rest hp x.toNat i.current hl hd (by rw [hk]; exact hb)
      have h' : (applyN (next (s :: rest)) x.toNat i).current
          = decodeOrdinal (s :: rest) (ordinal (s :: rest) i.current + x) := by
        rw [h, hk]
      simp only [addAssignConstant, ← hcur]
      exact (iterator_eq_of_current_eq h').symm
    · next hxnpos =>
      have hxle : x ≤ 0 := Int.not_lt.mp hxnpos
      split
      · next hxneg =>
        have hk : (((-x).toNat : Nat) : Int) = -x := by
          rw [Int.ofNat_toNat, Int.max_eq_left (by omega : 0 ≤ -x)]
        have hb : (-x : Int) ≤ ordinal (s :: rest) i.current := by
          have h := Int.neg_le_neg hx1
          rw [Int.neg_neg] at h
          exact h
        have h := applyN_prev_eq_decode s rest hp (-x).toNat i.current hl hd (by rw [hk]; exact hb)
        have h' : (applyN (prev (s :: rest)) (-x).toNat i).current
            = decodeOrdinal (s :: rest) (ordinal (s :: rest) i.current + x) := by
          rw [h, hk]
          congr 1
          omega
        simp only [addAssignConstant, ← hcur]
        exact (iterator_eq_of_current_eq h').symm
      · next hx0 =>
        have hx0' : x = 0 := by
          have h0 := Int.not_lt.mp hx0
          omega
        subst hx0'
        simp only [addAssignConstant, ← hcur, Int.add_zero]
        exact (iterator_eq_of_current_eq
          (decodeOrdinal_ordinal (s :: rest) i.current hl hd hp).symm).symm

end CppStd.Ranges.Part08
