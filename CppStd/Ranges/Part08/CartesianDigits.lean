import CppStd.Ranges.Part08.Cartesian

/-!
# Ordinals of tuples of offsets ([range.cartesian.iterator]/6, /8, /15, /19)

[range.cartesian.iterator]/6 defines `distance-from` through `scaled-size`,
`scaled-distance` and `scaled-sum`: the mixed-radix value of the tuple
`current_ - t` whose `N`-th digit has weight `scaled-size(N + 1)`, the radices
being the sizes of `parent_->bases_`.  This file makes that arithmetic explicit.

* `ordinal sizes cur` is the mixed-radix value of `cur`; `scaledSum` is the
  difference of two ordinals (`scaledSum_eq_ordinal_sub`).
* `Digits sizes cur` are the tuples of offsets an iterator of the view can
  hold between `begin()` and `end()`: digit `0` in `[0, s₀]` (the end
  position included), every other digit in `[0, s_M)`.
* `decodeOrdinal` (the constant-time evaluation of /15) is a left inverse of
  `ordinal` on `Digits` (`decodeOrdinal_ordinal`), so an iterator's offsets are
  determined by its ordinal.
-/

namespace CppStd.Ranges.Part08

open CartesianIterator

/-! ### Weights -/

/-- [range.cartesian.iterator]/6: `scaled-size(N + 1)` for the list
`s :: sizes` is `scaled-size(N)` for `sizes`. -/
theorem scaledSize_succ_cons (s : Int) (sizes : List Int) (N : Nat) :
    scaledSize (s :: sizes) (N + 1) = scaledSize sizes N := rfl

/-- [range.cartesian.iterator]/6: `scaled-size(N + 1)` is the product of
`ranges::size(std::get<N + 1>(bases_))` and `scaled-size(N + 2)`. -/
theorem scaledSize_split (sizes : List Int) (M : Nat) (h : M + 1 < sizes.length) :
    scaledSize sizes (M + 1) = sizes.getD (M + 1) 0 * scaledSize sizes (M + 2) := by
  unfold scaledSize
  rw [List.drop_eq_getElem_cons h, List.getElem_eq_getD]
  rfl

/-- `scaled-size` beyond the last underlying range is `1`. -/
theorem scaledSize_length_add (sizes : List Int) (k : Nat) :
    scaledSize sizes (sizes.length + k) = 1 := by
  unfold scaledSize
  rw [List.drop_eq_nil_of_le (by omega)]
  rfl

/-- [range.cartesian.view]/9: `scaled-size(0)` is the product of all sizes. -/
theorem scaledSize_zero (sizes : List Int) : scaledSize sizes 0 = sizes.foldr (· * ·) 1 := rfl

/-! ### `getD` and `set` -/

theorem getD_set_ne {α : Type} (l : List α) (j M : Nat) (v d : α) (h : M ≠ j) :
    (l.set j v).getD M d = l.getD M d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_set_ne (i := j) (j := M) (Ne.symm h)]

theorem getD_set_self {α : Type} (l : List α) (j : Nat) (v d : α) (h : j < l.length) :
    (l.set j v).getD j d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]
  rfl

theorem getD_map_const {α : Type} (v : α) : ∀ (l : List α) (k : Nat), (l.map fun _ => v).getD k v = v
  | [], _ => rfl
  | a :: l, 0 => rfl
  | a :: l, k + 1 => getD_map_const v l k

/-! ### The ordinal of a tuple of offsets -/

/-- [range.cartesian.iterator]/6: the mixed-radix value of the tuple `cur`
of offsets, digit `N` having weight `scaled-size(N + 1)`:
`ordinal sizes cur = scaledSum sizes cur (zeros)`. -/
def ordinal : List Int → List Int → Int
  | _ :: rest, c :: cr => c * scaledSize rest 0 + ordinal rest cr
  | _, _ => 0

/-- The ordinal of anything over no ranges is `0`. -/
theorem ordinal_nil (cur : List Int) : ordinal [] cur = 0 := by cases cur <;> rfl

/-- [range.cartesian.iterator]/6: changing digit `j` of `cur` to `v` changes
the ordinal by `(v - old) * scaled-size(j + 1)`. -/
theorem ordinal_set (sizes : List Int) :
    ∀ (cur : List Int), cur.length = sizes.length → ∀ (j : Nat) (v : Int), j < cur.length →
      ordinal sizes (cur.set j v)
        = ordinal sizes cur + (v - cur.getD j 0) * scaledSize sizes (j + 1) := by
  induction sizes with
  | nil =>
    intro cur h
    cases cur with
    | nil => intro j v hj; simp at hj
    | cons c cs => simp at h
  | cons s rest ih =>
    intro cur h j v hj
    match cur, h with
    | c :: cr, h =>
      have hcr : cr.length = rest.length := by simpa using h
      cases j with
      | zero =>
        rw [List.set_cons_zero, ordinal, ordinal, List.getD_cons_zero,
          scaledSize_succ_cons s rest 0, Int.sub_mul]
        omega
      | succ j =>
        rw [List.set_cons_succ, ordinal, ordinal, List.getD_cons_succ, scaledSize_succ_cons,
          ih cr hcr j v (by simp only [List.length_cons] at hj; omega)]
        omega

/-- `ranges::begin(*parent_)`: the tuple of zero offsets. -/
def zerosTuple (sizes : List Int) : List Int := sizes.map fun _ => (0 : Int)

theorem zerosTuple_length (sizes : List Int) : (zerosTuple sizes).length = sizes.length := by
  simp [zerosTuple]

/-- [range.cartesian.iterator]/6: the ordinal of the tuple of zero offsets is `0`. -/
theorem ordinal_zeros (sizes : List Int) : ordinal sizes (zerosTuple sizes) = 0 := by
  induction sizes with
  | nil => rfl
  | cons s rest ih =>
    rw [show zerosTuple (s :: rest) = 0 :: zerosTuple rest from rfl, ordinal, ih]
    simp

/-- [range.cartesian.iterator]/29: the ordinal of `end-tuple` is
`ranges::end(get<0>(bases_))` times the product of the other sizes, i.e.
`scaled-size(0)`. -/
theorem ordinal_endTuple {sizes : List Int} (h : sizes ≠ []) :
    ordinal sizes (CartesianIterator.endTuple sizes) = scaledSize sizes 0 := by
  match sizes with
  | [] => exact absurd rfl h
  | s :: rest =>
    simp only [CartesianIterator.endTuple, ordinal]
    rw [show rest.map (fun _ => (0 : Int)) = zerosTuple rest from rfl, ordinal_zeros]
    simp only [Int.add_zero, scaledSize_zero, List.foldr_cons]

/-! ### `scaled-sum` as a difference of ordinals -/

/-- `sumRange n f` is `Σ_{k < n} f k`. -/
def sumRange (n : Nat) (f : Nat → Int) : Int := ((List.range n).map f).foldr (· + ·) 0

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumRange n f = sumRange n g := by
  unfold sumRange
  rw [List.map_congr_left]
  intro k hk
  simp only [List.mem_range] at hk
  exact h k hk

theorem foldr_add_shift : ∀ (l : List Int) (a : Int),
    List.foldr (· + ·) a l = List.foldr (· + ·) 0 l + a
  | [], _ => (Int.zero_add _).symm
  | x :: l, a => by
    simp only [List.foldr_cons]
    rw [foldr_add_shift l a]
    omega

/-- The last term of `sumRange (n + 1) f` is `f n`. -/
theorem sumRange_succ_last (n : Nat) (f : Nat → Int) : sumRange (n + 1) f = sumRange n f + f n := by
  unfold sumRange
  rw [List.range_succ, List.map_append, List.foldr_append]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [Int.add_zero]
  exact foldr_add_shift _ _

/-- The first term of `sumRange (n + 1) f` is `f 0`; the rest is a shifted sum. -/
theorem sumRange_succ_first : ∀ (n : Nat) (f : Nat → Int),
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [sumRange_succ_last (n + 1) f, ih, sumRange_succ_last n (fun k => f (k + 1))]
    omega

/-- [range.cartesian.iterator]/6: `scaled-sum` over `s :: rest` is the
`N = 0` term `(cur₀ - t₀) * scaled-size(1)` plus `scaled-sum` of the tails. -/
theorem scaledSum_cons (s : Int) (rest cur t : List Int) :
    scaledSum (s :: rest) cur t
      = (cur.getD 0 0 - t.getD 0 0) * scaledSize rest 0 + scaledSum rest cur.tail t.tail := by
  have h1 : scaledSum (s :: rest) cur t
      = sumRange (rest.length + 1) (scaledDistance (s :: rest) cur t) := rfl
  rw [h1, sumRange_succ_first]
  have h2 : sumRange rest.length (fun k => scaledDistance (s :: rest) cur t (k + 1))
      = sumRange rest.length (scaledDistance rest cur.tail t.tail) :=
    sumRange_congr _ _ _ (fun k _ => by cases cur <;> cases t <;> rfl)
  rw [h2]
  rfl

/-- [range.cartesian.iterator]/6, /8: `scaled-sum` of `cur` and `t` is the
ordinal of `cur` minus the ordinal of `t` (digits of `t` beyond `cur` count as
`0` in both). -/
theorem scaledSum_eq_ordinal_sub : ∀ (sizes cur t : List Int), cur.length ≤ sizes.length →
    scaledSum sizes cur t = ordinal sizes cur - ordinal sizes t := by
  intro sizes
  induction sizes with
  | nil =>
    intro cur t h
    match cur, h with
    | [], h => simp [scaledSum, ordinal_nil]
  | cons s rest ih =>
    intro cur t h
    have hnil : ∀ r : List Int, ordinal r [] = 0 := fun r => by cases r <;> rfl
    cases cur with
    | nil =>
      cases t with
      | nil =>
        rw [scaledSum_cons]
        show (0 - 0) * scaledSize rest 0 + scaledSum rest [] []
            = ordinal (s :: rest) [] - ordinal (s :: rest) []
        rw [ih [] [] (Nat.zero_le _), hnil, hnil]
        simp
      | cons a l =>
        rw [scaledSum_cons]
        show (0 - a) * scaledSize rest 0 + scaledSum rest [] l
            = ordinal (s :: rest) [] - ordinal (s :: rest) (a :: l)
        rw [ih [] l (Nat.zero_le _), ordinal, hnil, hnil, Int.sub_mul]
        simp only [Int.zero_sub, Int.zero_mul, List.getD_cons_zero]
        omega
    | cons c cr =>
      simp only [List.length_cons] at h
      cases t with
      | nil =>
        rw [scaledSum_cons]
        show (c - 0) * scaledSize rest 0 + scaledSum rest cr []
            = ordinal (s :: rest) (c :: cr) - ordinal (s :: rest) []
        rw [ih cr [] (by omega), hnil, hnil, ordinal, Int.sub_zero]
        omega
      | cons a l =>
        rw [scaledSum_cons]
        show (c - a) * scaledSize rest 0 + scaledSum rest cr l
            = ordinal (s :: rest) (c :: cr) - ordinal (s :: rest) (a :: l)
        rw [ih cr l (by omega), ordinal, ordinal, Int.sub_mul]
        omega

/-- [range.cartesian.iterator]/6, /8, /16: `distance-from` the tuple of zero
offsets (`ranges::begin(*parent_)`) is the ordinal. -/
theorem distanceFrom_zeros (sizes : List Int) (cur : List Int) (hl : cur.length ≤ sizes.length) :
    CartesianIterator.distanceFrom sizes ⟨cur⟩ (zerosTuple sizes) = ordinal sizes cur := by
  show CartesianIterator.scaledSum sizes cur (zerosTuple sizes) = ordinal sizes cur
  rw [scaledSum_eq_ordinal_sub sizes cur _ hl, ordinal_zeros, Int.sub_zero]

/-- [range.cartesian.iterator]/30: `i.distance-from(end-tuple)` is the
ordinal of `i` minus the ordinal of `end-tuple`. -/
theorem distanceFrom_endTuple {sizes : List Int} (h : sizes ≠ []) (cur : List Int)
    (hl : cur.length = sizes.length) :
    CartesianIterator.distanceFrom sizes ⟨cur⟩ (CartesianIterator.endTuple sizes)
      = ordinal sizes cur - scaledSize sizes 0 := by
  have he : (CartesianIterator.endTuple sizes).length = sizes.length := by
    match sizes with
    | [] => rfl
    | s :: rest => simp [CartesianIterator.endTuple]
  show CartesianIterator.scaledSum sizes cur (CartesianIterator.endTuple sizes)
      = ordinal sizes cur - scaledSize sizes 0
  rw [scaledSum_eq_ordinal_sub sizes cur _ (Nat.le_of_eq hl), ordinal_endTuple h]

/-- [range.cartesian.iterator]/16: the precondition of `operator+=(x)` in terms
of the ordinal: `x ∈ [-ordinal(i), scaled-size(0) - ordinal(i)]`. -/
theorem addAssignPre_iff (sizes : List Int) (h : sizes ≠ []) (i : CartesianIterator)
    (hl : i.current.length = sizes.length) (x : Int) :
    CartesianIterator.addAssignPre sizes i x ↔
      -ordinal sizes i.current ≤ x ∧ x ≤ scaledSize sizes 0 - ordinal sizes i.current := by
  have h1 : CartesianIterator.distanceFrom sizes i (List.map (fun _ => (0 : Int)) sizes)
      = ordinal sizes i.current := distanceFrom_zeros sizes i.current (Nat.le_of_eq hl)
  have h2 : CartesianIterator.distanceFrom sizes i (CartesianIterator.endTuple sizes)
      = ordinal sizes i.current - scaledSize sizes 0 := distanceFrom_endTuple h i.current hl
  simp only [CartesianIterator.addAssignPre, h1, h2]
  omega


/-! ### Reachable tuples of offsets -/

/-- Digits `M ≥ 1` of a reachable tuple: every digit lies in `[0, s_M)`. -/
def DigitsStrict : List Int → List Int → Prop :=
  fun sizes cur =>
    match sizes, cur with
    | s :: rest, c :: cr => 0 ≤ c ∧ (c < s) ∧ DigitsStrict rest cr
    | [], [] => True
    | _, _ => False

/-- [range.cartesian.iterator]/9, /12, /29: the tuples `current_` of the
iterators of a view: digit `0` in `[0, s₀]` (`end-tuple` included), every
other digit `M ≥ 1` in `[0, s_M)`. -/
def Digits : List Int → List Int → Prop :=
  fun sizes cur =>
    match sizes, cur with
    | s :: rest, c :: cr => 0 ≤ c ∧ c ≤ s ∧ DigitsStrict rest cr
    | [], [] => True
    | _, _ => False

theorem Digits_cons {s : Int} {rest cr : List Int} {c : Int} (h : Digits (s :: rest) (c :: cr)) :
    0 ≤ c ∧ c ≤ s ∧ DigitsStrict rest cr := h

theorem DigitsStrict_cons {s : Int} {rest cr : List Int} {c : Int}
    (h : DigitsStrict (s :: rest) (c :: cr)) : 0 ≤ c ∧ (c < s) ∧ DigitsStrict rest cr := h

/-- A strictly valid tuple is reachable (its first digit is below the radix). -/
theorem Digits_ofStrict : ∀ rest cr, DigitsStrict rest cr → Digits rest cr := by
  intro rest cr h
  match rest, cr with
  | [], [] => exact trivial
  | s :: rest, c :: cr =>
    have hd := DigitsStrict_cons (rest := rest) h
    exact ⟨hd.1, Int.le_of_lt hd.2.1, hd.2.2⟩
  | _ :: _, [] => exact absurd h (by simp [DigitsStrict])
  | [], _ :: _ => exact absurd h (by simp [DigitsStrict])

/-- Reachable tuples have one digit per underlying range. -/
theorem DigitsStrict_length : ∀ rest cr, DigitsStrict rest cr → cr.length = rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro cr h
    cases cr with
    | nil => rfl
    | cons c cs => exact absurd h (by simp [DigitsStrict])
  | cons s rest' ih =>
    intro cr h
    match cr with
    | c :: cr' =>
      have hd := DigitsStrict_cons (rest := rest') h
      simp [ih cr' hd.2.2]

theorem Digits_length : ∀ sizes cur, Digits sizes cur → cur.length = sizes.length := by
  intro sizes
  induction sizes with
  | nil =>
    intro cur h
    cases cur with
    | nil => rfl
    | cons c cs => exact absurd h (by simp [Digits])
  | cons s rest' ih =>
    intro cur h
    match cur with
    | c :: cr' =>
      have hd := Digits_cons (rest := rest') h
      simp [DigitsStrict_length rest' cr' hd.2.2]

/-- Every digit of a strictly valid tuple lies in `[0, s_M)`. -/
theorem DigitsStrict_get : ∀ rest cr, DigitsStrict rest cr → ∀ M, M < rest.length →
    0 ≤ cr.getD M 0 ∧ (cr.getD M 0 < rest.getD M 0) := by
  intro rest
  induction rest with
  | nil => intro cr h M hM; simp at hM
  | cons s rest' ih =>
    intro cr h M hM
    match cr with
    | c :: cr' =>
      have hd := DigitsStrict_cons (rest := rest') h
      cases M with
      | zero => simpa using ⟨hd.1, hd.2.1⟩
      | succ M =>
        simp only [List.length_cons] at hM
        simpa using ih cr' hd.2.2 M (by omega)

/-- Replacing digit `M` of a strictly valid tuple by another value in `[0, s_M)`
keeps it strictly valid. -/
theorem DigitsStrict_set : ∀ rest cr, DigitsStrict rest cr → ∀ M, M < rest.length →
    0 ≤ v → (v < rest.getD M 0) → DigitsStrict rest (cr.set M v) := by
  intro rest
  induction rest with
  | nil => intro cr h M hM; simp at hM
  | cons s rest' ih =>
    intro cr h M hM h0 hlt
    match cr with
    | c :: cr' =>
      have hd := DigitsStrict_cons (rest := rest') h
      cases M with
      | zero =>
        rw [List.set_cons_zero]
        simpa [DigitsStrict, hd.2.2] using ⟨h0, hlt⟩
      | succ M =>
        rw [List.set_cons_succ]
        simp only [List.length_cons] at hM
        exact ⟨hd.1, hd.2.1, ih cr' hd.2.2 M (by omega) h0 (by simpa using hlt)⟩

/-- A tuple whose digits all lie in `[0, s_M)` is strictly valid. -/
theorem DigitsStrict_of_all : ∀ rest cr, cr.length = rest.length →
    (∀ M, M < rest.length → 0 ≤ cr.getD M 0 ∧ (cr.getD M 0 < rest.getD M 0)) → DigitsStrict rest cr := by
  intro rest
  induction rest with
  | nil =>
    intro cr h _
    cases cr with
    | nil => exact trivial
    | cons c cs => simp at h
  | cons s rest' ih =>
    intro cr h hall
    match cr, h with
    | c :: cr', h =>
      simp only [List.length_cons] at h hall
      have hc := hall 0 (by omega)
      refine ⟨hc.1, by simpa using hc.2, ih cr' (by omega) ?_⟩
      intro M hM
      simpa using hall (M + 1) (by omega)

/-- Digit-wise description of reachable tuples. -/
theorem Digits_iff (sizes cur : List Int) :
    Digits sizes cur ↔ cur.length = sizes.length ∧ 0 ≤ cur.getD 0 0 ∧ (cur.getD 0 0 ≤ sizes.getD 0 0) ∧
      ∀ M, 0 < M → M < sizes.length → 0 ≤ cur.getD M 0 ∧ (cur.getD M 0 < sizes.getD M 0) := by
  constructor
  · intro h
    cases sizes with
    | nil =>
      cases cur with
      | nil => exact ⟨rfl, Int.le_refl _, Int.le_refl _, fun M _ hM => absurd hM (by simp)⟩
      | cons c cs => exact absurd h (by simp [Digits])
    | cons s rest =>
      cases cur with
      | nil => exact absurd h (by simp [Digits])
      | cons c cr' =>
        have hd := Digits_cons (rest := rest) h
        refine ⟨by simp [DigitsStrict_length rest cr' hd.2.2], hd.1, hd.2.1, ?_⟩
        intro M hM0 hM
        simp only [List.length_cons] at hM
        obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
        simp only [List.getD_cons_succ]
        exact DigitsStrict_get rest cr' hd.2.2 M' (by omega)
  · intro ⟨hl, h0, hle, hall⟩
    cases sizes with
    | nil =>
      cases cur with
      | nil => trivial
      | cons c cs => simp at hl
    | cons s rest =>
      cases cur with
      | nil => simp at hl
      | cons c cr' =>
        simp only [List.length_cons] at hl hall
        simp only [List.getD_cons_zero] at h0 hle
        refine ⟨h0, hle, DigitsStrict_of_all rest cr' (by omega) ?_⟩
        intro M hM
        have h1 := hall (M + 1) (by omega) (by omega)
        simpa only [List.getD_cons_succ] using h1

/-! ### Positive radices -/

/-- Every underlying range of the list is non-empty. -/
def RadicesPositive : List Int → Prop
  | s :: rest => 0 < s ∧ RadicesPositive rest
  | [] => True

/-- All underlying ranges except possibly the first are non-empty (the first
one may be empty, in which case the view is empty). -/
def TailPositive (sizes : List Int) : Prop :=
  match sizes with
  | _ :: rest => RadicesPositive rest
  | [] => True

theorem RadicesPositive_tail : ∀ rest, RadicesPositive rest → RadicesPositive rest.tail
  | _ :: _, h => h.2
  | [], _ => trivial

theorem TailPositive_tail : ∀ rest, RadicesPositive rest → TailPositive rest := by
  intro rest h
  cases rest with
  | nil => exact trivial
  | cons s rest' => exact h.2

/-- With positive radices, every digit `M ≥ 1` of a radix list has a positive radix. -/
theorem TailPositive_get : ∀ sizes, TailPositive sizes → ∀ M, 0 < M → M < sizes.length →
    0 < sizes.getD M 0 := by
  intro sizes
  induction sizes with
  | nil => intro _ M _ hM; simp at hM
  | cons s rest ih =>
    intro h M hM0 hM
    match M, hM0 with
    | M + 1, _ =>
      simp only [List.getD_cons_succ]
      simp only [List.length_cons] at hM
      cases rest with
      | nil => simp at hM
      | cons s' rest' =>
        have hd : 0 < s' ∧ RadicesPositive rest' := h
        by_cases hM0 : M = 0
        · subst hM0; simpa using hd.1
        · exact ih (show TailPositive (s' :: rest') from hd.2) M (by omega) (by omega)

/-- [range.cartesian.view]/9, /10: with positive radices the product of sizes is positive. -/
theorem scaledSize_pos : ∀ sizes, RadicesPositive sizes → 0 < scaledSize sizes 0 := by
  intro sizes
  induction sizes with
  | nil => intro _; simp [scaledSize]
  | cons s rest ih =>
    intro h
    have hp : RadicesPositive rest := h.2
    rw [scaledSize_zero, List.foldr_cons]
    exact Int.mul_pos h.1 (ih hp)

/-- [range.cartesian.iterator]/23, /29: `end-tuple` is a reachable tuple. -/
theorem Digits_endTuple (sizes : List Int) (h : TailPositive sizes) (hnn : 0 ≤ sizes.getD 0 0) :
    Digits sizes (CartesianIterator.endTuple sizes) := by
  rw [Digits_iff]
  cases sizes with
  | nil => exact ⟨rfl, Int.le_refl _, Int.le_refl _, fun M _ hM => absurd hM (by simp)⟩
  | cons s rest =>
    refine ⟨by simp [CartesianIterator.endTuple], hnn, by
      simp [CartesianIterator.endTuple], ?_⟩
    intro M hM0 hM
    obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    simp only [CartesianIterator.endTuple, List.length_cons, Nat.zero_add, List.getD_cons_succ]
    rw [getD_map_const]
    exact ⟨Int.le_refl _, TailPositive_get (s :: rest) h (M' + 1) (by omega) (by omega)⟩

/-- `ranges::begin(*parent_)`: the tuple of zero offsets is reachable. -/
theorem Digits_zeros (sizes : List Int) (h : TailPositive sizes) (hnn : 0 ≤ sizes.getD 0 0) :
    Digits sizes (zerosTuple sizes) := by
  rw [Digits_iff]
  have h0 : (zerosTuple sizes).getD 0 0 = (0 : Int) := by
    simp only [zerosTuple]; rw [getD_map_const]
  refine ⟨zerosTuple_length sizes, ?_, ?_, ?_⟩
  · rw [h0]; exact Int.le_refl _
  · rw [h0]; exact hnn
  · intro M hM0 hM
    simp only [zerosTuple]
    rw [getD_map_const]
    exact ⟨Int.le_refl _, TailPositive_get sizes h M hM0 hM⟩

/-! ### Ordinal bounds and the round trip with `decodeOrdinal` -/

/-- The ordinals of the strictly valid tuples of `rest` are exactly the
integers in `[0, scaled-size(0))`. -/
theorem ordinal_strict_bounds : ∀ rest cr, DigitsStrict rest cr → RadicesPositive rest →
    0 ≤ ordinal rest cr ∧ (ordinal rest cr < scaledSize rest 0) := by
  intro rest
  induction rest with
  | nil =>
    intro cr h _
    cases cr with
    | nil => exact ⟨Int.le_refl _, by simp [scaledSize, ordinal]⟩
    | cons c cs => exact absurd h (by simp [DigitsStrict])
  | cons s' rest' ih =>
    intro cr h hp
    cases cr with
    | nil => exact absurd h (by simp [DigitsStrict])
    | cons c' cr' =>
      have hd := DigitsStrict_cons (rest := rest') h
      have hp' : RadicesPositive rest' := hp.2
      obtain ⟨ho0, ho1⟩ := ih cr' hd.2.2 hp'
      have hgoal : scaledSize (s' :: rest') 0 = s' * scaledSize rest' 0 := by
        simp only [scaledSize_zero, List.foldr_cons]
      rw [hgoal, ordinal]
      have hw : 0 < scaledSize rest' 0 := by omega
      have hW0 : 0 ≤ scaledSize rest' 0 := Int.le_of_lt hw
      have hsplit : (s' - 1 - c') * scaledSize rest' 0
          = s' * scaledSize rest' 0 - scaledSize rest' 0 - c' * scaledSize rest' 0 := by
        rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
      have hnn : 0 ≤ (s' - 1 - c') * scaledSize rest' 0 :=
        Int.mul_nonneg (by omega) hW0
      refine ⟨Int.add_nonneg (Int.mul_nonneg hd.1 hW0) ho0, ?_⟩
      omega

/-- [range.cartesian.iterator]/15, /19: `decodeOrdinal` produces as many digits as
there are underlying ranges. -/
theorem decodeOrdinal_length : ∀ sizes n, (CartesianIterator.decodeOrdinal sizes n).length = sizes.length := by
  intro sizes
  induction sizes with
  | nil => intro n; rfl
  | cons s rest ih =>
    intro n
    simp only [CartesianIterator.decodeOrdinal, List.length_cons]
    rw [ih]

/-- [range.cartesian.iterator]/15, /19: on reachable tuples, decoding the ordinal
gives the tuple back; so a reachable tuple is determined by its ordinal. -/
theorem decodeOrdinal_ordinal : ∀ sizes cur, cur.length = sizes.length → Digits sizes cur →
    TailPositive sizes →
    CartesianIterator.decodeOrdinal sizes (ordinal sizes cur) = cur := by
  intro sizes
  induction sizes with
  | nil =>
    intro cur h _ _
    cases cur with
    | nil => rfl
    | cons c cs => simp at h
  | cons s rest ih =>
    intro cur hl hd hp
    have hp' : RadicesPositive rest := hp
    match cur, hl with
    | c :: cr, hl =>
      simp only [List.length_cons] at hl
      have hd' := Digits_cons (rest := rest) hd
      have h' : DigitsStrict rest cr := hd'.2.2
      obtain ⟨ho0, ho1⟩ := ordinal_strict_bounds rest cr h' hp'
      simp only [CartesianIterator.decodeOrdinal, ordinal, ← scaledSize_zero]
      have hdiv : (c * scaledSize rest 0 + ordinal rest cr) / scaledSize rest 0 = c := by
        rw [Int.mul_comm c (scaledSize rest 0)]
        rw [Int.add_ediv_of_dvd_left (Int.dvd_mul_right (scaledSize rest 0) c)]
        rw [Int.mul_ediv_cancel_left _ (by omega)]
        rw [Int.ediv_eq_zero_of_lt ho0 (by omega)]
        simp
      have hmod :
          (c * scaledSize rest 0 + ordinal rest cr) % scaledSize rest 0 = ordinal rest cr := by
        rw [Int.emod_def, hdiv, Int.mul_comm (scaledSize rest 0) c]
        omega
      rw [hdiv, hmod]
      rw [ih cr (Nat.add_right_cancel hl) (Digits_ofStrict rest cr h') (TailPositive_tail rest hp')]

end CppStd.Ranges.Part08
