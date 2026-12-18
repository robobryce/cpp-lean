import CppStd.Algorithms.Part01.Requirements

/-!
# [algorithms.requirements]/11–/14: iterator arithmetic used in descriptions

Draft source: `source/algorithms.tex`, lines 199–266.
-/

namespace CppStd.Algorithms.Part01

/-! ## /11: `a + n` -/

/-- [algorithms.requirements]/11: the first loop of the code that defines
`a + n`: `for (; n < 0; ++n) --tmp;`. Returns the final `tmp` and `n`. -/
def IterOps.plusDown {I : Type} (ops : IterOps I) (tmp : I) (n : Int) : I × Int :=
  if _h : n < 0 then ops.plusDown (ops.prev tmp) (n + 1) else (tmp, n)
termination_by (-n).toNat
decreasing_by omega

/-- [algorithms.requirements]/11: the second loop of the code that defines
`a + n`: `for (; n > 0; --n) ++tmp;`. Returns the final `tmp`. -/
def IterOps.plusUp {I : Type} (ops : IterOps I) (tmp : I) (n : Int) : I :=
  if _h : 0 < n then ops.plusUp (ops.next tmp) (n - 1) else tmp
termination_by n.toNat
decreasing_by omega

/-- [algorithms.requirements]/11: the semantics of `a + n` where operator `+`
does not have to be defined for the iterator category, transcribed from
```
auto tmp = a;
for (; n < 0; ++n) --tmp;
for (; n > 0; --n) ++tmp;
return tmp;
```
-/
def IterOps.plusLoop {I : Type} (ops : IterOps I) (a : I) (n : Int) : I :=
  let r := ops.plusDown a n
  ops.plusUp r.1 r.2

/-- [algorithms.requirements]/11: closed form of `a + n`: `|n|` decrements if
`n` is negative, otherwise `n` increments. -/
def IterOps.plus {I : Type} (ops : IterOps I) (a : I) (n : Int) : I :=
  if n < 0 then stepN ops.prev n.natAbs a else stepN ops.next n.toNat a

/-- [algorithms.requirements]/11: the first loop performs `k` decrements when
`n = -k` and leaves `n` at zero. -/
theorem IterOps.plusDown_neg {I : Type} (ops : IterOps I) (k : Nat) :
    ∀ (tmp : I) (n : Int), n = -(k : Int) → ops.plusDown tmp n = (stepN ops.prev k tmp, 0) := by
  induction k with
  | zero =>
    intro tmp n h
    rw [IterOps.plusDown]
    have : ¬ n < 0 := by omega
    simp [this, stepN]; omega
  | succ k ih =>
    intro tmp n h
    rw [IterOps.plusDown]
    have : n < 0 := by omega
    simp only [this, ↓reduceDIte]
    rw [ih (ops.prev tmp) (n + 1) (by omega)]
    rfl

/-- [algorithms.requirements]/11: the first loop does nothing when `n ≥ 0`. -/
theorem IterOps.plusDown_nonneg {I : Type} (ops : IterOps I) (tmp : I) (n : Int) (h : 0 ≤ n) :
    ops.plusDown tmp n = (tmp, n) := by
  rw [IterOps.plusDown]
  have : ¬ n < 0 := by omega
  simp [this]

/-- [algorithms.requirements]/11: the second loop performs `k` increments when
`n = k ≥ 0`. -/
theorem IterOps.plusUp_nat {I : Type} (ops : IterOps I) (k : Nat) :
    ∀ (tmp : I) (n : Int), n = (k : Int) → ops.plusUp tmp n = stepN ops.next k tmp := by
  induction k with
  | zero =>
    intro tmp n h
    rw [IterOps.plusUp]
    have : ¬ 0 < n := by omega
    simp [this, stepN]
  | succ k ih =>
    intro tmp n h
    rw [IterOps.plusUp]
    have : 0 < n := by omega
    simp only [this, ↓reduceDIte]
    rw [ih (ops.next tmp) (n - 1) (by omega)]
    rfl

/-- [algorithms.requirements]/11: the loops of the draft compute the closed
form. -/
theorem IterOps.plusLoop_eq_plus {I : Type} (ops : IterOps I) (a : I) (n : Int) :
    ops.plusLoop a n = ops.plus a n := by
  unfold IterOps.plusLoop IterOps.plus
  by_cases h : n < 0
  · rw [ops.plusDown_neg n.natAbs a n (by omega)]
    simp only [h, ↓reduceIte]
    exact ops.plusUp_nat 0 _ 0 rfl
  · rw [ops.plusDown_nonneg a n (by omega)]
    simp only [h, ↓reduceIte]
    exact ops.plusUp_nat n.toNat a n (by omega)

/-- [algorithms.requirements]/11: `a + 0` is `a`. -/
theorem IterOps.plus_zero {I : Type} (ops : IterOps I) (a : I) : ops.plus a 0 = a := by
  simp [IterOps.plus, stepN]

/-- [algorithms.requirements]/11: for non-negative offsets, `(a + m) + n` is
`a + (m + n)`. -/
theorem IterOps.plus_plus_nonneg {I : Type} (ops : IterOps I) (a : I) (m n : Int)
    (hm : 0 ≤ m) (hn : 0 ≤ n) : ops.plus (ops.plus a m) n = ops.plus a (m + n) := by
  have h1 : ¬ m < 0 := by omega
  have h2 : ¬ n < 0 := by omega
  have h3 : ¬ m + n < 0 := by omega
  have h4 : (m + n).toNat = m.toNat + n.toNat := by omega
  simp only [IterOps.plus, h1, h2, h3, ↓reduceIte, h4, stepN_add]

/-- [algorithms.requirements]/11: where `--` undoes `++`
([bidirectional.iterators]), `(a + n) + (-n)` is `a` for `n ≥ 0`. -/
theorem IterOps.plus_neg_cancel {I : Type} (ops : IterOps I)
    (h : ∀ x, ops.prev (ops.next x) = x) (a : I) (n : Int) (hn : 0 ≤ n) :
    ops.plus (ops.plus a n) (-n) = a := by
  by_cases h0 : n = 0
  · subst h0; simp [IterOps.plus, stepN]
  · have h1 : ¬ n < 0 := by omega
    have h2 : -n < 0 := by omega
    have h3 : (-n).natAbs = n.toNat := by omega
    simp only [IterOps.plus, h1, h2, ↓reduceIte, h3]
    exact stepN_inverse ops.next ops.prev h _ a

/-! ## /11: `b - a` -/

/-- [algorithms.requirements]/11: the loop
`for (auto tmp = a; tmp != b; ++tmp) ++n;` with `n` starting at 0. `stop tmp`
is the negation of the loop condition `tmp != b` (so `b` may be an iterator or
a sentinel). The draft's loop is only meaningful when `[a, b)` denotes a
range; the `fuel` bounds the number of iterations tried and the result is
`none` if `b` is not reached within it. -/
def countUntil {I : Type} (next : I → I) (stop : I → Bool) : Nat → I → Option Nat
  | 0, _ => none
  | fuel + 1, tmp => if stop tmp then some 0 else (countUntil next stop fuel (next tmp)).map (· + 1)

/-- [algorithms.requirements]/11, [iterator.requirements.general]: `[a, b)`
denotes a range of `n` elements: `b` is reached from `a` by `n` increments and
not earlier. `stop` recognizes `b`. -/
def DenotesRange {I : Type} (next : I → I) (stop : I → Bool) (a : I) (n : Nat) : Prop :=
  stop (stepN next n a) = true ∧ ∀ k, k < n → stop (stepN next k a) = false

/-- [algorithms.requirements]/11: the length of a range is unique, so `b - a`
is well defined. -/
theorem DenotesRange.unique {I : Type} {next : I → I} {stop : I → Bool} {a : I} {m n : Nat}
    (hm : DenotesRange next stop a m) (hn : DenotesRange next stop a n) : m = n := by
  by_cases h1 : m < n
  · have := hn.2 m h1; rw [hm.1] at this; cases this
  · by_cases h2 : n < m
    · have := hm.2 n h2; rw [hn.1] at this; cases this
    · omega

/-- [algorithms.requirements]/11: if `[a, b)` denotes a range of `n` elements,
the loop returns `n` (given enough fuel). -/
theorem countUntil_of_range {I : Type} (next : I → I) (stop : I → Bool) (n : Nat) :
    ∀ (a : I) (fuel : Nat), DenotesRange next stop a n → n < fuel →
      countUntil next stop fuel a = some n := by
  induction n with
  | zero =>
    intro a fuel h hf
    cases fuel with
    | zero => omega
    | succ f =>
      have : stop a = true := h.1
      simp [countUntil, this]
  | succ n ih =>
    intro a fuel h hf
    cases fuel with
    | zero => omega
    | succ f =>
      have h0 : stop a = false := h.2 0 (by omega)
      have hr : DenotesRange next stop (next a) n :=
        ⟨h.1, fun k hk => h.2 (k + 1) (by omega)⟩
      simp [countUntil, h0, ih (next a) f hr (by omega)]

/-- [algorithms.requirements]/11: whenever the loop returns `n`, `[a, b)`
denotes a range of `n` elements. -/
theorem range_of_countUntil {I : Type} (next : I → I) (stop : I → Bool) (fuel : Nat) :
    ∀ (a : I) (n : Nat), countUntil next stop fuel a = some n → DenotesRange next stop a n := by
  induction fuel with
  | zero => intro a n h; simp [countUntil] at h
  | succ f ih =>
    intro a n h
    simp only [countUntil] at h
    by_cases hs : stop a = true
    · simp [hs] at h
      subst h
      exact ⟨hs, fun k hk => by omega⟩
    · have hs' : stop a = false := by simpa using hs
      simp only [hs', Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      have hr := ih (next a) m hm
      refine ⟨hr.1, fun k hk => ?_⟩
      cases k with
      | zero => exact hs'
      | succ k => exact hr.2 k (by omega)

/-- [algorithms.requirements]/11: the specification of `b - a` where operator
`-` does not have to be defined: if `[a, b)` denotes a range, the number of
increments from `a` to `b`; if `[b, a)` denotes a range, the negated number of
increments from `b` to `a`. `eq x y` is `x == y`. -/
def IterOps.MinusSpec {I : Type} (ops : IterOps I) (eq : I → I → Bool) (b a : I) (d : Int) : Prop :=
  (∃ n, DenotesRange ops.next (eq · b) a n ∧ d = (n : Int)) ∨
  (∃ n, DenotesRange ops.next (eq · a) b n ∧ d = -(n : Int))

/-- [algorithms.requirements]/11: `b - a` computed by the draft's two loops:
```
iter_difference_t<decltype(a)> n = 0;
for (auto tmp = a; tmp != b; ++tmp) ++n;
return n;
```
when `[a, b)` denotes a range, and otherwise
```
iter_difference_t<decltype(b)> n = 0;
for (auto tmp = b; tmp != a; ++tmp) --n;
return n;
```
`none` if neither range is found within `fuel` increments. -/
def IterOps.minus? {I : Type} (ops : IterOps I) (eq : I → I → Bool) (fuel : Nat) (b a : I) :
    Option Int :=
  match countUntil ops.next (eq · b) fuel a with
  | some n => some (n : Int)
  | none => (countUntil ops.next (eq · a) fuel b).map fun n => -(n : Int)

/-- [algorithms.requirements]/11: a value computed by `minus?` satisfies the
specification of `b - a`. -/
theorem IterOps.minus?_sound {I : Type} (ops : IterOps I) (eq : I → I → Bool) (fuel : Nat)
    (b a : I) (d : Int) (h : ops.minus? eq fuel b a = some d) : ops.MinusSpec eq b a d := by
  unfold IterOps.minus? at h
  cases h1 : countUntil ops.next (eq · b) fuel a with
  | some m =>
    rw [h1] at h
    have hd : d = (m : Int) := by simpa using h.symm
    exact Or.inl ⟨m, range_of_countUntil _ _ fuel a m h1, hd⟩
  | none =>
    rw [h1] at h
    cases h2 : countUntil ops.next (eq · a) fuel b with
    | none => simp [h2] at h
    | some m =>
      have hd : d = -(m : Int) := by simpa [h2] using h.symm
      exact Or.inr ⟨m, range_of_countUntil _ _ fuel b m h2, hd⟩

/-- [algorithms.requirements]/11: if `[a, b)` denotes a range of `n` elements,
`b - a` is `n`. -/
theorem IterOps.minus?_forward {I : Type} (ops : IterOps I) (eq : I → I → Bool) (fuel n : Nat)
    (b a : I) (h : DenotesRange ops.next (eq · b) a n) (hf : n < fuel) :
    ops.minus? eq fuel b a = some (n : Int) := by
  simp [IterOps.minus?, countUntil_of_range _ _ n a fuel h hf]

/-! ## /11: the semantics agree with arithmetic on positions -/

/-- [algorithms.requirements]/11: integer positions as iterators (the model of
a random access iterator into an unbounded sequence): `++` adds one, `--`
subtracts one. -/
def intOps : IterOps Int := ⟨(· + 1), (· - 1)⟩

/-- [algorithms.requirements]/11: `n` increments of a position add `n`. -/
theorem stepN_int_succ (n : Nat) (a : Int) : stepN (· + 1) n a = a + n := by
  induction n generalizing a with
  | zero => simp [stepN]
  | succ n ih => simp only [stepN]; rw [ih]; omega

/-- [algorithms.requirements]/11: `n` decrements of a position subtract `n`. -/
theorem stepN_int_pred (n : Nat) (a : Int) : stepN (· - 1) n a = a - n := by
  induction n generalizing a with
  | zero => simp [stepN]
  | succ n ih => simp only [stepN]; rw [ih]; omega

/-- [algorithms.requirements]/11: on positions, the defined semantics of
`a + n` is ordinary addition, for every `n` of either sign. -/
theorem intOps_plus (a n : Int) : intOps.plus a n = a + n := by
  unfold IterOps.plus intOps
  by_cases h : n < 0
  · simp only [h, ↓reduceIte, stepN_int_pred]; omega
  · simp only [h, ↓reduceIte, stepN_int_succ]; omega

/-- [algorithms.requirements]/11: on positions with `a ≤ b`, `[a, b)` denotes
a range of `b - a` elements. -/
theorem intOps_denotesRange (a b : Int) (h : a ≤ b) :
    DenotesRange intOps.next (· == b) a (b - a).toNat := by
  refine ⟨?_, fun k hk => ?_⟩
  · show (stepN (· + 1) (b - a).toNat a == b) = true
    rw [stepN_int_succ]; simp; omega
  · show (stepN (· + 1) k a == b) = false
    rw [stepN_int_succ]; simp; omega

/-- [algorithms.requirements]/11: on positions, the defined semantics of
`b - a` is ordinary subtraction when `[a, b)` denotes a range. -/
theorem intOps_minus_forward (a b : Int) (h : a ≤ b) (fuel : Nat) (hf : (b - a).toNat < fuel) :
    intOps.minus? (· == ·) fuel b a = some (b - a) := by
  rw [intOps.minus?_forward (· == ·) fuel _ b a (intOps_denotesRange a b h) hf]
  congr 1; omega

-- `a + n` and `b - a` on positions, both directions.
#guard intOps.plusLoop 10 3 == 13
#guard intOps.plusLoop 10 (-4) == 6
#guard intOps.plus 10 (-4) == 6
#guard intOps.minus? (· == ·) 100 13 10 == some 3
#guard intOps.minus? (· == ·) 100 10 13 == some (-3)
#guard intOps.minus? (· == ·) 100 7 7 == some 0

/-- [algorithms.requirements]/1, /11: a forward-only, program-defined data
structure: a suffix of a singly linked list is an iterator into it; `++` drops
the head. There is no `--` (it is the identity here and never used with
non-negative offsets). -/
def listOps (α : Type) : IterOps (List α) := ⟨List.tail, id⟩

-- The same `+` and `-` work on the list although it has no native `+`/`-`.
#guard (listOps Nat).plus [1, 2, 3, 4] 2 == [3, 4]
#guard (listOps Nat).plusLoop [1, 2, 3, 4] 2 == [3, 4]
#guard countUntil (listOps Nat).next List.isEmpty 10 [1, 2, 3, 4] == some 4
#guard (listOps Nat).minus? (· == ·) 10 [4] [1, 2, 3, 4] == some 3
#guard (listOps Nat).minus? (· == ·) 10 [1, 2, 3, 4] [4] == some (-3)
-- `[a, b)` does not denote a range in either direction.
#guard (listOps Nat).minus? (· == ·) 10 [9] [1, 2, 3, 4] == none

/-! ## /11 (last sentence), /13, /14: ranges and sentinels -/

/-- [algorithms.requirements]/11, /13, /14: a range type `R` with iterator type
`I` and sentinel type `S`, seen through the customization points of [range.access]
and [range.prim.size] that these paragraphs use. -/
structure RangeOps (R I S : Type) where
  /-- `ranges::begin(r)` ([range.access.begin]). -/
  begin_ : R → I
  /-- `ranges::end(r)` ([range.access.end]). -/
  end_ : R → S
  /-- `i == s` for an iterator and a sentinel ([iterator.concept.sentinel]). -/
  reached : I → S → Bool
  /-- `ranges::distance(r)` ([range.iter.op.distance]). -/
  distance : R → Int

/-- [range.iter.op.distance]: `ranges::distance(i, s)` when `-` is not
natively available: the number of increments needed to get from `i` to `s`. -/
def rangesDistance {I S : Type} (ops : IterOps I) (reached : I → S → Bool) (fuel : Nat)
    (i : I) (s : S) : Option Int :=
  (countUntil ops.next (reached · s) fuel i).map fun n => (n : Int)

/-- [algorithms.requirements]/11: for each iterator `i` and sentinel `s`
produced from a range `r`, the semantics of `s - i` are the same as those of
an expression that has the same type, value, and value category as
`ranges::distance(i, s)`. -/
def sentinelMinus {I S : Type} (ops : IterOps I) (reached : I → S → Bool) (fuel : Nat)
    (s : S) (i : I) : Option Int :=
  rangesDistance ops reached fuel i s

/-- [algorithms.requirements]/11: the value category and type of `s - i`: a
prvalue of the iterator's difference type, as for `ranges::distance(i, s)`
([range.iter.op.distance]). `differenceType` is `iter_difference_t<I>`. -/
def sentinelMinusResult (differenceType : CppType) : ValueCategory × CppType :=
  (.prvalue, differenceType)

/-- [algorithms.requirements]/11 (note): the implementation can use
`ranges::distance(r)` when that produces the same value as
`ranges::distance(i, s)`; this is the condition under which the substitution
is allowed for `i = ranges::begin(r)`, `s = ranges::end(r)`. -/
def canUseRangeDistance {R I S : Type} (ops : IterOps I) (rops : RangeOps R I S) (fuel : Nat)
    (r : R) : Bool :=
  sentinelMinus ops rops.reached fuel (rops.end_ r) (rops.begin_ r) == some (rops.distance r)

/-- [algorithms.requirements]/13, [range.iter.op.next]: `ranges::next(i, s)`:
increment `i` until it equals the sentinel. `none` if `s` is not reached
within `fuel` increments. -/
def nextToSentinel {I : Type} (next : I → I) (stop : I → Bool) : Nat → I → Option I
  | 0, _ => none
  | fuel + 1, i => if stop i then some i else nextToSentinel next stop fuel (next i)

/-- [algorithms.requirements]/13: where a sentinel value `s` denoting the end
of a range `[i, s)` is returned where an iterator is expected, the semantics
are as if the sentinel is converted into an iterator using
`ranges::next(i, s)`. -/
def sentinelAsIterator {I S : Type} (ops : IterOps I) (reached : I → S → Bool) (fuel : Nat)
    (i : I) (s : S) : Option I :=
  nextToSentinel ops.next (reached · s) fuel i

/-- [algorithms.requirements]/13: if `[i, s)` denotes a range of `n` elements,
the converted sentinel is `i + n`. -/
theorem nextToSentinel_of_range {I : Type} (next : I → I) (stop : I → Bool) (n : Nat) :
    ∀ (i : I) (fuel : Nat), DenotesRange next stop i n → n < fuel →
      nextToSentinel next stop fuel i = some (stepN next n i) := by
  induction n with
  | zero =>
    intro i fuel h hf
    cases fuel with
    | zero => omega
    | succ f =>
      have : stop i = true := h.1
      simp [nextToSentinel, this, stepN]
  | succ n ih =>
    intro i fuel h hf
    cases fuel with
    | zero => omega
    | succ f =>
      have h0 : stop i = false := h.2 0 (by omega)
      have hr : DenotesRange next stop (next i) n :=
        ⟨h.1, fun k hk => h.2 (k + 1) (by omega)⟩
      simp only [nextToSentinel, h0, Bool.false_eq_true, ↓reduceIte]
      rw [ih (next i) f hr (by omega)]
      rfl

/-- [algorithms.requirements]/13: the iterator obtained from a sentinel
compares equal to the sentinel. -/
theorem nextToSentinel_stop {I : Type} (next : I → I) (stop : I → Bool) (fuel : Nat) :
    ∀ (i j : I), nextToSentinel next stop fuel i = some j → stop j = true := by
  induction fuel with
  | zero => intro i j h; simp [nextToSentinel] at h
  | succ f ih =>
    intro i j h
    simp only [nextToSentinel] at h
    by_cases hs : stop i = true
    · simp [hs] at h; subst h; exact hs
    · simp only [hs] at h
      exact ih (next i) j h

/-- [algorithms.requirements]/13: on a range of `n` elements, the converted
sentinel is the iterator `i + (s - i)`. -/
theorem sentinelAsIterator_eq_plus {I S : Type} (ops : IterOps I) (reached : I → S → Bool)
    (fuel n : Nat) (i : I) (s : S) (h : DenotesRange ops.next (reached · s) i n) (hf : n < fuel) :
    sentinelAsIterator ops reached fuel i s = some (ops.plus i n) ∧
    sentinelMinus ops reached fuel s i = some (n : Int) := by
  constructor
  · have hn : ¬ (n : Int) < 0 := by omega
    simp [sentinelAsIterator, nextToSentinel_of_range _ _ n i fuel h hf, IterOps.plus, hn]
  · simp [sentinelMinus, rangesDistance, countUntil_of_range _ _ n i fuel h hf]

-- A list suffix as iterator and "is empty" as sentinel (like a null-terminated
-- sequence): the sentinel converts to the empty suffix, and `s - i` is the length.
#guard sentinelAsIterator (listOps Nat) (fun i (_ : Unit) => i.isEmpty) 10 [1, 2, 3] () == some []
#guard sentinelMinus (listOps Nat) (fun i (_ : Unit) => i.isEmpty) 10 () [1, 2, 3] == some 3

/-! ## /12 -/

/-- [conv.integral]: conversion of an integer value to a signed integer type
of width `w`: the unique value congruent modulo `2^w` in range. Used for the
conversion `D(n)` to an iterator difference type `D`. -/
def toDifferenceType (w : Nat) (n : Int) : Int := Int.bmod n (2 ^ w)

/-- [algorithms.requirements]/12: given an iterator `a` whose difference type
is `D` and an expression `n` of integer-like type other than *cv* `D`, the
semantics of `a + n` are those of `a + D(n)`. `toD` is the conversion `D(n)`
from the integer-like type `N`. -/
def IterOps.plusIntegerLike {I N : Type} (ops : IterOps I) (toD : N → Int) (a : I) (n : N) : I :=
  ops.plus a (toD n)

/-- [algorithms.requirements]/12: likewise the semantics of `a - n` are those
of `a - D(n)`, i.e. of moving `a` by `-D(n)`. -/
def IterOps.minusIntegerLike {I N : Type} (ops : IterOps I) (toD : N → Int) (a : I) (n : N) : I :=
  ops.plus a (-(toD n))

/-- [algorithms.requirements]/12: when `n` is already representable in `D`
(here: `D(n) = n`), the conversion changes nothing. -/
theorem IterOps.plusIntegerLike_id {I : Type} (ops : IterOps I) (a : I) (n : Int) :
    ops.plusIntegerLike id a n = ops.plus a n := rfl

-- With a 64-bit difference type, an `unsigned` 3 advances by 3 and `a - 3u`
-- moves back by 3 (not forward by 2^32 - 3).
#guard intOps.plusIntegerLike (fun n : Nat => toDifferenceType 64 n) 10 3 == 13
#guard intOps.minusIntegerLike (fun n : Nat => toDifferenceType 64 n) 10 3 == 7
-- With an 8-bit difference type, the value 200 of a wider type converts to -56.
#guard intOps.plusIntegerLike (fun n : Nat => toDifferenceType 8 n) 100 200 == 44

/-! ## /14: range overloads -/

/-- [algorithms.requirements]/14: an overload taking a `range` argument
behaves as if implemented by dispatching to the overload in namespace `ranges`
that takes separate iterator and sentinel arguments, where the iterator
argument is initialized with `ranges::begin(r)` and the sentinel argument with
`ranges::end(r)` (`algS`), or with `ranges::begin(r) + N` where `N` is
`ranges::distance(r)` (`algI`, the same algorithm instantiated with an iterator
as the sentinel). For several range arguments apply this once per argument,
with `Out` a function type. -/
def IsRangeOverload {R I S Out : Type} (ops : IterOps I) (rops : RangeOps R I S)
    (algS : I → S → Out) (algI : I → I → Out) (f : R → Out) : Prop :=
  ∀ r, f r = algS (rops.begin_ r) (rops.end_ r) ∨
       f r = algI (rops.begin_ r) (ops.plus (rops.begin_ r) (rops.distance r))

/-- [algorithms.requirements]/14: the range overload that dispatches with
`ranges::end(r)`. -/
def rangeOverloadViaEnd {R I S Out : Type} (rops : RangeOps R I S) (algS : I → S → Out) (r : R) :
    Out :=
  algS (rops.begin_ r) (rops.end_ r)

/-- [algorithms.requirements]/14: the range overload that dispatches with
`ranges::begin(r) + ranges::distance(r)`. -/
def rangeOverloadViaDistance {R I S Out : Type} (ops : IterOps I) (rops : RangeOps R I S)
    (algI : I → I → Out) (r : R) : Out :=
  algI (rops.begin_ r) (ops.plus (rops.begin_ r) (rops.distance r))

/-- [algorithms.requirements]/14: both dispatch strategies are permitted
implementations of the range overload. -/
theorem rangeOverload_permitted {R I S Out : Type} (ops : IterOps I) (rops : RangeOps R I S)
    (algS : I → S → Out) (algI : I → I → Out) :
    IsRangeOverload ops rops algS algI (rangeOverloadViaEnd rops algS) ∧
    IsRangeOverload ops rops algS algI (rangeOverloadViaDistance ops rops algI) :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩

/-- [algorithms.requirements]/14: a list as a range: iterators are suffixes,
the sentinel is the unit value recognizing the empty suffix. -/
def listRange (α : Type) : RangeOps (List α) (List α) Unit :=
  ⟨id, fun _ => (), fun i _ => i.isEmpty, fun r => r.length⟩

/-- [algorithms.requirements]/14: the two sentinel arguments of the paragraph
denote the same end for a list range: `begin(r) + distance(r)` compares equal
to `end(r)`. -/
theorem listRange_end_reached {α : Type} (r : List α) :
    (listRange α).reached ((listOps α).plus ((listRange α).begin_ r) ((listRange α).distance r))
      ((listRange α).end_ r) = true := by
  have key : ∀ (l : List α), stepN List.tail l.length l = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => exact ih
  have hn : ¬ ((r.length : Nat) : Int) < 0 := by omega
  simp [listRange, listOps, IterOps.plus, hn, key]

-- A counting algorithm written against iterator + sentinel, called through
-- both dispatch strategies of a range overload: same result.
#guard rangeOverloadViaEnd (listRange Nat)
    (fun i s => countUntil (listOps Nat).next ((listRange Nat).reached · s) 10 i) [5, 6, 7] == some 3
#guard rangeOverloadViaDistance (listOps Nat) (listRange Nat)
    (fun i j => countUntil (listOps Nat).next (· == j) 10 i) [5, 6, 7] == some 3

end CppStd.Algorithms.Part01
