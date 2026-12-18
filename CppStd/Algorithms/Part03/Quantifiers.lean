import CppStd.Algorithms.Part03.Common

/-!
# [alg.nonmodifying]: [alg.all.of], [alg.any.of], [alg.none.of]
-/

namespace CppStd.Algorithms.Part03

/-- An overload of the form found throughout this unit: `constexpr` unless
it takes an execution policy. -/
def mkOverload (name : String) (ns : NS) (parallel : Bool) (category : IteratorCategory)
    (byRange : Bool) (hasPred hasProj : Bool) : Overload where
  name := name
  ns := ns
  parallel := parallel
  constexpr := !parallel
  category := category
  byRange := byRange
  first2Only := false
  hasPred := hasPred
  hasProj := hasProj

theorem mkOverload_wellFormed (name ns parallel category byRange hasPred hasProj)
    (h : byRange = true → ns = .ranges)
    (h' : parallel = true → category = .forward ∨ category = .randomAccess) :
    Overload.WellFormed (mkOverload name ns parallel category byRange hasPred hasProj) := by
  simp only [mkOverload, Overload.WellFormed]
  refine ⟨?_, h', ?_, ?_⟩
  · simp
  · intro hb
    exact h hb
  · intro hf
    simp at hf

/-! ## [alg.all.of] All of -/

/-- The six overloads of the synopsis of [alg.all.of]. -/
def allOfOverloads : List Overload :=
  [ mkOverload "all_of" .std false .input false true false,
    mkOverload "all_of" .std true .forward false true false,
    mkOverload "all_of" .ranges false .input false true true,
    mkOverload "all_of" .ranges false .input true true true,
    mkOverload "all_of" .ranges true .randomAccess false true true,
    mkOverload "all_of" .ranges true .randomAccess true true true ]

/-- The synopsis of [alg.all.of]: sequential overloads are `constexpr`; the
execution-policy overloads take forward (std) or random-access (ranges)
iterators; only `ranges` overloads take a range. -/
example : Overload.WellFormedAll allOfOverloads ∧
    (allOfOverloads.map Overload.category) =
      [.input, .forward, .input, .input, .randomAccess, .randomAccess] := by
  constructor
  · intro o ho
    have ho' := ho
    simp only [allOfOverloads, List.mem_cons, List.not_mem_nil, or_false] at ho'
    repeat' rcases ho' with rfl | ho'
    all_goals exact mkOverload_wellFormed _ _ _ _ _ _ _ (by decide) (by decide)
  · decide

/-- [alg.all.of]/1–3: `all_of(first, last, pred, proj)` returns the result and
the number of applications of the predicate and projection. -/
def allOf : (E : α → Bool) → List α → Bool × Nat
  | _, [] => (true, 0)
  | E, x :: xs => if E x then ((allOf E xs).1, (allOf E xs).2 + 1) else (false, 1)

/-- [alg.all.of]/2: `false` if `E` is `false` for some iterator in the range,
and `true` otherwise. -/
def AllOfReturns (E : α → Bool) (xs : List α) (b : Bool) : Prop :=
  (b = true ↔ ∀ k, k < xs.length → At E xs k = true) ∧
  (b = false ↔ ∃ k, k < xs.length ∧ At E xs k = false)

theorem allOf_returns (E : α → Bool) (xs : List α) : AllOfReturns E xs (allOf E xs).1 := by
  induction xs with
  | nil => simp [AllOfReturns, allOf]
  | cons x xs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [allOf]
    unfold AllOfReturns
    split
    · next hE =>
      constructor
      · constructor
        · intro h k hk
          cases k with
          | zero => rw [At_zero E x xs]; simpa using hE
          | succ k => exact ih1.mp h k (by simpa using hk)
        · intro h
          exact ih1.mpr (fun k hk => h (k + 1) (by simpa using hk))
      · constructor
        · intro h
          obtain ⟨k, hk, hkE⟩ := ih2.mp h
          exact ⟨k + 1, by simpa using hk, hkE⟩
        · intro h
          obtain ⟨k, hk, hkE⟩ := h
          cases k with
          | zero =>
            rw [At_zero E x xs] at hkE
            rw [hkE] at hE; exact absurd hE (by simp)
          | succ k => exact ih2.mpr ⟨k, by simpa using hk, hkE⟩
    · next hE =>
      rw [Bool.not_eq_true] at hE
      constructor
      · constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          have h0 := h 0 (by simp)
          rw [At_zero E x xs] at h0
          rw [h0] at hE; exact absurd hE (by simp)
      · constructor
        · intro _
          exact ⟨0, by simp, by simpa [At_zero] using hE⟩
        · intro _
          rfl

/-- [alg.all.of]/3: at most `last - first` applications of the predicate and
any projection. -/
theorem allOf_complexity (E : α → Bool) (xs : List α) : (allOf E xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [allOf]
  | cons x xs ih =>
    rw [allOf]
    split
    · simp only [List.length_cons]; omega
    · simp

/-! ## [alg.any.of] Any of -/

/-- The six overloads of the synopsis of [alg.any.of]. -/
def anyOfOverloads : List Overload :=
  [ mkOverload "any_of" .std false .input false true false,
    mkOverload "any_of" .std true .forward false true false,
    mkOverload "any_of" .ranges false .input false true true,
    mkOverload "any_of" .ranges false .input true true true,
    mkOverload "any_of" .ranges true .randomAccess false true true,
    mkOverload "any_of" .ranges true .randomAccess true true true ]

/-- The synopsis of [alg.any.of] has the same shape as that of [alg.all.of]. -/
example : Overload.WellFormedAll anyOfOverloads ∧
    anyOfOverloads.map (fun o => (o.parallel, o.byRange, o.hasProj)) =
      allOfOverloads.map (fun o => (o.parallel, o.byRange, o.hasProj)) := by
  constructor
  · intro o ho
    have ho' := ho
    simp only [anyOfOverloads, List.mem_cons, List.not_mem_nil, or_false] at ho'
    repeat' rcases ho' with rfl | ho'
    all_goals exact mkOverload_wellFormed _ _ _ _ _ _ _ (by decide) (by decide)
  · decide

/-- [alg.any.of]/1–3: `any_of(first, last, pred, proj)`. -/
def anyOf : (E : α → Bool) → List α → Bool × Nat
  | _, [] => (false, 0)
  | E, x :: xs => if E x then (true, 1) else ((anyOf E xs).1, (anyOf E xs).2 + 1)

/-- [alg.any.of]/2: `true` if `E` is `true` for some iterator in the range,
and `false` otherwise. -/
def AnyOfReturns (E : α → Bool) (xs : List α) (b : Bool) : Prop :=
  (b = true ↔ ∃ k, k < xs.length ∧ At E xs k = true) ∧
  (b = false ↔ ∀ k, k < xs.length → At E xs k = false)

theorem anyOf_returns (E : α → Bool) (xs : List α) : AnyOfReturns E xs (anyOf E xs).1 := by
  induction xs with
  | nil => simp [AnyOfReturns, anyOf]
  | cons x xs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [anyOf]
    unfold AnyOfReturns
    split
    · next hE =>
      constructor
      · constructor
        · intro _
          exact ⟨0, by simp, by simpa [At_zero] using hE⟩
        · intro _
          rfl
      · constructor
        · intro h
          simp at h
        · intro h
          have h0 := h 0 (by simp)
          rw [At_zero E x xs, hE] at h0
          simp at h0
    · next hE =>
      rw [Bool.not_eq_true] at hE
      constructor
      · constructor
        · intro h
          obtain ⟨k, hk, hkE⟩ := ih1.mp h
          exact ⟨k + 1, by simpa using hk, hkE⟩
        · intro h
          obtain ⟨k, hk, hkE⟩ := h
          cases k with
          | zero =>
            rw [At_zero E x xs, hE] at hkE
            simp at hkE
          | succ k => exact ih1.mpr ⟨k, by simpa using hk, hkE⟩
      · constructor
        · intro h k hk
          cases k with
          | zero => rw [At_zero E x xs]; exact hE
          | succ k => exact ih2.mp h k (by simpa using hk)
        · intro h
          exact ih2.mpr (fun k hk => h (k + 1) (by simpa using hk))

/-- [alg.any.of]/3: at most `last - first` applications. -/
theorem anyOf_complexity (E : α → Bool) (xs : List α) : (anyOf E xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    rw [anyOf]
    split
    · simp
    · simp only [List.length_cons]; omega

/-! ## [alg.none.of] None of -/

/-- The six overloads of the synopsis of [alg.none.of]. -/
def noneOfOverloads : List Overload :=
  [ mkOverload "none_of" .std false .input false true false,
    mkOverload "none_of" .std true .forward false true false,
    mkOverload "none_of" .ranges false .input false true true,
    mkOverload "none_of" .ranges false .input true true true,
    mkOverload "none_of" .ranges true .randomAccess false true true,
    mkOverload "none_of" .ranges true .randomAccess true true true ]

/-- The synopsis of [alg.none.of] has the same shape as that of [alg.all.of]. -/
example : Overload.WellFormedAll noneOfOverloads ∧
    noneOfOverloads.map (fun o => (o.parallel, o.byRange, o.hasProj)) =
      allOfOverloads.map (fun o => (o.parallel, o.byRange, o.hasProj)) := by
  constructor
  · intro o ho
    have ho' := ho
    simp only [noneOfOverloads, List.mem_cons, List.not_mem_nil, or_false] at ho'
    repeat' rcases ho' with rfl | ho'
    all_goals exact mkOverload_wellFormed _ _ _ _ _ _ _ (by decide) (by decide)
  · decide

/-- [alg.none.of]/1–3: `none_of(first, last, pred, proj)`. -/
def noneOf : (E : α → Bool) → List α → Bool × Nat
  | _, [] => (true, 0)
  | E, x :: xs => if E x then (false, 1) else ((noneOf E xs).1, (noneOf E xs).2 + 1)

/-- [alg.none.of]/2: `false` if `E` is `true` for some iterator in the range,
and `true` otherwise. -/
def NoneOfReturns (E : α → Bool) (xs : List α) (b : Bool) : Prop :=
  (b = false ↔ ∃ k, k < xs.length ∧ At E xs k = true) ∧
  (b = true ↔ ∀ k, k < xs.length → At E xs k = false)

theorem noneOf_returns (E : α → Bool) (xs : List α) : NoneOfReturns E xs (noneOf E xs).1 := by
  induction xs with
  | nil => simp [NoneOfReturns, noneOf]
  | cons x xs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [noneOf]
    unfold NoneOfReturns
    split
    · next hE =>
      constructor
      · constructor
        · intro _
          exact ⟨0, by simp, by simpa [At_zero] using hE⟩
        · intro _
          rfl
      · constructor
        · intro h
          simp at h
        · intro h
          have h0 := h 0 (by simp)
          rw [At_zero E x xs, hE] at h0
          simp at h0
    · next hE =>
      rw [Bool.not_eq_true] at hE
      constructor
      · constructor
        · intro h
          obtain ⟨k, hk, hkE⟩ := ih1.mp h
          exact ⟨k + 1, by simpa using hk, hkE⟩
        · intro h
          obtain ⟨k, hk, hkE⟩ := h
          cases k with
          | zero =>
            rw [At_zero E x xs, hE] at hkE
            simp at hkE
          | succ k => exact ih1.mpr ⟨k, by simpa using hk, hkE⟩
      · constructor
        · intro h k hk
          cases k with
          | zero => rw [At_zero E x xs]; exact hE
          | succ k => exact ih2.mp h k (by simpa using hk)
        · intro h
          exact ih2.mpr (fun k hk => h (k + 1) (by simpa using hk))

/-- [alg.none.of]/3: at most `last - first` applications. -/
theorem noneOf_complexity (E : α → Bool) (xs : List α) : (noneOf E xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [noneOf]
  | cons x xs ih =>
    rw [noneOf]
    split
    · simp
    · simp only [List.length_cons]; omega

/-! ## Relations between the three -/

/-- `none_of` is the negation of `any_of` (same `E`, same number of applications). -/
theorem noneOf_eq_anyOf (E : α → Bool) (xs : List α) :
    noneOf E xs = (!(anyOf E xs).1, (anyOf E xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [noneOf, anyOf]
    split
    all_goals simp only [ih]
    all_goals cases h' : anyOf E xs <;> simp_all

/-- `all_of` with `E` is `none_of` with the negation of `E` (same number of
applications). -/
theorem allOf_eq_noneOf (E : α → Bool) (xs : List α) :
    allOf E xs = ((noneOf (fun x => !E x) xs).1, (noneOf (fun x => !E x) xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [allOf, noneOf]
    split
    all_goals try simp only [ih]
    all_goals cases h' : noneOf (fun x => !E x) xs <;> simp_all

/-- `all_of` is `true` iff `any_of` with the negated predicate is `false`. -/
theorem allOf_true_iff (E : α → Bool) (xs : List α) :
    (allOf E xs).1 = true ↔ (anyOf (fun x => !E x) xs).1 = false := by
  rw [allOf_eq_noneOf, noneOf_eq_anyOf]
  cases h : anyOf (fun x => !E x) xs with
  | mk b n => simp only; cases b <;> simp

#guard allOf (fun x => x < 3) [1, 2] == (true, 2)
#guard allOf (fun x => x < 3) [1, 2, 3] == (false, 3)
#guard anyOf (fun x => x == 2) [1, 2, 3] == (true, 2)
#guard anyOf (fun x => x == 9) [1, 2, 3] == (false, 3)
#guard noneOf (fun x => x == 2) [1, 3, 4] == (true, 3)
#guard noneOf (fun x => x == 2) [1, 2] == (false, 2)
-- [alg.all.of]/1: `E` for a std overload is `pred(*i)`.
#guard (Unary.ofOverload allOfOverloads[0] (fun x : Nat => x > 1) (fun x => x + 1)).apply 1 = false
-- [alg.all.of]/1: `E` for a ranges overload is `invoke(pred, invoke(proj, *i))`.
#guard (Unary.ofOverload allOfOverloads[2] (fun x : Nat => x > 1) (fun x => x + 1)).apply 1 = true

end CppStd.Algorithms.Part03
