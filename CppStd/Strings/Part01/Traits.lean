import CppStd.Strings.Part01.General

/-!
# [char.traits.general], [char.traits.require], [char.traits.typedefs]

Draft: `source/strings.tex`, lines 26–226. Character traits requirements.

A `const charT*` / `charT*` argument is modelled as an address into a
*memory* `Mem C := Nat → C`; only addresses inside the array the pointer
points into are meaningful. `size_t` is `Nat`, the result `int` is `Int`.
-/

namespace CppStd.Strings.Part01

/-- Memory holding `C` objects, addressed by natural numbers. -/
abbrev Mem (C : Type) := Nat → C

/-- Address of a `C` object (`C*` or `const C*`). -/
abbrev Addr := Nat

/-- [char.traits.general]/1: a class representing *character traits*. The
members are those of Table [char.traits.req] (`X` denotes the class, `C` its
`char_type`). `charT()` is the value-initialized `char_type`. -/
structure Traits where
  /-- `X::char_type`, `C`. -/
  char_type : Type
  /-- `X::int_type` ([char.traits.typedefs]/1). -/
  int_type : Type
  /-- `X::off_type` ([iostreams.limits.pos], [iostream.forward]). -/
  off_type : Type
  /-- `X::pos_type` ([iostreams.limits.pos], [iostream.forward]). -/
  pos_type : Type
  /-- `X::state_type` ([char.traits.typedefs]/2). -/
  state_type : Type
  /-- `charT()`: the value-initialized `char_type` used by `X::length`. -/
  charDefault : char_type
  /-- `X::eq(c, d)`: whether `c` is to be treated as equal to `d`. -/
  eq : char_type → char_type → Bool
  /-- `X::lt(c, d)`: whether `c` is to be treated as less than `d`. -/
  lt : char_type → char_type → Bool
  /-- `X::compare(p, q, n)`. -/
  compare : Mem char_type → Addr → Addr → Nat → Int
  /-- `X::length(p)`: `none` if the array has no further `charT()`. -/
  length : Mem char_type → Addr → Option Nat
  /-- `X::find(p, n, c)`: `none` is `nullptr`. -/
  find : Mem char_type → Addr → Nat → char_type → Option Addr
  /-- `X::move(s, p, n)`: resulting memory, paired with the returned pointer. -/
  move : Mem char_type → Addr → Addr → Nat → Addr × Mem char_type
  /-- `X::copy(s, p, n)`: resulting memory, paired with the returned pointer. -/
  copy : Mem char_type → Addr → Addr → Nat → Addr × Mem char_type
  /-- `X::assign(r, d)`: the value of `r` after the assignment. -/
  assign : char_type → char_type → char_type
  /-- `X::assign(s, n, c)`: resulting memory, paired with the returned pointer. -/
  assignN : Mem char_type → Addr → Nat → char_type → Addr × Mem char_type
  /-- `X::not_eof(e)`. -/
  not_eof : int_type → int_type
  /-- `X::to_char_type(e)`. -/
  to_char_type : int_type → char_type
  /-- `X::to_int_type(c)`. -/
  to_int_type : char_type → int_type
  /-- `X::eq_int_type(e, f)`. -/
  eq_int_type : int_type → int_type → Bool
  /-- `X::eof()`. -/
  eof : int_type

/-- The elements `p[i]`, `i` in `[0, n)`, of a memory range. -/
def Mem.range (m : Mem C) (p : Addr) (n : Nat) : List C :=
  (List.range n).map fun i => m (p + i)

theorem Mem.range_length (m : Mem C) (p : Addr) (n : Nat) : (m.range p n).length = n := by
  simp [Mem.range]

/-- Whether two memory ranges `[p, p+n)` and `[q, q+n')` overlap. -/
def RangesOverlap (p : Addr) (n : Nat) (q : Addr) (n' : Nat) : Prop :=
  ∃ i < n, ∃ j < n', p + i = q + j

/-! ## Generic algorithms -/

/-- The three-way comparison at the first differing element. -/
def cmpAt (eq lt : C → C → Bool) (a b : C) : Int :=
  if eq a b then 0 else if lt a b then -1 else 1

/-- `compare` derived from `eq` and `lt`: lexicographic over `[p, p+n)` and
`[q, q+n)`. -/
def compareFrom (eq lt : C → C → Bool) (m : Mem C) (p q : Addr) : Nat → Int
  | 0 => 0
  | n + 1 => if eq (m p) (m q) then compareFrom eq lt m (p + 1) (q + 1) n
             else cmpAt eq lt (m p) (m q)

/-- `p[i] == q[i]` for all `i < n`. -/
def AllEq (eq : C → C → Bool) (m : Mem C) (p q : Addr) (n : Nat) : Prop :=
  ∀ i < n, eq (m (p + i)) (m (q + i)) = true

/-- The first index at which `p` is less than `q`. -/
def FirstLt (lt : C → C → Bool) (m : Mem C) (p q : Addr) (j : Nat) : Prop :=
  lt (m (p + j)) (m (q + j)) = true

/-- `eq` and `lt` are consistent: nothing is both equal to and less than
another value. -/
abbrev EqLtExclusive (eq lt : C → C → Bool) : Prop := ∀ a b, eq a b = true → lt a b = false

theorem compareFrom_eq_zero_iff (eq lt : C → C → Bool) (m : Mem C) (p q : Addr) (n : Nat) :
    compareFrom eq lt m p q n = 0 ↔ AllEq eq m p q n := by
  induction n generalizing p q with
  | zero => simp [compareFrom, AllEq]
  | succ n ih =>
    rw [compareFrom]
    by_cases h : eq (m p) (m q) = true
    · rw [ite_eq_left h, ih (p + 1) (q + 1)]
      constructor
      · intro hall i hi
        cases i with
        | zero => exact h
        | succ i =>
          have h1 : p + 1 + i = p + (i + 1) := Nat.add_right_comm p 1 i
          have h2 : q + 1 + i = q + (i + 1) := Nat.add_right_comm q 1 i
          rw [← h1, ← h2]
          exact hall i (Nat.lt_of_succ_lt_succ hi)
      · intro hall i hi
        have h1 : p + 1 + i = p + (i + 1) := Nat.add_right_comm p 1 i
        have h2 : q + 1 + i = q + (i + 1) := Nat.add_right_comm q 1 i
        rw [h1, h2]
        exact hall (i + 1) (Nat.succ_lt_succ hi)
    · rw [ite_eq_right h]
      constructor
      · intro hz
        rw [cmpAt, ite_eq_right h] at hz
        split at hz <;> omega
      · intro hall
        exact absurd (hall 0 (Nat.zero_lt_succ n)) (by simp [h])

theorem compareFrom_neg_iff (eq lt : C → C → Bool) (hx : EqLtExclusive eq lt) (m : Mem C)
    (p q : Addr) (n : Nat) :
    compareFrom eq lt m p q n < 0 ↔
      ∃ j < n, FirstLt lt m p q j ∧ ∀ i < j, eq (m (p + i)) (m (q + i)) = true := by
  induction n generalizing p q with
  | zero => simp [compareFrom]
  | succ n ih =>
    rw [compareFrom]
    by_cases h : eq (m p) (m q) = true
    · rw [ite_eq_left h, ih (p + 1) (q + 1)]
      constructor
      · rintro ⟨j, hj, hlt, hall⟩
        have h1 : p + 1 + j = p + (j + 1) := Nat.add_right_comm p 1 j
        have h2 : q + 1 + j = q + (j + 1) := Nat.add_right_comm q 1 j
        have hlt' : FirstLt lt m p q (j + 1) := by
          show lt (m (p + (j + 1))) (m (q + (j + 1))) = true
          rw [← h1, ← h2]; exact hlt
        refine ⟨j + 1, Nat.succ_lt_succ hj, hlt', fun i hi => ?_⟩
        cases i with
        | zero => exact h
        | succ i =>
          have h1 : p + 1 + i = p + (i + 1) := Nat.add_right_comm p 1 i
          have h2 : q + 1 + i = q + (i + 1) := Nat.add_right_comm q 1 i
          rw [← h1, ← h2]
          exact hall i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨j, hj, hlt, hall⟩
        cases j with
        | zero =>
          change lt (m (p + 0)) (m (q + 0)) = true at hlt
          simp only [Nat.add_zero] at hlt
          rw [hx _ _ h] at hlt
          exact absurd hlt (by simp)
        | succ j =>
          have h1 : p + 1 + j = p + (j + 1) := Nat.add_right_comm p 1 j
          have h2 : q + 1 + j = q + (j + 1) := Nat.add_right_comm q 1 j
          refine ⟨j, Nat.lt_of_succ_lt_succ hj, ?_, fun i hi => ?_⟩
          · show lt (m (p + 1 + j)) (m (q + 1 + j)) = true
            rw [h1, h2]
            show FirstLt lt m p q (j + 1); exact hlt
          · have h1 : p + 1 + i = p + (i + 1) := Nat.add_right_comm p 1 i
            have h2 : q + 1 + i = q + (i + 1) := Nat.add_right_comm q 1 i
            rw [h1, h2]
            exact hall (i + 1) (Nat.succ_lt_succ hi)
    · rw [ite_eq_right h]
      cases hlt : lt (m p) (m q) with
      | true =>
        rw [cmpAt, ite_eq_right h, ite_eq_left hlt]
        constructor
        · intro _; exact ⟨0, Nat.zero_lt_succ n, hlt, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        · intro _; decide
      | false =>
        rw [cmpAt, ite_eq_right h, ite_eq_right (by simp [hlt])]
        constructor
        · intro hneg; exact absurd hneg (by decide)
        · rintro ⟨j, hj, hltj, hall⟩
          cases j with
          | zero =>
            change lt (m (p + 0)) (m (q + 0)) = true at hltj
            simp only [Nat.add_zero] at hltj
            rw [hltj] at hlt; exact absurd hlt (by simp)
          | succ j =>
            have h0 := hall 0 (Nat.zero_lt_succ j)
            simp only [Nat.add_zero] at h0
            exact absurd h0 (by simp [h])

theorem compareFrom_pos_iff (eq lt : C → C → Bool) (_hx : EqLtExclusive eq lt) (m : Mem C)
    (p q : Addr) (n : Nat) :
    0 < compareFrom eq lt m p q n ↔
      ∃ j < n, ¬ eq (m (p + j)) (m (q + j)) = true ∧ ¬ lt (m (p + j)) (m (q + j)) = true ∧
        ∀ i < j, eq (m (p + i)) (m (q + i)) = true := by
  induction n generalizing p q with
  | zero => simp [compareFrom]
  | succ n ih =>
    rw [compareFrom]
    by_cases h : eq (m p) (m q) = true
    · rw [ite_eq_left h, ih (p + 1) (q + 1)]
      constructor
      · rintro ⟨j, hj, hne, hnl, hall⟩
        have h1 : p + 1 + j = p + (j + 1) := Nat.add_right_comm p 1 j
        have h2 : q + 1 + j = q + (j + 1) := Nat.add_right_comm q 1 j
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, ?_, fun i hi => ?_⟩
        · rw [← h1, ← h2]; exact hne
        · rw [← h1, ← h2]; exact hnl
        · cases i with
          | zero => exact h
          | succ i =>
            have h1 : p + 1 + i = p + (i + 1) := Nat.add_right_comm p 1 i
            have h2 : q + 1 + i = q + (i + 1) := Nat.add_right_comm q 1 i
            rw [← h1, ← h2]
            exact hall i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨j, hj, hne, hnl, hall⟩
        cases j with
        | zero =>
          simp only [Nat.add_zero] at hne
          exact absurd h hne
        | succ j =>
          have h1 : p + 1 + j = p + (j + 1) := Nat.add_right_comm p 1 j
          have h2 : q + 1 + j = q + (j + 1) := Nat.add_right_comm q 1 j
          refine ⟨j, Nat.lt_of_succ_lt_succ hj, ?_, ?_, fun i hi => ?_⟩
          · rw [h1, h2]; exact hne
          · rw [h1, h2]; exact hnl
          · have h1 : p + 1 + i = p + (i + 1) := Nat.add_right_comm p 1 i
            have h2 : q + 1 + i = q + (i + 1) := Nat.add_right_comm q 1 i
            rw [h1, h2]
            exact hall (i + 1) (Nat.succ_lt_succ hi)
    · rw [ite_eq_right h]
      cases hlt : lt (m p) (m q) with
      | true =>
        rw [cmpAt, ite_eq_right h, ite_eq_left hlt]
        constructor
        · intro h; omega
        · rintro ⟨j, hj, hne, hnl, hall⟩
          cases j with
          | zero => simp only [Nat.add_zero] at hnl; rw [hlt] at hnl; exact absurd hnl (by simp)
          | succ j =>
            have h0 := hall 0 (Nat.zero_lt_succ j)
            simp only [Nat.add_zero] at h0
            exact absurd h0 (by simp [h])
      | false =>
        rw [cmpAt, ite_eq_right h, ite_eq_right (by simp [hlt])]
        constructor
        · intro _
          exact ⟨0, Nat.zero_lt_succ n, h, by simp [hlt], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        · intro _; decide

/-- `find` derived from `eq`: the first element of `[p, p+n)` equal to `c`. -/
def findFrom (eq : C → C → Bool) (m : Mem C) (p : Addr) : Nat → C → Option Addr
  | 0, _ => none
  | n + 1, c => if eq (m p) c then some p else findFrom eq m (p + 1) n c

theorem findFrom_some_iff (eq : C → C → Bool) (m : Mem C) (p : Addr) (n : Nat) (c : C) (q : Addr) :
    findFrom eq m p n c = some q ↔
      p ≤ q ∧ q < p + n ∧ eq (m q) c = true ∧ ∀ q', p ≤ q' → q' < q → ¬ eq (m q') c = true := by
  induction n generalizing p q with
  | zero =>
    constructor
    · intro hs
      simp [findFrom] at hs
    · intro hs
      have h2 := hs.2.1
      rw [Nat.add_zero] at h2
      exact absurd h2 (Nat.not_lt_of_le hs.1)
  | succ n ih =>
    by_cases h : eq (m p) c = true
    · rw [findFrom, ite_eq_left h]
      constructor
      · intro hs
        have hpq : p = q := Option.some.inj hs
        subst hpq
        exact ⟨Nat.le_refl p, Nat.lt_add_of_pos_right (Nat.succ_pos n), h,
          fun q' hq' hq'' => absurd hq'' (Nat.not_lt_of_le hq')⟩
      · rintro ⟨h1, h2, h3, h4⟩
        rcases Nat.lt_or_ge p q with hlt | hge
        · exact absurd h (h4 p (Nat.le_refl p) hlt)
        · have hpq : q = p := Nat.le_antisymm hge h1
          subst hpq; rfl
    · rw [findFrom, ite_eq_right h]
      constructor
      · intro hs
        obtain ⟨h1, h2, h3, h4⟩ := (ih (p + 1) q).mp hs
        have hc : p + 1 + n = p + (n + 1) := Nat.add_right_comm p 1 n
        rw [hc] at h2
        refine ⟨Nat.le_trans (Nat.le_succ p) h1, h2, h3, fun q' hq' hq'' => ?_⟩
        rcases Nat.lt_or_ge q' p with hlt | hge
        · exact absurd hlt (Nat.not_lt_of_le hq')
        · rcases Nat.eq_or_lt_of_le hge with heq | hlt
          · rw [← heq]; exact h
          · exact h4 q' (Nat.succ_le_of_lt hlt) hq''
      · intro ⟨h1, h2, h3, h4⟩
        have hlt : p < q := Nat.lt_of_le_of_ne h1 (fun heq => h (heq ▸ h3))
        have hc : p + 1 + n = p + (n + 1) := Nat.add_right_comm p 1 n
        rw [← hc] at h2
        exact (ih (p + 1) q).mpr
          ⟨Nat.succ_le_of_lt hlt, h2, h3, fun q' hq' hq'' => h4 q' (Nat.le_trans (Nat.le_succ p) hq') hq''⟩

theorem findFrom_none_iff (eq : C → C → Bool) (m : Mem C) (p : Addr) (n : Nat) (c : C) :
    findFrom eq m p n c = none ↔ ∀ q, p ≤ q → q < p + n → ¬ eq (m q) c = true := by
  induction n generalizing p with
  | zero =>
    simp only [findFrom, Nat.add_zero]
    constructor
    · intro _ q hq hq2; exact absurd hq2 (Nat.not_lt_of_le hq)
    · intro _; trivial
  | succ n ih =>
    by_cases h : eq (m p) c = true
    · rw [findFrom, ite_eq_left h]
      constructor
      · intro hcon; simp at hcon
      · intro hall
        exact absurd h (hall p (Nat.le_refl p) (Nat.lt_add_of_pos_right (Nat.succ_pos n)))
    · rw [findFrom, ite_eq_right h]
      constructor
      · intro hn q hq hq2
        rcases Nat.eq_or_lt_of_le hq with rfl | hlt
        · exact fun hc => h hc
        · have hc : p + 1 + n = p + (n + 1) := Nat.add_right_comm p 1 n
          rw [← hc] at hq2
          exact (ih (p + 1)).mp hn q (Nat.succ_le_of_lt hlt) hq2
      · intro hall
        have hc : p + 1 + n = p + (n + 1) := Nat.add_right_comm p 1 n
        refine (ih (p + 1)).mpr fun q hq hq2 => hall q (Nat.le_trans (Nat.le_succ p) hq) ?_
        rw [← hc]
        exact hq2

/-- Memory update: the `n` elements at `s` become `f` applied to the old
memory at the corresponding element of `p`. Reads come from the old memory,
so the copy is correct even where the ranges overlap. -/
def overwrite (m : Mem C) (s : Addr) (n : Nat) (f : Nat → C) : Mem C :=
  fun a => if s ≤ a ∧ a < s + n then f (a - s) else m a

theorem overwrite_apply (m : Mem C) (s : Addr) (n : Nat) (f : Nat → C) (i : Nat) (h : i < n) :
    overwrite m s n f (s + i) = f i := by
  simp only [overwrite]
  rw [ite_eq_left ⟨Nat.le_add_right s i, Nat.add_lt_add_iff_left.mpr h⟩, Nat.add_sub_cancel_left]

theorem overwrite_out (m : Mem C) (s : Addr) (n : Nat) (f : Nat → C) (a : Addr)
    (h : ¬ s ≤ a ∨ ¬ a < s + n) : overwrite m s n f a = m a := by
  rcases h with h | h
  · simp only [overwrite, ite_eq_right (fun hc : s ≤ a ∧ a < s + n => h hc.1)]
  · simp only [overwrite, ite_eq_right (fun hc : s ≤ a ∧ a < s + n => h hc.2)]

/-- `X::move(s, p, n)` derived from `X::assign`. -/
def moveFrom (m : Mem C) (s p : Addr) (n : Nat) : Addr × Mem C :=
  (s, overwrite m s n fun i => m (p + i))

/-- `X::assign(s, n, c)` derived from `X::assign`. -/
def assignNFrom (m : Mem C) (s : Addr) (n : Nat) (c : C) : Addr × Mem C :=
  (s, overwrite m s n fun _ => c)

/-! ## Table [char.traits.req] -/

/-- `X::length(p) = i`: `i` is the smallest index with `p[i]` equal to `charT()`. -/
def LengthSpec (X : Traits) (m : Mem X.char_type) (p : Addr) (i : Nat) : Prop :=
  X.eq (m (p + i)) X.charDefault = true ∧
    ∀ j < i, ¬ X.eq (m (p + j)) X.charDefault = true

/-- The expressions of Table [char.traits.req]. -/
inductive TraitsExpr (X : Traits) : Type where
  /-- `X::eq(c, d)` -/
  | eq (c d : X.char_type)
  /-- `X::lt(c, d)` -/
  | lt (c d : X.char_type)
  /-- `X::compare(p, q, n)` -/
  | compare (m : Mem X.char_type) (p q : Addr) (n : Nat)
  /-- `X::length(p)` -/
  | length (m : Mem X.char_type) (p : Addr)
  /-- `X::find(p, n, c)` -/
  | find (m : Mem X.char_type) (p : Addr) (n : Nat) (c : X.char_type)
  /-- `X::move(s, p, n)` -/
  | move (m : Mem X.char_type) (s p : Addr) (n : Nat)
  /-- `X::copy(s, p, n)` -/
  | copy (m : Mem X.char_type) (s p : Addr) (n : Nat)
  /-- `X::assign(r, d)` -/
  | assign (r d : X.char_type)
  /-- `X::assign(s, n, c)` -/
  | assignN (m : Mem X.char_type) (s : Addr) (n : Nat) (c : X.char_type)
  /-- `X::not_eof(e)` -/
  | not_eof (e : X.int_type)
  /-- `X::to_char_type(e)` -/
  | to_char_type (e : X.int_type)
  /-- `X::to_int_type(c)` -/
  | to_int_type (c : X.char_type)
  /-- `X::eq_int_type(e, f)` -/
  | eq_int_type (e f : X.int_type)
  /-- `X::eof()` -/
  | eof

/-- A traits class `X` meets the Character traits requirements: the content of
Table [char.traits.req] and the rule of [char.traits.require]/1 that no
expression of the requirements exits via an exception (`exits` tells whether
the evaluation of an expression by the implementation exits via an
exception). -/
structure TraitsReq (X : Traits) (exits : TraitsExpr X → Prop) : Prop where
  /-- [char.traits.require]/1: no expression which is part of the character
  traits requirements shall exit via an exception. -/
  noException : ∀ e, ¬ exits e
  /-- Row `X::compare(p,q,n)`: returns `0` if for each `i` in `[0, n)`,
  `X::eq(p[i], q[i])` is true. -/
  compare_zero : ∀ m p q n, X.compare m p q n = 0 ↔ AllEq X.eq m p q n
  /-- Row `X::compare`: else a negative value if, for some `j` in `[0, n)`,
  `X::lt(p[j], q[j])` is true and for each `i` in `[0, j)`,
  `X::eq(p[i], q[i])` is true. -/
  compare_neg : ∀ m p q n, X.compare m p q n < 0 ↔
      ∃ j < n, FirstLt X.lt m p q j ∧ ∀ i < j, X.eq (m (p + i)) (m (q + i)) = true
  /-- Row `X::compare`: else a positive value. -/
  compare_pos : ∀ m p q n, 0 < X.compare m p q n ↔
      ¬ X.compare m p q n = 0 ∧ ¬ X.compare m p q n < 0
  /-- Row `X::length(p)`: returns the smallest `i` such that
  `X::eq(p[i], charT())` is true, when such an `i` exists. -/
  length_some : ∀ m p i, LengthSpec X m p i ↔ X.length m p = some i
  /-- Row `X::find(p,n,c)`: returns the smallest `q` in `[p, p+n)` such that
  `X::eq(*q, c)` is true, `nullptr` (modelled as `none`) otherwise. -/
  find_some : ∀ m p n c q, X.find m p n c = some q ↔
      p ≤ q ∧ q < p + n ∧ X.eq (m q) c = true ∧
        ∀ q', p ≤ q' → q' < q → ¬ X.eq (m q') c = true
  /-- Row `X::move(s,p,n)`: for each `i` in `[0, n)` performs
  `X::assign(s[i], p[i])` (reading the old values), and returns `s`. -/
  move_spec : ∀ m s p n, X.move m s p n = (s, overwrite m s n fun i => X.assign (m (s + i)) (m (p + i)))
  /-- Row `X::copy(s,p,n)`: for each `i` in `[0, n)` performs
  `X::assign(s[i], p[i])`, and returns `s`. -/
  copy_spec : ∀ m s p n, X.copy m s p n = (s, overwrite m s n fun i => X.assign (m (s + i)) (m (p + i)))
  /-- Row `X::assign(r,d)`: assigns `r = d`. -/
  assign_spec : ∀ r d, X.assign r d = d
  /-- Row `X::assign(s,n,c)`: for each `i` in `[0, n)` performs
  `X::assign(s[i], c)`, and returns `s`. -/
  assignN_spec : ∀ m s n c, X.assignN m s n c = (s, overwrite m s n fun i => X.assign (m (s + i)) c)
  /-- Row `X::not_eof(e)`: returns `e` if `X::eq_int_type(e, X::eof())` is
  false, otherwise a value `f` such that `X::eq_int_type(f, X::eof())` is
  false. -/
  not_eof_spec : ∀ e, ¬ X.eq_int_type e X.eof = true → X.not_eof e = e
  not_eof_ne : ∀ e, ¬ X.eq_int_type (X.not_eof e) X.eof = true
  /-- Row `X::to_char_type(e)`: if for some `c`,
  `X::eq_int_type(e, X::to_int_type(c))` is true, returns `c`. -/
  to_char_type_spec : ∀ e c, X.eq_int_type e (X.to_int_type c) = true → X.to_char_type e = c
  /-- Row `X::eq_int_type(e,f)`: for all `c` and `d`, `X::eq(c,d)` is equal to
  `X::eq_int_type(X::to_int_type(c), X::to_int_type(d))`. -/
  eq_int_type_chars : ∀ c d, X.eq c d = X.eq_int_type (X.to_int_type c) (X.to_int_type d)
  /-- Row `X::eq_int_type`: yields `true` if `e` and `f` are both copies of
  `X::eof()`. -/
  eq_int_type_eof_eof : X.eq_int_type X.eof X.eof = true
  /-- Row `X::eq_int_type`: yields `false` if one of `e` and `f` is a copy of
  `X::eof()` and the other is not (exactly one of them equals `eof()`). -/
  eq_int_type_one_eof : ∀ e f, X.eq_int_type e X.eof ≠ X.eq_int_type f X.eof →
      X.eq_int_type e f = false
  /-- Row `X::eof()`: returns a value `e` such that
  `X::eq_int_type(e, X::to_int_type(c))` is false for all values `c`. -/
  eof_spec : ∀ c, X.eq_int_type X.eof (X.to_int_type c) = false

/-- Row `X::copy(s,p,n)`: the ranges `[p, p+n)` and `[s, s+n)` do not overlap. -/
def CopyPrecond (s p : Addr) (n : Nat) : Prop := ¬ RangesOverlap p n s n

/-- Under its precondition, `X::copy` and `X::move` have the same effect
(both rows perform `X::assign(s[i], p[i])` for each `i`). -/
theorem copy_eq_move_of_precond {X : Traits} {exits : TraitsExpr X → Prop} (hX : TraitsReq X exits)
    (m : Mem X.char_type) (s p : Addr) (n : Nat) (_h : CopyPrecond s p n) :
    X.copy m s p n = X.move m s p n := by
  rw [hX.copy_spec, hX.move_spec]

namespace TraitsReq

/-- [char.traits.typedefs]/1: `int_type` can represent all valid characters
converted from `char_type` values, as well as `eof()`: `to_int_type` is
injective and `eof()` is not the image of any character. -/
structure IntTypeRepresents (X : Traits) : Prop where
  /-- Distinct characters have distinct `int_type` values. -/
  injective : ∀ c d, X.to_int_type c = X.to_int_type d → c = d
  /-- `eof()` is not the converted value of any character. -/
  eof_not_char : ∀ c, X.to_int_type c ≠ X.eof

/-- The `X::eof()` row follows from representability when `eq_int_type` is
only true on equal values or two copies of `eof()`. -/
theorem eof_spec_of_represents {X : Traits} (h : IntTypeRepresents X)
    (heq : ∀ e f, X.eq_int_type e f = true → e = f ∨ (e = X.eof ∧ f = X.eof)) :
    ∀ c, X.eq_int_type X.eof (X.to_int_type c) = false := by
  intro c
  by_cases h2 : X.eq_int_type X.eof (X.to_int_type c) = true
  · have := heq _ _ h2
    rcases this with h1 | ⟨h1, h2'⟩
    · exact absurd h1.symm (h.eof_not_char c)
    · exact absurd h2' (h.eof_not_char c)
  · rw [Bool.eq_false_iff] ; exact h2

end TraitsReq

/-! ## [char.traits.typedefs] -/

/-- [char.traits.typedefs]/2: `state_type` meets the C++17 `Destructible`,
`CopyAssignable`, `CopyConstructible` and `DefaultConstructible` requirements
(checked through the `Lang` oracles that own them). -/
def StateTypeReq (L : Lang) (stateType : CppType) : Prop :=
  L.cpp17Destructible stateType ∧ L.cpp17CopyAssignable stateType ∧
    L.cpp17CopyConstructible stateType ∧ L.cpp17DefaultConstructible stateType

/-! ## [char.traits.general] -/

/-- [char.traits.general]/1: the class template `char_traits<charT>` together
with five specializations, all meeting the requirements. -/
inductive CharTraitsSpecialization where
  /-- `char_traits<char>` -/
  | char
  /-- `char_traits<char8_t>` -/
  | char8T
  /-- `char_traits<char16_t>` -/
  | char16T
  /-- `char_traits<char32_t>` -/
  | char32T
  /-- `char_traits<wchar_t>` -/
  | wcharT
  deriving Repr, DecidableEq, Inhabited

/-- The five specializations named in [char.traits.general]/1. -/
def CharTraitsSpecialization.all : List CharTraitsSpecialization :=
  [.char, .char8T, .char16T, .char32T, .wcharT]

theorem CharTraitsSpecialization.all_length : CharTraitsSpecialization.all.length = 5 := by
  decide

/-- [char.traits.general]/2: the string, string view and iostream templates
take the character container type `C` and its traits class `X` as the
pair of parameters `charT` and `traits`. -/
structure TraitsPair where
  /-- `charT`: the character container type `C`. -/
  charT : Type
  /-- `traits`: the traits class `X`. -/
  traits : Traits

/-- [char.traits.general]/3: if `X::char_type` is not the same type as `C`, the
program is ill-formed. -/
def TraitsPair.wellFormed (P : TraitsPair) : Prop := P.traits.char_type = P.charT

/-- [char.traits.general]/3 as a requirement: `traits::char_type` shall be the
same type as `charT`; violation makes the program ill-formed. -/
def TraitsPair.requirement (P : TraitsPair) : CppStd.Requirement :=
  ⟨P.wellFormed, .illFormed⟩

/-! ## [char.traits.general]/2: the members provided by `traits` -/

/-- The member typedef-names that `traits` provides to the string, string view
and iostream class templates. -/
def traitsTypedefNames : List String :=
  ["char_type", "int_type", "off_type", "pos_type", "state_type"]

/-- The member functions that `traits` provides. -/
def traitsMemberFunctions : List String :=
  ["assign", "eq", "lt", "compare", "length", "find", "move", "copy", "assign_n", "not_eof",
   "to_char_type", "to_int_type", "eq_int_type", "eof"]

theorem traitsTypedefNames_length : traitsTypedefNames.length = 5 := rfl

theorem traitsMemberFunctions_length : traitsMemberFunctions.length = 14 := rfl

/-! [char.traits.general]/2: the semantics of the string and string view
templates is completed by the members of the `traits` parameter; that the
searching operations depend on `traits` only through `traits::eq` is proved in
`StringView.find_congr_traits` ([string.view.find]). -/

end CppStd.Strings.Part01
