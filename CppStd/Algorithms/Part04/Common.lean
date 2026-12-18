import CppStd.Core

/-!
# Shared model for [alg.modifying.operations] and [alg.sorting.general]

The algorithms of this clause act on ranges of elements. A range
`[first, last)` is modelled by `CppStd.Algorithms.Part04.Range`: the address of
`first` and the elements in order, so `last - first` is `Range.length`. An
output range `[result, result_last)` is modelled by `Out`; `result_last - result`
is `Out.cap`.

The draft specifies effects element by element ("for each non-negative integer
`n < N`, performs `*(result + n) = e(n)`"). `assigns N e` is that list of
assigned values, and `Writes N e w` says that the values `w` written through
`result + 0, …, result + N - 1` are exactly those. `Out.write` turns written
values into a post-state of the output range.

An assignment `*(result + n) = x` is modelled by a function `α → β`
(`Assign α β`): the value stored, as a function of the source value. Copying,
moving (`std::move`, `ranges::iter_move`) and writing a projected value are all
such functions, so each algorithm is generic in it. Likewise, the `ranges`
overloads' `invoke(pred, invoke(proj, *i))` is the composition `pred ∘ proj`,
so predicates are functions `α → Bool` on elements.

Execution policies ([algorithms.parallel], [execpol]) and the iterator concepts
(`indirectly_copyable`, `permutable`, …) are owned by other subclauses; they are
parameters here: the parallel overloads differ from the plain ones only in that
the output range is bounded (`Out.cap` is a real bound and `N` is cut to it), so
each algorithm takes the capacity `cap` of the output and the plain overloads are
the instance `cap = M`.
-/

namespace CppStd.Algorithms.Part04

/-! ## Ranges -/

/-- A range `[first, last)`: the address of `first` and its elements in
order. `last` is `first + elems.length`. -/
structure Range (α : Type) where
  /-- Address of `first`. -/
  first : Int
  /-- `*first`, `*(first + 1)`, …, `*(last - 1)`. -/
  elems : List α
  deriving Repr, DecidableEq

instance : Inhabited (Range α) := ⟨{ first := 0, elems := [] }⟩

namespace Range

/-- `last - first`. -/
def length (r : Range α) : Nat := r.elems.length

/-- The address of `last`. -/
def last (r : Range α) : Int := r.first + r.length

/-- The range starting at address 0 with the given elements. -/
def ofList (l : List α) : Range α := { first := 0, elems := l }

/-- `*(first + i)`. -/
def get (r : Range α) (i : Nat) (h : i < r.length) : α := r.elems[i]

/-- `*(first + i)` if `i < last - first`, `none` otherwise. -/
def get? (r : Range α) (i : Nat) : Option α := r.elems[i]?

/-- `result` is not in the range `\range{first}{last}`. -/
def notIn (r : Range α) (result : Int) : Prop := result < r.first ∨ r.last ≤ result

/-- The ranges `\range{first}{last}` and `\range{result}{result + n}` do not
overlap. -/
def disjointWith (r : Range α) (result : Int) (n : Nat) : Prop :=
  r.last ≤ result ∨ result + (n : Int) ≤ r.first

instance (r : Range α) (result : Int) : Decidable (r.notIn result) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (r : Range α) (result : Int) (n : Nat) : Decidable (r.disjointWith result n) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem notIn_of_disjoint (r : Range α) (result : Int) (n : Nat) (hn : 0 < n)
    (h : r.disjointWith result n) : r.notIn result := by
  rcases h with h | h
  · exact Or.inr h
  · have h2 : (0 : Int) < (n : Int) := by exact_mod_cast hn
    unfold notIn
    omega

/-- Two ranges of the same sequence do not overlap. -/
def disjoint (r s : Range α) : Prop := r.last ≤ s.first ∨ s.last ≤ r.first

/-- Sub-range `\range{first + a}{first + b}` for `a ≤ b ≤ last - first`. -/
def slice (r : Range α) (a b : Nat) : Range α :=
  { first := r.first + a, elems := (r.elems.take b).drop a }

theorem slice_length (r : Range α) (a b : Nat) (ha : a ≤ b) (hb : b ≤ r.length) :
    (r.slice a b).length = b - a := by
  simp only [slice, length, List.length_drop, List.length_take]
  have hb' : b ≤ r.elems.length := hb
  have ha' : a ≤ b := ha
  rw [Nat.min_eq_left hb']

theorem last_slice (r : Range α) (a b : Nat) (ha : a ≤ b) (hb : b ≤ r.length) :
    (r.slice a b).last = r.first + b := by
  simp only [last]
  rw [slice_length r a b ha hb]
  simp only [slice]
  push_cast
  omega

/-- `\range{first}{middle}` and `\range{middle}{last}` are valid ranges
([alg.rotate]/1, [alg.rotate.copy]/2): `middle` is in `[first, last]`. -/
def middleValid (r : Range α) (middle : Int) : Prop := r.first ≤ middle ∧ middle ≤ r.last

instance (r : Range α) (middle : Int) : Decidable (r.middleValid middle) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Index of `middle` in `r` when it is valid: `middle - first`. -/
def midIdx (r : Range α) (middle : Int) : Nat := (middle - r.first).toNat

theorem midIdx_lt (r : Range α) (middle : Int) (h : r.middleValid middle) :
    r.midIdx middle ≤ r.length := by
  simp only [midIdx, middleValid, last] at h ⊢
  rw [Int.toNat_le]
  omega

end Range

/-! ## Output ranges -/

/-- An output range `\range{result}{result_last}`. -/
structure Out (β : Type) where
  /-- Address of `result`. -/
  result : Int
  /-- The elements `*result`, …, `*(result_last - 1)` before the algorithm
  runs. -/
  elems : List β
  deriving Repr, DecidableEq

instance : Inhabited (Out β) := ⟨{ result := 0, elems := [] }⟩

namespace Out

/-- `result_last - result`. -/
def cap (o : Out β) : Nat := o.elems.length

/-- The address of `result_last`. -/
def resultLast (o : Out β) : Int := o.result + o.cap

/-- Assigns `writes[i]` through `result + i` for each `i < writes.length`;
elements from `result + writes.length` on are unchanged. -/
def write (o : Out β) (writes : List β) : Out β :=
  { o with elems := writes ++ o.elems.drop writes.length }

theorem write_result (o : Out β) (w : List β) : (o.write w).result = o.result := rfl

theorem write_drop (o : Out β) (w : List β) :
    (o.write w).elems.drop w.length = o.elems.drop w.length := by
  simp [write]

theorem length_write (o : Out β) (w : List β) (h : w.length ≤ o.cap) :
    (o.write w).elems.length = o.cap := by
  simp only [write, cap] at *
  rw [List.length_append, List.length_drop]
  omega

end Out

/-! ## Assignments and the elementwise effects -/

/-- The operation `*(result + n) = x` as a function of the assigned source
value `x`: the value stored. Copy-assignment, move-assignment and writing a
projected value are instances. -/
abbrev Assign (α β : Type) := α → β

/-- The values assigned through `result + 0`, …, `result + (n-1)` when
`*(result + i) = e i` is performed for each `i < n`. -/
def assigns : Nat → (Nat → β) → List β
  | 0, _ => []
  | n + 1, e => e 0 :: assigns n (fun k => e (k + 1))

theorem assigns_length (n : Nat) (e : Nat → β) : (assigns n e).length = n := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp [assigns, ih]

theorem assigns_succ (n : Nat) (e : Nat → β) :
    assigns (n + 1) e = e 0 :: assigns n (fun k => e (k + 1)) := rfl

theorem assigns_get? (n : Nat) (e : Nat → β) (i : Nat) (h : i < n) :
    (assigns n e)[i]? = some (e i) := by
  induction n generalizing e i with
  | zero => omega
  | succ n ih =>
    match i with
    | 0 => simp [assigns]
    | i + 1 =>
      have := ih (fun k => e (k + 1)) i (by omega)
      simpa [assigns] using this

theorem assigns_get (n : Nat) (e : Nat → β) (i : Nat) (h : i < n) :
    (assigns n e)[i]'(by rw [assigns_length]; exact h) = e i := by
  have hl : i < (assigns n e).length := by rw [assigns_length]; exact h
  have a := assigns_get? n e i h
  rw [List.getElem?_eq_getElem hl] at a
  exact Option.some_inj.mp a

theorem assigns_nil (e : Nat → β) : assigns 0 e = [] := rfl

theorem assigns_ext (n : Nat) (e₁ e₂ : Nat → β) (h : ∀ i, i < n → e₁ i = e₂ i) :
    assigns n e₁ = assigns n e₂ := by
  induction n generalizing e₁ e₂ with
  | zero => rfl
  | succ n ih =>
    simp only [assigns]
    rw [h 0 (by omega), ih (fun k => e₁ (k + 1)) (fun k => e₂ (k + 1)) (fun i hi => h (i + 1) (by omega))]

/-- Postcondition of an algorithm on an output range: exactly `n` assignments
are performed and the `i`th assigns `e i`. -/
def Writes (n : Nat) (e : Nat → β) (writes : List β) : Prop := writes = assigns n e

theorem Writes.length {n : Nat} {e : Nat → β} {w : List β} (h : Writes n e w) : w.length = n :=
  assigns_length n e ▸ congrArg List.length h

theorem Writes.get? {n : Nat} {e : Nat → β} {w : List β} (h : Writes n e w) (i : Nat) (hl : i < n) :
    w[i]? = some (e i) := by
  rw [h]; exact assigns_get? n e i hl

theorem writes_iff (n : Nat) (e : Nat → β) (w : List β) (hl : w.length = n)
    (h : ∀ i, i < n → w[i]? = some (e i)) : Writes n e w := by
  induction n generalizing e w with
  | zero =>
    match w with
    | [] => rfl
    | x :: xs => simp at hl
  | succ n ih =>
    match w with
    | [] => simp at hl
    | x :: xs =>
      have h0 := h 0 (by omega)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      have hs : ∀ i, i < n → xs[i]? = some (e (i + 1)) := by
        intro i hi
        have := h (i + 1) (by omega)
        simpa using this
      rw [h0, ih (fun k => e (k + 1)) xs (by simp at hl; omega) hs]
      rfl

theorem writes_iff' (n : Nat) (e : Nat → β) (w : List β) :
    Writes n e w ↔ w.length = n ∧ ∀ i, i < n → w[i]? = some (e i) :=
  ⟨fun h => ⟨h.length, fun i hi => h.get? i hi⟩, fun h => writes_iff n e w h.1 h.2⟩

/-- Elementwise effects against a possibly-invalid source position: `*(result + i)`
is `e i` (an `Option`, `none` when the draft's expression is not evaluated). -/
def WritesAt (n : Nat) (e : Nat → Option β) (writes : List β) : Prop :=
  writes.length = n ∧ ∀ i, i < n → writes[i]? = e i

theorem Writes.of_writesAt {n : Nat} {e : Nat → β} {w : List β} (h : WritesAt n (fun i => some (e i)) w) :
    Writes n e w := writes_iff n e w h.1 h.2

theorem Writes.to_writesAt {n : Nat} {e : Nat → β} {w : List β} (h : Writes n e w) :
    WritesAt n (fun i => some (e i)) w := ⟨h.length, fun i hi => h.get? i hi⟩

/-- Two lists that both satisfy the elementwise effects are equal. -/
theorem WritesAt.unique {n : Nat} {e : Nat → Option β} {w₁ w₂ : List β}
    (h₁ : WritesAt n e w₁) (h₂ : WritesAt n e w₂) : w₁ = w₂ := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n
  · rw [h₁.2 i h, h₂.2 i h]
  · rw [List.getElem?_eq_none (by rw [h₁.1]; omega), List.getElem?_eq_none (by rw [h₂.1]; omega)]

/-- `WritesAt` is determined by the first `n` values of `e`. -/
theorem WritesAt.ext {n : Nat} {e₁ e₂ : Nat → Option β} {w : List β} (h : WritesAt n e₁ w)
    (he : ∀ i, i < n → e₁ i = e₂ i) : WritesAt n e₂ w := ⟨h.1, fun i hi => (h.2 i hi).trans (he i hi)⟩

/-- Post-state of an output range: a list `w` of `n` assigned values with
`*(result + i) = e i` is written into `o` ([alg.copy]/3 "for each non-negative
integer n < N, performs *(result + n) = *(first + n)"). -/
def WritesTo (o : Out β) (n : Nat) (e : Nat → Option β) (o' : Out β) : Prop :=
  ∃ w, WritesAt n e w ∧ o' = o.write w

theorem writesTo_iff (o : Out β) (n : Nat) (e : Nat → Option β) (o' : Out β) (hn : n ≤ o.cap) :
    WritesTo o n e o' ↔ o'.result = o.result ∧ o'.elems.length = o.elems.length ∧
      (∀ i, i < n → o'.elems[i]? = e i) ∧
      (∀ i, n ≤ i → i < o.elems.length → o'.elems[i]? = o.elems[i]?) := by
  simp only [Out.cap] at hn
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨rfl, Out.length_write o w (by rw [hw.1]; exact hn), ?_, ?_⟩
    · intro i hi
      simp only [Out.write]
      rw [List.getElem?_append, hw.1]
      simp only [hi, ite_true]
      exact hw.2 i hi
    · intro i hi hcap
      simp only [Out.write]
      rw [List.getElem?_append, hw.1, if_neg (by omega), List.getElem?_drop]
      rw [show o.elems[n + (i - n)]? = o.elems[i]? by congr 1; omega]
  · rintro ⟨hr, hc, hhead, htail⟩
    have hmin : min n o'.elems.length = n := Nat.min_eq_left (by rw [hc]; exact hn)
    refine ⟨o'.elems.take n, ⟨by simp [hmin], fun i hi => by
      rw [List.getElem?_take, if_pos hi]; exact hhead i hi⟩, ?_⟩
    cases o' with
    | mk r es =>
      simp only [] at hr hc hhead htail
      subst hr
      congr 1
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_append]
      simp only [List.length_take, hmin]
      by_cases h : i < n
      · rw [if_pos h]
        simp only [List.getElem?_take, h, ite_true]
      · rw [if_neg h, List.getElem?_drop, show o.elems[n + (i - n)]? = o.elems[i]? by congr 1; omega]
        by_cases hcap : i < o.elems.length
        · exact htail i (by omega) hcap
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [← hc]; omega)]

/-- [algorithm.stable]: an algorithm is *stable* when the elements it keeps
keep their relative order, i.e. the kept elements form a subsequence of the
original range in order ([alg.copy]/21, [alg.remove]/7, [alg.unique]/…). -/
inductive Subsequence : List α → List α → Prop where
  | nil (l : List α) : Subsequence l []
  | drop {x : α} {l sel : List α} : Subsequence l sel → Subsequence (x :: l) sel
  | keep {x : α} {l sel : List α} : Subsequence l sel → Subsequence (x :: l) (x :: sel)

namespace Subsequence

theorem nil_right (l : List α) : Subsequence l [] := by
  induction l with
  | nil => exact .nil []
  | cons x xs ih => exact .drop ih

theorem length_le {l sel : List α} (h : Subsequence l sel) : sel.length ≤ l.length := by
  induction h with
  | nil => simp
  | drop _ ih => simp only [List.length_cons]; omega
  | keep _ ih => simp only [List.length_cons]; omega

theorem filter (p : α → Bool) (l : List α) : Subsequence l (l.filter p) := by
  induction l with
  | nil => exact .nil []
  | cons x xs ih =>
    by_cases hx : p x = true
    · rw [List.filter_cons, hx, if_pos rfl]; exact .keep ih
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ite_false]; exact .drop ih

theorem take {l sel : List α} (n : Nat) (h : Subsequence l sel) : Subsequence l (sel.take n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil]; exact nil_right _
  | drop _ ih => exact .drop (ih n)
  | keep _ ih =>
    match n with
    | 0 => exact .drop (ih 0)
    | n + 1 => rw [List.take_succ_cons]; exact .keep (ih n)

theorem map (f : α → β) {l sel : List α} (h : Subsequence l sel) :
    Subsequence (l.map f) (sel.map f) := by
  induction h with
  | nil => exact .nil _
  | drop _ ih => exact .drop ih
  | keep _ ih => exact .keep ih

end Subsequence


/-- [conv.integral], [class.conv]: `Size` is convertible to an integral type
([alg.copy]/10, [alg.fill]/2, [alg.generate]/2): it is an integral type, or a
class type with a conversion function to an integral type. Whether a class has
such a conversion function is owned by [class.conv.fct] and given by `env`. -/
def ConvertibleToIntegral (env : EntityId → Bool) (t : QualType) : Bool :=
  t.ty.isIntegral || (match t.ty with | .class_ id => env id | _ => false)

/-- A mandate: a template-argument requirement whose violation makes the program
ill-formed. -/
def makeMandate (holds : Prop) : Requirement := Requirement.mk holds Conformance.illFormed

theorem makeMandate_violated {holds : Prop} (h : ¬holds) :
    (makeMandate holds).onViolation = Conformance.illFormed := rfl

/-- Backward effects ([alg.copy]/19, [alg.move]/15): for each positive integer
`n ≤ N`, `*(result - n) = *(last - n)`; the output range is
`\range{result - N}{result}`. -/
def BackwardAt (N : Nat) (result : Int) (e : Nat → Option β) (o' : Out β) : Prop :=
  o'.result = result - N ∧ WritesAt N e o'.elems

theorem backwardAt_iff {N : Nat} {result : Int} {e : Nat → Option β} {o' : Out β} :
    BackwardAt N result e o' ↔
      o'.result = result - N ∧ o'.elems.length = N ∧
        ∀ n, 0 < n → n ≤ N → o'.elems[N - n]? = e (N - n) := by
  constructor
  · rintro ⟨hr, hl, he⟩
    refine ⟨hr, hl, fun n hn hN => he (N - n) (by omega)⟩
  · rintro ⟨hr, hl, he⟩
    refine ⟨hr, hl, fun i hi => ?_⟩
    have h3 : N - (N - i) = i := by omega
    have h2 : o'.elems[N - (N - i)]? = e (N - (N - i)) := he (N - i) (by omega) (by omega)
    rw [h3] at h2
    exact h2

/-- The value returned for an output range: `result + n`. -/
def returned (o : Out β) (n : Nat) : Int := o.result + n

/-! ## Result record types ([algorithm.syn]) -/

/-- `ranges::f_result<I, O>`: the last input position visited and the end of
the output. -/
structure InOutResult where
  /-- `in`: an input iterator (`last`, or `first + N`). -/
  «in» : Int
  /-- `out`: the output iterator returned. -/
  out : Int
  deriving Repr, DecidableEq, Inhabited

/-- `ranges::f_result<I1, I2, O>` (binary transform, swap_ranges). -/
structure InInOutResult where
  in1 : Int
  in2 : Int
  out : Int
  deriving Repr, DecidableEq, Inhabited

/-- `ranges::reverse_copy_truncated_result<I, O>`,
`ranges::rotate_copy_truncated_result<I, O>`: `{last, NEW_FIRST, result + N}`. -/
structure InOutOutResult where
  last : Int
  newFirst : Int
  out : Int
  deriving Repr, DecidableEq, Inhabited

/-- `ranges::subrange<I>` / `borrowed_subrange_t<R>`: `{\$j$, last}`. -/
structure Subrange where
  first : Int
  last : Int
  deriving Repr, DecidableEq, Inhabited

/-! ## Selection: the common shape of copy_if, remove_copy, unique_copy -/

/-- Copy into an output range of capacity `cap` the first `cap` elements `x`
of `l` with `keep x`, assigning `g x` ([alg.copy]/8, [alg.remove]/13,
[alg.unique]/5: "copies the first N elements … for which E(i) holds"). Returns
the written values and the number `apps` of elements examined: each examined
element is one application of `keep`; the algorithm stops when the output is
full or the input is exhausted, and the returned input iterator is
`first + apps`. -/
def selectTake (keep : α → Bool) (g : α → β) (cap : Nat) : List α → List β × Nat
  | [] => ([], 0)
  | x :: xs =>
    if cap = 0 then ([], 0)
    else if keep x then
      let r := selectTake keep g (cap - 1) xs
      (g x :: r.1, r.2 + 1)
    else
      let r := selectTake keep g cap xs
      (r.1, r.2 + 1)

namespace selectTake

theorem cap_succ_ne_zero (cap : Nat) : ¬ (cap + 1 = 0) := by simp

/-- Unfolds one step of `selectTake` on a nonempty list with positive capacity. -/
theorem unfold_cons (keep : α → Bool) (g : α → β) (cap : Nat) (x : α) (xs : List α) :
    selectTake keep g (cap + 1) (x :: xs) =
      (if keep x = true then
        (g x :: (selectTake keep g cap xs).1, (selectTake keep g cap xs).2 + 1)
      else
        ((selectTake keep g (cap + 1) xs).1, (selectTake keep g (cap + 1) xs).2 + 1)) := by
  simp only [selectTake, Nat.add_sub_cancel]
  rw [if_neg (cap_succ_ne_zero cap)]

theorem writes_eq (keep : α → Bool) (g : α → β) (cap : Nat) (l : List α) :
    (selectTake keep g cap l).1 = ((l.filter keep).take cap).map g := by
  induction l generalizing cap with
  | nil => simp [selectTake]
  | cons x xs ih =>
    match cap with
    | 0 => simp [selectTake]
    | cap + 1 =>
      rw [unfold_cons]
      by_cases hx : keep x = true
      · simp [hx, ih cap]
      · simp [hx, ih (cap + 1)]

/-- Every examined element is one application of `keep`, and no element is
examined twice. -/
theorem apps_le_length (keep : α → Bool) (g : α → β) (cap : Nat) (l : List α) :
    (selectTake keep g cap l).2 ≤ l.length := by
  induction l generalizing cap with
  | nil => simp [selectTake]
  | cons x xs ih =>
    match cap with
    | 0 => simp [selectTake]
    | cap + 1 =>
      rw [unfold_cons]
      by_cases hx : keep x = true
      · simp only [hx, ite_true]; have := ih cap; simp only [List.length_cons]; omega
      · simp only [hx, Bool.false_eq_true, ite_false]
        have := ih (cap + 1); simp only [List.length_cons]; omega

/-- The algorithm stops when the output is full or the input is exhausted
(the returned input iterator is `first + apps`). -/
theorem stops (keep : α → Bool) (g : α → β) (cap : Nat) (l : List α) :
    (selectTake keep g cap l).2 = l.length ∨ (selectTake keep g cap l).1.length = cap := by
  induction l generalizing cap with
  | nil => simp [selectTake]
  | cons x xs ih =>
    match cap with
    | 0 => simp [selectTake]
    | cap + 1 =>
      rw [unfold_cons]
      have h := ih cap
      by_cases hx : keep x = true
      · simp only [hx, ite_true]
        rcases h with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      · simp only [hx, Bool.false_eq_true, ite_false]
        have h := ih (cap + 1)
        rcases h with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])

/-- If every element is examined, the output did not fill up before the end,
so the capacity suffices for every kept element (contrapositive: if the output
fills up before the end, the algorithm stops early). -/
theorem all_examined (keep : α → Bool) (g : α → β) (cap : Nat) (l : List α)
    (h : (selectTake keep g cap l).2 = l.length) : (l.filter keep).length ≤ cap := by
  induction l generalizing cap with
  | nil => simp
  | cons x xs ih =>
    match cap with
    | 0 => simp [selectTake, List.length_cons] at h
    | cap + 1 =>
      rw [unfold_cons] at h
      by_cases hx : keep x = true
      · have hle := ih cap (by simp only [hx, ite_true, List.length_cons] at h; omega)
        simp only [hx, List.filter_cons, ite_true, List.length_cons]
        omega
      · have hle := ih (cap + 1) (by
          simp only [hx, Bool.false_eq_true, ite_false, List.length_cons] at h; omega)
        simp only [hx, List.filter_cons, Bool.false_eq_true, ite_false]
        exact hle

theorem apps_ge_writes (keep : α → Bool) (g : α → β) (cap : Nat) (l : List α) :
    (selectTake keep g cap l).1.length ≤ (selectTake keep g cap l).2 := by
  induction l generalizing cap with
  | nil => simp [selectTake]
  | cons x xs ih =>
    match cap with
    | 0 => simp [selectTake]
    | cap + 1 =>
      rw [unfold_cons]
      by_cases hx : keep x = true
      · simp only [hx, ite_true]; have := ih cap; simp only [List.length_cons]; omega
      · simp only [hx, Bool.false_eq_true, ite_false]; have := ih (cap + 1); omega

end selectTake

/-- `List.take` only depends on the minimum of the count and the length. -/
theorem List.take_min_length (n : Nat) (l : List α) : List.take (min n l.length) l = List.take n l := by
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega : l.length ≤ n), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega)]

/-! ## Integer address arithmetic -/

theorem Int.add_lt_add_left_nat (a : Int) {m n : Nat} (h : m < n) : a + m < a + n := by
  have := Int.natCast_nonneg m
  omega

theorem Int.add_le_add_left_nat (a : Int) {m n : Nat} (h : m ≤ n) : a + m ≤ a + n := by
  have := Int.natCast_nonneg m
  omega

theorem Int.add_lt_add_right_nat {a b : Int} (n : Nat) (h : a < b) : a + n < b + n := by
  have := Int.natCast_nonneg n
  omega

theorem Int.natCast_lt {m n : Nat} (h : m < n) : (m : Int) < n := by exact_mod_cast h

theorem Int.natCast_le {m n : Nat} (h : m ≤ n) : (m : Int) ≤ n := by exact_mod_cast h

end CppStd.Algorithms.Part04
