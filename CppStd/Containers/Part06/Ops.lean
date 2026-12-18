import CppStd.Containers.Part06.Seq

/-!
# Insertion, erasure and merging in sorted sequences

The algorithms behind the member functions of [map], [multimap], [set] and
[multiset]: the Effects clauses of [associative.reqmts] (which the four classes
of this unit inherit) are the functions of this module, and their preservation
of the ordering invariant is proved here.
-/

namespace CppStd.Containers.Part06

/-! ### Positions of elements of `take` and `drop` -/

theorem mem_take_iff {α : Type} {l : List α} {i : Nat} {a : α} :
    a ∈ l.take i ↔ ∃ k, k < i ∧ l[k]? = some a := by
  induction l generalizing i with
  | nil => simp
  | cons e l ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons]
      constructor
      · intro hm
        cases List.mem_cons.mp hm with
        | inl h => exact ⟨0, Nat.zero_lt_succ i, h ▸ List.getElem?_cons_zero⟩
        | inr h =>
          obtain ⟨k, hk, hget⟩ := ih.mp h
          exact ⟨k + 1, Nat.succ_lt_succ hk, List.getElem?_cons_succ.trans hget⟩
      · intro hm
        obtain ⟨k, hk, hget⟩ := hm
        cases k with
        | zero =>
          rw [List.getElem?_cons_zero] at hget
          cases hget
          exact List.mem_cons_self
        | succ k =>
          rw [List.getElem?_cons_succ] at hget
          exact List.mem_cons_of_mem _ (ih.mpr ⟨k, Nat.lt_of_succ_lt_succ hk, hget⟩)

theorem mem_drop_iff {α : Type} {l : List α} {j : Nat} {a : α} :
    a ∈ l.drop j ↔ ∃ k, l[j + k]? = some a := by
  induction l generalizing j with
  | nil => simp
  | cons e l ih =>
    cases j with
    | zero =>
      rw [List.drop_zero]
      constructor
      · intro hm
        cases List.mem_cons.mp hm with
        | inl h => exact ⟨0, h ▸ List.getElem?_cons_zero⟩
        | inr h =>
          obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp h
          refine ⟨k + 1, ?_⟩
          show (e :: l)[0 + (k + 1)]? = some a
          rw [Nat.zero_add]
          exact List.getElem?_cons_succ.trans hget
      · intro hm
        obtain ⟨k, hget⟩ := hm
        cases k with
        | zero =>
          rw [Nat.zero_add, List.getElem?_cons_zero] at hget
          cases hget
          exact List.mem_cons_self
        | succ k =>
          rw [Nat.zero_add, List.getElem?_cons_succ] at hget
          exact List.mem_cons_of_mem _ (List.mem_iff_getElem?.mpr ⟨k, hget⟩)
    | succ j =>
      rw [List.drop_succ_cons]
      constructor
      · intro hm
        obtain ⟨k, hget⟩ := ih.mp hm
        refine ⟨k, ?_⟩
        have hj : j + 1 + k = j + k + 1 := by omega
        show (e :: l)[j + 1 + k]? = some a
        rw [hj, List.getElem?_cons_succ]
        exact hget
      · intro hm
        obtain ⟨k, hget⟩ := hm
        have hj : j + k + 1 = j + 1 + k := by omega
        rw [← hj, List.getElem?_cons_succ] at hget
        exact ih.mpr ⟨k, hget⟩

theorem take_subset {α : Type} {l : List α} {i j : Nat} (h : i ≤ j) :
    ∀ a ∈ l.take i, a ∈ l.take j := by
  intro a ha
  obtain ⟨k, hk, hget⟩ := mem_take_iff.mp ha
  exact mem_take_iff.mpr ⟨k, Nat.lt_of_lt_of_le hk h, hget⟩

/-! ### Insertion and erasure -/

/-- Insert `x` at position `i`. -/
def insertAt {α : Type} (x : α) (i : Nat) (l : List α) : List α :=
  l.take i ++ x :: l.drop i

/-- Erase the elements at positions `[i, j)`. -/
def eraseRange {α : Type} (i j : Nat) (l : List α) : List α :=
  l.take i ++ l.drop j

/-- Erase the element at position `i`. -/
def removeAt {α : Type} (i : Nat) (l : List α) : List α :=
  eraseRange i (i + 1) l

theorem insertAt_sorted {α : Type} {R : α → α → Prop} {l : List α} {x : α} {i : Nat}
    (h : l.Pairwise R) (h₁ : ∀ a ∈ l.take i, R a x) (h₂ : ∀ b ∈ l.drop i, R x b) :
    (insertAt x i l).Pairwise R := by
  unfold insertAt
  rw [List.pairwise_append]
  refine ⟨List.Pairwise.take h, List.Pairwise.cons h₂ (List.Pairwise.drop h), ?_⟩
  intro a ha b hb
  cases List.mem_cons.mp hb with
  | inl h =>
    subst h
    exact h₁ a ha
  | inr hmem => exact List.Pairwise.rel_of_mem_take_of_mem_drop h ha hmem

/-- Inserted element and positions: the element at `i` is `x`, earlier elements
keep their positions and later ones move one up. -/
theorem insertAt_getElem_self {α : Type} {x : α} {i : Nat} {l : List α}
    (hi : i ≤ l.length) : (insertAt x i l)[i]? = some x := by
  unfold insertAt
  have hl : (l.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left hi]
  have hle : (l.take i).length ≤ i := by rw [hl]; exact Nat.le_refl _
  rw [List.getElem?_append_right hle]
  show (x :: l.drop i)[i - (l.take i).length]? = some x
  rw [hl, Nat.sub_self]
  exact List.getElem?_cons_zero

/-- The elements after an inserted element are the old ones from `i` on. -/
theorem insertAt_drop {α : Type} (x : α) (i : Nat) (l : List α) (hi : i ≤ l.length) :
    (insertAt x i l).drop (i + 1) = l.drop i := by
  unfold insertAt
  have hl : (l.take i).length = i := by rw [List.length_take, Nat.min_eq_left hi]
  have hd : (l.take i).drop (i + 1) = [] :=
    List.drop_eq_nil_of_le (Nat.le_succ_of_le (List.length_take_le i l))
  rw [List.drop_append, hd, hl, Nat.add_sub_cancel_left]
  rfl

theorem insertAt_length {α : Type} (x : α) (i : Nat) (l : List α) (hi : i ≤ l.length) :
    (insertAt x i l).length = l.length + 1 := by
  unfold insertAt
  rw [List.length_append, List.length_cons, List.length_drop, List.length_take]
  have : min i l.length = i := Nat.min_eq_left hi
  omega

/-- Elements before the insertion point keep their positions. -/
theorem eraseRange_sorted {α : Type} {R : α → α → Prop} : ∀ (l : List α) (i j : Nat), i ≤ j →
    l.Pairwise R → (eraseRange i j l).Pairwise R := by
  intro l
  induction l with
  | nil => intro i j _ _; simp [eraseRange]
  | cons e l ih =>
    intro i j hij h
    cases i with
    | zero =>
      cases j with
      | zero => simpa [eraseRange] using h
      | succ j =>
        have hd : eraseRange 0 (j + 1) (e :: l) = l.drop j := by simp [eraseRange]
        rw [hd]
        exact List.Pairwise.drop (List.Pairwise.of_cons h)
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have he : eraseRange (i + 1) (j + 1) (e :: l) = e :: (l.take i ++ l.drop j) := by
          simp only [eraseRange, List.take_succ_cons, List.drop_succ_cons]
          rfl
        rw [he]
        refine List.Pairwise.cons ?_ (ih i j (Nat.le_of_succ_le_succ hij) (List.Pairwise.of_cons h))
        intro z hz
        cases List.mem_append.mp hz with
        | inl ht => exact List.rel_of_pairwise_cons h (List.mem_of_mem_take ht)
        | inr hd => exact List.rel_of_pairwise_cons h (List.mem_of_mem_drop hd)

theorem eraseRange_length {α : Type} (l : List α) (i j : Nat) (hij : i ≤ j) (hj : j ≤ l.length) :
    (eraseRange i j l).length = l.length - (j - i) := by
  unfold eraseRange
  rw [List.length_append, List.length_take, List.length_drop]
  have hi : i ≤ l.length := Nat.le_trans hij hj
  have hm : min i l.length = i := Nat.min_eq_left hi
  rw [hm]
  omega

theorem removeAt_length {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    (removeAt i l).length = l.length - 1 := by
  unfold removeAt
  rw [eraseRange_length l i (i + 1) (Nat.le_succ i) (Nat.succ_le_of_lt hi)]
  omega

/-- The erased range is gone: an element of the result is either before `i` or
from `j` on. -/
theorem mem_eraseRange_iff {α : Type} {l : List α} {i j : Nat} {a : α} :
    a ∈ eraseRange i j l ↔ a ∈ l.take i ∨ a ∈ l.drop j := by
  unfold eraseRange; exact List.mem_append

/-! ### Unique-key insertion -/

/-- `a_uniq.insert(t)` / `a_uniq.emplace(args)` ([associative.reqmts]): insert
`x` if no element with a key equivalent to `x` is present. Returns the new
sequence, the position of the element with the equivalent key, and whether the
insertion took place. -/
def insertUniq {α : Type} (c : Compare α) (x : α) (l : List α) : List α × Nat × Bool :=
  if (((keyProbe c x).find l)) < l.length then (l, (((keyProbe c x).find l)), false)
  else (insertAt x ((((keyProbe c x).lowerBound l))) l, (((keyProbe c x).lowerBound l)), true)

theorem insertUniq_of_found {α : Type} {c : Compare α} {x : α} {l : List α}
    (h : (((keyProbe c x).find l)) < l.length) :
    insertUniq c x l = (l, (((keyProbe c x).find l)), false) := by
  unfold insertUniq
  rw [ite_eq_left h]

theorem insertUniq_of_notFound {α : Type} {c : Compare α} {x : α} {l : List α}
    (h : ¬ (((keyProbe c x).find l)) < l.length) :
    insertUniq c x l =
      (insertAt x ((((keyProbe c x).lowerBound l))) l, (((keyProbe c x).lowerBound l)), true) := by
  unfold insertUniq
  rw [ite_eq_right h]

/-- Inserting into a strictly increasing sequence keeps it strictly increasing. -/
theorem insertUniq_sorted {α : Type} {c : Compare α} {x : α} {l : List α}
    (h : StrictSorted c l) : StrictSorted c (insertUniq c x l).1 := by
  unfold insertUniq
  by_cases hf : (keyProbe c x).find l < l.length
  · rw [ite_eq_left hf]
    exact h
  · rw [ite_eq_right hf]
    -- no element is equivalent to x, so the lower and upper bounds coincide
    have hc : (keyProbe c x).count l = 0 :=
      Nat.eq_zero_of_not_pos
        (fun hpos => hf (((keyProbe c x).find_lt_length_iff (StrictSorted.nondec h)).mpr hpos))
    have hub : (keyProbe c x).upperBound l = (keyProbe c x).lowerBound l := by
      have h1 := (keyProbe c x).lowerBound_le_upperBound l
      have h2 : (keyProbe c x).upperBound l ≤ (keyProbe c x).lowerBound l :=
        Nat.sub_eq_zero_iff_le.mp hc
      omega
    show StrictSorted c (insertAt x ((keyProbe c x).lowerBound l) l)
    refine insertAt_sorted h ?_ ?_
    · intro a ha
      obtain ⟨k, hk, hget⟩ := mem_take_iff.mp ha
      exact (keyProbe c x).lt_lowerBound l k a hget hk
    · intro b hb
      obtain ⟨k, hget⟩ := mem_drop_iff.mp hb
      show (keyProbe c x).greater b = true
      have hge : (keyProbe c x).upperBound l ≤ (keyProbe c x).lowerBound l + k := by
        rw [← hub]; exact Nat.le_add_right _ _
      exact (keyProbe c x).upperBound_le (StrictSorted.nondec h) _ b hget hge

/-- When the insertion took place, the returned position holds the new element. -/
theorem insertUniq_getElem {α : Type} {c : Compare α} {x : α} {l : List α}
    (h : ¬ (((keyProbe c x).find l)) < l.length) :
    ((insertUniq c x l).1)[(insertUniq c x l).2.1]? = some x := by
  rw [insertUniq_of_notFound h]
  exact insertAt_getElem_self ((keyProbe c x).lowerBound_le_length l)

/-- When no insertion took place, the sequence is unchanged and the returned
position holds an element equivalent to `x`. -/
theorem insertUniq_notInserted {α : Type} {c : Compare α} {x : α} {l : List α}
    (hs : StrictSorted c l) (h : (keyProbe c x).find l < l.length) {e : α}
    (he : l[(keyProbe c x).find l]? = some e) :
    insertUniq c x l = (l, (keyProbe c x).find l, false) ∧ c.Equiv e x :=
  ⟨insertUniq_of_found h, (keyProbe c x).find_equiv (StrictSorted.nondec hs) h he⟩

/-- The `inserted` flag of `insertUniq` is `true` exactly when no element
equivalent to `x` is present. -/
theorem insertUniq_inserted_iff {α : Type} {c : Compare α} {x : α} {l : List α} :
    (insertUniq c x l).2.2 = true ↔ ¬ ((keyProbe c x).find l) < l.length := by
  by_cases hf : ((keyProbe c x).find l) < l.length
  · rw [insertUniq_of_found hf]; simp [hf]
  · rw [insertUniq_of_notFound hf]; simp [hf]

/-- The size grows by one exactly when the insertion took place. -/
theorem insertUniq_length {α : Type} {c : Compare α} {x : α} {l : List α} :
    (insertUniq c x l).1.length = l.length + (if (insertUniq c x l).2.2 then 1 else 0) := by
  by_cases hf : (((keyProbe c x).find l)) < l.length
  · rw [insertUniq_of_found hf]; simp
  · rw [insertUniq_of_notFound hf, insertAt_length _ _ _ ((keyProbe c x).lowerBound_le_length l)]
    simp

/-! ### Equivalent-key insertion -/

/-- `a_eq.insert(t)` / `a_eq.emplace(args)`: inserts `x` at the end of the range
of elements equivalent to `x` ([associative.reqmts]). Returns the new sequence
and the position of the new element. -/
def insertMulti {α : Type} (c : Compare α) (x : α) (l : List α) : List α × Nat :=
  (insertAt x ((((keyProbe c x).upperBound l))) l, (((keyProbe c x).upperBound l)))

theorem insertMulti_sorted {α : Type} {c : Compare α} {x : α} {l : List α}
    (h : NonDec c l) : NonDec c (insertMulti c x l).1 := by
  show NonDec c (insertAt x ((keyProbe c x).upperBound l) l)
  refine insertAt_sorted h ?_ ?_
  · intro a ha
    obtain ⟨k, hk, hget⟩ := mem_take_iff.mp ha
    exact (keyProbe c x).lt_upperBound l k a hget hk
  · intro b hb
    obtain ⟨k, hget⟩ := mem_drop_iff.mp hb
    exact Probe.not_both' (keyProbe c x) _
      ((keyProbe c x).upperBound_le h _ b hget (Nat.le_add_right _ _))

/-- Every element after the inserted one is greater than `x`: the insertion is
at the end of the range of equivalent elements. -/
theorem insertMulti_last {α : Type} {c : Compare α} {x : α} {l : List α}
    (h : NonDec c l) :
    ∀ b ∈ (insertMulti c x l).1.drop ((insertMulti c x l).2 + 1), c.lt x b = true := by
  show ∀ b ∈ (insertAt x ((keyProbe c x).upperBound l) l).drop ((keyProbe c x).upperBound l + 1),
    c.lt x b = true
  intro b hb
  rw [insertAt_drop x _ l ((keyProbe c x).upperBound_le_length l)] at hb
  obtain ⟨k, hget⟩ := mem_drop_iff.mp hb
  exact (keyProbe c x).upperBound_le h _ b hget (Nat.le_add_right _ _)

theorem insertMulti_length {α : Type} {c : Compare α} {x : α} {l : List α} :
    (insertMulti c x l).1.length = l.length + 1 :=
  insertAt_length _ _ _ ((keyProbe c x).upperBound_le_length l)

theorem insertMulti_getElem {α : Type} {c : Compare α} {x : α} {l : List α} :
    ((insertMulti c x l).1)[(insertMulti c x l).2]? = some x :=
  insertAt_getElem_self ((keyProbe c x).upperBound_le_length l)

/-- The position chosen by a hint `i` ([associative.reqmts] `a.insert(p, t)`:
"as close as possible to the position just prior to `p`"): the valid insertion
position nearest to the hint. -/
def nearHint {α : Type} (c : Compare α) (x : α) (i : Nat) (l : List α) : Nat :=
  min (max i (((keyProbe c x).lowerBound l))) (((keyProbe c x).upperBound l))

theorem nearHint_bounds {α : Type} {c : Compare α} {x : α} {i : Nat} {l : List α} :
    (((keyProbe c x).lowerBound l)) ≤ nearHint c x i l ∧
      nearHint c x i l ≤ (((keyProbe c x).upperBound l)) := by
  unfold nearHint
  exact ⟨Nat.le_min.mpr ⟨Nat.le_max_right _ _, (keyProbe c x).lowerBound_le_upperBound l⟩,
    Nat.min_le_right _ _⟩

/-- `a_eq.insert(p, t)` / `a.emplace_hint(p, args)`. -/
def insertMultiHint {α : Type} (c : Compare α) (x : α) (i : Nat) (l : List α) : List α × Nat :=
  (insertAt x (nearHint c x i l) l, nearHint c x i l)

theorem insertMultiHint_sorted {α : Type} {c : Compare α} {x : α} {i : Nat} {l : List α}
    (h : NonDec c l) : NonDec c (insertMultiHint c x i l).1 := by
  obtain ⟨hlb, hub⟩ := nearHint_bounds (c := c) (x := x) (i := i) (l := l)
  show NonDec c (insertAt x (nearHint c x i l) l)
  refine insertAt_sorted h ?_ ?_
  · intro a ha
    obtain ⟨k, hk, hget⟩ := (mem_take_iff (l := l) (i := nearHint c x i l)).mp ha
    exact (keyProbe c x).lt_upperBound l k a hget (Nat.lt_of_lt_of_le hk hub)
  · intro b hb
    obtain ⟨k, hget⟩ := (mem_drop_iff (l := l) (j := nearHint c x i l)).mp hb
    exact (keyProbe c x).lowerBound_le h _ b hget (Nat.le_trans hlb (Nat.le_add_right _ _))

/-- The hinted insertion point lies in the range of valid positions. -/
theorem insertMultiHint_pos {α : Type} {c : Compare α} {x : α} {i : Nat} {l : List α} :
    (insertMultiHint c x i l).2 = nearHint c x i l := rfl

/-- A hint right at the insertion point gives the unhinted position. -/
theorem nearHint_eq_upperBound {α : Type} {c : Compare α} {x : α} {l : List α} :
    nearHint c x ((((keyProbe c x).upperBound l))) l = (((keyProbe c x).upperBound l)) := by
  unfold nearHint
  rw [Nat.max_eq_left ((keyProbe c x).lowerBound_le_upperBound l)]
  exact Nat.min_eq_right (Nat.le_refl _)

/-! ### Erasure -/

/-- `a.erase(k)` / `a_tran.erase(kx)`: erases all elements equivalent to the
probe and returns their number. -/
def eraseKey {α : Type} {c : Compare α} (p : Probe c) (l : List α) : List α × Nat :=
  (eraseRange (p.lowerBound l) (p.upperBound l) l, p.count l)

theorem eraseKey_sorted {α : Type} {c : Compare α} {R : α → α → Prop} {p : Probe c} {l : List α}
    (h : l.Pairwise R) : (eraseKey p l).1.Pairwise R :=
  eraseRange_sorted l _ _ (p.lowerBound_le_upperBound l) h

theorem eraseKey_length {α : Type} {c : Compare α} {p : Probe c} {l : List α} :
    (eraseKey p l).1.length = l.length - p.count l := by
  unfold eraseKey
  rw [eraseRange_length l _ _ (p.lowerBound_le_upperBound l) (p.upperBound_le_length l)]
  rfl

/-- After `erase(k)` exactly the elements not equivalent to the probe remain. -/
theorem eraseKey_mem_iff {α : Type} {c : Compare α} {p : Probe c} {l : List α} {a : α}
    (h : NonDec c l) :
    a ∈ (eraseKey p l).1 ↔ a ∈ l ∧ ¬ (p.less a = false ∧ p.greater a = false) := by
  constructor
  · intro hm
    simp only [eraseKey] at hm
    rw [mem_eraseRange_iff] at hm
    cases hm with
    | inl ht =>
      obtain ⟨k, hk, hget⟩ := mem_take_iff.mp ht
      refine ⟨List.mem_iff_getElem?.mpr ⟨k, hget⟩, fun heq => ?_⟩
      rw [p.lt_lowerBound l k a hget hk] at heq
      exact absurd heq.1 (by simp)
    | inr hd =>
      obtain ⟨k, hget⟩ := mem_drop_iff.mp hd
      have hgt := p.upperBound_le h _ a hget (Nat.le_add_right _ _)
      refine ⟨List.mem_iff_getElem?.mpr ⟨p.upperBound l + k, hget⟩, fun heq => ?_⟩
      rw [hgt] at heq
      exact absurd heq.2 (by simp)
  · intro hm
    obtain ⟨hmem, hne⟩ := hm
    obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hmem
    simp only [eraseKey]
    rw [mem_eraseRange_iff]
    by_cases hlt : k < p.lowerBound l
    · exact Or.inl (mem_take_iff.mpr ⟨k, hlt, hget⟩)
    · have hge : p.lowerBound l ≤ k := by omega
      by_cases hlt : k < p.upperBound l
      · -- before the upper bound and not less: not greater, so equivalent
        have hng : p.greater a = false := p.lt_upperBound l k a hget hlt
        have hnl : p.less a = false := p.lowerBound_le h _ a hget hge
        exact (hne ⟨hnl, hng⟩).elim
      · -- at or after the upper bound
        have hle : p.upperBound l ≤ k := Nat.le_of_not_lt hlt
        obtain ⟨j, hj⟩ : ∃ j, k = p.upperBound l + j := ⟨k - p.upperBound l, by omega⟩
        rw [hj] at hget
        exact Or.inr (mem_drop_iff.mpr ⟨j, hget⟩)

/-- `a.erase(q)`: erases the element at position `i` and returns the position of
the element that followed it (which is `i` itself after the erase, or `end()`). -/
def eraseAt {α : Type} (i : Nat) (l : List α) : List α × Nat :=
  (removeAt i l, i)

theorem eraseAt_sorted {α : Type} {R : α → α → Prop} {l : List α} {i : Nat}
    (h : l.Pairwise R) : (eraseAt i l).1.Pairwise R :=
  eraseRange_sorted l i (i + 1) (Nat.le_succ i) h

theorem eraseAt_length {α : Type} {l : List α} {i : Nat} (hi : i < l.length) :
    (eraseAt i l).1.length = l.length - 1 := removeAt_length l i hi

/-- The returned iterator points to the element that followed the erased one. -/
theorem eraseAt_next {α : Type} {l : List α} {i : Nat} (hi : i < l.length) {e : α}
    (he : l[i + 1]? = some e) : (eraseAt i l).1[i]? = some e := by
  unfold eraseAt removeAt eraseRange
  have hl : (l.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hle : (l.take i).length ≤ i := by rw [hl]; exact Nat.le_refl i
  rw [List.getElem?_append_right hle, hl, Nat.sub_self]
  rw [List.getElem?_drop]
  exact he

/-- If no element followed, the returned iterator is `end()`. -/
theorem eraseAt_end {α : Type} {l : List α} {i : Nat} (hi : i = l.length - 1)
    (hpos : i < l.length) : (eraseAt i l).2 = (eraseAt i l).1.length := by
  unfold eraseAt
  rw [removeAt_length l i hpos, hi]

/-- `a.erase(q1, q2)`: erases the elements at positions `[i, j)`. -/
def eraseRangeM {α : Type} (i j : Nat) (l : List α) : List α × Nat :=
  (eraseRange i j l, i)

theorem eraseRangeM_sorted {α : Type} {R : α → α → Prop} {l : List α} {i j : Nat}
    (hij : i ≤ j) (h : l.Pairwise R) : (eraseRangeM i j l).1.Pairwise R :=
  eraseRange_sorted l i j hij h

/-! ### Erasure by predicate -/

/-- `std::erase_if(c, pred)` ([map.erasure], [multimap.erasure], [set.erasure],
[multiset.erasure]): erases every element satisfying `pred` and returns the
number of erased elements. Returns the new sequence and that number. -/
def eraseIf {α : Type} (pred : α → Bool) (l : List α) : List α × Nat :=
  (l.filter fun e => !pred e, (l.filter pred).length)

theorem eraseIf_sorted {α : Type} {R : α → α → Prop} {pred : α → Bool} {l : List α}
    (h : l.Pairwise R) : (eraseIf pred l).1.Pairwise R :=
  List.Pairwise.filter _ h

theorem eraseIf_mem_iff {α : Type} {pred : α → Bool} {l : List α} {a : α} :
    a ∈ (eraseIf pred l).1 ↔ a ∈ l ∧ pred a = false := by
  simp [eraseIf]

theorem filter_length {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter fun e => !p e).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases hp : p e with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])]
      simp only [List.length_cons]
      omega
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp])]
      simp only [List.length_cons]
      omega

/-- The returned number is the number of elements that satisfied `pred`, which
is `original_size - c.size()` afterwards. -/
theorem eraseIf_length {α : Type} {pred : α → Bool} {l : List α} :
    (eraseIf pred l).1.length + (eraseIf pred l).2 = l.length := by
  show (l.filter fun e => !pred e).length + (l.filter pred).length = l.length
  rw [Nat.add_comm]
  exact filter_length pred l

/-- The returned number is `original_size - c.size()`, as the code block of
[map.erasure]/1 computes. -/
theorem eraseIf_returned {α : Type} {pred : α → Bool} {l : List α} :
    (eraseIf pred l).2 = l.length - (eraseIf pred l).1.length := by
  have := eraseIf_length (pred := pred) (l := l)
  omega

/-! ### Extraction and node handles -/

/-- `a.extract(q)`: removes the element at position `i` and returns it. -/
def extractAt {α : Type} (i : Nat) (l : List α) : Option α × List α :=
  match l[i]? with
  | some e => (some e, removeAt i l)
  | none => (none, l)

theorem extractAt_sorted {α : Type} {R : α → α → Prop} {l : List α} {i : Nat}
    (h : l.Pairwise R) : (extractAt i l).2.Pairwise R := by
  unfold extractAt
  split
  · exact eraseRange_sorted l i (i + 1) (Nat.le_succ i) h
  · exact h

theorem extractAt_length {α : Type} {l : List α} {i : Nat} (hi : i < l.length) :
    (extractAt i l).2.length = l.length - 1 := by
  unfold extractAt
  cases hl : l[i]? with
  | some e => exact removeAt_length l i hi
  | none => exact absurd (List.getElem?_eq_none_iff.mp hl) (by omega)

/-- `a.extract(k)` / `a_tran.extract(kx)`: removes the first element equivalent
to the probe. -/
def extractKey {α : Type} {c : Compare α} (p : Probe c) (l : List α) : Option α × List α :=
  if p.find l < l.length then extractAt (p.find l) l else (none, l)

theorem extractKey_sorted {α : Type} {c : Compare α} {R : α → α → Prop} {p : Probe c} {l : List α}
    (h : l.Pairwise R) : (extractKey p l).2.Pairwise R := by
  unfold extractKey
  split
  · exact extractAt_sorted h
  · exact h

/-- A non-empty result owns an element of the sequence equivalent to the probe. -/
theorem extractKey_some {α : Type} {c : Compare α} {p : Probe c} {l : List α} {e : α}
    (h : NonDec c l) (hres : (extractKey p l).1 = some e) :
    e ∈ l ∧ p.less e = false ∧ p.greater e = false := by
  unfold extractKey at hres
  by_cases hf : p.find l < l.length
  · rw [ite_eq_left hf] at hres
    have he : l[p.find l]? = some e := by
      unfold extractAt at hres
      split at hres
      · rename_i e' he'
        simp only [] at hres
        cases Option.some.inj hres
        exact he'
      · exact absurd hres (by simp)
    have hmem : e ∈ l := List.mem_iff_getElem?.mpr ⟨p.find l, he⟩
    exact ⟨hmem, (p.find_equiv h hf he).1, (p.find_equiv h hf he).2⟩
  · rw [ite_eq_right hf] at hres; exact absurd hres (by simp)

theorem extractKey_length {α : Type} {c : Compare α} {p : Probe c} {l : List α} :
    ∃ n, (extractKey p l).2.length = l.length - n ∧ (n = 0 ∨ n = 1) := by
  unfold extractKey
  split
  · rename_i hf
    exact ⟨1, extractAt_length (i := p.find l) (l := l) hf, Or.inr rfl⟩
  · exact ⟨0, rfl, Or.inl rfl⟩

/-- `insert_return_type<iterator, node_type>`: the result of `a_uniq.insert(nh)`. -/
structure InsertReturn (α : Type) where
  /-- `position`: points to the inserted element, the equivalent element, or `end()`. -/
  position : Nat
  /-- `inserted` -/
  inserted : Bool
  /-- `node`: empty if the insertion took place, otherwise holds the element. -/
  node : Option α
  deriving Repr

/-- `a_uniq.insert(nh)`: inserts the element owned by the node handle unless an
equivalent key is present ([associative.reqmts]). -/
def insertNodeUniq {α : Type} (c : Compare α) (nh : Option α) (l : List α) :
    List α × InsertReturn α :=
  match nh with
  | none => (l, ⟨l.length, false, none⟩)
  | some x =>
    if (insertUniq c x l).2.2 then ((insertUniq c x l).1, ⟨(insertUniq c x l).2.1, true, none⟩)
    else (l, ⟨(insertUniq c x l).2.1, false, some x⟩)

theorem insertNodeUniq_sorted {α : Type} {c : Compare α} {nh : Option α} {l : List α}
    (h : StrictSorted c l) : StrictSorted c (insertNodeUniq c nh l).1 := by
  cases nh with
  | none => exact h
  | some x =>
    simp only [insertNodeUniq]
    by_cases hf : (keyProbe c x).find l < l.length
    · rw [insertUniq_of_found hf, ite_eq_right (by simp)]
      exact h
    · have hs := insertUniq_sorted (x := x) h
      rw [insertUniq_of_notFound hf] at hs ⊢
      exact hs

/-- Inserting a node handle that holds `x` has the same effect on the
sequence as `insertUniq`. -/
theorem insertNodeUniq_some_fst {α : Type} {c : Compare α} {x : α} {l : List α} :
    (insertNodeUniq c (some x) l).1 = (insertUniq c x l).1 := by
  unfold insertNodeUniq
  split
  · rename_i heq
    exact absurd heq (by simp)
  · rename_i x' heq
    cases heq
    by_cases hb : (insertUniq c x l).2.2 = true
    · rw [ite_eq_left hb]
    · have hf : ((keyProbe c x).find l) < l.length := by
        by_cases hlt : ((keyProbe c x).find l) < l.length
        · exact hlt
        · exact absurd ((insertUniq_inserted_iff).mpr hlt) hb
      rw [ite_eq_right hb, insertUniq_of_found hf]

/-- The `insert_return_type` of `a_uniq.insert(nh)` when an equivalent key is
present: not inserted, the position points to that element, the node is kept. -/
theorem insertNodeUniq_notInserted {α : Type} {c : Compare α} {x : α} {l : List α}
    (h : (keyProbe c x).find l < l.length) :
    insertNodeUniq c (some x) l = (l, ⟨(keyProbe c x).find l, false, some x⟩) := by
  simp only [insertNodeUniq]
  rw [insertUniq_of_found h, ite_eq_right (by simp)]

/-- The `insert_return_type` of `a_uniq.insert(nh)` when no equivalent key is
present: inserted, the position points to the new element, the node is empty. -/
theorem insertNodeUniq_inserted {α : Type} {c : Compare α} {x : α} {l : List α}
    (h : ¬ (keyProbe c x).find l < l.length) :
    insertNodeUniq c (some x) l =
      (insertAt x ((keyProbe c x).lowerBound l) l, ⟨(keyProbe c x).lowerBound l, true, none⟩) := by
  simp only [insertNodeUniq]
  rw [insertUniq_of_notFound h, ite_eq_left rfl]

/-- An empty node handle has no effect: the position is `end()`. -/
theorem insertNodeUniq_empty {α : Type} {c : Compare α} {l : List α} :
    insertNodeUniq c none l = (l, ⟨l.length, false, none⟩) := rfl

/-- `a_eq.insert(nh)`: always inserts the element owned by the node handle at
the end of the equivalent range and leaves the handle empty. -/
def insertNodeMulti {α : Type} (c : Compare α) (nh : Option α) (l : List α) :
    List α × Nat × Option α :=
  match nh with
  | none => (l, l.length, none)
  | some x => ((insertMulti c x l).1, (insertMulti c x l).2, none)

theorem insertNodeMulti_sorted {α : Type} {c : Compare α} {nh : Option α} {l : List α}
    (h : NonDec c l) : NonDec c (insertNodeMulti c nh l).1 := by
  cases nh with
  | none => exact h
  | some x => exact insertMulti_sorted (x := x) h

/-! ### Merge -/

/-- The insertion strategy of a merge: insert `x` and report whether it was
inserted. -/
abbrev UniqueInsert {α : Type} (c : Compare α) (x : α) (l : List α) : List α × Bool :=
  ((insertUniq c x l).1, (insertUniq c x l).2.2)

/-- Insertion strategy of a container with equivalent keys: always inserts. -/
abbrev MultiInsert {α : Type} (c : Compare α) (x : α) (l : List α) : List α × Bool :=
  ((insertMulti c x l).1, true)

/-- One step of `a.merge(a2)`: insert `x` into the target; if the target cannot
take it, `x` stays in the source. -/
def mergeStep {α : Type} (ins : α → List α → List α × Bool) (acc : List α × List α) (x : α) :
    List α × List α :=
  let (l, left) := acc
  let (l', ok) := ins x l
  if ok then (l', left) else (l', left ++ [x])

/-- `a.merge(a2)` ([associative.reqmts]): moves each element of the source into
`l` (in source order) that can be inserted; the rest stay in the source.
Returns the new target and the remaining source. -/
def merge {α : Type} (ins : α → List α → List α × Bool) (l src : List α) : List α × List α :=
  src.foldl (mergeStep ins) (l, [])

theorem mergeStep_sorted {α : Type} {R : α → α → Prop} {ins : α → List α → List α × Bool}
    {acc : List α × List α} {x : α} (hins : ∀ y l, l.Pairwise R → (ins y l).1.Pairwise R)
    (h : acc.1.Pairwise R) : (mergeStep ins acc x).1.Pairwise R := by
  obtain ⟨l, left⟩ := acc
  simp only [mergeStep]
  split
  · exact hins x l h
  · exact hins x l h

/-- `merge` preserves the invariant of the target, whatever is left in the source. -/
theorem merge_sorted {α : Type} {R : α → α → Prop} {ins : α → List α → List α × Bool}
    {l src : List α} (hins : ∀ y l, l.Pairwise R → (ins y l).1.Pairwise R)
    (hs : l.Pairwise R) : (merge ins l src).1.Pairwise R := by
  unfold merge
  have gen : ∀ (src : List α) (acc : List α × List α), acc.1.Pairwise R →
      (src.foldl (mergeStep ins) acc).1.Pairwise R := by
    intro src
    induction src with
    | nil => intro acc h; exact h
    | cons x src ih =>
        intro acc h
        rw [List.foldl_cons]
        exact ih _ (mergeStep_sorted hins h)
  exact gen src (l, []) hs

/-- Nothing stays in the source when the insertion strategy always succeeds. -/
theorem merge_all_moved {α : Type} {ins : α → List α → List α × Bool}
    (hall : ∀ x l, (ins x l).2 = true) (l src : List α) : (merge ins l src).2 = [] := by
  unfold merge
  have gen : ∀ (src : List α) (acc : List α × List α),
      (src.foldl (mergeStep ins) acc).2 = acc.2 := by
    intro src
    induction src with
    | nil => intro acc; rfl
    | cons x src ih =>
        intro acc
        obtain ⟨l, left⟩ := acc
        rw [List.foldl_cons]
        have hs : (mergeStep ins (l, left) x).2 = left := by
          simp only [mergeStep, hall x l]
          split
          · rfl
          · rename_i hne
            exact absurd trivial hne
        show (src.foldl (mergeStep ins) (mergeStep ins (l, left) x)).2 = left
        rw [ih (mergeStep ins (l, left) x)]
        exact hs
  exact gen src (l, [])

/-- Merging a container with equivalent keys into itself moves every element. -/
theorem mergeMulti_all_moved {α : Type} {c : Compare α} (l src : List α) :
    (merge (MultiInsert c) l src).2 = [] :=
  merge_all_moved (fun _ _ => rfl) l src

/-- Merging into a container with unique keys keeps its invariant. -/
theorem mergeUniq_sorted {α : Type} {c : Compare α} {l src : List α}
    (hs : StrictSorted c l) : StrictSorted c (merge (UniqueInsert c) l src).1 :=
  merge_sorted (fun _ _ hl => insertUniq_sorted (c := c) hl) hs

/-- Merging into a container with equivalent keys keeps its invariant. -/
theorem mergeMulti_sorted {α : Type} {c : Compare α} {l src : List α}
    (hs : NonDec c l) : NonDec c (merge (MultiInsert c) l src).1 :=
  merge_sorted (fun y _ hl => insertMulti_sorted (c := c) (x := y) hl) hs

end CppStd.Containers.Part06
