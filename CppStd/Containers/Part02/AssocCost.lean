import CppStd.Core
import CppStd.Containers.Part02.Order
import CppStd.Containers.Part02.ListLemmas
import CppStd.Containers.Part02.Assoc
import CppStd.Containers.Part02.AssocOps

/-!
# Complexity bounds as cost measures ([associative.reqmts.general])

The complexity column of the summary table is not only recorded as data
(`Complexity`, `complexityOf` in `CppStd.Containers.Part02.AssocOps`): the bounds
are proved here for the model, with the cost of an operation measured by the
number of calls to the comparison object (the `log` terms of the table) and
the number of elements destroyed (the `N` and `count(k)` terms). Element
storage is abstract in the model (a sequence), so moving elements is not
counted.

Binary search over the element sequence of an ordered container locates a
partition point with at most `log2(size) + 1` comparisons
(`bsearch_spec`, `bsearch_cost`); `lower_bound`, `upper_bound`, `find`,
`count`, `erase(k)` and the hinted and unhinted insertions are then computed
through it and their costs bounded by the draft's terms up to constant
additive terms (`logBound`).
-/

namespace CppStd.Containers.Part02

open List firstIdx

variable {V κ : Type}

/-! ### Binary search on a partitioned sequence -/

/-- The postcondition of a binary search for the first element of `[lo, hi)`
that does not satisfy `p`: the result `res` lies in `[lo, hi]`, all elements of
`[lo, res)` satisfy `p` and no element of `[res, hi)` does. For a sequence
partitioned with respect to `p` ([alg.sorting]) this determines `res`
uniquely (`SearchResult.eq_firstIdx`). -/
structure SearchResult (p : V → Bool) (l : List V) (lo hi res : Nat) : Prop where
  /-- The result is not before the beginning of the range. -/
  lo_le : lo ≤ res
  /-- The result is not after the end of the range. -/
  res_le : res ≤ hi
  /-- Elements before the result satisfy `p`. -/
  before : ∀ j v, lo ≤ j → j < res → l[j]? = some v → p v = true
  /-- Elements from the result on do not satisfy `p`. -/
  after : ∀ j v, res ≤ j → j < hi → l[j]? = some v → p v = false

/-- Every position of a list before its length holds an element. -/
theorem getElem?_of_lt_length (l : List V) (j : Nat) (h : j < l.length) : ∃ v, l[j]? = some v := by
  match hj : l[j]? with
  | some v => exact ⟨v, rfl⟩
  | none => rw [List.getElem?_eq_none_iff] at hj; omega

/-- The result of a binary search on the whole sequence is the position of the
first element not satisfying `p`, i.e. `firstIdx (fun v => !p v)`. -/
theorem SearchResult.eq_firstIdx {p : V → Bool} {l : List V} {res : Nat}
    (h : SearchResult p l 0 l.length res) : res = firstIdx (fun v => !p v) l := by
  have hf_le : firstIdx (fun v => !p v) l ≤ l.length := firstIdx.le_length _ _
  rcases Nat.lt_or_ge res l.length with hres | hres
  · obtain ⟨v, hv⟩ := getElem?_of_lt_length l res hres
    have hp' : p v = false := h.after res v (Nat.le_refl res) (by omega) hv
    have h1 : firstIdx (fun v => !p v) l ≤ res :=
      firstIdx.of_some (fun v => !p v) l res v hv (by rw [hp']; simp)
    have h2 : ¬ (firstIdx (fun v => !p v) l < res) := by
      intro hlt
      obtain ⟨w, hw, hwf⟩ := firstIdx.found' (fun v => !p v) l (by omega)
      have htrue := h.before _ w (Nat.zero_le _) hlt hw
      rw [htrue] at hwf
      simp at hwf
    exact Nat.le_antisymm (Nat.le_of_not_lt h2) h1
  · have h2 : ¬ (firstIdx (fun v => !p v) l < l.length) := by
      intro hlt
      obtain ⟨w, hw, hwf⟩ := firstIdx.found' (fun v => !p v) l hlt
      have htrue := h.before _ w (Nat.zero_le _) (by omega) hw
      rw [htrue] at hwf
      simp at hwf
    have heq : firstIdx (fun v => !p v) l = l.length := Nat.le_antisymm hf_le (Nat.le_of_not_lt h2)
    rw [heq]
    exact Nat.le_antisymm h.res_le hres

/-- Binary search for the first position of `[lo, hi)` whose element does not
satisfy `p`, assuming `p` holds on a prefix of the range. `fuel` bounds the
number of comparisons; the result pairs the position with the number of
comparisons performed. -/
def bsearch (p : V → Bool) (l : List V) : Nat → Nat → Nat → Nat × Nat
  | lo, _hi, 0 => (lo, 0)
  | lo, hi, fuel + 1 =>
      if lo < hi then
        if (l[lo + (hi - lo) / 2]?.map p).getD false then
          ((bsearch p l (lo + (hi - lo) / 2 + 1) hi fuel).1, (bsearch p l (lo + (hi - lo) / 2 + 1) hi fuel).2 + 1)
        else
          ((bsearch p l lo (lo + (hi - lo) / 2) fuel).1, (bsearch p l lo (lo + (hi - lo) / 2) fuel).2 + 1)
      else (lo, 0)

/-- The fuel needed to search a sequence of `n` elements: `n < 2 ^ fuel`. -/
def searchFuel (n : Nat) : Nat := Nat.log2 n + 1

theorem lt_pow_searchFuel (n : Nat) : n < 2 ^ searchFuel n := by
  cases n with
  | zero => simp [searchFuel]
  | succ n =>
      rw [searchFuel]
      exact (Nat.log2_lt (n := n + 1) (k := (n + 1).log2 + 1) (by simp)).mp (Nat.lt_succ_self _)

/-- Binary search is correct and performs at most `fuel` comparisons when the
sequence is partitioned with respect to `p`, the range lies within the
sequence and the range is shorter than `2 ^ fuel`. -/
theorem bsearch_spec (p : V → Bool) (l : List V) (hpart : IsPartitioned p l) :
    ∀ fuel lo hi, lo ≤ hi → hi ≤ l.length → hi - lo < 2 ^ fuel →
      (bsearch p l lo hi fuel).2 ≤ fuel ∧ SearchResult p l lo hi (bsearch p l lo hi fuel).1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hlo hhi hlt
      have heq : lo = hi := by omega
      subst heq
      have hb : bsearch p l lo lo 0 = (lo, 0) := by rw [bsearch]
      rw [hb]
      exact ⟨Nat.le_refl 0, ⟨Nat.le_refl lo, Nat.le_refl lo, fun j v _ hj _ => absurd hj (by omega),
        fun j v hj _ _ => absurd hj (by omega)⟩⟩
  | succ fuel ih =>
      intro lo hi hlo hhi hlt
      rw [bsearch]
      rcases Nat.lt_or_eq_of_le hlo with hlt' | heq
      · rw [if_pos hlt']
        obtain ⟨m, hm⟩ := getElem?_of_lt_length l (lo + (hi - lo) / 2) (by omega)
        have hpm : (l[lo + (hi - lo) / 2]?.map p).getD false = p m := by rw [hm]; rfl
        rw [hpm]
        cases hp : p m with
        | true =>
            rw [if_pos rfl]
            obtain ⟨hc, h1, h2, hb, ha⟩ :=
              ih (lo + (hi - lo) / 2 + 1) hi (by omega) hhi (by rw [Nat.pow_succ] at hlt; omega)
            refine ⟨by omega, ⟨by omega, h2, ?_, fun j v hj hv => ha j v hj hv⟩⟩
            intro j v hjlo hj hv
            rcases Nat.lt_trichotomy j (lo + (hi - lo) / 2) with hjm | hjm | hjm
            · exact hpart j _ hjm m hm hp v hv
            · subst hjm
              rw [hm] at hv
              cases hv
              exact hp
            · exact hb j v (by omega) (by omega) hv
        | false =>
            rw [if_neg (by simp)]
            obtain ⟨hc, h1, h2, hb, ha⟩ :=
              ih lo (lo + (hi - lo) / 2) (by omega) (by omega) (by rw [Nat.pow_succ] at hlt; omega)
            refine ⟨by omega, ⟨h1, by omega, hb, ?_⟩⟩
            intro j v hj hjhi hv
            rcases Nat.lt_trichotomy j (lo + (hi - lo) / 2) with hjm | hjm | hjm
            · exact ha j v hj hjm hv
            · subst hjm
              rw [hm] at hv
              cases hv
              exact hp
            · cases hx : p v with
              | false => rfl
              | true =>
                  rw [hpart _ _ hjm v hv hx m hm] at hp
                  simp at hp
      · subst heq
        rw [if_neg (by simp)]
        exact ⟨by simp, ⟨Nat.le_refl lo, Nat.le_refl lo, fun j v _ hj _ => absurd hj (by omega),
          fun j v hj _ _ => absurd hj (by omega)⟩⟩

/-- Binary search on the whole sequence finds the partition point of `p`
(`firstIdx (fun v => !p v)`) when the fuel suffices. -/
theorem bsearch_eq_firstIdx_fuel (p : V → Bool) (l : List V) (hpart : IsPartitioned p l) (fuel : Nat)
    (hf : l.length < 2 ^ fuel) : (bsearch p l 0 l.length fuel).1 = firstIdx (fun v => !p v) l :=
  (bsearch_spec p l hpart _ _ _ (Nat.zero_le _) (Nat.le_refl _) hf).2.eq_firstIdx

/-- The cost of a binary search over the whole sequence: at most `fuel`
comparisons when the fuel suffices, hence at most `log2(size) + 1`. -/
theorem bsearch_cost_fuel (p : V → Bool) (l : List V) (hpart : IsPartitioned p l) (fuel : Nat)
    (hf : l.length < 2 ^ fuel) : (bsearch p l 0 l.length fuel).2 ≤ fuel :=
  (bsearch_spec p l hpart _ _ _ (Nat.zero_le _) (Nat.le_refl _) hf).1

theorem bsearch_cost (p : V → Bool) (l : List V) (hpart : IsPartitioned p l) :
    (bsearch p l 0 l.length (searchFuel l.length)).2 ≤ Nat.log2 l.length + 1 :=
  bsearch_cost_fuel p l hpart _ (lt_pow_searchFuel l.length)

/-- The first index of a list satisfying `p` when `p` holds exactly on the
positions `[lo, hi)`: `lo` if that interval is nonempty, `end()` otherwise. -/
theorem firstIdx_of_ivl {V : Type} (p : V → Bool) (l : List V) (lo hi : Nat) (hhi : hi ≤ l.length)
    (hiv : ∀ j v, l[j]? = some v → (p v = true ↔ lo ≤ j ∧ j < hi)) :
    firstIdx p l = if lo < hi then lo else l.length := by
  rcases Nat.lt_or_ge lo hi with hlt | hge
  · rw [if_pos hlt]
    obtain ⟨v, hv⟩ := getElem?_of_lt_length l lo (Nat.lt_of_lt_of_le hlt hhi)
    have hp : p v = true := (hiv lo v hv).mpr ⟨Nat.le_refl lo, hlt⟩
    refine Nat.le_antisymm (firstIdx.of_some p l lo v hv hp) ?_
    rcases Nat.lt_or_ge (firstIdx p l) lo with h | h
    · obtain ⟨w, hw, hwf⟩ := firstIdx.found' p l (Nat.lt_trans h (Nat.lt_of_lt_of_le hlt hhi))
      have := (hiv _ w hw).mp hwf
      omega
    · exact h
  · rw [if_neg (by omega)]
    exact firstIdx.of_all_false p l (fun j v hj => by
      cases hc : p v with
      | false => rfl
      | true =>
          have ⟨h1, h2⟩ := (hiv j v hj).mp hc
          omega)

/-! ### The cost of an operation -/

/-- The cost of an operation of the model: the number of calls of the
comparison object (the logarithmic terms of the complexity column of
[associative.reqmts.general]) and the number of elements destroyed (the `N`
and `count(k)` terms). -/
structure Cost where
  /-- Calls of the comparison object. -/
  cmp : Nat
  /-- Elements destroyed. -/
  destroyed : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The cost of `n` comparisons. -/
def Cost.ofCmp (n : Nat) : Cost := ⟨n, 0⟩

/-- The sum of two costs. -/
def Cost.add (c d : Cost) : Cost := ⟨c.cmp + d.cmp, c.destroyed + d.destroyed⟩

theorem Cost.cmp_add (c d : Cost) : (c.add d).cmp = c.cmp + d.cmp := rfl

theorem Cost.destroyed_add (c d : Cost) : (c.add d).destroyed = c.destroyed + d.destroyed := rfl

/-- The logarithmic term of the bounds of the summary table: `log2(size) + 1`
comparisons suffice for one binary search of a sequence of `size` elements. -/
def logBound (n : Nat) : Nat := Nat.log2 n + 1

theorem lt_pow_searchFuel_le {n m : Nat} (h : n ≤ m) : n < 2 ^ searchFuel m :=
  Nat.lt_of_le_of_lt h (lt_pow_searchFuel m)

/-- Position and cost of a binary search. -/
def searchResult (r : Nat × Nat) : Nat × Cost := (r.1, Cost.ofCmp r.2)


/-! ### Partitioning of an ordered container -/

/-- An ordered container is partitioned with respect to `c(x, k)`: the elements
with a key less than `k` form a prefix ([alg.sorting]); the partition point is
`lower_bound(k)`. -/
theorem AssocContainer.partitioned_lt (a : AssocContainer κ V) (h : a.InOrder) (k : κ) :
    IsPartitioned (fun x => a.comp (a.key x) k) a.elems := by
  intro i j hij vj hvj hp vi hvi
  rcases a.ord.split (x := a.key vj) (y := k) (z := a.key vi) hp with h1 | h1
  · have ho := h i j hij (List.getElem?_eq_some_iff.mp hvj).choose vi vj hvi hvj
    simp only [AssocContainer.valueComp, AssocContainer.comp] at ho
    rw [ho] at h1
    simp at h1
  · exact h1

/-- The elements at or after `lower_bound(k)` do not have a key less than `k`. -/
theorem AssocContainer.not_lt_after_lower (a : AssocContainer κ V) (h : a.InOrder) (k : κ) :
    ∀ j x, a.lower_bound k ≤ j → j < a.elems.length → a.elems[j]? = some x → a.comp (a.key x) k = false := by
  intro j x hjl hj hx
  rcases Nat.lt_or_eq_of_le hjl with hj' | hj'
  · obtain ⟨x0, hx0⟩ := getElem?_of_lt_length a.elems (a.lower_bound k) (by omega)
    have h0 := a.lower_bound_found k x0 hx0
    simp only [AssocContainer.comp] at h0
    have ho := h (a.lower_bound k) j hj' hj x0 x hx0 hx
    simp only [AssocContainer.valueComp, AssocContainer.comp] at ho
    cases hb : a.comp (a.key x) k with
    | false => rfl
    | true =>
        rcases a.ord.split (x := a.key x) (y := k) (z := a.key x0) hb with h1 | h1
        · rw [ho] at h1; simp at h1
        · rw [h0] at h1; simp at h1
  · subst hj'
    exact a.lower_bound_found k x hx

/-- `lower_bound(k)` is not after `upper_bound(k)`. -/
theorem AssocContainer.lower_bound_le_upper (a : AssocContainer κ V) (h : a.InOrder) (k : κ) :
    a.lower_bound k ≤ a.upper_bound k := by
  rcases Nat.lt_or_ge (a.upper_bound k) a.elems.length with hu | hu
  · obtain ⟨x, hx⟩ := getElem?_of_lt_length a.elems (a.upper_bound k) hu
    have h1 := a.upper_bound_found k x hx
    exact firstIdx.of_some (fun v => !a.comp (a.key v) k) a.elems (a.upper_bound k) x hx
      (by simp only [Bool.not_eq_true', AssocContainer.comp]; exact a.ord.asym h1)
  · exact Nat.le_trans (firstIdx.le_length _ _) hu

/-- In an ordered container the elements with keys equivalent to `k` occupy
exactly the positions `[lower_bound(k), upper_bound(k))`
([associative.reqmts.general]/40, /42, /46, /48, /50). -/
theorem AssocContainer.equiv_range (a : AssocContainer κ V) (h : a.InOrder) (k : κ) (j : Nat) (x : V)
    (hx : a.elems[j]? = some x) : a.keyEqb k x = true ↔ a.lower_bound k ≤ j ∧ j < a.upper_bound k := by
  have hj : j < a.elems.length := (List.getElem?_eq_some_iff.mp hx).choose
  constructor
  · intro he
    simp only [AssocContainer.keyEqb, StrictWeakOrder.equivb, Bool.and_eq_true, Bool.not_eq_true'] at he
    refine ⟨?_, ?_⟩
    · rcases Nat.lt_or_ge j (a.lower_bound k) with hjl | hjl
      · rw [show a.ord.comp (a.key x) k = true from a.lower_bound_before k j x hjl hx] at he; simp at he
      · exact hjl
    · rcases Nat.lt_or_ge j (a.upper_bound k) with hjl | hjl
      · exact hjl
      · rw [show a.ord.comp k (a.key x) = true from a.upper_bound_after h k (by omega) j hjl hj x hx] at he
        simp at he
  · intro ⟨hj1, hj2⟩
    simp only [AssocContainer.keyEqb, StrictWeakOrder.equivb, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · exact a.upper_bound_before k j x (Nat.lt_of_lt_of_le hj2 (Nat.le_refl _)) hx
    · exact a.not_lt_after_lower h k j x hj1 hj hx


/-- `count(k)` is the length of the equivalent range: `upper_bound(k) - lower_bound(k)`. -/
theorem AssocContainer.count_eq_bounds (a : AssocContainer κ V) (h : a.InOrder) (k : κ) :
    a.count k = a.upper_bound k - a.lower_bound k := by
  unfold AssocContainer.count
  exact filter_length_of_ivl (a.keyEqb k) a.elems _ _ (firstIdx.le_length _ _)
    (fun j v hj => a.equiv_range h k j v hj)

/-- Elements satisfying `p` occur exactly on the positions `[q1, q2)` of `l`. -/
def HoldsOnIvl (p : V → Bool) (l : List V) (q1 q2 : Nat) : Prop :=
  ∀ j v, l[j]? = some v → (p v = true ↔ q1 ≤ j ∧ j < q2)

theorem HoldsOnIvl.cons_shift {p : V → Bool} {x : V} {l : List V} {q1 q2 : Nat}
    (h : HoldsOnIvl p (x :: l) q1 q2) : HoldsOnIvl p l (q1 - 1) (q2 - 1) := by
  intro j v hj
  have := h (j + 1) v (by simpa using hj)
  constructor
  · intro hh; obtain ⟨h3, h4⟩ := this.mp hh; exact ⟨by omega, by omega⟩
  · intro ⟨h3, h4⟩; exact this.mpr ⟨by omega, by omega⟩

/-- Erasing the positions `[q1, q2)` of a sequence whose elements satisfying
`p` are exactly those positions is the same as filtering out `p`. -/
theorem eraseRange_eq_filter {V : Type} (p : V → Bool) : ∀ (l : List V) (q1 q2 : Nat), q1 ≤ q2 → q2 ≤ l.length →
    HoldsOnIvl p l q1 q2 → eraseRange q1 q2 l = l.filter (fun v => !p v) := by
  intro l
  induction l with
  | nil =>
      intro q1 q2 h1 h2 _
      have hq1 : q1 = 0 := Nat.le_zero.mp (Nat.le_trans h1 h2)
      have hq2 : q2 = 0 := Nat.le_zero.mp h2
      subst hq1; subst hq2; rfl
  | cons x l ih =>
      intro q1 q2 h1 h2 hv
      have hx : p x = true ↔ q1 ≤ 0 ∧ 0 < q2 := hv 0 x rfl
      rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2
      · -- [0, 0): no element satisfies `p`
        have hpx : p x = false := by
          cases hp : p x with
          | false => rfl
          | true => rw [hp] at hx; simp at hx
        have hpf : ∀ v ∈ l, p v = false := by
          intro v hv'
          obtain ⟨j, hj⟩ := getElem?_of_mem hv'
          cases hc : p v with
          | false => rfl
          | true =>
              have := (hv (j + 1) v (by simpa using hj)).mp hc
              simp at this
        rw [eraseRange]
        simp only [List.filter_cons, hpx, Bool.not_false, if_pos rfl, ite_true]
        congr 1
        exact ((List.filter_eq_self (p := fun v => !p v)).mpr (fun v hv' => by simp [hpf v hv'])).symm
      · -- [0, q2 + 1): `x` is erased
        have hpx : p x = true := by
          cases hp : p x with
          | true => rfl
          | false => rw [hp] at hx; simp at hx
        have hs := hv.cons_shift
        have h2' : q2 ≤ l.length := by simp only [List.length_cons] at h2; omega
        show eraseRange 0 (q2 + 1) (x :: l) = _
        rw [eraseRange, ih 0 q2 (Nat.zero_le _) h2' hs]
        simp only [List.filter_cons, hpx, Bool.not_true, Bool.false_eq_true, if_false]
      · omega
      · -- [q1 + 1, q2 + 1): `x` is kept
        have hpx : p x = false := by
          cases hp : p x with
          | false => rfl
          | true => rw [hp] at hx; simp at hx
        have hs := hv.cons_shift
        have h2' : q2 ≤ l.length := by simp only [List.length_cons] at h2; omega
        show eraseRange (q1 + 1) (q2 + 1) (x :: l) = _
        rw [eraseRange, ih q1 q2 (by omega) h2' hs]
        simp only [List.filter_cons, hpx, Bool.not_false, if_pos rfl, ite_true]

/-! ### Counting a run of equivalent elements -/

/-- Scans the sequence from position `i` while `p` holds, returning the number
of such elements and the number of comparisons (one per element examined,
including the first one that fails). -/
def scanCount (p : V → Bool) (l : List V) : Nat → Nat → Nat × Nat
  | _, 0 => (0, 0)
  | i, fuel + 1 =>
      match l[i]? with
      | some v =>
          if p v then
            ((scanCount p l (i + 1) fuel).1 + 1, (scanCount p l (i + 1) fuel).2 + 1)
          else (0, 1)
      | none => (0, 0)

/-- When `p` holds, from position `i` on, exactly on the positions `[i, i + n)`
the scan counts `n` elements with `n + 1` comparisons. -/
theorem scanCount_spec (p : V → Bool) (l : List V) :
    ∀ fuel i n, i + n ≤ l.length → (∀ j v, i ≤ j → l[j]? = some v → (p v = true ↔ j < i + n)) →
      n < fuel → (scanCount p l i fuel).1 = n ∧ (scanCount p l i fuel).2 ≤ n + 1 := by
  intro fuel
  induction fuel with
  | zero => intro i n _ _ h; omega
  | succ fuel ih =>
      intro i n hn hex hfuel
      rw [scanCount]
      match hl : l[i]? with
      | none =>
          simp only
          have hi : i + n ≤ i := by
            rcases Nat.lt_or_ge i l.length with hi' | hi'
            · obtain ⟨v, hv⟩ := getElem?_of_lt_length l i hi'
              rw [hv] at hl; cases hl
            · omega
          refine ⟨?_, Nat.zero_le _⟩
          omega
      | some v =>
          simp only
          have hpx : p v = true ↔ 0 < n := by
            constructor
            · intro hh; have := (hex i v (Nat.le_refl i) hl).mp hh; omega
            · intro hh; exact (hex i v (Nat.le_refl i) hl).mpr (by omega)
          cases hn0 : n with
          | zero =>
              have hfalse : p v = false := by
                cases hc : p v with
                | false => rfl
                | true =>
                    have := hpx.mp hc
                    rw [hn0] at this
                    exact absurd this (Nat.lt_irrefl 0)
              rw [hfalse]
              simp
          | succ n' =>
              rw [if_pos (hpx.mpr (by rw [hn0]; omega))]
              obtain ⟨h1, h2⟩ :=
                ih (i + 1) n' (by omega) (fun j v' hj' hv' => by
                  constructor
                  · intro hh; have := (hex j v' (by omega) hv').mp hh; omega
                  · intro hh; exact (hex j v' (by omega) hv').mpr (by omega))
                  (by omega)
              simp only [h1, h2]
              exact ⟨trivial, Nat.add_le_add h2 (Nat.le_refl 1)⟩


/-! ### Lookup operations with their cost -/

/-- `b.lower_bound(k)` computed by binary search: the position and the cost
([associative.reqmts.general]/46, Complexity: Logarithmic). -/
def AssocContainer.lower_boundC (fuel : Nat) (a : AssocContainer κ V) (k : κ) : Nat × Cost :=
  searchResult (bsearch (fun x => a.comp (a.key x) k) a.elems 0 a.elems.length fuel)

/-- [associative.reqmts.general]/46: binary search returns `lower_bound(k)`
with at most `fuel` comparisons. -/
theorem AssocContainer.lower_boundC_spec (a : AssocContainer κ V) (h : a.InOrder) (k : κ) (fuel : Nat)
    (hf : a.elems.length < 2 ^ fuel) :
    (a.lower_boundC fuel k).1 = a.lower_bound k ∧ (a.lower_boundC fuel k).2.cmp ≤ fuel := by
  refine ⟨?_, bsearch_cost_fuel _ _ (a.partitioned_lt h k) _ hf⟩
  exact bsearch_eq_firstIdx_fuel (fun x => a.comp (a.key x) k) a.elems (a.partitioned_lt h k) _ hf

/-- `b.upper_bound(k)` computed by binary search: the position and the cost
([associative.reqmts.general]/48, Complexity: Logarithmic). -/
def AssocContainer.upper_boundC (fuel : Nat) (a : AssocContainer κ V) (k : κ) : Nat × Cost :=
  searchResult (bsearch (fun x => !a.comp k (a.key x)) a.elems 0 a.elems.length fuel)

/-- [associative.reqmts.general]/48: binary search returns `upper_bound(k)`
with at most `fuel` comparisons. -/
theorem AssocContainer.upper_boundC_spec (a : AssocContainer κ V) (h : a.InOrder) (k : κ) (fuel : Nat)
    (hf : a.elems.length < 2 ^ fuel) :
    (a.upper_boundC fuel k).1 = a.upper_bound k ∧ (a.upper_boundC fuel k).2.cmp ≤ fuel := by
  refine ⟨?_, bsearch_cost_fuel _ _ (a.partitioned_lower h k) _ hf⟩
  have hb := bsearch_eq_firstIdx_fuel (fun x => !a.comp k (a.key x)) a.elems (a.partitioned_lower h k) _ hf
  simp only [Bool.not_not] at hb
  exact hb

/-- `b.find(k)` computed as `lower_bound(k)` followed by one test of
equivalence of keys (two comparisons)
([associative.reqmts.general]/40, Complexity: Logarithmic). -/
def AssocContainer.findC (fuel : Nat) (a : AssocContainer κ V) (k : κ) : Nat × Cost :=
  match a.elems[(a.lower_boundC fuel k).1]? with
  | some v =>
      if a.keyEqb k v then
        ((a.lower_boundC fuel k).1, (a.lower_boundC fuel k).2.add (Cost.ofCmp 2))
      else (a.elems.length, (a.lower_boundC fuel k).2.add (Cost.ofCmp 2))
  | none => (a.elems.length, (a.lower_boundC fuel k).2)

/-- [associative.reqmts.general]/40: `findC` returns `find(k)` with at most
`fuel + 2` comparisons: the element at `lower_bound(k)` is equivalent to `k`
exactly when an equivalent element exists. -/
theorem AssocContainer.findC_spec (a : AssocContainer κ V) (h : a.InOrder) (k : κ) (fuel : Nat)
    (hf : a.elems.length < 2 ^ fuel) :
    (a.findC fuel k).1 = a.find k ∧ (a.findC fuel k).2.cmp ≤ fuel + 2 := by
  have hlo := (a.lower_boundC_spec h k fuel hf).1
  have hcost := (a.lower_boundC_spec h k fuel hf).2
  have hfind : a.find k = if a.lower_bound k < a.upper_bound k then a.lower_bound k else a.elems.length :=
    firstIdx_of_ivl (a.keyEqb k) a.elems (a.lower_bound k) (a.upper_bound k) (firstIdx.le_length _ _)
      (fun j v hj => a.equiv_range h k j v hj)
  rw [findC]
  match hm : a.elems[(a.lower_boundC fuel k).1]? with
  | none =>
      simp only
      have hlen : a.lower_bound k = a.elems.length :=
        Nat.le_antisymm (firstIdx.le_length _ _) (List.getElem?_eq_none_iff.mp (by rw [← hlo]; exact hm))
      have hul : a.upper_bound k ≤ a.elems.length := firstIdx.le_length _ _
      rw [hfind, if_neg (by rw [hlen]; omega)]
      exact ⟨rfl, by omega⟩
  | some v =>
      simp only
      have hm' : a.elems[a.lower_bound k]? = some v := by rw [← hlo]; exact hm
      cases hk : a.keyEqb k v with
      | true =>
          rw [if_pos rfl]
          have he := (a.equiv_range h k _ v hm').mp hk
          rw [hfind, if_pos he.2]
          simp only [Cost.cmp_add, Cost.ofCmp]
          exact ⟨hlo, by omega⟩
      | false =>
          rw [if_neg (by simp)]
          have hge : ¬ (a.lower_bound k < a.upper_bound k) := by
            intro hlt
            have he := (a.equiv_range h k _ v hm').mpr ⟨Nat.le_refl _, hlt⟩
            rw [he] at hk
            simp at hk
          rw [hfind, if_neg hge]
          simp only [Cost.cmp_add, Cost.ofCmp]
          exact And.intro (by first | rfl | trivial) (by omega)

/-- `b.count(k)`: `lower_bound(k)` by binary search followed by a scan of the
run of equivalent elements ([associative.reqmts.general]/42, Complexity:
`log(size) + count(k)`). -/
def AssocContainer.countC (fuel : Nat) (a : AssocContainer κ V) (k : κ) : Nat × Cost :=
  ((scanCount (a.keyEqb k) a.elems (a.lower_boundC fuel k).1 (a.elems.length + 1)).1,
    (a.lower_boundC fuel k).2.add
      (Cost.ofCmp (scanCount (a.keyEqb k) a.elems (a.lower_boundC fuel k).1 (a.elems.length + 1)).2))

/-- [associative.reqmts.general]/42: `countC` returns `count(k)` with at most
`fuel + count(k) + 1` comparisons. -/
theorem AssocContainer.countC_spec (a : AssocContainer κ V) (h : a.InOrder) (k : κ) (fuel : Nat)
    (hf : a.elems.length < 2 ^ fuel) :
    (a.countC fuel k).1 = a.count k ∧ (a.countC fuel k).2.cmp ≤ fuel + a.count k + 1 := by
  have hlo := (a.lower_boundC_spec h k fuel hf).1
  have hcost := (a.lower_boundC_spec h k fuel hf).2
  have hc := a.count_eq_bounds h k
  have hul : a.upper_bound k ≤ a.elems.length := firstIdx.le_length _ _
  rw [countC]
  have hs := scanCount_spec (a.keyEqb k) a.elems (a.elems.length + 1) (a.lower_boundC fuel k).1 (a.count k)
    (by rw [hlo, hc]; have := a.lower_bound_le_upper h k; omega)
    (fun j v hj hv => by
      rw [hlo] at hj ⊢
      have hthis := a.equiv_range h k j v hv
      constructor
      · intro hh; have ⟨_, h2⟩ := hthis.mp hh; rw [hc]; omega
      · intro hh; exact hthis.mpr ⟨hj, by rw [hc] at hh; omega⟩)
    (by omega)
  rw [hs.1]
  refine ⟨rfl, ?_⟩
  simp only [Cost.cmp_add, Cost.ofCmp]
  omega

/-- `b.contains(k)` is `find(k) != end()` ([associative.reqmts.general]/44). -/
def AssocContainer.containsC (fuel : Nat) (a : AssocContainer κ V) (k : κ) : Bool × Cost :=
  ((a.findC fuel k).1 < a.elems.length, (a.findC fuel k).2)

/-- [associative.reqmts.general]/44: `containsC` returns `contains(k)` with
the cost of `find`. -/
theorem AssocContainer.containsC_spec (a : AssocContainer κ V) (h : a.InOrder) (k : κ) (fuel : Nat)
    (hf : a.elems.length < 2 ^ fuel) :
    (a.containsC fuel k).1 = a.contains k ∧ (a.containsC fuel k).2.cmp ≤ fuel + 2 := by
  unfold AssocContainer.containsC AssocContainer.contains
  exact ⟨by rw [(a.findC_spec h k fuel hf).1], (a.findC_spec h k fuel hf).2⟩

/-- `b.equal_range(k)` is `make_pair(lower_bound(k), upper_bound(k))`
([associative.reqmts.general]/50, Complexity: Logarithmic): two searches. -/
def AssocContainer.equal_rangeC (fuel : Nat) (a : AssocContainer κ V) (k : κ) : (Nat × Nat) × Cost :=
  (((a.lower_boundC fuel k).1, (a.upper_boundC fuel k).1),
    (a.lower_boundC fuel k).2.add (a.upper_boundC fuel k).2)

/-- [associative.reqmts.general]/50: `equal_rangeC` returns `equal_range(k)`
with at most `2 * fuel` comparisons. -/
theorem AssocContainer.equal_rangeC_spec (a : AssocContainer κ V) (h : a.InOrder) (k : κ) (fuel : Nat)
    (hf : a.elems.length < 2 ^ fuel) :
    (a.equal_rangeC fuel k).1 = a.equal_range k ∧ (a.equal_rangeC fuel k).2.cmp ≤ 2 * fuel := by
  refine ⟨?_, ?_⟩
  · rw [equal_rangeC, (a.lower_boundC_spec h k fuel hf).1, (a.upper_boundC_spec h k fuel hf).1]
    rfl
  · have h1 := (a.lower_boundC_spec h k fuel hf).2
    have h2 := (a.upper_boundC_spec h k fuel hf).2
    simp only [equal_rangeC, Cost.cmp_add]
    omega

/-! ### Erasure with its cost -/

/-- `a.erase(k)`: locate the run of equivalent elements as in `count` and
erase that range ([associative.reqmts.general]/31, Complexity:
`log(size) + count(k)`). -/
def AssocContainer.eraseKeyC (fuel : Nat) (a : AssocContainer κ V) (k : κ) :
    Nat × AssocContainer κ V × Cost :=
  ((a.countC fuel k).1,
    { a with elems := eraseRange (a.lower_boundC fuel k).1 ((a.lower_boundC fuel k).1 + (a.countC fuel k).1) a.elems },
    ⟨(a.countC fuel k).2.cmp, (a.countC fuel k).1⟩)

/-- [associative.reqmts.general]/31: `eraseKeyC` returns the number of erased
elements and `eraseKey(k)`; its cost is at most `fuel + count(k) + 1`
comparisons and exactly `count(k)` destroyed elements. -/
theorem AssocContainer.eraseKeyC_spec (a : AssocContainer κ V) (h : a.InOrder) (k : κ) (fuel : Nat)
    (hf : a.elems.length < 2 ^ fuel) :
    (a.eraseKeyC fuel k).1 = (a.eraseKey k).1 ∧ (a.eraseKeyC fuel k).2.1 = (a.eraseKey k).2 ∧
      (a.eraseKeyC fuel k).2.2.cmp ≤ fuel + a.count k + 1 ∧
      (a.eraseKeyC fuel k).2.2.destroyed = a.count k := by
  have hlo := (a.lower_boundC_spec h k fuel hf).1
  have hcnt := (a.countC_spec h k fuel hf).1
  have hc := a.count_eq_bounds h k
  have hlu := a.lower_bound_le_upper h k
  have hq : a.lower_bound k + (a.upper_bound k - a.lower_bound k) = a.upper_bound k := by omega
  have herr : eraseRange (a.lower_boundC fuel k).1 ((a.lower_boundC fuel k).1 + (a.countC fuel k).1) a.elems =
      a.elems.filter (fun x => !a.keyEqb k x) := by
    rw [hlo, hcnt, hc, hq]
    exact eraseRange_eq_filter (a.keyEqb k) a.elems _ _ hlu (firstIdx.le_length _ _)
      (fun j v hj => a.equiv_range h k j v hj)
  refine ⟨hcnt, ?_, (a.countC_spec h k fuel hf).2, hcnt⟩
  rw [eraseKeyC, herr, AssocContainer.eraseKey]

/-- `a.erase(q1, q2)`: destroys the `N = distance(q1, q2)` elements of the
range ([associative.reqmts.general]/34, Complexity: `log(size) + N`). -/
def AssocContainer.eraseIteratorsC (a : AssocContainer κ V) (q1 q2 : Nat) : AssocContainer κ V × Cost :=
  ({ a with elems := eraseRange q1 q2 a.elems }, ⟨0, q2 - q1⟩)

/-- [associative.reqmts.general]/34: no comparison is needed and exactly `N`
elements are destroyed. -/
theorem AssocContainer.eraseIteratorsC_spec (a : AssocContainer κ V) (q1 q2 : Nat) (h1 : q1 ≤ q2)
    (h2 : q2 ≤ a.elems.length) :
    (a.eraseIteratorsC q1 q2).1 = (a.eraseIterators q1 q2).2 ∧
      (a.eraseIteratorsC q1 q2).2.cmp ≤ Nat.log2 a.elems.length + (q2 - q1) ∧
      (a.eraseIteratorsC q1 q2).2.destroyed = q2 - q1 ∧
      ((a.eraseIteratorsC q1 q2).1).elems.length = a.elems.length - (q2 - q1) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp only [eraseIteratorsC]; omega
  · exact eraseRange.length q1 q2 a.elems h1 h2

/-- `a.clear()` ([associative.reqmts.general]/35, Complexity: linear in `a.size()`). -/
def AssocContainer.clearC (a : AssocContainer κ V) : AssocContainer κ V × Cost :=
  (a.clear, ⟨0, a.elems.length⟩)

/-- [associative.reqmts.general]/35: `clear` destroys all elements without
comparing. -/
theorem AssocContainer.clearC_spec (a : AssocContainer κ V) :
    (a.clearC).1 = a.clear ∧ (a.clearC).2.destroyed = a.elems.length := ⟨rfl, rfl⟩


/-! ### Insertion with its cost -/

/-- Inserting a single element into a unique-key container grows it by at most one. -/
theorem AssocContainer.insertUnique_length_le (a : AssocContainer κ V) (v : V) :
    ((a.insertUnique v).2).elems.length ≤ a.elems.length + 1 := by
  rw [AssocContainer.insertUnique]
  split
  · exact Nat.le_succ _
  · rw [AssocContainer.insertEquiv_length]
    exact Nat.le_refl _

/-- One step of `a.insert(i, j)`: insert `v` according to the key policy. -/
def AssocContainer.insertStep (acc : AssocContainer κ V) (v : V) : AssocContainer κ V :=
  if acc.unique = true then (acc.insertUnique v).2 else (acc.insertEquiv v).2

theorem AssocContainer.insertRange_eq_foldl (a : AssocContainer κ V) (l : List V) :
    a.insertRange l = l.foldl AssocContainer.insertStep a := rfl

theorem AssocContainer.insertRange_cons (a : AssocContainer κ V) (v : V) (l : List V) :
    a.insertRange (v :: l) = (AssocContainer.insertStep a v).insertRange l := by
  rw [AssocContainer.insertRange, AssocContainer.insertRange, List.foldl_cons]
  rfl

theorem AssocContainer.insertStep_length_le (a : AssocContainer κ V) (v : V) :
    (AssocContainer.insertStep a v).elems.length ≤ a.elems.length + 1 := by
  unfold AssocContainer.insertStep
  split
  · exact AssocContainer.insertUnique_length_le a v
  · rw [AssocContainer.insertEquiv_length]
    exact Nat.le_refl _

/-- `a_uniq.insert(t)`, `a_eq.insert(t)`, `emplace(args)`: the element is
located by binary search (`find(k)` for unique keys, `upper_bound(k)` for
equivalent keys) and inserted at the position found
([associative.reqmts.general]/16, /17, /19, /20, Complexity: Logarithmic). -/
def AssocContainer.insertC (fuel : Nat) (a : AssocContainer κ V) (v : V) : Nat × AssocContainer κ V × Cost :=
  if a.unique = true then
    ((a.insertUnique v).1.position, (a.insertUnique v).2, (a.findC fuel (a.key v)).2)
  else
    ((a.insertEquiv v).1, (a.insertEquiv v).2, (a.upper_boundC fuel (a.key v)).2)

/-- [associative.reqmts.general]/16, /17, /19, /20: `insertC` returns the
position and container of `insert(t)` with at most `fuel + 2` comparisons. -/
theorem AssocContainer.insertC_spec (a : AssocContainer κ V) (h : a.InOrder) (v : V) (fuel : Nat)
    (hf : a.elems.length < 2 ^ fuel) :
    (a.insertC fuel v).1 = (if a.unique = true then (a.insertUnique v).1.position else (a.insertEquiv v).1) ∧
      (a.insertC fuel v).2.2.cmp ≤ fuel + 2 := by
  rw [insertC]
  cases hu : a.unique with
  | false =>
      rw [if_neg (by simp [hu])]
      exact ⟨rfl, Nat.le_trans (a.upper_boundC_spec h _ fuel hf).2 (by omega)⟩
  | true =>
      rw [if_pos rfl]
      exact ⟨rfl, Nat.le_trans (a.findC_spec h _ fuel hf).2 (by omega)⟩

theorem AssocContainer.insertC_spec' (a : AssocContainer κ V) (v : V) (fuel : Nat) :
    (a.insertC fuel v).2.1 = AssocContainer.insertStep a v := by
  rw [insertC]
  unfold AssocContainer.insertStep
  split
  · rfl
  · rfl

/-- Membership in a list with an element inserted at position `i`. -/
theorem mem_of_insertAt {V : Type} (i : Nat) (v : V) (l : List V) (hi : i ≤ l.length) (x : V)
    (hx : x ∈ insertAt i v l) : x = v ∨ x ∈ l := by
  obtain ⟨j, hj⟩ := getElem?_of_mem hx
  rcases Nat.lt_or_ge j i with hj' | hj'
  · rw [insertAt.before i v l j hi hj'] at hj
    exact Or.inr (mem_of_getElem? hj)
  · rcases Nat.eq_or_lt_of_le hj' with hj' | hj'
    · subst hj'
      rw [insertAt.at_pos i v l hi] at hj
      cases hj
      exact Or.inl rfl
    · rw [insertAt.after i v l j hj'] at hj
      exact Or.inr (mem_of_getElem? hj)

theorem insertAt_length_le {V : Type} (i : Nat) (v : V) (l : List V) (hi : i ≤ l.length) :
    (insertAt i v l).length = l.length + 1 := insertAt.length i v l

/-- Every element of a range inserted into a container is either an original
element or one of the inserted values. -/
theorem AssocContainer.mem_insertRange (κ V : Type) : ∀ (l : List V) (a : AssocContainer κ V) (x : V),
    x ∈ (a.insertRange l).elems → x ∈ a.elems ∨ x ∈ l := by
  intro l
  induction l with
  | nil => intro a x hx; exact Or.inl hx
  | cons v l ih =>
      intro a x hx
      rw [AssocContainer.insertRange_cons] at hx
      obtain h | h := ih (AssocContainer.insertStep a v) x hx
      · unfold AssocContainer.insertStep at h
        split at h
        · rw [AssocContainer.insertUnique] at h
          split at h
          · exact Or.inl h
          · rcases mem_of_insertAt _ _ _ (firstIdx.le_length _ _) x
              (show x ∈ insertAt (a.upper_bound (a.key v)) v a.elems from h) with h | h
            · exact Or.inr (by rw [h]; exact List.mem_cons_self)
            · exact Or.inl h
        · rcases mem_of_insertAt _ _ _ (firstIdx.le_length _ _) x
            (show x ∈ insertAt (a.upper_bound (a.key v)) v a.elems from h) with h | h
          · exact Or.inr (by rw [h]; exact List.mem_cons_self)
          · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The constant-time hint check of `a.insert(p, t)`: the element at `p` (if
any) is not less than `t` and the element before `p` (if any) is not greater
than `t`; at most two comparisons. -/
def AssocContainer.hintCheck (a : AssocContainer κ V) (p : Nat) (v : V) : Bool :=
  (a.elems[p]?.map (fun x => !a.comp (a.key x) (a.key v))).getD true &&
  (p = 0 || (a.elems[p - 1]?.map (fun y => !a.comp (a.key v) (a.key y))).getD true)

theorem option_map_getD_true {V : Type} (o : Option V) (f : V → Bool) :
    (o.map f).getD true = true ↔ ∀ x, o = some x → f x = true := by
  cases o with
  | none => simp
  | some x =>
      simp only [Option.map_some, Option.getD_some]
      constructor
      · intro h x' h'
        have := Option.some.inj h'
        subst this
        exact h
      · intro h
        exact h x rfl

theorem option_map_getD_false {V : Type} (o : Option V) (f : V → Bool) :
    (o.map f).getD false = true ↔ ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => simp
  | some x =>
      simp only [Option.map_some, Option.getD_some]
      exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨x', h', h⟩ => by rw [Option.some.inj h']; exact h⟩


/-- For a valid hint position, the constant-time check accepts exactly the
positions of the equivalent range of the key of `v`. -/
theorem AssocContainer.hintCheck_iff (a : AssocContainer κ V) (h : a.InOrder) (p : Nat) (v : V)
    (hp : p ≤ a.elems.length) : a.hintCheck p v = true ↔ a.hintInRange p v := by
  simp only [hintCheck, AssocContainer.hintInRange, option_map_getD_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases Nat.lt_or_ge p (a.lower_bound (a.key v)) with hlt | hge
      · obtain ⟨x, hx⟩ := getElem?_of_lt_length a.elems p (Nat.lt_of_lt_of_le hlt (firstIdx.le_length _ _))
        have h1x := h1 x hx
        rw [a.lower_bound_before (a.key v) p x hlt hx] at h1x
        simp at h1x
      · exact hge
    · rcases Nat.lt_or_ge p (a.upper_bound (a.key v)) with hlt | hge
      · exact Nat.le_of_lt hlt
      · rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · rw [← heq]
          exact Nat.le_refl _
        · rcases Nat.eq_zero_or_pos p with hp0 | hp0
          · exfalso
            rw [hp0] at hgt
            omega
          · have hpl : p - 1 < a.elems.length := by omega
            obtain ⟨y, hy⟩ := getElem?_of_lt_length a.elems (p - 1) hpl
            have h2' := h2.resolve_left (fun hd => by
              rw [decide_eq_true_iff] at hd
              rw [hd] at hp0
              simp at hp0)
            have h2y := h2' y hy
            have hup : a.upper_bound (a.key v) ≤ p - 1 := Nat.le_pred_of_lt hgt
            have hul : a.upper_bound (a.key v) < a.elems.length := Nat.lt_of_le_of_lt hup hpl
            have hgt' := a.upper_bound_after h (a.key v) hul (p - 1) hup hpl y hy
            rw [hgt'] at h2y
            simp at h2y
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => by
        simp only [Bool.not_eq_true']
        exact a.not_lt_after_lower h _ p x h1 (List.getElem?_eq_some_iff.mp hx).choose hx, ?_⟩
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · simp [hp0]
    · refine Or.inr fun y hy => ?_
      simp only [Bool.not_eq_true']
      have hy' : p - 1 < a.elems.length := (List.getElem?_eq_some_iff.mp hy).choose
      exact a.upper_bound_before _ (p - 1) y (by omega) hy

/-- Whether the element at `p` or the element before `p` has a key equivalent
to the key of `v` (at most two comparisons); for a valid hint this holds
exactly when the container contains such a key. -/
def AssocContainer.hintEquiv (a : AssocContainer κ V) (p : Nat) (v : V) : Bool :=
  (a.elems[p]?.map (fun x => a.keyEqb (a.key v) x)).getD false ||
  (a.elems[p - 1]?.map (fun x => a.keyEqb (a.key v) x)).getD false

theorem AssocContainer.hintEquiv_iff (a : AssocContainer κ V) (h : a.InOrder) (p : Nat) (v : V)
    (hr : a.hintInRange p v) : a.hintEquiv p v = true ↔ a.contains (a.key v) = true := by
  simp only [hintEquiv, option_map_getD_false, Bool.or_eq_true]
  constructor
  · rintro (⟨x, hx, hk⟩ | ⟨x, hx, hk⟩)
    · exact (a.contains_iff _).mpr ⟨x, mem_of_getElem? hx, hk⟩
    · exact (a.contains_iff _).mpr ⟨x, mem_of_getElem? hx, hk⟩
  · intro hc
    obtain ⟨x, hx, hk⟩ := a.find_returns _ (by simpa [AssocContainer.contains] using hc)
    have he := (a.equiv_range h _ _ x hx).mp hk
    rw [AssocContainer.hintInRange] at hr
    rcases Nat.lt_or_ge p (a.upper_bound (a.key v)) with hlt | hge
    · left
      obtain ⟨y, hy⟩ := getElem?_of_lt_length a.elems p (Nat.lt_of_lt_of_le hlt (firstIdx.le_length _ _))
      exact ⟨y, hy, (a.equiv_range h _ _ y hy).mpr ⟨hr.1, hlt⟩⟩
    · right
      have hp : p ≤ a.elems.length := Nat.le_trans hr.2 (firstIdx.le_length _ _)
      have he2 : a.find (a.key v) < a.upper_bound (a.key v) := he.2
      have hlu : a.lower_bound (a.key v) < a.upper_bound (a.key v) := by omega
      rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · exfalso
        rw [hp0] at hge
        omega
      · have hpl : p - 1 < a.elems.length := by omega
        obtain ⟨y, hy⟩ := getElem?_of_lt_length a.elems (p - 1) hpl
        have hlp : a.lower_bound (a.key v) ≤ p - 1 := Nat.le_pred_of_lt (Nat.lt_of_lt_of_le hlu hge)
        have hpu : p - 1 < a.upper_bound (a.key v) :=
          Nat.lt_of_lt_of_le (Nat.sub_lt hp0 (by decide : (0:Nat) < 1)) hr.2
        exact ⟨y, hy, (a.equiv_range h _ _ y hy).mpr ⟨hlp, hpu⟩⟩

/-- `a.insert(p, t)`, `a.emplace_hint(p, args)`, `a.insert(p, nh)`: when the
hint check succeeds the element is inserted right before `p` (or the existing
element with an equivalent key is found) after at most four comparisons;
otherwise the element is inserted as without a hint
([associative.reqmts.general]/18, /21, /27, Complexity: logarithmic in general,
amortized constant if the element is inserted right before `p`). -/
def AssocContainer.insertHintC (fuel : Nat) (a : AssocContainer κ V) (p : Nat) (v : V) :
    Nat × AssocContainer κ V × Cost :=
  if a.hintCheck p v then
    if a.unique = true && a.hintEquiv p v then (a.find (a.key v), a, Cost.ofCmp 4)
    else (p, { a with elems := insertAt p v a.elems }, Cost.ofCmp 2)
  else
    ((a.insertC fuel v).1, (a.insertC fuel v).2.1, (a.insertC fuel v).2.2.add (Cost.ofCmp 2))

/-- [associative.reqmts.general]/18, /21: `insertHintC` computes `insert(p, t)`;
with a correct hint its cost is a constant (2 comparisons, 4 when an existing
element has to be looked for), otherwise at most `fuel + 4`. -/
theorem AssocContainer.insertHintC_spec (a : AssocContainer κ V) (h : a.InOrder) (p : Nat) (v : V)
    (hp : p ≤ a.elems.length) (fuel : Nat) (hf : a.elems.length < 2 ^ fuel) :
    (a.insertHintC fuel p v).1 = (a.insertHint p v).1 ∧ (a.insertHintC fuel p v).2.1 = (a.insertHint p v).2 ∧
      (a.hintInRange p v → (a.insertHintC fuel p v).2.2.cmp ≤ 4) ∧
      (¬ a.hintInRange p v → (a.insertHintC fuel p v).2.2.cmp ≤ fuel + 4) := by
  have hck := a.hintCheck_iff h p v hp
  simp only [AssocContainer.hintInRange] at hck ⊢
  unfold AssocContainer.insertHintC
  rw [← hck]
  by_cases hr : a.hintCheck p v = true
  · rw [if_pos hr]
    have hr' : a.lower_bound (a.key v) ≤ p ∧ p ≤ a.upper_bound (a.key v) := hck.mp hr
    have he := a.hintEquiv_iff h p v hr'
    have hcond : (decide (a.lower_bound (a.key v) ≤ p) && decide (p ≤ a.upper_bound (a.key v))) = true :=
      by simp [hr']
    rw [AssocContainer.insertHint, if_pos hcond]
    by_cases hu : a.unique = true
    · rw [if_pos hu]
      by_cases heq : a.contains (a.key v) = true
      · have he' : a.hintEquiv p v = true := he.mpr heq
        rw [if_pos (show (decide (a.unique = true) && a.hintEquiv p v) = true from by simp [hu, he']),
          if_pos (show a.contains (a.key v) = true from heq)]
        exact ⟨rfl, rfl, fun _ => by simp [Cost.ofCmp], fun hc => absurd hr (by simp [hc])⟩
      · have he' : a.hintEquiv p v = false := by
          cases hb : a.hintEquiv p v with
          | false => rfl
          | true => exact absurd (he.mp hb) heq
        rw [if_neg (show ¬ (decide (a.unique = true) && a.hintEquiv p v) = true from by simp [hu, he']),
          if_neg (show ¬ a.contains (a.key v) = true from heq)]
        exact ⟨rfl, rfl, fun _ => by simp [Cost.ofCmp], fun hc => absurd hr (by simp [hc])⟩
    · rw [if_neg hu,
        if_neg (show ¬ (decide (a.unique = true) && a.hintEquiv p v) = true from by simp [hu])]
      exact ⟨rfl, rfl, fun _ => by simp [Cost.ofCmp], fun hc => absurd hr (by simp [hc])⟩
  · rw [if_neg hr]
    have hs := (a.insertHint_spec p v).2.2 (fun hh => absurd (hck.mpr hh) hr)
    have hins := a.insertC_spec h v fuel hf
    have hins' := a.insertC_spec' v fuel
    unfold AssocContainer.insertStep at hins'
    rcases hs with ⟨hu, hs⟩ | ⟨hu, hs⟩
    · rw [if_neg (show ¬ a.unique = true from by simp [hu])] at hins' hins
      rw [hs, ← hins.1, ← hins']
      refine ⟨rfl, rfl, fun hc => absurd hc hr, ?_⟩
      simp only [Cost.cmp_add, Cost.ofCmp]
      omega
    · rw [if_pos (show a.unique = true from by simp [hu])] at hins' hins
      rw [hs, ← hins.1, ← hins']
      refine ⟨rfl, rfl, fun hc => absurd hc hr, ?_⟩
      simp only [Cost.cmp_add, Cost.ofCmp]
      omega

end CppStd.Containers.Part02
