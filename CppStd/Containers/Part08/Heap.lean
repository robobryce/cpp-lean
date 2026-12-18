import CppStd.Containers.Part08.Basic

/-!
# Heap algorithms on a sequence ([alg.heap.operations])

`priority_queue` is specified through `make_heap`, `push_heap`, `pop_heap`
and `is_heap` with a comparator `comp`. Those algorithms are owned by
[alg.heap.operations]; this file gives minimal local definitions of them on a
list (the element sequence of the underlying container) and proves the
postcondition that [priqueue.members] relies on: after `push_heap` the
sequence is a heap.
-/

namespace CppStd.Containers.Part08

open scoped List
open List (Perm)

/-! ## Strict weak orders ([alg.sorting]) -/

/-- The assumptions [priqueue.overview]/1 and [priqueue.cons]/1 put on the
comparison object: it defines a strict weak ordering ([alg.sorting]). -/
structure StrictWeakOrder (comp : α → α → Bool) : Prop where
  /-- Irreflexive. -/
  irrefl : ∀ x, comp x x = false
  /-- Transitive. -/
  trans : ∀ x y z, comp x y = true → comp y z = true → comp x z = true
  /-- Incomparability is transitive: if `x ~ y` and `y ~ z` then `x ~ z`,
  where `a ~ b` means neither `comp a b` nor `comp b a`. -/
  incompar : ∀ x y z, comp x y = false ∧ comp y x = false ∧ comp y z = false ∧ comp z y = false →
    comp x z = false ∧ comp z x = false

namespace StrictWeakOrder

variable {α : Type} {comp : α → α → Bool} (H : StrictWeakOrder comp)

/-- Asymmetric (from irreflexivity and transitivity). -/
theorem asymm (H : StrictWeakOrder comp) {x y : α} (h : comp x y = true) : comp y x = false := by
  cases hyx : comp y x with
  | true =>
    have hxx : comp x x = true := StrictWeakOrder.trans H x y x h hyx
    rw [StrictWeakOrder.irrefl H x] at hxx
    exact absurd hxx (by simp)
  | false => rfl

/-- The complement of `comp` is transitive (for a strict weak order). -/
theorem ge_trans (H : StrictWeakOrder comp) {x y z : α} (hxy : comp x y = false) (hyz : comp y z = false) :
    comp x z = false := by
  cases hxz : comp x z with
  | false => rfl
  | true =>
    cases hyx : comp y x with
    | true =>
      have : comp y z = true := StrictWeakOrder.trans H y x z hyx hxz
      rw [hyz] at this; exact absurd this (by simp)
    | false =>
      cases hzy : comp z y with
      | true =>
        have : comp x y = true := StrictWeakOrder.trans H x z y hxz hzy
        rw [hxy] at this; exact absurd this (by simp)
      | false =>
        have h := (StrictWeakOrder.incompar H x y z ⟨hxy, hyx, hyz, hzy⟩).1
        rw [hxz] at h; exact h

end StrictWeakOrder

/-! ## The heap property -/

/-- Index of the parent of child `i` (`i ≥ 1`). -/
def heapParent (i : Nat) : Nat := (i - 1) / 2

/-- `heapParent (i + 1) = i / 2`. -/
theorem heapParent_succ (i : Nat) : heapParent (i + 1) = i / 2 := rfl

/-- A positive index is larger than its parent. -/
theorem heapParent_lt {i : Nat} (h : 0 < i) : heapParent i < i := by
  unfold heapParent; omega

variable {α : Type} {comp : α → α → Bool}

/-- `comp(a[i], a[j])` for in-range indices; `false` if either is out of
range, so an out-of-range index never counts as a violation. -/
def ltAt (comp : α → α → Bool) (a : List α) (i j : Nat) : Bool :=
  match a[i]?, a[j]? with
  | some x, some y => comp x y
  | _, _ => false

theorem ltAt_of_lt (a : List α) (i j : Nat) (hi : i < a.length) (hj : j < a.length) :
    ltAt comp a i j = comp a[i] a[j] := by
  simp only [ltAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

theorem ltAt_true_bounds {a : List α} {x y : Nat} (h : ltAt comp a x y = true) :
    x < a.length ∧ y < a.length := by
  unfold ltAt at h
  cases hx : a[x]? with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some x' =>
    cases hy : a[y]? with
    | none => rw [hx, hy] at h; exact absurd h (by simp)
    | some y' =>
      rw [hx, hy] at h
      simp only [List.getElem?_eq_some_iff] at hx hy
      exact ⟨hx.1, hy.1⟩

/-- Comparisons in range only look at the prefix. -/
theorem ltAt_append_left (a : List α) (b : List α) {i j : Nat} (hi : i < a.length)
    (hj : j < a.length) : ltAt comp (a ++ b) i j = ltAt comp a i j := by
  unfold ltAt
  simp only [List.getElem?_append, hi, hj, ↓reduceIte]

/-- The heap property at index `j` ([alg.heap.operations] `is_heap_until`): the
parent of `j` is not less than `j`. -/
def HeapAt (comp : α → α → Bool) (a : List α) (j : Nat) : Prop := ltAt comp a (heapParent j) j = false

/-- `is_heap(first, last, comp)`: the whole sequence is a heap. -/
def IsHeap (comp : α → α → Bool) (a : List α) : Prop := ∀ j, 0 < j → j < a.length → HeapAt comp a j

/-- The heap property holds at every index except `h` (the "hole"). -/
def HeapExcept (comp : α → α → Bool) (a : List α) (h : Nat) : Prop :=
  ∀ j, 0 < j → j < a.length → j ≠ h → HeapAt comp a j

/-- The children of the hole `h` are not below the parent of `h`: after the
hole is exchanged with its parent, the old parent's value lands on `h` and
must dominate `h`'s children. -/
def ChildrenBelow (comp : α → α → Bool) (a : List α) (h : Nat) : Prop :=
  ∀ k, (k = 2 * h + 1 ∨ k = 2 * h + 2) → k < a.length →
    ltAt comp a (heapParent h) k = false

/-- A hole at the end of the sequence has no children. -/
theorem childrenBelow_ge {a : List α} (h : a.length ≤ 2 * i + 1) : ChildrenBelow comp a i := by
  intro k hk hklen
  rcases hk with hk | hk <;> rw [hk] at hklen <;> omega

/-- An index at or past the end of the sequence has no children inside it. -/
theorem childrenBelow_last {a : List α} (h : a.length ≤ i) : ChildrenBelow comp a i :=
  childrenBelow_ge (by omega)

/-- A heap followed by a new last element satisfies the heap property at
every index but the last. -/
theorem heapExcept_append_last {a : List α} {x : α} (h : IsHeap comp a) :
    HeapExcept comp (a ++ [x]) a.length := by
  intro j hj0 hjlen hne
  have hj : j < a.length := by
    simp only [List.length_append, List.length_singleton] at hjlen; omega
  have hp : heapParent j < a.length := by
    have := heapParent_lt hj0; omega
  unfold HeapAt
  rw [ltAt_append_left a [x] hp hj]
  exact h j hj0 hj

/-! ## Exchanging two elements -/

/-- Exchanges `a[i]` and `a[j]` when both are in range; otherwise `a`. -/
def swapSome (a : List α) (i j : Nat) : List α :=
  match a[i]?, a[j]? with
  | some x, some y => (a.set i y).set j x
  | _, _ => a

theorem length_swapSome (a : List α) (i j : Nat) : (swapSome a i j).length = a.length := by
  unfold swapSome; split <;> simp

theorem getElem?_swapSome (a : List α) {i j : Nat} (hi : i < a.length) (hj : j < a.length)
    (k : Nat) :
    (swapSome a i j)[k]? = if k = i then some a[j] else if k = j then some a[i] else a[k]? := by
  unfold swapSome
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  by_cases hik : k = i
  · subst hik
    by_cases hjk : k = j
    · subst hjk
      simp only [List.getElem?_set, List.length_set, hi, ↓reduceIte]
    · simp only [List.getElem?_set, List.length_set, hi, hj, ↓reduceIte,
        ite_eq_right (Ne.symm hjk)]
  · by_cases hjk : k = j
    · subst hjk
      simp only [List.getElem?_set, List.length_set, hj, ↓reduceIte, ite_eq_right hik]
    · simp only [List.getElem?_set, hi, ↓reduceIte, ite_eq_right hik,
        ite_eq_right (Ne.symm hik), ite_eq_right hjk, ite_eq_right (Ne.symm hjk)]
      done

theorem ltAt_swapSome (a : List α) {i j x y : Nat} (hi : i < a.length) (hj : j < a.length)
    (hx : x < a.length) (hy : y < a.length) :
    ltAt comp (swapSome a i j) x y =
      comp (if x = i then a[j] else if x = j then a[i] else a[x])
        (if y = i then a[j] else if y = j then a[i] else a[y]) := by
  have hxx : (swapSome a i j)[x]? = if x = i then some a[j] else if x = j then some a[i] else some a[x] := by
    rw [getElem?_swapSome a hi hj, List.getElem?_eq_getElem hx]
  have hyy : (swapSome a i j)[y]? = if y = i then some a[j] else if y = j then some a[i] else some a[y] := by
    rw [getElem?_swapSome a hi hj, List.getElem?_eq_getElem hy]
  unfold ltAt
  rw [hxx, hyy]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;>
    by_cases hyi : y = i <;> by_cases hyj : y = j <;> simp_all

/-- After exchanging the hole `h` with its parent `p`, the hole holds the old
parent's value and the parent the old hole's value. -/
theorem ltAt_swapSome_self (a : List α) {p h : Nat} (hp : p < a.length) (hh : h < a.length)
    (hph : p ≠ h) : ltAt comp (swapSome a p h) p h = comp a[h] a[p] := by
  rw [ltAt_swapSome a hp hh hp hh]
  simp only [ite_eq_right (Ne.symm hph), ↓reduceIte]

/-- After exchanging the hole `h` with its parent `p`, an index `x` outside
`{p, h}` holds its old value while `h` holds the old parent's value. -/
theorem ltAt_swapSome_hole (a : List α) {p h : Nat} (hp : p < a.length) (hh : h < a.length)
    {x : Nat} (hx : x < a.length) (hxp : x ≠ p) (hxh : x ≠ h) (hph : p ≠ h) :
    ltAt comp (swapSome a p h) x h = comp a[x] a[p] := by
  rw [ltAt_swapSome a hp hh hx hh]
  simp [hxp, hxh, Ne.symm hph]

/-- After exchanging the hole `h` with its parent `p`, a child `k` of `h`
sees the old parent's value, which now sits on `h`. -/
theorem ltAt_swapSome_atHole (a : List α) {p h : Nat} (hp : p < a.length) (hh : h < a.length)
    {k : Nat} (hk : k < a.length) (hkh : k ≠ h) (hkp : k ≠ p) (hph : p ≠ h) :
    ltAt comp (swapSome a p h) h k = comp a[p] a[k] := by
  rw [ltAt_swapSome a hp hh hh hk]
  simp [hkh, hkp, Ne.symm hph]

/-- After exchanging the hole `h` with its parent `p`, a child `k` of `p`
other than `h` is compared against the old hole's value at `p`. -/
theorem ltAt_swapSome_child (a : List α) {p h : Nat} (hp : p < a.length) (hh : h < a.length)
    {k : Nat} (hk : k < a.length) (hkh : k ≠ h) (hkp : k ≠ p) :
    ltAt comp (swapSome a p h) p k = comp a[h] a[k] := by
  rw [ltAt_swapSome a hp hh hp hk]
  simp [hkh, hkp]

/-- Indices untouched by the exchange compare as before. -/
theorem ltAt_swapSome_other (a : List α) {p h x y : Nat} (hp : p < a.length) (hh : h < a.length)
    (hx : x < a.length) (hy : y < a.length) (hxp : x ≠ p) (hxh : x ≠ h) (hyp : y ≠ p) (hyh : y ≠ h) :
    ltAt comp (swapSome a p h) x y = ltAt comp a x y := by
  rw [ltAt_swapSome a hp hh hx hy, ltAt_of_lt a x y hx hy]
  simp [hxp, hxh, hyp, hyh]

/-! ## `push_heap`: sifting the hole up -/

/-- `push_heap(first, last, comp)` rearranges `[first, last)` so that the
element at `last - 1` is moved up into the heap `[first, last - 1)`: here
the hole `i` is exchanged with its parent while the parent is less than it,
recursively. `siftUpFuel` is the same recursion with an explicit fuel; since
the hole index strictly decreases, any fuel above the hole gives the same
result (`siftUpFuel_fuel`). -/
def siftUpFuel (comp : α → α → Bool) : Nat → List α → Nat → List α
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | f + 1, a, i + 1 =>
    if ltAt comp a (i / 2) (i + 1) then siftUpFuel comp f (swapSome a (i / 2) (i + 1)) (i / 2)
    else a

/-- The result does not depend on the fuel, as long as the fuel exceeds the
hole index. -/
theorem siftUpFuel_fuel (comp : α → α → Bool) :
    ∀ (f : Nat) (f' : Nat) (a : List α) (i : Nat), i < f → i < f' →
      siftUpFuel comp f a i = siftUpFuel comp f' a i := by
  intro f
  induction f with
  | zero => intro f' a i h; omega
  | succ g ih =>
    intro f' a i hg hf'
    match f', i with
    | 0, _ => omega
    | _ + 1, 0 => rfl
    | g' + 1, k + 1 =>
      simp only [siftUpFuel]
      split
      · rw [ih g' _ _ (by omega) (by omega)]
      · rfl

/-- `siftUp` is `siftUpFuel` with just enough fuel. -/
def siftUp (comp : α → α → Bool) (a : List α) (i : Nat) : List α :=
  siftUpFuel comp (i + 1) a i

theorem siftUp_eq_fuel (comp : α → α → Bool) (a : List α) (i : Nat) (f : Nat) (h : i < f) :
    siftUp comp a i = siftUpFuel comp f a i :=
  siftUpFuel_fuel comp (i + 1) f a i (Nat.lt_succ_self i) h

theorem siftUp_zero (comp : α → α → Bool) (a : List α) : siftUp comp a 0 = a := by
  simp [siftUp, siftUpFuel]

theorem siftUp_succ (comp : α → α → Bool) (a : List α) (i : Nat) :
    siftUp comp a (i + 1) =
      (if ltAt comp a (i / 2) (i + 1) then siftUp comp (swapSome a (i / 2) (i + 1)) (i / 2) else a) := by
  rw [siftUp]
  simp only [siftUpFuel]
  split
  · rw [← siftUp_eq_fuel comp _ (i / 2) (i + 1) (by omega)]
  · rfl

theorem siftUp_stop {a : List α} {i : Nat} (h : ltAt comp a (i / 2) (i + 1) = false) :
    siftUp comp a (i + 1) = a := by simp [siftUp_succ, h]

/-- Strong induction on `Nat`. -/
theorem Nat.strongInductionOn {p : Nat → Prop} (ih : ∀ n, (∀ m, m < n → p m) → p n) (n : Nat) :
    p n := by
  induction n using Nat.strongRecOn with
  | _ n ih' => exact ih n ih'

/-- `push_heap` postcondition ([alg.heap.operations]): if every index except
the hole `i` satisfies the heap property and the hole's children are not
below the hole's parent, then sifting the hole up yields a heap. For a hole
at the end of the sequence the second premise is vacuous (`childrenBelow_last`). -/
theorem siftUp_isHeap (H : StrictWeakOrder comp) :
    ∀ (a : List α) (i : Nat), HeapExcept comp a i → ChildrenBelow comp a i →
      IsHeap comp (siftUp comp a i) := by
  intro a i
  revert a
  induction i using Nat.strongInductionOn with
  | _ i ih =>
    intro a hExcept hBelow
    match i with
    | 0 =>
      rw [siftUp_zero]
      intro j hj0 hjlen
      exact hExcept j hj0 hjlen (Nat.ne_of_gt hj0)
    | i + 1 =>
      by_cases hlt : ltAt comp a (i / 2) (i + 1) = true
      · obtain ⟨hp_lt, hh_lt⟩ := ltAt_true_bounds hlt
        rw [siftUp_succ, ite_eq_left hlt]
        have hp_lt' : i / 2 < (swapSome a (i / 2) (i + 1)).length := by
          rw [length_swapSome]; exact hp_lt
        have hh_lt' : i + 1 < (swapSome a (i / 2) (i + 1)).length := by
          rw [length_swapSome]; exact hh_lt
        rw [ltAt_of_lt (a := a) (i / 2) (i + 1) hp_lt hh_lt] at hlt
        -- every index other than the new hole is fine in the exchanged array
        have hExcept' : HeapExcept comp (swapSome a (i / 2) (i + 1)) (i / 2) := by
          intro j hj0 hjlen hne
          have hjlen' : j < a.length := by rw [length_swapSome] at hjlen; exact hjlen
          by_cases hj : j = i + 1
          · -- the old hole now holds the old parent, which is below the hole's value
            subst hj
            unfold HeapAt
            rw [heapParent_succ, ltAt_swapSome_self a hp_lt hh_lt (by omega)]
            exact StrictWeakOrder.asymm H hlt
          · by_cases hq : heapParent j = i / 2
            · -- the sibling of the hole: hole < sibling would give parent < sibling
              have hsib : HeapAt comp a j := hExcept j hj0 hjlen' hj
              unfold HeapAt at hsib ⊢
              rw [hq] at hsib
              rw [hq, ltAt_swapSome_child a hp_lt hh_lt hjlen' hj (by omega)]
              rw [ltAt_of_lt (a := a) (i / 2) j hp_lt hjlen'] at hsib
              by_cases hc : comp a[i + 1] a[j] = true
              · rw [StrictWeakOrder.trans H (a[i / 2]) (a[i + 1]) (a[j]) hlt hc] at hsib; exact absurd hsib (by simp)
              · exact Bool.not_eq_true _ |>.mp hc
            · by_cases hq2 : heapParent j = i + 1
              · -- a child of the hole: the old parent now sits on the hole and dominates it
                unfold HeapAt
                rw [hq2, ltAt_swapSome_atHole a hp_lt hh_lt hjlen' hj (by omega) (by omega)]
                have hb := hBelow j (by unfold heapParent at hq2; omega) hjlen'
                rwa [heapParent_succ, ltAt_of_lt (a := a) _ _ hp_lt hjlen'] at hb
              · -- untouched index
                unfold HeapAt
                have hpj : heapParent j < a.length := by
                  have := heapParent_lt hj0; omega
                rw [ltAt_swapSome_other a hp_lt hh_lt hpj hjlen' hq hq2 hne hj]
                exact hExcept j hj0 hjlen' hj

        -- the children of the new hole are not below the new hole's parent
        have hBelow' : ChildrenBelow comp (swapSome a (i / 2) (i + 1)) (i / 2) := by
          intro k hk hklen
          have hklen' : k < a.length := by rw [length_swapSome] at hklen; exact hklen
          by_cases hkp : i / 2 = 0
          · -- the new hole is the root; its parent index is itself, holding the old hole's value
            have hpar : heapParent (i / 2) = i / 2 := by rw [hkp, heapParent, Nat.zero_sub, Nat.zero_div]
            have hk12 : k = 1 ∨ k = 2 := by simpa [hkp] using hk
            have hkne : k ≠ i / 2 := by
              intro h; rw [hkp] at h; omega
            rw [hpar, ltAt_swapSome a hp_lt hh_lt hp_lt hklen']
            simp only [hkne, ↓reduceIte]
            by_cases hke : k = i + 1
            · -- the old root's value sits here, below the old hole's value
              simp only [hke, ↓reduceIte]
              exact StrictWeakOrder.asymm H hlt
            · simp only [hke, ↓reduceIte]
              -- an untouched child of the root: heap at k in a, and root < hole
              have hkk : HeapAt comp a k := hExcept k (by omega) hklen' hke
              unfold HeapAt at hkk
              have hp0 : heapParent k = i / 2 := by
                rcases hk12 with h | h <;> subst h <;> rw [hkp, heapParent] <;> decide
              rw [hp0, ltAt_of_lt (a := a) (i / 2) k hp_lt hklen'] at hkk
              by_cases hc : comp a[i + 1] a[k] = true
              · rw [StrictWeakOrder.trans H (a[i / 2]) (a[i + 1]) (a[k]) hlt hc] at hkk
                exact absurd hkk (by simp)
              · exact Bool.not_eq_true _ |>.mp hc
          · -- the new hole p has a parent g < p, untouched by the exchange
            have hg : heapParent (i / 2) < i / 2 := heapParent_lt (by omega)
            by_cases hke : k = i + 1
            · have hgp : heapParent (i / 2) < a.length := by
                have := heapParent_lt (i := i / 2) (by omega); omega
              have hne1 : heapParent (i / 2) ≠ i / 2 := by
                intro h; have := heapParent_lt (i := i / 2) (by omega); rw [← h] at this; omega
              have hne2 : heapParent (i / 2) ≠ i + 1 := by
                have := heapParent_lt (i := i / 2) (by omega); omega
              have hkne : k ≠ i / 2 := by rw [hke]; omega
              rw [ltAt_swapSome a hp_lt hh_lt hgp hklen', ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hkne]
              simp only [hke, ↓reduceIte]
              rw [← @ltAt_of_lt α comp a (heapParent (i / 2)) (i / 2) hgp hp_lt]
              exact hExcept (i / 2) (by omega) hp_lt (by omega)
            · have hgp : heapParent (i / 2) < a.length := by
                have := heapParent_lt (i := i / 2) (by omega); omega
              have hkk : HeapAt comp a k := hExcept k (by omega) hklen' (by omega)
              unfold HeapAt at hkk
              have hqk : heapParent k = i / 2 := by
                rcases hk with h | h <;> unfold heapParent <;> omega
              rw [hqk] at hkk
              -- the hole's parent g and k are both untouched by the exchange
              have hne1 : heapParent (i / 2) ≠ i / 2 := by
                intro h; have := heapParent_lt (i := i / 2) (by omega); rw [← h] at this; omega
              have hne2 : heapParent (i / 2) ≠ i + 1 := by
                have := heapParent_lt (i := i / 2) (by omega); omega
              have hkne : k ≠ i / 2 := by unfold heapParent at hqk; omega
              rw [ltAt_swapSome a hp_lt hh_lt hgp hklen', ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hkne, ite_eq_right hke]
              have hpq : HeapAt comp a (i / 2) := hExcept (i / 2) (by omega) hp_lt (by omega)
              unfold HeapAt at hpq
              rw [ltAt_of_lt (a := a) (heapParent (i / 2)) (i / 2) hgp hp_lt] at hpq
              rw [ltAt_of_lt (a := a) (i / 2) k hp_lt hklen'] at hkk
              exact StrictWeakOrder.ge_trans H hpq hkk
        exact ih (i / 2) (by omega) _ hExcept' hBelow'
      · have hfalse : ltAt comp a (i / 2) (i + 1) = false := by
          cases hl : ltAt comp a (i / 2) (i + 1) with
          | true => exact absurd hl hlt
          | false => rfl
        rw [siftUp_stop hfalse]
        intro j hj0 hjlen
        by_cases hj : j = i + 1
        · subst hj; unfold HeapAt; rw [heapParent_succ]; exact hfalse
        · exact hExcept j hj0 hjlen hj

/-- `push_heap(first, last, comp)` on a sequence whose last element is the
newly added one. -/
def pushHeap (comp : α → α → Bool) (a : List α) : List α := siftUp comp a (a.length - 1)

/-- `push_heap(first, last, comp)`: precondition `is_heap(first, last - 1)`,
postcondition `is_heap(first, last)`. -/
theorem pushHeap_isHeap (H : StrictWeakOrder comp) {a : List α} {x : α}
    (h : IsHeap comp a) : IsHeap comp (pushHeap comp (a ++ [x])) := by
  have hl : (a ++ [x]).length - 1 = a.length := by simp [List.length_append]
  have hcb : ChildrenBelow comp (a ++ [x]) ((a ++ [x]).length - 1) :=
    childrenBelow_ge (by simp only [List.length_append, List.length_singleton]; omega)
  rw [hl] at hcb
  unfold pushHeap
  rw [hl]
  exact siftUp_isHeap H _ _ (heapExcept_append_last h) hcb

/-! ## `make_heap`: building a heap from a sequence -/

/-- `make_heap(first, last, comp)`: the elements are arranged into a heap.
Here it is computed as the fold of `push_heap` over the elements, which is
one admissible implementation ([alg.heap.operations]). -/
def makeHeap (comp : α → α → Bool) (l : List α) : List α :=
  l.foldl (fun acc x => pushHeap comp (acc ++ [x])) []

/-! ## `pop_heap`: removing the top of the heap -/

/-- `pop_heap(first, last, comp)` followed by `pop_back()`: the element at
the top is removed and the remaining elements are rearranged into a heap.
Here the rearrangement is `make_heap` on the remaining elements, which
satisfies the effects of `pop_heap` "as if by". -/
def popHeap (comp : α → α → Bool) (a : List α) : List α := makeHeap comp a.tail

/-- Placing the element at `j` at the front and `z` at position `j`
permutes `z :: l`. -/
theorem cons_set_perm [DecidableEq α] : ∀ (l : List α) (j : Nat) (z : α),
    (hj : j < l.length) → l[j] :: l.set j z ~ z :: l := by
  intro l
  induction l with
  | nil => intro j z h; simp at h
  | cons w m ih =>
    intro j z hj
    match j with
    | 0 =>
      show w :: z :: m ~ z :: w :: m
      exact List.Perm.swap' z w (List.Perm.refl m)
    | j + 1 =>
      have hmj : j < m.length := by simp at hj; omega
      rw [List.set_cons_succ]
      show m[j] :: w :: m.set j z ~ z :: w :: m
      exact ((List.Perm.swap' w m[j] (List.Perm.refl _)).trans
        ((List.perm_cons w).2 (ih j z hmj))).trans (List.Perm.swap' z w (List.Perm.refl m))

/-- Exchanging two elements permutes the sequence. -/
theorem swapSome_perm [DecidableEq α] (a : List α) (i j : Nat) : swapSome a i j ~ a := by
  have swap_perm : ∀ (l : List α) (i j : Nat), (hi : i < l.length) → (hj : j < l.length) →
      (l.set i l[j]).set j l[i] ~ l := by
    intro l
    induction l with
    | nil => intro i j h; simp at h
    | cons z m ih =>
      intro i j hi hj
      have hlen : (z :: m).length = m.length + 1 := rfl
      rw [hlen] at hi hj
      match i, j with
      | 0, 0 =>
        rw [show (z :: m)[0] = z from rfl, List.set_set]
        exact List.Perm.of_eq rfl
      | 0, j + 1 =>
        rw [show (z :: m)[0] = z from rfl, show (z :: m)[j + 1] = m[j] from rfl,
          List.set_cons_zero, List.set_cons_succ]
        exact cons_set_perm m j z (by omega)
      | i + 1, 0 =>
        rw [List.set_comm _ _ (by omega)]
        rw [show (z :: m)[0] = z from rfl, show (z :: m)[i + 1] = m[i] from rfl,
          List.set_cons_zero, List.set_cons_succ]
        exact cons_set_perm m i z (by omega)
      | i + 1, j + 1 =>
        rw [show (z :: m)[i + 1] = m[i] from rfl, show (z :: m)[j + 1] = m[j] from rfl,
          List.set_cons_succ, List.set_cons_succ]
        exact (List.perm_cons z).2 (ih i j (by omega) (by omega))
  unfold swapSome
  split
  · rename_i hi hj
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj, hy⟩ := List.getElem?_eq_some_iff.mp hj
    rw [← hx, ← hy]
    exact swap_perm a i j hi hj
  · exact List.Perm.refl a

/-- `siftUpFuel` only rearranges elements. -/
theorem siftUpFuel_perm [DecidableEq α] (comp : α → α → Bool) :
    ∀ (f : Nat) (a : List α) (i : Nat), siftUpFuel comp f a i ~ a := by
  intro f
  induction f with
  | zero => intro a i; exact List.Perm.refl a
  | succ g ih =>
    intro a i
    match i with
    | 0 => exact List.Perm.refl a
    | i + 1 =>
      simp only [siftUpFuel]
      split
      · exact List.Perm.trans (ih _ _) (swapSome_perm a (i / 2) (i + 1))
      · exact List.Perm.refl a

/-- `push_heap` only rearranges elements. -/
theorem pushHeap_perm [DecidableEq α] (comp : α → α → Bool) (a : List α) :
    pushHeap comp a ~ a :=
  siftUpFuel_perm comp (a.length - 1 + 1) a (a.length - 1)

/-- Folding `push_heap` over `l` starting from a heap-shaped prefix `acc`
rearranges `acc ++ l`. -/
theorem foldl_pushHeap_perm [DecidableEq α] (comp : α → α → Bool) :
    ∀ (l acc : List α), l.foldl (fun acc x => pushHeap comp (acc ++ [x])) acc ~ acc ++ l := by
  intro l
  induction l with
  | nil => intro acc; show acc ~ acc ++ []; exact List.Perm.of_eq (List.append_nil acc).symm
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons]
    refine (ih _).trans ((pushHeap_perm comp _).append_right l) |>.trans ?_
    exact List.Perm.of_eq (List.append_assoc acc [x] l)

/-- `make_heap` only rearranges elements. -/
theorem makeHeap_perm [DecidableEq α] (comp : α → α → Bool) (l : List α) :
    makeHeap comp l ~ l := by
  unfold makeHeap
  exact (foldl_pushHeap_perm comp l []).trans (List.Perm.of_eq (List.nil_append l))

/-- `pop_heap` followed by `pop_back` only drops the top element. -/
theorem popHeap_perm [DecidableEq α] (comp : α → α → Bool) (a : List α) :
    popHeap comp a ~ a.tail := makeHeap_perm comp a.tail

/-- Folding `push_heap` over `l` starting from a heap yields a heap. -/
theorem foldl_pushHeap_isHeap (H : StrictWeakOrder comp) :
    ∀ (l acc : List α), IsHeap comp acc → IsHeap comp (l.foldl (fun acc x => pushHeap comp (acc ++ [x])) acc) := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih =>
    intro acc h
    rw [List.foldl_cons]
    exact ih _ (pushHeap_isHeap H h)

/-- `make_heap` yields a heap. -/
theorem makeHeap_isHeap (H : StrictWeakOrder comp) (l : List α) :
    IsHeap comp (makeHeap comp l) := by
  unfold makeHeap
  refine foldl_pushHeap_isHeap H l [] ?_
  intro j _ hj; simp at hj

/-- `pop_heap` followed by `pop_back` leaves a heap. -/
theorem popHeap_isHeap (H : StrictWeakOrder comp) (a : List α) : IsHeap comp (popHeap comp a) :=
  makeHeap_isHeap H a.tail

/-- The top of a heap is maximal: no element is greater than `a[0]`, i.e.
`comp(a[0], a[j])` is `false` for every `j`. -/
theorem IsHeap_top_max (H : StrictWeakOrder comp) {a : List α} (h : IsHeap comp a) :
    ∀ j, 0 < j → (hj : j < a.length) → (h0 : 0 < a.length) → ltAt comp a 0 j = false := by
  intro j
  induction j using Nat.strongInductionOn with
  | _ j ih =>
    intro hj0 hj h0
    have hpj : heapParent j < j := heapParent_lt hj0
    have hplen : heapParent j < a.length := by omega
    have hl := h j hj0 hj
    unfold HeapAt at hl
    rw [ltAt_of_lt (a := a) 0 j h0 hj]
    by_cases hpz : heapParent j = 0
    · rw [hpz] at hl
      rw [ltAt_of_lt (a := a) 0 j h0 hj] at hl
      exact hl
    · rw [ltAt_of_lt (a := a) (heapParent j) j hplen hj] at hl
      have hp0 := ih (heapParent j) hpj (Nat.pos_of_ne_zero hpz) hplen h0
      rw [ltAt_of_lt (a := a) 0 (heapParent j) h0 hplen] at hp0
      exact StrictWeakOrder.ge_trans H hp0 hl

/-- `make_heap` and `push_heap` do not change the length. -/
theorem makeHeap_length [DecidableEq α] (comp : α → α → Bool) (l : List α) :
    (makeHeap comp l).length = l.length := (makeHeap_perm comp l).length_eq

theorem pushHeap_length [DecidableEq α] (comp : α → α → Bool) (a : List α) :
    (pushHeap comp a).length = a.length := (pushHeap_perm comp a).length_eq

/-! ## Checks -/

section Checks

/-- `less<int>`. -/
def ltInt : Int → Int → Bool := fun a b => decide (a < b)

#guard (makeHeap ltInt [1, 2, 3, 4, 5, 6, 7, 8, 9, 10])[0]! == 10
#guard (makeHeap ltInt [1, 2, 3]).length == 3
#guard (pushHeap ltInt ([1, 2] ++ [5]))[0]! == 5
#guard (popHeap ltInt (makeHeap ltInt [1, 2, 3, 4, 5])).length == 4
#guard (popHeap ltInt (makeHeap ltInt [1, 2, 3, 4, 5]))[0]! == 4
#guard (popHeap ltInt (makeHeap ltInt [])).isEmpty

end Checks

end CppStd.Containers.Part08
