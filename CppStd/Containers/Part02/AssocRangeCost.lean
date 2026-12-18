import CppStd.Containers.Part02.AssocCost

/-!
# Associative containers: total cost of range insertion and merge

Helper module for unit `containers-02`. The complexity column of
[associative.reqmts.general] gives `N log(size + N)` comparisons for
`a.insert(i, j)` (/21, /24, /25) and for `a.merge(a2)` (/29), where `N` is the
number of inserted elements. Here range insertion is computed with a cost
accumulator and the total number of comparisons is bounded by
`N · (⌈log₂(size + N)⌉ + 2)`, each step using the binary-search bound of
`AssocContainer.insertC_spec`.
-/

namespace CppStd.Containers.Part02

open List

/-- The intermediate containers of `a.insert(i, j)` grow by at most one element
per inserted element. -/
theorem AssocContainer.insertRange_length_le (a : AssocContainer κ V) : ∀ l : List V,
    ((a.insertRange l).elems.length) ≤ a.elems.length + l.length := by
  intro l
  induction l generalizing a with
  | nil => simp [AssocContainer.insertRange]
  | cons v l ih =>
      rw [AssocContainer.insertRange_cons]
      have h1 := AssocContainer.insertStep_length_le a v
      have h2 := ih (AssocContainer.insertStep a v)
      simp only [List.length_cons]
      omega

theorem lower_boundC_destroyed (a : AssocContainer κ V) (fuel : Nat) (k : κ) :
    (a.lower_boundC fuel k).2.destroyed = 0 := rfl

theorem upper_boundC_destroyed (a : AssocContainer κ V) (fuel : Nat) (k : κ) :
    (a.upper_boundC fuel k).2.destroyed = 0 := rfl

/-- Binary search destroys no elements. -/
theorem findC_destroyed (a : AssocContainer κ V) (fuel : Nat) (k : κ) :
    (a.findC fuel k).2.destroyed = 0 := by
  unfold AssocContainer.findC
  split
  · rename_i v hv
    cases hb : a.keyEqb k v with
    | true =>
        rw [if_pos rfl]
        simp [Cost.destroyed_add, Cost.ofCmp, lower_boundC_destroyed]
    | false =>
        rw [if_neg (by simp)]
        simp [Cost.destroyed_add, Cost.ofCmp, lower_boundC_destroyed]
  · simp [lower_boundC_destroyed]

/-- `a.insert(i, j)`: insert each element in turn, accumulating the comparison
count of `insert` and the number of elements destroyed. -/
def AssocContainer.insertRangeC (fuel : Nat) (a : AssocContainer κ V) : List V → AssocContainer κ V × Cost
  | [] => (a, Cost.ofCmp 0)
  | v :: l =>
      let r := ((a.insertC fuel v).2.1).insertRangeC fuel l
      (r.1, (a.insertC fuel v).2.2.add r.2)

theorem insertRangeC_nil (fuel : Nat) (a : AssocContainer κ V) :
    a.insertRangeC fuel [] = (a, Cost.ofCmp 0) := rfl

theorem insertRangeC_cons (fuel : Nat) (a : AssocContainer κ V) (v : V) (l : List V) :
    (a.insertRangeC fuel (v :: l)).1 = (((a.insertC fuel v).2.1).insertRangeC fuel l).1 ∧
    (a.insertRangeC fuel (v :: l)).2 =
      (a.insertC fuel v).2.2.add (((a.insertC fuel v).2.1).insertRangeC fuel l).2 := ⟨rfl, rfl⟩

/-- The container produced by the costed range insertion is `a.insert(i, j)`. -/
theorem AssocContainer.insertRangeC_eq (fuel : Nat) : ∀ (a : AssocContainer κ V) (l : List V),
    (a.insertRangeC fuel l).1 = a.insertRange l := by
  intro a l
  induction l generalizing a with
  | nil => rfl
  | cons v l ih =>
      obtain ⟨h1, _⟩ := insertRangeC_cons fuel a v l
      rw [h1, ih ((a.insertC fuel v).2.1), a.insertC_spec' v fuel, AssocContainer.insertRange_cons]

/-- [associative.reqmts.general]/21, /24, /25 (Complexity: `N log(size + N)`):
inserting `l` into an ordered container `a` whose final size is below `2^fuel`
uses at most `|l| · (fuel + 2)` comparisons and destroys no elements. -/
theorem AssocContainer.insertRangeC_spec (a : AssocContainer κ V) (h : a.InOrder) (fuel : Nat) :
    ∀ l : List V, a.elems.length + l.length < 2 ^ fuel →
      ((a.insertRangeC fuel l).2).cmp ≤ l.length * (fuel + 2) ∧
      ((a.insertRangeC fuel l).2).destroyed = 0 := by
  intro l
  induction l generalizing a with
  | nil => intro _; exact ⟨Nat.zero_le _, rfl⟩
  | cons v l ih =>
      intro hf
      simp only [List.length_cons] at hf
      obtain ⟨e1, e2⟩ := insertRangeC_cons fuel a v l
      rw [e2]
      have hfuel : a.elems.length < 2 ^ fuel := by
        have := a.insertRange_length_le (v :: l)
        simp only [List.length_cons] at this
        omega
      have hcost := (a.insertC_spec h v fuel hfuel).2
      have horder : ((a.insertC fuel v).2.1).InOrder := by
        have h1 : ((a.insertC fuel v).2.1) = a.insertRange [v] := by
          rw [a.insertC_spec' v fuel, AssocContainer.insertRange_cons]
          rfl
        rw [h1]
        exact a.insertRange_inOrder h [v]
      have hlen : ((a.insertC fuel v).2.1).elems.length + l.length < 2 ^ fuel := by
        rw [a.insertC_spec' v fuel]
        have h1 := AssocContainer.insertStep_length_le a v
        omega
      obtain ⟨h1, h2⟩ := ih _ horder hlen
      have h0 : (a.insertC fuel v).2.2.destroyed = 0 := by
        rw [AssocContainer.insertC]
        split
        · exact findC_destroyed a fuel (a.key v)
        · exact upper_boundC_destroyed a fuel (a.key v)
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons]
        rw [Cost.cmp_add, Nat.add_mul]
        omega
      · rw [Cost.destroyed_add, h0, h2]

/-- [associative.reqmts.general]/29 (`a.merge(a2)`, Complexity: `N log(size + N)`
with `N` the size of `a2`): the cost of merging is the cost of inserting the
transferred elements; with unique keys those are the elements of `a2` whose
key is absent from `a`. -/
def AssocContainer.mergeC (fuel : Nat) (a a2 : AssocContainer κ V) :
    (AssocContainer κ V × AssocContainer κ V) × Cost :=
  let r := a.insertRangeC fuel
    (if a.unique = true then a2.elems.filter (fun v => !a.contains (a.key v)) else a2.elems)
  let a2' : AssocContainer κ V :=
    if a.unique = true then { a2 with elems := a2.elems.filter (fun v => a.contains (a.key v)) }
    else { a2 with elems := [] }
  ((r.1, a2'), r.2)

/-- `mergeC` computes `a.merge(a2)`. -/
theorem AssocContainer.mergeC_eq (a a2 : AssocContainer κ V) (fuel : Nat) :
    (a.mergeC fuel a2).1 = a.merge a2 := by
  rw [AssocContainer.mergeC, AssocContainer.merge]
  split
  · have h := (insertRangeC_eq fuel a (a2.elems.filter (fun v => !a.contains (a.key v)))).symm
    rw [← h]
  · have h := (insertRangeC_eq fuel a a2.elems).symm
    rw [← h]

/-- The number of comparisons of `a.merge(a2)` is at most `N · (⌈log₂(size + N)⌉ + 2)`,
where `N = |a2|`: at most `N` elements are transferred and no element is
destroyed by the insertion. -/
theorem AssocContainer.mergeC_spec (a a2 : AssocContainer κ V) (h : a.InOrder) (fuel : Nat)
    (hf : a.elems.length + a2.elems.length < 2 ^ fuel) :
    ((a.mergeC fuel a2).2).cmp ≤ a2.elems.length * (fuel + 2) ∧
      ((a.mergeC fuel a2).2).destroyed = 0 := by
  rw [AssocContainer.mergeC]
  split
  · rename_i hu
    have hle : (a2.elems.filter (fun v => !a.contains (a.key v))).length ≤ a2.elems.length :=
      List.length_filter_le _ _
    have hf' : a.elems.length + (a2.elems.filter (fun v => !a.contains (a.key v))).length < 2 ^ fuel := by
      omega
    obtain ⟨h1, h2⟩ := a.insertRangeC_spec h fuel _ hf'
    exact ⟨Nat.le_trans h1 (Nat.mul_le_mul_right (fuel + 2) hle), h2⟩
  · rename_i hu
    exact a.insertRangeC_spec h fuel a2.elems hf

end CppStd.Containers.Part02
