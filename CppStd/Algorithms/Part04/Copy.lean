import CppStd.Algorithms.Part04.Common

/-!
# [alg.copy] Copy

`std::copy`, `std::copy` with an execution policy, `std::copy_n`, `std::copy_if`
and `std::copy_backward`, with their `ranges` overloads.

Each algorithm is given as: the number `N` of elements assigned ([alg.copy]/1),
its preconditions, the values written (the Effects), the returned value and
the number of assignments (Complexity). The parallel overloads take the
output range's capacity `cap = result_last - result` as an explicit bound; the
plain overloads are the instance `cap = last - first` (the draft sets
`result_last = result + (last - first)` for them).
-/

namespace CppStd.Algorithms.Part04

/-! ## copy -/

/-- [alg.copy]/1, [alg.copy]/7: `N = min(last - first, result_last - result)`.
For the overloads without `result_last`, `result_last = result + (last - first)`
so `N = last - first` ([alg.copy]/1). -/
def copyN (src : Range α) (cap : Nat) : Nat := min src.length cap

theorem copyN_plain (src : Range α) : copyN src src.length = src.length :=
  Nat.min_eq_left (Nat.le_refl _)

/-- [alg.copy]/3, [alg.copy]/8 (Effects): for each non-negative integer
`n < N`, performs `*(result + n) = *(first + n)`; the assignment of a source
value is `as`. The written values, in address order. -/
def copyWrites (as : Assign α β) (src : Range α) (cap : Nat) : List β :=
  (src.elems.take (copyN src cap)).map as

/-- The Effects elementwise: exactly `N` values are written and the `i`th is
`*(first + i)`. -/
theorem copyWrites_writes (as : Assign α β) (src : Range α) (cap : Nat) :
    WritesAt (copyN src cap) (fun i => (src.get? i).map as) (copyWrites as src cap) := by
  refine ⟨by simp [copyWrites, List.length_map, copyN, Range.length, Nat.min_assoc, Nat.min_comm], ?_⟩
  intro i hi
  rw [copyWrites, List.getElem?_map, List.getElem?_take]
  have : i < copyN src cap := hi
  rw [if_pos this]
  rfl

/-- [alg.copy]/5, [alg.copy]/10 (Complexity): exactly `N` assignments. -/
theorem copyWrites_length (as : Assign α β) (src : Range α) (cap : Nat) :
    (copyWrites as src cap).length = copyN src cap := (copyWrites_writes as src cap).1

/-- [alg.copy]/2, [alg.copy]/9 (Preconditions): `result` is not in
`\range{first}{last}`, resp. the ranges `\range{first}{last}` and
`\range{result}{result + N}` do not overlap. -/
def copyPre (src : Range α) (out : Out β) (cap : Nat) : Prop :=
  src.disjointWith out.result (copyN src cap)

theorem copyPre_of_plain (src : Range α) (out : Out β) (cap : Nat) (hn : 0 < copyN src cap)
    (h : copyPre src out cap) : src.notIn out.result := Range.notIn_of_disjoint src out.result _ hn h

/-- The precondition of the plain overloads does not imply non-overlap of the
whole written range when `result < first`: for `result = first - 1` and
`last - first > 1` the ranges `\range{first}{last}` and `\range{result}{result + N}`
overlap, although `result` is not in `\range{first}{last}`. -/
theorem copyPrePlain_not_disjoint (src : Range α) (hlen : 1 < src.length) :
    src.notIn (src.first - 1) ∧ ¬ src.disjointWith (src.first - 1) src.length := by
  simp only [Range.notIn, Range.disjointWith, Range.last, Range.length]
  have h1 : (1 : Int) < src.elems.length := by exact_mod_cast hlen
  have h2 := Int.natCast_nonneg src.elems.length
  refine ⟨Or.inl (by omega), fun h => ?_⟩
  rcases h with h | h
  · omega
  · omega

/-- The post-state of the output range: the written values replace the first
`N` elements and the rest is unchanged ([alg.copy]/3). -/
theorem copy_post (as : Assign α β) (src : Range α) (out : Out β) (o' : Out β)
    (hcap : copyN src out.cap ≤ out.cap) :
    WritesTo out (copyN src out.cap) (fun i => (src.get? i).map as) o' ↔
      o' = out.write (copyWrites as src out.cap) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [WritesAt.unique hw (copyWrites_writes as src out.cap)]
  · intro h
    exact ⟨_, copyWrites_writes as src out.cap, h⟩

/-- [alg.copy]/4, [alg.copy]/9 (Returns): `result + N` for the overloads in
namespace `std`. -/
def copyReturnStd (out : Out β) (N : Nat) : Int := out.result + N

/-- [alg.copy]/4, [alg.copy]/9 (Returns) for the overloads in namespace
`ranges`: `{last, result + N}`; for the parallel overload `{first + N, result + N}`. -/
def copyReturnRanges (src : Range α) (out : Out β) (cap : Nat) : InOutResult :=
  ⟨src.first + copyN src cap, out.result + copyN src cap⟩

/-- For the plain overloads the returned input iterator is `last`. -/
theorem copyReturnRanges_plain (src : Range α) (out : Out β) :
    (copyReturnRanges src out src.length).in = src.last := by
  simp [copyReturnRanges, copyN_plain, Range.last]

/-- If fewer than `last - first` elements are copied, the returned input
iterator is `first + N`, strictly before `last`. -/
theorem copyReturnRanges_truncated (src : Range α) (out : Out β) (cap : Nat)
    (h : cap < src.length) : (copyReturnRanges src out cap).in = src.first + cap ∧
      (copyReturnRanges src out cap).in < src.last := by
  rw [copyReturnRanges, copyN, Nat.min_eq_right (show cap ≤ src.length from Nat.le_of_lt h)]
  refine ⟨rfl, ?_⟩
  have h1 := Int.natCast_nonneg cap
  have h2 := Int.natCast_nonneg src.length
  simp only [Range.last]
  omega

#guard copyWrites id (Range.ofList [1, 2, 3]) 5 = [1, 2, 3]
#guard copyWrites id (Range.ofList [1, 2, 3]) 2 = [1, 2]
#guard (copyReturnRanges (Range.ofList [1, 2, 3]) { result := 10, elems := [0, 0] } 5).in = 3

/-! ## copy_n -/

/-- [alg.copy]/11: `M = max(0, n)`. -/
def copyNM (n : Int) : Nat := (max 0 n).toNat

theorem copyNM_nonneg (n : Int) : 0 ≤ n → copyNM n = n.toNat := by
  intro h
  rw [copyNM, Int.max_eq_right h]

/-- [alg.copy]/12, [alg.copy]/13: `result_last = result + M` for the overloads
with no parameter `result_last`, and `N = min(result_last - result, M)`. -/
def copyNN (n : Int) (cap : Nat) : Nat := min cap (copyNM n)

theorem copyNN_plain (n : Int) : copyNN n (copyNM n) = copyNM n := Nat.min_eq_right (Nat.le_refl _)

/-- [alg.copy]/14, [alg.copy]/15 (Effects): for each non-negative integer
`i < N`, performs `*(result + i) = *(first + i)`. -/
def copyNWrites (as : Assign α β) (src : Range α) (n : Int) (cap : Nat) : List β :=
  copyWrites as src (copyNN n cap)

theorem copyNWrites_writes (as : Assign α β) (src : Range α) (n : Int) (cap : Nat) :
    WritesAt (copyN src (copyNN n cap)) (fun i => (src.get? i).map as) (copyNWrites as src n cap) :=
  copyWrites_writes as src (copyNN n cap)

theorem copyN_min (src : Range α) (cap : Nat) : copyN src cap = min cap src.length := Nat.min_comm _ _

theorem copyNN_le_length (src : Range α) (n : Int) (cap : Nat) :
    copyNN n cap ≤ src.length → copyN src (copyNN n cap) = copyNN n cap := fun h => by
  unfold copyN
  exact Nat.min_eq_right (h : copyNN n cap ≤ src.length)

/-- The number of assignments is `min(M, result_last - result, last - first)`
(and the draft's `N = min(result_last - result, M)` counts assignments through
`result` only; positions beyond `last` are not read). -/
theorem copyNWrites_length (as : Assign α β) (src : Range α) (n : Int) (cap : Nat) :
    (copyNWrites as src n cap).length = copyN src (copyNN n cap) :=
  copyWrites_length as src (copyNN n cap)

/-- [alg.copy]/14 (Mandates): the type `Size` is convertible to an integral
type; violation makes the program ill-formed. -/
def copyNMandate (env : EntityId → Bool) (size : QualType) : Requirement :=
  makeMandate (ConvertibleToIntegral env size = true)

/-- [alg.copy]/16, [alg.copy]/17 (Returns): `result + N` for `std`;
`{first + N, result + N}` for `ranges`. -/
def copyNReturnRanges (src : Range α) (out : Out β) (n : Int) (cap : Nat) : InOutResult :=
  copyReturnRanges src out (copyNN n cap)

#guard copyNWrites id (Range.ofList [1, 2, 3]) 2 10 = [1, 2]
#guard copyNWrites id (Range.ofList [1, 2, 3]) 5 2 = [1, 2]
#guard copyNWrites id (Range.ofList [1, 2, 3]) (-3) 10 = []

/-! ## copy_if -/

/-- [alg.copy]/16: `M` is the number of iterators `i` in `\range{first}{last}`
for which `E(i) = bool(pred(*i))` holds. -/
def copyIfM (p : α → Bool) (src : Range α) : Nat := (src.elems.filter p).length

/-- [alg.copy]/16: `result_last = result + M` for the overloads with no
parameter `result_last` or `result_r`, and `N = min(M, result_last - result)`. -/
def copyIfN (p : α → Bool) (src : Range α) (cap : Nat) : Nat := min cap (copyIfM p src)

theorem copyIfN_plain (p : α → Bool) (src : Range α) :
    copyIfN p src (copyIfM p src) = copyIfM p src := Nat.min_eq_right (Nat.le_refl _)

/-- [alg.copy]/18 (Effects): copies the first `N` elements referred to by `i`
in `\range{first}{last}` for which `E(i)` is true. Also returns the number of
elements examined, i.e. applications of `pred`. -/
def copyIf (p : α → Bool) (as : Assign α β) (src : Range α) (cap : Nat) : List β × Nat :=
  selectTake p as cap src.elems

theorem copyIf_writes (p : α → Bool) (as : Assign α β) (src : Range α) (cap : Nat) :
    WritesAt (copyIfN p src cap)
      (fun i => ((src.elems.filter p)[i]?).map as) (copyIf p as src cap).1 := by
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [copyIf, selectTake.writes_eq, List.length_map, List.length_take, copyIfN, copyIfM]
  · rw [copyIf, selectTake.writes_eq, List.getElem?_map, List.getElem?_take]
    have : i < min cap (copyIfM p src) := hi
    rw [if_pos (by omega : i < cap)]

/-- The `k`-th written value is the `k`-th element satisfying `pred`, in
order. -/
theorem copyIf_writes_eq (p : α → Bool) (as : Assign α β) (src : Range α) (cap : Nat) :
    (copyIf p as src cap).1 = ((src.elems.filter p).take (copyIfN p src cap)).map as := by
  rw [copyIf, selectTake.writes_eq, copyIfN, copyIfM, List.take_min_length]

/-- [alg.copy]/20 (Complexity): at most `last - first` applications of the
predicate: one per examined element, and no element is examined twice. -/
theorem copyIf_apps_le (p : α → Bool) (as : Assign α β) (src : Range α) (cap : Nat) :
    (copyIf p as src cap).2 ≤ src.length := selectTake.apps_le_length p as cap src.elems

theorem copyIf_apps_ge (p : α → Bool) (as : Assign α β) (src : Range α) (cap : Nat) :
    (copyIf p as src cap).1.length ≤ (copyIf p as src cap).2 := selectTake.apps_ge_writes p as cap src.elems

/-- The algorithm stops when the output is full or the input is exhausted. -/
theorem copyIf_stops (p : α → Bool) (as : Assign α β) (src : Range α) (cap : Nat) :
    (copyIf p as src cap).2 = src.length ∨ (copyIf p as src cap).1.length = cap :=
  selectTake.stops p as cap src.elems

/-- If the output range was too small (`N ≠ M`), the algorithm stopped before
`last`: the returned `j` is `first + (number of examined elements) < last`. -/
theorem copyIf_in_lt (p : α → Bool) (as : Assign α β) (src : Range α) (cap : Nat)
    (h : copyIfN p src cap ≠ copyIfM p src) : (copyIf p (fun x => x) src cap).2 < src.length := by
  rcases Nat.lt_or_ge (copyIf p (fun x => x) src cap).2 src.length with hc | hc
  · exact hc
  have he : (copyIf p (fun x => x) src cap).2 = src.length :=
    Nat.le_antisymm (copyIf_apps_le p _ src cap) hc
  have hall := selectTake.all_examined p _ cap src.elems he
  simp only [copyIfN, copyIfM] at h
  rw [Nat.min_eq_right (hall : (src.elems.filter p).length ≤ cap)] at h
  exact (h rfl).elim

/-- [alg.copy]/21 (Remarks): stable — the copied elements keep their relative
order in `\range{first}{last}`. -/
theorem copyIf_stable (p : α → Bool) (as : Assign α β) (src : Range α) (cap : Nat) :
    Subsequence (src.elems.map as) ((copyIf p as src cap).1) := by
  rw [copyIf_writes_eq]
  exact Subsequence.map as (Subsequence.take _ (Subsequence.filter p src.elems))

/-- [alg.copy]/19 (Returns) for the overloads in namespace `std`:
`result + N`. -/
def copyIfReturnStd (p : α → Bool) (src : Range α) (out : Out β) (cap : Nat) : Int :=
  out.result + copyIfN p src cap

/-- [alg.copy]/19 (Returns) for the overloads in namespace `ranges`:
`{last, result + N}` if `N = M`, otherwise `{j, result_last}` where `j` is the
iterator for which `E(j)` holds and exactly `N` iterators `i` in
`\range{first}{j}` satisfy `E(i)`; `result_last = result + M`. -/
def copyIfReturnRanges (p : α → Bool) (src : Range α) (out : Out β) (cap : Nat) : InOutResult :=
  if copyIfN p src cap = copyIfM p src then ⟨src.last, out.result + copyIfN p src cap⟩
  else ⟨src.first + (copyIf p (fun x => x) src cap).2, out.result + copyIfM p src⟩

theorem copyIfReturnRanges_full (p : α → Bool) (src : Range α) (out : Out β) (cap : Nat)
    (h : copyIfN p src cap = copyIfM p src) :
    copyIfReturnRanges p src out cap = ⟨src.last, out.result + copyIfN p src cap⟩ := by
  simp [copyIfReturnRanges, h]

theorem copyIfReturnRanges_truncated (p : α → Bool) (src : Range α)
    (out : Out β) (cap : Nat) (h : copyIfN p src cap ≠ copyIfM p src) :
    (copyIfReturnRanges p src out cap).out = out.result + copyIfM p src ∧
      (copyIfReturnRanges p src out cap).in = src.first + (copyIf p (fun x => x) src cap).2 ∧
      (copyIfReturnRanges p src out cap).in < src.last := by
  rw [copyIfReturnRanges, if_neg h]
  refine ⟨rfl, rfl, ?_⟩
  simp only [Range.last, Range.length]
  have hl := copyIf_in_lt p (fun x => x) src cap h
  simp only [Range.length] at hl
  have h1 := Int.natCast_nonneg (copyIf p (fun x => x) src cap).2
  have h2 := Int.natCast_nonneg src.elems.length
  omega

/-- [alg.copy]/17 (Preconditions): the ranges `\range{first}{last}` and
`\range{result}{result + N}` do not overlap. -/
def copyIfPre (p : α → Bool) (src : Range α) (out : Out β) (cap : Nat) : Prop :=
  src.disjointWith out.result (copyIfN p src cap)

#guard (copyIf (· > 1) id (Range.ofList [1, 2, 3, 1]) 10).1 = [2, 3]
#guard (copyIf (· > 1) id (Range.ofList [1, 2, 3, 1]) 1).1 = [2]
#guard (copyIf (· > 1) id (Range.ofList [1, 2, 3, 1]) 1).2 = 2

/-! ## copy_backward -/

/-- [alg.copy]/22: `N = last - first`. [alg.copy]/24 (Effects): copies `\range{first}{last}` into
`\range{result - N}{result}`, starting from `last - 1` and proceeding to
`first`: for each positive integer `n ≤ N`, performs
`*(result - n) = *(last - n)`. The resulting output range
`\range{result - N}{result}`. -/
def copyBackward (as : Assign α β) (src : Range α) (result : Int) : Out β :=
  { result := result - src.length, elems := src.elems.map as }

theorem copyBackward_effects (as : Assign α β) (src : Range α) (result : Int) :
    BackwardAt src.length result (fun i => (src.get? i).map as) (copyBackward as src result) := by
  refine ⟨rfl, by simp [copyBackward, Range.length], fun i hi => ?_⟩
  simp only [copyBackward, Range.length, List.getElem?_map, Range.get?]

/-- Footnote [alg.copy]/24: `copy_backward` can be used instead of `copy` when
`last` is in `\range{result - N}{result}`: it produces the output range
`\range{result - N}{result}` that `copy` would produce with that result
range. -/
theorem copyBackward_as_copy (as : Assign α β) (src : Range α) (result : Int) :
    copyBackward as src result =
      (Out.mk (result - src.length) []).write (copyWrites as src src.length) := by
  simp [copyBackward, Out.write, copyWrites, copyN, Range.length, List.take_length]

/-- [alg.copy]/25 (Returns): `result - N` for the overloads in namespace `std`;
`{last, result - N}` for the overloads in namespace `ranges`. -/
def copyBackwardReturnStd (src : Range α) (result : Int) : Int := result - src.length

def copyBackwardReturnRanges (src : Range α) (result : Int) : InOutResult :=
  ⟨src.last, result - src.length⟩

/-- [alg.copy]/23 (Preconditions): `result` is not in `\range{first}{last}`. -/
def copyBackwardPre (src : Range α) (result : Int) : Prop := src.notIn result

/-- [alg.copy]/26 (Complexity): exactly `N` assignments. -/
theorem copyBackward_length (as : Assign α β) (src : Range α) (result : Int) :
    (copyBackward as src result).elems.length = src.length := by
  simp [copyBackward, Range.length]

#guard (copyBackward id (Range.ofList [1, 2, 3]) 10).elems = [1, 2, 3]
#guard (copyBackward id (Range.ofList [1, 2, 3]) 10).result = 7

end CppStd.Algorithms.Part04
