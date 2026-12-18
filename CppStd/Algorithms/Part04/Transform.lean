import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.transform] Transform

`std::transform` (unary and binary operations, each also with an execution
policy) and the `ranges` overloads `transform` / `transform` (binary).
-/

namespace CppStd.Algorithms.Part04

/-! ## Unary transform -/

/-- [alg.transform]/1: the unary operation `op` applied through the projection
`proj`: `E(n) = op(proj(*(first + n)))`. -/
abbrev UnaryOp (α β : Type) := α → β

/-- [alg.transform]/1: `N = min(last - first, result_last - result)`. -/
def transformN (src : Range α) (cap : Nat) : Nat := copyN src cap

/-- [alg.transform]/3 (Effects): for each non-negative
integer `n < N`, performs `*(result + n) = op(proj(*(first + n)))`. The
elements written to `\range{result}{result + N}`. -/
def transformWrites (op : UnaryOp α β) (src : Range α) (cap : Nat) : List β :=
  copyWrites op src cap

/-- [alg.transform]/3 (Effects) elementwise. -/
theorem transformWrites_writes (op : UnaryOp α β) (src : Range α) (cap : Nat) :
    WritesAt (transformN src cap) (fun i => (src.get? i).map op) (transformWrites op src cap) :=
  copyWrites_writes op src cap

/-- [alg.transform]/5 (Complexity): exactly `N` applications. -/
theorem transformWrites_length (op : UnaryOp α β) (src : Range α) (cap : Nat) :
    (transformWrites op src cap).length = transformN src cap := copyWrites_length op src cap

/-- [alg.transform]/6 (Remarks): `result` may be equal to `first`: in this
case the elements are transformed in place. -/
theorem transform_in_place (op : UnaryOp α β) (src : Range α) :
    transformWrites op src src.length = src.elems.map op := by
  simp only [transformWrites, copyWrites, copyN]
  rw [Nat.min_eq_left (Nat.le_refl _)]
  exact congrArg (List.map op) List.take_length

/-- [alg.transform]/4 (Returns): `result + N` (`std`);
`{last, result + N}` (`ranges`, plain); `{first + N, result + N}` (parallel). -/
def transformReturnStd (out : Out β) (N : Nat) : Int := copyReturnStd out N

def transformReturnRanges (src : Range α) (out : Out β) (cap : Nat) : InOutResult :=
  copyReturnRanges src out cap

/-- [alg.transform]/2 (Preconditions) for the overloads with an execution
policy: `op` does not modify elements of `\range{first}{last}` nor iterators
in that range. -/
def transformPre (modifies : Prop) : Prop := ¬ modifies

/-! ## Binary transform -/

/-- [alg.transform]/1: the binary operation `binary_op` applied through the
projections `proj1`, `proj2`:
`E(n) = binary_op(proj1(*(first1 + n)), proj2(*(first2 + n)))`. -/
abbrev BinaryOp (α β γ : Type) := α → β → γ

/-- `E(n)` lifted to optional elements. -/
def opt2 (op : α → β → γ) (a : Option α) (b : Option β) : Option γ :=
  a.bind (fun x => b.map (op x))

/-- [alg.transform]/1: `M = min(last1 - first1,
last2 - first2)` and `N = min(M, result_last - result)`. With
`last2 = first2 + (last1 - first1)` (the overloads in namespace `std` with no
parameter `last2`) `M = last1 - first1`. -/
def transform2N (r1 r2 : Range α) (cap : Nat) : Nat :=
  min cap (min r1.elems.length r2.elems.length)

theorem transform2N_plain (r1 r2 : Range α) (h : r2.length = r1.length) :
    transform2N r1 r2 r1.length = r1.length := by
  simp only [transform2N, Range.length, h]
  exact Nat.min_eq_left (Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_of_eq h.symm⟩)

/-- `min (a + 1) (b + 1) = min a b + 1`. -/
theorem min_succ_succ (a b : Nat) : min (a + 1) (b + 1) = min a b + 1 := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.succ_le_succ h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.succ_le_succ h)]

/-- [alg.transform]/3 (Effects): for each non-negative
integer `n < N`, performs `*(result + n) = E(n)`. Pairwise application on
the first `N` positions of the two ranges. -/
def transform2Writes (op : BinaryOp α α β) : List α → List α → Nat → List β
  | _, _, 0 => []
  | [], _, _ + 1 => []
  | _, [], _ + 1 => []
  | x :: xs, y :: ys, n + 1 => op x y :: transform2Writes op xs ys n

theorem transform2Writes_length (op : BinaryOp α α β) (l1 l2 : List α) (n : Nat) :
    (transform2Writes op l1 l2 n).length = min n (min l1.length l2.length) := by
  induction l1, l2, n using transform2Writes.induct with
  | case1 => simp [transform2Writes, Nat.min_eq_left (Nat.zero_le _)]
  | case2 => simp [transform2Writes, Nat.min_eq_right (Nat.zero_le _)]
  | case3 => simp [transform2Writes, Nat.min_eq_right (Nat.zero_le _)]
  | case4 x xs y ys n ih =>
    simp only [transform2Writes, List.length_cons]
    simp only [min_succ_succ, ih]

/-- [alg.transform]/3 (Effects) elementwise. -/
theorem transform2Writes_writes (op : BinaryOp α α β) (l1 l2 : List α) (n i : Nat) :
    (transform2Writes op l1 l2 n)[i]? =
      if i < min n (min l1.length l2.length) then opt2 op l1[i]? l2[i]? else none := by
  induction l1, l2, n using transform2Writes.induct generalizing i with
  | case1 => simp [transform2Writes, Nat.min_eq_left (Nat.zero_le _)]
  | case2 => simp [transform2Writes, Nat.min_eq_right (Nat.zero_le _)]
  | case3 => simp [transform2Writes, Nat.min_eq_right (Nat.zero_le _)]
  | case4 x xs y ys n ih =>
    cases i with
    | zero => simp [transform2Writes, opt2]
    | succ i =>
      have h := ih i
      have hcond : (i + 1 < min (n + 1) (min (xs.length + 1) (ys.length + 1))) =
          (i < min n (min xs.length ys.length)) := by
        rw [min_succ_succ, min_succ_succ, Nat.succ_lt_succ_iff]
      simp only [transform2Writes, List.length_cons, List.getElem?_cons_succ, hcond] at h ⊢
      rw [h]

/-- The Effects of the binary overload as a `WritesAt`. -/
theorem transform2Writes_writesAt (op : BinaryOp α α β) (l1 l2 : List α) (n : Nat) :
    WritesAt (min n (min l1.length l2.length)) (fun i => opt2 op l1[i]? l2[i]?)
      (transform2Writes op l1 l2 n) :=
  ⟨transform2Writes_length op l1 l2 n, fun i hi => by rw [transform2Writes_writes]; simp only [hi, ite_true]⟩

/-- The post-state of the output range ([alg.transform]/3). -/
theorem transform2_post (op : BinaryOp α α β) (r1 r2 : Range α) (out : Out β) (o' : Out β)
    (hcap : transform2N r1 r2 out.cap ≤ out.cap) :
    WritesTo out (transform2N r1 r2 out.cap) (fun i => opt2 op (r1.get? i) (r2.get? i)) o' ↔
      o' = out.write (transform2Writes op r1.elems r2.elems out.cap) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [WritesAt.unique hw (transform2Writes_writesAt op r1.elems r2.elems out.cap)]
  · intro h
    exact ⟨_, transform2Writes_writesAt op r1.elems r2.elems out.cap, h⟩

/-- [alg.transform]/4 (Returns): `result + N` (`std`);
`{last1, last2, result + N}` (`ranges`, plain);
`{first1 + N, first2 + N, result + N}` (parallel). -/
def transform2ReturnStd (out : Out β) (N : Nat) : Int := copyReturnStd out N

def transform2ReturnRanges (r1 r2 : Range α) (out : Out β) (cap : Nat) : InInOutResult :=
  ⟨r1.first + transform2N r1 r2 cap, r2.first + transform2N r1 r2 cap, out.result + (transform2N r1 r2 cap : Int)⟩

/-- [alg.transform]/6 (Remarks): `result` may be equal to `first1` or
`first2`: the elements are then transformed in place. -/
theorem transform2Writes_eq_zipWith (op : BinaryOp α α β) : ∀ (l1 l2 : List α) (n : Nat), n ≤ l1.length →
    transform2Writes op l1 l2 n = List.zipWith op l1 (l2.take n) := by
  intro l1
  induction l1 with
  | nil => intro l2 n hn; cases n with
    | zero => rfl
    | succ n => exact absurd hn (by simp)
  | cons x xs ih =>
    intro l2 n hn
    cases l2 with
    | nil => cases n with
      | zero => rfl
      | succ n => rfl
    | cons y ys =>
      cases n with
      | zero => rfl
      | succ n =>
        have hs : n ≤ xs.length := Nat.le_of_succ_le_succ hn
        simp only [transform2Writes, List.take_succ_cons, List.zipWith_cons_cons, ih ys n hs]

/-- [alg.transform]/6 (Remarks): `result` may be equal to `first1` or
`first2`: the elements are then transformed in place. -/
theorem transform2_in_place (op : BinaryOp α α β) (r1 r2 : Range α) :
    transform2Writes op r1.elems r2.elems r1.length = List.zipWith op r1.elems (r2.elems.take r1.length) :=
  transform2Writes_eq_zipWith op r1.elems r2.elems r1.elems.length (Nat.le_refl _)

end CppStd.Algorithms.Part04
