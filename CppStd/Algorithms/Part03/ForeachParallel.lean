import CppStd.Algorithms.Part03.Foreach

/-!
# [alg.foreach]: execution policies, element copies and state accumulation

This module completes the execution-policy overloads of `for_each` and
`for_each_n` ([alg.foreach]/6–10, /16–19, /25–29, /35–38), which in
`CppStd.Algorithms.Part03.Foreach` are only counted.

An execution policy ([algorithms.parallel.exec]/1) is modelled as the set of
orders in which the positions of the input range may be visited; every
permitted order visits each position exactly once, which gives the Complexity
clauses and [algorithms.parallel.exec]/2 (no other unsynchronized access to an
object a modifying `f` writes to). The elements presented to `f` are then a
permutation of the input sequence: the implementations have no freedom to make
arbitrary copies of elements ([algorithms.parallel.exec]/3), which is made
concrete by contrasting an in-place run, in which the values `f` writes through
its arguments land in the input objects, with a run on copies that leaves the
input unchanged. Finally, the carried state of `f` is shown to depend on the
order in general and to be order-independent exactly when the applications
commute, which is why these overloads return no copy of the function object.
-/

namespace CppStd.Algorithms.Part03

open List

/-! ## Execution policies -/

/-- [algorithms.parallel.exec]/1: an execution policy describes the manner in
which the execution of a parallel algorithm may be parallelized: the orders in
which the positions of the input range may be visited. Every permitted order
visits each position of the range exactly once. -/
structure ExecutionPolicy where
  /-- The permitted orders of visiting the positions `0, …, n-1` of a range of
  length `n`, one list of positions per permitted execution. -/
  permitted : Nat → List (List Nat)
  /-- Each permitted execution applies the element access function to every
  position of the range exactly once (the Complexity clauses: `f` is applied
  exactly `last - first` times). -/
  permitted_complete (n : Nat) (order : List Nat) (h : order ∈ permitted n) :
    order.length = n ∧ order.Nodup ∧ ∀ i ∈ order, i < n

/-- A list of positions visiting each of `0, …, n-1` exactly once. -/
def VisitOrder (n : Nat) (order : List Nat) : Prop :=
  order.length = n ∧ order.Nodup ∧ ∀ i ∈ order, i < n

/-- The positions of a visit order are exactly the positions of the range. -/
theorem VisitOrder.mem_iff (h : VisitOrder n order) (i : Nat) : i ∈ order ↔ i < n := by
  refine ⟨fun hm => h.2.2 i hm, fun hi => ?_⟩
  by_cases hc : i ∈ order
  · exact hc
  have hnd : (i :: order).Nodup := List.nodup_cons.mpr ⟨hc, h.2.1⟩
  have hsub : i :: order ⊆ List.range n := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact List.mem_range.mpr hi
    · exact List.mem_range.mpr (h.2.2 j hj)
  have hle := List.Nodup.length_le_of_subset hnd hsub
  simp only [List.length_cons, List.length_range, h.1] at hle
  exact absurd hle (Nat.lt_irrefl n)

/-- [algorithms.parallel.exec]/2: a position is dereferenced exactly once, so
when the element access function modifies the object at a position the
algorithm performs no other, synchronized or unsynchronized, access to it. -/
theorem VisitOrder.count_eq (h : VisitOrder n order) (i : Nat) :
    order.count i = if i < n then 1 else 0 := by
  rw [(List.nodup_iff_count_eq_ite.mp h.2.1) i]
  simp only [h.mem_iff i]

/-- The sequential order is a visit order. -/
theorem range_visitOrder (n : Nat) : VisitOrder n (List.range n) := by
  refine ⟨List.length_range, ?_, fun i hi => List.mem_range.mp hi⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    have ha' : a < n := List.mem_range.mp ha
    rw [hb]
    omega

/-- Every visit order is a permutation of the sequential order. -/
theorem VisitOrder.perm_range (h : VisitOrder n order) : order ~ List.range n := by
  rw [List.perm_iff_count]
  intro i
  rw [h.count_eq i, (range_visitOrder n).count_eq i]

/-- Being a visit order is invariant under permutation of the order. -/
theorem VisitOrder.of_perm (h : VisitOrder n o₁) (p : o₁ ~ o₂) : VisitOrder n o₂ := by
  refine ⟨?_, h.2.1.perm p, fun i hi => h.2.2 i (p.symm.subset hi)⟩
  rw [← p.length_eq, h.1]

/-- The policy that only permits the sequential order. -/
def sequentialPolicy : ExecutionPolicy where
  permitted n := [List.range n]
  permitted_complete n order h := by
    rw [List.mem_singleton] at h
    subst h
    exact range_visitOrder n

/-- A policy permitting the sequential order and its reverse. -/
def twoWayPolicy : ExecutionPolicy where
  permitted n := [List.range n, (List.range n).reverse]
  permitted_complete n order h := by
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact range_visitOrder n
    · rw [List.mem_singleton] at h
      subst h
      exact (range_visitOrder n).of_perm (List.reverse_perm (List.range n)).symm

/-! ## The elements presented to `f` -/

/-- The elements presented to the function object when an algorithm
dereferences the iterators at the positions `order` of the sequence `xs`: the
element stored at each position, in the order of the visits. -/
def presented (xs : List α) (order : List Nat) : List α :=
  List.filterMap (fun i => xs[i]?) order

theorem presented_nil (order : List Nat) : presented ([] : List α) order = [] := by
  induction order with
  | nil => rfl
  | cons i order ih => simp [presented]

/-- Every valid position presents its element, so the number of presentations is
the number of visits. -/
theorem presented_length (xs : List α) (order : List Nat) (h : ∀ i ∈ order, i < xs.length) :
    (presented xs order).length = order.length := by
  unfold presented
  rw [List.filterMap_length_eq_length]
  intro i hi
  rw [Option.isSome_iff_exists]
  exact ⟨xs[i]'(h i hi), List.getElem?_eq_some_iff.mpr ⟨h i hi, rfl⟩⟩

theorem presented_cons_zero (x : α) (xs : List α) (order : List Nat) :
    presented (x :: xs) (0 :: order) = x :: presented (x :: xs) order := rfl

theorem presented_cons_succ (x : α) (xs : List α) (order : List Nat) :
    presented (x :: xs) (order.map (· + 1)) = presented xs order := by
  simp only [presented, List.filterMap_map, Function.comp_def, List.getElem?_cons_succ]

/-- Following the sequential order presents the first `n` elements in order. -/
theorem presented_range (n : Nat) : ∀ xs : List α, presented xs (List.range n) = xs.take n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro xs
    rw [List.range_succ_eq_map]
    cases xs with
    | nil => rw [presented_nil]; rfl
    | cons x xs =>
      rw [presented_cons_zero, presented_cons_succ, ih, List.take_succ_cons]

theorem presented_cons_some (xs : List α) (i : Nat) (x : α) (order : List Nat)
    (h : xs[i]? = some x) : presented xs (i :: order) = x :: presented xs order := by
  simp [presented, h]

theorem presented_cons_none (xs : List α) (i : Nat) (order : List Nat) (h : xs[i]? = none) :
    presented xs (i :: order) = presented xs order := by
  simp [presented, h]

/-- Permuting the order of visits permutes the elements presented to `f`. -/
theorem presented_perm (xs : List α) {o₁ o₂ : List Nat} (h : o₁ ~ o₂) :
    presented xs o₁ ~ presented xs o₂ := by
  induction h using List.Perm.recOnSwap' with
  | nil => exact List.Perm.refl _
  | @cons a l₁ l₂ _ ih =>
    cases hx : xs[a]? with
    | none =>
      rw [presented_cons_none xs a l₁ hx, presented_cons_none xs a l₂ hx]
      exact ih
    | some b =>
      rw [presented_cons_some xs a b l₁ hx, presented_cons_some xs a b l₂ hx]
      exact List.Perm.cons b ih
  | @swap' x y l₁ l₂ _ ih =>
    cases hx : xs[x]? with
    | none =>
      cases hy : xs[y]? with
      | none =>
        rw [presented_cons_none xs y (x :: l₁) hy, presented_cons_none xs x l₁ hx,
          presented_cons_none xs x (y :: l₂) hx, presented_cons_none xs y l₂ hy]
        exact ih
      | some bz =>
        rw [presented_cons_some xs y bz (x :: l₁) hy, presented_cons_none xs x l₁ hx,
          presented_cons_none xs x (y :: l₂) hx, presented_cons_some xs y bz l₂ hy]
        exact ih.cons bz
    | some bx =>
      cases hy : xs[y]? with
      | none =>
        rw [presented_cons_none xs y (x :: l₁) hy, presented_cons_some xs x bx l₁ hx,
          presented_cons_some xs x bx (y :: l₂) hx, presented_cons_none xs y l₂ hy]
        exact ih.cons bx
      | some bz =>
        rw [presented_cons_some xs y bz (x :: l₁) hy, presented_cons_some xs x bx l₁ hx,
          presented_cons_some xs x bx (y :: l₂) hx, presented_cons_some xs y bz l₂ hy]
        exact (List.perm_middle (l₁ := [bz]) (a := bx)).trans ((ih.cons bz).cons bx)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- [alg.foreach]/9, /19, /29, /38: the implementations do not have the freedom
of [algorithms.parallel.exec]/3 to make arbitrary copies of elements from the
input sequence: the elements presented to `f` are exactly the elements of the
range, each once. -/
theorem presented_visitOrder (xs : List α) {n : Nat} {order : List Nat}
    (h : VisitOrder n order) : presented xs order ~ xs.take n := by
  have hp := presented_perm xs h.perm_range
  rw [presented_range n xs] at hp
  exact hp

/-! ## The execution-policy overloads of `for_each` and `for_each_n` -/

/-- [alg.foreach]/7–10, /16–19 (Effects, Complexity, Returns): under an
execution policy, `f` is applied to the result of dereferencing every iterator
of the range in one of the permitted orders; the result is the carried state
of `f` after the applications together with the number of applications. -/
def forEachParallelRun (f : Fun α β) (xs : List α) (order : List Nat) : β × Nat :=
  (List.foldl (fun s x => f.apply x s) f.state (presented xs order), (presented xs order).length)

/-- [alg.foreach]/4, /8, /13, /18 (Complexity): `f` is applied exactly
`last - first` times, whatever the order of the visits. -/
theorem forEachParallelRun_complexity (f : Fun α β) (xs : List α) (order : List Nat)
    (h : VisitOrder xs.length order) :
    (forEachParallelRun f xs order).2 = xs.length ∧
      (forEachParallelRun f xs order).2 = forEachParallel f xs := by
  simp only [forEachParallelRun]
  have hl := presented_length xs order (fun i hi => h.2.2 i hi)
  rw [h.1] at hl
  refine ⟨hl, ?_⟩
  rw [forEachParallel]
  exact hl

/-- [alg.foreach]/7 (Effects): an implementation executing the policy
sequentially produces the state of the sequential overload. -/
theorem forEachParallelRun_sequential (f : Fun α β) (xs : List α) :
    forEachParallelRun f xs (List.range xs.length) = ((forEach f xs).1.state, xs.length) := by
  simp only [forEachParallelRun, presented_range, List.take_length, forEach]

/-- [alg.foreach]/16–19 (`ranges::for_each` with an execution policy): the
elements are projected before being presented to `f`. -/
def forEachRangesParallelRun (f : Fun β γ) (proj : α → β) (xs : List α)
    (order : List Nat) : γ × Nat :=
  forEachParallelRun f (xs.map proj) order

/-- [alg.foreach]/18 (Complexity): `f` and `proj` are applied exactly
`last - first` times. -/
theorem forEachRangesParallelRun_complexity (f : Fun β γ) (proj : α → β) (xs : List α)
    (order : List Nat) (h : VisitOrder xs.length order) :
    (forEachRangesParallelRun f proj xs order).2 = xs.length := by
  have h' : VisitOrder (List.map proj xs).length order := by
    simpa only [List.length_map] using h
  rw [forEachRangesParallelRun]
  exact (forEachParallelRun_complexity f (xs.map proj) order h').1.trans (List.length_map proj)

/-- [alg.foreach]/25–29, /35–38 (`for_each_n` with an execution policy): the
visits are confined to the first `n` positions. -/
def forEachNParallelRun (f : Fun α β) (xs : List α) (n : Nat) (order : List Nat) : β × Nat :=
  forEachParallelRun f (xs.take n) order

/-- [alg.foreach]/27, /37 (Effects: the range `[first, first + n)`): `f` is applied
exactly `n` times, whatever the order of the visits. -/
theorem forEachNParallelRun_complexity (f : Fun α β) (xs : List α) (n : Nat) (order : List Nat)
    (h : VisitOrder n order) (hn : n ≤ xs.length) :
    (forEachNParallelRun f xs n order).2 = n := by
  have h' : VisitOrder (xs.take n).length order := by
    simpa only [List.length_take_of_le hn] using h
  rw [forEachNParallelRun]
  have hcount := (forEachParallelRun_complexity f (xs.take n) order h').1
  rw [List.length_take_of_le hn] at hcount
  exact hcount

/-- [alg.foreach]/7 (Effects): the number of applications is the number of
visits even when some positions are invalid. -/
theorem forEachParallelRun_count (f : Fun α β) (xs : List α) (order : List Nat) :
    (forEachParallelRun f xs order).2 = (presented xs order).length := rfl

/-! ## State accumulation -/

/-- [alg.foreach]/10, /19, /38 (Notes): the state accumulated by `f` is independent
of the order of the visits when the applications of `f` commute; in that case a
parallel execution yields the state of the sequential one. -/
theorem forEachParallelRun_comm (f : Fun α β) (xs : List α) (o₁ o₂ : List Nat)
    (hcomm : ∀ x y s, f.apply y (f.apply x s) = f.apply x (f.apply y s)) (h : o₁ ~ o₂) :
    (forEachParallelRun f xs o₁).1 = (forEachParallelRun f xs o₂).1 := by
  simp only [forEachParallelRun]
  exact List.Perm.foldl_eq' (presented_perm xs h) (fun x _ y _ z => hcomm x y z) f.state

/-- [alg.foreach]/10, /19, /38: when the applications of `f` commute, every
permitted order of a policy gives the state of the sequential overload. -/
theorem forEachParallelRun_comm_sequential (f : Fun α β) (xs : List α) {n : Nat}
    {order : List Nat} (hcomm : ∀ x y s, f.apply y (f.apply x s) = f.apply x (f.apply y s))
    (h : VisitOrder n order) :
    (forEachParallelRun f xs order).1 = (forEach f (xs.take n)).1.state := by
  rw [forEachParallelRun_comm f xs order (List.range n) hcomm h.perm_range]
  simp only [forEachParallelRun, presented_range n xs]
  rfl

/-- [alg.foreach]/10, /19, /38: the state accumulated by a general `f` depends on the
order of the visits, so the execution-policy overloads cannot return a copy of
the function object with a determined state. -/
theorem forEachParallelRun_order_dependent :
    ∃ (f : Fun Nat Nat) (xs : List Nat) (o₁ o₂ : List Nat),
      VisitOrder 2 o₁ ∧ VisitOrder 2 o₂ ∧
        (forEachParallelRun f xs o₁).1 ≠ (forEachParallelRun f xs o₂).1 := by
  refine ⟨⟨fun x s => s * 10 + x, 0⟩, [1, 2], [0, 1], [1, 0], ?_, ?_, ?_⟩
  · show (List.length [0, 1] = 2 ∧ [0, 1].Nodup ∧ ∀ i ∈ [0, 1], i < 2)
    decide
  · show (List.length [1, 0] = 2 ∧ [1, 0].Nodup ∧ ∀ i ∈ [1, 0], i < 2)
    decide
  · decide

/-! ## Element copies -/

/-- [algorithms.parallel.exec]/3: unless otherwise stated, implementations
may make arbitrary copies of elements of type `T` from sequences where
`is_trivially_copy_constructible_v<T>` and `is_trivially_destructible_v<T>`
are `true`. The two type traits, owned by [meta.unary.prop]. -/
structure TypeTraits where
  /-- `is_trivially_copy_constructible_v<T>`. -/
  triviallyCopyConstructible : Type → Prop
  /-- `is_trivially_destructible_v<T>`. -/
  triviallyDestructible : Type → Prop

/-- The condition under which [algorithms.parallel.exec]/3 grants the freedom
to make arbitrary copies of elements of type `α`. -/
def copyFreedomApplies (T : TypeTraits) (α : Type) : Prop :=
  T.triviallyCopyConstructible α ∧ T.triviallyDestructible α

/-- A function object that may modify objects via its arguments
([alg.foreach]/19, /38): `invoke(f, *i)` reads the referenced object and
writes a value into it, besides updating its own state. -/
def MutFun (α σ : Type) : Type := α → σ → α × σ

/-- [algorithms.parallel.user]/1: a user-provided invocable object passed to a
parallel algorithm shall not directly or indirectly modify objects via its
arguments nor rely on the identity of the provided objects. -/
def DoesNotModifyViaArguments (f : MutFun α σ) : Prop := ∀ x s, (f x s).1 = x

/-- [algorithms.parallel.user]/1 as a requirement on the caller's function
object; the overloads of [alg.foreach] with an execution policy waive it
([alg.foreach]/19, /38, third bullet). -/
def parallelUserRequirement (f : MutFun α σ) : Precondition where
  holds := DoesNotModifyViaArguments f
  onViolation := .undefined

/-- An execution of `for_each` with an execution policy in which the element
access functions dereference the input sequence in place: the value written by
`f` through its argument replaces the element at the visited position. -/
def forEachInPlace (f : MutFun α σ) : List α → σ → List Nat → List α × σ
  | xs, s, [] => (xs, s)
  | xs, s, i :: order =>
      match xs[i]? with
      | some x => forEachInPlace f (xs.set i (f x s).1) (f x s).2 order
      | none => forEachInPlace f xs s order

/-- An execution in which the implementation has exercised the freedom of
[algorithms.parallel.exec]/3: each element access reads a copy of the element
and the value written by `f` lands in the copy, which is discarded. -/
def forEachOnCopies (f : MutFun α σ) : List α → σ → List Nat → List α × σ
  | xs, s, [] => (xs, s)
  | xs, s, i :: order =>
      match xs[i]? with
      | some x => forEachOnCopies f xs (f x s).2 order
      | none => forEachOnCopies f xs s order

theorem forEachInPlace_step_some (f : MutFun α σ) (xs : List α) (s : σ) (i : Nat) (x : α)
    (order : List Nat) (h : xs[i]? = some x) :
    forEachInPlace f xs s (i :: order) =
      forEachInPlace f (xs.set i (f x s).1) (f x s).2 order := by
  rw [forEachInPlace, h]

theorem forEachInPlace_step_none (f : MutFun α σ) (xs : List α) (s : σ) (i : Nat)
    (order : List Nat) (h : xs[i]? = none) : forEachInPlace f xs s (i :: order) = forEachInPlace f xs s order := by
  rw [forEachInPlace, h]

theorem forEachOnCopies_step_some (f : MutFun α σ) (xs : List α) (s : σ) (i : Nat) (x : α)
    (order : List Nat) (h : xs[i]? = some x) :
    forEachOnCopies f xs s (i :: order) = forEachOnCopies f xs (f x s).2 order := by
  rw [forEachOnCopies, h]

theorem forEachOnCopies_step_none (f : MutFun α σ) (xs : List α) (s : σ) (i : Nat)
    (order : List Nat) (h : xs[i]? = none) :
    forEachOnCopies f xs s (i :: order) = forEachOnCopies f xs s order := by
  rw [forEachOnCopies, h]

/-- Under the copy freedom of [algorithms.parallel.exec]/3 the input sequence
is left unchanged, whatever `f` writes through its arguments. -/
theorem forEachOnCopies_input_unchanged (f : MutFun α σ) (xs : List α) (s : σ) (order : List Nat) :
    (forEachOnCopies f xs s order).1 = xs := by
  induction order generalizing xs s with
  | nil => rfl
  | cons i order ih =>
    cases h : xs[i]? with
    | none => rw [forEachOnCopies_step_none f xs s i order h]; exact ih xs s
    | some x =>
      rw [forEachOnCopies_step_some f xs s i x order h]
      exact ih xs (f x s).2

/-- In the in-place run the value at a position not visited by any element
access function is unchanged. -/
theorem forEachInPlace_unvisited_unchanged (f : MutFun α σ) (order : List Nat) (i : Nat)
    (xs : List α) (s : σ) (hi : i < xs.length) (h : i ∉ order) :
    ((forEachInPlace f xs s order).1)[i]? = some xs[i] := by
  induction order generalizing xs s with
  | nil => exact List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  | cons j order ih =>
    have hj : j ≠ i := fun hj => h (by rw [← hj]; exact List.mem_cons_self)
    cases hx : xs[j]? with
    | none => rw [forEachInPlace_step_none f xs s j order hx]; exact ih xs s hi (fun hm => h (List.mem_cons_of_mem _ hm))
    | some x =>
      rw [forEachInPlace_step_some f xs s j x order hx]
      have hi' : i < (xs.set j (f x s).1).length := by
        rw [List.length_set]
        exact hi
      have hres := ih (xs.set j (f x s).1) (f x s).2 hi' (fun hm => h (List.mem_cons_of_mem _ hm))
      rw [List.getElem_set_ne hj] at hres
      exact hres

/-- [alg.foreach]/9, /19, /29, /38: with a function object that overwrites its
argument by a constant, the execution-policy overloads overwrite exactly the
visited elements of the input sequence. -/
theorem forEachInPlace_const (f : MutFun α σ) (c : α) (hc : ∀ x s, f x s = (c, s))
    (xs : List α) (s : σ) (order : List Nat) (hvalid : ∀ i ∈ order, i < xs.length) :
    forEachInPlace f xs s order = (List.foldl (fun t i => t.set i c) xs order, s) := by
  induction order generalizing xs with
  | nil => rfl
  | cons i order ih =>
    have hi : i < xs.length := hvalid i (List.mem_cons_self)
    cases h : xs[i]? with
    | none =>
      have hs : xs[i]? = some (xs[i]'(hi)) := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
      rw [h] at hs
      contradiction
    | some x =>
      rw [forEachInPlace_step_some f xs s i x order h, hc x s]
      show forEachInPlace f (xs.set i c) s order = _
      rw [ih (xs.set i c) (fun j hj => by
        rw [List.length_set]
        exact hvalid j (List.mem_cons_of_mem _ hj)), List.foldl_cons]

/-- Check: a function object writing `0` through its argument changes the
visited elements of the input and only them. -/
example : (forEachInPlace (fun x _ => (0, x)) [1, 2, 3] 0 [2, 0]).1 = [0, 2, 0] := by decide

/-- Check: under the copy freedom of [algorithms.parallel.exec]/3 the same
execution would leave the input sequence unchanged, which is why [alg.foreach]
withholds that freedom. -/
example : (forEachOnCopies (fun x _ => (0, x)) [1, 2, 3] 0 [2, 0]).1 = [1, 2, 3] := by decide

/-- A function object that writes through its argument violates
[algorithms.parallel.user]/1; [alg.foreach]/19 and /38 permit it anyway. -/
theorem writes_const_violates (c : α) (hc : ∀ x : α, c ≠ x) :
    ¬ DoesNotModifyViaArguments (fun (_x : α) (_ : Unit) => (c, ())) :=
  fun h => hc c (h c ())

/-! ## The count of `for_each_n` -/

/-- [alg.foreach]/21, /26, /30, /35 (Expects): `n >= 0` is `true`. The count is
a signed integer in the model ([alg.foreach]/20, /25: `Size` is convertible to an
integral type), so that the precondition has content. -/
def forEachN_nonneg (n : Int) : Precondition where
  holds := 0 ≤ n
  onViolation := .undefined

/-- Modelling assumption of `forEachN`: the range `[first, first + n)` must lie
in the sequence `xs` from `first` to its end, so `n` is at most the length of
`xs`. -/
def forEachN_inRange (xs : List α) (n : Nat) : Precondition where
  holds := n ≤ xs.length
  onViolation := .undefined

/-- `for_each_n` with a signed count: the applications are determined by the
integral value of `n`. -/
def forEachNInt (f : Fun α β) (xs : List α) (n : Int) : Fun α β × Nat :=
  forEachN f xs n.toNat

/-- [alg.foreach]/22–23: under the preconditions `n >= 0` and
`n ≤ last - first`, `for_each_n` applies `f` exactly `n` times and returns
`first + n`. -/
theorem forEachNInt_applies (f : Fun α β) (xs : List α) (n : Int)
    (h : (forEachN_nonneg n).holds) (hr : (forEachN_inRange xs n.toNat).holds) :
    (forEachNInt f xs n).2 = n.toNat ∧ (xs.take n.toNat).length = n.toNat := by
  have : (0 : Int) ≤ n := h
  refine ⟨rfl, List.length_take_of_le hr⟩

end CppStd.Algorithms.Part03
