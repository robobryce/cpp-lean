import CppStd.Containers.Part05.VectorCons

/-!
# [vector.capacity] Remarks and exception guarantees

Formalizes the paragraphs of [vector.capacity] that the executable models in
`Vector.lean` do not state: the meaning of `capacity()` ([vector.capacity]/1), the
"no effects unless the move constructor of a non-CopyInsertable type throws"
clause of `reserve`, `shrink_to_fit` and `resize(sz)` ([vector.capacity]/4, /9,
/15), the exact complexity of `reserve` ([vector.capacity]/6), the iterator
validity remarks ([vector.capacity]/7, /11), the promise that no reallocation
happens until the size would exceed `capacity()`, and the non-binding nature of
`shrink_to_fit` ([vector.capacity]/9).
-/

namespace CppStd.Containers.Part05

open List

/-- "An exception thrown by the move constructor of a non-CopyInsertable `T`":
the only exception source for which the draft does not guarantee "no effects"
for `reserve`, `shrink_to_fit` and `resize(sz)`. -/
def Exception.fromMoveCtorOfNonCopyInsertable (α : Type) (e : Exception) : Prop :=
  e = Exception.moveCtor ∧ ¬ Nonempty (CopyInsertable α)

noncomputable instance (α : Type) (e : Exception) : Decidable (e.fromMoveCtorOfNonCopyInsertable α) :=
  Classical.propDecidable _

/-- [vector.capacity]/4, /9, /15: "If an exception is thrown other than by the
move constructor of a non-CopyInsertable type, there are no effects". -/
noncomputable def noEffectsUnlessMoveCtorOfNonCopyInsertable (α A : Type) :
    Exception → ExceptionOutcome (VectorC α A) :=
  open Classical in fun e => if e.fromMoveCtorOfNonCopyInsertable α then .unspecified else .noEffects

theorem noEffectsUnlessMoveCtor_holds {α A : Type} (v : VectorC α A) {e : Exception}
    (h : ¬ e.fromMoveCtorOfNonCopyInsertable α) {v' : VectorC α A} :
    (noEffectsUnlessMoveCtorOfNonCopyInsertable α A e).holds v v' ↔ v' = v := by
  rw [noEffectsUnlessMoveCtorOfNonCopyInsertable, if_neg h]
  exact Iff.rfl

theorem noEffectsUnlessMoveCtor_of_copyInsertable {α A : Type} [CopyInsertable α]
    (e : Exception) : noEffectsUnlessMoveCtorOfNonCopyInsertable α A e = .noEffects := by
  rw [noEffectsUnlessMoveCtorOfNonCopyInsertable,
    if_neg (fun hc => absurd ⟨inferInstance⟩ hc.2)]

/-! ## [vector.capacity]/1–2: `capacity()` -/

/-- Appending a list of elements with `push_back`, modelled by repeated `pushBack`. -/
def VectorC.appendList (impl : VectorImpl) (v : VectorC α A) (xs : List α) : VectorC α A :=
  xs.foldl (fun w x => w.pushBack impl x) v

theorem VectorC.appendList_nil (impl : VectorImpl) (v : VectorC α A) :
    v.appendList impl [] = v := rfl

theorem VectorC.appendList_cons (impl : VectorImpl) (v : VectorC α A) (x : α) (xs : List α) :
    v.appendList impl (x :: xs) = (v.pushBack impl x).appendList impl xs := rfl

theorem VectorC.appendList_size (impl : VectorImpl) (v : VectorC α A) (xs : List α) :
    (v.appendList impl xs).size = v.size + xs.length := by
  induction xs generalizing v with
  | nil => rw [appendList_nil]; rfl
  | cons x xs ih =>
      rw [appendList_cons, ih, VectorC.pushBack_size, List.length_cons]
      show v.elems.length + 1 + xs.length = v.elems.length + (xs.length + 1)
      omega

/-- [vector.capacity]/1: "The total number of elements that the vector can hold
without requiring reallocation": inserting `k` elements with `size() + k ≤ capacity()`
never reallocates, and the storage is kept. -/
theorem VectorC.appendList_no_realloc (impl : VectorImpl) (v : VectorC α A) (xs : List α)
    (h : v.size + xs.length ≤ v.capacity) : (v.appendList impl xs).storage = v.storage ∧
      (v.appendList impl xs).capacity = v.capacity := by
  induction xs generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [appendList_cons]
    have hnotfull : v.full = false := by
      rw [Bool.eq_false_iff]
      simp only [VectorC.full, beq_iff_eq]
      intro heq
      simp only [beq_iff_eq] at heq
      rw [List.length_cons] at h
      have heq' : v.elems.length = v.capacity := heq
      have h' : v.elems.length + (xs.length + 1) ≤ v.capacity := h
      omega
    have h1 : (v.pushBack impl x).storage = v.storage ∧ (v.pushBack impl x).capacity = v.capacity := by
      unfold VectorC.pushBack
      rw [hnotfull]
      exact ⟨rfl, rfl⟩
    rw [List.length_cons] at h
    have h' : (v.pushBack impl x).size + xs.length ≤ v.capacity := by
      rw [VectorC.pushBack_size]
      show v.elems.length + 1 + xs.length ≤ v.capacity
      have h2 : v.elems.length + (xs.length + 1) ≤ v.capacity := h
      omega
    obtain ⟨h2, h3⟩ := ih (v.pushBack impl x) (h1.2 ▸ h')
    exact ⟨h2.trans h1.1, h3.trans h1.2⟩

/-- [vector.capacity]/1: conversely, when the vector is full the next insertion
reallocates, so `capacity()` is the exact number of elements held without
reallocation. -/
theorem VectorC.capacity_exact (impl : VectorImpl) (v : VectorC α A) (h : v.size = v.capacity)
    (x : α) : (v.pushBack impl x).storage ≠ v.storage := by
  rw [VectorC.pushBack_realloc_iff]
  simp [VectorC.full, h]

/-- [vector.capacity]/2: `empty()` is constant time and never throws. -/
def VectorC.emptySpec : MemberSpec (VectorC α A) Unit Bool where
  pre := fun _ _ => True
  effects s _ s' := s' = s
  returns s _ _ r := r = (s.size == 0)
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [vector.capacity]/2 (and the synopsis): `empty()` is equivalent to `size() == 0`. -/
theorem VectorC.emptySpec_iff (v : VectorC α A) : v.empty = true ↔ v.size = 0 :=
  VectorC.empty_iff v

/-- [vector.capacity]: `max_size()` is an implementation-defined bound, constant
time and never throws. -/
def VectorC.maxSizeSpec (impl : VectorImpl) : MemberSpec (VectorC α A) Unit SizeType where
  pre := fun _ _ => True
  effects s _ s' := s' = s
  returns s _ _ r := r = impl.maxSize
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-! ## [vector.capacity]/3–7: `reserve(n)` -/

/-- [vector.capacity]/3–6: `reserve(n)` with the precondition of the draft, the
exception guarantee of /4 and the complexity of /6 ("linear in the size of the
sequence"): a reallocation moves every element. -/
noncomputable def VectorC.reserveSpecDraft (impl : VectorImpl) : MemberSpec (VectorC α A) Nat Unit where
  pre _ n := n ≤ impl.maxSize
  effects v n v' := v' = v.reserve impl n
  returns := fun _ _ _ r => r = ()
  exspec := .only [.lengthError, .allocate, .moveCtor]
  onException := noEffectsUnlessMoveCtorOfNonCopyInsertable α A
  complexity := .linear .size

theorem VectorC.reserveSpecDraft_effects (impl : VectorImpl) (v : VectorC α A) (n : Nat) :
    (VectorC.reserveSpecDraft (α := α) impl).effects v n (v.reserve impl n) := rfl

/-- [vector.capacity]/4: when reallocation happens, `capacity()` is at least the
argument of `reserve`. -/
theorem VectorC.reserve_capacity_ge (impl : VectorImpl) (hl : impl.Lawful) (v : VectorC α A)
    (n : Nat) (hn : v.capacity < n) : n ≤ (v.reserve impl n).capacity ∧
      (v.reserve impl n).storage ≠ v.storage :=
  ⟨VectorC.reserve_capacity impl hl v n, by
    unfold VectorC.reserve
    rw [if_pos (by omega : v.capacity < n)]
    simp [Nat.succ_ne_self]⟩

/-- [vector.capacity]/4: otherwise `capacity()` is equal to its previous value. -/
theorem VectorC.reserve_capacity_kept (impl : VectorImpl) (v : VectorC α A) (n : Nat)
    (h : n ≤ v.capacity) : (v.reserve impl n).capacity = v.capacity :=
  congrArg VectorC.capacity (VectorC.reserve_keeps impl v n h)

/-- [vector.capacity]/4: the reallocation condition, as a decidable alternative. -/
theorem VectorC.reserve_realloc_or_kept (impl : VectorImpl) (hl : impl.Lawful) (v : VectorC α A) (n : Nat) :
    (v.capacity < n ∧ n ≤ (v.reserve impl n).capacity ∧ (v.reserve impl n).storage ≠ v.storage) ∨
      (n ≤ v.capacity ∧ (v.reserve impl n).capacity = v.capacity ∧ (v.reserve impl n).storage = v.storage) := by
  by_cases h : n ≤ v.capacity
  · exact Or.inr ⟨h, VectorC.reserve_capacity_kept impl v n h,
      congrArg VectorC.storage (VectorC.reserve_keeps impl v n h)⟩
  · exact Or.inl ⟨by omega, VectorC.reserve_capacity impl hl v n, by
      unfold VectorC.reserve
      rw [if_pos (by omega : v.capacity < n)]
      simp [Nat.succ_ne_self]⟩

/-- [vector.capacity]/7: the size of the sequence is not changed. -/
theorem VectorC.reserve_size (impl : VectorImpl) (v : VectorC α A) (n : Nat) :
    (v.reserve impl n).size = v.size := by
  simp only [VectorC.size, VectorC.reserve_elems]

/-- [vector.capacity]/7: reallocation invalidates all references, pointers and
iterators referring to the elements, as well as the past-the-end iterator. -/
theorem VectorC.reserve_realloc_invalidates (impl : VectorImpl) (hl : impl.Lawful) (v : VectorC α A)
    (n : Nat) (hn : v.capacity < n) (it : VectorC.Iter) (h : v.Valid it) :
    ¬ (v.reserve impl n).Valid it := by
  obtain ⟨_, hne⟩ := VectorC.reserve_capacity_ge impl hl v n hn
  intro h'
  exact hne (h'.1.symm.trans h.1)

/-- [vector.capacity]/7: if no reallocation happens, the iterators remain valid. -/
theorem VectorC.reserve_keeps_valid (impl : VectorImpl) (v : VectorC α A) (n : Nat)
    (h : n ≤ v.capacity) (it : VectorC.Iter) (hvalid : v.Valid it) :
    (v.reserve impl n).Valid it := by
  rw [VectorC.reserve_keeps impl v n h]
  exact hvalid

/-- [vector.capacity]/7: the past-the-end iterator is invalidated by a reallocation
and kept otherwise. -/
theorem VectorC.reserve_end_invalidated (impl : VectorImpl) (hl : impl.Lawful) (v : VectorC α A) (n : Nat)
    (hn : v.capacity < n) : ¬ (v.reserve impl n).Valid v.end :=
  VectorC.reserve_realloc_invalidates impl hl v n hn v.end (VectorC.end_valid v)

/-- [vector.capacity]/7: no reallocation takes place during insertions after a
call to `reserve(n)` until an insertion would make the size greater than
`capacity()`. -/
theorem VectorC.reserve_no_realloc_until (impl : VectorImpl) (hl : impl.Lawful) (v : VectorC α A)
    (n : Nat) (xs : List α) (h : v.size + xs.length ≤ n) :
    ((v.reserve impl n).appendList impl xs).storage = (v.reserve impl n).storage := by
  have hcap : v.size + xs.length ≤ (v.reserve impl n).capacity := by
    rcases VectorC.reserve_realloc_or_kept impl hl v n with hl' | hr
    · have h' : (v.reserve impl n).size + xs.length ≤ n := by
        rw [VectorC.reserve_size impl v n]; exact h
      rw [← VectorC.reserve_size impl v n]
      exact Nat.le_trans h' hl'.2.1
    · have h' : (v.reserve impl n).size + xs.length ≤ n := by
        rw [VectorC.reserve_size impl v n]; exact h
      rw [hr.2.1, ← VectorC.reserve_size impl v n]
      exact Nat.le_trans h' hr.1
  have hcap' : (v.reserve impl n).size + xs.length ≤ (v.reserve impl n).capacity := by
    rw [VectorC.reserve_size impl v n]; exact hcap
  exact (VectorC.appendList_no_realloc impl (v.reserve impl n) xs hcap').1

/-! ## [vector.capacity]/8–11: `shrink_to_fit()` -/

/-- The post-states admitted by [vector.capacity]/9: the elements are kept, the
capacity does not increase, the allocator is kept, and the invariant holds. -/
def VectorC.ShrinkOutcome (v v' : VectorC α A) : Prop :=
  v'.elems = v.elems ∧ v'.capacity ≤ v.capacity ∧ v'.alloc = v.alloc ∧ v'.Invariant

theorem VectorC.ShrinkOutcome_refl (v : VectorC α A) (hv : v.Invariant) : v.ShrinkOutcome v :=
  ⟨rfl, Nat.le_refl _, rfl, hv⟩

/-- [vector.capacity]/8–10: `shrink_to_fit()` as a relation on post-states, with
the exception guarantee of /9. -/
noncomputable def VectorC.shrinkToFitSpecDraft : MemberSpec (VectorC α A) Unit Unit where
  pre := fun _ _ => VectorC.moveInsertable α
  effects v _ v' := v.ShrinkOutcome v'
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .moveCtor]
  onException := noEffectsUnlessMoveCtorOfNonCopyInsertable α A
  complexity := .ifReallocation (.linear .size) .constant

/-- [vector.capacity]/9: the request is non-binding: doing nothing (no reallocation)
is an admissible outcome. -/
theorem VectorC.shrinkToFit_may_do_nothing (v : VectorC α A) (hv : v.Invariant) :
    (VectorC.shrinkToFitSpecDraft (α := α)).effects v () v := v.ShrinkOutcome_refl hv

/-- [vector.capacity]/9: reducing `capacity()` to `size()` by reallocation is also an
admissible outcome. -/
def VectorC.fit (v : VectorC α A) : VectorC α A := ⟨v.elems, v.size, v.storage + 1, v.alloc⟩

theorem VectorC.shrinkToFit_may_fit (v : VectorC α A) (hv : v.Invariant) :
    v.ShrinkOutcome (v.fit) := by
  refine ⟨rfl, ?_, rfl, Nat.le_refl _⟩
  show (v.fit).capacity ≤ v.capacity
  exact Nat.le_trans (Nat.le_of_eq rfl) hv

theorem VectorC.fit_reallocates (v : VectorC α A) : (v.fit).storage ≠ v.storage :=
  Nat.succ_ne_self _

theorem VectorC.fit_capacity (v : VectorC α A) : (v.fit).capacity = v.size := rfl

/-- [vector.capacity]/11: reallocation invalidates all references, pointers and
iterators referring to the elements, as well as the past-the-end iterator. -/
theorem VectorC.shrinkToFit_realloc_invalidates {v v' : VectorC α A} (h : v.ShrinkOutcome v')
    (hne : v'.storage ≠ v.storage) (it : VectorC.Iter) (hvalid : v.Valid it) :
    ¬ v'.Valid it := fun h' => hne (h'.1.symm.trans hvalid.1)

theorem VectorC.shrinkToFit_end_invalidated {v v' : VectorC α A} (h : v.ShrinkOutcome v')
    (hne : v'.storage ≠ v.storage) : ¬ v'.Valid v.end :=
  VectorC.shrinkToFit_realloc_invalidates h hne v.end (VectorC.end_valid v)

/-- [vector.capacity]/11: if no reallocation happens, they remain valid. -/
theorem VectorC.shrinkToFit_keeps_valid {v v' : VectorC α A} (h : v.ShrinkOutcome v')
    (heq : v'.storage = v.storage) (it : VectorC.Iter) (hvalid : v.Valid it) : v'.Valid it := by
  refine ⟨hvalid.1.trans heq.symm, ?_⟩
  show it.index ≤ v'.elems.length
  rw [h.1]
  exact hvalid.2

/-- [vector.capacity]/9: "It does not increase `capacity()`, but may reduce `capacity()`". -/
theorem VectorC.shrinkToFit_capacity_not_increased {v v' : VectorC α A}
    (h : v.ShrinkOutcome v') : v'.capacity ≤ v.capacity := h.2.1

/-! ## [vector.capacity]/14–19: `resize(sz)` and `resize(sz, c)` -/

/-- [vector.capacity]/14–16: `resize(sz)` with its precondition, and the weaker
exception guarantee "no effects unless the move constructor of a non-CopyInsertable
`T` throws". -/
noncomputable def VectorC.resizeDefaultSpec (impl : VectorImpl) : MemberSpec (VectorC α A) Nat Unit where
  pre := fun _ _ => VectorC.moveInsertable α ∧ VectorC.defaultInsertable α
  effects v sz v' := ∃ d : α, v' = v.resize impl sz d
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .moveCtor, .defaultCtor]
  onException := noEffectsUnlessMoveCtorOfNonCopyInsertable α A
  complexity := .linear .inserted

/-- [vector.capacity]/17–19: `resize(sz, c)` with its precondition; "If an exception is
thrown, there are no effects". -/
def VectorC.resizeCopySpecDraft (impl : VectorImpl) : MemberSpec (VectorC α A) (Nat × α) Unit where
  pre := fun _ _ => VectorC.copyInsertable α
  effects v a v' := v' = v.resize impl a.1 a.2
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .copyCtor]
  onException := fun _ => .noEffects
  complexity := .linear .inserted

theorem VectorC.resizeCopySpecDraft_no_effects (impl : VectorImpl) (e : Exception) (v : VectorC α A) :
    ((VectorC.resizeCopySpecDraft (α := α) impl).onException e).holds v v ↔ v = v := Iff.rfl

/-- [vector.capacity]/15, /18: if `sz < size()` the last `size() - sz` elements are
erased; otherwise `sz - size()` elements are appended. -/
theorem VectorC.resize_shrinks_or_grows (impl : VectorImpl) (v : VectorC α A) (sz : Nat) (d : α) :
    (sz ≤ v.size ∧ (v.resize impl sz d).elems = v.elems.take sz) ∨
      (v.size ≤ sz ∧ (v.resize impl sz d).size = sz ∧
        (v.resize impl sz d).elems.take v.size = v.elems) := by
  rcases Nat.le_total sz v.size with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [VectorC.resize_shrink impl v sz d h]
    show (v.elems.take sz ++ v.elems.drop v.elems.length) = v.elems.take sz
    rw [List.drop_length]
    exact List.append_nil _
  · refine Or.inr ⟨h, VectorC.resize_size impl v sz d, ?_⟩
    have hp := VectorC.resize_prefix impl v sz d
    rw [Nat.min_eq_right h, show v.size = v.elems.length from rfl, List.take_length] at hp
    exact hp

end CppStd.Containers.Part05
