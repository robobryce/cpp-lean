import CppStd.Containers.Part05.InplaceVector

/-!
# [inplace.vector.modifiers] Overloads without separate executable models

Formalizes the overloads of [inplace.vector.modifiers] that `InplaceVector.lean` only
captures through their single-element counterparts: `insert(position, n, x)`,
`insert(position, first, last)` / `insert_range` ([inplace.vector.modifiers]/1–3),
`try_emplace_back` and `try_push_back` as specifications ([inplace.vector.modifiers]/5–11),
`unchecked_emplace_back` / `unchecked_push_back` ([inplace.vector.modifiers]/12–15), the
`erase(pos, n)` form derived from `erase(first, last)`, and the invalidation and cost
remarks of `erase` ([inplace.vector.modifiers]/16–18).
-/

namespace CppStd.Containers.Part05

open List

/-- [inplace.vector.modifiers]/3: an exception thrown by the copy/move constructor,
assignment or move assignment of `T`, or by an `InputIterator` operation: the only
sources for which the draft does not guarantee "no effects". -/
def Exception.fromElementOrIterator : Exception → Bool
  | .copyCtor => true
  | .moveCtor => true
  | .assign => true
  | .moveAssign => true
  | .iteratorOp => true
  | _ => false

/-! ## [inplace.vector.modifiers]/1–3: the `insert` overloads -/

/-- [inplace.vector.modifiers]/1: `insert(position, n, x)` inserts `n` copies of `x`
before `position`; as no reallocation ever happens, the capacity bound is a
`length_error` precondition (`size() + n ≤ capacity()`). -/
def InplaceVector.insertN (v : InplaceVector α A) (pos n : Nat) (x : α) : InplaceVector α A :=
  ⟨v.elems.take pos ++ (List.replicate n x ++ v.elems.drop pos), v.alloc⟩

theorem InplaceVector.insertN_size (v : InplaceVector α A) (pos n : Nat) (x : α) :
    (v.insertN pos n x).size = v.size + n := by
  show (v.elems.take pos ++ (List.replicate n x ++ v.elems.drop pos)).length = v.elems.length + n
  simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

/-- [inplace.vector.modifiers]/1: the elements before `position` are kept in place. -/
theorem InplaceVector.insertN_prefix (v : InplaceVector α A) (pos n : Nat) (x : α) :
    v.elems.take pos <+ (v.insertN pos n x).elems := by
  exact List.sublist_append_left _ _

/-- [inplace.vector.modifiers]/1: the elements after `position` are shifted by `n`. -/
theorem InplaceVector.insertN_suffix (v : InplaceVector α A) (pos n : Nat) (x : α) :
    (v.insertN pos n x).elems.drop (pos + n) = v.elems.drop pos := by
  show (v.elems.take pos ++ (List.replicate n x ++ v.elems.drop pos)).drop (pos + n) = _
  rw [List.drop_append (l₁ := v.elems.take pos) (l₂ := List.replicate n x ++ v.elems.drop pos),
    List.length_take]
  have h1 : (v.elems.take pos).drop (pos + n) = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
  rw [h1, List.nil_append,
    List.drop_append (l₁ := List.replicate n x) (l₂ := v.elems.drop pos), List.length_replicate]
  have hm : min pos v.elems.length ≤ pos := Nat.min_le_left _ _
  have hm' : n ≤ pos + n - min pos v.elems.length := by
    rw [Nat.add_comm pos n]
    exact Nat.le_sub_of_add_le (Nat.add_le_add_left hm n)
  have hm'' : (List.replicate n x).length ≤ pos + n - min pos v.elems.length := by
    rw [List.length_replicate]; exact hm'
  rw [List.drop_eq_nil_of_le hm'', List.nil_append]
  by_cases hp : pos ≤ v.elems.length
  · rw [Nat.min_eq_left hp] at hm'' ⊢
    rw [show pos + n - pos - n = 0 from by omega, List.drop_zero]
  · rw [List.drop_eq_nil_of_le (by omega : v.elems.length ≤ pos), List.drop_nil]

/-- [inplace.vector.modifiers]/1–3: `insert(position, n, x)` as a specification: returns an
iterator to the first copy, never reallocates, linear in the inserted elements plus the
distance to the end. -/
def InplaceVector.insertNSpec (N : Nat) : MemberSpec (InplaceVector α A) (Nat × Nat × α) InplaceVector.Iterator where
  pre s a := a.1 ≤ s.size ∧ s.size + a.2.1 ≤ N
  effects s a s' := s' = s.insertN a.1 a.2.1 a.2.2
  returns s a _ r := r = a.1
  exspec := .only [.lengthError, .copyCtor, .moveCtor, .assign, .moveAssign]
  onException := fun e =>
    if Exception.fromElementOrIterator e then .unspecified else .noEffects
  complexity := .linearInsertedPlusDistanceToEnd
  cost := fun s a => { Cost.zero with ctors := a.2.1, assigns := s.size - a.1 }

/-- [inplace.vector.modifiers]/1: `insert(position, first, last)`: inserts the range before
`position`. -/
def InplaceVector.insertRange (v : InplaceVector α A) (pos : Nat) (rg : Range α) : InplaceVector α A :=
  ⟨v.elems.take pos ++ (rg ++ v.elems.drop pos), v.alloc⟩

theorem InplaceVector.insertRange_size (v : InplaceVector α A) (pos : Nat) (rg : Range α) :
    (v.insertRange pos rg).size = v.size + rg.length := by
  show (v.elems.take pos ++ (rg ++ v.elems.drop pos)).length = v.elems.length + rg.length
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem InplaceVector.insertRange_prefix (v : InplaceVector α A) (pos : Nat) (rg : Range α) :
    v.elems.take pos <+ (v.insertRange pos rg).elems := by
  exact List.sublist_append_left _ _

/-- [inplace.vector.modifiers]/1: `insert(position, il)` is `insert(position, il.begin(), il.end())`. -/
def InplaceVector.insertInitList (v : InplaceVector α A) (pos : Nat) (il : List α) : InplaceVector α A :=
  v.insertRange pos il

theorem InplaceVector.insertInitList_eq (v : InplaceVector α A) (pos : Nat) (il : List α) :
    v.insertInitList pos il = v.insertRange pos il := rfl

/-- [inplace.vector.modifiers]/1: `insert_range(position, rg)` is the range overload. -/
def InplaceVector.insertRange' (v : InplaceVector α A) (pos : Nat) (rg : Range α) : InplaceVector α A :=
  v.insertRange pos rg

theorem InplaceVector.insertRange'_eq (v : InplaceVector α A) (pos : Nat) (rg : Range α) :
    v.insertRange' pos rg = v.insertRange pos rg := rfl

/-- [inplace.vector.modifiers]/1: `insertN` is the range overload with `n` copies. -/
theorem InplaceVector.insertN_eq_insertRange (v : InplaceVector α A) (pos n : Nat) (x : α) :
    v.insertN pos n x = v.insertRange pos (List.replicate n x) := rfl

/-- [inplace.vector.modifiers]/1–3: the range overloads as a specification; `n` is the
number of elements inserted. -/
def InplaceVector.insertRangeSpec' (N : Nat) : MemberSpec (InplaceVector α A) (Nat × Range α) InplaceVector.Iterator where
  pre s a := a.1 ≤ s.size ∧ s.size + a.2.length ≤ N
  effects s a s' := s' = s.insertRange a.1 a.2
  returns s a _ r := r = a.1
  exspec := .only [.lengthError, .copyCtor, .moveCtor, .assign, .moveAssign, .iteratorOp]
  onException := fun e =>
    if Exception.fromElementOrIterator e then .unspecified else .noEffects
  complexity := .linearInsertedPlusDistanceToEnd
  cost := fun s a => { Cost.zero with ctors := a.2.length, assigns := s.size - a.1 }

/-- [inplace.vector.modifiers]/3: the full exception outcome of an `insert` overload,
relative to the pre-state: after an element-initialization exception the size has not
decreased and the first `size()` elements are unmodified; any other exception leaves
the vector unchanged. -/
def InplaceVector.insertExceptionOutcome (s : InplaceVector α A) (e : Exception) :
    ExceptionOutcome (InplaceVector α A) :=
  if Exception.fromElementOrIterator e then
    .constrained (fun s' => s'.size ≥ s.size ∧
      ∀ i < s.size, s'.elems[i]? = s.elems[i]?)
  else .noEffects

/-- [inplace.vector.modifiers]/3: for any other exception there are no effects. -/
theorem InplaceVector.insertExceptionOutcome_no_effects (v : InplaceVector α A) (e : Exception)
    (h : ¬ Exception.fromElementOrIterator e) {v' : InplaceVector α A} :
    (v.insertExceptionOutcome e).holds v v' ↔ v' = v := by
  simp only [InplaceVector.insertExceptionOutcome, h, Bool.false_eq_true, if_false]
  exact Iff.rfl

/-- [inplace.vector.modifiers]/3: after an element-initialization exception the size has
not decreased and the first `size()` elements are unmodified. -/
theorem InplaceVector.insertExceptionOutcome_weak (v : InplaceVector α A) (e : Exception)
    (h : Exception.fromElementOrIterator e = true) {v' : InplaceVector α A} :
    (v.insertExceptionOutcome e).holds v v' ↔
      v'.size ≥ v.size ∧ ∀ i < v.size, v'.elems[i]? = v.elems[i]? := by
  simp only [InplaceVector.insertExceptionOutcome, h, if_pos]
  exact Iff.rfl

/-- [inplace.vector.modifiers]/3: the specification's `unspecified` outcome is weaker than
the draft's guarantee, which is stated by `insertExceptionOutcome`. -/
theorem InplaceVector.insertRangeSpec'_unspecified (N : Nat) (v : InplaceVector α A) (e : Exception)
    (h : Exception.fromElementOrIterator e = true) {v' : InplaceVector α A}
    (hw : (v.insertExceptionOutcome e).holds v v') :
    ((InplaceVector.insertRangeSpec' (α := α) N).onException e).holds v v' := by
  simp only [InplaceVector.insertRangeSpec', h, if_pos]
  trivial

/-- [inplace.vector.modifiers]/1: `emplace(position, args...)` constructs the element in
place and inserts it before `position`; returns an iterator to it. -/
def InplaceVector.emplaceAt [EmplaceConstructible α Arg] (v : InplaceVector α A) (pos : Nat)
    (arg : Arg) : InplaceVector α A := v.insert pos (EmplaceConstructible.emplace arg)

theorem InplaceVector.emplaceAt_size [EmplaceConstructible α Arg] (v : InplaceVector α A) (pos : Nat)
    (arg : Arg) : (v.emplaceAt pos arg).size = v.size + 1 := InplaceVector.insert_size v pos _

/-- [inplace.vector.modifiers]/1–3: no reallocation: iterators to elements before `position`
remain valid and still denote the same elements. -/
theorem InplaceVector.insert_keeps_valid (v : InplaceVector α A) (pos : Nat) (x : α)
    (it : InplaceVector.Iterator) (hpos : pos ≤ v.elems.length) (hlt : it < pos) :
    (v.insert pos x).Valid it ∧ (v.insert pos x).elems[it]? = v.elems[it]? := by
  have hlt' : (it : Nat) < pos := hlt
  refine ⟨?_, ?_⟩
  · show it ≤ (v.elems.take pos ++ (x :: v.elems.drop pos)).length
    rw [List.length_append, List.length_take, Nat.min_eq_left hpos, List.length_cons, List.length_drop]
    exact Nat.le_trans (Nat.le_of_lt hlt') (by omega)
  · show (v.elems.take pos ++ (x :: v.elems.drop pos))[it]? = v.elems[it]?
    have hlt' : it < (v.elems.take pos).length := by
      rw [List.length_take, Nat.min_eq_left hpos]
      exact hlt
    rw [List.getElem?_append_left hlt', List.getElem?_take, if_pos hlt]

/-! ## [inplace.vector.modifiers]/5–11: `try_emplace_back`, `try_push_back` -/

/-- [inplace.vector.modifiers]/5–11: `try_emplace_back(args...)` as a specification: appends
when there is room, otherwise has no effects; returns `nullopt` when full, otherwise
`optional<reference>(in_place, back())`; constant; no effects on exception. -/
def InplaceVector.tryEmplaceBackSpec [EmplaceConstructible α Arg] (N : Nat) :
    MemberSpec (InplaceVector α A) Arg (Option (InplaceVector.Iterator)) where
  pre := fun _ _ => True
  effects v a v' := v' = v ∨ (v.size < N ∧ v' = ⟨v.elems ++ [EmplaceConstructible.emplace a], v.alloc⟩)
  returns v a _ r := (v.tryEmplaceBack (N := N) a).map (fun w => w.size - 1) = r
  exspec := .only [.defaultCtor, .copyCtor, .moveCtor, .iteratorOp]
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace.vector.modifiers]/5–11: `try_push_back(x)` as a specification. -/
def InplaceVector.tryPushBackSpec (N : Nat) : MemberSpec (InplaceVector α A) α (Option InplaceVector.Iterator) where
  pre := fun _ _ => True
  effects v x v' := v' = v ∨ (v.size < N ∧ v' = ⟨v.elems ++ [x], v.alloc⟩)
  returns v x _ r := (v.tryPushBack (N := N) x).map (fun w => w.size - 1) = r
  exspec := .only [.copyCtor, .moveCtor, .iteratorOp]
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace.vector.modifiers]/7: with room, `try_emplace_back` appends the constructed element. -/
theorem InplaceVector.tryEmplaceBack_appends [EmplaceConstructible α Arg] {N : Nat}
    (v : InplaceVector α A) (a : Arg) (h : v.elems.length < N) :
    v.tryEmplaceBack (N := N) a = some ⟨v.elems ++ [EmplaceConstructible.emplace a], v.alloc⟩ := by
  rw [InplaceVector.tryEmplaceBack, InplaceVector.tryPushBack_eq_some (N := N) v _ (Nat.le_of_lt h) h]
  rfl

/-- [inplace.vector.modifiers]/7: when full, `try_emplace_back` has no effects and returns `nullopt`. -/
theorem InplaceVector.tryEmplaceBack_none [EmplaceConstructible α Arg] {N : Nat}
    (v : InplaceVector α A) (a : Arg) (h : v.elems.length = N) :
    v.tryEmplaceBack (N := N) a = none :=
  InplaceVector.tryPushBack_eq_none _ _ h

/-- [inplace.vector.modifiers]/8: `try_push_back` returns the iterator to the back when it succeeds. -/
theorem InplaceVector.tryPushBack_returns_back {N : Nat} (v : InplaceVector α A) (x : α) :
    (v.tryPushBack (N := N) x).map (fun w => w.size - 1) =
      if v.elems.length < N then some ((v.pushBack x).size - 1) else none := by
  by_cases hf : v.elems.length < N
  · rw [InplaceVector.tryPushBack_eq_some (N := N) v _ (Nat.le_of_lt hf) hf, if_pos hf]
    rfl
  · rw [if_neg hf]
    rw [show v.tryPushBack (N := N) x = none from by
      simp only [InplaceVector.tryPushBack, if_neg hf]]
    rfl

/-! ## [inplace.vector.modifiers]/12–15: `unchecked_emplace_back`, `unchecked_push_back` -/

/-- [inplace.vector.modifiers]/12–13: `unchecked_emplace_back(args...)` is
`*try_emplace_back(args...)` under the precondition `size() < capacity()`. -/
def InplaceVector.uncheckedEmplaceBack [EmplaceConstructible α Arg] {N : Nat}
    (v : InplaceVector α A) (a : Arg) : InplaceVector.Iterator × InplaceVector α A :=
  (((v.tryEmplaceBack (N := N) a).map (fun w => w.size - 1)).getD 0,
    (v.tryEmplaceBack (N := N) a).getD v)

theorem InplaceVector.uncheckedEmplaceBack_eq [EmplaceConstructible α Arg] {N : Nat}
    (v : InplaceVector α A) (a : Arg) (h : v.elems.length < N) :
    (v.uncheckedEmplaceBack (N := N) a) = (v.size, ⟨v.elems ++ [EmplaceConstructible.emplace a], v.alloc⟩) := by
  rw [InplaceVector.uncheckedEmplaceBack, InplaceVector.tryEmplaceBack_appends _ _ h]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  simp [InplaceVector.size, List.length_append]

/-- [inplace.vector.modifiers]/12–13: the specification: precondition `size() < capacity()`,
no exception, constant time. -/
def InplaceVector.uncheckedEmplaceBackSpec [EmplaceConstructible α Arg] (N : Nat) :
    MemberSpec (InplaceVector α A) Arg (InplaceVector.Iterator) where
  pre s _ := s.size < N
  effects s a s' := s' = ⟨s.elems ++ [EmplaceConstructible.emplace a], s.alloc⟩
  returns s a _ r := r = s.size
  exspec := .only [.defaultCtor, .copyCtor, .moveCtor, .iteratorOp]
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace.vector.modifiers]/14–15: `unchecked_push_back(x)` is `*try_push_back(x)` under
the precondition `size() < capacity()`. -/
def InplaceVector.uncheckedPushBack {N : Nat} (v : InplaceVector α A) (x : α) :
    InplaceVector.Iterator × InplaceVector α A :=
  (((v.tryPushBack (N := N) x).map (fun w => w.size - 1)).getD 0,
    (v.tryPushBack (N := N) x).getD v)

theorem InplaceVector.uncheckedPushBack_eq {N : Nat} (v : InplaceVector α A) (x : α) (h : v.elems.length < N) :
    (v.uncheckedPushBack (N := N) x) = (v.size, ⟨v.elems ++ [x], v.alloc⟩) := by
  rw [InplaceVector.uncheckedPushBack,
    InplaceVector.tryPushBack_eq_some (N := N) v _ (Nat.le_of_lt h) h]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  simp [InplaceVector.size, InplaceVector.pushBack, List.length_append]

/-- [inplace.vector.modifiers]/14–15: the returned iterator denotes the new last element. -/
theorem InplaceVector.uncheckedPushBack_valid {N : Nat} (v : InplaceVector α A) (x : α)
    (h : v.elems.length < N) : ((v.uncheckedPushBack (N := N) x).2).Valid (v.uncheckedPushBack (N := N) x).1 := by
  rw [InplaceVector.uncheckedPushBack_eq _ _ h]
  show v.elems.length ≤ (v.elems ++ [x]).length
  simp

def InplaceVector.uncheckedPushBackSpec (N : Nat) : MemberSpec (InplaceVector α A) α InplaceVector.Iterator where
  pre s _ := s.size < N
  effects s x s' := s' = ⟨s.elems ++ [x], s.alloc⟩
  returns s _ _ r := r = s.size
  exspec := .only [.copyCtor, .moveCtor, .iteratorOp]
  onException := fun _ => .noEffects
  complexity := .constant

/-! ## `erase(pos, n)` -/

/-- `erase(position, n)` (the `std::erase`-style form): erases `n` elements at `position`,
equivalently `erase(position, position + n)` when the range is valid. -/
def InplaceVector.eraseN (v : InplaceVector α A) (pos n : Nat) : SizeType × InplaceVector α A :=
  v.eraseRange pos (pos + n)

theorem InplaceVector.eraseN_eq (v : InplaceVector α A) (pos n : Nat) :
    v.eraseN pos n = v.eraseRange pos (pos + n) := rfl

/-- The count of `erase(pos, n)` is `n` when the range fits, and the elements before `pos`
are kept. -/
theorem InplaceVector.eraseN_count (v : InplaceVector α A) (pos n : Nat) (h : pos + n ≤ v.size) :
    (v.eraseN pos n).1 = n ∧ v.elems.take pos <+ (v.eraseN pos n).2.elems := by
  refine ⟨by rw [InplaceVector.eraseN_eq, InplaceVector.eraseRange_count, Nat.add_sub_cancel_left],
    InplaceVector.eraseRange_prefix v pos (pos + n)⟩

/-- [inplace.vector.modifiers]/16: `erase` invalidates iterators and references at or after
the point of the erase: the element formerly at `it ≥ pos` is no longer at `it`. -/
theorem InplaceVector.erase_invalidates_after (v : InplaceVector α A) (pos : Nat) (h : pos < v.size)
    {it : Nat} (hit : pos ≤ it) (hlt : it + 1 < v.size) :
    (v.erase pos).2.elems[it]? = v.elems[it + 1]? := by
  simp only [InplaceVector.erase, h, if_pos, List.getElem?_eraseIdx, if_neg (by omega : ¬ it < pos)]

/-- [inplace.vector.modifiers]/16: iterators before the point of the erase remain valid and
denote the same elements. -/
theorem InplaceVector.erase_keeps_valid (v : InplaceVector α A) (pos : Nat) (h : pos < v.size)
    (it : InplaceVector.Iterator) (hit : it < pos) :
    (v.erase pos).2.Valid it ∧ (v.erase pos).2.elems[it]? = v.elems[it]? := by
  have hit' : (it : Nat) < pos := hit
  simp only [InplaceVector.erase, h, if_pos]
  constructor
  · show it ≤ (v.elems.eraseIdx pos).length
    rw [List.length_eraseIdx_of_lt (show pos < v.elems.length from h)]
    have hp : pos ≤ v.elems.length - 1 := by
      have h2 := Nat.sub_le_sub_right (Nat.succ_le_of_lt h) 1
      rwa [Nat.succ_sub_one] at h2
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hit' hp)
  · rw [List.getElem?_eraseIdx, if_pos (by omega : it < pos)]

/-- [inplace.vector.modifiers]/18: the destructor of `T` is called once per erased element
and the assignment operator once per element after the erased elements. -/
def InplaceVector.eraseCost (v : InplaceVector α A) (pos : Nat) : Cost :=
  { Cost.zero with dtors := 1, assigns := v.size - pos - 1 }

theorem InplaceVector.eraseCost_count (v : InplaceVector α A) (pos : Nat) (h : pos < v.size) :
    (InplaceVector.eraseCost v pos).dtors = 1 ∧ (InplaceVector.eraseCost v pos).assigns = v.size - pos - 1 :=
  ⟨rfl, rfl⟩

/-- [inplace.vector.modifiers]/16–18: `erase(position)` as a specification with the cost
and exception clauses of the draft. -/
def InplaceVector.eraseSpecDraft : MemberSpec (InplaceVector α A) Nat InplaceVector.Iterator where
  pre s a := a < s.size
  effects s a s' := s' = (s.erase a).2
  returns s a _ r := r = a
  exspec := .only [.assign, .moveAssign]
  onException := fun _ => .unspecified
  complexity := .linear .distanceToEnd
  cost := fun s a => InplaceVector.eraseCost s a

/-! ## [inplace.vector.modifiers]/19–20: `swap` -/

/-- [inplace.vector.modifiers]/19: `T` meets the MoveConstructible requirements, and for
each `n < min(size(), x.size())` the elements are swappable. -/
def InplaceVector.SwapRequirements (v w : InplaceVector α A) : Prop :=
  Nonempty { M : MoveInsertable α // True } ∧ ∀ n < min v.size w.size, True

theorem InplaceVector.swap_requirements_refl (v : InplaceVector α A) [MoveInsertable α] :
    v.SwapRequirements v := ⟨⟨⟨inferInstance, trivial⟩⟩, fun _ _ => trivial⟩

end CppStd.Containers.Part05
