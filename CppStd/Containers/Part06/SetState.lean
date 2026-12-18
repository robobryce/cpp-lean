import CppStd.Containers.Part06.MultiMapState

/-!
# Model of `set` and `multiset`

The elements are the keys themselves, ordered by `Compare Key` directly;
`Wf` is for `set` (unique, strictly sorted) and `WfMulti` for `multiset`
(equivalent keys adjacent).
-/

namespace CppStd.Containers.Part06

variable {Key : Type}

/-- The state of a `set<Key, Compare, Allocator>` / `multiset<...>`: the comparison
object and the elements in container order. -/
structure SetState (Key : Type) where
  /-- `key_comp()` -/
  comp : Compare Key
  /-- The elements in container order. -/
  elems : List Key

/-- Well-formedness for `set`: strictly sorted, so each key occurs at most once. -/
def SetState.Wf (s : SetState Key) : Prop := StrictSorted s.comp s.elems

/-- Well-formedness for `multiset`: non-decreasing. -/
def SetState.WfMulti (s : SetState Key) : Prop := NonDec s.comp s.elems

/-- `size()` -/
def SetState.size (s : SetState Key) : Nat := s.elems.length

/-- `empty()` -/
def SetState.empty (s : SetState Key) : Bool := s.elems.isEmpty

/-- `end()` -/
def SetState.end (s : SetState Key) : Nat := s.elems.length

/-- `key_comp()` -/
def SetState.keyComp (s : SetState Key) : Compare Key := s.comp

/-- `value_comp()`: for `set` and `multiset` it is `key_comp()`
([associative.reqmts]: `key_type` is `value_type`). -/
def SetState.valueComp (s : SetState Key) : Compare Key := s.keyComp

theorem SetState.valueComp_eq (s : SetState Key) : s.valueComp = s.keyComp := rfl

/-- `lower_bound(k)` -/
def SetState.lowerBound (k : Key) (s : SetState Key) : Nat := (keyProbe s.comp k).lowerBound s.elems

/-- `upper_bound(k)` -/
def SetState.upperBound (k : Key) (s : SetState Key) : Nat := (keyProbe s.comp k).upperBound s.elems

/-- `equal_range(k)` -/
def SetState.equalRange (k : Key) (s : SetState Key) : Nat × Nat := (s.lowerBound k, s.upperBound k)

/-- Heterogeneous `lower_bound(x)` / `upper_bound(x)` ([set.modifiers]/1: `Compare::is_transparent`). -/
def SetState.lowerBoundH (s : SetState Key) (h : HeteroKey s.comp K) (x : K) : Nat :=
  (h x).lowerBound s.elems

def SetState.upperBoundH (s : SetState Key) (h : HeteroKey s.comp K) (x : K) : Nat :=
  (h x).upperBound s.elems

/-- `find(k)`: the position of an element equivalent to `k`, or `end()`. -/
def SetState.find (k : Key) (s : SetState Key) : Nat := (keyProbe s.comp k).find s.elems

/-- Heterogeneous `find(x)`. -/
def SetState.findH (s : SetState Key) (h : HeteroKey s.comp K) (x : K) : Nat := (h x).find s.elems

/-- `contains(k)` -/
def SetState.contains (k : Key) (s : SetState Key) : Bool := (keyProbe s.comp k).contains s.elems

/-- Heterogeneous `contains(x)`. -/
def SetState.containsH (s : SetState Key) (h : HeteroKey s.comp K) (x : K) : Bool :=
  (h x).contains s.elems

/-- `count(k)`: 0 or 1 for `set`, any number for `multiset`. -/
def SetState.count (k : Key) (s : SetState Key) : Nat := (keyProbe s.comp k).count s.elems

theorem SetState.count_eq_range (k : Key) (s : SetState Key) :
    s.count k = s.upperBound k - s.lowerBound k := rfl

/-- `contains` is `find != end()` ([associative.reqmts]). -/
theorem SetState.contains_iff_find' (k : Key) (s : SetState Key) :
    s.contains k = true ↔ s.find k ≠ s.end := by
  simp only [SetState.contains, SetState.find, SetState.end, Probe.contains, decide_eq_true_iff]
  exact ⟨fun h => Nat.ne_of_lt h, fun h => Nat.lt_of_le_of_ne ((keyProbe s.comp k).find_le_length s.elems) h⟩

/-- For a `set`, `count` is at most one ([set.overview]: unique keys). -/
theorem SetState.count_le_one {k : Key} {s : SetState Key} (h : s.Wf) : s.count k ≤ 1 :=
  (keyProbe s.comp k).count_le_one h

/-- In a well-formed `set`, `find` returns the index of the element equivalent to `k`. -/
theorem SetState.find_of_mem {k : Key} {s : SetState Key} (h : s.Wf) {i : Nat} {e : Key}
    (he : s.elems[i]? = some e) (heq : s.comp.Equiv e k) : s.find k = i :=
  (keyProbe s.comp k).find_of_mem h he heq.1 heq.2

/-- `insert(x)` for `set` ([set.modifiers]/4): inserts unless an equivalent key is present. -/
def SetState.insert (x : Key) (s : SetState Key) : SetState Key × InsertReturn Key :=
  (⟨s.comp, (insertUniq s.comp x s.elems).1⟩,
    ⟨(insertUniq s.comp x s.elems).2.1, (insertUniq s.comp x s.elems).2.2,
      if (insertUniq s.comp x s.elems).2.2 then none else some x⟩)

theorem SetState.insert_wf {x : Key} {s : SetState Key} (h : s.Wf) : (s.insert x).1.Wf :=
  insertUniq_sorted h

/-- [set.modifiers]/4 Returns: the second component is `true` iff the insertion
happened, i.e. no equivalent key was present. -/
theorem SetState.insert_inserted_iff {x : Key} {s : SetState Key} (h : s.Wf) :
    (s.insert x).2.inserted = true ↔ s.contains x = false := by
  unfold insert
  by_cases hf : ((keyProbe s.comp x).find s.elems) < s.elems.length
  · rw [insertUniq_of_found hf, ite_eq_right (by simp), SetState.contains, Probe.contains]
    simp [hf]
  · rw [insertUniq_of_notFound hf, ite_eq_left rfl, SetState.contains, Probe.contains]
    simp [hf]

/-- When inserted, `position` points to the inserted element and `node` is empty. -/
theorem SetState.insert_elem {x : Key} {s : SetState Key} (h : s.Wf)
    (hi : (s.insert x).2.inserted = true) : (s.insert x).1.elems[(s.insert x).2.position]? = some x := by
  have hf : ¬ ((keyProbe s.comp x).find s.elems) < s.elems.length := by
    intro hf
    rw [insert_inserted_iff h, SetState.contains, Probe.contains] at hi
    simp [hf] at hi
  unfold insert
  rw [insertUniq_of_notFound hf, ite_eq_left rfl]
  exact insertAt_getElem_self ((keyProbe s.comp x).lowerBound_le_length s.elems)

/-- `insert(hint, x)` ([set.modifiers]/5). -/
def SetState.insertHint (i : Nat) (x : Key) (s : SetState Key) : SetState Key × InsertReturn Key :=
  if ((keyProbe s.comp x).find s.elems) < s.elems.length then
    (s, ⟨(keyProbe s.comp x).find s.elems, false, some x⟩)
  else
    let r := insertMultiHint s.comp x i s.elems
    (⟨s.comp, r.1⟩, ⟨r.2, true, none⟩)

/-- `insert(first, last)` ([set.modifiers]/7): inserts each element in range order. -/
def SetState.insertRange (xs : List Key) (s : SetState Key) : SetState Key :=
  xs.foldl (fun acc x => (acc.insert x).1) s

theorem SetState.insertRange_wf {xs : List Key} {s : SetState Key} (h : s.Wf) :
    (s.insertRange xs).Wf := by
  unfold insertRange
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih (insert_wf h)

/-- `insert(nh)` ([set.modifiers]/13). -/
def SetState.insertNode (nh : Option Key) (s : SetState Key) : SetState Key × InsertReturn Key :=
  let r := insertNodeUniq s.comp nh s.elems
  (⟨s.comp, r.1⟩, r.2)

theorem SetState.insertNode_wf {nh : Option Key} {s : SetState Key} (h : s.Wf) :
    (s.insertNode nh).1.Wf := insertNodeUniq_sorted h

/-- [set.modifiers]/13: an empty node handle has no effect. -/
theorem SetState.insertNode_none {s : SetState Key} :
    s.insertNode none = (s, ⟨s.elems.length, false, none⟩) := rfl

/-- `erase(it)` ([set.modifiers]/22]). -/
def SetState.eraseAt (i : Nat) (s : SetState Key) : SetState Key × Nat :=
  (⟨s.comp, (_root_.CppStd.Containers.Part06.eraseAt i s.elems).1⟩, (_root_.CppStd.Containers.Part06.eraseAt i s.elems).2)

theorem SetState.eraseAt_wf {i : Nat} {s : SetState Key} (h : s.Wf) : (s.eraseAt i).1.Wf :=
  _root_.CppStd.Containers.Part06.eraseAt_sorted h

/-- [set.modifiers]/22 Returns: an iterator to the element following the erased one. -/
theorem SetState.eraseAt_returns {i : Nat} {s : SetState Key} (hi : i < s.elems.length)
    {e : Key} (he : s.elems[i + 1]? = some e) : (s.eraseAt i).1.elems[(s.eraseAt i).2]? = some e :=
  _root_.CppStd.Containers.Part06.eraseAt_next hi he

/-- `erase(first, last)` ([set.modifiers]/23]). -/
def SetState.eraseRange (i j : Nat) (s : SetState Key) : SetState Key × Nat :=
  (⟨s.comp, _root_.CppStd.Containers.Part06.eraseRange i j s.elems⟩, i)

theorem SetState.eraseRange_wf {i j : Nat} {s : SetState Key} (h : s.Wf) (hij : i ≤ j) :
    (s.eraseRange i j).1.Wf :=
  _root_.CppStd.Containers.Part06.eraseRange_sorted s.elems i j hij h

/-- `erase(k)` ([set.modifiers]/24]): erases all elements equivalent to `k`,
returns `count(k)`. -/
def SetState.eraseKey (k : Key) (s : SetState Key) : SetState Key × Nat :=
  let r := _root_.CppStd.Containers.Part06.eraseKey (keyProbe s.comp k) s.elems
  (⟨s.comp, r.1⟩, r.2)

theorem SetState.eraseKey_wf {k : Key} {s : SetState Key} (h : s.Wf) : (s.eraseKey k).1.Wf :=
  _root_.CppStd.Containers.Part06.eraseKey_sorted h

theorem SetState.eraseKey_wfMulti {k : Key} {s : SetState Key} (h : s.WfMulti) : (s.eraseKey k).1.WfMulti :=
  _root_.CppStd.Containers.Part06.eraseKey_sorted h

/-- [set.modifiers]/24 Returns: `count(k)`. -/
theorem SetState.eraseKey_returns {k : Key} {s : SetState Key} : (s.eraseKey k).2 = s.count k := rfl

/-- After `erase(k)`, no element equivalent to `k` remains and all others do. -/
theorem SetState.eraseKey_mem_iff {k : Key} {s : SetState Key} (h : s.WfMulti) (a : Key)
    (ha : a ∈ s.elems) : a ∈ (s.eraseKey k).1.elems ↔ ¬ s.comp.Equiv a k := by
  show a ∈ (_root_.CppStd.Containers.Part06.eraseKey (keyProbe s.comp k) s.elems).1 ↔ _
  rw [_root_.CppStd.Containers.Part06.eraseKey_mem_iff h]
  refine ⟨fun hmem heq => hmem.2 ⟨heq.1, heq.2⟩, fun hn => ⟨ha, ?_⟩⟩
  intro hl
  exact hn ⟨hl.1, hl.2⟩

/-- `swap`, `clear`. -/
def SetState.swap (s₁ s₂ : SetState Key) : SetState Key × SetState Key := (s₂, s₁)

def SetState.clear (s : SetState Key) : SetState Key := ⟨s.comp, []⟩

@[simp] theorem SetState.clear_size (s : SetState Key) : s.clear.size = 0 := rfl

/-- `extract(k)` ([set.modifiers]/27]). -/
def SetState.extract (k : Key) (s : SetState Key) : Option Key × SetState Key :=
  let r := _root_.CppStd.Containers.Part06.extractKey (keyProbe s.comp k) s.elems
  (r.1, ⟨s.comp, r.2⟩)

theorem SetState.extract_wf {k : Key} {s : SetState Key} (h : s.Wf) : (s.extract k).2.Wf :=
  extractKey_sorted h

/-- [set.modifiers]/27: a non-empty result owns an element equivalent to `k`. -/
theorem SetState.extract_some {k : Key} {s : SetState Key} (h : s.WfMulti) {e : Key}
    (he : (s.extract k).1 = some e) : e ∈ s.elems ∧ s.comp.Equiv e k := by
  have hf : ((keyProbe s.comp k).find s.elems) < s.elems.length := by
    by_cases hf : ((keyProbe s.comp k).find s.elems) < s.elems.length
    · exact hf
    · simp only [extract, _root_.CppStd.Containers.Part06.extractKey, ite_eq_right hf] at he
      exact absurd he (by simp)
  exact extractKey_some h he

/-- `merge` ([set.modifiers]/28]): unique keys keep elements whose keys are present in the source. -/
def SetState.merge (s src : SetState Key) : SetState Key × SetState Key :=
  let r := _root_.CppStd.Containers.Part06.merge (UniqueInsert s.comp) s.elems src.elems
  (⟨s.comp, r.1⟩, ⟨s.comp, r.2⟩)

theorem SetState.merge_wf {src s : SetState Key} (h : s.Wf) : (s.merge src).1.Wf := mergeUniq_sorted h

/-- `merge` for `multiset` ([multiset.modifiers]/27]): all elements move. -/
def SetState.mergeMulti (s src : SetState Key) : SetState Key × SetState Key :=
  let r := _root_.CppStd.Containers.Part06.merge (MultiInsert s.comp) s.elems src.elems
  (⟨s.comp, r.1⟩, ⟨s.comp, r.2⟩)

theorem SetState.mergeMulti_wf {src s : SetState Key} (h : s.WfMulti) :
    (s.mergeMulti src).1.WfMulti := mergeMulti_sorted h

theorem SetState.mergeMulti_all_moved (s src : SetState Key) : (s.mergeMulti src).2.elems = [] :=
  show (_root_.CppStd.Containers.Part06.merge _ s.elems src.elems).2 = [] from
    _root_.CppStd.Containers.Part06.mergeMulti_all_moved (c := s.comp) s.elems src.elems

/-- `insert` for `multiset` ([multiset.modifiers]/4]): always inserts. -/
def SetState.insertMulti (x : Key) (s : SetState Key) : SetState Key × Nat :=
  let r := _root_.CppStd.Containers.Part06.insertMulti s.comp x s.elems
  (⟨s.comp, r.1⟩, r.2)

theorem SetState.insertMulti_wf {x : Key} {s : SetState Key} (h : s.WfMulti) :
    (s.insertMulti x).1.WfMulti := _root_.CppStd.Containers.Part06.insertMulti_sorted h

/-- [multiset.modifiers]/4 Returns: an iterator to the inserted element. -/
theorem SetState.insertMulti_elem {x : Key} {s : SetState Key} :
    (s.insertMulti x).1.elems[(s.insertMulti x).2]? = some x :=
  _root_.CppStd.Containers.Part06.insertMulti_getElem

/-- `insert(hint, x)` for `multiset` ([multiset.modifiers]/5]). -/
def SetState.insertMultiHint (i : Nat) (x : Key) (s : SetState Key) : SetState Key × Nat :=
  (⟨s.comp, (_root_.CppStd.Containers.Part06.insertMultiHint s.comp x i s.elems).1⟩,
    (_root_.CppStd.Containers.Part06.insertMultiHint s.comp x i s.elems).2)

theorem SetState.insertMultiHint_wf {i : Nat} {x : Key} {s : SetState Key} (h : s.WfMulti) :
    (s.insertMultiHint i x).1.WfMulti := _root_.CppStd.Containers.Part06.insertMultiHint_sorted h

/-- `insert(first, last)` for `multiset` ([multiset.modifiers]/7]). -/
def SetState.insertMultiRange (xs : List Key) (s : SetState Key) : SetState Key :=
  xs.foldl (fun acc x => (acc.insertMulti x).1) s

theorem SetState.insertMultiRange_wf {xs : List Key} {s : SetState Key} (h : s.WfMulti) :
    (s.insertMultiRange xs).WfMulti := by
  unfold insertMultiRange
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih (insertMulti_wf h)

/-- `erase_if(c, pred)` ([set.erasure]/2, [multiset.erasure]/2]). -/
def SetState.eraseIf (pred : Key → Bool) (s : SetState Key) : SetState Key × Nat :=
  let r := _root_.CppStd.Containers.Part06.eraseIf pred s.elems
  (⟨s.comp, r.1⟩, r.2)

theorem SetState.eraseIf_wf {pred : Key → Bool} {s : SetState Key} (h : s.Wf) :
    (s.eraseIf pred).1.Wf := _root_.CppStd.Containers.Part06.eraseIf_sorted h

theorem SetState.eraseIf_wfMulti {pred : Key → Bool} {s : SetState Key} (h : s.WfMulti) :
    (s.eraseIf pred).1.WfMulti := _root_.CppStd.Containers.Part06.eraseIf_sorted h

/-- Returns: the number of erased elements. -/
theorem SetState.eraseIf_returns {pred : Key → Bool} {s : SetState Key} :
    (s.eraseIf pred).2 = (s.elems.filter pred).length := rfl

/-- After `erase_if`, exactly the elements not satisfying `pred` remain. -/
theorem SetState.eraseIf_mem_iff {pred : Key → Bool} {s : SetState Key} (a : Key)
    (ha : a ∈ s.elems) : a ∈ (s.eraseIf pred).1.elems ↔ pred a = false := by
  show a ∈ (_root_.CppStd.Containers.Part06.eraseIf pred s.elems).1 ↔ _
  rw [_root_.CppStd.Containers.Part06.eraseIf_mem_iff]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- Empty containers: `set()` and `multiset()` default constructors. -/
def SetState.mkEmpty (c : Compare Key) : SetState Key := ⟨c, []⟩

@[simp] theorem SetState.mkEmpty_wf (c : Compare Key) : (SetState.mkEmpty c).Wf := List.Pairwise.nil
@[simp] theorem SetState.mkEmpty_wfMulti (c : Compare Key) : (SetState.mkEmpty c).WfMulti :=
  List.Pairwise.nil

/-- `set(first, last)` / `multiset(first, last)`: insert each element in range order. -/
def SetState.ofRange (c : Compare Key) (xs : List Key) : SetState Key :=
  (SetState.mkEmpty c).insertRange xs

def SetState.ofRangeMulti (c : Compare Key) (xs : List Key) : SetState Key :=
  (SetState.mkEmpty c).insertMultiRange xs

theorem SetState.ofRange_wf (c : Compare Key) (xs : List Key) : (SetState.ofRange c xs).Wf :=
  insertRange_wf (mkEmpty_wf c)

theorem SetState.ofRangeMulti_wf (c : Compare Key) (xs : List Key) :
    (SetState.ofRangeMulti c xs).WfMulti :=
  insertMultiRange_wf (mkEmpty_wfMulti c)

/-- `operator==`: element-wise equality ([associative.set.syn]). -/
def SetState.beq [DecidableEq Key] (s₁ s₂ : SetState Key) : Bool :=
  listEq (· == ·) s₁.elems s₂.elems

theorem SetState.beq_iff [DecidableEq Key] {s₁ s₂ : SetState Key} :
    s₁.beq s₂ = true ↔ s₁.elems = s₂.elems := by
  unfold SetState.beq
  exact listEq_iff (eq := fun a b : Key => a == b) (fun a b => (beq_iff_eq : (a == b) = true ↔ a = b)) s₁.elems s₂.elems

/-- `operator<=>`: lexicographic comparison of the elements, keys first. -/
def SetState.compare (c : Compare Key) (s₁ s₂ : SetState Key) : Ordering :=
  lexCompare (fun a b => if c.lt a b then Ordering.lt else if c.lt b a then Ordering.gt else Ordering.eq)
    s₁.elems s₂.elems

theorem SetState.compare_refl {c : Compare Key} {s : SetState Key} : s.compare c s = .eq := by
  have h : ∀ a : Key,
      (fun a b : Key => if c.lt a b then Ordering.lt else if c.lt b a then Ordering.gt else Ordering.eq) a a =
        Ordering.eq := by
    intro a
    simp only [c.irrefl a]
    rfl
  exact lexCompare_refl
    (cmp := fun a b => if c.lt a b then Ordering.lt else if c.lt b a then Ordering.gt else Ordering.eq)
    h s.elems

end CppStd.Containers.Part06
