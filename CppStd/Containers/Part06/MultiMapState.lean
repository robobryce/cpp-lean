import CppStd.Containers.Part06.MapState

/-!
# Model of `multimap`: sorted by key with equivalent keys adjacent

`MultiMapState` shares the state representation with `MapState` but its
well-formedness is `NonDec` (equivalent keys are adjacent, in insertion order
among equals), and its members always insert.
-/

namespace CppStd.Containers.Part06

variable {Key T : Type}

/-- `insert(x)` ([multimap.modifiers]/4): always inserts; returns the position
of the new element, after the upper bound of equivalent keys. -/
def MultiMapState.insert (x : Key × T) (s : MapState Key T) : MapState Key T × Nat :=
  let r := insertMulti (s.comp.induced T) x s.elems
  (⟨s.comp, r.1⟩, r.2)

theorem MultiMapState.insert_wf {x : Key × T} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insert x s).1.WfMulti := insertMulti_sorted h

/-- [multimap.overview]/4: "the key is inserted after all elements with keys
equivalent to it" — the position is the upper bound. -/
theorem MultiMapState.insert_pos {x : Key × T} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insert x s).2 = ((keyProbe (s.comp.induced T) x).upperBound s.elems) := rfl

/-- [multimap.modifiers]/4 Returns: an iterator to the inserted element. -/
theorem MultiMapState.insert_elem {x : Key × T} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insert x s).1.elems[(MultiMapState.insert x s).2]? = some x := by
  unfold MultiMapState.insert
  exact insertMulti_getElem

/-- `insert(hint, x)` ([multimap.modifiers]/5): inserts as close to the hint
as the order permits; the position is at the upper bound when the hint is
correct. -/
def MultiMapState.insertHint (i : Nat) (x : Key × T) (s : MapState Key T) : MapState Key T × Nat :=
  let r := insertMultiHint (s.comp.induced T) x i s.elems
  (⟨s.comp, r.1⟩, r.2)

theorem MultiMapState.insertHint_wf {i : Nat} {x : Key × T} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insertHint i x s).1.WfMulti := insertMultiHint_sorted h

/-- `insert(first, last)` ([multimap.modifiers]/7): inserts each element in
range order. -/
def MultiMapState.insertRange (xs : List (Key × T)) (s : MapState Key T) : MapState Key T :=
  xs.foldl (fun acc x => (MultiMapState.insert x acc).1) s

theorem MultiMapState.insertRange_wf {xs : List (Key × T)} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insertRange xs s).WfMulti := by
  unfold MultiMapState.insertRange
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih (MultiMapState.insert_wf h)

/-- `insert(nh)` ([multimap.modifiers]/16): always inserts. -/
def MultiMapState.insertNode (nh : Option (Key × T)) (s : MapState Key T) :
    MapState Key T × InsertReturn (Key × T) :=
  let r := insertNodeMulti (s.comp.induced T) nh s.elems
  (⟨s.comp, r.1⟩, ⟨r.2.1, true, r.2.2⟩)

theorem MultiMapState.insertNode_wf {nh : Option (Key × T)} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insertNode nh s).1.WfMulti := insertNodeMulti_sorted h

/-- `erase(k)` ([multimap.modifiers]/27): erases all elements with keys
equivalent to `k`; returns `count(k)`, which may exceed 1. -/
def MultiMapState.eraseKey (k : Key) (s : MapState Key T) : MapState Key T × Nat :=
  let r := _root_.CppStd.Containers.Part06.eraseKey (keyProbeMap s.comp k) s.elems
  (⟨s.comp, r.1⟩, r.2)

theorem MultiMapState.eraseKey_wf {k : Key} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.eraseKey k s).1.WfMulti := _root_.CppStd.Containers.Part06.eraseKey_sorted h

/-- [multimap.modifiers]/27 Returns: `count(k)`. -/
theorem MultiMapState.eraseKey_returns {k : Key} {s : MapState Key T} :
    (MultiMapState.eraseKey k s).2 = s.count k := rfl

/-- After `erase(k)` no element with an equivalent key remains ([multimap.modifiers]/27). -/
theorem MultiMapState.eraseKey_mem_iff {k : Key} {s : MapState Key T} (h : s.WfMulti) (a : Key × T)
    (ha : a ∈ s.elems) : a ∈ (MultiMapState.eraseKey k s).1.elems ↔ ¬ s.comp.Equiv a.1 k := by
  show a ∈ (_root_.CppStd.Containers.Part06.eraseKey (keyProbeMap s.comp k) s.elems).1 ↔ _
  rw [_root_.CppStd.Containers.Part06.eraseKey_mem_iff h]
  refine ⟨fun hmem heq => hmem.2 ⟨heq.1, heq.2⟩, fun hn => ⟨ha, ?_⟩⟩
  intro hl
  exact hn ⟨hl.1, hl.2⟩

/-- `count(k)` is `upper_bound(k) - lower_bound(k)`: equivalent keys are
adjacent, so they form one range. -/
theorem MultiMapState.count_eq_range {k : Key} {s : MapState Key T} :
    s.count k = s.upperBound k - s.lowerBound k := rfl

/-- `merge(m2)` ([multimap.modifiers]/28): moves every element of the source. -/
def MultiMapState.merge (s src : MapState Key T) : MapState Key T × MapState Key T :=
  let r := _root_.CppStd.Containers.Part06.merge (MultiInsert (s.comp.induced T)) s.elems src.elems
  (⟨s.comp, r.1⟩, ⟨s.comp, r.2⟩)

theorem MultiMapState.merge_wf {src s : MapState Key T} (h : s.WfMulti) : (MultiMapState.merge s src).1.WfMulti :=
  mergeMulti_sorted h

/-- [multimap.modifiers]/28: every element of `m2` is moved into `*this`, so the
source is empty afterwards. -/
theorem MultiMapState.merge_all_moved {s src : MapState Key T} :
    (MultiMapState.merge s src).2.elems = [] :=
  mergeMulti_all_moved s.elems src.elems

/-- `extract(k)` ([multimap.modifiers]/29): removes the first element with an
equivalent key. -/
def MultiMapState.extract (k : Key) (s : MapState Key T) : Option (Key × T) × MapState Key T :=
  let r := _root_.CppStd.Containers.Part06.extractKey (keyProbeMap s.comp k) s.elems
  (r.1, ⟨s.comp, r.2⟩)

theorem MultiMapState.extract_wf {k : Key} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.extract k s).2.WfMulti := extractKey_sorted h

/-- [multimap.modifiers]/29: a non-empty result owns an element of the container
with a key equivalent to `k`. -/
theorem MultiMapState.extract_some {k : Key} {s : MapState Key T} (h : s.WfMulti)
    {e : Key × T} (he : (MultiMapState.extract k s).1 = some e) : e ∈ s.elems ∧ s.comp.Equiv e.1 k := by
  have hf : ((keyProbeMap s.comp k).find s.elems) < s.elems.length := by
    by_cases hf : ((keyProbeMap s.comp k).find s.elems) < s.elems.length
    · exact hf
    · simp only [MultiMapState.extract, _root_.CppStd.Containers.Part06.extractKey, ite_eq_right hf] at he
      exact absurd he (by simp)
  obtain ⟨hem, hless, hgreater⟩ := _root_.CppStd.Containers.Part06.extractKey_some h he
  exact ⟨hem, hless, hgreater⟩

/-- `erase_if(c, pred)` ([multimap.erasure]/2). -/
def MultiMapState.eraseIf (pred : Key × T → Bool) (s : MapState Key T) : MapState Key T × Nat :=
  MapState.eraseIf pred s

theorem MultiMapState.eraseIf_wf {pred : Key × T → Bool} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.eraseIf pred s).1.WfMulti := _root_.CppStd.Containers.Part06.eraseIf_sorted h

/-- [multimap.erasure]/2 Returns: the number of erased elements. -/
theorem MultiMapState.eraseIf_returns {pred : Key × T → Bool} {s : MapState Key T} :
    (MultiMapState.eraseIf pred s).2 = (s.elems.filter pred).length :=
  show (_root_.CppStd.Containers.Part06.eraseIf pred s.elems).2 = _ from rfl

/-- After `erase_if`, exactly the elements not satisfying `pred` remain. -/
theorem MultiMapState.eraseIf_mem_iff {pred : Key × T → Bool} {s : MapState Key T} (a : Key × T)
    (ha : a ∈ s.elems) : a ∈ (MultiMapState.eraseIf pred s).1.elems ↔ pred a = false :=
  show a ∈ (_root_.CppStd.Containers.Part06.eraseIf pred s.elems).1 ↔ _ from by
    rw [_root_.CppStd.Containers.Part06.eraseIf_mem_iff]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- The state after constructing a `multimap(first, last)` ([multimap.cons]/3):
each element inserted in range order into an empty container. -/
def MultiMapState.ofRange (c : Compare Key) (xs : List (Key × T)) : MapState Key T :=
  MultiMapState.insertRange xs (MapState.mkEmpty (T := T) c)

theorem MultiMapState.ofRange_wf (c : Compare Key) (xs : List (Key × T)) :
    (MultiMapState.ofRange c xs).WfMulti :=
  MultiMapState.insertRange_wf (List.Pairwise.nil)

end CppStd.Containers.Part06
