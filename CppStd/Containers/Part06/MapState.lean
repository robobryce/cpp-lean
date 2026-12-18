import CppStd.Containers.Part06.General

/-!
# Model of the sorted associative containers with key/value pairs

`Map` and `MultiMap` share this layer: elements are `Key × T` pairs ordered by
the first component (`Compare.induced`), and every member is a function on the
sequence of elements, proved correct with the lemmas of `CppStd.Containers.Part06.Ops`.
-/

namespace CppStd.Containers.Part06

section PairProbe

variable {Key T : Type}

/-- The probe for a key `k` among the elements of a `map`/`multimap`: the
elements' keys are compared with `k`. -/
def keyProbeMap (c : Compare Key) (k : Key) : Probe (c.induced T) where
  less e := c.lt e.1 k
  greater e := c.lt k e.1
  less_mono := fun a b hab hb => (keyProbe c k).less_mono a.1 b.1 hab hb
  greater_mono := fun a b hab ha => (keyProbe c k).greater_mono a.1 b.1 hab ha
  not_both := fun e h => (keyProbe c k).not_both e.1 h
  middle_lt := fun a b h₁ h₂ h₃ => (keyProbe c k).middle_lt a.1 b.1 h₁ h₂ h₃

/-- A heterogeneous key `x : K` among the elements: `comp(e.1, x)` and
`comp(x, e.1)`, the overloads enabled by `Compare::is_transparent`. -/
def HeteroKey.pairs (h : HeteroKey c K) (x : K) : Probe (c.induced T) where
  less e := (h x).less e.1
  greater e := (h x).greater e.1
  less_mono := fun a b hab hb => (h x).less_mono a.1 b.1 hab hb
  greater_mono := fun a b hab ha => (h x).greater_mono a.1 b.1 hab ha
  not_both := fun e hl => (h x).not_both e.1 hl
  middle_lt := fun a b h₁ h₂ h₃ => (h x).middle_lt a.1 b.1 h₁ h₂ h₃

end PairProbe

/-! ## The state of a `map`/`multimap` -/

/-- The observable state of a `map<Key, T, Compare, Allocator>`: the comparison
object and the elements in the order of the container (strictly increasing by
key; [associative.reqmts] for `map`, [multimap.overview] for `multimap`). -/
structure MapState (Key T : Type) where
  /-- The comparison object `comp`. -/
  comp : Compare Key
  /-- The elements, in container order. -/
  elems : List (Key × T)


/-- A state is *well-formed* for a `map` if its elements are strictly sorted by
key: each key occurs at most once. -/
def MapState.Wf (s : MapState Key T) : Prop := StrictSorted (s.comp.induced T) s.elems

/-- A state is *well-formed* for a `multimap` if its elements are sorted by
key, equivalent keys being adjacent. -/
def MapState.WfMulti (s : MapState Key T) : Prop := NonDec (s.comp.induced T) s.elems

/-- `size()` -/
def MapState.size (s : MapState Key T) : Nat := s.elems.length

/-- `empty()` -/
def MapState.empty (s : MapState Key T) : Bool := s.elems.isEmpty

/-- `begin()` is `0`, `end()` is `size()`. -/
def MapState.end (s : MapState Key T) : Nat := s.elems.length

/-- `key_comp()` -/
def MapState.keyComp (s : MapState Key T) : Compare Key := s.comp

/-- `value_comp()` ([associative.reqmts]): the ordering on pairs induced by
`key_comp()`. -/
def MapState.valueComp (s : MapState Key T) : Compare (Key × T) := s.comp.induced T

/-- The position of the first element not less than `k`: `lower_bound(k)`
([associative.reqmts]). -/
def MapState.lowerBound (k : Key) (s : MapState Key T) : Nat :=
  ((keyProbeMap s.comp k).lowerBound s.elems)

/-- The position of the first element greater than `k`: `upper_bound(k)`. -/
def MapState.upperBound (k : Key) (s : MapState Key T) : Nat :=
  ((keyProbeMap s.comp k).upperBound s.elems)

/-- Heterogeneous `lower_bound(x)`. -/
def MapState.lowerBoundH (s : MapState Key T) (h : HeteroKey s.comp K) (x : K) : Nat :=
  ((h.pairs x).lowerBound s.elems)

/-- Heterogeneous `upper_bound(x)`. -/
def MapState.upperBoundH (s : MapState Key T) (h : HeteroKey s.comp K) (x : K) : Nat :=
  ((h.pairs x).upperBound s.elems)

/-- `equal_range(k)` is `[lower_bound(k), upper_bound(k))`. -/
def MapState.equalRange (k : Key) (s : MapState Key T) : Nat × Nat :=
  (s.lowerBound k, s.upperBound k)

/-- The position of an element equivalent to `k`, or `end()`: the iterator
returned by `find(k)`. -/
def MapState.find (k : Key) (s : MapState Key T) : Nat :=
  ((keyProbeMap s.comp k).find s.elems)

/-- Heterogeneous `find(x)`. -/
def MapState.findH (s : MapState Key T) (h : HeteroKey s.comp K) (x : K) : Nat :=
  ((h.pairs x).find s.elems)

/-- `contains(k)` -/
def MapState.contains (k : Key) (s : MapState Key T) : Bool :=
  ((keyProbeMap s.comp k).contains s.elems)

/-- Heterogeneous `contains(x)`. -/
def MapState.containsH (s : MapState Key T) (h : HeteroKey s.comp K) (x : K) : Bool :=
  ((h.pairs x).contains s.elems)

/-- `count(k)`: 0 or 1 for `map`, any number for `multimap`. -/
def MapState.count (k : Key) (s : MapState Key T) : Nat :=
  ((keyProbeMap s.comp k).count s.elems)

/-- The mapped value at position `i`, if `i` is valid. -/
def MapState.at? (i : Nat) (s : MapState Key T) : Option T :=
  s.elems[i]?.map Prod.snd

/-- The mapped value stored under key `k`, if any. -/
def MapState.lookup (k : Key) (s : MapState Key T) : Option T :=
  (s.elems[s.find k]?).map Prod.snd

/-- Heterogeneous lookup. -/
def MapState.lookupH (s : MapState Key T) (h : HeteroKey s.comp K) (x : K) : Option T :=
  (s.elems[s.findH h x]?).map Prod.snd

/-- `lookup k = some t` iff some element with a key equivalent to `k` (under a
strict weak ordering a key is determined only up to equivalence) holds `t`. -/
theorem MapState.lookup_eq_some_iff {k : Key} {t : T} {s : MapState Key T} (h : s.Wf) :
    s.lookup k = some t ↔ ∃ e ∈ s.elems, s.comp.Equiv e.1 k ∧ e.2 = t := by
  constructor
  · intro hv
    obtain ⟨e, he, ht⟩ := Option.map_eq_some_iff.mp hv
    have heq := (List.getElem?_eq_some_iff.mp he).1
    have hfe := (keyProbeMap s.comp k).find_equiv h.nondec heq he
    exact ⟨e, List.mem_iff_getElem?.mpr ⟨_, he⟩, ⟨hfe.1, hfe.2⟩, ht⟩
  · intro ⟨e, hem, heq, ht⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hem
    have hf : ((keyProbeMap s.comp k).find s.elems) = i :=
      (keyProbeMap s.comp k).find_of_mem h hi heq.1 heq.2
    show (s.elems[s.find k]?).map Prod.snd = some t
    unfold MapState.find
    rw [hf, hi]
    cases e
    rw [← ht]
    rfl

/-- `at(k)` yields the mapped value of the element with key equivalent to `k`;
otherwise it throws `out_of_range` ([map.access]/2). -/
def MapState.atKey (k : Key) (s : MapState Key T) : MayThrow T :=
  match s.lookup k with
  | some t => Except.ok t
  | none => Except.error .outOfRange

theorem MapState.atKey_ok_of_mem {k : Key} {e : Key × T} {s : MapState Key T} (h : s.Wf)
    (he : e ∈ s.elems) (heq : s.comp.Equiv e.1 k) : s.atKey k = Except.ok e.2 := by
  unfold atKey
  rw [(lookup_eq_some_iff h).mpr ⟨e, he, heq, rfl⟩]

theorem MapState.atKey_throw_of_notMem {k : Key} {s : MapState Key T} (h : s.Wf)
    (hn : ∀ e ∈ s.elems, ¬ s.comp.Equiv e.1 k) : s.atKey k = Except.error .outOfRange := by
  unfold atKey
  cases hl : s.lookup k with
  | none => rfl
  | some t =>
      obtain ⟨e, he, heq, _⟩ := (lookup_eq_some_iff h).mp hl
      exact absurd (hn e he heq) (by simp)

/-- `operator[](k)` on a non-const `map` ([map.access]/4): inserts
`value_type(k, T())` if no key equivalent to `k` is present and returns a
reference to the mapped value; equivalent to
`return try_emplace(x).first->second;`. Requires a value-initialized `T`. -/
def MapState.opSubscript [Inhabited T] (k : Key) (s : MapState Key T) : MapState Key T × T :=
  (⟨s.comp, (insertUniq (s.comp.induced T) (k, default) s.elems).1⟩,
    (((insertUniq (s.comp.induced T) (k, default) s.elems).1[(insertUniq (s.comp.induced T) (k, default) s.elems).2.1]?).map Prod.snd |>.getD default))

/-- With an equivalent key present, `operator[]` leaves the state unchanged
and returns the stored mapped value. -/
theorem MapState.opSubscript_found [Inhabited T] {k : Key} {s : MapState Key T}
    (hf : ((keyProbe (s.comp.induced T) (k, default)).find s.elems) < s.elems.length) :
    (s.opSubscript k).1 = s := by
  unfold opSubscript
  rw [insertUniq_of_found hf]

/-- Without an equivalent key, `operator[]` inserts `(k, default)` where
`insert(x)` would and returns `default`. -/
theorem MapState.opSubscript_inserted [Inhabited T] {k : Key} {s : MapState Key T}
    (hf : ¬ ((keyProbe (s.comp.induced T) (k, default)).find s.elems) < s.elems.length) :
    (s.opSubscript k).1.elems =
        insertAt (k, default) ((keyProbe (s.comp.induced T) (k, default)).lowerBound s.elems) s.elems ∧
      (s.opSubscript k).2 = default := by
  have hle : ((keyProbe (s.comp.induced T) (k, default)).lowerBound s.elems) ≤ s.elems.length :=
    Probe.lowerBound_le_length _ _
  constructor
  · unfold opSubscript
    rw [insertUniq_of_notFound hf]
  · unfold opSubscript
    rw [insertUniq_of_notFound hf]
    show (((insertAt (k, default) ((keyProbe (s.comp.induced T) (k, default)).lowerBound s.elems) s.elems)[
      ((keyProbe (s.comp.induced T) (k, default)).lowerBound s.elems)]?).map Prod.snd |>.getD default) = default
    rw [insertAt_getElem_self hle]
    rfl

/-- The state after `operator[]` is well-formed. -/
theorem MapState.opSubscript_wf [Inhabited T] (k : Key) (s : MapState Key T) (h : s.Wf) :
    (s.opSubscript k).1.Wf := by
  by_cases hf : ((keyProbe (s.comp.induced T) (k, default)).find s.elems) < s.elems.length
  · rw [opSubscript_found hf]
    exact h
  · show StrictSorted (s.comp.induced T) (s.opSubscript k).1.elems
    rw [(opSubscript_inserted hf).1]
    have hs := insertUniq_sorted (x := (k, default)) h
    rw [insertUniq_of_notFound hf] at hs
    exact hs

/-- `operator[]` never changes the comparison object and either leaves the
elements unchanged or inserts exactly one element. -/
theorem MapState.opSubscript_length [Inhabited T] (k : Key) (s : MapState Key T) :
    (s.opSubscript k).1.comp = s.comp ∧
    ((s.opSubscript k).1.elems.length = s.elems.length ∨
      (s.opSubscript k).1.elems.length = s.elems.length + 1) := by
  by_cases hf : ((keyProbe (s.comp.induced T) (k, default)).find s.elems) < s.elems.length
  · rw [opSubscript_found hf]
    exact ⟨rfl, Or.inl rfl⟩
  · rw [(opSubscript_inserted hf).1]
    have hle : ((keyProbe (s.comp.induced T) (k, default)).lowerBound s.elems) ≤ s.elems.length :=
      Probe.lowerBound_le_length _ _
    have := insertAt_length (x := (k, default)) ((keyProbe (s.comp.induced T) (k, default)).lowerBound s.elems)
      s.elems hle
    exact ⟨rfl, Or.inr this⟩

/-! ## Modifiers -/

/-- `insert(x)` ([map.modifiers]/4): inserts `x` unless an equivalent key is
present; returns the `insert_return_type`. -/
def MapState.insert (x : Key × T) (s : MapState Key T) : MapState Key T × InsertReturn (Key × T) :=
  (⟨s.comp, (insertNodeUniq (s.comp.induced T) (some x) s.elems).1⟩, (insertNodeUniq (s.comp.induced T) (some x) s.elems).2)

theorem MapState.insert_wf {x : Key × T} {s : MapState Key T} (h : s.Wf) : (s.insert x).1.Wf :=
  insertNodeUniq_sorted h

/-- [map.modifiers]/4 Returns: `inserted` is `false` iff an equivalent key was
present, in which case `position` points to that element and `node` holds `x`. -/
theorem MapState.insert_notInserted_of_equiv {x : Key × T} {s : MapState Key T}
    (h : ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length) :
    s.insert x = (s, ⟨(keyProbe (s.comp.induced T) x).find s.elems, false, some x⟩) := by
  unfold insert
  rw [insertNodeUniq_notInserted h]

/-- [map.modifiers]/4 Returns: when inserted, `position` points to the new
element and `node` is empty. -/
theorem MapState.insert_inserted_of_notEquiv {x : Key × T} {s : MapState Key T}
    (h : ¬ ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length) :
    s.insert x =
      (⟨s.comp, insertAt x ((keyProbe (s.comp.induced T) x).lowerBound s.elems) s.elems⟩,
        ⟨(keyProbe (s.comp.induced T) x).lowerBound s.elems, true, none⟩) := by
  unfold insert
  rw [insertNodeUniq_inserted h]

/-- `insert(hint, x)` ([map.modifiers]/5): equivalent to `insert(x)` unless the
hint is useful; the element is inserted at the position the hint leads to. -/
def MapState.insertHint (i : Nat) (x : Key × T) (s : MapState Key T) :
    MapState Key T × InsertReturn (Key × T) :=
  if ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length then
    (s, ⟨(keyProbe (s.comp.induced T) x).find s.elems, false, some x⟩)
  else
    (⟨s.comp, (insertMultiHint (s.comp.induced T) x i s.elems).1⟩,
      ⟨(insertMultiHint (s.comp.induced T) x i s.elems).2, true, none⟩)

/-- `insert(first, last)` / `insert(il)` ([map.modifiers]/7, /10): inserts each
element of the range, in order, unless an equivalent key is present. -/
def MapState.insertRange (xs : List (Key × T)) (s : MapState Key T) : MapState Key T :=
  xs.foldl (fun acc x => (acc.insert x).1) s

theorem MapState.insertRange_wf {xs : List (Key × T)} {s : MapState Key T} (h : s.Wf) :
    (s.insertRange xs).Wf := by
  unfold insertRange
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih (s.insert_wf h)

/-- `insert(nh)` ([map.modifiers]/16): inserts the element owned by the node
handle `nh` unless an equivalent key is present. -/
def MapState.insertNode (nh : Option (Key × T)) (s : MapState Key T) :
    MapState Key T × InsertReturn (Key × T) :=
  (⟨s.comp, (insertNodeUniq (s.comp.induced T) nh s.elems).1⟩, (insertNodeUniq (s.comp.induced T) nh s.elems).2)

theorem MapState.insertNode_wf {nh : Option (Key × T)} {s : MapState Key T} (h : s.Wf) :
    (s.insertNode nh).1.Wf := insertNodeUniq_sorted h

/-- [map.modifiers]/16: an empty node handle has no effect and the position is `end()`. -/
theorem MapState.insertNode_none {s : MapState Key T} :
    s.insertNode none = (s, ⟨s.elems.length, false, none⟩) := rfl

/-- `try_emplace(k, args...)` ([map.modifiers]/20): if an equivalent key is
present does nothing; otherwise inserts `value_type(k, T(args...))`, whose
mapped value `t` is a parameter of the model. -/
def MapState.tryEmplace (k : Key) (t : T) (s : MapState Key T) :
    MapState Key T × InsertReturn (Key × T) :=
  s.insert (k, t)

/-- [map.modifiers]/21: `try_emplace` behaves as `insert` of the constructed
element (the construction only happens when the insertion happens). -/
theorem MapState.tryEmplace_as_insert (k : Key) (t : T) (s : MapState Key T) :
    s.tryEmplace k t = s.insert (k, t) := rfl

/-- Replaces the mapped value of the element at position `i`. -/
def updateSnd : Nat → T → List (Key × T) → List (Key × T)
  | _, _, [] => []
  | 0, m, e :: l => (e.1, m) :: l
  | i + 1, m, e :: l => e :: updateSnd i m l

theorem updateSnd_getElem {i : Nat} {m : T} {l : List (Key × T)} {e : Key × T}
    (he : l[i]? = some e) : (updateSnd i m l)[i]? = some (e.1, m) := by
  induction l generalizing i with
  | nil => cases he
  | cons a l ih =>
    cases i with
    | zero => cases he; rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at he
      show (updateSnd i m l)[i]? = _
      exact ih he

theorem updateSnd_length : ∀ (i : Nat) (m : T) (l : List (Key × T)), (updateSnd i m l).length = l.length := by
  intro i
  induction i with
  | zero => intro m l; cases l <;> rfl
  | succ i ih => intro m l; cases l with | nil => rfl | cons a l => simp [updateSnd, ih]

/-- `insert_or_assign(k, m)` ([map.modifiers]/22): if an equivalent key is
present assigns `m` to the mapped value of the element found, else inserts
`value_type(k, m)`. Returns the position and whether the insertion happened. -/
def MapState.insertOrAssign (k : Key) (m : T) (s : MapState Key T) :
    MapState Key T × Nat × Bool :=
  if ((keyProbe (s.comp.induced T) (k, m)).find s.elems) < s.elems.length then
    (⟨s.comp, updateSnd ((keyProbe (s.comp.induced T) (k, m)).find s.elems) m s.elems⟩,
      (keyProbe (s.comp.induced T) (k, m)).find s.elems, false)
  else
    (⟨s.comp, insertAt (k, m) ((keyProbe (s.comp.induced T) (k, m)).lowerBound s.elems) s.elems⟩,
      (keyProbe (s.comp.induced T) (k, m)).lowerBound s.elems, true)

/-- [map.modifiers]/23: when an equivalent key is present the mapped value is
assigned and nothing is inserted; the iterator points to the element found. -/
theorem MapState.insertOrAssign_assign {k : Key} {m : T} {s : MapState Key T}
    (hf : ((keyProbe (s.comp.induced T) (k, m)).find s.elems) < s.elems.length) {e : Key × T}
    (he : s.elems[(keyProbe (s.comp.induced T) (k, m)).find s.elems]? = some e) :
    (s.insertOrAssign k m).2.1 = (keyProbe (s.comp.induced T) (k, m)).find s.elems ∧
      (s.insertOrAssign k m).2.2 = false ∧
      (s.insertOrAssign k m).1.elems[(s.insertOrAssign k m).2.1]? = some (e.1, m) ∧
      (s.insertOrAssign k m).1.elems.length = s.elems.length := by
  unfold insertOrAssign
  rw [ite_eq_left hf]
  exact ⟨rfl, rfl, updateSnd_getElem he, updateSnd_length _ _ _⟩

/-- [map.modifiers]/23: when no equivalent key is present the element is inserted
and the `bool` component is `true`. -/
theorem MapState.insertOrAssign_insert {k : Key} {m : T} {s : MapState Key T}
    (hf : ¬ ((keyProbe (s.comp.induced T) (k, m)).find s.elems) < s.elems.length) :
    (s.insertOrAssign k m).2.1 = ((keyProbe (s.comp.induced T) (k, m)).lowerBound s.elems) ∧
      (s.insertOrAssign k m).2.2 = true ∧
      (s.insertOrAssign k m).1.elems = (s.insert (k, m)).1.elems := by
  unfold insertOrAssign insert
  rw [ite_eq_right hf, insertNodeUniq_inserted (x := (k, m)) hf]
  exact ⟨rfl, rfl, rfl⟩

/-- `erase(first, last)` ([map.modifiers]/26): erases the elements in the range
and returns an iterator pointing to the element following the erased ones
(`last`). -/
def MapState.eraseRange (i j : Nat) (s : MapState Key T) : MapState Key T × Nat :=
  (⟨s.comp, _root_.CppStd.Containers.Part06.eraseRange i j s.elems⟩, i)

theorem MapState.eraseRange_wf {i j : Nat} {s : MapState Key T} (h : s.Wf) (hij : i ≤ j) :
    (s.eraseRange i j).1.Wf :=
  _root_.CppStd.Containers.Part06.eraseRange_sorted s.elems i j hij h

/-- [map.modifiers]/26: the result is `last`. -/
theorem MapState.eraseRange_returns (i j : Nat) (s : MapState Key T) :
    (s.eraseRange i j).2 = i := rfl

/-- `erase(it)` ([map.modifiers]/25): erases the element at `it` and returns an
iterator to the element following. -/
def MapState.eraseAt (i : Nat) (s : MapState Key T) : MapState Key T × Nat :=
  (⟨s.comp, (_root_.CppStd.Containers.Part06.eraseAt i s.elems).1⟩, (_root_.CppStd.Containers.Part06.eraseAt i s.elems).2)

theorem MapState.eraseAt_wf {i : Nat} {s : MapState Key T} (h : s.Wf) :
    (s.eraseAt i).1.Wf := _root_.CppStd.Containers.Part06.eraseAt_sorted h

/-- [map.modifiers]/25 Returns: an iterator pointing to the element following
the erased element. -/
theorem MapState.eraseAt_returns {i : Nat} {s : MapState Key T} (hi : i < s.elems.length)
    {e : Key × T} (he : s.elems[i + 1]? = some e) :
    (s.eraseAt i).1.elems[(s.eraseAt i).2]? = some e :=
  _root_.CppStd.Containers.Part06.eraseAt_next hi he

/-- [map.modifiers]/25 Returns: `end()` if the erased element was the last. -/
theorem MapState.eraseAt_returns_end {i : Nat} {s : MapState Key T} (hi : i = s.elems.length - 1)
    (hpos : i < s.elems.length) : (s.eraseAt i).2 = (s.eraseAt i).1.elems.length :=
  _root_.CppStd.Containers.Part06.eraseAt_end hi hpos

/-- `erase(k)` ([map.modifiers]/27): erases every element with a key equivalent
to `k` and returns the number erased. -/
def MapState.eraseKey (k : Key) (s : MapState Key T) : MapState Key T × Nat :=
  (⟨s.comp, (_root_.CppStd.Containers.Part06.eraseKey (keyProbeMap s.comp k) s.elems).1⟩, (_root_.CppStd.Containers.Part06.eraseKey (keyProbeMap s.comp k) s.elems).2)

theorem MapState.eraseKey_wf {k : Key} {s : MapState Key T} (h : s.Wf) : (s.eraseKey k).1.Wf :=
  eraseKey_sorted h

/-- [map.modifiers]/27 Returns: `count(k)`, which is 0 or 1 for a `map`. -/
theorem MapState.eraseKey_returns {k : Key} {s : MapState Key T} :
    (s.eraseKey k).2 = s.count k := rfl

theorem MapState.count_le_one {k : Key} {s : MapState Key T} (h : s.Wf) : s.count k ≤ 1 :=
  (keyProbeMap s.comp k).count_le_one h

/-- After `erase(k)`, no element with an equivalent key remains and the other
elements are unchanged. -/
theorem MapState.eraseKey_mem_iff {k : Key} {s : MapState Key T} (h : s.Wf) (a : Key × T)
    (ha : a ∈ s.elems) : a ∈ (s.eraseKey k).1.elems ↔ ¬ s.comp.Equiv a.1 k := by
  show a ∈ (_root_.CppStd.Containers.Part06.eraseKey (keyProbeMap s.comp k) s.elems).1 ↔ _
  rw [_root_.CppStd.Containers.Part06.eraseKey_mem_iff h.nondec]
  refine ⟨fun h heq => h.2 ⟨heq.1, heq.2⟩, fun hn => ⟨ha, ?_⟩⟩
  intro hl
  exact hn ⟨hl.1, hl.2⟩

/-- `swap(m2)` ([map.modifiers]/30): exchanges the states. -/
def MapState.swap (s₁ s₂ : MapState Key T) : MapState Key T × MapState Key T := (s₂, s₁)

/-- [map.modifiers]/30: swapping twice is the identity. -/
theorem MapState.swap_swap (s₁ s₂ : MapState Key T) : (s₁.swap s₂).1.swap (s₁.swap s₂).2 = (s₁, s₂) :=
  rfl

/-- `clear()` ([map.modifiers]/31): erases all elements; `size()` is `0`. -/
def MapState.clear (s : MapState Key T) : MapState Key T := ⟨s.comp, []⟩

@[simp] theorem MapState.clear_size (s : MapState Key T) : s.clear.size = 0 := rfl
@[simp] theorem MapState.clear_empty (s : MapState Key T) : s.clear.empty = true := rfl

/-- `merge(m2)` ([map.modifiers]/32): moves elements of `m2` whose keys are not
present in `s`; those that are stay in `m2`. -/
def MapState.merge (s : MapState Key T) (src : MapState Key T) : MapState Key T × MapState Key T :=
  (⟨s.comp, (_root_.CppStd.Containers.Part06.merge (UniqueInsert (s.comp.induced T)) s.elems src.elems).1⟩, ⟨s.comp, (_root_.CppStd.Containers.Part06.merge (UniqueInsert (s.comp.induced T)) s.elems src.elems).2⟩)

theorem MapState.merge_wf {src s : MapState Key T} (h : s.Wf) : (s.merge src).1.Wf :=
  mergeUniq_sorted h

/-- `extract(k)` ([map.modifiers]/33): removes the element with an equivalent
key, if any, and returns it in a node handle. -/
def MapState.extract (k : Key) (s : MapState Key T) : Option (Key × T) × MapState Key T :=
  ((_root_.CppStd.Containers.Part06.extractKey (keyProbeMap s.comp k) s.elems).1, ⟨s.comp, (_root_.CppStd.Containers.Part06.extractKey (keyProbeMap s.comp k) s.elems).2⟩)

theorem MapState.extract_wf {k : Key} {s : MapState Key T} (h : s.Wf) : (s.extract k).2.Wf :=
  extractKey_sorted h

/-- [map.modifiers]/33: a non-empty result owns an element of the container
that was equivalent to `k`. -/
theorem MapState.extract_some {k : Key} {s : MapState Key T} (h : s.Wf)
    {e : Key × T} (he : (s.extract k).1 = some e) : e ∈ s.elems ∧ s.comp.Equiv e.1 k := by
  have hf : ((keyProbeMap s.comp k).find s.elems) < s.elems.length := by
    by_cases hf : ((keyProbeMap s.comp k).find s.elems) < s.elems.length
    · exact hf
    · simp only [extract, _root_.CppStd.Containers.Part06.extractKey, ite_eq_right hf] at he
      exact absurd he (by simp)
  obtain ⟨hem, hless, hgreater⟩ := extractKey_some h.nondec he
  exact ⟨hem, hless, hgreater⟩

/-- `erase_if(c, pred)` ([map.erasure]/2): erases all elements satisfying
`pred` and returns the number erased. -/
def MapState.eraseIf (pred : Key × T → Bool) (s : MapState Key T) : MapState Key T × Nat :=
  (⟨s.comp, (_root_.CppStd.Containers.Part06.eraseIf pred s.elems).1⟩, (_root_.CppStd.Containers.Part06.eraseIf pred s.elems).2)

theorem MapState.eraseIf_wf {pred : Key × T → Bool} {s : MapState Key T} (h : s.Wf) :
    (s.eraseIf pred).1.Wf := _root_.CppStd.Containers.Part06.eraseIf_sorted h

/-- [map.erasure]/2 Returns: the number of erased elements. -/
theorem MapState.eraseIf_returns {pred : Key × T → Bool} {s : MapState Key T} :
    (s.eraseIf pred).2 = (s.elems.filter pred).length := by
  show (_root_.CppStd.Containers.Part06.eraseIf pred s.elems).2 = _
  rfl

/-- After `erase_if`, exactly the elements not satisfying `pred` remain. -/
theorem MapState.eraseIf_mem_iff {pred : Key × T → Bool} {s : MapState Key T} (a : Key × T)
    (ha : a ∈ s.elems) : a ∈ (s.eraseIf pred).1.elems ↔ pred a = false := by
  show a ∈ (_root_.CppStd.Containers.Part06.eraseIf pred s.elems).1 ↔ _
  rw [_root_.CppStd.Containers.Part06.eraseIf_mem_iff]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- `size()` decreases by the number erased. -/
theorem MapState.eraseIf_length {pred : Key × T → Bool} {s : MapState Key T} :
    (s.eraseIf pred).1.elems.length + (s.eraseIf pred).2 = s.elems.length := _root_.CppStd.Containers.Part06.eraseIf_length

/-- The state is well-formed after constructing it by inserting elements into
an empty state one by one ([map.cons]: range constructors). -/
def MapState.mkEmpty {T : Type} (c : Compare Key) : MapState Key T := ⟨c, []⟩

@[simp] theorem MapState.mkEmpty_wf {T : Type} (c : Compare Key) : (MapState.mkEmpty (T := T) c).Wf :=
  List.Pairwise.nil

/-- [map.cons]/3: `map(first, last)` has the elements obtained by inserting
each of `[first, last)` in order into an empty map. -/
def MapState.ofRange (c : Compare Key) (xs : List (Key × T)) : MapState Key T :=
  (MapState.mkEmpty (T := T) c).insertRange xs

theorem MapState.ofRange_wf (c : Compare Key) (xs : List (Key × T)) : (MapState.ofRange c xs).Wf :=
  insertRange_wf (mkEmpty_wf (T := T) c)

/-- The container comparison `operator==` ([map.overview]): element-wise
equality of the keys and the mapped values. -/
def MapState.beq [DecidableEq Key] [DecidableEq T] (s₁ s₂ : MapState Key T) : Bool :=
  listEq (fun a b => a.1 == b.1 && a.2 == b.2) s₁.elems s₂.elems

theorem MapState.beq_iff [DecidableEq Key] [DecidableEq T] {s₁ s₂ : MapState Key T} :
    s₁.beq s₂ = true ↔ s₁.elems = s₂.elems := by
  unfold beq
  apply listEq_iff
  intro a b
  cases a; cases b
  simp [Prod.ext_iff]

/-- `synth-three-way` on elements: the keys decide unless equivalent, then the
mapped values are compared with `cmpT`. -/
def elemCompare (c : Compare Key) (cmpT : T → T → Ordering) (a b : Key × T) : Ordering :=
  if c.lt a.1 b.1 then .lt else if c.lt b.1 a.1 then .gt else cmpT a.2 b.2

/-- The container comparison `operator<=>` ([map.overview]): lexicographic
`synth-three-way` on the elements, which compares the keys first. -/
def MapState.compare (c : Compare Key) (cmpT : T → T → Ordering) (s₁ s₂ : MapState Key T) :
    Ordering :=
  lexCompare (elemCompare c cmpT) s₁.elems s₂.elems

/-- Lexicographic comparison on elements is reflexive when the element order is. -/
theorem MapState.compare_refl {c : Compare Key} {cmpT : T → T → Ordering}
    (hT : ∀ t, cmpT t t = .eq) {s : MapState Key T} : s.compare c cmpT s = .eq := by
  unfold compare
  have h : ∀ a : Key × T, elemCompare c cmpT a a = .eq := by
    intro a
    simp only [elemCompare, c.irrefl a.1]
    exact hT a.2
  exact lexCompare_refl (cmp := elemCompare c cmpT) h s.elems

end CppStd.Containers.Part06
