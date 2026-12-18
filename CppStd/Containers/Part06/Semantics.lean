import CppStd.Containers.Part06.Cost
import CppStd.Containers.Part06.MapState
import CppStd.Containers.Part06.SetState

/-!
# Operational semantics of the remaining `map` paragraphs

This module supplies the content of the paragraphs of [map.overview],
[map.access], [map.cons] and [map.modifiers] that are not covered by the main
specification file:

* [map.overview]/2: the container / reversible-container / allocator-aware /
  associative-container requirements, as concrete properties of a well-formed
  `MapState` (`MeetsRequirements`).
* [map.access]/2–/5: `operator[]` is `try_emplace(x).first->second`, including
  the heterogeneous `K&&` overload (`opSubscriptH`).
* [map.access]/8, /13, /17 and [map.modifiers]/7, /11, /16, /21, /26: the
  logarithmic Complexity paragraphs, as bounds on the number of comparisons.
* [map.access]/9–/12, /14–/16: the heterogeneous `at` / `lookup`.
* [map.modifiers]/5, /9, /14, /19, /24, /30: "no effect if the key is present".
* [map.modifiers]/6, /10, /15, /20, /25, /31: the returned iterator points at
  the element with an equivalent key.
* [map.modifiers]/14, /30: the insertion position of an absent key is the
  (single) position of `equal_range(k)`: lower bound = upper bound.
* [map.cons]/4: `N log N`, linear when sorted (`insertRangeCost_le`,
  `insertRange_of_sorted`).
-/

namespace CppStd.Containers.Part06

variable {Key T α : Type}

/-! ### Requirements ([map.overview]/2) -/

/-- `rbegin() .. rend()` iterates over the reversed sequence. -/
def MapState.reverseElems (s : MapState Key T) : List (Key × T) := s.elems.reverse

/-- The requirements a `map` is said to meet in [map.overview]/2, stated on the
model: a container, a reversible container, an allocator-aware container and an
associative container. -/
structure MeetsRequirements (comp : Compare Key) (T : Type) : Prop where
  /-- Container: `empty()` iff `size() == 0`, and `begin() == end()` iff empty. -/
  container : ∀ s : MapState Key T, s.Wf → (s.empty = true ↔ s.size = 0) ∧ (0 = s.end ↔ s.empty = true)
  /-- Reversible container: the reverse iteration range has the same elements. -/
  reversible : ∀ s : MapState Key T, s.Wf → s.reverseElems.length = s.size ∧
      ∀ e, e ∈ s.reverseElems ↔ e ∈ s.elems
  /-- Allocator-aware container: swapping two containers exchanges their elements. -/
  allocator_aware : ∀ a b : MapState Key T, a.comp = comp → b.comp = comp →
      (a.swap b).1.elems = b.elems ∧ (a.swap b).2.elems = a.elems
  /-- Associative container: the elements are strictly sorted by `key_comp()`;
  `find` locates an element with an equivalent key and `count` is then 1. -/
  associative : ∀ s : MapState Key T, s.Wf →
      StrictSorted (s.comp.induced T) s.elems ∧
      ∀ k i e, s.elems[i]? = some e → i = s.find k → s.comp.Equiv e.1 k ∧ s.count k = 1

/-- Every well-formed `map` state meets the requirements of [map.overview]/2. -/
theorem map_meetsRequirements (comp : Compare Key) (T : Type) : MeetsRequirements comp T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s h
    refine ⟨by simp [MapState.empty, MapState.size], ?_⟩
    rw [MapState.end]
    constructor
    · intro h
      have hnil := List.eq_nil_of_length_eq_zero h.symm
      simp [MapState.empty, hnil]
    · intro h
      simp [MapState.empty] at h
      rw [h]; rfl
  · intro s h
    refine ⟨by simp [MapState.reverseElems, MapState.size, List.length_reverse], fun e => by
      simp [MapState.reverseElems, List.mem_reverse]⟩
  · intro a b _ _
    exact ⟨rfl, rfl⟩
  · intro s h
    refine ⟨h, ?_⟩
    intro k i e hi hiFind
    have hf : s.find k < s.elems.length := by
      rw [← hiFind]; exact (List.getElem?_eq_some_iff.mp hi).1
    have heq := (keyProbeMap s.comp k).find_equiv (StrictSorted.nondec h) hf (hiFind ▸ hi)
    have hpos : 0 < s.count k := (keyProbeMap s.comp k).find_lt_length_iff (StrictSorted.nondec h) |>.mp hf
    exact ⟨⟨heq.1, heq.2⟩, Nat.le_antisymm ((keyProbeMap s.comp k).count_le_one h) hpos⟩

/-- The same requirements are met by a `multimap` (count is not 1, so only the
sorting and the location of an equivalent key are asserted). -/
theorem multimap_meetsRequirements (comp : Compare Key) (T : Type) :
    ∀ s : MapState Key T, s.WfMulti → NonDec (s.comp.induced T) s.elems ∧
      ∀ k i e, s.elems[i]? = some e → i = s.find k → s.comp.Equiv e.1 k := by
  intro s h
  refine ⟨h, ?_⟩
  intro k i e hi hiFind
  have hf : s.find k < s.elems.length := by
    rw [← hiFind]; exact (List.getElem?_eq_some_iff.mp hi).1
  have heq := (keyProbeMap s.comp k).find_equiv h hf (hiFind ▸ hi)
  exact ⟨heq.1, heq.2⟩

/-- [map.access]/4, /9, /14, [map.modifiers]/12, /27: the Constraints of the
`template<class K>` overloads: a transparent comparator, and (for the overloads
taking `K&&` in place of an iterator) `K&&` convertible to neither iterator type. -/
def MapTypes.heteroOverloadConstraint (m : MapTypes Key T) (K : QualType) : Prop :=
  m.transparentConstraint ∧ m.notIteratorConstraint K

/-- [map.modifiers]/13, /29: the Mandates of the heterogeneous `try_emplace` /
`insert_or_assign`: `value_type` is constructible from `K&&` (and `M&&`). -/
def MapTypes.heteroMandate (m : MapTypes Key T) (K : QualType) : Prop :=
  m.traits.isConstructible m.valueType K = true

/-! ### `operator[]` is `try_emplace(x).first->second` ([map.access]/2–/5) -/

/-- `it->second` for an iterator into a `map`: the mapped value at the position,
or a default object for `end()`. -/
def MapState.derefSecond [Inhabited T] (s : MapState Key T) (i : Nat) : T :=
  (s.elems[i]?.map Prod.snd).getD default

/-- [map.access]/2, /3: `operator[]` is `return try_emplace(x).first->second;`. -/
theorem MapState.opSubscript_eq_tryEmplace [Inhabited T] (k : Key) (s : MapState Key T) :
    s.opSubscript k = ((s.tryEmplace k default).1,
      (s.tryEmplace k default).1.derefSecond (s.tryEmplace k default).2.position) := by
  have hi : s.tryEmplace k default = s.insertNode (some (k, default)) := rfl
  unfold MapState.opSubscript
  rw [hi, MapState.insertNode, insertNodeUniq]
  by_cases hb : (insertUniq (s.comp.induced T) (k, default) s.elems).2.2 = true
  · rw [ite_eq_left hb]
    rfl
  · rw [ite_eq_right hb]
    have hf : ((keyProbe (s.comp.induced T) (k, default)).find s.elems) < s.elems.length := by
      by_cases hlt : ((keyProbe (s.comp.induced T) (k, default)).find s.elems) < s.elems.length
      · exact hlt
      · exact absurd ((insertUniq_inserted_iff (c := s.comp.induced T) (x := (k, default))).mpr hlt) hb
    rw [insertUniq_of_found hf]
    rfl

/-- A key of another type convertible to `key_type`: `try_emplace(std::forward<K>(x))`
constructs the key `mk x`; the heterogeneous comparison must agree with the
key comparison on the converted key, otherwise the lookup would not find the
element that is inserted. -/
def Convertible (c : Compare Key) (T : Type) (K : Type) (h : HeteroKey c K) (mk : K → Key) : Prop :=
  ∀ (x : K) (l : List (Key × T)), (h.pairs x).find l = (keyProbeMap c (mk x)).find l

/-- Heterogeneous `operator[](K&& x)`: equivalent to
`return try_emplace(std::forward<K>(x)).first->second;` ([map.access]/5). -/
def MapState.opSubscriptH {Key T K : Type} [Inhabited T] (s : MapState Key T)
    (h : HeteroKey s.comp K) (mk : K → Key) (x : K) : MapState Key T × T := s.opSubscript (mk x)

/-- [map.access]/4–/5: with a transparent comparator and a convertible key the
heterogeneous `operator[]` inserts an element with key `mk x` and mapped value
`default` when absent, leaves the container unchanged otherwise, and yields a
well-formed container in both cases. -/
theorem MapState.opSubscriptH_spec {Key T K : Type} [Inhabited T] {s : MapState Key T} (hw : s.Wf)
    (h : HeteroKey s.comp K) (mk : K → Key) (x : K) :
    (s.opSubscriptH h mk x).1.Wf ∧
      (((keyProbe (s.comp.induced T) (mk x, default)).find s.elems) < s.elems.length →
        (s.opSubscriptH h mk x).1 = s ∧ (s.opSubscriptH h mk x).2 = s.derefSecond (s.find (mk x))) ∧
      (¬ ((keyProbe (s.comp.induced T) (mk x, default)).find s.elems) < s.elems.length →
        (s.opSubscriptH h mk x).1.elems =
          insertAt (mk x, default) (s.lowerBound (mk x)) s.elems ∧
        (s.opSubscriptH h mk x).2 = default) := by
  refine ⟨MapState.opSubscript_wf _ _ hw, ?_, ?_⟩
  · intro hf
    have hfound := MapState.opSubscript_found (k := mk x) hf
    refine ⟨hfound, ?_⟩
    show (s.opSubscript (mk x)).2 = s.derefSecond (s.find (mk x))
    unfold MapState.opSubscript MapState.derefSecond
    rw [insertUniq_of_found hf]
    rfl
  · intro hf
    have hi := MapState.opSubscript_inserted (k := mk x) hf
    exact ⟨hi.1, hi.2⟩

/-! ### Heterogeneous `at` and `lookup` ([map.access]/8–/16) -/

/-- `at(const K& x)`. -/
def MapState.atKeyH {Key T K : Type} (s : MapState Key T) (h : HeteroKey s.comp K)
    (mk : K → Key) (x : K) : MayThrow T := s.atKey (mk x)

/-- [map.access]/10–/11: `at(x)` returns `find(x)->second`. With a convertible
key, the heterogeneous `find(x)` is the homogeneous `find(mk x)`. -/
theorem MapState.findH_eq_find_of_convertible {s : MapState Key T} {K : Type}
    (h : HeteroKey s.comp K) (mk : K → Key) (hconv : Convertible s.comp T K h mk) (x : K) :
    s.findH h x = s.find (mk x) := hconv x s.elems

/-- [map.access]/11: `at(x)` returns the mapped value of the element that
`find(x)` designates. -/
theorem MapState.atKeyH_returns {s : MapState Key T} (hw : s.Wf) {K : Type}
    (h : HeteroKey s.comp K) (mk : K → Key) (hconv : Convertible s.comp T K h mk)
    {x : K} {e : Key × T} (he : s.elems[s.findH h x]? = some e) :
    s.atKeyH h mk x = Except.ok e.2 := by
  rw [findH_eq_find_of_convertible h mk hconv] at he
  have hf : s.find (mk x) < s.elems.length := (List.getElem?_eq_some_iff.mp he).1
  have heq := (keyProbeMap s.comp (mk x)).find_equiv (StrictSorted.nondec hw) hf he
  exact s.atKey_ok_of_mem hw (List.mem_iff_getElem?.mpr ⟨_, he⟩) ⟨heq.1, heq.2⟩

/-- [map.access]/12: `at(x)` throws `out_of_range` if `find(x) == end()`. -/
theorem MapState.atKeyH_throws {s : MapState Key T} (hw : s.Wf) {K : Type}
    (h : HeteroKey s.comp K) (mk : K → Key) (hconv : Convertible s.comp T K h mk)
    {x : K} (he : s.findH h x = s.end) : s.atKeyH h mk x = Except.error .outOfRange := by
  rw [findH_eq_find_of_convertible h mk hconv] at he
  have hnl : ¬ (s.find (mk x) < s.elems.length) := by rw [he]; simp [MapState.end]
  refine s.atKey_throw_of_notMem hw (fun e he' heq => ?_)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
  have hfi := (keyProbeMap s.comp (mk x)).find_of_mem hw hi heq.1 heq.2
  have hlt : i < s.elems.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [← hfi] at hlt
  exact hnl hlt

/-- [map.access]/16: `lookup(x)` is `find(x)->second` if `contains(x)`, otherwise `nullopt`. -/
theorem MapState.lookup_eq_if_contains (k : Key) (s : MapState Key T) :
    s.lookup k = if s.contains k then (s.elems[s.find k]?.map Prod.snd) else none := by
  unfold MapState.lookup MapState.contains
  cases hl : s.elems[s.find k]? with
  | none => simp [hl]
  | some e =>
    have hc : (keyProbeMap s.comp k).contains s.elems = true := by
      simp only [Probe.contains, decide_eq_true_eq]
      exact (List.getElem?_eq_some_iff.mp hl).1
    simp [hl, hc]

/-- [map.access]/16: the heterogeneous `lookup(x)`. -/
theorem MapState.lookupH_eq_if_contains (s : MapState Key T) {K : Type} (h : HeteroKey s.comp K) (x : K) :
    s.lookupH h x = if s.containsH h x then (s.elems[s.findH h x]?.map Prod.snd) else none := by
  unfold MapState.lookupH MapState.containsH
  cases hl : s.elems[s.findH h x]? with
  | none => simp [hl]
  | some e =>
    have hc : (h.pairs x).contains s.elems = true := by
      simp only [Probe.contains, decide_eq_true_eq]
      exact (List.getElem?_eq_some_iff.mp hl).1
    simp [hl, hc]

/-! ### Comparison counts ([map.access]/8, /13, /17, [map.modifiers]/7, ...) -/

/-- The comparisons made by `at(x)`, `lookup(x)`, `find(x)`, `count(x)`: one
binary search over the elements. -/
def MapState.atCost (k : Key) (s : MapState Key T) : Nat :=
  bsearchCost (keyProbeMap s.comp k) s.elems 0 s.elems.length

/-- [map.access]/8, /13, /17 Complexity: logarithmic. -/
theorem MapState.atCost_le (k : Key) (s : MapState Key T) :
    s.atCost k ≤ Complexity.logarithmic.bound s.size 0 :=
  bsearch_cost _ s.elems

/-- [map.modifiers]/7, /11, /16, /21, /26 ("the same as `emplace`") and /4, /20:
`insert` / `try_emplace` / `insert_or_assign` are logarithmic: one binary search. -/
theorem MapModifiers.insert_complexity {x : Key × T} (s : MapState Key T) :
    insertCost (s.comp.induced T) x s.elems ≤ Complexity.logarithmic.bound s.size 0 :=
  insertCost_le (c := s.comp.induced T) x s.elems

/-- [map.cons]/4 Complexity: "otherwise `N log N`": the range constructor makes
at most `N · (log₂(N) + 1)` comparisons (starting from an empty container). -/
theorem MapConstructor.range_cost (c : Compare Key) (xs : List (Key × T)) :
    insertRangeCost (c.induced T) xs [] ≤ xs.length * (xs.length.log2 + 1) := by
  have h := insertRangeCost_le (c := c.induced T) xs []
  simpa using h

/-- [map.cons]/4 Complexity: "linear in `N` if the range is already sorted":
for a strictly sorted range, inserting each element at the end (one comparison
per element) produces the same container as the range constructor. -/
theorem MapConstructor.range_sorted_append (c : Compare Key) (xs : List (Key × T))
    (h : StrictSorted (c.induced T) xs) :
    (MapState.ofRange c xs).elems = xs ∧
      (xs.foldl (fun acc x => (insertEnd x acc).1) []).length = xs.length ∧
      insertRangeSortedCost xs = xs.length := by
  have hfold : ∀ (s : MapState Key T) (xs : List (Key × T)), s.comp = c →
      (s.insertRange xs).elems = xs.foldl (fun acc x => (insertUniq (c.induced T) x acc).1) s.elems := by
    intro s xs
    induction xs generalizing s with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hcomp
      subst hcomp
      show (((s.insert x).1).insertRange xs).elems = _
      rw [List.foldl_cons, ih ((s.insert x).1) rfl]
      show List.foldl _ (insertNodeUniq _ (some x) s.elems).1 xs = _
      exact congrArg (fun l => List.foldl _ l xs) insertNodeUniq_some_fst
  obtain ⟨h1, h2⟩ := insertRange_of_sorted (c := c.induced T) xs [] (by simpa using h)
  refine ⟨?_, ?_, rfl⟩
  · show ((MapState.mkEmpty (T := T) c).insertRange xs).elems = xs
    rw [hfold _ _ rfl]
    show List.foldl _ ([] : List (Key × T)) xs = xs
    rw [h1, List.nil_append]
  · have hlen := congrArg List.length h1
    simp only [List.length_append, List.length_nil, Nat.zero_add] at hlen
    rw [h2]
    exact hlen

/-! ### `try_emplace`: no effect, returned iterator ([map.modifiers]/5–/6, /9–/10, /14–/15) -/

/-- If no equivalent key is present, the lower bound and the upper bound coincide:
the insertion position is the single position of `equal_range(k)`. -/
theorem Probe.upperBound_eq_lowerBound_of_find_eq_length {p : Probe c} {l : List α}
    (h : NonDec c l) (hf : p.find l = l.length) : p.upperBound l = p.lowerBound l := by
  have hub : ¬ p.lowerBound l < p.upperBound l := by
    intro hlt
    have hlb : p.lowerBound l < l.length := Nat.lt_of_lt_of_le hlt (p.upperBound_le_length l)
    cases hl : l[p.lowerBound l]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hl) (by omega)
    | some e =>
      have hgt : p.greater e = false := p.lt_upperBound l _ e hl hlt
      have hfd : p.find l = p.lowerBound l := by simp [Probe.find, hl, hgt]
      rw [hf] at hfd
      exact absurd (hfd ▸ hlb) (by omega)
  exact Nat.le_antisymm (Nat.not_lt.mp hub) (p.lowerBound_le_upperBound l)

/-- [map.modifiers]/5, /9, /14: if the map already contains an element whose key
is equivalent to `k`, `try_emplace` has no effect. -/
theorem MapModifiers.tryEmplace_no_effect {k : Key} {t : T} {s : MapState Key T} (h : s.Wf)
    (he : ∃ e ∈ s.elems, s.comp.Equiv e.1 k) : (s.tryEmplace k t).1 = s := by
  have hf : ((keyProbeMap s.comp k).find s.elems) < s.elems.length := by
    obtain ⟨e, hem, heq⟩ := he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hem
    have hfi := (keyProbeMap s.comp k).find_of_mem h hi heq.1 heq.2
    rw [hfi]; exact (List.getElem?_eq_some_iff.mp hi).1
  have hf' : ((keyProbe (s.comp.induced T) (k, t)).find s.elems) < s.elems.length := hf
  rw [show s.tryEmplace k t = s.insert (k, t) from rfl, MapState.insert_notInserted_of_equiv hf']

/-- If no equivalent key is present, `try_emplace` inserts `(k, t)` at the
position of `equal_range(k)` and the returned iterator designates it. -/
theorem MapModifiers.tryEmplace_inserts {k : Key} {t : T} {s : MapState Key T} (h : s.Wf)
    (he : ∀ e ∈ s.elems, ¬ s.comp.Equiv e.1 k) :
    (s.tryEmplace k t).2.inserted = true ∧
      (s.tryEmplace k t).2.position = s.lowerBound k ∧ s.lowerBound k = s.upperBound k ∧
      (s.tryEmplace k t).1.elems[(s.tryEmplace k t).2.position]? = some (k, t) := by
  have hf : ¬ ((keyProbeMap s.comp k).find s.elems) < s.elems.length := by
    intro hlt
    cases hl : s.elems[(keyProbeMap s.comp k).find s.elems]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hl
      omega
    | some e =>
      have heq := (keyProbeMap s.comp k).find_equiv (StrictSorted.nondec h) hlt hl
      exact he _ (List.mem_iff_getElem?.mpr ⟨_, hl⟩) ⟨heq.1, heq.2⟩
  have hf' : ¬ ((keyProbe (s.comp.induced T) (k, t)).find s.elems) < s.elems.length := hf
  have hi : s.tryEmplace k t =
      (⟨s.comp, insertAt (k, t) ((keyProbe (s.comp.induced T) (k, t)).lowerBound s.elems) s.elems⟩,
        ⟨(keyProbe (s.comp.induced T) (k, t)).lowerBound s.elems, true, none⟩) :=
    MapState.insert_inserted_of_notEquiv hf'
  rw [hi]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold MapState.lowerBound MapState.upperBound
    exact ((keyProbeMap s.comp k).upperBound_eq_lowerBound_of_find_eq_length (StrictSorted.nondec h)
      (Nat.le_antisymm ((keyProbeMap s.comp k).find_le_length s.elems) (Nat.not_lt.mp hf))).symm
  · exact insertAt_getElem_self ((keyProbe (s.comp.induced T) (k, t)).lowerBound_le_length s.elems)

/-- [map.modifiers]/6, /10, /15: when no insertion takes place, the returned
iterator designates the element whose key is equivalent to `k`. -/
theorem MapModifiers.tryEmplace_not_inserted_points {k : Key} {t : T} {s : MapState Key T}
    (hw : s.Wf) (hf : ((keyProbeMap s.comp k).find s.elems) < s.elems.length) {e : Key × T}
    (he : s.elems[(keyProbeMap s.comp k).find s.elems]? = some e) :
    (s.tryEmplace k t).2.inserted = false ∧ (s.tryEmplace k t).2.position = s.find k ∧
      s.comp.Equiv e.1 k := by
  have hf' : ((keyProbe (s.comp.induced T) (k, t)).find s.elems) < s.elems.length := hf
  have heq := (keyProbeMap s.comp k).find_equiv (StrictSorted.nondec hw) hf he
  change (s.insert (k, t)).2.inserted = false ∧ (s.insert (k, t)).2.position = _ ∧ _
  rw [MapState.insert_notInserted_of_equiv hf']
  exact ⟨rfl, rfl, ⟨heq.1, heq.2⟩⟩

/-! ### `multimap` / `multiset`: the range constructor appends a sorted range ([multimap.cons]/4, [multiset.cons]/4) -/

/-- If no element of `l` is greater than the probe, the upper bound is `end()`. -/
theorem upperBound_eq_length_of_all_not_lt {α : Type} (c : Compare α) (x : α) : ∀ (l : List α),
    (∀ e ∈ l, c.lt x e = false) → (keyProbe c x).upperBound l = l.length := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hall
    have ha : c.lt x a = false := hall a List.mem_cons_self
    show (if (keyProbe c x).greater a then 0 else (keyProbe c x).upperBound l + 1) = (a :: l).length
    rw [show (keyProbe c x).greater a = c.lt x a from rfl, ha,
      ih (fun e he => hall e (List.mem_cons_of_mem _ he))]
    rfl

/-- Inserting an element that is not less than any element of a non-decreasing
sequence appends it (one comparison per element when done at the end). -/
theorem insertMulti_of_all_not_lt {c : Compare α} {x : α} {l : List α}
    (hall : ∀ e ∈ l, c.lt x e = false) : insertMulti c x l = (l ++ [x], l.length) := by
  show (insertAt x ((keyProbe c x).upperBound l) l, (keyProbe c x).upperBound l) = _
  rw [upperBound_eq_length_of_all_not_lt c x l hall]
  simp [insertAt, List.take_length, List.drop_length]

/-- [multimap.cons]/4 Complexity: "linear in `N` if the range is already sorted":
for a non-decreasing range, the `multimap` range constructor appends the range
instead of searching for each insertion position. -/
theorem MultiMapConstructor.range_sorted_append (c : Compare Key) (xs : List (Key × T))
    (h : NonDec (c.induced T) xs) : (MultiMapState.ofRange c xs).elems = xs := by
  have hfold : ∀ (xs : List (Key × T)) (s : MapState Key T), s.comp = c →
      NonDec (c.induced T) (s.elems ++ xs) → (MultiMapState.insertRange xs s).elems = s.elems ++ xs := by
    intro xs
    induction xs with
    | nil => intro s _ _; rw [List.append_nil]; rfl
    | cons x xs ih =>
      intro s hcomp hall
      subst hcomp
      obtain ⟨hl, hxs, hcross⟩ := List.pairwise_append.mp hall
      have he : (MultiMapState.insert x s).1.elems = s.elems ++ [x] := by
        simp only [MultiMapState.insert]
        rw [insertMulti_of_all_not_lt (fun e he => hcross e he x List.mem_cons_self)]
      have hall' : NonDec (s.comp.induced T) ((MultiMapState.insert x s).1.elems ++ xs) := by
        rw [he, List.append_assoc]
        exact hall
      show (MultiMapState.insertRange xs (MultiMapState.insert x s).1).elems = _
      rw [ih (MultiMapState.insert x s).1 rfl hall', he, List.append_assoc]
      exact rfl
  unfold MultiMapState.ofRange
  have hh : NonDec (c.induced T) ((MapState.mkEmpty (T := T) c).elems ++ xs) :=
    show NonDec (c.induced T) xs from h
  exact hfold xs (MapState.mkEmpty (T := T) c) rfl hh

/-- [multiset.cons]/4 Complexity: "linear in `N` if the range is already sorted":
the `multiset` range constructor appends a non-decreasing range. -/
theorem MultiSetConstructor.range_sorted_append (c : Compare Key) (xs : List Key)
    (h : NonDec c xs) : (SetState.ofRangeMulti c xs).elems = xs := by
  have hfold : ∀ (xs : List Key) (s : SetState Key), s.comp = c →
      NonDec c (s.elems ++ xs) → (SetState.insertMultiRange xs s).elems = s.elems ++ xs := by
    intro xs
    induction xs with
    | nil => intro s _ _; rw [List.append_nil]; rfl
    | cons x xs ih =>
      intro s hcomp hall
      subst hcomp
      obtain ⟨hl, hxs, hcross⟩ := List.pairwise_append.mp hall
      have he : (SetState.insertMulti x s).1.elems = s.elems ++ [x] := by
        simp only [SetState.insertMulti]
        rw [insertMulti_of_all_not_lt (fun e he => hcross e he x List.mem_cons_self)]
      have hall' : NonDec s.comp ((SetState.insertMulti x s).1.elems ++ xs) := by
        rw [he, List.append_assoc]
        exact hall
      show (SetState.insertMultiRange xs (SetState.insertMulti x s).1).elems = _
      rw [ih (SetState.insertMulti x s).1 rfl hall', he, List.append_assoc]
      exact rfl
  unfold SetState.ofRangeMulti
  have hh : NonDec c ((SetState.mkEmpty c).elems ++ xs) := show NonDec c xs from h
  exact hfold xs (SetState.mkEmpty c) rfl hh

/-! ### The same requirements for `set` and `multiset` ([set.overview]/2, [multiset.overview]/2) -/

/-- `rbegin() .. rend()` iterates over the reversed sequence of keys. -/
def SetState.reverseElems (s : SetState Key) : List Key := s.elems.reverse

/-- The requirements a `set` is said to meet in [set.overview]/2. -/
structure MeetsSetRequirements (comp : Compare Key) : Prop where
  container : ∀ s : SetState Key, s.Wf → (s.empty = true ↔ s.size = 0) ∧ (0 = s.end ↔ s.empty = true)
  reversible : ∀ s : SetState Key, s.Wf → s.reverseElems.length = s.size ∧
      ∀ e, e ∈ s.reverseElems ↔ e ∈ s.elems
  allocator_aware : ∀ a b : SetState Key, a.comp = comp → b.comp = comp →
      (a.swap b).1.elems = b.elems ∧ (a.swap b).2.elems = a.elems
  associative : ∀ s : SetState Key, s.Wf → StrictSorted s.comp s.elems ∧
      ∀ k i e, s.elems[i]? = some e → i = s.find k → s.comp.Equiv e k ∧ s.count k = 1

/-- Every well-formed `set` state meets the requirements of [set.overview]/2. -/
theorem set_meetsRequirements (comp : Compare Key) : MeetsSetRequirements comp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s h
    refine ⟨by simp [SetState.empty, SetState.size], ?_⟩
    rw [SetState.end]
    constructor
    · intro h
      have hnil := List.eq_nil_of_length_eq_zero h.symm
      simp [SetState.empty, hnil]
    · intro h
      simp [SetState.empty] at h
      rw [h]; rfl
  · intro s h
    refine ⟨by simp [SetState.reverseElems, SetState.size, List.length_reverse], fun e => by
      simp [SetState.reverseElems, List.mem_reverse]⟩
  · intro a b _ _
    exact ⟨rfl, rfl⟩
  · intro s h
    refine ⟨h, ?_⟩
    intro k i e hi hiFind
    have hf : s.find k < s.elems.length := by
      rw [← hiFind]; exact (List.getElem?_eq_some_iff.mp hi).1
    have heq := (keyProbe s.comp k).find_equiv (StrictSorted.nondec h) hf (hiFind ▸ hi)
    have hpos : 0 < s.count k := (keyProbe s.comp k).find_lt_length_iff (StrictSorted.nondec h) |>.mp hf
    exact ⟨⟨heq.1, heq.2⟩, Nat.le_antisymm ((keyProbe s.comp k).count_le_one h) hpos⟩

/-- A `multiset` is a non-decreasing sequence in which `find` locates an
equivalent element ([multiset.overview]/2). -/
theorem multiset_meetsRequirements (Key : Type) (comp : Compare Key) :
    ∀ s : SetState Key, s.WfMulti → NonDec s.comp s.elems ∧
      ∀ k i e, s.elems[i]? = some e → i = s.find k → s.comp.Equiv e k := by
  intro s h
  refine ⟨h, ?_⟩
  intro k i e hi hiFind
  have hf : s.find k < s.elems.length := by
    rw [← hiFind]; exact (List.getElem?_eq_some_iff.mp hi).1
  have heq := (keyProbe s.comp k).find_equiv h hf (hiFind ▸ hi)
  exact ⟨heq.1, heq.2⟩

/-- [set.modifiers]/5 Complexity: `insert` is logarithmic: one binary search. -/
theorem SetModifiers.insert_complexity (x : Key) (s : SetState Key) :
    insertCost s.comp x s.elems ≤ Complexity.logarithmic.bound s.size 0 :=
  insertCost_le (c := s.comp) x s.elems

/-- [set.cons]/4 Complexity: "otherwise `N log N`". -/
theorem SetConstructor.range_cost (c : Compare Key) (xs : List Key) :
    insertRangeCost c xs [] ≤ xs.length * (xs.length.log2 + 1) := by
  have h := insertRangeCost_le (c := c) xs []
  simpa using h

/-- [set.cons]/4 Complexity: "linear in `N` if the range is already sorted": the
range constructor then appends the sorted range, which the end-insertion
(one comparison per element) also produces. -/
theorem SetConstructor.range_sorted_append (c : Compare Key) (xs : List Key)
    (h : StrictSorted c xs) :
    (SetState.ofRange c xs).elems = xs ∧
      (xs.foldl (fun acc x => (insertEnd x acc).1) []).length = xs.length ∧
      insertRangeSortedCost xs = xs.length := by
  have hfold : ∀ (s : SetState Key) (xs : List Key), s.comp = c →
      (s.insertRange xs).elems = xs.foldl (fun acc x => (insertUniq c x acc).1) s.elems := by
    intro s xs
    induction xs generalizing s with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hcomp
      subst hcomp
      show (((s.insert x).1).insertRange xs).elems = _
      rw [List.foldl_cons, ih ((s.insert x).1) rfl]
      rfl
  obtain ⟨h1, h2⟩ := insertRange_of_sorted (c := c) xs [] (by simpa using h)
  refine ⟨?_, ?_, rfl⟩
  · show ((SetState.mkEmpty c).insertRange xs).elems = xs
    rw [hfold _ _ rfl]
    show List.foldl _ ([] : List Key) xs = xs
    rw [h1, List.nil_append]
  · have hlen := congrArg List.length h1
    simp only [List.length_append, List.length_nil, Nat.zero_add] at hlen
    rw [h2]
    exact hlen

end CppStd.Containers.Part06
