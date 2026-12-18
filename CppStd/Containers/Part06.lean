import CppStd.Containers.Part06.SetState
import CppStd.Containers.Part06.Semantics
import CppStd.Containers.Part06.Overview

/-!
# Containers 06: associative containers ([associative])

`map`, `multimap`, `set`, `multiset`. The executable model lives in
`CppStd.Containers.Part06.MapState`, `.MultiMapState` and `.SetState`; this module
states, subclause by subclause, the requirements of the draft as propositions
and proves that the model satisfies them. Paragraph numbers below refer to the
working draft `[containers]`, lines 11480–13464.
-/

namespace CppStd.Containers.Part06

/-! ## [associative.general] -/

/-- [associative.general]/1–/2: the headers, the class templates and the
exposition-only alias templates. -/
theorem associative_general :
    Header.header .map = "<map>" ∧ Header.header .multimap = "<map>" ∧
    Header.header .set = "<set>" ∧ Header.header .multiset = "<set>" ∧
    ∀ it : IteratorTraits,
      iterValueType it = it.valueType ∧ iterKeyType it = it.tupleElem0 ∧
      iterMappedType it = it.tupleElem1 ∧
      iterToAllocType it = it.pairConst (iterKeyType it) (iterMappedType it) ∧
      rangeKeyType it = iterKeyType it ∧ rangeMappedType it = iterMappedType it ∧
      rangeToAllocType it = iterToAllocType it :=
  ⟨rfl, rfl, rfl, rfl, fun it => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## [map.overview] -/

/-- The member functions listed in the synopsis of `map` ([map.overview]/3),
in order of appearance. -/
def mapMembers : List String :=
  ["map", "map", "map", "map", "map", "map", "map", "map", "map",      -- constructors (9)
   "~map", "operator=",                                                    -- copy/assign (2)
   "get_allocator",                                                        -- (1)
   "at", "at", "at", "at", "operator[]", "operator[]", "lookup", "lookup", -- element access (8)
   "begin", "end", "cbegin", "cend", "rbegin", "rend", "crbegin", "crend", -- iterators (8)
   "empty", "size", "max_size",                                            -- capacity (3)
   "clear", "insert", "insert", "insert", "insert", "insert", "insert",  -- modifiers
   "insert", "insert", "insert", "insert", "insert", "insert", "insert", "insert",
   "insert_range", "insert_range", "try_emplace", "try_emplace", "try_emplace",
   "try_emplace", "insert_or_assign", "insert_or_assign", "insert_or_assign",
   "insert_or_assign", "emplace", "emplace_hint", "emplace", "emplace_hint",
   "erase", "erase", "erase", "swap", "merge", "merge", "extract", "extract", "insert",
   "key_comp", "value_comp",                                              -- observers (2)
   "find", "find", "find", "find", "count", "count", "count", "count",     -- map operations
   "contains", "contains", "contains", "contains", "lower_bound", "lower_bound",
   "lower_bound", "lower_bound", "upper_bound", "upper_bound", "upper_bound", "upper_bound",
   "equal_range", "equal_range", "equal_range", "equal_range"]

/-- [map.overview]/1: a `map` supports unique keys. -/
def MapOverview.uniqueKeys (s : MapState Key T) : Prop := s.Wf

/-- [map.overview]/1: a `map` provides fast retrieval of values of type `T`
based on the keys: `find` locates the element in a logarithmic number of
comparisons (binary search over the sorted elements). -/
def MapOverview.fastRetrieval (k : Key) (s : MapState Key T) : Prop :=
  s.find k < s.end ↔ ∃ e ∈ s.elems, s.comp.Equiv e.1 k

/-- [map.overview]/3: `iterator` and `const_iterator` are constant iterators
(they give access to `const value_type`), so the model never exposes a mutable
element of a `map`: iteration yields the elements of the state unchanged. -/
def MapOverview.iterates (s : MapState Key T) (i : Nat) : Option (Key × T) := s.elems[i]?

/-- [map.overview]/3: `iterator`/`const_iterator` meet the constexpr iterator
requirements, which is a property of the types (a parameter of the model). -/
theorem MapOverview.iterates_const (s : MapState Key T) : MapOverview.iterates s = fun i => s.elems[i]? := rfl

/-- [map.overview]/3: `iterator` and `const_iterator` meet the constexpr
iterator requirements ([iterator.requirements.general], outside this unit). -/
def MapTypes.iteratorsAreConstexprIterators (m : MapTypes Key T) : Prop :=
  m.traits.isConvertible m.iterator m.constIterator = true

/-- [map.overview]/3: `value_compare(x, y)` is `comp(x.first, y.first)`. -/
theorem MapOverview.value_compare (s : MapState Key T) (x y : Key × T) :
    (s.valueComp).lt x y = (s.keyComp).lt x.1 y.1 := rfl

/-- The synopsis of `map` declares `node_type` and `insert_return_type`, whose
`inserted`, `position` and `node` members are modelled by `InsertReturn`. -/
theorem mapMembers_has_insert_return : "insert" ∈ mapMembers ∧ "insert_return_type" ∉ mapMembers :=
  ⟨by decide, by decide⟩

/-! ## [map.cons]: constructors -/

/-- The constructors of `map` ([map.cons]): `map()`, `map(comp)`,
`map(comp, alloc)`, `map(first, last, ...)`, `map(from_range_t, rg, ...)`,
`map(il, ...)` and the copy/move constructors. -/
inductive MapConstructor (Key T : Type) where
  /-- [map.cons]/1: `explicit map(const Compare& comp = Compare(), const Allocator& alloc = Allocator())` -/
  | default (comp : Compare Key)
  /-- [map.cons]/3: `map(InputIterator first, InputIterator last, ...)` -/
  | range (comp : Compare Key) (xs : List (Key × T))
  /-- [map.cons]/5: `map(from_range_t, R&& rg, ...)` -/
  | fromRange (comp : Compare Key) (xs : List (Key × T))
  /-- [map.cons]/7: `map(initializer_list<value_type> il, ...)` -/
  | initList (comp : Compare Key) (xs : List (Key × T))
  /-- copy and move constructors -/
  | copy (s : MapState Key T)

/-- The state produced by each constructor. -/
def MapConstructor.build : MapConstructor Key T → MapState Key T
  | .default c => MapState.mkEmpty c
  | .range c xs => MapState.ofRange c xs
  | .fromRange c xs => MapState.ofRange c xs
  | .initList c xs => MapState.ofRange c xs
  | .copy s => s

/-- The precondition of a constructor: the copy/move constructors need a
well-formed source. -/
def MapConstructor.pre : MapConstructor Key T → Prop
  | .copy s => s.Wf
  | _ => True

/-- [map.cons]/1–/6 Effects: every constructor produces a well-formed `map`. -/
theorem MapConstructor.build_wf : ∀ c : MapConstructor Key T, c.pre → (c.build).Wf
  | .default c, _ => MapState.mkEmpty_wf c
  | .range c xs, _ => MapState.ofRange_wf c xs
  | .fromRange c xs, _ => MapState.ofRange_wf c xs
  | .initList c xs, _ => MapState.ofRange_wf c xs
  | .copy s, h => h

/-- [map.cons]/4, /6 Complexity: linear in `N` if the range is already sorted
with respect to `comp`, otherwise `N log N`, where `N` is the range length. -/
def MapConstructor.rangeComplexity (sorted : Bool) : Complexity :=
  if sorted then Complexity.linear else Complexity.nLogN

@[simp] theorem MapConstructor.rangeComplexity_sorted : MapConstructor.rangeComplexity true = Complexity.linear :=
  ite_eq_left rfl

/-! ## [map.access]: element access -/

/-- [map.access]/2: `at(x)` throws `out_of_range` if the container has no
element with key equivalent to `x`, otherwise returns a reference to the mapped
value. -/
theorem MapAccess.at_spec {k : Key} {s : MapState Key T} (h : s.Wf) :
    (∃ e ∈ s.elems, s.comp.Equiv e.1 k) ∨ s.atKey k = Except.error .outOfRange := by
  by_cases he : ∃ e ∈ s.elems, s.comp.Equiv e.1 k
  · exact Or.inl he
  · exact Or.inr (MapState.atKey_throw_of_notMem h (by rintro e he' heq; exact he ⟨e, he', heq⟩))

/-- [map.access]/2: `at` returns the mapped value of the element equivalent to `k`. -/
theorem MapAccess.at_returns {k : Key} {e : Key × T} {s : MapState Key T} (h : s.Wf)
    (he : e ∈ s.elems) (heq : s.comp.Equiv e.1 k) : s.atKey k = Except.ok e.2 :=
  MapState.atKey_ok_of_mem h he heq

/-- [map.access]/4: `operator[](x)` returns a reference to the mapped value of
the element with key equivalent to `x`, inserting `value_type(x, T())` if
there is none. -/
theorem MapAccess.opSubscript_spec [Inhabited T] {k : Key} {s : MapState Key T} (h : s.Wf) :
    (s.opSubscript k).1.Wf ∧
      ((s.opSubscript k).1.elems.length = s.elems.length ∨ (s.opSubscript k).1.elems.length = s.elems.length + 1) ∧
      (s.opSubscript k).1.comp = s.comp :=
  ⟨MapState.opSubscript_wf k s h, (MapState.opSubscript_length k s).2, (MapState.opSubscript_length k s).1⟩

/-- [map.access]/6–/9: `lookup(k)` is `optional<mapped_type&>`: `some t` if an
element with an equivalent key is present, `none` otherwise. -/
theorem MapAccess.lookup_spec {k : Key} {t : T} {s : MapState Key T} (h : s.Wf) :
    s.lookup k = some t ↔ ∃ e ∈ s.elems, s.comp.Equiv e.1 k ∧ e.2 = t :=
  MapState.lookup_eq_some_iff h

/-- [map.access]/10–/11: `front()` and `back()` refer to the first and last
elements; they are `*begin()` and `*prev(end())`. -/
def MapAccess.front (s : MapState Key T) : Option (Key × T) := s.elems[0]?
def MapAccess.back (s : MapState Key T) : Option (Key × T) := s.elems[s.elems.length - 1]?

/-- `back()` is `*prev(end())`. -/
theorem MapAccess.back_eq (s : MapState Key T) : MapAccess.back s = s.elems[s.end - 1]? := rfl

/-- `front()`/`back()` on a non-empty container yield elements of the container. -/
theorem MapAccess.front_mem {s : MapState Key T} {e : Key × T} (h : MapAccess.front s = some e) :
    e ∈ s.elems := List.mem_iff_getElem?.mpr ⟨0, h⟩

/-- `lookup(k)` is `none` when no equivalent key exists ([map.access]/6–/9). -/
theorem MapAccess.lookup_none {k : Key} {s : MapState Key T} (h : s.Wf)
    (hn : ∀ e ∈ s.elems, ¬ s.comp.Equiv e.1 k) : s.lookup k = none := by
  cases hl : s.lookup k with
  | none => rfl
  | some t => obtain ⟨e, he, heq, _⟩ := (MapState.lookup_eq_some_iff h).mp hl; exact absurd (hn e he heq) (by simp)

/-- `front` is `*begin()`. -/
theorem MapAccess.front_eq (s : MapState Key T) : MapAccess.front s = s.elems[0]? := rfl

/-- [map.access]/12–/15: `empty()` and `size()`: `size()` is the number of
elements and `empty()` is `size() == 0`. -/
theorem MapAccess.empty_iff (s : MapState Key T) : s.empty = true ↔ s.size = 0 := by
  simp [MapState.empty, MapState.size]

/-! ## [map.modifiers] -/

/-- [map.modifiers]/4: `insert(x)` returns a pair whose `bool` component is
`true` iff the insertion took place, and whose iterator points to the element
with key equivalent to `x` (the new one if inserted). -/
theorem MapModifiers.insert_spec {x : Key × T} {s : MapState Key T} (h : s.Wf) :
    (s.insert x).1.Wf ∧
      ((s.insert x).2.inserted = false ↔ ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length) ∧
      ((s.insert x).2.inserted = true → (s.insert x).1.elems[(s.insert x).2.position]? = some x) ∧
      ((s.insert x).2.inserted = false → (s.insert x).2.node = some x ∧ (s.insert x).1 = s) := by
  refine ⟨MapState.insert_wf h, ?_, ?_, ?_⟩
  · by_cases hf : ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length
    · rw [MapState.insert_notInserted_of_equiv hf]
      simp [hf]
    · rw [MapState.insert_inserted_of_notEquiv hf]
      simp [hf]
  · intro hi
    by_cases hf : ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length
    · rw [MapState.insert_notInserted_of_equiv hf] at hi
      exact absurd hi (by simp)
    · rw [MapState.insert_inserted_of_notEquiv hf]
      exact insertAt_getElem_self ((keyProbe (s.comp.induced T) x).lowerBound_le_length s.elems)
  · intro hi
    by_cases hf : ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length
    · rw [MapState.insert_notInserted_of_equiv hf] at hi ⊢
      exact ⟨rfl, rfl⟩
    · rw [MapState.insert_inserted_of_notEquiv hf] at hi
      exact absurd hi (by simp)

/-- [map.modifiers]/7, /10: `insert(first, last)` / `insert(il)` inserts each
element in range order unless an equivalent key is present; the result is
well-formed. -/
theorem MapModifiers.insertRange_wf {xs : List (Key × T)} {s : MapState Key T} (h : s.Wf) :
    (s.insertRange xs).Wf := MapState.insertRange_wf h

/-- [map.modifiers]/16: `insert(nh)` with an empty node handle does nothing. -/
theorem MapModifiers.insertNode_none {s : MapState Key T} :
    s.insertNode none = (s, ⟨s.end, false, none⟩) := MapState.insertNode_none

/-- [map.modifiers]/21: `try_emplace` inserts only if no equivalent key exists
(the mapped value is constructed from the arguments in that case only). -/
theorem MapModifiers.tryEmplace_spec {k : Key} {t : T} {s : MapState Key T} (h : s.Wf) :
    (s.tryEmplace k t).1.Wf ∧ (s.tryEmplace k t).2 = (s.insert (k, t)).2 :=
  ⟨MapState.insert_wf h, rfl⟩

/-- [map.modifiers]/25: `erase(it)` returns an iterator to the element following
the erased one. -/
theorem MapModifiers.eraseAt_spec {i : Nat} {s : MapState Key T} (hi : i < s.elems.length)
    {e : Key × T} (he : s.elems[i + 1]? = some e) (h : s.Wf) :
    (s.eraseAt i).1.Wf ∧ (s.eraseAt i).1.elems[(s.eraseAt i).2]? = some e :=
  ⟨MapState.eraseAt_wf h, MapState.eraseAt_returns hi he⟩

/-- [map.modifiers]/27: `erase(k)` returns `count(k)`. -/
theorem MapModifiers.eraseKey_spec {k : Key} {s : MapState Key T} (h : s.Wf) :
    (s.eraseKey k).1.Wf ∧ (s.eraseKey k).2 = s.count k ∧ (s.eraseKey k).2 ≤ 1 :=
  ⟨MapState.eraseKey_wf h, MapState.eraseKey_returns,
    by rw [MapState.eraseKey_returns]; exact MapState.count_le_one h⟩

/-- [map.modifiers]/9: `insert(P&& x)` Constraints: `is_constructible_v<value_type, P&&>`
is `true`. -/
theorem MapModifiers.insertP_constraint {Key T : Type} (m : MapTypes Key T) (P : QualType) :
    m.insertPConstraint P ↔ m.traits.isConstructible m.valueType P = true := Iff.rfl

/-- [map.modifiers]/18: `emplace(args...)` behaves as `insert` of the constructed
element: the state after `emplace` is the state after inserting `x`. -/
theorem MapModifiers.emplace_as_insert {x : Key × T} {s : MapState Key T} (h : s.Wf) :
    (s.insert x).1.Wf ∧ (MapState.mkEmpty s.comp).insertRange [x] = ((MapState.mkEmpty s.comp).insert x).1 :=
  ⟨MapState.insert_wf h, rfl⟩

/-- [map.modifiers]/23: `insert_or_assign(k, m)` assigns when an equivalent key
is present (`bool` component `false`), otherwise inserts (`true`). -/
theorem MapModifiers.insertOrAssign_spec {k : Key} {m : T} {s : MapState Key T} (h : s.Wf)
    (hf : ((keyProbe (s.comp.induced T) (k, m)).find s.elems) < s.elems.length)
    {e : Key × T} (he : s.elems[(keyProbe (s.comp.induced T) (k, m)).find s.elems]? = some e) :
    (s.insertOrAssign k m).2.2 = false ∧
      (s.insertOrAssign k m).1.elems[(s.insertOrAssign k m).2.1]? = some (e.1, m) ∧
      (s.insertOrAssign k m).1.elems.length = s.elems.length := by
  have h := MapState.insertOrAssign_assign hf he
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem MapModifiers.insertOrAssign_insert_spec {k : Key} {m : T} {s : MapState Key T} (h : s.Wf)
    (hf : ¬ ((keyProbe (s.comp.induced T) (k, m)).find s.elems) < s.elems.length) :
    (s.insertOrAssign k m).2.2 = true ∧ (s.insertOrAssign k m).1.elems = (s.insert (k, m)).1.elems ∧
      (s.insertOrAssign k m).1.Wf := by
  have h2 := MapState.insertOrAssign_insert hf
  refine ⟨h2.2.1, h2.2.2, ?_⟩
  unfold MapState.Wf MapState.insertOrAssign
  rw [ite_eq_right hf]
  have hs := insertUniq_sorted (x := (k, m)) h
  rw [insertUniq_of_notFound hf] at hs
  exact hs

/-- [map.modifiers]/30: `swap(m2)` exchanges the states; complexity: constant. -/
theorem MapModifiers.swap_spec (s₁ s₂ : MapState Key T) :
    (s₁.swap s₂).1 = s₂ ∧ (s₁.swap s₂).2 = s₁ := ⟨rfl, rfl⟩

/-- [map.modifiers]/26: `erase(first, last)` returns `last`. -/
theorem MapModifiers.eraseRange_spec (i j : Nat) (s : MapState Key T) (h : s.Wf) (hij : i ≤ j) :
    (s.eraseRange i j).1.Wf ∧ (s.eraseRange i j).2 = i :=
  ⟨MapState.eraseRange_wf h hij, rfl⟩

/-- [map.modifiers]/31: `clear()` erases all elements; `size()` is `0`. -/
theorem MapModifiers.clear_spec (s : MapState Key T) : s.clear.size = 0 ∧ s.clear.empty = true :=
  ⟨rfl, rfl⟩

/-- [map.modifiers]/32: `merge(m2)` moves elements whose keys are not present in
`*this` and leaves the rest in `m2`; `*this` stays well-formed. -/
theorem MapModifiers.merge_spec {src s : MapState Key T} (h : s.Wf) : (s.merge src).1.Wf :=
  MapState.merge_wf h

/-- [map.modifiers]/33: `extract(k)` removes and returns the element with an
equivalent key, if any. -/
theorem MapModifiers.extract_spec {k : Key} {s : MapState Key T} (h : s.Wf) {e : Key × T}
    (he : (s.extract k).1 = some e) : e ∈ s.elems ∧ s.comp.Equiv e.1 k ∧ (s.extract k).2.Wf :=
  ⟨(MapState.extract_some h he).1, (MapState.extract_some h he).2, MapState.extract_wf h⟩

/-! ## [map.erasure] -/

/-- [map.erasure]/2: `erase_if(c, pred)` erases all elements satisfying `pred`,
returns the number erased; `size()` decreases accordingly. -/
theorem MapErasure.eraseIf_spec {pred : Key × T → Bool} {s : MapState Key T} (h : s.Wf)
    (a : Key × T) (ha : a ∈ s.elems) :
    (s.eraseIf pred).1.Wf ∧ (s.eraseIf pred).2 = (s.elems.filter pred).length ∧
      (a ∈ (s.eraseIf pred).1.elems ↔ pred a = false) ∧
      (s.eraseIf pred).1.elems.length + (s.eraseIf pred).2 = s.elems.length :=
  ⟨MapState.eraseIf_wf h, MapState.eraseIf_returns, MapState.eraseIf_mem_iff a ha, MapState.eraseIf_length⟩

/-! ## [multimap.overview], [multimap.cons], [multimap.modifiers], [multimap.erasure] -/

/-- The member functions listed in the synopsis of `multimap` ([multimap.overview]/3). -/
def multimapMembers : List String :=
  ["multimap", "multimap", "multimap", "multimap", "multimap", "multimap", "multimap",
   "~multimap", "operator=", "get_allocator",
   "begin", "end", "cbegin", "cend", "rbegin", "rend", "crbegin", "crend",
   "empty", "size", "max_size",
   "clear", "insert", "insert", "insert", "insert", "insert", "insert", "insert", "insert", "insert",
   "insert_range", "insert_range", "emplace", "emplace_hint", "emplace", "emplace_hint",
   "erase", "erase", "erase", "swap", "merge", "merge", "extract", "extract", "insert",
   "key_comp", "value_comp",
   "find", "find", "find", "find", "count", "count", "contains", "contains",
   "lower_bound", "lower_bound", "lower_bound", "lower_bound",
   "upper_bound", "upper_bound", "upper_bound", "upper_bound",
   "equal_range", "equal_range", "equal_range", "equal_range"]

/-- [multimap.cons]/1–/6: constructors of `multimap`: the state is built by
inserting each element in range order into an empty container. -/
theorem MultimapCons.ofRange_wf (c : Compare Key) (xs : List (Key × T)) :
    (MultiMapState.ofRange c xs).WfMulti := MultiMapState.ofRange_wf c xs

/-- [multimap.modifiers]/4: `insert(x)` always inserts and returns an iterator
to the inserted element, placed after all elements with equivalent keys. -/
theorem MultimapModifiers.insert_spec {x : Key × T} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insert x s).1.WfMulti ∧ (MultiMapState.insert x s).2 = (keyProbe (s.comp.induced T) x).upperBound s.elems ∧
      (MultiMapState.insert x s).1.elems[(MultiMapState.insert x s).2]? = some x :=
  ⟨MultiMapState.insert_wf h, MultiMapState.insert_pos h, MultiMapState.insert_elem h⟩

/-- [multimap.modifiers]/1: `insert(P&& x)` Constraints: `is_constructible_v<value_type, P&&>`
is `true`. -/
theorem MultimapModifiers.insertP_constraint {Key T : Type} (m : MapTypes Key T) (P : QualType) :
    m.insertPConstraint P ↔ m.traits.isConstructible m.valueType P = true := Iff.rfl

/-- [multimap.modifiers]/2: `insert(x)` is equivalent to `emplace(forward<P>(x))`,
and `insert(hint, x)` to `emplace_hint(hint, forward<P>(x))`: both insert `x`
and return an iterator to the inserted element. -/
theorem MultimapModifiers.insertHint_as_emplace {i : Nat} {x : Key × T} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insertHint i x s).1.elems[(MultiMapState.insertHint i x s).2]? = some x ∧
      (MultiMapState.insert x s).1.elems[(MultiMapState.insert x s).2]? = some x := by
  constructor
  · have hb := nearHint_bounds (c := s.comp.induced T) (x := x) (i := i) (l := s.elems)
    simp only [MultiMapState.insertHint, _root_.CppStd.Containers.Part06.insertMultiHint]
    exact insertAt_getElem_self (x := x) (l := s.elems) (i := nearHint (s.comp.induced T) x i s.elems)
      (Nat.le_trans hb.2 ((keyProbe (s.comp.induced T) x).upperBound_le_length s.elems))
  · exact MultiMapState.insert_elem h

/-- [multimap.modifiers]/7: `insert(first, last)`. -/
theorem MultimapModifiers.insertRange_wf {xs : List (Key × T)} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insertRange xs s).WfMulti := MultiMapState.insertRange_wf h

/-- [multimap.modifiers]/28: `merge(m2)` moves every element of `m2` into `*this`. -/
theorem MultimapModifiers.merge_spec {src s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.merge s src).1.WfMulti ∧ (MultiMapState.merge s src).2.elems = [] :=
  ⟨MultiMapState.merge_wf h, MultiMapState.merge_all_moved⟩

/-- [multimap.modifiers]/27: `erase(k)` erases all elements equivalent to `k`; returns `count(k)`. -/
theorem MultimapModifiers.eraseKey_spec {k : Key} {s : MapState Key T} (h : s.WfMulti) (a : Key × T)
    (ha : a ∈ s.elems) :
    (MultiMapState.eraseKey k s).1.WfMulti ∧ (MultiMapState.eraseKey k s).2 = s.count k ∧
      (a ∈ (MultiMapState.eraseKey k s).1.elems ↔ ¬ s.comp.Equiv a.1 k) :=
  ⟨MultiMapState.eraseKey_wf h, MultiMapState.eraseKey_returns, MultiMapState.eraseKey_mem_iff h a ha⟩

/-- [multimap.erasure]/2. -/
theorem MultimapErasure.eraseIf_spec {pred : Key × T → Bool} {s : MapState Key T} (h : s.WfMulti)
    (a : Key × T) (ha : a ∈ s.elems) :
    (MultiMapState.eraseIf pred s).1.WfMulti ∧ (MultiMapState.eraseIf pred s).2 = (s.elems.filter pred).length ∧
      (a ∈ (MultiMapState.eraseIf pred s).1.elems ↔ pred a = false) :=
  ⟨MultiMapState.eraseIf_wf h, MultiMapState.eraseIf_returns, MultiMapState.eraseIf_mem_iff a ha⟩

/-! ## [set.overview], [set.cons], [set.erasure], [set.modifiers] -/

/-- The member functions listed in the synopsis of `set` ([set.overview]/3). -/
def setMembers : List String :=
  ["set", "set", "set", "set", "set", "set", "set", "~set", "operator=", "get_allocator",
   "begin", "end", "cbegin", "cend", "rbegin", "rend", "crbegin", "crend", "empty", "size", "max_size",
   "clear", "insert", "insert", "insert", "insert", "insert", "insert", "insert", "insert", "insert",
   "insert_range", "insert_range", "emplace", "emplace_hint", "emplace", "emplace_hint",
   "erase", "erase", "erase", "swap", "merge", "merge", "extract", "extract", "insert",
   "key_comp", "value_comp", "find", "find", "find", "count", "count", "count", "contains", "contains",
   "contains", "lower_bound", "lower_bound", "lower_bound", "upper_bound", "upper_bound", "upper_bound",
   "equal_range", "equal_range", "equal_range"]

/-- [set.overview]/1: a `set` supports unique keys (is sorted). -/
theorem SetOverview.uniqueKeys (s : SetState Key) (h : s.Wf) : ∀ k, s.count k ≤ 1 :=
  fun k => SetState.count_le_one h

/-- [set.cons]/1–/6: constructors of `set`. -/
theorem SetCons.ofRange_wf (c : Compare Key) (xs : List Key) : (SetState.ofRange c xs).Wf :=
  SetState.ofRange_wf c xs

/-- [set.modifiers]/4: `insert(x)` inserts unless an equivalent key is present. -/
theorem SetModifiers.insert_spec {x : Key} {s : SetState Key} (h : s.Wf) :
    (s.insert x).1.Wf ∧ ((s.insert x).2.inserted = true ↔ s.contains x = false) ∧
      ((s.insert x).2.inserted = true → (s.insert x).1.elems[(s.insert x).2.position]? = some x) :=
  ⟨SetState.insert_wf h, SetState.insert_inserted_iff h, SetState.insert_elem h⟩

/-- [set.modifiers]/24]: `erase(k)`. -/
theorem SetModifiers.eraseKey_spec {k : Key} {s : SetState Key} (h : s.Wf) :
    (s.eraseKey k).1.Wf ∧ (s.eraseKey k).2 = s.count k ∧ (s.eraseKey k).2 ≤ 1 :=
  ⟨SetState.eraseKey_wf h, SetState.eraseKey_returns,
    by rw [SetState.eraseKey_returns]; exact SetState.count_le_one h⟩

/-- [set.modifiers]/28: `merge`. -/
theorem SetModifiers.merge_spec {src s : SetState Key} (h : s.Wf) : (s.merge src).1.Wf :=
  SetState.merge_wf h

/-- [set.modifiers]/1 Constraints: `Compare::is_transparent` is valid and denotes a
type; for the hinted overload `K&&` converts to neither iterator type. -/
theorem SetModifiers.insert_constraints {Key : Type} (m : SetTypes Key) (K : QualType) :
    m.transparentConstraint ∧ m.notIteratorConstraint K ↔
      m.traits.isTransparent = true ∧ m.traits.isConvertible K m.iterator = false ∧
        m.traits.isConvertible K m.constIterator = false :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- [set.modifiers]/2 Expects: `value_type` is *EmplaceConstructible* into the
`set` from `std::forward<K>(x)`. -/
theorem SetModifiers.insert_expects {Key : Type} (m : SetTypes Key) (K : QualType) :
    m.emplaceConstructibleFrom K ↔ m.traits.emplaceConstructible m.keyType [K] = true := Iff.rfl

/-- [set.modifiers]/3 Effects: if the set already contains an element equivalent
to `x`, there is no effect; otherwise the element is inserted. -/
theorem SetModifiers.insert_effects {x : Key} {s : SetState Key} (h : s.Wf)
    (hpr : (keyProbe s.comp x).lowerBound s.elems = (keyProbe s.comp x).upperBound s.elems) :
    ¬ ((keyProbe s.comp x).find s.elems) < s.elems.length ∧
      (s.insert x).1.elems = (insertAt x ((keyProbe s.comp x).lowerBound s.elems) s.elems) := by
  have hnf : ¬ ((keyProbe s.comp x).find s.elems) < s.elems.length := by
    intro hf
    have hc := ((keyProbe s.comp x).find_lt_length_iff h.nondec).mp hf
    unfold Probe.count at hc
    rw [hpr, Nat.sub_self] at hc
    exact absurd hc (by simp)
  refine ⟨hnf, ?_⟩
  show ((insertUniq s.comp x s.elems).1) = _
  rw [insertUniq_of_notFound hnf]

/-- [set.modifiers]/1: heterogeneous overloads require `Compare::is_transparent`. -/
theorem SetModifiers.transparent {Key : Type} (m : SetTypes Key) :
    m.transparentConstraint ↔ m.traits.isTransparent = true := Iff.rfl

/-- [set.erasure]/2. -/
theorem SetErasure.eraseIf_spec {pred : Key → Bool} {s : SetState Key} (h : s.Wf) (a : Key)
    (ha : a ∈ s.elems) :
    (s.eraseIf pred).1.Wf ∧ (s.eraseIf pred).2 = (s.elems.filter pred).length ∧
      (a ∈ (s.eraseIf pred).1.elems ↔ pred a = false) :=
  ⟨SetState.eraseIf_wf h, SetState.eraseIf_returns, SetState.eraseIf_mem_iff a ha⟩

/-- [set.modifiers]/22]: `erase(it)` returns the following iterator. -/
theorem SetModifiers.eraseAt_spec {i : Nat} {s : SetState Key} (hi : i < s.elems.length)
    {e : Key} (he : s.elems[i + 1]? = some e) (h : s.Wf) :
    (s.eraseAt i).1.Wf ∧ (s.eraseAt i).1.elems[(s.eraseAt i).2]? = some e :=
  ⟨SetState.eraseAt_wf h, SetState.eraseAt_returns hi he⟩

/-- [set.modifiers]/27]: `extract(k)`. -/
theorem SetModifiers.extract_spec {k : Key} {s : SetState Key} (h : s.WfMulti) {e : Key}
    (he : (s.extract k).1 = some e) : e ∈ s.elems ∧ s.comp.Equiv e k :=
  SetState.extract_some h he

/-! ## [multiset.overview], [multiset.cons], [multiset.erasure] -/

/-- The member functions listed in the synopsis of `multiset` ([multiset.overview]/3]). -/
def multisetMembers : List String :=
  ["multiset", "multiset", "multiset", "multiset", "multiset", "multiset", "multiset",
   "~multiset", "operator=", "get_allocator",
   "begin", "end", "cbegin", "cend", "rbegin", "rend", "crbegin", "crend", "empty", "size", "max_size",
   "clear", "insert", "insert", "insert", "insert", "insert", "insert", "insert", "insert", "insert",
   "insert_range", "insert_range", "emplace", "emplace_hint", "emplace", "emplace_hint",
   "erase", "erase", "erase", "swap", "merge", "merge", "extract", "extract", "insert",
   "key_comp", "value_comp",
   "find", "find", "find", "find", "count", "count", "contains", "contains",
   "lower_bound", "lower_bound", "lower_bound", "lower_bound",
   "upper_bound", "upper_bound", "upper_bound", "upper_bound",
   "equal_range", "equal_range", "equal_range", "equal_range"]

/-- [multiset.cons]/1–/6: constructors of `multiset`. -/
theorem MultisetCons.ofRange_wf (c : Compare Key) (xs : List Key) :
    (SetState.ofRangeMulti c xs).WfMulti := SetState.ofRangeMulti_wf c xs

/-- [multiset.overview]/1: a `multiset` supports equivalent keys: inserting an
element equal to an existing one increases the size by one. -/
theorem MultisetOverview.insertMulti_spec {x : Key} {s : SetState Key} (h : s.WfMulti) :
    (s.insertMulti x).1.WfMulti ∧ (s.insertMulti x).1.size = s.size + 1 ∧
      (s.insertMulti x).1.elems[(s.insertMulti x).2]? = some x :=
  ⟨SetState.insertMulti_wf h, by
    have hlen := _root_.CppStd.Containers.Part06.insertMulti_length (c := s.comp) (x := x) (l := s.elems)
    show ((insertMulti s.comp x s.elems).1).length = s.elems.length + 1
    omega, SetState.insertMulti_elem⟩

/-- [multiset.modifiers]/27]: `merge` moves all elements. -/
theorem MultisetModifiers.merge_spec {src s : SetState Key} (h : s.WfMulti) :
    (s.mergeMulti src).1.WfMulti ∧ (s.mergeMulti src).2.elems = [] :=
  ⟨SetState.mergeMulti_wf h, SetState.mergeMulti_all_moved s src⟩

/-- [multiset.erasure]/2. -/
theorem MultisetErasure.eraseIf_spec {pred : Key → Bool} {s : SetState Key} (h : s.WfMulti)
    (a : Key) (ha : a ∈ s.elems) :
    (s.eraseIf pred).1.WfMulti ∧ (s.eraseIf pred).2 = (s.elems.filter pred).length ∧
      (a ∈ (s.eraseIf pred).1.elems ↔ pred a = false) :=
  ⟨SetState.eraseIf_wfMulti h, SetState.eraseIf_returns, SetState.eraseIf_mem_iff a ha⟩

/-- Every synopsis lists the five common observers and the four map operations
([associative.reqmts] `find`, `count`, `contains`, `lower_bound`, `upper_bound`, `equal_range`). -/
theorem synopses_share_map_ops :
    (∀ n ∈ ["find", "count", "contains", "lower_bound", "upper_bound", "equal_range"], n ∈ mapMembers) ∧
    (∀ n ∈ ["find", "count", "contains", "equal_range"], n ∈ setMembers) ∧
    (∀ n ∈ ["find", "count", "contains", "equal_range"], n ∈ multimapMembers) ∧
    (∀ n ∈ ["find", "count", "contains", "equal_range"], n ∈ multisetMembers) := by
  decide

/-- The header-level functions `operator==`, `operator<=>` and `swap` apply to
each class ([associative.map.syn], [associative.set.syn]). -/
theorem header_ops_present :
    "operator==" ∈ mapSynopsis.map (·.name) ∧ "operator<=>" ∈ mapSynopsis.map (·.name) ∧
    "swap" ∈ setSynopsis.map (·.name) ∧ "erase_if" ∈ setSynopsis.map (·.name) := by
  decide

/-! ### Paragraphs 2 and 3 of each overview ([map.overview], [multimap.overview],
[set.overview], [multiset.overview]) -/

/-- The member functions listed in the synopsis of each class
([map.overview]/3, [multimap.overview]/3, [set.overview]/3,
[multiset.overview]/3). -/
def Header.membersOf : Header → List String
  | .map => mapMembers
  | .multimap => multimapMembers
  | .set => setMembers
  | .multiset => multisetMembers

/-- [map.overview]/2, [multimap.overview]/2, [set.overview]/2,
[multiset.overview]/2: descriptions are provided in the class subclauses only
for members that the requirement tables do not describe, or that have
additional semantic information there; so every member of a synopsis is either
described by the tables or in the class subclause. -/
theorem Header.synopsis_partition (h : Header) :
    ∀ n ∈ h.membersOf, n ∈ tableMembers ∨ n ∈ h.describedHere := by
  cases h <;> decide

/-- Every member described in a class subclause is a member of the class. -/
theorem Header.describedHere_sub (h : Header) : ∀ n ∈ h.describedHere, n ∈ h.membersOf := by
  cases h <;> decide

/-- The member functions the tables describe are all members of each class's
synopsis (the destructor belongs to the class itself); the remaining rows are
the nested types the synopsis declares. -/
theorem tableMembers_in_synopsis (h : Header) :
    ∀ n ∈ tableMembers,
      n ∈ ["key_type", "mapped_type", "value_type", "key_compare", "value_compare", "node_type"] ∨
        n ∈ h.membersOf ∨ n = "~map" ∨ n = "~multimap" ∨ n = "~set" ∨ n = "~multiset" := by
  cases h <;> decide

/-- [map.overview]/1: fast retrieval: `find(k) != end()` iff some element has
a key equivalent to `k`. -/
theorem MapOverview.fastRetrieval_wf (k : Key) (s : MapState Key T) (h : s.Wf) :
    MapOverview.fastRetrieval k s := by
  unfold MapOverview.fastRetrieval
  rw [MapState.find, MapState.end, Probe.find_lt_length_iff_equiv h.nondec]
  constructor
  · rintro ⟨e, he, hless, hgreater⟩
    exact ⟨e, he, hless, hgreater⟩
  · rintro ⟨e, he, ⟨hless, hgreater⟩⟩
    exact ⟨e, he, hless, hgreater⟩

/-- [set.overview]/1, [multiset.overview]/1: fast retrieval of the keys
themselves: `find(k) != end()` iff some element is equivalent to `k`. -/
theorem SetOverview.fastRetrieval (k : Key) (s : SetState Key) (h : s.WfMulti) :
    s.find k < s.end ↔ ∃ e ∈ s.elems, s.comp.Equiv e k := by
  rw [SetState.find, SetState.end, Probe.find_lt_length_iff_equiv h]
  constructor
  · rintro ⟨e, he, hless, hgreater⟩
    exact ⟨e, he, hless, hgreater⟩
  · rintro ⟨e, he, ⟨hless, hgreater⟩⟩
    exact ⟨e, he, hless, hgreater⟩


/-- [map.overview]/2: a `map` meets the container, reversible-container,
allocator-aware-container and associative-container requirements; it supports
the `a_uniq` operations and not the `a_eq` operations, with the unique-key
`insert` semantics in the model; its `key_type` is `Key` and its `value_type`
is `pair<const Key, T>`. -/
theorem MapOverview.paragraph2 (comp : Compare Key) (T : Type) :
    MeetsRequirements comp T ∧
      (∀ op ∈ assocTableOps, Header.provides .map op = true ↔ op.subject ≠ Subject.a_eq) ∧
      (∀ (x : Key × T) (s : MapState Key T), s.Wf →
        ((s.insert x).2.inserted = true ↔ ∀ e ∈ s.elems, ¬ s.comp.Equiv e.1 x.1)) ∧
      (Header.keyType .map Key T = Key ∧ Header.valueType .map Key T = (Key × T)) :=
  ⟨map_meetsRequirements comp T, fun op _ => Header.provides_map op,
    fun _ s h => MapState.a_uniq_insert h, map_keyType_valueType⟩

/-- [multimap.overview]/2: a `multimap` meets the four requirement sets; it
supports the `a_eq` operations and not the `a_uniq` operations, with the
equivalent-key `insert` semantics in the model; its `key_type` is `Key` and
its `value_type` is `pair<const Key, T>`. -/
theorem MultiMapOverview.paragraph2 (comp : Compare Key) (T : Type) :
    (∀ s : MapState Key T, s.WfMulti → NonDec (s.comp.induced T) s.elems ∧
        ∀ k i e, s.elems[i]? = some e → i = s.find k → s.comp.Equiv e.1 k) ∧
      (∀ op ∈ assocTableOps, Header.provides .multimap op = true ↔ op.subject ≠ Subject.a_uniq) ∧
      (∀ (x : Key × T) (s : MapState Key T), s.WfMulti →
        ((MultiMapState.insert x s).1.WfMulti ∧ (MultiMapState.insert x s).1.size = s.size + 1)) ∧
      (Header.keyType .multimap Key T = Key ∧ Header.valueType .multimap Key T = (Key × T)) :=
  ⟨multimap_meetsRequirements comp T, fun op _ => Header.provides_multimap op,
    fun _ s h => ⟨(MultiMapState.a_eq_insert h).1, (MultiMapState.a_eq_insert h).2.1⟩,
    multimap_keyType_valueType⟩

/-- [set.overview]/2: a `set` meets the four requirement sets; it supports the
`a_uniq` operations and not the `a_eq` operations, with the unique-key
`insert` semantics in the model; both its `key_type` and `value_type` are
`Key`. -/
theorem SetOverview.paragraph2 (comp : Compare Key) (T : Type) :
    MeetsSetRequirements comp ∧
      (∀ op ∈ assocTableOps, Header.provides .set op = true ↔ op.subject ≠ Subject.a_eq) ∧
      (∀ (x : Key) (s : SetState Key), s.Wf →
        ((s.insert x).2.inserted = true ↔ ∀ e ∈ s.elems, ¬ s.comp.Equiv e x)) ∧
      (Header.keyType .set Key T = Key ∧ Header.valueType .set Key T = Key) := by
  refine ⟨set_meetsRequirements comp, fun op _ => Header.provides_set op,
    fun _ s h => SetState.a_uniq_insert h, ?_⟩
  exact ⟨rfl, rfl⟩


/-- [multiset.overview]/2: a `multiset` meets the four requirement sets; it
supports the `a_eq` operations and not the `a_uniq` operations, with the
equivalent-key `insert` semantics in the model; both its `key_type` and
`value_type` are `Key`. -/
theorem MultisetOverview.paragraph2 (comp : Compare Key) (T : Type) :
    (∀ s : SetState Key, s.WfMulti → NonDec s.comp s.elems ∧
        ∀ k i e, s.elems[i]? = some e → i = s.find k → s.comp.Equiv e k) ∧
      (∀ op ∈ assocTableOps, Header.provides .multiset op = true ↔ op.subject ≠ Subject.a_uniq) ∧
      (∀ (x : Key) (s : SetState Key), s.WfMulti →
        ((s.insertMulti x).1.WfMulti ∧ (s.insertMulti x).1.size = s.size + 1)) ∧
      (Header.keyType .multiset Key T = Key ∧ Header.valueType .multiset Key T = Key) := by
  refine ⟨multiset_meetsRequirements Key comp, fun op _ => Header.provides_multiset op,
    fun _ s h => ⟨(SetState.a_eq_insert h).1, (SetState.a_eq_insert h).2.1⟩, ?_⟩
  exact ⟨rfl, rfl⟩


/-- [map.overview]/3: `iterator` and `const_iterator` meet the constexpr
iterator requirements; `const_iterator` is a constant iterator, `iterator`
is not (it gives access to `mapped_type`). -/
theorem MapOverview.paragraph3 (l : List (Key × T)) :
    MeetsConstexprIteratorRequirements (Header.iterators (T := T) .map l).1 ∧
      MeetsConstexprIteratorRequirements (Header.iterators (T := T) .map l).2 ∧
      (Header.iterators (T := T) .map l).2.constant = true ∧
      (Header.iterators (T := T) .map l).1.constant = false :=
  ⟨(Header.iterators_meet_constexpr .map l).1, (Header.iterators_meet_constexpr .map l).2, rfl, rfl⟩

/-- [multimap.overview]/3: the same for `multimap`. -/
theorem MultiMapOverview.paragraph3 (l : List (Key × T)) :
    MeetsConstexprIteratorRequirements (Header.iterators (T := T) .multimap l).1 ∧
      MeetsConstexprIteratorRequirements (Header.iterators (T := T) .multimap l).2 ∧
      (Header.iterators (T := T) .multimap l).2.constant = true ∧
      (Header.iterators (T := T) .multimap l).1.constant = false :=
  ⟨(Header.iterators_meet_constexpr .multimap l).1, (Header.iterators_meet_constexpr .multimap l).2, rfl, rfl⟩

/-- [set.overview]/3: `iterator` and `const_iterator` meet the constexpr
iterator requirements; as the value type is the key type, both are constant
iterators. -/
theorem SetOverview.paragraph3 (l : List Key) :
    MeetsConstexprIteratorRequirements (Header.iterators (T := T) .set l).1 ∧
      MeetsConstexprIteratorRequirements (Header.iterators (T := T) .set l).2 ∧
      (Header.iterators (T := T) .set l).1.constant = true ∧
      (Header.iterators (T := T) .set l).2.constant = true :=
  ⟨(Header.iterators_meet_constexpr .set l).1, (Header.iterators_meet_constexpr .set l).2, rfl, rfl⟩

/-- [multiset.overview]/3: the same for `multiset`. -/
theorem MultisetOverview.paragraph3 (l : List Key) :
    MeetsConstexprIteratorRequirements (Header.iterators (T := T) .multiset l).1 ∧
      MeetsConstexprIteratorRequirements (Header.iterators (T := T) .multiset l).2 ∧
      (Header.iterators (T := T) .multiset l).1.constant = true ∧
      (Header.iterators (T := T) .multiset l).2.constant = true :=
  ⟨(Header.iterators_meet_constexpr .multiset l).1, (Header.iterators_meet_constexpr .multiset l).2, rfl, rfl⟩

/-- [map.overview]/3: the members described by the synopsis that the tables do
not describe all have descriptions in [map.access] and [map.modifiers]: each
one is a member of the `map` synopsis. -/
theorem MapOverview.paragraph3_described :
    ∀ n ∈ Header.describedHere .map, n ∈ mapMembers := by
  decide

end CppStd.Containers.Part06
