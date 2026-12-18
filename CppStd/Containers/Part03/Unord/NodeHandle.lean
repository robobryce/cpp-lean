import CppStd.Containers.Part03.Unord.Merge

/-!
# Node-handle insertion: the state of the node handle ([unord.req.general])

The rows `a_uniq.insert(nh)`, `a_eq.insert(nh)` and `a.insert(q, nh)` of the
requirements table do not only change the container: they also change the
node handle `nh`. The draft's Ensures are:

- `a_uniq.insert(nh)`: if `nh` is empty, `inserted` is `false`, `position` is
  `end()` and `node` is empty; if the insertion took place, `inserted` is
  `true`, `position` points to the inserted element and `node` is empty; if
  the insertion failed, `inserted` is `false`, `node` has the previous value
  of `nh` and `position` points to an element with key equivalent to
  `nh.key()`.
- `a_eq.insert(nh)`: `nh` is empty afterwards.
- `a.insert(q, nh)`: `nh` is empty if insertion succeeds, unchanged if it
  fails.

This file models each whole operation as a result on the container *and* the
handle (`NodeInsertResult`) with its specification (`*Post` predicates), and
proves that the model operations of `Merge.lean` / `Ops.lean` satisfy them.
The Expects `nh.is_empty() || a.get_allocator() == nh.get_allocator()` is
modelled by `NodeHandle.compatible`.
-/

namespace CppStd.Containers.Part03

namespace UState

/-! ### Where the iterator returned by an insertion points -/

/-- `rehashTo` keeps the elements, hence the valid identities. -/
theorem rehashTo_ids (s : UState A K V) (B : Nat) : (s.rehashTo B).ids = s.ids := rfl

/-- The identity of every element of a state is among its identities. -/
theorem id_mem_ids {s : UState A K V} {e : Elem V} (he : e ∈ s.elems) : e.id ∈ s.ids :=
  (List.mem_map_of_mem he : e.id ∈ s.elems.map Elem.id)

/-- If `id` is fresh in `s`, no element of `s` carries it. -/
theorem not_mem_elems_of_fresh {s : UState A K V} {id : Nat} (hf : id ∉ s.ids) {e : Elem V}
    (he : e ∈ s.elems) : e.id ≠ id := fun h => hf (h ▸ id_mem_ids he)

/-- `it` points to an element of `s` whose key is equivalent to `k`. -/
def IterPointsToKey (s : UState A K V) (it : Iter) (k : K) : Prop :=
  ∃ e ∈ s.elems, it = some e.id ∧ s.eq (s.key e) k = true

/-- The insertion of the element `e` owned by a node handle into `a` took
place: afterwards the owned value is in the container under an identity that
was fresh in `a` (the element is a new member of `a`). -/
def InsertionOf (s s' : UState A K V) (e : Elem V) : Prop :=
  ∃ id, id ∉ s.ids ∧ ⟨id, e.value⟩ ∈ s'.elems

/-- `it` points, in `s'`, to the element inserted from the node handle: a
fresh identity carrying the owned value. -/
def IterPointsToInserted (s s' : UState A K V) (it : Iter) (e : Elem V) : Prop :=
  ∃ id, it = some id ∧ id ∉ s.ids ∧ ⟨id, e.value⟩ ∈ s'.elems

/-- If an iterator points to an inserted element, the insertion took place. -/
theorem InsertionOf_of_points {s s' : UState A K V} {it : Iter} {e : Elem V}
    (h : IterPointsToInserted s s' it e) : InsertionOf s s' e := by
  obtain ⟨id, _, hf, he⟩ := h
  exact ⟨id, hf, he⟩

/-- If every element of `s'` was already in `s`, no insertion took place. -/
theorem not_insertionOf_of_subset {s s' : UState A K V} (hsub : ∀ e ∈ s'.elems, e ∈ s.elems)
    (e : Elem V) : ¬ InsertionOf s s' e := by
  rintro ⟨id, hf, he⟩
  exact not_mem_elems_of_fresh hf (hsub _ he) rfl

/-- If the state is unchanged no insertion took place. -/
theorem not_insertionOf_of_eq {s s' : UState A K V} (h : s' = s) (e : Elem V) : ¬ InsertionOf s s' e :=
  not_insertionOf_of_subset (by rw [h]; exact fun _ he => he) e

/-- The element an iterator points to has the key the iterator points to. -/
theorem key_of_pointsToInserted {s s' : UState A K V} (hk : s'.keyOf = s.keyOf) {it : Iter}
    {e : Elem V} (h : IterPointsToInserted s s' it e) : IterPointsToKey s' it (s.keyOf e.value) := by
  obtain ⟨id, hit, _, he⟩ := h
  have hpos : it = some (⟨id, e.value⟩ : Elem V).id := hit
  have hkey : s'.eq (s'.keyOf e.value) (s.keyOf e.value) = true := by
    rw [hk]
    exact s'.hp.refl _
  exact ⟨⟨id, e.value⟩, he, hpos, hkey⟩

/-- A member of a permuted list. -/
theorem mem_of_perm {α : Type u} (a : α) {l l' : List α} (h : List.Perm l (a :: l')) : a ∈ l :=
  (List.Perm.mem_iff h).mpr (List.mem_cons_self (a := a))

/-- The iterator returned by `a_eq.insert(t)` / `a_eq.emplace(args)` points to
the inserted element: a fresh identity carrying the value. -/
theorem insertEquiv_points (s : UState A K V) (v : V) (h : s.WF) :
    ∃ id, (s.insertEquiv v).iter = some id ∧ id ∉ s.ids ∧ ⟨id, v⟩ ∈ (s.insertEquiv v).state.elems := by
  have hfresh (s' : UState A K V) (hs' : s'.ids = s.ids) (hn : s'.nextId = s.nextId) :
      s'.nextId ∉ s.ids := by
    intro hmem
    have hlt := h.ids_lt_next _ hmem
    rw [hn] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  have hids : (s.rehashTo s.growBuckets).ids = s.ids := rehashTo_ids s _
  have hnext : (s.rehashTo s.growBuckets).nextId = s.nextId := rfl
  simp only [insertEquiv]
  split
  · -- no rehash is needed
    split
    · exact ⟨s.nextId, rfl, hfresh _ rfl rfl, mem_of_perm _ (elems_appendToGroup s _ _ ‹_›)⟩
    · exact ⟨s.nextId, rfl, hfresh _ rfl rfl, mem_of_perm _ (elems_addGroup s _ _)⟩
  · -- rehash first
    rename_i hfits
    split
    · exact ⟨s.nextId, rfl, hfresh _ hids hnext,
        mem_of_perm _ (elems_appendToGroup (s.rehashTo s.growBuckets) _ _ ‹_›)⟩
    · exact ⟨s.nextId, rfl, hfresh _ hids hnext,
        mem_of_perm _ (elems_addGroup (s.rehashTo s.growBuckets) _ _)⟩

/-- `a_uniq.insert(t)` keeps the key-extraction function. -/
theorem insertUnique_keyOf (s : UState A K V) (v : V) : (s.insertUnique v).state.keyOf = s.keyOf := by
  simp only [insertUnique]
  split
  · rfl
  · exact insertEquiv_keyOf s v

/-- If the key of `v` is present, `a_uniq.insert(t)` fails: the state is
unchanged and the returned iterator is `find(k)`, which points to an element
with an equivalent key. -/
theorem insertUnique_fail_points (s : UState A K V) (h : s.WF) (v : V) {id : Nat}
    (hf : s.find (s.keyOf v) = some id) :
    s.insertUnique v = ⟨s, false, some id, false⟩ ∧ IterPointsToKey s (some id) (s.keyOf v) := by
  have hval : s.insertUnique v = ⟨s, false, some id, false⟩ := by simp only [insertUnique, hf]
  obtain ⟨e, he, hid, hk⟩ := find_some h hf
  refine ⟨hval, e, he, ?_, hk⟩
  rw [hid]

/-- If the key of `v` is absent, `a_uniq.insert(t)` is `a_eq.insert(t)` and
its iterator points to the inserted element. -/
theorem insertUnique_insert_points (s : UState A K V) (h : s.WF) (v : V)
    (hf : s.find (s.keyOf v) = none) :
    ∃ id, (s.insertUnique v).iter = some id ∧ id ∉ s.ids ∧ ⟨id, v⟩ ∈ (s.insertUnique v).state.elems := by
  simp only [insertUnique, hf]
  exact insertEquiv_points s v h

/-! ### The results of node-handle insertion -/

/-- The result of a node-handle insertion: the container, the returned
iterator (`position` of `insert_return_type`, or the returned iterator), the
`inserted` flag and the node handle after the operation. -/
structure NodeInsertResult (A K V : Type u) where
  /-- The container after the operation. -/
  state : UState A K V
  /-- The iterator returned (`position`). -/
  position : Iter
  /-- `inserted`. -/
  inserted : Bool
  /-- The node handle `nh` after the operation (`node`). -/
  node : Node V

/-- `a_uniq.insert(nh)` ([unord.req.general]): an empty handle does nothing;
otherwise the owned element is inserted if its key is absent, and the handle
becomes empty exactly when the insertion took place. -/
def insertHandleUniq (s : UState A K V) (nh : Node V) : NodeInsertResult A K V :=
  match nh with
  | none => ⟨s, none, false, none⟩
  | some e =>
    let r := s.insertUnique e.value
    ⟨r.state, r.iter, r.inserted, if r.inserted then none else some e⟩

/-- `a_eq.insert(nh)` ([unord.req.general]): an empty handle does nothing and
`end()` is returned; otherwise the owned element is inserted, the returned
iterator points to it and the handle becomes empty. -/
def insertHandleEq (s : UState A K V) (nh : Node V) : NodeInsertResult A K V :=
  match nh with
  | none => ⟨s, none, false, none⟩
  | some e =>
    let r := s.insertEquiv e.value
    ⟨r.state, r.iter, true, none⟩

/-- `a.insert(q, nh)` ([unord.req.general]): the hint `q` only matters for
the complexity; the effect is that of `insert(nh)` for the kind of container. -/
def insertHandleHint (s : UState A K V) (unique : Bool) (_q : Iter) (nh : Node V) :
    NodeInsertResult A K V :=
  if unique then s.insertHandleUniq nh else s.insertHandleEq nh

/-- [unord.req.general] `a_uniq.insert(nh)`, Ensures: if `nh` is empty,
`inserted` is `false`, `position` is `end()` and `node` is empty. Otherwise,
if the insertion took place, `inserted` is `true`, `position` points to the
inserted element and `node` is empty; if the insertion failed, `inserted` is
`false`, `node` has the previous value of `nh` and `position` points to an
element with a key equivalent to `nh.key()`. -/
def InsertHandleUniqPost (s s' : UState A K V) (nh : Node V) (r : NodeInsertResult A K V) : Prop :=
  (Node.isEmpty nh → r.inserted = false ∧ r.position = none ∧ Node.isEmpty r.node ∧ s' = s) ∧
    ∀ e, nh = some e →
      ((InsertionOf s s' e → r.inserted = true ∧ IterPointsToInserted s s' r.position e ∧
          Node.isEmpty r.node) ∧
       (¬ InsertionOf s s' e → r.inserted = false ∧ r.node = nh ∧
          IterPointsToKey s' r.position (s.keyOf e.value)))

/-- [unord.req.general] `a_eq.insert(nh)`: if `nh` is empty, has no effect and
returns `a_eq.end()`; otherwise inserts the element owned by `nh`, returns an
iterator pointing to the newly inserted element, and `nh` is empty
afterwards. -/
def InsertHandleEqPost (s s' : UState A K V) (nh : Node V) (r : NodeInsertResult A K V) : Prop :=
  (Node.isEmpty nh → s' = s ∧ r.position = none ∧ Node.isEmpty r.node) ∧
    ∀ e, nh = some e → r.inserted = true ∧ IterPointsToInserted s s' r.position e ∧ Node.isEmpty r.node

/-- [unord.req.general] `a.insert(q, nh)`: if `nh` is empty, has no effect and
returns `a.end()`; otherwise returns an iterator pointing to the element with
key equivalent to `nh.key()`; `nh` is empty if insertion succeeds, unchanged
if insertion fails. -/
def InsertHandleHintPost (s s' : UState A K V) (nh : Node V) (r : NodeInsertResult A K V) : Prop :=
  (Node.isEmpty nh → s' = s ∧ r.position = none) ∧
    ∀ e, nh = some e →
      IterPointsToKey s' r.position (s.keyOf e.value) ∧
        r.node = (if r.inserted then Node.empty else nh)

theorem some_ne_isEmpty (e : Elem V) : Node.isEmpty (some e : Node V) = false := rfl

/-- If the key of `v` is absent, `a_uniq.insert(t)` is `a_eq.insert(t)`. -/
theorem insertUnique_none_eq (s : UState A K V) (v : V) (hf : s.find (s.keyOf v) = none) :
    s.insertUnique v = s.insertEquiv v := by
  simp only [insertUnique, hf]

/-- `a_eq.insert(t)` always inserts. -/
theorem insertEquiv_inserted (s : UState A K V) (v : V) : (s.insertEquiv v).inserted = true := by
  simp only [insertEquiv]
  split
  · split
    · rfl
    · rfl
  · split
    · rfl
    · rfl

/-- `a_uniq.insert(nh)` satisfies its Ensures. -/
theorem insertHandleUniq_spec (s : UState A K V) (h : s.WF) (nh : Node V) :
    InsertHandleUniqPost s (s.insertHandleUniq nh).state nh (s.insertHandleUniq nh) := by
  cases nh with
  | none => exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e he => nomatch he⟩
  | some e =>
    have heq : s.insertHandleUniq (some e) =
        ⟨(s.insertUnique e.value).state, (s.insertUnique e.value).iter, (s.insertUnique e.value).inserted,
          if (s.insertUnique e.value).inserted then none else some e⟩ := rfl
    rw [heq]
    refine ⟨fun hb => absurd hb (by rw [some_ne_isEmpty]; simp), ?_⟩
    intro e' he'
    have he' := Option.some.inj he'
    subst he'
    cases hf : s.find (s.keyOf e.value) with
    | some id =>
      obtain ⟨hval, hpt⟩ := insertUnique_fail_points s h e.value hf
      rw [hval]
      exact ⟨fun hins => absurd hins (not_insertionOf_of_eq rfl e), fun _ => ⟨rfl, rfl, hpt⟩⟩
    | none =>
      rw [insertUnique_none_eq _ _ hf, insertEquiv_inserted]
      obtain ⟨id, hit, hfresh, hmem⟩ := insertEquiv_points s e.value h
      rw [hit]
      have hins : InsertionOf s (s.insertEquiv e.value).state e := ⟨id, hfresh, hmem⟩
      exact ⟨fun _ => ⟨rfl, ⟨id, rfl, hfresh, hmem⟩, rfl⟩, fun hno => absurd hins hno⟩

/-- `a_eq.insert(nh)` satisfies its Ensures: the handle is empty afterwards. -/
theorem insertHandleEq_spec (s : UState A K V) (h : s.WF) (nh : Node V) :
    InsertHandleEqPost s (s.insertHandleEq nh).state nh (s.insertHandleEq nh) := by
  cases nh with
  | none => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun e he => nomatch he⟩
  | some e =>
    have heq : s.insertHandleEq (some e) =
        ⟨(s.insertEquiv e.value).state, (s.insertEquiv e.value).iter, true, none⟩ := rfl
    rw [heq]
    refine ⟨fun hb => absurd hb (by rw [some_ne_isEmpty]; simp), ?_⟩
    intro e' he'
    have he' := Option.some.inj he'
    subst he'
    obtain ⟨id, hit, hfresh, hmem⟩ := insertEquiv_points s e.value h
    rw [hit]
    exact ⟨rfl, ⟨id, rfl, hfresh, hmem⟩, rfl⟩

/-- `a_uniq.insert(nh)` keeps the key-extraction function. -/
theorem insertHandleUniq_keyOf (s : UState A K V) (e : Elem V) :
    (s.insertHandleUniq (some e)).state.keyOf = s.keyOf := insertUnique_keyOf s e.value

/-- `a.insert(q, nh)` satisfies its Ensures; in particular the handle is empty
exactly when the insertion succeeded. -/
theorem insertHandleHint_spec (s : UState A K V) (h : s.WF) (unique : Bool) (q : Iter)
    (nh : Node V) :
    InsertHandleHintPost s (s.insertHandleHint unique q nh).state nh
      (s.insertHandleHint unique q nh) := by
  cases hu : unique
  · -- containers with equivalent keys: `a_eq.insert(nh)`
    rw [insertHandleHint]
    show InsertHandleHintPost s (s.insertHandleEq nh).state nh (s.insertHandleEq nh)
    obtain ⟨h1, h2⟩ := insertHandleEq_spec s h nh
    refine ⟨fun hb => ⟨(h1 hb).1, (h1 hb).2.1⟩, ?_⟩
    intro e he
    subst he
    obtain ⟨hins, hpt, _⟩ := h2 e rfl
    exact ⟨key_of_pointsToInserted (insertEquiv_keyOf s e.value) hpt, by rw [hins]; rfl⟩
  · -- containers with unique keys: `a_uniq.insert(nh)`
    rw [insertHandleHint]
    show InsertHandleHintPost s (s.insertHandleUniq nh).state nh (s.insertHandleUniq nh)
    obtain ⟨h1, h2⟩ := insertHandleUniq_spec s h nh
    refine ⟨fun hb => ⟨(h1 hb).2.2.2, (h1 hb).2.1⟩, ?_⟩
    intro e he
    subst he
    obtain ⟨hok, hfail⟩ := h2 e rfl
    by_cases hins : InsertionOf s (s.insertHandleUniq (some e)).state e
    · obtain ⟨hins1, hpt, hnode⟩ := hok hins
      rw [hins1]
      exact ⟨key_of_pointsToInserted (insertHandleUniq_keyOf s e) hpt, Option.isNone_iff_eq_none.mp hnode⟩
    · obtain ⟨hins1, hnode, hpt⟩ := hfail hins
      exact ⟨hpt, by rw [hins1, hnode]; rfl⟩

/-! ### The allocator precondition -/

/-- A `node_type` object together with its allocator (`nh.get_allocator()`). -/
structure NodeHandle (A V : Type u) where
  /-- The owned element, if any. -/
  elem : Node V
  /-- The allocator the node was created with. -/
  alloc : A

/-- [unord.req.general] Expects of `a_uniq.insert(nh)`, `a_eq.insert(nh)` and
`a.insert(q, nh)`: `nh` is empty or `a.get_allocator() == nh.get_allocator()`
is `true`. -/
def NodeHandle.compatible (a : UState A K V) (nh : NodeHandle A V) : Prop :=
  nh.elem.isEmpty ∨ nh.alloc = a.alloc

/-- A node handle owning no element is compatible with every container. -/
theorem NodeHandle.compatible_of_empty {a : UState A K V} {nh : NodeHandle A V}
    (hb : nh.elem.isEmpty) : nh.compatible a := Or.inl hb

/-- The node handle returned by `a.extract(k)`, with the allocator of `a`. -/
def extractHandle (s : UState A K V) (k : K) : UState A K V × NodeHandle A V :=
  ((s.extractKey k).1, ⟨(s.extractKey k).2, s.alloc⟩)

/-- A node handle obtained from `a` by `a.extract(k)` is compatible with `a`. -/
theorem extractHandle_compatible (s : UState A K V) (k : K) :
    (s.extractHandle k).2.compatible s := by
  unfold extractHandle
  cases hs : s.extractKey k with
  | mk _ nh =>
    cases nh with
    | none => exact Or.inl rfl
    | some e => exact Or.inr rfl

/-- `a.insert(q, nh)` with a handle: the allocator plays no role for the effect. -/
def insertHandleAlloc (s : UState A K V) (unique : Bool) (q : Iter) (nh : NodeHandle A V) :
    NodeInsertResult A K V := s.insertHandleHint unique q nh.elem

/-- An empty node handle has no effect and leaves the handle empty. -/
theorem insertHandleHint_empty (s : UState A K V) (unique : Bool) (q : Iter) :
    s.insertHandleHint unique q (none : Node V) = ⟨s, none, false, none⟩ := by
  cases unique <;> rfl

/-- The node-handle insertion with a handle satisfies the Ensures of
`a.insert(q, nh)`. -/
theorem insertHandleAlloc_spec (s : UState A K V) (h : s.WF) (unique : Bool) (q : Iter)
    (nh : NodeHandle A V) :
    InsertHandleHintPost s (s.insertHandleAlloc unique q nh).state nh.elem
      (s.insertHandleAlloc unique q nh) := insertHandleHint_spec s h unique q nh.elem

/-- The handle returned in `node` by `a_uniq.insert(nh)`, or `nh` itself when
the insertion failed, is compatible with the container the handle came from
(it is empty, or carries the same allocator as before). -/
theorem insertHandleAlloc_node_compatible (s : UState A K V) (h : s.WF) (unique : Bool) (q : Iter)
    (nh : NodeHandle A V) (hc : nh.compatible s) :
    (⟨(s.insertHandleAlloc unique q nh).node, nh.alloc⟩ : NodeHandle A V).compatible s := by
  simp only [insertHandleAlloc]
  obtain ⟨_, h2⟩ := insertHandleHint_spec s h unique q nh.elem
  cases hn : nh.elem with
  | none => rw [insertHandleHint_empty]; exact Or.inl rfl
  | some e =>
    obtain ⟨_, hnode⟩ := h2 e hn
    rw [hn] at hnode
    rw [hnode]
    by_cases hins : (s.insertHandleHint unique q (some e)).inserted = true
    · rw [hins]; exact Or.inl rfl
    · rw [Bool.eq_false_of_ne_true hins]
      exact Or.inr (hc.resolve_left (by rw [hn]; exact fun hb => absurd hb (by rw [some_ne_isEmpty]; simp)))

end UState

end CppStd.Containers.Part03
