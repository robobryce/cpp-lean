import CppStd.Containers.Part03.Unord.Except

/-!
# Further operations of the unordered associative container requirements
([unord.req.general])

Node-handle insertion (`a_uniq.insert(nh)`, `a_eq.insert(nh)`, `a.insert(q, nh)`),
hint-based insertion (`a.emplace_hint(p, args)`, `a.insert(p, t)`), `a.merge(a2)`,
`max_bucket_count()`, the local iterators `b.begin(n)`, `b.end(n)`, `b.cbegin(n)`,
`b.cend(n)` and the whole-container range `b.begin()`, `b.end()`, `b.cbegin()`,
`b.cend()`.
-/

namespace CppStd.Containers.Part03

namespace UState

/-! ### Node-handle insertion -/

/-- `a_uniq.insert(nh)` / `a_eq.insert(nh)`: an empty node handle does nothing;
otherwise the owned element is inserted like `insert(nh.value)` (only when
its key is absent for unique-key containers). Returns the new state together
with the underlying insertion result (state, iterator, inserted flag). -/
def insertNode (s : UState A K V) (unique : Bool) (nh : Node V) : UState A K V × InsertResult A K V :=
  match nh with
  | none => (s, ⟨s, false, none, false⟩)
  | some e =>
      ((if unique then s.insertUnique e.value else s.insertEquiv e.value).state,
        if unique then s.insertUnique e.value else s.insertEquiv e.value)

/-- `a.insert(q, nh)`: the hint is ignored for the effect (it only matters for
complexity). -/
def insertNodeHint (s : UState A K V) (unique : Bool) (_q : Iter) (nh : Node V) :
    UState A K V × InsertResult A K V :=
  s.insertNode unique nh

/-- An empty node handle has no effect. -/
theorem insertNode_empty (s : UState A K V) (unique : Bool) :
    s.insertNode unique Node.empty = (s, ⟨s, false, none, false⟩) := rfl

/-- `a.insert(nh)` with a non-empty node inserts the owned element. -/
theorem insertNode_spec (s : UState A K V) (unique : Bool) (e : Elem V)
    (hins : (s.insertNode unique (some e)).2.inserted = true) :
    ∃ id, List.Perm (s.insertNode unique (some e)).1.elems (⟨id, e.value⟩ :: s.elems) := by
  cases hu : unique
  · rw [insertNode] at hins ⊢
    simp only [reduceIte]
    exact elems_insertEquiv s e.value
  · rw [insertNode] at hins ⊢
    simp only [reduceIte, insertUnique] at hins ⊢
    cases hf : s.find (s.keyOf e.value) with
    | some id => rw [hf, hu] at hins; simp at hins
    | none => exact elems_insertEquiv s e.value

/-- `a.insert(q, nh)` has the same effect as `a.insert(nh)`. -/
theorem insertNodeHint_eq (s : UState A K V) (unique : Bool) (q : Iter) (nh : Node V) :
    s.insertNodeHint unique q nh = s.insertNode unique nh := rfl

/-! ### Hint-based insertion -/

/-- `a.emplace_hint(p, args)` / `a.insert(p, t)`: the hint `p` does not change
the effect, only the complexity (see [unord.req.general]/4). -/
def insertHint (s : UState A K V) (unique : Bool) (_p : Iter) (v : V) : InsertResult A K V :=
  if unique then s.insertUnique v else s.insertEquiv v

/-- `a.insert(p, t)` has the effect of `a.insert(t)`. -/
theorem insertHint_eq (s : UState A K V) (unique : Bool) (p : Iter) (v : V) :
    s.insertHint unique p v = if unique then s.insertUnique v else s.insertEquiv v := rfl

/-- The elements after `a.insert(p, t)` are those of `a` plus the inserted
element, or unchanged when no insertion happens (unique keys). -/
theorem insertHint_spec (s : UState A K V) (unique : Bool) (p : Iter) (v : V) :
    (∃ id : Nat, List.Perm (s.insertHint unique p v).state.elems (⟨id, v⟩ :: s.elems)) ∨
      (s.insertHint unique p v).state.elems = s.elems := by
  rw [insertHint_eq]
  split
  · simp only [insertUnique]
    split
    · exact Or.inr rfl
    · exact Or.inl (elems_insertEquiv s v)
  · exact Or.inl (elems_insertEquiv s v)

/-- Insertions through a hint keep the references to the existing elements
valid ([unord.req.general]/7). -/
theorem insertHint_keepsReferences (s : UState A K V) (unique : Bool) (p : Iter) (v : V) :
    InsertKeepsReferences s (s.insertHint unique p v).state := by
  intro e he
  rcases insertHint_spec s unique p v with ⟨id, hE⟩ | hE
  · exact (List.Perm.mem_iff hE).mpr (List.mem_cons.mpr (Or.inr he))
  · rw [hE]; exact he

/-! ### `a.merge(a2)` -/

/-- `a.merge(a2)`: for unique-key containers, each element of `a2` whose key
is not equivalent to any key in `a` is moved into `a`; for equivalent-key
containers all elements are moved. The moved elements keep their identity
(references to them remain valid, now referring to elements of `a`).
All iterators to `a` and the iterators to the transferred elements are
invalidated; iterators to the elements remaining in `a2` stay valid
([unord.req.general] `a.merge(a2)` Ensures). -/
def merge (s s2 : UState A K V) (unique : Bool) : UState A K V × UState A K V :=
  let stays (e : Elem V) : Bool := unique && s.contains (s2.keyOf e.value)
  let moved := s2.elems.filter (fun e => !stays e)
  let groups2 := (s2.groups.map (fun g => KeyGroup.mk g.key (g.elems.filter stays))) |>.filter (fun g => !g.elems.isEmpty)
  ({ s with groups := s.groups ++ moved.map (fun e : Elem V => KeyGroup.mk (s2.keyOf e.value) [e]), nextId := max s.nextId s2.nextId, iters := [] },
    { s2 with groups := groups2, iters := s2.iters.filter (fun it => it.all (fun id => id ∈ (groups2.flatMap (·.elems)).map Elem.id)) })

theorem flatMap_singletons {V K : Type u} (k : Elem V → K) (l : List (Elem V)) :
    (l.map (fun e : Elem V => KeyGroup.mk (k e) [e])).flatMap (·.elems) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, List.flatMap_cons, ih, List.append_nil, List.nil_append, List.cons_append]

/-- The elements moved by `a.merge(a2)` are appended to `a`; the elements that
stay in `a2` are the rest; and for unique keys exactly the elements whose key
is absent from `a` are moved. -/
theorem merge_spec (s s2 : UState A K V) (unique : Bool) :
    (s.merge s2 unique).1.elems =
        s.elems ++ s2.elems.filter (fun e => !(unique && s.contains (s2.keyOf e.value))) ∧
    (s.merge s2 unique).2.elems = s2.elems.filter (fun e => unique && s.contains (s2.keyOf e.value)) := by
  constructor
  · unfold merge
    simp only [elems, List.flatMap_append, flatMap_singletons]
  · simp only [merge, elems]
    exact elems_filterGroups (fun e => unique && s.contains (s2.keyOf e.value))

/-- The elements moved by `a.merge(a2)` for unique keys have keys that are not
present in `a`. -/
theorem merge_moved_keys (s s2 : UState A K V) (unique : Bool) {e : Elem V}
    (he : e ∈ s2.elems.filter (fun e => !(unique && s.contains (s2.keyOf e.value)))) :
    !(unique && s.contains (s2.keyOf e.value)) = true := (List.mem_filter.mp he).2

/-- `a.merge(a2)` keeps the references to the elements of `a` valid. -/
theorem merge_keepsReferences (s s2 : UState A K V) (unique : Bool) :
    InsertKeepsReferences s (s.merge s2 unique).1 := by
  intro e he
  rw [(merge_spec s s2 unique).1]
  exact List.mem_append.mpr (Or.inl he)

/-! ### `b.max_bucket_count()` -/

/-- `b.max_bucket_count()`: an implementation-defined upper bound on
`bucket_count()`; `MaxBucketCount c` says that `c` is such a bound. -/
def MaxBucketCount (A K V : Type u) (c : Nat) : Prop :=
  ∀ s : UState A K V, s.bucketCount ≤ c

/-- `max_bucket_count()` returns the implementation's bound. -/
def maxBucketCount (c : Nat) : Nat := c

theorem maxBucketCount_ge (c : Nat) (h : MaxBucketCount A K V c) (s : UState A K V) :
    s.bucketCount ≤ maxBucketCount c := h s

/-! ### Local iterators and the whole-container range -/

/-- `b.end(n)` is the past-the-end value and `bucket_size(n)` the number of
elements in bucket `n`. -/
theorem localRange (s : UState A K V) (n : Nat) :
    s.bucketEnd n = none ∧ s.bucketSize n = (s.bucketElems n).length := ⟨rfl, rfl⟩

/-- The elements of bucket `n` are exactly those in groups whose key hashes
to bucket `n`. -/
theorem mem_bucketElems (s : UState A K V) (n : Nat) (e : Elem V) :
    e ∈ s.bucketElems n ↔ ∃ g ∈ s.groups, s.bucketOf g.key = n ∧ e ∈ g.elems := by
  constructor
  · intro he
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp he
    exact ⟨g, (List.mem_filter.mp hg).1, by simpa [bucketGroups] using (List.mem_filter.mp hg).2, he⟩
  · intro ⟨g, hg, hn, he⟩
    refine List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp only [bucketGroups, bucketOf, beq_iff_eq]; exact hn⟩, he⟩

/-- `b.begin()` / `b.cbegin()`: the first element, or `end()` if empty. -/
def begin (s : UState A K V) : Iter := s.elems.head? |>.map (·.id)

/-- `b.end()` / `b.cend()` (named `endIter` because `end` is a keyword). -/
def endIter (s : UState A K V) : Iter := none

/-- `begin() == end()` exactly when the container is empty. -/
theorem begin_eq_end_iff (s : UState A K V) : s.begin = s.endIter ↔ s.elems = [] := by
  simp [begin, endIter, List.head?_eq_none_iff]

/-- If the container is not empty, `begin()` refers to the first element. -/
theorem deref_begin (s : UState A K V) (hne : s.elems ≠ []) :
    s.deref s.begin = (s.elems.head?).map (·.value) := by
  simp only [begin, deref]
  cases h : s.elems with
  | nil => rw [h] at hne; exact absurd rfl hne
  | cons x xs => simp [h]

/-- `cbegin()`/`cend()` are the constant-iterator versions. -/
def cbegin (s : UState A K V) : Iter := s.begin
def cend (s : UState A K V) : Iter := s.endIter

theorem cbegin_eq (s : UState A K V) : s.cbegin = s.begin := rfl
theorem cend_eq (s : UState A K V) : s.cend = s.endIter := rfl

/-- `end()` is always valid. -/
theorem validIter_end (s : UState A K V) : s.validIter s.endIter := trivial

/-- `cbegin(n)` / `cend(n)`. -/
def cbucketBegin (s : UState A K V) (n : Nat) : Iter := s.bucketBegin n
def cbucketEnd (s : UState A K V) (n : Nat) : Iter := s.bucketEnd n

end UState

end CppStd.Containers.Part03
