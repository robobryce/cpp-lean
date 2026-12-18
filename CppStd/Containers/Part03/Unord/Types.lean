import CppStd.Containers.Part03.Unord.Merge

/-!
# Nested types, heterogeneous overloads, initializer-list constructors and
range erasure ([unord.req.general])

The eight nested types of an unordered associative container, the `a_tran`
overloads that take a heterogeneous key, the `X(il, …)` constructors (which
are the range constructors applied to the initializer list), and the
specification of `a.erase(q1, q2)`.
-/

namespace CppStd.Containers.Part03

namespace UState

/-! ### Nested types -/

/-- [unord.req.general] `typename X::key_type`, `X::mapped_type`,
`X::value_type`, `X::hasher`, `X::key_equal`, `X::local_iterator`,
`X::const_local_iterator`, `X::node_type`: the types an unordered
associative container provides, with the requirements stated on them. -/
structure Types (K V : Type u) where
  /-- `key_type`: `Key`. -/
  keyType : Type u := K
  /-- `mapped_type`: `T`; present only for `unordered_map`/`unordered_multimap`. -/
  mappedType : Option (Type u) := none
  /-- `value_type`: `Key` for the set families, `pair<const Key, T>` for the
  map families. -/
  valueType : Type u := V
  /-- `hasher`: the type of the hash function object; a `Hash` function. -/
  hasher : K → Nat
  /-- `key_equal`: the type of the predicate object; a `BinaryPredicate`. -/
  keyEqual : K → K → Bool
  /-- `local_iterator`: an iterator type whose category is at least forward
  ([forward.iterators]). -/
  localIterator : IteratorCategory
  /-- `const_local_iterator`. -/
  constLocalIterator : IteratorCategory
  /-- Both local iterator categories are at least forward. -/
  localIterator_atLeastForward : localIterator.atLeastForward = true ∧ constLocalIterator.atLeastForward = true
  /-- `node_type`: a specialization of a node handle type ([container.node]). -/
  nodeType : Type u := Node V

/-- The map families have a mapped type; the set families do not
(`unordered_map` and `unordered_multimap` vs. the sets). -/
def hasMappedType (k : UnordKind) : Bool := k.hasMappedType

/-- For the map families `value_type` is `pair<const key_type, mapped_type>`;
the requirements on `value_type` apply to `key_type` and `mapped_type`
instead. -/
def mapValueType (K T : Type u) : Type u := K × T

/-! ### Heterogeneous overloads (`a_tran`) -/

/-- [unord.req.general]/4: `a_tran.find(ke)`: equivalent to `find(k)` where
`k` is `ke` converted to `key_type` (`toKey`); the container's predicate
and hash must be invocable with `ke`. -/
def findTran (s : UState A K V) (K' : Type u) (toKey : K' → K) (ke : K') : Iter := s.find (toKey ke)

/-- `a_tran.count(ke)`. -/
def countTran (s : UState A K V) (K' : Type u) (toKey : K' → K) (ke : K') : Nat := s.count (toKey ke)

/-- `a_tran.contains(ke)`. -/
def containsTran (s : UState A K V) (K' : Type u) (toKey : K' → K) (ke : K') : Bool := s.contains (toKey ke)

/-- `a_tran.equal_range(ke)`. -/
def equalRangeTran (s : UState A K V) (K' : Type u) (toKey : K' → K) (ke : K') : Nat × Nat :=
  s.equalRange (toKey ke)

/-- `a_tran.bucket(ke)`. -/
def bucketTran (s : UState A K V) (K' : Type u) (toKey : K' → K) (ke : K') : Nat := s.bucketOf (toKey ke)

/-- `a_tran.erase(kx)`. -/
def eraseKeyTran (s : UState A K V) (K' : Type u) (toKey : K' → K) (kx : K') : UState A K V × Nat :=
  s.eraseKey (toKey kx)

/-- `a_tran.extract(kx)`. -/
def extractKeyTran (s : UState A K V) (K' : Type u) (toKey : K' → K) (kx : K') : UState A K V × Node V :=
  s.extractKey (toKey kx)

/-- Every heterogeneous overload is the homogeneous one applied to the
converted key. -/
theorem tran_eq (s : UState A K V) (K' : Type u) (toKey : K' → K) (ke : K') :
    s.findTran K' toKey ke = s.find (toKey ke) ∧ s.countTran K' toKey ke = s.count (toKey ke) ∧
      s.containsTran K' toKey ke = s.contains (toKey ke) ∧ s.equalRangeTran K' toKey ke = s.equalRange (toKey ke) ∧
      s.bucketTran K' toKey ke = s.bucketOf (toKey ke) ∧ s.eraseKeyTran K' toKey ke = s.eraseKey (toKey ke) ∧
      s.extractKeyTran K' toKey ke = s.extractKey (toKey ke) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `a_tran.erase(kx)` erases the elements equivalent to the converted key and
returns their number. -/
theorem eraseKeyTran_spec (s : UState A K V) (h : s.WF) (K' : Type u) (toKey : K' → K) (kx : K') :
    EraseSpec s (s.eraseKeyTran K' toKey kx).1
      ((s.elems.filter (fun e => s.eq (s.key e) (toKey kx))).map Elem.id) ∧
      (s.eraseKeyTran K' toKey kx).2 = s.count (toKey kx) := eraseKey_spec s h (toKey kx)

/-- `a_tran.find(ke)` returns `end()`, or an iterator to an element whose key
is equivalent to the converted key. -/
theorem findTran_spec (s : UState A K V) (h : s.WF) (K' : Type u) (toKey : K' → K) (ke : K') :
    s.findTran K' toKey ke = none ∨
      ∃ e ∈ s.elems, s.eq (s.key e) (toKey ke) = true ∧ s.findTran K' toKey ke = some e.id := by
  unfold findTran
  cases hf : s.find (toKey ke) with
  | none => exact Or.inl rfl
  | some id =>
    obtain ⟨e, he, hid, hk⟩ := find_some h hf
    exact Or.inr ⟨e, he, hk, by rw [hid]⟩

/-- `a_tran.count(ke)` is the size of the equivalent-key group of the converted
key. -/
theorem countTran_spec (s : UState A K V) (h : s.WF) (K' : Type u) (toKey : K' → K) (ke : K') :
    s.countTran K' toKey ke = s.count (toKey ke) := rfl

/-- `a_tran.contains(ke)` is `find(ke) != end()`. -/
theorem containsTran_eq (s : UState A K V) (K' : Type u) (toKey : K' → K) (ke : K') :
    s.containsTran K' toKey ke = (s.findTran K' toKey ke != none) := contains_eq _

/-- `a_tran.bucket(ke)`: keys equivalent to the converted key are in that
bucket ([unord.req.general]/9). -/
theorem bucketTran_spec (s : UState A K V) (h : s.WF) (K' : Type u) (toKey : K' → K) (ke : K')
    (e : Elem V) (he : e ∈ s.elems) (hk : s.eq (s.key e) (toKey ke) = true) :
    s.bucketOf (s.key e) = s.bucketTran K' toKey ke := bucketOf_equiv h hk

/-! ### Initializer-list constructors -/

/-- `X(il)`, `X(il, n)`, `X(il, n, hf)`, `X(il, n, hf, eq)`: the range
constructors applied to the elements of the initializer list. -/
def constructInitList (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (il : List V) : UState A K V :=
  construct p args n il

/-- `X(il, …)` is `X(il.begin(), il.end(), …)`. -/
theorem constructInitList_eq (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (il : List V) :
    constructInitList p args n il = construct p args n il := rfl

/-- The initializer-list constructors keep the invariant (as the range
constructors do). -/
theorem constructInitList_wf (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (il : List V)
    (hn : 0 < n) (hagree : HashAgrees K (p.resolve args).hash (p.resolve args).eq) :
    (constructInitList p args n il).WF := construct_wf p args n il hn hagree

/-- `a = il`: assignment from an initializer list is assignment from the
corresponding range. -/
def assignInitList (s : UState A K V) (unique : Bool) (il : List V) : UState A K V := s.assignRange unique il

theorem assignInitList_eq (s : UState A K V) (unique : Bool) (il : List V) :
    s.assignInitList unique il = s.assignRange unique il := rfl

/-! ### `a.erase(q1, q2)` -/

/-- `a.erase(q1, q2)`: erases the elements in the iterator range `[q1, q2)`
and returns `q2`: the remaining elements are exactly those of `a` whose
identity is not among the erased ones. -/
def EraseRangeSpec (s s' : UState A K V) (p1 p2 : Nat) (ret : Iter) : Prop :=
  s'.elems = s.elems.filter (fun e => !((s.elems.drop p1 |>.take (p2 - p1)).map Elem.id).contains e.id) ∧
    ret = ((s.elems[p2]?).map (·.id)).getD none

theorem mem_middle_iff {s : UState A K V} (h : s.WF) {e : Elem V} (he : e ∈ s.elems) (p1 p2 : Nat) :
    ((s.elems.drop p1 |>.take (p2 - p1)).map Elem.id).contains e.id = true ↔
      e ∈ (s.elems.drop p1 |>.take (p2 - p1)) := by
  rw [List.contains_iff, List.mem_map]
  constructor
  · intro ⟨e', he', hid⟩
    have he's : e' ∈ s.elems := ((List.take_sublist (p2 - p1) _).trans (List.drop_sublist p1 _)).subset he'
    have hee : e' = e := nodup_map_inj Elem.id h.ids_nodup e'
      he's e he hid
    rw [hee] at he'
    exact he'
  · intro he'
    exact ⟨e, he', rfl⟩

/-- The range erasure removes exactly the elements at positions `[p1, p2)`
and returns the iterator `q2`. -/
theorem eraseRange_spec (s : UState A K V) (h : s.WF) (p1 p2 : Nat) :
    EraseRangeSpec s (s.eraseRange p1 p2).1 p1 p2 (s.eraseRange p1 p2).2 ∧
      ∀ e ∈ s.elems, (e ∈ (s.eraseRange p1 p2).1.elems ↔ (e ∈ s.elems ∧ ¬ e ∈ (s.elems.drop p1 |>.take (p2 - p1)))) := by
  have hE : (s.eraseRange p1 p2).1.elems =
      s.elems.filter (fun e => !((s.elems.drop p1 |>.take (p2 - p1)).map Elem.id).contains e.id) := by
    simp only [eraseRange]
    exact elems_filterGroups _
  refine ⟨⟨hE, rfl⟩, fun e he => ?_⟩
  rw [hE, List.mem_filter]
  constructor
  · intro hp
    obtain ⟨_, hp⟩ := hp
    refine ⟨he, fun hm => ?_⟩
    have hmem := (mem_middle_iff h he p1 p2).mpr hm
    rw [Bool.not_eq_true'] at hp
    rw [hmem] at hp
    exact absurd hp (by simp)
  · intro hm
    obtain ⟨_, hm⟩ := hm
    refine ⟨he, ?_⟩
    rw [Bool.not_eq_true']
    exact Bool.eq_false_of_ne_true (fun htrue => hm ((mem_middle_iff h he p1 p2).mp htrue))

