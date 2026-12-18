import CppStd.Core
import CppStd.Containers.Part09.Common
import CppStd.Containers.Part09.Flat
import CppStd.Containers.Part09.Modifiers

/-!
# Overview paragraphs of `flat_set` ([flat.set.overview]) and their shared content

Each paragraph of the overview is formalized as data or as a predicate that is
discharged for the model of `CppStd.Containers.Part09.Flat`:

* paragraph 1: the random-access iterator laws of the offset iterators
  (`RandomAccessLaws`, `offsetOps_laws`) and unique keys (`UniqueKeyInterface`);
* paragraph 2 and its note: the static requirements table `AdaptorTraits`,
  `MeetsAdaptorReqs`, including the hinted insert (`FlatKeys.insertHint`);
* paragraph 3: the `a_uniq` operations (`UniqueKeyInterface`), `key_type ==
  value_type`;
* paragraph 4: the index of the operations described in [flat.set.defn]
  (`flatSetDescribedOps`, `DescriptionIndex`);
* paragraphs 5 and 6: the invariant and its restoration by every modelled
  operation, including the move operations (`InvariantRestoration`,
  `FlatKeys.moveCtor`), with the "can result in being emptied" note;
* paragraph 7: the usable underlying containers;
* paragraph 8: ill-formedness when `Key` is not `KeyContainer::value_type`;
* paragraph 9: undefined behaviour for an unsorted `sorted_unique_t` range
  (`SortedUniquePrecondition`, `sortedUniqueBehavior`);
* paragraph 10: constexpr iterators.
-/

namespace CppStd.Containers.Part09

/-! ## Random-access iterators ([flat.set.overview]/1) -/

/-- The laws of the `random_access_iterator` concept
([iterator.concept.random.access]) for the adaptor's `iterator` /
`const_iterator` modelled as offsets into the key container. -/
structure RandomAccessLaws (α : Type) (l : List α) (ops : IteratorOps α Nat) : Prop where
  /-- Dereferencing a valid offset yields the element at that offset. -/
  deref_valid : ∀ i (h : i < l.length), ops.deref i = some l[i]
  /-- Dereferencing an offset at or past the end is not an element. -/
  deref_invalid : ∀ i (h : l.length ≤ i), ops.deref i = none
  /-- `it + 0 == it`. -/
  add_zero : ∀ i, ops.add i 0 = i
  /-- `(it + m) + n == it + (m + n)`. -/
  add_add : ∀ i m n, ops.add (ops.add i m) n = ops.add i (m + n)
  /-- `it1 - it2` is the difference of the offsets. -/
  diff_def : ∀ i j, ops.diff i j = (i : Int) - j
  /-- `*(it + n)` is the element `n` offsets after `*it`. -/
  deref_add : ∀ i n, ops.deref (ops.add i n) = l[i + n]?
  /-- `it1 < it2` iff `it1` is before `it2`. -/
  lt_iff : ∀ i j, ops.lt i j = true ↔ i < j
  /-- `it1 == it2` iff the offsets are equal. -/
  eq_iff : ∀ i j, ops.eq i j = true ↔ i = j
  /-- `(it + n) - it == n`. -/
  distance_add : ∀ i n, (ops.diff (ops.add i n) i).toNat = n

/-- The offset iterators model `random_access_iterator`. -/
theorem offsetOps_laws (l : List α) : RandomAccessLaws α l (offsetOps l) := by
  refine ⟨fun i h => offsetOps_deref_in_range l i h, fun i h => List.getElem?_eq_none_iff.2 h,
    fun i => rfl, fun i m n => Nat.add_assoc i m n, fun i j => rfl, fun i n => offsetOps_deref_add l i n,
    fun i j => offsetOps_lt_iff l i j, ?_, fun i n => offsetOps_diff_add l i n⟩
  intro i j
  simp [offsetOps]

/-! ## Paragraphs 2 and 3: which requirements hold, which do not -/

/-- The static requirements table of the adaptors ([flat.set.overview]/2,/3,
[flat.multiset.overview]/2,/3): which requirement sets the adaptor meets and
which it does not. -/
structure AdaptorTraits where
  /-- Meets the container requirements ([container.reqmts]). -/
  isContainer : Bool
  /-- Meets the reversible container requirements ([container.rev.reqmts]). -/
  isReversibleContainer : Bool
  /-- Meets the optional container requirements ([container.opt.reqmts]). -/
  meetsOptionalContainerReqs : Bool
  /-- Meets the associative container requirements ([associative.reqmts]). -/
  meetsAssociativeContainerReqs : Bool
  /-- Meets the node handle requirements ([container.node.overview]). -/
  meetsNodeHandleReqs : Bool
  /-- Meets the iterator invalidation requirements. -/
  meetsIteratorInvalidationReqs : Bool
  /-- The operations that insert or erase a single element (including the ones
  taking an insertion position iterator) are constant time. -/
  singleElementConstantTime : Bool
  /-- Meets the additional requirements of an allocator-aware container
  ([container.alloc.reqmts]). -/
  isAllocatorAware : Bool
  /-- Provides the `a_uniq` operations of [associative.reqmts]. -/
  supportsAUniq : Bool
  /-- Provides the `a_eq` operations of [associative.reqmts]. -/
  supportsAEq : Bool
  /-- `iterator` and `const_iterator` model `random_access_iterator`. -/
  randomAccessIterator : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The traits of `flat_set`: unique keys (`a_uniq`), not `a_eq`. -/
def flatSetTraits : AdaptorTraits :=
  ⟨true, true, true, true, false, false, false, false, true, false, true⟩

/-- The traits of `flat_multiset`: equivalent keys (`a_eq`), not `a_uniq`. -/
def flatMultiSetTraits : AdaptorTraits :=
  ⟨true, true, true, true, false, false, false, false, false, true, true⟩

/-- The statement of paragraph 2 and its note: the adaptor is a container, a
reversible container, meets the optional and the associative container
requirements except for node handles, iterator invalidation and constant-time
single-element insertion/erasure, and is not allocator-aware. -/
def MeetsAdaptorReqs (t : AdaptorTraits) : Prop :=
  t.isContainer = true ∧ t.isReversibleContainer = true ∧ t.meetsOptionalContainerReqs = true ∧
    t.meetsAssociativeContainerReqs = true ∧ t.meetsNodeHandleReqs = false ∧
    t.meetsIteratorInvalidationReqs = false ∧ t.singleElementConstantTime = false ∧
    t.isAllocatorAware = false

/-- The statement of paragraph 3: exactly one of the two operation sets of
[associative.reqmts] is provided, and `key_type` is `value_type`. -/
def ProvidesExactlyOne (t : AdaptorTraits) : Prop :=
  (t.supportsAUniq = true ↔ t.supportsAEq = false) ∧ (t.supportsAEq = true ↔ t.supportsAUniq = false)

theorem flatSet_meetsAdaptorReqs : MeetsAdaptorReqs flatSetTraits :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem flatMultiSet_meetsAdaptorReqs : MeetsAdaptorReqs flatMultiSetTraits :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem flatSet_providesAUniq :
    ProvidesExactlyOne flatSetTraits ∧ flatSetTraits.supportsAUniq = true :=
  ⟨⟨by simp [flatSetTraits], by simp [flatSetTraits]⟩, rfl⟩

theorem flatMultiSet_providesAEq :
    ProvidesExactlyOne flatMultiSetTraits ∧ flatMultiSetTraits.supportsAEq = true :=
  ⟨⟨by simp [flatMultiSetTraits], by simp [flatMultiSetTraits]⟩, rfl⟩

/-- Single-element insertion with an insertion position iterator
(`insert(const_iterator hint, x)`), one of the "ones that take an insertion
position iterator" of paragraph 2: the element is inserted at `hint` when
`hint` is a correct position (at the lower bound of `x`), otherwise at the
lower bound; either way the result equals `insert(x)` and the cost is linear
in the size (a logarithmic search plus the shifting of the suffix). -/
def FlatKeys.insertHint {Key : Type} (c : FlatKeys Key) (hint : Nat) (x : Key) :
    WithCost (FlatKeys Key × Nat) :=
  let f := c.find x
  match f.1 with
  | some k => ((c, k), f.2)
  | none =>
    let k := (c.lowerBound x).1
    let k' := if hint == k then hint else k
    ((⟨insertAt x k' c.keys, c.comp⟩, k'), f.2 + k' + 1)

/-- The hinted insert has the same effect as the unhinted one: the hint is
only an optimization ([associative.reqmts] `a_uniq` hinted insert). -/
theorem insertHint_eq_insert {Key : Type} (c : FlatKeys Key) (hint : Nat) (x : Key) :
    ((c.insertHint hint x).1).1 = ((c.insert x).1).1 ∧
      ((c.insertHint hint x).1).2 = ((c.insert x).1).2.1 ∧
      (c.insertHint hint x).2 ≤ (c.insert x).2 + 1 := by
  simp only [FlatKeys.insertHint, FlatKeys.insert]
  split
  · next k hk => simp [hk]
  · next hk =>
    rw [hk]
    simp only
    cases hb : (hint == (c.lowerBound x).1) with
    | true =>
      have hb' : hint = (c.lowerBound x).1 := eq_of_beq hb
      simp [hb']
    | false => simp

/-- The hinted insert is linear in the size, like the unhinted one. -/
theorem insertHint_linear {Key : Type} (x : Key) (hint : Nat) :
    Linear (fun c : {c : FlatKeys Key // StrictWeakOrder c.comp} => c.1.size)
      (fun c => (c.1.insertHint hint x).2) := by
  obtain ⟨d, hd⟩ := insert_linear (Key := Key) x
  refine ⟨d + 1, fun c => ?_⟩
  obtain ⟨_, _, h3⟩ := insertHint_eq_insert c.1 hint x
  have h4 := hd c
  simp only [FlatKeys.size] at h3 h4 ⊢
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### The `a_uniq` operations ([flat.set.overview]/3) -/

/-- `flat_set` supports the `a_uniq` operations and not the `a_eq`
operations: insertion reports whether it happened, inserting an equivalent
key leaves the set unchanged, and under the invariant an element has at most
one equivalent key stored. -/
structure UniqueKeyInterface (Key : Type) (c : FlatKeys Key) : Prop where
  /-- `insert(x)` returns `pair<iterator, bool>`: the flag is `true` iff no
  equivalent element was present ([associative.reqmts] `a_uniq.insert`). -/
  insert_reports : ∀ x : Key, ((c.insert x).1).2.2 = true ↔ (c.find x).1 = none
  /-- Inserting an element equivalent to a stored one leaves `*this` unchanged. -/
  insert_unchanged : ∀ x : Key, (c.find x).1.isSome = true → ((c.insert x).1).1 = c
  /-- Under the invariant, `count(x)` is `0` or `1`: the set contains at most
  one of each key value ([flat.set.overview]/1). -/
  count_le_one : ∀ (S : StrictWeakOrder c.comp), SetInvariant c → ∀ x : Key, (c.count x).1 ≤ 1
  /-- The hinted insert returns the same iterator as the unhinted one. -/
  hint_same_iterator : ∀ (hint : Nat) (x : Key),
    ((c.insertHint hint x).1).2 = ((c.insert x).1).2.1

theorem setInvariant_count_le_one {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SetInvariant c) (x : Key) : (c.count x).1 ≤ 1 := by
  rw [count_eq_card S (SortedLt.to_sortedLe S h) x]
  obtain ⟨hle, hlen, _, hrange⟩ := equalRange_spec S (SortedLt.to_sortedLe S h) x
  rcases Nat.lt_or_ge (c.upperBound x).1 ((c.lowerBound x).1 + 2) with hlt | hge
  · omega
  · exfalso
    have hlo : (c.lowerBound x).1 < c.keys.length := by omega
    have hlo1 : (c.lowerBound x).1 + 1 < c.keys.length := by omega
    have hlt2 : (c.lowerBound x).1 < (c.upperBound x).1 := by omega
    have e1 := hrange hlt2 (c.lowerBound x).1 (Nat.le_refl _) (by omega) hlo
    have e2 := hrange hlt2 ((c.lowerBound x).1 + 1) (Nat.le_add_right _ 1) (by omega) hlo1
    exact SortedLt.not_equiv h hlo hlo1 (by omega) (S.equiv_trans e1 (Equiv.symm e2))

theorem flatKeys_uniqueKeyInterface (Key : Type) (c : FlatKeys Key) : UniqueKeyInterface Key c :=
  ⟨fun x => (insert_return c x).1, fun x h => insert_present_unchanged c x h,
    fun S h x => setInvariant_count_le_one S h x, fun hint x => (insertHint_eq_insert c hint x).2.1⟩

/-! ## Paragraph 4: which operations are described -/

/-- Why an operation is described in [flat.set.defn] ([flat.set.overview]/4):
either the general requirements do not describe it, or they describe it and
there is additional semantic information. -/
inductive DescriptionReason where
  /-- Not described in the general requirement sections. -/
  | notDescribedElsewhere
  /-- Described in the general requirement sections, but with additional
  semantic information here. -/
  | additionalSemantics
  deriving Repr, DecidableEq, Inhabited

/-- Members of the adaptor that are fully described by the general requirement
sections and are therefore only declared, not described, in the definition:
they carry no additional semantic information ([flat.set.overview]/4). -/
def flatSetUndescribedOps : List String :=
  ["begin", "end", "cbegin", "cend", "size", "max_size", "empty", "find", "count", "contains",
    "lower_bound", "upper_bound", "equal_range", "key_comp", "value_comp",
    "erase(const_iterator)", "erase(const_iterator, const_iterator)", "clear"]

/-- The operations described in [flat.set.cons], [flat.set.modifiers] and
[flat.set.erasure], each with the reason it is described. -/
def flatSetDescribedOps : List (String × DescriptionReason) :=
  [("flat_set(KeyContainer, Compare)", .additionalSemantics),
    ("flat_set(sorted_unique_t, KeyContainer, Compare)", .notDescribedElsewhere),
    ("flat_set(InputIterator, InputIterator, Compare)", .additionalSemantics),
    ("flat_set(sorted_unique_t, InputIterator, InputIterator, Compare)", .notDescribedElsewhere),
    ("flat_set(initializer_list, Compare)", .additionalSemantics),
    ("flat_set(sorted_unique_t, initializer_list, Compare)", .notDescribedElsewhere),
    ("insert(K&&)", .additionalSemantics),
    ("insert(const_iterator, K&&)", .additionalSemantics),
    ("insert(InputIterator, InputIterator)", .additionalSemantics),
    ("insert(sorted_unique_t, InputIterator, InputIterator)", .notDescribedElsewhere),
    ("insert_range(R&&)", .additionalSemantics),
    ("insert_range(sorted_unique_t, R&&)", .notDescribedElsewhere),
    ("swap", .additionalSemantics),
    ("extract", .notDescribedElsewhere),
    ("replace", .notDescribedElsewhere),
    ("erase_if", .additionalSemantics)]

/-- The operations of the general requirement sections that the additional
semantics of [flat.set.defn] refine ([container.reqmts], [associative.reqmts]),
followed by the undescribed members: the general operations without additional
semantic information. -/
def genericDescribedOps : List String :=
  ["flat_set(KeyContainer, Compare)", "flat_set(InputIterator, InputIterator, Compare)",
    "flat_set(initializer_list, Compare)", "insert(K&&)", "insert(const_iterator, K&&)",
    "insert(InputIterator, InputIterator)", "insert_range(R&&)", "swap", "erase_if",
    "begin", "end", "cbegin", "cend", "size", "max_size", "empty", "find", "count", "contains",
    "lower_bound", "upper_bound", "equal_range", "key_comp", "value_comp",
    "erase(const_iterator)", "erase(const_iterator, const_iterator)", "clear"]

/-- Every member of the synopsis ([flat.set.syn]): the described operations
followed by the undecribed ones. -/
def flatSetSynopsisOps : List String :=
  ["flat_set(KeyContainer, Compare)", "flat_set(sorted_unique_t, KeyContainer, Compare)",
    "flat_set(InputIterator, InputIterator, Compare)",
    "flat_set(sorted_unique_t, InputIterator, InputIterator, Compare)",
    "flat_set(initializer_list, Compare)", "flat_set(sorted_unique_t, initializer_list, Compare)",
    "insert(K&&)", "insert(const_iterator, K&&)", "insert(InputIterator, InputIterator)",
    "insert(sorted_unique_t, InputIterator, InputIterator)", "insert_range(R&&)",
    "insert_range(sorted_unique_t, R&&)", "swap", "extract", "replace", "erase_if",
    "begin", "end", "cbegin", "cend", "size", "max_size", "empty", "find", "count", "contains",
    "lower_bound", "upper_bound", "equal_range", "key_comp", "value_comp",
    "erase(const_iterator)", "erase(const_iterator, const_iterator)", "clear"]

/-- Paragraph 4 as conditions on the index of described operations: an
operation is described here only because it is not described in the general
requirement sets (`notDescribedElsewhere` members are absent from them) or
because it has additional semantic information (`additionalSemantics` members
are described there); the undescribed members are exactly the general
operations without additional information, no operation is classified twice,
and every member of the synopsis is classified. -/
structure DescriptionIndex (described : List (String × DescriptionReason))
    (generic synopsis : List String) (undescribed : List String) : Prop where
  /-- Operations not described elsewhere are indeed absent from the general
  sections. -/
  notElsewhere_absent : ∀ op ∈ (described.filter (fun e => e.2 == DescriptionReason.notDescribedElsewhere)).map Prod.fst,
    op ∉ generic
  /-- Operations with additional semantics are described in the general sections. -/
  additional_present : ∀ op ∈ (described.filter (fun e => e.2 == DescriptionReason.additionalSemantics)).map Prod.fst,
    op ∈ generic
  /-- No operation is described twice. -/
  nodupKeys : (described.map Prod.fst).Nodup
  /-- The undescribed operations are all in the general sections. -/
  undescribed_subset : ∀ op ∈ undescribed, op ∈ generic
  /-- No operation is both described and undescribed. -/
  disjoint : ∀ op ∈ undescribed, op ∉ described.map Prod.fst
  /-- The general sections consist of the described operations with additional
  semantics and of the undescribed operations. -/
  generic_partition : ∀ op ∈ generic, op ∈ described.map Prod.fst ∨ op ∈ undescribed
  /-- Every member of the synopsis is classified. -/
  complete : ∀ op ∈ synopsis, op ∈ described.map Prod.fst ∨ op ∈ undescribed

theorem all_not_mem {α : Type} [DecidableEq α] {xs ys : List α}
    (h : (xs.all fun x => !ys.contains x) = true) : ∀ x ∈ xs, x ∉ ys := by
  intro x hx
  rw [List.all_eq_true] at h
  have := h x hx
  simp only [Bool.not_eq_true'] at this
  exact fun hm => absurd (List.contains_iff_mem.2 hm) (by rw [this]; exact Bool.noConfusion)

theorem all_mem {α : Type} [DecidableEq α] {xs ys : List α}
    (h : (xs.all fun x => ys.contains x) = true) : ∀ x ∈ xs, x ∈ ys := by
  intro x hx
  rw [List.all_eq_true] at h
  have := h x hx
  rwa [List.contains_iff_mem] at this

theorem all_or_mem {α : Type} [DecidableEq α] {xs ys zs : List α}
    (h : (xs.all fun x => ys.contains x || zs.contains x) = true) :
    ∀ x ∈ xs, x ∈ ys ∨ x ∈ zs := by
  intro x hx
  rw [List.all_eq_true] at h
  have := h x hx
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  exact this

theorem flatSet_descriptionIndex :
    DescriptionIndex flatSetDescribedOps genericDescribedOps flatSetSynopsisOps flatSetUndescribedOps := by
  refine ⟨all_not_mem (xs := _) (ys := genericDescribedOps) (by decide),
    all_mem (xs := _) (ys := genericDescribedOps) (by decide), ?_,
    all_mem (xs := flatSetUndescribedOps) (ys := genericDescribedOps) (by decide),
    all_not_mem (xs := flatSetUndescribedOps) (ys := flatSetDescribedOps.map Prod.fst) (by decide),
    all_or_mem (xs := genericDescribedOps) (ys := flatSetDescribedOps.map Prod.fst)
      (zs := flatSetUndescribedOps) (by decide),
    all_or_mem (xs := flatSetSynopsisOps) (ys := flatSetDescribedOps.map Prod.fst)
      (zs := flatSetUndescribedOps) (by decide)⟩
  decide

/-! ## Paragraphs 5 and 6: the invariant and its restoration -/

/-- The move constructor and move assignment of the adaptors: the source is
left in a valid state, which "can result in the `flat_set`'s being emptied"
([flat.set.overview]/6 note). -/
def FlatKeys.moveCtor {Key : Type} (x : FlatKeys Key) : FlatKeys Key × FlatKeys Key :=
  (x, ⟨[], x.comp⟩)

/-- `*this` is emptied by `extract()` and by a move, and an empty adaptor
still meets the invariant. -/
theorem sortedLt_nil {Key : Type} (lt : Key → Key → Bool) : SortedLt lt [] := SortedLt.nil

/-- Every modelled member function restores the invariant of its argument:
given a state satisfying the invariant, the resulting state satisfies it too
([flat.set.overview]/5,/6). -/
structure InvariantRestoration (Key : Type) (c : FlatKeys Key) : Prop where
  /-- The invariant: the keys are sorted with respect to the comparison object. -/
  invariant : SetInvariant c
  /-- `insert(x)`. -/
  insert : ∀ x : Key, SetInvariant ((c.insert x).1).1
  /-- `insert(hint, x)`. -/
  insertHint : ∀ (hint : Nat) (x : Key), SetInvariant ((c.insertHint hint x).1).1
  /-- `insert(first, last)` / `insert_range`. -/
  insertRange : ∀ l : List Key, SetInvariant (c.insertRange l).1
  /-- `insert(sorted_unique_t, first, last)`. -/
  insertRangeSorted : ∀ l : List Key, SortedLe c.comp l → SetInvariant (c.insertRangeSorted l).1
  /-- `erase(position)`. -/
  eraseAt : ∀ i : Nat, SetInvariant (c.eraseAt i).1
  /-- `erase(x)`. -/
  eraseKey : ∀ x : Key, SetInvariant ((c.eraseKey x).1).1
  /-- `replace(cont)`. -/
  replace : ∀ (cont : List Key) (hs : SortedLt c.comp cont), SetInvariant (c.replace cont hs)
  /-- `swap(y)`: both resulting adaptors meet the invariant when `y` does. -/
  swap : ∀ y : FlatKeys Key, SetInvariant y → SetInvariant (c.swap y).1 ∧ SetInvariant (c.swap y).2
  /-- `extract()`: the emptied `*this` meets the invariant. -/
  extract : SetInvariant (c.extract).2
  /-- The move constructor: the invariants of both arguments are restored; the
  moved-from object is emptied ([flat.set.overview]/6). -/
  move : SetInvariant (c.moveCtor).1 ∧ SetInvariant (c.moveCtor).2 ∧ (c.moveCtor).2.size = 0
  /-- `erase_if`. -/
  eraseIf : ∀ p : Key → Bool, SetInvariant ⟨(eraseIf p c.keys).1, c.comp⟩

theorem eraseKey_sortedLt {Key : Type} {c : FlatKeys Key} (h : SetInvariant c) (x : Key) :
    SetInvariant ((c.eraseKey x).1).1 := by
  simp only [FlatKeys.eraseKey]
  exact setInvariant_eraseIf (fun k => Equiv.decide c.comp k x) h

theorem eraseIdx_of_length_le : ∀ {α : Type} (l : List α) (i : Nat) (h : l.length ≤ i),
    l.eraseIdx i = l := by
  intro α l
  induction l with
  | nil => intro i _; rfl
  | cons a l ih =>
    intro i h
    cases i with
    | zero => exact absurd h (by simp)
    | succ i => rw [List.eraseIdx_cons_succ, ih i (by simpa using h)]

/-- `erase(position)` with an out-of-range position leaves the adaptor
unchanged, so it trivially keeps the invariant. -/
theorem eraseAt_sortedLt' {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SetInvariant c) (i : Nat) : SetInvariant (c.eraseAt i).1 := by
  by_cases hi : i < c.keys.length
  · exact eraseAt_sortedLt S hi h
  · simp only [FlatKeys.eraseAt, eraseIdx_of_length_le _ _ (Nat.le_of_not_lt hi)]
    exact h

theorem flatKeys_invariantRestoration {Key : Type} (c : FlatKeys Key) (S : StrictWeakOrder c.comp)
    (h : SetInvariant c) : InvariantRestoration Key c := by
  have hinsert : ∀ x : Key, SetInvariant ((c.insert x).1).1 := by
    intro x
    by_cases hx : (c.find x).1 = none
    · obtain ⟨k, _, he, hs⟩ := insert_not_present_sortedLt S h x hx
      rw [he]; exact hs
    · have his : (c.find x).1.isSome = true := by
        cases hf : (c.find x).1 with
        | some k => rfl
        | none => exact absurd hf hx
      rw [insert_present_unchanged c x his]
      exact h
  refine ⟨h, hinsert, fun hint x => ?_, fun l => insertRange_invariant S h l,
    fun l hl => insertRangeSorted_invariant S h hl, fun i => eraseAt_sortedLt' S h i, fun x => ?_,
    fun cont hc => replace_invariant c cont hc, fun y hy => ⟨hy, h⟩, SortedLt.nil,
    ⟨h, SortedLt.nil, rfl⟩, fun p => setInvariant_eraseIf p h⟩
  · have h2 := insertHint_eq_insert c hint x
    rw [h2.1]; exact hinsert x
  · exact eraseKey_sortedLt h x

/-! ## Paragraph 7: underlying containers -/

/-- Any sequence container supporting `RandomAccessIterator` can be used; in
particular `vector` and `deque`, while `vector<bool>` is not a sequence
container ([flat.set.overview]/7). -/
theorem underlyingContainers_all (C : StdContainer) (h : UsableContainer (stdContainerTraits C)) :
    ∃ α : Type, C = StdContainer.vector α ∨ C = StdContainer.deque α := by
  cases C with
  | vector α => exact ⟨α, Or.inl rfl⟩
  | deque α => exact ⟨α, Or.inr rfl⟩
  | vectorBool => exact absurd h not_usable_vectorBool

theorem usable_underlying_containers (α : Type) :
    UsableContainer (stdContainerTraits (.vector α)) ∧ UsableContainer (stdContainerTraits (.deque α)) ∧
      ¬ UsableContainer (stdContainerTraits .vectorBool) :=
  ⟨usable_vector α, usable_deque α, not_usable_vectorBool⟩

/-! ## Paragraph 8: `Key` must be `KeyContainer::value_type` -/

/-- A container type together with its `value_type`. -/
structure TypedContainer where
  /-- `C::value_type` -/
  valueType : Type
  /-- The elements of a value of type `C`. -/
  elems : List valueType

/-- The program is ill-formed if `Key` is not the same type as
`KeyContainer::value_type` ([flat.set.overview]/8): a diagnosable rule, so a
diagnostic is required on violation. -/
def valueTypeRequirement (Key : Type) (C : TypedContainer) : Requirement where
  holds := C.valueType = Key
  onViolation := Conformance.illFormed

/-- The model's key container holds `Key`s, so instantiating the adaptor with
it satisfies the requirement. -/
theorem valueTypeRequirement_model {Key : Type} (c : FlatKeys Key) :
    (valueTypeRequirement Key ⟨Key, c.keys⟩).holds := rfl

/-- Example: a `flat_set<Empty>` over a container of `Unit` violates the
requirement, since `Unit` and `Empty` are not the same type. -/
example : ¬ (valueTypeRequirement Empty ⟨Unit, [()]⟩).holds := by
  intro h
  exact Empty.elim (cast (show Unit = Empty from h) Unit.unit)

/-- The member typedefs: for a `flat_set<Key>` both `key_type` and
`value_type` are `Key` ([flat.set.overview]/3). -/
def flatSetTypes (Key KeyContainer Compare : Type) : FlatSetTypes Key KeyContainer Compare := {}

theorem flatSetTypes_key_value (Key KeyContainer Compare : Type) :
    (flatSetTypes Key KeyContainer Compare).key_type = Key ∧
      (flatSetTypes Key KeyContainer Compare).value_type = Key := ⟨rfl, rfl⟩


/-! ## Paragraph 9: undefined behaviour for an unsorted `sorted_unique_t` range -/

/-- Whether a sorted list contains adjacent equivalent elements: for a sorted
list, equal elements are adjacent, so this decides "contains equal elements". -/
def adjacentEquiv (lt : Key → Key → Bool) : List Key → Bool
  | [] => false
  | [_] => false
  | a :: b :: l => Equiv.decide lt a b || adjacentEquiv lt (b :: l)

/-- A sorted list is sorted and unique iff no adjacent pair is equivalent. -/
theorem sortedLt_iff_adjacentEquiv {Key : Type} (lt : Key → Key → Bool) (S : StrictWeakOrder lt) :
    ∀ l : List Key, SortedLe lt l → (SortedLt lt l ↔ adjacentEquiv lt l = false) := by
  intro l
  induction l with
  | nil => intro _; simp [adjacentEquiv, SortedLt.nil]
  | cons a l ih =>
    intro h
    obtain ⟨hall, hsl⟩ := SortedLe.cons_iff.1 h
    cases l with
    | nil => simp [adjacentEquiv, SortedLt.singleton]
    | cons b bs =>
      rw [adjacentEquiv]
      by_cases heq : Equiv lt a b
      · have hdec : Equiv.decide lt a b = true := Equiv.decide_eq_true_iff.2 heq
        rw [hdec, Bool.true_or]
        constructor
        · intro hs
          have hne := SortedLt.not_equiv hs (i := 0) (j := 1) (by simp) (by simp) (by simp)
          exact absurd heq (by simpa using hne)
        · intro hfalse; exact absurd hfalse (by simp)
      · have hdec : Equiv.decide lt a b = false := Equiv.decide_eq_false_iff.2 heq
        rw [hdec, Bool.false_or]
        constructor
        · intro hs
          obtain ⟨hall', hs'⟩ := SortedLt.cons_iff.1 hs
          exact (ih hsl).mp hs'
        · intro hadj
          have hs' : SortedLt lt (b :: bs) := (ih hsl).mpr hadj
          have hab : lt a b = true := by
            rcases StrictWeakOrder.trichotomy (lt := lt) a b with hlt | he | hgt
            · exact hlt
            · exact absurd he heq
            · rw [hall b (by simp)] at hgt
              exact absurd hgt (by simp)
          refine SortedLt.cons (fun y hy => ?_) hs'
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hab
          · exact S.trans hab ((SortedLt.cons_iff.1 hs').1 y hy)

/-- The precondition of a member function taking a `sorted_unique_t` argument
([flat.set.overview]/9): the range is sorted with respect to `key_comp()` and
contains no equal elements. -/
def SortedUniquePrecondition {Key : Type} (lt : Key → Key → Bool) (l : List Key) : Prop :=
  SortedLe lt l ∧ ¬ ∃ i, ∃ j, ∃ hi : i < l.length, ∃ hj : j < l.length, i < j ∧ Equiv lt l[i] l[j]

/-- The precondition holds exactly for sorted, unique ranges. -/
theorem sortedUniquePrecondition_iff {Key : Type} (lt : Key → Key → Bool)
    (S : StrictWeakOrder lt) (l : List Key) : SortedUniquePrecondition lt l ↔ SortedLt lt l := by
  constructor
  · rintro ⟨hs, hnu⟩
    refine SortedLe.to_sortedLt S hs ?_
    intro i j hi hj hij he
    exact hnu ⟨i, j, hi, hj, hij, he⟩
  · intro h
    exact ⟨SortedLt.to_sortedLe S h, fun ⟨i, j, hi, hj, hij, he⟩ =>
      SortedLt.not_equiv h hi hj (by rintro rfl; exact absurd hij (by omega)) he⟩

/-- Decidable form of the precondition: sorted and without adjacent
equivalent elements. -/
def isSortedUnique (lt : Key → Key → Bool) (l : List Key) : Bool :=
  (isSorted lt l).1 && !adjacentEquiv lt l

/-- The behaviour of calling a member function taking a `sorted_unique_t`
argument with the range `l`: undefined unless `l` is sorted and unique
([flat.set.overview]/9). -/
def sortedUniqueBehavior (lt : Key → Key → Bool) (l : List Key) : BehaviorClass :=
  if isSortedUnique lt l then BehaviorClass.defined else BehaviorClass.undefined

theorem sortedUniqueBehavior_eq {Key : Type} (lt : Key → Key → Bool) (S : StrictWeakOrder lt)
    (l : List Key) : sortedUniqueBehavior lt l = BehaviorClass.defined ↔ SortedLt lt l := by
  by_cases hs : SortedLe lt l
  · have h1 : (isSorted lt l).1 = true := (isSorted_eq_true_iff S l).2 hs
    have h2 : adjacentEquiv lt l = false ↔ SortedLt lt l := (sortedLt_iff_adjacentEquiv lt S l hs).symm
    simp only [sortedUniqueBehavior, isSortedUnique, h1, Bool.true_and, Bool.not_eq_true']
    by_cases ha : adjacentEquiv lt l = false
    · rw [ite_eq_left ha]
      exact ⟨fun _ => h2.mp ha, fun _ => rfl⟩
    · rw [ite_eq_right ha]
      exact ⟨fun h => absurd h (by simp), fun h => absurd (h2.mpr h) ha⟩
  · have h1 : (isSorted lt l).1 = false := by
      cases hb : (isSorted lt l).1 with
      | true => exact absurd ((isSorted_eq_true_iff S l).1 (by simp [hb])) hs
      | false => rfl
    have h2 : ¬ SortedLt lt l := fun h => hs (SortedLt.to_sortedLe S h)
    simp only [sortedUniqueBehavior, isSortedUnique, h1, Bool.false_and]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h h2⟩

/-! ## Paragraph 10: constexpr iterators -/

/-- The overview requirements of `flat_set`, each discharged for the model
([flat.set.overview]/1–3, 5–10). -/
structure FlatSetOverviewSpec (Key : Type) (c : FlatKeys Key) : Prop where
  /-- Iterators model `random_access_iterator` ([flat.set.overview]/1). -/
  randomAccess : RandomAccessLaws Key c.keys (offsetOps c.keys)
  /-- Unique keys: at most one of each key value, `a_uniq` operations
  ([flat.set.overview]/1,/3). -/
  aUniqOperations : UniqueKeyInterface Key c
  /-- Container requirements except node handles, iterator invalidation and
  constant-time single-element operations; not allocator-aware
  ([flat.set.overview]/2). -/
  meetsReqs : MeetsAdaptorReqs flatSetTraits
  /-- The operations that insert or erase a single element, including the
  ones taking an insertion position iterator, are linear
  ([flat.set.overview]/2). -/
  singleInsertLinear : (∀ x : Key, Linear (fun c' : FlatKeys Key => c'.size) (fun c' => (c'.eraseKey x).2)) ∧
    ∀ (hint : Nat) (x : Key), Linear (fun c' : {c' : FlatKeys Key // StrictWeakOrder c'.comp} => c'.1.size)
      (fun c' => (c'.1.insertHint hint x).2)
  /-- Descriptions are provided here only for operations not described in the
  general sections or with additional semantic information
  ([flat.set.overview]/4). -/
  descriptionIndex : DescriptionIndex flatSetDescribedOps genericDescribedOps flatSetSynopsisOps
    flatSetUndescribedOps
  /-- The invariant: keys sorted with respect to the comparison object, hence
  unique ([flat.set.overview]/5). -/
  invariant : SetInvariant c
  /-- Member functions restore the invariant; a move empties the source
  ([flat.set.overview]/6). -/
  restoration : InvariantRestoration Key c
  /-- Any sequence container with random-access iterators; `vector` and
  `deque` can be used, `vector<bool>` is not a sequence container
  ([flat.set.overview]/7). -/
  underlying : ∀ C : StdContainer, UsableContainer (stdContainerTraits C) →
    ∃ α : Type, C = StdContainer.vector α ∨ C = StdContainer.deque α
  /-- Ill-formed unless `Key` is `KeyContainer::value_type`
  ([flat.set.overview]/8). -/
  valueType : valueTypeRequirement Key ⟨Key, c.keys⟩ |>.holds
  /-- Undefined behaviour for an unsorted or non-unique `sorted_unique_t`
  range ([flat.set.overview]/9). -/
  sortedUniqueUb : ∀ l : List Key,
    sortedUniqueBehavior c.comp l = BehaviorClass.undefined ↔ ¬ SortedLt c.comp l
  /-- `iterator` and `const_iterator` meet the constexpr iterator
  requirements ([flat.set.overview]/10). -/
  constexprIterators : (offsetOps c.keys).derefConstexpr = true ∧
    (offsetOps c.keys).addConstexpr = true ∧ (offsetOps c.keys).subConstexpr = true ∧
    (offsetOps c.keys).diffConstexpr = true ∧ (offsetOps c.keys).eqConstexpr = true ∧
    (offsetOps c.keys).ltConstexpr = true

theorem flatSetOverviewSpec {Key : Type} (c : FlatKeys Key) (S : StrictWeakOrder c.comp)
    (h : SetInvariant c) : FlatSetOverviewSpec Key c := by
  refine ⟨offsetOps_laws c.keys, flatKeys_uniqueKeyInterface Key c, flatSet_meetsAdaptorReqs,
    ⟨fun x => eraseKey_linear x, fun hint x => insertHint_linear x hint⟩, flatSet_descriptionIndex, h,
    flatKeys_invariantRestoration c S h, underlyingContainers_all, rfl, ?_, ?_⟩
  · intro l
    have he := sortedUniqueBehavior_eq c.comp S l
    cases hb : isSortedUnique c.comp l with
    | true =>
      have hd : sortedUniqueBehavior c.comp l = BehaviorClass.defined := by
        rw [sortedUniqueBehavior, hb, if_pos rfl]
      rw [hd]
      exact ⟨fun h => BehaviorClass.noConfusion h, fun hns => absurd (he.mp hd) hns⟩
    | false =>
      have hd : sortedUniqueBehavior c.comp l ≠ BehaviorClass.defined := by
        intro h
        rw [sortedUniqueBehavior, hb, ite_eq_right (by simp)] at h
        exact BehaviorClass.noConfusion h
      rw [sortedUniqueBehavior, hb, ite_eq_right (by simp)]
      exact ⟨fun _ => fun hs' => absurd (he.mpr hs') hd, fun _ => rfl⟩
  · exact ⟨(offsetOps_constexpr c.keys).1, (offsetOps_constexpr c.keys).2.1, (offsetOps_constexpr c.keys).2.2.1,
      (offsetOps_constexpr c.keys).2.2.2.1, (offsetOps_constexpr c.keys).2.2.2.2.1,
      (offsetOps_constexpr c.keys).2.2.2.2.2⟩

/-- `iterator` and `const_iterator` meet the constexpr iterator requirements
([flat.set.overview]/10): every iterator operation is usable in constant
expressions. -/
theorem constexprIterators {Key : Type} (c : FlatKeys Key) :
    (offsetOps c.keys).derefConstexpr = true ∧ (offsetOps c.keys).addConstexpr = true ∧
      (offsetOps c.keys).subConstexpr = true ∧ (offsetOps c.keys).diffConstexpr = true ∧
      (offsetOps c.keys).eqConstexpr = true ∧ (offsetOps c.keys).ltConstexpr = true :=
  offsetOps_constexpr c.keys

end CppStd.Containers.Part09
