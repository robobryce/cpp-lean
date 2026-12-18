import CppStd.Containers.Part06.Semantics

/-!
# Overview paragraphs common to `map`, `multimap`, `set` and `multiset`

This module supplies the parts of the second and third paragraphs of
[map.overview], [multimap.overview], [set.overview] and [multiset.overview]
that the executable model does not state by itself:

* Which of the four class templates supports *unique keys* and which supports
  *equivalent keys* ([associative.reqmts.general]/4), and the `key_type` /
  `value_type` of each class.
* The table of the associative container requirements ([associative.reqmts])
  as data: every row is written for `a` (every container), `a_uniq` (unique
  keys only), `a_eq` (equivalent keys only), `a_tran` (transparent comparator),
  `b` (`X` or `const X`) or `X` (constructors). A class *supports the `a_uniq`
  operations but not the `a_eq` operations* iff it supports unique keys; this
  is proved to agree with the model, whose `insert` is a no-op iff an
  equivalent key is present exactly for the unique-key classes.
* Which members are described in the class subclauses rather than by the
  requirement tables.
* The constexpr iterator requirements ([iterator.requirements.general]) on
  `iterator` and `const_iterator`, as a per-operation property of an iterator
  type, with the bidirectional iterator laws of the position model.
-/

namespace CppStd.Containers.Part06

variable {Key T : Type}

/-! ### Unique keys and equivalent keys -/

/-- Whether an associative container supports *unique keys* (at most one
element for each key) or *equivalent keys*
([associative.reqmts.general]/4; [map.overview]/1, [multimap.overview]/1,
[set.overview]/1, [multiset.overview]/1). -/
inductive KeySupport : Type where
  /-- The container may contain at most one element for each key. -/
  | unique
  /-- The container may contain multiple elements for each key. -/
  | equivalent
  deriving Repr, DecidableEq

/-- [map.overview]/2, [multimap.overview]/2, [set.overview]/2,
[multiset.overview]/2: `map` and `set` support unique keys; `multimap` and
`multiset` support equivalent keys. -/
def Header.keySupport : Header → KeySupport
  | .map | .set => .unique
  | .multimap | .multiset => .equivalent

/-- The `key_type` of each class is its first template parameter `Key`
([map.overview]/2, [multimap.overview]/2, [set.overview]/2,
[multiset.overview]/2). -/
def Header.keyType (_h : Header) (Key _T : Type) : Type := Key

/-- The `value_type` of each class: `pair<const Key, T>` for `map` and
`multimap`; `Key` itself for `set` and `multiset` ([map.overview]/2,
[multimap.overview]/2, [set.overview]/2, [multiset.overview]/2; the pair is
modelled as the product `Key × T`). -/
def Header.valueType : Header → Type → Type → Type
  | .map, Key, T | .multimap, Key, T => Key × T
  | .set, Key, _ | .multiset, Key, _ => Key

/-- [map.overview]/2: for a `map<Key, T>` the `key_type` is `Key` and the
`value_type` is `pair<const Key, T>`. -/
theorem map_keyType_valueType : Header.keyType .map Key T = Key ∧
    Header.valueType .map Key T = (Key × T) :=
  ⟨rfl, rfl⟩

/-- [multimap.overview]/2: for a `multimap<Key, T>` the `key_type` is `Key`
and the `value_type` is `pair<const Key, T>`. -/
theorem multimap_keyType_valueType : Header.keyType .multimap Key T = Key ∧
    Header.valueType .multimap Key T = (Key × T) :=
  ⟨rfl, rfl⟩

/-- [set.overview]/2: for a `set<Key>` both the `key_type` and the
`value_type` are `Key`. -/
theorem set_keyType_valueType (T : Type) :
    Header.keyType .set Key T = Key ∧ Header.valueType .set Key T = Header.keyType .set Key T :=
  ⟨rfl, rfl⟩

/-- [multiset.overview]/2: for a `multiset<Key>` both the `key_type` and the
`value_type` are `Key`. -/
theorem multiset_keyType_valueType (T : Type) :
    Header.keyType .multiset Key T = Key ∧
      Header.valueType .multiset Key T = Header.keyType .multiset Key T :=
  ⟨rfl, rfl⟩

/-- The key of a `value_type` object: the first component of the pair for
`map` and `multimap`, the value itself for `set` and `multiset`. -/
def Header.keyOf : (h : Header) → (Key T : Type) → Header.valueType h Key T → Header.keyType h Key T
  | .map, Key, T, e => e.1
  | .multimap, Key, T, e => e.1
  | .set, Key, _, e => e
  | .multiset, Key, _, e => e

theorem Header.keyOf_map (Key T : Type) (e : Key × T) : Header.keyOf .map Key T e = e.1 := rfl

theorem Header.keyOf_set (Key T : Type) (e : Key) : Header.keyOf .set Key T e = e := rfl

/-- The model compares elements by exactly the key that `keyOf` extracts. -/
theorem MapState.keyOf_lt (Key T : Type) (c : Compare Key) (a b : Key × T) :
    c.lt (Header.keyOf .map Key T a) (Header.keyOf .map Key T b) = (c.induced T).lt a b := rfl

theorem SetState.keyOf_lt (Key T : Type) (c : Compare Key) (a b : Key) :
    c.lt (Header.keyOf .set Key T a) (Header.keyOf .set Key T b) = c.lt a b := rfl

/-! ### The associative container requirements table ([associative.reqmts]) -/

/-- The subject of a row of the requirements table of [associative.reqmts]/7:
the expression is written for a value of which kind of container. -/
inductive Subject : Type where
  /-- `a`: a value of type `X`, any associative container. -/
  | a
  /-- `a_uniq`: a value of type `X` when `X` supports unique keys. -/
  | a_uniq
  /-- `a_eq`: a value of type `X` when `X` supports equivalent keys. -/
  | a_eq
  /-- `a_tran`: a value of type `X` or `const X` whose `key_compare::is_transparent` is valid and denotes a type. -/
  | a_tran
  /-- `b`: a value of type `X` or `const X`. -/
  | b
  /-- `X(...)`: a constructor. -/
  | X
  deriving Repr, DecidableEq

/-- One row of the table in [associative.reqmts]/8: the expression as the draft
writes it, the member function it names and the kind of container it is written
for. -/
structure TableOp : Type where
  /-- The expression as the draft writes it, e.g. `a_uniq.insert(t)`. -/
  expr : String
  /-- The member function named by the expression; for the type rows and the
  constructor rows, the expression itself. -/
  member : String
  /-- The subject of the expression. -/
  subject : Subject
  deriving Repr, DecidableEq

/-- The family of a row: provided by every associative container, only by
containers with unique keys (`a_uniq`), or only by containers with equivalent
keys (`a_eq`). -/
inductive OpFamily : Type where
  /-- Every associative container. -/
  | common
  /-- `a_uniq` only. -/
  | uniqOnly
  /-- `a_eq` only. -/
  | eqOnly
  deriving Repr, DecidableEq

/-- A row written for `a_uniq` is a unique-key operation, a row written for
`a_eq` an equivalent-key operation, every other row is common. -/
def TableOp.family (op : TableOp) : OpFamily :=
  match op.subject with
  | .a_uniq => .uniqOnly
  | .a_eq => .eqOnly
  | _ => .common

/-- The rows of the table in [associative.reqmts]/8, in order: the six types,
the eight constructor expressions and the assignment `a = il`, and then the member functions. -/
def assocTableOps : List TableOp :=
  [ ⟨"key_type", "key_type", .X⟩, ⟨"mapped_type", "mapped_type", .X⟩,
    ⟨"value_type", "value_type", .X⟩, ⟨"key_compare", "key_compare", .X⟩,
    ⟨"value_compare", "value_compare", .X⟩, ⟨"node_type", "node_type", .X⟩,
    ⟨"X(c)", "X(c)", .X⟩, ⟨"X u = X(); X u;", "X u = X(); X u;", .X⟩,
    ⟨"X(i, j, c)", "X(i, j, c)", .X⟩, ⟨"X(i, j)", "X(i, j)", .X⟩,
    ⟨"X(from_range, rg, c)", "X(from_range, rg, c)", .X⟩,
    ⟨"X(from_range, rg)", "X(from_range, rg)", .X⟩,
    ⟨"X(il, c)", "X(il, c)", .X⟩, ⟨"X(il)", "X(il)", .X⟩,
    ⟨"a = il", "operator=", .a⟩,
    ⟨"b.key_comp()", "key_comp", .b⟩, ⟨"b.value_comp()", "value_comp", .b⟩,
    ⟨"a_uniq.emplace(args)", "emplace", .a_uniq⟩, ⟨"a_eq.emplace(args)", "emplace", .a_eq⟩,
    ⟨"a.emplace_hint(p, args)", "emplace_hint", .a⟩,
    ⟨"a_uniq.insert(t)", "insert", .a_uniq⟩, ⟨"a_eq.insert(t)", "insert", .a_eq⟩,
    ⟨"a.insert(p, t)", "insert", .a⟩, ⟨"a.insert(i, j)", "insert", .a⟩,
    ⟨"a.insert_range(rg)", "insert_range", .a⟩, ⟨"a.insert(il)", "insert", .a⟩,
    ⟨"a_uniq.insert(nh)", "insert", .a_uniq⟩, ⟨"a_eq.insert(nh)", "insert", .a_eq⟩,
    ⟨"a.insert(p, nh)", "insert", .a⟩,
    ⟨"a.extract(k)", "extract", .a⟩, ⟨"a_tran.extract(kx)", "extract", .a_tran⟩,
    ⟨"a.extract(q)", "extract", .a⟩,
    ⟨"a.merge(a2)", "merge", .a⟩,
    ⟨"a.erase(k)", "erase", .a⟩, ⟨"a_tran.erase(kx)", "erase", .a_tran⟩,
    ⟨"a.erase(q)", "erase", .a⟩, ⟨"a.erase(r)", "erase", .a⟩,
    ⟨"a.erase(q1, q2)", "erase", .a⟩,
    ⟨"a.clear()", "clear", .a⟩,
    ⟨"b.find(k)", "find", .b⟩, ⟨"a_tran.find(ke)", "find", .a_tran⟩,
    ⟨"b.count(k)", "count", .b⟩, ⟨"a_tran.count(ke)", "count", .a_tran⟩,
    ⟨"b.contains(k)", "contains", .b⟩, ⟨"a_tran.contains(ke)", "contains", .a_tran⟩,
    ⟨"b.lower_bound(k)", "lower_bound", .b⟩, ⟨"a_tran.lower_bound(kl)", "lower_bound", .a_tran⟩,
    ⟨"b.upper_bound(k)", "upper_bound", .b⟩, ⟨"a_tran.upper_bound(ku)", "upper_bound", .a_tran⟩,
    ⟨"b.equal_range(k)", "equal_range", .b⟩, ⟨"a_tran.equal_range(ke)", "equal_range", .a_tran⟩ ]

/-- The rows of the associative container requirements, as expressions. -/
def assocTableExprs : List String := List.map TableOp.expr assocTableOps

#guard assocTableExprs.length = 51
#guard assocTableExprs.take 6 == ["key_type", "mapped_type", "value_type", "key_compare", "value_compare", "node_type"]
#guard assocTableExprs[8]? == some "X(i, j, c)"
#guard assocTableExprs[14]? == some "a = il"
#guard assocTableExprs[19]? == some "a.emplace_hint(p, args)"
#guard assocTableExprs[28]? == some "a.insert(p, nh)"
#guard assocTableExprs[37]? == some "a.erase(q1, q2)"
#guard assocTableExprs[50]? == some "a_tran.equal_range(ke)"

/-- The rows of the table are pairwise distinct. -/
theorem assocTableOps_nodup : assocTableOps.Nodup := by decide

/-- Every row is written for its subject: `a_uniq.` / `a_eq.` / `a_tran.` / `b.`
rows have that subject, and no other row does. -/
theorem assocTableOps_subjects :
    (∀ op ∈ assocTableOps, op.subject = .a_uniq ↔ op.expr ∈
      ["a_uniq.emplace(args)", "a_uniq.insert(t)", "a_uniq.insert(nh)"]) ∧
    (∀ op ∈ assocTableOps, op.subject = .a_eq ↔ op.expr ∈
      ["a_eq.emplace(args)", "a_eq.insert(t)", "a_eq.insert(nh)"]) ∧
    (∀ op ∈ assocTableOps, op.subject = .a_tran ↔ op.expr ∈
      ["a_tran.extract(kx)", "a_tran.erase(kx)", "a_tran.find(ke)", "a_tran.count(ke)",
        "a_tran.contains(ke)", "a_tran.lower_bound(kl)", "a_tran.upper_bound(ku)",
        "a_tran.equal_range(ke)"]) ∧
    (∀ op ∈ assocTableOps, op.subject = .b ↔ op.expr ∈
      ["b.key_comp()", "b.value_comp()", "b.find(k)", "b.count(k)", "b.contains(k)",
        "b.lower_bound(k)", "b.upper_bound(k)", "b.equal_range(k)"]) := by
  decide

/-- Whether a class provides a row of the table: a unique-key class provides
the `a_uniq` rows and not the `a_eq` rows, an equivalent-key class the
reverse, and every class the common rows ([map.overview]/2,
[multimap.overview]/2, [set.overview]/2, [multiset.overview]/2). -/
def Header.provides (h : Header) (op : TableOp) : Bool :=
  match op.family with
  | .common => true
  | .uniqOnly => h.keySupport == .unique
  | .eqOnly => h.keySupport == .equivalent

theorem Header.provides_iff (h : Header) (op : TableOp) :
    h.provides op = true ↔
      (op.subject == .a_uniq → h.keySupport == .unique) ∧
        (op.subject == .a_eq → h.keySupport == .equivalent) := by
  cases op with
  | mk e m sub =>
    cases sub <;> simp [Header.provides, TableOp.family]

/-- [map.overview]/2: a `map` supports the `a_uniq` operations and not the
`a_eq` operations. -/
theorem Header.provides_map (op : TableOp) : Header.provides .map op = true ↔ op.subject ≠ .a_eq := by
  rw [Header.provides_iff]
  simp [Header.keySupport]

/-- [multimap.overview]/2: a `multimap` supports the `a_eq` operations and
not the `a_uniq` operations. -/
theorem Header.provides_multimap (op : TableOp) : Header.provides .multimap op = true ↔ op.subject ≠ .a_uniq := by
  rw [Header.provides_iff]
  simp [Header.keySupport]

/-- [set.overview]/2: a `set` supports the `a_uniq` operations and not the
`a_eq` operations. -/
theorem Header.provides_set (op : TableOp) : Header.provides .set op = true ↔ op.subject ≠ .a_eq := by
  rw [Header.provides_iff]
  simp [Header.keySupport]

/-- [multiset.overview]/2: a `multiset` supports the `a_eq` operations and
not the `a_uniq` operations. -/
theorem Header.provides_multiset (op : TableOp) : Header.provides .multiset op = true ↔ op.subject ≠ .a_uniq := by
  rw [Header.provides_iff]
  simp [Header.keySupport]

/-- The rows each class provides, as the draft writes them: all common rows
and the rows of its own family. -/
def Header.providedExprs (h : Header) : List String :=
  (assocTableOps.filter (fun op => h.provides op)).map TableOp.expr

/-- `map` and `set` provide the three `a_uniq` rows and no `a_eq` row. -/
theorem providedExprs_uniq (h : Header) (hu : h.keySupport = .unique) :
    (∀ op ∈ assocTableOps, h.provides op = true ↔ op.subject ≠ .a_eq) ∧
      ((assocTableOps.filter (fun op => h.provides op && op.subject == .a_uniq)).map TableOp.expr ==
        ["a_uniq.emplace(args)", "a_uniq.insert(t)", "a_uniq.insert(nh)"]) ∧
      (assocTableOps.filter (fun op => h.provides op && op.subject == .a_eq)) = [] := by
  have hd : h = .map ∨ h = .set := by cases h <;> simp_all [Header.keySupport]
  rcases hd with rfl | rfl <;> exact ⟨fun op _ => Header.provides_map op, by decide, by decide⟩

/-- `multimap` and `multiset` provide the three `a_eq` rows and no `a_uniq` row. -/
theorem providedExprs_eq (h : Header) (hu : h.keySupport = .equivalent) :
    (∀ op ∈ assocTableOps, h.provides op = true ↔ op.subject ≠ .a_uniq) ∧
      ((assocTableOps.filter (fun op => h.provides op && op.subject == .a_eq)).map TableOp.expr ==
        ["a_eq.emplace(args)", "a_eq.insert(t)", "a_eq.insert(nh)"]) ∧
      (assocTableOps.filter (fun op => h.provides op && op.subject == .a_uniq)) = [] := by
  have hd : h = .multimap ∨ h = .multiset := by cases h <;> simp_all [Header.keySupport]
  rcases hd with rfl | rfl <;> exact ⟨fun op _ => Header.provides_multimap op, by decide, by decide⟩

/-- No class supports both the `a_uniq` and the `a_eq` operations: for each
row written for `a_uniq` and each row written for `a_eq`, no class provides
both. -/
theorem Header.not_both_families (h : Header) (op op' : TableOp) (hop : op ∈ assocTableOps)
    (hop' : op' ∈ assocTableOps) (hs : op.subject = .a_uniq) (hs' : op'.subject = .a_eq) :
    h.provides op = true → h.provides op' = false := by
  simp only [Header.provides, TableOp.family, hs, hs']
  cases h <;> simp [Header.keySupport]

/-! ### Which members are described in the class subclauses -/

/-- The members of the requirements table ([associative.reqmts] and, for the
iterator, capacity, `swap`, `get_allocator` and destructor rows, the container
requirements it builds on). -/
def tableMembers : List String :=
  ["key_type", "mapped_type", "value_type", "key_compare", "value_compare", "node_type",
   "~map", "~multimap", "~set", "~multiset", "operator=", "get_allocator",
   "begin", "end", "cbegin", "cend", "rbegin", "rend", "crbegin", "crend",
   "empty", "size", "max_size",
   "clear", "insert", "insert_range", "emplace", "emplace_hint", "swap", "merge", "extract",
   "erase",
   "key_comp", "value_comp",
   "find", "count", "contains", "lower_bound", "upper_bound", "equal_range"]

/-- Every member function named by a row of the associative container
requirements is a member described by the tables. -/
theorem tableOp_members_in_tableMembers :
    ∀ op ∈ assocTableOps, op.subject == .X || op.member ∈ tableMembers := by
  decide

/-- The members described in the class subclauses because they are not in the
tables or have additional semantic information there ([map.overview]/2,
[multimap.overview]/2, [set.overview]/2, [multiset.overview]/2): the
constructors ([map.cons], [multimap.cons], [set.cons], [multiset.cons]) and,
for `map`, element access, `insert`, `try_emplace` and `insert_or_assign`
([map.access], [map.modifiers]); for `multimap` and `set`, `insert`
([multimap.modifiers], [set.modifiers]). -/
def Header.describedHere : Header → List String
  | .map => ["map", "operator[]", "at", "lookup", "insert", "try_emplace", "insert_or_assign"]
  | .multimap => ["multimap", "insert"]
  | .set => ["set", "insert"]
  | .multiset => ["multiset"]

/-- The members `map` describes that no table describes, so they must be
described here ([map.overview]/2). -/
theorem map_members_not_in_table :
    ∀ n ∈ ["operator[]", "at", "lookup", "try_emplace", "insert_or_assign"],
      n ∉ tableMembers ∧ n ∈ Header.describedHere .map := by
  decide

/-- The members described in a class subclause that the tables also describe:
for `map` and `set` only `insert` (its `P&&` / `K&&` overloads), which the
table describes generically, so the class subclause gives additional semantic
information; the constructors are described here although the table gives the
generic `X(...)` rows. -/
theorem describedHere_also_in_table :
    (∀ n ∈ Header.describedHere .map, n ∈ tableMembers ↔ n = "insert") ∧
    (∀ n ∈ Header.describedHere .set, n ∈ tableMembers ↔ n = "insert") ∧
    (∀ n ∈ Header.describedHere .multimap, n ∈ tableMembers ↔ n = "insert") ∧
    (∀ n ∈ Header.describedHere .multiset, n ∉ tableMembers) := by
  decide

/-! ### The model realises the `a_uniq` and the `a_eq` semantics -/

/-- `find(x) != end()` exactly when some element is equivalent to `x`: the
unique-key operations are defined in terms of this. -/
theorem Probe.find_lt_length_iff_equiv {α : Type} {c : Compare α} {p : Probe c} {l : List α}
    (h : NonDec c l) :
    p.find l < l.length ↔ ∃ e ∈ l, p.less e = false ∧ p.greater e = false := by
  constructor
  · intro hf
    have hc := (p.find_lt_length_iff h).mp hf
    rw [Probe.count] at hc
    have hlen : p.lowerBound l < l.length :=
      Nat.lt_of_lt_of_le (by omega) (p.upperBound_le_length l)
    cases hl : l[p.lowerBound l]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hl) (by omega)
    | some e =>
      exact ⟨e, List.mem_of_getElem? hl,
        p.lowerBound_le h _ e hl (Nat.le_refl _),
        p.lt_upperBound l _ e hl (by omega)⟩
  · intro ⟨e, he, hless, hgreater⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    have hlb : p.lowerBound l ≤ i := by
      apply Nat.not_lt.mp
      intro hlt
      rw [p.lt_lowerBound l i e hi hlt] at hless
      exact absurd hless (by decide)
    have hub : i < p.upperBound l := by
      apply Nat.not_le.mp
      intro hge
      rw [p.upperBound_le h i e hi hge] at hgreater
      exact absurd hgreater (by decide)
    have hc : 0 < p.count l := by
      show 0 < p.upperBound l - p.lowerBound l
      omega
    exact (p.find_lt_length_iff h).mpr hc

/-- [map.overview]/2: the model of `map` has the unique-key behaviour that the
`a_uniq` rows prescribe: `a_uniq.insert(t)` inserts iff no element with an
equivalent key is in the container. -/
theorem MapState.a_uniq_insert {x : Key × T} {s : MapState Key T} (h : s.Wf) :
    (s.insert x).2.inserted = true ↔ ∀ e ∈ s.elems, ¬ s.comp.Equiv e.1 x.1 := by
  have heq : ∀ e ∈ s.elems, ((keyProbe (s.comp.induced T) x).less e = false ∧
      (keyProbe (s.comp.induced T) x).greater e = false) ↔ s.comp.Equiv e.1 x.1 :=
    fun e _ => Iff.rfl
  constructor
  · intro hi
    have hf : ¬ ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length := by
      intro hf
      have hni := MapState.insert_notInserted_of_equiv (x := x) (s := s) hf
      rw [hni] at hi
      simp at hi
    exact fun e he hev => hf ((Probe.find_lt_length_iff_equiv h.nondec).mpr ⟨e, he, (heq e he).mp hev⟩)
  · intro hnone
    have hf : ¬ ((keyProbe (s.comp.induced T) x).find s.elems) < s.elems.length := by
      intro hf
      obtain ⟨e, he, hless, hgreater⟩ := (Probe.find_lt_length_iff_equiv h.nondec).mp hf
      exact hnone e he ((heq e he).mp ⟨hless, hgreater⟩)
    have hins := MapState.insert_inserted_of_notEquiv (x := x) (s := s) hf
    rw [hins]

/-- [set.overview]/2: the model of `set` has the unique-key behaviour that the
`a_uniq` rows prescribe. -/
theorem SetState.a_uniq_insert {x : Key} {s : SetState Key} (h : s.Wf) :
    (s.insert x).2.inserted = true ↔ ∀ e ∈ s.elems, ¬ s.comp.Equiv e x := by
  have heq : ∀ e ∈ s.elems, ((keyProbe s.comp x).less e = false ∧
      (keyProbe s.comp x).greater e = false) ↔ s.comp.Equiv e x :=
    fun e _ => Iff.rfl
  constructor
  · intro hi
    have hn : s.contains x = false := (SetState.insert_inserted_iff h).mp hi
    have hf : ¬ ((keyProbe s.comp x).find s.elems) < s.elems.length := by
      intro hf
      rw [SetState.contains, Probe.contains] at hn
      simp [hf] at hn
    exact fun e he hev => hf ((Probe.find_lt_length_iff_equiv h.nondec).mpr ⟨e, he, (heq e he).mp hev⟩)
  · intro hnone
    have hf : ¬ ((keyProbe s.comp x).find s.elems) < s.elems.length := by
      intro hf
      obtain ⟨e, he, hless, hgreater⟩ := (Probe.find_lt_length_iff_equiv h.nondec).mp hf
      exact hnone e he ((heq e he).mp ⟨hless, hgreater⟩)
    have hn : s.contains x = false := by
      rw [SetState.contains, Probe.contains]
      simp [hf]
    exact (SetState.insert_inserted_iff h).mpr hn

/-- [multimap.overview]/2: the model of `multimap` has the equivalent-key
behaviour that the `a_eq` rows prescribe: `a_eq.insert(t)` always inserts, so
the size grows by one. -/
theorem MultiMapState.a_eq_insert {x : Key × T} {s : MapState Key T} (h : s.WfMulti) :
    (MultiMapState.insert x s).1.WfMulti ∧ (MultiMapState.insert x s).1.size = s.size + 1 ∧
      (MultiMapState.insert x s).1.elems[(MultiMapState.insert x s).2]? = some x := by
  refine ⟨MultiMapState.insert_wf h, ?_, MultiMapState.insert_elem h⟩
  show ((insertMulti (s.comp.induced T) x s.elems).1).length = s.elems.length + 1
  exact insertMulti_length

/-- [multiset.overview]/2: the model of `multiset` has the equivalent-key
behaviour that the `a_eq` rows prescribe. -/
theorem SetState.a_eq_insert {x : Key} {s : SetState Key} (h : s.WfMulti) :
    (s.insertMulti x).1.WfMulti ∧ (s.insertMulti x).1.size = s.size + 1 ∧
      (s.insertMulti x).1.elems[(s.insertMulti x).2]? = some x := by
  refine ⟨s.insertMulti_wf h, ?_, s.insertMulti_elem⟩
  show ((_root_.CppStd.Containers.Part06.insertMulti s.comp x s.elems).1).length = s.elems.length + 1
  exact insertMulti_length

/-- [map.overview]/2: `map` provides the `a_uniq.insert(t)` row, not the
`a_eq.insert(t)` row, and its model has the corresponding semantics. -/
theorem Header.map_a_uniq_insert :
    Header.provides .map ⟨"a_uniq.insert(t)", "insert", .a_uniq⟩ = true ∧ Header.provides .map ⟨"a_eq.insert(t)", "insert", .a_eq⟩ = false ∧
      ∀ (Key T : Type) (x : Key × T) (s : MapState Key T), s.Wf →
        ((s.insert x).2.inserted = true ↔ ∀ e ∈ s.elems, ¬ s.comp.Equiv e.1 x.1) :=
  ⟨rfl, rfl, fun Key T x s h => MapState.a_uniq_insert h⟩

/-- [set.overview]/2: `set` provides the `a_uniq.insert(t)` row, not the
`a_eq.insert(t)` row, and its model has the corresponding semantics. -/
theorem Header.set_a_uniq_insert :
    Header.provides .set ⟨"a_uniq.insert(t)", "insert", .a_uniq⟩ = true ∧ Header.provides .set ⟨"a_eq.insert(t)", "insert", .a_eq⟩ = false ∧
      ∀ (Key : Type) (x : Key) (s : SetState Key), s.Wf →
        ((s.insert x).2.inserted = true ↔ ∀ e ∈ s.elems, ¬ s.comp.Equiv e x) :=
  ⟨rfl, rfl, fun Key x s h => SetState.a_uniq_insert h⟩

/-- [multimap.overview]/2: `multimap` provides the `a_eq.insert(t)` row, not
the `a_uniq.insert(t)` row, and its model always inserts. -/
theorem Header.multimap_a_eq_insert :
    Header.provides .multimap ⟨"a_eq.insert(t)", "insert", .a_eq⟩ = true ∧
      Header.provides .multimap ⟨"a_uniq.insert(t)", "insert", .a_uniq⟩ = false ∧
      ∀ (Key T : Type) (x : Key × T) (s : MapState Key T), s.WfMulti →
        ((MultiMapState.insert x s).1.WfMulti ∧ (MultiMapState.insert x s).1.size = s.size + 1) :=
  ⟨rfl, rfl, fun Key T x s h => ⟨(MultiMapState.a_eq_insert h).1, (MultiMapState.a_eq_insert h).2.1⟩⟩

/-- [multiset.overview]/2: `multiset` provides the `a_eq.insert(t)` row, not
the `a_uniq.insert(t)` row, and its model always inserts. -/
theorem Header.multiset_a_eq_insert :
    Header.provides .multiset ⟨"a_eq.insert(t)", "insert", .a_eq⟩ = true ∧
      Header.provides .multiset ⟨"a_uniq.insert(t)", "insert", .a_uniq⟩ = false ∧
      ∀ (Key : Type) (x : Key) (s : SetState Key), s.WfMulti →
        ((s.insertMulti x).1.WfMulti ∧ (s.insertMulti x).1.size = s.size + 1) :=
  ⟨rfl, rfl, fun Key x s h => ⟨(SetState.a_eq_insert h).1, (SetState.a_eq_insert h).2.1⟩⟩

/-! ### Iterators: the constexpr iterator requirements -/

/-- The operations a class provides to meet the bidirectional iterator
requirements ([input.iterators], [forward.iterators],
[bidirectional.iterators]). -/
inductive IteratorOp : Type where
  /-- `*a` -/
  | deref
  /-- `a->m` -/
  | arrow
  /-- `++r` -/
  | preInc
  /-- `r++` -/
  | postInc
  /-- `*r++` -/
  | derefPostInc
  /-- `--r` -/
  | preDec
  /-- `r--` -/
  | postDec
  /-- `*r--` -/
  | derefPostDec
  /-- `a == b` -/
  | eq
  /-- `a != b` -/
  | neq
  deriving Repr, DecidableEq

/-- An iterator type of one of this unit's containers, modelled by positions
into the element sequence: whether it is a constant iterator (its `*` yields
`const value_type&`), and which of its operations are `constexpr` functions. -/
structure Iterator (α : Type) : Type where
  /-- The elements the iterator range `[0, seq.length)` refers to. -/
  seq : List α
  /-- `true` for a constant iterator (`const_iterator`, and `iterator` of
  `set` and `multiset`, whose value type is the key type). -/
  constant : Bool
  /-- For each operation of the bidirectional iterator category, whether it
  is a `constexpr` function. -/
  constexpr : IteratorOp → Bool

/-- [iterator.requirements.general]/17: an iterator meets the *constexpr iterator
requirements* if all operations provided to meet iterator category
requirements are `constexpr` functions. -/
def MeetsConstexprIteratorRequirements (I : Iterator α) : Prop :=
  ∀ op, I.constexpr op = true

/-- `*r`: the element at the position, or nothing at `end()`. -/
def Iterator.deref (I : Iterator α) (i : Nat) : Option α := I.seq[i]?

/-- `++r` -/
def Iterator.preInc (_ : Iterator α) (i : Nat) : Nat := i + 1

/-- `--r` -/
def Iterator.preDec (_ : Iterator α) (i : Nat) : Nat := i - 1

/-- `r++`: returns the old iterator and moves on. -/
def Iterator.postInc (_ : Iterator α) (i : Nat) : Nat × Nat := (i, i + 1)

/-- `r--`: returns the old iterator and steps back. -/
def Iterator.postDec (_ : Iterator α) (i : Nat) : Nat × Nat := (i, i - 1)

/-- `r == s` -/
def Iterator.eq (_ : Iterator α) (i j : Nat) : Bool := i == j

/-- `r != s` -/
def Iterator.neq (I : Iterator α) (i j : Nat) : Bool := !I.eq i j

/-- An iterator is dereferenceable if it is not `end()`. -/
def Iterator.derefable (I : Iterator α) (i : Nat) : Bool := decide (i < I.seq.length)

/-- `*r` of a dereferenceable iterator is an element of the sequence. -/
theorem Iterator.deref_mem {I : Iterator α} {i : Nat} (hd : I.derefable i = true) {e : α}
    (he : I.deref i = some e) : e ∈ I.seq :=
  List.mem_of_getElem? he

/-- `*r` is `none` exactly at or past `end()`. -/
theorem Iterator.deref_eq_none_iff (I : Iterator α) (i : Nat) :
    I.deref i = none ↔ ¬ I.derefable i = true := by
  simp [Iterator.deref, Iterator.derefable]

/-- [forward.iterators]/4: `*r++` is `*r`. -/
theorem Iterator.deref_postInc (I : Iterator α) (i : Nat) :
    I.deref (I.postInc i).1 = I.deref i := rfl

/-- [bidirectional.iterators]/1: `*r--` is `*r`. -/
theorem Iterator.deref_postDec (I : Iterator α) (i : Nat) :
    I.deref (I.postDec i).1 = I.deref i := rfl

/-- [bidirectional.iterators]/1: `--(++r)` is `r`. -/
theorem Iterator.preDec_preInc (I : Iterator α) (i : Nat) : I.preDec (I.preInc i) = i := by
  simp [Iterator.preDec, Iterator.preInc]

/-- [bidirectional.iterators]/1: `++(--r)` is `r` whenever `r` is
decrementable, i.e. `0 < r`. -/
theorem Iterator.preInc_preDec (I : Iterator α) {i : Nat} (hi : 0 < i) :
    I.preInc (I.preDec i) = i := by
  simp only [Iterator.preInc, Iterator.preDec]
  omega

/-- `r == r`. -/
theorem Iterator.eq_refl (I : Iterator α) (i : Nat) : I.eq i i = true := by
  simp [Iterator.eq]

/-- `r != s` is the negation of `r == s`. -/
theorem Iterator.neq_iff (I : Iterator α) (i j : Nat) : I.neq i j = true ↔ I.eq i j = false := by
  simp [Iterator.neq]

/-- `r == s` implies `*r` and `*s` are the same element (or both `end()`). -/
theorem Iterator.deref_of_eq (I : Iterator α) {i j : Nat} (h : I.eq i j = true) :
    I.deref i = I.deref j := by
  simp only [Iterator.eq, beq_iff_eq] at h
  rw [h]

/-- Conversely, if the elements are distinct (as in a `map` or a `set`), equal
elements at two valid positions mean the positions are equal. -/
theorem Iterator.eq_of_deref (I : Iterator α) {i j : Nat} (hi : i < I.seq.length)
    (hj : j < I.seq.length) (hn : I.seq.Nodup) (h : I.deref i = I.deref j) : I.eq i j = true := by
  simp only [Iterator.eq, beq_iff_eq]
  exact (hn.getElem?_inj hi).mp h

/-- Iterating from `begin()` to `end()` passes every element: each element of
the sequence is `*r` for some position `r` in `[0, end()]`. -/
theorem Iterator.range_covers (I : Iterator α) : ∀ e ∈ I.seq, ∃ i, i ≤ I.seq.length ∧ I.deref i = some e := by
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact ⟨i, Nat.le_of_lt_succ (Nat.lt_succ_of_lt (List.getElem?_eq_some_iff.mp hi).1), hi⟩

/-- The `iterator` and `const_iterator` of a class of this unit: positions
into the element sequence. `const_iterator` is a constant iterator; for `set`
and `multiset`, whose value type is the key type, `iterator` is a constant
iterator too ([associative.reqmts.general]/6). -/
def Header.iterators (h : Header) (l : List (Header.valueType h Key T)) :
    Iterator (Header.valueType h Key T) × Iterator (Header.valueType h Key T) :=
  (⟨l, h == .set || h == .multiset, fun _ => true⟩, ⟨l, true, fun _ => true⟩)

/-- [map.overview]/3, [multimap.overview]/3, [set.overview]/3,
[multiset.overview]/3: the types `iterator` and `const_iterator` meet the
constexpr iterator requirements. -/
theorem Header.iterators_meet_constexpr (h : Header) (l : List (Header.valueType h Key T)) :
    MeetsConstexprIteratorRequirements (h.iterators l).1 ∧
      MeetsConstexprIteratorRequirements (h.iterators l).2 :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The iterators of `set` and `multiset` are both constant iterators; for
`map` and `multimap` only `const_iterator` is. -/
theorem Header.iterators_constant (h : Header) (l : List (Header.valueType h Key T)) :
    (h.iterators l).2.constant = true ∧
      ((h.iterators l).1.constant = true ↔ h = .set ∨ h = .multiset) := by
  refine ⟨rfl, ?_⟩
  cases h <;> simp [Header.iterators]

/-- `iterator` is convertible to `const_iterator` ([associative.reqmts.general]/6): both
iterate the same elements in the same order, so iteration through either
yields the elements of the state unchanged. -/
theorem Header.iterators_agree (h : Header) (l : List (Header.valueType h Key T)) (i : Nat) :
    (h.iterators l).1.deref i = (h.iterators l).2.deref i := rfl

/-- Whether `iterator` and `const_iterator` are the same type is unspecified
([associative.reqmts.general]/6): an implementation choice. Whatever the
choice, both types iterate the same elements, which is the constraint the
draft places on the choice. -/
structure IteratorTypeChoice (Key T : Type) (h : Header) : Type where
  /-- Whether `X::iterator` and `X::const_iterator` denote the same type. -/
  sameType : Bool
  /-- The element sequence both iterator types refer to. -/
  seq : List (Header.valueType h Key T)
  /-- The constraint: `iterator` and `const_iterator` have identical semantics. -/
  agree : ∀ i, (h.iterators (Key := Key) (T := T) seq).1.deref i = (h.iterators (Key := Key) (T := T) seq).2.deref i

/-- Both choices of `sameType` satisfy the constraint. -/
def IteratorTypeChoice.ofBool (Key T : Type) (h : Header) (l : List (Header.valueType h Key T)) (b : Bool) :
    IteratorTypeChoice Key T h := ⟨b, l, h.iterators_agree (Key := Key) (T := T) l⟩

/-- The iterators of an implementation choice are those of its sequence. -/
def IteratorTypeChoice.iterators (o : IteratorTypeChoice Key T h) :=
  h.iterators (Key := Key) (T := T) o.seq

/-- The iterators of every implementation choice meet the constexpr iterator
requirements. -/
theorem IteratorTypeChoice.meets_constexpr (o : IteratorTypeChoice Key T h) :
    MeetsConstexprIteratorRequirements o.iterators.1 ∧
      MeetsConstexprIteratorRequirements o.iterators.2 :=
  h.iterators_meet_constexpr (Key := Key) (T := T) o.seq

end CppStd.Containers.Part06
