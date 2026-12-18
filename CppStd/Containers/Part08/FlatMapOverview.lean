import CppStd.Containers.Part08.FlatMap

/-!
# [flat.map.overview]: the remaining paragraphs of the overview

`CppStd.Containers.Part08.FlatMap` models the state of a `flat_map`, its invariants
([flat.map.overview]/5), key uniqueness (/1) and the ill-formedness of mismatched
value types (/8). This file adds:

* /1: `flat_map::iterator` meets the `InputIterator` requirements and models the
  `random_access_iterator` concept, as a structure of operations and laws with an
  instance for the offset iterators of the model;
* /2: the requirement sets a `flat_map` meets, with the three exceptions (node handles,
  iterator invalidation, linear single-element insertion/erasure) as data plus theorems
  showing why each exception applies;
* /3–/4: which operations are described in [associative.reqmts] and which are
  re-described here;
* /6: restoration of the invariants when a member function exits via an exception;
* /7: the constraints on the underlying container types;
* /9, /10: the undefined behaviour of mismatched or unsorted/non-unique inputs;
* /11: the constexpr iterator requirements.
-/

namespace CppStd.Containers.Part08

open scoped List

namespace FlatMap

variable {K V : Type}

/-! ### Iterators ([flat.map.overview]/1, /11) -/

/-- The operations of an iterator meeting the `InputIterator` requirements and
modeling `random_access_iterator` ([iterator.concept.random.access]/2), as a
structure of operations with the draft's laws. Offsets past the end do not
denote an element, so `add`/`sub`/`inc` yield `none` when the resulting
position would be out of range. -/
structure RandomAccessIterator (It α : Type) where
  /-- `a + n` ([iterator.concept.random.access]). -/
  add : It → Nat → Option It
  /-- `a - n`. -/
  sub : It → Nat → Option It
  /-- `b - a`: the distance from `a` to `b`. -/
  dist : It → It → Int
  /-- `*a`: the element at the position (`none` at the end position). -/
  deref : It → Option α
  /-- `a == b`. -/
  eq : It → It → Bool
  /-- `(a + n) + m == a + (n + m)`. -/
  add_add : ∀ a n m, (add a n).bind (add · m) = add a (n + m)
  /-- `a + 0 == a`. -/
  add_zero : ∀ a, add a 0 = some a
  /-- `a + n == b` implies `b - n == a`. -/
  add_sub : ∀ a b n, add a n = some b → sub b n = some a
  /-- `b - n == a` implies `a + n == b`. -/
  sub_add : ∀ a b n, sub b n = some a → add a n = some b
  /-- If `a + n == b` then `b - a == n`. -/
  dist_add : ∀ a b n, add a n = some b → dist b a = n
  /-- Reflexivity of `==`. -/
  eq_refl : ∀ a, eq a a = true
  /-- Moving by a positive offset changes the position. -/
  add_ne : ∀ a n b, 0 < n → add a n = some b → eq a b = false

/-- `a[n]` is `*(a + n)` ([iterator.concept.random.access]/2). -/
def RandomAccessIterator.subscr (R : RandomAccessIterator It α) (a : It) (n : Nat) : Option α :=
  (R.add a n).bind R.deref

/-- An iterator meeting the `InputIterator` requirements ([iterator.concept.input]),
as the operations the `flat_map` overview names. -/
structure InputIterator (It α : Type) where
  deref : It → Option α
  inc : It → Option It
  eq : It → It → Bool
  eq_refl : ∀ a, eq a a = true
  inc_ne : ∀ a b, inc a = some b → eq a b = false

/-- A random access iterator is an input iterator (`++a` is `a + 1`). -/
def RandomAccessIterator.toInputIterator (R : RandomAccessIterator It α) : InputIterator It α :=
  { deref := R.deref, inc := (fun a => R.add a 1), eq := R.eq, eq_refl := R.eq_refl,
    inc_ne := fun a b h => R.add_ne a 1 b (Nat.lt_succ_self _) h }

/-- The iterator of a `flat_map` in this model: an offset into the map's
`containers c`, ranging from `begin()` (`off = 0`) to `end()` (`off = size()`). -/
structure FlatIter (K V : Type) where
  /-- The map the iterator points into. -/
  m : FlatMap K V
  /-- The offset from `begin()`, at most `size()` (the `end()` position). -/
  off : Nat
  hoff : off ≤ m.size
  deriving Repr

namespace FlatIter

/-- `begin()`. -/
def begin (m : FlatMap K V) : FlatIter K V := ⟨m, 0, Nat.zero_le _⟩
/-- `end()`. -/
def end' (m : FlatMap K V) : FlatIter K V := ⟨m, m.size, Nat.le_refl _⟩

/-- Every offset iterator is valid: `off ≤ size()`. -/
theorem valid (a : FlatIter K V) : a.off ≤ a.m.size := a.hoff

/-- `a + n`, `none` if the position is beyond `end()`. -/
def add (a : FlatIter K V) (n : Nat) : Option (FlatIter K V) :=
  if h : a.off + n ≤ a.m.size then some ⟨a.m, a.off + n, h⟩ else none

/-- `a - n`. -/
def sub (a : FlatIter K V) (n : Nat) : Option (FlatIter K V) :=
  if h : n ≤ a.off then some ⟨a.m, a.off - n, by have := a.hoff; omega⟩ else none

/-- `b - a`: the difference of the offsets. -/
def dist (b a : FlatIter K V) : Int := (b.off : Int) - a.off

/-- `*a`: the element (key, value) at the offset; `none` at `end()`. -/
def deref (a : FlatIter K V) : Option (K × V) :=
  match a.m.c.keys[a.off]?, a.m.values[a.off]? with
  | some k, some v => some (k, v)
  | _, _ => none

/-- `a == b`: same offset (into the same container). -/
def eq (a b : FlatIter K V) : Bool := decide (a.off = b.off)

theorem add_add (a : FlatIter K V) (n m : Nat) :
    (add a n).bind (add · m) = add a (n + m) := by
  obtain ⟨am, aoff, ah⟩ := a
  by_cases h1 : aoff + n ≤ am.size
  · by_cases h2 : aoff + n + m ≤ am.size
    · have h3 : aoff + (n + m) ≤ am.size := by omega
      simp only [add, dif_pos h1, dif_pos h2, dif_pos h3, Option.bind_some, Nat.add_assoc]
    · have h3 : ¬ aoff + (n + m) ≤ am.size := by omega
      simp only [add, dif_pos h1, Option.bind_some, dif_neg h2, dif_neg h3]
  · have h3 : ¬ aoff + (n + m) ≤ am.size := by omega
    simp only [add, dif_neg h1, dif_neg h3, Option.bind_none]

theorem add_zero (a : FlatIter K V) : add a 0 = some a := by
  obtain ⟨am, aoff, ah⟩ := a
  simp only [add, Nat.add_zero]
  rw [dif_pos ah]

theorem add_sub (a b : FlatIter K V) (n : Nat) (h : add a n = some b) : sub b n = some a := by
  by_cases h1 : a.off + n ≤ a.m.size
  · obtain ⟨am, aoff, ah⟩ := a
    obtain ⟨bm, boff, bh⟩ := b
    simp only [add, dif_pos h1, Option.some.injEq, FlatIter.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [sub]
    have hn : n ≤ aoff + n := Nat.le_add_left n aoff
    rw [dif_pos hn]
    simp only [Option.some.injEq, FlatIter.mk.injEq, Nat.add_sub_cancel]
  · simp only [add, dif_neg h1] at h; exact absurd h (by simp)

theorem sub_add (a b : FlatIter K V) (n : Nat) (h : sub b n = some a) : add a n = some b := by
  by_cases h1 : n ≤ b.off
  · obtain ⟨am, aoff, ah⟩ := a
    obtain ⟨bm, boff, bh⟩ := b
    simp only [sub, dif_pos h1, Option.some.injEq, FlatIter.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [add]
    have h1' : n ≤ boff := h1
    have hn : boff - n + n ≤ bm.size := by omega
    rw [dif_pos hn]
    simp only [Option.some.injEq, FlatIter.mk.injEq, Nat.sub_add_cancel h1]
  · simp only [sub, dif_neg h1] at h; exact absurd h (by simp)

theorem dist_add (a b : FlatIter K V) (n : Nat) (h : add a n = some b) : dist b a = n := by
  by_cases h1 : a.off + n ≤ a.m.size
  · obtain ⟨am, aoff, ah⟩ := a
    obtain ⟨bm, boff, bh⟩ := b
    simp only [add, dif_pos h1, Option.some.injEq, FlatIter.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [dist]
    omega
  · simp only [add, dif_neg h1] at h; exact absurd h (by simp)

theorem eq_refl (a : FlatIter K V) : eq a a = true := by simp [eq]

theorem add_ne (a b : FlatIter K V) (n : Nat) (hn : 0 < n) (h : add a n = some b) :
    eq a b = false := by
  by_cases h1 : a.off + n ≤ a.m.size
  · obtain ⟨am, aoff, ah⟩ := a
    obtain ⟨bm, boff, bh⟩ := b
    simp only [add, dif_pos h1, Option.some.injEq, FlatIter.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [eq]
    rw [decide_eq_false]
    omega
  · simp only [add, dif_neg h1] at h; exact absurd h (by simp)

end FlatIter

/-- [flat.map.overview]/1: `flat_map` supports iterators that meet the `InputIterator`
requirements and model the `random_access_iterator` concept. -/
def flatMapRandomAccess : RandomAccessIterator (FlatIter K V) (K × V) :=
  { add := FlatIter.add, sub := FlatIter.sub, dist := FlatIter.dist, deref := FlatIter.deref,
    eq := FlatIter.eq, add_add := FlatIter.add_add, add_zero := FlatIter.add_zero,
    add_sub := FlatIter.add_sub, sub_add := FlatIter.sub_add, dist_add := FlatIter.dist_add,
    eq_refl := FlatIter.eq_refl, add_ne := fun a n b hn h => FlatIter.add_ne a b n hn h }

/-- The `InputIterator` operations of `flat_map::iterator`. -/
def flatMapInput : InputIterator (FlatIter K V) (K × V) := flatMapRandomAccess.toInputIterator

/-- The element at an offset: the pair of the key and the value there, `none` if
either is missing (in particular at `end()`). -/
def FlatIter.pairOf (k : Option K) (v : Option V) : Option (K × V) :=
  match k, v with
  | some k, some v => some (k, v)
  | _, _ => none

/-- The element at offset `i` of a map: `deref` is `pairOf` of the two gets. -/
theorem FlatIter.deref_eq (m : FlatMap K V) (i : Nat) (hi : i ≤ m.size) :
    FlatIter.deref ⟨m, i, hi⟩ = FlatIter.pairOf (m.c.keys[i]?) (m.c.values[i]?) := rfl

/-- `a[n]` is `*(a + n)` for the offset iterators: the element at offset `off + n`. -/
theorem flatMap_subscr (m : FlatMap K V) (off n : Nat) (ho : off ≤ m.size) (h : off + n ≤ m.size) :
    flatMapRandomAccess.subscr ⟨m, off, ho⟩ n = FlatIter.pairOf (m.c.keys[off + n]?) (m.c.values[off + n]?) := by
  simp only [RandomAccessIterator.subscr, flatMapRandomAccess, FlatIter.add, dif_pos h,
    Option.bind_some]
  exact FlatIter.deref_eq m (off + n) h

/-- `*end()` is `none`: there is no element at offset `size()`. -/
theorem flatMap_end_deref (m : FlatMap K V) : flatMapRandomAccess.deref (FlatIter.end' m) = none := by
  simp only [flatMapRandomAccess, FlatIter.deref_eq, FlatIter.end']
  have hk : m.c.keys[m.size]? = none := by
    rw [List.getElem?_eq_none_iff, size]
    exact Nat.le_refl _
  rw [hk]
  simp only [FlatIter.pairOf]

/-- The zip of equally long lists: the element at an offset is the pair of the
elements at that offset. -/
theorem getElem?_zip_eq : ∀ (ks : List K) (vs : List V) (i : Nat), ks.length = vs.length →
    (ks.zip vs)[i]? = FlatIter.pairOf (ks[i]?) (vs[i]?) := by
  intro ks
  induction ks with
  | nil =>
      intro vs i _
      cases vs with
      | nil => cases i <;> rfl
      | cons v vs' => rfl
  | cons k ks' ih =>
      intro vs i hl
      cases vs with
      | nil => simp at hl
      | cons v vs' =>
          cases i with
          | zero => rfl
          | succ i' => exact ih vs' i' (by simpa using hl)

/-- [flat.map.overview]/5: with the first invariant (equal numbers of keys and values),
the element at an iterator's offset is the pair of the key and its associated value,
i.e. the element of the key/value sequence at that offset. -/
theorem flatMap_deref_toPairs {comp : K → K → Bool} {m : FlatMap K V} (h : Inv comp m) (i : Nat)
    (hi : i ≤ m.size) : flatMapRandomAccess.deref ⟨m, i, hi⟩ = (toPairs m)[i]? := by
  simp only [flatMapRandomAccess, FlatIter.deref_eq, toPairs]
  exact (getElem?_zip_eq m.c.keys m.c.values i h.1).symm

/-- `*a` at an offset below `size()` is the pair of the key and value there. -/
theorem flatMap_deref (m : FlatMap K V) (i : Nat) (hl : m.c.keys.length = m.c.values.length)
    (h : i < m.size) :
    flatMapRandomAccess.deref ⟨m, i, Nat.le_of_lt h⟩ =
      some (m.c.keys.get ⟨i, h⟩, m.c.values.get ⟨i, by rw [← hl]; exact h⟩) := by
  have hk : m.c.keys[i]? = some (m.c.keys.get ⟨i, h⟩) := List.getElem?_eq_getElem h
  have hv : m.c.values[i]? = some (m.c.values.get ⟨i, by rw [← hl]; exact h⟩) :=
    List.getElem?_eq_getElem (by rw [← hl]; exact h)
  simp only [flatMapRandomAccess, FlatIter.deref_eq, FlatIter.pairOf, hk, hv]

/-- [flat.map.overview]/11: the types `iterator` and `const_iterator` meet the
constexpr iterator requirements ([iterator.requirements.general]): the iterator type
is a literal type and its operations are constexpr functions. -/
structure ConstexprIterator (It α : Type) extends RandomAccessIterator It α where
  /-- The iterator type is a literal type ([basic.types.general]). -/
  isLiteralType : Bool
  /-- The iterator's operations, with their `constexpr`-ness ([iterator.requirements.general]/4). -/
  ops : List MemberDecl
  literal : isLiteralType = true
  ops_constexpr : ∀ d ∈ ops, d.isConstexpr = true

/-- [iterator.requirements.general]: an iterator type meets the constexpr iterator
requirements iff it is a literal type and all its operations are constexpr. -/
def meetsConstexprIteratorReqs (inst : ConstexprIterator It α) : Bool :=
  inst.isLiteralType && inst.ops.all (·.isConstexpr)

/-- The offset iterators' operations; all are constexpr, as their definitions are
plain functions on `Nat` and the (literal) element types. -/
def FlatIter.ops : List MemberDecl :=
  [{ kind := .member, name := "operator*", isConstexpr := true, isNoexcept := false, isConst := false,
     isTemplate := false, params := [] },
   { kind := .member, name := "operator++", isConstexpr := true, isNoexcept := false, isConst := false,
     isTemplate := false, params := [] },
   { kind := .member, name := "operator+=", isConstexpr := true, isNoexcept := false, isConst := false,
     isTemplate := false, params := ["difference_type"] },
   { kind := .member, name := "operator-=", isConstexpr := true, isNoexcept := false, isConst := false,
     isTemplate := false, params := ["difference_type"] },
   { kind := .member, name := "operator[]", isConstexpr := true, isNoexcept := false, isConst := false,
     isTemplate := false, params := ["difference_type"] },
   { kind := .member, name := "operator==", isConstexpr := true, isNoexcept := false, isConst := false,
     isTemplate := false, params := [] }]

theorem FlatIter.ops_constexpr : ∀ d ∈ FlatIter.ops, d.isConstexpr = true := by
  intro d h
  simp only [FlatIter.ops, List.mem_cons, List.not_mem_nil, false_or] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals first | rfl | exact absurd h (by simp)

/-- If `Key` and `T` are literal types, so is `FlatIter`, and its operations are all
constexpr: `iterator` meets the constexpr iterator requirements ([flat.map.overview]/11). -/
def flatMapConstexprIterator (kLiteral vLiteral : Bool) (hk : kLiteral = true) (hv : vLiteral = true) :
    ConstexprIterator (FlatIter K V) (K × V) :=
  { toRandomAccessIterator := flatMapRandomAccess,
    isLiteralType := kLiteral && vLiteral, ops := FlatIter.ops,
    literal := (by subst hk; subst hv; rfl),
    ops_constexpr := FlatIter.ops_constexpr }

/-- The `iterator` (and likewise `const_iterator`) of a `flat_map` instantiated with
literal key and mapped types meets the constexpr iterator requirements. -/
theorem flatMap_meetsConstexprIteratorReqs (kLiteral vLiteral : Bool) (hk : kLiteral = true) (hv : vLiteral = true) :
    meetsConstexprIteratorReqs (flatMapConstexprIterator (K := K) (V := V) kLiteral vLiteral hk hv) = true := by
  have h1 : (flatMapConstexprIterator (K := K) (V := V) kLiteral vLiteral hk hv).isLiteralType = true := by
    simp [flatMapConstexprIterator, hk, hv]
  have h2 : ((flatMapConstexprIterator (K := K) (V := V) kLiteral vLiteral hk hv).ops).all (·.isConstexpr) = true :=
    by rw [List.all_eq_true]; exact FlatIter.ops_constexpr
  unfold meetsConstexprIteratorReqs
  simp only [h1, h2, Bool.true_and]

/-- A non-literal element type or a non-constexpr operation fails the requirements. -/
theorem meetsConstexprIteratorReqs_of_not_literal {inst : ConstexprIterator It α} (h : inst.isLiteralType = false) :
    meetsConstexprIteratorReqs inst = false := by
  unfold meetsConstexprIteratorReqs
  rw [h, Bool.false_and]

theorem meetsConstexprIteratorReqs_of_not_constexpr {inst : ConstexprIterator It α} (d : MemberDecl)
    (hd : d ∈ inst.ops) (h : d.isConstexpr = false) : meetsConstexprIteratorReqs inst = false := by
  unfold meetsConstexprIteratorReqs
  rw [Bool.eq_false_iff]
  intro hall
  simp only [Bool.and_eq_true] at hall
  obtain ⟨_, hall2⟩ := hall
  have hall3 := hall2
  rw [List.all_eq_true] at hall3
  rw [hall3 d hd] at h
  simp at h

/-! ### Requirement sets ([flat.map.overview]/2) -/

/-- The sets of container requirements named in [flat.map.overview]/2. -/
inductive Reqs where
  /-- [container.reqmts] -/
  | container
  /-- [container.rev.reqmts] -/
  | reversibleContainer
  /-- [container.opt.reqmts] -/
  | optionalContainer
  /-- [associative.reqmts] -/
  | associativeContainer
  /-- The node handle requirements of [associative.reqmts] ([container.node]). -/
  | nodeHandles
  /-- The iterator invalidation requirements of [container.reqmts] /
  [associative.reqmts] (iterators remain valid on insertion). -/
  | iteratorInvalidation
  /-- The complexity requirements of [associative.reqmts] for single-element
  insertion and erasure (logarithmic). -/
  | singleElementComplexity
  /-- [container.alloc.reqmts] -/
  | allocatorAware
  deriving Repr, DecidableEq, Inhabited

/-- [flat.map.overview]/2: `flat_map` meets the requirements of a container, of a
reversible container, the optional container requirements and the requirements of an
associative container, except for the requirements related to node handles, those
related to iterator invalidation, and the complexity of single-element insertion and
erasure. The note: it does not meet the additional requirements of an
allocator-aware container. -/
def meetsReq : Reqs → Bool
  | .container => true
  | .reversibleContainer => true
  | .optionalContainer => true
  | .associativeContainer => true
  | .nodeHandles => false
  | .iteratorInvalidation => false
  | .singleElementComplexity => false
  | .allocatorAware => false

/-- The exception 1: `flat_map` declares no node type and no operation taking a
node handle (the synopsis declares neither `node_type` nor `insert(node_type&&)`). -/
def noNodeHandleDecls : Bool :=
  !(synopsis.map (·.name)).contains "node_type" &&
    !(synopsis.any (fun d => d.params.any (· == "node_type&&")))

/-- The exception 1 holds for the synopsis of [flat.map.defn]. -/
theorem noNodeHandleDecls_spec : noNodeHandleDecls = true := by
  simp [noNodeHandleDecls, synopsis]

/-- The iterator invalidation requirement of [container.reqmts]: an iterator to an
element of the container keeps denoting that element after an insertion. -/
def preservesIteratorsOnInsert (comp : K → K → Bool) : Prop :=
  ∀ (m : FlatMap K V) (k : K) (v : V) (i : Nat) (e : K × V),
    (toPairs m)[i]? = some e → (toPairs (emplace comp k v m).1)[i]? = some e

/-- The exception 2: `flat_map` does not meet the iterator invalidation requirements.
Inserting an element before the position of an existing iterator shifts the
subsequent elements, so the iterator now denotes a different element. -/
theorem not_preservesIteratorsOnInsert :
    ¬ preservesIteratorsOnInsert (K := Int) (V := String) ltK := by
  intro h
  have h0 : (toPairs (mkSortedUnique [(1 : Int)] ["a"]))[0]? = some (1, "a") := by decide
  have h1 := h (mkSortedUnique [(1 : Int)] ["a"]) 0 "z" 0 (1, "a") h0
  have h2 : (toPairs (emplace ltK 0 "z" (mkSortedUnique [(1 : Int)] ["a"])).1)[0]? = some (0, "z") := by
    decide
  rw [h2] at h1
  simp at h1

/-! #### The exception 3: linear complexity of single-element insertion and erasure -/

/-- Cost model of a single-element insertion (including the hinted overloads, which
use the same insertion): the search for the insertion position plus the number of
elements moved to make room, plus the construction of the new element. -/
def insertCost (comp : K → K → Bool) (k : K) (m : FlatMap K V) : Nat :=
  upperBound comp k m.c.keys + (m.size - upperBound comp k m.c.keys) + 1

/-- Cost of a single-element erasure at the position found by the search: the
search plus the number of elements moved to close the gap. -/
def eraseCost (comp : K → K → Bool) (k : K) (m : FlatMap K V) : Nat :=
  upperBound comp k m.c.keys + (m.size - upperBound comp k m.c.keys)

/-- [flat.map.overview]/2: the time complexity of the operations that insert or erase
a single element is linear (in `size()`), including the ones that take an insertion
position iterator (whose cost is the same, `emplaceHint = emplace`). -/
theorem insertCost_linear (comp : K → K → Bool) (k : K) (m : FlatMap K V) :
    insertCost comp k m = m.size + 1 := by
  have h := upperBound_le comp k m.c.keys
  simp only [insertCost, size]; omega

theorem eraseCost_linear (comp : K → K → Bool) (k : K) (m : FlatMap K V) :
    eraseCost comp k m = m.size := by
  have h := upperBound_le comp k m.c.keys
  simp only [eraseCost, size]; omega

/-- The hinted insertion (`emplace_hint`, `insert(hint, value)`) has the cost of the
unhinted one in this model. -/
theorem emplaceHint_eq_emplace (comp : K → K → Bool) (hint : Nat) (k : K) (v : V) (m : FlatMap K V) :
    emplaceHint comp hint k v m = emplace comp k v m := rfl

/-! ### Operations described here ([flat.map.overview]/3–/4) -/

/-- [flat.map.overview]/3: for a `flat_map<Key, T>` the `key_type` is `Key` and the
`value_type` is `pair<Key, T>`. -/
theorem keyType_valueType : (synopsis[0]?.map (·.name), synopsis[2]?.map (·.name)) =
    (some "key_type", some "value_type") := by rfl

/-- The `a_uniq` operations of [associative.reqmts] that `flat_map` supports and that
are fully described there ([flat.map.overview]/3). -/
def aUniqOps : List String :=
  ["begin", "end", "cbegin", "cend", "rbegin", "rend", "crbegin", "crend", "empty", "size", "max_size",
   "key_comp", "value_comp", "find", "count", "contains", "lower_bound", "upper_bound", "equal_range",
   "operator==", "operator<=>", "swap", "clear"]

/-- The operations for which [flat.map.defn] provides additional semantic
information beyond [associative.reqmts] ([flat.map.overview]/4). -/
def additionalSemanticsOps : List String :=
  ["insert", "emplace", "emplace_hint", "try_emplace", "insert_or_assign", "insert_range", "erase",
   "extract", "replace", "at", "lookup", "operator[]"]

/-- [flat.map.overview]/4: a description is provided here only for an operation that is
not described in the requirement sets, or for which there is additional semantic information. -/
def describedHere (d : MemberDecl) : Bool :=
  additionalSemanticsOps.contains d.name ∨ !aUniqOps.contains d.name

/-- The member functions of the synopsis that are described neither here nor as
`a_uniq` operations: assignment from an initializer list and the two accessors of
the underlying containers, which [flat.map.defn] describes in its synopsis only. -/
def otherOps : List String := ["operator=", "keys", "values"]

/-- Every member function of the synopsis is either described here (with additional
semantics or because it is not an `a_uniq` operation) or is one of the `a_uniq`
operations (described in [associative.reqmts]) or the remaining synopsis-only members. -/
theorem describedHere_all :
    (synopsis.filter (fun d => decide (d.kind = .member))).all
      (fun d => describedHere d || (aUniqOps ++ otherOps).contains d.name) = true := by
  decide

/-- The declaration of `empty()` as it appears in the synopsis. -/
def emptyDecl : MemberDecl :=
  { kind := .member, name := "empty", isConstexpr := true, isNoexcept := true, isConst := true,
    isTemplate := false, params := [] }

/-- The declaration of `erase(const key_type&)` as it appears in the synopsis. -/
def eraseDecl : MemberDecl :=
  { kind := .member, name := "erase", isConstexpr := false, isNoexcept := false, isConst := false,
    isTemplate := false, params := ["const key_type&"] }

/-- The declaration of `extract() &&` as it appears in the synopsis. -/
def extractDecl : MemberDecl :=
  { kind := .member, name := "extract", isConstexpr := false, isNoexcept := false, isConst := false,
    isTemplate := false, params := [] }

/-- `empty()` is an `a_uniq` operation without additional semantics: it is not
described here. -/
theorem describedHere_empty : describedHere emptyDecl = false := by
  simp [describedHere, aUniqOps, additionalSemanticsOps, emptyDecl]

/-- `erase` has additional semantic information (its linear complexity, /2): it is
described here even though it is an `a_uniq` operation. -/
theorem describedHere_erase : describedHere eraseDecl = true := by
  simp [describedHere, additionalSemanticsOps, eraseDecl]

/-- `extract` and `replace` are not `a_uniq` operations: they are described here. -/
theorem describedHere_extract : describedHere extractDecl = true := by
  simp [describedHere, aUniqOps, additionalSemanticsOps, extractDecl]

/-! ### Restoration of the invariants on exceptions ([flat.map.overview]/6) -/

/-- The outcome of a member function that may exit via an exception: the state of the
object argument after the call, and either the result or the exception. -/
structure Outcome (K V ε α : Type) where
  /-- The object argument (`*this`) after the call. -/
  argAfter : FlatMap K V
  /-- The result, or the exception the call exited with. -/
  result : Except ε α
  deriving Inhabited

/-- The outcome of a member function with two `flat_map` arguments (the move
constructor and the move assignment operator). -/
structure Outcome2 (K V ε α : Type) where
  /-- The moved-to object (`*this`) after the call. -/
  dstAfter : FlatMap K V
  /-- The moved-from object after the call. -/
  srcAfter : FlatMap K V
  /-- The result, or the exception. -/
  result : Except ε α
  deriving Inhabited

/-- Whether the call exited via an exception. -/
def threw (r : Except ε α) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

/-- [flat.map.overview]/6: if a member function exits via an exception, the
invariants of the object argument are restored (the argument satisfies them
again, given it satisfied them before the call). -/
def Restores (comp : K → K → Bool) (f : FlatMap K V → Outcome K V ε α) : Prop :=
  ∀ m : FlatMap K V, Inv comp m → threw (f m).result = true → Inv comp (f m).argAfter

/-- [flat.map.overview]/6: for the move constructor and move assignment operator,
the invariants of both arguments are restored. -/
def Restores2 (comp : K → K → Bool) (f : FlatMap K V → Outcome2 K V ε α) : Prop :=
  ∀ m : FlatMap K V, Inv comp m → threw (f m).result = true →
    Inv comp (f m).dstAfter ∧ Inv comp (f m).srcAfter

/-- An operation that never throws in this model (the draft leaves allocation
failures to the implementation) restores the invariants on exception vacuously,
and keeps them on normal exit. -/
theorem restores_of_ok (comp : K → K → Bool) (f : FlatMap K V → Outcome K V ε α)
    (h : ∀ m, threw (f m).result = false) : Restores comp f := by
  intro m _ hi
  rw [h m] at hi; simp [threw] at hi

/-- The invariants of `*this` after `emplace` on normal exit ([flat.map.modifiers]
does not restore anything: no exception is modelled). -/
theorem emplace_inv (H : StrictWeakOrder comp) {m : FlatMap K V} (h : Inv comp m) (k : K) (v : V) :
    Inv comp (emplace comp k v m).1 := by
  cases hf : findEquiv comp k m.c.keys with
  | none =>
      have hne : ∀ k' ∈ m.c.keys, keyEquiv comp k k' = false := findEquiv_eq_none_iff.mp hf
      simp only [emplace, find, hf]
      have hle : upperBound comp k m.c.keys ≤ m.c.values.length := by
        rw [← h.1]; exact upperBound_le comp k m.c.keys
      refine ⟨by
        simp only [insertAt, List.length_insertIdx_of_le_length hle, insertOrd_length]
        rw [h.1], insertOrd_sorted H h.2 k hne⟩
  | some i => simpa only [emplace, find, hf] using h

/-- The outcome of `emplace` as a member function that may allocate. -/
def emplaceOutcome (ε : Type) (comp : K → K → Bool) (k : K) (v : V) (m : FlatMap K V) :
    Outcome K V ε (Nat × Bool) :=
  ⟨(emplace comp k v m).1, .ok (emplace comp k v m).2⟩

theorem emplaceOutcome_normal (ε : Type) (comp : K → K → Bool) (k : K) (v : V) (m : FlatMap K V) :
    threw (emplaceOutcome ε comp k v m).result = false := rfl

/-- [flat.map.overview]/6 for `emplace`: the invariants hold for the object argument
after the call, on normal exit ([flat.map.modifiers]) as well as when an exception
is modelled. -/
theorem emplaceOutcome_inv (H : StrictWeakOrder comp) (m : FlatMap K V) (h : Inv comp m) :
    Inv comp (emplaceOutcome ε comp k v m).argAfter := emplace_inv H h k v

theorem emplace_restores : Restores comp (fun m => emplaceOutcome ε comp k v m) := by
  apply restores_of_ok
  intro m; exact emplaceOutcome_normal ε comp k v m

/-- The move constructor `flat_map(flat_map&&)` as a member function with a failure
point: the implementation moves the elements one at a time, and the move of the
`t`-th element may exit via an exception. `movedFrom` is the state of the source
after a normal exit (an unspecified valid state, [container.move.reqmts]); on an
exception the destination is emptied and the source is left as it was, which
restores the invariants of both arguments. -/
def moveCtor (ε : Type) [Inhabited ε] (fail : Option Nat) (movedFrom : FlatMap K V) (m : FlatMap K V) :
    Outcome2 K V ε Unit :=
  match fail with
  | none => ⟨m, movedFrom, .ok ()⟩
  | some _ => ⟨(default : FlatMap K V), m, .error (Inhabited.default : ε)⟩

/-- The move constructor restores the invariants of both arguments when it exits via
an exception. -/
theorem moveCtor_restores [Inhabited ε] (comp : K → K → Bool) (fail : Option Nat) (movedFrom : FlatMap K V) :
    Restores2 comp (moveCtor ε fail movedFrom) := by
  intro m hm hr
  cases fail with
  | none => simp [moveCtor, threw] at hr
  | some t =>
      have h2 : threw (moveCtor ε (some t) movedFrom m).result = true := rfl
      rw [h2] at hr
      simp only [moveCtor, Outcome2.mk.injEq]
      exact ⟨inv_default comp, hm⟩

/-- The note of /6: restoration can result in the `flat_map` being emptied (the
destination, on an exception, is the empty map, which satisfies the invariants). -/
theorem moveCtor_exception_empties [Inhabited ε] (comp : K → K → Bool) (t : Nat) (movedFrom m : FlatMap K V) :
    threw (moveCtor ε (some t) movedFrom m).result = true ∧
      (moveCtor ε (some t) movedFrom m).dstAfter = default ∧ Inv comp (moveCtor ε (some t) movedFrom m).dstAfter :=
  ⟨rfl, rfl, inv_default comp⟩

/-- On a normal exit the destination is the source's former value and the source is
in the given valid state; both satisfy the invariants. -/
theorem moveCtor_normal (comp : K → K → Bool) [Inhabited ε] {movedFrom : FlatMap K V}
    (h : Inv comp movedFrom) (m : FlatMap K V) (hm : Inv comp m) :
    threw (moveCtor ε none movedFrom m).result = false ∧
      Inv comp (moveCtor ε none movedFrom m).dstAfter ∧ Inv comp (moveCtor ε none movedFrom m).srcAfter := by
  refine ⟨rfl, hm, h⟩

/-! ### Underlying container types ([flat.map.overview]/7) -/

/-- The facts about a candidate underlying container type `C` that /7 requires. -/
structure ContainerFacts where
  /-- The container's name. -/
  name : String
  /-- `C` meets the sequence container requirements ([sequence.reqmts]). -/
  isSequenceContainer : Bool
  /-- `C::iterator` meets the `RandomAccessIterator` requirements. -/
  randomAccessIterator : Bool
  /-- `C::size()` does not exit via an exception. -/
  sizeNoexcept : Bool
  /-- `C::max_size()` does not exit via an exception. -/
  maxSizeNoexcept : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [flat.map.overview]/7: a type `C` can be used to instantiate `flat_map` iff it
meets the sequence container requirements, `C::iterator` meets the `RandomAccessIterator`
requirements, and `C::size` and `C::max_size` do not exit via an exception. -/
def ContainerFacts.usable (c : ContainerFacts) : Bool :=
  c.isSequenceContainer && c.randomAccessIterator && c.sizeNoexcept && c.maxSizeNoexcept

theorem ContainerFacts.usable_iff (c : ContainerFacts) :
    c.usable = true ↔ c.isSequenceContainer = true ∧ c.randomAccessIterator = true ∧
      c.sizeNoexcept = true ∧ c.maxSizeNoexcept = true := by
  simp only [ContainerFacts.usable, Bool.and_eq_true, Bool.and_assoc]

/-- If `C` is not a sequence container it cannot be used. -/
theorem ContainerFacts.not_usable_of_not_sequence (c : ContainerFacts) (h : c.isSequenceContainer = false) :
    c.usable = false := by simp only [ContainerFacts.usable, h, Bool.false_and]

/-- `vector<T>`. -/
def vectorFacts : ContainerFacts :=
  { name := "vector", isSequenceContainer := true, randomAccessIterator := true, sizeNoexcept := true,
    maxSizeNoexcept := true }

/-- `deque<T>`. -/
def dequeFacts : ContainerFacts :=
  { name := "deque", isSequenceContainer := true, randomAccessIterator := true, sizeNoexcept := true,
    maxSizeNoexcept := true }

/-- `vector<bool>`: the note of /7 — it is not a sequence container (its elements
are packed bits, not `bool` objects). -/
def vectorBoolFacts : ContainerFacts :=
  { name := "vector<bool>", isSequenceContainer := false, randomAccessIterator := true, sizeNoexcept := true,
    maxSizeNoexcept := true }

/-- `vector` and `deque` can be used. -/
theorem vector_usable : vectorFacts.usable = true := rfl
theorem deque_usable : dequeFacts.usable = true := rfl
/-- `vector<bool>` cannot be used. -/
theorem vectorBool_not_usable : vectorBoolFacts.usable = false := rfl

/-! ### Undefined behaviour of malformed inputs ([flat.map.overview]/9, /10) -/

/-- [flat.map.overview]/9: the effect of calling a constructor taking both
`key_container_type` and `mapped_container_type` arguments with containers of different
sizes is undefined. -/
def twoContainerCtorBehavior (ks : List K) (vs : List V) : BehaviorClass :=
  if ks.length = vs.length then .defined else .undefined

theorem twoContainerCtorBehavior_undefined {ks : List K} {vs : List V} (h : ks.length ≠ vs.length) :
    twoContainerCtorBehavior ks vs = .undefined := by
  simp only [twoContainerCtorBehavior, if_neg h]

theorem twoContainerCtorBehavior_defined {ks : List K} {vs : List V} (h : ks.length = vs.length) :
    twoContainerCtorBehavior ks vs = .defined := by
  simp only [twoContainerCtorBehavior, if_pos h]

/-- Non-strict sortedness: each element is not greater than its successor
(`!compare(next, previous)`). -/
def nonDecreasing (comp : K → K → Bool) : List K → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => !comp b a && nonDecreasing comp (b :: l)

/-- No two adjacent elements are equivalent (no equal elements, in a sorted list). -/
def noEquivAdj (comp : K → K → Bool) : List K → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => !keyEquiv comp a b && noEquivAdj comp (b :: l)

/-- Each element is less than its successor. -/
def increasing (comp : K → K → Bool) : List K → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => comp a b && increasing comp (b :: l)

theorem head_lemma (H : StrictWeakOrder comp) (a b : K) :
    (!comp b a && !keyEquiv comp a b) = comp a b := by
  simp only [keyEquiv, Bool.not_and, Bool.not_not]
  cases h1 : comp a b with
  | true => rw [StrictWeakOrder.asymm H h1]; rfl
  | false => cases comp b a <;> rfl

theorem increasing_iff {comp : K → K → Bool} {l : List K} :
    increasing comp l = true ↔ StrictSorted comp l := by
  induction l with
  | nil => exact ⟨fun _ => StrictSorted.nil, fun _ => rfl⟩
  | cons a l ih =>
      cases l with
      | nil => exact ⟨fun _ => StrictSorted.one a, fun _ => rfl⟩
      | cons b l =>
          rw [increasing, Bool.and_eq_true, ih]
          constructor
          · rintro ⟨h, hs⟩; exact StrictSorted.cons a h hs
          · intro hs
            match hs with
            | StrictSorted.cons _ h hs => exact ⟨h, hs⟩

/-- For a strict weak order, a sequence is sorted with no equal elements iff every
element is less than its successor. -/
theorem nonDecreasing_noEquiv_iff {comp : K → K → Bool} (H : StrictWeakOrder comp) :
    ∀ l : List K, (nonDecreasing comp l && noEquivAdj comp l) = increasing comp l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b l =>
          change ((!comp b a && nonDecreasing comp (b :: l)) && (!keyEquiv comp a b &&
              noEquivAdj comp (b :: l))) = (comp a b && increasing comp (b :: l))
          simp only [Bool.and_assoc, Bool.and_left_comm]
          rw [ih, ← Bool.and_assoc, head_lemma H a b]

/-- The inputs of a `sorted_unique_t` constructor, insertion or `replace`: a pair of
containers, or a range of key/value pairs. -/
inductive SortedUniqueInput (K V : Type) where
  /-- `flat_map(sorted_unique_t, key_cont, mapped_cont, comp)` / `replace(key_cont, mapped_cont)`. -/
  | conts (ks : List K) (vs : List V)
  /-- `flat_map(sorted_unique_t, first, last, comp)`, `insert(sorted_unique_t, first, last)`,
  `insert_range(sorted_unique_t, rg)`, `insert(sorted_unique_t, il)`. -/
  | range (items : List (K × V))
  deriving Repr

/-- [flat.map.overview]/10: the condition on an input passed with a `sorted_unique_t`
argument: it is sorted with respect to `key_comp()` and contains no equal elements. -/
def sortedUniqueOk (comp : K → K → Bool) : SortedUniqueInput K V → Bool
  | .conts ks vs => decide (ks.length = vs.length) && nonDecreasing comp ks && noEquivAdj comp ks
  | .range items => nonDecreasing comp (items.map Prod.fst) && noEquivAdj comp (items.map Prod.fst)

/-- [flat.map.overview]/10: the effect of calling a member function that takes a
`sorted_unique_t` argument with a container, containers or range that is not sorted
with respect to `key_comp()` or that contains equal elements is undefined (and, by
/9, so is a pair of containers of different sizes). -/
def sortedUniqueBehavior (comp : K → K → Bool) (i : SortedUniqueInput K V) : BehaviorClass :=
  if sortedUniqueOk comp i then .defined else .undefined

theorem sortedUniqueBehavior_eq_defined_iff (comp : K → K → Bool) (i : SortedUniqueInput K V) :
    sortedUniqueBehavior comp i = .defined ↔ sortedUniqueOk comp i = true := by
  simp [sortedUniqueBehavior]

theorem sortedUniqueBehavior_eq_undefined_iff (comp : K → K → Bool) (i : SortedUniqueInput K V) :
    sortedUniqueBehavior comp i = .undefined ↔ sortedUniqueOk comp i = false := by
  simp [sortedUniqueBehavior]

/-- An unsorted pair of containers: undefined. -/
theorem sortedUniqueBehavior_conts_unsorted (comp : K → K → Bool) (ks : List K) (vs : List V)
    (h : nonDecreasing comp ks = false) : sortedUniqueBehavior comp (.conts ks vs) = .undefined := by
  rw [sortedUniqueBehavior_eq_undefined_iff]; simp [sortedUniqueOk, h]

/-- A pair of containers with equal keys: undefined. -/
theorem sortedUniqueBehavior_conts_equal (comp : K → K → Bool) (ks : List K) (vs : List V)
    (h : noEquivAdj comp ks = false) : sortedUniqueBehavior comp (.conts ks vs) = .undefined := by
  rw [sortedUniqueBehavior_eq_undefined_iff]; simp [sortedUniqueOk, h]

/-- A pair of containers of different sizes: undefined. -/
theorem sortedUniqueBehavior_conts_size (comp : K → K → Bool) (ks : List K) (vs : List V)
    (h : ks.length ≠ vs.length) : sortedUniqueBehavior comp (.conts ks vs) = .undefined := by
  rw [sortedUniqueBehavior_eq_undefined_iff]; simp [sortedUniqueOk, h]

/-- An unsorted range: undefined. -/
theorem sortedUniqueBehavior_range_unsorted (comp : K → K → Bool) (items : List (K × V))
    (h : nonDecreasing comp (items.map Prod.fst) = false) :
    sortedUniqueBehavior comp (.range items) = .undefined := by
  rw [sortedUniqueBehavior_eq_undefined_iff]; simp [sortedUniqueOk, h]

/-- A range containing equal keys: undefined. -/
theorem sortedUniqueBehavior_range_equal (comp : K → K → Bool) (items : List (K × V))
    (h : noEquivAdj comp (items.map Prod.fst) = false) :
    sortedUniqueBehavior comp (.range items) = .undefined := by
  rw [sortedUniqueBehavior_eq_undefined_iff]; simp [sortedUniqueOk, h]

/-- The condition of /10 on a pair of containers, rephrased for a strict weak order:
equal sizes and strictly increasing keys. -/
theorem sortedUniqueOk_conts_iff (H : StrictWeakOrder comp) (ks : List K) (vs : List V) :
    sortedUniqueOk comp (.conts ks vs) = (decide (ks.length = vs.length) && increasing comp ks) := by
  simp only [sortedUniqueOk, Bool.and_assoc, nonDecreasing_noEquiv_iff H ks]

/-- The condition of /10 on a range, rephrased for a strict weak order. -/
theorem sortedUniqueOk_range_iff (H : StrictWeakOrder comp) (items : List (K × V)) :
    sortedUniqueOk comp (.range items) = increasing comp (items.map Prod.fst) := by
  simp only [sortedUniqueOk, nonDecreasing_noEquiv_iff H (items.map Prod.fst)]

/-- A strictly increasing (sorted, unique) pair of containers is a valid `sorted_unique_t`
argument: the behavior is defined. -/
theorem sortedUniqueBehavior_conts_increasing (H : StrictWeakOrder comp) (ks : List K) (vs : List V)
    (hl : ks.length = vs.length) (hs : StrictSorted comp ks) :
    sortedUniqueBehavior comp (.conts ks vs) = .defined := by
  rw [sortedUniqueBehavior_eq_defined_iff, sortedUniqueOk_conts_iff H]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hl, increasing_iff.mpr hs⟩

/-- A strictly increasing (sorted, unique) range is a valid `sorted_unique_t` argument. -/
theorem sortedUniqueBehavior_range_increasing (H : StrictWeakOrder comp) {items : List (K × V)}
    (hs : StrictSortedP comp items) :
    sortedUniqueBehavior comp (.range items) = .defined := by
  rw [sortedUniqueBehavior_eq_defined_iff, sortedUniqueOk_range_iff H]
  exact increasing_iff.mpr (StrictSortedP_map hs)

/-- Conversely, a defined `sorted_unique_t` call on containers yields a map
satisfying the invariants ([flat.map.cons]/2 initializes `c` directly). -/
theorem sortedUnique_conts_inv (H : StrictWeakOrder comp) (ks : List K) (vs : List V)
    (h : sortedUniqueBehavior comp (.conts ks vs) = .defined) : Inv comp (mkSortedUnique ks vs) := by
  rw [sortedUniqueBehavior_eq_defined_iff, sortedUniqueOk_conts_iff H] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hl, hi⟩ := h
  exact ⟨of_decide_eq_true hl, increasing_iff.mp (of_decide_eq_true hi)⟩

/-- Likewise a defined `sorted_unique_t` call on a range yields a map satisfying the
invariants ([flat.map.cons] `insert(sorted_unique, first, last)`). -/
theorem sortedUnique_range_inv (H : StrictWeakOrder comp) (items : List (K × V))
    (h : sortedUniqueBehavior comp (.range items) = .defined) : Inv comp (mkIterSortedUnique items) := by
  rw [sortedUniqueBehavior_eq_defined_iff, sortedUniqueOk_range_iff H] at h
  exact mkIterSortedUnique_inv comp (increasing_iff.mp (of_decide_eq_true h))

/-! ### Checks -/

section OverviewChecks
open FlatMap

/-- `less<int>`. -/
def ltI : Int → Int → Bool := fun a b => decide (a < b)

theorem ltI_swo : StrictWeakOrder ltI := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; simp [ltI]
  · intro a b c h1 h2
    simp only [ltI, decide_eq_true_eq] at h1 h2
    show decide (a < c) = true
    exact decide_eq_true (by omega)
  · intro a b c h
    simp only [ltI, Bool.not_eq_true, decide_eq_false_iff_not] at h
    constructor
    · show decide (a < c) = false
      exact decide_eq_false (by omega)
    · show decide (c < a) = false
      exact decide_eq_false (by omega)

-- Iterators: the offset iterator of a three-element map.
def m3 : FlatMap Int String := mkSortedUnique [1, 2, 3] ["a", "b", "c"]

example : (flatMapRandomAccess.add (FlatIter.begin m3) 3).map (·.off) = some 3 := by decide
example : (flatMapRandomAccess.add (FlatIter.begin m3) 3).map (·.m) = some m3 := rfl
example : flatMapRandomAccess.add (FlatIter.begin m3) 4 = none := by decide
example : (flatMapRandomAccess.sub (FlatIter.end' m3) 2).map (·.off) = some 1 := by decide
example : flatMapRandomAccess.dist (FlatIter.end' m3) (FlatIter.begin m3) = 3 := rfl
example : flatMapRandomAccess.deref (FlatIter.begin m3) = some (1, "a") := by decide
example : flatMapRandomAccess.deref (FlatIter.end' m3) = none := by decide
example : (flatMapRandomAccess.add (FlatIter.begin m3) 2).bind flatMapRandomAccess.deref = some (3, "c") := by
  decide
example : flatMapRandomAccess.subscr (FlatIter.begin m3) 1 = some (2, "b") := by decide
example : flatMapInput.inc (FlatIter.begin m3) = flatMapRandomAccess.add (FlatIter.begin m3) 1 := rfl
#guard flatMapInput.eq (FlatIter.begin m3) (FlatIter.begin m3)
#guard meetsConstexprIteratorReqs (flatMapConstexprIterator (K := Int) (V := String) true true rfl rfl)

-- Requirement sets: /2.
#guard meetsReq .container && meetsReq .reversibleContainer && meetsReq .optionalContainer
#guard meetsReq .associativeContainer
#guard !(meetsReq .nodeHandles || meetsReq .iteratorInvalidation || meetsReq .singleElementComplexity)
#guard !(meetsReq .allocatorAware)
#guard noNodeHandleDecls
#guard insertCost ltI 2 m3 == 4
#guard eraseCost ltI 2 m3 == 3
#guard describedHere emptyDecl == false && describedHere eraseDecl && describedHere extractDecl

-- Exceptions: /6.
#guard threw (emplaceOutcome Exception ltI 0 "z" m3).result == false
#guard (moveCtor Exception (some 1) default m3).result == Except.error Exception.outOfRange
#guard (moveCtor Exception (some 1) default m3).dstAfter.size == 0
#guard (moveCtor Exception none default m3).dstAfter.keys == m3.keys

-- Underlying containers: /7.
#guard vectorFacts.usable && dequeFacts.usable && !vectorBoolFacts.usable

-- Undefined behaviour: /9, /10.
#guard twoContainerCtorBehavior [1, 2] ["a", "b"] == .defined
#guard twoContainerCtorBehavior [1, 2] ["a"] == .undefined
#guard sortedUniqueBehavior ltI (.conts [1, 2, 3] ["a", "b", "c"]) == .defined
#guard sortedUniqueBehavior ltI (.conts [2, 1] ["a", "b"]) == .undefined
#guard sortedUniqueBehavior ltI (.conts [1, 1] ["a", "b"]) == .undefined
#guard sortedUniqueBehavior ltI (.conts [1] ["a", "b"]) == .undefined
#guard sortedUniqueBehavior ltI (.range [(1, "a"), (3, "c")]) == .defined
#guard sortedUniqueBehavior ltI (.range [(3, "c"), (1, "a")]) == .undefined
#guard sortedUniqueBehavior ltI (.range [(1, "a"), (1, "b")]) == .undefined
#guard nonDecreasing ltI [1, 1, 2]
#guard !(noEquivAdj ltI [1, 1, 2])
#guard increasing ltI [1, 2, 3]

end OverviewChecks

end FlatMap

end CppStd.Containers.Part08
