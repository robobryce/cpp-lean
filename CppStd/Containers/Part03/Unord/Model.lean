import CppStd.Core

/-!
# Unordered associative containers: the model ([unord.req.general])

The abstract state of an unordered associative container `X` (paragraphs 3–10 of
[unord.req.general]) is a list of *equivalent-key groups* in iteration order,
a bucket count, a maximum load factor, the hash function and key equality
predicate objects, the allocator, and a fresh-element counter.

* An element is a value together with an identity (`Elem.id`). Identities
  stand for the element objects: "pointers and references to an element"
  remain valid exactly as long as the identity is in the container.
* An iterator is `some id` (dereferenceable) or `none` (`end()`). The state
  records which iterators are still valid (`UState.iters`); operations
  invalidate them as [unord.req.general] prescribes.
-/

namespace CppStd.Containers.Part03

/-! ## Maximum load factor -/

/-- `z` ([unord.req.general]/10: "denotes a value of type `float`"): the maximum
load factor, a positive number ([unord.req.general] `b.max_load_factor()`). It is
modelled as the positive rational `num / den`. -/
structure LoadFactor where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den
  deriving Repr

namespace LoadFactor

/-- `n / z` rounded up, as in `a.rehash(ceil(n / a.max_load_factor()))`. -/
def divCeil (n : Nat) (z : LoadFactor) : Nat := (n * z.den + z.num - 1) / z.num

/-- `n ≤ z · B`: the load factor `n / B` is at most `z`. -/
def mulGe (z : LoadFactor) (n B : Nat) : Prop := n * z.den ≤ B * z.num

instance (z : LoadFactor) (n B : Nat) : Decidable (z.mulGe n B) :=
  Nat.decLe _ _

/-- Rounding up is sound: a bucket count of at least `ceil(n / z)` keeps `n`
elements at load factor at most `z`. -/
theorem divCeil_mul_ge (z : LoadFactor) (n : Nat) : n * z.den ≤ z.divCeil n * z.num := by
  have h := Nat.lt_div_mul_add (a := n * z.den + z.num - 1) (b := z.num) z.num_pos
  have h2 : z.divCeil n = (n * z.den + z.num - 1) / z.num := rfl
  rw [h2] at *
  omega

/-- Hence a bucket count `B` with `B ≥ ceil(n / z)` keeps `n` elements at load
factor at most `z`. -/
theorem mulGe_of_le_divCeil {z : LoadFactor} {n B : Nat} (h : z.divCeil n ≤ B) :
    z.mulGe n B := by
  apply Nat.le_trans (divCeil_mul_ge z n)
  exact Nat.mul_le_mul_right _ h

/-- `z · B` is monotone in `B`. -/
theorem mulGe_mono {z : LoadFactor} {n B B' : Nat} (h : z.mulGe n B) (hB : B ≤ B') :
    z.mulGe n B' := Nat.le_trans h (Nat.mul_le_mul_right _ hB)

/-- `z · B` is monotone in `n`. -/
theorem mulGe_of_le {z : LoadFactor} {n n' B : Nat} (h : z.mulGe n' B) (hn : n ≤ n') :
    z.mulGe n B := Nat.le_trans (Nat.mul_le_mul_right _ hn) h

end LoadFactor

/-! ## Hash function and key equality predicate -/

/-- The parameter objects `Hash` and `Pred` of an unordered associative
container ([unord.req.general]/3): `hash` acts as a hash function for values of
type `Key`, `eq` induces an equivalence relation on `Key`. -/
structure HashPred (K : Type u) where
  /-- The container's object of type `Hash`, denoted `hash` ([unord.req.general]/4):
  the *hash function* of the container. -/
  hash : K → Nat
  /-- The container's object of type `Pred`, denoted `pred` ([unord.req.general]/4):
  the *key equality predicate* of the container. -/
  eq : K → K → Bool
  /-- `Pred` is an equivalence relation: reflexive ([unord.req.general], `X::key_equal`). -/
  refl : ∀ k, eq k k = true
  /-- Equivalence relation: `pred(k1, k2)` and `pred(k2, k1)` agree
  ([unord.req.general]/5 "considered equivalent if pred(k1, k2) is valid and returns true"). -/
  symm : ∀ k1 k2, eq k1 k2 = eq k2 k1
  /-- Equivalence relation: transitive. -/
  trans : ∀ k1 k2 k3, eq k1 k2 = true → eq k2 k3 = true → eq k1 k3 = true

/-- [unord.req.general]/5: if `k1` and `k2` are equivalent, the container's hash
function shall return the same value for both. -/
def HashAgrees (K : Type u) (hash : K → Nat) (eq : K → K → Bool) : Prop :=
  ∀ k1 k2, eq k1 k2 = true → hash k1 = hash k2

/-- [unord.req.general]/5, last two sentences: for any two keys in the
container `pred(k1, k2)` always returns the same value, and for any key `k`
in a container `hash(k)` always returns the same value. -/
def HashPredStable (K : Type u) (hash : K → Nat) (eq : K → K → Bool) : Prop :=
  ∀ k1 k2, ∃ c, ∀ (_ : True), eq k1 k2 = c ∧ hash k1 = hash k1

namespace HashPred

/-- `k1` and `k2` are *equivalent*: the key equality predicate returns `true`
([unord.req.general]/5). -/
def Equiv (p : HashPred K) (k1 k2 : K) : Prop := p.eq k1 k2 = true

instance (p : HashPred K) (k1 k2 : K) : Decidable (p.Equiv k1 k2) := by
  unfold Equiv; infer_instance

theorem Equiv.refl (p : HashPred K) (k : K) : p.Equiv k k := p.refl k

theorem Equiv.symm (p : HashPred K) {k1 k2 : K} (h : p.Equiv k1 k2) : p.Equiv k2 k1 := by
  unfold Equiv at h ⊢; rw [p.symm]; exact h

theorem Equiv.trans (p : HashPred K) {k1 k2 k3 : K} (h1 : p.Equiv k1 k2) (h2 : p.Equiv k2 k3) :
    p.Equiv k1 k3 := p.trans k1 k2 k3 h1 h2

/-- Not equivalent: `pred(k1, k2)` is `false`. -/
def NotEquiv (p : HashPred K) (k1 k2 : K) : Prop := p.eq k1 k2 = false

theorem equiv_or_notEquiv (p : HashPred K) (k1 k2 : K) : p.Equiv k1 k2 ∨ p.NotEquiv k1 k2 := by
  cases h : p.eq k1 k2 with
  | true => exact Or.inl h
  | false => exact Or.inr h

/-- [unord.req.general]/5: a hash function that agrees with equivalence. -/
def Agrees (p : HashPred K) : Prop := HashAgrees K p.hash p.eq

/-- The hash predicate objects `Hash` and `Pred` of a container, with the
"shall" of [unord.req.general]/5 discharged. -/
structure ValidHashPred (K : Type u) extends HashPred K where
  agrees : HashAgrees K hash eq

end HashPred

/-! ## Elements, groups, iterators, state -/

/-- An element of the container: a value of `value_type` with an identity
standing for the element object. -/
structure Elem (V : Type u) where
  /-- Identity of the element object (unique within a container). -/
  id : Nat
  /-- The stored value. -/
  value : V
  deriving Repr

/-- An *equivalent-key group* ([unord.req.general]/6): all elements with keys
equivalent to `key`, contiguous in the iteration order. -/
structure KeyGroup (K V : Type u) where
  /-- A representative key of the group. -/
  key : K
  /-- The elements, in iteration order. -/
  elems : List (Elem V)
  deriving Repr

/-- An iterator: `some id` refers to the element with identity `id`, `none` is
`end()`. -/
abbrev Iter := Option Nat

/-- The abstract state of an unordered associative container `X` whose key
type is `K`, mapped/value type `V`, and allocator type `A`. -/
structure UState (A K V : Type u) where
  /-- The elements, as equivalent-key groups in iteration order
  ([unord.req.general]/6, /9). -/
  groups : List (KeyGroup K V)
  /-- `bucket_count()`: the number of buckets. -/
  bucketCount : Nat
  /-- The maximum load factor. -/
  maxLF : LoadFactor
  /-- The container's `Hash` and `Pred` objects (`hash_function()`, `key_eq()`). -/
  hp : HashPred K
  /-- `key_type` of each `value_type` object: `Key` for sets, `first` for maps
  ([unord.req.general]/7). -/
  keyOf : V → K
  /-- The allocator (`get_allocator()`). -/
  alloc : A
  /-- Counter for fresh element identities. -/
  nextId : Nat
  /-- The iterators to the container that are still valid (derefenceable ones;
  `end()` is always valid). -/
  iters : List Iter

namespace UState

/-- `hash_function()` -/
abbrev hash (s : UState A K V) : K → Nat := s.hp.hash
/-- `key_eq()` -/
abbrev eq (s : UState A K V) : K → K → Bool := s.hp.eq
/-- The key of an element. -/
abbrev key (s : UState A K V) (e : Elem V) : K := s.keyOf e.value

/-- All elements in iteration order ([unord.req.general]/6). -/
def elems (s : UState A K V) : List (Elem V) := s.groups.flatMap (·.elems)

/-- The identity of every element in the container: the "pointers and
references to elements" that are valid. -/
def ids (s : UState A K V) : List Nat := s.elems.map (·.id)

/-- `size()` -/
def size (s : UState A K V) : Nat := s.elems.length

/-- `empty()` -/
def empty (s : UState A K V) : Bool := s.groups.isEmpty

/-- The equivalent-key group whose key is equivalent to `k`, if any
(`equal_range(k)`). -/
def group? (s : UState A K V) (k : K) : Option (KeyGroup K V) :=
  s.groups.find? (fun g => s.eq g.key k)

/-- `count(k)`: the number of elements with key equivalent to `k`
([unord.req.general] `b.count(k)`). -/
def count (s : UState A K V) (k : K) : Nat := s.elems.countP (fun e => s.eq (s.key e) k)

/-- `find(k)`: an iterator to an element with key equivalent to `k`, or `end()`. -/
def find (s : UState A K V) (k : K) : Iter :=
  (s.group? k).bind (·.elems.head?) |>.map (·.id)

/-- `contains(k)`: equivalent to `find(k) != end()`. -/
def contains (s : UState A K V) (k : K) : Bool := s.find k != none

/-- The index in `groups` of the group of `k`. -/
def groupIdx? (s : UState A K V) (k : K) : Option Nat :=
  s.groups.findIdx? (fun g => s.eq g.key k)

/-- Whether an element's key is not equivalent to `k`. -/
def nonMatch (s : UState A K V) (k : K) (e : Elem V) : Bool := !s.eq (s.key e) k

/-- The elements with keys equivalent to `k`. -/
def withKey (s : UState A K V) (k : K) : List (Elem V) := s.elems.filter (fun e => s.eq (s.key e) k)

/-- The position of the first element of the group of `k` in `elems`: the
number of elements before the first one with an equivalent key. -/
def rangeStart (s : UState A K V) (k : K) : Nat := (s.elems.takeWhile (s.nonMatch k)).length

/-- The position just past the last element of the group of `k`. -/
def rangeEnd (s : UState A K V) (k : K) : Nat := s.rangeStart k + s.count k

/-- `equal_range(k)`: the positions `[rangeStart, rangeEnd)` of all elements with
keys equivalent to `k`, or `(end, end)` if there are none. -/
def equalRange (s : UState A K V) (k : K) : Nat × Nat := (s.rangeStart k, s.rangeEnd k)

/-- The elements in the range `equal_range(k)`. -/
def equalElems (s : UState A K V) (k : K) : List (Elem V) :=
  (s.elems.drop (s.rangeStart k)).take (s.count k)

/-- The position of the element with identity `id` in `elems`, if any. -/
def posOf? (s : UState A K V) (id : Nat) : Option Nat := s.elems.findIdx? (·.id == id)

/-- The position of an iterator, `size()` for `end()`. -/
def posOrEnd (s : UState A K V) (it : Iter) : Nat := (it.bind (s.posOf? ·)).getD s.size

/-- An iterator is valid in `s` when `end()` or referring to an element that
is still in the container (the iterator has not been invalidated). -/
def validIter (s : UState A K V) (it : Iter) : Prop :=
  match it with
  | none => True
  | some id => id ∈ s.ids ∧ it ∈ s.iters

/-- The value an iterator refers to. -/
def deref (s : UState A K V) (it : Iter) : Option V :=
  match it with
  | none => none
  | some id => s.elems.find? (·.id == id) |>.map (·.value)

/-- The iterator immediately following `q` prior to an erasure ([unord.req.general]
`a.erase(q)`) or `end()`. -/
def next (s : UState A K V) : Iter → Iter
  | none => none
  | some id =>
    match s.posOf? id with
    | some p => (s.elems[p + 1]?).map (·.id)
    | none => none

/-- The bucket index in which elements with key `k` are found
([unord.req.general]/9 "keys with the same hash code appear in the same bucket"). -/
def bucketOf (s : UState A K V) (k : K) : Nat := s.hash k % s.bucketCount

/-- The groups whose elements are in bucket `n`. -/
def bucketGroups (s : UState A K V) (n : Nat) : List (KeyGroup K V) :=
  s.groups.filter (fun g => s.bucketOf g.key == n)

/-- The elements of bucket `n`, in iteration order. -/
def bucketElems (s : UState A K V) (n : Nat) : List (Elem V) := s.bucketGroups n |>.flatMap (·.elems)

/-- `bucket_size(n)`: the number of elements in the `n`th bucket. -/
def bucketSize (s : UState A K V) (n : Nat) : Nat := (s.bucketElems n).length

/-- `b.begin(n)`: an iterator to the first element in bucket `n`. -/
def bucketBegin (s : UState A K V) (n : Nat) : Iter := (s.bucketElems n).head? |>.map (·.id)

/-- `b.end(n)`: the past-the-end value for bucket `n`. -/
def bucketEnd (_s : UState A K V) (_n : Nat) : Iter := none

/-- `load_factor()`: the average number of elements per bucket, as a rational
`size / bucket_count`. -/
def loadFactor (s : UState A K V) : Nat × Nat := (s.size, s.bucketCount)

/-- The load factor is at most the maximum load factor: `size / B ≤ z`. -/
def underMaxLoad (s : UState A K V) : Prop := s.maxLF.mulGe s.size s.bucketCount

/-- The bucket count satisfies the postcondition of `rehash(n)`
([unord.req.general] `a.rehash(n)`). -/
def RehashPost (s : UState A K V) (n : Nat) : Prop :=
  s.underMaxLoad ∧ n ≤ s.bucketCount

/-- [unord.req.general] "insert ... shall not affect the validity of iterators if
`(N + n) <= z * B`", with `N = s.size`, `B = s.bucketCount`, `z = s.maxLF`. -/
def iteratorsPreservedIf (s : UState A K V) (n : Nat) : Prop :=
  s.maxLF.mulGe (s.size + n) s.bucketCount

end UState

/-! ## Well-formedness of a state -/

/-- The invariants every state of an unordered associative container satisfies
([unord.req.general]/5, /6, /9): every group is non-empty and consists of
elements whose keys are equivalent to the group key; distinct groups have
non-equivalent keys; element identities are unique; bucket count is positive;
the hash function agrees with the equivalence. -/
structure UState.WF (s : UState A K V) : Prop where
  /-- Groups are non-empty and homogeneous. -/
  groups_hom : ∀ g ∈ s.groups, g.elems ≠ [] ∧ ∀ e ∈ g.elems, s.eq (s.key e) g.key = true
  /-- Distinct groups have non-equivalent keys, so equivalent-key groups partition
  the elements. -/
  groups_disj : ∀ g1 ∈ s.groups, ∀ g2 ∈ s.groups, g1 ≠ g2 → s.eq g1.key g2.key = false
  /-- Element identities are unique. -/
  ids_nodup : s.ids.Nodup
  /-- `bucket_count() > 0` (the precondition of `b.bucket(k)`). -/
  buckets_pos : 0 < s.bucketCount
  /-- The hash function agrees with key equivalence ([unord.req.general]/5). -/
  agrees : HashAgrees K s.hp.hash s.hp.eq
  /-- Every element identity is below the fresh-identity counter. -/
  ids_lt_next : ∀ id ∈ s.ids, id < s.nextId

/-! ## The four containers, unique and equivalent keys -/

/-- The four unordered associative containers the library provides
([unord.req.general]/1). -/
inductive UnordKind where
  | unorderedSet
  | unorderedMap
  | unorderedMultiset
  | unorderedMultimap
  deriving Repr, DecidableEq, Inhabited

namespace UnordKind

/-- [unord.req.general]/1: the library provides these four containers. -/
def all : List UnordKind :=
  [.unorderedSet, .unorderedMap, .unorderedMultiset, .unorderedMultimap]

/-- Whether the container associates a mapped type `T` with `Key`
([unord.req.general]/3, /7). -/
def hasMappedType : UnordKind → Bool
  | .unorderedMap | .unorderedMultimap => true
  | _ => false

/-- The `value_type` ([unord.req.general]/7): the key type for the sets,
`pair<const Key, T>` for the maps. -/
inductive ValueType (K T : Type u) where
  /-- `Key`: `unordered_set` and `unordered_multiset`. -/
  | key (k : K)
  /-- `pair<const Key, T>`: `unordered_map` and `unordered_multimap`. -/
  | pair (k : K) (t : T)

/-- A container supports *unique keys* if it may contain at most one element for
each key; otherwise it supports *equivalent keys* ([unord.req.general]/6). -/
inductive KeySupport where
  | unique
  | equivalent
  deriving Repr, DecidableEq, Inhabited

/-- [unord.req.general]/6: `unordered_set` and `unordered_map` support unique
keys; `unordered_multiset` and `unordered_multimap` support equivalent keys. -/
def keySupport : UnordKind → KeySupport
  | .unorderedSet | .unorderedMap => .unique
  | .unorderedMultiset | .unorderedMultimap => .equivalent

/-- Whether the value type is the same as the key type ([unord.req.general]/7,
/8). -/
def valueIsKey : UnordKind → Bool
  | .unorderedSet | .unorderedMultiset => true
  | _ => false

/-- [unord.req.general]/6: in containers with unique keys each equivalent-key
group has one element. -/
def UniqueKeys (s : UState A K V) : Prop := ∀ g ∈ s.groups, g.elems.length = 1

/-- [unord.req.general]/8: where the value type is the same as the key type,
`iterator` and `const_iterator` are both constant iterators. -/
def iteratorIsConstant (k : UnordKind) : Bool := k.valueIsKey

end UnordKind

/-! ## Iterator traits -/

/-- Iterator categories ([iterator.concepts]). -/
inductive IteratorCategory where
  | input | output | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

/-- At least the forward iterator category ([unord.req.general] "are of at
least the forward iterator category"). -/
def IteratorCategory.atLeastForward : IteratorCategory → Bool
  | .input | .output => false
  | _ => true

/-- The properties of an iterator type that [unord.req.general] constrains:
category, value type, difference type, pointer and reference types
([iterator.types]). -/
structure IteratorTraits (V : Type u) where
  /-- `iterator_category` / `iterator_concept`: forward or stronger. -/
  category : IteratorCategory
  /-- `value_type`. -/
  valueType : Type u
  /-- Whether the iterator is a constant iterator (dereference yields a
  const-qualified reference) ([iterator.requirements.const.iterator]). -/
  constant : Bool

/-! ## Node handles -/

/-- A `node_type` object: a specialization of the exposition-only *node-handle*
class template ([container.node]) owning at most one element of an unordered
associative container; `none` is an empty node handle. -/
abbrev Node (V : Type u) := Option (Elem V)

/-- An empty node handle. -/
def Node.empty : Node V := none

/-- `nh.empty()`. -/
def Node.isEmpty (nh : Node V) : Bool := nh.isNone

/-- `nh.key()`: the key of the owned element. -/
def Node.key (keyOf : V → K) (nh : Node V) : Option K := nh.map (fun e => keyOf e.value)

/-! ## Notation of the requirements table ([unord.req.general]/10) -/

/-- The variables of [unord.req.general]/10 with the properties stated there.
Ranges `[i, j)` and `rg` are modelled as the list of elements they denote;
iterators as in `Iter`. -/
structure Context (A K V : Type u) where
  /-- `a`: a value of type `X`. -/
  a : UState A K V
  /-- `a2`: a value of a type with nodes compatible with `X` ([container.node.compat]). -/
  a2 : UState A K V
  /-- `n`: a value of type `size_type`. -/
  n : Nat
  /-- `z`: a value of type `float`, positive ([unord.req.general] `a.max_load_factor(z)`). -/
  z : LoadFactor
  /-- `t`: a value of type `X::value_type`. -/
  t : V
  /-- `k`: a value of type `key_type`. -/
  k : K
  /-- `rg`: a value of a type `R` modelling `container-compatible-range<value_type>`. -/
  rg : List V
  /-- `il`: a value of type `initializer_list<value_type>`. -/
  il : List V
  /-- `p`, `q2`: valid constant iterators to `a`. -/
  p : Iter
  q2 : Iter
  /-- `q`, `q1`: valid dereferenceable constant iterators to `a`. -/
  q : Iter
  q1 : Iter
  /-- `r`: a valid dereferenceable iterator to `a`. -/
  r : Iter
  /-- `nh`: an rvalue of type `X::node_type`. -/
  nh : Node V
  /-- `p`, `q2` are valid iterators to `a`. -/
  p_valid : a.validIter p
  q2_valid : a.validIter q2
  /-- `q`, `q1`, `r` are valid and dereferenceable. -/
  q_valid : a.validIter q ∧ q.isSome
  q1_valid : a.validIter q1 ∧ q1.isSome
  r_valid : a.validIter r ∧ r.isSome
  /-- `[q1, q2)` is a valid range in `a`: `q2` is reachable from `q1`. -/
  q1_q2_range : a.posOrEnd q1 ≤ a.posOrEnd q2

end CppStd.Containers.Part03
