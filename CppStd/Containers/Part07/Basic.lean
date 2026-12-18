import CppStd.Core

/-!
# [unord] Unordered associative containers — shared abstract model

Abstract state of the four unordered associative containers of
[unord.map], [unord.multimap], [unord.set], [unord.multiset], the
specification vocabulary used for their members, and the operations that the
draft specifies identically for all four (constructors, `erase_if`).
-/

namespace CppStd.Containers.Part07

/-- The four class templates defined by [unord.general]/1. -/
inductive Kind where
  | unorderedMap | unorderedMultimap | unorderedSet | unorderedMultiset
  deriving Repr, DecidableEq

namespace Kind

/-- [unord.map.overview]/1, [unord.set.overview]/1 ("supports unique keys") versus
[unord.multimap.overview]/1, [unord.multiset.overview]/1 ("supports equivalent keys"). -/
def uniqueKeys : Kind → Bool
  | unorderedMap | unorderedSet => true
  | unorderedMultimap | unorderedMultiset => false

/-- [unord.map.overview]/1, [unord.multimap.overview]/1: maps associate values of
another type `mapped_type` with the keys; in sets ([unord.set.overview]/1,
[unord.multiset.overview]/1) the elements' keys are the elements themselves. -/
def hasMapped : Kind → Bool
  | unorderedMap | unorderedMultimap => true
  | unorderedSet | unorderedMultiset => false

/-- All four kinds, in the order of the draft. -/
def all : List Kind := [unorderedMap, unorderedMultimap, unorderedSet, unorderedMultiset]

end Kind

/-- The standard library headers named in this unit ([unord.general]/1,
[container.adaptors.general]/1). -/
inductive Header where
  | unorderedMap | unorderedSet | queue | stack | flatMap | flatSet
  deriving Repr, DecidableEq

/-- [unord.general]/1: the header that defines each unordered container class template. -/
def Kind.header : Kind → Header
  | .unorderedMap | .unorderedMultimap => .unorderedMap
  | .unorderedSet | .unorderedMultiset => .unorderedSet

/-- [unord.general]/1: the class templates defined by `<unordered_map>` and
`<unordered_set>` (empty for the other headers of this unit). -/
def Header.unorderedTemplates (h : Header) : List Kind :=
  Kind.all.filter (fun k => k.header == h)

example : Header.unorderedMap.unorderedTemplates = [.unorderedMap, .unorderedMultimap] := by decide
example : Header.unorderedSet.unorderedTemplates = [.unorderedSet, .unorderedMultiset] := by decide

/-- Asymptotic growth classes used by the *Complexity* elements of this unit. -/
inductive Growth where
  | constant | linear | quadratic
  deriving Repr, DecidableEq

/-- A *Complexity* element: average-case and worst-case growth, e.g.
"Average case linear, worst case quadratic" ([unord.map.cnstr]/4). -/
structure Complexity where
  average : Growth
  worst : Growth
  deriving Repr, DecidableEq

/-- "Constant." ([unord.map.cnstr]/2 and siblings). -/
def Complexity.constant : Complexity := ⟨.constant, .constant⟩

/-- "Average case constant, worst case linear in `size()`" ([unord.map.elem]/14,
[unord.set.modifiers]/5); also the complexity [unord.req] gives `emplace` and
`emplace_hint`, to which [unord.map.modifiers] refers. -/
def Complexity.avgConstWorstLinear : Complexity := ⟨.constant, .linear⟩

/-- "Average case linear, worst case quadratic." ([unord.map.cnstr]/4 and siblings). -/
def Complexity.avgLinearWorstQuadratic : Complexity := ⟨.linear, .quadratic⟩

/-- Exceptions named by this unit. `outOfRange` is `std::out_of_range`
([unord.map.elem]/8, /12; class defined in [out.of.range]). -/
inductive Exn where
  | outOfRange
  deriving Repr, DecidableEq

/-- Result of evaluating a library call: a value, an exception, or undefined
behavior (`BehaviorClass.undefined`), as in [unord.map.modifiers]/15. -/
inductive Outcome (α : Type) where
  | ok (a : α)
  | throws (e : Exn)
  | undefined
  deriving Repr

/-- The behavior class of an outcome. -/
def Outcome.behavior {α : Type} : Outcome α → BehaviorClass
  | .undefined => .undefined
  | _ => .defined

/-- Specification of one library function over abstract state `σ` returning `ρ`:
the elements of [structure.specifications] that this unit uses. -/
structure FnSpec (σ ρ : Type) where
  /-- *Constraints*: when false the function does not participate in overload resolution. -/
  constraints : Bool := true
  /-- *Mandates*: when false the program is ill-formed. -/
  mandates : Bool := true
  /-- *Preconditions* (violation is undefined behavior). -/
  expects : σ → Prop := fun _ => True
  /-- *Effects* / *Returns* / *Throws*. -/
  run : σ → Outcome (σ × ρ)
  /-- *Complexity*. -/
  complexity : Complexity

/-- Conformance consequence of a call that names the function: a failed
*Mandates* makes the program ill-formed. -/
def FnSpec.conformance {σ ρ : Type} (f : FnSpec σ ρ) : Conformance :=
  if f.mandates then .wellFormed else .illFormed

/-- How a container kind extracts the key from an element: [unord.map.overview]/2
(`value_type` is `pair<const Key, T>`, `key_type` is `Key`) and
[unord.set.overview]/2 (`key_type` and `value_type` are both `Key`). -/
structure Flavor (K E : Type) where
  kind : Kind
  keyOf : E → K

/-- [unord.map.overview]/2: `unordered_map<Key, T>`. -/
def Flavor.map (K T : Type) : Flavor K (K × T) := ⟨.unorderedMap, Prod.fst⟩
/-- [unord.multimap.overview]/2: `unordered_multimap<Key, T>`. -/
def Flavor.multimap (K T : Type) : Flavor K (K × T) := ⟨.unorderedMultimap, Prod.fst⟩
/-- [unord.set.overview]/2: `unordered_set<Key>`. -/
def Flavor.set (K : Type) : Flavor K K := ⟨.unorderedSet, id⟩
/-- [unord.multiset.overview]/2: `unordered_multiset<Key>`. -/
def Flavor.multiset (K : Type) : Flavor K K := ⟨.unorderedMultiset, id⟩

/-- `max_load_factor()` is a `float`; the only value this unit fixes is `1.0`
([unord.map.cnstr]/1), so the model keeps an exact ratio `num / den`. -/
structure LoadFactor where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq

/-- The value `1.0` of [unord.map.cnstr]/1, /3. -/
def LoadFactor.one : LoadFactor := ⟨1, 1⟩

/-- Abstract state of an unordered associative container with key type `K`,
element (`value_type`) `E` and allocator `A`: the elements in iteration order,
the bucket count, the maximum load factor, and the hash function, key equality
predicate and allocator the container was constructed with ([unord.map.cnstr]/1). -/
structure Table (K E A : Type) where
  elems : List E
  bucketCount : Nat
  maxLoadFactor : LoadFactor
  hash : K → Nat
  keyEq : K → K → Bool
  alloc : A

/-- Iterators are modelled as positions in the iteration order; `end()` is `size()`. -/
abbrev Iter := Nat

namespace Table

variable {K E A : Type}

/-- `size()` ([container.reqmts]). -/
def size (s : Table K E A) : Nat := s.elems.length

/-- `end()` in the position model. -/
def endIter (s : Table K E A) : Iter := s.size

/-- `contains(k)` ([unord.req]): some element has a key equivalent to `k`. -/
def contains (f : Flavor K E) (s : Table K E A) (k : K) : Bool :=
  s.elems.any (fun e => s.keyEq (f.keyOf e) k)

/-- `find(k)` ([unord.req]): position of an element with key equivalent to `k`, or `end()`. -/
def find (f : Flavor K E) (s : Table K E A) (k : K) : Iter :=
  s.elems.findIdx (fun e => s.keyEq (f.keyOf e) k)

/-- The element `find(k)` points to, if any. -/
def findElem (f : Flavor K E) (s : Table K E A) (k : K) : Option E :=
  s.elems.find? (fun e => s.keyEq (f.keyOf e) k)

/-- `count(k)` ([unord.req]). -/
def count (f : Flavor K E) (s : Table K E A) (k : K) : Nat :=
  s.elems.countP (fun e => s.keyEq (f.keyOf e) k)

/-- [unord.map.overview]/1, [unord.set.overview]/1: a container supporting unique
keys "contains at most one of each key value": no two elements have equivalent keys. -/
def UniqueKeys (f : Flavor K E) (s : Table K E A) : Prop :=
  s.elems.Pairwise (fun a b => s.keyEq (f.keyOf a) (f.keyOf b) = false)

/-- The class invariant the overview paragraphs impose: unique keys for
`unordered_map` / `unordered_set`, nothing for the multi containers
([unord.multimap.overview]/1: "may contain multiple copies of each key value"). -/
def Invariant (f : Flavor K E) (s : Table K E A) : Prop :=
  f.kind.uniqueKeys = true → UniqueKeys f s

/-- Two states hold the same hash function, key equality predicate, allocator and
maximum load factor (unchanged by insertions and erasures). -/
def SameParams (s s' : Table K E A) : Prop :=
  s'.hash = s.hash ∧ s'.keyEq = s.keyEq ∧ s'.alloc = s.alloc ∧
  s'.maxLoadFactor = s.maxLoadFactor

/-- Postcondition of inserting one element `e`: the new contents are the old ones
plus `e`, in an order the draft leaves unspecified (a rehash may reorder). -/
def Inserted (s : Table K E A) (e : E) (s' : Table K E A) : Prop :=
  s'.elems.Perm (e :: s.elems) ∧ SameParams s s'

/-- Reference insertion for unique-key containers: place the new element last. -/
def pushBack (s : Table K E A) (e : E) : Table K E A :=
  { s with elems := s.elems ++ [e] }

theorem pushBack_inserted (s : Table K E A) (e : E) : Inserted s e (s.pushBack e) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  show (s.elems ++ [e]).Perm (e :: s.elems)
  exact List.perm_append_singleton e s.elems

/-- Inserting an element whose key is not yet present keeps keys unique. -/
theorem pushBack_unique (f : Flavor K E) (s : Table K E A) (e : E)
    (hu : UniqueKeys f s) (hc : s.contains f (f.keyOf e) = false) :
    UniqueKeys f (s.pushBack e) := by
  unfold UniqueKeys pushBack
  simp only [List.pairwise_append]
  refine ⟨hu, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton.mp hb]
  have := List.any_eq_false.mp hc a ha
  simpa using this

/-- `emplace` for unique keys ([unord.req], `a_uniq.emplace`): inserts iff no element
with an equivalent key exists; returns the position of the element with that key and
whether the insertion took place. -/
def emplaceUnique (f : Flavor K E) (s : Table K E A) (e : E) : Table K E A × Iter × Bool :=
  if s.contains f (f.keyOf e) then (s, s.find f (f.keyOf e), false)
  else (s.pushBack e, s.size, true)

theorem emplaceUnique_unique (f : Flavor K E) (s : Table K E A) (e : E)
    (hu : UniqueKeys f s) : UniqueKeys f (s.emplaceUnique f e).1 := by
  unfold emplaceUnique
  cases h : s.contains f (f.keyOf e)
  · simpa using pushBack_unique f s e hu h
  · simpa using hu

/-- Insert `e` directly after the first element satisfying `p`, or last if there is
none; returns the new list and the position of `e`. -/
def insertAfterFirst (p : E → Bool) (e : E) : List E → List E × Nat
  | [] => ([e], 0)
  | a :: l =>
    if p a then (a :: e :: l, 1)
    else let r := insertAfterFirst p e l; (a :: r.1, r.2 + 1)

theorem insertAfterFirst_perm (p : E → Bool) (e : E) (l : List E) :
    (insertAfterFirst p e l).1.Perm (e :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    unfold insertAfterFirst
    by_cases h : p a
    · simp only [h, ite_true]; exact List.Perm.swap e a l
    · simp only [h]
      exact (List.Perm.cons a ih).trans (List.Perm.swap e a l)

theorem insertAfterFirst_get (p : E → Bool) (e : E) (l : List E) :
    (insertAfterFirst p e l).1[(insertAfterFirst p e l).2]? = some e := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold insertAfterFirst
    by_cases h : p a
    · simp [h]
    · simpa [h] using ih

/-- `emplace` for equivalent keys ([unord.req], `a_eq.emplace`): always inserts and
returns the position of the new element. The reference model keeps elements with
equivalent keys adjacent in the iteration order, as [unord.req] requires. -/
def emplaceMulti (f : Flavor K E) (s : Table K E A) (e : E) : Table K E A × Iter :=
  let r := insertAfterFirst (fun a => s.keyEq (f.keyOf a) (f.keyOf e)) e s.elems
  ({ s with elems := r.1 }, r.2)

theorem emplaceMulti_inserted (f : Flavor K E) (s : Table K E A) (e : E) :
    Inserted s e (s.emplaceMulti f e).1 :=
  ⟨insertAfterFirst_perm _ e s.elems, rfl, rfl, rfl, rfl⟩

/-- The iterator `emplace` returns for equivalent keys points to the new element. -/
theorem emplaceMulti_points (f : Flavor K E) (s : Table K E A) (e : E) :
    (s.emplaceMulti f e).1.elems[(s.emplaceMulti f e).2]? = some e :=
  insertAfterFirst_get _ e s.elems

/-- `emplace` dispatched on the kind: the `a_uniq` operations for unique keys, the
`a_eq` operations otherwise ([unord.map.overview]/2, [unord.multimap.overview]/2,
[unord.set.overview]/2, [unord.multiset.overview]/2). -/
def emplace (f : Flavor K E) (s : Table K E A) (e : E) : Table K E A :=
  if f.kind.uniqueKeys then (s.emplaceUnique f e).1 else (s.emplaceMulti f e).1

theorem emplace_invariant (f : Flavor K E) (s : Table K E A) (e : E)
    (h : Invariant f s) : Invariant f (s.emplace f e) := by
  intro hk
  unfold emplace
  rw [hk]
  exact emplaceUnique_unique f s e (h hk)

theorem emplace_sameParams (f : Flavor K E) (s : Table K E A) (e : E) :
    SameParams s (s.emplace f e) := by
  unfold emplace emplaceUnique emplaceMulti pushBack
  cases f.kind.uniqueKeys <;> cases s.contains f (f.keyOf e) <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- "inserts elements from the range `[f, l)`, `rg`, or `il`" ([unord.map.cnstr]/3):
`emplace` each element in order. -/
def insertAll (f : Flavor K E) (s : Table K E A) (xs : List E) : Table K E A :=
  xs.foldl (emplace f) s

theorem insertAll_invariant (f : Flavor K E) (xs : List E) :
    ∀ s : Table K E A, Invariant f s → Invariant f (s.insertAll f xs) := by
  induction xs with
  | nil => intro s h; exact h
  | cons x xs ih => intro s h; exact ih _ (emplace_invariant f s x h)

theorem insertAll_sameParams (f : Flavor K E) (xs : List E) :
    ∀ s : Table K E A, SameParams s (s.insertAll f xs) := by
  induction xs with
  | nil => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro s
    obtain ⟨a1, a2, a3, a4⟩ := emplace_sameParams f s x
    obtain ⟨b1, b2, b3, b4⟩ := ih (s.emplace f x)
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

end Table

/-- Implementation-defined and unspecified choices this unit leaves open. -/
structure Impl where
  /-- "the number of buckets is implementation-defined" for the default constructor and
  when `n` is not provided ([unord.map.cnstr]/1, /3, [unord.multimap.cnstr]/1, /3,
  [unord.set.cnstr]/1, /3, [unord.multiset.cnstr]/1, /3). -/
  defaultBucketCount : Kind → Nat
  /-- Implementation-defined `size_type` of each class synopsis. -/
  sizeType : Kind → Fundamental
  /-- Implementation-defined `difference_type` of each class synopsis. -/
  differenceType : Kind → Fundamental
  /-- [container.requirements] (referenced by the synopses): `size_type` is an
  unsigned integer type. -/
  sizeType_unsigned : ∀ k, (sizeType k).isUnsignedInteger = true
  /-- [container.requirements]: `difference_type` is a signed integer type. -/
  differenceType_signed : ∀ k, (differenceType k).isSignedInteger = true
  /-- [unord.set.overview]/2, [unord.multiset.overview]/2: "It is unspecified whether
  [`iterator` and `const_iterator`] are the same type." -/
  setIteratorSameAsConst : Kind → Bool

/-- The behavior class of the choices recorded in `Impl`. -/
def Impl.classOfBucketCount : BehaviorClass := .implementationDefined

/-- [unord.set.overview]/2: sameness of `iterator` and `const_iterator` is unspecified. -/
def Impl.classOfSetIteratorIdentity : BehaviorClass := .unspecified

/-- Arguments of the constructors of [unord.map.cnstr], [unord.multimap.cnstr],
[unord.set.cnstr], [unord.multiset.cnstr]: `n` (absent for the default constructor or
when not provided), and the hash function, key equality predicate and allocator after
default arguments `hasher()`, `key_equal()`, `allocator_type()` have been supplied. -/
structure CtorArgs (K A : Type) where
  n : Option Nat
  hf : K → Nat
  eql : K → K → Bool
  a : A

/-- [unord.map.cnstr]/1 (and [unord.multimap.cnstr]/1, [unord.set.cnstr]/1,
[unord.multiset.cnstr]/1), *Effects*: "Constructs an empty [container] using the
specified hash function, key equality predicate, and allocator, and using at least `n`
buckets. For the default constructor, the number of buckets is implementation-defined.
`max_load_factor()` returns `1.0`." -/
def ConstructsEmpty {K E A : Type} (impl : Impl) (kind : Kind) (args : CtorArgs K A)
    (s : Table K E A) : Prop :=
  s.elems = [] ∧
  (match args.n with
    | some n => n ≤ s.bucketCount
    | none => s.bucketCount = impl.defaultBucketCount kind) ∧
  s.maxLoadFactor = LoadFactor.one ∧
  s.hash = args.hf ∧ s.keyEq = args.eql ∧ s.alloc = args.a

/-- A reference result of the constructors of [unord.map.cnstr]/1: exactly `n`
buckets when `n` is given. -/
def constructEmpty {K E A : Type} (impl : Impl) (kind : Kind) (args : CtorArgs K A) :
    Table K E A :=
  { elems := [], bucketCount := args.n.getD (impl.defaultBucketCount kind),
    maxLoadFactor := .one, hash := args.hf, keyEq := args.eql, alloc := args.a }

theorem constructEmpty_spec {K E A : Type} (impl : Impl) (kind : Kind) (args : CtorArgs K A) :
    ConstructsEmpty impl kind args (constructEmpty (E := E) impl kind args) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  unfold constructEmpty
  cases args.n <;> simp

/-- [unord.map.cnstr]/2 (and siblings): *Complexity*: Constant. -/
def constructEmptyComplexity : Complexity := .constant

/-- An empty container satisfies the unique-keys invariant of the overview paragraphs. -/
theorem constructsEmpty_invariant {K E A : Type} (impl : Impl) (f : Flavor K E)
    (args : CtorArgs K A) (s : Table K E A) (h : ConstructsEmpty impl f.kind args s) :
    Table.Invariant f s := by
  intro _
  unfold Table.UniqueKeys
  rw [h.1]
  exact List.Pairwise.nil

/-- [unord.map.cnstr]/3 (and [unord.multimap.cnstr]/3, [unord.set.cnstr]/3,
[unord.multiset.cnstr]/3), *Effects*: constructs an empty container as in /1 (with an
implementation-defined number of buckets if `n` is not provided), "then inserts
elements from the range `[f, l)`, `rg`, or `il`, respectively. `max_load_factor()`
returns `1.0`." The source sequence `xs` stands for any of the three sources. The
iteration order of the result is unspecified, hence the permutation. -/
def ConstructsFrom {K E A : Type} (impl : Impl) (f : Flavor K E) (args : CtorArgs K A)
    (xs : List E) (s : Table K E A) : Prop :=
  ∃ s₀ : Table K E A, ConstructsEmpty impl f.kind args s₀ ∧
    s.elems.Perm (s₀.insertAll f xs).elems ∧ Table.SameParams s₀ s

/-- Reference result of the range / `from_range` / `initializer_list` constructors. -/
def constructFrom {K E A : Type} (impl : Impl) (f : Flavor K E) (args : CtorArgs K A)
    (xs : List E) : Table K E A :=
  (constructEmpty impl f.kind args).insertAll f xs

theorem constructFrom_spec {K E A : Type} (impl : Impl) (f : Flavor K E)
    (args : CtorArgs K A) (xs : List E) :
    ConstructsFrom impl f args xs (constructFrom impl f args xs) :=
  ⟨constructEmpty impl f.kind args, constructEmpty_spec impl f.kind args, List.Perm.refl _,
    Table.insertAll_sameParams f xs _⟩

/-- The range constructors establish the invariant of the overview paragraphs: an
`unordered_map` / `unordered_set` built from a range has unique keys. -/
theorem constructFrom_invariant {K E A : Type} (impl : Impl) (f : Flavor K E)
    (args : CtorArgs K A) (xs : List E) :
    Table.Invariant f (constructFrom impl f args xs) :=
  Table.insertAll_invariant f xs _
    (constructsEmpty_invariant impl f args _ (constructEmpty_spec impl f.kind args))

/-- `max_load_factor()` returns `1.0` after the range constructors ([unord.map.cnstr]/3). -/
theorem constructFrom_maxLoadFactor {K E A : Type} (impl : Impl) (f : Flavor K E)
    (args : CtorArgs K A) (xs : List E) :
    (constructFrom impl f args xs).maxLoadFactor = LoadFactor.one :=
  (Table.insertAll_sameParams f xs (constructEmpty impl f.kind args)).2.2.2

/-- [unord.map.cnstr]/4 (and siblings): *Complexity*: Average case linear, worst case
quadratic. -/
def constructFromComplexity : Complexity := .avgLinearWorstQuadratic

/-! ## Erasure: [unord.map.erasure], [unord.multimap.erasure], [unord.set.erasure],
[unord.multiset.erasure] -/

/-- The loop of [unord.map.erasure]/1, literally: `i` walks from `begin()` to the
original `end()`; `c.erase(i)` removes the element and yields the following position,
`++i` keeps it. `kept` are the elements already passed over (in reverse). -/
def eraseIfLoop {E : Type} (pred : E → Bool) (kept : List E) : List E → List E
  | [] => kept.reverse
  | x :: rest => if pred x then eraseIfLoop pred kept rest else eraseIfLoop pred (x :: kept) rest

theorem eraseIfLoop_eq {E : Type} (pred : E → Bool) (rest : List E) :
    ∀ kept, eraseIfLoop pred kept rest = kept.reverse ++ rest.filter (fun x => !pred x) := by
  induction rest with
  | nil => intro kept; simp [eraseIfLoop]
  | cons x rest ih =>
    intro kept
    unfold eraseIfLoop
    cases h : pred x <;> simp [h, ih]

/-- [unord.map.erasure]/1, [unord.multimap.erasure]/1, [unord.set.erasure]/1,
[unord.multiset.erasure]/1: `erase_if(c, pred)`; returns the new state and
`original_size - c.size()`. -/
def eraseIf {K E A : Type} (pred : E → Bool) (c : Table K E A) : Table K E A × Nat :=
  let originalSize := c.size
  let c' : Table K E A := { c with elems := eraseIfLoop pred [] c.elems }
  (c', originalSize - c'.size)

/-- `erase_if` leaves exactly the elements for which `pred` is false, in order. -/
theorem eraseIf_elems {K E A : Type} (pred : E → Bool) (c : Table K E A) :
    (eraseIf pred c).1.elems = c.elems.filter (fun x => !pred x) := by
  simp [eraseIf, eraseIfLoop_eq]

theorem filter_not_length_add_countP {E : Type} (pred : E → Bool) (l : List E) :
    (l.filter (fun x => !pred x)).length + l.countP pred = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : pred x <;> simp [h] <;> omega

/-- The value `erase_if` returns is the number of elements satisfying `pred`. -/
theorem eraseIf_count {K E A : Type} (pred : E → Bool) (c : Table K E A) :
    (eraseIf pred c).2 = c.elems.countP pred := by
  have h := eraseIf_elems pred c
  show c.elems.length - (eraseIf pred c).1.elems.length = _
  rw [h]
  have := filter_not_length_add_countP pred c.elems
  omega

/-- `erase_if` preserves the unique-keys invariant. -/
theorem eraseIf_invariant {K E A : Type} (f : Flavor K E) (pred : E → Bool) (c : Table K E A)
    (h : Table.Invariant f c) : Table.Invariant f (eraseIf pred c).1 := by
  intro hk
  have hu := h hk
  unfold Table.UniqueKeys at *
  rw [eraseIf_elems]
  exact List.Pairwise.sublist List.filter_sublist hu

#guard (eraseIf (K := Nat) (A := Unit) (fun (e : Nat × String) => e.1 % 2 == 0)
  ⟨[(1, "a"), (2, "b"), (4, "c"), (5, "d")], 8, .one, id, (· == ·), ()⟩).2 == 2
#guard (eraseIf (K := Nat) (A := Unit) (fun (e : Nat × String) => e.1 % 2 == 0)
  ⟨[(1, "a"), (2, "b"), (4, "c"), (5, "d")], 8, .one, id, (· == ·), ()⟩).1.elems
    == [(1, "a"), (5, "d")]

end CppStd.Containers.Part07
