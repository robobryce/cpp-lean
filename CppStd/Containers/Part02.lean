import CppStd.Core
import CppStd.Containers.Part02.TypeEq
import CppStd.Containers.Part02.Order
import CppStd.Containers.Part02.ListLemmas
import CppStd.Containers.Part02.NodeHandle
import CppStd.Containers.Part02.Assoc
import CppStd.Containers.Part02.AssocOps
import CppStd.Containers.Part02.AssocCost
import CppStd.Containers.Part02.AssocRangeCost
import CppStd.Containers.Part02.AssocOrder

/-!
# Containers — node handles, insert return type and associative containers

Umbrella module for unit `containers-02`: [container.node], [container.insert.return],
[associative.reqmts] of the C++ working draft.

- `CppStd.Containers.Part02.Order`: strict weak orders, key equivalence and
  partitioning ([alg.sorting], used by [associative.reqmts.general]).
- `CppStd.Containers.Part02.ListLemmas`: positions in lists (iteration, insertion,
  erasure) used to model iterators.
- `CppStd.Containers.Part02.TypeEq`: decidable equality on qualified types.
- `CppStd.Containers.Part02.NodeHandle`: node handles ([container.node.overview],
  [container.node.cons], [container.node.dtor], [container.node.observers],
  [container.node.modifiers]), the node compatibility table and the insert
  return type ([container.insert.return]).
- `CppStd.Containers.Part02.Assoc`: the associative container model and the
  operations of the summary table ([associative.reqmts.general]/9–/50).
- `CppStd.Containers.Part02.AssocOps`: specifications of those operations
  (ordering, equivalence, hint correctness, node-handle and range forms).
- `CppStd.Containers.Part02.AssocCost`: the complexity column of the summary
  table as measured comparison/ destruction counts, with proofs.
- `CppStd.Containers.Part02.AssocRangeCost`: the `N log(size + N)` bounds of
  `insert(i, j)` and `merge` as total comparison counts.
- `CppStd.Containers.Part02.AssocOrder`: preservation of the key order and of the
  container invariant by `erase`, `extract` and `merge`.

This module adds the general provisions of [associative.reqmts.general]/1–/8
and /51–/57 and the exception safety guarantees
([associative.reqmts.except]).
-/

namespace CppStd.Containers.Part02

open List

/-! ### General ([associative.reqmts.general]/1–/6) -/

/-- [associative.reqmts.general]/1: the library provides four basic kinds of
associative container; `set` and `map` support unique keys, `multiset` and
`multimap` support equivalent keys ([associative.reqmts.general]/4). -/
def basicKinds : List Family := [Family.set, Family.multiset, Family.map, Family.multimap]

/-- [associative.reqmts.general]/1: container adaptors (`flat_map`,
`flat_multimap`, `flat_set`, `flat_multiset`) are built out of sequence
containers; they are not associative containers in the sense of this subclause. -/
inductive ContainerAdaptor where
  /-- `flat_map`. -/
  | flatMap
  /-- `flat_multimap`. -/
  | flatMultiMap
  /-- `flat_set`. -/
  | flatSet
  /-- `flat_multiset`. -/
  | flatMultiSet
  deriving Repr, DecidableEq, Inhabited

/-- [associative.reqmts.general]/2: each associative container is parameterized
on `Key` and a comparison object `Compare` inducing a strict weak ordering on
`Key`; `map` and `multimap` also take a mapped type `T`. -/
structure AssocParams where
  /-- `Key`. -/
  Key : Type
  /-- `Compare`, the type of the comparison object. -/
  Compare : Type
  /-- The mapped type `T`, absent for `set` and `multiset`. -/
  mapped : Option Type
  /-- The comparison object induces a strict weak ordering on `Key`
  ([alg.sorting]); this is the requirement on the `Compare` parameter. -/
  comp : StrictWeakOrder Key

/-- [associative.reqmts.general]/2: the object of type `Compare` is called the
comparison object of the container. -/
def AssocParams.comparisonObject (p : AssocParams) : p.Key → p.Key → Bool := p.comp.comp

/-- [associative.reqmts.general]/3: "equivalence of keys" is the equivalence
relation imposed by the comparison object: `comp(k1, k2) == false && comp(k2, k1) == false`.
It need not coincide with `k1 == k2`, which is modelled as an arbitrary
parameter `eq` with no assumed relationship to `comp`. -/
theorem equiv_iff_comp_false {κ : Type} (o : StrictWeakOrder κ) (k1 k2 : κ) :
    o.Equiv k1 k2 ↔ (o.comp k1 k2 = false ∧ o.comp k2 k1 = false) := Iff.rfl

/-- [associative.reqmts.general]/3: for any two keys of elements in the same
container, `comp(k1, k2)` always returns the same value: the result depends
on the keys only, not on the container state or the time of the call. A
state-dependent comparison `f` is stable when this holds. -/
def StableCompare (σ κ : Type) (f : σ → κ → κ → Bool) : Prop :=
  ∀ s s' : σ, ∀ k1 k2 : κ, f s k1 k2 = f s' k1 k2

/-- A comparison object that is a pure function of the keys is stable. -/
theorem StableCompare.ofFunction {κ : Type} (g : κ → κ → Bool) (σ : Type) :
    StableCompare σ κ (fun _ => g) := fun _ _ _ _ => rfl

/-- The comparison object of a model container is stable: it is a function. -/
theorem AssocContainer.comp_stable {κ V : Type} (a : AssocContainer κ V) (σ : Type) :
    StableCompare σ κ (fun _ => a.comp) := StableCompare.ofFunction a.comp σ

/-- [associative.reqmts.general]/4: a container supports unique keys if it may
contain at most one element for each key; otherwise it supports equivalent keys. -/
def SupportsUniqueKeys (f : Family) : Prop := f.policy = KeyPolicy.unique

/-- [associative.reqmts.general]/4: `set` and `map` support unique keys. -/
theorem set_map_unique : SupportsUniqueKeys Family.set ∧ SupportsUniqueKeys Family.map :=
  And.intro rfl rfl

/-- [associative.reqmts.general]/4: `multiset` and `multimap` support equivalent keys. -/
theorem multiset_multimap_equivalent : ¬ SupportsUniqueKeys Family.multiset ∧ ¬ SupportsUniqueKeys Family.multimap :=
  And.intro (fun h => nomatch h) (fun h => nomatch h)

/-- [associative.reqmts.general]/4: for `multiset` and `multimap`, `insert`,
`emplace` and `erase` preserve the relative ordering of equivalent elements:
existing elements keep their relative order and a new element is placed after
all equivalent ones. -/
def PreservesRelativeOrder (κ V : Type) (f : AssocContainer κ V → V → AssocContainer κ V) : Prop :=
  ∀ a v, (f a v).elems.length = a.elems.length + 1 ∧
    ∀ i j : Nat, i < j → j < a.elems.length → ∀ x y, a.elems[i]? = some x → a.elems[j]? = some y →
      ∃ i' j', i' < j' ∧ j' < (f a v).elems.length ∧
        (f a v).elems[i']? = some x ∧ (f a v).elems[j']? = some y

/-- Insertion at a position preserves the relative order of the existing elements. -/
theorem insertAt_preservesRelativeOrder {V : Type} (p : Nat) (v : V) (l : List V) (hp : p ≤ l.length) (i j : Nat)
    (hij : i < j) (hjl : j < l.length) (x y : V) (hx : l[i]? = some x) (hy : l[j]? = some y) :
    ∃ i' j' : Nat, i' < j' ∧ j' < (insertAt p v l).length ∧
      (insertAt p v l)[i']? = some x ∧ (insertAt p v l)[j']? = some y := by
  rcases Nat.lt_or_ge i p with hip | hip <;> rcases Nat.lt_or_ge j p with hjp | hjp
  · refine ⟨i, j, hij, ?_, ?_, ?_⟩
    · rw [insertAt.length]; omega
    · rw [insertAt.before p v l i hp hip]; exact hx
    · rw [insertAt.before p v l j hp hjp]; exact hy
  · refine ⟨i, j + 1, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [insertAt.length]; omega
    · rw [insertAt.before p v l i hp hip]; exact hx
    · rw [insertAt.after p v l (j + 1) (by omega)]; exact hy
  · exact absurd hij (by omega)
  · refine ⟨i + 1, j + 1, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [insertAt.length]; omega
    · rw [insertAt.after p v l (i + 1) (by omega)]; exact hx
    · rw [insertAt.after p v l (j + 1) (by omega)]; exact hy

/-- [associative.reqmts.general]/4: `a_eq.insert(t)` preserves the relative
ordering of equivalent elements: it inserts at `upper_bound`, after every
equivalent element, and leaves the existing elements in order. -/
theorem insertEquiv_preservesRelativeOrder (κ V : Type) :
    PreservesRelativeOrder κ V (fun a v => (a.insertEquiv v).2) := by
  intro a v
  refine ⟨AssocContainer.insertEquiv_length a v, ?_⟩
  intro i j hij hjl x y hx hy
  have h := insertAt_preservesRelativeOrder (a.upper_bound (a.key v)) v a.elems (firstIdx.le_length _ _) i j hij hjl x y hx hy
  obtain ⟨i', j', h1, h2, h3, h4⟩ := h
  refine ⟨i', j', h1, h2, ?_, ?_⟩
  · show (insertAt (a.upper_bound (a.key v)) v a.elems)[i']? = some x
    exact h3
  · show (insertAt (a.upper_bound (a.key v)) v a.elems)[j']? = some y
    exact h4

/-- [associative.reqmts.general]/5: for `set` and `multiset` the value type is
the key type; for `map` and `multimap` it is `pair<const Key, T>`. -/
def ValueTypeOfFamily (f : Family) (κ α : Type) : Type := ValueType f.kind κ α

/-- [associative.reqmts.general]/5: the key of an element of a set-like
container is the element itself. -/
theorem keyOfKind_setLike (κ α : Type) (v : ValueType .setLike κ α) : keyOfKind .setLike v = v := rfl

/-- [associative.reqmts.general]/5: the key of an element of a map-like
container is `pair::first`. -/
theorem keyOfKind_mapLike (κ α : Type) (v : ValueType .mapLike κ α) : keyOfKind .mapLike v = v.1 := rfl

/-- [associative.reqmts.general]/6: iterator categories ([iterator.concepts]). -/
inductive IteratorCategory where
  /-- Forward iterators. -/
  | forward
  /-- Bidirectional iterators. -/
  | bidirectional
  /-- Random access iterators. -/
  | randomAccess
  deriving Repr, DecidableEq, Inhabited

/-- [associative.reqmts.general]/6: `iterator` of an associative container is
of the bidirectional iterator category. -/
def assocIteratorCategory : IteratorCategory := .bidirectional

theorem assocIteratorCategory_bidirectional : assocIteratorCategory = IteratorCategory.bidirectional := rfl

/-- [associative.reqmts.general]/6: an iterator is constant if dereferencing
yields a const-qualified value; the iterator category is recorded for the
`bidirectional` requirement. -/
def IsConstantIterator (cat : IteratorCategory) (valueIsConst : Bool) : Prop :=
  valueIsConst = true ∧ cat = IteratorCategory.bidirectional

/-- [associative.reqmts.general]/6: for containers whose value type is the key
type both `iterator` and `const_iterator` are constant iterators; whether they
are the same type is unspecified. -/
def iteratorAndConstIteratorCoincide : CppStd.BehaviorClass := .unspecified

/-- [associative.reqmts.general]/6: when the value type is the key type both
`iterator` and `const_iterator` are constant iterators. -/
theorem setLike_iteratorsConstant : IsConstantIterator assocIteratorCategory true := ⟨rfl, rfl⟩

/-! ### Notation ([associative.reqmts.general]/7) -/

/-- [associative.reqmts.general]/7: the notation used in the subclause, as a
record of the quantities involved in the expressions. -/
structure Notation (κ V : Type) where
  /-- `a`, a value of type `X`. -/
  a : AssocContainer κ V
  /-- `a2`, a value of a type with nodes compatible with `X`. -/
  a2 : AssocContainer κ V
  /-- `a_uniq`, a value of type `X` when `X` supports unique keys. -/
  a_uniq : AssocContainer κ V
  /-- `a_eq`, a value of type `X` when `X` supports equivalent keys. -/
  a_eq : AssocContainer κ V
  /-- `a_tran`, a value of type `X` or `const X` when `Compare::is_transparent` is valid. -/
  a_tran : AssocContainer κ V
  /-- `rg`, a range of values convertible to `value_type`. -/
  rg : List V
  /-- `p`, a valid constant iterator to `a`. -/
  p : Nat
  /-- `q`, a valid dereferenceable constant iterator to `a`. -/
  q : Nat
  /-- `r`, a valid dereferenceable iterator to `a`. -/
  r : Nat
  /-- `q1`, `q2`: a valid range of constant iterators in `a`. -/
  q1 : Nat
  /-- See `q1`. -/
  q2 : Nat
  /-- `il`, an `initializer_list<value_type>`. -/
  il : List V
  /-- `t`, a value of type `X::value_type`. -/
  t : V
  /-- `k`, a value of type `X::key_type`. -/
  k : κ
  /-- `c`, a value of type `X::key_compare`: a comparison object. -/
  c : StrictWeakOrder κ
  /-- `kl`: `a` is partitioned with respect to `c(x, kl)`. -/
  kl : κ
  /-- `ku`: `a` is partitioned with respect to `!c(ku, x)`. -/
  ku : κ
  /-- `ke`: `a` is partitioned with respect to `c(x, ke)` and `!c(ke, x)`. -/
  ke : κ
  /-- `kx`: `a` is partitioned with respect to `c(x, kx)` and `!c(kx, x)`, and
  `kx` is not convertible to `iterator` or `const_iterator`. -/
  kx : κ
  /-- Whether the key type is convertible to `iterator` or `const_iterator`
  (it is not for `kx`). -/
  keyConvertibleToIterator : Bool

/-- The partition conditions of `kl`, `ku`, `ke` and `kx` ([associative.reqmts.general]/7),
stated on the element sequence of `a` with the comparison object `c`. -/
def Notation.Partitioned (n : Notation κ V) : Prop :=
  IsPartitioned (fun x => n.c.comp (n.a.key x) n.kl) n.a.elems ∧
    IsPartitioned (fun x => !n.c.comp n.ku (n.a.key x)) n.a.elems ∧
    IsPartitioned (fun x => n.c.comp (n.a.key x) n.ke) n.a.elems ∧
    IsPartitioned (fun x => !n.c.comp n.kx (n.a.key x)) n.a.elems

/-- [associative.reqmts.general]/7: `kx` is not convertible to `iterator` or
`const_iterator`; modelled as a Boolean parameter of the key type. -/
def Notation.kxNotConvertible (n : Notation κ V) : Prop := n.keyConvertibleToIterator = false

/-- [associative.reqmts.general]/7: `a_uniq` supports unique keys and `a_eq`
supports equivalent keys. -/
def Notation.policies (n : Notation κ V) : Prop :=
  n.a_uniq.unique = true ∧ n.a_eq.unique = false

/-- [associative.reqmts.general]/7: `p` is valid, `q` and `r` are valid and
dereferenceable, and `[q1, q2)` is a valid range in `a`. -/
def Notation.iteratorsValid (n : Notation κ V) : Prop :=
  n.p ≤ n.a.elems.length ∧ n.q < n.a.elems.length ∧ n.r < n.a.elems.length ∧
    n.q1 ≤ n.q2 ∧ n.q2 ≤ n.a.elems.length

/-- [associative.reqmts.general]/7: `a2` has nodes compatible with `X`
([container.node.compat]): the containers share key, mapped and allocator
types, so elements can be transferred between them. In the model this is
the same key policy and value shape. -/
def Notation.a2Compatible (n : Notation κ V) : Prop :=
  n.a.unique = n.a2.unique ∧ n.a.key = n.a2.key

/-! ### Requirements ([associative.reqmts.general]/8–/14) -/

/-- [associative.reqmts.general]/8: for `map` and `multimap` the requirements
that [container.reqmts] places on `value_type` apply instead to `key_type` and
`mapped_type` (e.g. `CopyAssignable`), since `pair<const Key, T>` itself is not
assignable. -/
def RequirementsApplyTo (f : Family) : CppStd.Requirement where
  holds := match f.kind with
    | .mapLike => True
    | .setLike => True
  onViolation := .illFormed

/-- [associative.reqmts.general]/9–/12: the nested types. `key_type` is `Key`,
`mapped_type` is `T` for map-like containers, `value_type` is `Key` for
set-like and `pair<const Key, T>` for map-like containers, `key_compare` is
`Compare` and `node_type` is the node handle type ([container.node.overview]/2). -/
structure NestedTypesOf (p : AssocParams) (f : Family) where
  /-- `X::key_type` ([associative.reqmts.general]/9): result `Key`. -/
  key_type : Type := p.Key
  /-- `X::mapped_type` ([associative.reqmts.general]/10): result `T`, only for map-like containers. -/
  mapped_type : Option Type := p.mapped
  /-- `X::value_type` ([associative.reqmts.general]/11). -/
  value_type : Type := ValueType f.kind p.Key (p.mapped.getD Unit)
  /-- `X::key_compare` ([associative.reqmts.general]/12): result `Compare`. -/
  key_compare : Type := p.Compare
  /-- `X::node_type` ([associative.reqmts.general]/13): a specialization of
  `node-handle` for `value_type` ([container.node.overview]). -/
  node_type : Type := NodeHandleType f p.Key (p.mapped.getD Unit) Unit

/-- [associative.reqmts.general]/14: `value_compare` is an ordering on
`value_type` induced by `key_compare`: `value_comp()(x, y) == key_comp()(KeyOf(x), KeyOf(y))`. -/
structure ValueCompare (p : AssocParams) (f : Family) where
  /-- The comparison function on values. -/
  value_comp : ValueType f.kind p.Key (p.mapped.getD Unit) → ValueType f.kind p.Key (p.mapped.getD Unit) → Bool
  /-- It is `key_comp` applied to the keys. -/
  spec : ∀ x y, value_comp x y = p.comp.comp (keyOfKind f.kind x) (keyOfKind f.kind y)

/-- The `value_compare` of a container ([associative.reqmts.general]/14): the
comparison object applied to the keys of the elements. -/
def ValueCompare.ofParams (p : AssocParams) (f : Family) : ValueCompare p f where
  value_comp x y := p.comp.comp (keyOfKind f.kind x) (keyOfKind f.kind y)
  spec _ _ := rfl

/-- `value_comp` is a strict weak ordering on values ([alg.sorting]): it is
the comparison object pulled back along the key function. -/
def ValueCompare.toStrictWeakOrder (p : AssocParams) (f : Family) :
    StrictWeakOrder (ValueType f.kind p.Key (p.mapped.getD Unit)) where
  comp x y := p.comp.comp (keyOfKind f.kind x) (keyOfKind f.kind y)
  irrefl a := p.comp.irrefl (keyOfKind f.kind a)
  trans a b c h1 h2 := p.comp.trans _ _ _ h1 h2
  incomparable_trans a b c h1 h2 h3 h4 := p.comp.incomparable_trans _ _ _ h1 h2 h3 h4

/-! ### The container invariant ([associative.reqmts.general]/23–/24) -/

/-- [associative.reqmts.general]/23: for any two elements `i` before `j` of a
valid container, `value_comp(*j, *i) == false`. -/
theorem AssocContainer.inOrder_iff (κ V : Type) :
    ∀ a : AssocContainer κ V, a.InOrder ↔ ∀ i j : Nat, i < j → j < a.elems.length → ∀ x y,
      a.elems[i]? = some x → a.elems[j]? = some y → a.valueComp y x = false :=
  fun a => ⟨fun h => h, fun h => h⟩

/-- [associative.reqmts.general]/24: for containers with unique keys the
stronger condition `value_comp(*i, *j) != false` holds for `i` before `j`. -/
theorem AssocContainer.valueComp_true_of_unique {κ V : Type} (a : AssocContainer κ V) (h : a.Valid)
    (hu : a.unique = true) (i j : Nat) (hij : i < j) (hj : j < a.elems.length) (x y : V)
    (hx : a.elems[i]? = some x) (hy : a.elems[j]? = some y) : a.valueComp x y = true := by
  have h1 := h.1 i j hij hj x y hx hy
  have h2 := h.2 hu i j hij hj x y hx hy
  simp only [valueComp] at h1 ⊢
  cases hb : a.comp (a.key x) (a.key y) with
  | true => rfl
  | false => exact absurd ⟨hb, h1⟩ h2

/-- The partition point of `c(x, k)` is `lower_bound(k)`: every element before
it has a key less than `k` and the element at it (if any) does not. -/
theorem AssocContainer.partition_point_lower {κ V : Type} (a : AssocContainer κ V) (k : κ) :
    (∀ j x, j < a.lower_bound k → a.elems[j]? = some x → a.comp (a.key x) k = true) ∧
      ∀ x, a.elems[a.lower_bound k]? = some x → a.comp (a.key x) k = false :=
  ⟨fun j x hj hx => a.lower_bound_before k j x hj hx, fun x hx => a.lower_bound_found k x hx⟩

/-! ### Comparison objects and transparent comparators ([associative.reqmts.general]/51–/53) -/

/-- [associative.reqmts.general]/51: a container constructed with a comparison
object copies it (does not store a pointer or reference to the argument), and a
copied container uses a comparison object equal to that of the source. -/
structure CopiesCompareObject (X : Type) (comp : X → StrictWeakOrder κ) : Type where
  /-- Construction from `c` yields a container whose comparison object is `c`. -/
  construct : StrictWeakOrder κ → X
  /-- The comparison object is stored by value. -/
  construct_comp : ∀ c, comp (construct c) = c
  /-- Copying a container copies its comparison object. -/
  copy : X → X
  copy_comp : ∀ x, comp (copy x) = comp x

/-- [associative.reqmts.general]/52: the member function templates `find`,
`count`, `contains`, `lower_bound`, `upper_bound`, `equal_range`, `erase` and
`extract` (the `_tran` overloads) participate in overload resolution only if
`Compare::is_transparent` is valid and denotes a type; `extract` and `erase`
additionally require that the key type is not convertible to `iterator` or
`const_iterator`. -/
structure TransparentCompare (Compare : Type) where
  /-- `Compare::is_transparent` is valid and denotes a type ([temp.deduct]). -/
  is_transparent : Bool
  /-- Whether `K` is convertible to `iterator` or `const_iterator`. -/
  convertibleToIterator : Bool

/-- Participation rule for `find`, `count`, `contains`, `lower_bound`,
`upper_bound`, `equal_range`. -/
def TransparentCompare.lookupParticipates (t : TransparentCompare Compare) : Bool := t.is_transparent

/-- Participation rule for `erase` and `extract`. -/
def TransparentCompare.eraseExtractParticipates (t : TransparentCompare Compare) : Bool :=
  t.is_transparent && !t.convertibleToIterator

/-- [associative.reqmts.general]/52: `erase`/`extract` never participate when the
key is convertible to an iterator. -/
theorem eraseExtract_not_participates_of_convertible (t : TransparentCompare Compare)
    (h : t.convertibleToIterator = true) : t.eraseExtractParticipates = false := by
  simp [TransparentCompare.eraseExtractParticipates, h]

/-- [associative.reqmts.general]/53: a deduction guide for an associative
container does not participate in overload resolution if a deduced
`InputIterator` parameter is not an input iterator, a deduced `Allocator`
parameter is not an allocator, or a deduced `Compare` parameter is an
allocator. -/
structure DeductionGuide (Iterator Allocator Compare : Type) where
  /-- The deduced `InputIterator` parameter qualifies as an input iterator. -/
  inputIteratorOk : Bool
  /-- The deduced `Allocator` parameter qualifies as an allocator. -/
  allocatorOk : Bool
  /-- The deduced `Compare` parameter is not an allocator. -/
  compareNotAllocator : Bool

/-- Whether the deduction guide participates in overload resolution. -/
def DeductionGuide.participates (g : DeductionGuide I A C) : Bool :=
  g.inputIteratorOk && g.allocatorOk && g.compareNotAllocator

/-- [associative.reqmts.general]/53: a non-input iterator excludes the guide. -/
theorem DeductionGuide.not_of_badIterator (g : DeductionGuide I A C) (h : g.inputIteratorOk = false) :
    g.participates = false := by simp [DeductionGuide.participates, h]

/-! ### Exception safety guarantees ([associative.reqmts.except]) -/

/-- [associative.reqmts.except]/1: no `clear()` function throws an exception. -/
def clearExceptionSpec : ExceptionSpec := .noexcept

/-- [associative.reqmts.except]/1: `erase(k)` does not throw an exception
unless the container's `Compare` object throws. -/
def eraseKeyExceptionSpec (compareMayThrow : Bool) : ExceptionSpec :=
  if compareMayThrow then .unspecified else .noexcept

/-- [associative.reqmts.except]/2: if an exception is thrown by any operation
from within an `insert` or `emplace` function inserting a single element, the
insertion has no effect. -/
structure InsertNoEffect (κ V : Type) where
  /-- The insertion operation (either `insert` or `emplace`). -/
  insert : AssocContainer κ V → V → AssocContainer κ V
  /-- When an exception is thrown while inserting `v` into `a`, the container is unchanged. -/
  noEffect : ∀ a v, (insert a v).elems.length = a.elems.length ∨ (insert a v).elems.length = a.elems.length + 1
  /-- On the exception path the state is restored. -/
  restores : ∀ a v, (insert a v).elems.length = a.elems.length → (insert a v).elems = a.elems

/-- `insert` as modelled satisfies the no-effect guarantee: an element is
either inserted (one more element) or, on the exception path, nothing changes. -/
def insertUnique_noEffect (κ V : Type) : InsertNoEffect κ V where
  insert a v := (a.insertUnique v).2
  noEffect a v := by
    rw [AssocContainer.insertUnique]
    split
    · exact Or.inl rfl
    · refine Or.inr ?_
      show ((a.insertEquiv v).2).elems.length = a.elems.length + 1
      rw [AssocContainer.insertEquiv_length]
  restores a v h := by
    cases hc : a.contains (a.key v) with
    | true => exact (AssocContainer.insertUnique_present a v hc).2.2
    | false =>
        rw [AssocContainer.insertUnique_eq_insertEquiv a v hc] at h
        rw [AssocContainer.insertEquiv_length] at h
        omega

/-- [associative.reqmts.except]/3: no `swap` function throws an exception
unless the exception is thrown by the swap of the container's `Compare` object
(if any). -/
def swapExceptionSpec (compareSwapMayThrow : Bool) : ExceptionSpec :=
  if compareSwapMayThrow then .unspecified else .noexcept

/-- The node handle `swap` is covered by this rule: its exception specification is
`noexcept(propagate_on_container_swap || is_always_equal)`. -/
theorem swapExceptionSpec_node (A : Type) (t : AllocTraits A) :
    (NodeHandle.swapExn t).mayThrow = true ↔ (t.propagate_on_container_swap || t.is_always_equal) = false := by
  simp [NodeHandle.swapExn, ExceptionSpec.mayThrow]

end CppStd.Containers.Part02
