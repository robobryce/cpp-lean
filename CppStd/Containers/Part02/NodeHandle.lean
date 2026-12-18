import CppStd.Core
import CppStd.Containers.Part02.TypeEq

/-!
# Node handles ([container.node]) and the insert return type ([container.insert.return])

A node handle owns at most one element (`ptr_`) and, when it owns one, the
allocator of the container the element was extracted from (`alloc_`). The
abstract state is the pair; allocator-level effects (destroying the owned
element, deallocating its node) are recorded as event traces.

The file also fixes the kinds of associative container and the nested types
they imply, since the node compatibility table refers to them.
-/

namespace CppStd.Containers.Part02


/-! ### Kinds of associative container -/

/-- Whether the value type is the key (`set`, `multiset`) or a key/mapped
pair (`map`, `multimap`) ([associative.reqmts.general]/5). -/
inductive ContainerKind where
  | setLike
  | mapLike
  deriving Repr, DecidableEq, Inhabited

/-- The basic associative containers ([associative.reqmts.general]/1) and the
unordered associative containers that appear in Table
[container.node.compat]. -/
inductive Family where
  | set | multiset | map | multimap
  | unorderedMap | unorderedMultimap | unorderedSet | unorderedMultiset
  deriving Repr, DecidableEq, Inhabited

/-- Whether a container supports unique keys or equivalent keys
([associative.reqmts.general]/4). -/
inductive KeyPolicy where
  /-- At most one element for each key (`set`, `map`). -/
  | unique
  /-- Possibly several elements per key (`multiset`, `multimap`). -/
  | equivalent
  deriving Repr, DecidableEq, Inhabited

namespace Family

/-- The value-type shape of each family. -/
def kind : Family → ContainerKind
  | set | multiset | unorderedSet | unorderedMultiset => .setLike
  | map | multimap | unorderedMap | unorderedMultimap => .mapLike

/-- `set` and `map` support unique keys; `multiset` and `multimap` support
equivalent keys ([associative.reqmts.general]/4). -/
def policy : Family → KeyPolicy
  | set | map | unorderedSet | unorderedMap => .unique
  | multiset | multimap | unorderedMultimap | unorderedMultiset => .equivalent

/-- The four basic kinds are ordered; the others are unordered. -/
def isOrdered : Family → Bool
  | set | multiset | map | multimap => true
  | _ => false

/-- The four basic kinds ([associative.reqmts.general]/1). -/
def basic : List Family := [set, multiset, map, multimap]

/-- The unordered kinds of Table [container.node.compat]. -/
def unordered : List Family := [unorderedMap, unorderedMultimap, unorderedSet, unorderedMultiset]

/-- Each family has one value shape and one key policy. -/
theorem policy_kind : ∀ f : Family, (f.policy = .unique ∧ f.kind = .setLike) ∨
    (f.policy = .unique ∧ f.kind = .mapLike) ∨ (f.policy = .equivalent ∧ f.kind = .setLike) ∨
    (f.policy = .equivalent ∧ f.kind = .mapLike) := by
  intro f; cases f <;> simp [policy, kind]

/-- Every family is basic or unordered, and the basic ones are exactly the
ordered ones. -/
theorem basic_or_unordered : ∀ f : Family, f ∈ basic ∨ f ∈ unordered := by
  intro f; cases f <;> simp [basic, unordered]

theorem mem_basic_iff_ordered : ∀ f : Family, f ∈ basic ↔ f.isOrdered = true := by
  intro f; cases f <;> simp [basic, isOrdered]

end Family

/-- `X::value_type`: `Key` for `set` and `multiset`; `pair<const Key, T>` for
`map` and `multimap` ([associative.reqmts.general]/5, /8). -/
def ValueType (k : ContainerKind) (κ α : Type) : Type :=
  match k with
  | .setLike => κ
  | .mapLike => κ × α

/-- The key of a value. -/
def keyOfKind (k : ContainerKind) {κ α : Type} : ValueType k κ α → κ :=
  match k with
  | .setLike => fun v => v
  | .mapLike => fun v => v.1

/-- The mapped part of a value (present for `mapLike` families). -/
def mappedOfKind (k : ContainerKind) {κ α : Type} : ValueType k κ α → Option α :=
  match k with
  | .setLike => fun _ => none
  | .mapLike => fun v => some v.2

/-! ### Allocator traits and exception specifications -/

/-- The allocator traits the members of a node handle depend on
([allocator.traits]); `eq` is the allocator's equality. -/
structure AllocTraits (A : Type) where
  /-- `ator-traits::propagate_on_container_move_assignment::value`. -/
  propagate_on_container_move_assignment : Bool
  /-- `ator-traits::propagate_on_container_swap::value`. -/
  propagate_on_container_swap : Bool
  /-- `ator-traits::is_always_equal::value`. -/
  is_always_equal : Bool
  /-- Allocator equality `a == b`. -/
  allocEq : A → A → Bool
  /-- Equality is reflexive. -/
  allocEq_refl : ∀ a, allocEq a a = true

/-- An exception specification as written in a synopsis. -/
inductive ExceptionSpec where
  /-- `noexcept`. -/
  | noexcept
  /-- `noexcept(cond)`. -/
  | noexceptIf (cond : Bool)
  /-- No exception specification: may throw. -/
  | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- Whether a call may throw according to its exception specification. -/
def ExceptionSpec.mayThrow : ExceptionSpec → Bool
  | noexcept => false
  | noexceptIf c => !c
  | unspecified => true

/-! ### Node handles -/

/-- Allocator-level effects of a node handle member: destroying the owned
`value_type` subobject with `ator-traits::destroy` and deallocating its node
with `rebind_traits<container-node-type>::deallocate`. -/
inductive NodeEvent (V : Type) where
  /-- `ator-traits::destroy` of the owned element. -/
  | destroy (v : V)
  /-- Deallocation of the container node. -/
  | deallocate
  deriving Repr, DecidableEq

/-- The exposition-only class `node-handle` ([container.node.overview]/3). Its
state is what it owns: an element together with the allocator of the
container the element was extracted from, or nothing. -/
structure NodeHandle (A V : Type) where
  /-- The owned element and allocator; `none` for an empty handle. -/
  owned : Option (A × V)
  deriving Repr

/-- `X::node_type`: a specialization of the `node-handle` class template
([container.node.overview]) for the family's value type and the container's
allocator type `A`. -/
def NodeHandleType (f : Family) (κ α A : Type) : Type :=
  NodeHandle A (ValueType f.kind κ α)

/-- The nested types of an associative container, as a synopsis
([associative.reqmts.general]/8). -/
structure NestedTypes (κ α : Type) where
  /-- `X::key_type` is `Key`. -/
  key_type : Type := κ
  /-- `X::mapped_type` is `T`; present for `map` and `multimap` only. -/
  mapped_type : Option Type
  /-- `X::value_type`. -/
  value_type : Type
  /-- `X::key_compare` is `Compare`. -/
  key_compare : Type
  /-- `X::value_compare`: a binary predicate type. -/
  value_compare : Type
  /-- `X::node_type`. -/
  node_type : Type
  deriving Inhabited

/-- The nested types dictated by the draft for a family with key type `κ`,
mapped type `α`, comparison object type `cmp` and allocator type `A`
([associative.reqmts.general]/8). -/
def NestedTypes.ofFamily (f : Family) (κ α cmp A : Type) : NestedTypes κ α :=
  { key_type := κ
    mapped_type := if f.kind = .mapLike then some α else none
    value_type := ValueType f.kind κ α
    key_compare := cmp
    value_compare := if f.kind = .setLike then cmp else ValueType f.kind κ α → ValueType f.kind κ α → Prop
    node_type := NodeHandleType f κ α A }

/-- `mapped_type` is present exactly for `map` and `multimap`. -/
theorem NestedTypes.mapped_type_ofFamily (f : Family) (κ α cmp A : Type) :
    (NestedTypes.ofFamily f κ α cmp A).mapped_type = if f.kind = .mapLike then some α else none := rfl

/-- `value_type` is `Key` for `set` and `multiset`, `pair<Key, T>` for `map`
and `multimap` ([associative.reqmts.general]/5). -/
theorem NestedTypes.value_type_ofFamily (f : Family) (κ α cmp A : Type) :
    (NestedTypes.ofFamily f κ α cmp A).value_type = ValueType f.kind κ α := rfl

/-- For `set` and `multiset`, `value_compare` is the same type as
`key_compare` ([associative.reqmts.general]/8). -/
theorem NestedTypes.value_compare_setLike (f : Family) (κ α cmp A : Type) (h : f.kind = .setLike) :
    (NestedTypes.ofFamily f κ α cmp A).value_compare = cmp := by simp [NestedTypes.ofFamily, h]

/-- For `map` and `multimap`, `value_compare` is a binary predicate type on
values ([associative.reqmts.general]/8). -/
theorem NestedTypes.value_compare_mapLike (f : Family) (κ α cmp A : Type) (h : f.kind = .mapLike) :
    (NestedTypes.ofFamily f κ α cmp A).value_compare = (ValueType f.kind κ α → ValueType f.kind κ α → Prop) := by
  simp [NestedTypes.ofFamily, h]

/-- `node_type` is the node-handle specialization for the family's value type
and the container's allocator. -/
theorem NestedTypes.node_type_ofFamily (f : Family) (κ α cmp A : Type) :
    (NestedTypes.ofFamily f κ α cmp A).node_type = NodeHandleType f κ α A := rfl

/-- The template argument identifiers used in Table [container.node.compat]:
`tableArg 0` is `K`, `tableArg 1` is `T`, and so on. -/
def tableArg (i : Nat) : CppStd.QualType := CppStd.QualType.unqual (CppStd.CppType.class_ ⟨i⟩)

/-- A container type as written in Table [container.node.compat]: its family
and its template arguments (key, mapped, comparison or hash/equality, and
allocator). -/
structure ContainerInst where
  /-- Which container template. -/
  family : Family
  /-- `K`. -/
  key : CppStd.QualType
  /-- `T` for map-like containers. -/
  mapped : Option CppStd.QualType
  /-- `C` / `H1`. -/
  compare : CppStd.QualType
  /-- `E1` for unordered containers. -/
  equal : Option CppStd.QualType
  /-- `A`. -/
  alloc : CppStd.QualType
  deriving Inhabited

namespace NodeHandle

variable {A V : Type}

/-- `ptr_`: the owned element, or `nullptr`. -/
def ptr (nh : NodeHandle A V) : Option V := nh.owned.map Prod.snd

/-- `alloc_`. -/
def alloc (nh : NodeHandle A V) : Option A := nh.owned.map Prod.fst

/-- `operator bool`: `ptr_ != nullptr`. -/
def nonempty (nh : NodeHandle A V) : Bool := nh.owned.isSome

/-- `empty()`: `ptr_ == nullptr`. -/
def isEmpty (nh : NodeHandle A V) : Bool := nh.owned.isNone

/-- [container.node.overview]/2: a node handle that is not empty contains an
allocator, and an empty node handle contains no allocator. -/
theorem inv (nh : NodeHandle A V) : (nh.ptr).isSome = (nh.alloc).isSome := by
  simp [ptr, alloc]

theorem nonempty_ptr (nh : NodeHandle A V) : nh.nonempty = (nh.ptr).isSome := by
  simp [nonempty, ptr]

theorem isEmpty_eq (nh : NodeHandle A V) : nh.isEmpty = !nh.nonempty := by
  simp [isEmpty, nonempty]

/-- The default constructor: `ptr_()` and `alloc_()`
([container.node.overview]/4, [container.node.cons]). -/
def empty : NodeHandle A V := ⟨none⟩

theorem empty_isEmpty : (empty : NodeHandle A V).isEmpty = true := rfl

theorem empty_ptr : (empty : NodeHandle A V).ptr = none := rfl

theorem empty_alloc : (empty : NodeHandle A V).alloc = none := rfl

/-- Build a handle owning `v` with allocator `a`. -/
def own (a : A) (v : V) : NodeHandle A V := ⟨some (a, v)⟩

theorem own_ptr (a : A) (v : V) : (own a v : NodeHandle A V).ptr = some v := rfl

theorem own_alloc (a : A) (v : V) : (own a v : NodeHandle A V).alloc = some a := rfl

theorem own_nonempty (a : A) (v : V) : (own a v : NodeHandle A V).nonempty = true := rfl

/-- Case analysis on what a handle owns. -/
theorem owned_cases (nh : NodeHandle A V) : nh.owned = none ∨ ∃ p, nh.owned = some p := by
  cases nh.owned with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p, rfl⟩

/-- An empty handle has no allocator; conversely, a handle without an
allocator is empty ([container.node.overview]/2). -/
theorem isEmpty_of_no_alloc (nh : NodeHandle A V) (h : nh.alloc = none) : nh.isEmpty = true := by
  rcases owned_cases nh with ho | ⟨p, ho⟩
  · simp [isEmpty, ho]
  · rw [alloc, ho] at h; simp at h

/-- A non-empty handle contains an allocator. -/
theorem alloc_of_nonempty (nh : NodeHandle A V) (h : nh.nonempty = true) : nh.alloc.isSome = true := by
  rw [← inv, ← nonempty_ptr]; exact h

/-- The owned pair, under the precondition `!empty()`. -/
def owned' (nh : NodeHandle A V) (h : nh.nonempty = true) : A × V := nh.owned.get h

theorem option_get_eq {α : Type} (o : Option α) (p : o.isSome = true) : o = some (o.get p) := by
  cases o with
  | none => exact absurd p (by simp)
  | some a => rfl

theorem owned'_eq (nh : NodeHandle A V) (h : nh.nonempty = true) : nh.owned = some (nh.owned' h) :=
  option_get_eq _ h

/-- `get_allocator()`: `*alloc_`; the precondition is `!empty()`
([container.node.observers]). -/
def get_allocator (nh : NodeHandle A V) (h : nh.nonempty = true) : A := (nh.owned' h).1

theorem get_allocator_spec (nh : NodeHandle A V) (h : nh.nonempty = true) :
    nh.alloc = some (nh.get_allocator h) := by
  rw [alloc, owned'_eq]
  rfl

/-- `value()`: a reference to the `value_type` subobject owned by the handle;
the precondition is `!empty()`. Not present for map containers. -/
def value (nh : NodeHandle A V) (h : nh.nonempty = true) : V := (nh.owned' h).2

/-- `value()` refers to the element `ptr_` points to. -/
theorem value_spec (nh : NodeHandle A V) (h : nh.nonempty = true) : nh.ptr = some (nh.value h) := by
  rw [ptr, owned'_eq]
  rfl

/-- `key()`: a non-const reference to the `key_type` member of the owned
`pair<Key, T>` ([container.node.observers]). -/
def key {κ α : Type} (nh : NodeHandle A (κ × α)) (h : nh.nonempty = true) : κ :=
  (nh.value h).1

/-- `mapped()`: a reference to the `mapped_type` member. -/
def mapped {κ α : Type} (nh : NodeHandle A (κ × α)) (h : nh.nonempty = true) : α :=
  (nh.value h).2

/-- Modifying the key through the reference returned by `key()` is permitted
(remarks on `key()` in [container.node.observers]): the handle still owns
an element, with the same allocator, whose key is the modified one. -/
def modifyKey {κ α : Type} (nh : NodeHandle A (κ × α)) (h : nh.nonempty = true) (f : κ → κ) :
    NodeHandle A (κ × α) :=
  own (nh.get_allocator h) (f (nh.key h), nh.mapped h)

theorem modifyKey_nonempty {κ α : Type} (nh : NodeHandle A (κ × α)) (h : nh.nonempty = true) (f : κ → κ) :
    (nh.modifyKey h f).nonempty = true := rfl

theorem modifyKey_alloc {κ α : Type} (nh : NodeHandle A (κ × α)) (h : nh.nonempty = true) (f : κ → κ) :
    (nh.modifyKey h f).alloc = nh.alloc := by rw [modifyKey, own_alloc, get_allocator_spec nh h]

theorem modifyKey_key {κ α : Type} (nh : NodeHandle A (κ × α)) (h : nh.nonempty = true) (f : κ → κ) :
    (nh.modifyKey h f).key (modifyKey_nonempty nh h f) = f (nh.key h) := rfl

theorem modifyKey_mapped {κ α : Type} (nh : NodeHandle A (κ × α)) (h : nh.nonempty = true) (f : κ → κ) :
    (nh.modifyKey h f).mapped (modifyKey_nonempty nh h f) = nh.mapped h := rfl

/-- The destructor ([container.node.dtor]): if `ptr_ != nullptr`, destroys the
owned element and deallocates its node. -/
def dtorEvents (nh : NodeHandle A V) : List (NodeEvent V) :=
  match nh.ptr with
  | some v => [.destroy v, .deallocate]
  | none => []

theorem dtorEvents_eq_nil (nh : NodeHandle A V) : nh.dtorEvents = [] ↔ nh.ptr = none := by
  cases h : nh.ptr with
  | none => simp [dtorEvents, h]
  | some v => simp [dtorEvents, h]

theorem dtorEvents_of_nonempty (nh : NodeHandle A V) (v : V) (h : nh.ptr = some v) :
    nh.dtorEvents = [.destroy v, .deallocate] := by simp [dtorEvents, h]

theorem dtorEvents_of_own (a : A) (v : V) :
    (own a v : NodeHandle A V).dtorEvents = [.destroy v, .deallocate] :=
  dtorEvents_of_nonempty _ v (own_ptr a v)

/-- Replace the allocator of what a handle owns. -/
def withAlloc (o : Option A) (nh : NodeHandle A V) : NodeHandle A V :=
  ⟨match nh.owned with
    | some (_, v) => o.map (fun a => (a, v))
    | none => none⟩

theorem withAlloc_ptr (o : Option A) (nh : NodeHandle A V) (hn : nh.nonempty = true) (ho : o.isSome = true) :
    (nh.withAlloc o).ptr = nh.ptr := by
  rcases owned_cases nh with hp | ⟨p, hp⟩
  · simp [nonempty, hp] at hn
  · cases o with
    | none => simp at ho
    | some a => simp only [withAlloc, ptr, hp, Option.map_some, Function.comp_apply]

theorem withAlloc_alloc (o : Option A) (nh : NodeHandle A V) (hn : nh.nonempty = true) :
    (nh.withAlloc o).alloc = o := by
  rcases owned_cases nh with ho | ⟨p, ho⟩
  · simp [nonempty, ho] at hn
  · cases o <;> simp only [withAlloc, ho, alloc, Option.map_some, Option.map_none, Function.comp_apply]

/-- The move constructor ([container.node.cons]/1): the new handle takes
`nh.ptr_` and `nh.alloc_`; `nh` is left empty. Returns the new handle and
`nh` after the construction. -/
def moveCtor (nh : NodeHandle A V) : NodeHandle A V × NodeHandle A V :=
  (nh, empty)

theorem moveCtor_new_ptr (nh : NodeHandle A V) : (nh.moveCtor).1.ptr = nh.ptr := rfl

theorem moveCtor_new_alloc (nh : NodeHandle A V) : (nh.moveCtor).1.alloc = nh.alloc := rfl

theorem moveCtor_source_empty (nh : NodeHandle A V) : (nh.moveCtor).2 = empty := rfl

theorem moveCtor_new_nonempty (nh : NodeHandle A V) : (nh.moveCtor).1.nonempty = nh.nonempty := rfl

/-! ### Move assignment ([container.node.cons]/2–5) -/

/-- Precondition of the move assignment ([container.node.cons]/2): `!alloc_`,
or `propagate_on_container_move_assignment`, or `alloc_ == nh.alloc_`. -/
def MoveAssignable (t : AllocTraits A) (nh nh' : NodeHandle A V) : Prop :=
  nh.alloc = none ∨ t.propagate_on_container_move_assignment = true ∨
    ∃ a b, nh.alloc = some a ∧ nh'.alloc = some b ∧ t.allocEq a b = true

/-- Whether `alloc_` is move-assigned from `nh.alloc_`. -/
def moveAssignPropagates (t : AllocTraits A) (nh : NodeHandle A V) : Bool :=
  nh.alloc.isNone || t.propagate_on_container_move_assignment

theorem moveAssignPropagates_false {t : AllocTraits A} {nh : NodeHandle A V}
    (h : nh.moveAssignPropagates t = false) :
    nh.alloc.isNone = false ∧ t.propagate_on_container_move_assignment = false := by
  cases h1 : nh.alloc.isNone with
  | true => rw [moveAssignPropagates, h1] at h; simp at h
  | false =>
    cases h2 : t.propagate_on_container_move_assignment with
    | true => rw [moveAssignPropagates, h1, h2] at h; simp at h
    | false => exact ⟨by simp [h1], by simp [h2]⟩

/-- If neither `this` nor the traits propagate, `nh` has an allocator (that
must be equal to `this`'s). -/
theorem moveAssignable_allocs {t : AllocTraits A} {nh nh' : NodeHandle A V}
    (h : MoveAssignable t nh nh') (h1 : nh.moveAssignPropagates t = false) :
    nh'.alloc.isSome = true := by
  have ⟨h1, h2⟩ := moveAssignPropagates_false h1
  rcases h with h | h | h
  · rw [h] at h1; simp [alloc] at h1
  · rw [h] at h2; simp at h2
  · rcases h with ⟨a, b, ha, hb, _⟩; simp [hb]

/-- Move assignment `operator=(nh&&)` ([container.node.cons]/2–5). Returns
`*this` (the assigned handle), `nh` afterwards, and the events produced:
the old element (if any) is destroyed and its node deallocated, then
`ptr_` becomes `nh.ptr_`; `alloc_` is move-assigned from `nh.alloc_` when
`this` has no allocator or the traits propagate on move assignment; `nh` is
left empty. -/
def moveAssign (t : AllocTraits A) (nh nh' : NodeHandle A V) :
    NodeHandle A V × NodeHandle A V × List (NodeEvent V) :=
  (nh'.withAlloc (if nh.moveAssignPropagates t then nh'.alloc else nh.alloc), empty, nh.dtorEvents)

/-- The allocator assigned to `*this` is present whenever `nh` is not empty. -/
theorem moveAssign_alloc_isSome (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (h : MoveAssignable t nh nh') (hn : nh'.nonempty = true) :
    (if nh.moveAssignPropagates t then nh'.alloc else nh.alloc).isSome = true := by
  cases hc : nh.moveAssignPropagates t with
  | true => rw [if_pos rfl]; exact alloc_of_nonempty nh' hn
  | false =>
    rw [if_neg (by simp)]
    have h1 := (moveAssignPropagates_false hc).1
    cases ha : nh.alloc with
    | none => rw [ha] at h1; simp at h1
    | some a => rfl

theorem moveAssign_returns (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (h : MoveAssignable t nh nh') (hn : nh'.nonempty = true) :
    (nh.moveAssign t nh').1.ptr = nh'.ptr :=
  withAlloc_ptr _ _ hn (moveAssign_alloc_isSome t nh nh' h hn)

/-- [container.node.cons]/2, last bullet: `nh` is left empty. -/
theorem moveAssign_source_empty (t : AllocTraits A) (nh nh' : NodeHandle A V) :
    (nh.moveAssign t nh').2.1 = empty := rfl

/-- The events of the assignment are those of destroying the previous value. -/
theorem moveAssign_events (t : AllocTraits A) (nh nh' : NodeHandle A V) :
    (nh.moveAssign t nh').2.2 = nh.dtorEvents := rfl

theorem withAlloc_nonempty (o : Option A) (nh : NodeHandle A V) (h : nh.nonempty = true) :
    (nh.withAlloc o).nonempty = o.isSome := by
  rcases owned_cases nh with ho | ⟨p, ho⟩
  · simp [nonempty, ho] at h
  · simp [withAlloc, nonempty, ho]

/-- The result owns what `nh` owned, provided the precondition holds: the
assigned allocator is present whenever `nh` is not empty. -/
theorem moveAssign_nonempty (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (h : MoveAssignable t nh nh') (hn : nh'.nonempty = true) :
    (nh.moveAssign t nh').1.nonempty = true := by
  rw [moveAssign, withAlloc_nonempty _ _ hn]
  exact moveAssign_alloc_isSome t nh nh' h hn

/-- `alloc_` is move-assigned when `this` has no allocator or the traits
propagate on move assignment. -/
theorem moveAssign_alloc_propagates (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (h : MoveAssignable t nh nh') (hc : nh.moveAssignPropagates t = true)
    (hn : nh'.nonempty = true) :
    (nh.moveAssign t nh').1.alloc = nh'.alloc := by
  rw [moveAssign, withAlloc_alloc _ _ hn, if_pos hc]

/-- Otherwise `alloc_` is unchanged. -/
theorem moveAssign_alloc_keeps (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (h : MoveAssignable t nh nh') (hc : nh.moveAssignPropagates t = false)
    (hn : nh'.nonempty = true) :
    (nh.moveAssign t nh').1.alloc = nh.alloc := by
  rw [moveAssign, withAlloc_alloc _ _ hn, if_neg (by simp [hc])]

/-! ### `swap` ([container.node.modifiers]) -/

/-- Precondition of `swap` ([container.node.modifiers]/1): `!alloc_`, or
`!nh.alloc_`, or `propagate_on_container_swap`, or `alloc_ == nh.alloc_`. -/
def Swappable (t : AllocTraits A) (nh nh' : NodeHandle A V) : Prop :=
  nh.alloc = none ∨ nh'.alloc = none ∨ t.propagate_on_container_swap = true ∨
    ∃ a b, nh.alloc = some a ∧ nh'.alloc = some b ∧ t.allocEq a b = true

/-- Whether the allocators are swapped. -/
def swapPropagates (t : AllocTraits A) (nh nh' : NodeHandle A V) : Bool :=
  nh.alloc.isNone || (nh'.alloc.isNone || t.propagate_on_container_swap)

theorem swapPropagates_false {t : AllocTraits A} {nh nh' : NodeHandle A V}
    (h : nh.swapPropagates t nh' = false) :
    nh.alloc.isNone = false ∧ nh'.alloc.isNone = false ∧ t.propagate_on_container_swap = false := by
  simp only [swapPropagates, Bool.or_eq_true, Bool.not_eq_true, not_or] at h
  simpa using h

/-- If neither handle lacks an allocator and the traits do not propagate, the
allocators are equal. -/
theorem swappable_allocs {t : AllocTraits A} {nh nh' : NodeHandle A V} (h : Swappable t nh nh')
    (h1 : nh.swapPropagates t nh' = false) :
    ∃ a b, nh.alloc = some a ∧ nh'.alloc = some b ∧ t.allocEq a b = true := by
  have ⟨h1, h2, h3⟩ := swapPropagates_false h1
  rcases h with h | h | h | h
  · rw [h] at h1; simp at h1
  · rw [h] at h2; simp at h2
  · rw [h] at h3; simp at h3
  · exact h

/-- The member `swap(nh)` ([container.node.modifiers]/2): swaps `ptr_` with
`nh.ptr_`, and swaps `alloc_` with `nh.alloc_` when either handle has no
allocator or the traits propagate on container swap. Returns the two handles
afterwards. -/
def swap (t : AllocTraits A) (nh nh' : NodeHandle A V) : NodeHandle A V × NodeHandle A V :=
  (nh'.withAlloc (if nh.swapPropagates t nh' then nh'.alloc else nh.alloc),
   nh.withAlloc (if nh.swapPropagates t nh' then nh.alloc else nh'.alloc))

/-- The allocators after a swap are present whenever both handles are
non-empty. -/
theorem swap_alloc_isSome (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (h1 : nh'.nonempty = true) (h2 : nh.nonempty = true) :
    (if nh.swapPropagates t nh' then nh'.alloc else nh.alloc).isSome = true ∧
      (if nh.swapPropagates t nh' then nh.alloc else nh'.alloc).isSome = true := by
  cases hc : nh.swapPropagates t nh' with
  | true =>
    constructor <;> simp only [if_pos] <;> exact alloc_of_nonempty _ (by assumption)
  | false =>
    rw [if_neg (by simp), if_neg (by simp)]
    exact ⟨alloc_of_nonempty nh h2, alloc_of_nonempty nh' h1⟩

/-- The allocators are swapped when the traits propagate or either handle is
empty. -/
theorem swap_alloc_propagates (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (hc : nh.swapPropagates t nh' = true)
    (h1 : nh'.nonempty = true) (h2 : nh.nonempty = true) :
    (nh.swap t nh').1.alloc = nh'.alloc ∧ (nh.swap t nh').2.alloc = nh.alloc := by
  rw [swap, withAlloc_alloc _ _ h1, withAlloc_alloc _ _ h2, if_pos hc, if_pos hc]
  constructor <;> rfl

/-- Otherwise the allocators are unchanged (and equal). -/
theorem swap_alloc_keeps (t : AllocTraits A) (nh nh' : NodeHandle A V) (h : Swappable t nh nh')
    (hc : nh.swapPropagates t nh' = false)
    (h1 : nh'.nonempty = true) (h2 : nh.nonempty = true) :
    (nh.swap t nh').1.alloc = nh.alloc ∧ (nh.swap t nh').2.alloc = nh'.alloc := by
  rw [swap, withAlloc_alloc _ _ h1, withAlloc_alloc _ _ h2, if_neg (by simp [hc]), if_neg (by simp [hc])]
  constructor <;> rfl

theorem swap_ptr (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (h1 : nh'.nonempty = true) (h2 : nh.nonempty = true) :
    (nh.swap t nh').1.ptr = nh'.ptr ∧ (nh.swap t nh').2.ptr = nh.ptr :=
  ⟨withAlloc_ptr _ _ h1 (swap_alloc_isSome t nh nh' h1 h2).1,
    withAlloc_ptr _ _ h2 (swap_alloc_isSome t nh nh' h1 h2).2⟩

/-- After a swap, the handles own what the other one owned. -/
theorem swap_nonempty (t : AllocTraits A) (nh nh' : NodeHandle A V)
    (h1 : nh'.nonempty = true) (h2 : nh.nonempty = true) :
    (nh.swap t nh').1.nonempty = nh'.nonempty ∧ (nh.swap t nh').2.nonempty = nh.nonempty := by
  have hi := swap_alloc_isSome t nh nh' h1 h2
  refine ⟨?_, ?_⟩
  · rw [swap, withAlloc_nonempty _ _ h1, hi.1, h1]
  · rw [swap, withAlloc_nonempty _ _ h2, hi.2, h2]

/-- The exception specification of `swap`:
`noexcept(propagate_on_container_swap || is_always_equal)`. -/
def swapExn (t : AllocTraits A) : ExceptionSpec :=
  .noexceptIf (t.propagate_on_container_swap || t.is_always_equal)

theorem swap_mayThrow (t : AllocTraits A) :
    (swapExn t).mayThrow = !(t.propagate_on_container_swap || t.is_always_equal) := by
  simp [swapExn, ExceptionSpec.mayThrow]

/-- The friend `swap(x, y)` calls `x.swap(y)` and has the same exception
specification. -/
def swapFriend (t : AllocTraits A) (x y : NodeHandle A V) (h : Swappable t x y) : NodeHandle A V × NodeHandle A V :=
  x.swap t y

theorem swapFriend_swap (t : AllocTraits A) (x y : NodeHandle A V) (h : Swappable t x y) :
    swapFriend t x y h = x.swap t y := rfl

/-- If the allocators are swapped, the precondition holds. -/
theorem swappable_of_propagates {t : AllocTraits A} {nh nh' : NodeHandle A V}
    (hc : nh.swapPropagates t nh' = true) : Swappable t nh nh' := by
  simp only [swapPropagates, alloc, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact Or.inl (Option.isNone_iff_eq_none.mp hc)
  · rcases hc with hc | hc
    · exact Or.inr (Or.inl (Option.isNone_iff_eq_none.mp hc))
    · exact Or.inr (Or.inr (Or.inl hc))

/-- The precondition depends only on the allocators. -/
theorem Swappable.congr {t : AllocTraits A} {a b a' b' : NodeHandle A V} (h : Swappable t a b)
    (ha : a'.alloc = a.alloc) (hb : b'.alloc = b.alloc) : Swappable t a' b' := by
  rcases h with h | h | h | h
  · rw [← ha] at h; exact Or.inl h
  · rw [← hb] at h; exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rw [← ha, ← hb] at h; exact Or.inr (Or.inr (Or.inr h))

/-- Swapping twice restores both handles; the precondition still holds for
the second swap (it is symmetric and the allocators are merely exchanged). -/
theorem swap_swap (t : AllocTraits A) (nh nh' : NodeHandle A V) (h : Swappable t nh nh')
    (h1 : nh'.nonempty = true) (h2 : nh.nonempty = true) :
    ∃ h' : Swappable t (nh.swap t nh').1 (nh.swap t nh').2,
      (((nh.swap t nh').1.swap t (nh.swap t nh').2).1.ptr = nh.ptr ∧
        ((nh.swap t nh').1.swap t (nh.swap t nh').2).1.alloc = nh.alloc) ∧
      (((nh.swap t nh').1.swap t (nh.swap t nh').2).2.ptr = nh'.ptr ∧
        ((nh.swap t nh').1.swap t (nh.swap t nh').2).2.alloc = nh'.alloc) := by
  cases hc : nh.swapPropagates t nh' with
  | true =>
    have ha := swap_alloc_propagates t nh nh' hc h1 h2
    have hp := swap_ptr t nh nh' h1 h2
    have hn := swap_nonempty t nh nh' h1 h2
    have hc' : (nh.swap t nh').1.swapPropagates t (nh.swap t nh').2 = true := by
      unfold swapPropagates
      rw [ha.1, ha.2, Bool.or_left_comm]
      exact hc
    have hn1 : (nh.swap t nh').2.nonempty = true := by rw [hn.2]; exact h2
    have hn2 : (nh.swap t nh').1.nonempty = true := by rw [hn.1]; exact h1
    refine ⟨swappable_of_propagates hc', ?_, ?_⟩
    · have ha' := swap_alloc_propagates t _ _ hc' hn1 hn2
      have hp' := swap_ptr t _ _ hn1 hn2
      exact ⟨hp'.1.trans hp.2, ha'.1.trans ha.2⟩
    · have ha' := swap_alloc_propagates t _ _ hc' hn1 hn2
      have hp' := swap_ptr t _ _ hn1 hn2
      exact ⟨hp'.2.trans hp.1, ha'.2.trans ha.1⟩
  | false =>
    have ha := swap_alloc_keeps t nh nh' h hc h1 h2
    have hp := swap_ptr t nh nh' h1 h2
    have hn := swap_nonempty t nh nh' h1 h2
    have hc' : (nh.swap t nh').1.swapPropagates t (nh.swap t nh').2 = false := by
      unfold swapPropagates
      rw [ha.1, ha.2]
      exact hc
    have h' := h.congr ha.1 ha.2
    have hn1 : (nh.swap t nh').2.nonempty = true := by rw [hn.2]; exact h2
    have hn2 : (nh.swap t nh').1.nonempty = true := by rw [hn.1]; exact h1
    refine ⟨h', ?_, ?_⟩
    · have ha' := swap_alloc_keeps t _ _ h' hc' hn1 hn2
      have hp' := swap_ptr t _ _ hn1 hn2
      exact ⟨hp'.1.trans hp.2, ha'.1.trans ha.1⟩
    · have ha' := swap_alloc_keeps t _ _ h' hc' hn1 hn2
      have hp' := swap_ptr t _ _ hn1 hn2
      exact ⟨hp'.2.trans hp.1, ha'.2.trans ha.2⟩

end NodeHandle

/-! ### Node compatibility ([container.node.overview]/1) -/

/-- Table [container.node.compat]: container types with compatible nodes. Each
row lists two container types; elements may be transferred in either direction
between the types of a row. -/
def nodeCompatTable : List (ContainerInst × ContainerInst) :=
  let k := tableArg 0
  let t := tableArg 1
  [(⟨.map, k, some t, tableArg 2, none, tableArg 8⟩, ⟨.map, k, some t, tableArg 3, none, tableArg 8⟩),
   (⟨.map, k, some t, tableArg 2, none, tableArg 8⟩, ⟨.multimap, k, some t, tableArg 3, none, tableArg 8⟩),
   (⟨.set, k, none, tableArg 2, none, tableArg 8⟩, ⟨.set, k, none, tableArg 3, none, tableArg 8⟩),
   (⟨.set, k, none, tableArg 2, none, tableArg 8⟩, ⟨.multiset, k, none, tableArg 3, none, tableArg 8⟩),
   (⟨.unorderedMap, k, some t, tableArg 4, some (tableArg 5), tableArg 8⟩,
      ⟨.unorderedMap, k, some t, tableArg 6, some (tableArg 7), tableArg 8⟩),
   (⟨.unorderedMap, k, some t, tableArg 4, some (tableArg 5), tableArg 8⟩,
      ⟨.unorderedMultimap, k, some t, tableArg 6, some (tableArg 7), tableArg 8⟩),
   (⟨.unorderedSet, k, none, tableArg 4, some (tableArg 5), tableArg 8⟩,
      ⟨.unorderedSet, k, none, tableArg 6, some (tableArg 7), tableArg 8⟩),
   (⟨.unorderedSet, k, none, tableArg 4, some (tableArg 5), tableArg 8⟩,
      ⟨.unorderedMultiset, k, none, tableArg 6, some (tableArg 7), tableArg 8⟩)]

/-- The families of each row of Table [container.node.compat]. -/
def nodeCompatFamilies : List (Family × Family) :=
  [(.map, .map), (.map, .multimap), (.set, .set), (.set, .multiset),
   (.unorderedMap, .unorderedMap), (.unorderedMap, .unorderedMultimap),
   (.unorderedSet, .unorderedSet), (.unorderedSet, .unorderedMultiset)]

/-- The rows' families are those of Table [container.node.compat]. -/
theorem nodeCompatTable_families :
    nodeCompatTable.map (fun r => (r.1.family, r.2.family)) = nodeCompatFamilies := by
  decide

/-- The rows of the table, as a decidable test on families. -/
def nodeCompatRow (f g : Family) : Bool :=
  match f, g with
  | .map, .map | .map, .multimap | .set, .set | .set, .multiset
  | .unorderedMap, .unorderedMap | .unorderedMap, .unorderedMultimap
  | .unorderedSet, .unorderedSet | .unorderedSet, .unorderedMultiset => true
  | _, _ => false

theorem nodeCompatFamilies_iff (f g : Family) :
    (f, g) ∈ nodeCompatFamilies ↔ nodeCompatRow f g = true := by
  cases f <;> cases g <;> simp [nodeCompatFamilies, nodeCompatRow]

/-- Two container types have compatible nodes when their families are in the
same row of Table [container.node.compat] (in either order) and they have the
same key, mapped and allocator types; the comparison, hash and equality types
may differ. -/
@[reducible] def CompatibleNodes (x y : ContainerInst) : Prop :=
  (nodeCompatRow x.family y.family = true ∨ nodeCompatRow y.family x.family = true) ∧
    x.key = y.key ∧ x.mapped = y.mapped ∧ x.alloc = y.alloc

/-- Every row of Table [container.node.compat] consists of containers with
compatible nodes, in both directions. -/
theorem nodeCompatTable_all : nodeCompatTable.all (fun r =>
    decide (CompatibleNodes r.1 r.2 ∧ CompatibleNodes r.2 r.1)) = true := by decide

theorem nodeCompatTable_compatible : ∀ row ∈ nodeCompatTable,
    CompatibleNodes row.1 row.2 ∧ CompatibleNodes row.2 row.1 := by
  intro row hm
  have := List.all_eq_true.mp nodeCompatTable_all row hm
  simpa using this

/-- Elements may be transferred in either direction between the container
types in the same row. -/
theorem compatibleNodes_symm {x y : ContainerInst} (h : CompatibleNodes x y) : CompatibleNodes y x := by
  rcases h with ⟨hf | hf, h1, h2, h3⟩
  · exact ⟨Or.inr hf, h1.symm, h2.symm, h3.symm⟩
  · exact ⟨Or.inl hf, h1.symm, h2.symm, h3.symm⟩

/-- Containers in the same row of the table have the same value shape. -/
theorem nodeCompatRow_kind (f g : Family) (h : nodeCompatRow f g = true) : f.kind = g.kind := by
  cases f <;> cases g <;> simp [nodeCompatRow, Family.kind] at h ⊢

/-- Compatible containers have the same key, mapped and allocator types and
the same value shape. -/
theorem compatibleNodes_shared {x y : ContainerInst} (h : CompatibleNodes x y) :
    x.key = y.key ∧ x.mapped = y.mapped ∧ x.alloc = y.alloc ∧ x.family.kind = y.family.kind := by
  rcases h with ⟨hf | hf, h1, h2, h3⟩
  · exact ⟨h1, h2, h3, nodeCompatRow_kind _ _ hf⟩
  · exact ⟨h1, h2, h3, (nodeCompatRow_kind _ _ hf).symm⟩

/-- `map<K, T, C1, A>` and `multimap<K, T, C2, A>` have compatible nodes. -/
theorem compatibleNodes_map_multimap (k t c1 c2 a : CppStd.QualType) : CompatibleNodes
    ⟨.map, k, some t, c1, none, a⟩ ⟨.multimap, k, some t, c2, none, a⟩ :=
  ⟨Or.inl rfl, rfl, rfl, rfl⟩

/-- `set<K, C1, A>` and `multiset<K, C2, A>` have compatible nodes. -/
theorem compatibleNodes_set_multiset (k c1 c2 a : CppStd.QualType) : CompatibleNodes
    ⟨.set, k, none, c1, none, a⟩ ⟨.multiset, k, none, c2, none, a⟩ :=
  ⟨Or.inl rfl, rfl, rfl, rfl⟩

/-- `unordered_map<K, T, H1, E1, A>` and `unordered_multimap<K, T, H2, E2, A>`
have compatible nodes. -/
theorem compatibleNodes_umap_umultimap (k t h1 e1 h2 e2 a : CppStd.QualType) : CompatibleNodes
    ⟨.unorderedMap, k, some t, h1, some e1, a⟩ ⟨.unorderedMultimap, k, some t, h2, some e2, a⟩ :=
  ⟨Or.inl rfl, rfl, rfl, rfl⟩

/-- [container.node.overview]/1: containers with compatible nodes have the same
node handle type: the type depends only on the family's value shape, the key,
mapped and allocator types, which compatible containers share. -/
theorem compatibleNodes_sameNodeType {x y : ContainerInst} (h : CompatibleNodes x y) (κ α A : Type) :
    NodeHandleType x.family κ α A = NodeHandleType y.family κ α A := by
  simp only [NodeHandleType, (compatibleNodes_shared h).2.2.2]

/-- [container.node.overview]/4: whether a user-defined specialization of
`pair` exists for `pair<const Key, T>` or `pair<Key, T>` (meaningful only for
map-like containers). -/
def hasUserPairSpecialization (inst : ContainerInst) : Bool :=
  match inst.mapped with
  | some _ => inst.family.kind == .mapLike
  | none => false

/-- The behavior of operations involving node handles is undefined if a
user-defined `pair` specialization exists; otherwise it is the behavior
specified in [container.node]. -/
def nodeHandleBehavior (inst : ContainerInst) : CppStd.BehaviorClass :=
  if hasUserPairSpecialization inst then .undefined else .defined

theorem nodeHandleBehavior_setLike (inst : ContainerInst) (h : inst.mapped = none) :
    nodeHandleBehavior inst = .defined := by simp [nodeHandleBehavior, hasUserPairSpecialization, h]

/-! ### Insert return type ([container.insert.return]) -/

/-- The exposition-only template `insert-return-type<Iterator, NodeType>`
([container.insert.return]/1): the result of `insert` for containers with
unique keys. -/
structure InsertReturnType (Iterator NodeType : Type) where
  /-- `Iterator position`. -/
  position : Iterator
  /-- `bool inserted`. -/
  inserted : Bool
  /-- `NodeType node`. -/
  node : NodeType
  deriving Repr

/-- [container.insert.return]/2: the three data members are exactly the
fields; two values are equal iff all members are. -/
theorem insertReturnType_eq {I N : Type} (a b : InsertReturnType I N) :
    a = b ↔ a.position = b.position ∧ a.inserted = b.inserted ∧ a.node = b.node := by
  cases a; cases b; simp

end CppStd.Containers.Part02
