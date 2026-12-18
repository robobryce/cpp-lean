import CppStd.Core

/-!
# [containers] — general vocabulary

[containers.general], [container.requirements.pre], [container.intro.reqmts],
and the abstract model of container state, iterators and operation
specifications used by the rest of this unit.
-/

namespace CppStd.Containers.Part01

/-! ## [containers.general] -/

/-- [containers.general]/2, Table [tab:containers.summary]: one row of the
library summary table (subclause label, title, headers). -/
structure SummaryRow where
  subclause : String
  title : String
  headers : List String
  deriving Repr, DecidableEq

/-- [containers.general]/2, Table [tab:containers.summary]: "Containers
library summary". -/
def containersSummary : List SummaryRow :=
  [ ⟨"container.requirements", "Requirements", []⟩,
    ⟨"sequences", "Sequence containers",
      ["<array>", "<deque>", "<forward_list>", "<hive>", "<inplace_vector>", "<list>",
       "<vector>"]⟩,
    ⟨"associative", "Associative containers", ["<map>", "<set>"]⟩,
    ⟨"unord", "Unordered associative containers", ["<unordered_map>", "<unordered_set>"]⟩,
    ⟨"container.adaptors", "Container adaptors",
      ["<queue>", "<stack>", "<flat_map>", "<flat_set>"]⟩,
    ⟨"views", "Views", ["<span>", "<mdspan>"]⟩ ]

/-- [containers.general]/2: all headers of the Containers library, in table
order. -/
def containersHeaders : List String := containersSummary.flatMap (·.headers)

#guard containersSummary.length = 6
#guard containersHeaders.length = 17

/-- [containers.general]/2: no header is listed twice in the summary table. -/
theorem containersHeaders_nodup : containersHeaders.Nodup := by decide

/-- The standard container (and container-like) class templates that the
requirements of [container.requirements] single out by name
([container.reqmts], [container.alloc.reqmts]/1, [sequence.reqmts]). -/
inductive StdContainer where
  | array | deque | forwardList | hive | inplaceVector | list | vector
  /-- `vector<bool>` ([container.requirements.dataraces]/2). -/
  | vectorBool
  | map | set | multimap | multiset
  | unorderedMap | unorderedSet | unorderedMultimap | unorderedMultiset
  | flatMap | flatSet | flatMultimap | flatMultiset
  /-- [basic.string]. -/
  | basicString
  /-- [stacktrace.basic]. -/
  | basicStacktrace
  /-- [re.results]. -/
  | matchResults
  deriving Repr, DecidableEq, Inhabited

namespace StdContainer

/-- [containers.general]/2: the row of Table [tab:containers.summary] whose
subclause defines the container, if it is defined in [containers]. -/
def summarySubclause : StdContainer → Option String
  | array | deque | forwardList | hive | inplaceVector | list | vector | vectorBool =>
      some "sequences"
  | map | set | multimap | multiset => some "associative"
  | unorderedMap | unorderedSet | unorderedMultimap | unorderedMultiset => some "unord"
  | flatMap | flatSet | flatMultimap | flatMultiset => some "container.adaptors"
  | basicString | basicStacktrace | matchResults => none

/-- [containers.general]/2: the header that declares the container, for
those of Table [tab:containers.summary]. -/
def header : StdContainer → Option String
  | array => some "<array>" | deque => some "<deque>" | forwardList => some "<forward_list>"
  | hive => some "<hive>" | inplaceVector => some "<inplace_vector>" | list => some "<list>"
  | vector | vectorBool => some "<vector>"
  | map | multimap => some "<map>" | set | multiset => some "<set>"
  | unorderedMap | unorderedMultimap => some "<unordered_map>"
  | unorderedSet | unorderedMultiset => some "<unordered_set>"
  | flatMap | flatMultimap => some "<flat_map>"
  | flatSet | flatMultiset => some "<flat_set>"
  | basicString | basicStacktrace | matchResults => none

/-- All enumerated standard containers. -/
def all : List StdContainer :=
  [array, deque, forwardList, hive, inplaceVector, list, vector, vectorBool, map, set,
   multimap, multiset, unorderedMap, unorderedSet, unorderedMultimap, unorderedMultiset,
   flatMap, flatSet, flatMultimap, flatMultiset, basicString, basicStacktrace, matchResults]

theorem mem_all (k : StdContainer) : k ∈ all := by cases k <;> decide

/-- [containers.general]/2: every header assigned to a container appears in
the row of the summary table for the container's subclause. -/
theorem header_in_summary :
    ∀ k ∈ all, ∀ h, k.header = some h →
      ∃ r ∈ containersSummary, some r.subclause = k.summarySubclause ∧ h ∈ r.headers := by
  decide

end StdContainer

/-! ## [container.requirements.pre] -/

/-- [container.requirements.pre]/2: the operations on contained objects in
terms of which all complexity requirements of [containers] are stated. -/
inductive ElementOp where
  | construct | copyConstruct | moveConstruct | assign | moveAssign | destroy | compare | swap
  deriving Repr, DecidableEq

/-- [container.requirements.pre]/2: the cost of an evaluation is the number
of operations on the contained objects; work done *inside* such an operation
is not counted. -/
def elementOpCount (trace : List ElementOp) : Nat := trace.length

/-- [container.requirements.pre]/2 (example): the element operations
performed by a copy constructor — one copy construction per contained
object, whatever that object is. -/
def copyTrace {α : Type} (xs : List α) : List ElementOp := xs.map fun _ => .copyConstruct

/-- [container.requirements.pre]/2: copying performs exactly `size` element
operations. -/
theorem copyTrace_count {α : Type} (xs : List α) : elementOpCount (copyTrace xs) = xs.length := by
  simp [elementOpCount, copyTrace]

-- [container.requirements.pre]/2, example: copying a `vector<vector<int>>`
-- with 2 elements costs 2 operations although the elements hold 3 and 4 `int`s.
#guard elementOpCount (copyTrace [[1, 2, 3], [4, 5, 6, 7]]) = 2

/-- Complexity classes used by the requirement tables of
[container.requirements] (`Constant`, `Linear`). -/
inductive Complexity where
  | constant | linear
  deriving Repr, DecidableEq

/-- [container.requirements.pre]/2: meaning of a complexity class. With
multiplicative constant `c`, an evaluation on a container of `n` elements
that performs `cost` element operations is within the bound. -/
def Complexity.Bounds : Complexity → (c n cost : Nat) → Prop
  | .constant, c, _, cost => cost ≤ c
  | .linear, c, n, cost => cost ≤ c * n + c

instance (k : Complexity) (c n cost : Nat) : Decidable (k.Bounds c n cost) := by
  cases k <;> unfold Complexity.Bounds <;> infer_instance

/-- A constant bound is also a linear bound. -/
theorem Complexity.constant_le_linear {c n cost : Nat}
    (h : Complexity.constant.Bounds c n cost) : Complexity.linear.Bounds c n cost := by
  simp only [Complexity.Bounds] at *; omega

/-- [sequence.reqmts]/70 (and [container.requirements.pre]/2): amortized
constant time. `runs` is the set of cost sequences of consecutive
evaluations of the operation; the total cost of every run is bounded by a
constant times the number of evaluations. -/
def AmortizedConstant (runs : List Nat → Prop) : Prop :=
  ∃ c, ∀ l, runs l → l.sum ≤ c * l.length

/-- [container.requirements.pre]/3: `U` in
`allocator_traits<allocator_type>::rebind_traits<U>`: either
`allocator_type::value_type` or an internal type used by the container. -/
inductive RebindTarget where
  | valueType | internalType
  deriving Repr, DecidableEq

/-- [container.requirements.pre]/3: what kind of object an event creates or
destroys: an element of the container, or an object of an internal type
(e.g. a node). -/
inductive ObjectKind where
  | element | internal
  deriving Repr, DecidableEq

/-- [container.requirements.pre]/3: object lifetime events performed by a
container. -/
inductive LifetimeEvent where
  /-- A call of `allocator_traits<allocator_type>::rebind_traits<U>::construct`. -/
  | traitsConstruct (u : RebindTarget) (obj : ObjectKind)
  /-- A call of `allocator_traits<allocator_type>::rebind_traits<U>::destroy`. -/
  | traitsDestroy (u : RebindTarget) (obj : ObjectKind)
  /-- Construction by any other means. -/
  | otherConstruct (obj : ObjectKind)
  /-- Destruction by any other means. -/
  | otherDestroy (obj : ObjectKind)
  deriving Repr, DecidableEq

/-- [container.requirements.pre]/3: elements are constructed and destroyed
through the allocator traits functions, and these functions are called only
for the container's element type, not for internal types. -/
def LifetimeEvent.conforms : LifetimeEvent → Bool
  | .traitsConstruct _ obj | .traitsDestroy _ obj => obj == .element
  | .otherConstruct obj | .otherDestroy obj => obj == .internal

/-- [container.requirements.pre]/3: the rule applies to allocator-aware
containers other than `basic_string`. -/
def constructsViaAllocatorTraits (allocatorAware : Bool) (kind : Option StdContainer)
    (trace : List LifetimeEvent) : Bool :=
  !(allocatorAware && kind != some .basicString) || trace.all (·.conforms)

-- [container.requirements.pre]/3, note: a node-based container constructs the
-- node (internal type) itself and calls `construct` to place the element.
#guard constructsViaAllocatorTraits true (some .list)
  [.otherConstruct .internal, .traitsConstruct .internalType .element,
   .traitsDestroy .internalType .element, .otherDestroy .internal]
#guard !constructsViaAllocatorTraits true (some .list) [.traitsConstruct .internalType .internal]
#guard !constructsViaAllocatorTraits true (some .vector) [.otherConstruct .element]
#guard constructsViaAllocatorTraits true (some .basicString) [.otherConstruct .element]

/-! ## Abstract container state -/

/-- [container.requirements.pre]/1: an object stored in a container. `id` is
the identity of the stored object (what references, pointers and iterators
refer to); `val` is its value. -/
structure Elem (T : Type) where
  id : Nat
  val : T
  deriving Repr, DecidableEq

/-- [container.requirements.pre]/1: "Containers are objects that store other
objects." The abstract state of a container: its elements in iteration
order, the allocator it uses ([container.reqmts]/64), and the identity of its
current past-the-end iterator value. -/
structure CState (T A : Type) where
  elems : List (Elem T)
  alloc : A
  endTag : Nat := 0

namespace CState
variable {T A : Type}

/-- The values of the elements, in order. -/
def vals (s : CState T A) : List T := s.elems.map (·.val)
/-- The identities of the elements, in order. -/
def ids (s : CState T A) : List Nat := s.elems.map (·.id)
/-- [container.reqmts]/53: the number of elements in the container. -/
def size (s : CState T A) : Nat := s.elems.length
/-- Distinct elements are distinct objects. -/
def WF (s : CState T A) : Prop := s.ids.Nodup

@[simp] theorem vals_length (s : CState T A) : s.vals.length = s.size := by simp [vals, size]
@[simp] theorem ids_length (s : CState T A) : s.ids.length = s.size := by simp [ids, size]

end CState

/-! ## Iterators -/

/-- Iterator categories ([iterator.requirements]), ordered by strength. -/
inductive IterCategory where
  | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq

/-- Rank of an iterator category; a category satisfies the requirements of
every category of lower or equal rank ([iterator.requirements.general]). -/
def IterCategory.rank : IterCategory → Nat
  | .input => 0 | .forward => 1 | .bidirectional => 2 | .randomAccess => 3 | .contiguous => 4

instance : LE IterCategory := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : IterCategory) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- The value of a container iterator: it refers to an element (by
identity) or is a past-the-end value. -/
inductive Pos where
  | elem (id : Nat)
  | pastEnd (tag : Nat)
  deriving Repr, DecidableEq

/-- [container.reqmts]/63: an object of a container's `iterator` or
`const_iterator` type. -/
structure Iter where
  pos : Pos
  isConst : Bool := false
  deriving Repr, DecidableEq

/-- Index of the first occurrence of `x`. -/
def findIdx (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if y = x then some 0 else (findIdx x ys).map (· + 1)

theorem findIdx_isSome {x : Nat} : ∀ {l : List Nat}, (findIdx x l).isSome = true ↔ x ∈ l
  | [] => by simp [findIdx]
  | y :: ys => by
    by_cases h : y = x
    · simp [findIdx, h]
    · have ih := @findIdx_isSome x ys
      have h' : ¬ x = y := fun e => h e.symm
      simp [findIdx, h, h', ih]

theorem findIdx_lt {x : Nat} : ∀ {l : List Nat} {i : Nat}, findIdx x l = some i → i < l.length
  | [], _, h => by simp [findIdx] at h
  | y :: ys, i, h => by
    by_cases e : y = x
    · simp [findIdx, e] at h; subst h; simp
    · simp only [findIdx, e, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      have := findIdx_lt hj
      simp; omega

theorem findIdx_getElem {x : Nat} : ∀ {l : List Nat} {i : Nat}, findIdx x l = some i → l[i]? = some x
  | [], _, h => by simp [findIdx] at h
  | y :: ys, i, h => by
    by_cases e : y = x
    · simp [findIdx, e] at h; subst h; simp [e]
    · simp only [findIdx, e, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      simpa using findIdx_getElem hj

namespace CState
variable {T A : Type}

/-- [container.reqmts]/28: `begin()` — an iterator referring to the first
element in the container (the past-the-end value if there is none). -/
def begin (s : CState T A) : Pos :=
  match s.elems with
  | [] => .pastEnd s.endTag
  | e :: _ => .elem e.id

/-- [container.reqmts]/31: `end()` — the past-the-end value for the
container. -/
def «end» (s : CState T A) : Pos := .pastEnd s.endTag

/-- The position of an iterator within the container: `some k` for the
iterator to the `k`-th element, `some size` for `end()`, `none` if the
iterator is not a valid iterator of this container. -/
def index (s : CState T A) : Pos → Option Nat
  | .elem id => findIdx id s.ids
  | .pastEnd t => if t = s.endTag then some s.size else none

/-- A valid iterator of the container ([sequence.reqmts]/2, `p`). -/
def Valid (s : CState T A) (p : Pos) : Prop := (s.index p).isSome = true

/-- A valid dereferenceable iterator of the container ([sequence.reqmts]/2,
`q`). -/
def Dereferenceable (s : CState T A) (p : Pos) : Prop := ∃ id, p = .elem id ∧ id ∈ s.ids

instance (s : CState T A) (p : Pos) : Decidable (s.Valid p) := inferInstanceAs (Decidable (_ = _))

/-- The iterator at index `k` (`begin() + k`); `end()` if `k ≥ size()`. -/
def posAt (s : CState T A) (k : Nat) : Pos :=
  match s.elems[k]? with
  | some e => .elem e.id
  | none => s.end

/-- `*i`: the value of the element an iterator refers to. -/
def deref (s : CState T A) (p : Pos) : Option T :=
  (s.index p).bind fun k => s.vals[k]?

/-- `distance(i, j)` for two iterators of the container
([iterator.operations]). -/
def distance (s : CState T A) (i j : Pos) : Option Int :=
  (s.index i).bind fun a => (s.index j).map fun b => (b : Int) - (a : Int)

theorem index_end (s : CState T A) : s.index s.end = some s.size := by simp [index, «end»]

theorem index_begin (s : CState T A) : s.index s.begin = some 0 := by
  unfold begin
  cases h : s.elems with
  | nil => simp [index, size, h]
  | cons e es => simp [index, ids, h, findIdx]

theorem begin_valid (s : CState T A) : s.Valid s.begin := by simp [Valid, index_begin]
theorem end_valid (s : CState T A) : s.Valid s.end := by simp [Valid, index_end]

theorem begin_eq_posAt (s : CState T A) : s.begin = s.posAt 0 := by
  unfold begin posAt
  cases h : s.elems <;> simp [«end»]

theorem dereferenceable_valid {s : CState T A} {p : Pos} (h : s.Dereferenceable p) : s.Valid p := by
  obtain ⟨id, rfl, hm⟩ := h
  simpa [Valid, index] using findIdx_isSome.mpr hm

/-- A dereferenceable iterator has an index smaller than `size()`. -/
theorem index_lt_of_dereferenceable {s : CState T A} {p : Pos} {k : Nat}
    (h : s.Dereferenceable p) (hk : s.index p = some k) : k < s.size := by
  obtain ⟨id, rfl, _⟩ := h
  have := findIdx_lt (l := s.ids) (by simpa [index] using hk)
  simpa using this

/-- [container.reqmts]/53: `size()` is `distance(begin(), end())`. -/
theorem distance_begin_end (s : CState T A) : s.distance s.begin s.end = some (s.size : Int) := by
  simp [distance, index_begin, index_end]

/-- [container.reqmts]/60, /62: `begin() == end()` exactly when the
container has no elements. -/
theorem begin_eq_end_iff (s : CState T A) : s.begin = s.end ↔ s.elems = [] := by
  unfold begin «end»
  cases h : s.elems <;> simp

/-- An iterator referring to an element stays valid as long as that element
is in the container. -/
theorem valid_elem_iff (s : CState T A) (id : Nat) : s.Valid (.elem id) ↔ id ∈ s.ids := by
  simp [Valid, index, findIdx_isSome]

end CState

/-! ## Operation specifications -/

/-- The types named in the *Result* elements of [container.requirements],
relative to the container type `X` with value type `T`. -/
inductive ResultType where
  | void | bool
  /-- `X&`. -/
  | xRef
  /-- `X::reference`, i.e. `T&`. -/
  | reference
  /-- `X::const_reference`, i.e. `const T&`. -/
  | constReference
  | iterator | constIterator
  | reverseIterator | constReverseIterator
  | sizeType | differenceType
  /-- `X::allocator_type` (`A`). -/
  | allocatorType
  /-- `std::strong_ordering`. -/
  | strongOrdering
  /-- `synth-three-way-result<X::value_type>` ([expos.only.entity]). -/
  | synthThreeWayResult
  deriving Repr, DecidableEq

/-- Specification of one expression or statement of a requirements
subclause, in the form of [structure.specifications]/3: *Result*,
*Constraints*, *Mandates*, *Preconditions*, *Hardened preconditions*,
*Effects*/*Postconditions*/*Returns*/*Throws* (as a relation between the
input `In` and the outcome `Out`), *Complexity* and the "Required for"
*Remarks* of [sequence.reqmts]. -/
structure Spec (In Out : Type) where
  /-- *Result*: the type of the expression; the argument says whether the
  object expression is of type `const X`. -/
  result : Bool → Option ResultType := fun _ => none
  /-- *Constraints*: `some c` if the subclause states conditions `c` for
  participation in overload resolution; `none` if it states none. -/
  constraints : Option Prop := none
  /-- *Mandates*: `some m` if the subclause states conditions `m` which,
  if not met, render the program ill-formed; `none` if it states none. -/
  mandates : Option Prop := none
  /-- *Preconditions*: `some p` for the stated preconditions, violation of
  which results in undefined behavior; `none` if none are stated. -/
  expects : In → Option Prop := fun _ => none
  /-- *Hardened preconditions*: `some p` for the stated conditions, violation
  of which is a contract violation in a hardened implementation and
  undefined behavior otherwise; `none` if none are stated. -/
  hardExpects : In → Option Prop := fun _ => none
  /-- *Effects*, *Postconditions*, *Returns*, *Throws*. -/
  ensures : In → Out → Prop
  /-- *Complexity*, where stated. -/
  complexity : In → Option Complexity := fun _ => none
  /-- The number of elements the complexity is measured against. -/
  measure : In → Nat := fun _ => 0
  /-- *Remarks*: "Required for ..." — the containers that provide an optional
  operation; `none` for operations all containers provide. -/
  requiredFor : Option (List StdContainer) := none

/-- A stated condition holds, or no condition is stated ([structure.specifications]/3:
an absent element imposes nothing). -/
def Spec.Holds (o : Option Prop) : Prop := ∀ p, o = some p → p

/-- The *Constraints* of `S` hold (or none are stated). -/
def Spec.ConstraintsHold {In Out : Type} (S : Spec In Out) : Prop := Spec.Holds S.constraints

/-- The *Mandates* of `S` hold: the program is not ill-formed on their account. -/
def Spec.MandatesHold {In Out : Type} (S : Spec In Out) : Prop := Spec.Holds S.mandates

/-- The *Preconditions* of `S` hold for the input `i` (or none are stated). -/
def Spec.Expects {In Out : Type} (S : Spec In Out) (i : In) : Prop := Spec.Holds (S.expects i)

/-- The *Hardened preconditions* of `S` hold for the input `i` (or none are stated). -/
def Spec.HardExpects {In Out : Type} (S : Spec In Out) (i : In) : Prop :=
  Spec.Holds (S.hardExpects i)

/-- [structure.specifications]/3: a stated *Preconditions* element that is
violated makes the behavior undefined; an absent one imposes nothing. -/
theorem Spec.Expects_of_some {In Out : Type} (S : Spec In Out) {i : In} {p : Prop}
    (h : S.expects i = some p) : S.Expects i ↔ p := by
  simp only [Spec.Expects, Spec.Holds, h, Option.some.injEq]
  exact ⟨fun hall => hall p rfl, fun hp q hq => hq ▸ hp⟩

/-- [structure.specifications]/3: a stated *Mandates* element that fails makes
the program ill-formed; an absent one imposes nothing. -/
theorem Spec.MandatesHold_of_some {In Out : Type} (S : Spec In Out) {m : Prop}
    (h : S.mandates = some m) : S.MandatesHold ↔ m := by
  simp only [Spec.MandatesHold, Spec.Holds, h, Option.some.injEq]
  exact ⟨fun hall => hall m rfl, fun hm q hq => hq ▸ hm⟩

/-- Consequence of the conditions of a `Spec` for a call with input `i`
([structure.specifications]/3): ill-formed if the *Mandates* fail,
undefined behavior if a precondition fails. -/
def Spec.violation {In Out : Type} (S : Spec In Out) (i : In) :
    Conformance × BehaviorClass → Prop
  | (conf, beh) =>
      (conf = .illFormed ↔ ¬ S.MandatesHold) ∧
      (beh = .undefined ↔ ¬ (S.Expects i ∧ S.HardExpects i))

/-- The observable behavior of an implementation of one operation: which
outcomes are possible for an input, and with how many element operations
([container.requirements.pre]/2). -/
abbrev Behavior (In Out : Type) := In → Out → Nat → Prop

/-- An implementation meets a specification ("well-formed and have the
specified semantics", [container.reqmts]/1): whenever the preconditions
hold, every outcome satisfies the effects, and the cost is within the
stated complexity. -/
structure Spec.Meets {In Out : Type} (S : Spec In Out) (b : Behavior In Out) : Prop where
  sound : ∀ i o n, S.Expects i → S.HardExpects i → b i o n → S.ensures i o
  cost : ∃ c, ∀ i o n, S.Expects i → S.HardExpects i → b i o n →
    ∀ k, S.complexity i = some k → k.Bounds c (S.measure i) n

/-- An operation is provided by a given standard container according to the
"Required for" remark. -/
def Spec.requiredOf {In Out : Type} (S : Spec In Out) (k : StdContainer) : Bool :=
  match S.requiredFor with
  | none => true
  | some l => l.contains k

/-! ## [container.intro.reqmts] -/

/-- [container.intro.reqmts]/1: an expression of type (possibly const) `X`,
described by its value category and constness. -/
structure XOperand where
  cat : ValueCategory
  isConst : Bool
  deriving Repr, DecidableEq

namespace XOperand

/-- [container.intro.reqmts]/1: `a` — a value of type `X` (non-const). -/
def isA (o : XOperand) : Bool := !o.isConst
/-- [container.intro.reqmts]/1: `b`, `c` — values of type (possibly const) `X`. -/
def isB (_ : XOperand) : Bool := true
/-- [container.intro.reqmts]/1: `v` — an lvalue of type (possibly const) `X`
or an rvalue of type `const X`. -/
def isV (o : XOperand) : Bool := o.cat == .lvalue || o.isConst
/-- [container.intro.reqmts]/1: `s`, `t` — non-const lvalues of type `X`. -/
def isS (o : XOperand) : Bool := o.cat == .lvalue && !o.isConst
/-- [container.intro.reqmts]/1: `rv` — a non-const rvalue of type `X`. -/
def isRv (o : XOperand) : Bool := o.cat.isRvalue && !o.isConst

/-- [container.intro.reqmts]/1: every operand is exactly one of `v` (copied
from) and `rv` (moved from). -/
theorem v_xor_rv (o : XOperand) : o.isV = !o.isRv := by
  rcases o with ⟨c, k⟩; cases c <;> cases k <;> rfl

/-- [container.intro.reqmts]/1: `s`/`t` operands are also `a` and `v`
operands. -/
theorem isS_imp (o : XOperand) (h : o.isS = true) : o.isA = true ∧ o.isV = true := by
  rcases o with ⟨c, k⟩; cases c <;> cases k <;> simp_all [isS, isA, isV]

end XOperand

/-- A range type `R`, described by the properties the range concepts of
[range.req] ask about. -/
structure RangeType where
  /-- `ranges::input_range<R>` ([range.refinements]). -/
  inputRange : Bool
  /-- `ranges::forward_range<R>`. -/
  forwardRange : Bool
  /-- `ranges::sized_range<R>` ([range.sized]). -/
  sizedRange : Bool
  /-- `ranges::approximately_sized_range<R>` ([range.approximately.sized]). -/
  approximatelySizedRange : Bool
  /-- `ranges::range_reference_t<R>`. -/
  reference : QualType

/-- [container.intro.reqmts]/2: the exposition-only concept
`container-compatible-range<R, T>` =
`ranges::input_range<R> && convertible_to<ranges::range_reference_t<R>, T>`.
`convertibleTo` is `std::convertible_to` ([concept.convertible]). -/
def ContainerCompatibleRange (convertibleTo : QualType → QualType → Prop)
    (R : RangeType) (T : QualType) : Prop :=
  R.inputRange = true ∧ convertibleTo R.reference T

/-- [container.intro.reqmts]/2: a range that is not an input range is not a
container-compatible range, whatever its reference type. -/
theorem not_containerCompatible_of_not_input (conv : QualType → QualType → Prop)
    (R : RangeType) (T : QualType) (h : R.inputRange = false) :
    ¬ ContainerCompatibleRange conv R T := by
  simp [ContainerCompatibleRange, h]

end CppStd.Containers.Part01
