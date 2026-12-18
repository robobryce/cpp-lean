import CppStd.Text.Part05.Results
/-!
# [re.results.general]/2: `match_results` as an allocator-aware sequence container

"The class template `match_results` meets the requirements of an
allocator-aware container ([container.alloc.reqmts]) and of a sequence
container ([container.requirements.general], [sequence.reqmts]) except that
only copy assignment, move assignment, and operations defined for
const-qualified sequence containers are supported and that the semantics of
the comparison operator functions are different from those required for a
container."

This module restates the rows of the three requirement tables that bear on
`match_results` ([container.reqmts], [container.alloc.reqmts],
[sequence.reqmts]) as data and proves, row by row, that the model in
`Results.lean` satisfies them, together with the two exceptions.
-/

namespace CppStd.Text.Part05

/-! ### Complexity phrases of the container tables -/

/-- *Complexity* entries of the container requirement tables, as used for
`match_results`. -/
inductive Complexity where
  /-- "Constant." -/
  | constant
  /-- "Linear." -/
  | linear
  /-- [container.reqmts] `c == b`: "Constant if `c.size() != b.size()`,
  linear otherwise." -/
  | constantIfSizesDiffer
  /-- [container.alloc.reqmts] `X u(rv, m)`: "Constant if
  `m == rv.get_allocator()`, otherwise linear." -/
  | constantIfSameAllocator
  deriving Repr, DecidableEq

/-! ### [container.alloc.reqmts]/2: insertability of the element type -/

/-- [container.alloc.reqmts]/2: the `allocator_traits<A>` operations that
the definitions of *DefaultInsertable*, *MoveInsertable*, *CopyInsertable*,
*EmplaceConstructible* and *Erasable* are phrased with, for a value type
`T`: `construct(m, p, args)` yields the value of `*p` afterwards (`none`
standing for "the expression is ill-formed"), `destroy(m, p)` is
well-formed exactly when `erasable` is `true`, and `construct(m, p, args)`
is well-formed for every argument list when `emplaceOk` is `true`. -/
structure AllocConstruct (A T : Type) where
  /-- `allocator_traits<A>::construct(m, p)`: default-inserted value. -/
  defaultInsert : A → Option T
  /-- `allocator_traits<A>::construct(m, p, rv)`. -/
  moveInsert : A → T → Option T
  /-- `allocator_traits<A>::construct(m, p, v)`. -/
  copyInsert : A → T → Option T
  /-- `allocator_traits<A>::destroy(m, p)` is well-formed. -/
  erasable : Bool
  /-- `allocator_traits<A>::construct(m, p, args)` is well-formed for all
  `args`. -/
  emplaceOk : Bool

/-- [container.alloc.reqmts]/2: "`T` is *MoveInsertable* into `X`": the
expression is well-formed and "the value of `*p` is equivalent to the value
of `rv` before the evaluation", for the element equivalence `equiv`. -/
def IsMoveInsertable (K : AllocConstruct A T) (equiv : T → T → Prop) : Prop :=
  (∀ m rv, (K.moveInsert m rv).isSome) ∧ ∀ m rv w, K.moveInsert m rv = some w → equiv w rv

/-- [container.alloc.reqmts]/2: "`T` is *CopyInsertable* into `X`": in
addition to *MoveInsertable*, `construct(m, p, v)` is well-formed and "the
value of `v` is unchanged and is equivalent to `*p`". -/
def IsCopyInsertable (K : AllocConstruct A T) (equiv : T → T → Prop) : Prop :=
  IsMoveInsertable K equiv ∧ (∀ m v, (K.copyInsert m v).isSome) ∧
    ∀ m v w, K.copyInsert m v = some w → equiv w v

/-- [container.alloc.reqmts]/2: "`T` is *DefaultInsertable* into `X`":
`allocator_traits<A>::construct(m, p)` is well-formed. -/
def IsDefaultInsertable (K : AllocConstruct A T) : Prop := ∀ m, (K.defaultInsert m).isSome

/-- [container.alloc.reqmts]/2: "`T` is *Erasable* from `X`":
`allocator_traits<A>::destroy(m, p)` is well-formed. -/
def IsErasable (K : AllocConstruct A T) : Prop := K.erasable = true

/-- [container.alloc.reqmts]/2: "`T` is *EmplaceConstructible* into `X` from
`args`" for every `args`. -/
def IsEmplaceConstructible (K : AllocConstruct A T) : Prop := K.emplaceOk = true

/-- [container.alloc.reqmts]/3 (`a = t`, `a = rv` *Expects*): `T` is
*CopyAssignable* / *MoveAssignable* ([utility.arg.requirements]): the
assignments are well-formed and leave the target equivalent to the source. -/
structure Assignable (T : Type) where
  /-- `t = v` for lvalues `t`, `v`: the value of `t` afterwards. -/
  assignCopy : T → T → T
  /-- `t = rv` for a non-const rvalue `rv`. -/
  assignMove : T → T → T
  /-- *CopyAssignable* postcondition: `t` is equivalent to `v`. -/
  copyPost : ∀ t v, assignCopy t v = v
  /-- *MoveAssignable* postcondition: `t` is equivalent to the value `rv`
  had before the assignment. -/
  movePost : ∀ t rv, assignMove t rv = rv

/-- [re.submatch.general]: `sub_match` has no user-declared copy/move
assignment ([class.copy.assign]); its members (`pair`, `bool`) are
assignable, so the implicitly-defined assignments leave the target equal to
the source. -/
def SubMatch.assignable (C : Type) : Assignable (SubMatch C) where
  assignCopy _ v := v
  assignMove _ rv := rv
  copyPost _ _ := rfl
  movePost _ _ := rfl

/-- [container.alloc.reqmts]/2 for `T = sub_match<BidirectionalIterator>`:
the element is a trivially copyable aggregate, so placement construction
from a value yields that value; a default allocator constructs the
value-initialized element and destroys elements without qualification. -/
def subMatchConstruct (C A : Type) : AllocConstruct A (SubMatch C) where
  defaultInsert _ := some SubMatch.ctor
  moveInsert _ rv := some rv
  copyInsert _ v := some v
  erasable := true
  emplaceOk := true

/-- `sub_match` is DefaultInsertable, MoveInsertable, CopyInsertable,
EmplaceConstructible and Erasable with respect to every allocator. -/
theorem subMatchConstruct_insertable (C A : Type) :
    IsDefaultInsertable (subMatchConstruct C A) ∧ IsMoveInsertable (subMatchConstruct C A) (· = ·) ∧
      IsCopyInsertable (subMatchConstruct C A) (· = ·) ∧ IsEmplaceConstructible (subMatchConstruct C A) ∧
      IsErasable (subMatchConstruct C A) := by
  refine ⟨fun m => by simp [subMatchConstruct], ⟨fun m rv => by simp [subMatchConstruct], ?_⟩,
    ⟨⟨fun m rv => by simp [subMatchConstruct], fun _ _ _ h => by simp [subMatchConstruct] at h; exact h.symm⟩,
      fun m v => by simp [subMatchConstruct], fun _ _ _ h => by simp [subMatchConstruct] at h; exact h.symm⟩,
    rfl, rfl⟩
  intro m rv w h
  simp [subMatchConstruct] at h
  exact h.symm

/-! ### [container.alloc.reqmts]/2–/3: what the container needs to know about its allocator -/

/-- [allocator.traits] (context) and [container.alloc.reqmts]/3: the
`allocator_traits<allocator_type>` members the requirement table refers to,
besides the propagation flags and `max_size` of `AllocModel`. -/
structure AllocatorTraits (A T : Type) where
  /-- [re.results.general] synopsis: `size_type` is
  `allocator_traits<Allocator>::size_type`. -/
  sizeType : Type
  /-- The propagation flags, `select_on_container_copy_construction` and
  `max_size`. -/
  model : AllocModel A
  /-- `allocator_traits<A>::construct` / `destroy` on the container's
  elements. -/
  construct : AllocConstruct A T

/-- [container.alloc.reqmts]/3 `typename X::allocator_type` *Mandates*:
"`allocator_type::value_type` is the same as `X::value_type`". -/
def AllocatorTraits.valueTypeMatches (_AT : AllocatorTraits A T) (X_valueType : Type) : Prop :=
  T = X_valueType

/-! ### Member types ([re.results.general] synopsis, [container.reqmts] table) -/

namespace MatchResults

/-! Member types: the parameters `C` and `A` are phantom parameters of these
type-level aliases, so the unused-variable linter is turned off here. -/
set_option linter.unusedVariables false
/-- [re.results.general] synopsis: `using value_type = sub_match<BidirectionalIterator>`. -/
def valueType (C A : Type) : Type := SubMatch C

/-- [re.results.general] synopsis: `using const_reference = const value_type&`;
a reference is modeled by the object it designates. -/
def constReference (C A : Type) : Type := SubMatch C

/-- [re.results.general] synopsis: `using reference = value_type&`. -/
def reference (C A : Type) : Type := SubMatch C

/-- [re.results.general] synopsis: `using const_iterator =` an
implementation-defined type; modeled as an index into the stored
sequence. -/
def constIterator (C A : Type) : Type := Nat

/-- [re.results.general] synopsis: `using iterator = const_iterator`. -/
def iterator (C A : Type) : Type := Nat

/-- [re.results.general] synopsis: `using difference_type =
iterator_traits<BidirectionalIterator>::difference_type`. -/
def differenceType (C A : Type) : Type := Int

/-- [re.results.general] synopsis: `using size_type =
allocator_traits<Allocator>::size_type`. -/
def sizeType (C A : Type) : Type := Nat

/-- [re.results.general] synopsis: `using allocator_type = Allocator`. -/
def allocatorType (C A : Type) : Type := A

/-- [re.results.general] synopsis: `using char_type =
iterator_traits<BidirectionalIterator>::value_type`. -/
def charType (C A : Type) : Type := C

/-- [re.results.general] synopsis: `using string_type = basic_string<char_type>`. -/
def stringType (C A : Type) : Type := List C

set_option linter.unusedVariables true

/-- [container.reqmts] `i <=> j` on iterators: the model's `const_iterator`
is an index, so it meets the random access iterator requirements and
`i <=> j` is the ordering of the indices. -/
def iterCompare (i j : Nat) : Ordering := if i < j then .lt else if i = j then .eq else .gt

/-- [container.reqmts] `i == j`, `i != j`, `i < j`, `i <= j`, `i >= j`,
`i > j`, `i - j`, `i <=> j`: where either operand may be a `const_iterator`;
here `iterator` and `const_iterator` are the same type. -/
def iterEq (i j : Nat) : Bool := iterCompare i j == .eq

theorem iterCompare_eq_iff (i j : Nat) : iterCompare i j = .eq ↔ i = j := by
  unfold iterCompare
  split
  · next h => simp [Nat.ne_of_lt h]
  · split
    · next h => simp [h]
    · next h => simp [h]

theorem iterCompare_lt_iff (i j : Nat) : iterCompare i j = .lt ↔ i < j := by
  unfold iterCompare
  split
  · next h => simp [h]
  · next h => simp [h]; split <;> simp

theorem iterCompare_gt_iff (i j : Nat) : iterCompare i j = .gt ↔ j < i := by
  unfold iterCompare
  split
  · next h => simp; omega
  · split
    · next h => simp; omega
    · next h1 h2 => simp; omega

/-- `i - j` for iterators: the difference, in `difference_type`. -/
def iterDiff (i j : Nat) : Int := (i : Int) - (j : Int)

/-- [container.reqmts] `c == b` as required for a container: "`equal(c.begin(),
c.end(), b.begin(), b.end())`" with `sub_match::operator==` ([re.submatch.op]/2);
this is *not* the semantics of `match_results::operator==`
([re.results.nonmember]/1, see `containerEq_ne_opEq` below). -/
def containerEq (cmp : C → C → Ordering) (a b : MatchResults C A) : Bool :=
  a.size == b.size && MatchResults.equalSubs cmp a.elements b.elements

/-- [container.reqmts] `c != b`: "Equivalent to `!(c == b)`". -/
def containerNe (cmp : C → C → Ordering) (a b : MatchResults C A) : Bool := !containerEq cmp a b

/-- [sequence.reqmts] `a.front()`: "*a.begin()" (hard expects: `!a.empty()`).
Not declared in the `match_results` synopsis; given the table's semantics
for the const-qualified view. -/
def front (m : MatchResults C A) : Option (SubMatch C) := m.deref m.begin

/-- [sequence.reqmts] `a.back()`: "Equivalent to: `auto tmp = a.end();
--tmp; return *tmp;`" (hard expects: `!a.empty()`). -/
def back (m : MatchResults C A) : Option (SubMatch C) := m.deref (m.end - 1)

end MatchResults

/-! ### The [container.reqmts] table, restricted to what `match_results` supports -/

/-- Rows of the container requirements table ([container.reqmts]/3–/9) and
of the paragraphs that follow it ([container.reqmts]/12), named by their
*Expression* column. Rows for which `match_results` only provides the
const-qualified or the copy/move-assignment form are read on that form. -/
inductive ContRow where
  /-- `typename X::value_type` -/
  | valueType
  /-- `typename X::reference` -/
  | reference
  /-- `typename X::const_reference` -/
  | constReference
  /-- `typename X::iterator` -/
  | iterator
  /-- `typename X::const_iterator` -/
  | constIterator
  /-- `typename X::difference_type` -/
  | differenceType
  /-- `typename X::size_type` -/
  | sizeType
  /-- `X u; X u = X();` -/
  | ctorDefault
  /-- `X u(v); X u = v;` -/
  | ctorCopy
  /-- `X u(rv); X u = rv;` -/
  | ctorMove
  /-- `t = v` -/
  | assignCopy
  /-- `t = rv` -/
  | assignMove
  /-- `a.~X()` -/
  | destruct
  /-- `b.begin()` -/
  | begin
  /-- `b.end()` -/
  | end
  /-- `b.cbegin()` -/
  | cbegin
  /-- `b.cend()` -/
  | cend
  /-- `i <=> j` -/
  | iterSpaceship
  /-- `c == b` -/
  | opEq
  /-- `c != b` -/
  | opNe
  /-- `t.swap(s)` -/
  | swapMember
  /-- `swap(t, s)` -/
  | swapNonMember
  /-- `c.size()` -/
  | size
  /-- `c.max_size()` -/
  | maxSize
  /-- `c.empty()` -/
  | empty
  deriving Repr, DecidableEq

/-- All rows of the table as restated here. -/
def ContRow.all : List ContRow :=
  [.valueType, .reference, .constReference, .iterator, .constIterator, .differenceType, .sizeType,
    .ctorDefault, .ctorCopy, .ctorMove, .assignCopy, .assignMove, .destruct, .begin, .end, .cbegin,
    .cend, .iterSpaceship, .opEq, .opNe, .swapMember, .swapNonMember, .size, .maxSize, .empty]

theorem ContRow.mem_all (r : ContRow) : r ∈ ContRow.all := by
  cases r <;> simp [ContRow.all]

/-- [container.reqmts]: the semantics of each row for `match_results`,
relative to `AllocModel A`, the element constructibility `K`, the default
allocator value `defaultAlloc`, and the `sub_match` comparison `cmp` used
by `operator==`. -/
def ContRow.Holds {C A : Type} (AM : AllocModel A) (K : AllocConstruct A (SubMatch C))
    (defaultAlloc : A) (cmp : C → C → Ordering) : ContRow → Prop
  | .valueType => IsErasable K
  | .reference => MatchResults.reference C A = MatchResults.valueType C A
  | .constReference => MatchResults.constReference C A = MatchResults.valueType C A
  | .iterator =>
      MatchResults.iterator C A = MatchResults.constIterator C A ∧
        ∀ (m : MatchResults C A) (i : Nat) (s : SubMatch C), m.deref i = some s → s ∈ m.elements
  | .constIterator =>
      MatchResults.valueType C A = SubMatch C ∧
        ∀ (m : MatchResults C A) (i : Nat), i < m.end → ∃ s : SubMatch C, m.deref i = some s
  | .differenceType => MatchResults.differenceType C A = Int
  | .sizeType =>
      MatchResults.sizeType C A = Nat ∧ ∀ d : Int, 0 ≤ d →
        -- `size_type` can represent every non-negative value of `difference_type`
        (d.toNat : Int) = d
  | .ctorDefault =>
      (MatchResults.ctorDefault (C := C) defaultAlloc).empty = true ∧
        (MatchResults.ctorDefault (C := C) defaultAlloc).getAllocator = defaultAlloc
  | .ctorCopy => ∀ m : MatchResults C A, MatchResults.containerEq cmp (MatchResults.ctorCopy AM m) m
  | .ctorMove => ∀ m residue : MatchResults C A,
      MatchResults.containerEq cmp (MatchResults.ctorMove m residue).1 m
  | .assignCopy => ∀ self m : MatchResults C A,
      MatchResults.containerEq cmp (MatchResults.opAssignCopy AM self m) m
  | .assignMove => ∀ self m residue : MatchResults C A,
      MatchResults.containerEq cmp (MatchResults.opAssignMove AM self m residue).1 m
  | .destruct => IsErasable K
  | .begin => ∀ m : MatchResults C A, ∀ s : SubMatch C, m.subs.head? = some s →
      m.deref m.begin = some s
  | .end => ∀ m : MatchResults C A, m.deref m.end = none
  | .cbegin => ∀ m : MatchResults C A, ∀ s : SubMatch C, m.subs.head? = some s →
      m.deref 0 = some s
  | .cend => ∀ m : MatchResults C A, m.deref m.size = none
  | .iterSpaceship => ∀ i j : MatchResults.constIterator C A,
      MatchResults.iterCompare i j = .eq ↔ i = j
  | .opEq => ∀ a b : MatchResults C A, MatchResults.containerEq cmp a b = true ↔
      a.size = b.size ∧ MatchResults.equalSubs cmp a.elements b.elements = true
  | .opNe => ∀ a b : MatchResults C A, MatchResults.containerNe cmp a b = !(MatchResults.containerEq cmp a b)
  | .swapMember => ∀ a b : MatchResults C A,
      MatchResults.SameContents (MatchResults.swap AM (a, b)).1 b ∧
        MatchResults.SameContents (MatchResults.swap AM (a, b)).2 a
  | .swapNonMember => ∀ a b : MatchResults C A,
      MatchResults.nonMemberSwap AM a b = MatchResults.swap AM (a, b)
  | .size => ∀ m : MatchResults C A, (m.end - m.begin : Nat) = m.size
  | .maxSize => ∀ m : MatchResults C A, m.maxSize AM = AM.maxSize m.getAllocator
  | .empty => ∀ m : MatchResults C A, m.empty = (m.begin == m.end)

/-- [container.reqmts]: *Complexity* of each row for `match_results` as
modeled. -/
def ContRow.complexity : ContRow → Complexity
  | .ctorDefault | .ctorCopy | .ctorMove | .assignCopy | .assignMove | .destruct => .linear
  | .opEq => .constantIfSizesDiffer
  | _ => .constant

/-! ### The [container.alloc.reqmts] table -/

/-- Rows of the allocator-aware container requirements table
([container.alloc.reqmts]/3), named by their *Expression* column. -/
inductive AllocRow where
  /-- `typename X::allocator_type` -/
  | allocatorType
  /-- `c.get_allocator()` -/
  | getAllocator
  /-- `X u; X u = X();` -/
  | ctorDefault
  /-- `X u(m);` -/
  | ctorAlloc
  /-- `X u(t, m);` -/
  | ctorCopyAlloc
  /-- `X u(rv);` -/
  | ctorMove
  /-- `X u(rv, m);` -/
  | ctorMoveAlloc
  /-- `a = t` -/
  | assignCopy
  /-- `a = rv` -/
  | assignMove
  /-- `a.swap(b)` -/
  | swap
  deriving Repr, DecidableEq

/-- All rows of the table. -/
def AllocRow.all : List AllocRow :=
  [.allocatorType, .getAllocator, .ctorDefault, .ctorAlloc, .ctorCopyAlloc, .ctorMove,
    .ctorMoveAlloc, .assignCopy, .assignMove, .swap]

theorem AllocRow.mem_all (r : AllocRow) : r ∈ AllocRow.all := by
  cases r <;> simp [AllocRow.all]

/-- [container.alloc.reqmts]/3: the semantics of each row for `match_results`
with allocator traits `AT`, default allocator `defaultAlloc`, element
comparison `cmp`, and `K` the element construction; `linearIf` spells the
conditional complexity of `X u(rv, m)`. -/
def AllocRow.Holds [DecidableEq A] (AT : AllocatorTraits A (SubMatch C)) (defaultAlloc : A)
    (cmp : C → C → Ordering) : AllocRow → Prop
  | .allocatorType =>
      AT.valueTypeMatches (MatchResults.valueType C A) ∧ AT.sizeType = MatchResults.sizeType C A
  | .getAllocator => ∀ m : MatchResults C A, m.getAllocator = m.alloc
  | .ctorDefault =>
      (MatchResults.ctorDefault (C := C) defaultAlloc).empty = true ∧
        (MatchResults.ctorDefault (C := C) defaultAlloc).getAllocator = defaultAlloc
  | .ctorAlloc => ∀ a : A, (MatchResults.ctorAlloc (C := C) a).empty = true ∧
      (MatchResults.ctorAlloc (C := C) a).getAllocator = a
  | .ctorCopyAlloc => ∀ (m : MatchResults C A) (a : A),
      MatchResults.containerEq cmp (MatchResults.ctorCopyAlloc m a) m ∧
        (MatchResults.ctorCopyAlloc m a).getAllocator = a
  | .ctorMove => ∀ m residue : MatchResults C A,
      (MatchResults.ctorMove m residue).1.elements = m.elements ∧
        (MatchResults.ctorMove m residue).1.getAllocator = m.getAllocator
  | .ctorMoveAlloc => ∀ (m residue : MatchResults C A) (a : A),
      (MatchResults.ctorMoveAlloc m residue a).1.elements = m.elements ∧
        (MatchResults.ctorMoveAlloc m residue a).1.getAllocator = a
  | .assignCopy => ∀ self m : MatchResults C A,
      MatchResults.containerEq cmp (MatchResults.opAssignCopy AT.model self m) m = true
  | .assignMove => ∀ self m residue : MatchResults C A,
      MatchResults.containerEq cmp (MatchResults.opAssignMove AT.model self m residue).1 m = true
  | .swap => ∀ a b : MatchResults C A,
      MatchResults.SameContents (MatchResults.swap AT.model (a, b)).1 b ∧
        MatchResults.SameContents (MatchResults.swap AT.model (a, b)).2 a

/-- [container.alloc.reqmts]: the conditional *Complexity* of `X u(rv, m)`. -/
def AllocRow.ctorMoveAllocComplexity [DecidableEq A] (m : MatchResults C A) (a : A) : Complexity :=
  if a = m.getAllocator then .constant else .linear

/-- [container.alloc.reqmts] rows with their *Complexity*. -/
def AllocRow.complexity : AllocRow → Complexity
  | .ctorDefault | .getAllocator | .ctorAlloc | .ctorMove | .swap => .constant
  | .ctorCopyAlloc | .assignCopy | .assignMove => .linear
  | .ctorMoveAlloc => .constantIfSameAllocator
  | .allocatorType => .constant

/-! ### The [sequence.reqmts] table -/

/-- Rows of the sequence container requirements table ([sequence.reqmts]/5),
named by their *Expression* column. -/
inductive SeqRow where
  /-- `X u(n, t)` -/
  | ctorNT
  /-- `X u(i, j)` -/
  | ctorIJ
  /-- `X(from_range, rg)` -/
  | ctorRange
  /-- `X(il)` -/
  | ctorIL
  /-- `a = il` -/
  | assignInitList
  /-- `a.emplace(p, args)` -/
  | emplace
  /-- `a.insert(p, t)` -/
  | insertT
  /-- `a.insert(p, rv)` -/
  | insertRV
  /-- `a.insert(p, n, t)` -/
  | insertNT
  /-- `a.insert(p, i, j)` -/
  | insertIJ
  /-- `a.insert_range(p, rg)` -/
  | insertRange
  /-- `a.insert(p, il)` -/
  | insertIL
  /-- `a.erase(q)` -/
  | erase
  /-- `a.erase(q1, q2)` -/
  | eraseRange
  /-- `a.clear()` -/
  | clear
  /-- `a.assign(i, j)` -/
  | assignIJ
  /-- `a.assign_range(rg)` -/
  | assignRange
  /-- `a.assign(il)` -/
  | assignIL
  /-- `a.assign(n, t)` -/
  | assignNT
  /-- `a.front()` -/
  | front
  /-- `a.back()` -/
  | back
  /-- `a.emplace_front(args)` -/
  | emplaceFront
  /-- `a.emplace_back(args)` -/
  | emplaceBack
  /-- `a.push_front(t)` -/
  | pushFrontT
  /-- `a.push_front(rv)` -/
  | pushFrontRV
  /-- `a.prepend_range(rg)` -/
  | prependRange
  /-- `a.push_back(t)` -/
  | pushBackT
  /-- `a.push_back(rv)` -/
  | pushBackRV
  /-- `a.append_range(rg)` -/
  | appendRange
  /-- `a.pop_front()` -/
  | popFront
  /-- `a.pop_back()` -/
  | popBack
  deriving Repr, DecidableEq

/-- [sequence.reqmts] table: the rows whose *Result* is "`const_reference`
if `a` is of type `const X`", i.e. the operations "defined for
const-qualified sequence containers". -/
def SeqRow.constQualified : SeqRow → Bool
  | .front | .back => true
  | _ => false

/-- [re.results.general]/2: the sequence-container operations supported by
`match_results`: exactly the const-qualified ones; every other row of the
table names a member the synopsis does not declare. -/
def SeqRow.supported (r : SeqRow) : Bool := r.constQualified

theorem SeqRow.supported_iff (r : SeqRow) : r.supported = true ↔ r = .front ∨ r = .back := by
  cases r <;> simp [supported, constQualified]

/-- [sequence.reqmts] table: for the const-qualified rows `match_results`
supports, `a.front()` returns `*a.begin()` and `a.back()` returns
`*(--a.end())` (hard expects `!a.empty()`); every other row is a modifying
operation, i.e. not const-qualified (and so not supported, see
`SeqRow.supported_iff`). -/
def SeqRow.Holds (C A : Type) : SeqRow → Prop
  | .front => ∀ m : MatchResults C A, m.front = m.deref m.begin
  | .back => ∀ m : MatchResults C A, m.back = m.deref (m.end - 1) ∧
      (m.empty = false → m.back = m.subs.getLast?)
  | r => r.constQualified = false

/-- [sequence.reqmts]/3: "The complexities of the expressions are sequence
dependent." For `match_results` the const-qualified operations are constant
time (indexing the stored sequence). -/
def SeqRow.complexity (r : SeqRow) : Complexity := if r.constQualified then .constant else .linear

/-! ### [container.reqmts]/12–/13: allocator replacement and swap -/

/-- [container.reqmts]/12: "Copy constructors for these container types
obtain an allocator by calling `select_on_container_copy_construction` on
the allocator belonging to the container being copied. Move constructors
obtain an allocator by move construction from the allocator belonging to the
container being moved. All other constructors take a `const allocator_type&`
argument." -/
theorem allocators_of_constructors (AM : AllocModel A) (m : MatchResults C A) (a : A) :
    (MatchResults.ctorCopy AM m).getAllocator = AM.selectOnCopy m.getAllocator ∧
      (MatchResults.ctorMove m m).1.getAllocator = m.getAllocator ∧
      (MatchResults.ctorAlloc (C := C) a).getAllocator = a ∧
      (MatchResults.ctorCopyAlloc m a).getAllocator = a ∧
      (MatchResults.ctorMoveAlloc m m a).1.getAllocator = a :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [container.reqmts]/12: "The allocator may be replaced only via
assignment or `swap()`. Allocator replacement is performed by copy
assignment, move assignment, or swapping of the allocator only if
`propagate_on_container_copy_assignment`, `propagate_on_container_move_assignment`
or `propagate_on_container_swap` is `true`." -/
theorem allocators_after_assignment (AM : AllocModel A) (self m residue : MatchResults C A)
    (a b : MatchResults C A) :
    (MatchResults.opAssignCopy AM self m).getAllocator =
        (if AM.propagateOnCopyAssign then m.getAllocator else self.getAllocator) ∧
    (MatchResults.opAssignMove AM self m residue).1.getAllocator =
        (if AM.propagateOnMoveAssign then m.getAllocator else self.getAllocator) ∧
    (MatchResults.swap AM (a, b)).1.getAllocator =
        (if AM.propagateOnSwap then b.getAllocator else a.getAllocator) ∧
    (MatchResults.swap AM (a, b)).2.getAllocator =
        (if AM.propagateOnSwap then a.getAllocator else b.getAllocator) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> (unfold MatchResults.swap; split <;> rfl)

/-- [container.reqmts]/12: "In all container types defined in this Clause,
the member `get_allocator()` returns a copy of the allocator used to
construct the container or, if that allocator has been replaced, a copy of
the most recent replacement." -/
theorem getAllocator_most_recent (AM : AllocModel A) (a : A) (m : MatchResults C A) :
    (MatchResults.opAssignCopy AM (MatchResults.ctorAlloc (C := C) a) m).getAllocator =
      if AM.propagateOnCopyAssign then m.getAllocator else a := by
  simp [MatchResults.getAllocator, MatchResults.ctorAlloc,
    MatchResults.opAssignCopy]

/-- [container.reqmts]/12: "`a.swap(b)` shall exchange the values of `a`
and `b` without invoking any move, copy, or swap operations on the
individual container elements." The stored sequence is exchanged whole. -/
theorem swap_no_element_ops (AM : AllocModel A) (a b : MatchResults C A) :
    (MatchResults.swap AM (a, b)).1.elements = b.elements ∧
      (MatchResults.swap AM (a, b)).2.elements = a.elements ∧
      ∀ i : Nat, (MatchResults.swap AM (a, b)).1.deref i = b.deref i := by
  unfold MatchResults.swap
  split <;> exact ⟨rfl, rfl, fun _ => rfl⟩

/-- [container.reqmts]/12: "If `propagate_on_container_swap::value` is
`true`, then the allocators of `a` and `b` shall also be exchanged;
otherwise, the allocators shall not be swapped, and the behavior is
undefined unless `a.get_allocator() == b.get_allocator()`." -/
def swapBehavior [DecidableEq A] (AM : AllocModel A) (a b : MatchResults C A) : BehaviorClass :=
  if AM.propagateOnSwap || (a.getAllocator == b.getAllocator) then .defined else .undefined

theorem swapBehavior_propagates [DecidableEq A] (AM : AllocModel A) (h : AM.propagateOnSwap = true)
    (a b : MatchResults C A) : swapBehavior AM a b = .defined := by
  simp [swapBehavior, h]

theorem swapBehavior_noPropagate_eq [DecidableEq A] (AM : AllocModel A)
    (h : AM.propagateOnSwap = false) (a b : MatchResults C A)
    (hab : a.getAllocator = b.getAllocator) : swapBehavior AM a b = .defined := by
  simp [swapBehavior, h, hab]

theorem swapBehavior_noPropagate_ne [DecidableEq A] (AM : AllocModel A)
    (h : AM.propagateOnSwap = false) (a b : MatchResults C A)
    (hab : a.getAllocator ≠ b.getAllocator) : swapBehavior AM a b = .undefined := by
  simp [swapBehavior, h, hab]

/-- [container.reqmts]/12: "Every iterator referring to an element in one
container before the swap shall refer to the same element in the other
container after the swap." -/
theorem swap_iterators_follow (AM : AllocModel A) (a b : MatchResults C A) (i : Nat)
    (s : SubMatch C) (h : a.deref i = some s) : (MatchResults.swap AM (a, b)).2.deref i = some s := by
  unfold MatchResults.swap
  split <;> simpa [MatchResults.deref] using h

/-! ### The container's `operator==` and `operator!=` -/

namespace MatchResults

theorem containerEq_refl (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (m : MatchResults C A) : containerEq cmp m m = true := by
  simp [containerEq, equalSubs_refl cmp h]

/-- Two objects with the same result state compare equal as containers,
whatever their allocators. -/
theorem containerEq_of_sameContents (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (r m : MatchResults C A) (hs : SameContents r m) : containerEq cmp r m = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp [containerEq, size, elements, h3, equalSubs_refl cmp h]

theorem equalSubs_symm (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (l₁ l₂ : List (SubMatch C)) (hl : l₁.length = l₂.length) (he : equalSubs cmp l₁ l₂ = true) :
    equalSubs cmp l₂ l₁ = true := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all [equalSubs]
  | cons a as ih =>
    cases l₂ with
    | nil => simp_all
    | cons b bs =>
      simp only [equalSubs, Bool.and_eq_true] at he
      simp only [List.length_cons, List.length_cons, Nat.succ.injEq] at hl
      simp [equalSubs, (SubMatch.opEq_iff cmp h b a).2 ((SubMatch.opEq_iff cmp h a b).1 he.1).symm,
        ih bs hl he.2]

/-- [container.reqmts] `c == b`: *Remarks*: "`==` is an equivalence
relation." -/
theorem containerEq_symm (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (a b : MatchResults C A) (he : containerEq cmp a b = true) : containerEq cmp b a = true := by
  simp only [containerEq, Bool.and_eq_true, beq_iff_eq, MatchResults.size, MatchResults.elements] at he
  simp only [containerEq, Bool.and_eq_true, beq_iff_eq, MatchResults.size, MatchResults.elements]
  exact ⟨he.1.symm, equalSubs_symm cmp h _ _ he.1 he.2⟩

theorem equalSubs_trans (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (l₁ l₂ l₃ : List (SubMatch C))
    (h₁ : equalSubs cmp l₁ l₂ = true) (h₂ : equalSubs cmp l₂ l₃ = true) :
    equalSubs cmp l₁ l₃ = true := by
  induction l₁ generalizing l₂ l₃ with
  | nil => cases l₂ <;> cases l₃ <;> simp [equalSubs] at h₁ h₂ ⊢
  | cons a as ih =>
    cases l₂ with
    | nil => simp [equalSubs] at h₁
    | cons b bs =>
      cases l₃ with
      | nil => simp [equalSubs] at h₂
      | cons c cs =>
        simp only [equalSubs, Bool.and_eq_true] at h₁ h₂
        simp [equalSubs, SubMatch.opEq_trans cmp h a b c h₁.1 h₂.1, ih bs cs h₁.2 h₂.2]

theorem containerEq_trans (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (a b c : MatchResults C A)
    (h₁ : containerEq cmp a b = true) (h₂ : containerEq cmp b c = true) :
    containerEq cmp a c = true := by
  simp only [containerEq, Bool.and_eq_true, beq_iff_eq, MatchResults.size, MatchResults.elements] at h₁ h₂
  simp only [containerEq, Bool.and_eq_true, beq_iff_eq, MatchResults.size, MatchResults.elements]
  exact ⟨h₁.1.trans h₂.1, equalSubs_trans cmp h _ _ _ h₁.2 h₂.2⟩

/-- [container.reqmts] `c != b`: "Equivalent to `!(c == b)`", so `!=` is
the negation of the equivalence relation. -/
theorem containerNe_eq (cmp : C → C → Ordering) (a b : MatchResults C A) :
    containerNe cmp a b = true ↔ containerEq cmp a b = false := by
  simp [containerNe]

/-- [container.reqmts] `c == b` complexity: "Constant if `c.size() !=
b.size()`, linear otherwise": when the sizes differ the comparison is
decided by the sizes alone. -/
theorem containerEq_size_ne (cmp : C → C → Ordering) (a b : MatchResults C A)
    (h : a.size ≠ b.size) : containerEq cmp a b = false := by
  simp [containerEq, h]

set_option linter.unusedSimpArgs false in
/-- [re.results.nonmember]/1: two ready, non-empty results whose prefixes
compare unequal are unequal, whatever the elements and suffix say. -/
theorem opEq_false_of_prefix_ne (cmp : C → C → Ordering)
    (h : ∀ a b, cmp a b = .eq ↔ a = b) (m1 m2 : MatchResults C A)
    (h1 : m1.ready = true) (h2 : m2.ready = true) (e1 : m1.empty = false) (e2 : m2.empty = false)
    (hp : m1.getPrefix.str ≠ m2.getPrefix.str) : opEq cmp m1 m2 = false := by
  unfold opEq
  simp only [h1, h2, e1, e2, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_or,
    Bool.and_true]
  refine Bool.eq_false_of_ne_true (fun ht => ?_)
  have hb : SubMatch.opEq cmp m1.getPrefix m2.getPrefix = true := by
    revert ht
    simp only [Bool.and_eq_true, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, reduceIte]
    rw [if_neg (by decide)]
    simp only [Bool.and_eq_true, Bool.and_true, Bool.true_and]
    exact fun h => And.left (And.left h)
  exact hp ((SubMatch.opEq_iff cmp h _ _).1 hb)

/-- [container.reqmts] `c == b` on two results with one equal element each
is `true`. -/
theorem containerEq_single (cmp : C → C → Ordering)
    (h : ∀ a b, cmp a b = .eq ↔ a = b) (a : A) (c : C) :
    containerEq cmp (ofMatch a [c, c] 0 1 []) (ofMatch a [c, c] 1 2 []) = true := by
  simp only [containerEq, Bool.and_eq_true, beq_iff_eq, ofMatch, size, List.length_cons,
    List.length_nil, elements]
  refine ⟨?_, ?_⟩
  · simp
  · simp only [equalSubs, List.map, Bool.and_true]
    apply (SubMatch.opEq_iff cmp h _ _).2
    rfl

/-- [re.results.general]/2: the semantics of the comparison operator
functions "are different from those required for a container": two results
of matching the same text at different positions have equal elements
(`equal(m1.begin(), m1.end(), m2.begin())`), so a container would compare
them equal, but `match_results::operator==` compares `prefix()` and
`suffix()` too and finds them different. -/
theorem containerEq_ne_opEq (cmp : Char → Char → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b) :
    containerEq cmp (ofMatch () "xab".toList 1 3 []) (ofMatch () "yab".toList 1 3 []) = true ∧
      opEq cmp (ofMatch () "xab".toList 1 3 []) (ofMatch () "yab".toList 1 3 []) = false := by
  refine ⟨?_, opEq_false_of_prefix_ne cmp h _ _ rfl rfl (by simp [ofMatch, empty, size])
    (by simp [ofMatch, empty, size]) ?_⟩
  · simp only [containerEq, Bool.and_eq_true, beq_iff_eq, size, elements, ofMatch, equalSubs, List.map, SubMatch.opEq_iff cmp h, SubMatch.str, range, List.drop, List.take]
    decide
  · simp only [ofMatch, getPrefix, SubMatch.str, range, List.drop, List.take]
    decide

end MatchResults

/-- [re.results.general]/2: "`match_results` meets the requirements of an
allocator-aware container and of a sequence container, except that only
copy assignment, move assignment, and operations defined for
const-qualified sequence containers are supported and that the semantics of
the comparison operator functions are different", relative to the allocator
traits `AT`, the default allocator value, and the `sub_match`
comparison `cmp`. -/
structure MeetsAllocatorAwareSequenceContainer (C A : Type) [DecidableEq A]
    (AT : AllocatorTraits A (SubMatch C)) (defaultAlloc : A) (cmp : C → C → Ordering) where
  /-- Every row of the container requirements table holds for the model. -/
  containerRows : ∀ r : ContRow, r.Holds AT.model AT.construct defaultAlloc cmp
  /-- Every row of the allocator-aware container requirements table holds. -/
  allocRows : ∀ r : AllocRow, r.Holds AT defaultAlloc cmp
  /-- Every row of the sequence container table that is defined for a
  const-qualified sequence container holds. -/
  seqRows : ∀ r : SeqRow, r.supported = true → r.Holds C A
  /-- Only copy assignment, move assignment and const-qualified operations
  are supported: no other sequence-container row is. -/
  onlyConstAndAssign : ∀ r : SeqRow, r.supported = true ↔ r.constQualified = true
  /-- The comparison operators have different semantics from a container's:
  whenever a character `c` exists, two results of matching `c` at different
  positions of `"cc"` have equal elements but compare unequal. -/
  comparisonDiffers : ∀ c : C, ∃ a b : MatchResults C A,
    MatchResults.containerEq cmp a b = true ∧ MatchResults.opEq cmp a b = false

/-- [re.results.general]/2, [re.syn]: the allocator traits of the default
`allocator<sub_match<BidirectionalIterator>>` (so `value_type` is
`sub_match<BidirectionalIterator>`) whose `size_type` is `size_t`. -/
def defaultAllocTraits (AM : AllocModel A) (C : Type) : AllocatorTraits A (SubMatch C) where
  sizeType := Nat
  model := AM
  construct := subMatchConstruct C A

/-- [container.reqmts]: every row of the container requirements table
holds for `match_results`, whatever the allocator model, default allocator,
and `sub_match` comparison, provided the comparison is an equality. -/
theorem contRows_hold (AM : AllocModel A) (K : AllocConstruct A (SubMatch C)) (defaultAlloc : A)
    (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b) (hK : IsErasable K) (r : ContRow) :
    r.Holds AM K defaultAlloc cmp := by
  cases r
  case valueType => exact hK
  case reference => rfl
  case constReference => rfl
  case iterator =>
    refine ⟨rfl, ?_⟩
    intro m i s hs
    simp only [MatchResults.deref, List.getElem?_eq_some_iff] at hs
    obtain ⟨hi, hs'⟩ := hs
    subst hs'
    simp only [MatchResults.elements, List.mem_iff_getElem?]
    exact ⟨i, List.getElem?_eq_getElem hi⟩
  case constIterator =>
    refine ⟨rfl, ?_⟩
    intro m i hi
    exact ⟨m.get i, m.deref_eq_get i ⟨Nat.zero_le i, hi⟩⟩
  case differenceType => rfl
  case sizeType =>
    refine ⟨rfl, fun d hd => ?_⟩
    rw [Int.ofNat_toNat, Int.max_eq_left hd]
  case ctorDefault => exact ⟨rfl, rfl⟩
  case ctorCopy => intro m; exact MatchResults.containerEq_of_sameContents cmp h _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case ctorMove =>
    intro m residue; exact MatchResults.containerEq_of_sameContents cmp h _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case assignCopy =>
    intro self m; exact MatchResults.containerEq_of_sameContents cmp h _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case assignMove =>
    intro self m residue
    exact MatchResults.containerEq_of_sameContents cmp h _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case destruct => exact hK
  case begin =>
    intro m s hs
    simp only [MatchResults.begin, MatchResults.deref]
    have h0 : ∀ l : List (SubMatch C), l[0]? = l.head? := fun l => by cases l <;> rfl
    rw [h0]
    exact hs
  case «end» =>
    intro m
    have hle : m.subs.length ≤ m.end := Nat.le_refl _
    have hle' : m.subs.length ≤ m.size := hle
    simp [MatchResults.deref, MatchResults.end, List.getElem?_eq_none hle']
  case cbegin =>
    intro m s hs
    simp only [MatchResults.deref]
    have h0 : ∀ l : List (SubMatch C), l[0]? = l.head? := fun l => by cases l <;> rfl
    rw [h0]
    exact hs
  case cend =>
    intro m
    have hle : m.subs.length ≤ m.size := Nat.le_refl _
    simp [MatchResults.deref, List.getElem?_eq_none hle]
  case iterSpaceship => intro i j; exact MatchResults.iterCompare_eq_iff i j
  case opEq =>
    intro a b
    simp only [MatchResults.containerEq, Bool.and_eq_true, beq_iff_eq]
  case opNe => intro a b; rfl
  case swapMember => intro a b; exact MatchResults.swap_post AM a b
  case swapNonMember => intro a b; rfl
  case size => intro m; simp [MatchResults.begin, MatchResults.end, MatchResults.size]
  case maxSize => intro m; rfl
  case empty =>
    intro m
    simp only [MatchResults.empty, MatchResults.begin, MatchResults.end, MatchResults.size]
    exact Bool.beq_comm

/-- [container.alloc.reqmts]/3: every row of the allocator-aware container
table holds for `match_results` when the allocator's `value_type` is
`sub_match<BidirectionalIterator>` and its `size_type` is `Nat`. -/
theorem allocRows_hold [DecidableEq A] (AT : AllocatorTraits A (SubMatch C)) (defaultAlloc : A)
    (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b) (hv : AT.valueTypeMatches (SubMatch C))
    (hs : AT.sizeType = Nat) (r : AllocRow) : r.Holds AT defaultAlloc cmp := by
  cases r
  case allocatorType => exact ⟨hv, hs⟩
  case getAllocator => intro m; rfl
  case ctorDefault => exact ⟨rfl, rfl⟩
  case ctorAlloc => intro a; exact ⟨rfl, rfl⟩
  case ctorCopyAlloc =>
    intro m a
    exact ⟨MatchResults.containerEq_of_sameContents cmp h _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  case ctorMove => intro m residue; exact ⟨rfl, rfl⟩
  case ctorMoveAlloc => intro m residue a; exact ⟨rfl, rfl⟩
  case assignCopy =>
    intro self m; exact MatchResults.containerEq_of_sameContents cmp h _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case assignMove =>
    intro self m residue
    exact MatchResults.containerEq_of_sameContents cmp h _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case swap => intro a b; exact MatchResults.swap_post AT.model a b

/-- [sequence.reqmts]: the const-qualified rows hold for `match_results`. -/
theorem seqRows_hold (C A : Type) (r : SeqRow) (hs : r.supported = true) : r.Holds C A := by
  rcases (SeqRow.supported_iff r).1 hs with rfl | rfl
  · intro m; rfl
  · intro m
    refine ⟨rfl, fun _ => ?_⟩
    simp only [MatchResults.back, MatchResults.end, MatchResults.deref]
    rw [List.getLast?_eq_getElem?]
    rfl

/-- [re.results.general]/2: `match_results` meets the allocator-aware
sequence container requirements, with the two stated exceptions. -/
theorem meetsAllocatorAware [DecidableEq A] (AM : AllocModel A) (defaultAlloc : A)
    (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b) :
    MeetsAllocatorAwareSequenceContainer C A (defaultAllocTraits AM C) defaultAlloc cmp where
  containerRows := contRows_hold AM (defaultAllocTraits AM C).construct defaultAlloc cmp h rfl
  allocRows := allocRows_hold _ defaultAlloc cmp h rfl rfl
  seqRows := seqRows_hold C A
  onlyConstAndAssign := fun r => by simp [SeqRow.supported]
  comparisonDiffers := fun c => by
    refine ⟨MatchResults.ofMatch defaultAlloc [c, c] 0 1 [], MatchResults.ofMatch defaultAlloc [c, c] 1 2 [],
      MatchResults.containerEq_single cmp h defaultAlloc c,
      MatchResults.opEq_false_of_prefix_ne cmp h _ _ rfl rfl (by simp [MatchResults.ofMatch, MatchResults.size, MatchResults.empty])
        (by simp [MatchResults.ofMatch, MatchResults.size, MatchResults.empty]) ?_⟩
    simp only [MatchResults.ofMatch, MatchResults.getPrefix, SubMatch.str, range, List.drop,
      List.take]
    simp

/-! ### Checks -/

namespace Sample

/-- The allocator traits of the checks' allocator. -/
def allocTraits : AllocatorTraits Unit (SubMatch Char) := defaultAllocTraits allocModel Char

example : allocTraits.valueTypeMatches (MatchResults.valueType Char Unit) := rfl
#guard ContRow.all.length == 25 ∧ AllocRow.all.length == 10
#guard SeqRow.supported .front && SeqRow.supported .back && !SeqRow.supported .pushBackT
#guard (mr.front == some (mr.get 0) && mr.back == some (mr.get 3) : Bool)
#guard (MatchResults.ctorAlloc () : MatchResults Char Unit).front == none
#guard (MatchResults.ctorAlloc () : MatchResults Char Unit).back == none
#guard MatchResults.iterCompare 2 3 == .lt && MatchResults.iterCompare 3 3 == .eq
#guard MatchResults.containerEq charCmp
  (MatchResults.ofMatch () "xab".toList 1 3 [] : MatchResults Char Unit)
  (MatchResults.ofMatch () "yab".toList 1 3 [])
#guard !MatchResults.opEq charCmp
  (MatchResults.ofMatch () "xab".toList 1 3 [] : MatchResults Char Unit)
  (MatchResults.ofMatch () "yab".toList 1 3 [])
#guard !MatchResults.containerEq charCmp mr (MatchResults.ctorAlloc ())
#guard swapBehavior (C := Char) allocModel (MatchResults.ctorAlloc ()) (MatchResults.ctorAlloc ())
  == .defined
#guard swapBehavior (C := Char) allocModel mr mr == .defined

end Sample

end CppStd.Text.Part05
