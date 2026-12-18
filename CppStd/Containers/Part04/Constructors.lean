import CppStd.Containers.Part04.Common

/-!
# Constructor specifications shared by [deque.cons], [forward.list.cons] and
[hive.cons]

The draft specifies the `(Allocator&)`, `(size_type n, ...)`,
`(size_type n, const T&, ...)`, `(InputIterator first, InputIterator last, ...)`
and `(from_range_t, R&&, ...)` constructors of `deque`, `forward_list` and
`hive` with the same wording; they are specified once here, generically over a
container whose state is built from an allocator, the element sequence and a
container-specific extra component (block limits for `hive`).
-/

namespace CppStd.Containers.Part04

/-- How a container state is built from an allocator, its element sequence and
a container-specific component. -/
structure Shape (α A : Type u) (ε : Type v) (σ : Type w) where
  /-- Build a state. -/
  build : A → List α → ε → σ
  /-- The element sequence of a state. -/
  elems : σ → List α
  /-- The allocator of a state. -/
  alloc : σ → A

/-- What a constructor takes its elements from. -/
inductive CtorSource (α : Type u) where
  /-- No elements: an empty container. -/
  | empty
  /-- `n` default-inserted elements. -/
  | fillN (n : Nat)
  /-- `n` copies of a value. -/
  | copiesN (n : Nat) (value : α)
  /-- The range `[first, last)`. -/
  | range (rg : List α)
  /-- The range `rg` (a `container-compatible-range`). -/
  | fromRange (rg : List α)
  deriving Repr

/-- Arguments of a constructor: the allocator argument, the container-specific
argument (block limits for `hive`) and the source of the elements. -/
structure CtorArgs (α A : Type u) (ε : Type v) where
  /-- The allocator (default `Allocator()`). -/
  alloc : A
  /-- Container-specific argument. -/
  extra : ε
  /-- Where the elements come from. -/
  source : CtorSource α
  deriving Repr

namespace CtorSource

/-- The arguments are those of the `(size_type n, ...)` overload. -/
def isFillN : CtorSource α → Bool | .fillN _ => true | _ => false
/-- The arguments are those of the `(size_type n, const T&, ...)` overload. -/
def isCopiesN : CtorSource α → Bool | .copiesN _ _ => true | _ => false
/-- The arguments are those of the iterator-range overload. -/
def isRange : CtorSource α → Bool | .range _ => true | _ => false
/-- The arguments are those of the `from_range_t` overload. -/
def isFromRange : CtorSource α → Bool | .fromRange _ => true | _ => false

end CtorSource

namespace CtorArgs

/-- The elements of the range arguments, without construction. -/
def sourceElems (a : CtorArgs α A ε) : List α :=
  match a.source with
  | .range rg => rg
  | .fromRange rg => rg
  | _ => []

/-- The elements the constructed container is required to hold, as a function
of the element operations (default insertion and copying). -/
def requiredElems (ops : ElemOps α) (a : CtorArgs α A ε) : List α :=
  match a.source with
  | .fillN n => ops.defaults n
  | .copiesN n v => ops.copies n v
  | _ => a.sourceElems

/-- The number of elements constructed (`n` or `distance(first, last)`). -/
def count (a : CtorArgs α A ε) : Nat :=
  match a.source with
  | .empty => 0
  | .fillN n => n
  | .copiesN n _ => n
  | .range rg => rg.length
  | .fromRange rg => rg.length

theorem requiredElems_length (ops : ElemOps α) (a : CtorArgs α A ε) :
    (requiredElems ops a).length = count a := by
  cases a with
  | mk al ex src =>
    cases src with
    | empty => rfl
    | fillN n => simp [requiredElems, count, ElemOps.defaults]
    | copiesN n v => simp [requiredElems, count, ElemOps.copies]
    | range rg => rfl
    | fromRange rg => rfl

end CtorArgs

section
variable {α A : Type u} {ε : Type v} {σ : Type w}

/-- `explicit X(const Allocator&)`: constructs an empty container using the
specified allocator; constant complexity ([deque.cons]/1-2,
[forward.list.cons]/1-2, [hive.cons]/1-2). -/
def ctorAllocSpec (shape : Shape α A ε σ) : MemberSpec (CtorArgs α A ε) σ Unit :=
  ctorSpec _ σ (fun a => shape.build a.alloc [] a.extra) (fun _ => True) .constant

/-- `explicit X(size_type n, const Allocator& = Allocator())`: expects `T` is
DefaultInsertable; constructs `n` default-inserted elements using the
specified allocator; linear in `n` ([deque.cons]/3-5, [forward.list.cons]/3-5,
[hive.cons]/3-4). -/
def ctorFillNSpec (ops : ElemOps α) (shape : Shape α A ε σ) :
    MemberSpec (CtorArgs α A ε) σ Unit :=
  ctorSpec _ σ (fun a => shape.build a.alloc (ops.defaults a.count) a.extra)
    (fun a => a.source.isFillN ∧ ops.concepts.defaultInsertable = true)
    (.linear CtorArgs.count)

/-- `X(size_type n, const T& value, const Allocator& = Allocator())`: expects
`T` is CopyInsertable; constructs `n` copies of `value` using the specified
allocator; linear in `n` ([deque.cons]/6-8, [forward.list.cons]/6-8,
[hive.cons]/5-6). -/
def ctorCopiesNSpec (ops : ElemOps α) (shape : Shape α A ε σ) :
    MemberSpec (CtorArgs α A ε) σ Unit :=
  ctorSpec _ σ (fun a => shape.build a.alloc (CtorArgs.requiredElems ops a) a.extra)
    (fun a => a.source.isCopiesN ∧ ops.concepts.copyInsertable = true)
    (.linear CtorArgs.count)

/-- `template<class InputIterator> X(InputIterator first, InputIterator last,
const Allocator& = Allocator())`: constructs a container equal to the range
`[first, last)`; linear in `distance(first, last)` ([deque.cons]/9-10,
[forward.list.cons]/9-10, [hive.cons]/7-8). -/
def ctorRangeSpec (shape : Shape α A ε σ) : MemberSpec (CtorArgs α A ε) σ Unit :=
  ctorSpec _ σ (fun a => shape.build a.alloc a.sourceElems a.extra)
    (fun a => a.source.isRange) (.linear CtorArgs.count)

/-- `template<container-compatible-range<T> R> X(from_range_t, R&& rg, const
Allocator& = Allocator())`: constructs a container with the elements of `rg`;
linear in `ranges::distance(rg)` ([deque.cons]/11-12, [forward.list.cons]/11-12,
[hive.cons]/9-10). -/
def ctorFromRangeSpec (shape : Shape α A ε σ) : MemberSpec (CtorArgs α A ε) σ Unit :=
  ctorSpec _ σ (fun a => shape.build a.alloc a.sourceElems a.extra)
    (fun a => a.source.isFromRange) (.linear CtorArgs.count)

/-- On the overloads they specify, the range constructors build the container
from exactly the elements of the range. -/
theorem ctorRangeSpec_effect (shape : Shape α A ε σ) (rg : List α) (a : A) (e : ε) :
    (ctorRangeSpec shape).effect { alloc := a, extra := e, source := .range rg }
        s (shape.build a rg e) := rfl

end

end CppStd.Containers.Part04
