import CppStd.Containers.Part01.Rev

/-!
# [sequence.reqmts]/1–69: sequence containers
-/

namespace CppStd.Containers.Part01

variable {T A : Type}

/-! ## [sequence.reqmts]/1 -/

/-- [sequence.reqmts]/1: the kinds of sequence container the library
provides. -/
inductive SequenceKind where
  /-- A basic kind of sequence container. -/
  | basic
  /-- A sequence container which provides limited sequence operations. -/
  | limited
  deriving Repr, DecidableEq

/-- [sequence.reqmts]/1: the basic kinds of sequence containers are `vector`,
`inplace_vector`, `forward_list`, `list`, and `deque`; `array` and `hive`
are provided as sequence containers which provide limited sequence
operations. -/
def StdContainer.sequenceKind : StdContainer → Option SequenceKind
  | .vector | .inplaceVector | .forwardList | .list | .deque => some .basic
  | .array | .hive => some .limited
  | _ => none

/-- [sequence.reqmts]/1: why a limited sequence container is limited. -/
inductive LimitationReason where
  /-- `array`: it has a fixed number of elements. -/
  | fixedNumberOfElements
  /-- `hive`: insertion order is unspecified. -/
  | insertionOrderUnspecified
  deriving Repr, DecidableEq

/-- [sequence.reqmts]/1: the reason for each limited sequence container. -/
def StdContainer.limitation : StdContainer → Option LimitationReason
  | .array => some .fixedNumberOfElements
  | .hive => some .insertionOrderUnspecified
  | _ => none

/-- [sequence.reqmts]/1: exactly the limited sequence containers have a
limitation reason. -/
theorem StdContainer.limitation_isSome (k : StdContainer) :
    k.limitation.isSome = (k.sequenceKind == some .limited) := by
  cases k <;> rfl

/-- [sequence.reqmts]/1: the container adaptors that construct abstract data
types out of the basic sequence container kinds (or out of other
program-defined sequence containers). -/
inductive ContainerAdaptor where
  | stack | queue | flatMap | flatMultimap | flatSet | flatMultiset
  deriving Repr, DecidableEq

/-- [sequence.reqmts]/1: a sequence container organizes a finite set of
objects, all of the same type, into a strictly linear arrangement: every
element has exactly one position, and positions are totally ordered by
index. -/
theorem strictly_linear (s : CState T A) (hwf : s.WF) (i j : Nat) (id : Nat)
    (hi : s.ids[i]? = some id) (hj : s.ids[j]? = some id) : i = j := by
  have h1 := List.getElem?_eq_some_iff.mp hi
  have h2 := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hi', e1⟩ := h1
  obtain ⟨hj', e2⟩ := h2
  have hp := List.pairwise_iff_getElem.mp hwf
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (e1.trans e2.symm) (hp i j hi' hj' h)
  · exact h
  · exact absurd (e2.trans e1.symm) (hp j i hj' hi' h)

/-! ## [sequence.reqmts]/2: operand conventions -/

/-- [sequence.reqmts]/2: `A` denotes `X::allocator_type` if the qualified-id
`X::allocator_type` is valid and denotes a type ([temp.deduct]) and
`allocator<T>` if it doesn't. -/
def seqAllocatorType {α : Type} (xAllocatorType : Option α) (stdAllocatorOfT : α) : α :=
  xAllocatorType.getD stdAllocatorOfT

/-- [sequence.reqmts]/2: an iterator range `[i, j)` (or a range `rg`, or an
`initializer_list`) used as a source of elements. `items` are the values
`*i`, as `construct` arguments. -/
structure SrcRange (Args : Type) where
  items : List Args
  /-- `i` and `j` meet the *Cpp17InputIterator* requirements. -/
  inputIterator : Bool := true
  /-- The iterators also meet the *Cpp17ForwardIterator* requirements. -/
  forward : Bool
  /-- The iterators refer to elements implicitly convertible to
  `value_type`. -/
  convertible : Bool := true
  /-- `i` or `j` are iterators into `a` / `rg` and `a` overlap. -/
  intoTarget : Bool := false

/-- [sequence.reqmts]/2: `i` and `j` denote iterators that meet the
*Cpp17InputIterator* requirements and refer to elements implicitly
convertible to `value_type`. -/
def SrcRange.Admissible {Args : Type} (r : SrcRange Args) : Prop :=
  r.inputIterator = true ∧ r.convertible = true

/-- [sequence.reqmts]/2: `il` designates an object of type
`initializer_list<value_type>`; `[il.begin(), il.end())` as a source range.
`copyArg v` is the argument pack consisting of the lvalue `v` of type
`const T`. -/
def ilSrc {Args : Type} (copyArg : T → Args) (il : List T) : SrcRange Args :=
  { items := il.map copyArg, forward := true }

/-- [sequence.reqmts]/2: `t` denotes an lvalue or a const rvalue of
`X::value_type`, and `rv` denotes a non-const rvalue of `X::value_type`. -/
inductive ValueOperand (T : Type) where
  | t (v : T)
  | rv (v : T)

/-- The element constructed from a `t` or `rv` operand: a copy via
`construct(m, p, t)` or `construct(m, p, rv)`. -/
def ValueOperand.construct (E : Env T A) (m : A) : ValueOperand T → T
  | .t v => (E.cm.constructCopy (E.insAlloc m) v).1
  | .rv v => (E.cm.constructMove (E.insAlloc m) v).1

/-- The elements constructed from a source range with allocator `m`. -/
def built (E : Env T A) (m : A) (items : List E.Args) : List T :=
  items.map (E.cm.constructArgs (E.insAlloc m))

/-- Outcome of an operation that reads a source range: the container, and how
many times each iterator in the range was dereferenced. -/
structure RangeOut (T A : Type) where
  c : CState T A
  derefs : List Nat

/-- "Each iterator in the range is dereferenced exactly once." -/
def DerefOnce {Args : Type} (src : SrcRange Args) (derefs : List Nat) : Prop :=
  derefs = List.replicate src.items.length 1

/-- "For `vector`, `inplace_vector`, and `deque`". -/
def Env.isContiguousOrDeque (E : Env T A) : Prop :=
  E.isKind [.vector, .inplaceVector, .deque]

/-- "For `vector`, if `R` models `ranges::approximately_sized_range` but not
`ranges::sized_range` or models `ranges::input_range` but not
`ranges::forward_range`". -/
def RangeType.needsMoveInsertable (R : RangeType) : Bool :=
  (R.approximatelySizedRange && !R.sizedRange) || (R.inputRange && !R.forwardRange)

/-! ## [sequence.reqmts]/4–16: constructors and `a = il` -/

/-- [sequence.reqmts]/5–7: `X u(n, t);`; input `(n, t, allocator)`.
*Preconditions*: `T` is *Cpp17CopyInsertable* into `X`.
*Effects*: constructs a sequence container with `n` copies of `t`.
*Postconditions*: `distance(u.begin(), u.end()) == n`. -/
def fillCtorSpec (E : Env T A) : Spec (Nat × T × A) (CState T A) where
  expects := fun _ => some (E.cm.CopyInsertable)
  ensures := fun (n, t, m) u => u.alloc = m ∧
    u.vals = List.replicate n (E.cm.constructCopy (E.insAlloc m) t).1 ∧ u.size = n

/-- [sequence.reqmts]/7: the postcondition follows from the effects. -/
theorem fillCtor_size (u : CState T A) (n : Nat) (x : T) (h : u.vals = List.replicate n x) :
    u.size = n := by
  have := congrArg List.length h
  simpa using this

/-- [sequence.reqmts]/8–10: `X u(i, j);`; input `([i, j), allocator)`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from `*i`. For
`vector`, if the iterator does not meet the *Cpp17ForwardIterator*
requirements, `T` is also *Cpp17MoveInsertable* into `X`.
*Effects*: constructs a sequence container equal to the range `[i, j)`.
Each iterator in the range is dereferenced exactly once.
*Postconditions*: `distance(u.begin(), u.end()) == distance(i, j)`. -/
def rangeCtorSpec (E : Env T A) : Spec (SrcRange E.Args × A) (RangeOut T A) where
  expects := fun (src, _) => some (src.Admissible ∧
    (∀ x ∈ src.items, E.cm.EmplaceConstructible x) ∧
    (E.kind = some .vector → src.forward = false → E.cm.MoveInsertable))
  ensures := fun (src, m) o => o.c.alloc = m ∧ o.c.vals = built E m src.items ∧
    DerefOnce src o.derefs ∧ o.c.size = src.items.length

/-- [sequence.reqmts]/10: the postcondition follows from the effects. -/
theorem built_length (E : Env T A) (m : A) (items : List E.Args) :
    (built E m items).length = items.length := by simp [built]

/-- [sequence.reqmts]/11–14: `X(from_range, rg)`; `R` is the type of `rg`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from
`*ranges::begin(rg)`. For `vector`, if `R` models
`ranges::approximately_sized_range` but not `ranges::sized_range` or models
`ranges::input_range` but not `ranges::forward_range`, `T` is also
*Cpp17MoveInsertable* into `X`.
*Effects*: constructs a sequence container equal to the range `rg`. Each
iterator in the range `rg` is dereferenced exactly once.
*Postconditions*: `distance(begin(), end()) == ranges::distance(rg)`. -/
def fromRangeCtorSpec (E : Env T A) (R : RangeType) :
    Spec (SrcRange E.Args × A) (RangeOut T A) where
  expects := fun (src, _) => some (R.inputRange = true ∧ src.convertible = true ∧
    (∀ x ∈ src.items, E.cm.EmplaceConstructible x) ∧
    (E.kind = some .vector → R.needsMoveInsertable = true → E.cm.MoveInsertable))
  ensures := fun (src, m) o => o.c.alloc = m ∧ o.c.vals = built E m src.items ∧
    DerefOnce src o.derefs ∧ o.c.size = src.items.length

/-- [sequence.reqmts]/13, /64 (*Recommended practice*): if `R` models
`ranges::approximately_sized_range` and `ranges::distance(rg) <=
ranges::reserve_hint(rg)` is `true`, an implementation should not perform
more than `allowed` reallocations (a single one for construction, none for
`assign_range`). -/
def ReallocationRecommendation (R : RangeType) (distance reserveHint allowed reallocations : Nat) :
    Prop :=
  R.approximatelySizedRange = true → distance ≤ reserveHint → reallocations ≤ allowed

/-- [sequence.reqmts]/13: construction: at most a single reallocation. -/
abbrev FromRangeCtorRecommended (R : RangeType) (distance reserveHint reallocations : Nat) :=
  ReallocationRecommendation R distance reserveHint 1 reallocations

/-- [sequence.reqmts]/64: `assign_range`: no reallocation. -/
abbrev AssignRangeRecommended (R : RangeType) (distance reserveHint reallocations : Nat) :=
  ReallocationRecommendation R distance reserveHint 0 reallocations

/-- [sequence.reqmts]/15: `X(il)`. *Effects*: equivalent to
`X(il.begin(), il.end())`. -/
def ilCtorSpec (E : Env T A) (copyArg : T → E.Args) : Spec (List T × A) (RangeOut T A) where
  expects := fun (il, m) => (rangeCtorSpec E).expects (ilSrc copyArg il, m)
  ensures := fun (il, m) o => (rangeCtorSpec E).ensures (ilSrc copyArg il, m) o

/-- [sequence.reqmts]/16–19: `a = il`; input `(a, il)`. *Result*: `X&`.
*Preconditions*: `T` is *Cpp17CopyInsertable* into `X` and
*Cpp17CopyAssignable*.
*Effects*: assigns the range `[il.begin(), il.end())` into `a`. All existing
elements of `a` are either assigned to or destroyed.
*Returns*: `*this` (the outcome `t'` is `a` itself). -/
def ilAssignSpec (E : Env T A) : Spec (CState T A × List T) (MoveAssignOut T A) where
  result := fun _ => some .xRef
  expects := fun _ => some (E.cm.CopyInsertable ∧ E.req.copyAssignable)
  ensures := fun (a, il) o => o.t'.vals.length = il.length ∧
    (∀ (k : Nat) x y, il[k]? = some x → o.t'.vals[k]? = some y → E.cm.equiv x y) ∧
    AllAssignedOrDestroyed a o ∧ o.t'.alloc = a.alloc

/-! ## [sequence.reqmts]/20–44: `emplace`, `insert`, `insert_range` -/

/-- "Inserts ... before `p`" and "Returns: an iterator that points to the
(first) new element, or `p` if nothing was inserted": `p` is at index `k`
of `a`, the new elements occupy indices `k ..` of `a'`, and the returned
iterator (of type `iterator`) is at index `k` of `a'`. -/
def InsertsBefore (a : CState T A) (p : Pos) (new : List T) (a' : CState T A) (r : Iter) :
    Prop :=
  ∃ k, a.index p = some k ∧ a'.vals = a.vals.take k ++ new ++ a.vals.drop k ∧
    a'.index r.pos = some k ∧ r.isConst = false ∧ a'.alloc = a.alloc

/-- Insertion grows the container by the number of inserted elements. -/
theorem InsertsBefore.size {a a' : CState T A} {p : Pos} {new : List T} {r : Iter}
    (h : InsertsBefore a p new a' r) : a'.size = a.size + new.length := by
  obtain ⟨k, _, hv, _⟩ := h
  have := congrArg List.length hv
  simp only [CState.vals_length, List.length_append, List.length_take, List.length_drop] at this
  omega

/-- [sequence.reqmts]/35, /39, /43: when nothing is inserted the contents are
unchanged (and the returned iterator is at the position of `p`). -/
theorem InsertsBefore.nil {a a' : CState T A} {p : Pos} {r : Iter}
    (h : InsertsBefore a p [] a' r) : a'.vals = a.vals ∧ a'.index r.pos = a.index p := by
  obtain ⟨k, hk, hv, hr, _⟩ := h
  refine ⟨?_, hr.trans hk.symm⟩
  simpa using hv

/-- [sequence.reqmts]/20–23: `a.emplace(p, args)`; input `(a, p, args)`.
*Result*: `iterator`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from `args`.
For `vector`, `inplace_vector`, and `deque`, `T` is also
*Cpp17MoveInsertable* into `X` and *Cpp17MoveAssignable*. (`p` is a valid
constant iterator to `a`, /2.)
*Effects*: inserts an object of type `T` constructed with
`std::forward<Args>(args)...` before `p`.
*Returns*: an iterator that points to the new element. -/
def emplaceSpec (E : Env T A) : Spec (CState T A × Pos × E.Args) (CState T A × Iter) where
  result := fun _ => some .iterator
  expects := fun (a, p, args) => some (a.Valid p ∧ E.cm.EmplaceConstructible args ∧
    (E.isContiguousOrDeque → E.cm.MoveInsertable ∧ E.req.moveAssignable))
  ensures := fun (a, p, args) (a', r) =>
    InsertsBefore a p [E.cm.constructArgs (E.insAlloc a.alloc) args] a' r

/-- [sequence.reqmts]/24–31: `a.insert(p, t)` and `a.insert(p, rv)`.
*Result*: `iterator`.
*Preconditions*: `T` is *Cpp17CopyInsertable* (for `t`; *Cpp17MoveInsertable*
for `rv`) into `X`. For `vector`, `inplace_vector`, and `deque`, `T` is also
*Cpp17CopyAssignable* (resp. *Cpp17MoveAssignable*).
*Effects*: inserts a copy of `t` (resp. `rv`) before `p`.
*Returns*: an iterator that points to the copy inserted into `a`. -/
def insertSpec (E : Env T A) : Spec (CState T A × Pos × ValueOperand T) (CState T A × Iter) where
  result := fun _ => some .iterator
  expects := fun (a, p, v) => some (a.Valid p ∧
    match v with
    | .t _ => E.cm.CopyInsertable ∧ (E.isContiguousOrDeque → E.req.copyAssignable)
    | .rv _ => E.cm.MoveInsertable ∧ (E.isContiguousOrDeque → E.req.moveAssignable))
  ensures := fun (a, p, v) (a', r) => InsertsBefore a p [v.construct E a.alloc] a' r

/-- [sequence.reqmts]/32–35: `a.insert(p, n, t)`; input `(a, p, n, t)`.
*Result*: `iterator`.
*Preconditions*: `T` is *Cpp17CopyInsertable* into `X` and
*Cpp17CopyAssignable*.
*Effects*: inserts `n` copies of `t` before `p`.
*Returns*: an iterator that points to the copy of the first element inserted
into `a`, or `p` if `n == 0`. -/
def insertFillSpec (E : Env T A) : Spec (CState T A × Pos × Nat × T) (CState T A × Iter) where
  result := fun _ => some .iterator
  expects := fun (a, p, _, _) => some (a.Valid p ∧ E.cm.CopyInsertable ∧ E.req.copyAssignable)
  ensures := fun (a, p, n, t) (a', r) =>
    InsertsBefore a p (List.replicate n (E.cm.constructCopy (E.insAlloc a.alloc) t).1) a' r

/-- Outcome of a range insertion. -/
structure InsertRangeOut (T A : Type) where
  c : CState T A
  ret : Iter
  derefs : List Nat

/-- [sequence.reqmts]/36–39: `a.insert(p, i, j)`. *Result*: `iterator`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from `*i`. For
`vector`, `inplace_vector`, and `deque`, `T` is also *Cpp17MoveInsertable*
into `X`, and `T` meets the *Cpp17MoveConstructible*, *Cpp17MoveAssignable*,
and *Cpp17Swappable* requirements. Neither `i` nor `j` are iterators into
`a`.
*Effects*: inserts copies of elements in `[i, j)` before `p`. Each iterator
in the range `[i, j)` shall be dereferenced exactly once.
*Returns*: an iterator that points to the copy of the first element inserted
into `a`, or `p` if `i == j`. -/
def insertIterSpec (E : Env T A) :
    Spec (CState T A × Pos × SrcRange E.Args) (InsertRangeOut T A) where
  result := fun _ => some .iterator
  expects := fun (a, p, src) => some (a.Valid p ∧ src.Admissible ∧
    (∀ x ∈ src.items, E.cm.EmplaceConstructible x) ∧
    (E.isContiguousOrDeque → E.cm.MoveInsertable ∧ E.req.moveConstructible ∧
      E.req.moveAssignable ∧ E.req.swappable) ∧
    src.intoTarget = false)
  ensures := fun (a, p, src) o =>
    InsertsBefore a p (built E a.alloc src.items) o.c o.ret ∧ DerefOnce src o.derefs

/-- [sequence.reqmts]/40–43: `a.insert_range(p, rg)`. *Result*: `iterator`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from
`*ranges::begin(rg)`. For `vector`, `inplace_vector`, and `deque`, `T` is
also *Cpp17MoveInsertable* into `X`, and `T` meets the
*Cpp17MoveConstructible*, *Cpp17MoveAssignable*, and *Cpp17Swappable*
requirements. `rg` and `a` do not overlap.
*Effects*: inserts copies of elements in `rg` before `p`. Each iterator in
the range `rg` is dereferenced exactly once.
*Returns*: an iterator that points to the copy of the first element inserted
into `a`, or `p` if `rg` is empty. -/
def insertRangeSpec (E : Env T A) (R : RangeType) :
    Spec (CState T A × Pos × SrcRange E.Args) (InsertRangeOut T A) where
  result := fun _ => some .iterator
  expects := fun (a, p, src) => some (a.Valid p ∧ R.inputRange = true ∧ src.convertible = true ∧
    (∀ x ∈ src.items, E.cm.EmplaceConstructible x) ∧
    (E.isContiguousOrDeque → E.cm.MoveInsertable ∧ E.req.moveConstructible ∧
      E.req.moveAssignable ∧ E.req.swappable) ∧
    src.intoTarget = false)
  ensures := (insertIterSpec E).ensures

/-- [sequence.reqmts]/44: `a.insert(p, il)`. *Effects*: equivalent to
`a.insert(p, il.begin(), il.end())`. -/
def insertIlSpec (E : Env T A) (copyArg : T → E.Args) :
    Spec (CState T A × Pos × List T) (InsertRangeOut T A) where
  result := (insertIterSpec E).result
  expects := fun (a, p, il) => (insertIterSpec E).expects (a, p, ilSrc copyArg il)
  ensures := fun (a, p, il) o => (insertIterSpec E).ensures (a, p, ilSrc copyArg il) o

/-! ## [sequence.reqmts]/45–56: `erase`, `clear` -/

/-- "Erases the elements in the range `[q1, q2)`" and "Returns: an iterator
that points to the element pointed to by `q2` prior to any elements being
erased. If no such element exists, `a.end()` is returned." -/
def ErasesRange (a : CState T A) (k1 k2 : Nat) (a' : CState T A) (r : Iter) : Prop :=
  a'.vals = a.vals.take k1 ++ a.vals.drop k2 ∧ a'.index r.pos = some k1 ∧ r.isConst = false ∧
    a'.alloc = a.alloc

/-- Erasure shrinks the container by the length of the range. -/
theorem ErasesRange.size {a a' : CState T A} {k1 k2 : Nat} {r : Iter}
    (h : ErasesRange a k1 k2 a' r) (h1 : k1 ≤ k2) (h2 : k2 ≤ a.size) :
    a'.size = a.size - (k2 - k1) := by
  have := congrArg List.length h.1
  simp only [CState.vals_length, List.length_append, List.length_take, List.length_drop] at this
  omega

/-- [sequence.reqmts]/48, /52: "If no such element exists, `a.end()` is
returned": when the erased range reaches the end of `a`, the returned
iterator is at the index of `a'.end()`. -/
theorem ErasesRange.returns_end {a a' : CState T A} {k1 : Nat} {r : Iter}
    (h : ErasesRange a k1 a.size a' r) (h1 : k1 ≤ a.size) :
    a'.index r.pos = a'.index a'.end := by
  have := congrArg List.length h.1
  simp only [CState.vals_length, List.length_append, List.length_take, List.length_drop] at this
  rw [h.2.1, CState.index_end]
  congr 1; omega

/-- [sequence.reqmts]/45–48: `a.erase(q)`; input `(a, q)`. *Result*:
`iterator`.
*Preconditions*: for `vector`, `inplace_vector`, and `deque`, `T` is
*Cpp17MoveAssignable*. (`q` is a valid dereferenceable constant iterator to
`a`, /2.)
*Effects*: erases the element pointed to by `q`.
*Returns*: an iterator that points to the element immediately following `q`
prior to the element being erased. If no such element exists, `a.end()` is
returned. -/
def eraseSpec (E : Env T A) : Spec (CState T A × Pos) (CState T A × Iter) where
  result := fun _ => some .iterator
  expects := fun (a, q) => some (a.Dereferenceable q ∧ (E.isContiguousOrDeque → E.req.moveAssignable))
  ensures := fun (a, q) (a', r) => ∃ k, a.index q = some k ∧ ErasesRange a k (k + 1) a' r

/-- [sequence.reqmts]/49–52: `a.erase(q1, q2)`; input `(a, q1, q2)`.
*Result*: `iterator`.
*Preconditions*: for `vector`, `inplace_vector`, and `deque`, `T` is
*Cpp17MoveAssignable*. (`[q1, q2)` is a valid range of constant iterators in
`a`, /2.)
*Effects*: erases the elements in the range `[q1, q2)`.
*Returns*: an iterator that points to the element pointed to by `q2` prior
to any elements being erased. If no such element exists, `a.end()` is
returned. -/
def eraseRangeSpec (E : Env T A) : Spec (CState T A × Pos × Pos) (CState T A × Iter) where
  result := fun _ => some .iterator
  expects := fun (a, q1, q2) => some (
    (∃ k1 k2, a.index q1 = some k1 ∧ a.index q2 = some k2 ∧ k1 ≤ k2) ∧
    (E.isContiguousOrDeque → E.req.moveAssignable))
  ensures := fun (a, q1, q2) (a', r) =>
    ∃ k1 k2, a.index q1 = some k1 ∧ a.index q2 = some k2 ∧ ErasesRange a k1 k2 a' r

/-- "Invalidates all references, pointers, and iterators referring to the
elements of `a`": no element of `a` is an element of `a'`. -/
def InvalidatesAllElements (a a' : CState T A) : Prop := ∀ id ∈ a.ids, id ∉ a'.ids

/-- Invalidated iterators are not valid iterators of the new state. -/
theorem InvalidatesAllElements.not_valid {a a' : CState T A} (h : InvalidatesAllElements a a')
    (id : Nat) (hv : a.Valid (.elem id)) : ¬ a'.Valid (.elem id) := by
  rw [CState.valid_elem_iff] at hv ⊢
  exact h id hv

/-- "For `vector` and `deque`, also invalidates the past-the-end
iterator." -/
def InvalidatesEndFor (E : Env T A) (a a' : CState T A) : Prop :=
  E.isKind [.vector, .deque] → a'.endTag ≠ a.endTag

/-- [sequence.reqmts]/53–56: `a.clear()`. *Result*: `void`.
*Effects*: destroys all elements in `a`. Invalidates all references,
pointers, and iterators referring to the elements of `a` and may invalidate
the past-the-end iterator (`endTag` is unconstrained).
*Postconditions*: `a.empty()` is `true`. *Complexity*: linear. -/
def clearSpec : Spec (CState T A) (CState T A) where
  result := fun _ => some .void
  ensures := fun a a' => a'.elems = [] ∧ a'.alloc = a.alloc
  complexity := fun _ => some .linear
  measure := fun a => a.size

/-- [sequence.reqmts]/54: `clear` invalidates everything referring to the
elements of `a`. -/
theorem clear_invalidates (a a' : CState T A)
    (h : (clearSpec (T := T) (A := A)).ensures a a') : InvalidatesAllElements a a' := by
  intro id _
  simp [CState.ids, h.1]

/-- [sequence.reqmts]/55: after `clear`, `a.empty()` is `true`. -/
theorem clear_empty (a a' : CState T A) (h : (clearSpec (T := T) (A := A)).ensures a a') :
    (emptySpec (T := T) (A := A)).ensures a' true :=
  (emptySpec_ensures a' true).mpr ⟨fun _ => h.1, fun _ => rfl⟩

/-! ## [sequence.reqmts]/57–68: `assign`, `assign_range` -/

/-- [sequence.reqmts]/57–59: `a.assign(i, j)`; `assignableFromDeref`: `T` is
assignable from `*i`. *Result*: `void`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from `*i` and
assignable from `*i`. For `vector`, if the iterator does not meet the
forward iterator requirements, `T` is also *Cpp17MoveInsertable* into `X`.
Neither `i` nor `j` are iterators into `a`.
*Effects*: replaces elements in `a` with a copy of `[i, j)`. Invalidates all
references, pointers and iterators referring to the elements of `a`. For
`vector` and `deque`, also invalidates the past-the-end iterator. Each
iterator in the range `[i, j)` is dereferenced exactly once. -/
def assignIterSpec (E : Env T A) (assignableFromDeref : Prop) :
    Spec (CState T A × SrcRange E.Args) (RangeOut T A) where
  result := fun _ => some .void
  expects := fun (_, src) => some (src.Admissible ∧
    (∀ x ∈ src.items, E.cm.EmplaceConstructible x) ∧ assignableFromDeref ∧
    (E.kind = some .vector → src.forward = false → E.cm.MoveInsertable) ∧
    src.intoTarget = false)
  ensures := fun (a, src) o => o.c.vals = built E a.alloc src.items ∧ o.c.alloc = a.alloc ∧
    InvalidatesAllElements a o.c ∧ InvalidatesEndFor E a o.c ∧ DerefOnce src o.derefs

/-- [sequence.reqmts]/61: for `inplace_vector`, if `ranges::size(rg)` is a
constant expression (`constantSize = some n`), then `ranges::size(rg) <=
a.max_size()`. -/
def assignRangeSizeMandate (E : Env T A) (constantSize : Option Nat) (maxSize : Nat) : Prop :=
  E.kind = some .inplaceVector → ∀ n, constantSize = some n → n ≤ maxSize

/-- [sequence.reqmts]/60–63 (and /64, `AssignRangeRecommended`): `a.assign_range(rg)`. *Result*: `void`.
*Mandates*: `assignable_from<T&, ranges::range_reference_t<R>>` is modeled.
For `inplace_vector`, if `ranges::size(rg)` is a constant expression, then
`ranges::size(rg) <= a.max_size()`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from
`*ranges::begin(rg)`. For `vector`, if `R` models
`ranges::approximately_sized_range` but not `ranges::sized_range` or models
`ranges::input_range` but not `ranges::forward_range`, `T` is also
*Cpp17MoveInsertable* into `X`. `rg` and `a` do not overlap.
*Effects*: replaces elements in `a` with a copy of each element in `rg`.
Invalidates all references, pointers, and iterators referring to the
elements of `a`. For `vector` and `deque`, also invalidates the past-the-end
iterator. Each iterator in the range `rg` is dereferenced exactly once. -/
def assignRangeSpec (E : Env T A) (R : RangeType) (assignableFromModeled : Prop)
    (constantSize : Option Nat) (maxSize : Nat) :
    Spec (CState T A × SrcRange E.Args) (RangeOut T A) where
  result := fun _ => some .void
  mandates := some (assignableFromModeled ∧ assignRangeSizeMandate E constantSize maxSize)
  expects := fun (_, src) => some (R.inputRange = true ∧ src.convertible = true ∧
    (∀ x ∈ src.items, E.cm.EmplaceConstructible x) ∧
    (E.kind = some .vector → R.needsMoveInsertable = true → E.cm.MoveInsertable) ∧
    src.intoTarget = false)
  ensures := (assignIterSpec E True).ensures

/-- [sequence.reqmts]/61: an `inplace_vector` of capacity 4 cannot be
assigned a range of constant size 5; other containers are unaffected. -/
example (E : Env T A) (h : E.kind = some .inplaceVector) :
    ¬ assignRangeSizeMandate E (some 5) 4 := by
  intro hm; have := hm h 5 rfl; omega

/-- [sequence.reqmts]/65: `a.assign(il)`. *Effects*: equivalent to
`a.assign(il.begin(), il.end())`. -/
def assignIlSpec (E : Env T A) (copyArg : T → E.Args) (assignableFromDeref : Prop) :
    Spec (CState T A × List T) (RangeOut T A) where
  result := (assignIterSpec E assignableFromDeref).result
  expects := fun (a, il) => (assignIterSpec E assignableFromDeref).expects (a, ilSrc copyArg il)
  ensures := fun (a, il) o => (assignIterSpec E assignableFromDeref).ensures (a, ilSrc copyArg il) o

/-- [sequence.reqmts]/66–68: `a.assign(n, t)`; input `(a, n, t, t is a
reference into a)`. *Result*: `void`.
*Preconditions*: `T` is *Cpp17CopyInsertable* into `X` and
*Cpp17CopyAssignable*. `t` is not a reference into `a`.
*Effects*: replaces elements in `a` with `n` copies of `t`. Invalidates all
references, pointers and iterators referring to the elements of `a`. For
`vector` and `deque`, also invalidates the past-the-end iterator. -/
def assignFillSpec (E : Env T A) : Spec (CState T A × Nat × T × Bool) (CState T A) where
  result := fun _ => some .void
  expects := fun (_, _, _, refIntoA) => some (
    E.cm.CopyInsertable ∧ E.req.copyAssignable ∧ refIntoA = false)
  ensures := fun (a, n, t, _) a' =>
    a'.vals = List.replicate n (E.cm.constructCopy (E.insAlloc a.alloc) t).1 ∧
    a'.alloc = a.alloc ∧ InvalidatesAllElements a a' ∧ InvalidatesEndFor E a a'

/-! ## [sequence.reqmts]/69: overload resolution -/

/-- [sequence.reqmts]/69: the templates the paragraph speaks of. -/
inductive SeqTemplate where
  /-- `template<class InputIterator> X(InputIterator first, InputIterator
  last, const allocator_type& alloc = allocator_type());` -/
  | iterCtor
  /-- `F(const_iterator p, InputIterator first, InputIterator last)`, such as
  `insert`. -/
  | posIterFn
  /-- `F(InputIterator first, InputIterator last)`, such as `append`,
  `assign`. -/
  | iterFn
  /-- `F(const_iterator i1, const_iterator i2, InputIterator first,
  InputIterator last)`, such as `replace`. -/
  | rangeIterFn
  /-- A deduction guide for a sequence container, with whether it has an
  `InputIterator` and an `Allocator` template parameter. -/
  | deductionGuide (hasInputIterator hasAllocator : Bool)
  deriving Repr, DecidableEq

/-- [sequence.reqmts]/69: for every sequence container defined in
[containers] and in [strings]: the constructor and member function
templates shall not participate in overload resolution if called with a
type `InputIterator` that does not qualify as an input iterator; a
deduction guide shall not participate if it has an `InputIterator`
template parameter and a type that does not qualify as an input iterator is
deduced for it, or if it has an `Allocator` template parameter and a type
that does not qualify as an allocator is deduced for it. -/
def SeqTemplate.participates (Q : QualificationChoice) (inputIterator : CppType)
    (allocator : AllocatorCandidate) : SeqTemplate → Bool
  | .iterCtor | .posIterFn | .iterFn | .rangeIterFn => Q.qualifiesAsInputIterator inputIterator
  | .deductionGuide hasIter hasAlloc =>
    (!hasIter || Q.qualifiesAsInputIterator inputIterator) &&
    (!hasAlloc || Q.qualifiesAsAllocator allocator)

/-- [sequence.reqmts]/69 with [container.reqmts]/69: `X(n, t)`-style calls
with two `int` arguments never select the iterator-pair templates. -/
theorem SeqTemplate.int_not_participates (Q : QualificationChoice) (al : AllocatorCandidate)
    (t : SeqTemplate) (h : t ≠ .deductionGuide false false ∧ ∀ b, t ≠ .deductionGuide false b) :
    t.participates Q (.fundamental .int) al = false := by
  have hi := int_not_inputIterator Q
  cases t with
  | deductionGuide hasIter hasAlloc =>
    cases hasIter
    · exact absurd rfl (h.2 hasAlloc)
    · simp [SeqTemplate.participates, hi]
  | _ => simp [SeqTemplate.participates, hi]

#guard SeqTemplate.participates .minimal (.fundamental .int) ⟨true, true⟩ .iterCtor == false
#guard SeqTemplate.participates .minimal (.fundamental .int) ⟨true, true⟩
  (.deductionGuide false true)
#guard SeqTemplate.participates .minimal (.pointer (.unqual (.fundamental .int))) ⟨true, false⟩
  (.deductionGuide true true) == false

end CppStd.Containers.Part01
