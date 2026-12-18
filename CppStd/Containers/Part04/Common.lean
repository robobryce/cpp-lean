import CppStd.Core

/-!
# Shared vocabulary for the sequence containers of [deque], [forward.list]
and [hive]

The abstract state of each container is modelled, and every member is given a
`MemberSpec`: a precondition, an effect as a relation on the abstract state,
a return-value relation, the exceptions that may propagate, what happens when
one does, a complexity bound and which references/iterators are invalidated.
Things defined in [container.requirements], [allocator.requirements] and
[algorithms.requirements] are parameters here.
-/

namespace CppStd.Containers.Part04

/-! ## Ranges and element concepts -/

/-- A range `[first, last)` or `rg` ([container.requirements],
[sequence.reqmts]): modelled as the sequence of the elements it denotes. -/
abbrev Range (α : Type u) := List α

/-- Which insertion/assignment concepts `T` satisfies with respect to a
container ([container.reqmts], Table [container.reqmts]). These are properties
of the element type outside this unit and are therefore parameters. -/
structure Concepts where
  /-- `T` is DefaultInsertable into the container. -/
  defaultInsertable : Bool := false
  /-- `T` is CopyInsertable into the container. -/
  copyInsertable : Bool := false
  /-- `T` is MoveInsertable into the container. -/
  moveInsertable : Bool := false
  /-- `T` is EmplaceConstructible into the container from the arguments. -/
  emplaceConstructible : Bool := false
  /-- `T` is EmplaceInsertable into the container from `*first`. -/
  emplaceInsertable : Bool := false
  /-- `T` is CopyAssignable. -/
  copyAssignable : Bool := false
  /-- `T` is MoveAssignable. -/
  moveAssignable : Bool := false
  /-- `T` is Swappable. -/
  swappable : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Element operations used to state effects: default insertion, copy
construction and move construction ([container.requirements],
[utility.arg.req]). -/
structure ElemOps (α : Type u) where
  /-- The value of a default-inserted element; unspecified, hence a parameter. -/
  default : α
  /-- Copy construction of an element. -/
  copy : α → α
  /-- Move construction of an element. -/
  move : α → α
  /-- Concepts satisfied by the element type. -/
  concepts : Concepts := {}

/-- `n` copies of `x`. -/
def ElemOps.copies (ops : ElemOps α) (n : Nat) (x : α) : List α :=
  List.replicate n (ops.copy x)

/-- `n` copies of `x` constructed by moving. -/
def ElemOps.movedCopies (ops : ElemOps α) (n : Nat) (x : α) : List α :=
  List.replicate n (ops.move x)

/-- `n` default-inserted elements. -/
def ElemOps.defaults (ops : ElemOps α) (n : Nat) : List α :=
  List.replicate n ops.default

/-! ## Allocator traits ([allocator.traits]) -/

/-- The allocator traits these containers rely on; properties of `Allocator`
outside this unit, taken as parameters. -/
structure AllocatorTraits (A : Type u) where
  /-- `allocator_traits<A>::is_always_equal::value`. -/
  isAlwaysEqual : Prop
  /-- `allocator_traits<A>::propagate_on_container_swap::value`. -/
  propagateOnContainerSwap : Prop
  /-- `allocator_traits<A>::propagate_on_container_move_assignment::value`. -/
  propagateOnMoveAssignment : Prop
  /-- `allocator_traits<A>::max_size()`. -/
  maxSize : Nat

/-! ## Exceptions -/

/-- The operation whose failure may propagate an exception out of a member. -/
inductive ExceptionSource where
  | copyConstructor
  | moveConstructor
  | copyAssignment
  | moveAssignment
  /-- An equality or ordering comparison of elements. -/
  | comparison
  /-- A user-supplied predicate. -/
  | predicate
  /-- The allocator. -/
  | allocator
  /-- `std::length_error`. -/
  | lengthError
  /-- Anything else (the draft says "unspecified" or gives no guarantee). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Which exceptions a member may propagate (\throws). -/
structure Throws (σ : Type u) where
  /-- The sources from which an exception may propagate. -/
  sources : List ExceptionSource := []
  /-- The condition under which `length_error` is thrown. -/
  lengthErrorIf : σ → Prop := fun _ => False

namespace Throws

/-- \throws Nothing. -/
def none : Throws σ := {}
/-- \throws Nothing unless an exception is thrown by `s`. -/
protected def onlyFrom (s : ExceptionSource) : Throws σ := { sources := [s] }
/-- \throws Nothing unless an exception is thrown by `a` or `b`. -/
protected def onlyFrom2 (a b : ExceptionSource) : Throws σ := { sources := [a, b] }
/-- \throws `length_error` if `c`, as well as exceptions thrown by the allocator. -/
protected def lengthErrorWhen (c : σ → Prop) : Throws σ :=
  { sources := [.allocator], lengthErrorIf := c }
/-- Any exception may propagate; the draft states no restriction. -/
protected def anything : Throws σ :=
  { sources := [.copyConstructor, .moveConstructor, .copyAssignment, .moveAssignment,
      .comparison, .predicate, .allocator, .lengthError, .other] }

/-- Nothing is thrown unless one of the listed sources throws. -/
def mayPropagate (t : Throws σ) (s : ExceptionSource) : Bool := s ∈ t.sources

end Throws

/-- What happens to the container if an exception propagates out of the
member ([structure.res.onexceptions]). -/
inductive ExceptionEffect where
  /-- There are no effects (the strong guarantee). -/
  | noEffects
  /-- The effects are unspecified. -/
  | unspecified
  /-- No elements are copied, but which elements are destroyed or
  assigned is unspecified (basic guarantee on the elements). -/
  | basicOnElements
  deriving Repr, DecidableEq, Inhabited

/-! ## Complexity -/

/-- A complexity bound (\complexity). The measure is taken on the pre-state
and the arguments; `exactly` and `atMost` count applications of a
constructor, destructor, assignment or predicate as the draft states. -/
inductive Cost (σ : Type u) where
  /-- Constant. -/
  | constant
  /-- Linear in `measure`. -/
  | linear (measure : σ → Nat)
  /-- Exactly `measure` applications. -/
  | exactly (measure : σ → Nat)
  /-- No more than `measure`. -/
  | atMost (measure : σ → Nat)
  /-- Approximately `measure · log measure` comparisons. -/
  | approximatelyNLogN (measure : σ → Nat)
  /-- Not stated. -/
  | unspecified
  /-- Two bounds stated together, e.g. "exactly N destructor calls and at
  most M assignments". -/
  | both (a b : Cost σ)

namespace Cost

/-- Re-base a bound's measures along `f`. -/
def map (f : β → α) : Cost α → Cost β
  | .constant => .constant
  | .linear m => .linear (fun b => m (f b))
  | .exactly m => .exactly (fun b => m (f b))
  | .atMost m => .atMost (fun b => m (f b))
  | .approximatelyNLogN m => .approximatelyNLogN (fun b => m (f b))
  | .unspecified => .unspecified
  | .both a b => .both (map f a) (map f b)

/-- "Linear in A plus B". -/
def plus (a b : Cost σ) : Cost σ :=
  match a, b with
  | .constant, c => c
  | c, .constant => c
  | .linear f, .linear g => .linear (fun s => f s + g s)
  | .atMost f, .atMost g => .atMost (fun s => f s + g s)
  | c, d => .both c d

end Cost

/-! ## Iterator and reference validity -/

/-- Which iterators (or references) to elements are invalidated by an
operation. -/
inductive Invalidated where
  /-- None. -/
  | none
  /-- Only those referring to the erased (or, for an assignment, destroyed)
  elements. -/
  | erasedOnly
  /-- All of them. -/
  | all
  deriving Repr, DecidableEq, Inhabited

/-- What an operation invalidates. -/
structure Validity where
  /-- Iterators to elements of the container. -/
  iterators : Invalidated := .none
  /-- References (and pointers) to elements of the container. -/
  references : Invalidated := .none
  /-- Whether the past-the-end iterator is invalidated. -/
  pastTheEnd : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-! ## Member specifications -/

/-- The specification of a container member with arguments `args` on abstract
state `σ`, returning `R`. -/
structure MemberSpec (args : Type u) (σ : Type v) (R : Type w) where
  /-- Precondition (\expects). -/
  pre : args → Prop
  /-- Effect (\effects, \ensures): relation between the arguments, the
  pre-state and the post-state. -/
  effect : args → σ → σ → Prop
  /-- Return value (\returns). -/
  returns : args → σ → σ → R → Prop
  /-- Exceptions (\throws), if stated. -/
  throws : Option (Throws args)
  /-- Effects if an exception propagates (\remarks), if stated. -/
  onException : Option (args → ExceptionEffect)
  /-- Complexity (\complexity), if stated: measured on the arguments and the
  pre-state. -/
  complexity : Option (Cost (args × σ))
  /-- Invalidated iterators and references (\remarks), if stated. -/
  invalidates : Option (args × σ → Validity)

/-- A constructor has no pre-state of interest: the constructed object is
`mk a`. -/
def ctorSpec (args : Type u) (σ : Type v) (mk : args → σ) (pre : args → Prop := fun _ => True)
    (complexity : Cost args := .unspecified) : MemberSpec args σ Unit :=
  { pre := pre, effect := fun a _ s' => s' = mk a, returns := fun _ _ _ _ => True,
    throws := none, onException := none, complexity := some (complexity.map Prod.fst),
    invalidates := none }

/-- A member with no arguments whose effect is a function of the pre-state
(and which returns `Unit`). -/
def statefulSpec (σ : Type v) (f : σ → σ) (pre : σ → Prop := fun _ => True) :
    MemberSpec PUnit σ Unit :=
  { pre := fun _ => True, effect := fun _ s s' => pre s → s' = f s,
    returns := fun _ _ _ _ => True, throws := none, onException := none, complexity := none,
    invalidates := none }

/-! ## Operations on the element sequence shared by the containers -/

section Sequence
variable {α : Type u}

/-- The elements of the sequence after inserting `x` at position `p`
(element index `p`); `p ≤ length` is required. -/
def insertAt (p : Nat) (x : α) (l : List α) : List α := l.insertIdx p x
/-- The sequence after erasing the element at index `p`; `p < length` is
required. -/
def eraseAt (p : Nat) (l : List α) : List α := l.eraseIdx p
theorem insertAt_length (p : Nat) (x : α) (l : List α) (h : p ≤ l.length) :
    (insertAt p x l).length = l.length + 1 := by
  simp only [insertAt, List.length_insertIdx, ite_eq_left h]
/-- Round trip: inserting at `p` and erasing the inserted element restores the
sequence. -/
theorem erase_insert (p : Nat) (l : List α) (x : α) (h : p ≤ l.length) :
    eraseAt p (insertAt p x l) = l := by
  have hl' : (l.insertIdx p x).length = l.length + 1 := insertAt_length p x l h
  change (l.insertIdx p x).eraseIdx p = l
  have hl2 : ((l.insertIdx p x).eraseIdx p).length = l.length := by
    rw [List.length_eraseIdx, ite_eq_left (by omega), hl']; omega
  apply List.ext_getElem
  · exact hl2
  · intro j hj _
    rw [List.getElem_eraseIdx hj, List.getElem_insertIdx (by omega)]
    split
    · rfl
    · rename_i hjp
      rw [List.getElem_insertIdx (by omega), dite_eq_right (show ¬ (j + 1 < p) by omega),
        dite_eq_right (show ¬ (j + 1 = p) by omega)]
      first | rfl | (congr 1; omega)
/-- Erasing at `p` then inserting the erased element at `p` restores the
sequence. -/
theorem insert_erase (p : Nat) (l : List α) (h : p < l.length) :
    insertAt p l[p] (eraseAt p l) = l := by
  have hl' : (l.eraseIdx p).length = l.length - 1 := by
    simp only [List.length_eraseIdx, ite_eq_left h]
  change (l.eraseIdx p).insertIdx p l[p] = l
  have hl2 : ((l.eraseIdx p).insertIdx p l[p]).length = l.length := by
    rw [List.length_insertIdx, ite_eq_left (by omega), hl']; omega
  apply List.ext_getElem
  · exact hl2
  · intro j hj _
    rw [List.getElem_insertIdx hj]
    split
    · rename_i hjp; rw [List.getElem_eraseIdx (by omega), dite_eq_left hjp]
    · rename_i hjp
      split
      · rename_i hjp2; subst hjp2; rfl
      · rename_i hjp2
        rw [List.getElem_eraseIdx (by omega)]
        rw [dite_eq_right (show ¬ (j - 1 < p) by omega)]
        congr 1; omega
/-- Insertion at position `p` splits the sequence at `p`. -/
theorem insertAt_eq_take_drop (p : Nat) (x : α) (l : List α) (h : p ≤ l.length) :
    insertAt p x l = l.take p ++ [x] ++ l.drop p := by
  induction p generalizing l with
  | zero => cases l <;> simp [insertAt, List.insertIdx]
  | succ p ih =>
    cases l with
    | nil => simp at h
    | cons y t =>
      rw [show insertAt (p + 1) x (y :: t) = y :: insertAt p x t from rfl,
        show List.take (p + 1) (y :: t) = y :: List.take p t from rfl,
        show List.drop (p + 1) (y :: t) = List.drop p t from rfl,
        ih t (by simp only [List.length_cons] at h ⊢; omega)]
      rfl

/-- The elements of the sequence after inserting the elements of `xs` at position `p`, in
order. -/
def insertAllAt (p : Nat) (xs : List α) (l : List α) : List α :=
  l.take p ++ xs ++ l.drop p

theorem insertAllAt_length (p : Nat) (xs : List α) (l : List α) :
    (insertAllAt p xs l).length = min p l.length + xs.length + (l.length - p) := by
  simp [insertAllAt, List.length_append, List.length_take, List.length_drop]
  omega

theorem insertAllAt_length' (p : Nat) (xs : List α) (l : List α) (h : p ≤ l.length) :
    (insertAllAt p xs l).length = l.length + xs.length := by
  rw [insertAllAt_length, Nat.min_eq_left h]; omega

/-- Inserting a single element is inserting a one-element range. -/
theorem insertAllAt_singleton (p : Nat) (x : α) (l : List α) (h : p ≤ l.length) :
    insertAllAt p [x] l = insertAt p x l := by
  rw [insertAt_eq_take_drop p x l h]; simp [insertAllAt, List.append_assoc]

/-- Inserting an empty range has no effect. -/
theorem insertAllAt_nil (p : Nat) (l : List α) : insertAllAt p [] l = l := by
  simp [insertAllAt, List.take_append_drop]

/-- The sequence after erasing the elements with indices in `[first, last)`. -/
def eraseRange (first last : Nat) (l : List α) : List α :=
  l.take first ++ l.drop last

theorem eraseRange_length (first last : Nat) (l : List α) (h : first ≤ last)
    (h2 : last ≤ l.length) : (eraseRange first last l).length = l.length - (last - first) := by
  simp only [eraseRange, List.length_append, List.length_take, List.length_drop]
  omega

/-- The sequence after appending `xs`. -/
def appendElems (xs : List α) (l : List α) : List α := l ++ xs

/-- The sequence after prepending `xs` (in order; not reversed). -/
def prependElems (xs : List α) (l : List α) : List α := xs ++ l

theorem appendElems_length (xs : List α) (l : List α) :
    (appendElems xs l).length = l.length + xs.length := List.length_append

theorem prependElems_length (xs : List α) (l : List α) :
    (prependElems xs l).length = xs.length + l.length := List.length_append

/-- The first `p` elements (the part before position `p`). -/
abbrev takeElems (p : Nat) (l : List α) : List α := l.take p
/-- The elements from index `p` on. -/
abbrev dropElems (p : Nat) (l : List α) : List α := l.drop p

/-- Erasing one element shortens the sequence by one. -/
theorem eraseAt_length (p : Nat) (l : List α) (h : p < l.length) :
    (eraseAt p l).length = l.length - 1 := by
  simp only [eraseAt, List.length_eraseIdx, ite_eq_left h]

/-- Erasing at `p` splits the sequence after `p`. -/
theorem eraseAt_eq_take_drop (p : Nat) (l : List α) : eraseAt p l = l.take p ++ l.drop (p + 1) := by
  induction p generalizing l with
  | zero => cases l <;> simp [eraseAt, List.eraseIdx]
  | succ p ih =>
    cases l with
    | nil => simp [eraseAt, List.eraseIdx]
    | cons y t =>
      rw [show eraseAt (p + 1) (y :: t) = y :: eraseAt p t from rfl,
        show List.take (p + 1) (y :: t) = y :: List.take p t from rfl,
        show List.drop (p + 2) (y :: t) = List.drop (p + 1) t from rfl, ih]
      rfl

theorem take_take_append (p : Nat) (l rest : List α) (h : p ≤ l.length) :
    (l.take p ++ rest).take p = l.take p := by
  simp [List.length_take, Nat.min_eq_left h]

theorem drop_take_append (p : Nat) (l rest : List α) (h : p ≤ l.length) :
    (l.take p ++ rest).drop p = rest := by
  have h' : p ≤ (l.take p).length := by simp [List.length_take, Nat.min_eq_left h]
  rw [List.drop_append_of_le_length h']
  have : (l.take p).drop p = [] := List.drop_eq_nil_of_le (by simp [List.length_take, Nat.min_eq_left h])
  rw [this]; simp

end Sequence

/-! ## Algorithms ([alg.remove], [alg.unique], [alg.merge], [alg.sort],
[alg.reverse]) as used by the operations subclauses -/

section Algorithms
variable {α : Type u}

/-- `remove_if(l, pred)`: the elements for which `pred` is false, in order. -/
def removeIf (p : α → Bool) (l : List α) : List α := l.filter (fun x => !p x)

/-- `remove(l, value)`. -/
def removeEq [BEq α] (value : α) (l : List α) : List α :=
  removeIf (fun x => x == value) l

/-- The number of applications of `p` made by `removeIf`. -/
def removeIfCount (p : α → Bool) : List α → Nat
  | [] => 0
  | _ :: t => 1 + removeIfCount p t

theorem removeIfCount_eq (p : α → Bool) (l : List α) :
    removeIfCount p l = l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [removeIfCount, List.length_cons, ih]; omega

/-- Stability of a transformation ([algorithm.stable]): the output is a
subsequence of the input, so the relative order of the retained elements is
unchanged. -/
def StableIn (l r : List α) : Prop := r.Sublist l

theorem removeIf_stable (p : α → Bool) (l : List α) : StableIn l (removeIf p l) :=
  List.filter_sublist (p := fun x => !p x) (l := l)

theorem removeIf_length (p : α → Bool) (l : List α) :
    (removeIf p l).length + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [removeIf, List.filter_cons, List.countP_cons] at ih ⊢
    cases h : p x <;> simp <;> omega

theorem removeIf_mem (p : α → Bool) (l : List α) (x : α) :
    x ∈ removeIf p l ↔ x ∈ l ∧ p x = false := by
  simp [removeIf]

/-- `remove(l, value)` keeps exactly the elements unequal to `value`. -/
theorem removeEq_length [BEq α] (value : α) (l : List α) :
    (removeEq value l).length + l.count value = l.length := by
  rw [List.count_eq_countP]; exact removeIf_length (fun x => x == value) l

/-- `go eq prev rest`: the elements of `rest` whose immediate predecessor in
the original sequence, `prev`, is not equivalent to them. -/
def uniqueAdjGo (eq : α → α → Bool) (prev : α) : List α → List α
  | [] => []
  | z :: t => (if eq z prev then [] else [z]) ++ uniqueAdjGo eq z t

/-- `unique(l, binary_pred)`: erases every element whose predecessor in the
original sequence is equivalent to it ([alg.unique]). -/
def uniqueAdj (eq : α → α → Bool) : List α → List α
  | [] => []
  | x :: t => x :: uniqueAdjGo eq x t

/-- The number of applications of the equality made by `uniqueAdj`: exactly one per
element other than the first; none for an empty sequence. -/
def uniqueAdjCount (_eq : α → α → Bool) (l : List α) : Nat :=
  match l with
  | [] => 0
  | _ :: t => t.length

theorem uniqueAdjCount_eq (_eq : α → α → Bool) (l : List α) (h : l ≠ []) :
    uniqueAdjCount eq l = l.length - 1 := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ t => rfl

theorem uniqueAdjCount_nil (eq : α → α → Bool) : uniqueAdjCount eq [] = 0 := rfl

theorem uniqueAdj_nil (eq : α → α → Bool) : uniqueAdj eq [] = [] := rfl

theorem uniqueAdjGo_length_le (eq : α → α → Bool) (prev : α) (t : List α) :
    (uniqueAdjGo eq prev t).length ≤ t.length := by
  induction t generalizing prev with
  | nil => simp [uniqueAdjGo]
  | cons z t ih =>
    rw [uniqueAdjGo]
    split
    · simp only [List.nil_append, List.length_cons]; have := ih z; omega
    · simp only [List.singleton_append, List.length_cons]; have := ih z; omega

theorem uniqueAdj_length_le (eq : α → α → Bool) (l : List α) :
    (uniqueAdj eq l).length ≤ l.length := by
  cases l with
  | nil => rw [uniqueAdj]; exact Nat.le_refl _
  | cons x t =>
    rw [uniqueAdj]; simpa using uniqueAdjGo_length_le eq x t

theorem uniqueAdjGo_length_add (eq : α → α → Bool) (prev : α) (t : List α) :
    (t.length - (uniqueAdjGo eq prev t).length) + (uniqueAdjGo eq prev t).length = t.length :=
  Nat.sub_add_cancel (uniqueAdjGo_length_le eq prev t)

/-- The first element is never erased. -/
theorem uniqueAdj_head (eq : α → α → Bool) (x : α) (t : List α) :
    (uniqueAdj eq (x :: t)).head? = some x := rfl

theorem uniqueAdjGo_sublist (eq : α → α → Bool) (prev : α) (t : List α) :
    (uniqueAdjGo eq prev t).Sublist t := by
  induction t generalizing prev with
  | nil => rw [uniqueAdjGo]; exact List.Sublist.refl _
  | cons z t ih =>
    rw [uniqueAdjGo]
    split
    · exact List.Sublist.cons z (ih z)
    · exact List.Sublist.cons_cons z (ih z)

/-- Stability of `unique` ([algorithm.stable]): the retained elements form a
subsequence of the original. -/
theorem uniqueAdj_sublist (eq : α → α → Bool) (l : List α) : (uniqueAdj eq l).Sublist l := by
  cases l with
  | nil => rw [uniqueAdj]; exact List.Sublist.refl _
  | cons x t =>
    rw [uniqueAdj]; exact List.Sublist.cons_cons x (uniqueAdjGo_sublist eq x t)

/-- A predecessor that is equivalent to the next element causes that element
to be erased. -/
theorem uniqueAdjGo_erase (eq : α → α → Bool) (prev z : α) (t : List α)
    (h : eq z prev = true) : uniqueAdjGo eq prev (z :: t) = uniqueAdjGo eq z t := by
  simp [uniqueAdjGo, h]

/-- A predecessor that is not equivalent to the next element keeps it. -/
theorem uniqueAdjGo_keep (eq : α → α → Bool) (prev z : α) (t : List α)
    (h : eq z prev = false) : uniqueAdjGo eq prev (z :: t) = z :: uniqueAdjGo eq z t := by
  simp [uniqueAdjGo, h]

/-- `merge` of two sorted sequences ([alg.merge]), taking from the left
operand when `le x y`. -/
def mergeSorted (le : α → α → Bool) (xs ys : List α) : List α := List.merge xs ys le

/-- The number of comparisons made by `mergeSorted`. -/
def mergeCount (le : α → α → Bool) : List α → List α → Nat
  | _, [] => 0
  | [], _ => 0
  | x :: xs, y :: ys =>
      1 + if le x y then mergeCount le xs (y :: ys) else mergeCount le (x :: xs) ys
termination_by xs ys => xs.length + ys.length

theorem mergeCount_le_aux (le : α → α → Bool) (n : Nat) : ∀ (xs ys : List α),
    xs.length + ys.length ≤ n → mergeCount le xs ys ≤ xs.length + ys.length - 1 := by
  induction n with
  | zero =>
    intro xs ys h
    cases xs <;> cases ys <;> simp only [List.length_cons, List.length_nil, mergeCount] at h ⊢ <;> omega
  | succ n ih =>
    intro xs ys h
    cases xs with
    | nil => cases ys <;> simp only [mergeCount] <;> omega
    | cons x xs =>
      cases ys with
      | nil => simp only [mergeCount]; omega
      | cons y ys =>
        simp only [mergeCount]
        split
        · have := ih xs (y :: ys) (by simp only [List.length_cons] at h ⊢; omega)
          simp only [List.length_cons] at this h ⊢
          omega
        · have := ih (x :: xs) ys (by simp only [List.length_cons] at h ⊢; omega)
          simp only [List.length_cons] at this h ⊢
          omega

/-- Complexity of `merge` ([alg.merge]): at most `xs.length + ys.length - 1`
comparisons. -/
theorem mergeCount_le (le : α → α → Bool) (xs ys : List α) :
    mergeCount le xs ys ≤ xs.length + ys.length - 1 :=
  mergeCount_le_aux le (xs.length + ys.length) xs ys (Nat.le_refl _)

theorem mergeSorted_length (le : α → α → Bool) (xs ys : List α) :
    (mergeSorted le xs ys).length = xs.length + ys.length := List.length_merge le xs ys

theorem mergeSorted_perm (le : α → α → Bool) (xs ys : List α) :
    (mergeSorted le xs ys).Perm (xs ++ ys) := List.merge_perm_append le

theorem mergeSorted_pairwise (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (xs ys : List α) (h1 : xs.Pairwise fun a b => le a b = true)
    (h2 : ys.Pairwise fun a b => le a b = true) :
    (mergeSorted le xs ys).Pairwise (fun a b => le a b = true) :=
  List.pairwise_merge trans total xs ys h1 h2

/-- Stable merge ([algorithm.stable]): merging elements tagged with their
original position, breaking ties by position, yields the same values as the
untagged merge. -/
theorem mergeSorted_stable (le : α → α → Bool) (xs ys : List (α × Nat))
    (h : ∀ x y, x ∈ xs → y ∈ ys → x.2 ≤ y.2) :
    (List.merge xs ys (List.zipIdxLE le)).map Prod.fst =
      List.merge (xs.map Prod.fst) (ys.map Prod.fst) le := List.merge_stable xs ys h

/-- `sort(l, comp)`: a stable merge sort ([alg.sort]). -/
def sortStable (le : α → α → Bool) (l : List α) : List α := List.mergeSort l le

theorem sortStable_perm (le : α → α → Bool) (l : List α) : (sortStable le l).Perm l :=
  List.mergeSort_perm l le

theorem sortStable_length (le : α → α → Bool) (l : List α) :
    (sortStable le l).length = l.length := by simp [sortStable]

theorem sortStable_pairwise (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (l : List α) : (sortStable le l).Pairwise (fun a b => le a b = true) :=
  List.pairwise_mergeSort trans total l

/-- A sorted sequence is unchanged by sorting. -/
theorem sortStable_of_pairwise (le : α → α → Bool) {l : List α}
    (h : l.Pairwise (fun a b => le a b = true)) : sortStable le l = l :=
  List.mergeSort_of_pairwise h

/-- Stable sort ([algorithm.stable]): sorting elements tagged with their
original position, breaking ties by position, yields the same values as the
untagged sort, i.e. equivalent elements keep their relative order. -/
theorem sortStable_stable (le : α → α → Bool) (l : List α) :
    (List.mergeSort (l.zipIdx) (List.zipIdxLE le)).map Prod.fst = sortStable le l :=
  List.mergeSort_zipIdx (le := le)

/-- `reverse(l)`. -/
def reverseElems (l : List α) : List α := l.reverse

theorem reverseElems_length (l : List α) : (reverseElems l).length = l.length := l.length_reverse

theorem reverseElems_perm (l : List α) : (reverseElems l).Perm l := List.reverse_perm l

theorem reverse_reverse (l : List α) : reverseElems (reverseElems l) = l := l.reverse_reverse

/-- The loop the draft specifies for `erase_if` ([hive.erasure]/2):
`for (auto i = c.begin(); i != c.end(); ) { if (pred(*i)) i = c.erase(i);
else ++i; }`. -/
def eraseIfLoop (p : α → Bool) (i : Nat) (l : List α) : List α :=
  if h : i < l.length then
    if p l[i] then eraseIfLoop p i (eraseAt i l) else eraseIfLoop p (i + 1) l
  else l
termination_by l.length - i
decreasing_by
  · rw [eraseAt_length i l h]; omega
  · omega

theorem eraseIfLoop_aux (p : α → Bool) (n : Nat) : ∀ (i : Nat) (l : List α),
    l.length - i ≤ n → eraseIfLoop p i l = l.take i ++ removeIf p (l.drop i) := by
  induction n with
  | zero =>
    intro i l h
    rw [eraseIfLoop.eq_def, dite_eq_right (by omega : ¬ i < l.length)]
    have hd : l.drop i = [] := List.drop_eq_nil_of_le (by omega)
    have ht : l.take i = l := List.take_of_length_le (by omega)
    rw [hd, ht]
    simp only [removeIf, List.filter_nil, List.append_nil]
  | succ n ih =>
    intro i l h
    rw [eraseIfLoop.eq_def]
    by_cases hi : i < l.length
    · rw [dite_eq_left hi]
      have hle : i ≤ l.length := Nat.le_of_lt hi
      by_cases hpx : p l[i]
      · rw [ite_eq_left hpx]
        rw [ih i (eraseAt i l) (by rw [eraseAt_length i l hi]; omega)]
        rw [eraseAt_eq_take_drop, take_take_append i _ _ hle, drop_take_append i _ _ hle]
        rw [List.drop_eq_getElem_cons hi]
        simp only [removeIf, List.filter_cons, hpx, Bool.not_true]
        simp
      · rw [ite_eq_right hpx]
        rw [ih (i + 1) l (by omega)]
        rw [List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi]
        simp only [removeIf, List.filter_cons, hpx, Bool.not_false, ite_true]
        rw [List.append_assoc, List.singleton_append]
    · rw [dite_eq_right hi]
      have hd : l.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have ht : l.take i = l := List.take_of_length_le (by omega)
      rw [hd, ht]
      simp only [removeIf, List.filter_nil, List.append_nil]

/-- The draft's `erase_if` loop removes exactly the elements satisfying `p`. -/
theorem eraseIfLoop_zero (p : α → Bool) (l : List α) : eraseIfLoop p 0 l = removeIf p l := by
  have := eraseIfLoop_aux p (l.length) 0 l (by simp)
  simpa using this

theorem eraseIfLoop_count (p : α → Bool) (l : List α) :
    l.length - (eraseIfLoop p 0 l).length = l.countP p := by
  rw [eraseIfLoop_zero]; have := removeIf_length p l; omega

/-- `erase_if(c, pred)` for a sequence: the elements for which `pred` is
false; returns the number erased. -/
def eraseIfSeq (p : α → Bool) (l : List α) : Nat × List α :=
  (l.countP p, removeIf p l)

theorem eraseIfSeq_snd (p : α → Bool) (l : List α) : (eraseIfSeq p l).2 = removeIf p l := rfl

/-- The number returned is the number of elements erased. -/
theorem eraseIfSeq_fst (p : α → Bool) (l : List α) :
    (eraseIfSeq p l).1 = l.length - (eraseIfSeq p l).2.length := by
  have := removeIf_length p l
  simp only [eraseIfSeq]
  omega

end Algorithms

end CppStd.Containers.Part04
