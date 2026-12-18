import CppStd.Containers.Part01.Env

/-!
# [container.reqmts] — Container requirements

Each expression of the subclause is given as a `Spec` over abstract
container states; `MeetsContainerRequirements` ([container.reqmts]/1)
collects them.
-/

namespace CppStd.Containers.Part01

variable {T A : Type}

/-! ## Construction, assignment, destruction ([container.reqmts]/10–26) -/

/-- [container.reqmts]/10–11: `X u;` / `X u = X();`.
*Postconditions*: `u.empty()`. *Complexity*: constant. -/
def defaultCtorSpec : Spec Unit (CState T A) where
  ensures := fun _ u => u.elems = []
  complexity := fun _ => some .constant

/-- [alg.equal]: `equal(first1, last1, first2, last2)` with the element
`==`: same length and pairwise equal. -/
def listEqual (eq : T → T → Bool) : List T → List T → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEqual eq xs ys
  | _, _ => false

/-- [container.reqmts]/44: `c == b` returns
`equal(c.begin(), c.end(), b.begin(), b.end())`. -/
def containerEq (E : Env T A) (c b : CState T A) : Bool := listEqual E.eq c.vals b.vals

#guard listEqual (· == ·) [1, 2, 3] [1, 2, 3]
#guard !listEqual (· == ·) [1, 2, 3] [1, 2]
#guard !listEqual (· == ·) [1, 2, 3] [1, 2, 4]

theorem listEqual_length {eq : T → T → Bool} :
    ∀ {xs ys : List T}, listEqual eq xs ys = true → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listEqual] at h
  | _ :: _, [], h => by simp [listEqual] at h
  | x :: xs, y :: ys, h => by
    simp only [listEqual, Bool.and_eq_true] at h
    simp [listEqual_length h.2]

/-- [container.reqmts]/46: `==` on containers is reflexive when `==` on `T`
is. -/
theorem listEqual_refl {eq : T → T → Bool} (h : EqualityComparable eq) :
    ∀ xs : List T, listEqual eq xs xs = true
  | [] => rfl
  | x :: xs => by simp [listEqual, h.refl, listEqual_refl h xs]

/-- [container.reqmts]/46: `==` on containers is symmetric. -/
theorem listEqual_symm {eq : T → T → Bool} (h : EqualityComparable eq) :
    ∀ xs ys : List T, listEqual eq xs ys = true → listEqual eq ys xs = true
  | [], [], _ => rfl
  | [], _ :: _, h' => by simp [listEqual] at h'
  | _ :: _, [], h' => by simp [listEqual] at h'
  | x :: xs, y :: ys, h' => by
    simp only [listEqual, Bool.and_eq_true] at h' ⊢
    exact ⟨h.symm _ _ h'.1, listEqual_symm h xs ys h'.2⟩

/-- [container.reqmts]/46: `==` on containers is transitive. -/
theorem listEqual_trans {eq : T → T → Bool} (h : EqualityComparable eq) :
    ∀ xs ys zs : List T, listEqual eq xs ys = true → listEqual eq ys zs = true →
      listEqual eq xs zs = true
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h₂ => by simp [listEqual] at h₂
  | [], _ :: _, _, h₁, _ => by simp [listEqual] at h₁
  | _ :: _, [], _, h₁, _ => by simp [listEqual] at h₁
  | _ :: _, _ :: _, [], _, h₂ => by simp [listEqual] at h₂
  | x :: xs, y :: ys, z :: zs, h₁, h₂ => by
    simp only [listEqual, Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨h.trans _ _ _ h₁.1 h₂.1, listEqual_trans h xs ys zs h₁.2 h₂.2⟩

/-- [container.reqmts]/46 (*Remarks*): `==` is an equivalence relation,
given the precondition of /42 that `T` meets *Cpp17EqualityComparable*. -/
theorem containerEq_equivalence (E : Env T A) (h : EqualityComparable E.eq) :
    (∀ a, containerEq E a a = true) ∧
    (∀ a b, containerEq E a b = true → containerEq E b a = true) ∧
    (∀ a b c, containerEq E a b = true → containerEq E b c = true → containerEq E a c = true) :=
  ⟨fun _ => listEqual_refl h _, fun _ _ => listEqual_symm h _ _,
   fun _ _ _ => listEqual_trans h _ _ _⟩

/-- Containers with the same element values compare equal. -/
theorem containerEq_of_vals_eq (E : Env T A) (h : EqualityComparable E.eq) {a b : CState T A}
    (e : a.vals = b.vals) : containerEq E a b = true := by
  unfold containerEq; rw [e]; exact listEqual_refl h _

/-- [container.reqmts]/12–14: `X u(v);` / `X u = v;`.
*Preconditions*: `T` is *Cpp17CopyInsertable* into `X`.
*Postconditions*: `u == v`. *Complexity*: linear. -/
def copyCtorSpec (E : Env T A) : Spec (CState T A) (CState T A) where
  expects := fun _ => some (E.cm.CopyInsertable)
  ensures := fun v u => containerEq E u v = true
  complexity := fun _ => some .linear
  measure := fun v => v.size

/-- [container.reqmts]/15–16: `X u(rv);` / `X u = rv;`. The outcome is `u`
and the moved-from `rv`.
*Postconditions*: `u` is equal to the value that `rv` had before this
construction. *Complexity*: linear for `array` and `inplace_vector`,
constant for all other standard containers. -/
def moveCtorSpec (E : Env T A) : Spec (CState T A) (CState T A × CState T A) where
  ensures := fun rv (u, _) => u.vals = rv.vals
  complexity := fun _ => some (if E.isArrayLike then .linear else .constant)
  measure := fun rv => rv.size

/-- [container.reqmts]/17–19: `t = v`; input `(t, v)`, outcome the new value
of `t`. *Result*: `X&`. *Postconditions*: `t == v`. *Complexity*: linear. -/
def copyAssignSpec (E : Env T A) : Spec (CState T A × CState T A) (CState T A) where
  result := fun _ => some .xRef
  ensures := fun (_, v) t' => containerEq E t' v = true
  complexity := fun _ => some .linear
  measure := fun (t, v) => t.size + v.size

/-- [container.reqmts]/21: what happens to an existing element of the target
of a move assignment. -/
inductive ElemFate where
  | moveAssignedTo | destroyed
  deriving Repr, DecidableEq

/-- Outcome of `t = rv` ([container.reqmts]/20–23). -/
structure MoveAssignOut (T A : Type) where
  /-- `t` after the assignment. -/
  t' : CState T A
  /-- `rv` after the assignment. -/
  rv' : CState T A
  /-- The fate of each element `t` had before the assignment, in order. -/
  fates : List ElemFate

/-- [container.reqmts]/21 (*Effects*): all existing elements of `t` are
either move assigned to (and so are still elements of `t`) or destroyed
(and so are not). -/
def AllAssignedOrDestroyed (t : CState T A) (o : MoveAssignOut T A) : Prop :=
  o.fates.length = t.size ∧
  ∀ (k id : Nat), t.ids[k]? = some id →
    (o.fates[k]? = some ElemFate.moveAssignedTo → id ∈ o.t'.ids) ∧
    (o.fates[k]? = some ElemFate.destroyed → id ∉ o.t'.ids)

/-- [container.reqmts]/20–23: `t = rv`; input `(t, rv, same)` where `same`
says whether `t` and `rv` refer to the same object.
*Result*: `X&`. *Effects*: all existing elements of `t` are either move
assigned to or destroyed. *Postconditions*: if `t` and `rv` do not refer to
the same object, `t` is equal to the value that `rv` had before.
*Complexity*: linear. -/
def moveAssignSpec : Spec (CState T A × CState T A × Bool) (MoveAssignOut T A) where
  result := fun _ => some .xRef
  ensures := fun (t, rv, same) o =>
    AllAssignedOrDestroyed t o ∧ (same = false → o.t'.vals = rv.vals)
  complexity := fun _ => some .linear
  measure := fun (t, rv, _) => t.size + rv.size

/-- Outcome of `a.~X()` ([container.reqmts]/24–26). -/
structure DestroyOut where
  /-- Identities of the elements destroyed. -/
  destroyed : List Nat
  /-- Number of blocks of memory obtained by the container that are still
  allocated afterwards. -/
  liveAllocations : Nat

/-- [container.reqmts]/24–26: `a.~X()`. *Result*: `void`.
*Effects*: destroys every element of `a` (each exactly once); any memory
obtained is deallocated. *Complexity*: linear. -/
def destructorSpec : Spec (CState T A) DestroyOut where
  result := fun _ => some .void
  ensures := fun a o =>
    o.destroyed.length = a.size ∧ (∀ id, id ∈ a.ids → id ∈ o.destroyed) ∧ o.liveAllocations = 0
  complexity := fun _ => some .linear
  measure := fun a => a.size

/-! ## Iterator access ([container.reqmts]/27–41) -/

/-- [container.reqmts]/27, /30: the type of `b.begin()` / `b.end()`:
`const_iterator` if `b` is of type `const X`; `iterator` otherwise. -/
def iterResult (isConst : Bool) : Option ResultType :=
  some (if isConst then .constIterator else .iterator)

/-- [container.reqmts]/27–29: `b.begin()`; input `(b, b is const)`.
*Returns*: an iterator referring to the first element in the container.
*Complexity*: constant. -/
def beginSpec : Spec (CState T A × Bool) Iter where
  result := iterResult
  ensures := fun (b, c) it => it = ⟨b.begin, c⟩
  complexity := fun _ => some .constant

/-- [container.reqmts]/30–32: `b.end()`.
*Returns*: an iterator which is the past-the-end value for the container.
*Complexity*: constant. -/
def endSpec : Spec (CState T A × Bool) Iter where
  result := iterResult
  ensures := fun (b, c) it => it = ⟨b.end, c⟩
  complexity := fun _ => some .constant

/-- [container.reqmts]/33–35: `b.cbegin()`. *Result*: `const_iterator`.
*Returns*: `const_cast<X const&>(b).begin()`. *Complexity*: constant. -/
def cbeginSpec : Spec (CState T A) Iter where
  result := fun _ => some .constIterator
  ensures := fun b it => (beginSpec (T := T) (A := A)).ensures (b, true) it
  complexity := fun _ => some .constant

/-- [container.reqmts]/36–38: `b.cend()`. *Result*: `const_iterator`.
*Returns*: `const_cast<X const&>(b).end()`. *Complexity*: constant. -/
def cendSpec : Spec (CState T A) Iter where
  result := fun _ => some .constIterator
  ensures := fun b it => (endSpec (T := T) (A := A)).ensures (b, true) it
  complexity := fun _ => some .constant

/-- [container.reqmts]/33, /36: `cbegin()`/`cend()` yield constant
iterators at the positions of `begin()`/`end()`. -/
theorem cbegin_cend_const (b : CState T A) (i j : Iter)
    (hi : (cbeginSpec (T := T) (A := A)).ensures b i)
    (hj : (cendSpec (T := T) (A := A)).ensures b j) :
    i.isConst = true ∧ j.isConst = true ∧ i.pos = b.begin ∧ j.pos = b.end := by
  simp only [cbeginSpec, cendSpec, beginSpec, endSpec] at hi hj
  subst hi; subst hj; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `i <=> j` on iterators of one container: the order of their positions. -/
def iterCompare (s : CState T A) (i j : Iter) : Option Ordering :=
  (s.index i.pos).bind fun a => (s.index j.pos).map fun b => compare a b

/-- [container.reqmts]/39–41: `i <=> j`. *Result*: `strong_ordering`.
*Constraints*: `X::iterator` meets the random access iterator requirements.
*Complexity*: constant. -/
def iterCompareSpec (E : Env T A) : Spec (CState T A × Iter × Iter) Ordering where
  result := fun _ => some .strongOrdering
  constraints := some (IterCategory.randomAccess ≤ E.iterCat)
  expects := fun (s, i, j) => some (s.Valid i.pos ∧ s.Valid j.pos)
  ensures := fun (s, i, j) o => iterCompare s i j = some o
  complexity := fun _ => some .constant

/-! ## Comparison, swap, size ([container.reqmts]/42–62) -/

/-- [container.reqmts]/42–46: `c == b`; input `(c, b)`.
*Preconditions*: `T` meets the *Cpp17EqualityComparable* requirements.
*Result*: `bool`. *Returns*: `equal(c.begin(), c.end(), b.begin(), b.end())`.
*Complexity*: constant if `c.size() != b.size()`, linear otherwise.
*Remarks*: `==` is an equivalence relation (`containerEq_equivalence`). -/
def eqSpec (E : Env T A) : Spec (CState T A × CState T A) Bool where
  expects := fun _ => some (EqualityComparable E.eq)
  result := fun _ => some .bool
  ensures := fun (c, b) r => r = containerEq E c b
  complexity := fun (c, b) => some (if c.size ≠ b.size then .constant else .linear)
  measure := fun (c, _) => c.size

/-- [container.reqmts]/45: containers of different sizes are unequal (which
is why that case is constant). -/
theorem containerEq_false_of_size_ne (E : Env T A) (c b : CState T A) (h : c.size ≠ b.size) :
    containerEq E c b = false := by
  cases hc : containerEq E c b with
  | false => rfl
  | true => exact absurd (by simpa using listEqual_length hc) h

/-- [container.reqmts]/47: `c != b`. *Effects*: equivalent to `!(c == b)`. -/
def neSpec (E : Env T A) : Spec (CState T A × CState T A) Bool where
  expects := (eqSpec E).expects
  result := (eqSpec E).result
  ensures := fun i r => (eqSpec E).ensures i (!r)
  complexity := (eqSpec E).complexity
  measure := (eqSpec E).measure

/-- [container.reqmts]/47: `c != b` is the negation of `c == b`. -/
theorem neSpec_ensures (E : Env T A) (c b : CState T A) (r : Bool) :
    (neSpec E).ensures (c, b) r ↔ r = !containerEq E c b := by
  simp only [neSpec, eqSpec]; cases r <;> cases containerEq E c b <;> simp

/-- [container.reqmts]/48–50: `t.swap(s)`; input `(t, s)`, outcome the new
`(t, s)`. *Result*: `void`. *Effects*: exchanges the contents of `t` and
`s`. *Complexity*: linear for `array` and `inplace_vector`, constant for all
other standard containers. -/
def swapSpec (E : Env T A) : Spec (CState T A × CState T A) (CState T A × CState T A) where
  result := fun _ => some .void
  ensures := fun (t, s) (t', s') => t'.vals = s.vals ∧ s'.vals = t.vals
  complexity := fun _ => some (if E.isArrayLike then .linear else .constant)
  measure := fun (t, s) => t.size + s.size

/-- [container.reqmts]/51: `swap(t, s)`. *Effects*: equivalent to
`t.swap(s)`. -/
def swapFreeSpec (E : Env T A) : Spec (CState T A × CState T A) (CState T A × CState T A) :=
  swapSpec E

/-- [container.reqmts]/52–55: `c.size()`. *Result*: `size_type`.
*Returns*: `distance(c.begin(), c.end())`, i.e. the number of elements in
the container. *Complexity*: constant. -/
def sizeSpec : Spec (CState T A) Nat where
  result := fun _ => some .sizeType
  ensures := fun c r => c.distance c.begin c.end = some (r : Int)
  complexity := fun _ => some .constant

/-- [container.reqmts]/53: the *Returns* of `size()` determines the number of
elements. -/
theorem sizeSpec_ensures (c : CState T A) (r : Nat) :
    (sizeSpec (T := T) (A := A)).ensures c r ↔ r = c.size := by
  simp only [sizeSpec, CState.distance_begin_end]
  constructor
  · intro h; have := Option.some.inj h; omega
  · rintro rfl; rfl

/-- [container.reqmts]/55: the operations whose rules define the number of
elements. -/
inductive SizeEvent where
  /-- A constructor producing `n` elements. -/
  | construct (n : Nat)
  /-- An insert of `n` elements. -/
  | insert (n : Nat)
  /-- An erase of `n` elements. -/
  | erase (n : Nat)
  deriving Repr, DecidableEq

/-- [container.reqmts]/55 (*Remarks*): the number of elements is defined by
the rules of constructors, inserts, and erases. -/
def sizeByRules : List SizeEvent → Nat
  | [] => 0
  | .construct n :: rest => sizeByRules rest + n
  | .insert n :: rest => sizeByRules rest + n
  | .erase n :: rest => sizeByRules rest - n

-- events listed most recent first
#guard sizeByRules [.erase 2, .insert 3, .construct 4] = 5

/-- [container.reqmts]/57: `m` is `distance(begin(), end())` for the largest
possible container, `possible` being the container values the
implementation can represent. -/
def IsMaxSize (possible : CState T A → Prop) (m : Nat) : Prop :=
  (∃ s, possible s ∧ s.size = m) ∧ ∀ s, possible s → s.size ≤ m

/-- [container.reqmts]/57: the maximum size is unique. -/
theorem IsMaxSize.unique {possible : CState T A → Prop} {m n : Nat}
    (hm : IsMaxSize possible m) (hn : IsMaxSize possible n) : m = n := by
  obtain ⟨⟨s, hs, rfl⟩, hmax⟩ := hm
  obtain ⟨⟨t, ht, rfl⟩, hmax'⟩ := hn
  exact Nat.le_antisymm (hmax' s hs) (hmax t ht)

/-- [container.reqmts]/56–58: `c.max_size()`. *Result*: `size_type`.
*Returns*: `distance(begin(), end())` for the largest possible container.
*Complexity*: constant. -/
def maxSizeSpec (possible : CState T A → Prop) : Spec (CState T A) Nat where
  result := fun _ => some .sizeType
  ensures := fun _ r => IsMaxSize possible r
  complexity := fun _ => some .constant

/-- [container.reqmts]/59–62: `c.empty()`. *Result*: `bool`.
*Returns*: `c.begin() == c.end()`. *Complexity*: constant. -/
def emptySpec : Spec (CState T A) Bool where
  result := fun _ => some .bool
  ensures := fun c r => r = decide (c.begin = c.end)
  complexity := fun _ => some .constant

/-- [container.reqmts]/62 (*Remarks*): if the container is empty, then
`c.empty()` is `true` (and conversely). -/
theorem emptySpec_ensures (c : CState T A) (r : Bool) :
    (emptySpec (T := T) (A := A)).ensures c r ↔ (r = true ↔ c.elems = []) := by
  simp only [emptySpec]
  rw [← CState.begin_eq_end_iff]
  cases r <;> simp

/-- [container.reqmts]/10 with /62: a default-constructed container is
empty. -/
theorem defaultCtor_empty (u : CState T A) (r : Bool)
    (hu : (defaultCtorSpec (T := T) (A := A)).ensures () u)
    (hr : (emptySpec (T := T) (A := A)).ensures u r) : r = true :=
  ((emptySpec_ensures u r).mp hr).mpr hu

/-! ## [container.reqmts]/63: mixing `iterator` and `const_iterator` -/

/-- [container.reqmts]/63: the listed expressions on iterators `i`, `j`. -/
inductive IterExpr where
  | eq | ne | lt | le | ge | gt | threeWay | sub
  deriving Repr, DecidableEq

/-- The value of an expression of [container.reqmts]/63. -/
inductive IterExprValue where
  | bool (b : Bool)
  | ordering (o : Ordering)
  | difference (d : Int)
  deriving Repr, DecidableEq

/-- [container.reqmts]/63: evaluation of the expressions `i == j`, `i != j`,
`i < j`, `i <= j`, `i >= j`, `i > j`, `i <=> j`, `i - j`
([iterator.requirements]) on iterators of the container `s`. -/
def evalIterExpr (s : CState T A) (e : IterExpr) (i j : Iter) : Option IterExprValue :=
  (s.index i.pos).bind fun a => (s.index j.pos).map fun b =>
    match e with
    | .eq => .bool (a == b)
    | .ne => .bool (a != b)
    | .lt => .bool (a < b)
    | .le => .bool (a ≤ b)
    | .ge => .bool (a ≥ b)
    | .gt => .bool (a > b)
    | .threeWay => .ordering (compare a b)
    | .sub => .difference ((a : Int) - (b : Int))

/-- [container.reqmts]/63: either or both of `i` and `j` may be replaced by
an object of the container's `const_iterator` type referring to the same
element with no change in semantics. -/
theorem evalIterExpr_const_irrelevant (s : CState T A) (e : IterExpr) (i j : Iter)
    (ci cj : Bool) :
    evalIterExpr s e { i with isConst := ci } { j with isConst := cj } = evalIterExpr s e i j :=
  rfl

/-! ## [container.reqmts]/64: allocators -/

/-- [container.reqmts]/64: kinds of constructors of a container that obtains
memory using an allocator. -/
inductive CtorKind where
  | copy | move | other
  deriving Repr, DecidableEq

/-- [container.reqmts]/64: the allocator a constructor uses. Copy
constructors call
`allocator_traits<allocator_type>::select_on_container_copy_construction` on
the allocator of the container being copied (`source`); move constructors
move-construct from the allocator of the container being moved; all other
constructors use a copy of their `const allocator_type&` argument (`arg`). -/
def ctorAllocator (tr : AllocTraits A) : CtorKind → (source arg : A) → A
  | .copy, source, _ => tr.selectOnCopy source
  | .move, source, _ => source
  | .other, _, arg => arg

/-- [container.reqmts]/64: whether an evaluation step of a container
constructor may exit via an exception: move construction of the allocator
by a move constructor shall not. -/
def allocatorConstructionMayThrow : CtorKind → Bool
  | .move => false
  | _ => true

/-- [container.reqmts]/64: the operations that may replace the allocator of
a container. -/
inductive AllocReplaceOp where
  | copyAssign | moveAssign | swap
  deriving Repr, DecidableEq

/-- [container.reqmts]/64: allocator replacement is performed only if the
corresponding `propagate_on_container_*::value` is `true`. -/
def AllocTraits.propagates (tr : AllocTraits A) : AllocReplaceOp → Bool
  | .copyAssign => tr.pocca
  | .moveAssign => tr.pocma
  | .swap => tr.pocs

/-- [container.reqmts]/64: the allocator of a container after an assignment
from, or swap with, a container whose allocator is `other`. -/
def allocatorAfter (tr : AllocTraits A) (op : AllocReplaceOp) (own other : A) : A :=
  if tr.propagates op then other else own

/-- [container.reqmts]/64: without propagation the allocator is not
replaced. -/
theorem allocatorAfter_not_propagating (tr : AllocTraits A) (op : AllocReplaceOp) (own other : A)
    (h : tr.propagates op = false) : allocatorAfter tr op own other = own := by
  simp [allocatorAfter, h]

/-- [container.reqmts]/64: "The allocator may be replaced only via
assignment or `swap()`": a state change `old → new` made by an operation;
`viaAssignOrSwap` is `none` for every operation other than those. -/
def AllocatorReplacementAllowed (tr : AllocTraits A) (viaAssignOrSwap : Option AllocReplaceOp)
    (other : A) (old new : CState T A) : Prop :=
  match viaAssignOrSwap with
  | none => new.alloc = old.alloc
  | some op => new.alloc = allocatorAfter tr op old.alloc other

/-- [container.reqmts]/64: `get_allocator()` returns a copy of the allocator
used to construct the container or, if that allocator has been replaced, a
copy of the most recent replacement. -/
def currentAllocator (constructedWith : A) (replacements : List A) : A :=
  replacements.getLastD constructedWith

#guard currentAllocator 1 [] = 1
#guard currentAllocator 1 [2, 3] = 3

/-! ## [container.reqmts]/65: `swap` -/

/-- Outcome of `a.swap(b)` in full ([container.reqmts]/65); `F` is the type
of the `Compare`, `Pred` or `Hash` function objects belonging to the
containers. -/
structure SwapOut (T A F : Type) where
  a' : CState T A
  b' : CState T A
  /-- Function objects of `a` and `b` afterwards. -/
  fa' : F
  fb' : F
  /-- Number of move, copy, or swap operations invoked on individual
  container elements. -/
  elementOps : Nat

/-- [container.reqmts]/65: whether `a.swap(b)` has defined behavior with
respect to allocators: if `propagate_on_container_swap::value` is not
`true`, the behavior is undefined unless
`a.get_allocator() == b.get_allocator()`. -/
def swapBehavior (tr : AllocTraits A) (a b : A) : BehaviorClass :=
  if tr.pocs || tr.eq a b then .defined else .undefined

/-- [container.reqmts]/65: `a.swap(b)` for a standard container type other
than `array` and `inplace_vector`; input `(a, b, fa, fb)`.
* exchanges the values of `a` and `b` without invoking any move, copy, or
  swap operations on the individual container elements;
* `Compare`, `Pred`, `Hash` objects shall meet *Cpp17Swappable*
  (`fnSwappable`) and are exchanged;
* if `propagate_on_container_swap::value` is `true`, `allocator_type` shall
  meet *Cpp17Swappable* and the allocators are exchanged; otherwise they are
  not swapped and the allocators must compare equal;
* every iterator referring to an element in one container before the swap
  refers to the same element in the other container after the swap (the
  elements keep their identities);
* whether an iterator with value `a.end()` before the swap has value
  `b.end()` afterwards is unspecified (`endTag` is unconstrained). -/
def swapFullSpec (E : Env T A) (F : Type) (fnSwappable : Prop) :
    Spec (CState T A × CState T A × F × F) (SwapOut T A F) where
  result := fun _ => some .void
  expects := fun (a, b, _, _) => some (
    fnSwappable ∧ (E.traits.pocs = true → E.req.allocSwappable) ∧
    swapBehavior E.traits a.alloc b.alloc = .defined)
  ensures := fun (a, b, fa, fb) o =>
    E.isArrayLike = false →
      o.a'.elems = b.elems ∧ o.b'.elems = a.elems ∧ o.elementOps = 0 ∧
      o.fa' = fb ∧ o.fb' = fa ∧
      o.a'.alloc = allocatorAfter E.traits .swap a.alloc b.alloc ∧
      o.b'.alloc = allocatorAfter E.traits .swap b.alloc a.alloc
  complexity := fun _ => some (if E.isArrayLike then .linear else .constant)
  measure := fun (a, b, _, _) => a.size + b.size

/-- [container.reqmts]/65: the full `swap` rule implies the *Effects* of
[container.reqmts]/49. -/
theorem swapFullSpec_exchanges (E : Env T A) (F : Type) (P : Prop) (hk : E.isArrayLike = false)
    (a b : CState T A) (fa fb : F) (o : SwapOut T A F)
    (h : (swapFullSpec E F P).ensures (a, b, fa, fb) o) :
    (swapSpec E).ensures (a, b) (o.a', o.b') := by
  obtain ⟨h1, h2, _⟩ := h hk
  simp [swapSpec, CState.vals, h1, h2]

/-- [container.reqmts]/65: every iterator referring to an element in one
container before the swap refers to the same element (same identity, same
value, same position) in the other container after the swap. -/
theorem swap_iterators (E : Env T A) (F : Type) (P : Prop) (hk : E.isArrayLike = false)
    (a b : CState T A) (fa fb : F) (o : SwapOut T A F)
    (h : (swapFullSpec E F P).ensures (a, b, fa, fb) o) (id : Nat) :
    o.b'.index (.elem id) = a.index (.elem id) ∧ o.b'.deref (.elem id) = a.deref (.elem id) ∧
    o.a'.index (.elem id) = b.index (.elem id) ∧ o.a'.deref (.elem id) = b.deref (.elem id) := by
  obtain ⟨h1, h2, _⟩ := h hk
  simp [CState.index, CState.deref, CState.ids, CState.vals, h1, h2]

/-- [container.reqmts]/65: it is unspecified whether an iterator with value
`a.end()` before the swap has value `b.end()` after the swap: the
specification admits both an outcome where it does and one where it does
not. -/
theorem swap_end_unspecified (E : Env T A) (F : Type) (P : Prop)
    (a b : CState T A) (fa fb : F) :
    (∃ o, (swapFullSpec E F P).ensures (a, b, fa, fb) o ∧ o.b'.end = a.end) ∧
    (∃ o, (swapFullSpec E F P).ensures (a, b, fa, fb) o ∧ o.b'.end ≠ a.end) := by
  let mk (ta tb : Nat) : SwapOut T A F :=
    { a' := ⟨b.elems, allocatorAfter E.traits .swap a.alloc b.alloc, ta⟩
      b' := ⟨a.elems, allocatorAfter E.traits .swap b.alloc a.alloc, tb⟩
      fa' := fb, fb' := fa, elementOps := 0 }
  refine ⟨⟨mk b.endTag a.endTag, ?_, rfl⟩, ⟨mk b.endTag (a.endTag + 1), ?_, ?_⟩⟩
  · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [mk, CState.end]

/-! ## [container.reqmts]/66: exception guarantees -/

/-- Names of container member functions that the general rules of
[container.reqmts]/66 and [container.requirements.dataraces]/1 refer to. -/
inductive MemberFn where
  | insert | emplace | pushBack | pushFront | emplaceBack | emplaceFront
  | erase | clear | popBack | popFront | swap
  /-- Copy constructor or assignment operator of a returned iterator. -/
  | iteratorCopy
  | begin | «end» | rbegin | rend | front | back | data | find
  | lowerBound | upperBound | equalRange | «at» | subscript
  | assign | size
  deriving Repr, DecidableEq

/-- A call: the function and whether it inserts a single element. -/
structure Call where
  fn : MemberFn
  singleElement : Bool := true
  deriving Repr, DecidableEq

/-- [container.reqmts]/66: the guarantees. -/
inductive ExceptionGuarantee where
  /-- If an exception is thrown, the function has no effects. -/
  | noEffectsIfThrows
  /-- The function does not throw an exception. -/
  | doesNotThrow
  deriving Repr, DecidableEq

/-- [container.reqmts]/66: unless otherwise specified (see
[associative.reqmts.except], [unord.req.except], [deque.modifiers],
[inplace.vector.modifiers], [vector.modifiers]), the guarantee each function
gives:
* `insert()`/`emplace()` inserting a single element: no effects on exception;
* `push_back()`, `push_front()`, `emplace_back()`, `emplace_front()`: no
  effects on exception;
* `erase()`, `clear()`, `pop_back()`, `pop_front()`: do not throw;
* copy constructor / assignment operator of a returned iterator: do not throw;
* `swap()`: does not throw. -/
def exceptionGuarantee (c : Call) : Option ExceptionGuarantee :=
  match c.fn with
  | .insert | .emplace => if c.singleElement then some .noEffectsIfThrows else none
  | .pushBack | .pushFront | .emplaceBack | .emplaceFront => some .noEffectsIfThrows
  | .erase | .clear | .popBack | .popFront => some .doesNotThrow
  | .iteratorCopy => some .doesNotThrow
  | .swap => some .doesNotThrow
  | _ => none

#guard exceptionGuarantee ⟨.insert, true⟩ = some .noEffectsIfThrows
#guard exceptionGuarantee ⟨.insert, false⟩ = none
#guard exceptionGuarantee ⟨.clear, true⟩ = some .doesNotThrow

/-- How a call ends, with the state of the container(s) `S` afterwards. -/
inductive Outcome (S : Type) where
  | returned (s : S)
  | threw (s : S)

/-- [container.reqmts]/66: what a guarantee means for a call started in
state `old`. -/
def ExceptionGuarantee.Holds {S : Type} : ExceptionGuarantee → S → Outcome S → Prop
  | .noEffectsIfThrows, old, .threw s => s = old
  | .noEffectsIfThrows, _, .returned _ => True
  | .doesNotThrow, _, .threw _ => False
  | .doesNotThrow, _, .returned _ => True

/-- [container.reqmts]/66: a container type, given by the possible outcomes
of its calls, meets the additional exception requirements. -/
def MeetsExceptionRequirements {S : Type} (step : Call → S → Outcome S → Prop) : Prop :=
  ∀ c old o, step c old o → ∀ g, exceptionGuarantee c = some g → g.Holds old o

/-- [container.reqmts]/66: a function with the "does not throw" guarantee
always returns. -/
theorem returns_of_doesNotThrow {S : Type} {step : Call → S → Outcome S → Prop}
    (h : MeetsExceptionRequirements step) {c : Call} {old : S} {o : Outcome S}
    (hs : step c old o) (hg : exceptionGuarantee c = some .doesNotThrow) :
    ∃ s, o = .returned s := by
  have := h c old o hs _ hg
  cases o with
  | returned s => exact ⟨s, rfl⟩
  | threw s => exact absurd this (by simp [ExceptionGuarantee.Holds])

/-- [container.reqmts]/66, last bullet: no `swap()` function invalidates any
references, pointers, or iterators referring to the elements of the
containers being swapped: every element of either container is still an
element of one of them. (The `end()` iterator does not refer to any element,
so it can be invalidated.) -/
def SwapKeepsElements (a b a' b' : CState T A) : Prop :=
  ∀ e, e ∈ a.elems ++ b.elems → e ∈ a'.elems ++ b'.elems

/-- [container.reqmts]/66: the `swap` of /65 keeps all elements. -/
theorem swapFull_keepsElements (E : Env T A) (F : Type) (P : Prop) (hk : E.isArrayLike = false)
    (a b : CState T A) (fa fb : F) (o : SwapOut T A F)
    (h : (swapFullSpec E F P).ensures (a, b, fa, fb) o) : SwapKeepsElements a b o.a' o.b' := by
  obtain ⟨h1, h2, _⟩ := h hk
  intro e he
  simp only [h1, h2, List.mem_append] at he ⊢
  exact he.symm

/-! ## [container.reqmts]/67: no invalidation by default -/

/-- [container.reqmts]/67: invoking a container member function or passing a
container as an argument to a library function does not invalidate iterators
to, or change the values of, objects within that container: every element
is still there, with its identity and value. -/
def PreservesElements (old new : CState T A) : Prop := ∀ e, e ∈ old.elems → e ∈ new.elems

/-- [container.reqmts]/67: the rule applies unless otherwise specified
(either explicitly or by defining a function in terms of other functions). -/
def NoInvalidationRule (otherwiseSpecified : Bool) (old new : CState T A) : Prop :=
  otherwiseSpecified = false → PreservesElements old new

/-- [container.reqmts]/67: iterators to elements remain valid. -/
theorem PreservesElements.valid {old new : CState T A} (h : PreservesElements old new)
    (id : Nat) (hv : old.Valid (.elem id)) : new.Valid (.elem id) := by
  rw [CState.valid_elem_iff] at hv ⊢
  simp only [CState.ids, List.mem_map] at hv ⊢
  obtain ⟨e, he, rfl⟩ := hv
  exact ⟨e, h e he, rfl⟩

theorem PreservesElements.refl (s : CState T A) : PreservesElements s s := fun _ h => h

theorem PreservesElements.trans {a b c : CState T A} (h₁ : PreservesElements a b)
    (h₂ : PreservesElements b c) : PreservesElements a c := fun e h => h₂ e (h₁ e h)

/-! ## [container.reqmts]/69: input iterators and allocators -/

/-- What [container.reqmts]/69 asks about a type `A` that might be an
allocator. -/
structure AllocatorCandidate where
  /-- The qualified-id `A::value_type` is valid and denotes a type
  ([temp.deduct]). -/
  hasValueType : Bool
  /-- `declval<A&>().allocate(size_t{})` is well-formed when treated as an
  unevaluated operand. -/
  allocateWellFormed : Bool
  deriving Repr, DecidableEq

/-- [container.reqmts]/69: the unspecified extent to which an implementation
determines that a type cannot be an input iterator or an allocator, with
the minimum requirements the draft imposes. -/
structure QualificationChoice where
  /-- The type qualifies as an input iterator. -/
  qualifiesAsInputIterator : CppType → Bool
  /-- The type qualifies as an allocator. -/
  qualifiesAsAllocator : AllocatorCandidate → Bool
  /-- As a minimum integral types shall not qualify as input iterators. -/
  integral_not_iterator : ∀ t : CppType, t.isIntegral = true → qualifiesAsInputIterator t = false
  /-- A type shall not qualify as an allocator unless it meets both
  conditions. -/
  allocator_min : ∀ a, qualifiesAsAllocator a = true →
    a.hasValueType = true ∧ a.allocateWellFormed = true

/-- [container.reqmts]/69: the least discriminating conforming choice:
exactly the integral types fail to be input iterators, and exactly the
types meeting both conditions are allocators. -/
def QualificationChoice.minimal : QualificationChoice where
  qualifiesAsInputIterator := fun t => !t.isIntegral
  qualifiesAsAllocator := fun a => a.hasValueType && a.allocateWellFormed
  integral_not_iterator := by intro t h; simp [h]
  allocator_min := by intro a h; simpa using h

/-- [container.reqmts]/69: `int` never qualifies as an input iterator. -/
theorem int_not_inputIterator (Q : QualificationChoice) :
    Q.qualifiesAsInputIterator (.fundamental .int) = false :=
  Q.integral_not_iterator _ (by decide)

/-! ## [container.reqmts]/1: the container requirements -/

/-- The observable behavior of the operations of [container.reqmts] for a
container type `X`. -/
structure ContainerBehavior (T A : Type) where
  types : MemberTypes
  defaultCtor : Behavior Unit (CState T A)
  copyCtor : Behavior (CState T A) (CState T A)
  moveCtor : Behavior (CState T A) (CState T A × CState T A)
  copyAssign : Behavior (CState T A × CState T A) (CState T A)
  moveAssign : Behavior (CState T A × CState T A × Bool) (MoveAssignOut T A)
  destructor : Behavior (CState T A) DestroyOut
  begin : Behavior (CState T A × Bool) Iter
  «end» : Behavior (CState T A × Bool) Iter
  cbegin : Behavior (CState T A) Iter
  cend : Behavior (CState T A) Iter
  iterCompare : Behavior (CState T A × Iter × Iter) Ordering
  eq : Behavior (CState T A × CState T A) Bool
  ne : Behavior (CState T A × CState T A) Bool
  swap : Behavior (CState T A × CState T A) (CState T A × CState T A)
  swapFree : Behavior (CState T A × CState T A) (CState T A × CState T A)
  size : Behavior (CState T A) Nat
  maxSize : Behavior (CState T A) Nat
  empty : Behavior (CState T A) Bool

/-- [container.reqmts]/1: a type `X` meets the *container* requirements if
the types, statements, and expressions of the subclause are well-formed and
have the specified semantics. `Tty` is the C++ type `T`; `possible`
delimits the representable container values (for `max_size`). -/
structure MeetsContainerRequirements (I : Implementation) (E : Env T A) (Tty : CppType)
    (possible : CState T A → Prop) (B : ContainerBehavior T A) : Prop where
  types : B.types.Meets I Tty E.cm.Erasable
  defaultCtor : defaultCtorSpec.Meets B.defaultCtor
  copyCtor : (copyCtorSpec E).Meets B.copyCtor
  moveCtor : (moveCtorSpec E).Meets B.moveCtor
  copyAssign : (copyAssignSpec E).Meets B.copyAssign
  moveAssign : moveAssignSpec.Meets B.moveAssign
  destructor : destructorSpec.Meets B.destructor
  begin : beginSpec.Meets B.begin
  «end» : endSpec.Meets B.end
  cbegin : cbeginSpec.Meets B.cbegin
  cend : cendSpec.Meets B.cend
  /-- `i <=> j` is only required when its *Constraints* are satisfied. -/
  iterCompare : (iterCompareSpec E).ConstraintsHold → (iterCompareSpec E).Meets B.iterCompare
  eq : (eqSpec E).Meets B.eq
  ne : (neSpec E).Meets B.ne
  swap : (swapSpec E).Meets B.swap
  swapFree : (swapFreeSpec E).Meets B.swapFree
  size : sizeSpec.Meets B.size
  maxSize : (maxSizeSpec possible).Meets B.maxSize
  empty : emptySpec.Meets B.empty

end CppStd.Containers.Part01
