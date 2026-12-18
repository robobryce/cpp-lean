/-
Copyright (c) 2026 The C++ Standards Committee formalization contributors.
SPDX-License-Identifier: CC-BY-NC-SA-4.0

Formalization of unit containers-04 ([deque], [forward.list], [hive] and the
`<list>` synopsis) in Lean 4. The subclauses are split across helper modules:

* `Common.lean`: shared vocabulary (ranges, element operations, exception
  sources, complexity bounds, invalidation, member specifications) and the
  sequence algorithms the draft refers to.
* `Constructors.lean`: the generic constructor specifications shared by the
  containers (allocator, `n`, `n` copies, iterator range, `from_range`).
* `Deque.lean`: [deque] (overview, constructors, capacity, modifiers, erasure).
* `ForwardList.lean`: [forward.list] (synopsis, overview, constructors,
  iterators, element access, modifiers, operations, erasure).
* `Hive.lean`: [hive] (synopsis, overview, constructors, capacity, modifiers,
  operations, erasure).
* `Completeness.lean`: the allocator completeness requirements
  ([allocator.requirements.completeness]) and the rule that `forward_list<T>`
  may be instantiated with an incomplete `T` ([forward.list.overview]/5).

This module adds [list.syn], the header `<list>` synopsis, whose class
template `list` is specified in [list] (outside this unit): only the
signatures and the free functions are given here.
-/
import CppStd.Containers.Part04.Common
import CppStd.Containers.Part04.Constructors
import CppStd.Containers.Part04.Deque
import CppStd.Containers.Part04.ForwardList
import CppStd.Containers.Part04.Hive
import CppStd.Containers.Part04.Completeness

namespace CppStd.Containers.Part04

universe u v

/-! ## [list.syn] Header `<list>` synopsis -/

/-- The result category of a synthesized three-way comparison
(`synth-three-way-result<T>`, [comparison.syn]): the `strong_ordering`
categories `less`, `equal` and `greater`. -/
inductive SynthThreeWay where
  | less
  | equal
  | greater
  deriving Repr, DecidableEq, Inhabited

/-- `template<class T, class Allocator> constexpr synth-three-way-result<T>
operator<=>(const list<T, Allocator>& x, const list<T, Allocator>& y)`: the
lexicographic comparison of the two sequences, using the element-wise
three-way comparison `cmp`. -/
def listCompare (cmp : α → α → SynthThreeWay) : List α → List α → SynthThreeWay
  | [], [] => .equal
  | [], _ :: _ => .less
  | _ :: _, [] => .greater
  | x :: xs, y :: ys =>
    match cmp x y with
    | .equal => listCompare cmp xs ys
    | r => r

/-- `template<class T, class Allocator> constexpr bool operator==(const list<T,
Allocator>& x, const list<T, Allocator>& y)`: element-wise equality. -/
def listEq [BEq α] (x y : List α) : Bool := x == y

/-- Two lists compare equal exactly when they are element-wise equal, for an
element comparison that is reflexive. -/
theorem listCompare_eq_iff (cmp : α → α → SynthThreeWay)
    (_h : ∀ a, cmp a a = .equal) (x y : List α) :
    listCompare cmp x y = .equal ↔ x.length = y.length ∧ ∀ i (_ : i < x.length) (_ : i < y.length),
      cmp x[i] y[i] = .equal := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [listCompare]
    | cons z zs => simp [listCompare]
  | cons a t ih =>
    cases y with
    | nil => simp [listCompare]
    | cons b ts =>
      show (match cmp a b with
        | .equal => listCompare cmp t ts
        | r => r) = .equal ↔ _
      cases hab : cmp a b with
      | less =>
        constructor
        · intro hc; exact SynthThreeWay.noConfusion hc
        · intro ⟨_, h0⟩
          have := h0 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero, hab] at this
          exact SynthThreeWay.noConfusion this
      | greater =>
        constructor
        · intro hc; exact SynthThreeWay.noConfusion hc
        · intro ⟨_, h0⟩
          have := h0 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero, hab] at this
          exact SynthThreeWay.noConfusion this
      | equal =>
        rw [ih]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨by simp only [List.length]; omega, fun i h1' h2' => ?_⟩
          cases i with
          | zero => simpa using hab
          | succ i =>
            simp only [List.length] at h1' h2'
            exact h2 i (by omega) (by omega)
        · intro ⟨h1, h0⟩
          refine ⟨by simp only [List.length] at h1; omega, fun i h1' h2' => ?_⟩
          have hg : cmp t[i] ts[i] = SynthThreeWay.equal :=
            h0 (i + 1) (by simp only [List.length]; omega) (by simp only [List.length]; omega)
          exact hg

/-- `template<class T, class Allocator> constexpr void swap(list<T, Allocator>& x,
list<T, Allocator>& y) noexcept(noexcept(x.swap(y)))`: exchanges the
contents of the two lists. -/
def listSwap (x y : List α) : List α × List α := (y, x)

theorem listSwap_swap (x y : List α) : listSwap (listSwap x y).1 (listSwap x y).2 = (x, y) := rfl

/-- `template<class T, class Allocator, class U = T> constexpr size_type
erase(list<T, Allocator>& c, const U& value)`: erases all elements equal to
`value` and returns the number erased ([list.erasure]). -/
def listErase [BEq α] (value : α) (c : List α) : Nat × List α :=
  let r := removeEq value c
  (c.length - r.length, r)

/-- `template<class T, class Allocator, class Predicate> constexpr size_type
erase_if(list<T, Allocator>& c, Predicate pred)`. -/
def listEraseIf (p : α → Bool) (c : List α) : Nat × List α :=
  let r := removeIf p c
  (c.length - r.length, r)

/-- The number of elements erased is the number of elements satisfying the
predicate. -/
theorem listEraseIf_count (p : α → Bool) (c : List α) :
    (listEraseIf p c).1 = c.countP p := by
  have := removeIf_length p c
  simp only [listEraseIf]
  omega

/-- `namespace pmr { template<class T> using list = std::list<T,
polymorphic_allocator<T>>; }`: the same sequence with a
`polymorphic_allocator` ([mem.poly.syn.allocator]). The allocator is
modelled by an arbitrary type carrying a memory resource. -/
structure PolymorphicAllocator (A : Type u) where
  /-- The memory resource the allocator draws from. -/
  resource : A

/-- `pmr::list<T>`: a `list` whose allocator is a `polymorphic_allocator`. -/
abbrev PMRList (α A : Type u) := List α × PolymorphicAllocator A

/-- `pmr::list<T>` with an empty sequence and the given resource. -/
def pmrList (a : A) : PMRList α A := ([], ⟨a⟩)

/-- The synopsis of the header `<list>` ([list.syn]): the class template and
the free functions, as the signatures of the specifications above. -/
structure ListSynopsis (α A : Type u) [BEq α] where
  /-- `template<class T, class Allocator = allocator<T>> class list;`:
  the abstract state is a sequence of elements with an allocator. -/
  list : Type u
  /-- `constexpr bool operator==(const list&, const list&)`. -/
  eq : List α → List α → Bool := listEq
  /-- `constexpr synth-three-way-result<T> operator<=>(const list&, const list&)`. -/
  compare : List α → List α → SynthThreeWay := listCompare (fun _ _ => .equal)
  /-- `constexpr void swap(list&, list&) noexcept(noexcept(x.swap(y)))`. -/
  swap : List α → List α → List α × List α := listSwap
  /-- `constexpr size_type erase(list&, const U&)`. -/
  erase : α → List α → Nat × List α := listErase
  /-- `constexpr size_type erase_if(list&, Predicate)`. -/
  eraseIf : (α → Bool) → List α → Nat × List α := listEraseIf
  /-- `pmr::list<T>`. -/
  pmrList : Type u := PMRList α A

/-- The header `<list>` synopsis with its default entries. -/
def listSynopsis [BEq α] : ListSynopsis α A where
  list := List α

#guard listCompare (fun a b => if a < b then .less else if a = b then .equal else .greater) [1, 2] [1, 3] = .less
#guard listCompare (fun a b => if a < b then .less else if a = b then .equal else .greater) [1, 2] [1, 2] = .equal
#guard (listErase 2 [1, 2, 3, 2, 1]).1 == 2
#guard (listEraseIf (fun x => x % 2 == 1) [1, 2, 3]).1 == 2

end CppStd.Containers.Part04
