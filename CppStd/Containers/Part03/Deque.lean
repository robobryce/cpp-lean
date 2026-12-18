import CppStd.Core

/-!
# Header `<deque>` synopsis ([deque.syn])

The synopsis declares the class template `deque<T, Allocator>` with
`operator==`, `operator<=>`, `swap`, the erasure templates `erase` and
`erase_if`, and the `pmr::deque` alias. Each declaration of the synopsis is
modelled by an abstract state (a list of elements) together with its
specification; the detailed requirements live in [deque] and [deque.erasure]
(outside this unit).
-/

namespace CppStd.Containers.Part03.Deque

/-- [deque.syn]: `polymorphic_allocator<T>`'s memory resource
([mem.res.syn], outside this unit): an allocator-aware object that hands out
and takes back storage for `n` objects of type `T`. -/
structure MemoryResource (T : Type u) (S : Type v) where
  /-- The resource's internal state. -/
  state : S
  /-- `allocate(n)`: returns storage for `n` objects (and the new state), or
  fails. -/
  allocate : Nat → Option (List T × S)
  /-- `deallocate(p, n)`: returns storage to the resource (transition of the
  state). -/
  deallocate : List T → Nat → S → S

/-- [deque.syn]: `std::pmr::polymorphic_allocator<T>`, a minimal model: an
allocator holding a memory resource. -/
structure PolymorphicAllocator (T : Type u) where
  /-- The underlying memory resource. -/
  resource : MemoryResource T Unit

/-- [deque.syn]: the class template `deque<T, Allocator>`: a double-ended
sequence of elements of type `T` whose storage is obtained from an allocator
of type `A`. -/
structure Deque (T : Type u) (A : Type v) where
  /-- The elements, in order. -/
  elems : List T
  /-- The allocator. -/
  allocator : A

/-- [deque.syn]: `deque::value_type`. -/
def valueType (T : Type u) (A : Type v) (_ : Deque T A) : Type u := T

/-- [deque.syn]: `deque::size_type`: the number of elements. -/
def size (c : Deque T A) : Nat := c.elems.length

/-- [deque.syn]: `operator==` on deques: element-wise equality (the
sequence container `operator==` of [container.opt]). -/
def Equal (x y : Deque T A) : Prop := x.elems = y.elems

/-- [deque.syn]: `operator==` is an equivalence relation. -/
theorem Equal.refl (x : Deque T A) : Equal x x := rfl
theorem Equal.symm {x y : Deque T A} (h : Equal x y) : Equal y x := Eq.symm h
theorem Equal.trans {x y z : Deque T A} (h1 : Equal x y) (h2 : Equal y z) : Equal x z := Eq.trans h1 h2

/-- [deque.syn]: `synth-three-way-result<T>` ([synth.three.way], outside this
unit), given `operator<=>` (`cmp`) or `operator==`/`operator<` on `T`. -/
inductive Ordering where
  | lt | eq | gt
  deriving Repr, DecidableEq, Inhabited

/-- [deque.syn]: lexicographic comparison of two element lists, using the
synth-three-way ordering of the elements. -/
def lexCompare (cmp : T → T → Ordering) : List T → List T → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x :: xs, y :: ys =>
      match cmp x y with
      | .eq => lexCompare cmp xs ys
      | o => o

/-- [deque.syn]: `operator<=>` on deques is the lexicographic comparison of
the element sequences. -/
def compare (cmp : T → T → Ordering) (x y : Deque T A) : Ordering := lexCompare cmp x.elems y.elems

/-- [deque.syn]: comparison is reflexive when the element comparison is, and
agrees with equality. -/
theorem compare_refl (cmp : T → T → Ordering) (hrefl : ∀ x, cmp x x = .eq)
    (x : Deque T A) : compare cmp x x = .eq := by
  unfold compare
  induction x.elems with
  | nil => rfl
  | cons z zs ih => simp only [lexCompare, hrefl z, ih]

theorem lexCompare_eq_of_eq (cmp : T → T → Ordering) (heq : ∀ x y, cmp x y = .eq → x = y) :
    ∀ {l1 l2 : List T}, l1.length = l2.length → lexCompare cmp l1 l2 = .eq → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h _
    cases l2 with
    | nil => rfl
    | cons z zs => simp at h
  | cons x xs ih =>
    intro l2 h hc
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      simp only [lexCompare] at hc
      cases hxy : cmp x y with
      | lt => rw [hxy] at hc; simp at hc
      | gt => rw [hxy] at hc; simp at hc
      | eq =>
        rw [hxy] at hc
        simp only [reduceCtorEq, true_and] at hc
        have h' := h
        simp only [List.length_cons] at h'
        rw [heq x y hxy]
        exact congrArg _ (ih (by omega) hc)

/-- [deque.syn]: comparison yields `.eq` only on equal sequences (when the
element comparison does). -/
theorem compare_eq_of_eq (cmp : T → T → Ordering) (heq : ∀ x y, cmp x y = .eq → x = y)
    {x y : Deque T A} (h : x.elems.length = y.elems.length) (hc : compare cmp x y = .eq) :
    Equal x y := lexCompare_eq_of_eq cmp heq h (by exact hc)

/-- [deque.syn]: `swap(x, y)` is `noexcept(noexcept(x.swap(y)))` and
exchanges the two deques. -/
def swap (x y : Deque T A) : Deque T A × Deque T A := (⟨y.elems, x.allocator⟩, ⟨x.elems, y.allocator⟩)

/-- [deque.syn]: the effects of `swap`: the sequences (and allocators) are
exchanged. -/
theorem swap_spec (x y : Deque T A) : (swap x y).1.elems = y.elems ∧ (swap x y).2.elems = x.elems :=
  ⟨rfl, rfl⟩

/-- [deque.syn]: `swap` is an involution. -/
theorem swap_swap (x y : Deque T A) : (swap (swap x y).1 (swap x y).2).1.elems = x.elems ∧
    (swap (swap x y).1 (swap x y).2).2.elems = y.elems := ⟨rfl, rfl⟩

/-- [deque.syn]: `erase(deque<T, Allocator>& c, const U& value)` erases all
elements that compare equal to `value` and returns the number erased. -/
def erase (beq : T → T → Bool) (c : Deque T A) (value : T) : Deque T A × Nat :=
  let kept := c.elems.filter (fun x => !beq x value)
  (⟨kept, c.allocator⟩, c.elems.length - kept.length)

/-- [deque.syn]: `erase` keeps exactly the elements not equal to `value` and
returns the number of erased elements. -/
theorem erase_spec (beq : T → T → Bool) (c : Deque T A) (value : T) :
    (erase beq c value).1.elems = c.elems.filter (fun x => !beq x value) ∧
      (erase beq c value).2 + (erase beq c value).1.elems.length = c.elems.length := by
  unfold erase
  constructor
  · rfl
  · exact Nat.sub_add_cancel (List.length_filter_le _ _)

/-- [deque.syn]: `erase_if(deque<T, Allocator>& c, Predicate pred)` erases
all elements satisfying `pred` and returns the number erased. -/
def eraseIf (c : Deque T A) (pred : T → Bool) : Deque T A × Nat :=
  let kept := c.elems.filter (fun x => !pred x)
  (⟨kept, c.allocator⟩, c.elems.length - kept.length)

/-- [deque.syn]: `erase_if` keeps exactly the elements not satisfying `pred`. -/
theorem eraseIf_spec (c : Deque T A) (pred : T → Bool) :
    (eraseIf c pred).1.elems = c.elems.filter (fun x => !pred x) ∧
      (eraseIf c pred).2 + (eraseIf c pred).1.elems.length = c.elems.length := by
  unfold eraseIf
  constructor
  · rfl
  · exact Nat.sub_add_cancel (List.length_filter_le _ _)

/-- [deque.syn]: `erase` is `erase_if` with the predicate "equal to value". -/
theorem erase_eq_eraseIf (beq : T → T → Bool) (c : Deque T A) (value : T) :
    erase beq c value = eraseIf c (fun x => beq x value) := by
  unfold erase eraseIf
  rfl

/-- [deque.syn]: `std::pmr::deque<T>` is `std::deque<T, std::pmr::polymorphic_allocator<T>>`. -/
abbrev pmrDeque (T : Type u) := Deque T (PolymorphicAllocator T)

/-- [deque.syn]: `pmr::deque` is a `deque` with a polymorphic allocator. -/
theorem pmrDeque_is_deque (T : Type u) (c : pmrDeque T) : ∃ a : PolymorphicAllocator T, c.allocator = a :=
  ⟨c.allocator, rfl⟩

/-- [deque.syn]: the declarations of the header synopsis, each paired with the
Lean declaration that models it. -/
def synopsis : List (String × String) :=
  [("template<class T, class Allocator = allocator<T>> class deque", "Deque"),
    ("operator==(const deque<T, Allocator>&, const deque<T, Allocator>&)", "Equal"),
    ("operator<=>(const deque<T, Allocator>&, const deque<T, Allocator>&)", "compare"),
    ("swap(deque<T, Allocator>&, deque<T, Allocator>&)", "swap"),
    ("erase(deque<T, Allocator>&, const U&)", "erase"),
    ("erase_if(deque<T, Allocator>&, Predicate)", "eraseIf"),
    ("namespace pmr { using deque = std::deque<T, polymorphic_allocator<T>> }", "pmrDeque")]

/-- [deque.syn]: the synopsis lists the seven declarations of the header. -/
theorem synopsis_length : synopsis.length = 7 := rfl

end CppStd.Containers.Part03.Deque
