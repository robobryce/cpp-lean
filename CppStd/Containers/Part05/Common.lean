import CppStd.Core

/-!
# Shared vocabulary of unit containers-05 ([list], [vector], [vector.bool], [inplace_vector])

Everything in this unit models a container by its *abstract state* (the
sequence of element values, plus capacity where the draft speaks of one) and
specifies each member by a `CppStd.Containers.Part05.MemberSpec`: preconditions,
effects as a relation on abstract states, the return value, the exceptions
and the complexity. Where the draft fixes an algorithm, the effect is given
by an executable function on the state and the spec's relation is proved to
be that function's graph.
-/

namespace CppStd.Containers.Part05

/-! ## Sizes, allocators and ranges -/

/-- `size_type` (Table [container.requirements]; implementation-defined).
Modelled as `Nat`. -/
abbrev SizeType := Nat

/-- `difference_type` (Table [container.requirements]; implementation-defined).
Modelled as `Int`. -/
abbrev DiffType := Int

/-- The traits of an allocator that this clause consults
([allocator.traits]): three `Bool` type-properties. -/
structure AllocatorTraits where
  /-- `allocator_traits<A>::is_always_equal::value`. -/
  is_always_equal : Bool := false
  /-- `allocator_traits<A>::propagate_on_container_move_assignment::value`. -/
  propagate_on_container_move_assignment : Bool := false
  /-- `allocator_traits<A>::propagate_on_container_swap::value`. -/
  propagate_on_container_swap : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `noexcept(allocator_traits<Allocator>::is_always_equal::value)`:
the exception specification of `list`'s move assignment and `swap`
([list.overview]). -/
def AllocatorTraits.noexceptIfAlwaysEqual (t : AllocatorTraits) : Bool := t.is_always_equal

/-- `noexcept(propagate_on_container_move_assignment || is_always_equal)`:
the exception specification of `vector`'s move assignment ([vector.overview]). -/
def AllocatorTraits.noexceptMoveAssignVector (t : AllocatorTraits) : Bool :=
  t.propagate_on_container_move_assignment || t.is_always_equal

/-- `noexcept(propagate_on_container_swap || is_always_equal)`: the exception
specification of `vector`'s `swap` ([vector.capacity]). -/
def AllocatorTraits.noexceptSwapVector (t : AllocatorTraits) : Bool :=
  t.propagate_on_container_swap || t.is_always_equal

/-- An allocator `A`: allocators compare equal ([allocator.requirements]).
Modelled by decididable equality. -/
class Allocator (A : Type) where
  /-- `x == y` for allocators. -/
  equal : A → A → Bool
  /-- Equality is an equivalence relation. -/
  eq_refl : ∀ a, equal a a = true
  eq_symm : ∀ a b, equal a b = equal b a
  eq_trans : ∀ a b c, equal a b = true → equal b c = true → equal a c = true

instance [DecidableEq A] : Allocator A where
  equal a b := decide (a = b)
  eq_refl a := by simp
  eq_symm a b := by
    by_cases h : a = b
    · subst h; rfl
    · have hb : ¬ b = a := fun hb => h hb.symm
      simp [h, hb]
  eq_trans a b c hab hbc := by
    simp only [decide_eq_true_eq] at hab hbc
    simp only [decide_eq_true_eq]
    exact hab.trans hbc

/-! ## Exceptions -/

/-- The exceptions the members of this clause can throw, by source. -/
inductive Exception where
  /-- `std::length_error`. -/
  | lengthError
  /-- `std::bad_alloc`. -/
  | badAlloc
  /-- Thrown by `Allocator::allocate`. -/
  | allocate
  /-- Thrown by the copy constructor of `T`. -/
  | copyCtor
  /-- Thrown by the move constructor of `T`. -/
  | moveCtor
  /-- Thrown by the default constructor of `T`. -/
  | defaultCtor
  /-- Thrown by the copy assignment operator of `T`. -/
  | assign
  /-- Thrown by the move assignment operator of `T`. -/
  | moveAssign
  /-- Thrown by a comparison (`operator==`, `Compare`). -/
  | compare
  /-- Thrown by a `Predicate` / `BinaryPredicate`. -/
  | predicate
  /-- Thrown by an `InputIterator` operation. -/
  | iteratorOp
  /-- Any other exception. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- "Thrown by the initialization (construction or assignment) of an element". -/
def Exception.elementInit : List Exception :=
  [.copyCtor, .moveCtor, .defaultCtor, .assign, .moveAssign]

/-- A `\exspec` clause: which exceptions a member may throw. -/
inductive Throws where
  /-- "Throws: Nothing". -/
  | none
  /-- "Throws nothing unless an exception is thrown by" the listed sources. -/
  | only (sources : List Exception)
  /-- Unconditional: may throw anything. -/
  | any
  deriving Repr, DecidableEq, Inhabited

/-- The exceptions a `\exspec` clause permits. -/
def Throws.permits : Throws → Exception → Prop
  | .none, _ => False
  | .only sources, e => e ∈ sources
  | .any, _ => True

/-- A `\exspec` clause that also admits `bad_alloc`. -/
def Throws.withBadAlloc : Throws → Throws
  | .none => .only [.badAlloc]
  | .only s => .only (.badAlloc :: s)
  | .any => .any

theorem Throws.permits_withBadAlloc (t : Throws) (e : Exception) :
    t.withBadAlloc.permits e ↔ e = Exception.badAlloc ∨ t.permits e := by
  cases t with
  | none => simp [permits, withBadAlloc]
  | only s => simp [permits, withBadAlloc, eq_comm (a := e)]
  | any => simp [permits, withBadAlloc]

/-! ## Cost and complexity -/

/-- What the complexity clauses of this clause count. -/
structure Cost where
  /-- Calls to a constructor (default, copy or move) of `T`. -/
  ctors : Nat := 0
  /-- Calls to the destructor of `T`. -/
  dtors : Nat := 0
  /-- Calls to an assignment operator (copy or move) of `T`. -/
  assigns : Nat := 0
  /-- Applications of a comparison. -/
  comps : Nat := 0
  /-- Applications of a predicate. -/
  preds : Nat := 0
  /-- Reallocations. -/
  reallocs : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- No cost counted. -/
def Cost.zero : Cost := ⟨0, 0, 0, 0, 0, 0⟩

/-- The quantities complexity clauses refer to. -/
inductive Quantity where
  /-- `size()`. -/
  | size
  /-- The number of elements inserted / constructed (`n`). -/
  | inserted
  /-- `distance(first, last)` or `ranges::distance(rg)`. -/
  | distance
  /-- The distance from the insertion point to the end of the vector. -/
  | distanceToEnd
  /-- The number of elements of the resulting vector. -/
  | resultingSize
  deriving Repr, DecidableEq, Inhabited

/-- A `\complexity` clause. -/
inductive Complexity where
  /-- "Constant" / "constant time". -/
  | constant
  /-- "Linear in" a quantity. -/
  | linear (q : Quantity)
  /-- "Approximately N log N" in a quantity. -/
  | nLogN (q : Quantity)
  /-- "If reallocation happens, `c₁`; otherwise `c₂`". -/
  | ifReallocation (c₁ c₂ : Complexity)
  /-- "Constant time if `addressof(x) == this`; otherwise linear time". -/
  | constantIfSelfOtherwiseLinear
  /-- "Linear in the number of elements inserted plus the distance to the end
  of the vector". -/
  | linearInsertedPlusDistanceToEnd
  deriving Repr, DecidableEq, Inhabited

/-! ## Specification of a member function -/

/-- The state after an exception, as far as the draft constrains it. -/
inductive ExceptionOutcome (S : Type) where
  /-- "If an exception is thrown, there are no effects": the state is
  unchanged. -/
  | noEffects : ExceptionOutcome S
  /-- "The effects are unspecified": any state. -/
  | unspecified : ExceptionOutcome S
  /-- The post-state satisfies the given predicate. -/
  | constrained (P : S → Prop) : ExceptionOutcome S
  deriving Inhabited

/-- The relation on states an outcome denotes. -/
def ExceptionOutcome.holds {S : Type} : ExceptionOutcome S → S → S → Prop
  | .noEffects, s, s' => s' = s
  | .unspecified, _, _ => True
  | .constrained P, _, s' => P s'

/-- The specification of one member function: a relation between the
pre-state `s`, the arguments `a`, the post-state and the result, with the
exception and complexity clauses. -/
structure MemberSpec (S Args R : Type) where
  /-- `\expects`: preconditions on the pre-state and arguments. A call that
  violates them has undefined behavior ([res.on.required]). -/
  pre : S → Args → Prop
  /-- `\effects` / `\postconditions`: the post-state. -/
  effects : S → Args → S → Prop
  /-- `\returns`: the result, given pre-state, arguments and post-state. -/
  returns : S → Args → S → R → Prop
  /-- `\exspec`. -/
  exspec : Throws
  /-- The state after an exception `e`: the outcome for `e`. -/
  onException : Exception → ExceptionOutcome S
  /-- `\complexity`. -/
  complexity : Complexity
  /-- The exact counts the draft states ("exactly one call to a constructor",
  "exactly size() applications of the predicate"), as a function of the
  pre-state and arguments; `default` where the draft states none. -/
  cost : S → Args → Cost := fun _ _ => Cost.zero

namespace MemberSpec

/-- The graph of a total state function `f` on state and arguments, with
result function `r`. -/
def ofMap (f : S → Args → S) (r : S → Args → S → R) (exspec : Throws := .none)
    (c : Complexity := .constant) (cost : S → Args → Cost := fun _ _ => Cost.zero) :
    MemberSpec S Args R where
  pre := fun _ _ => True
  effects s a s' := s' = f s a
  returns s a s' r' := r' = r s a s'
  exspec := exspec
  onException := fun _ => .noEffects
  complexity := c
  cost := cost

/-- A spec given by a map is deterministic: the post-state and the result
are unique. -/
theorem ofMap_unique (f : S → Args → S) (r : S → Args → S → R) (s : S) (a : Args)
    (s₁ s₂ : S) (r₁ r₂ : R) (h₁ : (ofMap f r).effects s a s₁) (h₂ : (ofMap f r).effects s a s₂)
    (hr₁ : (ofMap f r).returns s a s₁ r₁) (hr₂ : (ofMap f r).returns s a s₂ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  simp only [ofMap, MemberSpec.effects, MemberSpec.returns] at h₁ h₂ hr₁ hr₂
  subst h₂
  subst h₁
  exact ⟨rfl, hr₁.trans hr₂.symm⟩

/-- The graph of a total state function: effects and trivial result. -/
def ofFunction (S : Type) (f : S → S) (exspec : Throws := .none)
    (c : Complexity := .constant) : MemberSpec S Unit Unit where
  cost := fun _ _ => Cost.zero
  pre := fun _ _ => True
  effects s _ s' := s' = f s
  returns _ _ _ r := r = ()
  exspec := exspec
  onException := fun _ => .noEffects
  complexity := c

end MemberSpec

/-- The specification of a constructor: no pre-state; the value of the
constructed object, the exceptions and the complexity. -/
structure CtorSpec (Args S : Type) where
  /-- `\expects`. -/
  pre : Args → Prop
  /-- `\effects`: the constructed object. -/
  result : Args → S → Prop
  /-- `\throws`. -/
  exspec : Throws
  /-- `\complexity`. -/
  complexity : Complexity
  /-- Exact counts stated by the draft. -/
  cost : Args → Cost := fun _ => Cost.zero

/-! ## Insertion concepts -/

/-- Cpp17DefaultInsertable into a container ([container.requirements]):
an element can be constructed with no arguments; the inserted value is
`default`. -/
class DefaultInsertable (α : Type) where
  /-- The value produced by default-insertion. -/
  default : α

/-- Cpp17CopyInsertable: an element can be copy-constructed from a `const T&`.
The inserted value is `copy x`. -/
class CopyInsertable (α : Type) where
  /-- Copy construction. -/
  copy : α → α

/-- Cpp17MoveInsertable: an element can be move-constructed from `T&&`.
The inserted value is `move x`. -/
class MoveInsertable (α : Type) where
  /-- Move construction. -/
  move : α → α

/-- Cpp17EmplaceConstructible from arguments `Arg`: direct-non-list
initialization with the argument pack. -/
class EmplaceConstructible (α : Type) (Arg : Type) where
  /-- Construction from the argument pack. -/
  emplace : Arg → α

/-- `ranges::range_value_t<R>` / `iter-value-t` of a modelled range: a range
(`container-compatible-range<T>`, or a pair of `InputIterator`s) is modelled
as the list of its values. -/
abbrev Range (α : Type) := List α

/-- `distance(first, last)` / `ranges::distance(rg)` of a modelled range. -/
def Range.distance (r : Range α) : DiffType := r.length

/-- A strict weak order `Compare` as used by `merge` and `sort`: `lt a b` is
`comp(a, b)`. -/
structure StrictWeakOrder (α : Type) where
  /-- `comp(a, b)`. -/
  lt : α → α → Bool
  /-- Irreflexive. -/
  irrefl : ∀ a, lt a a = false
  /-- Asymmetric. -/
  asymm : ∀ a b, lt a b = true → lt b a = false
  /-- Transitive. -/
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  /-- Transitivity of equivalence (incomparability is transitive). -/
  trans_equiv : ∀ a b c, lt a b = false → lt b a = false → lt b c = false →
      lt c b = false → lt a c = false

/-- `operator<` on `Nat`, for examples and checks. -/
def natLT : StrictWeakOrder Nat where
  lt a b := decide (a < b)
  irrefl a := by
    by_cases h : a < a
    · exact absurd h (Nat.not_lt_of_le (Nat.le_refl a))
    · simp [h]
  asymm a b := by
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  trans a b c := by
    simp only [decide_eq_true_eq]
    omega
  trans_equiv a b c := by
    simp only [decide_eq_false_iff_not]
    omega

/-- Three-way comparison result of `operator<=>` ([expr.spaceship]). -/
inductive ThreeWay where
  | lt | eq | gt
  deriving Repr, DecidableEq, Inhabited

/-- `synth-three-way` ([expos]): `operator<=>` if available, otherwise
`operator==` and `operator<`. -/
structure CompareOps (α : Type) where
  /-- `operator==`. -/
  eq : α → α → Bool
  /-- `operator<`. -/
  lt : α → α → Bool

/-- `synth-three-way(a, b)`: equality first, then less / greater, otherwise
unordered (`none`). Here the unordered case is impossible because `eq` is
total, so the result is a `ThreeWay`. -/
def CompareOps.synthThreeWay (ops : CompareOps α) (a b : α) : ThreeWay :=
  if ops.eq a b then .eq
  else if ops.lt a b then .lt
  else if ops.lt b a then .gt
  else .eq

/-- A `CompareOps` whose `eq` and `lt` are consistent: `lt` is a strict weak
order and `eq` is exactly non-comparability. -/
structure CompareOps.Lawful (ops : CompareOps α) : Prop where
  eq_iff : ∀ a b, ops.eq a b = true ↔ (ops.lt a b = false ∧ ops.lt b a = false)
  irrefl : ∀ a, ops.lt a a = false
  trans : ∀ a b c, ops.lt a b = true → ops.lt b c = true → ops.lt a c = true

/-- Lexicographic `lexicographical_compare_three_way` over modelled ranges. -/
def lexiThreeWay (ops : CompareOps α) : List α → List α → ThreeWay
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs =>
      match ops.synthThreeWay a b with
      | .eq => lexiThreeWay ops as bs
      | r => r

/-- Round trip: lexicographic comparison is `.eq` exactly when the ranges have
the same length and compare equal elementwise under a lawful `CompareOps`. -/
theorem lexiThreeWay_eq_iff (ops : CompareOps α) (h : ops.Lawful) (xs ys : List α) :
    lexiThreeWay ops xs ys = .eq ↔ xs.length = ys.length ∧
      ∀ p ∈ xs.zip ys, ops.eq p.1 p.2 = true := by
  obtain ⟨heq_iff, _, _⟩ := h
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lexiThreeWay]
  | cons a as ih =>
    cases ys with
    | nil => simp [lexiThreeWay]
    | cons b bs =>
      simp only [lexiThreeWay, CompareOps.synthThreeWay]
      constructor
      · intro heq
        split at heq
        · next h =>
          have hab : ops.eq a b = true := by
            split at h
            · assumption
            · split at h
              · simp_all
              · split at h
                · simp_all
                · exact (heq_iff a b).2 ⟨by simp only [← Bool.not_eq_true]; assumption,
                    by simp only [← Bool.not_eq_true]; assumption⟩
          refine ⟨by simp [((ih bs).1 heq)], fun p hp => ?_⟩
          rcases p with ⟨x, y⟩
          simp only [List.zip, List.zipWith, List.mem_cons] at hp
          rcases hp with h | hp
          · rw [Prod.ext_iff] at h
            rw [h.1, h.2]
            exact hab
          · exact ((ih bs).1 heq).2 _ hp
        · split at heq
          · simp_all
          · split at heq <;> simp_all
      · rintro ⟨hl, hf⟩
        have hab : ops.eq a b = true := hf (a, b) (by simp [List.zip, List.zipWith])
        rw [hab]
        simp only [ite_true]
        rw [ih bs]
        refine ⟨by simp at hl; omega, fun p hp => hf _ ?_⟩
        simp only [List.zip, List.zipWith, List.mem_cons]
        exact Or.inr hp

end CppStd.Containers.Part05
