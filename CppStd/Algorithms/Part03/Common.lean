import CppStd.Core

/-!
# Shared vocabulary for [algorithms.results] and [alg.nonmodifying]

The algorithms of this unit operate on ranges `[first, last)` of iterators.
They are modelled by the sequence of elements the iterators of the range
denote: a `List α`. A position in a range of length `n` is a natural number
`i ≤ n`; the position `n` is `last`. The draft's iterator concepts
(`input_iterator`, `forward_iterator`, `sized_sentinel_for`, ...) and range
concepts are owned by [iterator.concepts] and [range.req]; here they enter
only through the overload signatures (`Overload`) and through the complexity
clauses that distinguish sized from unsized ranges.
-/

namespace CppStd.Algorithms.Part03

/-! ## Specification elements ([structure.specifications]) -/

/-- A Mandates clause ([structure.specifications]/3): a requirement on the
template arguments whose violation makes the program ill-formed. -/
structure Mandate where
  holds : Prop
  onViolation : Conformance := Conformance.illFormed

/-- A Preconditions clause ([structure.specifications]/3): a condition the
function assumes; violation results in undefined behavior. -/
structure Precondition where
  holds : Prop
  onViolation : BehaviorClass := BehaviorClass.undefined

/-! ## Iterator categories and overload signatures -/

/-- The iterator concepts named in the synopses of this unit
([iterator.concepts.input.iter], [iterator.concepts.forward.iter],
[iterator.concepts.bidirectional.iter], [iterator.concepts.random.access.iter]). -/
inductive IteratorCategory where
  | input | forward | bidirectional | randomAccess
  deriving Repr, DecidableEq, Inhabited

namespace IteratorCategory

def rank : IteratorCategory → Nat
  | input => 0 | forward => 1 | bidirectional => 2 | randomAccess => 3

/-- `a` refines `b`: every `a` iterator is also a `b` iterator. -/
def atLeast (a b : IteratorCategory) : Bool := b.rank ≤ a.rank

theorem atLeast_refl (a : IteratorCategory) : a.atLeast a = true := by
  simp [atLeast, rank]

theorem atLeast_trans {a b c : IteratorCategory} (h₁ : a.atLeast b = true)
    (h₂ : b.atLeast c = true) : a.atLeast c = true := by
  simp [atLeast] at h₁ h₂ ⊢; omega

/-- Every category is an input iterator category. -/
theorem atLeast_input (a : IteratorCategory) : a.atLeast .input = true := by
  cases a <;> simp [atLeast, rank]

end IteratorCategory

/-- Namespace of an algorithm overload. -/
inductive NS where
  | std | ranges
  deriving Repr, DecidableEq, Inhabited

/-- One `itemdecl` overload of an algorithm, reduced to the parts its
specification refers to. -/
structure Overload where
  /-- The algorithm's function name. -/
  name : String
  ns : NS
  /-- The overload has a leading `ExecutionPolicy&& exec` parameter. -/
  parallel : Bool
  /-- The overload is declared `constexpr`. -/
  constexpr : Bool
  /-- Iterator category required of the first iterator parameter (`I`,
  `I1`, `InputIterator`, ...). -/
  category : IteratorCategory
  /-- The overload takes a range `R&& r` instead of an iterator/sentinel
  pair. -/
  byRange : Bool
  /-- The overload takes a second range given by `first2` only (`last2` is
  taken to be `first2 + (last1 - first1)`). -/
  first2Only : Bool
  /-- The overload takes a predicate parameter `pred`. -/
  hasPred : Bool
  /-- The overload takes a projection parameter `proj` (or `proj1`). -/
  hasProj : Bool
  deriving Repr, DecidableEq, Inhabited

namespace Overload

/-- Structural facts that hold for every overload of this unit: parallel
overloads are not `constexpr` and all others are; parallel overloads require
forward (std) or random-access (ranges) iterators; only `ranges` overloads
take a whole range; a `first2`-only overload belongs to `std`. -/
def WellFormed (o : Overload) : Prop :=
  o.constexpr = !o.parallel ∧
  (o.parallel = true → o.category = .forward ∨ o.category = .randomAccess) ∧
  (o.byRange = true → o.ns = .ranges) ∧
  (o.first2Only = true → o.ns = .std)

/-- A list of overloads is well-formed if each is. -/
def WellFormedAll (os : List Overload) : Prop := ∀ o ∈ os, o.WellFormed

/-- An overload in namespace `std`. -/
def isStd (o : Overload) : Bool := o.ns == .std

/-- A parallel (execution-policy) overload. -/
def isParallel (o : Overload) : Bool := o.parallel

/-- A parallel overload is never declared `constexpr`; a sequential one
always is. -/
theorem constexpr_iff (o : Overload) (h : o.WellFormed) : o.constexpr = !o.parallel := h.1

theorem parallel_category (o : Overload) (h : o.WellFormed) : o.parallel = true →
    o.category = .forward ∨ o.category = .randomAccess := h.2.1

end Overload

/-! ## The expression `E` of the "Let E be" paragraphs -/

/-- Predicate expression of a one-range algorithm with a unary predicate
([alg.all.of]/1, [alg.any.of]/1, [alg.none.of]/1, [alg.count]/1, [alg.find]/1). -/
inductive Unary (α : Type) (β : Type) where
  /-- `pred(*i)`, `pred(*i) != false`, `bool(!pred(*i))`: overloads with a
  predicate and no projection. -/
  | direct (neg : Bool) (pred : α → Bool) : Unary α β
  /-- `invoke(pred, invoke(proj, *i))` (optionally negated): overloads
  with predicate and projection. -/
  | projected (neg : Bool) (proj : α → β) (pred : β → Bool) : Unary α β
  /-- `*i == value`: overloads with a value and no predicate. -/
  | equals (x : α) [DecidableEq α] : Unary α β
  /-- `bool(invoke(proj, *i) == value)`: overloads with a value and a
  projection. -/
  | projectedEquals (proj : α → β) (value : β) [DecidableEq β] : Unary α β

/-- The value of the expression for the element `*i`. -/
def Unary.apply : Unary α β → α → Bool
  | direct neg p => fun x => if neg then !p x else p x
  | projected neg pr p => fun x => if neg then !p (pr x) else p (pr x)
  | equals x => fun y => y == x
  | projectedEquals pr v => fun y => pr y == v

theorem Unary.apply_direct (neg : Bool) (p : α → Bool) (x : α) :
    (direct (β := β) neg p).apply x = if neg then !p x else p x := rfl

/-- [alg.all.of]/1, [alg.any.of]/1, [alg.none.of]/1: `E` is `pred(*i)` for the
overloads in namespace `std` and `invoke(pred, invoke(proj, *i))` for the
overloads in namespace `ranges`. -/
def Unary.ofOverload (o : Overload) (pred : α → Bool) (proj : α → α) : Unary α α :=
  if o.hasProj then .projected false proj pred else .direct false pred

theorem Unary.ofOverload_std (o : Overload) (h : o.hasProj = false) (pred : α → Bool) (proj : α → α) :
    (Unary.ofOverload o pred proj).apply = pred := by simp [ofOverload, h, Unary.apply]

theorem Unary.ofOverload_ranges (o : Overload) (h : o.hasProj = true) (pred : α → Bool) (proj : α → α) :
    (Unary.ofOverload o pred proj).apply = fun x => pred (proj x) := by simp [ofOverload, h, Unary.apply]

theorem Unary.apply_projected (neg : Bool) (pr : α → β) (p : β → Bool) (x : α) :
    (projected neg pr p).apply x = if neg then !p (pr x) else p (pr x) := rfl

/-- Binary comparison expression of the two-range algorithms ([alg.find.end]/1,
[alg.find.first.of]/1, [alg.adjacent.find]/1, [alg.mismatch]/2, [alg.equal]/1,
[alg.search]/1). -/
inductive Compare (α : Type) (β : Type) where
  /-- `pred(*i, *j) != false`: overloads with a predicate and no projection. -/
  | pred (p : α → β → Bool) : Compare α β
  /-- `bool(invoke(pred, invoke(proj1, *i), invoke(proj2, *j)))`: overloads
  with predicate and projections. -/
  | projected {γ : Type} (pr1 : α → γ) (pr2 : β → γ) (p : γ → γ → Bool) : Compare α β
  /-- `*i == *j` (so `β` is the same type as `α`): overloads with no predicate. -/
  | equal [DecidableEq α] (unify : β = α) : Compare α β

/-- The value of the comparison for elements `*i`, `*j`. -/
def Compare.apply : Compare α β → α → β → Bool
  | pred p => p
  | projected pr1 pr2 p => fun x y => p (pr1 x) (pr2 y)
  | equal h => fun x y => x == (h ▸ y : α)

/-- Which predicate-carrying overload of `find`, `count` or `find_last` is
meant; fixes the form of `E` ([alg.find]/1, [alg.count]/1). -/
inductive FindKind where
  /-- `find` / `count` with a value: `*i == value`. -/
  | byValue
  /-- `find_if` / `count_if`: `pred(*i) != false`. -/
  | byPred
  /-- `find_if_not`: `pred(*i) == false`. -/
  | byPredNot

/-- [alg.find]/1, first three bullets (and [alg.count]/1, first two): the
expression `E` for a `std` overload. -/
def FindKind.E (k : FindKind) (pred : α → Bool) (value : α) [DecidableEq α] (x : α) : Bool :=
  match k with
  | .byValue => x == value
  | .byPred => pred x
  | .byPredNot => !pred x

/-- [alg.find]/1, last three bullets: the expression `E` for a `ranges`
overload with predicate and projection. -/
def FindKind.EProjected (k : FindKind) (pred : α → Bool) (proj : α → α) (value : α) [DecidableEq α]
    (x : α) : Bool :=
  match k with
  | .byValue => proj x == value
  | .byPred => pred (proj x)
  | .byPredNot => !pred (proj x)

theorem FindKind.EProjected_id (k : FindKind) (pred : α → Bool) (value : α) [DecidableEq α] (x : α) :
    k.EProjected pred id value x = k.E pred value x := by
  cases k <;> rfl

/-- [alg.find.end]/1, [alg.find.first.of]/1, [alg.adjacent.find]/1,
[alg.mismatch]/2, [alg.equal]/1: the comparison for overloads with no `pred`
(`==`), with `pred` but no `proj1`, and with both. -/
def Compare.ofOverload (o : Overload) [DecidableEq α] (pred : α → α → Bool) (proj1 proj2 : α → α) :
    Compare α α :=
  if o.hasProj then .projected proj1 proj2 pred else if o.hasPred then .pred pred else .equal rfl

theorem Compare.ofOverload_apply [DecidableEq α] (o : Overload) (pred : α → α → Bool) (proj1 proj2 : α → α) (x y : α) :
    (Compare.ofOverload o pred proj1 proj2).apply x y =
      if o.hasProj then pred (proj1 x) (proj2 y) else if o.hasPred then pred x y else x == y := by
  simp only [ofOverload, Compare.apply]
  split
  · rfl
  · split <;> rfl

/-! ## Positions -/

/-- `E(*i)` for the iterator at position `k` of the range `xs`; positions
`≥ xs.length` (including `last`) have no element and give `false`. -/
def At (E : α → Bool) (xs : List α) (k : Nat) : Bool := (xs[k]?).any E

/-- `pred(*i, *j)` for iterators at the same position `k` of two ranges. -/
def At2 (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat) : Bool :=
  match xs[k]?, ys[k]? with
  | some x, some y => c x y
  | _, _ => false

theorem At_lt (E : α → Bool) (xs : List α) (k : Nat) (h : k < xs.length) : At E xs k = E xs[k] := by
  simp [At, List.getElem?_eq_getElem h]

theorem At2_lt (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat)
    (hx : k < xs.length) (hy : k < ys.length) : At2 c xs ys k = c xs[k] ys[k] := by
  simp [At2, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]

theorem At_zero (E : α → Bool) (x : α) (xs : List α) : At E (x :: xs) 0 = E x := rfl

theorem At_succ (E : α → Bool) (x : α) (xs : List α) (k : Nat) : At E (x :: xs) (k + 1) = At E xs k := rfl

theorem At2_zero (c : α → β → Bool) (x : α) (y : β) (xs : List α) (ys : List β) :
    At2 c (x :: xs) (y :: ys) 0 = c x y := rfl

theorem At2_succ (c : α → β → Bool) (x : α) (y : β) (xs : List α) (ys : List β) (k : Nat) :
    At2 c (x :: xs) (y :: ys) (k + 1) = At2 c xs ys k := rfl

theorem At2_cons_nil (c : α → β → Bool) (x : α) (xs : List α) (k : Nat) : At2 c (x :: xs) [] k = false := by
  cases k <;> simp [At2]

theorem At_ge (E : α → Bool) (xs : List α) (k : Nat) (h : ¬ k < xs.length) : At E xs k = false := by
  simp [At, List.getElem?_eq_none (by simpa using h)]

theorem At2_ge (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat)
    (h : ¬ k < xs.length) : At2 c xs ys k = false := by
  simp [At2, List.getElem?_eq_none (by simpa using h)]

/-! ## Parameters owned by other subclauses -/

/-- Implicit conversions of a type to another, owned by [conv.integral] and
[class.conv]. -/
structure Conversions where
  /-- `ConvertibleTo<From, To>` ([concept.convertible]) or an implicit
  conversion sequence from `From` to `To`. -/
  convertibleTo : QualType → QualType → Prop

/-- [alg.foreach]/2, [alg.foreach]/7, [alg.search]/8 (Mandates): "The type
`Size` is convertible to an integral type". -/
def SizeIntegral (C : Conversions) (size : QualType) : Mandate where
  holds := ∃ f : Fundamental, f.isIntegral = true ∧ C.convertibleTo size (.unqual (.fundamental f))
  onViolation := .illFormed

/-- The C++17 library requirements `Cpp17MoveConstructible`
([cpp17.moveconstructible]) and `Cpp17CopyConstructible`
([cpp17.copyconstructible]), as properties of the model's function-object
type. -/
structure Constructibility where
  moveConstructible : Type → Prop
  copyConstructible : Type → Prop
  /-- Copy construction is also a move construction ([cpp17.copyconstructible]
  implies [cpp17.moveconstructible]). -/
  copy_is_move (α : Type) : copyConstructible α → moveConstructible α

end CppStd.Algorithms.Part03
