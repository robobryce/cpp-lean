import CppStd.Ranges.Part01.AccessNotes

/-!
# Notes and examples of [range.req.general], [range.range] and [range.view]

* [range.req.general]/2–3: the overview of the range concepts as a table, with
  the facts that make each row accurate.
* [range.range]/7 (example): every specialization of `subrange` models
  `borrowed_range`.
* [range.view]/3 (note): a moved-from object has 𝒪(1) destruction, derived from
  the semantic requirements with the state of moved-from objects made explicit;
  and the remaining examples of [range.view]/4.
-/

namespace CppStd.Ranges.Part01

variable (env : Env)

/-! ## [range.req.general]/2–3: the overview of the requirements -/

/-- [range.req.general]/2–3: the requirement that the overview attributes to
each concept it names. -/
inductive OverviewKind where
  /-- "The `range` concept requires that `ranges::begin` and `ranges::end`
  return an iterator and a sentinel, respectively." -/
  | beginAndEnd
  /-- "`sized_range` refines `range` with the requirement that `ranges::size`
  be amortized 𝒪(1)." -/
  | sizeAmortizedConstant
  /-- "The `view` concept specifies requirements on a `range` type to provide
  operations with predictable complexity." -/
  | predictableComplexity
  /-- "`ranges::begin` returns a type that models the named iterator concept
  ("Random access ranges are ranges for which `ranges::begin` returns a type
  that models `random_access_iterator`. (Contiguous, bidirectional, forward,
  input, and output ranges are defined similarly.)"). The second component is
  the element type `T` of `output_iterator<I, T>`. -/
  | iteratorConcept (concept : String) (element : Option QualType)
  /-- "Common ranges are ranges for which `ranges::begin` and `ranges::end`
  return objects of the same type." -/
  | sameType
  /-- "Viewable ranges can be converted to views." -/
  | convertibleToView
  deriving DecidableEq

/-- [range.req.general]/2–3: the prose overview of [range.req] as data: each
concept the two paragraphs name, the paragraph naming it, and the requirement
attributed to it. -/
def rangeReqOverview : List (String × Nat × OverviewKind) :=
  [("range", 2, .beginAndEnd), ("sized_range", 2, .sizeAmortizedConstant),
   ("view", 2, .predictableComplexity), ("common_range", 3, .sameType),
   ("random_access_range", 3, .iteratorConcept "random_access_iterator" none),
   ("contiguous_range", 3, .iteratorConcept "contiguous_iterator" none),
   ("bidirectional_range", 3, .iteratorConcept "bidirectional_iterator" none),
   ("forward_range", 3, .iteratorConcept "forward_iterator" none),
   ("input_range", 3, .iteratorConcept "input_iterator" none),
   ("output_range", 3, .iteratorConcept "output_iterator" (some (.mk {} (.fundamental .int)))),
   ("viewable_range", 3, .convertibleToView)]

#guard rangeReqOverview.length = 11
#guard (rangeReqOverview.map (·.1)).eraseDups.length = 11
#guard (rangeReqOverview.filter (·.2.1 = 2)).map (·.1) = ["range", "sized_range", "view"]
#guard (rangeReqOverview.filter (·.2.2 = .sameType)).map (·.1) = ["common_range"]
#guard (rangeReqOverview.filter (fun r => match r.2.2 with
    | .iteratorConcept "random_access_iterator" _ => true | _ => false)).map (·.1) =
  ["random_access_range"]

/-- [range.req.general]/2: "`range` requires that `ranges::begin` and
`ranges::end` return an iterator and a sentinel" — a range is exactly a type
for which both are valid on its lvalue. -/
theorem overview_range (T : QualType) :
    range env T = true ↔
      ((begin env (lvalueOf T)).isValid = true ∧ (end_ env (lvalueOf T)).isValid = true) :=
  range_iff env T

/-- [range.req.general]/2: "`sized_range` refines `range` with the requirement
that `ranges::size` be amortized 𝒪(1)": a behaviour modelling `sized_range`
has an amortized constant time `ranges::size(t)`. -/
theorem overview_sized (q : QueryBehavior) (dist : Nat) (forward : Bool)
    (h : q.modelsSized dist forward) : q.amortizedConstant = true := h.1.1

/-- [range.req.general]/2: "`view` specifies requirements on a `range` type to
provide operations with predictable complexity": move construction is
𝒪(1), move assignment is no more complex than destruction followed by move
construction, and copy construction is 𝒪(1) when `T` is copy constructible. -/
theorem overview_view (c : ViewCosts) (T : QualType) (h : c.models env T) :
    isConstantTime c.moveConstruct ∧
    noMoreComplex c.moveAssign (fun m => c.destroy m + c.moveConstruct m) ∧
    (env.copyConstructible T = true → isConstantTime c.copyConstruct) :=
  ⟨h.1, h.2.1, fun hcc => h.2.2.2.1.resolve_left (fun hf => by rw [hf] at hcc; exact Bool.noConfusion hcc)⟩

/-- The iterator concepts named by [range.req.general]/3. -/
def overviewIteratorConceptNames : List String :=
  ["input_iterator", "forward_iterator", "bidirectional_iterator", "random_access_iterator",
   "contiguous_iterator"]

#guard overviewIteratorConceptNames.length = 5
#guard overviewIteratorConceptNames.eraseDups.length = 5
#guard overviewIteratorConceptNames[0] = "input_iterator"
#guard overviewIteratorConceptNames[4] = "contiguous_iterator"

/-- [range.req.general]/3: the iterator concepts that the overview names, each
with the range refinement whose `iterator_t` models it and the concept itself. -/
def overviewIteratorConcepts : List (String × (QualType → Bool) × (CppType → Bool)) :=
  [("input_iterator", inputRange env, env.inputIterator),
   ("forward_iterator", forwardRange env, env.forwardIterator),
   ("bidirectional_iterator", bidirectionalRange env, env.bidirectionalIterator),
   ("random_access_iterator", randomAccessRange env, env.randomAccessIterator),
   ("contiguous_iterator", contiguousRange env, env.contiguousIterator)]


/-- [range.refinements]/1: every refinement whose `iterator_t` models an
iterator concept is a `range`. -/
theorem inputRange_range (T : QualType) (h : inputRange env T = true) : range env T = true := by
  simp only [inputRange, inputRangeObj, Bool.and_eq_true] at h
  exact h.1

/-- [range.req.general]/3: "Random access ranges are ranges for which
`ranges::begin` returns a type that models `random_access_iterator`", and
likewise for the input, forward, bidirectional and contiguous rows: each is a
`range` whose `iterator_t` models the named concept. -/
theorem overview_iteratorConcept (name : String) (c : QualType → Bool) (p : CppType → Bool)
    (T : QualType) (h : (name, c, p) ∈ overviewIteratorConcepts env) (hT : c T = true) :
    range env T = true ∧ iteratorModels env p T = true := by
  simp only [overviewIteratorConcepts, List.mem_cons] at h
  rcases h with h | h | h | h | h | h
  all_goals first
    | obtain ⟨rfl, rfl, rfl⟩ := h
    | cases h
  · rw [inputRange_eq env T] at hT
    simp only [Bool.and_eq_true] at hT
    exact hT
  · have ch := refinement_chain env T
    simp only [forwardRange, Bool.and_eq_true] at hT
    exact ⟨inputRange_range env T hT.1, hT.2⟩
  · have ch := refinement_chain env T
    simp only [bidirectionalRange, Bool.and_eq_true] at hT
    exact ⟨inputRange_range env T (ch.2.2.2.1 hT.1), hT.2⟩
  · have ch := refinement_chain env T
    simp only [randomAccessRange, Bool.and_eq_true] at hT
    exact ⟨inputRange_range env T (ch.2.2.2.1 (ch.2.2.1 hT.1)), hT.2⟩
  · have ch := refinement_chain env T
    simp only [contiguousRange, Bool.and_eq_true] at hT
    exact ⟨inputRange_range env T (ch.2.2.2.1 (ch.2.2.1 (ch.2.1 hT.1.1))), hT.1.2⟩

/-- [range.req.general]/3: the five rows of the overview table that attribute
an iterator concept to a range refinement name one of the concepts of
`overviewIteratorConceptNames`, and the one other row naming an iterator
concept (`output_range`, whose concept takes an element type) is the
`output_iterator` row. -/
theorem rangeReqOverview_iteratorConcepts :
    (rangeReqOverview.filter (fun r =>
      overviewIteratorConceptNames.any (fun n => r.2.2 = .iteratorConcept n none))).length = 5 ∧
    (rangeReqOverview.filter (fun r =>
      !overviewIteratorConceptNames.any (fun n => r.2.2 = .iteratorConcept n none) &&
        match r.2.2 with
        | OverviewKind.iteratorConcept _ _ => (true : Bool)
        | _ => false)).map (·.1) = ["output_range"] := by
  decide

/-! ## [range.range]/7 (example): every specialization of `subrange` models `borrowed_range` -/

/-- [range.subrange] (owned by another unit): an object of a specialization
`subrange<I, S, K>` stores an iterator `begin_` and a sentinel `end_` by value
and has no other state from which an obtained iterator could depend on the
object. -/
structure Subrange (I S : Type) where
  /-- `I begin_;` -/
  begin_ : I
  /-- `S end_;` -/
  end_ : S

/-- [range.subrange]/…: `S::begin()` yields the stored iterator, a copy that
does not refer to the object. -/
def Subrange.begin {I S : Type} (u : Subrange I S) : I := u.begin_

/-- [range.subrange]/…: `S::end()` yields the stored sentinel. -/
def Subrange.end {I S : Type} (u : Subrange I S) : S := u.end_

/-- A `subrange` is created from an iterator and a sentinel "borrowed" from
some other range ([range.subrange]/…: the constructors take `i` and `s`). -/
def Subrange.ofSource {I S : Type} (i : I) (s : S) : Subrange I S := ⟨i, s⟩

/-- The iterator a variable of subrange type hands out is exactly the one it
was created from: the source range's iterator. -/
theorem Subrange.begin_ofSource {I S : Type} (i : I) (s : S) :
    (Subrange.ofSource i s).begin = i := rfl

/-- Iterators obtained from a variable `u` of subrange type are the values
`ranges::begin(u)` yields. -/
def Subrange.obtainedFrom {I S : Type} (u : Subrange I S) (i : I) : Prop :=
  i = Subrange.begin u

/-- [range.range]/7, bullet 2: "S's iterators do not have validity tied to the
lifetime of an `S` object because they are 'borrowed' from some other range":
the validity of an iterator obtained from a variable `u` of subrange type,
once the lifetime of `u` has ended, is exactly its validity in the range it
was borrowed from (`validInSource`); it does not depend on `u`. -/
theorem Subrange.modelsBorrowed_iff {I S : Type} (validInSource : I → Prop)
    (u : Subrange I S) :
    modelsBorrowed (Subrange.obtainedFrom u) (fun i => validInSource i) ↔
      validInSource (Subrange.begin u) := by
  constructor
  · intro h
    exact h _ rfl
  · intro h i hi
    rw [hi]
    exact h

/-- [range.range]/7, bullet 1: the synopsis of `<ranges>` ([ranges.syn])
specializes `enable_borrowed_range<subrange<I, S, K>>` to `true` for every
`I`, `S`, `K`. -/
theorem subrange_enableBorrowedRange :
    List.lookup "subrange" borrowedSpecializations = some .always ∧
    BorrowedRule.value ((List.lookup "subrange" borrowedSpecializations).getD .inherits) [] =
      true := ⟨rfl, rfl⟩

/-- [range.range]/7: a type `S` that is a specialization of `subrange` (so that
`enable_borrowed_range<S>` is the synopsis's `true`) models `borrowed_range` as
soon as it satisfies `range`, and a function taking a variable of type `S` can
return an iterator obtained from it without danger of dangling. -/
theorem subrange_borrowedRange (S : QualType)
    (hsyn : env.enableBorrowedRange (removeCVRef S).ty =
      BorrowedRule.value ((List.lookup "subrange" borrowedSpecializations).getD .inherits) [])
    (hr : range env S = true) : borrowedRange env S = true := by
  obtain ⟨-, h1⟩ := subrange_enableBorrowedRange
  rw [h1] at hsyn
  simp [borrowedRange, hr, hsyn]

/-- [range.range]/7, bullets 1 and 2 together: the iterators of a `subrange`
variable are copies of the borrowed iterator and remain valid after the
variable's lifetime as long as the source range keeps them valid. -/
theorem subrange_no_dangling {I S : Type} (validInSource : I → Prop) (u : Subrange I S)
    (h : validInSource (Subrange.begin u)) (i : I) (hi : Subrange.obtainedFrom u i) :
    validInSource i :=
  (Subrange.modelsBorrowed_iff validInSource u).mpr h i hi

/-! ## [range.view]/3 (note): destruction of a moved-from object -/

/-- [range.view]/2 extended with the state the note of [range.view]/3 speaks
about: objects that have been moved from. -/
structure ViewCostsMovedFrom extends ViewCosts where
  /-- Cost of destroying a moved-from object, given the number `M` of elements
  of the object it was moved from. -/
  destroyMovedFrom : Nat → Nat
  /-- Moving from a moved-from object copies its state: each of the `N` objects
  moved from a moved-from object (of an object that contained `M` elements)
  costs at least as much to destroy as the moved-from object itself. This is
  what makes the `N` objects "made from an object that contained `M` elements"
  in [range.view]/2.3 witness the destruction cost of the moved-from
  object. -/
  movedFromStateCopied : ∀ N M, N * destroyMovedFrom M ≤ destroyCopies N M

/-- [range.view]/3 (note): "The constraints on copying and moving imply that a
moved-from object of type `T` has 𝒪(1) destruction." By [range.view]/2.3
the `N` objects made from an object that contained `M` elements have 𝒪(N+M)
destruction; the objects moved from the moved-from object each cost at least
`destroyMovedFrom M` to destroy, so `N · destroyMovedFrom M ≤ k·(N+M)+k` for
every `N`, and taking `N` large forces `destroyMovedFrom M ≤ k`. -/
theorem movedFrom_destruction_constant (c : ViewCostsMovedFrom) (T : QualType)
    (h : c.toViewCosts.models env T) :
    isConstantTime c.destroyMovedFrom := by
  obtain ⟨-, -, ⟨k, hk⟩, -, -⟩ := h
  refine ⟨k, fun M => ?_⟩
  by_cases hM : c.destroyMovedFrom M ≤ k
  · exact hM
  · exfalso
    have h1 : (k * (M + 1) + 1) * c.destroyMovedFrom M ≤ c.destroyCopies (k * (M + 1) + 1) M :=
      c.movedFromStateCopied _ M
    have h2 : (k * (M + 1) + 1) * (k + 1) ≤ (k * (M + 1) + 1) * c.destroyMovedFrom M :=
      Nat.mul_le_mul_left (k * (M + 1) + 1) (by show (k + 1 : Nat) ≤ c.destroyMovedFrom M; omega)
    have h3 : c.destroyCopies (k * (M + 1) + 1) M ≤ k * ((k * (M + 1) + 1) + M) + k := hk _ M
    generalize hN : k * (M + 1) + 1 = N at h1 h2 h3
    rw [Nat.mul_succ N k, Nat.mul_comm N k] at h2
    rw [Nat.mul_add k N M] at h3
    rw [Nat.mul_succ k M] at hN
    omega

/-- [range.view]/4 (example): "A `range` type that holds its elements by
`shared_ptr` and shares ownership with all its copies." Copying is a
reference-count increment, destroying an owner is a decrement, and the `M`
elements are destroyed once, when the last owner goes away, so `N` copies/moves
made from an object with `M` elements have `N + M` destruction. -/
def sharedOwnershipCosts : ViewCosts where
  moveConstruct := fun _ => 1
  moveAssign := fun _ => 1
  destroy := fun M => M + 1
  destroyCopies := fun N M => N + M
  copyConstruct := fun _ => 1
  copyAssign := fun _ => 1

/-- The shared-ownership view of [range.view]/4 meets the semantic
requirements of `view` for a copyable type. -/
example (T : QualType) (_hcc : env.copyConstructible T = true)
    (_hcp : env.copyable T = true) : sharedOwnershipCosts.models env T :=
  ⟨⟨1, fun _ => Nat.le_refl _⟩,
    ⟨1, fun m => by show (1 : Nat) ≤ 1 * ((m + 1) + 1) + 1; omega⟩,
    ⟨1, fun N M => by show N + M ≤ 1 * (N + M) + 1; omega⟩,
    .inr ⟨1, fun _ => Nat.le_refl _⟩,
    .inr ⟨1, fun m => by show (1 : Nat) ≤ 1 * ((m + 1) + 1) + 1; omega⟩⟩

/-- A moved-from shared-ownership view holds nothing: its destruction is a
single reference-count decrement, and copies of its (empty) state share that
cost. -/
def sharedOwnershipCostsMovedFrom : ViewCostsMovedFrom where
  toViewCosts := sharedOwnershipCosts
  destroyMovedFrom := fun _ => 1
  movedFromStateCopied := fun N M => by show N * 1 ≤ N + M; omega

/-- [range.view]/3 (note) for the shared-ownership view: a moved-from object
has 𝒪(1) destruction. -/
example : isConstantTime sharedOwnershipCostsMovedFrom.destroyMovedFrom :=
  ⟨1, fun _ => Nat.le_refl _⟩

/-- [range.view]/4 (example): "A `range` type that generates its elements on
demand" (a move-only generator). Moving transfers the generator, leaving a
moved-from object without one; destroying an object that still holds the
generator runs it to completion, `M` steps. -/
def generatorCosts : ViewCosts where
  moveConstruct := fun _ => 1
  moveAssign := fun _ => 1
  destroy := fun M => M + 1
  destroyCopies := fun N M => N + M
  copyConstruct := fun M => M
  copyAssign := fun M => M

/-- The generator view of [range.view]/4 meets the semantic requirements of
`view` as a move-only type. -/
example (T : QualType) (_hcc : env.copyConstructible T = false)
    (_hcp : env.copyable T = false) : generatorCosts.models env T :=
  ⟨⟨1, fun _ => Nat.le_refl _⟩,
    ⟨1, fun m => by show (1 : Nat) ≤ 1 * ((m + 1) + 1) + 1; omega⟩,
    ⟨1, fun N M => by show N + M ≤ 1 * (N + M) + 1; omega⟩,
    .inl _hcc, .inl _hcp⟩

/-- A moved-from generator holds no generator: its destruction is 𝒪(1). -/
def generatorCostsMovedFrom : ViewCostsMovedFrom where
  toViewCosts := generatorCosts
  destroyMovedFrom := fun _ => 1
  movedFromStateCopied := fun N M => by show N * 1 ≤ N + M; omega

example : isConstantTime generatorCostsMovedFrom.destroyMovedFrom :=
  ⟨1, fun _ => Nat.le_refl _⟩

/-- [range.view]/3 (note) for the iterator-pair view of [range.view]/4. -/
def iteratorPairCostsMovedFrom : ViewCostsMovedFrom where
  moveConstruct := fun _ => 1
  moveAssign := fun _ => 1
  destroy := fun _ => 1
  destroyCopies := fun n _ => n
  copyConstruct := fun _ => 1
  copyAssign := fun _ => 1
  destroyMovedFrom := fun _ => 1
  movedFromStateCopied := fun N M => by show N * 1 ≤ N; omega

/-- [range.view]/3 (note) applied to the iterator-pair view, the
shared-ownership view and the generator: the 𝒪(1) bound of the theorem holds
for each. -/
example : ∃ k, ∀ M : Nat, iteratorPairCostsMovedFrom.destroyMovedFrom M ≤ k ∧
      sharedOwnershipCostsMovedFrom.destroyMovedFrom M ≤ k ∧
      generatorCostsMovedFrom.destroyMovedFrom M ≤ k :=
  ⟨1, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩

/-- [range.view]/2.3 is what bounds a moved-from object's destruction: a
cost model with 𝒪(1) move construction and move assignment whose `N` objects
made from an object with `M` elements have quadratic destruction `(N + M)²`,
and whose moved-from objects cost `M` to destroy. -/
def quadraticDestructionCosts : ViewCostsMovedFrom where
  toViewCosts :=
    { moveConstruct := fun _ => 1, moveAssign := fun _ => 1, destroy := fun M => M + 1,
      destroyCopies := fun N M => (N + M) * (N + M), copyConstruct := fun _ => 1,
      copyAssign := fun _ => 1 }
  destroyMovedFrom := fun M => M
  movedFromStateCopied := fun N M => by
    show N * M ≤ (N + M) * (N + M)
    calc N * M ≤ (N + M) * M := Nat.mul_le_mul_right M (Nat.le_add_right N M)
      _ ≤ (N + M) * (N + M) := Nat.mul_le_mul_left (N + M) (Nat.le_add_left M N)

/-- [range.view]/3 (note) needs [range.view]/2.3: `quadraticDestructionCosts`
has 𝒪(1) move construction and move assignment but fails (2.3) for every
constant `k`, and its moved-from objects do not have 𝒪(1) destruction. -/
example : isConstantTime quadraticDestructionCosts.toViewCosts.moveConstruct ∧
    isConstantTime quadraticDestructionCosts.toViewCosts.moveAssign ∧
    ¬ isConstantTime quadraticDestructionCosts.destroyMovedFrom ∧
    (∀ k, ∃ N M, k * (N + M) + k < quadraticDestructionCosts.toViewCosts.destroyCopies N M) := by
  refine ⟨⟨1, fun _ => Nat.le_refl _⟩, ⟨1, fun _ => Nat.le_refl _⟩, ?_, ?_⟩
  · intro ⟨k, hk⟩
    have h2 : (k + 1 : Nat) ≤ k := hk (k + 1)
    omega
  · intro k
    refine ⟨k + 1, 0, ?_⟩
    have h : (k + 1) * (k + 1) = (k * k + k) + (k + 1) := by rw [Nat.mul_succ, Nat.succ_mul]
    show k * ((k + 1) + 0) + k < ((k + 1) + 0) * ((k + 1) + 0)
    rw [Nat.add_zero, h, Nat.mul_succ]
    omega

end CppStd.Ranges.Part01
