import CppStd.Iterators.Part04.Common
import CppStd.Iterators.Part04.Counted
import CppStd.Iterators.Part04.Move

/-!
# The examples of [move.sentinel] and [common.iterator]

The non-normative examples and the note of these two subclauses, turned into
definitions and checks over the models of this unit.
-/

namespace CppStd.Iterators.Part04

/-! ## [move.sentinel]/2: `move_if` built from `copy_if` -/

/-- [move.sentinel]/2 (example), [alg.copy]: the loop of `ranges::copy_if`
for an input range `[first, last)` whose iterator is read through `read`
(`*it`), writing each element for which `pred` holds through `write`, and
advancing with `next` until `eq first last`. `fuel` bounds the number of
increments; on a range of `n` elements every budget `≥ n` gives the same
result (`copyIf_fuel`). *Returns*: the output iterator after the last write. -/
def copyIf {I S O Ref : Type} (next : I → I) (eq : I → S → Bool) (read : I → Ref)
    (pred : Ref → Bool) (write : O → Ref → O) : Nat → I → S → O → O
  | 0, _, _, out => out
  | fuel + 1, first, last, out =>
    if eq first last then out
    else
      copyIf next eq read pred write fuel (next first) last
        (if pred (read first) then write out (read first) else out)

/-- [move.sentinel]/2 (example), [alg.copy]: the positions at which `copy_if`
finds the predicate true, in order: the elements it copies. -/
def copyIfSelected {I S Ref : Type} (next : I → I) (eq : I → S → Bool) (read : I → Ref)
    (pred : Ref → Bool) : Nat → I → S → List I
  | 0, _, _ => []
  | fuel + 1, first, last =>
    if eq first last then []
    else (if pred (read first) then [first] else []) ++ copyIfSelected next eq read pred fuel (next first) last

/-- [iterator.concept.sentinel]: on a range of `n` elements, `copy_if` stops
after exactly `n` increments, so any budget of at least `n` gives the same
result as a budget of exactly `n`. -/
theorem copyIf_fuel {I S O Ref : Type} {next : I → I} {eq : I → S → Bool} {read : I → Ref}
    {pred : Ref → Bool} {write : O → Ref → O} {first : I} {last : S} {n : Nat}
    (h : DenotesRange next eq first last n) (out : O) (fuel : Nat) (hf : n ≤ fuel) :
    copyIf next eq read pred write fuel first last out =
      copyIf next eq read pred write n first last out := by
  revert fuel
  induction h generalizing out with
  | nil h =>
    intro fuel; cases fuel with
    | zero => intro _; rfl
    | succ fuel => intro _; simp [copyIf, h]
  | cons h _ ih =>
    intro fuel; cases fuel with
    | zero => intro hf; omega
    | succ fuel =>
      intro hf
      simp only [copyIf, h, Bool.false_eq_true, ite_false]
      rw [ih _ fuel (by omega)]

/-- [iterator.concept.sentinel]: likewise for the selected positions. -/
theorem copyIfSelected_fuel {I S Ref : Type} {next : I → I} {eq : I → S → Bool} {read : I → Ref}
    {pred : Ref → Bool} {first : I} {last : S} {n : Nat}
    (h : DenotesRange next eq first last n) (fuel : Nat) (hf : n ≤ fuel) :
    copyIfSelected next eq read pred fuel first last =
      copyIfSelected next eq read pred n first last := by
  revert fuel
  induction h with
  | nil h =>
    intro fuel; cases fuel with
    | zero => intro _; rfl
    | succ fuel => intro _; simp [copyIfSelected, h]
  | cons h _ ih =>
    intro fuel; cases fuel with
    | zero => intro hf; omega
    | succ fuel =>
      intro hf
      simp only [copyIfSelected, h, Bool.false_eq_true, ite_false]
      rw [ih fuel (by omega)]

/-- [move.sentinel]/2 (example): the algorithm
```
template<input_iterator I, sentinel_for<I> S, weakly_incrementable O,
         indirect_unary_predicate<I> Pred>
  requires indirectly_movable<I, O>
void move_if(I first, S last, O out, Pred pred) {
  ranges::copy_if(move_iterator<I>{std::move(first)}, move_sentinel<S>{last},
                  std::move(out), pred);
}
```
The adapted range `[move_iterator(first), move_sentinel(last))` is read
through `*mi` (= `ranges::iter_move(mi.base())`, [move.iter.elem]/1), so
the output receives the moved values `ops.iterMove` of the selected
elements. -/
def moveIf {I S O Ref : Type} (ops : IterOps I Ref Ref) (eq : I → S → Bool)
    (pred : Ref → Bool) (write : O → Ref → O) (fuel : Nat) (first : I) (last : S)
    (out : O) : O :=
  copyIf (fun x : MoveIterator I => x.preInc ops) (MoveIterator.eqSentinel eq)
    (MoveIterator.deref ops) pred write fuel (MoveIterator.ofIter first) (MoveSentinel.ofSentinel last) out

/-- [move.sentinel]/2 (example): the positions at which `move_if` finds the
predicate true. -/
def moveIfSelected {I S Ref : Type} (ops : IterOps I Ref Ref) (eq : I → S → Bool)
    (pred : Ref → Bool) (fuel : Nat) (first : I) (last : S) : List (MoveIterator I) :=
  copyIfSelected (fun x : MoveIterator I => x.preInc ops) (MoveIterator.eqSentinel eq)
    (MoveIterator.deref ops) pred fuel (MoveIterator.ofIter first) (MoveSentinel.ofSentinel last)

/-- [move.sentinel]/1–2 (example): the loop of `copy_if` over a range that
starts at an arbitrary `move_iterator` `x` and ends at a `move_sentinel`
`y`: `++`, `==` and the end test are those of the underlying iterator, so
the positions it selects are exactly those selected over `[x.base(), y.base())`,
whenever the predicate agrees on the moved and the copied value of an element. -/
theorem moveIfSelected_eq_aux {I S Ref : Type} (ops : IterOps I Ref Ref) (eq : I → S → Bool)
    (pred : Ref → Bool) (hpred : ∀ i, pred (ops.iterMove i) = pred (ops.deref i))
    (fuel : Nat) (x : MoveIterator I) (y : MoveSentinel S) :
    copyIfSelected (fun x : MoveIterator I => x.preInc ops) (MoveIterator.eqSentinel eq)
        (MoveIterator.deref ops) pred fuel x y =
      (copyIfSelected ops.next eq ops.deref pred fuel x.current y.last).map MoveIterator.ofIter := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    simp only [copyIfSelected, MoveIterator.eqSentinel, MoveIterator.deref, hpred]
    rw [MoveIterator.preInc, ih ⟨ops.next x.current⟩]
    split
    · rfl
    · rw [List.map_append]
      by_cases hP : pred (ops.deref x.current) = true
      · simp [hP]; rfl
      · simp [hP]

/-- [move.sentinel]/2 (example): `move_if` selects exactly the positions
`copy_if` over the original range `[first, last)` selects. -/
theorem moveIfSelected_eq {I S Ref : Type} (ops : IterOps I Ref Ref) (eq : I → S → Bool)
    (pred : Ref → Bool) (hpred : ∀ i, pred (ops.iterMove i) = pred (ops.deref i))
    (fuel : Nat) (first : I) (last : S) :
    (moveIfSelected ops eq pred fuel first last).map MoveIterator.current =
      copyIfSelected ops.next eq ops.deref pred fuel first last := by
  unfold moveIfSelected
  rw [moveIfSelected_eq_aux ops eq pred hpred fuel (MoveIterator.ofIter first) (MoveSentinel.ofSentinel last),
    List.map_map]
  exact List.map_id _

/-- [move.sentinel]/2 (example): the output of the loop of `copy_if` over a
range starting at an arbitrary `move_iterator` `x` and ending at a
`move_sentinel` `y`, when moving an element leaves the same value as
copying it (`iterMove = deref`, as for `int`). -/
theorem moveIf_eq_aux {I S O Ref : Type} (ops : IterOps I Ref Ref) (eq : I → S → Bool)
    (hmove : ∀ i, ops.iterMove i = ops.deref i) (pred : Ref → Bool) (write : O → Ref → O)
    (fuel : Nat) (x : MoveIterator I) (y : MoveSentinel S) (out : O) :
    copyIf (fun x : MoveIterator I => x.preInc ops) (MoveIterator.eqSentinel eq)
        (MoveIterator.deref ops) pred write fuel x y out =
      copyIf ops.next eq ops.deref pred write fuel x.current y.last out := by
  induction fuel generalizing x out with
  | zero => rfl
  | succ fuel ih =>
    simp only [copyIf, MoveIterator.eqSentinel, MoveIterator.deref, hmove]
    rw [MoveIterator.preInc]
    split
    · rfl
    · rw [ih ⟨ops.next x.current⟩ _]

/-- [move.sentinel]/2 (example): when moving an element leaves the same
value as copying it (`iterMove = deref`, as for `int`), `move_if` produces
exactly the output of `copy_if` over the original range. -/
theorem moveIf_eq {I S O Ref : Type} (ops : IterOps I Ref Ref) (eq : I → S → Bool)
    (hmove : ∀ i, ops.iterMove i = ops.deref i) (pred : Ref → Bool) (write : O → Ref → O)
    (fuel : Nat) (first : I) (last : S) (out : O) :
    moveIf ops eq pred write fuel first last out =
      copyIf ops.next eq ops.deref pred write fuel first last out :=
  moveIf_eq_aux ops eq hmove pred write fuel (MoveIterator.ofIter first) (MoveSentinel.ofSentinel last) out

/-- [move.sentinel]/2 (example): on a range of `n` elements the output of
`move_if` does not depend on the budget once it is at least `n`. -/
theorem moveIf_fuel {I S O Ref : Type} (ops : IterOps I Ref Ref) (eq : I → S → Bool)
    (hmove : ∀ i, ops.iterMove i = ops.deref i) (pred : Ref → Bool) (write : O → Ref → O)
    {first : I} {last : S} {n : Nat} (h : DenotesRange ops.next eq first last n)
    (out : O) (fuel : Nat) (hf : n ≤ fuel) :
    moveIf ops eq pred write fuel first last out =
      moveIf ops eq pred write n first last out := by
  rw [moveIf_eq ops eq hmove, moveIf_eq ops eq hmove]
  exact copyIf_fuel h out fuel hf

/-- [move.sentinel]/2 (example): output iterator appending to a list. -/
def listWrite (out : List Ref) (r : Ref) : List Ref := r :: out

-- [move.sentinel]/2 (example) as a check: over `[0, 6)` with the predicate
-- "even", `move_if` writes `4, 2, 0` (the output iterator reverses the
-- order) exactly like `copy_if` over the original range.
#guard moveIf indexOps (fun (a b : Int) => a == b) (fun x => x % 2 == 0) listWrite 6 0 6 [] =
  [4, 2, 0]
#guard copyIf indexOps.next (fun (a b : Int) => a == b) indexOps.deref (fun x => x % 2 == 0)
    listWrite 6 0 6 [] = [4, 2, 0]
#guard (moveIfSelected indexOps (fun (a b : Int) => a == b) (fun x => x % 2 == 1) 6 0 6).map
    MoveIterator.current = [1, 3, 5]
-- A budget below the length stops early (the sentinel is not reached).
#guard moveIf indexOps (fun (a b : Int) => a == b) (fun _ => true) listWrite 3 0 6 [] = [2, 1, 0]

/-! ## [common.iterator]/2–3: interfacing with legacy code -/

namespace CommonIterator

/-- [common.iterator]/2 (note): a piece of legacy code such as
`template<class ForwardIterator> void fun(ForwardIterator begin, ForwardIterator end);`
— an algorithm that requires the begin and the end of a range to have the
same type. -/
structure LegacyAlgorithm (X α : Type) where
  /-- The algorithm, applied to `begin` and `end` of type `X`. -/
  run : X → X → α

/-- [common.iterator]/2 (note): a non-common range `[i, s)` can be passed to
a legacy algorithm expecting a common range of `common_iterator<I, S>`:
both arguments are built by the constructors [common.iter.const]/1–2 and
have the same type. -/
def LegacyAlgorithm.callOn {I S α : Type} (f : LegacyAlgorithm (CommonIterator I S) α)
    (i : I) (s : S) : α := f.run (ofIter i) (ofSentinel s)

/-- [common.iterator]/2 (note): a legacy `distance`-style algorithm for
forward iterators: count `++` until `==` (`fuel` bounds the count; it is
the distance when at least the length). -/
def legacyDistance (next : X → X) (eq : X → X → Bool) : Nat → X → X → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b => if eq a b then 0 else legacyDistance next eq fuel (next a) b + 1

/-- [iterator.concept.sentinel], [common.iterator]/2 (note): a legacy
`distance`-style algorithm returns the length `n` of the common range it is
given whenever its budget is at least `n`. -/
theorem legacyDistance_denotes {X : Type} {next : X → X} {eq : X → X → Bool} {a b : X} {n : Nat}
    (h : DenotesRange next eq a b n) (fuel : Nat) (hf : n ≤ fuel) :
    legacyDistance next eq fuel a b = n := by
  revert fuel
  induction h with
  | nil h =>
    intro fuel; cases fuel with
    | zero => intro _; rfl
    | succ fuel => intro _; simp [legacyDistance, h]
  | cons h _ ih =>
    intro fuel; cases fuel with
    | zero => intro hf; omega
    | succ fuel =>
      intro hf
      simp only [legacyDistance, h, Bool.false_eq_true, ite_false]
      rw [ih fuel (by omega)]

/-- [common.iterator]/2 (note), [common.iter.cmp]: a legacy distance
algorithm run on the common range `[common_iterator(i), common_iterator(s))`
returns the length `n` of the non-common range `[i, s)` whenever the budget
is at least `n`: the adaptor lets legacy code measure the range. -/
theorem legacyDistance_callOn {I S Ref RRef : Type} (ops : IterOps I Ref RRef)
    (c : Cross I S I S) (eqII : I → I → Bool) {i : I} {s : S} {n : Nat}
    (h : DenotesRange ops.next c.eqIS i s n) (fuel : Nat) (hf : n ≤ fuel) :
    legacyDistance (fun x : CommonIterator I S => (x.preInc ops).getD x)
        (fun x y : CommonIterator I S => (eq c eqII x y).getD false) fuel (ofIter i) (ofSentinel s)
      = n :=
  legacyDistance_denotes (common_range ops c eqII i s n h) fuel hf

/-- [common.iterator]/3 (example): `using CI = common_iterator<counted_iterator<list<int>::iterator>,
default_sentinel_t>;` with `list<int>::iterator` modelled by integer
positions (`countedExampleOps`). -/
abbrev ExampleCI : Type := CommonIterator (CountedIterator Int) DefaultSentinel

/-- [common.iterator]/3 (example): the iterator operations of
`counted_iterator<list<int>::iterator>` as seen by `common_iterator`'s
`++`. -/
def exampleCountedOps : IterOps (CountedIterator Int) Int Int where
  deref := fun x => (x.deref countedExampleOps).getD 0
  iterMove := fun x => (x.iterMove countedExampleOps).getD 0
  next := fun x => (x.preInc countedExampleOps).getD x
  prev := fun x => x.preDec countedExampleOps
  add := fun x n => (x.add countedExampleOps n).getD x
  sub := fun x n => (x.sub countedExampleOps n).getD x
  movedFrom := id
  iterMoveNoexcept := true

/-- [common.iterator]/3 (example): the comparisons and distances between
`counted_iterator<list<int>::iterator>` and `default_sentinel_t`
([counted.iter.cmp]/2–7). -/
def exampleCross : Cross (CountedIterator Int) DefaultSentinel (CountedIterator Int) DefaultSentinel where
  eqIS := CountedIterator.eqDefault
  eqSI := fun _ _ => false
  diffII := CountedIterator.diff
  diffIS := CountedIterator.diffDefault
  diffSI := CountedIterator.defaultDiff

/-- [common.iterator]/3 (example): `==` on `CI`. -/
def exampleEq (x y : ExampleCI) : Bool := (eq exampleCross (fun _ _ => false) x y).getD false

/-- [common.iterator] synopsis, [common.iterator]/3 (example): the template
arguments of `CI`: `counted_iterator<list<int>::iterator>` is an input
iterator, `default_sentinel_t` is its sentinel, the two types differ, and
the iterator is copyable; so the constraints are satisfied. -/
def exampleArgs : CommonIteratorArgs where
  iterIsIterator := true
  sentinelFor := true
  sameAs := false
  iterCopyable := true

/-- [common.iterator]/3 (example): `CI` is a valid specialization. -/
example : exampleArgs.conformance = .wellFormed := rfl

/-- [common.iterator]/1, /3 (example): the call
`fun(CI(counted_iterator(s.begin(), 10)), CI(default_sentinel))` passes a
common range of exactly `n` elements (here `n = 10`), the image under the
constructors of the range `[counted_iterator(s.begin(), n), default_sentinel)`
([counted.iterator]/1). -/
theorem example_range {n : Nat} {x : CountedIterator Int} (h : x.length = n) :
    DenotesRange (fun y : ExampleCI => (y.preInc exampleCountedOps).getD y) exampleEq
      (ofIter x) (ofSentinel DefaultSentinel.defaultSentinel) n :=
  (CountedIterator.counted_range countedExampleOps n x h).map ofIter ofSentinel
    (fun _ => rfl) (fun _ _ => rfl)

/-- [common.iterator]/2 (note), /3 (example): the legacy algorithm, applied
to the pair of the example, sees a range of 10 elements. -/
example : legacyDistance (fun y : ExampleCI => (y.preInc exampleCountedOps).getD y) exampleEq
    20 (ofIter ⟨0, 10⟩ : CommonIterator (CountedIterator Int) DefaultSentinel)
    (ofSentinel DefaultSentinel.defaultSentinel) = 10 :=
  legacyDistance_callOn exampleCountedOps exampleCross (fun _ _ => false)
    (CountedIterator.counted_range countedExampleOps 10 ⟨0, 10⟩ rfl) 20 (by omega)

-- [common.iterator]/3 (example): the two arguments of `fun` have the same
-- type `CI`, the sentinel one is at the end of the range (and a counted
-- iterator with `count() == 0` equals the sentinel), and the distance from
-- an element to the end is its `count()`.
#guard exampleEq (CommonIterator.ofIter (⟨0, 10⟩ : CountedIterator Int))
    (CommonIterator.ofSentinel DefaultSentinel.defaultSentinel) = false
#guard exampleEq (CommonIterator.ofIter (⟨7, 0⟩ : CountedIterator Int))
    (CommonIterator.ofSentinel DefaultSentinel.defaultSentinel) = true
#guard (CommonIterator.diff exampleCross (CommonIterator.ofIter (⟨7, 3⟩ : CountedIterator Int))
    (CommonIterator.ofSentinel DefaultSentinel.defaultSentinel)).getD 0 = -3

end CommonIterator

end CppStd.Iterators.Part04
