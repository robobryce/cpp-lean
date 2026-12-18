import CppStd.Algorithms.Part07.Memory
import CppStd.Algorithms.Part07.Concepts

/-!
# [uninitialized.construct.default], [uninitialized.construct.value], [uninitialized.fill]

Algorithms that construct objects in uninitialized storage from a fixed
initializer. All are specified by "Equivalent to" loops over a placement
*new-expression*; they differ only in the initializer and in how the
iteration count and the result are obtained, so they share `constructN`.
-/

namespace CppStd.Algorithms.Part07

/-- The operations of an element type that [specialized.algorithms] uses.
Their meaning is owned by [dcl.init]; each may exit via an exception of
type `ε`. -/
structure ElemType (ε α : Type) where
  /-- Default-initialization, `::new (p) T`: `none` if the object is left
  with an indeterminate value. The argument is the number of objects the
  call has already constructed: a constructor's outcome may depend on
  program state, so it may throw part-way through a range. -/
  defaultInit : Nat → Except ε (Option α)
  /-- Value-initialization, `::new (p) T()`; argument as for `defaultInit`. -/
  valueInit : Nat → Except ε α
  /-- Copy construction from an lvalue. -/
  copy : α → Except ε α
  /-- Move construction from an xvalue: the new object's value and the
  (valid but unspecified) state the source is left in. -/
  move : α → Except ε (α × α)

/-- The type of object the non-`ranges` algorithms construct:
`iterator_traits<NoThrowForwardIterator>::value_type`
([uninitialized.construct.default]/1 and the other non-`ranges` loops). -/
def stdConstructedType (I : IterModel) : QualType := .unqual I.value

/-- The type of object the `ranges` algorithms construct:
`remove_reference_t<iter_reference_t<I>>`
([uninitialized.construct.default]/2 and the other `ranges` loops). Unlike
the non-`ranges` form it keeps cv-qualifiers. -/
def rangesConstructedType (I : IterModel) : QualType := removeReference I.reference

/-- For a *`nothrow-input-iterator`* the two forms construct the same type
up to cv-qualification ([special.mem.concepts]/1). -/
theorem rangesConstructedType_removeCV {I : IterModel} (h : NothrowInputIterator I) :
    (rangesConstructedType I).removeCV = stdConstructedType I := by
  obtain ⟨cv, hr⟩ := h.reference_eq
  simp [rangesConstructedType, stdConstructedType, hr, removeReference, QualType.removeCV,
    QualType.unqual, QualType.ty]

/-- The common loop
```
for (; n > 0; (void)++first, --n) ::new (voidify(*first)) T init;
return first;
```
with the exception rule of [specialized.algorithms.general]/2. Returns the
advanced iterator `first + n`. `init k` is the outcome of the `k`-th
initialization. -/
def constructN (C : CleanupOrder) (init : Nat → Except ε (Option α)) (first n : Nat) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  let r := guardedLoop C (fun k m => placementNew (first + k) (init k) m) n 0 [] m
  (r.1.map (fun _ => first + n), r.2)

/-- The common loop
```
for (; first != last; ++first) ::new (voidify(*first)) T init;
return first;
```
`[first, last)` must be a valid range ([iterator.requirements.general],
owning subclause): otherwise the behavior is undefined. -/
def constructRange (C : CleanupOrder) (init : Nat → Except ε (Option α)) (first last : Nat)
    (m : Mem α) : Outcome ε Nat × Mem α :=
  if first ≤ last then constructN C init first (last - first) m else (.undefined, m)

/-- The loop over `counted_iterator(first, n)` and `default_sentinel`
followed by `.base()`, used by the `ranges::…_n` algorithms. Constructing
`counted_iterator(first, n)` has precondition `n >= 0`
([counted.iter.const], owning subclause). -/
def constructCounted (C : CleanupOrder) (init : Nat → Except ε (Option α)) (first : Nat) (n : Int)
    (m : Mem α) : Outcome ε Nat × Mem α :=
  if 0 ≤ n then
    let c : CountedIter := ⟨first, n.toNat⟩
    let r := constructRange C init c.toRange.1 c.toRange.2 m
    (r.1.map (fun e => (c.advance (e - c.base)).base), r.2)
  else (.undefined, m)

/-- Convert the result of a range overload to `borrowed_iterator_t<R>`. -/
def toBorrowed (r : Range) (x : Outcome ε Nat × Mem α) : Outcome ε BorrowedIter × Mem α :=
  (x.1.map (borrowedIter r.borrowed), x.2)

/-- Discard the result (for the overloads returning `void`). -/
def toVoid (x : Outcome ε Nat × Mem α) : Outcome ε Unit × Mem α := (x.1.map (fun _ => ()), x.2)

/-! ## [uninitialized.construct.default] -/

section
variable {ε α : Type} (C : CleanupOrder) (E : ElemType ε α)

/-- [uninitialized.construct.default]/1:
`void uninitialized_default_construct(first, last)`: default-initializes an
object in each position of `[first, last)`. -/
def uninitializedDefaultConstruct (first last : Nat) (m : Mem α) : Outcome ε Unit × Mem α :=
  toVoid (constructRange C E.defaultInit first last m)

/-- [uninitialized.construct.default]/2:
`I ranges::uninitialized_default_construct(I first, S last)`; returns
`first` after the loop, i.e. the end of the range. -/
def Ranges.uninitializedDefaultConstruct (first last : Nat) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  constructRange C E.defaultInit first last m

/-- [uninitialized.construct.default]/2: the range overload
`borrowed_iterator_t<R> ranges::uninitialized_default_construct(R&& r)`. -/
def Ranges.uninitializedDefaultConstructR (r : Range) (m : Mem α) :
    Outcome ε BorrowedIter × Mem α :=
  toBorrowed r (constructRange C E.defaultInit r.first r.last m)

/-- [uninitialized.construct.default]/3:
`uninitialized_default_construct_n(first, n)`: the loop runs while `n > 0`,
so a non-positive `n` constructs nothing. Returns the advanced `first`. -/
def uninitializedDefaultConstructN (first : Nat) (n : Int) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  constructN C E.defaultInit first n.toNat m

/-- [uninitialized.construct.default]/4:
`ranges::uninitialized_default_construct_n(first, n)`, equivalent to
`uninitialized_default_construct(counted_iterator(first, n), default_sentinel).base()`. -/
def Ranges.uninitializedDefaultConstructN (first : Nat) (n : Int) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  constructCounted C E.defaultInit first n m

/-! ## [uninitialized.construct.value] -/

/-- [uninitialized.construct.value]/1:
`void uninitialized_value_construct(first, last)`: value-initializes an
object in each position of `[first, last)`. -/
def uninitializedValueConstruct (first last : Nat) (m : Mem α) : Outcome ε Unit × Mem α :=
  toVoid (constructRange C (fun k => (E.valueInit k).map some) first last m)

/-- [uninitialized.construct.value]/2:
`I ranges::uninitialized_value_construct(I first, S last)`. -/
def Ranges.uninitializedValueConstruct (first last : Nat) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  constructRange C (fun k => (E.valueInit k).map some) first last m

/-- [uninitialized.construct.value]/2: the range overload. -/
def Ranges.uninitializedValueConstructR (r : Range) (m : Mem α) :
    Outcome ε BorrowedIter × Mem α :=
  toBorrowed r (constructRange C (fun k => (E.valueInit k).map some) r.first r.last m)

/-- [uninitialized.construct.value]/3:
`uninitialized_value_construct_n(first, n)`. -/
def uninitializedValueConstructN (first : Nat) (n : Int) (m : Mem α) : Outcome ε Nat × Mem α :=
  constructN C (fun k => (E.valueInit k).map some) first n.toNat m

/-- [uninitialized.construct.value]/4:
`ranges::uninitialized_value_construct_n(first, n)`, equivalent to
`uninitialized_value_construct(counted_iterator(first, n), default_sentinel).base()`. -/
def Ranges.uninitializedValueConstructN (first : Nat) (n : Int) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  constructCounted C (fun k => (E.valueInit k).map some) first n m

end

/-! ## [uninitialized.fill] -/

section
variable {ε α β : Type} (C : CleanupOrder)
  /- `value_type(x)` for the argument `const T& x`: direct-initialization of
  an element from `x`, where `T` need not be the element type. The first
  argument is the number of objects already constructed by the call. -/
  (ctor : Nat → β → Except ε α)

/-- [uninitialized.fill]/1: `void uninitialized_fill(first, last, const T& x)`:
constructs `value_type(x)` in each position. `ctor` is that
direct-initialization from `x`. -/
def uninitializedFill (first last : Nat) (x : β) (m : Mem α) : Outcome ε Unit × Mem α :=
  toVoid (constructRange C (fun k => (ctor k x).map some) first last m)

/-- [uninitialized.fill]/2: `I ranges::uninitialized_fill(I first, S last, const T& x)`. -/
def Ranges.uninitializedFill (first last : Nat) (x : β) (m : Mem α) : Outcome ε Nat × Mem α :=
  constructRange C (fun k => (ctor k x).map some) first last m

/-- [uninitialized.fill]/2: the range overload
`ranges::uninitialized_fill(R&& r, const T& x)`. -/
def Ranges.uninitializedFillR (r : Range) (x : β) (m : Mem α) :
    Outcome ε BorrowedIter × Mem α :=
  toBorrowed r (constructRange C (fun k => (ctor k x).map some) r.first r.last m)

/-- [uninitialized.fill]/3: `uninitialized_fill_n(first, n, x)`, equivalent to
```
for (; n--; ++first) ::new (voidify(*first)) value_type(x);
return first;
```
Unlike the other `_n` algorithms the condition is `n--`, not `n > 0`: for a
negative `n` the loop does not stop at zero, and runs past the end of any
valid range, which is undefined behavior. -/
def uninitializedFillN (first : Nat) (n : Int) (x : β) (m : Mem α) : Outcome ε Nat × Mem α :=
  if 0 ≤ n then constructN C (fun k => (ctor k x).map some) first n.toNat m else (.undefined, m)

/-- [uninitialized.fill]/4: `ranges::uninitialized_fill_n(first, n, x)`,
equivalent to
`uninitialized_fill(counted_iterator(first, n), default_sentinel, x).base()`. -/
def Ranges.uninitializedFillN (first : Nat) (n : Int) (x : β) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  constructCounted C (fun k => (ctor k x).map some) first n m

end

/-! ## Properties -/

/-- The cells after `n` successful constructions of `c` starting at `p`. -/
def fillCells (c : Cell α) : Nat → Nat → List (Cell α) → List (Cell α)
  | 0, _, l => l
  | n + 1, p, l => fillCells c n (p + 1) (l.set p c)

theorem fillCells_length (c : Cell α) (n p : Nat) (l : List (Cell α)) :
    (fillCells c n p l).length = l.length := by
  induction n generalizing p l with
  | zero => rfl
  | succ n ih => simp [fillCells, ih]

/-- Rewriting helper: a conditional whose condition holds. -/
theorem ite_of_pos {c : Prop} [Decidable c] {β : Sort _} {a b : β} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- Rewriting helper: a conditional whose condition fails. -/
theorem ite_of_neg {c : Prop} [Decidable c] {β : Sort _} {a b : β} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- `fillCells` writes `c` to exactly the positions `[p, p + n)` that exist
and leaves all others unchanged. -/
theorem fillCells_getElem? (c : Cell α) (n p : Nat) (l : List (Cell α)) (i : Nat) :
    (fillCells c n p l)[i]? =
      if p ≤ i ∧ i < p + n ∧ i < l.length then some c else l[i]? := by
  induction n generalizing p l with
  | zero =>
    rw [ite_of_neg (by omega)]; rfl
  | succ n ih =>
    simp only [fillCells, ih, List.length_set, List.getElem?_set]
    by_cases h1 : p = i
    · subst h1
      rw [ite_of_neg (by omega), ite_of_pos rfl]
      by_cases h2 : p < l.length
      · rw [ite_of_pos h2, ite_of_pos (by omega)]
      · rw [ite_of_neg h2, ite_of_neg (by omega)]
        exact (List.getElem?_eq_none (by omega)).symm
    · by_cases h3 : (p ≤ i ∧ i < p + (n + 1) ∧ i < l.length)
      · rw [ite_of_pos h3, ite_of_pos (by omega)]
      · rw [ite_of_neg h3, ite_of_neg (by omega), ite_of_neg h1]

/-- Core lemma: if the initialization does not throw and the range lies
within the storage, the loop returns normally, having constructed the
objects in ascending order of position. -/
theorem guardedLoop_fill (C : CleanupOrder) (v : Option α) (first : Nat) :
    ∀ (n k : Nat) (done : List Nat) (m : Mem α), first + k + n ≤ m.cells.length →
      guardedLoop (ε := ε) C (fun k m => placementNew (first + k) (.ok v) m) n k done m =
        (.returned (),
          { cells := fillCells (Cell.ofInit v) n (first + k) m.cells,
            trace := m.trace ++ (List.range' (first + k) n).map Event.construct }) := by
  intro n
  induction n with
  | zero => intro k done m _; simp [guardedLoop, fillCells]
  | succ n ih =>
    intro k done m h
    have hlt : first + k < m.cells.length := by omega
    have hp : placementNew (ε := ε) (first + k) (.ok v) m =
        (.returned (first + k), { cells := m.cells.set (first + k) (Cell.ofInit v),
                                  trace := m.trace ++ [.construct (first + k)] }) := by
      simp [placementNew, hlt]
    rw [guardedLoop]
    simp only [hp]
    rw [ih]
    · simp [fillCells, List.range', Nat.add_assoc]
    · simp only [List.length_set]; omega

/-- [uninitialized.construct.default]/3, [uninitialized.construct.value]/3,
[uninitialized.fill]/3 (postcondition of the common loop): if the
initialization does not throw and `[first, first + n)` lies in the
storage, the call returns `first + n`, every cell of the range holds the
newly initialized object, every other cell is unchanged, and the objects
were constructed in order of increasing position. -/
theorem constructN_ok (C : CleanupOrder) (v : Option α) (first n : Nat) (m : Mem α)
    (h : first + n ≤ m.cells.length) :
    constructN (ε := ε) C (fun _ => .ok v) first n m =
      (.returned (first + n),
        { cells := fillCells (Cell.ofInit v) n first m.cells,
          trace := m.trace ++ (List.range' first n).map Event.construct }) := by
  have := guardedLoop_fill (ε := ε) C v first n 0 [] m (by omega)
  simp only [constructN, Nat.add_zero] at this ⊢
  rw [this]; rfl

/-- Pointwise form of `constructN_ok`. -/
theorem constructN_ok_cell (C : CleanupOrder) (v : Option α) (first n : Nat) (m : Mem α)
    (h : first + n ≤ m.cells.length) (i : Nat) :
    (constructN (ε := ε) C (fun _ => .ok v) first n m).2.cells[i]? =
      if first ≤ i ∧ i < first + n then some (Cell.ofInit v) else m.cells[i]? := by
  rw [constructN_ok C v first n m h, fillCells_getElem?]
  by_cases h1 : first ≤ i ∧ i < first + n
  · rw [ite_of_pos h1, ite_of_pos (by omega)]
  · rw [ite_of_neg h1, ite_of_neg (by omega)]

/-- [specialized.algorithms.general]/2 for the common loop: if the very
first initialization throws, nothing was constructed, nothing is destroyed,
and the storage is unchanged. -/
theorem constructN_throw_first (C : CleanupOrder) (e : ε) (first n : Nat) (m : Mem α)
    (h : first < m.cells.length) :
    constructN (α := α) C (fun _ => .error e) first (n + 1) m = (.threw e, m) := by
  have h0 : C.order [] = [] := List.perm_nil.mp (C.perm [])
  simp [constructN, guardedLoop, placementNew, h, h0, Mem.killAll, Outcome.map]

/-- The counted form agrees with the `_n` form for non-negative `n`:
`ranges::uninitialized_X_n(first, n)` has the effects and result of
`uninitialized_X_n(first, n)` ([uninitialized.construct.default]/4,
[uninitialized.construct.value]/4, [uninitialized.fill]/4). -/
theorem constructCounted_eq (C : CleanupOrder) (init : Nat → Except ε (Option α)) (first n : Nat)
    (m : Mem α) :
    constructCounted C init first (n : Int) m = constructN C init first n m := by
  simp only [constructCounted, constructRange, CountedIter.toRange, CountedIter.advance]
  simp only [Int.toNat_natCast, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
    Int.natCast_nonneg]
  simp only [constructN]
  cases (guardedLoop C (fun k m => placementNew (first + k) (init k) m) n 0 [] m).1 <;>
    simp [Outcome.map]

/-! ## Examples -/

/-- An `int`-like element type: default-initialization leaves an
indeterminate value, value-initialization gives 0, nothing throws. -/
def intElem : ElemType String Int :=
  { defaultInit := fun _ => .ok none, valueInit := fun _ => .ok 0, copy := fun v => .ok v,
    move := fun v => .ok (v, v) }

/-- Four cells of raw storage. -/
def raw4 : Mem Int := { cells := [.raw, .raw, .raw, .raw] }

-- [uninitialized.construct.default]/1: objects exist, values are indeterminate.
#guard uninitializedDefaultConstruct .forward intElem 1 3 raw4 =
  (.returned (), { cells := [.raw, .indeterminate, .indeterminate, .raw],
                   trace := [.construct 1, .construct 2] })
-- [uninitialized.construct.value]/2: value-initialized, returns `last`.
#guard Ranges.uninitializedValueConstruct .forward intElem 1 3 raw4 =
  (.returned 3, { cells := [.raw, .value 0, .value 0, .raw],
                  trace := [.construct 1, .construct 2] })
-- An invalid range is undefined behavior.
#guard (Ranges.uninitializedValueConstruct .forward intElem 3 1 raw4).1 = .undefined
#guard (Ranges.uninitializedValueConstruct .forward intElem 2 9 raw4).1 = .undefined
-- [uninitialized.construct.value]/3: `n > 0` loop; non-positive `n` does nothing.
#guard uninitializedValueConstructN .forward intElem 0 (-2) raw4 = (.returned 0, raw4)
#guard (uninitializedValueConstructN .forward intElem 0 2 raw4).1 = .returned 2
-- [uninitialized.construct.value]/4: `counted_iterator` requires `n >= 0`.
#guard (Ranges.uninitializedValueConstructN .forward intElem 0 (-2) raw4).1 = .undefined
#guard Ranges.uninitializedValueConstructN .forward intElem 1 2 raw4 =
  uninitializedValueConstructN .forward intElem 1 2 raw4
-- [uninitialized.fill]/1, /3.
#guard (uninitializedFill .forward (fun _ (x : Int) => (.ok (x + 1) : Except String Int)) 0 4 6
    raw4).2.cells = [.value 7, .value 7, .value 7, .value 7]
#guard (uninitializedFillN .forward (fun _ (x : Int) => (.ok x : Except String Int)) 2 2 6
    raw4) = (.returned 4, { cells := [.raw, .raw, .value 6, .value 6],
                            trace := [.construct 2, .construct 3] })
#guard (uninitializedFillN .forward (fun _ (x : Int) => (.ok x : Except String Int)) 2 (-1) 6
    raw4).1 = .undefined
-- Range overloads: `borrowed_iterator_t`.
#guard (Ranges.uninitializedFillR .forward (fun _ (x : Int) => (.ok x : Except String Int))
    ⟨0, 2, false⟩ 6 raw4).1 = .returned .dangling
#guard (Ranges.uninitializedDefaultConstructR .forward intElem ⟨0, 2, true⟩ raw4).1 =
  .returned (.iter 2)

/-- An element type whose third initialization in a call throws. -/
def throwingElem : ElemType String Int :=
  { intElem with
    valueInit := fun k => if k = 2 then .error "bad" else .ok 0
    defaultInit := fun k => if k = 2 then .error "bad" else .ok none }

-- [specialized.algorithms.general]/2: the two objects already constructed
-- are destroyed, in an unspecified order, before the exception propagates.
#guard uninitializedValueConstruct .forward throwingElem 0 4 raw4 =
  (.threw "bad", { cells := [.raw, .raw, .raw, .raw],
                   trace := [.construct 0, .construct 1, .destroy 0, .destroy 1] })
#guard uninitializedValueConstruct .reverse throwingElem 0 4 raw4 =
  (.threw "bad", { cells := [.raw, .raw, .raw, .raw],
                   trace := [.construct 0, .construct 1, .destroy 1, .destroy 0] })
#guard Ranges.uninitializedDefaultConstructN .reverse throwingElem 1 3 raw4 =
  (.threw "bad", { cells := [.raw, .raw, .raw, .raw],
                   trace := [.construct 1, .construct 2, .destroy 2, .destroy 1] })
-- No exception if fewer than three objects are constructed.
#guard (uninitializedValueConstruct .forward throwingElem 0 2 raw4).1 = .returned ()

end CppStd.Algorithms.Part07
