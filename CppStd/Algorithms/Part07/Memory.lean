import CppStd.Core

/-!
# [specialized.algorithms.general] Storage model and exposition-only helpers

An abstract model of the storage that the specialized `<memory>` algorithms
operate on: a sequence of cells, each of which is raw storage, a live object
with an indeterminate value, or a live object with a value. Iterators are
positions (indices) into that sequence.
-/

namespace CppStd.Algorithms.Part07

/-! ## Headers ([specialized.algorithms.general]/1, [alg.rand.general]/1, [alg.c.library]/1) -/

/-- The headers that declare the contents of this unit
([specialized.algorithms.general]/1, [alg.rand.general]/1,
[alg.c.library]/1). -/
inductive Header where
  | memory | random | cstdlib
  deriving Repr, DecidableEq

/-- The library entities specified in this unit, one per name declared in
the synopses of [specialized.algorithms], [alg.rand] and [alg.c.library].
`ranges := true` is the entity of that name in namespace `std::ranges`. -/
inductive Entity where
  | uninitializedDefaultConstruct (ranges : Bool)
  | uninitializedDefaultConstructN (ranges : Bool)
  | uninitializedValueConstruct (ranges : Bool)
  | uninitializedValueConstructN (ranges : Bool)
  | uninitializedCopy (ranges : Bool)
  | uninitializedCopyN (ranges : Bool)
  | uninitializedMove (ranges : Bool)
  | uninitializedMoveN (ranges : Bool)
  | uninitializedFill (ranges : Bool)
  | uninitializedFillN (ranges : Bool)
  | constructAt (ranges : Bool)
  | destroyAt (ranges : Bool)
  | destroy (ranges : Bool)
  | destroyN (ranges : Bool)
  /-- `ranges::generate_random` (only in `std::ranges`). -/
  | generateRandom
  | bsearch
  | qsort
  deriving Repr, DecidableEq

/-- [specialized.algorithms.general]/1: the contents of
[specialized.algorithms] are declared in `<memory>`;
[alg.rand.general]/1: those of [alg.rand] in `<random>`;
[alg.c.library]/1 (note): `bsearch` and `qsort` in `<cstdlib>`. -/
def Entity.header : Entity → Header
  | .generateRandom => .random
  | .bsearch | .qsort => .cstdlib
  | _ => .memory

/-- [alg.rand.generate]: `generate_random` is declared only in namespace
`std::ranges`; `bsearch` and `qsort` ([alg.c.library]) only in `std`; every
[specialized.algorithms] name is declared in both. -/
def Entity.inRanges : Entity → Bool
  | .uninitializedDefaultConstruct r | .uninitializedDefaultConstructN r
  | .uninitializedValueConstruct r | .uninitializedValueConstructN r
  | .uninitializedCopy r | .uninitializedCopyN r
  | .uninitializedMove r | .uninitializedMoveN r
  | .uninitializedFill r | .uninitializedFillN r
  | .constructAt r | .destroyAt r | .destroy r | .destroyN r => r
  | .generateRandom => true
  | .bsearch | .qsort => false

/-- [specialized.algorithms.general]/1: every entity of this unit declared
in `<random>` or `<cstdlib>` is one of `generate_random`, `bsearch`,
`qsort`; everything else is in `<memory>`. -/
theorem Entity.header_ne_memory_iff (e : Entity) :
    e.header ≠ .memory ↔ e = .generateRandom ∨ e = .bsearch ∨ e = .qsort := by
  cases e <;> simp [Entity.header]

/-! ## Storage -/

/-- One element-sized region of storage. [specialized.algorithms.general]/3
and [basic.life] (owning subclause): storage either holds no object (`raw`),
or a live object whose value is indeterminate ([basic.indet]), or a live
object with a value. -/
inductive Cell (α : Type) where
  | raw
  | indeterminate
  | value (v : α)
  deriving Repr, DecidableEq, Inhabited

namespace Cell
/-- Whether an object is within its lifetime in this cell ([basic.life]). -/
def isLive : Cell α → Bool
  | raw => false
  | _ => true

/-- The cell produced by a completed initialization: `none` is an object
left with an indeterminate value (default-initialization of a type with
vacuous initialization, [dcl.init.general]). -/
def ofInit : Option α → Cell α
  | none => indeterminate
  | some v => value v

/-- A completed initialization always leaves a live object. -/
theorem isLive_ofInit (o : Option α) : (ofInit o).isLive = true := by
  cases o <;> rfl
end Cell

/-- Observable lifetime events, recorded in order, so that the order of
construction and destruction that the draft fixes (or leaves unspecified,
[specialized.algorithms.general]/2) can be stated. -/
inductive Event where
  | construct (pos : Nat)
  | destroy (pos : Nat)
  deriving Repr, DecidableEq

/-- The abstract state the algorithms of [specialized.algorithms] act on. -/
structure Mem (α : Type) where
  cells : List (Cell α)
  trace : List Event := []
  deriving Repr, DecidableEq

/-- Result of evaluating a library call: normal return, exit via an
exception, or undefined behavior because a precondition was violated
([structure.specifications]/3 "Preconditions", [defns.undefined]). -/
inductive Outcome (ε ρ : Type) where
  | returned (r : ρ)
  | threw (e : ε)
  | undefined
  deriving Repr, DecidableEq

namespace Outcome
/-- Behavior class of an outcome. -/
def behavior : Outcome ε ρ → BehaviorClass
  | undefined => .undefined
  | _ => .defined

/-- Map the returned value. -/
def map (f : ρ → σ) : Outcome ε ρ → Outcome ε σ
  | returned r => returned (f r)
  | threw e => threw e
  | undefined => undefined

theorem behavior_map (f : ρ → σ) (o : Outcome ε ρ) : (o.map f).behavior = o.behavior := by
  cases o <;> rfl
end Outcome

namespace Mem

/-- End the lifetime of the object in cell `pos` by a destructor call
([class.dtor], [basic.life]/1): the cell becomes raw storage and the
destruction is recorded. -/
def kill (m : Mem α) (pos : Nat) : Mem α :=
  { cells := m.cells.set pos .raw, trace := m.trace ++ [.destroy pos] }

/-- Destroy the objects at the given positions, in the given order. -/
def killAll (m : Mem α) (ps : List Nat) : Mem α := ps.foldl kill m

theorem kill_length (m : Mem α) (p : Nat) : (m.kill p).cells.length = m.cells.length := by
  simp [kill]

theorem killAll_length (m : Mem α) (ps : List Nat) :
    (m.killAll ps).cells.length = m.cells.length := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih => simp [killAll, List.foldl] at *; rw [ih]; exact kill_length m p

end Mem

/-- [specialized.algorithms.general]/2: when an exception is thrown, the
objects already constructed by placement *new-expression*s are destroyed
"in an unspecified order". The order is an implementation choice: any
function that returns a permutation of the constructed positions. -/
structure CleanupOrder where
  order : List Nat → List Nat
  perm : ∀ l, (order l).Perm l

/-- Destroy in order of construction: one permitted choice. -/
def CleanupOrder.forward : CleanupOrder := ⟨id, fun _ => List.Perm.refl _⟩

/-- Destroy in reverse order of construction: another permitted choice. -/
def CleanupOrder.reverse : CleanupOrder := ⟨List.reverse, fun l => List.reverse_perm l⟩

/-- [specialized.algorithms.general]/2: whatever order is chosen, exactly
the constructed objects are destroyed. -/
theorem CleanupOrder.mem_order (C : CleanupOrder) (l : List Nat) (p : Nat) :
    p ∈ C.order l ↔ p ∈ l := (C.perm l).mem_iff

/-- [specialized.algorithms.general]/2: each constructed object is destroyed
exactly as many times as it was constructed. -/
theorem CleanupOrder.length_order (C : CleanupOrder) (l : List Nat) :
    (C.order l).length = l.length := (C.perm l).length_eq

/-- `::new (voidify(*it)) T init` ([expr.new], used throughout
[specialized.algorithms]): a placement *new-expression* at position `pos`.
`init` is the outcome of the initialization: an exception, or the initial
value (`none` for an indeterminate value).

* A position outside the storage is not dereferenceable: undefined behavior
  ([iterator.requirements.general]).
* If the initialization throws, no object is created and the cell is left
  as it was (a modelling choice: the draft does not say when existing
  storage counts as reused if initialization fails).
* Otherwise the new object occupies the cell; the lifetime of any object
  previously there ends without a destructor call
  ([specialized.algorithms.general]/3, [basic.life]).

Returns the position at which the object was constructed. -/
def placementNew (pos : Nat) (init : Except ε (Option α)) (m : Mem α) : Outcome ε Nat × Mem α :=
  if pos < m.cells.length then
    match init with
    | .error e => (.threw e, m)
    | .ok v =>
      (.returned pos,
        { cells := m.cells.set pos (Cell.ofInit v), trace := m.trace ++ [.construct pos] })
  else (.undefined, m)

/-- [specialized.algorithms.general]/2: the shape shared by every loop of
[specialized.algorithms] whose body is a placement *new-expression*.
`body k` is the `k`-th iteration and returns the position of the object it
constructed. `done` are the positions constructed so far. If an iteration
throws, the objects in `done` are destroyed in the order chosen by `C`
before the exception propagates. -/
def guardedLoop (C : CleanupOrder) (body : Nat → Mem α → Outcome ε Nat × Mem α) :
    Nat → Nat → List Nat → Mem α → Outcome ε Unit × Mem α
  | 0, _, _, m => (.returned (), m)
  | n + 1, k, done, m =>
    match body k m with
    | (.returned p, m') => guardedLoop C body n (k + 1) (done ++ [p]) m'
    | (.threw e, m') => (.threw e, m'.killAll (C.order done))
    | (.undefined, m') => (.undefined, m')

/-- A loop of zero iterations has no effects. -/
theorem guardedLoop_zero (C : CleanupOrder) (body : Nat → Mem α → Outcome ε Nat × Mem α)
    (k : Nat) (done : List Nat) (m : Mem α) :
    guardedLoop C body 0 k done m = (.returned (), m) := rfl

/-! ## Exposition-only function templates ([specialized.algorithms.general]/4) -/

/-- A pointer value: the address it represents and the type it points to
([basic.compound], owning subclause). -/
structure Pointer where
  addr : Nat
  pointee : QualType

/-- [specialized.algorithms.general]/4: *`voidify`*`(T& obj)` returns
`addressof(obj)` converted to `void*`: the same address, with the pointee
type (and its cv-qualification) forgotten. -/
def voidify (p : Pointer) : Pointer :=
  { addr := p.addr, pointee := QualType.unqual (.fundamental .void) }

/-- *`voidify`* does not change the address. -/
theorem voidify_addr (p : Pointer) : (voidify p).addr = p.addr := rfl

/-- *`voidify`* yields an unqualified `void*`, also for a cv-qualified
object, which is what allows a placement *new-expression* to create const
objects. -/
theorem voidify_pointee (p : Pointer) :
    (voidify p).pointee.ty.isVoid = true ∧ (voidify p).pointee.cv = {} := ⟨rfl, rfl⟩

/-- [specialized.algorithms.general]/4: the type (`decltype(auto)`) of
*`deref-move`*`(it)`, given `decltype(*it)`: if that is an lvalue reference
type `T&` the result is `std::move(*it)`, of type `T&&`; otherwise it is
`*it` unchanged. -/
def derefMoveType : CppType → CppType
  | .reference .lvalue t => .reference .rvalue t
  | t => t

/-- Value category of a function call whose return type is `t`
([expr.call], owning subclause): lvalue for an lvalue reference to object,
xvalue for an rvalue reference to object, prvalue otherwise. -/
def callCategory : CppType → ValueCategory
  | .reference .lvalue _ => .lvalue
  | .reference .rvalue _ => .xvalue
  | _ => .prvalue

/-- [specialized.algorithms.general]/4: *`deref-move`* never yields an
lvalue: its result is always an rvalue. -/
theorem derefMove_isRvalue (t : CppType) : (callCategory (derefMoveType t)).isRvalue = true := by
  cases t with
  | reference k q => cases k <;> rfl
  | _ => rfl

/-- [specialized.algorithms.general]/4: if `*it` is not an lvalue
reference, *`deref-move`* returns `*it` as is. -/
theorem derefMoveType_of_not_lvalue (t : CppType) (h : callCategory t ≠ .lvalue) :
    derefMoveType t = t := by
  cases t with
  | reference k q => cases k <;> simp [callCategory] at h <;> rfl
  | _ => rfl

/-- [specialized.algorithms.general]/4: *`deref-move`* is idempotent on
types. -/
theorem derefMoveType_idem (t : CppType) : derefMoveType (derefMoveType t) = derefMoveType t := by
  cases t with
  | reference k q => cases k <;> rfl
  | _ => rfl

/-! ## Ranges of positions -/

/-- Whether the counted ranges `a`+\[0, `na`) and `b`+\[0, `nb`) overlap,
i.e. share a position. This is the relation used by the *Preconditions* of
[uninitialized.copy] and [uninitialized.move]. -/
def rangesOverlap (a na b nb : Nat) : Bool :=
  decide (0 < na ∧ 0 < nb ∧ a < b + nb ∧ b < a + na)

/-- `rangesOverlap` holds exactly when some position lies in both ranges. -/
theorem rangesOverlap_iff (a na b nb : Nat) :
    rangesOverlap a na b nb = true ↔ ∃ x, (a ≤ x ∧ x < a + na) ∧ (b ≤ x ∧ x < b + nb) := by
  simp only [rangesOverlap, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨max a b, ?_⟩
    omega
  · rintro ⟨x, h⟩
    omega

/-- Overlap is symmetric. -/
theorem rangesOverlap_comm (a na b nb : Nat) :
    rangesOverlap a na b nb = rangesOverlap b nb a na := by
  simp only [rangesOverlap]
  congr 1
  apply propext
  omega

/-- An empty range overlaps nothing. -/
theorem rangesOverlap_empty (a b nb : Nat) : rangesOverlap a 0 b nb = false := by
  simp [rangesOverlap]

/-- `borrowed_iterator_t<R>` ([range.dangling], owning subclause): the
iterator if `R` models `borrowed_range`, otherwise `ranges::dangling`. -/
inductive BorrowedIter where
  | iter (pos : Nat)
  | dangling
  deriving Repr, DecidableEq

/-- Convert an iterator result to `borrowed_iterator_t<R>`. -/
def borrowedIter (borrowed : Bool) (pos : Nat) : BorrowedIter :=
  if borrowed then .iter pos else .dangling

/-- A range argument `R&& r` of a range overload: `ranges::begin(r)`,
`ranges::end(r)` as positions, and whether `R` models `borrowed_range`
([range.range], owning subclause). -/
structure Range where
  first : Nat
  last : Nat
  borrowed : Bool := true
  deriving Repr, DecidableEq

/-- `counted_iterator(first, n)` ([counted.iterator], owning subclause):
an iterator `base` with a remaining count; it compares equal to
`default_sentinel` exactly when the count is zero. -/
structure CountedIter where
  base : Nat
  count : Nat
  deriving Repr, DecidableEq

namespace CountedIter
/-- `counted_iterator(i, n) == default_sentinel` iff `n == 0`
([counted.iter.cmp]). -/
def atEnd (c : CountedIter) : Bool := c.count == 0

/-- `++c`: advances the base and decrements the count ([counted.iter.nav]). -/
def next (c : CountedIter) : CountedIter := ⟨c.base + 1, c.count - 1⟩

/-- `c` advanced `k` times. -/
def advance (c : CountedIter) (k : Nat) : CountedIter := ⟨c.base + k, c.count - k⟩

/-- The range \[`counted_iterator(i, n)`, `default_sentinel`) denotes the
positions \[`i`, `i + n`). -/
def toRange (c : CountedIter) : Nat × Nat := (c.base, c.base + c.count)

theorem advance_succ (c : CountedIter) (k : Nat) : c.advance (k + 1) = (c.advance k).next := by
  simp [advance, next]; omega

/-- Advancing by the whole count reaches the sentinel. -/
theorem atEnd_advance_count (c : CountedIter) : (c.advance c.count).atEnd = true := by
  simp [advance, atEnd]
end CountedIter

end CppStd.Algorithms.Part07
