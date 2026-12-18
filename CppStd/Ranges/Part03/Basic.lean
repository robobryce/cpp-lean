import CppStd.Core

/-!
# [range.nonprop.cache], [range.adaptor.helpers] and the shared model of ranges

This module holds the vocabulary used by the formalization of the range
adaptors of `source/ranges.tex` lines 4339–6638:

* a *type-level* model (`IterTag`, `RangeType`, `ViewType`) recording which
  concepts a range type models; the draft's *requires-clauses* and
  `if constexpr` selections are Boolean functions of it;
* a *value-level* model (`IterOps`, `Rng`, `Rng.Finite`) of the iterator
  operations of an underlying range, on which each adaptor's members are
  defined as (executable) functions;
* the exposition-only `non-propagating-cache` and the adaptor helpers.
-/

namespace CppStd.Ranges.Part03

/-! ## Outcomes -/

/-- Result of an operation that has preconditions: either a value, or the
class of behavior that results when a precondition is violated
([structure.specifications]/3: violating a *Preconditions* element is
undefined behavior, [defns.undefined]). -/
abbrev Outcome (α : Type) := Except BehaviorClass α

/-- The outcome of violating a precondition ([structure.specifications]). -/
def Outcome.ub {α : Type} : Outcome α := .error .undefined

/-- [defns.undefined]: Whether an outcome is a defined value. -/
def Outcome.isDefined {α : Type} : Outcome α → Bool
  | .ok _ => true
  | .error _ => false

/-! ## Type-level model -/

/-- The iterator category tags of [std.iterator.tags], which also name the
iterator concepts of [iterator.concepts] and the range refinements of
[range.refinements] (`input_range` … `contiguous_range`). -/
inductive IterTag where
  | input | forward | bidirectional | randomAccess | contiguous
  deriving DecidableEq, Repr, Inhabited

namespace IterTag

/-- Position in the inheritance chain of [std.iterator.tags]:
`contiguous_iterator_tag` derives from `random_access_iterator_tag`, which
derives from `bidirectional_iterator_tag`, and so on down to
`input_iterator_tag`. -/
def rank : IterTag → Nat
  | input => 0 | forward => 1 | bidirectional => 2 | randomAccess => 3 | contiguous => 4

/-- `derived_from<c, base>` for tag types ([concept.derived], [std.iterator.tags]). -/
def derivedFrom (c base : IterTag) : Bool := decide (base.rank ≤ c.rank)

/-- [std.iterator.tags]: the tags form a chain, so `rank` is injective. -/
theorem rank_injective : ∀ a b : IterTag, a.rank = b.rank → a = b := by
  intro a b; cases a <;> cases b <;> simp [rank]

/-- [concept.derived]: `derived_from` on tags is reflexive. -/
theorem derivedFrom_refl (a : IterTag) : a.derivedFrom a = true := by
  simp [derivedFrom]

/-- [concept.derived]: `derived_from` on tags is transitive. -/
theorem derivedFrom_trans {a b c : IterTag} (h₁ : a.derivedFrom b = true)
    (h₂ : b.derivedFrom c = true) : a.derivedFrom c = true := by
  simp [derivedFrom] at *; omega

end IterTag

/-- Compile-time facts about a range type `R` that the adaptors of
[range.adaptors] query (concepts of [range.range], [range.sized],
[range.refinements], [iterator.concepts]). Each field is the truth value of
the named concept for `R`. -/
structure RangeType where
  /-- The strongest of `input_range` … `contiguous_range` that `R` models
  ([range.refinements]). -/
  concept : IterTag
  /-- `iterator_traits<iterator_t<R>>::iterator_category`
  ([iterator.traits]); consulted only when `R` models `forward_range`. -/
  category : IterTag
  /-- `common_range<R>` ([range.refinements]). -/
  common : Bool := false
  /-- `sized_range<R>` ([range.sized]). -/
  sized : Bool := false
  /-- `approximately_sized_range<R>` ([range.approximately.sized]). -/
  approxSized : Bool := false
  /-- `sized_sentinel_for<sentinel_t<R>, iterator_t<R>>` ([iterator.concept.sizedsentinel]). -/
  sizedSentinel : Bool := false
  /-- `sized_sentinel_for<iterator_t<R>, iterator_t<R>>`. -/
  sizedIterator : Bool := false
  /-- `requires { ranges::empty(r); }` is satisfied ([range.prim.empty]). -/
  hasEmpty : Bool := false
  /-- `default_initializable<iterator_t<R>>` ([concept.default.init]). -/
  iterDefaultInit : Bool := true
  /-- `copyable<iterator_t<R>>` ([concepts.object]). -/
  iterCopyable : Bool := true
  /-- *has-arrow*`<iterator_t<R>>` ([range.utility.helpers]). -/
  iterHasArrow : Bool := false
  /-- `equality_comparable<iterator_t<R>>` ([concept.equalitycomparable]). -/
  iterEqComparable : Bool := true
  /-- `three_way_comparable<iterator_t<R>>` ([cmp.concept]). -/
  iterThreeWay : Bool := false
  /-- `indirectly_swappable<iterator_t<R>>` ([alg.req.ind.swap]). -/
  iterSwappable : Bool := false
  deriving Repr, DecidableEq

namespace RangeType

/-- `R` models the range refinement named by `t`
(`input_range`, `forward_range`, …) ([range.refinements]). -/
def models (r : RangeType) (t : IterTag) : Bool := decide (t.rank ≤ r.concept.rank)

/-- [range.refinements]: the refinements subsume one another, e.g.
`random_access_range` implies `bidirectional_range`. -/
theorem models_mono (r : RangeType) {s t : IterTag} (h : s.rank ≤ t.rank)
    (ht : r.models t = true) : r.models s = true := by
  simp [models] at *; omega

/-- [range.refinements]: Every range type in this model is at least an `input_range`. -/
theorem models_input (r : RangeType) : r.models .input = true := by
  simp [models, IterTag.rank]

end RangeType

/-- [range.view]: Compile-time facts about a view type `V` and about `const V`. -/
structure ViewType where
  /-- Facts about `V` itself. -/
  nonConst : RangeType
  /-- Facts about `const V`, when `range<const V>` is modeled. -/
  const : Option RangeType := none
  /-- *simple-view*`<V>` ([range.utility.helpers]): `const V` is a range with
  the same iterator and sentinel types as `V`. -/
  simple : Bool := false
  /-- `copy_constructible<V>` ([concept.copyconstructible]). -/
  copyConstructible : Bool := true
  /-- `default_initializable<V>` ([concept.default.init]). -/
  defaultInit : Bool := true
  /-- `convertible_to<iterator_t<V>, iterator_t<const V>>`. -/
  iterConvertibleToConst : Bool := true
  /-- `convertible_to<sentinel_t<V>, sentinel_t<const V>>`. -/
  sentConvertibleToConst : Bool := true
  deriving Repr, DecidableEq

namespace ViewType

/-- *maybe-const*`<Const, V>` ([range.utility.helpers]): `const V` if `Const`
is `true`, otherwise `V`. `none` when `const V` is not a range. -/
def maybeConst (c : Bool) (v : ViewType) : Option RangeType :=
  if c then v.const else some v.nonConst

/-- [range.utility.helpers]: *simple-view* requires `range<const R>`. -/
def WellFormed (v : ViewType) : Prop :=
  v.simple = true → v.const = some v.nonConst

end ViewType

/-! ## Value-level model -/

/-- The operations of an iterator type `I` with sentinel type `S` and
reference type `E` ([iterator.concepts]). Operations that a given iterator
concept does not provide are simply not used by the members whose
*requires-clause* excludes them. -/
structure IterOps (I S E : Type) where
  /-- `*i` ([iterator.concept.readable]). -/
  deref : I → E
  /-- `++i` ([iterator.concept.winc]). -/
  next : I → I
  /-- `--i` ([iterator.concept.bidir]). -/
  prev : I → I
  /-- `i += n` ([iterator.concept.random.access]). -/
  advance : I → Int → I
  /-- `x - y` for two iterators ([iterator.concept.sizedsentinel]). -/
  diff : I → I → Int
  /-- `s - i` for a sentinel and an iterator ([iterator.concept.sizedsentinel]). -/
  sentDiff : S → I → Int
  /-- `x == y` for two iterators ([concept.equalitycomparable]). -/
  eq : I → I → Bool
  /-- `x < y` ([iterator.concept.random.access]). -/
  lt : I → I → Bool
  /-- `x <=> y` ([cmp.concept]). -/
  cmp : I → I → Ordering
  /-- `i == s` ([iterator.concept.sentinel]). -/
  eqSent : I → S → Bool

/-- A range object: iterator operations together with the values of
`ranges::begin` and `ranges::end` ([range.access]). -/
structure Rng (I S E : Type) extends IterOps I S E where
  /-- `ranges::begin(r)` ([range.access.begin]). -/
  begin : I
  /-- `ranges::end(r)` ([range.access.end]). -/
  end_ : S

/-- Evidence that `[i, ranges::end(r))` is a valid range for the iterators
that are not equal to the sentinel: the sentinel is reachable from each by
finitely many increments ([iterator.requirements.general]/10–11,
"reachable"). `dist i` bounds the number of increments. -/
structure Rng.Finite {I S E : Type} (r : Rng I S E) where
  /-- An upper bound on the number of increments needed to reach the end. -/
  dist : I → Nat
  /-- Incrementing an iterator that is not at the end gets strictly closer. -/
  step : ∀ i, r.eqSent i r.end_ = false → dist (r.next i) < dist i

namespace Rng

variable {I S E : Type}

/-- The elements of `[i, ranges::end(r))` in order ([range.range]/1,
[iterator.requirements.general]). -/
def listFrom (r : Rng I S E) (fin : r.Finite) (i : I) : List E :=
  if h : r.eqSent i r.end_ = true then []
  else r.deref i :: listFrom r fin (r.next i)
termination_by fin.dist i
decreasing_by exact fin.step i (by simpa using h)

/-- [range.range]: The elements of the range `r`. -/
def toList (r : Rng I S E) (fin : r.Finite) : List E := r.listFrom fin r.begin

/-- `ranges::find_if(i, ranges::end(r), pred)` ([alg.find]): the first
iterator `j` in `[i, end)` for which `pred(*j)` holds, or the first iterator
equal to the end. -/
def findIf (r : Rng I S E) (fin : r.Finite) (p : E → Bool) (i : I) : I :=
  if h : r.eqSent i r.end_ = true then i
  else if p (r.deref i) then i
  else findIf r fin p (r.next i)
termination_by fin.dist i
decreasing_by exact fin.step i (by simpa using h)

/-- `ranges::find_if_not(i, ranges::end(r), pred)` ([alg.find]). -/
def findIfNot (r : Rng I S E) (fin : r.Finite) (p : E → Bool) (i : I) : I :=
  r.findIf fin (fun e => !p e) i

/-- `ranges::next(i, n, ranges::end(r))` for `n ≥ 0`
([range.iter.op.next], [range.iter.op.advance]/…: increments `i` until
`n` increments were made or `i == bound`). -/
def nextBounded (r : Rng I S E) (i : I) : Nat → I
  | 0 => i
  | n + 1 => if r.eqSent i r.end_ = true then i else nextBounded r (r.next i) n

/-- [alg.find]: `find_if` never moves away from the end. -/
theorem findIf_dist_le (r : Rng I S E) (fin : r.Finite) (p : E → Bool) (i : I) :
    fin.dist (r.findIf fin p i) ≤ fin.dist i := by
  fun_induction findIf r fin p i with
  | case1 i _ => exact Nat.le_refl _
  | case2 i _ hp => exact Nat.le_refl _
  | case3 i h hp ih =>
    have := fin.step i (by simpa using h)
    omega

/-- [alg.find]: the result of `find_if` is the end or satisfies the predicate. -/
theorem findIf_spec (r : Rng I S E) (fin : r.Finite) (p : E → Bool) (i : I) :
    r.eqSent (r.findIf fin p i) r.end_ = true ∨ p (r.deref (r.findIf fin p i)) = true := by
  fun_induction findIf r fin p i with
  | case1 i h => exact .inl h
  | case2 i h hp => exact .inr hp
  | case3 i _ hp ih => exact ih

/-- [alg.find]: the elements from the result of `find_if_not` on are what
remains after dropping the longest prefix satisfying the predicate. -/
theorem listFrom_findIfNot (r : Rng I S E) (fin : r.Finite) (p : E → Bool) (i : I) :
    r.listFrom fin (r.findIfNot fin p i) = (r.listFrom fin i).dropWhile p := by
  unfold findIfNot
  fun_induction findIf r fin (fun e => !p e) i with
  | case1 i h => rw [listFrom]; simp [h]
  | case2 i h hp =>
    rw [listFrom]; simp only [h]
    simp at hp
    simp [hp]
  | case3 i h hp ih =>
    rw [ih]
    conv => rhs; rw [listFrom]
    simp at hp
    simp [h, hp]

/-- [range.iter.op.next]: the elements from `ranges::next(i, n, end)` on are
the elements from `i` on without the first `n`. -/
theorem listFrom_nextBounded (r : Rng I S E) (fin : r.Finite) (n : Nat) (i : I) :
    r.listFrom fin (r.nextBounded i n) = (r.listFrom fin i).drop n := by
  induction n generalizing i with
  | zero => simp [nextBounded]
  | succ n ih =>
    unfold nextBounded
    by_cases h : r.eqSent i r.end_ = true
    · rw [ite_eq_left h, listFrom]; simp [h]
    · rw [ite_eq_right h, ih]
      conv => rhs; rw [listFrom]
      simp [h]

/-- [range.range]: A range backed by a list: iterators and sentinels are positions.
Positions past the end compare equal to the end sentinel. Used for the
draft's examples. -/
def ofList [Inhabited E] (l : List E) : Rng Nat Nat E where
  deref i := l.getD i default
  next i := i + 1
  prev i := i - 1
  advance i n := (i + n).toNat
  diff x y := (x : Int) - y
  sentDiff s i := (s : Int) - i
  eq x y := x == y
  lt x y := decide (x < y)
  cmp x y := compare x y
  eqSent i s := decide (s ≤ i)
  begin := 0
  end_ := l.length

/-- [range.range]: The list-backed range is finite. -/
def ofListFinite [Inhabited E] (l : List E) : (ofList l).Finite where
  dist i := l.length - i
  step i h := by simp [ofList] at h ⊢; omega

end Rng

/-! ## [range.move.wrap] (minimal local stand-in) -/

/-- *movable-box*`<T>` ([range.move.wrap]): behaves like `optional<T>`;
`none` is the valueless state reachable only through a failed assignment. -/
abbrev MovableBox (T : Type) := Option T

/-! ## [range.nonprop.cache] -/

/-- [range.nonprop.cache]/1: *non-propagating-cache*`<T>` behaves exactly like
`optional<T>` except for the listed differences; its abstract state is
therefore an optional value. -/
structure NonPropCache (T : Type) where
  /-- The contained value, if any. -/
  val : Option T
  deriving Repr, DecidableEq

namespace NonPropCache

variable {T : Type}

/-- [range.nonprop.cache]/1.1: *non-propagating-cache*`<T>` constrains its
type parameter with `is_object_v<T>`. -/
def constraint (t : CppType) : Bool := t.isObjectType

/-- The empty cache (`optional`'s default constructor, [optional.ctor]). -/
def empty : NonPropCache T := ⟨none⟩

/-- `has_value()` as for `optional` ([optional.observe]). -/
def hasValue (c : NonPropCache T) : Bool := c.val.isSome

/-- `reset()` as for `optional` ([optional.mod]). -/
def reset (_ : NonPropCache T) : NonPropCache T := ⟨none⟩

/-- [range.nonprop.cache]/1.2: the copy constructor has an empty body, so the
new object does not contain a value whatever the source contains. -/
def copyConstruct (_other : NonPropCache T) : NonPropCache T := ⟨none⟩

/-- [range.nonprop.cache]/1.3: the move constructor calls `other.reset()`.
Returns the new object and the state of `other` afterwards. -/
def moveConstruct (other : NonPropCache T) : NonPropCache T × NonPropCache T :=
  (⟨none⟩, other.reset)

/-- [range.nonprop.cache]/1.4: copy assignment: `reset()` unless
`addressof(other) == this`. Returns the new state of `*this`. -/
def copyAssign (self _other : NonPropCache T) (sameObject : Bool) : NonPropCache T :=
  if sameObject then self else self.reset

/-- [range.nonprop.cache]/1.5: move assignment: `reset(); other.reset();`.
Returns the new states of `*this` and of `other`. -/
def moveAssign (self other : NonPropCache T) : NonPropCache T × NonPropCache T :=
  (self.reset, other.reset)

/-- [range.nonprop.cache]/1.6 *Mandates*: the declaration `T t(*i);` is
well-formed for some invented variable `t`; otherwise the program is
ill-formed. `initWellFormed` is the well-formedness of that declaration. -/
def emplaceDerefMandate (initWellFormed : Prop) : Requirement :=
  { holds := initWellFormed, onViolation := .illFormed }

/-- [range.nonprop.cache]/1.6 *Effects*, *Returns*, *Throws*, *Remarks*:
*emplace-deref*`(i)` calls `reset()`, then direct-non-list-initializes the
contained value with `*i`. `init` is the result of that initialization:
either the new value or the exception it throws. Returns the new state and
either (a reference to) the new contained value or the propagated exception.
If the initialization throws, `*this` does not contain a value. -/
def emplaceDeref {ε : Type} (_self : NonPropCache T) (init : Except ε T) :
    NonPropCache T × Except ε T :=
  match init with
  | .ok v => (⟨some v⟩, .ok v)
  | .error e => (⟨none⟩, .error e)

/-- [range.nonprop.cache]/1.6 *Postconditions*: after a successful
*emplace-deref*, `*this` contains a value, and it is the returned one. -/
theorem emplaceDeref_ok {ε : Type} (c : NonPropCache T) (v : T) :
    (c.emplaceDeref (ε := ε) (.ok v)).1.hasValue = true ∧
    (c.emplaceDeref (ε := ε) (.ok v)).1.val = some v ∧
    (c.emplaceDeref (ε := ε) (.ok v)).2 = .ok v := by
  simp [emplaceDeref, hasValue]

/-- [range.nonprop.cache]/1.6 *Throws*/*Remarks*: if the initialization
throws, the exception propagates, `*this` does not contain a value and the
previous value (if any) has been destroyed. -/
theorem emplaceDeref_throws {ε : Type} (c : NonPropCache T) (e : ε) :
    (c.emplaceDeref (T := T) (.error e)).1.hasValue = false ∧
    (c.emplaceDeref (T := T) (.error e)).2 = .error e := by
  simp [emplaceDeref, hasValue]

/-- [range.nonprop.cache]/1.2–1.3: neither constructor propagates the cached
value (unlike `optional`, whose copy would contain the source's value). -/
theorem construct_empty (c : NonPropCache T) :
    c.copyConstruct.hasValue = false ∧ c.moveConstruct.1.hasValue = false ∧
    c.moveConstruct.2.hasValue = false := by
  simp [copyConstruct, moveConstruct, reset, hasValue]

/-- [range.nonprop.cache]/1.4: copy assignment from a different object
empties the target; self-assignment leaves it unchanged. -/
theorem copyAssign_spec (a b : NonPropCache T) :
    (a.copyAssign b false).hasValue = false ∧ a.copyAssign a true = a := by
  simp [copyAssign, reset, hasValue]

/-- [range.nonprop.cache]/1.5: after move assignment neither object contains
a value (this includes self-move-assignment). -/
theorem moveAssign_spec (a b : NonPropCache T) :
    (a.moveAssign b).1.hasValue = false ∧ (a.moveAssign b).2.hasValue = false := by
  simp [moveAssign, reset, hasValue]

#guard (NonPropCache.mk (some 3)).copyConstruct = (⟨none⟩ : NonPropCache Nat)
#guard ((NonPropCache.mk (some 3)).emplaceDeref (ε := Unit) (.ok 7)).1 = ⟨some 7⟩

end NonPropCache

/-! ## [range.adaptor.helpers] -/

/-- A `tuple<Ts...>` value ([tuple.tuple]), indexed by its list of element
types. -/
inductive HTuple : List Type → Type 1 where
  | nil : HTuple []
  | cons {α : Type} {αs : List Type} : α → HTuple αs → HTuple (α :: αs)

/-- A callable `F` invocable with every element type, with
`invoke_result_t<F&, T>` given by `R T` ([func.invoke]). -/
structure PolyFn (R : Type → Type) where
  /-- `invoke(f, x)`. -/
  app : {α : Type} → α → R α

/-- [range.adaptor.helpers]: *tuple-transform*`(f, t)` returns
`tuple<invoke_result_t<F&, Ts>...>(invoke(f, elements)...)`. -/
def tupleTransform {R : Type → Type} (f : PolyFn R) :
    {αs : List Type} → HTuple αs → HTuple (αs.map R)
  | [], .nil => .nil
  | _ :: _, .cons a t => .cons (f.app a) (tupleTransform f t)

/-- [range.adaptor.helpers]: *tuple-for-each*`(f, t)` invokes `f` on each
element; the fold over the comma operator sequences the invocations from the
first element to the last ([expr.comma], [temp.variadic]). `m` models the
side effects of `f`. -/
def tupleForEach {m : Type → Type} [Monad m] (f : {α : Type} → α → m Unit) :
    {αs : List Type} → HTuple αs → m Unit
  | [], .nil => pure ()
  | _ :: _, .cons a t => do f a; tupleForEach f t

/-- The number of elements of a tuple (`tuple_size`, [tuple.helper]). -/
def HTuple.size : {αs : List Type} → HTuple αs → Nat
  | [], .nil => 0
  | _ :: _, .cons _ t => t.size + 1

/-- [range.adaptor.helpers]: *tuple-transform* preserves the number of
elements. -/
theorem tupleTransform_size {R : Type → Type} (f : PolyFn R) :
    {αs : List Type} → (t : HTuple αs) → (tupleTransform f t).size = t.size
  | [], .nil => rfl
  | _ :: _, .cons _ t => by simp [tupleTransform, HTuple.size, tupleTransform_size f t]

/-- [range.adaptor.helpers]: *tuple-for-each* visits the elements in order
(here: three elements are counted in order by a state monad). -/
example :
    ((tupleForEach (m := StateM (List Nat)) (fun _ => modify fun s => s ++ [s.length])
      (HTuple.cons (1 : Nat) (.cons "a" (.cons true .nil)))).run []).2 = [0, 1, 2] := rfl

/-- [range.adaptor.helpers]: *as-lvalue*`(t)` returns `static_cast<T&>(t)`:
an lvalue ([expr.static.cast]) designating the same object, whatever the
value category of the argument. -/
def asLvalue {Obj : Type} (arg : Obj × ValueCategory) : Obj × ValueCategory :=
  (arg.1, .lvalue)

/-- [range.adaptor.helpers]: *as-lvalue* designates the same object and is
always an lvalue. -/
theorem asLvalue_spec {Obj : Type} (arg : Obj × ValueCategory) :
    (asLvalue arg).1 = arg.1 ∧ (asLvalue arg).2 = .lvalue := ⟨rfl, rfl⟩

/-- [range.adaptor.helpers]: The fold `(C<`*maybe-const*`<Const, Views>> && ...)` over a pack of view
types for a range refinement `C`; a view whose const-qualified type is not a
range does not model it. -/
def allModel (t : IterTag) (c : Bool) (views : List ViewType) : Bool :=
  views.all fun v => match v.maybeConst c with
    | some r => r.models t
    | none => false

/-- [range.adaptor.helpers]: *all-random-access*`<Const, Views...>`. -/
def allRandomAccess (c : Bool) (views : List ViewType) : Bool := allModel .randomAccess c views

/-- [range.adaptor.helpers]: *all-bidirectional*`<Const, Views...>`. -/
def allBidirectional (c : Bool) (views : List ViewType) : Bool := allModel .bidirectional c views

/-- [range.adaptor.helpers]: *all-forward*`<Const, Views...>`. -/
def allForward (c : Bool) (views : List ViewType) : Bool := allModel .forward c views

/-- [range.adaptor.helpers], [range.refinements]: *all-random-access* implies
*all-bidirectional*, which implies *all-forward*. -/
theorem allRandomAccess_imp (c : Bool) (views : List ViewType)
    (h : allRandomAccess c views = true) :
    allBidirectional c views = true ∧ allForward c views = true := by
  simp only [allRandomAccess, allBidirectional, allForward, allModel, List.all_eq_true] at *
  constructor <;> intro v hv <;> have := h v hv <;>
    cases hm : v.maybeConst c <;> simp only [hm] at this ⊢ <;>
    first | exact RangeType.models_mono _ (by decide) this | cases this

/-- [range.adaptor.helpers]: the folds are vacuously true for an empty pack
([temp.variadic]: an empty `&&` fold is `true`). -/
theorem allModel_nil (t : IterTag) (c : Bool) : allModel t c [] = true := rfl

end CppStd.Ranges.Part03
