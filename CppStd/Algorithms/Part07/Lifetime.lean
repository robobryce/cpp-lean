import CppStd.Algorithms.Part07.Uninit

/-!
# [specialized.construct], [specialized.destroy]
-/

namespace CppStd.Algorithms.Part07

/-- The array structure of an object type, down to its non-array
elements ([dcl.array], owning subclause). Each non-array element occupies
one cell of `Mem`. -/
inductive Shape where
  | scalar
  | array (bound : Nat) (elem : Shape)
  deriving Repr, DecidableEq

/-- Number of non-array elements (cells) an object of this shape has. -/
def Shape.leaves : Shape → Nat
  | .scalar => 1
  | .array n e => n * e.leaves

mutual
/-- Shape of a possibly cv-qualified type. -/
def shapeOfQ : QualType → Option Shape
  | .mk _ t => shapeOf t
/-- Shape of a complete object type; `none` for an array of unknown
bound, which is incomplete. -/
def shapeOf : CppType → Option Shape
  | .array e (some n) => (shapeOfQ e).map (Shape.array n)
  | .array _ none => none
  | _ => some .scalar
end

/-- `is_unbounded_array_v<T>` ([meta.unary.cat], owning subclause). -/
def isUnboundedArray : CppType → Bool
  | .array _ none => true
  | _ => false

/-! ## [specialized.construct] -/

/-- The static facts about a call `construct_at(location, args...)` (or
`ranges::construct_at`) that [specialized.construct] refers to. -/
structure ConstructAtCall where
  /-- The template argument `T`. -/
  T : CppType
  /-- `sizeof...(Args)`. -/
  numArgs : Nat
  /-- Whether `::new (declval<void*>()) T(declval<Args>()...)` is
  well-formed when treated as an unevaluated operand ([expr.new],
  [dcl.init], owning subclauses). -/
  newWellFormed : Bool

namespace ConstructAtCall

/-- [specialized.construct]/1 (*Constraints*): `is_unbounded_array_v<T>` is
`false` and the placement *new-expression* is well-formed. If not
satisfied, the function does not participate in overload resolution
([structure.specifications]). -/
def constraints (c : ConstructAtCall) : Bool := !isUnboundedArray c.T && c.newWellFormed

/-- [specialized.construct]/2 (*Mandates*): if `is_array_v<T>` is `true`,
`sizeof...(Args)` is zero. -/
def mandates (c : ConstructAtCall) : Bool := !c.T.isArray || c.numArgs == 0

/-- [specialized.construct]/2 as a requirement: a selected call that
violates the *Mandates* is ill-formed. -/
def requirement (c : ConstructAtCall) : Requirement :=
  { holds := c.mandates = true, onViolation := .illFormed }

/-- [specialized.construct]/1–2: status of a program that calls the
function: `none` if the constraints are not satisfied (the overload is not
viable; nothing is said about the program), otherwise well-formed or
ill-formed according to the *Mandates*. -/
def conformance (c : ConstructAtCall) : Option Conformance :=
  if c.constraints then some (if c.mandates then .wellFormed else .illFormed) else none

/-- The two forms of initialization in [specialized.construct]/3. -/
inductive InitForm where
  /-- `::new (voidify(*location)) T[1]()`: value-initialization of the
  array. -/
  | arrayValueInit
  /-- `::new (voidify(*location)) T(std::forward<Args>(args)...)`:
  direct-initialization from the arguments. -/
  | directInit (numArgs : Nat)
  deriving Repr, DecidableEq

/-- [specialized.construct]/3 (*Effects*): which initialization
`if constexpr (is_array_v<T>)` selects. -/
def initForm (c : ConstructAtCall) : InitForm :=
  if c.T.isArray then .arrayValueInit else .directInit c.numArgs

/-- A well-formed call on an array type always value-initializes, with no
arguments ([specialized.construct]/2–3). -/
theorem array_initForm (c : ConstructAtCall) (ha : c.T.isArray = true)
    (hw : c.conformance = some .wellFormed) :
    c.initForm = .arrayValueInit ∧ c.numArgs = 0 := by
  refine ⟨by simp [initForm, ha], ?_⟩
  unfold conformance at hw
  split at hw
  · split at hw
    · rename_i hm; simpa [mandates, ha] using hm
    · cases hw
  · cases hw

/-- [specialized.construct]/1: `construct_at` never participates for an
array of unknown bound. -/
theorem unbounded_not_viable (c : ConstructAtCall) (h : isUnboundedArray c.T = true) :
    c.conformance = none := by
  simp [conformance, constraints, h]

end ConstructAtCall

/-- [specialized.construct]/3 (*Effects*, non-array case):
`return ::new (voidify(*location)) T(std::forward<Args>(args)...);`.
`init` is the outcome of that direct-initialization. Returns `location`. -/
def constructAt (location : Nat) (init : Except ε α) (m : Mem α) : Outcome ε Nat × Mem α :=
  placementNew location (init.map some) m

/-- [specialized.construct]/3 (*Effects*, array case):
`return ::new (voidify(*location)) T[1]();`: value-initializes the one
array `T`, i.e. each of its non-array elements in increasing order
([dcl.init.general]). If an element's initialization throws, the elements
already constructed are destroyed in reverse order ([except.ctor], owning
subclause). Returns `location`. -/
def constructAtArray (E : ElemType ε α) (s : Shape) (location : Nat) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  let r := constructN .reverse (fun k => (E.valueInit k).map some) location s.leaves m
  (r.1.map (fun _ => location), r.2)

/-- [specialized.construct]/3: the pointer `construct_at` returns has the
address of `location` (the *new-expression* was given
*`voidify`*`(*location)`). -/
theorem constructAt_returns (location : Nat) (init : Except ε α) (m : Mem α) (r : Nat)
    (h : (constructAt location init m).1 = .returned r) : r = location := by
  unfold constructAt placementNew at h
  split at h
  · cases init <;> simp [Except.map] at h
    exact h.symm
  · cases h

/-! ## [specialized.destroy] -/

/-- The destructor call `location->~T()` for a non-array object
([specialized.destroy]/1, second bullet): ends the lifetime of the object
in the cell. If there is no object within its lifetime there, the behavior
is undefined ([basic.life]). Destructors are assumed not to throw
(`ranges::destroy_at` requires `destructible<T>`, and a throwing destructor
is undefined behavior for the library, [res.on.functions]). -/
def destroyCell (pos : Nat) (m : Mem α) : Outcome ε Unit × Mem α :=
  match m.cells[pos]? with
  | some c => if c.isLive then (.returned (), m.kill pos) else (.undefined, m)
  | none => (.undefined, m)

/-- Destroy the objects at the given positions, in order. -/
def destroyList : List Nat → Mem α → Outcome ε Unit × Mem α
  | [], m => (.returned (), m)
  | p :: ps, m =>
    match destroyCell (ε := ε) p m with
    | (.returned _, m') => destroyList ps m'
    | r => r

/-- [specialized.destroy]/1: the sequence of destructor calls made by
`destroy_at(location)` for an object of shape `s` whose first cell is
`base`:

* if `T` is an array type, those of `destroy(begin(*location), end(*location))`,
  i.e. `destroy_at` on each element in increasing order ([specialized.destroy]/2);
* otherwise the single call `location->~T()`. -/
def destroyAtCalls : Shape → Nat → List Nat
  | .scalar, base => [base]
  | .array n e, base => (List.range n).flatMap fun i => destroyAtCalls e (base + i * e.leaves)

/-- [specialized.destroy]/2–4: the destructor calls made by the loop
`for (; n > 0; (void)++first, --n) destroy_at(addressof(*first));` over
`n` elements of shape `e` starting at cell `first`. -/
def destroyCalls (e : Shape) (first n : Nat) : List Nat :=
  (List.range n).flatMap fun i => destroyAtCalls e (first + i * e.leaves)

/-- [specialized.destroy]/1, first bullet: for an array type,
`destroy_at(location)` is equivalent to
`destroy(begin(*location), end(*location))`. -/
theorem destroyAtCalls_array (n : Nat) (e : Shape) (base : Nat) :
    destroyAtCalls (.array n e) base = destroyCalls e base n := rfl

theorem flatMap_range' (L b : Nat) (n : Nat) :
    ((List.range n).flatMap fun i => List.range' (b + i * L) L) = List.range' b (n * L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.range'_append_1, Nat.succ_mul]

/-- [specialized.destroy]/1: `destroy_at` destroys every non-array element
of the object exactly once, in increasing order of position — also for
multidimensional arrays. -/
theorem destroyAtCalls_eq (s : Shape) (base : Nat) :
    destroyAtCalls s base = List.range' base s.leaves := by
  induction s generalizing base with
  | scalar => rfl
  | array n e ih =>
    simp only [destroyAtCalls, Shape.leaves, ih]
    exact flatMap_range' e.leaves base n

/-- [specialized.destroy]/2: `destroy` destroys the elements in increasing
order. -/
theorem destroyCalls_eq (e : Shape) (first n : Nat) :
    destroyCalls e first n = List.range' first (n * e.leaves) := by
  simp only [destroyCalls, destroyAtCalls_eq]
  exact flatMap_range' e.leaves first n

section
variable {ε α : Type}

/-- [specialized.destroy]/1: `destroy_at(location)` and
`ranges::destroy_at(location)` for an object of shape `s`. -/
def destroyAt (s : Shape) (location : Nat) (m : Mem α) : Outcome ε Unit × Mem α :=
  destroyList (destroyAtCalls s location) m

/-- [specialized.destroy]/4: `destroy_n(first, n)`: the loop runs while
`n > 0`. `e` is the shape of the element type; an iterator increment
advances by one element, i.e. `e.leaves` cells. Returns the advanced
`first`. -/
def destroyN (e : Shape) (first : Nat) (n : Int) (m : Mem α) : Outcome ε Nat × Mem α :=
  let r := destroyList (ε := ε) (destroyCalls e first n.toNat) m
  (r.1.map (fun _ => first + n.toNat * e.leaves), r.2)

/-- [specialized.destroy]/3: `I ranges::destroy(I first, S last)`: the loop
`for (; first != last; ++first) destroy_at(addressof(*first)); return first;`.
`[first, last)` must be a valid range of whole elements. -/
def Ranges.destroy (e : Shape) (first last : Nat) (m : Mem α) : Outcome ε Nat × Mem α :=
  if first ≤ last ∧ 0 < e.leaves ∧ (last - first) % e.leaves = 0 then
    destroyN e first ((last - first) / e.leaves : Nat) m
  else (.undefined, m)

/-- [specialized.destroy]/2: `void destroy(first, last)`. -/
def destroy (e : Shape) (first last : Nat) (m : Mem α) : Outcome ε Unit × Mem α :=
  toVoid (Ranges.destroy e first last m)

/-- [specialized.destroy]/3: the range overload `ranges::destroy(R&& r)`. -/
def Ranges.destroyR (e : Shape) (r : Range) (m : Mem α) : Outcome ε BorrowedIter × Mem α :=
  toBorrowed r (Ranges.destroy e r.first r.last m)

/-- [specialized.destroy]/5: `ranges::destroy_n(first, n)`, equivalent to
`destroy(counted_iterator(std::move(first), n), default_sentinel).base()`
(`counted_iterator` requires `n >= 0`). -/
def Ranges.destroyN (e : Shape) (first : Nat) (n : Int) (m : Mem α) : Outcome ε Nat × Mem α :=
  if 0 ≤ n then Algorithms.Part07.destroyN e first n m else (.undefined, m)

end

/-! ### Properties -/

/-- `ranges::destroy_at`, `ranges::destroy`, `ranges::destroy_n` are
`noexcept` ([specialized.destroy]/1, /3, /5): destruction never exits via
an exception. -/
theorem destroyList_no_throw (ps : List Nat) (m : Mem α) (e : ε) :
    (destroyList (ε := ε) ps m).1 ≠ .threw e := by
  induction ps generalizing m with
  | nil => simp [destroyList]
  | cons p ps ih =>
    unfold destroyList
    cases hc : m.cells[p]? with
    | none => simp [destroyCell, hc]
    | some c =>
      cases hl : c.isLive
      · simp [destroyCell, hc, hl]
      · simp [destroyCell, hc, hl]; exact ih _

/-- The events recorded by destroying a list of positions. -/
theorem killAll_trace (ps : List Nat) (m : Mem α) :
    (m.killAll ps).trace = m.trace ++ ps.map Event.destroy := by
  induction ps generalizing m with
  | nil => simp [Mem.killAll]
  | cons p ps ih =>
    have := ih (m.kill p)
    simp only [Mem.killAll, List.foldl] at this ⊢
    rw [this]; simp [Mem.kill]

/-- [specialized.destroy]/1–5 (postcondition): if every position holds an
object within its lifetime (and no position is listed twice), destruction
returns normally, every listed cell becomes raw storage, and the
destructors run in the listed order. -/
theorem destroyList_ok (ps : List Nat) (m : Mem α)
    (hl : ∀ p ∈ ps, ∃ c, m.cells[p]? = some c ∧ c.isLive = true) (hn : ps.Nodup) :
    destroyList (ε := ε) ps m = (.returned (), m.killAll ps) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨c, hc, hlive⟩ := hl p (by simp)
    have hn' := List.nodup_cons.mp hn
    unfold destroyList
    simp only [destroyCell, hc, hlive, ↓reduceIte]
    rw [ih]
    · rfl
    · intro q hq
      obtain ⟨c', hc', hl'⟩ := hl q (by simp [hq])
      refine ⟨c', ?_, hl'⟩
      have hne : p ≠ q := fun h => hn'.1 (h ▸ hq)
      simp [Mem.kill, hne, hc']
    · exact hn'.2

/-- [specialized.destroy]/1 (postcondition of `destroy_at`): on an object
all of whose elements are alive, the destructors run once each in
increasing order of position. -/
theorem destroyAt_ok (s : Shape) (location : Nat) (m : Mem α)
    (hl : ∀ p, location ≤ p → p < location + s.leaves →
      ∃ c, m.cells[p]? = some c ∧ c.isLive = true) :
    destroyAt (ε := ε) s location m =
      (.returned (), m.killAll (List.range' location s.leaves)) := by
  unfold destroyAt
  rw [destroyAtCalls_eq]
  apply destroyList_ok
  · intro p hp
    have := List.mem_range'_1.mp hp
    exact hl p this.1 this.2
  · exact List.nodup_range' (step := 1) (by decide)

/-! ### Examples -/

/-- `int[2][3]`. -/
def int2x3 : CppType :=
  .array (.unqual (.array (.unqual (.fundamental .int)) (some 3))) (some 2)

example : shapeOf int2x3 = some (.array 2 (.array 3 .scalar)) := rfl
example : shapeOf (.array (.unqual (.fundamental .int)) none) = none := rfl
#guard (Shape.array 2 (.array 3 .scalar)).leaves = 6
#guard destroyAtCalls (.array 2 (.array 3 .scalar)) 10 = [10, 11, 12, 13, 14, 15]

-- [specialized.construct]/1: `int[]` is rejected by the constraints.
#guard (ConstructAtCall.mk (.array (.unqual (.fundamental .int)) none) 0 true).conformance = none
-- [specialized.construct]/2: `construct_at<int[3]>(p, 1)` is ill-formed.
#guard (ConstructAtCall.mk (.array (.unqual (.fundamental .int)) (some 3)) 1 true).conformance
  = some .illFormed
#guard (ConstructAtCall.mk (.array (.unqual (.fundamental .int)) (some 3)) 0 true).conformance
  = some .wellFormed
#guard (ConstructAtCall.mk (.array (.unqual (.fundamental .int)) (some 3)) 0 true).initForm
  = .arrayValueInit
#guard (ConstructAtCall.mk (.fundamental .int) 1 true).initForm = .directInit 1
#guard (ConstructAtCall.mk (.fundamental .int) 2 false).conformance = none

-- [specialized.construct]/3.
#guard constructAt 1 (.ok 42 : Except String Int) raw4 =
  (.returned 1, { cells := [.raw, .value 42, .raw, .raw], trace := [.construct 1] })
#guard constructAt 1 (.error "x" : Except String Int) raw4 = (.threw "x", raw4)
#guard constructAtArray intElem (.array 3 .scalar) 1 raw4 =
  (.returned 1, { cells := [.raw, .value 0, .value 0, .value 0],
                  trace := [.construct 1, .construct 2, .construct 3] })

/-- Four live `int` objects. -/
def live4 : Mem Int := { cells := [.value 1, .value 2, .indeterminate, .value 4] }

-- [specialized.destroy]/1.
#guard (destroyAt .scalar 2 live4 : Outcome String Unit × Mem Int) =
  (.returned (), { cells := [.value 1, .value 2, .raw, .value 4], trace := [.destroy 2] })
#guard (destroyAt (.array 2 (.array 2 .scalar)) 0 live4 : Outcome String Unit × Mem Int) =
  (.returned (), { cells := [.raw, .raw, .raw, .raw],
                   trace := [.destroy 0, .destroy 1, .destroy 2, .destroy 3] })
-- Destroying where no object lives is undefined behavior.
#guard (destroyAt .scalar 0 raw4 : Outcome String Unit × Mem Int).1 = .undefined
-- [specialized.destroy]/2–3.
#guard (destroy .scalar 1 3 live4 : Outcome String Unit × Mem Int) =
  (.returned (), { cells := [.value 1, .raw, .raw, .value 4], trace := [.destroy 1, .destroy 2] })
#guard (Ranges.destroy .scalar 1 3 live4 : Outcome String Nat × Mem Int).1 = .returned 3
#guard (Ranges.destroyR .scalar ⟨0, 4, false⟩ live4 : Outcome String BorrowedIter × Mem Int).1
  = .returned .dangling
-- Elements of type `int[2]`: each iterator step covers two cells.
#guard (Ranges.destroy (.array 2 .scalar) 0 4 live4 : Outcome String Nat × Mem Int).1 = .returned 4
-- [specialized.destroy]/4–5.
#guard (destroyN .scalar 1 2 live4 : Outcome String Nat × Mem Int).1 = .returned 3
#guard (destroyN .scalar 1 (-2) live4 : Outcome String Nat × Mem Int) = (.returned 1, live4)
#guard (Ranges.destroyN .scalar 1 (-2) live4 : Outcome String Nat × Mem Int).1 = .undefined
#guard (Ranges.destroyN .scalar 1 2 live4 : Outcome String Nat × Mem Int) =
  destroyN .scalar 1 2 live4

end CppStd.Algorithms.Part07
