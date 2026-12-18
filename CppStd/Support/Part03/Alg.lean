import CppStd.Support.Part03.Compare
import CppStd.Core

/-!
# [cmp.alg] Comparison algorithms

The customization point objects `strong_order`, `weak_order`, `partial_order`,
`compare_strong_order_fallback`, `compare_weak_order_fallback`,
`compare_partial_order_fallback` and the function object `compare_three_way`.

A customization point object denotes an expression that is expression-equivalent
to the first well-formed candidate in a list; an ill-formed case makes the
whole expression ill-formed (and, in the immediate context of a template
instantiation, a substitution failure). A candidate that is not well-formed is
modelled by `none`.
-/

namespace CppStd.Support.Part03

/-- A binary comparison function on `α` with results in `β`. -/
abbrev Cmp (α : Type u) (β : Type v) : Type (max u v) := α → α → β

/-- The first well-formed candidate (`some`), or `none` when all are
ill-formed. -/
def firstSome : List (Option α) → Option α
  | [] => none
  | some a :: _ => some a
  | none :: xs => firstSome xs

@[simp] theorem firstSome_nil : firstSome ([] : List (Option α)) = none := rfl

@[simp] theorem firstSome_cons_some (a : α) (xs : List (Option α)) :
    firstSome (some a :: xs) = some a := rfl

@[simp] theorem firstSome_cons_none (xs : List (Option α)) :
    firstSome (none :: xs) = firstSome xs := rfl

/-- A candidate is selected exactly when it is well-formed and every earlier
candidate is ill-formed. -/
theorem firstSome_append_some (xs : List (Option α)) (a : α) (h : firstSome xs = none) :
    firstSome (xs ++ [some a]) = some a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | some b => simp at h
    | none =>
      rw [firstSome_cons_none] at h
      show firstSome (none :: (xs ++ [some a])) = some a
      rw [firstSome_cons_none]
      exact ih h

/-- A non-empty result comes from some well-formed candidate. -/
theorem firstSome_isSome_iff {xs : List (Option α)} :
    (firstSome xs).isSome = true ↔ ∃ a, some a ∈ xs := by
  induction xs with
  | nil => simp [firstSome_nil]
  | cons x xs ih =>
    cases x with
    | some b => simp [firstSome_cons_some]
    | none =>
      rw [firstSome_cons_none, ih]
      constructor
      · rintro ⟨a, h⟩
        exact ⟨a, List.mem_cons_of_mem _ h⟩
      · rintro ⟨a, h⟩
        rcases List.mem_cons.mp h with h | h
        · exact absurd h (by simp)
        · exact ⟨a, h⟩

theorem firstSome_isSome_of_mem {xs : List (Option α)} {a : α} (h : some a ∈ xs) :
    (firstSome xs).isSome = true := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases x with
    | some b => rfl
    | none =>
      rw [firstSome_cons_none]
      rcases List.mem_cons.mp h with h' | h'
      · exact absurd h' (by simp)
      · exact ih h'

/-- The outcome of using a customization point object in the immediate
context of a template instantiation: an ill-formed case is a substitution
failure rather than a hard error. -/
inductive InstantiationOutcome where
  /-- A well-formed expression was found. -/
  | success
  /-- The ill-formed case results in a substitution failure. -/
  | substitutionFailure
  deriving Repr, DecidableEq

/-- The outcome of a customization point object whose candidate list yielded
`o`: `none` (ill-formed) is a substitution failure. -/
def outcomeOf : Option α → InstantiationOutcome
  | some _ => .success
  | none => .substitutionFailure

theorem outcomeOf_eq_substitutionFailure_iff {o : Option α} :
    outcomeOf o = InstantiationOutcome.substitutionFailure ↔ o = none := by
  cases o <;> simp [outcomeOf]

theorem outcomeOf_eq_success_iff {o : Option α} {a : α} (h : o = some a) :
    outcomeOf o = InstantiationOutcome.success := by
  rw [h]; rfl

/-! ### `compare_three_way` -/

/-- [cmp.alg]/1: `compare_three_way()(E, F)` is the expression found by
argument-dependent lookup (`adl`); if that is not well-formed, it is
expression-equivalent to `E <=> F` (`spaceship`). -/
def compareThreeWayCpo (adl spaceship : Option (Cmp α β)) : Option (Cmp α β) :=
  firstSome [adl, spaceship]

theorem compareThreeWay_adl (adl spaceship : Option (Cmp α β)) (f : α → α → β)
    (h : adl = some f) : compareThreeWayCpo adl spaceship = some f := by
  simp only [compareThreeWayCpo, h, firstSome_cons_some]

theorem compareThreeWay_spaceship (adl spaceship : Option (Cmp α β)) (f : α → α → β)
    (h : adl = none) (h' : spaceship = some f) : compareThreeWayCpo adl spaceship = some f := by
  simp only [compareThreeWayCpo, h, h', firstSome_cons_none, firstSome_cons_some]

theorem compareThreeWay_eq_none_iff (adl spaceship : Option (Cmp α β)) :
    compareThreeWayCpo adl spaceship = none ↔ adl = none ∧ spaceship = none := by
  cases adl with
  | some f => simp [compareThreeWayCpo, firstSome_cons_some, firstSome_cons_none, firstSome_nil]
  | none =>
    cases spaceship with
    | some f => simp [compareThreeWayCpo, firstSome_cons_some, firstSome_cons_none, firstSome_nil]
    | none => simp [compareThreeWayCpo, firstSome_cons_some, firstSome_cons_none, firstSome_nil]

/-! ### `strong_order`, `weak_order`, `partial_order` -/

/-- [cmp.alg]/2: `strong_order(E, F)`. `TE`, `TF` are the decayed types of
`E` and `F`; `adl` is `strong_ordering(strong_order(E, F))` as found by
ADL only; `isFloat` tells whether `T` is a floating-point type, in which case
`floatOrder` is the (unspecified, but operator- and `totalOrder`-consistent)
result; `ctw` is `compare_three_way()(E, F)` with result converted to
`strong_ordering` by `conv`. -/
def strongOrder (TE TF : Ty) [DecidableEq Ty] (adl : Option (Cmp α StrongOrdering))
    (isFloat : Ty → Bool) (floatOrder : α → α → StrongOrdering)
    (ctw : Option (Cmp α β)) (conv : β → StrongOrdering) : Option (Cmp α StrongOrdering) :=
  if TE = TF then
    firstSome [adl, if isFloat TE then some floatOrder else none,
      ctw.map (fun f e g => conv (f e g))]
  else none

/-- Ill-formed when the decayed types differ. -/
theorem strongOrder_of_ne {TE TF : Ty} [DecidableEq Ty] (h : TE ≠ TF) (adl) (isFloat) (floatOrder)
    (ctw : Option (Cmp α β)) (conv : β → StrongOrdering) :
    strongOrder TE TF adl isFloat floatOrder ctw conv = none := by
  simp only [strongOrder, if_neg h]

theorem strongOrder_adl {TE TF : Ty} [DecidableEq Ty] (h : TE = TF) (adl : Option (Cmp α StrongOrdering))
    (isFloat) (floatOrder) (ctw : Option (Cmp α β)) (conv : β → StrongOrdering) {f : α → α → StrongOrdering}
    (hf : adl = some f) : strongOrder TE TF adl isFloat floatOrder ctw conv = some f := by
  simp only [strongOrder, if_pos h, hf, firstSome_cons_some]

/-- A floating-point type with no ADL candidate uses the floating-point
ordering. -/
theorem strongOrder_float {TE TF : Ty} [DecidableEq Ty] (h : TE = TF) (isFloat : Ty → Bool)
    (floatOrder : α → α → StrongOrdering) (hfloat : isFloat TE = true) (ctw : Option (Cmp α β))
    (conv : β → StrongOrdering) : strongOrder TE TF none isFloat floatOrder ctw conv = some floatOrder := by
  simp only [strongOrder, if_pos h, firstSome_cons_none, hfloat, if_true]
  rfl

/-- Otherwise `strong_ordering(compare_three_way()(E, F))` when well-formed. -/
theorem strongOrder_ctw {TE TF : Ty} [DecidableEq Ty] (h : TE = TF) (isFloat : Ty → Bool)
    (floatOrder : α → α → StrongOrdering) (hfloat : isFloat TE = false) {ctw : Option (Cmp α β)}
    (hctw : ctw = some f) (conv : β → StrongOrdering) :
    strongOrder TE TF none isFloat floatOrder ctw conv =
      some (fun e g => conv (f e g)) := by
  simp only [strongOrder, if_pos h, firstSome_cons_none, hfloat, if_false, Option.map_some,
    firstSome_cons_some, hctw]
  rfl

/-- Ill-formed when every candidate is ill-formed. -/
theorem strongOrder_eq_none_iff {TE TF : Ty} [DecidableEq Ty] (adl : Option (Cmp α StrongOrdering))
    (isFloat : Ty → Bool) (ctw : Option (Cmp α β)) (conv : β → StrongOrdering) :
    strongOrder TE TF adl isFloat (fun _ _ => StrongOrdering.less) ctw conv = none ↔
      TE ≠ TF ∨ (adl = none ∧ isFloat TE = false ∧ ctw = none) := by
  by_cases h : TE = TF
  · subst h
    simp only [strongOrder, if_pos rfl]
    cases adl with
    | some f => simp
    | none =>
      cases isFloat TE <;> cases ctw <;> simp
  · simp only [strongOrder, if_neg h, Option.some.injEq, true_iff]
    exact Or.inl h

/-- [cmp.alg]/3: `weak_order(E, F)`: ADL; otherwise the floating-point weak
ordering when `T` is floating-point; otherwise `weak_ordering(compare_three_way()(E, F))`;
otherwise `weak_ordering(strong_order(E, F))`. -/
def weakOrder (TE TF : Ty) [DecidableEq Ty] (adl : Option (Cmp α WeakOrdering))
    (isFloat : Ty → Bool) (floatOrder : α → α → WeakOrdering)
    (ctw : Option (Cmp α β₁)) (conv₁ : β₁ → WeakOrdering)
    (strong : Option (Cmp α StrongOrdering)) (conv₂ : StrongOrdering → WeakOrdering) :
    Option (Cmp α WeakOrdering) :=
  if TE = TF then
    firstSome [adl, if isFloat TE then some floatOrder else none,
      ctw.map (fun f e g => conv₁ (f e g)), strong.map (fun f e g => conv₂ (f e g))]
  else none

theorem weakOrder_of_ne {TE TF : Ty} [DecidableEq Ty] (h : TE ≠ TF) (adl isFloat floatOrder)
    (ctw : Option (Cmp α β₁)) (conv₁) (strong) (conv₂) : weakOrder TE TF adl isFloat floatOrder ctw conv₁ strong conv₂ = none := by
  simp only [weakOrder, if_neg h]

theorem weakOrder_adl {TE TF : Ty} [DecidableEq Ty] (h : TE = TF) (adl : Option (Cmp α WeakOrdering))
    (isFloat floatOrder) (ctw : Option (Cmp α β₁)) (conv₁) (strong) (conv₂) {f : Cmp α WeakOrdering}
    (hf : adl = some f) : weakOrder TE TF adl isFloat floatOrder ctw conv₁ strong conv₂ = some f := by
  simp only [weakOrder, if_pos h, hf, firstSome_cons_some]

/-- The last fallback is `weak_ordering(strong_order(E, F))`. -/
theorem weakOrder_strong {TE TF : Ty} [DecidableEq Ty] (h : TE = TF) (isFloat : Ty → Bool)
    (floatOrder : α → α → WeakOrdering) (hfloat : isFloat TE = false)
    {ctw : Option (Cmp α β₁)} (hctw : ctw = none) (conv₁) {strong : Option (Cmp α StrongOrdering)}
    (hs : strong = some g) (conv₂ : StrongOrdering → WeakOrdering) :
    weakOrder TE TF none isFloat floatOrder ctw conv₁ strong conv₂ =
      some (fun e f => conv₂ (g e f)) := by
  simp only [weakOrder, if_pos h, hfloat, hctw, hs]
  simp

/-- [cmp.alg]/4: `partial_order(E, F)`: ADL; otherwise
`partial_ordering(compare_three_way()(E, F))`; otherwise
`partial_ordering(weak_order(E, F))`. -/
def partialOrder (TE TF : Ty) [DecidableEq Ty] (adl : Option (Cmp α PartialOrdering))
    (ctw : Option (Cmp α β₁)) (conv₁ : β₁ → PartialOrdering)
    (weak : Option (Cmp α WeakOrdering)) (conv₂ : WeakOrdering → PartialOrdering) :
    Option (Cmp α PartialOrdering) :=
  if TE = TF then
    firstSome [adl, ctw.map (fun f e g => conv₁ (f e g)), weak.map (fun f e g => conv₂ (f e g))]
  else none

theorem partialOrder_of_ne {TE TF : Ty} [DecidableEq Ty] (h : TE ≠ TF) (adl) (ctw : Option (Cmp α β₁))
    (conv₁) (weak) (conv₂) : partialOrder TE TF adl ctw conv₁ weak conv₂ = none := by
  simp only [partialOrder, if_neg h]

theorem partialOrder_adl {TE TF : Ty} [DecidableEq Ty] (h : TE = TF) (adl : Option (Cmp α PartialOrdering))
    (ctw : Option (Cmp α β₁)) (conv₁) (weak) (conv₂) {f : Cmp α PartialOrdering} (hf : adl = some f) :
    partialOrder TE TF adl ctw conv₁ weak conv₂ = some f := by
  simp only [partialOrder, if_pos h, hf, firstSome_cons_some]

/-- The last fallback is `partial_ordering(weak_order(E, F))`. -/
theorem partialOrder_weak {TE TF : Ty} [DecidableEq Ty] (h : TE = TF) {ctw : Option (Cmp α β₁)}
    (hctw : ctw = none) (conv₁) {weak : Option (Cmp α WeakOrdering)} (hw : weak = some g)
    (conv₂ : WeakOrdering → PartialOrdering) :
    partialOrder TE TF none ctw conv₁ weak conv₂ = some (fun e f => conv₂ (g e f)) := by
  simp only [partialOrder, if_pos h, hctw, hw]
  simp

/-- [cmp.alg]/3–4: `partial_order` falls back to `weak_order`, which falls back
to `strong_order`; with every ADL and `compare_three_way` candidate ill-formed
and a non-floating-point type, the result is the chain of conversions. -/
theorem partialOrder_strong_chain {TE TF : Ty} [DecidableEq Ty] (h : TE = TF) {g : α → α → StrongOrdering}
    (conv₂ : StrongOrdering → WeakOrdering) (conv₃ : WeakOrdering → PartialOrdering) :
    partialOrder TE TF (β₁ := PartialOrdering) none none (fun _ => PartialOrdering.unordered)
      (some (fun e f => conv₂ (g e f))) conv₃ =
      some (fun e f => conv₃ (conv₂ (g e f))) := by
  rw [partialOrder_weak h rfl (fun (x : PartialOrdering) => PartialOrdering.unordered)
    (weak := some (fun e f => conv₂ (g e f))) rfl conv₃]

/-! ### The fallback customization point objects -/

/-- Construction of a comparison category value from an `Ord`, so that the
fallbacks can be stated for `strong_ordering` and `weak_ordering` alike. -/
class CmpOrd (Cat : Type) where
  ofOrd : Ord → Cat

instance : CmpOrd PartialOrdering := ⟨PartialOrdering.ofOrd⟩
instance : CmpOrd WeakOrdering := ⟨WeakOrdering.ofOrd⟩
instance : CmpOrd StrongOrdering := ⟨StrongOrdering.ofOrd⟩

/-- `E == F ? equal : E < F ? less : greater`, for either `strong_ordering`
(`Cat = StrongOrdering`) or `weak_ordering` (`Cat = WeakOrdering`); the
operands are the values `e`, `f` of the single evaluation of `E` and `F`. -/
def fallbackOrder [CmpOrd Cat] (eq lt : Cmp α Bool) (e f : α) : Cat :=
  if eq e f then CmpOrd.ofOrd Ord.equal else if lt e f then CmpOrd.ofOrd Ord.less else CmpOrd.ofOrd Ord.greater

/-- [cmp.alg]/5: `compare_strong_order_fallback(E, F)`: `strong_order(E, F)`
if well-formed; otherwise, if `E == F` and `E < F` are well-formed and
boolean-testable, the conditional expression; otherwise ill-formed. -/
def compareStrongOrderFallback (TE TF : Ty) [DecidableEq Ty]
    (strong : Option (Cmp α StrongOrdering)) (eq lt : Option (Cmp α Bool)) :
    Option (Cmp α StrongOrdering) :=
  if TE = TF then
    strong.orElse (fun _ => eq.bind (fun e => lt.map (fun l => fallbackOrder (Cat := StrongOrdering) e l)))
  else none

/-- [cmp.alg]/6: `compare_weak_order_fallback(E, F)`. -/
def compareWeakOrderFallback (TE TF : Ty) [DecidableEq Ty]
    (weak : Option (Cmp α WeakOrdering)) (eq lt : Option (Cmp α Bool)) :
    Option (Cmp α WeakOrdering) :=
  if TE = TF then
    weak.orElse (fun _ => eq.bind (fun e => lt.map (fun l => fallbackOrder (Cat := WeakOrdering) e l)))
  else none

/-- [cmp.alg]/7: `E == F ? equivalent : E < F ? less : F < E ? greater : unordered`. -/
def fallbackPartialOrder {α : Type u} (eq lt : Cmp α Bool) (e f : α) : PartialOrdering :=
  if eq e f then CmpOrd.ofOrd Ord.equal else if lt e f then CmpOrd.ofOrd Ord.less
  else if lt f e then CmpOrd.ofOrd Ord.greater else PartialOrdering.unordered

/-- [cmp.alg]/7: `compare_partial_order_fallback(E, F)`. -/
def comparePartialOrderFallback (TE TF : Ty) [DecidableEq Ty]
    (part : Option (Cmp α PartialOrdering)) (eq lt : Option (Cmp α Bool)) :
    Option (Cmp α PartialOrdering) :=
  if TE = TF then
    part.orElse (fun _ => eq.bind (fun e => lt.map (fun l => fallbackPartialOrder e l)))
  else none

theorem compareStrongOrderFallback_of_ne {α : Type u} {TE TF : Ty} [DecidableEq Ty] (h : TE ≠ TF) (strong : Option (Cmp α StrongOrdering)) (eq lt : Option (Cmp α Bool)) :
    compareStrongOrderFallback TE TF strong eq lt = none := by
  simp only [compareStrongOrderFallback, if_neg h]

theorem compareStrongOrderFallback_strong {α : Type u} {TE TF : Ty} [DecidableEq Ty] (h : TE = TF)
    (strong : Option (Cmp α StrongOrdering)) {f : Cmp α StrongOrdering} (hf : strong = some f)
    (eq lt : Option (Cmp α Bool)) :
    compareStrongOrderFallback TE TF strong eq lt = some f := by
  simp only [compareStrongOrderFallback, if_pos h, hf, Option.orElse]

theorem compareStrongOrderFallback_fallback {α : Type u} {TE TF : Ty} [DecidableEq Ty] (h : TE = TF)
    (strong : Option (Cmp α StrongOrdering)) (hstrong : strong = none) {e l : Cmp α Bool}
    (eq lt : Option (Cmp α Bool)) (he : eq = some e) (hl : lt = some l) :
    compareStrongOrderFallback TE TF strong eq lt = some (fallbackOrder (Cat := StrongOrdering) e l) := by
  simp only [compareStrongOrderFallback, if_pos h, hstrong, Option.orElse_none, he, hl,
    Option.bind_some, Option.map_some]

/-- `E == F` holds: the result is `equal`. -/
theorem fallbackOrder_eq {e l : Cmp α Bool} {x y : α} (hx : e x y = true) :
    (fallbackOrder (Cat := StrongOrdering) e l x y) = StrongOrdering.ofOrd Ord.equal := by
  simp only [fallbackOrder, if_pos hx]
  rfl

theorem fallbackOrder_lt {e l : Cmp α Bool} {x y : α} (hx : e x y = false) (hy : l x y = true) :
    (fallbackOrder (Cat := StrongOrdering) e l x y) = StrongOrdering.ofOrd Ord.less := by
  simp only [fallbackOrder]
  rw [if_neg (fun h => Bool.eq_false_iff.mp hx h |>.elim), if_pos hy]
  rfl

theorem fallbackOrder_gt {e l : Cmp α Bool} {x y : α} (hx : e x y = false) (hy : l x y = false) :
    (fallbackOrder (Cat := StrongOrdering) e l x y) = StrongOrdering.ofOrd Ord.greater := by
  simp only [fallbackOrder]
  rw [if_neg (fun h => Bool.eq_false_iff.mp hx h |>.elim),
    if_neg (fun h => Bool.eq_false_iff.mp hy h |>.elim)]
  rfl

theorem fallbackPartialOrder_unordered {α : Type u} {e l : Cmp α Bool} {x y : α} (hx : e x y = false)
    (hy : l x y = false) (hy' : l y x = false) : fallbackPartialOrder e l x y = PartialOrdering.unordered := by
  simp only [fallbackPartialOrder]
  rw [if_neg (fun h => Bool.eq_false_iff.mp hx h |>.elim), if_neg (fun h => Bool.eq_false_iff.mp hy h |>.elim),
    if_neg (fun h => Bool.eq_false_iff.mp hy' h |>.elim)]

theorem fallbackPartialOrder_gt {α : Type u} {e l : Cmp α Bool} {x y : α} (hx : e x y = false)
    (hy : l x y = false) (hy' : l y x = true) : fallbackPartialOrder e l x y = CmpOrd.ofOrd Ord.greater := by
  simp only [fallbackPartialOrder]
  rw [if_neg (fun h => Bool.eq_false_iff.mp hx h |>.elim), if_neg (fun h => Bool.eq_false_iff.mp hy h |>.elim),
    if_pos hy']

/-- Every fallback result is a valid category value. -/
theorem fallbackOrder_valid {α : Type u} {e l : Cmp α Bool} (x y : α) :
    (fallbackOrder (Cat := StrongOrdering) e l x y).Valid := by
  cases h : e x y <;> cases h' : l x y <;>
    simp only [fallbackOrder, h, h', if_true, if_false, Bool.false_eq_true]
  all_goals exact StrongOrdering.valid_ofOrd _

theorem fallbackPartialOrder_valid {α : Type u} {e l : Cmp α Bool} (x y : α) :
    (fallbackPartialOrder e l x y).Valid := by
  cases h : e x y <;> cases h' : l x y <;> cases h'' : l y x <;>
    simp only [fallbackPartialOrder, h, h', h'', if_true, if_false, Bool.false_eq_true]
  all_goals first
    | exact PartialOrdering.valid_unordered
    | exact PartialOrdering.valid_ofOrd _

/-- `E` and `F` are evaluated once: the result is the value of the conditional
on the operand values, independent of how many times it is inspected. -/
theorem compareStrongOrderFallback_apply {α : Type u} {TE TF : Ty} [DecidableEq Ty] (h : TE = TF)
    (strong : Option (Cmp α StrongOrdering)) (hstrong : strong = none) {e l : Cmp α Bool}
    (eq lt : Option (Cmp α Bool)) (he : eq = some e) (hl : lt = some l) (x y : α) :
    (compareStrongOrderFallback TE TF strong eq lt).map (fun f => f x y) = some (fallbackOrder e l x y) := by
  rw [compareStrongOrderFallback_fallback h strong hstrong eq lt he hl, Option.map_some]

/-! ### Floating-point orderings and substitution failures -/

/-- The value classes of an IEC 60559 binary floating-point format, in the
order used by `weak_order`'s equivalence classes ([cmp.alg]/3): all negative
NaNs, negative infinity, each normal negative value, each subnormal negative
value, both zeros, each subnormal positive value, each normal positive value,
positive infinity, all positive NaNs. -/
inductive FloatClass where
  /-- Negative NaN values (one equivalence class). -/
  | negNaN
  /-- Negative infinity. -/
  | negInf
  /-- Normal negative values (one class per value). -/
  | negNormal
  /-- Subnormal negative values (one class per value). -/
  | negSubnormal
  /-- Both zero values. -/
  | zero
  /-- Subnormal positive values. -/
  | posSubnormal
  /-- Normal positive values. -/
  | posNormal
  /-- Positive infinity. -/
  | posInf
  /-- Positive NaN values (one equivalence class). -/
  | posNaN
  deriving Repr, DecidableEq

/-- Rank of a class in the `weak_order` equivalence-class order. -/
def FloatClass.rank : FloatClass → Nat
  | .negNaN => 0
  | .negInf => 1
  | .negNormal => 2
  | .negSubnormal => 3
  | .zero => 4
  | .posSubnormal => 5
  | .posNormal => 6
  | .posInf => 7
  | .posNaN => 8

/-- An abstract IEC 60559 value: its class, its sign bit and a non-negative
magnitude/payload key. -/
structure IEEEValue where
  /-- The value class. -/
  cls : FloatClass
  /-- The sign bit (distinguishes `-0` from `+0`, negative from positive NaNs). -/
  negative : Bool
  /-- Magnitude (finite values) or payload (NaNs). -/
  mag : Nat
  deriving Repr

/-- Whether the value is a NaN. -/
def IEEEValue.isNaN (a : IEEEValue) : Bool :=
  a.cls == .negNaN || a.cls == .posNaN

/-- The signed numerical key of a non-NaN value: subnormal magnitudes are
scaled into `[1, 2045]`, normal magnitudes start at `2046`, infinities are
beyond every finite key. -/
def IEEEValue.signedKey : IEEEValue → Int
  | ⟨.negInf, _, _⟩ => -(2 ^ 28)
  | ⟨.negNormal, _, m⟩ => -(2046 + m)
  | ⟨.negSubnormal, _, m⟩ => -(m + 1)
  | ⟨.zero, _, _⟩ => 0
  | ⟨.posSubnormal, _, m⟩ => m + 1
  | ⟨.posNormal, _, m⟩ => 2046 + m
  | ⟨.posInf, _, _⟩ => 2 ^ 28
  | _ => 0

/-- Well-formedness of an abstract value: finite magnitudes are bounded so that
subnormal, normal and infinite ranges are disjoint, and infinities and zeros
carry no magnitude. -/
def IEEEValue.WF (a : IEEEValue) : Prop :=
  (a.cls = .negSubnormal ∨ a.cls = .posSubnormal → a.mag < 2045) ∧
  (a.cls = .negNormal ∨ a.cls = .posNormal → a.mag < 2 ^ 27) ∧
  (a.cls = .negInf ∨ a.cls = .posInf ∨ a.cls = .zero → a.mag = 0)

/-- `operator<` on floating-point values: false if either operand is NaN,
otherwise determined by the numerical key. -/
def ieeeLt (a b : IEEEValue) : Bool :=
  !a.isNaN && !b.isNaN && decide (a.signedKey < b.signedKey)

/-- `operator==`: false if either operand is NaN, otherwise equality of keys
(so `-0 == +0`). -/
def ieeeEq (a b : IEEEValue) : Bool :=
  !a.isNaN && !b.isNaN && decide (a.signedKey = b.signedKey)

/-- The key of the `totalOrder` operation ([cmp.alg]/2, for
`numeric_limits<T>::is_iec559`): lexicographic on the class rank and a
within-class offset. Negative finite values and negative NaNs are ordered by
decreasing magnitude/payload, `-0` precedes `+0`, positive values and
positive NaNs by increasing magnitude/payload. -/
def IEEEValue.totalKey (a : IEEEValue) : Nat × Int :=
  (a.cls.rank,
    match a.cls with
    | .negNaN => -(a.mag : Int)
    | .negNormal => -(a.mag : Int)
    | .negSubnormal => -(a.mag : Int)
    | .zero => if a.negative then 0 else 1
    | .posSubnormal => a.mag
    | .posNormal => a.mag
    | .posNaN => a.mag
    | _ => 0)

/-- The order of two integers as an `Ord`. -/
def intOrd (x y : Int) : Ord :=
  if x < y then .less else if y < x then .greater else .equal

theorem intOrd_lt_iff {x y : Int} : intOrd x y = .less ↔ x < y := by
  by_cases h : x < y
  · simp only [intOrd, if_pos h]; exact ⟨fun _ => h, fun _ => trivial⟩
  · simp only [intOrd, if_neg h]
    split
    · rename_i h'; constructor <;> intro hc <;> first | exact absurd hc (by decide) | omega
    · rename_i h'; constructor <;> intro hc <;> first | exact absurd hc (by decide) | omega

theorem intOrd_eq_iff {x y : Int} : intOrd x y = .equal ↔ x = y := by
  by_cases h : x < y
  · simp only [intOrd, if_pos h]; constructor <;> intro hc <;> first | exact absurd hc (by decide) | omega
  · simp only [intOrd, if_neg h]
    by_cases h' : y < x
    · simp only [if_pos h']; constructor <;> intro hc <;> first | exact absurd hc (by decide) | omega
    · simp only [if_neg h']
      constructor
      · intro _; omega
      · intro _; trivial

theorem intOrd_gt_iff {x y : Int} : intOrd x y = .greater ↔ x > y := by
  by_cases h : x < y
  · simp only [intOrd, if_pos h]; constructor <;> intro hc <;> first | exact absurd hc (by decide) | omega
  · simp only [intOrd, if_neg h]
    by_cases h' : y < x
    · simp only [if_pos h']; exact ⟨fun _ => h', fun _ => trivial⟩
    · simp only [if_neg h']; constructor <;> intro hc <;> first | exact absurd hc (by decide) | omega

/-- Lexicographic order on keys: by class rank, then by within-class offset. -/
def keyOrd (p q : Nat × Int) : Ord :=
  if p.1 < q.1 then .less
  else if q.1 < p.1 then .greater
  else intOrd p.2 q.2

theorem keyOrd_trichotomy (p q : Nat × Int) :
    keyOrd p q = .less ∨ keyOrd p q = .equal ∨ keyOrd p q = .greater := by
  by_cases h1 : p.1 < q.1
  · simp only [keyOrd, if_pos h1]; exact Or.inl trivial
  · by_cases h2 : q.1 < p.1
    · simp only [keyOrd, if_neg h1, if_pos h2]; exact Or.inr (Or.inr trivial)
    · simp only [keyOrd, if_neg h1, if_neg h2]
      by_cases h3 : p.2 < q.2
      · exact Or.inl (intOrd_lt_iff.2 h3)
      · by_cases h4 : q.2 < p.2
        · exact Or.inr (Or.inr (intOrd_gt_iff.2 h4))
        · exact Or.inr (Or.inl (intOrd_eq_iff.2 (by omega)))

theorem keyOrd_refl (p : Nat × Int) : keyOrd p p = .equal := by
  simp only [keyOrd, if_neg (by omega : ¬ p.1 < p.1), if_neg (by omega : ¬ p.1 < p.1)]
  exact intOrd_eq_iff.2 rfl

theorem keyOrd_antisymm (p q : Nat × Int) (h : keyOrd p q = .less) : keyOrd q p = .greater := by
  by_cases h1 : p.1 < q.1
  · simp only [keyOrd, if_neg (by omega : ¬ q.1 < p.1), if_pos h1]
  · by_cases h2 : q.1 < p.1
    · simp only [keyOrd, if_neg h1, if_pos h2] at h; exact absurd h (by decide)
    · simp only [keyOrd, if_neg h1, if_neg h2] at h
      have hlt := intOrd_lt_iff.1 h
      simp only [keyOrd, if_neg h2, if_neg h1]
      exact intOrd_gt_iff.2 (by omega)

/-- The `totalOrder` strong ordering of IEC 60559 values. -/
def ieeeTotalOrder (a b : IEEEValue) : Ord := keyOrd a.totalKey b.totalKey

theorem ieeeTotalOrder_trichotomy (a b : IEEEValue) : keyOrd a.totalKey b.totalKey = .less ∨
    keyOrd a.totalKey b.totalKey = .equal ∨ keyOrd a.totalKey b.totalKey = .greater :=
  keyOrd_trichotomy _ _

theorem ieeeTotalOrder_refl (a : IEEEValue) : ieeeTotalOrder a a = .equal := keyOrd_refl _

theorem ieeeTotalOrder_antisymm (a b : IEEEValue) (h : ieeeTotalOrder a b = .less) :
    ieeeTotalOrder b a = .greater := keyOrd_antisymm _ _ h

set_option maxRecDepth 20000 in
/-- [cmp.alg]/2: for well-formed non-NaN values, `totalOrder` is consistent
with the ordering observed by the comparison operators: whenever `a < b`
(rewritten to signed keys by `ieeeLt_consistent`) `totalOrder` yields `less`,
and whenever it yields `equal` the values compare equal (the converse fails
only for `-0` and `+0`, which compare equal while `totalOrder` orders `-0`
first). -/
theorem ieeeTotalOrder_consistent (a b : IEEEValue) (ha : a.WF) (hb : b.WF)
    (hna : a.isNaN = false) (hnb : b.isNaN = false) :
    (a.signedKey < b.signedKey → ieeeTotalOrder a b = .less) ∧
    (ieeeTotalOrder a b = .equal → a.signedKey = b.signedKey) ∧
    (b.signedKey < a.signedKey → ieeeTotalOrder a b = .greater) := by
  obtain ⟨c₁, n₁, m₁⟩ := a
  obtain ⟨c₂, n₂, m₂⟩ := b
  obtain ⟨ha₁, ha₂, ha₃⟩ := ha
  obtain ⟨hb₁, hb₂, hb₃⟩ := hb
  cases c₁ <;> cases c₂ <;>
    first
    | (case zero.zero =>
        cases n₁ <;> cases n₂ <;>
        simp only [ieeeTotalOrder, keyOrd, IEEEValue.totalKey, FloatClass.rank, IEEEValue.signedKey,
          intOrd_lt_iff, intOrd_eq_iff, intOrd_gt_iff] <;> first | trivial | omega)
    | (simp [ieeeTotalOrder, keyOrd, IEEEValue.totalKey, FloatClass.rank, IEEEValue.signedKey,
      IEEEValue.isNaN] at * <;>
    (try exact absurd hna (by decide)) <;>
    (try exact absurd hnb (by decide)) <;>
    (try simp only [intOrd_lt_iff, intOrd_eq_iff, intOrd_gt_iff] at *) <;>
    first
    | omega
    | (constructor <;> (intro h <;> omega))
    | (intro h <;> omega)
    | trivial
    | rfl)
/-- `operator<` on well-formed non-NaN values is exactly the order of the
signed keys. -/
theorem ieeeLt_consistent (a b : IEEEValue) (hna : a.isNaN = false) (hnb : b.isNaN = false) :
    ieeeLt a b = true ↔ a.signedKey < b.signedKey := by
  simp [ieeeLt, hna, hnb]

/-- `operator==` on non-NaN values is equality of the signed keys. -/
theorem ieeeEq_consistent (a b : IEEEValue) (hna : a.isNaN = false) (hnb : b.isNaN = false) :
    ieeeEq a b = true ↔ a.signedKey = b.signedKey := by
  simp [ieeeEq, hna, hnb]

/-- [cmp.alg]/3: the `weak_order` equivalence classes of floating-point values:
ordered from lesser to greater, with all NaNs of one sign together and both
zeros together. -/
def ieeeWeakOrder (a b : IEEEValue) : Ord :=
  if a.cls.rank < b.cls.rank then .less
  else if b.cls.rank < a.cls.rank then .greater
  else .equal

/-- The weak ordering of an IEC 60559 type is consistent with its comparison
operators and with `strong_order`: a strict total order implies the weak
order is not reversed, and equality implies equivalence. -/
theorem ieeeWeakOrder_of_total_lt (a b : IEEEValue) (h : ieeeTotalOrder a b = .less) :
    ieeeWeakOrder a b = .less ∨ ieeeWeakOrder a b = .equal := by
  obtain ⟨c₁, n₁, m₁⟩ := a
  obtain ⟨c₂, n₂, m₂⟩ := b
  cases c₁ <;> cases c₂ <;>
    simp [ieeeTotalOrder, keyOrd, IEEEValue.totalKey, FloatClass.rank, ieeeWeakOrder] at h ⊢ <;>
    first
    | (exact absurd h (by decide))
    | (exfalso; exact absurd h (by decide))
    | simp
    | decide
    | omega

theorem ieeeWeakOrder_of_total_eq (a b : IEEEValue) (h : ieeeTotalOrder a b = .equal) :
    ieeeWeakOrder a b = .equal := by
  obtain ⟨c₁, n₁, m₁⟩ := a
  obtain ⟨c₂, n₂, m₂⟩ := b
  cases c₁ <;> cases c₂ <;>
    simp [ieeeTotalOrder, keyOrd, IEEEValue.totalKey, FloatClass.rank, ieeeWeakOrder] at h ⊢ <;>
    first
    | (exact absurd h (by decide))
    | (exfalso; exact absurd h (by decide))
    | simp
    | decide
    | omega

theorem ieeeWeakOrder_trichotomy (a b : IEEEValue) :
    ieeeWeakOrder a b = .less ∨ ieeeWeakOrder a b = .equal ∨ ieeeWeakOrder a b = .greater := by
  simp only [ieeeWeakOrder]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-- A floating-point type with `numeric_limits<T>::is_iec559 == true` supplies
a `strong_order` consistent with `totalOrder`: the customization point object
then yields a valid, total ordering on its values. -/
structure Iec559Type (α : Type u) where
  /-- The abstract value of each element of the type. -/
  toIEEE : α → IEEEValue
  /-- Every abstract value is realized. -/
  surjective : ∀ v, ∃ x, toIEEE x = v
  /-- Distinct abstract values are distinct elements. -/
  injective : ∀ x y, toIEEE x = toIEEE y → x = y

/-- The `strong_order` of an IEC 60559 type: `totalOrder` lifted along
`toIEEE`. -/
def iec559StrongOrder (T : Iec559Type α) (x y : α) : StrongOrdering :=
  StrongOrdering.ofOrd (ieeeTotalOrder (T.toIEEE x) (T.toIEEE y))

theorem iec559StrongOrder_trichotomy (T : Iec559Type α) (x y : α) :
    iec559StrongOrder T x y = .less ∨ iec559StrongOrder T x y = .equivalent ∨
      iec559StrongOrder T x y = .greater := by
  simp only [iec559StrongOrder, ieeeTotalOrder]
  rcases ieeeTotalOrder_trichotomy (T.toIEEE x) (T.toIEEE y) with h | h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inr (Or.inl rfl)
  · rw [h]; exact Or.inr (Or.inr rfl)

/-- [cmp.alg]/1-3: for each customization point object, an ill-formed case
(that is, `none`) in the immediate context of an instantiation is a
substitution failure. -/
theorem strongOrder_substitution_failure (TE TF : Ty) [DecidableEq Ty]
    (adl : Option (Cmp α StrongOrdering)) (isFloat : Ty → Bool) (floatOrder : α → α → StrongOrdering)
    {ctw : Option (Cmp α β)} (conv : β → StrongOrdering)
    (h : strongOrder TE TF adl isFloat floatOrder ctw conv = none) :
    outcomeOf (strongOrder TE TF adl isFloat floatOrder ctw conv) =
      InstantiationOutcome.substitutionFailure := outcomeOf_eq_substitutionFailure_iff.2 h

theorem weakOrder_substitution_failure (TE TF : Ty) [DecidableEq Ty]
    (adl : Option (Cmp α WeakOrdering)) (isFloat : Ty → Bool) (floatOrder : α → α → WeakOrdering)
    {ctw : Option (Cmp α β₁)} (conv₁ : β₁ → WeakOrdering)
    (strong : Option (Cmp α StrongOrdering)) (conv₂ : StrongOrdering → WeakOrdering)
    (h : weakOrder TE TF adl isFloat floatOrder ctw conv₁ strong conv₂ = none) :
    outcomeOf (weakOrder TE TF adl isFloat floatOrder ctw conv₁ strong conv₂) =
      InstantiationOutcome.substitutionFailure := outcomeOf_eq_substitutionFailure_iff.2 h

theorem partialOrder_substitution_failure (TE TF : Ty) [DecidableEq Ty]
    (adl : Option (Cmp α PartialOrdering)) {ctw : Option (Cmp α β₁)} (conv₁ : β₁ → PartialOrdering)
    (weak : Option (Cmp α WeakOrdering)) (conv₂ : WeakOrdering → PartialOrdering)
    (h : partialOrder TE TF adl ctw conv₁ weak conv₂ = none) :
    outcomeOf (partialOrder TE TF adl ctw conv₁ weak conv₂) =
      InstantiationOutcome.substitutionFailure := outcomeOf_eq_substitutionFailure_iff.2 h

end CppStd.Support.Part03
