import CppStd.Core

/-!
# Shared vocabulary of [alg.min.max] … [numeric.sat.cast]

The algorithms of this unit are specified over ranges with a comparator and
(implicitly) a projection. We model a range by a `List` of its elements, a
comparator by a `Bool`-valued function (`bool(invoke(comp, a, b))`) and a
projection by an ordinary function. Where the draft constrains the comparator
to be a strict weak order (`indirect_strict_weak_order`), that is the
`IsStrictWeakOrder` structure below; its consequences are proved here.
-/

namespace CppStd.Algorithms.Part06

variable {α : Type}

/-- `bool(invoke(comp, a, b))` for a comparison object `comp`. -/
abbrev Comparator (α : Type) := α → α → Bool

/-- `invoke(proj, a)` for a projection `proj`. -/
abbrev Projection (α β : Type) := α → β

/-- `invoke(comp, invoke(proj, a), invoke(proj, b))`: the comparator applied
through the projection. Each application performs two projections. -/
def compareProj (proj : Projection α β) (comp : Comparator β) : Comparator α :=
  fun a b => comp (proj a) (proj b)

/-- `ranges::less{}` / `less{}`: the default comparator. -/
def lessNat : Comparator Nat := fun a b => decide (a < b)

/-- "a and b are equivalent": neither is less than the other ([alg.sorting],
[alg.min.max]/2 "when the arguments are equivalent"). -/
def Equiv (comp : Comparator α) (a b : α) : Prop := comp a b = false ∧ comp b a = false

instance (comp : Comparator α) (a b : α) : Decidable (Equiv comp a b) := by
  unfold Equiv; infer_instance

/-- A strict weak order as required by `indirect_strict_weak_order`: irreflexive,
transitive, and incomparability is transitive. -/
structure IsStrictWeakOrder (comp : Comparator α) : Prop where
  irrefl (a : α) : comp a a = false
  trans {a b c : α} : comp a b = true → comp b c = true → comp a c = true
  /-- If `a` is equivalent to `b` and `b` to `c`, then `a` is equivalent to `c`. -/
  incomprTrans {a b c : α} : Equiv comp a b → Equiv comp b c → Equiv comp a c

namespace IsStrictWeakOrder

variable {comp : Comparator α} (H : IsStrictWeakOrder comp)

theorem equivRefl (H : IsStrictWeakOrder comp) (a : α) : Equiv comp a a :=
  ⟨IsStrictWeakOrder.irrefl H a, IsStrictWeakOrder.irrefl H a⟩

theorem equivSymm (_H : IsStrictWeakOrder comp) {a b : α} (h : Equiv comp a b) : Equiv comp b a := ⟨h.2, h.1⟩

theorem equivTrans (H : IsStrictWeakOrder comp) {a b c : α} (h₁ : Equiv comp a b) (h₂ : Equiv comp b c) :
    Equiv comp a c := IsStrictWeakOrder.incomprTrans H h₁ h₂

/-- Asymmetry: not both `a < b` and `b < a`. -/
theorem asymm (H : IsStrictWeakOrder comp) {a b : α} (h : comp a b = true) : comp b a = false := by
  cases hb : comp b a with
  | true =>
    have : comp a a = true := IsStrictWeakOrder.trans H h hb
    rw [IsStrictWeakOrder.irrefl H a] at this
    exact absurd this (by simp)
  | false => rfl

/-- Exactly one of `a < b`, `b < a`, `a ≡ b` holds. -/
theorem trichotomy (_H : IsStrictWeakOrder comp) (a b : α) :
    comp a b = true ∨ comp b a = true ∨ Equiv comp a b := by
  cases h₁ : comp a b with
  | true => exact Or.inl rfl
  | false =>
    cases h₂ : comp b a with
    | true => exact Or.inr (Or.inl rfl)
    | false => exact Or.inr (Or.inr ⟨h₁, h₂⟩)

/-- If `a ≡ b` and `c < b`, then `c < a` (the order is compatible with
equivalence). -/
theorem compatLeft (H : IsStrictWeakOrder comp) {a b c : α} (hab : Equiv comp a b)
    (h : comp c b = true) : comp c a = true := by
  cases hca : comp c a with
  | true => rfl
  | false =>
    exfalso
    have hac : comp a c = false := by
      cases hac : comp a c with
      | true =>
        have hb := IsStrictWeakOrder.trans H hac h
        rw [hab.1] at hb
        exact absurd hb (by simp)
      | false => rfl
    have hca' : Equiv comp c a := ⟨hca, hac⟩
    have hb := (IsStrictWeakOrder.incomprTrans H hca' hab).1
    rw [hb] at h
    exact absurd h (by simp)

/-- If `a ≡ b` and `a < c`, then `b < c`. -/
theorem compatRight (H : IsStrictWeakOrder comp) {a b c : α} (hab : Equiv comp a b)
    (h : comp a c = true) : comp b c = true := by
  cases hbc : comp b c with
  | true => rfl
  | false =>
    exfalso
    have hcb : comp c b = false := by
      cases hcb : comp c b with
      | true =>
        have hca : comp c a = true := compatLeft H hab hcb
        have : comp a a = true := IsStrictWeakOrder.trans H h hca
        rw [IsStrictWeakOrder.irrefl H a] at this
        exact absurd this (by simp)
      | false => rfl
    have hbc' : Equiv comp b c := ⟨hbc, hcb⟩
    have hac := (IsStrictWeakOrder.incomprTrans H hab hbc').1
    rw [hac] at h
    exact absurd h (by simp)

/-- If `a ≡ b` then `¬ (b < c)` implies `¬ (a < c)`. -/
theorem notLtOfEquivRight (H : IsStrictWeakOrder comp) {a b c : α} (hab : Equiv comp a b)
    (h : comp b c = false) : comp a c = false := by
  cases hac : comp a c with
  | true => rw [compatRight H hab hac] at h; exact absurd h (by simp)
  | false => rfl

/-- If `a ≡ b` then `¬ (c < a)` implies `¬ (c < b)`. -/
theorem notLtOfEquivLeft (H : IsStrictWeakOrder comp) {a b c : α} (hab : Equiv comp a b)
    (h : comp c a = false) : comp c b = false := by
  cases hcb : comp c b with
  | true => rw [compatLeft H hab hcb] at h; exact absurd h (by simp)
  | false => rfl

end IsStrictWeakOrder

namespace Equiv

theorem refl (comp : Comparator α) (a : α) (h : IsStrictWeakOrder comp) : Equiv comp a a :=
  h.equivRefl a

theorem symm (comp : Comparator α) {a b : α} (h : Equiv comp a b) : Equiv comp b a := ⟨h.2, h.1⟩

/-- Equivalence is transitive under a strict weak order. -/
theorem trans (comp : Comparator α) (h : IsStrictWeakOrder comp) {a b c : α}
    (h₁ : Equiv comp a b) (h₂ : Equiv comp b c) : Equiv comp a c :=
  IsStrictWeakOrder.incomprTrans h h₁ h₂

end Equiv

/-! ## Lexicographic ordering on sequences -/

/-- The specification "the sequence of elements defined by range 1 is
lexicographically less than the sequence of elements defined by range 2"
([alg.lex.comparison]/1), as a relation: `r1` is less than `r2` when at the
first position where they are not equivalent, `r1`'s element is less, or `r1`
is a proper prefix of `r2`. -/
inductive LexLess (comp : Comparator α) : List α → List α → Prop where
  /-- An empty sequence is less than any non-empty sequence ([alg.lex.comparison]/4 note). -/
  | prefix {b : α} {l : List α} : LexLess comp [] (b :: l)
  /-- First differing elements: `a < b`. -/
  | lt (a : α) (b : α) {as bs : List α} : comp a b = true → LexLess comp (a :: as) (b :: bs)
  /-- Equivalent heads: the tails decide. -/
  | equiv (a : α) (b : α) {as bs : List α} : Equiv comp a b → LexLess comp as bs →
      LexLess comp (a :: as) (b :: bs)

/-- The implementation suggested in the example of [alg.lex.comparison]/3: it
performs at most two comparisons per position. -/
def lexLess (comp : Comparator α) : List α → List α → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if comp a b then true else if comp b a then false else lexLess comp as bs

/-- Number of comparisons `lexLess comp l₁ l₂` performs. -/
def lexLessComps (comp : Comparator α) : List α → List α → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs =>
      if comp a b then 1 else if comp b a then 2 else 2 + lexLessComps comp as bs

/-- `ranges::distance(r) > 0`: the range is not empty. -/
def NonEmpty (l : List α) : Prop := l ≠ []

/-! ## Named requirements ([cpp17.*]), side effects and convertibility -/

/-- The Cpp17 named value requirements used by this unit, as explicit parameters of the
model: which copy/move operations an instantiation's value type supports. Each field is
owned by the subclause named in its docstring. -/
structure TypeCaps where
  /-- [cpp17.lessthancomparable]: `<` on the type is a strict weak ordering. -/
  lessThanComparable : Bool
  /-- [cpp17.copyconstructible]: `T u = t;` is valid and leaves `t` unchanged. -/
  copyConstructible : Bool
  /-- [cpp17.copyassignable]: `t = u;` is valid and yields `t` equal to `u`. -/
  copyAssignable : Bool
  /-- [cpp17.moveconstructible]: `T u = rv;` is valid and leaves `rv` valid but unspecified. -/
  moveConstructible : Bool
  /-- [cpp17.moveassignable]: `t = rv;` is valid; `rv` is left valid but unspecified. -/
  moveAssignable : Bool
  /-- [cpp17.defaultconstructible]: `T t;` is valid. -/
  defaultConstructible : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Every requirement satisfied; the type with full value semantics. -/
def TypeCaps.all : TypeCaps where
  lessThanComparable := true; copyConstructible := true; copyAssignable := true
  moveConstructible := true; moveAssignable := true; defaultConstructible := true

/-- [cpp17.copyconstructible] as a proposition on the capability record. -/
def CopyConstructible (c : TypeCaps) : Prop := c.copyConstructible = true
/-- [cpp17.copyassignable]. -/
def CopyAssignable (c : TypeCaps) : Prop := c.copyAssignable = true
/-- [cpp17.moveconstructible]. -/
def MoveConstructible (c : TypeCaps) : Prop := c.moveConstructible = true
/-- [cpp17.moveassignable]. -/
def MoveAssignable (c : TypeCaps) : Prop := c.moveAssignable = true
/-- [cpp17.defaultconstructible]. -/
def DefaultConstructible (c : TypeCaps) : Prop := c.defaultConstructible = true
/-- [cpp17.copyable]: copy- and move-constructible and copy- and move-assignable. -/
def Copyable (c : TypeCaps) : Prop :=
  CopyConstructible c ∧ MoveConstructible c ∧ CopyAssignable c ∧ MoveAssignable c

theorem Copyable.copyConstructible {c : TypeCaps} (h : Copyable c) : CopyConstructible c := h.1

theorem Copyable.moveConstructible {c : TypeCaps} (h : Copyable c) : MoveConstructible c := h.2.1

theorem copyable_all : Copyable TypeCaps.all := ⟨rfl, rfl, rfl, rfl⟩

/-- Side effects of an operation on its input ranges, as an explicit parameter:
[algorithm.requirements] operations may modify elements or invalidate iterators and
subranges. -/
structure OpEffects where
  /-- the operation modifies elements of the ranges it reads -/
  modifiesElements : Bool
  /-- the operation invalidates iterators or subranges into those ranges -/
  invalidatesIterators : Bool
  deriving Repr, DecidableEq, Inhabited

/-- An operation that neither modifies elements nor invalidates iterators or subranges. -/
def NonModifying (e : OpEffects) : Prop := e.modifiesElements = false ∧ e.invalidatesIterators = false

def OpEffects.none : OpEffects where
  modifiesElements := false; invalidatesIterators := false

theorem nonModifying_none : NonModifying OpEffects.none := ⟨rfl, rfl⟩

/-- [dcl.init] implicit convertibility of a value of type `β` to a value of type `α`, as an
explicit parameter: a (partial) conversion; a value converts when the conversion is defined. -/
structure Conversion (β α : Type) where
  /-- the conversion, `none` when the value is not convertible -/
  to : β → Option α
  deriving Inhabited

/-- The value `x` is convertible to `α` through `c`. -/
def ConvertibleTo (c : Conversion β α) (x : β) : Prop := ∃ y : α, c.to x = some y

/-- The identity conversion: every value converts to itself. -/
def Conversion.id : Conversion α α where
  to := some

theorem convertible_id (x : α) : ConvertibleTo Conversion.id x := ⟨x, rfl⟩

/-- An exception object thrown by a library function ([except.throw]); a placeholder for
the type of thrown values. -/
inductive Exception where
  /-- an exception object of some type -/
  | thrown
  deriving Repr, DecidableEq, Inhabited

/-- [structure.specifications]/3 Throws: `f` never exits via an exception: for every
input it returns an ordinary value. -/
def NoThrow (f : ι → Except Exception α) : Prop := ∀ i : ι, ∃ r : α, f i = Except.ok r

theorem noThrow_of_ok (f : ι → α) : NoThrow (fun i => Except.ok (f i)) := fun i => ⟨f i, rfl⟩

/-- [structure.specifications]/3: a function's behavior is defined when its preconditions
("Expects", "Mandates", "Constraints") hold, and undefined otherwise. The decidable part of
the preconditions is given as a Boolean. -/
def behaviorIf (pre : Bool) : BehaviorClass :=
  if pre then BehaviorClass.defined else BehaviorClass.undefined

theorem behaviorIf_of_holds {pre : Bool} (h : pre = true) : behaviorIf pre = BehaviorClass.defined := by
  unfold behaviorIf; rw [ite_eq_left (by simp [h])]

theorem behaviorIf_not {pre : Bool} (h : pre = false) : behaviorIf pre = BehaviorClass.undefined := by
  unfold behaviorIf; rw [ite_eq_right (by simp [h])]

/-- Writing results into an output range that may alias the input range ("`result` may be
equal to `first`"): the first `vals.length` elements are overwritten, the rest kept. -/
def writeInto (dest vals : List α) : List α := vals ++ dest.drop vals.length

theorem length_writeInto (dest vals : List α) (h : vals.length ≤ dest.length) :
    (writeInto dest vals).length = dest.length := by
  unfold writeInto
  simp only [List.length_append, List.length_drop]
  omega

theorem writeInto_eq (dest vals : List α) (h : vals.length = dest.length) : writeInto dest vals = vals := by
  unfold writeInto
  rw [List.drop_eq_nil_of_le (h ▸ Nat.le_refl vals.length), List.append_nil]

/-- `O(n)` applications of an operation ([complexity]): a count function bounded by a
constant multiple of the range length. -/
def Oof (n : Nat) (count : Nat) (k : Nat := 1) : Prop := count ≤ k * n


end CppStd.Algorithms.Part06
