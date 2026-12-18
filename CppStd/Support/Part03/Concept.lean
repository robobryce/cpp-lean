import CppStd.Support.Part03.Alg

/-!
# [cmp.concept] Concepts `three_way_comparable` and `three_way_comparable_with`
-/

namespace CppStd.Support.Part03

/-- Operations of a comparison category type with literal `0`: the six
comparison operators and `operator<=>` with `0` on either side. -/
class CmpCatOps (Cat : Type) where
  /-- `c == 0`. -/
  eq0 : Cat → Bool
  /-- `c != 0`. -/
  ne0 : Cat → Bool
  /-- `c < 0`. -/
  lt0 : Cat → Bool
  /-- `c > 0`. -/
  gt0 : Cat → Bool
  /-- `c <= 0`. -/
  le0 : Cat → Bool
  /-- `c >= 0`. -/
  ge0 : Cat → Bool
  /-- `(c <=> 0)`. -/
  fwd : Cat → Cat
  /-- `(0 <=> c)`. -/
  rev : Cat → Cat

instance partialOrderingCmpOps : CmpCatOps PartialOrdering where
  eq0 := PartialOrdering.eq0
  ne0 := fun v => !PartialOrdering.eq0 v
  lt0 := PartialOrdering.lt0
  gt0 := PartialOrdering.gt0
  le0 := PartialOrdering.le0
  ge0 := PartialOrdering.ge0
  fwd := PartialOrdering.spaceshipLeft
  rev := PartialOrdering.spaceshipRight

instance weakOrderingCmpOps : CmpCatOps WeakOrdering where
  eq0 := WeakOrdering.eq0
  ne0 := fun v => !WeakOrdering.eq0 v
  lt0 := WeakOrdering.lt0
  gt0 := WeakOrdering.gt0
  le0 := WeakOrdering.le0
  ge0 := WeakOrdering.ge0
  fwd := WeakOrdering.spaceshipLeft
  rev := WeakOrdering.spaceshipRight

instance strongOrderingCmpOps : CmpCatOps StrongOrdering where
  eq0 := StrongOrdering.eq0
  ne0 := fun v => !StrongOrdering.eq0 v
  lt0 := StrongOrdering.lt0
  gt0 := StrongOrdering.gt0
  le0 := StrongOrdering.le0
  ge0 := StrongOrdering.ge0
  fwd := StrongOrdering.spaceshipLeft
  rev := StrongOrdering.spaceshipRight

/-- [cmp.concept]/1: `T` and `U` are *partially-ordered-with* by a set of
two-way comparison expressions: the expressions have the same defined and, on
that defined, the reversed forms are equal to their forwards counterparts. -/
structure TwoWay (T U : Type) where
  /-- `t < u`. -/
  lt : T → U → Bool
  /-- `t > u`. -/
  gt : T → U → Bool
  /-- `t <= u`. -/
  le : T → U → Bool
  /-- `t >= u`. -/
  ge : T → U → Bool
  /-- `u < t`. -/
  ltR : U → T → Bool
  /-- `u > t`. -/
  gtR : U → T → Bool
  /-- `u <= t`. -/
  leR : U → T → Bool
  /-- `u >= t`. -/
  geR : U → T → Bool
  /-- The common defined of `t < u`, `t > u`, `t <= u`, `t >= u`. -/
  defined : T → U → Bool
  /-- The defined of the reversed expressions. -/
  definedR : U → T → Bool

/-- [cmp.concept]/1: `partially-ordered-with` semantic requirements. -/
def PartiallyOrderedWith (o : TwoWay T U) : Prop :=
  (∀ t u, o.defined t u = o.definedR u t) ∧
    ∀ t u, o.defined t u = true →
      o.lt t u = o.gtR u t ∧ o.gt t u = o.ltR u t ∧ o.le t u = o.geR u t ∧ o.ge t u = o.leR u t

/-- The defined is common: the reversed expressions are defined on exactly the
pairs where the forwards ones are. -/
theorem PartiallyOrderedWith.domain_symm {o : TwoWay T U} (h : PartiallyOrderedWith o) (t : T) (u : U) :
    o.definedR u t = o.defined t u := (h.1 t u).symm

/-- The six comparison expressions of `three_way_comparable_with<T, U, Cat>`
applied to `t` and `u`. -/
structure ThreeWayExprs (T U Cat : Type) [CmpCatOps Cat] where
  /-- `t <=> u`. -/
  spaceship : T → U → Cat
  /-- `t == u`. -/
  eq : T → U → Bool
  /-- `t != u`. -/
  ne : T → U → Bool
  /-- `t < u`. -/
  lt : T → U → Bool
  /-- `t > u`. -/
  gt : T → U → Bool
  /-- `t <= u`. -/
  le : T → U → Bool
  /-- `t >= u`. -/
  ge : T → U → Bool
  /-- `u <=> t` (the reversed three-way comparison). -/
  spaceshipR : U → T → Cat

/-- [cmp.concept]/3: `three_way_comparable_with<T, U, Cat>` semantic
requirements: the six expressions agree with the category's operators on
`t <=> u`; `(t <=> u) <=> 0` equals `0 <=> (u <=> t)`; and the comparison is
preserved when converting `t` and `u` to a common reference type `C`. -/
structure ThreeWayComparableWith (T U Cat C : Type) [CmpCatOps Cat] where
  /-- The expressions. -/
  e : ThreeWayExprs T U Cat
  /-- `CONVERT_TO_LVALUE<C>(t)`. -/
  conv : T → C
  /-- `CONVERT_TO_LVALUE<C>(u)`. -/
  convU : U → C
  /-- Equality of two `T` values, used to express "distinct objects". -/
  eqT : T → T → Bool
  /-- Equality of two `U` values. -/
  eqU : U → U → Bool
  /-- `operator==` on the category. -/
  eqCat : Cat → Cat → Bool
  /-- `t2 <=> u2` on the common reference type. -/
  spaceshipC : C → C → Cat
  /-- Bullet (1). -/
  agrees : ∀ t u, CmpCatOps.eq0 (e.spaceship t u) = e.eq t u ∧ CmpCatOps.ne0 (e.spaceship t u) = e.ne t u ∧
    CmpCatOps.lt0 (e.spaceship t u) = e.lt t u ∧ CmpCatOps.gt0 (e.spaceship t u) = e.gt t u ∧
    CmpCatOps.le0 (e.spaceship t u) = e.le t u ∧ CmpCatOps.ge0 (e.spaceship t u) = e.ge t u
  /-- Bullet (2.1): `(t <=> u) <=> 0` equals `0 <=> (u <=> t)`. -/
  reverses : ∀ t u, CmpCatOps.fwd (e.spaceship t u) = CmpCatOps.rev (e.spaceshipR u t)
  /-- Bullet (2.2): for distinct but equal values, the comparison is the
  same after conversion to the common reference type. -/
  converts : ∀ t u t2 u2, eqT t t2 = true → eqU u u2 = true →
    eqCat (e.spaceship t u) (spaceshipC (conv t2) (convU u2)) = true

/-- [cmp.concept]/4: `three_way_comparable<T>` is `three_way_comparable_with<T, T, Cat>`
with `C = T`, identity conversions, and additionally requires `T` to model
`totally_ordered` when `Cat` is convertible to `strong_ordering`. -/
def TotallyOrdered (eq lt : T → T → Bool) : Prop :=
  (∀ t, eq t t = true) ∧ (∀ t u, eq t u = eq u t) ∧ (∀ t, lt t t = false) ∧
    (∀ t u v, lt t u = true → lt u v = true → lt t v = true) ∧
    (∀ t u, lt t u = true ∨ eq t u = true ∨ lt u t = true) ∧
    (∀ t u, lt t u = true → eq t u = false)

/-- A category type whose values convert to `strong_ordering`. -/
class ConvertsToStrongOrdering (Cat : Type) where
  toStrong : Cat → StrongOrdering

instance : ConvertsToStrongOrdering StrongOrdering := ⟨id⟩

/-- `three_way_comparable<T>` as the `with`-form on `T` plus the
`totally_ordered` requirement. -/
structure ThreeWayComparable (T Cat : Type) [CmpCatOps Cat] extends
    ThreeWayComparableWith T T Cat T where
  /-- Bullet (8): if `Cat` converts to `strong_ordering`, `T` models
  `totally_ordered`. -/
  totallyOrdered : ∀ inst : ConvertsToStrongOrdering Cat, TotallyOrdered e.eq e.lt

/-- Bullet (8) specialized to a category with a conversion to
`strong_ordering`: `three_way_comparable<T>` implies `T` is totally ordered. -/
theorem ThreeWayComparable.totally_ordered' {T Cat : Type} [CmpCatOps Cat]
    [inst : ConvertsToStrongOrdering Cat] (h : ThreeWayComparable T Cat) :
    TotallyOrdered h.e.eq h.e.lt := h.totallyOrdered inst

/-- A comparison category type is *total* when every value is one of `lt0`,
`eq0`, `gt0`. -/
def CmpCatTotal (Cat : Type) [CmpCatOps Cat] : Prop :=
  ∀ c : Cat, CmpCatOps.lt0 c = true ∨ CmpCatOps.eq0 c = true ∨ CmpCatOps.gt0 c = true

theorem CmpCatTotal_strong_ordering (v : StrongOrdering) (h : v.Valid) :
    StrongOrdering.lt0 v = true ∨ StrongOrdering.eq0 v = true ∨ StrongOrdering.gt0 v = true := by
  rcases StrongOrdering.valid_cases v h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem CmpCatTotal_weak_ordering (v : WeakOrdering) (h : v.Valid) :
    WeakOrdering.lt0 v = true ∨ WeakOrdering.eq0 v = true ∨ WeakOrdering.gt0 v = true := by
  rcases WeakOrdering.valid_cases v h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- [cmp.concept]/2: on a total category, `three_way_comparable_with` gives
the trichotomy `t < u`, `t == u`, `t > u`. -/
theorem ThreeWayComparableWith.trichotomy {T U Cat : Type} [CmpCatOps Cat]
    (h : ThreeWayComparableWith T U Cat C)
    (htotal : ∀ t u, CmpCatOps.lt0 (h.e.spaceship t u) = true ∨
      CmpCatOps.eq0 (h.e.spaceship t u) = true ∨ CmpCatOps.gt0 (h.e.spaceship t u) = true)
    (t : T) (u : U) :
    h.e.lt t u = true ∨ h.e.eq t u = true ∨ h.e.gt t u = true := by
  obtain ⟨heq, _, hlt, hgt, _, _⟩ := h.agrees t u
  rcases htotal t u with hc | hc | hc
  · left; rw [← hlt, hc]
  · right; left; rw [← heq, hc]
  · right; right; rw [← hgt, hc]

/-- Laws of a comparison category under `0 <=> c`: the reversal swaps
`<` with `>` and `<=` with `>=`, and `c <=> 0` is `c`. -/
structure RevLaws (Cat : Type) [CmpCatOps Cat] : Type where
  /-- The well-formed values on which the laws hold. -/
  Valid : Cat → Prop
  /-- `(c <=> 0) = c`. -/
  fwd_id : ∀ c : Cat, CmpCatOps.fwd c = c
  /-- Reversal is an involution on valid values. -/
  rev_rev : ∀ c : Cat, Valid c → CmpCatOps.rev (CmpCatOps.rev c) = c
  /-- Reversal swaps the operators on valid values. -/
  rev_swap : ∀ c : Cat, Valid c → CmpCatOps.lt0 (CmpCatOps.rev c) = CmpCatOps.gt0 c ∧
    CmpCatOps.gt0 (CmpCatOps.rev c) = CmpCatOps.lt0 c ∧ CmpCatOps.le0 (CmpCatOps.rev c) = CmpCatOps.ge0 c ∧
    CmpCatOps.ge0 (CmpCatOps.rev c) = CmpCatOps.le0 c

/-- The `with`-form on `T` implies the two-way expressions are partially ordered
with themselves ([cmp.concept]/1): `t < u` is `u > t`, `t <= u` is `u >= t`. -/
theorem ThreeWayComparableWith.partiallyOrderedWith {T : Type} {Cat : Type} [CmpCatOps Cat]
    (hlaws : RevLaws Cat) (h : ThreeWayComparableWith T T Cat C)
    (hvalid : ∀ t u, hlaws.Valid (h.e.spaceship t u))
    (hsr : ∀ u t, h.e.spaceshipR u t = h.e.spaceship u t) :
    PartiallyOrderedWith
      (⟨h.e.lt, h.e.gt, h.e.le, h.e.ge, fun u t => h.e.lt u t, fun u t => h.e.gt u t,
        fun u t => h.e.le u t, fun u t => h.e.ge u t, fun _ _ => true, fun _ _ => true⟩ : TwoWay T T) := by
  have hrev : ∀ t u, h.e.spaceship t u = CmpCatOps.rev (h.e.spaceship u t) := by
    intro t u; rw [← hsr u t, ← h.reverses t u, hlaws.fwd_id]
  refine ⟨fun _ _ => rfl, fun t u _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨_, _, hlt, _, _, _⟩ := h.agrees t u
    obtain ⟨_, _, _, hgt', _, _⟩ := h.agrees u t
    show h.e.lt t u = h.e.gt u t
    rw [← hlt, ← hgt', hrev t u, (hlaws.rev_swap _ (hvalid u t)).1]
  · obtain ⟨_, _, _, hgt, _, _⟩ := h.agrees t u
    obtain ⟨_, _, hlt', _, _, _⟩ := h.agrees u t
    show h.e.gt t u = h.e.lt u t
    rw [← hgt, ← hlt', hrev t u, (hlaws.rev_swap _ (hvalid u t)).2.1]
  · obtain ⟨_, _, _, _, hle, _⟩ := h.agrees t u
    obtain ⟨_, _, _, _, _, hge'⟩ := h.agrees u t
    show h.e.le t u = h.e.ge u t
    rw [← hle, ← hge', hrev t u, (hlaws.rev_swap _ (hvalid u t)).2.2.1]
  · obtain ⟨_, _, _, _, _, hge⟩ := h.agrees t u
    obtain ⟨_, _, _, _, hle', _⟩ := h.agrees u t
    show h.e.ge t u = h.e.le u t
    rw [← hge, ← hle', hrev t u, (hlaws.rev_swap _ (hvalid u t)).2.2.2]

/-- The comparison expressions on `Ord` given by its total order. -/
def ordExprs : ThreeWayExprs Ord Ord StrongOrdering where
  spaceship := fun a b => StrongOrdering.ofOrd (Ord.ofSign (Ord.int a - Ord.int b))
  spaceshipR := fun b a => StrongOrdering.ofOrd (Ord.ofSign (Ord.int b - Ord.int a))
  eq := fun a b => decide (a = b)
  ne := fun a b => !decide (a = b)
  lt := fun a b => decide (Ord.int a < Ord.int b)
  gt := fun a b => decide (Ord.int b < Ord.int a)
  le := fun a b => !decide (Ord.int b < Ord.int a)
  ge := fun a b => !decide (Ord.int a < Ord.int b)

theorem Ord.int_inj {a b : Ord} (h : Ord.int a = Ord.int b) : a = b := by
  cases a <;> cases b <;> simp_all [Ord.int]

/-- Bullet (8): `Ord` is totally ordered under `ordExprs`. -/
theorem ordExprs_totallyOrdered : TotallyOrdered ordExprs.eq ordExprs.lt := by
  refine ⟨fun a => by simp [ordExprs], fun a b => by simp [ordExprs, eq_comm], fun a => by simp [ordExprs], ?_,
    ?_, ?_⟩
  · intro a b c h1 h2
    cases a <;> cases b <;> cases c <;>
      first | decide | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · intro a b; cases a <;> cases b <;> decide
  · intro a b h; cases a <;> cases b <;> first | decide | exact absurd h (by decide)

/-- The category operators on the values produced by `ordExprs`. -/
theorem ord_spaceship_total (a b : Ord) :
    CmpCatOps.lt0 (ordExprs.spaceship a b) = true ∨ CmpCatOps.eq0 (ordExprs.spaceship a b) = true ∨
    CmpCatOps.gt0 (ordExprs.spaceship a b) = true := by
  cases a <;> cases b <;> decide

/-- `Ord` models `three_way_comparable` with `strong_ordering`. -/
def ordComparable : ThreeWayComparable Ord StrongOrdering where
  e := ordExprs
  conv := id
  convU := id
  eqT := fun a b => decide (a = b)
  eqU := fun a b => decide (a = b)
  eqCat := fun v w => v.eq w
  spaceshipC := ordExprs.spaceship
  agrees := by
    intro a b
    cases a <;> cases b <;> decide
  reverses := by
    intro a b
    cases a <;> cases b <;> decide
  converts := by
    intro a b a2 b2 h1 h2
    simp only [ordExprs, decide_eq_true_eq] at h1 h2
    subst h1; subst h2
    simp [StrongOrdering.eq]
  totallyOrdered := fun _ => ordExprs_totallyOrdered

/-- [cmp.concept]/2 applied to the canonical model: trichotomy on `Ord`. -/
theorem ord_trichotomy (a b : Ord) :
    ordExprs.lt a b = true ∨ ordExprs.eq a b = true ∨ ordExprs.gt a b = true :=
  ordComparable.toThreeWayComparableWith.trichotomy ord_spaceship_total a b

/-- The category `strong_ordering` satisfies the reversal laws on its valid
values. -/
def strongOrderingRevLaws : RevLaws StrongOrdering where
  Valid := StrongOrdering.Valid
  fwd_id := fun _ => rfl
  rev_rev := fun v hv => StrongOrdering.spaceshipRight_involution v hv
  rev_swap := fun v hv => by
    rcases StrongOrdering.valid_cases v hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

/-- The canonical model is partially ordered with itself ([cmp.concept]/1). -/
theorem ord_partiallyOrderedWith :
    PartiallyOrderedWith
      (⟨ordExprs.lt, ordExprs.gt, ordExprs.le, ordExprs.ge, fun u t => ordExprs.lt u t,
        fun u t => ordExprs.gt u t, fun u t => ordExprs.le u t, fun u t => ordExprs.ge u t,
        fun _ _ => true, fun _ _ => true⟩ : TwoWay Ord Ord) :=
  ordComparable.toThreeWayComparableWith.partiallyOrderedWith strongOrderingRevLaws
    (fun a b => StrongOrdering.valid_ofOrd _) (fun _ _ => rfl)

end CppStd.Support.Part03
