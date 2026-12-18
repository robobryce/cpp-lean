import CppStd.Core

/-!
# Order theory used by the calendar type comparisons

The calendar classes of [time.cal] declare `operator==` and `operator<=>`
returning `std::strong_ordering`, and their overviews claim that they meet
the C++17 `EqualityComparable` and `LessThanComparable` requirements.
This file gives the vocabulary to state and prove those claims:
`Ord` is `std::strong_ordering`, `SWO` is a strict weak order with a
decidable "less than", `TotalOrder` adds trichotomy, and both are closed
under lexicographic products (the shape of every `operator<=>` in [time.cal]).
-/

namespace CppStd.Time.Part03

/-- `std::strong_ordering` ([cmp.order], [cmp.strongord]): the result type of
`operator<=>`. -/
inductive Ord where
  | lt | eq | gt
  deriving Repr, DecidableEq, Inhabited

/-- `c != 0` in the draft's `operator<=>` bodies. -/
def Ord.isEq : Ord → Bool | .eq => true | _ => false

/-- `if (c != 0) return c; return d;` — the lexicographic combination used
by every `operator<=>` of [time.cal] that compares field by field. -/
def Ord.then (c d : Ord) : Ord := if c = .eq then d else c

@[simp] theorem Ord.eq_then (d : Ord) : Ord.then .eq d = d := by simp [Ord.then]
@[simp] theorem Ord.lt_then (d : Ord) : Ord.then .lt d = .lt := by simp [Ord.then]
@[simp] theorem Ord.gt_then (d : Ord) : Ord.then .gt d = .gt := by simp [Ord.then]

theorem Ord.then_assoc (a b c : Ord) : (a.then b).then c = a.then (b.then c) := by
  cases a <;> simp

/-- Incomparability under `lt`: neither `lt a b` nor `lt b a`. -/
def Incomp {α : Type} (lt : α → α → Prop) (a b : α) : Prop := ¬ lt a b ∧ ¬ lt b a

/-- A strict weak order with decidable `lt`: the content of the
`LessThanComparable` requirement ([cpp17.lessthancomparable]): `<` is
irreflexive and transitive, and incomparability is transitive. -/
structure SWO (α : Type) where
  lt : α → α → Prop
  dec : DecidableRel lt
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- Incomparability is transitive. -/
  incomp_trans : ∀ {a b c}, Incomp lt a b → Incomp lt b c → Incomp lt a c

namespace SWO

variable {α : Type} (S : SWO α)

instance : DecidableRel S.lt := S.dec

instance (a b : α) : Decidable (Incomp S.lt a b) :=
  if h : S.lt a b then isFalse fun hn => hn.1 h
  else if h' : S.lt b a then isFalse fun hn => hn.2 h'
  else isTrue ⟨h, h'⟩

theorem incomp_symm {a b : α} (h : Incomp S.lt a b) : Incomp S.lt b a := ⟨h.2, h.1⟩

/-- `a < b` and `b` incomparable with `c` implies `a < c`. -/
theorem lt_of_lt_incomp {a b c : α} (hab : S.lt a b) (hbc : Incomp S.lt b c) : S.lt a c :=
  Classical.byContradiction fun h =>
    have hca : ¬ S.lt c a := fun h' => hbc.2 (S.trans h' hab)
    have hac : Incomp S.lt a c := ⟨h, hca⟩
    (S.incomp_trans hac (S.incomp_symm hbc)).1 hab

/-- `a` incomparable with `b` and `b < c` implies `a < c`. -/
theorem lt_of_incomp_lt {a b c : α} (hab : Incomp S.lt a b) (hbc : S.lt b c) : S.lt a c :=
  Classical.byContradiction fun h =>
    have hca : ¬ S.lt c a := fun h' =>
      S.irrefl b (S.trans hbc (S.lt_of_lt_incomp h' hab))
    have hcb : Incomp S.lt c b := S.incomp_trans (S.incomp_symm ⟨h, hca⟩) hab
    hcb.2 hbc

/-- The three-way comparison derived from a strict weak order. -/
def cmp (a b : α) : Ord :=
  if S.lt a b then .lt else if S.lt b a then .gt else .eq

@[simp] theorem cmp_lt {a b : α} : S.cmp a b = .lt ↔ S.lt a b := by
  by_cases h : S.lt a b <;> by_cases h' : S.lt b a <;>
    simp [cmp, h, h'] <;> exact absurd (S.trans h h') (S.irrefl a)

@[simp] theorem cmp_gt {a b : α} : S.cmp a b = .gt ↔ S.lt b a := by
  by_cases h : S.lt a b <;> by_cases h' : S.lt b a <;>
    simp [cmp, h, h'] <;> exact absurd (S.trans h h') (S.irrefl a)

@[simp] theorem cmp_eq {a b : α} : S.cmp a b = .eq ↔ Incomp S.lt a b := by
  by_cases h : S.lt a b <;> by_cases h' : S.lt b a <;>
    simp [cmp, Incomp, h, h'] <;> exact absurd (S.trans h h') (S.irrefl a)

@[simp] theorem cmp_refl (a : α) : S.cmp a a = .eq := by
  simp [Incomp, S.irrefl]

theorem cmp_eq_symm {a b : α} (h : S.cmp a b = .eq) : S.cmp b a = .eq := by
  simp only [cmp_eq, Incomp] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Transport a strict weak order along a key function (`x < y` iff
`key x < key y`). -/
def transport {β : Type} (T : SWO β) (key : α → β) : SWO α where
  lt x y := T.lt (key x) (key y)
  dec := fun x y => inferInstanceAs (Decidable (T.lt (key x) (key y)))
  irrefl a := T.irrefl (key a)
  trans h1 h2 := T.trans h1 h2
  incomp_trans h1 h2 := T.incomp_trans h1 h2

@[simp] theorem transport_lt {β : Type} (T : SWO β) (key : α → β) (x y : α) :
    (T.transport key).lt x y ↔ T.lt (key x) (key y) := Iff.rfl

theorem transport_cmp {β : Type} (T : SWO β) (key : α → β) (x y : α) :
    SWO.cmp (T.transport key) x y = T.cmp (key x) (key y) := rfl

/-- The "less than" of the lexicographic product. -/
def ltProd {β : Type} (T : SWO β) (x y : α × β) : Prop :=
  S.lt x.1 y.1 ∨ (Incomp S.lt x.1 y.1 ∧ T.lt x.2 y.2)

instance {β : Type} (T : SWO β) : DecidableRel (S.ltProd T) := fun _x _y =>
  inferInstanceAs (Decidable (_ ∨ (Incomp _ _ _ ∧ _)))

/-- Lexicographic composition: `(a₁, b₁) < (a₂, b₂)` if `a₁ < a₂`, or if
`a₁` and `a₂` are incomparable and `b₁ < b₂`. -/
def prod {β : Type} (T : SWO β) : SWO (α × β) where
  lt := S.ltProd T
  dec := fun x y => inferInstanceAs (Decidable (_ ∨ (Incomp _ _ _ ∧ _)))
  irrefl x := by
    intro h
    cases h with
    | inl h => exact S.irrefl _ h
    | inr h => exact T.irrefl _ h.2
  trans h1 h2 := by
    cases h1 with
    | inl h1 =>
      cases h2 with
      | inl h2 => exact Or.inl (S.trans h1 h2)
      | inr h2 => exact Or.inl (S.lt_of_lt_incomp h1 h2.1)
    | inr h1 =>
      cases h2 with
      | inl h2 => exact Or.inl (S.lt_of_incomp_lt h1.1 h2)
      | inr h2 => exact Or.inr ⟨S.incomp_trans h1.1 h2.1, T.trans h1.2 h2.2⟩
  incomp_trans {x y z} h1 h2 := by
    have A : Incomp S.lt x.1 y.1 := ⟨fun h => h1.1 (Or.inl h), fun h => h1.2 (Or.inl h)⟩
    have B : Incomp S.lt y.1 z.1 := ⟨fun h => h2.1 (Or.inl h), fun h => h2.2 (Or.inl h)⟩
    have C : Incomp S.lt x.1 z.1 := S.incomp_trans A B
    have D1 : Incomp T.lt x.2 y.2 :=
      ⟨fun h => h1.1 (Or.inr ⟨A, h⟩), fun h => h1.2 (Or.inr ⟨S.incomp_symm A, h⟩)⟩
    have D2 : Incomp T.lt y.2 z.2 :=
      ⟨fun h => h2.1 (Or.inr ⟨B, h⟩), fun h => h2.2 (Or.inr ⟨S.incomp_symm B, h⟩)⟩
    have D : Incomp T.lt x.2 z.2 := T.incomp_trans D1 D2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | inl h => exact C.1 h
      | inr h => exact D.1 h.2
    · cases h with
      | inl h => exact C.2 h
      | inr h => exact D.2 h.2

/-- The comparison of a product is the lexicographic `then` of the
component comparisons. -/
theorem cmp_prod {β : Type} (T : SWO β) (x y : α × β) :
    SWO.cmp (S.prod T) x y = (S.cmp x.1 y.1).then (T.cmp x.2 y.2) := by
  show (if S.ltProd T x y then Ord.lt else if S.ltProd T y x then Ord.gt else Ord.eq) = _
  by_cases h1 : S.lt x.1 y.1
  · have h1' : ¬ S.lt y.1 x.1 := fun h => S.irrefl _ (S.trans h1 h)
    simp [SWO.cmp, ltProd, h1]
  · by_cases h1' : S.lt y.1 x.1
    · have hi : ¬ Incomp S.lt x.1 y.1 := fun h => h.2 h1'
      simp [SWO.cmp, ltProd, h1, h1', hi]
    · have i : Incomp S.lt x.1 y.1 := ⟨h1, h1'⟩
      have i' : Incomp S.lt y.1 x.1 := S.incomp_symm i
      by_cases h2 : T.lt x.2 y.2 <;> by_cases h2' : T.lt y.2 x.2 <;>
        simp [SWO.cmp, ltProd, h1, h1', i, i', h2, h2']

end SWO

/-- A total order: a strict weak order with trichotomy. The usual order on
integers is the base case of every calendar comparison. -/
structure TotalOrder (α : Type) extends SWO α where
  trich : ∀ a b, lt a b ∨ a = b ∨ lt b a

namespace TotalOrder

variable {α : Type} (S : TotalOrder α)

instance : DecidableRel S.lt := S.dec

/-- In a total order two values are incomparable exactly when equal. -/
theorem incomp_iff_eq (a b : α) : Incomp S.lt a b ↔ a = b :=
  ⟨fun h =>
    match S.trich a b with
    | Or.inl h' => absurd h' h.1
    | Or.inr (Or.inl h') => h'
    | Or.inr (Or.inr h') => absurd h' h.2,
  fun e => ⟨fun hn => S.irrefl a (e ▸ hn), fun hn => S.irrefl a (e ▸ hn)⟩⟩

/-- In a total order the three-way comparison is `.eq` exactly on equal
values: this is the `EqualityComparable` half of the claim made by the
overviews in [time.cal]. -/
@[simp] theorem cmp_eq_iff_eq (a b : α) : S.cmp a b = .eq ↔ a = b := by
  simp [incomp_iff_eq]

theorem cmp_gt_iff_lt (a b : α) : S.cmp a b = .gt ↔ S.lt b a := by simp

/-- The usual order on `int`. -/
def int : TotalOrder Int where
  lt a b := a < b
  dec := fun _ _ => inferInstance
  irrefl a := Int.lt_irrefl a
  trans h1 h2 := Int.lt_trans h1 h2
  incomp_trans {a b c} h1 h2 := by
    have e1 : a = b :=
      match Int.lt_trichotomy a b with
      | Or.inl h' => absurd h' h1.1
      | Or.inr (Or.inl h') => h'
      | Or.inr (Or.inr h') => absurd h' h1.2
    have e2 : b = c :=
      match Int.lt_trichotomy b c with
      | Or.inl h' => absurd h' h2.1
      | Or.inr (Or.inl h') => h'
      | Or.inr (Or.inr h') => absurd h' h2.2
    exact ⟨fun h => Int.lt_irrefl a (e1.trans e2 ▸ h), fun h => Int.lt_irrefl a (e1.trans e2 ▸ h)⟩
  trich a b := Int.lt_trichotomy a b

/-- Lexicographic product of total orders. -/
def prod {β : Type} (T : TotalOrder β) : TotalOrder (α × β) where
  toSWO := S.toSWO.prod T.toSWO
  trich x y := by
    match S.trich x.1 y.1 with
    | Or.inl h => exact Or.inl (Or.inl h)
    | Or.inr (Or.inl h) =>
      match T.trich x.2 y.2 with
      | Or.inl h' => exact Or.inl (Or.inr ⟨(S.incomp_iff_eq _ _).mpr h, h'⟩)
      | Or.inr (Or.inl h') => exact Or.inr (Or.inl (Prod.ext h h'))
      | Or.inr (Or.inr h') => exact Or.inr (Or.inr (Or.inr ⟨(S.incomp_iff_eq _ _).mpr h.symm, h'⟩))
    | Or.inr (Or.inr h) => exact Or.inr (Or.inr (Or.inl h))

@[simp] theorem prod_cmp {β : Type} (T : TotalOrder β) (x y : α × β) :
    SWO.cmp (S.prod T).toSWO x y = (S.cmp x.1 y.1).then (T.cmp x.2 y.2) :=
  SWO.cmp_prod S.toSWO T.toSWO x y

/-- Lexicographic comparison of a value type by two projections:
`if (f x <=> f y) != 0 return it; return g x <=> g y`. -/
def lex2 (S : TotalOrder α) (T : TotalOrder β) (f : γ → α) (g : γ → β) (x y : γ) : Ord :=
  (S.cmp (f x) (f y)).then (T.cmp (g x) (g y))

/-- The strict weak order induced by a lexicographic comparison of two
projections. -/
def lexSWO2 (S : TotalOrder α) (T : TotalOrder β) (f : γ → α) (g : γ → β) : SWO γ :=
  (S.prod T).transport (fun x => (f x, g x))

theorem lexSWO2_cmp (S : TotalOrder α) (T : TotalOrder β) (f : γ → α) (g : γ → β) (x y : γ) :
    (S.lexSWO2 T f g).cmp x y = S.lex2 T f g x y := TotalOrder.prod_cmp S T (f x, g x) (f y, g y)

@[simp] theorem lexSWO2_eq (S : TotalOrder α) (T : TotalOrder β) (f : γ → α) (g : γ → β) (x y : γ) :
    (S.lexSWO2 T f g).cmp x y = .eq ↔ f x = f y ∧ g x = g y := by
  rw [show (S.lexSWO2 T f g).cmp x y = SWO.cmp (S.prod T).toSWO ((fun x => (f x, g x)) x) ((fun x => (f x, g x)) y) from rfl]
  rw [TotalOrder.cmp_eq_iff_eq, Prod.ext_iff]

/-- Lexicographic comparison by three projections. -/
def lex3 (S : TotalOrder α) (T : TotalOrder β) (U : TotalOrder δ) (f : γ → α) (g : γ → β)
    (h : γ → δ) (x y : γ) : Ord :=
  ((S.cmp (f x) (f y)).then (T.cmp (g x) (g y))).then (U.cmp (h x) (h y))

/-- The strict weak order induced by a lexicographic comparison of three
projections. -/
def lexSWO3 (S : TotalOrder α) (T : TotalOrder β) (U : TotalOrder δ) (f : γ → α) (g : γ → β)
    (h : γ → δ) : SWO γ :=
  TotalOrder.lexSWO2 (S.prod T) U (fun x => (f x, g x)) h

theorem lexSWO3_cmp (S : TotalOrder α) (T : TotalOrder β) (U : TotalOrder δ) (f : γ → α) (g : γ → β)
    (h : γ → δ) (x y : γ) : (S.lexSWO3 T U f g h).cmp x y = S.lex3 T U f g h x y := by
  unfold lexSWO3
  rw [TotalOrder.lexSWO2_cmp]
  simp only [lex2, TotalOrder.prod_cmp, lex3]

@[simp] theorem lexSWO3_eq (S : TotalOrder α) (T : TotalOrder β) (U : TotalOrder δ) (f : γ → α)
    (g : γ → β) (h : γ → δ) (x y : γ) :
    (S.lexSWO3 T U f g h).cmp x y = .eq ↔ f x = f y ∧ g x = g y ∧ h x = h y := by
  have e : (S.lexSWO3 T U f g h).cmp x y =
      ((S.prod T).lexSWO2 U (fun x => (f x, g x)) h).cmp x y := rfl
  rw [e, TotalOrder.lexSWO2_eq]
  constructor
  · intro hf; exact ⟨(Prod.ext_iff.mp hf.1).1, (Prod.ext_iff.mp hf.1).2, hf.2⟩
  · intro hf; exact ⟨Prod.ext hf.1 hf.2.1, hf.2.2⟩

end TotalOrder

end CppStd.Time.Part03
