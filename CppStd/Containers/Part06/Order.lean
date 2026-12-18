import CppStd.Core

/-!
# Comparison objects and key equivalence

The orderings used by the associative containers of clause [associative].
[associative.reqmts.general] (outside this unit) says that `Compare` induces a
strict weak ordering on `Key`, and defines "equivalence of keys". Those notions
are defined here in the form the four container classes of this unit use.
-/

namespace CppStd.Containers.Part06

/-! ## Strict weak orderings -/

/-- A comparison object ([associative.reqmts.general]/2): `Compare` induces a
strict weak ordering on `Key`. `lt x y` is `comp(x, y)`. -/
structure Compare (Key : Type) where
  /-- `comp(x, y)` -/
  lt : Key → Key → Bool
  /-- Irreflexive. -/
  irrefl : ∀ k, lt k k = false
  /-- Transitive. -/
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  /-- Incomparability is transitive (the "weak" part). -/
  incompar : ∀ a b c, lt a b = false → lt b a = false → lt b c = false →
    lt c b = false → lt a c = false ∧ lt c a = false

namespace Compare

variable (c : Compare Key)

/-- [associative.reqmts.general]/3: keys `k1` and `k2` are *equivalent* if
`comp(k1, k2) == false && comp(k2, k1) == false`. -/
def Equiv (a b : Key) : Prop := c.lt a b = false ∧ c.lt b a = false

theorem lt_not_lt {a b : Key} (h : c.lt a b = true) : c.lt b a = false := by
  cases hb : c.lt b a with
  | false => rfl
  | true => exact absurd (c.trans a b a h hb) (by simp [c.irrefl a])

theorem equiv_refl (a : Key) : c.Equiv a a := ⟨c.irrefl a, c.irrefl a⟩

theorem equiv_symm {a b : Key} (h : c.Equiv a b) : c.Equiv b a := ⟨h.2, h.1⟩

theorem equiv_trans {a b d : Key} (h₁ : c.Equiv a b) (h₂ : c.Equiv b d) : c.Equiv a d :=
  c.incompar a b d h₁.1 h₁.2 h₂.1 h₂.2

/-- Trichotomy: exactly one of `a < b`, `b < a`, `a ~ b` holds. -/
theorem trichotomy (a b : Key) :
    c.lt a b = true ∨ c.lt b a = true ∨ c.Equiv a b := by
  cases h₁ : c.lt a b with
  | true => exact Or.inl rfl
  | false =>
    cases h₂ : c.lt b a with
    | true => exact Or.inr (Or.inl rfl)
    | false => exact Or.inr (Or.inr ⟨h₁, h₂⟩)

theorem equiv_of_not_lt {a b : Key} (h₁ : c.lt a b = false) (h₂ : c.lt b a = false) :
    c.Equiv a b := ⟨h₁, h₂⟩

/-- If `a < b` and `b ~ d` then `a < d`. -/
theorem lt_of_lt_equiv {a b d : Key} (h : c.lt a b = true) (e : c.Equiv b d) :
    c.lt a d = true := by
  cases hd : c.lt a d with
  | true => rfl
  | false =>
    exfalso
    cases hda : c.lt d a with
    | true =>
      -- d < a < b contradicts b ~ d
      have hdb : c.lt d b = true := c.trans d a b hda h
      rw [e.2] at hdb
      exact absurd hdb (by decide)
    | false =>
      -- a ~ d and d ~ b, so a ~ b, contradicting a < b
      have hab := (c.incompar a d b hd hda e.2 e.1).1
      rw [hab] at h
      exact absurd h (by decide)

/-- If `a ~ b` and `b < d` then `a < d`. -/
theorem lt_of_equiv_lt {a b d : Key} (e : c.Equiv a b) (h : c.lt b d = true) :
    c.lt a d = true := by
  cases hd : c.lt a d with
  | true => rfl
  | false =>
    exfalso
    cases hda : c.lt d a with
    | true =>
      -- d < a and a ~ b give d < b, contradicting b < d
      have hdb : c.lt d b = true := c.lt_of_lt_equiv hda e
      rw [c.lt_not_lt h] at hdb
      exact absurd hdb (by decide)
    | false =>
      -- a ~ d (and a ~ b), so b ~ d, contradicting b < d
      have hbd := (c.incompar b a d e.2 e.1 hd hda).1
      rw [hbd] at h
      exact absurd h (by decide)

/-- The "less than or equivalent" preorder: `!comp(b, a)`. -/
def LE (a b : Key) : Prop := c.lt b a = false

theorem le_refl (a : Key) : c.LE a a := c.irrefl a

theorem le_trans {a b d : Key} (h₁ : c.LE a b) (h₂ : c.LE b d) : c.LE a d := by
  cases hda : c.lt d a with
  | false => exact hda
  | true =>
    exfalso
    cases hbd : c.lt b d with
    | true =>
      have hba := c.trans b d a hbd hda
      rw [h₁] at hba
      exact absurd hba (by decide)
    | false =>
      have hba : c.lt b a = true := c.lt_of_equiv_lt (Key := Key) ⟨hbd, h₂⟩ hda
      rw [h₁] at hba
      exact absurd hba (by decide)

theorem le_total (a b : Key) : c.LE a b ∨ c.LE b a := by
  cases h : c.lt a b with
  | false => exact Or.inr h
  | true => exact Or.inl (c.lt_not_lt h)

/-- A strict weak ordering induces an ordering on pairs by the first component:
`value_compare` of [associative.reqmts] ("an ordering relation on pairs
induced by the first component"). -/
def induced (c : Compare Key) (T : Type) : Compare (Key × T) where
  lt x y := c.lt x.1 y.1
  irrefl := by intro k; exact c.irrefl k.1
  trans := by intro a b d; exact c.trans a.1 b.1 d.1
  incompar := by intro a b d; exact c.incompar a.1 b.1 d.1

end Compare

/-! ## Lookup keys -/

/-- An object looked up in a sorted sequence of `α`: `less e` is `comp(e, x)`
and `greater e` is `comp(x, e)` for an element `e`. The fields state that the
probe is consistent with the strict weak ordering, which is what makes binary
search in the sequence sound. A key `x` gives `keyProbe c x`; a key-like object
of another type gives one through a `HeteroKey`. -/
structure Probe (c : Compare α) where
  /-- `comp(e, x)` -/
  less : α → Bool
  /-- `comp(x, e)` -/
  greater : α → Bool
  /-- If `a ≤ b` and `b < x` then `a < x`. -/
  less_mono : ∀ a b, c.lt b a = false → less b = true → less a = true
  /-- If `a ≤ b` and `x < a` then `x < b`. -/
  greater_mono : ∀ a b, c.lt b a = false → greater a = true → greater b = true
  /-- `e < x` excludes `x < e`. -/
  not_both : ∀ e, less e = true → greater e = false
  /-- If `e ~ x` and `e < b` then `x < b`. -/
  middle_lt : ∀ a b, less a = false → greater a = false → c.lt a b = true → greater b = true

/-- Looking up a key `x` of the key type itself. -/
def keyProbe (c : Compare α) (x : α) : Probe c where
  less e := c.lt e x
  greater e := c.lt x e
  less_mono := by
    intro a b hab hb
    cases hab' : c.lt a b with
    | true => exact c.trans a b x hab' hb
    | false => exact c.lt_of_equiv_lt ⟨hab', hab⟩ hb
  greater_mono := by
    intro a b hab ha
    cases hab' : c.lt a b with
    | true => exact c.trans x a b ha hab'
    | false => exact c.lt_of_lt_equiv ha ⟨hab', hab⟩
  not_both := by
    intro e h
    cases h' : c.lt x e with
    | false => rfl
    | true =>
      have hee : c.lt e e = true := c.trans e x e h h'
      rw [c.irrefl e] at hee
      exact absurd hee (by decide)
  middle_lt := by
    intro a b h₁ h₂ h₃
    exact c.lt_of_equiv_lt ⟨h₂, h₁⟩ h₃

/-! ## Heterogeneous lookup: `Compare::is_transparent` -/

/-- A key-like object of type `K` looked up in a container of keys `Key`: the
comparison object also compares `Key` values with `K` values. This is what
"the `qualified-id` `Compare::is_transparent` is valid and denotes a type"
makes available to the `template<class K>` overloads ([map.access]/7, /13,
[map.modifiers]/9, /20, [set.modifiers]/1). Each `k : K` gives a
`Probe c`, i.e. the two expressions `comp(x, k)` and `comp(k, x)`. -/
def HeteroKey (c : Compare Key) (K : Type) : Type := K → Probe c

/-- The constraint that heterogeneous lookup with `K` is available. -/
def Transparent (c : Compare Key) (K : Type) : Prop := Nonempty (HeteroKey c K)

/-- Every key type can be looked up in itself (the non-transparent overloads). -/
def HeteroKey.self (c : Compare Key) : HeteroKey c Key := keyProbe c

/-- Equivalence of a key `x` with a key-like object `k`:
`!comp(x, k) && !comp(k, x)`. -/
def HeteroKey.Equiv {Key : Type} {c : Compare Key} {K : Type}
    (h : HeteroKey c K) (x : Key) (k : K) : Prop :=
  (h k).less x = false ∧ (h k).greater x = false

end CppStd.Containers.Part06
