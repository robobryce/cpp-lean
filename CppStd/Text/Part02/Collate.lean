import CppStd.Text.Part02.NumPut

/-!
# [category.collate] The collate category
-/

namespace CppStd.Text.Part02

/-! ## [alg.lex.comparison]: lexicographical comparison (minimal local definition) -/

/-- A strict total order on characters, as [alg.lex.comparison] needs. -/
structure CharOrder (α : Type) where
  lt : α → α → Bool
  /-- Irreflexive. -/
  lt_irrefl : ∀ a, lt a a = false
  /-- Asymmetric. -/
  lt_asymm : ∀ a b, lt a b = true → lt b a = false
  /-- Trichotomy: `a < b`, `a = b` or `b < a`. -/
  lt_trichotomy : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true

/-- [alg.lex.comparison]/2: lexicographical comparison: `-1` if the first
sequence is less, `1` if greater, `0` if equal. -/
def lexCompare (o : CharOrder α) : List α → List α → Int
  | [], [] => 0
  | [], _ => -1
  | _, [] => 1
  | a :: as, b :: bs => if o.lt a b then -1 else if o.lt b a then 1 else lexCompare o as bs

theorem lexCompare_refl (o : CharOrder α) (s : List α) : lexCompare o s s = 0 := by
  induction s with
  | nil => rfl
  | cons a as ih => simp [lexCompare, o.lt_irrefl, ih]

theorem lexCompare_symm (o : CharOrder α) (s t : List α) : lexCompare o s t = -lexCompare o t s := by
  induction s generalizing t with
  | nil => cases t <;> rfl
  | cons a as ih =>
    cases t with
    | nil => rfl
    | cons b bs =>
      simp only [lexCompare]
      by_cases h : o.lt a b = true
      · simp [h, o.lt_asymm a b h]
      · by_cases h2 : o.lt b a = true
        · simp [h, h2]
        · simp [h, h2, ih bs]

theorem lexCompare_trichotomy (o : CharOrder α) (s t : List α) :
    lexCompare o s t = 0 ∨ lexCompare o s t = 1 ∨ lexCompare o s t = -1 := by
  induction s generalizing t with
  | nil => cases t <;> simp [lexCompare]
  | cons a as ih =>
    cases t with
    | nil => simp [lexCompare]
    | cons b bs =>
      simp only [lexCompare]
      by_cases h : o.lt a b = true
      · simp [h]
      · by_cases h2 : o.lt b a = true
        · simp [h, h2]
        · simp [h, h2, ih bs]

/-- Two sequences compare equal only when they are equal. -/
theorem lexCompare_eq_zero (o : CharOrder α) (s t : List α) : lexCompare o s t = 0 → s = t := by
  induction s generalizing t with
  | nil => intro h; cases t with
           | nil => rfl
           | cons b bs => simp [lexCompare] at h
  | cons a as ih =>
    cases t with
    | nil => intro h; simp [lexCompare] at h
    | cons b bs =>
      rw [lexCompare]
      split
      · intro h; contradiction
      · split
        · intro h; contradiction
        · rename_i hab hba
          intro h
          have e : a = b := by
            rcases o.lt_trichotomy a b with h3 | h3 | h3
            · exact absurd h3 hab
            · exact h3
            · exact absurd h3 hba
          rw [e, ih bs h]

/-- Two sequences compare equal exactly when they are equal. -/
theorem lexCompare_eq_zero_iff (o : CharOrder α) (s t : List α) :
    lexCompare o s t = 0 ↔ s = t :=
  ⟨lexCompare_eq_zero o s t, fun h => h ▸ lexCompare_refl o s⟩

/-- [alg.lex.comparison]/1: `is_le` is defined as `!(b < a)`. -/
def lexLeq (o : CharOrder α) (s t : List α) : Bool := !(lexCompare o t s == -1)

theorem lexLeq_iff (o : CharOrder α) (s t : List α) : lexLeq o s t = true ↔ lexCompare o s t ≠ 1 := by
  simp only [lexLeq, Bool.not_eq_true']
  rw [lexCompare_symm o t s]
  rcases lexCompare_trichotomy o s t with h | h | h <;> simp [h]

/-! ## [locale.collate]: class template `collate` -/

/-- [locale.collate.general]/1: the facet `collate<charT>`; `char_type` is
`charT`, `string_type` is `basic_string<charT>`. The fields are the virtual
functions ([locale.collate.virtuals]), constrained by their specified
properties. `lexCmp` is the lexicographic comparison of `string_type` values
used in the `transform` property. -/
structure Collate (α : Type) (lexCmp : List α → List α → Int) where
  /-- `do_compare(low1, high1, low2, high2)` on the two strings. -/
  do_compare : List α → List α → Int
  /-- `do_transform(low, high)`. -/
  do_transform : List α → List α
  /-- `do_hash(low, high)`. -/
  do_hash : List α → Int
  /-- [locale.collate.virtuals]/1: `1` if the first string is greater than the
  second, `-1` if less, zero otherwise. -/
  compare_trichotomy : ∀ s1 s2, do_compare s1 s2 = 0 ∨ do_compare s1 s2 = 1 ∨ do_compare s1 s2 = -1
  /-- [locale.collate.virtuals]/2: `transform()` results, compared
  lexicographically, order the strings as `do_compare()` does. -/
  transform_consistent : ∀ s1 s2, lexCmp (do_transform s1) (do_transform s2) = do_compare s1 s2
  /-- [locale.collate.virtuals]/3: equal-comparing strings have equal hashes. -/
  hash_consistent : ∀ s1 s2, do_compare s1 s2 = 0 → do_hash s1 = do_hash s2

/-- [locale.collate.members]/1–3: `compare`, `transform` and `hash` return the
corresponding virtual function applied to the strings in the ranges. -/
def Collate.compare (c : Collate α lexCmp) (s1 s2 : List α) : Int := c.do_compare s1 s2
def Collate.transform (c : Collate α lexCmp) (s : List α) : List α := c.do_transform s
def Collate.hash (c : Collate α lexCmp) (s : List α) : Int := c.do_hash s

theorem Collate.compare_eq (c : Collate α lexCmp) (s1 s2 : List α) :
    c.compare s1 s2 = c.do_compare s1 s2 := rfl
theorem Collate.transform_eq (c : Collate α lexCmp) (s : List α) :
    c.transform s = c.do_transform s := rfl
theorem Collate.hash_eq (c : Collate α lexCmp) (s : List α) : c.hash s = c.do_hash s := rfl

/-- [locale.collate.general]/1: a locale's `operator()` uses the collate facet
so that the locale acts as a comparison predicate for strings: `s1 < s2`
according to the facet. -/
def Collate.lt (c : Collate α lexCmp) (s1 s2 : List α) : Bool := decide (c.compare s1 s2 < 0)

/-- [locale.collate.virtuals]/2: `transform()` lets one string be compared
to many others with the same result as `do_compare()`. -/
theorem Collate.transform_many (c : Collate α lexCmp) (s : List α) (ts : List (List α)) :
    (ts.map (fun t => lexCmp (c.transform s) (c.transform t))) =
      ts.map (fun t => c.compare s t) := by
  simp only [Collate.transform]; exact List.map_congr_left (fun t _ => c.transform_consistent s t)

/-- `operator()` is irreflexive and asymmetric when `do_compare` is
antisymmetric. -/
theorem Collate.lt_irrefl' (c : Collate α lexCmp) (s : List α) (h0 : c.do_compare s s = 0) :
    c.lt s s = false := by
  exact decide_eq_false (by rw [Collate.compare, h0]; omega)

theorem Collate.lt_asymm (c : Collate α lexCmp)
    (hanti : ∀ s1 s2, c.do_compare s1 s2 = -c.do_compare s2 s1)
    (s1 s2 : List α) (h : c.lt s1 s2 = true) : c.lt s2 s1 = false := by
  have h' : c.compare s1 s2 < 0 := of_decide_eq_true h
  refine decide_eq_false (fun hlt => ?_)
  rw [Collate.compare, hanti s2 s1] at hlt
  rw [Collate.compare] at h'
  omega

/-- The order of `Char` by code unit value, as `char` comparisons use. -/
def charOrder : CharOrder Char where
  lt a b := a.toNat < b.toNat
  lt_irrefl := by intro a; exact decide_eq_false (Nat.lt_irrefl a.toNat)
  lt_asymm := by
    intro a b h
    have h' := of_decide_eq_true h
    exact decide_eq_false (by omega)
  lt_trichotomy := by
    intro a b
    rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inl (Char.toNat_inj.mp h))
    · exact Or.inr (Or.inr (by simpa using h))

/-- [locale.collate.general]/1, [locale.collate.virtuals]/1: the required
specializations `collate<char>` and `collate<wchar_t>` apply lexicographical
ordering; `transform` is the identity and the hash is a function of the
string, which satisfies the required properties. -/
def collateChar : Collate Char (lexCompare charOrder) where
  do_compare := lexCompare charOrder
  do_transform := id
  do_hash := fun s => s.foldr (fun c h => h * 31 + c.toNat) 7
  compare_trichotomy := lexCompare_trichotomy charOrder
  transform_consistent := fun _ _ => rfl
  hash_consistent := fun _ _ h => by rw [(lexCompare_eq_zero_iff charOrder _ _).mp h]

theorem collateChar_compare_ab : collateChar.compare ['a'] ['b'] = -1 := by decide
theorem collateChar_compare_ba : collateChar.compare ['b'] ['a'] = 1 := by decide
theorem collateChar_compare_aa : collateChar.compare ['a'] ['a'] = 0 := by decide
theorem collateChar_compare_prefix : collateChar.compare ['a'] ['a', 'b'] = -1 := by decide
theorem collateChar_lt_trans_ab : collateChar.lt ['a'] ['b'] = true := by decide
theorem collateChar_hash_consistent (s t : List Char) (h : collateChar.compare s t = 0) :
    collateChar.hash s = collateChar.hash t := collateChar.hash_consistent s t h

/-- [locale.collate.byname]: `collate_byname<charT>` is a `collate<charT>` whose
data comes from the implementation-defined mapping from locale names
([locale.category]). -/
def collateByName (α : Type) (lexCmp : List α → List α → Int) (name : String)
    (data : String → Collate α lexCmp) : Collate α lexCmp := data name

end CppStd.Text.Part02
