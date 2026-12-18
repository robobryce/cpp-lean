import CppStd.Core

/-!
# Shared model for [string.nonmembers] … [cstring.syn]

`basic_string<charT, traits, Allocator>` ([basic.string]) and
`basic_string_view<charT, traits>` ([string.view]) are specified in other
units. This file gives the minimal local model that the subclauses of this
unit reason about: the observable state of a `basic_string` object is its
character sequence, and the members this unit uses are given their specified
effects on that sequence.
-/

namespace CppStd.Strings.Part03

/-! ## Character traits ([char.traits]) -/

/-- [char.traits.requirements], `traits::lt`: a strict total order on the
character type, used by `traits::compare`. -/
class CharTraits (α : Type u) where
  lt : α → α → Bool
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  conn : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true

/-- For equality, `traits::eq` is required to be an equivalence; the model
identifies it with Leibniz equality (decidable). -/
class TraitsEq (α : Type u) where
  dec : DecidableEq α

instance [TraitsEq α] : DecidableEq α := TraitsEq.dec

/-! ## `traits::compare` and `basic_string_view` comparison -/

/-- [char.traits.requirements]: `traits::compare(s1, s2, n)` compares the
first `n` characters: negative if, at the first differing position, `s1` is
less; positive if greater; zero if all agree (or `n` is zero). -/
def traitsCompare [DecidableEq α] (lt : α → α → Bool) :
    List α → List α → Nat → Ordering
  | [], _, _ => .eq
  | _, [], _ => .eq
  | _, _, 0 => .eq
  | a :: x, b :: y, n + 1 =>
      if a = b then traitsCompare lt x y n else if lt a b then .lt else .gt

theorem traitsCompare_refl [DecidableEq α] {lt : α → α → Bool} (x : List α) (n : Nat) :
    traitsCompare lt x x n = .eq := by
  induction n generalizing x with
  | zero => cases x <;> rfl
  | succ n ih =>
    cases x with
    | nil => rfl
    | cons a x =>
        have h : traitsCompare lt x x n = .eq := ih x
        simp only [traitsCompare, reduceIte, h]

/-- Comparison of two lengths ([string.view.ops] `compare`, Table
[string.view.compare]): the shorter string is less when the common prefix is
equal. -/
def cmpNat (a b : Nat) : Ordering := if a < b then .lt else if b < a then .gt else .eq

theorem cmpNat_eq_iff {a b : Nat} : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [h1, h2] <;> omega

theorem cmpNat_lt_iff {a b : Nat} : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [h1, h2] <;> omega

theorem cmpNat_gt_iff {a b : Nat} : cmpNat a b = .gt ↔ b < a := by
  unfold cmpNat
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [h1, h2] <;> omega

theorem cmpNat_succ_succ (a b : Nat) : cmpNat (a + 1) (b + 1) = cmpNat a b := by
  unfold cmpNat
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [h1, h2] <;> omega

/-- [string.view.ops] `compare(basic_string_view str)`: compares `rlen =
min(size(), str.size())` elements with `traits::compare`; if equal, compares
the sizes. -/
def viewCompare [TraitsEq α] [CharTraits α] (x y : List α) : Ordering :=
  let rlen := min x.length y.length
  let c := traitsCompare CharTraits.lt x y rlen
  if c = .eq then cmpNat x.length y.length else c

/-- `lhs.compare(rhs) == 0`, i.e. `operator==` of [string.view.comparison]. -/
def viewEq [TraitsEq α] [CharTraits α] (x y : List α) : Bool := viewCompare x y = .eq

/-- Inductive presentation of "lexicographically less", used to prove the
order properties of `viewCompare`. -/
inductive LexLt [CharTraits α] : List α → List α → Prop where
  /-- The empty string is less than any nonempty string. -/
  | nil_cons {b y} : LexLt [] (b :: y)
  /-- The first differing character is less. -/
  | head {a b x y} : CharTraits.lt a b = true → LexLt (a :: x) (b :: y)
  /-- The common prefix is followed by a lesser remainder. -/
  | tail {a x y} : LexLt x y → LexLt (a :: x) (a :: y)

theorem LexLt.irrefl [CharTraits α] {x : List α} : ¬ LexLt x x := by
  induction x with
  | nil => intro h; cases h
  | cons a x ih =>
      intro h
      cases h with
      | head hlt => rw [CharTraits.irrefl] at hlt; exact absurd hlt (by simp)
      | tail _ => exact ih ‹_›

theorem LexLt.cons_cons_inv [CharTraits α] {a b : α} {x y : List α} (h : LexLt (a :: x) (b :: y)) :
    CharTraits.lt a b = true ∨ (a = b ∧ LexLt x y) := by
  cases h with
  | head hlt => exact Or.inl hlt
  | tail h' => exact Or.inr ⟨rfl, h'⟩

theorem LexLt.trans [CharTraits α] : ∀ (x y z : List α), LexLt x y → LexLt y z → LexLt x z := by
  intro x
  induction x with
  | nil => intro y z h₁ h₂; cases h₁; cases h₂ <;> exact LexLt.nil_cons
  | cons a x ih =>
      intro y z h₁ h₂
      cases h₁ with
      | head hlt =>
          cases z with
          | nil => cases h₂
          | cons c z' =>
              rcases LexLt.cons_cons_inv h₂ with h | ⟨hab, _⟩
              · exact LexLt.head (CharTraits.trans _ _ _ hlt h)
              · rw [← hab]; exact LexLt.head hlt
      | tail h =>
          cases z with
          | nil => cases h₂
          | cons c z' =>
              rcases LexLt.cons_cons_inv h₂ with hlt | ⟨hab, h'⟩
              · exact LexLt.head hlt
              · rw [← hab]; exact LexLt.tail (ih _ z' h h')

theorem LexLt.trichotomy [CharTraits α] [DecidableEq α] (x y : List α) :
    LexLt x y ∨ x = y ∨ LexLt y x := by
  induction x generalizing y with
  | nil =>
      cases y with
      | nil => exact Or.inr (Or.inl rfl)
      | cons b y => exact Or.inl LexLt.nil_cons
  | cons a x ih =>
      cases y with
      | nil => exact Or.inr (Or.inr LexLt.nil_cons)
      | cons b y =>
          cases Decidable.em (a = b) with
          | inl hab =>
              subst hab
              rcases ih y with h | h | h
              · exact Or.inl (LexLt.tail h)
              · exact Or.inr (Or.inl (congrArg _ h))
              · exact Or.inr (Or.inr (LexLt.tail h))
          | inr hab =>
              rcases CharTraits.conn a b hab with h | h
              · exact Or.inl (LexLt.head h)
              · exact Or.inr (Or.inr (LexLt.head h))

theorem min_succ_succ (n m : Nat) : min (n + 1) (m + 1) = min n m + 1 := by omega

section ViewLemmas
variable [TraitsEq α] [CharTraits α]

theorem viewCompare_nil (y : List α) : viewCompare [] y = cmpNat 0 y.length := by
  simp [viewCompare, traitsCompare]

theorem viewCompare_cons_nil (a : α) (x : List α) :
    viewCompare (a :: x) [] = .gt := by
  simp [viewCompare, traitsCompare, cmpNat]

theorem viewCompare_cons_cons_eq (a : α) (x y : List α)
    (h : traitsCompare CharTraits.lt x y (min x.length y.length) = .eq) :
    viewCompare (a :: x) (a :: y) = cmpNat (x.length + 1) (y.length + 1) := by
  simp [viewCompare, min_succ_succ, traitsCompare, h]

theorem viewCompare_cons_cons_ne (a : α) (x y : List α)
    (h : traitsCompare CharTraits.lt x y (min x.length y.length) ≠ .eq) :
    viewCompare (a :: x) (a :: y) = viewCompare x y := by
  simp [viewCompare, min_succ_succ, traitsCompare, h]

theorem viewCompare_cons_cons_lt {a b : α} (x y : List α) (h : CharTraits.lt a b = true)
    (hne : a ≠ b) : viewCompare (a :: x) (b :: y) = .lt := by
  simp [viewCompare, min_succ_succ, traitsCompare, h, hne]

theorem viewCompare_cons_cons_gt {a b : α} (x y : List α) (h : CharTraits.lt b a = true)
    (hne : a ≠ b) : viewCompare (a :: x) (b :: y) = .gt := by
  have hb : CharTraits.lt a b = false := by
    cases hb : CharTraits.lt a b with
    | false => rfl
    | true =>
        have hab : a = b := by
          have := CharTraits.trans b a b h hb
          rw [CharTraits.irrefl b] at this
          exact absurd this (by simp)
        exact absurd hab hne
  simp [viewCompare, min_succ_succ, traitsCompare, hne, hb]

/-- Helper for the `head` case: a differing head makes the tails
irrelevant. -/
theorem viewCompare_head_lt {a b : α} (x y : List α) (hab : a ≠ b)
    (hl : CharTraits.lt a b = true) : viewCompare (a :: x) (b :: y) = .lt := by
  rw [viewCompare_cons_cons_lt x y hl hab]

theorem viewCompare_lt_iff (x y : List α) : viewCompare x y = .lt ↔ LexLt x y := by
  induction x generalizing y with
  | nil =>
      cases y with
      | nil =>
          constructor
          · intro h; rw [viewCompare_nil] at h; simp [cmpNat] at h
          · intro h; cases h
      | cons b y => simp [viewCompare_nil, cmpNat, LexLt.nil_cons]
  | cons a x ih =>
      cases y with
      | nil =>
          constructor
          · intro h; rw [viewCompare_cons_nil] at h; exact Ordering.noConfusion h
          · intro h; cases h
      | cons b y =>
          by_cases hab : a = b
          · rw [hab]
            by_cases h : traitsCompare CharTraits.lt x y (min x.length y.length) = .eq
            · have h1 : viewCompare (b :: x) (b :: y) = cmpNat x.length y.length := by
                rw [viewCompare_cons_cons_eq _ x y h, cmpNat_succ_succ]
              have hv : viewCompare x y = cmpNat x.length y.length := by
                simp [viewCompare, h]
              have ihc : cmpNat x.length y.length = .lt ↔ LexLt x y := by
                rw [← hv]; exact ih y
              rw [h1, ihc]
              constructor
              · intro hlex; exact LexLt.tail hlex
              · intro hlex
                cases hlex with
                | head hlt => rw [CharTraits.irrefl] at hlt; exact absurd hlt (by simp)
                | tail h' => exact h'
            · rw [viewCompare_cons_cons_ne _ x y h, ih y]
              exact ⟨fun h => LexLt.tail h, fun h => by
                cases h with
                | head hlt => rw [CharTraits.irrefl] at hlt; exact absurd hlt (by simp)
                | tail h' => exact h'⟩
          · cases hb : CharTraits.lt a b with
            | true =>
                rw [viewCompare_head_lt x y hab hb]
                exact ⟨fun _ => LexLt.head hb, fun h => by
                  cases h with
                  | head _ => rfl
                  | tail _ => exact absurd rfl hab⟩
            | false =>
                have hba : CharTraits.lt b a = true := by
                  rcases CharTraits.conn a b hab with h | h
                  · rw [hb] at h; exact absurd h (by simp)
                  · exact h
                rw [viewCompare_cons_cons_gt x y hba hab]
                constructor
                · intro h; exact Ordering.noConfusion h
                · intro h
                  cases h with
                  | head hlt => rw [hb] at hlt; exact absurd hlt (by simp)
                  | tail _ => exact absurd rfl hab

theorem viewCompare_gt_iff (x y : List α) : viewCompare x y = .gt ↔ LexLt y x := by
  induction x generalizing y with
  | nil =>
      cases y with
      | nil =>
          constructor
          · intro h; rw [viewCompare_nil] at h; simp [cmpNat] at h
          · intro h; cases h
      | cons b y =>
          constructor
          · intro h; rw [viewCompare_nil] at h; simp [cmpNat] at h
          · intro h; cases h
  | cons a x ih =>
      cases y with
      | nil =>
          rw [viewCompare_cons_nil]
          exact ⟨fun _ => LexLt.nil_cons, fun _ => rfl⟩
      | cons b y =>
          by_cases hab : a = b
          · rw [hab]
            by_cases h : traitsCompare CharTraits.lt x y (min x.length y.length) = .eq
            · have h1 : viewCompare (b :: x) (b :: y) = cmpNat x.length y.length := by
                rw [viewCompare_cons_cons_eq _ x y h, cmpNat_succ_succ]
              have hv : viewCompare x y = cmpNat x.length y.length := by
                simp [viewCompare, h]
              have ihc : cmpNat x.length y.length = .gt ↔ LexLt y x := by
                rw [← hv]; exact ih y
              rw [h1, ihc]
              constructor
              · intro hlex; exact LexLt.tail hlex
              · intro hlex
                cases hlex with
                | head hlt => rw [CharTraits.irrefl] at hlt; exact absurd hlt (by simp)
                | tail h' => exact h'
            · rw [viewCompare_cons_cons_ne _ x y h, ih y]
              exact ⟨fun h => LexLt.tail h, fun h => by
                cases h with
                | head hlt => rw [CharTraits.irrefl] at hlt; exact absurd hlt (by simp)
                | tail h' => exact h'⟩
          · cases hb : CharTraits.lt a b with
            | true =>
                rw [viewCompare_cons_cons_lt x y hb hab]
                constructor
                · intro h; exact Ordering.noConfusion h
                · intro h
                  cases h with
                  | head hlt =>
                      have := CharTraits.trans a b a hb hlt
                      rw [CharTraits.irrefl] at this
                      exact absurd this (by simp)
                  | tail _ => exact absurd rfl hab
            | false =>
                have hba : CharTraits.lt b a = true := by
                  rcases CharTraits.conn a b hab with h | h
                  · rw [hb] at h; exact absurd h (by simp)
                  · exact h
                rw [viewCompare_cons_cons_gt x y hba hab]
                exact ⟨fun _ => LexLt.head hba, fun h => by
                  cases h with
                  | head _ => rfl
                  | tail _ => exact absurd rfl hab⟩

theorem LexLt.viewCompare {x y : List α} (h : LexLt x y) : viewCompare x y = .lt :=
  (viewCompare_lt_iff x y).mpr h

theorem viewCompare_refl (x : List α) : viewCompare x x = .eq := by
  simp [viewCompare, traitsCompare_refl, cmpNat_eq_iff.mpr rfl]

/-- [string.view.comparison] `operator==` holds exactly for equal sequences. -/
theorem viewCompare_eq_iff (x y : List α) : viewCompare x y = .eq ↔ x = y := by
  constructor
  · intro h
    rcases LexLt.trichotomy x y with hl | hl | hl
    · rw [LexLt.viewCompare hl] at h; exact Ordering.noConfusion h
    · exact hl
    · rw [(viewCompare_gt_iff x y).mpr hl] at h; exact Ordering.noConfusion h
  · rintro rfl; exact viewCompare_refl x

/-- `viewEq` is Leibniz equality on the character sequences. -/
theorem viewEq_iff (x y : List α) : viewEq x y = true ↔ x = y := by
  simp only [viewEq, decide_eq_true_eq]
  exact viewCompare_eq_iff x y

theorem viewCompare_antisymm {x y : List α} (h : viewCompare x y = .lt) :
    viewCompare y x = .gt := (viewCompare_gt_iff y x).mpr ((viewCompare_lt_iff x y).mp h)

/-- [string.view.comparison]: `operator<=>` is transitive in its `<` part. -/
theorem viewCompare_trans {x y z : List α} (h₁ : viewCompare x y = .lt)
    (h₂ : viewCompare y z = .lt) : viewCompare x z = .lt :=
  LexLt.viewCompare (LexLt.trans x y z ((viewCompare_lt_iff x y).mp h₁) ((viewCompare_lt_iff y z).mp h₂))

/-- `operator<=>` is irreflexive. -/
theorem viewCompare_irrefl (x : List α) : viewCompare x x ≠ .lt := by
  intro h; exact LexLt.irrefl ((viewCompare_lt_iff x x).mp h)

/-- Exactly one of `<`, `==`, `>` holds ([cmp.categories], [string.cmp]). -/
theorem viewCompare_trichotomy (x y : List α) :
    viewCompare x y = .lt ∨ viewCompare x y = .eq ∨ viewCompare y x = .lt := by
  rcases LexLt.trichotomy x y with h | h | h
  · exact Or.inl (LexLt.viewCompare h)
  · exact Or.inr (Or.inl ((viewCompare_eq_iff x y).mpr h))
  · exact Or.inr (Or.inr (LexLt.viewCompare h))

end ViewLemmas

/-! ## `basic_string` ([basic.string.general], [string.require]) -/

/-- Exceptions that the functions specified in this unit throw. -/
inductive StdException where
  /-- [string.require]/1: an operation would make `size()` exceed
  `max_size()`. -/
  | length_error
  /-- [string.erasure]…; [string.conversions]: converted value out of range,
  or the C conversion set `errno` to `ERANGE`. -/
  | out_of_range
  /-- [string.conversions]: no conversion could be performed. -/
  | invalid_argument
  deriving Repr, DecidableEq, Inhabited

instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b => match a, b with
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then isTrue (by rw [h]) else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse (fun e => absurd e (by simp))
  | .error _, .ok _ => isFalse (fun e => absurd e (by simp))

/-- The five `basic_string` specializations named in Clause [strings]
([basic.string.general]/6: `string`, `u8string`, `u16string`, `u32string`,
`wstring`). -/
def namedStringTypes : List (String × Fundamental) :=
  [("string", .char), ("u8string", .char8T), ("u16string", .char16T),
    ("u32string", .char32T), ("wstring", .wcharT)]

theorem namedStringTypes_length : namedStringTypes.length = 5 := by decide

/-- The observable state of a `basic_string<charT, traits, Allocator>` object
([basic.string.general]/2: a contiguous container of `charT`): its character
sequence. The allocator plays no role in the behaviour specified in this
unit. -/
structure BasicString (α : Type u) where
  /-- `begin(), end()` range contents, in order. -/
  chars : List α
  deriving Repr, DecidableEq, Inhabited

/-- A `basic_string` is *valid* when `size() ≤ max_size()`. -/
def BasicString.Valid (maxSize : Nat) (s : BasicString α) : Prop :=
  s.chars.length ≤ maxSize

theorem BasicString.valid_empty (maxSize : Nat) : (⟨[]⟩ : BasicString α).Valid maxSize :=
  Nat.zero_le _

namespace BasicString

/-- `size()`. -/
def size (s : BasicString α) : Nat := s.chars.length

/-- `begin()`: index of the first character. -/
def begin (_s : BasicString α) : Nat := 0

/-- `end()`: index one past the last character. -/
def endIndex (s : BasicString α) : Nat := s.chars.length

/-- `str.erase()` ([string.erase]/1: `erase(pos = 0, n = npos)` removes
`min(npos, size() - 0)` characters, i.e. all of them). -/
def eraseAll (_s : BasicString α) : BasicString α := ⟨[]⟩

theorem eraseAll_size (s : BasicString α) : (s.eraseAll).size = 0 := rfl

/-- `append(const basic_string& str)` ([string.append]/1: equivalent to
`append(str.data(), str.size())`, which appends the `n` characters). -/
def append (s t : BasicString α) : BasicString α := ⟨s.chars ++ t.chars⟩

/-- `append(const T& t)` for a convertible-to-`basic_string_view` `t`
([string.append]/3: appends `sv.data(), sv.size()`). -/
def appendView (s : BasicString α) (sv : List α) : BasicString α :=
  ⟨s.chars ++ sv⟩

/-- `append(const charT* s)` ([string.append]/6: appends
`traits::length(s)` characters). -/
def appendCStr (s : BasicString α) (cs : List α) : BasicString α :=
  ⟨s.chars ++ cs⟩

/-- `append(size_type n, charT c)` ([string.append]/8: appends `n` copies of
`c`). -/
def appendN (s : BasicString α) (n : Nat) (c : α) : BasicString α :=
  ⟨s.chars ++ List.replicate n c⟩

/-- `push_back(charT c)` ([string.push.back]: equivalent to
`append(size_type{1}, c)`). -/
def pushBack (s : BasicString α) (c : α) : BasicString α := s.appendN 1 c

theorem pushBack_chars (s : BasicString α) (c : α) :
    (s.pushBack c).chars = s.chars ++ [c] := by simp [pushBack, appendN]

/-- `insert(size_type pos, basic_string_view sv)` ([string.insert]/3: inserts
`sv` before the character at `pos`). -/
def insertAt (s : BasicString α) (pos : Nat) (sv : List α) : BasicString α :=
  ⟨s.chars.take pos ++ sv ++ s.chars.drop pos⟩

theorem insertAt_zero (s : BasicString α) (sv : List α) :
    (s.insertAt 0 sv).chars = sv ++ s.chars := by simp [insertAt]

/-- `insert(const_iterator p, charT c)` ([string.insert]/6: inserts a copy of
`c` before the character at position `p`, if any). -/
def insertBefore (s : BasicString α) (pos : Nat) (c : α) : BasicString α :=
  s.insertAt pos [c]

/-- `erase(const_iterator first, const_iterator last)` ([string.erase]/3:
removes the characters in `[first, last)`). -/
def eraseRange (s : BasicString α) (first last : Nat) : BasicString α :=
  ⟨s.chars.take first ++ s.chars.drop last⟩

/-- `c_str()` ([string.cstr]): pointer to a null-terminated array whose first
`size()` elements are the characters of the string. The model is the sequence
itself. -/
def cStr (s : BasicString α) : List α := s.chars

/-- The member `swap(basic_string& str)` ([string.swap]/1: exchanges the
contents of the two strings). -/
def swap (a b : BasicString α) : BasicString α × BasicString α := (b, a)

theorem swap_swap (a b : BasicString α) : (a.swap b).1.swap (a.swap b).2 = (a, b) := by
  simp [swap]

theorem swap_involutive (a b : BasicString α) : a.swap b = (b, a) := rfl

/-- The implicit conversion to `basic_string_view` ([string.cstr],
[string.view]): a view of the whole sequence. -/
def toView (s : BasicString α) : List α := s.chars

end BasicString

/-! ## Example checks -/

section Examples
variable [TraitsEq α] [CharTraits α]

/-- `char_traits<char>::lt` ([char.traits.specializations]): `<` on the
character values. -/
def charLt (a b : Char) : Bool := a.toNat < b.toNat

theorem charLt_irrefl (a : Char) : charLt a a = false := by simp [charLt]

theorem charLt_trans (a b c : Char) : charLt a b = true → charLt b c = true → charLt a c = true := by
  simp [charLt]; omega

theorem charLt_conn (a b : Char) : a ≠ b → charLt a b = true ∨ charLt b a = true := by
  intro h
  have h2 : ¬ (a.toNat = b.toNat) := fun e => h (Char.toNat_inj.mp e)
  rcases Nat.lt_or_ge a.toNat b.toNat with h1 | h1
  · exact Or.inl (by simp [charLt, h1])
  · exact Or.inr (by simp [charLt]; omega)

instance : CharTraits Char where
  lt := charLt
  irrefl := charLt_irrefl
  trans := charLt_trans
  conn := charLt_conn

instance : TraitsEq Char := ⟨inferInstance⟩

#guard viewCompare "abc".toList "abd".toList = .lt
#guard viewCompare "ab".toList "abc".toList = .lt
#guard viewCompare "b".toList "abc".toList = .gt
#guard viewEq "abc".toList "abc".toList = true
#guard viewCompare ([] : List Char) ([] : List Char) = .eq
end Examples

end CppStd.Strings.Part03
