import CppStd.Lex.Charset

/-!
# [text.encoding.members] `text_encoding::comp-name`

The private static member `comp-name` of [text.encoding.members] (specified
last in that subclause) and its algorithm.
-/

namespace CppStd.Text.Part03

/-! ## Character classes -/

/-- `digit`: one of `0`–`9` ([lex.charset], [character.seq.general]). -/
def isDigitC (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- `nonzero-digit`: one of `1`–`9`. -/
def isNonzeroDigit (c : Char) : Bool := 49 ≤ c.toNat && c.toNat ≤ 57

/-- `letter`: one of `a`–`z`, `A`–`Z` ([character.seq.general]). -/
def isLetterC (c : Char) : Bool :=
  (97 ≤ c.toNat && c.toNat ≤ 122) || (65 ≤ c.toNat && c.toNat ≤ 90)

/-- Digit or letter. -/
def isAlnumC (c : Char) : Bool := isDigitC c || isLetterC c

/-- Case folding of an element of the basic character set: an upper-case
letter `A`–`Z` is mapped to the corresponding lower-case letter; every other
element is unchanged. -/
def foldCase (c : Char) : Char :=
  if 65 ≤ c.toNat && c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c

-- Case folding is idempotent on the basic character set.
#guard (List.range 128).all fun n => foldCase (foldCase (Char.ofNat n)) = foldCase (Char.ofNat n)
-- Case folding preserves being a digit or letter.
#guard (List.range 128).all fun n =>
  isAlnumC (foldCase (Char.ofNat n)) == isAlnumC (Char.ofNat n)

/-- [text.encoding.members] `comp-name`: the left-to-right scan. `np` says
whether the elements consumed so far end in a *numeric prefix*: a digit in
the range `1`–`9` optionally followed by one or more elements that are not
digits or letters. -/
def compNameScan (np : Bool) : List Char → List Char
  | [] => []
  | c0 :: cs =>
    let c := foldCase c0
    if isAlnumC c then
      if isNonzeroDigit c then c :: compNameScan true cs
      else if c = '0' then
        -- a sequence of one or more `0` characters is kept exactly when it is
        -- immediately preceded by a numeric prefix
        (if np then [c] else []) ++ compNameScan false cs
      else c :: compNameScan false cs   -- a letter: case ignored
    else compNameScan np cs   -- not a digit or letter: ignored

/-- Normalized form of a name under `comp-name`: case-folded, without
elements that are not digits or letters, and without sequences of `0`
characters not immediately preceded by a numeric prefix. -/
def compNameNormalize (s : List Char) : List Char := compNameScan false s

/-- [text.encoding.members] `comp-name`: `true` if the two strings encoded
in the ordinary literal encoding are equal, ignoring, from left-to-right, all
elements that are not digits or letters, character case, and any sequence of
one or more `0` characters not immediately preceded by a numeric prefix,
where a numeric prefix is a digit in the range `1`–`9` optionally followed by
one or more elements which are not digits or letters; `false` otherwise. -/
def compName (a b : List Char) : Bool :=
  compNameNormalize a == compNameNormalize b

/-! ## Properties -/

/-- The scan never produces more elements than it consumes. -/
theorem compNameScan_length_le (s : List Char) :
    ∀ np, (compNameScan np s).length ≤ s.length := by
  induction s with
  | nil => intro np; simp [compNameScan]
  | cons c0 cs ih =>
    intro np
    have h1 := ih true
    have h2 := ih false
    simp only [compNameScan]
    split
    · split
      · simp; omega
      · split
        · simp only [List.length_append]
          split
          · simp; omega
          · simp; omega
        · simp; omega
    · exact Nat.le_trans (ih np) (Nat.le_succ _)

/-- Normalizing does not lengthen a name. -/
theorem compNameNormalize_length_le (s : List Char) :
    (compNameNormalize s).length ≤ s.length := compNameScan_length_le s false

/-- `comp-name` is reflexive. -/
theorem compName_refl (a : List Char) : compName a a = true := by
  simp [compName]

/-- `comp-name` is symmetric. -/
theorem compName_symm {a b : List Char} (h : compName a b = true) :
    compName b a = true := by
  simp [compName] at h ⊢; exact h.symm

/-- `comp-name` is transitive: it is the equality of normalized forms. -/
theorem compName_trans {a b c : List Char} (h₁ : compName a b = true)
    (h₂ : compName b c = true) : compName a c = true := by
  simp [compName] at h₁ h₂ ⊢; rw [h₁, h₂]

theorem compName_eq_normalize {a b : List Char} :
    compName a b = true ↔ compNameNormalize a = compNameNormalize b := by
  simp [compName]

/-! ## The draft's examples ([text.encoding.members]) -/

#guard compName "UTF-8".toList "utf8".toList == true
#guard compName "u.t.f-008".toList "utf8".toList == true
#guard compName "ut8".toList "utf8".toList == false
#guard compName "utf-80".toList "utf8".toList == false

-- Distinct letters are not ignored: `ASCII` and `US-ASCII` are different.
#guard compName "ASCII".toList "US-ASCII".toList == false
-- `Shift_JIS` and `Windows-31J` are different names.
#guard compName "Shift_JIS".toList "Windows-31J".toList == false

end CppStd.Text.Part03
