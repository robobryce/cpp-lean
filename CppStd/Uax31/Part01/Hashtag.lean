import CppStd.Uax31.Part01.Syntax

/-!
# [uaxid.hashtag] R8 Hashtag identifiers

UAX31-R8 defines hashtag identifiers for languages that use them, by
adding `#` and its compatibility equivalents to the start characters.
There are no hashtags in C++, so the requirement does not apply
([uaxid.hashtag]/1).
-/

namespace CppStd.Uax31.Part01

/-- UAX31-R8-1: the start characters of hashtag identifiers: U+0023 NUMBER
SIGN and its compatibility equivalents U+FE5F and U+FF03. -/
def hashtagStartChars : List Char := ['#', '\uFE5F', '\uFF03']

/-- UAX31-D2 with the settings of UAX31-R8-1: `<Start>` is the set of number
sign characters, `<Medial>` is empty, and `<Continue>` is `XID_Continue` plus
`_`, `-` and `+`, minus the start characters. (The `Extended_Pictographic`
and `Emoji_Component` properties are omitted here.) -/
def hashtagProfile (U : UnicodeProperties) : Uax31Syntax where
  start := fun c => hashtagStartChars.contains c
  cont := fun c => (U.xidContinue c || c == '_' || c == '-' || c == '+') && !hashtagStartChars.contains c
  medial := fun _ => false

theorem hashtagProfile_numberSign : (hashtagProfile demoUnicode).start '#' = true := by decide

theorem hashtagProfile_accepts_hash : (hashtagProfile demoUnicode).accepts "#a_b".toList = true := by
  decide

/-- A language's identifier syntax has hashtag identifiers if some
identifier contains a number sign. -/
def HashtagIdentifiers (P : Uax31Syntax) : Prop := ∃ s, P.accepts s = true ∧ '#' ∈ s

/-- [uaxid.hashtag]/1: if the Unicode data gives U+0023 none of the
properties the C++ profile depends on (it is `Po`, `Pattern_Syntax`), no C++
identifier contains a number sign: there are no hashtags in C++. -/
theorem cpp_no_hashtags (U : UnicodeProperties)
    (h₁ : U.xidStart '#' = false) (h₂ : U.idCompatMathStart '#' = false)
    (h₃ : U.xidContinue '#' = false) (h₄ : U.idCompatMathContinue '#' = false) :
    ∀ s, (cppProfile U).accepts s = true → '#' ∉ s := by
  have hstart : (cppProfile U).start '#' = false := by
    simp only [cppProfile, h₁, h₂]; decide
  have hcont : (cppProfile U).cont '#' = false := by
    simp only [cppProfile, h₁, h₂, h₃, h₄]; decide
  intro s
  cases s with
  | nil => intro hs; rw [acceptsFrom_nil] at hs; exact absurd hs (by decide)
  | cons c cs =>
    intro hs hmem
    rw [accepts_eq_simpleSyntax (cppProfile_medial U)] at hs
    simp only [simpleSyntax, Bool.and_eq_true] at hs
    obtain ⟨hhead, hrest⟩ := hs
    rcases List.mem_cons.mp hmem with h | h
    · rw [← h] at hhead; rw [hstart] at hhead; exact absurd hhead (by simp)
    · have := List.all_eq_true.mp hrest '#' h
      rw [hcont] at this; exact absurd this (by simp)

/-- Under `demoUnicode`, which gives U+0023 none of the properties, the
C++ profile has no hashtag identifiers while the hashtag profile has. -/
example : ¬ HashtagIdentifiers (cppProfile demoUnicode) := by
  rintro ⟨s, hs, hm⟩
  exact cpp_no_hashtags demoUnicode rfl rfl rfl (by decide) s hs hm

end CppStd.Uax31.Part01
