import CppStd.Expressions.Part03.Common

/-!
# Sequencing ([intro.execution], [intro.sequence])

The order rules of this subclause are stated with a strict order
"sequenced before" on evaluation events; "indeterminately sequenced" means one
is sequenced before the other, but which is unspecified.
-/

namespace CppStd.Expressions.Part03

/-- Sequenced-before ([intro.sequence]/1–2): irreflexive and transitive. -/
structure SeqOrder (E : Type) where
  before : E → E → Prop
  irrefl : ∀ e, ¬ before e e
  trans : ∀ a b c, before a b → before b c → before a c

namespace SeqOrder

variable {E : Type} (S : SeqOrder E)

/-- Sequenced-before is asymmetric. -/
theorem asymm {a b : E} (h : S.before a b) : ¬ S.before b a := fun h' => S.irrefl a (S.trans a b a h h')

/-- `a` and `b` are indeterminately sequenced: one is sequenced before the
other. -/
def indet (a b : E) : Prop := S.before a b ∨ S.before b a

/-- Distinct events only. -/
theorem indet_ne {a b : E} (h : S.indet a b) : a ≠ b := by
  rintro rfl; rcases h with h | h <;> exact S.irrefl a h

/-- Not sequenced before, in either direction. -/
def unsequenced (S : SeqOrder E) (a b : E) : Prop := ¬ S.before a b ∧ ¬ S.before b a

theorem indet_iff_not_unsequenced {a b : E} : S.indet a b ↔ ¬ S.unsequenced a b := by
  constructor
  · rintro (h | h) ⟨h₁, h₂⟩ <;> contradiction
  · intro h
    by_cases hf : S.before a b
    · exact Or.inl hf
    · by_cases hb : S.before b a
      · exact Or.inr hb
      · exact absurd ⟨hf, hb⟩ h

end SeqOrder

end CppStd.Expressions.Part03
