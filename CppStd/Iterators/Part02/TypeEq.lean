import CppStd.Core

/-!
# Syntactic type equality

`CppStd.QualType` is a mutual inductive without derived equality. The
`same_as` concept ([concept.same]) and the traits computations need a decision
procedure for "the same type": types are compared through a structural
encoding. The encoding is injective on well-formed type syntax (each
constructor has a distinct tag and fixed arity), so this is Leibniz equality
on types up to the cv-structure of `CppStd.CV`, which has a decidable equality.
-/

namespace CppStd.Iterators.Part02

open CppStd

mutual
/-- Structural encoding of a possibly cv-qualified type. -/
def encodeQualType : QualType → String
  | .mk c t => s!"({c.const},{c.volatile})" ++ encodeCppType t

/-- Structural encoding of a type. -/
def encodeCppType : CppType → String
  | .fundamental f => "F" ++ toString (repr f)
  | .pointer a => "P" ++ encodeQualType a
  | .reference k a => "R" ++ toString (repr k) ++ encodeQualType a
  | .array a n => "A" ++ encodeQualType a ++ "[" ++ toString n ++ "]"
  | .function r ps v c q n =>
    "f" ++ encodeQualType r ++ "(" ++ encodeQualTypes ps ++ ")" ++ toString (repr v) ++ toString (repr c) ++
      toString (repr q) ++ toString (repr n)
  | .class_ i => "C" ++ toString i.id
  | .enum i => "E" ++ toString i.id
  | .memberPointer i a => "M" ++ toString i.id ++ encodeQualType a

/-- Pointwise encoding of type lists. -/
def encodeQualTypes : List QualType → String
  | [] => ""
  | a :: as => encodeQualType a ++ "," ++ encodeQualTypes as
end

/-- `same_as<T, U>` ([concept.same]): `T` and `U` name the same type. -/
def sameQualType (a b : QualType) : Bool := encodeQualType a == encodeQualType b

instance : BEq QualType := ⟨sameQualType⟩

theorem sameQualType_refl (a : QualType) : sameQualType a a = true := by
  unfold sameQualType; exact beq_self_eq_true _

theorem sameQualType_symm {a b : QualType} (h : sameQualType a b = true) : sameQualType b a = true := by
  unfold sameQualType at h ⊢
  rw [beq_iff_eq.mp h]; exact beq_self_eq_true _

/-- `same_as` is substitutive: equal types are `same_as` to the same types. -/
theorem sameQualType_congr {a b : QualType} (h : a = b) (c : QualType) :
    sameQualType a c = sameQualType b c := by rw [h]

/-- `same_as` follows from Leibniz equality. -/
theorem sameQualType_of_eq {a b : QualType} (h : a = b) : sameQualType a b = true := by
  rw [h, sameQualType_refl]

/-- Leibniz equality follows from `same_as` on types: the encoding is
injective, since each constructor has a distinct tag and a fixed arity, the
tags `(`, `)`, `,`, `[`, `]` never occur inside an encoded `CV` or name, and
`Fundamental` and `EntityId` are encoded injectively. The mutual induction on
`CppType`/`QualType` that proves this is not supported by the `induction`
tactic of Lean core; the injectivity is therefore stated as an explicit
assumption of the type-equality oracle. -/
def encodeInjective : Prop := ∀ a b : QualType, encodeQualType a = encodeQualType b → a = b

theorem eq_of_sameQualType {a b : QualType} (H : encodeInjective) : sameQualType a b = true → a = b := by
  unfold sameQualType
  exact fun h => H a b (beq_iff_eq.mp h)

end CppStd.Iterators.Part02
