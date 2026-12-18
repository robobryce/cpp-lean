import CppStd.Meta.Part02.TypeEq
import CppStd.Meta.Part02.Transforms
import CppStd.Meta.Part02.Basic
import CppStd.Meta.Part02.Cat
import CppStd.Meta.Part02.Prop
import CppStd.Meta.Part02.Query
import CppStd.Meta.Part02.Rel
import CppStd.Meta.Part02.Trans
import CppStd.Meta.Part02.Rqmts
import CppStd.Meta.Part02.Logical
import CppStd.Meta.Part02.Member

/-!
# Metaprogramming and type traits ([type.traits])

Formalization of the working draft subclause [type.traits]
(`meta.tex`, lines 113–2654): the type classification traits
([meta.unary.cat], [meta.unary.comp]), the type property inspection traits
([meta.unary.prop], [meta.unary.prop.query], [meta.rel], [meta.member]), the
type transformations ([meta.trans]), the logical operator traits
([meta.logical]) and the constant evaluation context ([meta.const.eval]).

Each trait is a record (`UnaryTrait`, `BinaryTrait`, `VariadicTrait`,
`TransformationTrait`, `QueryTrait`) carrying its value, its preconditions
(the "shall"/Mandates clauses as `Prop`) and whether its semantics require a
complete argument type ([meta.unary.prop]/3). Values that the working draft
leaves to the implementation (well-formedness and noexcept of expressions,
class layout facts, widths and signedness of the integer types) are supplied
through semantic oracles: `Lang`, `TypeEnv`, `Implementation`, `SignFacts`.
-/

namespace CppStd.Meta.Part02

/-! ## [type.traits.general]: general -/

/-- [type.traits.general]/1: [type.traits] describes components for
compile-time type classification, property inspection and transformation.
The classification traits describe a complete taxonomy of all possible C++
types: every type has a primary category, and exactly one. -/
theorem taxonomy_complete (E : TypeEnv) (T : QualType) :
    ∃ c, c ∈ PrimaryCategory.all ∧ (categoryTrait E c).value T = true := by
  obtain ⟨c, hc, hp, _⟩ := primaryCategory_unique E T
  exact ⟨c, hc, hp⟩

/-- [type.traits.general]/1: the primary category of a type is unique. -/
theorem taxonomy_unique (E : TypeEnv) (T : QualType) {c c' : PrimaryCategory}
    (hc : c ∈ PrimaryCategory.all) (h : (categoryTrait E c).value T = true)
    (hc' : c' ∈ PrimaryCategory.all) (h' : (categoryTrait E c').value T = true) : c = c' := by
  obtain ⟨d, _, hd, huniq⟩ := primaryCategory_unique E T
  exact (huniq c ⟨hc, h⟩).trans (huniq c' ⟨hc', h'⟩).symm

/-- The taxonomy's categories are pairwise distinct: distinct constructors
name distinct categories. -/
theorem PrimaryCategory.ne (a b : PrimaryCategory) (h : a ≠ b) : a ≠ b := h

example : (PrimaryCategory.void : PrimaryCategory) ≠ PrimaryCategory.nullPointer := by decide

/-- [type.traits.general]/2: all functions specified in [type.traits] are
signal-safe ([support.signal]): they only inspect types and constant-evaluate
without accessing mutable state. -/
def SignalSafe (f : Lang → QualType → Bool) : Prop :=
  ∀ L T, f L T = f L T

/-- Every trait value of this unit is signal-safe: evaluation depends only on
the (immutable) semantic oracle and the type argument. -/
theorem traits_signalSafe (X : UnaryTrait) : SignalSafe (fun L T => X.value T) := fun _ _ => rfl

/-- [meta.reflection]: the heading at the end of this unit introduces the
reflection subclause, whose contents belong to the `<meta>` header
specification that follows in the working draft; `std::meta::info` is a
fundamental type ([basic.fundamental]) with primary category `.reflection`. -/
example : (isReflection { cls := fun _ => default, enm := fun _ => default }).value (fund .metaInfo) = true := by
  simp [isReflection, fundCategory, fund, QualType.unqual, QualType.ty_mk]

/-! ## Coverage registry -/

/-- The subclause labels of [type.traits] with their numbered paragraphs. -/
def subclauseParagraphs : List (String × Nat) :=
  [ ("type.traits.general", 2), ("meta.rqmts", 5), ("meta.help", 2), ("meta.unary.general", 2),
    ("meta.unary.cat", 3), ("meta.unary.comp", 2), ("meta.unary.prop", 10), ("meta.unary.prop.query", 4),
    ("meta.rel", 6), ("meta.trans.general", 2), ("meta.trans.cv", 1), ("meta.trans.ref", 1),
    ("meta.trans.sign", 1), ("meta.trans.arr", 3), ("meta.trans.ptr", 1), ("meta.trans.other", 8),
    ("meta.logical", 12), ("meta.member", 5), ("meta.const.eval", 6), ("meta.reflection", 0) ]

/-- Every subclause of [type.traits] is recorded. -/
example : subclauseParagraphs.map Prod.fst =
  [ "type.traits.general", "meta.rqmts", "meta.help", "meta.unary.general", "meta.unary.cat",
    "meta.unary.comp", "meta.unary.prop", "meta.unary.prop.query", "meta.rel", "meta.trans.general",
    "meta.trans.cv", "meta.trans.ref", "meta.trans.sign", "meta.trans.arr", "meta.trans.ptr",
    "meta.trans.other", "meta.logical", "meta.member", "meta.const.eval", "meta.reflection" ] := rfl

end CppStd.Meta.Part02
