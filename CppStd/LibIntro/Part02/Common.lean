import CppStd.Core

/-!
# Shared definitions for [utility.requirements], [constraints], [conforming]

Small vocabulary used by several subclause groups of this unit: requirement
tables as data, the notion of an equivalence / strict weak order, abstract
"values" of objects, and the outcome of a program action.
-/

namespace CppStd.LibIntro.Part02

/-! ## Tables -/

/-- One row of a requirement table of the draft ([utility.arg.requirements],
[nullablepointer.requirements], [hash.requirements]). -/
structure TableRow where
  /-- The expression column (several expressions may share a row). -/
  expression : List String
  /-- The remaining columns, in the table's column order. -/
  cells : List String
  deriving Repr, DecidableEq

/-- A table of the draft, with the same rows as the LaTeX source. -/
structure Table where
  /-- Label of the table, e.g. `cpp17.equalitycomparable`. -/
  label : String
  /-- Name of the concept the table belongs to. -/
  concept : String
  /-- "in addition to ..." if the table extends another table. -/
  inAdditionTo : Option String
  /-- Column headings after the expression column. -/
  columns : List String
  rows : List TableRow
  deriving Repr, DecidableEq

/-- Every row has exactly as many cells as the table has columns. -/
def Table.wellFormed (t : Table) : Bool :=
  t.rows.all fun r => r.cells.length = t.columns.length

/-! ## Relations -/

/-- An equivalence relation given as a boolean operation, e.g. `==`
(Table [cpp17.equalitycomparable]). -/
structure IsEquivalence {α : Type} (r : α → α → Bool) : Prop where
  /-- For all `a`, `a == a`. -/
  refl : ∀ a, r a a = true
  /-- If `a == b`, then `b == a`. -/
  symm : ∀ {a b}, r a b = true → r b a = true
  /-- If `a == b` and `b == c`, then `a == c`. -/
  trans : ∀ {a b c}, r a b = true → r b c = true → r a c = true

/-- The class of values of objects of a type and the "is equivalent to"
relation on them used in the post-conditions of Tables
[cpp17.moveconstructible]--[cpp17.copyassignable]. -/
structure Equiv (V : Type) where
  /-- "is equivalent to". -/
  rel : V → V → Prop
  refl : ∀ v, rel v v
  symm : ∀ {v w}, rel v w → rel w v
  trans : ∀ {u v w}, rel u v → rel v w → rel u w

/-- The equivalence on `Unit`. -/
def unitEquiv : Equiv Unit :=
  { rel := fun _ _ => True, refl := fun _ => trivial, symm := fun _ => trivial,
    trans := fun _ _ => trivial }

/-! ## Outcomes of program actions -/

/-- What the draft says about a program action: it is allowed, it has a
certain behavior, it violates a translation rule, or its validity is
unspecified. -/
inductive Outcome where
  /-- Explicitly permitted or simply not restricted. -/
  | allowed
  /-- The behavior of the program is classified by `BehaviorClass`. -/
  | behavior (b : BehaviorClass)
  /-- The program violates a translation-time rule. -/
  | conformance (c : Conformance)
  /-- "Unspecified (possibly ill-formed)". -/
  | unspecifiedPossiblyIllFormed
  deriving Repr, DecidableEq

end CppStd.LibIntro.Part02
