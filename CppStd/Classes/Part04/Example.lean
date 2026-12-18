import CppStd.Classes.Part04.Basic

/-!
# A concrete `Semantics` for checking the examples of [class.compare]

The draft's examples need overload resolution and expression typing, which
[class.compare] delegates. This file supplies a small concrete instance:
built-in comparisons on arithmetic types, and class-type operator functions
given by a table.
-/

namespace CppStd.Classes.Part04

/-- [cmp.categories.pre]: class ids standing for `std::partial_ordering`,
`std::weak_ordering` and `std::strong_ordering` in the example semantics. -/
def exampleCategoryType : ComparisonCategory → CppType
  | .partialOrdering => .class_ ⟨900⟩
  | .weakOrdering => .class_ ⟨901⟩
  | .strongOrdering => .class_ ⟨902⟩

/-- [cmp.categories.pre]: recogniser for the comparison category types of the
example semantics. -/
def exampleCategory : QualType → Option ComparisonCategory
  | .mk ⟨false, false⟩ (.class_ ⟨900⟩) => some .partialOrdering
  | .mk ⟨false, false⟩ (.class_ ⟨901⟩) => some .weakOrdering
  | .mk ⟨false, false⟩ (.class_ ⟨902⟩) => some .strongOrdering
  | _ => none

/-- [conv.general] / [cmp.categories]: in the example semantics a comparison
category converts to an equal or weaker one (`strong_ordering` converts to
`weak_ordering` and `partial_ordering`; `weak_ordering` to
`partial_ordering`). -/
def exampleCategoryConvertible : ComparisonCategory → ComparisonCategory → Bool
  | .strongOrdering, _ => true
  | .weakOrdering, .strongOrdering => false
  | .weakOrdering, _ => true
  | .partialOrdering, .partialOrdering => true
  | .partialOrdering, _ => false

/-- A concrete `Semantics` for the examples of [class.compare]: built-in
comparison ([expr.rel], [expr.eq], [expr.spaceship]) is valid between
arithmetic operands, yielding `bool` or (for `<=>`) `std::strong_ordering`;
operator functions for class or enumeration operands are given by `table`;
`static_cast` is available between comparison categories as in
[cmp.categories]; arithmetic types convert to `bool`. -/
def exampleSemantics
    (table : ResolutionContext → CompOp → Operand → Operand → OverloadResult) : Semantics where
  resolve := table
  builtinValid := fun _ a b => a.type.ty.isArithmetic && b.type.ty.isArithmetic
  exprOf := fun ctx op a b =>
    let builtin (op : CompOp) (a b : Operand) : Option Operand :=
      if a.type.ty.isArithmetic && b.type.ty.isArithmetic then
        some { type := if op == .spaceship then .unqual (exampleCategoryType .strongOrdering)
                        else boolType,
               category := .prvalue }
      else none
    if a.isClassOrEnum || b.isClassOrEnum then
      match table ctx op a b with
      | .selected c =>
        match c.rewritten with
        | none => some c.call
        | some (.equality _) => some { type := boolType, category := .prvalue }
        | some (.spaceship rev) =>
          let (l, r) := if rev then (zeroOperand, c.call) else (c.call, zeroOperand)
          if l.isClassOrEnum || r.isClassOrEnum then
            match table ctx op l r with
            | .selected c₂ => some c₂.call
            | _ => none
          else builtin op l r
      | _ => none
    else builtin op a b
  staticCastable := fun e t =>
    match exampleCategory e.type.removeCV, exampleCategory t with
    | some c₁, some c₂ => exampleCategoryConvertible c₁ c₂
    | _, _ => false
  implicitlyConvertibleToBool := fun e => e.type.ty.isArithmetic
  category := exampleCategory
  categoryType := exampleCategoryType
  category_categoryType := by intro c; cases c <;> rfl

end CppStd.Classes.Part04
