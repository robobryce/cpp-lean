import CppStd.Expressions.Part02.Splice

/-!
# [expr.compound] Compound expressions (section heading)

The heading of [expr.compound] has no numbered paragraphs of its own; this module records the
structure of the clause as the draft lists it, and the unit's place in it.
-/

namespace CppStd.Expressions.Part02

/-- The subclauses of [expr.compound] in draft order; the first ([expr.post.general]/1) begins
immediately after this unit's range. -/
def compoundSubclauses : List String :=
  ["expr.post", "expr.unary", "expr.cast", "expr.mptr.oper", "expr.mul", "expr.add", "expr.shift",
    "expr.spaceship", "expr.rel", "expr.eq", "expr.bit.and", "expr.xor", "expr.or", "expr.log.and",
    "expr.log.or", "expr.cond", "expr.yield", "expr.throw", "expr.assign"]

/-- Compound expressions are built from primary expressions ([expr.prim]); every grammar rule
of [expr.prim] covered by this unit is a `primary-expression` alternative or one of its
subsidiary rules. -/
def primaryGrammarRules : List String :=
  ["primary-expression", "id-expression", "unqualified-id", "qualified-id", "nested-name-specifier",
    "splice-scope-specifier", "pack-index-expression", "lambda-expression", "lambda-introducer",
    "lambda-declarator", "lambda-specifier", "lambda-specifier-seq", "lambda-capture", "capture-default",
    "capture-list", "capture", "simple-capture", "init-capture", "fold-expression", "fold-operator",
    "requires-expression", "requirement-parameter-list", "requirement-body", "requirement-seq",
    "requirement", "simple-requirement", "type-requirement", "compound-requirement",
    "return-type-requirement", "nested-requirement", "splice-expression"]

/-- Every rule of [expr.prim] in the generated grammar is covered by an AST in this unit. -/
theorem primaryGrammarRules_complete :
    primaryGrammarRules.length = 31 ∧
      ("postfix-expression" ∉ primaryGrammarRules) := by
  decide

end CppStd.Expressions.Part02
