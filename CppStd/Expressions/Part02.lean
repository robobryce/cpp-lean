import CppStd.Expressions.Part02.Compound
import CppStd.Expressions.Part02.IdUnqualExample
import CppStd.Expressions.Part02.IdQualType
import CppStd.Expressions.Part02.ReqGeneralExample

/-!
# Unit `expressions-02`: [expr.prim] primary expressions and the [expr.compound] heading

Formalization of lines 1293–3771 of `expressions.tex`: subclauses [expr.prim],
[expr.prim.grammar], [expr.prim.literal], [expr.prim.this], [expr.prim.paren], [expr.prim.id]
([expr.prim.id.general], [expr.prim.id.unqual], [expr.prim.id.qual], [expr.prim.pack.index],
[expr.prim.id.dtor]), [expr.prim.lambda] ([expr.prim.lambda.general], [expr.prim.lambda.closure],
[expr.prim.lambda.capture]), [expr.prim.fold], [expr.prim.req] ([expr.prim.req.general],
[expr.prim.req.simple], [expr.prim.req.type], [expr.prim.req.compound], [expr.prim.req.nested]),
[expr.prim.splice], and the heading of [expr.compound].

## Module layout
- `Basic`: shared vocabulary (reference/pointer builders, `ExprInfo`, type adjustment, `decltype`
  rules, scopes, entity descriptions).
- `Prim`: [expr.prim.grammar], [expr.prim.literal], [expr.prim.this], [expr.prim.paren].
- `Id`, `IdUnqual`, `IdQual`: [expr.prim.id], [expr.prim.id.general], [expr.prim.id.unqual],
  [expr.prim.id.qual], [expr.prim.pack.index], [expr.prim.id.dtor].
- `IdUnqualExample`: the case analysis of the type rule [expr.prim.id.unqual]/4–/10 (paragraph
  /10 as a theorem) and a transcription of the example of [expr.prim.id.unqual]/4.
- `IdQualType`: the type rules [expr.prim.id.qual]/7–/8 and the example of [expr.prim.id.qual]/2.
- `ReqGeneralExample`: how requirements are checked ([expr.prim.req.general]/1) and a
  transcription of the example of [expr.prim.req.general]/3 (concept `R`, requires-clause).
- `LambdaGeneral`, `LambdaClosure`, `LambdaCapture`: [expr.prim.lambda] and its subclauses.
- `Fold`: [expr.prim.fold]. `Req`: [expr.prim.req] and its subclauses.
- `Splice`: [expr.prim.splice]. `Compound`: the [expr.compound] heading.

Every grammar rule of [expr.prim] in `CppStd.Grammar.Rules` (`rule_expressions_0` through
`rule_expressions_30`) is covered by an AST type together with a `grammar` function and a
`CoversRule` theorem. Requirements are stated with `CppStd.Requirement`; behavioral notes are
stated with `CppStd.BehaviorClass` where the draft gives one.
-/
