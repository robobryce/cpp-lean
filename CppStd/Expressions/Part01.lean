import CppStd.Expressions.Part01.Params
import CppStd.Expressions.Part01.DecEq
import CppStd.Expressions.Part01.Qual
import CppStd.Expressions.Part01.ValueCategory
import CppStd.Expressions.Part01.TypeContext
import CppStd.Expressions.Part01.Conversions

/-!
# [expr]: expressions (unit `expressions-01`, lines 1–1292 of the draft)

The unit covers the general properties and categories of expressions
([expr], [expr.pre], [expr.prop], [basic.lval], [expr.type], [expr.context])
and the standard conversions ([conv.general] through [conv.bool]), ending with
the usual arithmetic conversions ([expr.arith.conv]).

The module is split into helper files:

* `CppStd.Expressions.Part01.Params` — implementation parameters (integral
  conversion ranks, floating-point ranks, class hierarchy) and the integral
  conversion operation ([conv.rank], [conv.integral]).
* `CppStd.Expressions.Part01.DecEq` — decidable equality of `QualType` and
  `CppType`, needed to decide the qualification-related relations.
* `CppStd.Expressions.Part01.Qual` — cv-qualification decomposition, similarity
  and qualification conversions ([conv.qual]).
* `CppStd.Expressions.Part01.ValueCategory` — expressions, operators, value
  categories and the properties of expressions ([expr], [expr.pre],
  [expr.prop], [basic.lval]).
* `CppStd.Expressions.Part01.TypeContext` — the type of an expression, the
  composite pointer type, context dependence and the general rules of
  standard conversions ([expr.type], [expr.context], [conv.general]).
* `CppStd.Expressions.Part01.Conversions` — the individual standard conversions
  and the usual arithmetic conversions ([conv.lval] … [conv.bool],
  [expr.arith.conv]).
-/
