import CppStd.Overloading.Part01.Base
import CppStd.Overloading.Part01.Viable
import CppStd.Overloading.Part01.Funcs
import CppStd.Overloading.Part01.Resolve
import CppStd.Overloading.Part01.Toy
import CppStd.Overloading.Part01.Call
import CppStd.Overloading.Part01.Oper
import CppStd.Overloading.Part01.Init
import CppStd.Overloading.Part01.DeductType
import CppStd.Overloading.Part01.Deduct
import CppStd.Overloading.Part01.DeductExamples
import CppStd.Overloading.Part01.Examples

/-!
# Overloading ([over])

This unit formalizes clause [over] of the working draft: overload resolution
and its contexts. The module is split by subclause group:

| Module          | Subclauses                                                       |
|:----------------|:-----------------------------------------------------------------|
| `Base`          | shared vocabulary: candidates, parameters, the oracle of [over.ics] and [over.best] |
| `Viable`        | [over.match.viable]                                              |
| `Funcs`         | [over.match.funcs.general]                                       |
| `Resolve`       | [over.pre], [over.match.general]                                 |
| `Toy`           | an executable model of the oracle, used for the examples         |
| `Call`          | [over.match.call.general], [over.call.func], [over.call.object]  |
| `Oper`          | [over.match.oper], including Table [over.match.oper]              |
| `Init`          | [over.match.ctor], [over.match.copy], [over.match.conv], [over.match.ref], [over.match.list] |
| `DeductType`    | template argument deduction from types ([temp.deduct.type]), used by the unit's examples |
| `Deduct`        | [over.match.class.deduct]                                        |
| `DeductExamples` | a model of template argument deduction and of the tie-breakers of [over.match.best], with checks of the examples of [over.match.class.deduct]/2 and /10 |
| `Examples`      | checks of the draft's examples for operators, list-initialization and deduction |

Facts owned by other subclauses (implicit conversion sequences, constraints,
accessibility, the better-than relation, template argument deduction) are
supplied through the `Oracles` structure; the rules of this clause are stated
on top of it as Bool-valued decision procedures with `= true ↔` theorems, and
the consequences as `Conformance` values.
-/
