import CppStd.U.Statements01.Syntax
import CppStd.U.Statements01.Semantics
import CppStd.U.Statements01.Pre
import CppStd.U.Statements01.Select
import CppStd.U.Statements01.Iter
import CppStd.U.Statements01.Jump
import CppStd.U.Statements01.Decl
import CppStd.U.Statements01.Assert

/-!
# Statements ([stmt])

Root module of unit `statements-01`: clause [stmt] of the C++ working
draft ([stmt.pre]–[stmt.ambig]). The unit is organised into helper
modules under `CppStd/U/Statements01/`, each covering a group of
subclauses; everything lives in the namespace `CppStd.Statements01`.

- `CppStd.U.Statements01.Syntax`: abstract syntax of statements
  ([stmt.pre]/1–3, [gram.stmt]), statement sequences, handlers, sizes,
  structural equality, `IsSubstatement`, `Encloses`, `Within`.
- `CppStd.U.Statements01.Semantics`: the big-step relation `Steps` /
  `StepsSeq` over `Hooks` ([stmt.stmt.seq]), with `Result` for normal
  completion, `break`, `continue`, `return` and `goto`, and the loop
  relations `ForLoop`/`RangeLoop`.
- `CppStd.U.Statements01.Pre`: [stmt.pre] (statement kinds, null
  statements, control-flow-limited statements), [stmt.label] (labels,
  `case`/`default` well-formedness, `goto` targets), [stmt.expr],
  [stmt.block] (blocks with trailing labels).
- `CppStd.U.Statements01.Select`: [stmt.select], [stmt.if] (including
  `constexpr` `if`), [stmt.switch] (label selection and entry,
  init-statements).
- `CppStd.U.Statements01.Iter`: [stmt.iter], [stmt.while], [stmt.do],
  [stmt.for], [stmt.ranged], [stmt.expand].
- `CppStd.U.Statements01.Jump`: [stmt.jump], [stmt.break], [stmt.cont],
  [stmt.return], [stmt.return.coroutine], [stmt.goto].
- `CppStd.U.Statements01.Decl`: [stmt.dcl] (active variables, transfers
  of control, static initialization) and [stmt.ambig].
- `CppStd.U.Statements01.Assert`: [stmt.contract.assert].
-/

namespace CppStd.Statements01

/-- A unit-level summary used by the coverage record: the identifiers of
the subclauses of [stmt] formalized in this unit. -/
def subclauseIds : List String :=
  ["stmt", "stmt.pre", "stmt.label", "stmt.expr", "stmt.block", "stmt.select", "stmt.select.general",
    "stmt.if", "stmt.switch", "stmt.iter", "stmt.iter.general", "stmt.while", "stmt.do", "stmt.for",
    "stmt.ranged", "stmt.expand", "stmt.jump", "stmt.jump.general", "stmt.break", "stmt.cont",
    "stmt.return", "stmt.return.coroutine", "stmt.goto", "stmt.contract.assert", "stmt.dcl",
    "stmt.ambig"]

/-- The number of subclauses of [stmt] formalized in this unit. -/
example : subclauseIds.length = 26 := rfl

end CppStd.Statements01
