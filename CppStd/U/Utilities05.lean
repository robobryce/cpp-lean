import CppStd.U.Utilities05.Types
import CppStd.U.Utilities05.Model
import CppStd.U.Utilities05.ObjectCons
import CppStd.U.Utilities05.ObjectAssign
import CppStd.U.Utilities05.ObjectObs
import CppStd.U.Utilities05.Void
import CppStd.U.Utilities05.VoidObs

/-!
# [expected.expected], [expected.void]: class template `expected`

Unit `utilities-05`: `source/utilities.tex` lines 8478–10897.

* `Types`: type-level vocabulary (`TypeEnv`: the type traits the subclauses
  refer to; valid value types; [expected.object.cons]/1).
* `Model`: abstract state (`Expected`, `VoidExpected`), the exposition-only
  representation, exceptions, hardened preconditions, synopsis vocabulary.
* `ObjectCons`: [expected.object.general], [expected.object.cons],
  [expected.object.dtor].
* `ObjectAssign`: [expected.object.assign], [expected.object.swap].
* `ObjectObs`: [expected.object.obs], [expected.object.monadic],
  [expected.object.eq].
* `Void`: [expected.void.general], [expected.void.cons], [expected.void.dtor],
  [expected.void.assign], [expected.void.swap].
* `VoidObs`: [expected.void.obs], [expected.void.monadic], [expected.void.eq].
-/
