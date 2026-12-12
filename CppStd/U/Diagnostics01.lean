import CppStd.U.Diagnostics01.Basic
import CppStd.U.Diagnostics01.Exceptions
import CppStd.U.Diagnostics01.Assert
import CppStd.U.Diagnostics01.Errno
import CppStd.U.Diagnostics01.SysErr
import CppStd.U.Diagnostics01.SysErrFmt
import CppStd.U.Diagnostics01.Stacktrace
import CppStd.U.Diagnostics01.BasicStacktrace
import CppStd.U.Diagnostics01.Supplement

/-!
# [diagnostics] Diagnostics library (unit `diagnostics-01`)

Formalization of `source/diagnostics.tex` lines 1-2508: [std.exceptions],
[assertions], [errno], [syserr] and [stacktrace]. The content lives in the
helper modules imported above; everything is declared in
`namespace CppStd.Diagnostics01`.
-/
