import CppStd.Diagnostics.Part01.Basic
import CppStd.Diagnostics.Part01.Exceptions
import CppStd.Diagnostics.Part01.Assert
import CppStd.Diagnostics.Part01.Errno
import CppStd.Diagnostics.Part01.SysErr
import CppStd.Diagnostics.Part01.SysErrFmt
import CppStd.Diagnostics.Part01.Stacktrace
import CppStd.Diagnostics.Part01.BasicStacktrace
import CppStd.Diagnostics.Part01.Supplement

/-!
# [diagnostics] Diagnostics library (unit `diagnostics-01`)

Formalization of `source/diagnostics.tex` lines 1-2508: [std.exceptions],
[assertions], [errno], [syserr] and [stacktrace]. The content lives in the
helper modules imported above; everything is declared in
`namespace CppStd.Diagnostics.Part01`.
-/
