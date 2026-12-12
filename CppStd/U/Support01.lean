import CppStd.U.Support01.CHeaders
import CppStd.U.Support01.Cstddef
import CppStd.U.Support01.Byte
import CppStd.U.Support01.VersionData
import CppStd.U.Support01.Version
import CppStd.U.Support01.LimitsSyn
import CppStd.U.Support01.NumericLimits
import CppStd.U.Support01.NumericSpecial
import CppStd.U.Support01.Climits
import CppStd.U.Support01.Cstdint
import CppStd.U.Support01.StartTerm
import CppStd.U.Support01.General

/-!
# Language support library ([support]) — unit `support-01`

Formalization of `/home/ubuntu/repos/cppdraft/source/support.tex`
lines 1–2233: [support.general], [support.types] (`<cstddef>`, `<cstdlib>`,
`nullptr`, layout, `byte` operations), [support.limits] (`<version>`,
`<limits>`, `float_round_style`, `numeric_limits`, its members and
specializations, `<climits>`, `<cfloat>`), [support.arith.types] (`<cstdint>`,
`<stdfloat>`) and [support.start.term].

The unit is split by subclause group; this module imports all parts.
-/

