import CppStd.Support.Part01.CHeaders
import CppStd.Support.Part01.Cstddef
import CppStd.Support.Part01.Byte
import CppStd.Support.Part01.VersionData
import CppStd.Support.Part01.Version
import CppStd.Support.Part01.LimitsSyn
import CppStd.Support.Part01.NumericLimits
import CppStd.Support.Part01.NumericSpecial
import CppStd.Support.Part01.Climits
import CppStd.Support.Part01.Cstdint
import CppStd.Support.Part01.StartTerm
import CppStd.Support.Part01.General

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

