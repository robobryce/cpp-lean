import CppStd.Templates.Part05.Types
import CppStd.Templates.Part05.Match
import CppStd.Templates.Part05.Call
import CppStd.Templates.Part05.Order
import CppStd.Templates.Part05.DeductGeneral
import CppStd.Templates.Part05.PartialOrder
import CppStd.Templates.Part05.DeductType

/-!
# Templates (function templates, template argument deduction, overload resolution)

Unit templates-05 ([temp.fct.spec] to [temp.over]): the helper modules are
`CppStd.Templates.Part05.Types` (types, template parameters, substitution),
`CppStd.Templates.Part05.Match` (the deduction algorithm of [temp.deduct.type]),
`CppStd.Templates.Part05.Call` ([temp.fct.spec], [temp.arg.explicit],
[temp.deduct.call], [temp.deduct.funcaddr], [temp.deduct.conv]) and
`CppStd.Templates.Part05.Order` ([temp.deduct.partial], [temp.deduct.decl],
[temp.over]), `CppStd.Templates.Part05.DeductGeneral` ([temp.deduct.general]/3
and /6, [temp.deduct.type]/22), `CppStd.Templates.Part05.PartialOrder`
([temp.deduct.partial]/12 and /13) and `CppStd.Templates.Part05.DeductType`
([temp.deduct.type]/3 and /4).
-/
