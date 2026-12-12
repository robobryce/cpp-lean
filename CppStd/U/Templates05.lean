import CppStd.U.Templates05.Types
import CppStd.U.Templates05.Match
import CppStd.U.Templates05.Call
import CppStd.U.Templates05.Order

/-!
# Templates (function templates, template argument deduction, overload resolution)

Unit templates-05 ([temp.fct.spec] to [temp.over]): the helper modules are
`CppStd.U.Templates05.Types` (types, template parameters, substitution),
`CppStd.U.Templates05.Match` (the deduction algorithm of [temp.deduct.type]),
`CppStd.U.Templates05.Call` ([temp.fct.spec], [temp.arg.explicit],
[temp.deduct.call], [temp.deduct.funcaddr], [temp.deduct.conv]) and
`CppStd.U.Templates05.Order` ([temp.deduct.partial], [temp.deduct.decl],
[temp.over]).
-/
