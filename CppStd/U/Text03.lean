import CppStd.U.Text03.Clocale
import CppStd.U.Text03.Encoding.IdTable
import CppStd.U.Text03.Encoding.Id
import CppStd.U.Text03.Encoding.CompName
import CppStd.U.Text03.Encoding.Registry
import CppStd.U.Text03.Encoding.Class
import CppStd.U.Text03.Format.Spec
import CppStd.U.Text03.Format.Formatter
import CppStd.U.Text03.Format.Format
import CppStd.U.Text03.Format.Syn
import CppStd.U.Text03.Format.FloatType
import CppStd.U.Text03.Format.OutputIter

/-!
# Unit text-03: [c.locales], [text.encoding], [format.string], [format.functions]

Formalization of `source/text.tex`, lines 4908–7014, of the C++ working draft.

- `CppStd.U.Text03.Clocale` — [c.locales], [clocale.syn], [clocale.data.races].
- `CppStd.U.Text03.Encoding.*` — [text.encoding.syn], [text.encoding.class]
  (overview, general, members, cmp, aliases, id, hash).
- `CppStd.U.Text03.Format.*` — [format.syn], [format.string.general],
  [format.string.std], [format.err.report], [format.fmt.string],
  [format.functions].

Everything is declared in `namespace CppStd.Text03`.
-/
