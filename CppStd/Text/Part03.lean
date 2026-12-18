import CppStd.Text.Part03.Clocale
import CppStd.Text.Part03.Encoding.IdTable
import CppStd.Text.Part03.Encoding.Id
import CppStd.Text.Part03.Encoding.CompName
import CppStd.Text.Part03.Encoding.Registry
import CppStd.Text.Part03.Encoding.Class
import CppStd.Text.Part03.Format.Spec
import CppStd.Text.Part03.Format.Formatter
import CppStd.Text.Part03.Format.Format
import CppStd.Text.Part03.Format.Syn
import CppStd.Text.Part03.Format.FloatType
import CppStd.Text.Part03.Format.OutputIter

/-!
# Unit text-03: [c.locales], [text.encoding], [format.string], [format.functions]

Formalization of `source/text.tex`, lines 4908–7014, of the C++ working draft.

- `CppStd.Text.Part03.Clocale` — [c.locales], [clocale.syn], [clocale.data.races].
- `CppStd.Text.Part03.Encoding.*` — [text.encoding.syn], [text.encoding.class]
  (overview, general, members, cmp, aliases, id, hash).
- `CppStd.Text.Part03.Format.*` — [format.syn], [format.string.general],
  [format.string.std], [format.err.report], [format.fmt.string],
  [format.functions].

Everything is declared in `namespace CppStd.Text.Part03`.
-/
