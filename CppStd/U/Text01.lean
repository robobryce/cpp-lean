import CppStd.U.Text01.Charconv
import CppStd.U.Text01.CharconvFloat
import CppStd.U.Text01.Locale.Syn
import CppStd.U.Text01.Locale.Ctype
import CppStd.U.Text01.Locale.CtypeChar
import CppStd.U.Text01.Locale.Codecvt
import CppStd.U.Text01.Locale.Categories
import CppStd.U.Text01.Locale.Locale
import CppStd.U.Text01.Locale.General
import CppStd.U.Text01.Locale.Operators

/-!
# Text processing library (unit text-01)

Draft: `source/text.tex`, lines 1–2391: Clause [text] through
[locale.codecvt.byname].

The unit is split into helper modules, one per group of subclauses:

- `CppStd.U.Text01.Charconv`: [charconv], [charconv.syn],
  [charconv.to.chars], [charconv.from.chars] (integer conversions).
- `CppStd.U.Text01.CharconvFloat`: the floating-point overloads of
  [charconv.to.chars] and [charconv.from.chars].
- `CppStd.U.Text01.Locale.Syn`: [text.general] Table [text.summary],
  [localization.general], [locale.syn], [locale.category], [locale.types].
- `CppStd.U.Text01.Locale.Categories`: [locale.categories.general].
- `CppStd.U.Text01.Locale.Ctype`: [category.ctype.general],
  [locale.ctype.general], [locale.ctype.members], [locale.ctype.virtuals],
  [locale.ctype.byname].
- `CppStd.U.Text01.Locale.CtypeChar`: [facet.ctype.special.general],
  [facet.ctype.char.dtor], [facet.ctype.char.members],
  [facet.ctype.char.statics], [facet.ctype.char.virtuals].
- `CppStd.U.Text01.Locale.Codecvt`: [locale.codecvt.general],
  [locale.codecvt.members], [locale.codecvt.virtuals], [locale.codecvt.byname].
- `CppStd.U.Text01.Locale.Locale`: [locales], [locale.general],
  [locale.facet], [locale.id], [locale.cons], [locale.members],
  [locale.operators], [locale.statics], [locale.global.templates],
  [locale.convenience] ([classification], [conversions.character]).
- `CppStd.U.Text01.Locale.General`: the `operator<<` example of
  [locale.general]/3, the footnote of [locale.facet]/1 (deleted copy
  operations of `locale::facet` and `locale::id`) and the initialization
  note of [locale.id]/2.
- `CppStd.U.Text01.Locale.Operators`: the comparator requirements of
  [locale.operators]/4 and the `std::sort` example of [locale.operators]/5.

Everything is declared in the namespace `CppStd.Text01`.
-/
