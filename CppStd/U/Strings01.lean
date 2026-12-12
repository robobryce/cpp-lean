import CppStd.U.Strings01.General
import CppStd.U.Strings01.Traits
import CppStd.U.Strings01.TraitsSpecializations
import CppStd.U.Strings01.StringView.General
import CppStd.U.Strings01.StringView.Iter
import CppStd.U.Strings01.StringView.Find
import CppStd.U.Strings01.StringView.Ops
import CppStd.U.Strings01.StringView.NonMember
import CppStd.U.Strings01.BasicString
import CppStd.U.Strings01.Scope

/-!
# Unit `strings-01`: [strings.general], [char.traits], [string.view], [string.classes.general],
# [string.syn], [basic.string.general], [string.require]

Draft: `source/strings.tex`, lines 1–2447 (the `basic_string` class definition
members from [basic.string.cons] onwards belong to later units).

## Contents

- `CppStd.U.Strings01.General`: [strings.general], the character traits summary table,
  the `Lang` oracle record, exception names, `npos`.
- `CppStd.U.Strings01.Traits`: [char.traits.general], [char.traits.require] (Table
  [char.traits.req]), [char.traits.typedefs].
- `CppStd.U.Strings01.TraitsSpecializations`: [char.traits.specializations] for
  `char`, `char8_t`, `char16_t`, `char32_t`, `wchar_t`.
- `CppStd.U.Strings01.StringView.General`: [string.view.general], [string.view.synop],
  [string.view.template.general], [string.view.cons], [string.view.deduct].
- `CppStd.U.Strings01.StringView.Iter`: [string.view.iterators], [string.view.capacity],
  [string.view.access], [string.view.modifiers].
- `CppStd.U.Strings01.StringView.Find`: [string.view.find].
- `CppStd.U.Strings01.StringView.Ops`: [string.view.ops].
- `CppStd.U.Strings01.StringView.NonMember`: [string.view.comparison], [string.view.io],
  [string.view.hash], [string.view.literals].
- `CppStd.U.Strings01.BasicString`: [string.classes.general], [string.syn],
  [basic.string.general], [string.require].
- `CppStd.U.Strings01.Scope`: the scope paragraphs [strings.general]/1 (components
  manipulating sequences of char-like types), [char.traits.general]/2 and /3 (the
  members `traits` provides; the `(charT, traits)` pair and ill-formedness), and
  [string.view.cons]/11 (the lvalue `d` and the constraints of the `(R&&)` constructor).
-/
