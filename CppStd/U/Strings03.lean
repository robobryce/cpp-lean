/-
# Unit strings-03: [string.nonmembers] and the trailing subclauses of `<string>`

Formalization of `source/strings.tex` lines 4727–5561 of the C++ working
draft ([string.nonmembers] through [cstring.syn]). A `basic_string` is
modelled by its character sequence (`CppStd.Strings03.BasicString`, with
the member functions used by this unit: `append`, `insertAt`,
`insertBefore`, `pushBack`, `eraseRange`, `cStr`, `toView`), character
traits by `CppStd.Strings03.CharTraits` and comparisons by `viewCompare`
([string.view.comparison]), proved to be a strict total order.

Subclause map:

| Subclause             | Module                         | Content |
|-----------------------|--------------------------------|---------|
| [string.op.plus]      | `CppStd.U.Strings03.OpPlus`    | the 16 `operator+` overloads, their "Equivalent to" programs as strategies, deduction of `charT` |
| [string.cmp]           | `CppStd.U.Strings03.Cmp`       | `operator==` / `operator<=>` as `basic_string_view` comparisons, comparison category |
| [string.special]      | `CppStd.U.Strings03.Special`   | non-member `swap`, `noexcept(noexcept(lhs.swap(rhs)))` |
| [string.io]           | `CppStd.U.Strings03.Io`        | `operator>>`, `operator<<`, `getline` (4 overloads) with `failbit`/`width`/`max_size` rules |
| [string.erasure]      | `CppStd.U.Strings03.Erasure`   | `erase(str, c)`, `erase_if(str, pred)` via `remove` |
| [string.conversions]  | `CppStd.U.Strings03.Conversions` | `to_string`/`to_wstring`, `stoi`…`stold` and wide forms with `invalid_argument`/`out_of_range` |
| [basic.string.hash]   | `CppStd.U.Strings03.HashLiterals` | the five `hash` specializations, `hash<S>()(s) == hash<SV>()(SV(s))` |
| [basic.string.literals] | `CppStd.U.Strings03.HashLiterals` | `operator""s` for the five string types |
| [cstring.syn]         | `CppStd.U.Strings03.CStrings`  | the `<cstring>` synopsis, freestanding marks, signal-safety and object creation of `memcpy`/`memmove` |
-/

import CppStd.U.Strings03.Basic
import CppStd.U.Strings03.OpPlus
import CppStd.U.Strings03.Cmp
import CppStd.U.Strings03.Special
import CppStd.U.Strings03.Erasure
import CppStd.U.Strings03.Conversions
import CppStd.U.Strings03.Io
import CppStd.U.Strings03.HashLiterals
import CppStd.U.Strings03.CStrings
