import CppStd.U.Ranges02.Common
import CppStd.U.Ranges02.Helpers
import CppStd.U.Ranges02.ViewInterface
import CppStd.U.Ranges02.Subrange
import CppStd.U.Ranges02.MoveWrap
import CppStd.U.Ranges02.Dangling
import CppStd.U.Ranges02.Conv
import CppStd.U.Ranges02.Factories
import CppStd.U.Ranges02.Adaptors

/-!
# Unit ranges-02: [range.utility] – [range.adaptor.object]

Formalization of lines 1745–4338 of the C++ working draft (`ranges.tex`,
commit f4ba2442b70de1934f88d00d66d45ada4a26de5c): range utilities, the view
interface, `subrange`, `movable-box`, dangling iterators, range conversions,
range factories and range adaptor objects.

The unit is split into helper modules under `CppStd/U/Ranges02/`, each covering
a group of subclauses:

| module | subclauses |
| ----- | ---------- |
| `CppStd.U.Ranges02.Common` | shared models: unsigned arithmetic, pointers, iterator operations |
| `CppStd.U.Ranges02.Helpers` | [range.utility.general], [range.utility.helpers] |
| `CppStd.U.Ranges02.ViewInterface` | [view.interface.general], [view.interface.members] |
| `CppStd.U.Ranges02.Subrange` | [range.subrange] – [range.subrange.access] |
| `CppStd.U.Ranges02.MoveWrap` | [range.move.wrap] |
| `CppStd.U.Ranges02.Dangling` | [range.dangling], [range.elementsof] |
| `CppStd.U.Ranges02.Conv` | [range.utility.conv.general], [range.utility.conv.to], [range.utility.conv.adaptors] |
| `CppStd.U.Ranges02.Factories` | [range.factories.general] – [range.istream.iterator] |
| `CppStd.U.Ranges02.Adaptors` | [range.adaptors.general], [range.adaptor.object] |
-/

namespace CppStd.Ranges02

/-- The draft subclauses formalized by this unit, in order. -/
def unitLabels : List String :=
  ["range.utility", "range.utility.general", "range.utility.helpers",
   "range.utility.conv", "range.utility.conv.general", "range.utility.conv.to",
   "range.utility.conv.adaptors", "range.subrange", "range.subrange.general",
   "range.subrange.ctor", "range.subrange.access",
   "view.interface", "view.interface.general", "view.interface.members",
   "range.move.wrap", "range.dangling", "range.elementsof",
   "range.factories", "range.factories.general", "range.empty.overview",
   "range.empty.view", "range.single.overview", "range.single.view",
   "range.iota.overview", "range.iota.view", "range.iota.iterator",
   "range.iota.sentinel", "range.repeat.overview", "range.repeat.view",
   "range.repeat.iterator", "range.istream.overview", "range.istream.view",
   "range.istream.iterator", "range.adaptors", "range.adaptors.general",
   "range.adaptor.object"]

end CppStd.Ranges02
