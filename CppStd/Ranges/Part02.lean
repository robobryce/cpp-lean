import CppStd.Ranges.Part02.Common
import CppStd.Ranges.Part02.Helpers
import CppStd.Ranges.Part02.ViewInterface
import CppStd.Ranges.Part02.Subrange
import CppStd.Ranges.Part02.MoveWrap
import CppStd.Ranges.Part02.Dangling
import CppStd.Ranges.Part02.Conv
import CppStd.Ranges.Part02.Factories
import CppStd.Ranges.Part02.Adaptors

/-!
# Unit ranges-02: [range.utility] – [range.adaptor.object]

Formalization of lines 1745–4338 of the C++ working draft (`ranges.tex`,
commit f4ba2442b70de1934f88d00d66d45ada4a26de5c): range utilities, the view
interface, `subrange`, `movable-box`, dangling iterators, range conversions,
range factories and range adaptor objects.

The unit is split into helper modules under `CppStd/Ranges/Part02/`, each covering
a group of subclauses:

| module | subclauses |
| ----- | ---------- |
| `CppStd.Ranges.Part02.Common` | shared models: unsigned arithmetic, pointers, iterator operations |
| `CppStd.Ranges.Part02.Helpers` | [range.utility.general], [range.utility.helpers] |
| `CppStd.Ranges.Part02.ViewInterface` | [view.interface.general], [view.interface.members] |
| `CppStd.Ranges.Part02.Subrange` | [range.subrange] – [range.subrange.access] |
| `CppStd.Ranges.Part02.MoveWrap` | [range.move.wrap] |
| `CppStd.Ranges.Part02.Dangling` | [range.dangling], [range.elementsof] |
| `CppStd.Ranges.Part02.Conv` | [range.utility.conv.general], [range.utility.conv.to], [range.utility.conv.adaptors] |
| `CppStd.Ranges.Part02.Factories` | [range.factories.general] – [range.istream.iterator] |
| `CppStd.Ranges.Part02.Adaptors` | [range.adaptors.general], [range.adaptor.object] |
-/

namespace CppStd.Ranges.Part02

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

end CppStd.Ranges.Part02
