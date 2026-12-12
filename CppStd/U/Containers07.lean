import CppStd.U.Containers07.Basic
import CppStd.U.Containers07.Members
import CppStd.U.Containers07.Synopsis
import CppStd.U.Containers07.Adaptors
import CppStd.U.Containers07.Overview

/-!
# containers-07: [unord] ... [queue.syn]

Formalization of `source/containers.tex` lines 13465-15830: the unordered associative
containers `unordered_map`, `unordered_multimap`, `unordered_set`,
`unordered_multiset`, the general container-adaptor rules, and the `<queue>` synopsis.

* `Containers07.Basic`: abstract state, constructors, `erase_if`.
* `Containers07.Members`: element access and modifiers.
* `Containers07.Synopsis`: header and class synopses, deduction guides.
* `Containers07.Adaptors`: [container.adaptors.general], [queue.syn].
* `Containers07.Overview`: the scope paragraphs /3 of the four overviews (requirement
  table rows, which synopsis declarations they cover, the additional information of
  the range constructors).
-/
