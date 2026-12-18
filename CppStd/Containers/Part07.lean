import CppStd.Containers.Part07.Basic
import CppStd.Containers.Part07.Members
import CppStd.Containers.Part07.Synopsis
import CppStd.Containers.Part07.Adaptors
import CppStd.Containers.Part07.Overview

/-!
# containers-07: [unord] ... [queue.syn]

Formalization of `source/containers.tex` lines 13465-15830: the unordered associative
containers `unordered_map`, `unordered_multimap`, `unordered_set`,
`unordered_multiset`, the general container-adaptor rules, and the `<queue>` synopsis.

* `Containers.Part07.Basic`: abstract state, constructors, `erase_if`.
* `Containers.Part07.Members`: element access and modifiers.
* `Containers.Part07.Synopsis`: header and class synopses, deduction guides.
* `Containers.Part07.Adaptors`: [container.adaptors.general], [queue.syn].
* `Containers.Part07.Overview`: the scope paragraphs /3 of the four overviews (requirement
  table rows, which synopsis declarations they cover, the additional information of
  the range constructors).
-/
