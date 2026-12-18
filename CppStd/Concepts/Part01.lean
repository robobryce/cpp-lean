import CppStd.Concepts.Part01.Types
import CppStd.Concepts.Part01.Equality
import CppStd.Concepts.Part01.LangConcepts
import CppStd.Concepts.Part01.Toy
import CppStd.Concepts.Part01.Swap
import CppStd.Concepts.Part01.Compare
import CppStd.Concepts.Part01.Callable
import CppStd.Concepts.Part01.General

/-!
# [concepts] Concepts library (source/concepts.tex, lines 1–1371)

* `Concepts.Part01.Types`: type traits and the `Lang` structure of core-language
  oracles owned by other clauses.
* `Concepts.Part01.Equality`: [concepts.general], [concepts.equality].
* `Concepts.Part01.LangConcepts`: [concepts.syn], [concept.same] … [concept.copyconstructible]
  (except [concept.swappable]).
* `Concepts.Part01.Toy`: a small concrete `Lang` used for checks.
* `Concepts.Part01.Swap`: [concept.swappable].
* `Concepts.Part01.Compare`: [concepts.compare].
* `Concepts.Part01.Callable`: [concepts.object], [concepts.callable].
* `Concepts.Part01.General`: scope paragraphs ([concepts.general]/1, [concepts.lang.general]/1,
  [concepts.compare.general]/1, [concepts.callable.general]/1), customization notes
  ([concept.commonref]/3, [concept.common]/3) and [concept.assignable]/2.

A concept is formalized in two parts: its *satisfaction* (a `Bool`-valued
function of types, following the concept's definition) and what it means to
*model* it (a `Prop` over a semantic interpretation of the required
expressions), tied together below.
-/

namespace CppStd.Concepts.Part01
open CppStd

/-- [concepts.syn]: every synopsis entry belongs to exactly one group, with
18 language, 4 comparison, 4 object and 6 callable entries. -/
example : synopsis.all (fun e => (conceptGroup e.name).isSome) = true ∧
    (synopsis.filter (fun e => conceptGroup e.name == some .lang)).length = 18 ∧
    (synopsis.filter (fun e => conceptGroup e.name == some .compare)).length = 4 ∧
    (synopsis.filter (fun e => conceptGroup e.name == some .object)).length = 4 ∧
    (synopsis.filter (fun e => conceptGroup e.name == some .callable)).length = 6 := by decide

end CppStd.Concepts.Part01
