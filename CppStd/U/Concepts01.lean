import CppStd.U.Concepts01.Types
import CppStd.U.Concepts01.Equality
import CppStd.U.Concepts01.LangConcepts
import CppStd.U.Concepts01.Toy
import CppStd.U.Concepts01.Swap
import CppStd.U.Concepts01.Compare
import CppStd.U.Concepts01.Callable

/-!
# [concepts] Concepts library (source/concepts.tex, lines 1–1371)

* `Concepts01.Types`: type traits and the `Lang` structure of core-language
  oracles owned by other clauses.
* `Concepts01.Equality`: [concepts.general], [concepts.equality].
* `Concepts01.LangConcepts`: [concepts.syn], [concept.same] … [concept.copyconstructible]
  (except [concept.swappable]).
* `Concepts01.Toy`: a small concrete `Lang` used for checks.
* `Concepts01.Swap`: [concept.swappable].
* `Concepts01.Compare`: [concepts.compare].
* `Concepts01.Callable`: [concepts.object], [concepts.callable].

A concept is formalized in two parts: its *satisfaction* (a `Bool`-valued
function of types, following the concept's definition) and what it means to
*model* it (a `Prop` over a semantic interpretation of the required
expressions), tied together below.
-/

namespace CppStd.Concepts01
open CppStd

/-- [concepts.general]/1, [concepts.lang.general]/1, [concepts.callable.general]/1:
the classification of this Clause's concepts by subclause: every concept of
the synopsis [concepts.syn] is a language-related concept, a comparison
concept, an object concept or a callable concept. -/
inductive ConceptGroup where
  /-- [concepts.lang]: core language concepts. -/
  | lang
  /-- [concepts.compare]: comparison concepts. -/
  | compare
  /-- [concepts.object]: object concepts. -/
  | object
  /-- [concepts.callable]: callable concepts. -/
  | callable
  deriving Repr, DecidableEq

/-- [concepts.syn]: the group under which the synopsis declares each name
(the `// [concepts.lang]`, `// [concepts.compare]`, ... section comments). -/
def conceptGroup (name : String) : Option ConceptGroup :=
  if name ∈ ["same_as", "derived_from", "convertible_to", "common_reference_with", "common_with",
      "integral", "signed_integral", "unsigned_integral", "floating_point", "assignable_from",
      "swap", "swappable", "swappable_with", "destructible", "constructible_from",
      "default_initializable", "move_constructible", "copy_constructible"] then some .lang
  else if name ∈ ["equality_comparable", "equality_comparable_with", "totally_ordered",
      "totally_ordered_with"] then some .compare
  else if name ∈ ["movable", "copyable", "semiregular", "regular"] then some .object
  else if name ∈ ["invocable", "regular_invocable", "predicate", "relation",
      "equivalence_relation", "strict_weak_order"] then some .callable
  else none

/-- [concepts.syn]: every synopsis entry belongs to exactly one group, with
18 language, 4 comparison, 4 object and 6 callable entries. -/
example : synopsis.all (fun e => (conceptGroup e.name).isSome) = true ∧
    (synopsis.filter (fun e => conceptGroup e.name == some .lang)).length = 18 ∧
    (synopsis.filter (fun e => conceptGroup e.name == some .compare)).length = 4 ∧
    (synopsis.filter (fun e => conceptGroup e.name == some .object)).length = 4 ∧
    (synopsis.filter (fun e => conceptGroup e.name == some .callable)).length = 6 := by decide

end CppStd.Concepts01
