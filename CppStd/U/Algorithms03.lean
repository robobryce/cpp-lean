import CppStd.U.Algorithms03.Results
import CppStd.U.Algorithms03.Quantifiers
import CppStd.U.Algorithms03.Scan
import CppStd.U.Algorithms03.Scan2
import CppStd.U.Algorithms03.Find
import CppStd.U.Algorithms03.Search
import CppStd.U.Algorithms03.Foreach
import CppStd.U.Algorithms03.ForeachParallel
import CppStd.U.Algorithms03.Fold

/-!
# Unit algorithms-03: [algorithms.results], [alg.nonmodifying]

Imports the helper modules of the unit. The subclauses are distributed as
follows:

| Module | Subclauses |
|---|---|
| `CppStd.U.Algorithms03.Results` | [algorithms.results] |
| `CppStd.U.Algorithms03.Quantifiers` | [alg.all.of], [alg.any.of], [alg.none.of] |
| `CppStd.U.Algorithms03.Scan` | [alg.contains], [alg.find] |
| `CppStd.U.Algorithms03.Scan2` | [alg.find.last], [alg.find.end], [alg.find.first.of], [alg.adjacent.find] |
| `CppStd.U.Algorithms03.Find` | [alg.count], [alg.mismatch], [alg.equal], [alg.is.permutation], [alg.search], [alg.starts.with], [alg.ends.with] |
| `CppStd.U.Algorithms03.Foreach` | [alg.foreach] |
| `CppStd.U.Algorithms03.ForeachParallel` | [alg.foreach] (execution-policy overloads, element copies, state accumulation) |
| `CppStd.U.Algorithms03.Fold` | [alg.fold] |

The algorithm specifications live in `CppStd.U.Algorithms03.Find`
([alg.contains] through [alg.is.permutation]) and
`CppStd.U.Algorithms03.Search` ([alg.search], [alg.starts.with],
[alg.ends.with]), in the order of the draft, and
`CppStd.U.Algorithms03.Quantifiers` ([alg.all.of], [alg.any.of], [alg.none.of]);
`Results` holds the `ranges` alias templates of [algorithms.results], `Scan`,
`Scan2` and `Common` the shared scan machinery and the synopsis model
(overloads, iterator categories, mandates), `Foreach` is [alg.foreach] and
`Fold` is [alg.fold].

Ranges are modelled as lists, iterators as positions and predicates as
Boolean functions; each algorithm returns its result together with the number
of applications of its function objects, so that the Complexity paragraphs
are stated as theorems.
-/
