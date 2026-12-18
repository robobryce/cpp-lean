import CppStd.Algorithms.Part02.Syn.Part1
import CppStd.Algorithms.Part02.Syn.Part2
import CppStd.Algorithms.Part02.Syn.Part3
import CppStd.Algorithms.Part02.Syn.Part4
import CppStd.Algorithms.Part02.Syn.Part5
import CppStd.Algorithms.Part02.Syn.Part6
import CppStd.Algorithms.Part02.Syn.Part7
import CppStd.Algorithms.Part02.Syn.Part8
import CppStd.Algorithms.Part02.Syn.Part9
import CppStd.Algorithms.Part02.Syn.Part10
import CppStd.Algorithms.Part02.Syn.Part11
import CppStd.Algorithms.Part02.Syn.Part12
import CppStd.Algorithms.Part02.Syn.Part13
import CppStd.Algorithms.Part02.Syn.Part14

/-!
# [algorithm.syn] — the whole synopsis and its section table
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn]: every declaration of the `<algorithm>` synopsis, in draft
order. -/
def synopsis : List Decl :=
  Syn.part1 ++ Syn.part2 ++ Syn.part3 ++ Syn.part4 ++ Syn.part5 ++ Syn.part6 ++ Syn.part7 ++ Syn.part8 ++ Syn.part9 ++ Syn.part10 ++ Syn.part11 ++ Syn.part12 ++ Syn.part13 ++ Syn.part14

/-- [algorithm.syn]: a `// [label], title` comment of the synopsis, which
assigns the declarations that follow it to the subclause that specifies
them. -/
structure SectionComment where
  /-- The subclause label referred to. -/
  label : String
  /-- The title given in the comment. -/
  title : String
  /-- Line of the comment in `source/algorithms.tex`. -/
  line : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [algorithm.syn]: the section comments of the synopsis, in order. -/
def sectionComments : List SectionComment := [
  ⟨"algorithms.results", "algorithm result types", 813⟩,
  ⟨"alg.nonmodifying", "non-modifying sequence operations", 842⟩,
  ⟨"alg.all.of", "all of", 843⟩,
  ⟨"alg.any.of", "any of", 866⟩,
  ⟨"alg.none.of", "none of", 889⟩,
  ⟨"alg.contains", "contains", 912⟩,
  ⟨"alg.foreach", "for each", 960⟩,
  ⟨"alg.find", "find", 1011⟩,
  ⟨"alg.find.last", "find last", 1091⟩,
  ⟨"alg.find.end", "find end", 1153⟩,
  ⟨"alg.find.first.of", "find first of", 1205⟩,
  ⟨"alg.adjacent.find", "adjacent find", 1255⟩,
  ⟨"alg.count", "count", 1298⟩,
  ⟨"alg.mismatch", "mismatch", 1359⟩,
  ⟨"alg.equal", "equal", 1433⟩,
  ⟨"alg.is.permutation", "is permutation", 1493⟩,
  ⟨"alg.search", "search", 1525⟩,
  ⟨"alg.starts.with", "starts with", 1637⟩,
  ⟨"alg.ends.with", "ends with", 1662⟩,
  ⟨"alg.fold", "fold", 1691⟩,
  ⟨"alg.modifying.operations", "mutating sequence operations", 1779⟩,
  ⟨"alg.copy", "copy", 1780⟩,
  ⟨"alg.move", "move", 1898⟩,
  ⟨"alg.swap", "swap", 1951⟩,
  ⟨"alg.transform", "transform", 1987⟩,
  ⟨"alg.replace", "replace", 2082⟩,
  ⟨"alg.fill", "fill", 2256⟩,
  ⟨"alg.generate", "generate", 2294⟩,
  ⟨"alg.remove", "remove", 2320⟩,
  ⟨"alg.unique", "unique", 2472⟩,
  ⟨"alg.reverse", "reverse", 2566⟩,
  ⟨"alg.rotate", "rotate", 2626⟩,
  ⟨"alg.random.sample", "sample", 2692⟩,
  ⟨"alg.random.shuffle", "shuffle", 2713⟩,
  ⟨"alg.shift", "shift", 2730⟩,
  ⟨"alg.sorting", "sorting and related operations", 2785⟩,
  ⟨"alg.sort", "sorting", 2786⟩,
  ⟨"alg.nth.element", "Nth element", 3033⟩,
  ⟨"alg.binary.search", "binary search", 3073⟩,
  ⟨"alg.partitions", "partitions", 3169⟩,
  ⟨"alg.merge", "merge", 3330⟩,
  ⟨"alg.set.operations", "set operations", 3435⟩,
  ⟨"alg.heap.operations", "heap operations", 3735⟩,
  ⟨"alg.min.max", "minimum and maximum", 3876⟩,
  ⟨"alg.clamp", "bounded value", 4071⟩,
  ⟨"alg.lex.comparison", "lexicographical comparison", 4084⟩,
  ⟨"alg.three.way", "three-way comparison algorithms", 4139⟩,
  ⟨"alg.permutation.generators", "permutations", 4151⟩]

end CppStd.Algorithms.Part02
