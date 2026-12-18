import CppStd.Iterators.Part01.Semantics

/-!
# [iterators] Iterators library — [iterators.general], [iterator.synopsis]

Unit `iterators-01`: `source/iterators.tex` lines 1–528.

* [iterators.general]: what the Clause covers and Table [tab:iterators.summary].
* [iterator.synopsis]: the header `<iterator>` synopsis.  The declarations are
  recorded as data (`synopsis`, built in `Iterators.Part01/Synopsis1.lean` and
  `Iterators.Part01/Synopsis2.lean` over the syntax of `Iterators.Part01/Syntax.lean`);
  the entities that the synopsis defines completely are given their meaning in
  `Iterators.Part01/Tags.lean` and `Iterators.Part01/Semantics.lean`.  This file ties the
  parts together with checks.
-/

namespace CppStd.Iterators.Part01

/-! ## [iterators.general] -/

/-- [iterators.general]/1 The kinds of sequence that the components of the
Clause let a program iterate over. -/
inductive IterationTarget where
  | containers | streams | streamBuffers | otherRanges
  deriving Repr, DecidableEq

/-- [iterators.general]/1 The subclause that describes each kind of
sequence. -/
def IterationTarget.definedIn : IterationTarget → String
  | .containers => "containers"
  | .streams => "iostream.format"
  | .streamBuffers => "stream.buffers"
  | .otherRanges => "ranges"

/-- [iterators.general]/2 One row of Table [tab:iterators.summary]: subclause,
its title, and the header cell as printed (empty when the cell is blank). -/
structure SummaryRow where
  subclause : String
  title : String
  header : Option String
  deriving Repr, DecidableEq

/-- [iterators.general]/2 Table [tab:iterators.summary], "Iterators library
summary". -/
def summary : List SummaryRow :=
  [ ⟨"iterator.requirements", "Iterator requirements", some "<iterator>"⟩,
    ⟨"iterator.primitives", "Iterator primitives", none⟩,
    ⟨"predef.iterators", "Iterator adaptors", none⟩,
    ⟨"stream.iterators", "Stream iterators", none⟩,
    ⟨"iterator.range", "Range access", none⟩ ]

/-- [iterators.general]/2 with the convention of library summary tables: a
blank header cell continues the header of the nearest row above.  Returns each
subclause with the header that declares its components. -/
def resolveHeaders (rows : List SummaryRow) : List (String × Option String) :=
  let rec go (cur : Option String) : List SummaryRow → List (String × Option String)
    | [] => []
    | r :: rs =>
      let h := r.header.orElse fun _ => cur
      (r.subclause, h) :: go h rs
  go none rows

/-- [iterators.general]/2 The header in which the components of a summarized
subclause are declared. -/
def headerOf (subclause : String) : Option String :=
  ((resolveHeaders summary).find? (·.1 == subclause)).bind (·.2)

/-- [iterators.general]/2 Every component summarized in the table is declared
in `<iterator>`. -/
theorem headerOf_summary : ∀ r ∈ summary, headerOf r.subclause = some "<iterator>" := by
  decide

/-- [iterators.general]/2 The component categories named in the paragraph
("iterator requirements, … iterator primitives, predefined iterators, and
stream iterators"), with the summary row for each. -/
def componentCategories : List (String × String) :=
  [ ("iterator requirements", "iterator.requirements"),
    ("iterator primitives", "iterator.primitives"),
    ("predefined iterators", "predef.iterators"),
    ("stream iterators", "stream.iterators") ]

/-- [iterators.general]/2 Each category named in the paragraph is a row of
the table ("as summarized in"). -/
theorem componentCategories_summarized :
    ∀ c ∈ componentCategories, summary.any (·.subclause == c.2) = true := by decide

/-- The subclause structure of the Clause, restricted to the subclauses that
the synopsis refers to: each with the subclause directly under [iterators]
that contains it (from the `\rSec` nesting of `iterators.tex`). -/
def enclosingSubclause : List (String × String) :=
  let under (parent : String) (ls : List String) := ls.map fun l => (l, parent)
  under "iterator.synopsis" ["iterator.synopsis"] ++
  under "iterator.requirements"
    ["incrementable.traits", "readable.traits", "iterator.traits", "iterator.cust.move",
     "iterator.cust.swap", "iterator.concept.readable", "iterator.concept.writable",
     "iterator.concept.winc", "iterator.concept.inc", "iterator.concept.iterator",
     "iterator.concept.sentinel", "iterator.concept.sizedsentinel", "iterator.concept.input",
     "iterator.concept.output", "iterator.concept.forward", "iterator.concept.bidir",
     "iterator.concept.random.access", "iterator.concept.contiguous",
     "indirectcallable.traits", "indirectcallable.indirectinvocable", "projected",
     "alg.req.ind.move", "alg.req.ind.copy", "alg.req.ind.swap", "alg.req.ind.cmp",
     "alg.req.permutable", "alg.req.mergeable", "alg.req.sortable"] ++
  under "iterator.primitives"
    ["std.iterator.tags", "iterator.operations", "range.iter.op.advance",
     "range.iter.op.distance", "range.iter.op.next", "range.iter.op.prev"] ++
  under "predef.iterators"
    ["reverse.iterators", "insert.iterators", "const.iterators.alias",
     "const.iterators.iterator", "move.iterators", "iterators.common", "default.sentinel",
     "iterators.counted", "unreachable.sentinel"] ++
  under "stream.iterators" ["stream.iterators"] ++
  under "iterator.range" ["iterator.range"]

/-- The summary row that a declaration of the synopsis belongs to; `none` for
the exposition-only helpers declared before any cross-reference. -/
def Decl.summaryRow (d : Decl) : Option SummaryRow :=
  ((enclosingSubclause.find? (·.1 == d.ref)).bind fun (_, parent) =>
    summary.find? (·.subclause == parent))

/-! ## [iterator.synopsis]: checks on the synopsis as a whole -/

/-- The declarations of the synopsis with a given name. -/
def declsNamed (name : String) : List Decl := synopsis.filter (·.name == name)

-- [iterators.general]/2 against [iterator.synopsis]: every declaration of the
-- synopsis other than the three leading exposition-only helpers belongs to a
-- row of the summary table, and every row has declarations.
#guard synopsis.all fun d => d.summaryRow.isSome || synopsisExpos.contains d
#guard summary.all fun r => synopsis.any fun d => d.summaryRow == some r

-- Size of the synopsis and of its parts.
#guard synopsis.length = 152
#guard includes.length = 3
#guard (synopsis.filter (·.freestanding)).length = 141

-- The exposition-only entities.
#guard (synopsis.filter (·.expos)).map (·.name) ==
  ["with-reference", "can-reference", "dereferenceable", "indirect-value-t",
   "constant-iterator"]

-- A declaration is freestanding unless it is exposition-only or a stream
-- iterator ([stream.iterators]).
#guard synopsis.all fun d => d.freestanding == (!d.expos && d.ref != "stream.iterators")

-- Every function is `constexpr` except the two stream-iterator `operator==`.
#guard synopsis.all fun d =>
  match d.kind with
  | .function cx .. => cx == (d.ref != "stream.iterators")
  | _ => true

-- The entities that the synopsis defines (rather than declares or defers).
#guard (synopsis.filter (·.definedHere)).map (·.name) ==
  ["with-reference", "can-reference", "dereferenceable", "iter_reference_t",
   "iter_rvalue_reference_t", "iter_common_reference_t", "disable_sized_sentinel_for",
   "indirect_result_t", "projected_value_t",
   "input_iterator_tag", "output_iterator_tag", "forward_iterator_tag",
   "bidirectional_iterator_tag", "random_access_iterator_tag", "contiguous_iterator_tag",
   "disable_sized_sentinel_for", "common_type", "common_type", "common_type",
   "make_const_iterator", "make_const_sentinel", "disable_sized_sentinel_for",
   "default_sentinel", "unreachable_sentinel"]

-- Declarations in namespace `std::ranges`: the two customization point
-- objects (in the unspecified inline namespace) and the 13 range iterator
-- operations.
#guard (synopsis.filter (·.ns.visibleIn == .ranges)).map (·.name) ==
  ["iter_move", "iter_swap", "advance", "advance", "advance", "distance", "distance",
   "distance", "next", "next", "next", "next", "prev", "prev", "prev"]

-- The 31 concepts: two defined exposition-only ones, the rest *see below*.
#guard (synopsis.filter fun d => match d.kind with | .concept _ => true | _ => false).length = 31

-- Overload sets.
#guard (declsNamed "operator==").length = 4
#guard (declsNamed "operator!=").length = 1   -- `reverse_iterator` only
#guard (declsNamed "operator<=>").length = 2
#guard (declsNamed "iterator_traits").length = 4
#guard (declsNamed "disable_sized_sentinel_for").length = 3
#guard (declsNamed "begin").length = 3
#guard (declsNamed "rbegin").length = 4
#guard (declsNamed "data").length = 3

-- The two adaptors' `operator-` differ in operand order.
#guard (synopsisReverse.filter (·.name == "operator-")).map (·.kind.returnType?) ==
  [some (Ty.decltype (baseDiff "y" "x"))]
#guard (synopsisMove.filter (·.name == "operator-")).map (·.kind.returnType?) ==
  [some (Ty.decltype (baseDiff "x" "y"))]

/-! ### Associated constraints ([temp.constr.decl]) of selected declarations -/

-- `iter_reference_t`: `dereferenceable<T>`.
#guard (declsNamed "iter_reference_t").map Decl.associatedConstraints ==
  [[.atom "dereferenceable" [n "T"]]]

-- `iter_rvalue_reference_t`: `dereferenceable<T>` and the requires-expression.
#guard (declsNamed "iter_rvalue_reference_t").map Decl.associatedConstraints ==
  [[.atom "dereferenceable" [n "T"], iterMoveRequirement]]

-- `projected_value_t`: `indirectly_readable<I>`,
-- `indirectly_regular_unary_invocable<Proj, I>`.
#guard (declsNamed "projected_value_t").map Decl.associatedConstraints ==
  [[.atom "indirectly_readable" [n "I"],
    .atom "indirectly_regular_unary_invocable" [n "Proj", n "I"]]]

-- `common_iterator`: `input_or_output_iterator<I>`, `sentinel_for<S, I>`,
-- `!same_as<I, S> && copyable<I>`.
#guard (declsNamed "common_iterator").map Decl.associatedConstraints ==
  [[.atom "input_or_output_iterator" [n "I"], .atom "sentinel_for" [n "S", n "I"],
    .and (.not (.atom "same_as" [n "I", n "S"])) (.atom "copyable" [n "I"])]]

-- The three `common_type` partial specializations share their constraints:
-- `common_with<U, T>`, `input_iterator<common_type_t<T, U>>`.
#guard (declsNamed "common_type").map Decl.associatedConstraints ==
  List.replicate 3 [.atom "common_with" [n "U", n "T"],
    .atom "input_iterator" [ctt (n "T") (n "U")]]

-- The classic iterator operations and range access are unconstrained.
#guard (synopsisOperations ++ synopsisRangeAccess).all Decl.isUnconstrained

/-! ### Default template arguments ([temp.param]) -/

/-- The template parameters of the (unique) class template or concept of the
synopsis with the given name. -/
def tparamsOf (name : String) : List TParam :=
  ((synopsis.find? fun d => d.name == name &&
    match d.kind with | .classTemplate | .concept _ => true | _ => false).bind (·.tparams)).getD []

-- `istream_iterator<int>` is
-- `istream_iterator<int, char, char_traits<char>, ptrdiff_t>`.
#guard applyDefaults (tparamsOf "istream_iterator") [n "int"] ==
  some [n "int", n "char", .app "char_traits" [n "char"], n "ptrdiff_t"]
-- `istream_iterator<int, wchar_t>` is
-- `istream_iterator<int, wchar_t, char_traits<wchar_t>, ptrdiff_t>`.
#guard applyDefaults (tparamsOf "istream_iterator") [n "int", n "wchar_t"] ==
  some [n "int", n "wchar_t", .app "char_traits" [n "wchar_t"], n "ptrdiff_t"]
#guard applyDefaults (tparamsOf "istream_iterator") [] == none
#guard applyDefaults (tparamsOf "ostream_iterator") [n "int"] ==
  some [n "int", n "char", .app "char_traits" [n "char"]]
-- `istreambuf_iterator` has no default for `charT`.
#guard applyDefaults (tparamsOf "istreambuf_iterator") [] == none
#guard applyDefaults (tparamsOf "ostreambuf_iterator") [n "char8_t"] ==
  some [n "char8_t", .app "char_traits" [n "char8_t"]]
-- `indirectly_swappable<I1>` is `indirectly_swappable<I1, I1>`.
#guard applyDefaults (tparamsOf "indirectly_swappable") [n "X"] == some [n "X", n "X"]
#guard applyDefaults (tparamsOf "indirect_strict_weak_order") [n "F", n "X"] ==
  some [n "F", n "X", n "X"]
-- `sortable<I>` is `sortable<I, ranges::less, identity>`.
#guard applyDefaults (tparamsOf "sortable") [n "X"] ==
  some [n "X", n "ranges::less", n "identity"]
#guard applyDefaults (tparamsOf "mergeable") [n "A", n "B", n "O"] ==
  some [n "A", n "B", n "O", n "ranges::less", n "identity", n "identity"]
#guard applyDefaults (tparamsOf "indirectly_comparable") [n "A", n "B", n "R"] ==
  some [n "A", n "B", n "R", n "identity", n "identity"]
#guard applyDefaults (tparamsOf "indirectly_comparable") [n "A", n "B"] == none
-- Too many arguments.
#guard applyDefaults (tparamsOf "permutable") [n "A", n "B"] == none

-- Default function arguments: exactly `next` and `prev` of
-- [iterator.operations], with `n = 1`.
#guard (synopsis.filter fun d =>
    match d.kind with
    | .function _ _ ps .. => ps.any (·.default.isSome)
    | _ => false).map (fun d => (d.ns, d.name)) == [(.std, "next"), (.std, "prev")]

/-! ### The SFINAE-friendly signatures of range access -/

/-- A sample oracle: a type `V` with members `begin`, `end`, `size` (the
latter two non-throwing) and nothing else, for which `std::begin(c)` is
`c.begin()`. -/
def sampleOracle : ExprOracle where
  typeOf
    | .memCall (.var "c") "begin" [] => some (n "V::iterator")
    | .memCall (.var "c") "end" [] => some (n "V::iterator")
    | .memCall (.var "c") "size" [] => some (n "size_t")
    | .call "std::begin" [.var "c"] => some (n "V::iterator")
    | _ => none
  nothrow
    | .memCall (.var "c") "end" [] => true
    | .memCall (.var "c") "size" [] => true
    | _ => false

/-- Substitution `C := V`. -/
def substV (s : String) : Option Ty := if s == "C" then some (n "V") else none

-- `begin`, `end`, `cbegin`, `size`, `ssize` are candidates for `V`; `rbegin`,
-- `crbegin`, `data`, `empty`, … are not (their `decltype` operand is
-- ill-formed).
#guard ((synopsisRangeAccess.filter fun d =>
    (d.tparams.getD []).map (·.name) == ["C"] && d.participates sampleOracle substV).map
    (·.name)).eraseDups == ["begin", "end", "cbegin", "size", "ssize"]

-- Their return types and exception specifications.
#guard (declsNamed "cbegin").map (fun d => d.kind.returnType?.bind (resolveReturn sampleOracle)) ==
  [some (n "V::iterator")]
#guard (declsNamed "ssize").filterMap (fun d => d.kind.returnType?) ==
  [ctt (n "ptrdiff_t") (.app "make_signed_t" [.decltype (cMem "size")]), n "ptrdiff_t"]
#guard (synopsisRangeAccess.filter fun d =>
    match d.kind with
    | .function _ _ _ noex .. => noex.isNonThrowing sampleOracle
    | _ => false).map (·.name) ==
  ["end", "end", "begin", "end", "rbegin", "rend", "rbegin", "rend", "size", "size", "ssize",
   "ssize", "empty", "data"]

-- Every array and `initializer_list` overload of range access is `noexcept`
-- unconditionally; every container overload is conditionally `noexcept` with
-- the same expression as in its return type (or, for `ssize`, `c.size()`).
#guard synopsisRangeAccess.all fun d =>
  match d.kind with
  | .function _ _ _ .always none _ => (d.tparams.getD []).map (·.name) != ["C"]
  | .function _ _ _ (.ifNoexcept e) (some t) _ =>
    (d.tparams.getD []).map (·.name) == ["C"] && (t == .decltype e || d.name == "ssize")
  | _ => false

/-! ### Agreement between the synopsis and the semantic definitions -/

-- `disable_sized_sentinel_for`: primary `false`; two specializations `true`
-- under `!sized_sentinel_for<Iterator1, Iterator2>`, as modelled by
-- `disableSizedSentinelFor`.
#guard (declsNamed "disable_sized_sentinel_for").map (fun d => (d.kind, d.requires_)) ==
  [ (.variable false (n "bool") (.bool false), none),
    (.variableSpec [.app "reverse_iterator" [n "Iterator1"],
        .app "reverse_iterator" [n "Iterator2"]] (n "bool") (.bool true),
      some (.not (.atom "sized_sentinel_for" [n "Iterator1", n "Iterator2"]))),
    (.variableSpec [.app "move_iterator" [n "Iterator1"],
        .app "move_iterator" [n "Iterator2"]] (n "bool") (.bool true),
      some (.not (.atom "sized_sentinel_for" [n "Iterator1", n "Iterator2"]))) ]

-- The three `common_type` specializations are `BciSpec.left`, `.right`,
-- `.both`, in this order.
#guard (declsNamed "common_type").map (fun d =>
    match d.kind with | .classSpec args _ => args | _ => []) ==
  [[bci (n "T"), n "U"], [n "U", bci (n "T")], [bci (n "T"), bci (n "U")]]

-- `make_const_iterator` / `make_const_sentinel` return their parameter.
#guard (declsNamed "make_const_iterator" ++ declsNamed "make_const_sentinel").map (fun d =>
    match d.kind with | .function _ ret _ _ _ body => (ret, body) | _ => (.seeBelow, none)) ==
  [ (.app "const_iterator" [n "I"], some (.var "it")),
    (.app "const_sentinel" [n "S"], some (.var "s")) ]

end CppStd.Iterators.Part01
