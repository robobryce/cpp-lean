import CppStd.Iterators.Part01.Syntax

/-!
# [iterator.synopsis] — header `<iterator>` synopsis, first part

The declarations from the `#include`s through the range iterator operations
([range.iter.ops]), in the order of the draft.
-/

namespace CppStd.Iterators.Part01

/-! ## Abbreviations used to write the synopsis down -/

/-- A named type (template parameter or builtin). -/
abbrev n (s : String) : Ty := .name s
/-- `class T`. -/
abbrev tp (s : String) : TParam := { name := s }
/-- `C T` / `C<args...> T`: a constrained template parameter. -/
abbrev tpc (c : String) (s : String) (args : List Ty := []) : TParam :=
  { name := s, constraint := some (c, args) }
/-- `class T = d`. -/
abbrev tpd (s : String) (d : Ty) : TParam := { name := s, default := some d }
/-- A function parameter. -/
abbrev pm (ty : Ty) (name : String) : Param := { ty, name }
/-- `const t&`. -/
abbrev cref (t : Ty) : Ty := .lref (.const t)
/-- `iter_difference_t<t>`. -/
abbrev idt (t : Ty) : Ty := .app "iter_difference_t" [t]
/-- `iter_reference_t<t>`. -/
abbrev irt (t : Ty) : Ty := .app "iter_reference_t" [t]
/-- `common_type_t<a, b>`. -/
abbrev ctt (a b : Ty) : Ty := .app "common_type_t" [a, b]
/-- A unary `class`-parameter concept declared *see below*. -/
abbrev seeBelowConcept (ref name : String) (ps : List TParam) : Decl :=
  { name, tparams := some ps, kind := .concept .seeBelow, ref }
/-- A `constexpr` function (template) declaration without
*noexcept-specifier*, *trailing-return-type* or body. -/
abbrev cfun (ref name : String) (ps : List TParam) (ret : Ty) (params : List Param)
    (ns : Namespace := .std) (req : Option Constraint := none) : Decl :=
  { ns, name, tparams := some ps, requires_ := req,
    kind := .function true ret params .absent none none, ref }

/-- [iterator.synopsis] The headers the synopsis includes, with the subclause
of each one's synopsis. -/
def includes : List (String × String) :=
  [("<compare>", "compare.syn"),
   ("<concepts>", "concepts.syn"),
   ("<initializer_list>", "initializer.list.syn")]

/-- [iterator.synopsis] The exposition-only helpers that open the synopsis:
`with-reference`, `can-reference`, `dereferenceable`.  These are *defined*
by the synopsis. -/
def synopsisExpos : List Decl :=
  [ { name := "with-reference", tparams := some [tp "T"],
      kind := .alias (.lref (n "T")), freestanding := false, expos := true,
      ref := "iterator.synopsis" },
    { name := "can-reference", tparams := some [tp "T"],
      kind := .concept (.requiresExpr [] [.typename (.app "with-reference" [n "T"])]),
      freestanding := false, expos := true, ref := "iterator.synopsis" },
    { name := "dereferenceable", tparams := some [tp "T"],
      kind := .concept (.requiresExpr [(.lref (n "T"), "t")]
        [.compound (.deref (.var "t")) (some ("can-reference", []))]),
      freestanding := false, expos := true, ref := "iterator.synopsis" } ]

/-- [iterator.synopsis] Associated types ([iterator.assoc.types]):
incrementable traits, indirectly readable traits, iterator traits, and
`iter_reference_t`. -/
def synopsisAssocTypes : List Decl :=
  [ { name := "incrementable_traits", tparams := some [tp ""], kind := .classTemplate,
      ref := "incrementable.traits" },
    { name := "iter_difference_t", tparams := some [tp "T"], kind := .alias .seeBelow,
      ref := "incrementable.traits" },
    { name := "indirectly_readable_traits", tparams := some [tp ""], kind := .classTemplate,
      ref := "readable.traits" },
    { name := "iter_value_t", tparams := some [tp "T"], kind := .alias .seeBelow,
      ref := "readable.traits" },
    { name := "iterator_traits", tparams := some [tp "I"], kind := .classTemplate,
      ref := "iterator.traits" },
    { name := "iterator_traits", tparams := some [tp "T"],
      requires_ := some (.atom "is_object_v" [n "T"]),
      kind := .classSpec [.ptr (n "T")] none, ref := "iterator.traits" },
    { name := "iter_reference_t", tparams := some [tpc "dereferenceable" "T"],
      kind := .alias (.decltype (.deref (.declval (.lref (n "T"))))),
      ref := "iterator.traits" } ]

/-- The *requires-clause* of `iter_rvalue_reference_t`:
`requires(T& t) { { ranges::iter_move(t) } -> can-reference; }`. -/
def iterMoveRequirement : Constraint :=
  .requiresExpr [(.lref (n "T"), "t")]
    [.compound (.call "ranges::iter_move" [.var "t"]) (some ("can-reference", []))]

/-- [iterator.synopsis] Customization point objects ([iterator.cust]) and
`iter_rvalue_reference_t`. -/
def synopsisCust : List Decl :=
  [ { ns := .rangesInlineUnspecified, name := "iter_move",
      kind := .variable true .unspecified .unspecified, ref := "iterator.cust.move" },
    { ns := .rangesInlineUnspecified, name := "iter_swap",
      kind := .variable true .unspecified .unspecified, ref := "iterator.cust.swap" },
    { name := "iter_rvalue_reference_t", tparams := some [tpc "dereferenceable" "T"],
      requires_ := some iterMoveRequirement,
      kind := .alias (.decltype (.call "ranges::iter_move" [.declval (.lref (n "T"))])),
      ref := "iterator.cust.swap" } ]

/-- [iterator.synopsis] Iterator concepts ([iterator.concepts]) and the
aliases declared among them. -/
def synopsisConcepts : List Decl :=
  [ seeBelowConcept "iterator.concept.readable" "indirectly_readable" [tp "In"],
    { name := "indirect-value-t", tparams := some [tpc "indirectly_readable" "T"],
      kind := .alias .seeBelow, freestanding := false, expos := true,
      ref := "indirectcallable.traits" },
    { name := "iter_common_reference_t", tparams := some [tpc "indirectly_readable" "T"],
      kind := .alias (.app "common_reference_t" [irt (n "T"), .app "indirect-value-t" [n "T"]]),
      ref := "indirectcallable.traits" },
    seeBelowConcept "iterator.concept.writable" "indirectly_writable" [tp "Out", tp "T"],
    seeBelowConcept "iterator.concept.winc" "weakly_incrementable" [tp "I"],
    seeBelowConcept "iterator.concept.inc" "incrementable" [tp "I"],
    seeBelowConcept "iterator.concept.iterator" "input_or_output_iterator" [tp "I"],
    seeBelowConcept "iterator.concept.sentinel" "sentinel_for" [tp "S", tp "I"],
    { name := "disable_sized_sentinel_for", tparams := some [tp "S", tp "I"],
      kind := .variable false (n "bool") (.bool false),
      ref := "iterator.concept.sizedsentinel" },
    seeBelowConcept "iterator.concept.sizedsentinel" "sized_sentinel_for" [tp "S", tp "I"],
    seeBelowConcept "iterator.concept.input" "input_iterator" [tp "I"],
    seeBelowConcept "iterator.concept.output" "output_iterator" [tp "I", tp "T"],
    seeBelowConcept "iterator.concept.forward" "forward_iterator" [tp "I"],
    seeBelowConcept "iterator.concept.bidir" "bidirectional_iterator" [tp "I"],
    seeBelowConcept "iterator.concept.random.access" "random_access_iterator" [tp "I"],
    seeBelowConcept "iterator.concept.contiguous" "contiguous_iterator" [tp "I"] ]

/-- The template parameters shared by `projected` and `projected_value_t`:
`indirectly_readable I, indirectly_regular_unary_invocable<I> Proj`. -/
def projectedParams : List TParam :=
  [tpc "indirectly_readable" "I", tpc "indirectly_regular_unary_invocable" "Proj" [n "I"]]

/-- [iterator.synopsis] Indirect callable requirements ([indirectcallable]). -/
def synopsisIndirectCallable : List Decl :=
  let r := "indirectcallable.indirectinvocable"
  [ seeBelowConcept r "indirectly_unary_invocable" [tp "F", tp "I"],
    seeBelowConcept r "indirectly_regular_unary_invocable" [tp "F", tp "I"],
    seeBelowConcept r "indirect_unary_predicate" [tp "F", tp "I"],
    seeBelowConcept r "indirect_binary_predicate" [tp "F", tp "I1", tp "I2"],
    seeBelowConcept r "indirect_equivalence_relation" [tp "F", tp "I1", tpd "I2" (n "I1")],
    seeBelowConcept r "indirect_strict_weak_order" [tp "F", tp "I1", tpd "I2" (n "I1")],
    { name := "indirect_result_t",
      tparams := some [tp "F", { name := "Is", kind := .typePack }],
      requires_ := some (.and (.foldAnd (.atom "indirectly_readable" [n "Is"]))
        (.atom "invocable" [n "F", .pack (irt (n "Is"))])),
      kind := .alias (.app "invoke_result_t" [n "F", .pack (irt (n "Is"))]), ref := r },
    { name := "projected", tparams := some projectedParams, kind := .alias .seeBelow,
      ref := "projected" },
    { name := "projected_value_t", tparams := some projectedParams,
      kind := .alias (.app "remove_cvref_t"
        [.app "invoke_result_t" [.lref (n "Proj"), .lref (.app "iter_value_t" [n "I"])]]),
      ref := "projected" } ]

/-- [iterator.synopsis] Common algorithm requirements ([alg.req]). -/
def synopsisAlgReq : List Decl :=
  let identity := n "identity"
  let less := n "ranges::less"
  [ seeBelowConcept "alg.req.ind.move" "indirectly_movable" [tp "In", tp "Out"],
    seeBelowConcept "alg.req.ind.move" "indirectly_movable_storable" [tp "In", tp "Out"],
    seeBelowConcept "alg.req.ind.copy" "indirectly_copyable" [tp "In", tp "Out"],
    seeBelowConcept "alg.req.ind.copy" "indirectly_copyable_storable" [tp "In", tp "Out"],
    seeBelowConcept "alg.req.ind.swap" "indirectly_swappable" [tp "I1", tpd "I2" (n "I1")],
    seeBelowConcept "alg.req.ind.cmp" "indirectly_comparable"
      [tp "I1", tp "I2", tp "R", tpd "P1" identity, tpd "P2" identity],
    seeBelowConcept "alg.req.permutable" "permutable" [tp "I"],
    seeBelowConcept "alg.req.mergeable" "mergeable"
      [tp "I1", tp "I2", tp "Out", tpd "R" less, tpd "P1" identity, tpd "P2" identity],
    seeBelowConcept "alg.req.sortable" "sortable" [tp "I", tpd "R" less, tpd "P" identity] ]

/-- [iterator.synopsis] The iterator tags ([std.iterator.tags]): six empty
classes, each but the first two publicly derived from the preceding one. -/
def synopsisTags : List Decl :=
  let tag (name : String) (bases : List String) : Decl :=
    { name, kind := .class_ bases true, ref := "std.iterator.tags" }
  [ tag "input_iterator_tag" [],
    tag "output_iterator_tag" [],
    tag "forward_iterator_tag" ["input_iterator_tag"],
    tag "bidirectional_iterator_tag" ["forward_iterator_tag"],
    tag "random_access_iterator_tag" ["bidirectional_iterator_tag"],
    tag "contiguous_iterator_tag" ["random_access_iterator_tag"] ]

/-- `typename iterator_traits<It>::difference_type`. -/
def traitsDifferenceType (it : String) : Ty :=
  .member (.app "iterator_traits" [n it]) "difference_type"

/-- [iterator.synopsis] Iterator operations ([iterator.operations]). -/
def synopsisOperations : List Decl :=
  let r := "iterator.operations"
  [ cfun r "advance" [tp "InputIterator", tp "Distance"] (n "void")
      [pm (.lref (n "InputIterator")) "i", pm (n "Distance") "n"],
    cfun r "distance" [tp "InputIterator"] (traitsDifferenceType "InputIterator")
      [pm (n "InputIterator") "first", pm (n "InputIterator") "last"],
    cfun r "next" [tp "InputIterator"] (n "InputIterator")
      [pm (n "InputIterator") "x",
       { ty := traitsDifferenceType "InputIterator", name := "n", default := some (.int 1) }],
    cfun r "prev" [tp "BidirectionalIterator"] (n "BidirectionalIterator")
      [pm (n "BidirectionalIterator") "x",
       { ty := traitsDifferenceType "BidirectionalIterator", name := "n",
         default := some (.int 1) }] ]

/-- [iterator.synopsis] Range iterator operations ([range.iter.ops]), all
declared in namespace `std::ranges`. -/
def synopsisRangeOps : List Decl :=
  let I := n "I"
  let S := n "S"
  let ioi := tpc "input_or_output_iterator" "I"
  let sent := tpc "sentinel_for" "S" [I]
  let bidi := tpc "bidirectional_iterator" "I"
  let adv := "range.iter.op.advance"
  let dist := "range.iter.op.distance"
  let nxt := "range.iter.op.next"
  let prv := "range.iter.op.prev"
  [ cfun adv "advance" [ioi] (n "void") [pm (.lref I) "i", pm (idt I) "n"] .ranges,
    cfun adv "advance" [ioi, sent] (n "void") [pm (.lref I) "i", pm S "bound"] .ranges,
    cfun adv "advance" [ioi, sent] (idt I)
      [pm (.lref I) "i", pm (idt I) "n", pm S "bound"] .ranges,
    cfun dist "distance" [tp "I", sent] (idt I) [pm I "first", pm S "last"] .ranges
      (some (.not (.atom "sized_sentinel_for" [S, I]))),
    cfun dist "distance" [tp "I", tpc "sized_sentinel_for" "S" [.app "decay_t" [I]]]
      (idt (.app "decay_t" [I])) [pm (.rref I) "first", pm S "last"] .ranges,
    cfun dist "distance" [tpc "range" "R"] (.app "range_difference_t" [n "R"])
      [pm (.rref (n "R")) "r"] .ranges,
    cfun nxt "next" [ioi] I [pm I "x"] .ranges,
    cfun nxt "next" [ioi] I [pm I "x", pm (idt I) "n"] .ranges,
    cfun nxt "next" [ioi, sent] I [pm I "x", pm S "bound"] .ranges,
    cfun nxt "next" [ioi, sent] I [pm I "x", pm (idt I) "n", pm S "bound"] .ranges,
    cfun prv "prev" [bidi] I [pm I "x"] .ranges,
    cfun prv "prev" [bidi] I [pm I "x", pm (idt I) "n"] .ranges,
    cfun prv "prev" [bidi] I [pm I "x", pm (idt I) "n", pm I "bound"] .ranges ]

end CppStd.Iterators.Part01
