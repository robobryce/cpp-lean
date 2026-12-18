import CppStd.Iterators.Part01.Synopsis1

/-!
# [iterator.synopsis] — header `<iterator>` synopsis, second part

Predefined iterators and sentinels ([predef.iterators]), stream iterators
([stream.iterators]) and range access ([iterator.range]), in the order of the
draft, and the complete synopsis.
-/

namespace CppStd.Iterators.Part01

/-- A class template declared but not defined in the synopsis. -/
abbrev ctmpl (ref name : String) (ps : List TParam) (req : Option Constraint := none)
    (freestanding : Bool := true) : Decl :=
  { name, tparams := some ps, requires_ := req, kind := .classTemplate, freestanding, ref }

/-- The comparison operators that the synopsis declares with one common shape
for an iterator adaptor `A` (`reverse_iterator`, `move_iterator`):
`template<class Iterator1, class Iterator2> constexpr bool operator@(const
A<Iterator1>& x, const A<Iterator2>& y);`. -/
def adaptorComparisons (ref adaptor : String) (ops : List String) : List Decl :=
  ops.map fun op =>
    cfun ref op [tp "Iterator1", tp "Iterator2"] (n "bool")
      [pm (cref (.app adaptor [n "Iterator1"])) "x", pm (cref (.app adaptor [n "Iterator2"])) "y"]

/-- The remaining non-member declarations shared by `reverse_iterator` and
`move_iterator`: `operator<=>`, `operator-`, `operator+`, the `make_`
function, and the `disable_sized_sentinel_for` partial specialization.
`diff` is the operand of the `decltype` in `operator-`'s
*trailing-return-type* (the two adaptors differ in operand order). -/
def adaptorNonMembers (ref adaptor makeName : String) (diff : Expr) : List Decl :=
  let A (s : String) : Ty := .app adaptor [n s]
  [ cfun ref "operator<=>"
      [tp "Iterator1", tpc "three_way_comparable_with" "Iterator2" [n "Iterator1"]]
      (.app "compare_three_way_result_t" [n "Iterator1", n "Iterator2"])
      [pm (cref (A "Iterator1")) "x", pm (cref (A "Iterator2")) "y"],
    { name := "operator-", tparams := some [tp "Iterator1", tp "Iterator2"],
      kind := .function true (n "auto")
        [pm (cref (A "Iterator1")) "x", pm (cref (A "Iterator2")) "y"] .absent
        (some (.decltype diff)) none, ref },
    cfun ref "operator+" [tp "Iterator"] (A "Iterator")
      [pm (idt (n "Iterator")) "n", pm (cref (A "Iterator")) "x"],
    cfun ref makeName [tp "Iterator"] (A "Iterator") [pm (n "Iterator") "i"],
    { name := "disable_sized_sentinel_for", tparams := some [tp "Iterator1", tp "Iterator2"],
      requires_ := some (.not (.atom "sized_sentinel_for" [n "Iterator1", n "Iterator2"])),
      kind := .variableSpec [A "Iterator1", A "Iterator2"] (n "bool") (.bool true), ref } ]

/-- `x.base() - y.base()` for parameters named `x`, `y`. -/
def baseDiff (x y : String) : Expr :=
  .sub (.memCall (.var x) "base" []) (.memCall (.var y) "base" [])

/-- [iterator.synopsis] Reverse iterators ([reverse.iterators]).  Note that
`operator-` yields `decltype(y.base() - x.base())`. -/
def synopsisReverse : List Decl :=
  let r := "reverse.iterators"
  ctmpl r "reverse_iterator" [tp "Iterator"] ::
  adaptorComparisons r "reverse_iterator"
    ["operator==", "operator!=", "operator<", "operator>", "operator<=", "operator>="] ++
  adaptorNonMembers r "reverse_iterator" "make_reverse_iterator" (baseDiff "y" "x")

/-- [iterator.synopsis] Insert iterators ([insert.iterators]). -/
def synopsisInsert : List Decl :=
  let r := "insert.iterators"
  let C := n "Container"
  [ ctmpl r "back_insert_iterator" [tp "Container"],
    cfun r "back_inserter" [tp "Container"] (.app "back_insert_iterator" [C]) [pm (.lref C) "x"],
    ctmpl r "front_insert_iterator" [tp "Container"],
    cfun r "front_inserter" [tp "Container"] (.app "front_insert_iterator" [C])
      [pm (.lref C) "x"],
    ctmpl r "insert_iterator" [tp "Container"],
    cfun r "inserter" [tp "Container"] (.app "insert_iterator" [C])
      [pm (.lref C) "x", pm (.app "ranges::iterator_t" [C]) "i"] ]

/-- `basic_const_iterator<t>`. -/
abbrev bci (t : Ty) : Ty := .app "basic_const_iterator" [t]

/-- The three partial specializations of `common_type` for
`basic_const_iterator`, given the specialization's template arguments.  Each
is `template<class T, common_with<T> U> requires
input_iterator<common_type_t<T, U>>` and defines the member
`type = basic_const_iterator<common_type_t<T, U>>`. -/
def commonTypeSpec (args : List Ty) : Decl :=
  { name := "common_type", tparams := some [tp "T", tpc "common_with" "U" [n "T"]],
    requires_ := some (.atom "input_iterator" [ctt (n "T") (n "U")]),
    kind := .classSpec args (some [("type", bci (ctt (n "T") (n "U")))]),
    ref := "const.iterators.iterator" }

/-- [iterator.synopsis] Constant iterators and sentinels ([const.iterators]). -/
def synopsisConst : List Decl :=
  let a := "const.iterators.alias"
  let i := "const.iterators.iterator"
  [ { name := "iter_const_reference_t", tparams := some [tpc "indirectly_readable" "I"],
      kind := .alias .seeBelow, ref := a },
    { name := "constant-iterator", tparams := some [tp "Iterator"], kind := .concept .seeBelow,
      freestanding := false, expos := true, ref := a },
    { name := "const_iterator", tparams := some [tpc "input_iterator" "I"],
      kind := .alias .seeBelow, ref := a },
    { name := "const_sentinel", tparams := some [tpc "semiregular" "S"],
      kind := .alias .seeBelow, ref := a },
    ctmpl i "basic_const_iterator" [tpc "input_iterator" "Iterator"],
    commonTypeSpec [bci (n "T"), n "U"],
    commonTypeSpec [n "U", bci (n "T")],
    commonTypeSpec [bci (n "T"), bci (n "U")],
    { name := "make_const_iterator", tparams := some [tpc "input_iterator" "I"],
      kind := .function true (.app "const_iterator" [n "I"]) [pm (n "I") "it"] .absent none
        (some (.var "it")), ref := i },
    { name := "make_const_sentinel", tparams := some [tpc "semiregular" "S"],
      kind := .function true (.app "const_sentinel" [n "S"]) [pm (n "S") "s"] .absent none
        (some (.var "s")), ref := i } ]

/-- [iterator.synopsis] Move iterators and sentinels ([move.iterators]).
Unlike `reverse_iterator` there is no `operator!=`, and `operator-` yields
`decltype(x.base() - y.base())`. -/
def synopsisMove : List Decl :=
  let r := "move.iterators"
  ctmpl r "move_iterator" [tp "Iterator"] ::
  adaptorComparisons r "move_iterator"
    ["operator==", "operator<", "operator>", "operator<=", "operator>="] ++
  adaptorNonMembers r "move_iterator" "make_move_iterator" (baseDiff "x" "y") ++
  [ctmpl r "move_sentinel" [tpc "semiregular" "S"]]

/-- [iterator.synopsis] Common iterators, default sentinel, counted
iterators and unreachable sentinel. -/
def synopsisCommonCounted : List Decl :=
  let ci := Ty.app "common_iterator" [n "I", n "S"]
  [ ctmpl "iterators.common" "common_iterator"
      [tpc "input_or_output_iterator" "I", tpc "sentinel_for" "S" [n "I"]]
      (some (.and (.not (.atom "same_as" [n "I", n "S"])) (.atom "copyable" [n "I"]))),
    { name := "incrementable_traits", tparams := some [tp "I", tp "S"],
      kind := .classSpec [ci] none, ref := "iterators.common" },
    { name := "iterator_traits", tparams := some [tpc "input_iterator" "I", tp "S"],
      kind := .classSpec [ci] none, ref := "iterators.common" },
    { name := "default_sentinel_t", kind := .class_ [] false, ref := "default.sentinel" },
    { name := "default_sentinel",
      kind := .variable true (n "default_sentinel_t") .emptyBraces, ref := "default.sentinel" },
    ctmpl "iterators.counted" "counted_iterator" [tpc "input_or_output_iterator" "I"],
    { name := "iterator_traits", tparams := some [tpc "input_iterator" "I"],
      requires_ := some .seeBelow,
      kind := .classSpec [.app "counted_iterator" [n "I"]] none, ref := "iterators.counted" },
    { name := "unreachable_sentinel_t", kind := .class_ [] false,
      ref := "unreachable.sentinel" },
    { name := "unreachable_sentinel",
      kind := .variable true (n "unreachable_sentinel_t") .emptyBraces,
      ref := "unreachable.sentinel" } ]

/-- `charT = char`-style parameters `class charT, class traits =
char_traits<charT>` with or without the default for `charT`. -/
def charParams (charDefault : Bool) : List TParam :=
  [ if charDefault then tpd "charT" (n "char") else tp "charT",
    tpd "traits" (.app "char_traits" [n "charT"]) ]

/-- [iterator.synopsis] Stream iterators ([stream.iterators]).  None of these
declarations is marked freestanding, and the two `operator==` are not
`constexpr`. -/
def synopsisStream : List Decl :=
  let r := "stream.iterators"
  let isi := Ty.app "istream_iterator" [n "T", n "charT", n "traits", n "Distance"]
  let isbi := Ty.app "istreambuf_iterator" [n "charT", n "traits"]
  [ ctmpl r "istream_iterator"
      (tp "T" :: charParams true ++ [tpd "Distance" (n "ptrdiff_t")]) none false,
    { name := "operator==", tparams := some [tp "T", tp "charT", tp "traits", tp "Distance"],
      kind := .function false (n "bool") [pm (cref isi) "x", pm (cref isi) "y"] .absent none
        none, freestanding := false, ref := r },
    ctmpl r "ostream_iterator" (tp "T" :: charParams true) none false,
    ctmpl r "istreambuf_iterator" (charParams false) none false,
    { name := "operator==", tparams := some [tp "charT", tp "traits"],
      kind := .function false (n "bool") [pm (cref isbi) "a", pm (cref isbi) "b"] .absent none
        none, freestanding := false, ref := r },
    ctmpl r "ostreambuf_iterator" (charParams false) none false ]

/-- The shape shared by the container overloads of range access:
`template<class C> constexpr auto name(P c) noexcept(noexcept(e)) ->
decltype(e);` (or the given return type), where `P` is `C&` or `const C&` and
`e` an expression in `c`. -/
def forwarding (name : String) (constParam : Bool) (e : Expr)
    (ret : Ty := .decltype e) : Decl :=
  { name, tparams := some [tp "C"],
    kind := .function true (n "auto")
      [pm (if constParam then cref (n "C") else .lref (n "C")) "c"]
      (.ifNoexcept e) (some ret) none, ref := "iterator.range" }

/-- The shape shared by the array overloads of range access:
`template<class T, B N> constexpr R name(T (&array)[N]) noexcept;`
(`const T` when `constElem`). -/
def arrayOverload (name : String) (ret : Ty) (constElem : Bool := false)
    (bound : Ty := n "size_t") : Decl :=
  { name, tparams := some [tp "T", { name := "N", kind := .constant bound }],
    kind := .function true ret
      [pm (.arrayRef (if constElem then .const (n "T") else n "T") "N") "array"]
      .always none none, ref := "iterator.range" }

/-- `c.m()`. -/
def cMem (m : String) : Expr := .memCall (.var "c") m []
/-- `std::f(c)`. -/
def stdCall (f : String) : Expr := .call ("std::" ++ f) [.var "c"]

/-- [iterator.synopsis] Range access ([iterator.range]). -/
def synopsisRangeAccess : List Decl :=
  let ilOverload (name : String) : Decl :=
    { name, tparams := some [tp "E"],
      kind := .function true (.app "reverse_iterator" [.ptr (.const (n "E"))])
        [pm (.app "initializer_list" [n "E"]) "il"] .always none none, ref := "iterator.range" }
  let rptr := Ty.app "reverse_iterator" [.ptr (n "T")]
  [ forwarding "begin" false (cMem "begin"),
    forwarding "begin" true (cMem "begin"),
    forwarding "end" false (cMem "end"),
    forwarding "end" true (cMem "end"),
    arrayOverload "begin" (.ptr (n "T")),
    arrayOverload "end" (.ptr (n "T")),
    forwarding "cbegin" true (stdCall "begin"),
    forwarding "cend" true (stdCall "end"),
    forwarding "rbegin" false (cMem "rbegin"),
    forwarding "rbegin" true (cMem "rbegin"),
    forwarding "rend" false (cMem "rend"),
    forwarding "rend" true (cMem "rend"),
    arrayOverload "rbegin" rptr,
    arrayOverload "rend" rptr,
    ilOverload "rbegin",
    ilOverload "rend",
    forwarding "crbegin" true (stdCall "rbegin"),
    forwarding "crend" true (stdCall "rend"),
    forwarding "size" true (cMem "size"),
    arrayOverload "size" (n "size_t") true,
    forwarding "ssize" true (cMem "size")
      (ctt (n "ptrdiff_t") (.app "make_signed_t" [.decltype (cMem "size")])),
    arrayOverload "ssize" (n "ptrdiff_t") true (n "ptrdiff_t"),
    forwarding "empty" true (cMem "empty"),
    arrayOverload "empty" (n "bool") true,
    forwarding "data" false (cMem "data"),
    forwarding "data" true (cMem "data"),
    arrayOverload "data" (.ptr (n "T")) ]

/-- [iterator.synopsis] The header `<iterator>` synopsis: every declaration
of namespace `std` (and `std::ranges`), in the order of the draft. -/
def synopsis : List Decl :=
  synopsisExpos ++ synopsisAssocTypes ++ synopsisCust ++ synopsisConcepts ++
  synopsisIndirectCallable ++ synopsisAlgReq ++ synopsisTags ++ synopsisOperations ++
  synopsisRangeOps ++ synopsisReverse ++ synopsisInsert ++ synopsisConst ++ synopsisMove ++
  synopsisCommonCounted ++ synopsisStream ++ synopsisRangeAccess

end CppStd.Iterators.Part01
