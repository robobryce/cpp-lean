import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 4 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 1500–1502 (namespace `std`; specified in [alg.is.permutation]):
```
template<class ForwardIterator1, class ForwardIterator2>
  constexpr bool is_permutation(ForwardIterator1 first1, ForwardIterator1 last1,
                                ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.is_permutation_3 : Decl where
  ns := .std
  sec := "alg.is.permutation"
  line := 1500
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2"],
      constexpr := true,
      ret := .bool,
      name := "is_permutation",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 1503–1506 (namespace `std`; specified in [alg.is.permutation]):
```
template<class ForwardIterator1, class ForwardIterator2, class BinaryPredicate>
  constexpr bool is_permutation(ForwardIterator1 first1, ForwardIterator1 last1,
                                ForwardIterator2 first2, ForwardIterator2 last2,
                                BinaryPredicate pred);
``` -/
def Syn.std.is_permutation_4 : Decl where
  ns := .std
  sec := "alg.is.permutation"
  line := 1503
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .bool,
      name := "is_permutation",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1509–1515 (namespace `std::ranges`; specified in [alg.is.permutation]):
```
template<forward_iterator I1, sentinel_for<I1> S1, forward_iterator I2,
         sentinel_for<I2> S2, class Proj1 = identity, class Proj2 = identity,
         indirect_equivalence_relation<projected<I1, Proj1>,
                                       projected<I2, Proj2>> Pred = ranges::equal_to>
  constexpr bool is_permutation(I1 first1, S1 last1, I2 first2, S2 last2,
                                Pred pred = {},
                                Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.is_permutation_1 : Decl where
  ns := .ranges
  sec := "alg.is.permutation"
  line := 1509
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "forward_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.n "I1", .n "Proj1"], .a "projected" [.n "I2", .n "Proj2"]] "Pred" (.named ["ranges"] "equal_to" [])],
      constexpr := true,
      ret := .bool,
      name := "is_permutation",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1516–1522 (namespace `std::ranges`; specified in [alg.is.permutation]):
```
template<forward_range R1, forward_range R2,
         class Proj1 = identity, class Proj2 = identity,
         indirect_equivalence_relation<projected<iterator_t<R1>, Proj1>,
                                       projected<iterator_t<R2>, Proj2>>
                                       Pred = ranges::equal_to>
  constexpr bool is_permutation(R1&& r1, R2&& r2, Pred pred = {},
                                Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.is_permutation_2 : Decl where
  ns := .ranges
  sec := "alg.is.permutation"
  line := 1516
  entity := .function {
      tparams := [
        .con "forward_range" [] "R1",
        .con "forward_range" [] "R2",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.a "iterator_t" [.n "R1"], .n "Proj1"], .a "projected" [.a "iterator_t" [.n "R2"], .n "Proj2"]] "Pred" (.named ["ranges"] "equal_to" [])],
      constexpr := true,
      ret := .bool,
      name := "is_permutation",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1526–1529 (namespace `std`; specified in [alg.search]):
```
template<class ForwardIterator1, class ForwardIterator2>
  constexpr ForwardIterator1
    search(ForwardIterator1 first1, ForwardIterator1 last1,
           ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.search_1 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1526
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2"],
      constexpr := true,
      ret := .n "ForwardIterator1",
      name := "search",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 1530–1534 (namespace `std`; specified in [alg.search]):
```
template<class ForwardIterator1, class ForwardIterator2, class BinaryPredicate>
  constexpr ForwardIterator1
    search(ForwardIterator1 first1, ForwardIterator1 last1,
           ForwardIterator2 first2, ForwardIterator2 last2,
           BinaryPredicate pred);
``` -/
def Syn.std.search_2 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1530
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .n "ForwardIterator1",
      name := "search",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1535–1539 (namespace `std`; specified in [alg.search]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  ForwardIterator1
    search(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
           ForwardIterator1 first1, ForwardIterator1 last1,
           ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.search_3 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1535
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator1",
      name := "search",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 1540–1546 (namespace `std`; specified in [alg.search]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class BinaryPredicate>
  ForwardIterator1
    search(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
           ForwardIterator1 first1, ForwardIterator1 last1,
           ForwardIterator2 first2, ForwardIterator2 last2,
           BinaryPredicate pred);
``` -/
def Syn.std.search_4 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1540
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "BinaryPredicate"],
      ret := .n "ForwardIterator1",
      name := "search",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1549–1555 (namespace `std::ranges`; specified in [alg.search]):
```
template<forward_iterator I1, sentinel_for<I1> S1, forward_iterator I2,
         sentinel_for<I2> S2, class Pred = ranges::equal_to,
         class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  constexpr subrange<I1>
    search(I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
           Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.search_1 : Decl where
  ns := .ranges
  sec := "alg.search"
  line := 1549
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "forward_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.n "I1", .n "I2", .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "subrange" [.n "I1"],
      name := "search",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1556–1561 (namespace `std::ranges`; specified in [alg.search]):
```
template<forward_range R1, forward_range R2, class Pred = ranges::equal_to,
         class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  constexpr borrowed_subrange_t<R1>
    search(R1&& r1, R2&& r2, Pred pred = {},
           Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.search_2 : Decl where
  ns := .ranges
  sec := "alg.search"
  line := 1556
  entity := .function {
      tparams := [
        .con "forward_range" [] "R1",
        .con "forward_range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R1"],
      name := "search",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1563–1569 (namespace `std::ranges`; specified in [alg.search]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  subrange<I1>
    search(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
           Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.search_3 : Decl where
  ns := .ranges
  sec := "alg.search"
  line := 1563
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I1",
        .con "sized_sentinel_for" [.n "I1"] "S1",
        .con "random_access_iterator" [] "I2",
        .con "sized_sentinel_for" [.n "I2"] "S2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.n "I1", .n "I2", .n "Pred", .n "Proj1", .n "Proj2"]),
      ret := .a "subrange" [.n "I1"],
      name := "search",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1570–1575 (namespace `std::ranges`; specified in [alg.search]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  borrowed_subrange_t<R1>
    search(Ep&& exec, R1&& r1, R2&& r2,
           Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.search_4 : Decl where
  ns := .ranges
  sec := "alg.search"
  line := 1570
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      ret := .a "borrowed_subrange_t" [.n "R1"],
      name := "search",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1578–1582 (namespace `std`; specified in [alg.search]):
```
template<class ForwardIterator, class Size,
         class T = iterator_traits<ForwardIterator>::value_type>
  constexpr ForwardIterator
    search_n(ForwardIterator first, ForwardIterator last,
             Size count, const T& value);
``` -/
def Syn.std.search_n_1 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1578
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .cls "Size",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "search_n",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Size") "count",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 1583–1587 (namespace `std`; specified in [alg.search]):
```
template<class ForwardIterator, class Size,
         class T = iterator_traits<ForwardIterator>::value_type, class BinaryPredicate>
  constexpr ForwardIterator
    search_n(ForwardIterator first, ForwardIterator last,
             Size count, const T& value, BinaryPredicate pred);
``` -/
def Syn.std.search_n_2 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1583
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .cls "Size",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type"),
        .cls "BinaryPredicate"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "search_n",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Size") "count",
        .p (.lref (.const (.n "T"))) "value",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1588–1593 (namespace `std`; specified in [alg.search]):
```
template<class ExecutionPolicy, class ForwardIterator, class Size,
         class T = iterator_traits<ForwardIterator>::value_type>
  ForwardIterator
    search_n(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator first, ForwardIterator last,
             Size count, const T& value);
``` -/
def Syn.std.search_n_3 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1588
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .cls "Size",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      ret := .n "ForwardIterator",
      name := "search_n",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Size") "count",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 1594–1600 (namespace `std`; specified in [alg.search]):
```
template<class ExecutionPolicy, class ForwardIterator, class Size,
         class T = iterator_traits<ForwardIterator>::value_type, class BinaryPredicate>
  ForwardIterator
    search_n(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator first, ForwardIterator last,
             Size count, const T& value,
             BinaryPredicate pred);
``` -/
def Syn.std.search_n_4 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1594
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .cls "Size",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type"),
        .cls "BinaryPredicate"],
      ret := .n "ForwardIterator",
      name := "search_n",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Size") "count",
        .p (.lref (.const (.n "T"))) "value",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1603–1609 (namespace `std::ranges`; specified in [alg.search]):
```
template<forward_iterator I, sentinel_for<I> S,
         class Pred = ranges::equal_to, class Proj = identity,
         class T = projected_value_t<I, Proj>>
  requires indirectly_comparable<I, const T*, Pred, Proj>
  constexpr subrange<I>
    search_n(I first, S last, iter_difference_t<I> count,
             const T& value, Pred pred = {}, Proj proj = {});
``` -/
def Syn.ranges.search_n_1 : Decl where
  ns := .ranges
  sec := "alg.search"
  line := 1603
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirectly_comparable" false [.n "I", .ptr (.const (.n "T")), .n "Pred", .n "Proj"]),
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "search_n",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.a "iter_difference_t" [.n "I"]) "count",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1610–1615 (namespace `std::ranges`; specified in [alg.search]):
```
template<forward_range R, class Pred = ranges::equal_to,
         class Proj = identity, class T = projected_value_t<I, Proj>>
  requires indirectly_comparable<iterator_t<R>, const T*, Pred, Proj>
  constexpr borrowed_subrange_t<R>
    search_n(R&& r, range_difference_t<R> count,
             const T& value, Pred pred = {}, Proj proj = {});
``` -/
def Syn.ranges.search_n_2 : Decl where
  ns := .ranges
  sec := "alg.search"
  line := 1610
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R"], .ptr (.const (.n "T")), .n "Pred", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "search_n",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.a "range_difference_t" [.n "R"]) "count",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1617–1623 (namespace `std::ranges`; specified in [alg.search]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Pred = ranges::equal_to, class Proj = identity,
         class T = projected_value_t<I, Proj>>
  requires indirectly_comparable<I, const T*, Pred, Proj>
  subrange<I>
    search_n(Ep&& exec, I first, S last, iter_difference_t<I> count,
             const T& value, Pred pred = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.search_n_3 : Decl where
  ns := .ranges
  sec := "alg.search"
  line := 1617
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirectly_comparable" false [.n "I", .ptr (.const (.n "T")), .n "Pred", .n "Proj"]),
      ret := .a "subrange" [.n "I"],
      name := "search_n",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.a "iter_difference_t" [.n "I"]) "count",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1624–1629 (namespace `std::ranges`; specified in [alg.search]):
```
template<execution-policy Ep, sized-random-access-range R, class Pred = ranges::equal_to,
         class Proj = identity, class T = projected_value_t<iterator_t<R>, Proj>>
  requires indirectly_comparable<iterator_t<R>, const T*, Pred, Proj>
  borrowed_subrange_t<R>
    search_n(Ep&& exec, R&& r, range_difference_t<R> count,
             const T& value, Pred pred = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.search_n_4 : Decl where
  ns := .ranges
  sec := "alg.search"
  line := 1624
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R"], .ptr (.const (.n "T")), .n "Pred", .n "Proj"]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "search_n",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.a "range_difference_t" [.n "R"]) "count",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1632–1634 (namespace `std`; specified in [alg.search]):
```
template<class ForwardIterator, class Searcher>
  constexpr ForwardIterator
    search(ForwardIterator first, ForwardIterator last, const Searcher& searcher);
``` -/
def Syn.std.search_5 : Decl where
  ns := .std
  sec := "alg.search"
  line := 1632
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Searcher"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "search",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "Searcher"))) "searcher"] }

/-- [algorithm.syn], lines 1638–1642 (namespace `std::ranges`; specified in [alg.starts.with]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  constexpr bool starts_with(I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
                             Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.starts_with_1 : Decl where
  ns := .ranges
  sec := "alg.starts.with"
  line := 1638
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.n "I1", .n "I2", .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .bool,
      name := "starts_with",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1643–1647 (namespace `std::ranges`; specified in [alg.starts.with]):
```
template<input_range R1, input_range R2, class Pred = ranges::equal_to,
         class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  constexpr bool starts_with(R1&& r1, R2&& r2, Pred pred = {},
                             Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.starts_with_2 : Decl where
  ns := .ranges
  sec := "alg.starts.with"
  line := 1643
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .bool,
      name := "starts_with",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1649–1654 (namespace `std::ranges`; specified in [alg.starts.with]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  bool starts_with(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
                   Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {}); // freestanding-deleted
``` -/
def Syn.ranges.starts_with_3 : Decl where
  ns := .ranges
  sec := "alg.starts.with"
  line := 1649
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I1",
        .con "sized_sentinel_for" [.n "I1"] "S1",
        .con "random_access_iterator" [] "I2",
        .con "sized_sentinel_for" [.n "I2"] "S2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.n "I1", .n "I2", .n "Pred", .n "Proj1", .n "Proj2"]),
      ret := .bool,
      name := "starts_with",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1655–1660 (namespace `std::ranges`; specified in [alg.starts.with]):
```
template<execution-policy Ep, sized-random-access-range R1,
         sized-random-access-range R2, class Pred = ranges::equal_to,
         class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  bool starts_with(Ep&& exec, R1&& r1, R2&& r2,
                   Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {}); // freestanding-deleted
``` -/
def Syn.ranges.starts_with_4 : Decl where
  ns := .ranges
  sec := "alg.starts.with"
  line := 1655
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      ret := .bool,
      name := "starts_with",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1663–1669 (namespace `std::ranges`; specified in [alg.ends.with]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires (forward_iterator<I1> || sized_sentinel_for<S1, I1>) &&
           (forward_iterator<I2> || sized_sentinel_for<S2, I2>) &&
           indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  constexpr bool ends_with(I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
                           Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.ends_with_1 : Decl where
  ns := .ranges
  sec := "alg.ends.with"
  line := 1663
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.and (.and (.or (.atom "forward_iterator" false [.n "I1"]) (.atom "sized_sentinel_for" false [.n "S1", .n "I1"])) (.or (.atom "forward_iterator" false [.n "I2"]) (.atom "sized_sentinel_for" false [.n "S2", .n "I2"]))) (.atom "indirectly_comparable" false [.n "I1", .n "I2", .n "Pred", .n "Proj1", .n "Proj2"])),
      constexpr := true,
      ret := .bool,
      name := "ends_with",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1670–1676 (namespace `std::ranges`; specified in [alg.ends.with]):
```
template<input_range R1, input_range R2, class Pred = ranges::equal_to,
         class Proj1 = identity, class Proj2 = identity>
  requires (forward_range<R1> || sized_range<R1>) &&
           (forward_range<R2> || sized_range<R2>) &&
           indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  constexpr bool ends_with(R1&& r1, R2&& r2, Pred pred = {},
                           Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.ends_with_2 : Decl where
  ns := .ranges
  sec := "alg.ends.with"
  line := 1670
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.and (.and (.or (.atom "forward_range" false [.n "R1"]) (.atom "sized_range" false [.n "R1"])) (.or (.atom "forward_range" false [.n "R2"]) (.atom "sized_range" false [.n "R2"]))) (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"])),
      constexpr := true,
      ret := .bool,
      name := "ends_with",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1678–1683 (namespace `std::ranges`; specified in [alg.ends.with]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  bool ends_with(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
                 Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.ends_with_3 : Decl where
  ns := .ranges
  sec := "alg.ends.with"
  line := 1678
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I1",
        .con "sized_sentinel_for" [.n "I1"] "S1",
        .con "random_access_iterator" [] "I2",
        .con "sized_sentinel_for" [.n "I2"] "S2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.n "I1", .n "I2", .n "Pred", .n "Proj1", .n "Proj2"]),
      ret := .bool,
      name := "ends_with",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1684–1689 (namespace `std::ranges`; specified in [alg.ends.with]):
```
template<execution-policy Ep, sized-random-access-range R1,
         sized-random-access-range R2, class Pred = ranges::equal_to,
         class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  bool ends_with(Ep&& exec, R1&& r1, R2&& r2,
                 Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.ends_with_4 : Decl where
  ns := .ranges
  sec := "alg.ends.with"
  line := 1684
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      ret := .bool,
      name := "ends_with",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1692–1699 (namespace `std::ranges`; specified in [alg.fold]):
```
template<class F>
class flipped {  // exposition only
  F f;  // exposition only

public:
  template<class T, class U> requires invocable<F&, U, T>
  invoke_result_t<F&, U, T> operator()(T&&, U&&);
};
``` -/
def Syn.ranges.flipped : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1692
  entity := .exposClass {
      tparams := [.cls "F"],
      name := "flipped",
      members := [(.n "F", "f")],
      functions := [
        {
          tparams := [.cls "T", .cls "U"],
          requiresClause := some (.atom "invocable" false [.lref (.n "F"), .n "U", .n "T"]),
          ret := .a "invoke_result_t" [.lref (.n "F"), .n "U", .n "T"],
          name := "operator()",
          params := [{ ty := .rref (.n "T") }, { ty := .rref (.n "U") }] }] }

/-- [algorithm.syn], lines 1701–1705 (namespace `std::ranges`; specified in [alg.fold]):
```
template<class F, class T, class I, class U>
  concept indirectly-binary-left-foldable-impl =  // exposition only
    movable<T> && movable<U> &&
    convertible_to<T, U> && invocable<F&, U, iter_reference_t<I>> &&
    assignable_from<U&, invoke_result_t<F&, U, iter_reference_t<I>>>;
``` -/
def Syn.ranges.indirectly_binary_left_foldable_impl : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1701
  entity := .concept [.cls "F", .cls "T", .cls "I", .cls "U"] "indirectly-binary-left-foldable-impl"
    (.and (.and (.and (.and (.atom "movable" false [.n "T"]) (.atom "movable" false [.n "U"])) (.atom "convertible_to" false [.n "T", .n "U"])) (.atom "invocable" false [.lref (.n "F"), .n "U", .a "iter_reference_t" [.n "I"]])) (.atom "assignable_from" false [.lref (.n "U"), .a "invoke_result_t" [.lref (.n "F"), .n "U", .a "iter_reference_t" [.n "I"]]]))

/-- [algorithm.syn], lines 1707–1714 (namespace `std::ranges`; specified in [alg.fold]):
```
template<class F, class T, class I>
  concept indirectly-binary-left-foldable =  // exposition only
    copy_constructible<F> && indirectly_readable<I> &&
    invocable<F&, T, iter_reference_t<I>> &&
    convertible_to<invoke_result_t<F&, T, iter_reference_t<I>>,
           decay_t<invoke_result_t<F&, T, iter_reference_t<I>>>> &&
    indirectly-binary-left-foldable-impl<F, T, I,
                    decay_t<invoke_result_t<F&, T, iter_reference_t<I>>>>;
``` -/
def Syn.ranges.indirectly_binary_left_foldable : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1707
  entity := .concept [.cls "F", .cls "T", .cls "I"] "indirectly-binary-left-foldable"
    (.and (.and (.and (.and (.atom "copy_constructible" false [.n "F"]) (.atom "indirectly_readable" false [.n "I"])) (.atom "invocable" false [.lref (.n "F"), .n "T", .a "iter_reference_t" [.n "I"]])) (.atom "convertible_to" false [.a "invoke_result_t" [.lref (.n "F"), .n "T", .a "iter_reference_t" [.n "I"]], .a "decay_t" [.a "invoke_result_t" [.lref (.n "F"), .n "T", .a "iter_reference_t" [.n "I"]]]])) (.atom "indirectly-binary-left-foldable-impl" true [.n "F", .n "T", .n "I", .a "decay_t" [.a "invoke_result_t" [.lref (.n "F"), .n "T", .a "iter_reference_t" [.n "I"]]]]))

/-- [algorithm.syn], lines 1716–1718 (namespace `std::ranges`; specified in [alg.fold]):
```
template<class F, class T, class I>
  concept indirectly-binary-right-foldable =  // exposition only
    indirectly-binary-left-foldable<flipped<F>, T, I>;
``` -/
def Syn.ranges.indirectly_binary_right_foldable : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1716
  entity := .concept [.cls "F", .cls "T", .cls "I"] "indirectly-binary-right-foldable"
    (.atom "indirectly-binary-left-foldable" true [.a "flipped" [.n "F"], .n "T", .n "I"])

/-- [algorithm.syn], lines 1720–1722 (namespace `std::ranges`; specified in [alg.fold]):
```
template<input_iterator I, sentinel_for<I> S, class T = iter_value_t<I>,
         indirectly-binary-left-foldable<T, I> F>
  constexpr auto fold_left(I first, S last, T init, F f);
``` -/
def Syn.ranges.fold_left_1 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1720
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "T" (.a "iter_value_t" [.n "I"]),
        .xcon "indirectly-binary-left-foldable" [.n "T", .n "I"] "F"],
      constexpr := true,
      ret := .auto,
      name := "fold_left",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "T") "init", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1724–1726 (namespace `std::ranges`; specified in [alg.fold]):
```
template<input_range R, class T = range_value_t<R>,
         indirectly-binary-left-foldable<T, iterator_t<R>> F>
  constexpr auto fold_left(R&& r, T init, F f);
``` -/
def Syn.ranges.fold_left_2 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1724
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "T" (.a "range_value_t" [.n "R"]),
        .xcon "indirectly-binary-left-foldable" [.n "T", .a "iterator_t" [.n "R"]] "F"],
      constexpr := true,
      ret := .auto,
      name := "fold_left",
      params := [.p (.rref (.n "R")) "r", .p (.n "T") "init", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1728–1731 (namespace `std::ranges`; specified in [alg.fold]):
```
template<input_iterator I, sentinel_for<I> S,
         indirectly-binary-left-foldable<iter_value_t<I>, I> F>
  requires constructible_from<iter_value_t<I>, iter_reference_t<I>>
  constexpr auto fold_left_first(I first, S last, F f);
``` -/
def Syn.ranges.fold_left_first_1 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1728
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .xcon "indirectly-binary-left-foldable" [.a "iter_value_t" [.n "I"], .n "I"] "F"],
      requiresClause := some (.atom "constructible_from" false [.a "iter_value_t" [.n "I"], .a "iter_reference_t" [.n "I"]]),
      constexpr := true,
      ret := .auto,
      name := "fold_left_first",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1733–1735 (namespace `std::ranges`; specified in [alg.fold]):
```
template<input_range R, indirectly-binary-left-foldable<range_value_t<R>, iterator_t<R>> F>
  requires constructible_from<range_value_t<R>, range_reference_t<R>>
  constexpr auto fold_left_first(R&& r, F f);
``` -/
def Syn.ranges.fold_left_first_2 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1733
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .xcon "indirectly-binary-left-foldable" [.a "range_value_t" [.n "R"], .a "iterator_t" [.n "R"]] "F"],
      requiresClause := some (.atom "constructible_from" false [.a "range_value_t" [.n "R"], .a "range_reference_t" [.n "R"]]),
      constexpr := true,
      ret := .auto,
      name := "fold_left_first",
      params := [.p (.rref (.n "R")) "r", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1737–1739 (namespace `std::ranges`; specified in [alg.fold]):
```
template<bidirectional_iterator I, sentinel_for<I> S, class T = iter_value_t<I>,
         indirectly-binary-right-foldable<T, I> F>
  constexpr auto fold_right(I first, S last, T init, F f);
``` -/
def Syn.ranges.fold_right_1 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1737
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "T" (.a "iter_value_t" [.n "I"]),
        .xcon "indirectly-binary-right-foldable" [.n "T", .n "I"] "F"],
      constexpr := true,
      ret := .auto,
      name := "fold_right",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "T") "init", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1741–1743 (namespace `std::ranges`; specified in [alg.fold]):
```
template<bidirectional_range R, class T = range_value_t<R>,
         indirectly-binary-right-foldable<T, iterator_t<R>> F>
  constexpr auto fold_right(R&& r, T init, F f);
``` -/
def Syn.ranges.fold_right_2 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1741
  entity := .function {
      tparams := [
        .con "bidirectional_range" [] "R",
        .clsD "T" (.a "range_value_t" [.n "R"]),
        .xcon "indirectly-binary-right-foldable" [.n "T", .a "iterator_t" [.n "R"]] "F"],
      constexpr := true,
      ret := .auto,
      name := "fold_right",
      params := [.p (.rref (.n "R")) "r", .p (.n "T") "init", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1745–1748 (namespace `std::ranges`; specified in [alg.fold]):
```
template<bidirectional_iterator I, sentinel_for<I> S,
         indirectly-binary-right-foldable<iter_value_t<I>, I> F>
  requires constructible_from<iter_value_t<I>, iter_reference_t<I>>
  constexpr auto fold_right_last(I first, S last, F f);
``` -/
def Syn.ranges.fold_right_last_1 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1745
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .xcon "indirectly-binary-right-foldable" [.a "iter_value_t" [.n "I"], .n "I"] "F"],
      requiresClause := some (.atom "constructible_from" false [.a "iter_value_t" [.n "I"], .a "iter_reference_t" [.n "I"]]),
      constexpr := true,
      ret := .auto,
      name := "fold_right_last",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1750–1753 (namespace `std::ranges`; specified in [alg.fold]):
```
template<bidirectional_range R,
         indirectly-binary-right-foldable<range_value_t<R>, iterator_t<R>> F>
  requires constructible_from<range_value_t<R>, range_reference_t<R>>
  constexpr auto fold_right_last(R&& r, F f);
``` -/
def Syn.ranges.fold_right_last_2 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1750
  entity := .function {
      tparams := [
        .con "bidirectional_range" [] "R",
        .xcon "indirectly-binary-right-foldable" [.a "range_value_t" [.n "R"], .a "iterator_t" [.n "R"]] "F"],
      requiresClause := some (.atom "constructible_from" false [.a "range_value_t" [.n "R"], .a "range_reference_t" [.n "R"]]),
      constexpr := true,
      ret := .auto,
      name := "fold_right_last",
      params := [.p (.rref (.n "R")) "r", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1755–1756 (namespace `std::ranges`; specified in [alg.fold]):
```
template<class I, class T>
  using fold_left_with_iter_result = in_value_result<I, T>;
``` -/
def Syn.ranges.fold_left_with_iter_result : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1755
  entity := .aliasTemplate [.cls "I", .cls "T"] "fold_left_with_iter_result" (.a "in_value_result" [.n "I", .n "T"])

/-- [algorithm.syn]: the declarations of part 4 of the synopsis, in the order
the draft lists them. -/
def Syn.part4 : List Decl := [
  Syn.std.is_permutation_3,
  Syn.std.is_permutation_4,
  Syn.ranges.is_permutation_1,
  Syn.ranges.is_permutation_2,
  Syn.std.search_1,
  Syn.std.search_2,
  Syn.std.search_3,
  Syn.std.search_4,
  Syn.ranges.search_1,
  Syn.ranges.search_2,
  Syn.ranges.search_3,
  Syn.ranges.search_4,
  Syn.std.search_n_1,
  Syn.std.search_n_2,
  Syn.std.search_n_3,
  Syn.std.search_n_4,
  Syn.ranges.search_n_1,
  Syn.ranges.search_n_2,
  Syn.ranges.search_n_3,
  Syn.ranges.search_n_4,
  Syn.std.search_5,
  Syn.ranges.starts_with_1,
  Syn.ranges.starts_with_2,
  Syn.ranges.starts_with_3,
  Syn.ranges.starts_with_4,
  Syn.ranges.ends_with_1,
  Syn.ranges.ends_with_2,
  Syn.ranges.ends_with_3,
  Syn.ranges.ends_with_4,
  Syn.ranges.flipped,
  Syn.ranges.indirectly_binary_left_foldable_impl,
  Syn.ranges.indirectly_binary_left_foldable,
  Syn.ranges.indirectly_binary_right_foldable,
  Syn.ranges.fold_left_1,
  Syn.ranges.fold_left_2,
  Syn.ranges.fold_left_first_1,
  Syn.ranges.fold_left_first_2,
  Syn.ranges.fold_right_1,
  Syn.ranges.fold_right_2,
  Syn.ranges.fold_right_last_1,
  Syn.ranges.fold_right_last_2,
  Syn.ranges.fold_left_with_iter_result]

end CppStd.Algorithms.Part02
