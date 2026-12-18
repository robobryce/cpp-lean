import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 5 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 1757–1758 (namespace `std::ranges`; specified in [alg.fold]):
```
template<class I, class T>
  using fold_left_first_with_iter_result = in_value_result<I, T>;
``` -/
def Syn.ranges.fold_left_first_with_iter_result : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1757
  entity := .aliasTemplate [.cls "I", .cls "T"] "fold_left_first_with_iter_result" (.a "in_value_result" [.n "I", .n "T"])

/-- [algorithm.syn], lines 1760–1762 (namespace `std::ranges`; specified in [alg.fold]):
```
template<input_iterator I, sentinel_for<I> S, class T = iter_value_t<I>,
         indirectly-binary-left-foldable<T, I> F>
  constexpr /* see below */ fold_left_with_iter(I first, S last, T init, F f);
``` -/
def Syn.ranges.fold_left_with_iter_1 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1760
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "T" (.a "iter_value_t" [.n "I"]),
        .xcon "indirectly-binary-left-foldable" [.n "T", .n "I"] "F"],
      constexpr := true,
      ret := .seeBelow,
      name := "fold_left_with_iter",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "T") "init", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1764–1766 (namespace `std::ranges`; specified in [alg.fold]):
```
template<input_range R, class T = range_value_t<R>,
         indirectly-binary-left-foldable<T, iterator_t<R>> F>
  constexpr /* see below */ fold_left_with_iter(R&& r, T init, F f);
``` -/
def Syn.ranges.fold_left_with_iter_2 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1764
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "T" (.a "range_value_t" [.n "R"]),
        .xcon "indirectly-binary-left-foldable" [.n "T", .a "iterator_t" [.n "R"]] "F"],
      constexpr := true,
      ret := .seeBelow,
      name := "fold_left_with_iter",
      params := [.p (.rref (.n "R")) "r", .p (.n "T") "init", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1768–1771 (namespace `std::ranges`; specified in [alg.fold]):
```
template<input_iterator I, sentinel_for<I> S,
         indirectly-binary-left-foldable<iter_value_t<I>, I> F>
  requires constructible_from<iter_value_t<I>, iter_reference_t<I>>
  constexpr /* see below */ fold_left_first_with_iter(I first, S last, F f);
``` -/
def Syn.ranges.fold_left_first_with_iter_1 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1768
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .xcon "indirectly-binary-left-foldable" [.a "iter_value_t" [.n "I"], .n "I"] "F"],
      requiresClause := some (.atom "constructible_from" false [.a "iter_value_t" [.n "I"], .a "iter_reference_t" [.n "I"]]),
      constexpr := true,
      ret := .seeBelow,
      name := "fold_left_first_with_iter",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1773–1776 (namespace `std::ranges`; specified in [alg.fold]):
```
template<input_range R,
         indirectly-binary-left-foldable<range_value_t<R>, iterator_t<R>> F>
  requires constructible_from<range_value_t<R>, range_reference_t<R>>
  constexpr /* see below */ fold_left_first_with_iter(R&& r, F f);
``` -/
def Syn.ranges.fold_left_first_with_iter_2 : Decl where
  ns := .ranges
  sec := "alg.fold"
  line := 1773
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .xcon "indirectly-binary-left-foldable" [.a "range_value_t" [.n "R"], .a "iterator_t" [.n "R"]] "F"],
      requiresClause := some (.atom "constructible_from" false [.a "range_value_t" [.n "R"], .a "range_reference_t" [.n "R"]]),
      constexpr := true,
      ret := .seeBelow,
      name := "fold_left_first_with_iter",
      params := [.p (.rref (.n "R")) "r", .p (.n "F") "f"] }

/-- [algorithm.syn], lines 1781–1783 (namespace `std`; specified in [alg.copy]):
```
template<class InputIterator, class OutputIterator>
  constexpr OutputIterator copy(InputIterator first, InputIterator last,
                                OutputIterator result);
``` -/
def Syn.std.copy_1 : Decl where
  ns := .std
  sec := "alg.copy"
  line := 1781
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "copy",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 1784–1787 (namespace `std`; specified in [alg.copy]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  ForwardIterator2 copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                        ForwardIterator1 first, ForwardIterator1 last,
                        ForwardIterator2 result);
``` -/
def Syn.std.copy_2 : Decl where
  ns := .std
  sec := "alg.copy"
  line := 1784
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator2",
      name := "copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result"] }

/-- [algorithm.syn], lines 1790–1791 (namespace `std::ranges`; specified in [alg.copy]):
```
template<class I, class O>
  using copy_result = in_out_result<I, O>;
``` -/
def Syn.ranges.copy_result : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1790
  entity := .aliasTemplate [.cls "I", .cls "O"] "copy_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 1793–1796 (namespace `std::ranges`; specified in [alg.copy]):
```
template<input_iterator I, sentinel_for<I> S, weakly_incrementable O>
  requires indirectly_copyable<I, O>
  constexpr copy_result<I, O>
    copy(I first, S last, O result);
``` -/
def Syn.ranges.copy_1 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1793
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      constexpr := true,
      ret := .a "copy_result" [.n "I", .n "O"],
      name := "copy",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 1797–1800 (namespace `std::ranges`; specified in [alg.copy]):
```
template<input_range R, weakly_incrementable O>
  requires indirectly_copyable<iterator_t<R>, O>
  constexpr copy_result<borrowed_iterator_t<R>, O>
    copy(R&& r, O result);
``` -/
def Syn.ranges.copy_2 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1797
  entity := .function {
      tparams := [.con "input_range" [] "R", .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]),
      constexpr := true,
      ret := .a "copy_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "copy",
      params := [.p (.rref (.n "R")) "r", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 1802–1806 (namespace `std::ranges`; specified in [alg.copy]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS>
  requires indirectly_copyable<I, O>
  copy_result<I, O>
    copy(Ep&& exec, I first, S last, O result, OutS result_last);  // freestanding-deleted
``` -/
def Syn.ranges.copy_3 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1802
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      ret := .a "copy_result" [.n "I", .n "O"],
      name := "copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last"] }

/-- [algorithm.syn], lines 1807–1810 (namespace `std::ranges`; specified in [alg.copy]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>>
  copy_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    copy(Ep&& exec, R&& r, OutR&& result_r);  // freestanding-deleted
``` -/
def Syn.ranges.copy_4 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1807
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]),
      ret := .a "copy_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "copy",
      params := [.p (.rref (.n "Ep")) "exec", .p (.rref (.n "R")) "r", .p (.rref (.n "OutR")) "result_r"] }

/-- [algorithm.syn], lines 1813–1815 (namespace `std`; specified in [alg.copy]):
```
template<class InputIterator, class Size, class OutputIterator>
  constexpr OutputIterator copy_n(InputIterator first, Size n,
                                  OutputIterator result);
``` -/
def Syn.std.copy_n_1 : Decl where
  ns := .std
  sec := "alg.copy"
  line := 1813
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Size", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "copy_n",
      params := [.p (.n "InputIterator") "first", .p (.n "Size") "n", .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 1816–1820 (namespace `std`; specified in [alg.copy]):
```
template<class ExecutionPolicy, class ForwardIterator1, class Size,
         class ForwardIterator2>
  ForwardIterator2 copy_n(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                          ForwardIterator1 first, Size n,
                          ForwardIterator2 result);
``` -/
def Syn.std.copy_n_2 : Decl where
  ns := .std
  sec := "alg.copy"
  line := 1816
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "Size", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator2",
      name := "copy_n",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "Size") "n",
        .p (.n "ForwardIterator2") "result"] }

/-- [algorithm.syn], lines 1823–1824 (namespace `std::ranges`; specified in [alg.copy]):
```
template<class I, class O>
  using copy_n_result = in_out_result<I, O>;
``` -/
def Syn.ranges.copy_n_result : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1823
  entity := .aliasTemplate [.cls "I", .cls "O"] "copy_n_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 1826–1829 (namespace `std::ranges`; specified in [alg.copy]):
```
template<input_iterator I, weakly_incrementable O>
  requires indirectly_copyable<I, O>
  constexpr copy_n_result<I, O>
    copy_n(I first, iter_difference_t<I> n, O result);
``` -/
def Syn.ranges.copy_n_1 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1826
  entity := .function {
      tparams := [.con "input_iterator" [] "I", .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      constexpr := true,
      ret := .a "copy_n_result" [.n "I", .n "O"],
      name := "copy_n",
      params := [.p (.n "I") "first", .p (.a "iter_difference_t" [.n "I"]) "n", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 1831–1836 (namespace `std::ranges`; specified in [alg.copy]):
```
template<execution-policy Ep, random_access_iterator I, random_access_iterator O,
         sized_sentinel_for<O> OutS>
  requires indirectly_copyable<I, O>
  copy_n_result<I, O>
    copy_n(Ep&& exec, I first, iter_difference_t<I> n, O result,
           OutS result_last);  // freestanding-deleted
``` -/
def Syn.ranges.copy_n_2 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1831
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      ret := .a "copy_n_result" [.n "I", .n "O"],
      name := "copy_n",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.a "iter_difference_t" [.n "I"]) "n",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last"] }

/-- [algorithm.syn], lines 1839–1841 (namespace `std`; specified in [alg.copy]):
```
template<class InputIterator, class OutputIterator, class Predicate>
  constexpr OutputIterator copy_if(InputIterator first, InputIterator last,
                                   OutputIterator result, Predicate pred);
``` -/
def Syn.std.copy_if_1 : Decl where
  ns := .std
  sec := "alg.copy"
  line := 1839
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "copy_if",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 1842–1846 (namespace `std`; specified in [alg.copy]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class Predicate>
  ForwardIterator2 copy_if(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                           ForwardIterator1 first, ForwardIterator1 last,
                           ForwardIterator2 result, Predicate pred);
``` -/
def Syn.std.copy_if_2 : Decl where
  ns := .std
  sec := "alg.copy"
  line := 1842
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "Predicate"],
      ret := .n "ForwardIterator2",
      name := "copy_if",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 1849–1850 (namespace `std::ranges`; specified in [alg.copy]):
```
template<class I, class O>
  using copy_if_result = in_out_result<I, O>;
``` -/
def Syn.ranges.copy_if_result : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1849
  entity := .aliasTemplate [.cls "I", .cls "O"] "copy_if_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 1852–1856 (namespace `std::ranges`; specified in [alg.copy]):
```
template<input_iterator I, sentinel_for<I> S, weakly_incrementable O, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_copyable<I, O>
  constexpr copy_if_result<I, O>
    copy_if(I first, S last, O result, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.copy_if_1 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1852
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      constexpr := true,
      ret := .a "copy_if_result" [.n "I", .n "O"],
      name := "copy_if",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1857–1861 (namespace `std::ranges`; specified in [alg.copy]):
```
template<input_range R, weakly_incrementable O, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_copyable<iterator_t<R>, O>
  constexpr copy_if_result<borrowed_iterator_t<R>, O>
    copy_if(R&& r, O result, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.copy_if_2 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1857
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .con "weakly_incrementable" [] "O",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]),
      constexpr := true,
      ret := .a "copy_if_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "copy_if",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.n "O") "result",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1863–1869 (namespace `std::ranges`; specified in [alg.copy]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_copyable<I, O>
  copy_if_result<I, O>
    copy_if(Ep&& exec, I first, S last, O result, OutS result_last,
            Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.copy_if_3 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1863
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      ret := .a "copy_if_result" [.n "I", .n "O"],
      name := "copy_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1870–1876 (namespace `std::ranges`; specified in [alg.copy]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR,
         class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>>
  copy_if_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    copy_if(Ep&& exec, R&& r, OutR&& result_r, Pred pred,
            Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.copy_if_4 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1870
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]),
      ret := .a "copy_if_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "copy_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.rref (.n "OutR")) "result_r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1879–1882 (namespace `std`; specified in [alg.copy]):
```
template<class BidirectionalIterator1, class BidirectionalIterator2>
  constexpr BidirectionalIterator2
    copy_backward(BidirectionalIterator1 first, BidirectionalIterator1 last,
                  BidirectionalIterator2 result);
``` -/
def Syn.std.copy_backward_1 : Decl where
  ns := .std
  sec := "alg.copy"
  line := 1879
  entity := .function {
      tparams := [.cls "BidirectionalIterator1", .cls "BidirectionalIterator2"],
      constexpr := true,
      ret := .n "BidirectionalIterator2",
      name := "copy_backward",
      params := [
        .p (.n "BidirectionalIterator1") "first",
        .p (.n "BidirectionalIterator1") "last",
        .p (.n "BidirectionalIterator2") "result"] }

/-- [algorithm.syn], lines 1885–1886 (namespace `std::ranges`; specified in [alg.copy]):
```
template<class I1, class I2>
  using copy_backward_result = in_out_result<I1, I2>;
``` -/
def Syn.ranges.copy_backward_result : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1885
  entity := .aliasTemplate [.cls "I1", .cls "I2"] "copy_backward_result" (.a "in_out_result" [.n "I1", .n "I2"])

/-- [algorithm.syn], lines 1888–1891 (namespace `std::ranges`; specified in [alg.copy]):
```
template<bidirectional_iterator I1, sentinel_for<I1> S1, bidirectional_iterator I2>
  requires indirectly_copyable<I1, I2>
  constexpr copy_backward_result<I1, I2>
    copy_backward(I1 first, S1 last, I2 result);
``` -/
def Syn.ranges.copy_backward_1 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1888
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "bidirectional_iterator" [] "I2"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I1", .n "I2"]),
      constexpr := true,
      ret := .a "copy_backward_result" [.n "I1", .n "I2"],
      name := "copy_backward",
      params := [.p (.n "I1") "first", .p (.n "S1") "last", .p (.n "I2") "result"] }

/-- [algorithm.syn], lines 1892–1895 (namespace `std::ranges`; specified in [alg.copy]):
```
template<bidirectional_range R, bidirectional_iterator I>
  requires indirectly_copyable<iterator_t<R>, I>
  constexpr copy_backward_result<borrowed_iterator_t<R>, I>
    copy_backward(R&& r, I result);
``` -/
def Syn.ranges.copy_backward_2 : Decl where
  ns := .ranges
  sec := "alg.copy"
  line := 1892
  entity := .function {
      tparams := [.con "bidirectional_range" [] "R", .con "bidirectional_iterator" [] "I"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "I"]),
      constexpr := true,
      ret := .a "copy_backward_result" [.a "borrowed_iterator_t" [.n "R"], .n "I"],
      name := "copy_backward",
      params := [.p (.rref (.n "R")) "r", .p (.n "I") "result"] }

/-- [algorithm.syn], lines 1899–1901 (namespace `std`; specified in [alg.move]):
```
template<class InputIterator, class OutputIterator>
  constexpr OutputIterator move(InputIterator first, InputIterator last,
                                OutputIterator result);
``` -/
def Syn.std.move_1 : Decl where
  ns := .std
  sec := "alg.move"
  line := 1899
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "move",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 1902–1906 (namespace `std`; specified in [alg.move]):
```
template<class ExecutionPolicy, class ForwardIterator1,
         class ForwardIterator2>
  ForwardIterator2 move(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                        ForwardIterator1 first, ForwardIterator1 last,
                        ForwardIterator2 result);
``` -/
def Syn.std.move_2 : Decl where
  ns := .std
  sec := "alg.move"
  line := 1902
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator2",
      name := "move",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result"] }

/-- [algorithm.syn], lines 1909–1910 (namespace `std::ranges`; specified in [alg.move]):
```
template<class I, class O>
  using move_result = in_out_result<I, O>;
``` -/
def Syn.ranges.move_result : Decl where
  ns := .ranges
  sec := "alg.move"
  line := 1909
  entity := .aliasTemplate [.cls "I", .cls "O"] "move_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 1912–1915 (namespace `std::ranges`; specified in [alg.move]):
```
template<input_iterator I, sentinel_for<I> S, weakly_incrementable O>
  requires indirectly_movable<I, O>
  constexpr move_result<I, O>
    move(I first, S last, O result);
``` -/
def Syn.ranges.move_1 : Decl where
  ns := .ranges
  sec := "alg.move"
  line := 1912
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_movable" false [.n "I", .n "O"]),
      constexpr := true,
      ret := .a "move_result" [.n "I", .n "O"],
      name := "move",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 1916–1919 (namespace `std::ranges`; specified in [alg.move]):
```
template<input_range R, weakly_incrementable O>
  requires indirectly_movable<iterator_t<R>, O>
  constexpr move_result<borrowed_iterator_t<R>, O>
    move(R&& r, O result);
``` -/
def Syn.ranges.move_2 : Decl where
  ns := .ranges
  sec := "alg.move"
  line := 1916
  entity := .function {
      tparams := [.con "input_range" [] "R", .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_movable" false [.a "iterator_t" [.n "R"], .n "O"]),
      constexpr := true,
      ret := .a "move_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "move",
      params := [.p (.rref (.n "R")) "r", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 1921–1925 (namespace `std::ranges`; specified in [alg.move]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS>
  requires indirectly_movable<I, O>
  move_result<I, O>
    move(Ep&& exec, I first, S last, O result, OutS result_last);  // freestanding-deleted
``` -/
def Syn.ranges.move_3 : Decl where
  ns := .ranges
  sec := "alg.move"
  line := 1921
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS"],
      requiresClause := some (.atom "indirectly_movable" false [.n "I", .n "O"]),
      ret := .a "move_result" [.n "I", .n "O"],
      name := "move",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last"] }

/-- [algorithm.syn], lines 1926–1929 (namespace `std::ranges`; specified in [alg.move]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR>
  requires indirectly_movable<iterator_t<R>, iterator_t<OutR>>
  move_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    move(Ep&& exec, R&& r, OutR&& result_r);  // freestanding-deleted
``` -/
def Syn.ranges.move_4 : Decl where
  ns := .ranges
  sec := "alg.move"
  line := 1926
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR"],
      requiresClause := some (.atom "indirectly_movable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]),
      ret := .a "move_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "move",
      params := [.p (.rref (.n "Ep")) "exec", .p (.rref (.n "R")) "r", .p (.rref (.n "OutR")) "result_r"] }

/-- [algorithm.syn], lines 1932–1935 (namespace `std`; specified in [alg.move]):
```
template<class BidirectionalIterator1, class BidirectionalIterator2>
  constexpr BidirectionalIterator2
    move_backward(BidirectionalIterator1 first, BidirectionalIterator1 last,
                  BidirectionalIterator2 result);
``` -/
def Syn.std.move_backward_1 : Decl where
  ns := .std
  sec := "alg.move"
  line := 1932
  entity := .function {
      tparams := [.cls "BidirectionalIterator1", .cls "BidirectionalIterator2"],
      constexpr := true,
      ret := .n "BidirectionalIterator2",
      name := "move_backward",
      params := [
        .p (.n "BidirectionalIterator1") "first",
        .p (.n "BidirectionalIterator1") "last",
        .p (.n "BidirectionalIterator2") "result"] }

/-- [algorithm.syn], lines 1938–1939 (namespace `std::ranges`; specified in [alg.move]):
```
template<class I1, class I2>
  using move_backward_result = in_out_result<I1, I2>;
``` -/
def Syn.ranges.move_backward_result : Decl where
  ns := .ranges
  sec := "alg.move"
  line := 1938
  entity := .aliasTemplate [.cls "I1", .cls "I2"] "move_backward_result" (.a "in_out_result" [.n "I1", .n "I2"])

/-- [algorithm.syn], lines 1941–1944 (namespace `std::ranges`; specified in [alg.move]):
```
template<bidirectional_iterator I1, sentinel_for<I1> S1, bidirectional_iterator I2>
  requires indirectly_movable<I1, I2>
  constexpr move_backward_result<I1, I2>
    move_backward(I1 first, S1 last, I2 result);
``` -/
def Syn.ranges.move_backward_1 : Decl where
  ns := .ranges
  sec := "alg.move"
  line := 1941
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "bidirectional_iterator" [] "I2"],
      requiresClause := some (.atom "indirectly_movable" false [.n "I1", .n "I2"]),
      constexpr := true,
      ret := .a "move_backward_result" [.n "I1", .n "I2"],
      name := "move_backward",
      params := [.p (.n "I1") "first", .p (.n "S1") "last", .p (.n "I2") "result"] }

/-- [algorithm.syn], lines 1945–1948 (namespace `std::ranges`; specified in [alg.move]):
```
template<bidirectional_range R, bidirectional_iterator I>
  requires indirectly_movable<iterator_t<R>, I>
  constexpr move_backward_result<borrowed_iterator_t<R>, I>
    move_backward(R&& r, I result);
``` -/
def Syn.ranges.move_backward_2 : Decl where
  ns := .ranges
  sec := "alg.move"
  line := 1945
  entity := .function {
      tparams := [.con "bidirectional_range" [] "R", .con "bidirectional_iterator" [] "I"],
      requiresClause := some (.atom "indirectly_movable" false [.a "iterator_t" [.n "R"], .n "I"]),
      constexpr := true,
      ret := .a "move_backward_result" [.a "borrowed_iterator_t" [.n "R"], .n "I"],
      name := "move_backward",
      params := [.p (.rref (.n "R")) "r", .p (.n "I") "result"] }

/-- [algorithm.syn], lines 1952–1954 (namespace `std`; specified in [alg.swap]):
```
template<class ForwardIterator1, class ForwardIterator2>
  constexpr ForwardIterator2 swap_ranges(ForwardIterator1 first1, ForwardIterator1 last1,
                                         ForwardIterator2 first2);
``` -/
def Syn.std.swap_ranges_1 : Decl where
  ns := .std
  sec := "alg.swap"
  line := 1952
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2"],
      constexpr := true,
      ret := .n "ForwardIterator2",
      name := "swap_ranges",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2"] }

/-- [algorithm.syn], lines 1955–1958 (namespace `std`; specified in [alg.swap]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  ForwardIterator2 swap_ranges(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                               ForwardIterator1 first1, ForwardIterator1 last1,
                               ForwardIterator2 first2);
``` -/
def Syn.std.swap_ranges_2 : Decl where
  ns := .std
  sec := "alg.swap"
  line := 1955
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator2",
      name := "swap_ranges",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2"] }

/-- [algorithm.syn], lines 1961–1962 (namespace `std::ranges`; specified in [alg.swap]):
```
template<class I1, class I2>
  using swap_ranges_result = in_in_result<I1, I2>;
``` -/
def Syn.ranges.swap_ranges_result : Decl where
  ns := .ranges
  sec := "alg.swap"
  line := 1961
  entity := .aliasTemplate [.cls "I1", .cls "I2"] "swap_ranges_result" (.a "in_in_result" [.n "I1", .n "I2"])

/-- [algorithm.syn], lines 1964–1967 (namespace `std::ranges`; specified in [alg.swap]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2>
  requires indirectly_swappable<I1, I2>
  constexpr swap_ranges_result<I1, I2>
    swap_ranges(I1 first1, S1 last1, I2 first2, S2 last2);
``` -/
def Syn.ranges.swap_ranges_1 : Decl where
  ns := .ranges
  sec := "alg.swap"
  line := 1964
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2"],
      requiresClause := some (.atom "indirectly_swappable" false [.n "I1", .n "I2"]),
      constexpr := true,
      ret := .a "swap_ranges_result" [.n "I1", .n "I2"],
      name := "swap_ranges",
      params := [.p (.n "I1") "first1", .p (.n "S1") "last1", .p (.n "I2") "first2", .p (.n "S2") "last2"] }

/-- [algorithm.syn], lines 1968–1971 (namespace `std::ranges`; specified in [alg.swap]):
```
template<input_range R1, input_range R2>
  requires indirectly_swappable<iterator_t<R1>, iterator_t<R2>>
  constexpr swap_ranges_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>>
    swap_ranges(R1&& r1, R2&& r2);
``` -/
def Syn.ranges.swap_ranges_2 : Decl where
  ns := .ranges
  sec := "alg.swap"
  line := 1968
  entity := .function {
      tparams := [.con "input_range" [] "R1", .con "input_range" [] "R2"],
      requiresClause := some (.atom "indirectly_swappable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"]]),
      constexpr := true,
      ret := .a "swap_ranges_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"]],
      name := "swap_ranges",
      params := [.p (.rref (.n "R1")) "r1", .p (.rref (.n "R2")) "r2"] }

/-- [algorithm.syn], lines 1973–1977 (namespace `std::ranges`; specified in [alg.swap]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2>
  requires indirectly_swappable<I1, I2>
  swap_ranges_result<I1, I2>
    swap_ranges(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2);  // freestanding-deleted
``` -/
def Syn.ranges.swap_ranges_3 : Decl where
  ns := .ranges
  sec := "alg.swap"
  line := 1973
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I1",
        .con "sized_sentinel_for" [.n "I1"] "S1",
        .con "random_access_iterator" [] "I2",
        .con "sized_sentinel_for" [.n "I2"] "S2"],
      requiresClause := some (.atom "indirectly_swappable" false [.n "I1", .n "I2"]),
      ret := .a "swap_ranges_result" [.n "I1", .n "I2"],
      name := "swap_ranges",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2"] }

/-- [algorithm.syn], lines 1978–1981 (namespace `std::ranges`; specified in [alg.swap]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2>
  requires indirectly_swappable<iterator_t<R1>, iterator_t<R2>>
  swap_ranges_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>>
    swap_ranges(Ep&& exec, R1&& r1, R2&& r2);  // freestanding-deleted
``` -/
def Syn.ranges.swap_ranges_4 : Decl where
  ns := .ranges
  sec := "alg.swap"
  line := 1978
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2"],
      requiresClause := some (.atom "indirectly_swappable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"]]),
      ret := .a "swap_ranges_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"]],
      name := "swap_ranges",
      params := [.p (.rref (.n "Ep")) "exec", .p (.rref (.n "R1")) "r1", .p (.rref (.n "R2")) "r2"] }

/-- [algorithm.syn], lines 1984–1985 (namespace `std`; specified in [alg.swap]):
```
template<class ForwardIterator1, class ForwardIterator2>
  constexpr void iter_swap(ForwardIterator1 a, ForwardIterator2 b);
``` -/
def Syn.std.iter_swap_1 : Decl where
  ns := .std
  sec := "alg.swap"
  line := 1984
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2"],
      constexpr := true,
      ret := .void,
      name := "iter_swap",
      params := [.p (.n "ForwardIterator1") "a", .p (.n "ForwardIterator2") "b"] }

/-- [algorithm.syn], lines 1988–1991 (namespace `std`; specified in [alg.transform]):
```
template<class InputIterator, class OutputIterator, class UnaryOperation>
  constexpr OutputIterator
    transform(InputIterator first1, InputIterator last1,
              OutputIterator result, UnaryOperation op);
``` -/
def Syn.std.transform_1 : Decl where
  ns := .std
  sec := "alg.transform"
  line := 1988
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator", .cls "UnaryOperation"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "transform",
      params := [
        .p (.n "InputIterator") "first1",
        .p (.n "InputIterator") "last1",
        .p (.n "OutputIterator") "result",
        .p (.n "UnaryOperation") "op"] }

/-- [algorithm.syn], lines 1992–1997 (namespace `std`; specified in [alg.transform]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator,
         class BinaryOperation>
  constexpr OutputIterator
    transform(InputIterator1 first1, InputIterator1 last1,
              InputIterator2 first2, OutputIterator result,
              BinaryOperation binary_op);
``` -/
def Syn.std.transform_2 : Decl where
  ns := .std
  sec := "alg.transform"
  line := 1992
  entity := .function {
      tparams := [
        .cls "InputIterator1",
        .cls "InputIterator2",
        .cls "OutputIterator",
        .cls "BinaryOperation"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "transform",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "OutputIterator") "result",
        .p (.n "BinaryOperation") "binary_op"] }

/-- [algorithm.syn], lines 1998–2003 (namespace `std`; specified in [alg.transform]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class UnaryOperation>
  ForwardIterator2
    transform(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
              ForwardIterator1 first1, ForwardIterator1 last1,
              ForwardIterator2 result, UnaryOperation op);
``` -/
def Syn.std.transform_3 : Decl where
  ns := .std
  sec := "alg.transform"
  line := 1998
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "UnaryOperation"],
      ret := .n "ForwardIterator2",
      name := "transform",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "result",
        .p (.n "UnaryOperation") "op"] }

/-- [algorithm.syn], lines 2004–2010 (namespace `std`; specified in [alg.transform]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator, class BinaryOperation>
  ForwardIterator
    transform(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
              ForwardIterator1 first1, ForwardIterator1 last1,
              ForwardIterator2 first2, ForwardIterator result,
              BinaryOperation binary_op);
``` -/
def Syn.std.transform_4 : Decl where
  ns := .std
  sec := "alg.transform"
  line := 2004
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator",
        .cls "BinaryOperation"],
      ret := .n "ForwardIterator",
      name := "transform",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator") "result",
        .p (.n "BinaryOperation") "binary_op"] }

/-- [algorithm.syn], lines 2013–2014 (namespace `std::ranges`; specified in [alg.transform]):
```
template<class I, class O>
  using unary_transform_result = in_out_result<I, O>;
``` -/
def Syn.ranges.unary_transform_result : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2013
  entity := .aliasTemplate [.cls "I", .cls "O"] "unary_transform_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2016–2020 (namespace `std::ranges`; specified in [alg.transform]):
```
template<input_iterator I, sentinel_for<I> S, weakly_incrementable O,
         copy_constructible F, class Proj = identity>
  requires indirectly_writable<O, indirect_result_t<F&, projected<I, Proj>>>
  constexpr unary_transform_result<I, O>
    transform(I first1, S last1, O result, F op, Proj proj = {});
``` -/
def Syn.ranges.transform_1 : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2016
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O",
        .con "copy_constructible" [] "F",
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "indirectly_writable" false [.n "O", .a "indirect_result_t" [.lref (.n "F"), .a "projected" [.n "I", .n "Proj"]]]),
      constexpr := true,
      ret := .a "unary_transform_result" [.n "I", .n "O"],
      name := "transform",
      params := [
        .p (.n "I") "first1",
        .p (.n "S") "last1",
        .p (.n "O") "result",
        .p (.n "F") "op",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn]: the declarations of part 5 of the synopsis, in the order
the draft lists them. -/
def Syn.part5 : List Decl := [
  Syn.ranges.fold_left_first_with_iter_result,
  Syn.ranges.fold_left_with_iter_1,
  Syn.ranges.fold_left_with_iter_2,
  Syn.ranges.fold_left_first_with_iter_1,
  Syn.ranges.fold_left_first_with_iter_2,
  Syn.std.copy_1,
  Syn.std.copy_2,
  Syn.ranges.copy_result,
  Syn.ranges.copy_1,
  Syn.ranges.copy_2,
  Syn.ranges.copy_3,
  Syn.ranges.copy_4,
  Syn.std.copy_n_1,
  Syn.std.copy_n_2,
  Syn.ranges.copy_n_result,
  Syn.ranges.copy_n_1,
  Syn.ranges.copy_n_2,
  Syn.std.copy_if_1,
  Syn.std.copy_if_2,
  Syn.ranges.copy_if_result,
  Syn.ranges.copy_if_1,
  Syn.ranges.copy_if_2,
  Syn.ranges.copy_if_3,
  Syn.ranges.copy_if_4,
  Syn.std.copy_backward_1,
  Syn.ranges.copy_backward_result,
  Syn.ranges.copy_backward_1,
  Syn.ranges.copy_backward_2,
  Syn.std.move_1,
  Syn.std.move_2,
  Syn.ranges.move_result,
  Syn.ranges.move_1,
  Syn.ranges.move_2,
  Syn.ranges.move_3,
  Syn.ranges.move_4,
  Syn.std.move_backward_1,
  Syn.ranges.move_backward_result,
  Syn.ranges.move_backward_1,
  Syn.ranges.move_backward_2,
  Syn.std.swap_ranges_1,
  Syn.std.swap_ranges_2,
  Syn.ranges.swap_ranges_result,
  Syn.ranges.swap_ranges_1,
  Syn.ranges.swap_ranges_2,
  Syn.ranges.swap_ranges_3,
  Syn.ranges.swap_ranges_4,
  Syn.std.iter_swap_1,
  Syn.std.transform_1,
  Syn.std.transform_2,
  Syn.std.transform_3,
  Syn.std.transform_4,
  Syn.ranges.unary_transform_result,
  Syn.ranges.transform_1]

end CppStd.Algorithms.Part02
