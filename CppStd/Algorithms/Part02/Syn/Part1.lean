import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 1 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], line 809:
```
#include <initializer_list>  // see [initializer.list.syn]
``` -/
def Syn.include_initializer_list : Decl where
  ns := .std
  sec := "algorithm.syn"
  line := 809
  entity := .include "initializer_list" "initializer.list.syn"

/-- [algorithm.syn], lines 814–815 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class I, class F>
  struct in_fun_result;
``` -/
def Syn.ranges.in_fun_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 814
  entity := .classTemplate [.cls "I", .cls "F"] "in_fun_result"

/-- [algorithm.syn], lines 817–818 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class I1, class I2>
  struct in_in_result;
``` -/
def Syn.ranges.in_in_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 817
  entity := .classTemplate [.cls "I1", .cls "I2"] "in_in_result"

/-- [algorithm.syn], lines 820–821 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class I, class O>
  struct in_out_result;
``` -/
def Syn.ranges.in_out_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 820
  entity := .classTemplate [.cls "I", .cls "O"] "in_out_result"

/-- [algorithm.syn], lines 823–824 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class I1, class I2, class O>
  struct in_in_out_result;
``` -/
def Syn.ranges.in_in_out_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 823
  entity := .classTemplate [.cls "I1", .cls "I2", .cls "O"] "in_in_out_result"

/-- [algorithm.syn], lines 826–827 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class I, class O1, class O2>
  struct in_out_out_result;
``` -/
def Syn.ranges.in_out_out_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 826
  entity := .classTemplate [.cls "I", .cls "O1", .cls "O2"] "in_out_out_result"

/-- [algorithm.syn], lines 829–830 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class T>
  struct min_max_result;
``` -/
def Syn.ranges.min_max_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 829
  entity := .classTemplate [.cls "T"] "min_max_result"

/-- [algorithm.syn], lines 832–833 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class I>
  struct in_found_result;
``` -/
def Syn.ranges.in_found_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 832
  entity := .classTemplate [.cls "I"] "in_found_result"

/-- [algorithm.syn], lines 835–836 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class I, class T>
  struct in_value_result;
``` -/
def Syn.ranges.in_value_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 835
  entity := .classTemplate [.cls "I", .cls "T"] "in_value_result"

/-- [algorithm.syn], lines 838–839 (namespace `std::ranges`; specified in [algorithms.results]):
```
template<class O, class T>
  struct out_value_result;
``` -/
def Syn.ranges.out_value_result : Decl where
  ns := .ranges
  sec := "algorithms.results"
  line := 838
  entity := .classTemplate [.cls "O", .cls "T"] "out_value_result"

/-- [algorithm.syn], lines 844–845 (namespace `std`; specified in [alg.all.of]):
```
template<class InputIterator, class Predicate>
  constexpr bool all_of(InputIterator first, InputIterator last, Predicate pred);
``` -/
def Syn.std.all_of_1 : Decl where
  ns := .std
  sec := "alg.all.of"
  line := 844
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .bool,
      name := "all_of",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 846–848 (namespace `std`; specified in [alg.all.of]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  bool all_of(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
              ForwardIterator first, ForwardIterator last, Predicate pred);
``` -/
def Syn.std.all_of_2 : Decl where
  ns := .std
  sec := "alg.all.of"
  line := 846
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .bool,
      name := "all_of",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 851–853 (namespace `std::ranges`; specified in [alg.all.of]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr bool all_of(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.all_of_1 : Decl where
  ns := .ranges
  sec := "alg.all.of"
  line := 851
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .bool,
      name := "all_of",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 854–856 (namespace `std::ranges`; specified in [alg.all.of]):
```
template<input_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr bool all_of(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.all_of_2 : Decl where
  ns := .ranges
  sec := "alg.all.of"
  line := 854
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .bool,
      name := "all_of",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 858–860 (namespace `std::ranges`; specified in [alg.all.of]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  bool all_of(Ep&& exec, I first, S last, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.all_of_3 : Decl where
  ns := .ranges
  sec := "alg.all.of"
  line := 858
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .bool,
      name := "all_of",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 861–863 (namespace `std::ranges`; specified in [alg.all.of]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  bool all_of(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.all_of_4 : Decl where
  ns := .ranges
  sec := "alg.all.of"
  line := 861
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .bool,
      name := "all_of",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 867–868 (namespace `std`; specified in [alg.any.of]):
```
template<class InputIterator, class Predicate>
  constexpr bool any_of(InputIterator first, InputIterator last, Predicate pred);
``` -/
def Syn.std.any_of_1 : Decl where
  ns := .std
  sec := "alg.any.of"
  line := 867
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .bool,
      name := "any_of",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 869–871 (namespace `std`; specified in [alg.any.of]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  bool any_of(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
              ForwardIterator first, ForwardIterator last, Predicate pred);
``` -/
def Syn.std.any_of_2 : Decl where
  ns := .std
  sec := "alg.any.of"
  line := 869
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .bool,
      name := "any_of",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 874–876 (namespace `std::ranges`; specified in [alg.any.of]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr bool any_of(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.any_of_1 : Decl where
  ns := .ranges
  sec := "alg.any.of"
  line := 874
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .bool,
      name := "any_of",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 877–879 (namespace `std::ranges`; specified in [alg.any.of]):
```
template<input_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr bool any_of(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.any_of_2 : Decl where
  ns := .ranges
  sec := "alg.any.of"
  line := 877
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .bool,
      name := "any_of",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 881–883 (namespace `std::ranges`; specified in [alg.any.of]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  bool any_of(Ep&& exec, I first, S last, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.any_of_3 : Decl where
  ns := .ranges
  sec := "alg.any.of"
  line := 881
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .bool,
      name := "any_of",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 884–886 (namespace `std::ranges`; specified in [alg.any.of]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  bool any_of(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.any_of_4 : Decl where
  ns := .ranges
  sec := "alg.any.of"
  line := 884
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .bool,
      name := "any_of",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 890–891 (namespace `std`; specified in [alg.none.of]):
```
template<class InputIterator, class Predicate>
  constexpr bool none_of(InputIterator first, InputIterator last, Predicate pred);
``` -/
def Syn.std.none_of_1 : Decl where
  ns := .std
  sec := "alg.none.of"
  line := 890
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .bool,
      name := "none_of",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 892–894 (namespace `std`; specified in [alg.none.of]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  bool none_of(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
               ForwardIterator first, ForwardIterator last, Predicate pred);
``` -/
def Syn.std.none_of_2 : Decl where
  ns := .std
  sec := "alg.none.of"
  line := 892
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .bool,
      name := "none_of",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 897–899 (namespace `std::ranges`; specified in [alg.none.of]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr bool none_of(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.none_of_1 : Decl where
  ns := .ranges
  sec := "alg.none.of"
  line := 897
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .bool,
      name := "none_of",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 900–902 (namespace `std::ranges`; specified in [alg.none.of]):
```
template<input_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr bool none_of(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.none_of_2 : Decl where
  ns := .ranges
  sec := "alg.none.of"
  line := 900
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .bool,
      name := "none_of",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 904–906 (namespace `std::ranges`; specified in [alg.none.of]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  bool none_of(Ep&& exec, I first, S last, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.none_of_3 : Decl where
  ns := .ranges
  sec := "alg.none.of"
  line := 904
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .bool,
      name := "none_of",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 907–909 (namespace `std::ranges`; specified in [alg.none.of]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  bool none_of(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.none_of_4 : Decl where
  ns := .ranges
  sec := "alg.none.of"
  line := 907
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .bool,
      name := "none_of",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 914–917 (namespace `std::ranges`; specified in [alg.contains]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  constexpr bool contains(I first, S last, const T& value, Proj proj = {});
``` -/
def Syn.ranges.contains_1 : Decl where
  ns := .ranges
  sec := "alg.contains"
  line := 914
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .bool,
      name := "contains",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 918–922 (namespace `std::ranges`; specified in [alg.contains]):
```
template<input_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires
    indirect_binary_predicate<ranges::equal_to, projected<iterator_t<R>, Proj>, const T*>
  constexpr bool contains(R&& r, const T& value, Proj proj = {});
``` -/
def Syn.ranges.contains_2 : Decl where
  ns := .ranges
  sec := "alg.contains"
  line := 918
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .bool,
      name := "contains",
      params := [.p (.rref (.n "R")) "r", .p (.lref (.const (.n "T"))) "value", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 924–928 (namespace `std::ranges`; specified in [alg.contains]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  bool contains(Ep&& exec, I first, S last, const T& value,
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.contains_3 : Decl where
  ns := .ranges
  sec := "alg.contains"
  line := 924
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      ret := .bool,
      name := "contains",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 929–933 (namespace `std::ranges`; specified in [alg.contains]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires
    indirect_binary_predicate<ranges::equal_to, projected<iterator_t<R>, Proj>, const T*>
  bool contains(Ep&& exec, R&& r, const T& value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.contains_4 : Decl where
  ns := .ranges
  sec := "alg.contains"
  line := 929
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))]),
      ret := .bool,
      name := "contains",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 935–940 (namespace `std::ranges`; specified in [alg.contains]):
```
template<forward_iterator I1, sentinel_for<I1> S1,
         forward_iterator I2, sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  constexpr bool contains_subrange(I1 first1, S1 last1, I2 first2, S2 last2,
                                   Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.contains_subrange_1 : Decl where
  ns := .ranges
  sec := "alg.contains"
  line := 935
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
      ret := .bool,
      name := "contains_subrange",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 941–945 (namespace `std::ranges`; specified in [alg.contains]):
```
template<forward_range R1, forward_range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  constexpr bool contains_subrange(R1&& r1, R2&& r2,
                                   Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.contains_subrange_2 : Decl where
  ns := .ranges
  sec := "alg.contains"
  line := 941
  entity := .function {
      tparams := [
        .con "forward_range" [] "R1",
        .con "forward_range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .bool,
      name := "contains_subrange",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 947–952 (namespace `std::ranges`; specified in [alg.contains]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  bool contains_subrange(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
                         Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.contains_subrange_3 : Decl where
  ns := .ranges
  sec := "alg.contains"
  line := 947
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
      name := "contains_subrange",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 953–957 (namespace `std::ranges`; specified in [alg.contains]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  bool contains_subrange(Ep&& exec, R1&& r1, R2&& r2, Pred pred = {}, Proj1 proj1 = {},
                         Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.contains_subrange_4 : Decl where
  ns := .ranges
  sec := "alg.contains"
  line := 953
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
      name := "contains_subrange",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 961–962 (namespace `std`; specified in [alg.foreach]):
```
template<class InputIterator, class Function>
  constexpr Function for_each(InputIterator first, InputIterator last, Function f);
``` -/
def Syn.std.for_each_1 : Decl where
  ns := .std
  sec := "alg.foreach"
  line := 961
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Function"],
      constexpr := true,
      ret := .n "Function",
      name := "for_each",
      params := [.p (.n "InputIterator") "first", .p (.n "InputIterator") "last", .p (.n "Function") "f"] }

/-- [algorithm.syn], lines 963–965 (namespace `std`; specified in [alg.foreach]):
```
template<class ExecutionPolicy, class ForwardIterator, class Function>
  void for_each(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator first, ForwardIterator last, Function f);
``` -/
def Syn.std.for_each_2 : Decl where
  ns := .std
  sec := "alg.foreach"
  line := 963
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Function"],
      ret := .void,
      name := "for_each",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Function") "f"] }

/-- [algorithm.syn], lines 968–969 (namespace `std::ranges`; specified in [alg.foreach]):
```
template<class I, class F>
  using for_each_result = in_fun_result<I, F>;
``` -/
def Syn.ranges.for_each_result : Decl where
  ns := .ranges
  sec := "alg.foreach"
  line := 968
  entity := .aliasTemplate [.cls "I", .cls "F"] "for_each_result" (.a "in_fun_result" [.n "I", .n "F"])

/-- [algorithm.syn], lines 971–974 (namespace `std::ranges`; specified in [alg.foreach]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         indirectly_unary_invocable<projected<I, Proj>> Fun>
  constexpr for_each_result<I, Fun>
    for_each(I first, S last, Fun f, Proj proj = {});
``` -/
def Syn.ranges.for_each_1 : Decl where
  ns := .ranges
  sec := "alg.foreach"
  line := 971
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirectly_unary_invocable" [.a "projected" [.n "I", .n "Proj"]] "Fun"],
      constexpr := true,
      ret := .a "for_each_result" [.n "I", .n "Fun"],
      name := "for_each",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Fun") "f", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 975–978 (namespace `std::ranges`; specified in [alg.foreach]):
```
template<input_range R, class Proj = identity,
         indirectly_unary_invocable<projected<iterator_t<R>, Proj>> Fun>
  constexpr for_each_result<borrowed_iterator_t<R>, Fun>
    for_each(R&& r, Fun f, Proj proj = {});
``` -/
def Syn.ranges.for_each_2 : Decl where
  ns := .ranges
  sec := "alg.foreach"
  line := 975
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirectly_unary_invocable" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Fun"],
      constexpr := true,
      ret := .a "for_each_result" [.a "borrowed_iterator_t" [.n "R"], .n "Fun"],
      name := "for_each",
      params := [.p (.rref (.n "R")) "r", .p (.n "Fun") "f", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 980–983 (namespace `std::ranges`; specified in [alg.foreach]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirectly_unary_invocable<projected<I, Proj>> Fun>
  I for_each(Ep&& exec, I first, S last, Fun f, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.for_each_3 : Decl where
  ns := .ranges
  sec := "alg.foreach"
  line := 980
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirectly_unary_invocable" [.a "projected" [.n "I", .n "Proj"]] "Fun"],
      ret := .n "I",
      name := "for_each",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Fun") "f",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 984–987 (namespace `std::ranges`; specified in [alg.foreach]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirectly_unary_invocable<projected<iterator_t<R>, Proj>> Fun>
  borrowed_iterator_t<R>
    for_each(Ep&& exec, R&& r, Fun f, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.for_each_4 : Decl where
  ns := .ranges
  sec := "alg.foreach"
  line := 984
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirectly_unary_invocable" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Fun"],
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "for_each",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Fun") "f",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 990–991 (namespace `std`; specified in [alg.foreach]):
```
template<class InputIterator, class Size, class Function>
  constexpr InputIterator for_each_n(InputIterator first, Size n, Function f);
``` -/
def Syn.std.for_each_n_1 : Decl where
  ns := .std
  sec := "alg.foreach"
  line := 990
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Size", .cls "Function"],
      constexpr := true,
      ret := .n "InputIterator",
      name := "for_each_n",
      params := [.p (.n "InputIterator") "first", .p (.n "Size") "n", .p (.n "Function") "f"] }

/-- [algorithm.syn], lines 992–994 (namespace `std`; specified in [alg.foreach]):
```
template<class ExecutionPolicy, class ForwardIterator, class Size, class Function>
  ForwardIterator for_each_n(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                             ForwardIterator first, Size n, Function f);
``` -/
def Syn.std.for_each_n_2 : Decl where
  ns := .std
  sec := "alg.foreach"
  line := 992
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Size", .cls "Function"],
      ret := .n "ForwardIterator",
      name := "for_each_n",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "Size") "n",
        .p (.n "Function") "f"] }

/-- [algorithm.syn], lines 997–998 (namespace `std::ranges`; specified in [alg.foreach]):
```
template<class I, class F>
  using for_each_n_result = in_fun_result<I, F>;
``` -/
def Syn.ranges.for_each_n_result : Decl where
  ns := .ranges
  sec := "alg.foreach"
  line := 997
  entity := .aliasTemplate [.cls "I", .cls "F"] "for_each_n_result" (.a "in_fun_result" [.n "I", .n "F"])

/-- [algorithm.syn], lines 1000–1003 (namespace `std::ranges`; specified in [alg.foreach]):
```
template<input_iterator I, class Proj = identity,
         indirectly_unary_invocable<projected<I, Proj>> Fun>
  constexpr for_each_n_result<I, Fun>
    for_each_n(I first, iter_difference_t<I> n, Fun f, Proj proj = {});
``` -/
def Syn.ranges.for_each_n_1 : Decl where
  ns := .ranges
  sec := "alg.foreach"
  line := 1000
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .clsD "Proj" (.n "identity"),
        .con "indirectly_unary_invocable" [.a "projected" [.n "I", .n "Proj"]] "Fun"],
      constexpr := true,
      ret := .a "for_each_n_result" [.n "I", .n "Fun"],
      name := "for_each_n",
      params := [
        .p (.n "I") "first",
        .p (.a "iter_difference_t" [.n "I"]) "n",
        .p (.n "Fun") "f",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1005–1008 (namespace `std::ranges`; specified in [alg.foreach]):
```
template<execution-policy Ep, random_access_iterator I, class Proj = identity,
         indirectly_unary_invocable<projected<I, Proj>> Fun>
  I for_each_n(Ep&& exec, I first, iter_difference_t<I> n, Fun f,
               Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.for_each_n_2 : Decl where
  ns := .ranges
  sec := "alg.foreach"
  line := 1005
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .clsD "Proj" (.n "identity"),
        .con "indirectly_unary_invocable" [.a "projected" [.n "I", .n "Proj"]] "Fun"],
      ret := .n "I",
      name := "for_each_n",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.a "iter_difference_t" [.n "I"]) "n",
        .p (.n "Fun") "f",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1012–1014 (namespace `std`; specified in [alg.find]):
```
template<class InputIterator, class T = iterator_traits<InputIterator>::value_type>
  constexpr InputIterator find(InputIterator first, InputIterator last,
                               const T& value);
``` -/
def Syn.std.find_1 : Decl where
  ns := .std
  sec := "alg.find"
  line := 1012
  entity := .function {
      tparams := [
        .cls "InputIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "InputIterator"]) "value_type")],
      constexpr := true,
      ret := .n "InputIterator",
      name := "find",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 1015–1019 (namespace `std`; specified in [alg.find]):
```
template<class ExecutionPolicy, class ForwardIterator,
         class T = iterator_traits<ForwardIterator>::value_type>
  ForwardIterator find(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                       ForwardIterator first, ForwardIterator last,
                       const T& value);
``` -/
def Syn.std.find_2 : Decl where
  ns := .std
  sec := "alg.find"
  line := 1015
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      ret := .n "ForwardIterator",
      name := "find",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 1020–1022 (namespace `std`; specified in [alg.find]):
```
template<class InputIterator, class Predicate>
  constexpr InputIterator find_if(InputIterator first, InputIterator last,
                                  Predicate pred);
``` -/
def Syn.std.find_if_1 : Decl where
  ns := .std
  sec := "alg.find"
  line := 1020
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .n "InputIterator",
      name := "find_if",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 1023–1026 (namespace `std`; specified in [alg.find]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  ForwardIterator find_if(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                          ForwardIterator first, ForwardIterator last,
                          Predicate pred);
``` -/
def Syn.std.find_if_2 : Decl where
  ns := .std
  sec := "alg.find"
  line := 1023
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .n "ForwardIterator",
      name := "find_if",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 1027–1029 (namespace `std`; specified in [alg.find]):
```
template<class InputIterator, class Predicate>
  constexpr InputIterator find_if_not(InputIterator first, InputIterator last,
                                      Predicate pred);
``` -/
def Syn.std.find_if_not_1 : Decl where
  ns := .std
  sec := "alg.find"
  line := 1027
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .n "InputIterator",
      name := "find_if_not",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 1030–1033 (namespace `std`; specified in [alg.find]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  ForwardIterator find_if_not(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                              ForwardIterator first, ForwardIterator last,
                              Predicate pred);
``` -/
def Syn.std.find_if_not_2 : Decl where
  ns := .std
  sec := "alg.find"
  line := 1030
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .n "ForwardIterator",
      name := "find_if_not",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn]: the declarations of part 1 of the synopsis, in the order
the draft lists them. -/
def Syn.part1 : List Decl := [
  Syn.include_initializer_list,
  Syn.ranges.in_fun_result,
  Syn.ranges.in_in_result,
  Syn.ranges.in_out_result,
  Syn.ranges.in_in_out_result,
  Syn.ranges.in_out_out_result,
  Syn.ranges.min_max_result,
  Syn.ranges.in_found_result,
  Syn.ranges.in_value_result,
  Syn.ranges.out_value_result,
  Syn.std.all_of_1,
  Syn.std.all_of_2,
  Syn.ranges.all_of_1,
  Syn.ranges.all_of_2,
  Syn.ranges.all_of_3,
  Syn.ranges.all_of_4,
  Syn.std.any_of_1,
  Syn.std.any_of_2,
  Syn.ranges.any_of_1,
  Syn.ranges.any_of_2,
  Syn.ranges.any_of_3,
  Syn.ranges.any_of_4,
  Syn.std.none_of_1,
  Syn.std.none_of_2,
  Syn.ranges.none_of_1,
  Syn.ranges.none_of_2,
  Syn.ranges.none_of_3,
  Syn.ranges.none_of_4,
  Syn.ranges.contains_1,
  Syn.ranges.contains_2,
  Syn.ranges.contains_3,
  Syn.ranges.contains_4,
  Syn.ranges.contains_subrange_1,
  Syn.ranges.contains_subrange_2,
  Syn.ranges.contains_subrange_3,
  Syn.ranges.contains_subrange_4,
  Syn.std.for_each_1,
  Syn.std.for_each_2,
  Syn.ranges.for_each_result,
  Syn.ranges.for_each_1,
  Syn.ranges.for_each_2,
  Syn.ranges.for_each_3,
  Syn.ranges.for_each_4,
  Syn.std.for_each_n_1,
  Syn.std.for_each_n_2,
  Syn.ranges.for_each_n_result,
  Syn.ranges.for_each_n_1,
  Syn.ranges.for_each_n_2,
  Syn.std.find_1,
  Syn.std.find_2,
  Syn.std.find_if_1,
  Syn.std.find_if_2,
  Syn.std.find_if_not_1,
  Syn.std.find_if_not_2]

end CppStd.Algorithms.Part02
