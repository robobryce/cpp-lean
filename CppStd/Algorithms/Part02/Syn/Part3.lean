import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 3 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 1267–1271 (namespace `std`; specified in [alg.adjacent.find]):
```
template<class ExecutionPolicy, class ForwardIterator, class BinaryPredicate>
  ForwardIterator
    adjacent_find(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                  ForwardIterator first, ForwardIterator last,
                  BinaryPredicate pred);
``` -/
def Syn.std.adjacent_find_4 : Decl where
  ns := .std
  sec := "alg.adjacent.find"
  line := 1267
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "BinaryPredicate"],
      ret := .n "ForwardIterator",
      name := "adjacent_find",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1274–1278 (namespace `std::ranges`; specified in [alg.adjacent.find]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_binary_predicate<projected<I, Proj>,
                                   projected<I, Proj>> Pred = ranges::equal_to>
  constexpr I adjacent_find(I first, S last, Pred pred = {},
                            Proj proj = {});
``` -/
def Syn.ranges.adjacent_find_1 : Decl where
  ns := .ranges
  sec := "alg.adjacent.find"
  line := 1274
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_binary_predicate" [.a "projected" [.n "I", .n "Proj"], .a "projected" [.n "I", .n "Proj"]] "Pred" (.named ["ranges"] "equal_to" [])],
      constexpr := true,
      ret := .n "I",
      name := "adjacent_find",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1279–1283 (namespace `std::ranges`; specified in [alg.adjacent.find]):
```
template<forward_range R, class Proj = identity,
         indirect_binary_predicate<projected<iterator_t<R>, Proj>,
                                   projected<iterator_t<R>, Proj>> Pred = ranges::equal_to>
  constexpr borrowed_iterator_t<R>
    adjacent_find(R&& r, Pred pred = {}, Proj proj = {});
``` -/
def Syn.ranges.adjacent_find_2 : Decl where
  ns := .ranges
  sec := "alg.adjacent.find"
  line := 1279
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_binary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred" (.named ["ranges"] "equal_to" [])],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "adjacent_find",
      params := [.p (.rref (.n "R")) "r", .d (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1285–1290 (namespace `std::ranges`; specified in [alg.adjacent.find]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_binary_predicate<projected<I, Proj>,
                                   projected<I, Proj>> Pred = ranges::equal_to>
  I adjacent_find(Ep&& exec, I first, S last, Pred pred = {},
                  Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.adjacent_find_3 : Decl where
  ns := .ranges
  sec := "alg.adjacent.find"
  line := 1285
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_binary_predicate" [.a "projected" [.n "I", .n "Proj"], .a "projected" [.n "I", .n "Proj"]] "Pred" (.named ["ranges"] "equal_to" [])],
      ret := .n "I",
      name := "adjacent_find",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1291–1295 (namespace `std::ranges`; specified in [alg.adjacent.find]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_binary_predicate<projected<iterator_t<R>, Proj>,
                                   projected<iterator_t<R>, Proj>> Pred = ranges::equal_to>
  borrowed_iterator_t<R>
    adjacent_find(Ep&& exec, R&& r, Pred pred = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.adjacent_find_4 : Decl where
  ns := .ranges
  sec := "alg.adjacent.find"
  line := 1291
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_binary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred" (.named ["ranges"] "equal_to" [])],
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "adjacent_find",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1299–1301 (namespace `std`; specified in [alg.count]):
```
template<class InputIterator, class T = iterator_traits<InputIterator>::value_type>
  constexpr typename iterator_traits<InputIterator>::difference_type
    count(InputIterator first, InputIterator last, const T& value);
``` -/
def Syn.std.count_1 : Decl where
  ns := .std
  sec := "alg.count"
  line := 1299
  entity := .function {
      tparams := [
        .cls "InputIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "InputIterator"]) "value_type")],
      constexpr := true,
      ret := .member (.a "iterator_traits" [.n "InputIterator"]) "difference_type",
      name := "count",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 1302–1306 (namespace `std`; specified in [alg.count]):
```
template<class ExecutionPolicy, class ForwardIterator,
         class T = iterator_traits<ForwardIterator>::value_type>
  typename iterator_traits<ForwardIterator>::difference_type
    count(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
          ForwardIterator first, ForwardIterator last, const T& value);
``` -/
def Syn.std.count_2 : Decl where
  ns := .std
  sec := "alg.count"
  line := 1302
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      ret := .member (.a "iterator_traits" [.n "ForwardIterator"]) "difference_type",
      name := "count",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 1307–1309 (namespace `std`; specified in [alg.count]):
```
template<class InputIterator, class Predicate>
  constexpr typename iterator_traits<InputIterator>::difference_type
    count_if(InputIterator first, InputIterator last, Predicate pred);
``` -/
def Syn.std.count_if_1 : Decl where
  ns := .std
  sec := "alg.count"
  line := 1307
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .member (.a "iterator_traits" [.n "InputIterator"]) "difference_type",
      name := "count_if",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 1310–1313 (namespace `std`; specified in [alg.count]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  typename iterator_traits<ForwardIterator>::difference_type
    count_if(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator first, ForwardIterator last, Predicate pred);
``` -/
def Syn.std.count_if_2 : Decl where
  ns := .std
  sec := "alg.count"
  line := 1310
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .member (.a "iterator_traits" [.n "ForwardIterator"]) "difference_type",
      name := "count_if",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 1316–1320 (namespace `std::ranges`; specified in [alg.count]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  constexpr iter_difference_t<I>
    count(I first, S last, const T& value, Proj proj = {});
``` -/
def Syn.ranges.count_1 : Decl where
  ns := .ranges
  sec := "alg.count"
  line := 1316
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .a "iter_difference_t" [.n "I"],
      name := "count",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1321–1326 (namespace `std::ranges`; specified in [alg.count]):
```
template<input_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T*>
  constexpr range_difference_t<R>
    count(R&& r, const T& value, Proj proj = {});
``` -/
def Syn.ranges.count_2 : Decl where
  ns := .ranges
  sec := "alg.count"
  line := 1321
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .a "range_difference_t" [.n "R"],
      name := "count",
      params := [.p (.rref (.n "R")) "r", .p (.lref (.const (.n "T"))) "value", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1328–1332 (namespace `std::ranges`; specified in [alg.count]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  iter_difference_t<I>
    count(Ep&& exec, I first, S last, const T& value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.count_3 : Decl where
  ns := .ranges
  sec := "alg.count"
  line := 1328
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      ret := .a "iter_difference_t" [.n "I"],
      name := "count",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1333–1338 (namespace `std::ranges`; specified in [alg.count]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T*>
  range_difference_t<R>
    count(Ep&& exec, R&& r, const T& value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.count_4 : Decl where
  ns := .ranges
  sec := "alg.count"
  line := 1333
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))]),
      ret := .a "range_difference_t" [.n "R"],
      name := "count",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1340–1343 (namespace `std::ranges`; specified in [alg.count]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr iter_difference_t<I>
    count_if(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.count_if_1 : Decl where
  ns := .ranges
  sec := "alg.count"
  line := 1340
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "iter_difference_t" [.n "I"],
      name := "count_if",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1344–1347 (namespace `std::ranges`; specified in [alg.count]):
```
template<input_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr range_difference_t<R>
    count_if(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.count_if_2 : Decl where
  ns := .ranges
  sec := "alg.count"
  line := 1344
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "range_difference_t" [.n "R"],
      name := "count_if",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1349–1352 (namespace `std::ranges`; specified in [alg.count]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  iter_difference_t<I>
    count_if(Ep&& exec, I first, S last, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.count_if_3 : Decl where
  ns := .ranges
  sec := "alg.count"
  line := 1349
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .a "iter_difference_t" [.n "I"],
      name := "count_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1353–1356 (namespace `std::ranges`; specified in [alg.count]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  range_difference_t<R>
    count_if(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.count_if_4 : Decl where
  ns := .ranges
  sec := "alg.count"
  line := 1353
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .a "range_difference_t" [.n "R"],
      name := "count_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1360–1363 (namespace `std`; specified in [alg.mismatch]):
```
template<class InputIterator1, class InputIterator2>
  constexpr pair<InputIterator1, InputIterator2>
    mismatch(InputIterator1 first1, InputIterator1 last1,
             InputIterator2 first2);
``` -/
def Syn.std.mismatch_1 : Decl where
  ns := .std
  sec := "alg.mismatch"
  line := 1360
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2"],
      constexpr := true,
      ret := .a "pair" [.n "InputIterator1", .n "InputIterator2"],
      name := "mismatch",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2"] }

/-- [algorithm.syn], lines 1364–1367 (namespace `std`; specified in [alg.mismatch]):
```
template<class InputIterator1, class InputIterator2, class BinaryPredicate>
  constexpr pair<InputIterator1, InputIterator2>
    mismatch(InputIterator1 first1, InputIterator1 last1,
             InputIterator2 first2, BinaryPredicate pred);
``` -/
def Syn.std.mismatch_2 : Decl where
  ns := .std
  sec := "alg.mismatch"
  line := 1364
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .a "pair" [.n "InputIterator1", .n "InputIterator2"],
      name := "mismatch",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1368–1371 (namespace `std`; specified in [alg.mismatch]):
```
template<class InputIterator1, class InputIterator2>
  constexpr pair<InputIterator1, InputIterator2>
    mismatch(InputIterator1 first1, InputIterator1 last1,
             InputIterator2 first2, InputIterator2 last2);
``` -/
def Syn.std.mismatch_3 : Decl where
  ns := .std
  sec := "alg.mismatch"
  line := 1368
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2"],
      constexpr := true,
      ret := .a "pair" [.n "InputIterator1", .n "InputIterator2"],
      name := "mismatch",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2"] }

/-- [algorithm.syn], lines 1372–1376 (namespace `std`; specified in [alg.mismatch]):
```
template<class InputIterator1, class InputIterator2, class BinaryPredicate>
  constexpr pair<InputIterator1, InputIterator2>
    mismatch(InputIterator1 first1, InputIterator1 last1,
             InputIterator2 first2, InputIterator2 last2,
             BinaryPredicate pred);
``` -/
def Syn.std.mismatch_4 : Decl where
  ns := .std
  sec := "alg.mismatch"
  line := 1372
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .a "pair" [.n "InputIterator1", .n "InputIterator2"],
      name := "mismatch",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1377–1381 (namespace `std`; specified in [alg.mismatch]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  pair<ForwardIterator1, ForwardIterator2>
    mismatch(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2);
``` -/
def Syn.std.mismatch_5 : Decl where
  ns := .std
  sec := "alg.mismatch"
  line := 1377
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .a "pair" [.n "ForwardIterator1", .n "ForwardIterator2"],
      name := "mismatch",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2"] }

/-- [algorithm.syn], lines 1382–1387 (namespace `std`; specified in [alg.mismatch]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class BinaryPredicate>
  pair<ForwardIterator1, ForwardIterator2>
    mismatch(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, BinaryPredicate pred);
``` -/
def Syn.std.mismatch_6 : Decl where
  ns := .std
  sec := "alg.mismatch"
  line := 1382
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "BinaryPredicate"],
      ret := .a "pair" [.n "ForwardIterator1", .n "ForwardIterator2"],
      name := "mismatch",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1388–1392 (namespace `std`; specified in [alg.mismatch]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  pair<ForwardIterator1, ForwardIterator2>
    mismatch(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.mismatch_7 : Decl where
  ns := .std
  sec := "alg.mismatch"
  line := 1388
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .a "pair" [.n "ForwardIterator1", .n "ForwardIterator2"],
      name := "mismatch",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 1393–1399 (namespace `std`; specified in [alg.mismatch]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class BinaryPredicate>
  pair<ForwardIterator1, ForwardIterator2>
    mismatch(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, ForwardIterator2 last2,
             BinaryPredicate pred);
``` -/
def Syn.std.mismatch_8 : Decl where
  ns := .std
  sec := "alg.mismatch"
  line := 1393
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "BinaryPredicate"],
      ret := .a "pair" [.n "ForwardIterator1", .n "ForwardIterator2"],
      name := "mismatch",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1402–1403 (namespace `std::ranges`; specified in [alg.mismatch]):
```
template<class I1, class I2>
  using mismatch_result = in_in_result<I1, I2>;
``` -/
def Syn.ranges.mismatch_result : Decl where
  ns := .ranges
  sec := "alg.mismatch"
  line := 1402
  entity := .aliasTemplate [.cls "I1", .cls "I2"] "mismatch_result" (.a "in_in_result" [.n "I1", .n "I2"])

/-- [algorithm.syn], lines 1405–1410 (namespace `std::ranges`; specified in [alg.mismatch]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  constexpr mismatch_result<I1, I2>
    mismatch(I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
             Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.mismatch_1 : Decl where
  ns := .ranges
  sec := "alg.mismatch"
  line := 1405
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
      ret := .a "mismatch_result" [.n "I1", .n "I2"],
      name := "mismatch",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1411–1416 (namespace `std::ranges`; specified in [alg.mismatch]):
```
template<input_range R1, input_range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  constexpr mismatch_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>>
    mismatch(R1&& r1, R2&& r2, Pred pred = {},
             Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.mismatch_2 : Decl where
  ns := .ranges
  sec := "alg.mismatch"
  line := 1411
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "mismatch_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"]],
      name := "mismatch",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1418–1424 (namespace `std::ranges`; specified in [alg.mismatch]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  mismatch_result<I1, I2>
    mismatch(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
             Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.mismatch_3 : Decl where
  ns := .ranges
  sec := "alg.mismatch"
  line := 1418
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
      ret := .a "mismatch_result" [.n "I1", .n "I2"],
      name := "mismatch",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1425–1430 (namespace `std::ranges`; specified in [alg.mismatch]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  mismatch_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>>
    mismatch(Ep&& exec, R1&& r1, R2&& r2, Pred pred = {},
             Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.mismatch_4 : Decl where
  ns := .ranges
  sec := "alg.mismatch"
  line := 1425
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
      ret := .a "mismatch_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"]],
      name := "mismatch",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1434–1436 (namespace `std`; specified in [alg.equal]):
```
template<class InputIterator1, class InputIterator2>
  constexpr bool equal(InputIterator1 first1, InputIterator1 last1,
                       InputIterator2 first2);
``` -/
def Syn.std.equal_1 : Decl where
  ns := .std
  sec := "alg.equal"
  line := 1434
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2"],
      constexpr := true,
      ret := .bool,
      name := "equal",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2"] }

/-- [algorithm.syn], lines 1437–1439 (namespace `std`; specified in [alg.equal]):
```
template<class InputIterator1, class InputIterator2, class BinaryPredicate>
  constexpr bool equal(InputIterator1 first1, InputIterator1 last1,
                       InputIterator2 first2, BinaryPredicate pred);
``` -/
def Syn.std.equal_2 : Decl where
  ns := .std
  sec := "alg.equal"
  line := 1437
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .bool,
      name := "equal",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1440–1442 (namespace `std`; specified in [alg.equal]):
```
template<class InputIterator1, class InputIterator2>
  constexpr bool equal(InputIterator1 first1, InputIterator1 last1,
                       InputIterator2 first2, InputIterator2 last2);
``` -/
def Syn.std.equal_3 : Decl where
  ns := .std
  sec := "alg.equal"
  line := 1440
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2"],
      constexpr := true,
      ret := .bool,
      name := "equal",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2"] }

/-- [algorithm.syn], lines 1443–1446 (namespace `std`; specified in [alg.equal]):
```
template<class InputIterator1, class InputIterator2, class BinaryPredicate>
  constexpr bool equal(InputIterator1 first1, InputIterator1 last1,
                       InputIterator2 first2, InputIterator2 last2,
                       BinaryPredicate pred);
``` -/
def Syn.std.equal_4 : Decl where
  ns := .std
  sec := "alg.equal"
  line := 1443
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .bool,
      name := "equal",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1447–1450 (namespace `std`; specified in [alg.equal]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  bool equal(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2);
``` -/
def Syn.std.equal_5 : Decl where
  ns := .std
  sec := "alg.equal"
  line := 1447
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .bool,
      name := "equal",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2"] }

/-- [algorithm.syn], lines 1451–1455 (namespace `std`; specified in [alg.equal]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class BinaryPredicate>
  bool equal(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, BinaryPredicate pred);
``` -/
def Syn.std.equal_6 : Decl where
  ns := .std
  sec := "alg.equal"
  line := 1451
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "BinaryPredicate"],
      ret := .bool,
      name := "equal",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1456–1459 (namespace `std`; specified in [alg.equal]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  bool equal(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.equal_7 : Decl where
  ns := .std
  sec := "alg.equal"
  line := 1456
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .bool,
      name := "equal",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 1460–1465 (namespace `std`; specified in [alg.equal]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class BinaryPredicate>
  bool equal(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, ForwardIterator2 last2,
             BinaryPredicate pred);
``` -/
def Syn.std.equal_8 : Decl where
  ns := .std
  sec := "alg.equal"
  line := 1460
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "BinaryPredicate"],
      ret := .bool,
      name := "equal",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1468–1473 (namespace `std::ranges`; specified in [alg.equal]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  constexpr bool equal(I1 first1, S1 last1, I2 first2, S2 last2,
                       Pred pred = {},
                       Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.equal_1 : Decl where
  ns := .ranges
  sec := "alg.equal"
  line := 1468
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
      name := "equal",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1474–1478 (namespace `std::ranges`; specified in [alg.equal]):
```
template<input_range R1, input_range R2, class Pred = ranges::equal_to,
         class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  constexpr bool equal(R1&& r1, R2&& r2, Pred pred = {},
                       Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.equal_2 : Decl where
  ns := .ranges
  sec := "alg.equal"
  line := 1474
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
      name := "equal",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1480–1485 (namespace `std::ranges`; specified in [alg.equal]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  bool equal(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
             Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.equal_3 : Decl where
  ns := .ranges
  sec := "alg.equal"
  line := 1480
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
      name := "equal",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1486–1490 (namespace `std::ranges`; specified in [alg.equal]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  bool equal(Ep&& exec, R1&& r1, R2&& r2,
             Pred pred = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.equal_4 : Decl where
  ns := .ranges
  sec := "alg.equal"
  line := 1486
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
      name := "equal",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1494–1496 (namespace `std`; specified in [alg.is.permutation]):
```
template<class ForwardIterator1, class ForwardIterator2>
  constexpr bool is_permutation(ForwardIterator1 first1, ForwardIterator1 last1,
                                ForwardIterator2 first2);
``` -/
def Syn.std.is_permutation_1 : Decl where
  ns := .std
  sec := "alg.is.permutation"
  line := 1494
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2"],
      constexpr := true,
      ret := .bool,
      name := "is_permutation",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2"] }

/-- [algorithm.syn], lines 1497–1499 (namespace `std`; specified in [alg.is.permutation]):
```
template<class ForwardIterator1, class ForwardIterator2, class BinaryPredicate>
  constexpr bool is_permutation(ForwardIterator1 first1, ForwardIterator1 last1,
                                ForwardIterator2 first2, BinaryPredicate pred);
``` -/
def Syn.std.is_permutation_2 : Decl where
  ns := .std
  sec := "alg.is.permutation"
  line := 1497
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .bool,
      name := "is_permutation",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn]: the declarations of part 3 of the synopsis, in the order
the draft lists them. -/
def Syn.part3 : List Decl := [
  Syn.std.adjacent_find_4,
  Syn.ranges.adjacent_find_1,
  Syn.ranges.adjacent_find_2,
  Syn.ranges.adjacent_find_3,
  Syn.ranges.adjacent_find_4,
  Syn.std.count_1,
  Syn.std.count_2,
  Syn.std.count_if_1,
  Syn.std.count_if_2,
  Syn.ranges.count_1,
  Syn.ranges.count_2,
  Syn.ranges.count_3,
  Syn.ranges.count_4,
  Syn.ranges.count_if_1,
  Syn.ranges.count_if_2,
  Syn.ranges.count_if_3,
  Syn.ranges.count_if_4,
  Syn.std.mismatch_1,
  Syn.std.mismatch_2,
  Syn.std.mismatch_3,
  Syn.std.mismatch_4,
  Syn.std.mismatch_5,
  Syn.std.mismatch_6,
  Syn.std.mismatch_7,
  Syn.std.mismatch_8,
  Syn.ranges.mismatch_result,
  Syn.ranges.mismatch_1,
  Syn.ranges.mismatch_2,
  Syn.ranges.mismatch_3,
  Syn.ranges.mismatch_4,
  Syn.std.equal_1,
  Syn.std.equal_2,
  Syn.std.equal_3,
  Syn.std.equal_4,
  Syn.std.equal_5,
  Syn.std.equal_6,
  Syn.std.equal_7,
  Syn.std.equal_8,
  Syn.ranges.equal_1,
  Syn.ranges.equal_2,
  Syn.ranges.equal_3,
  Syn.ranges.equal_4,
  Syn.std.is_permutation_1,
  Syn.std.is_permutation_2]

end CppStd.Algorithms.Part02
