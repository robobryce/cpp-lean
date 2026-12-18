import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 6 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 2021–2025 (namespace `std::ranges`; specified in [alg.transform]):
```
template<input_range R, weakly_incrementable O, copy_constructible F,
         class Proj = identity>
  requires indirectly_writable<O, indirect_result_t<F&, projected<iterator_t<R>, Proj>>>
  constexpr unary_transform_result<borrowed_iterator_t<R>, O>
    transform(R&& r, O result, F op, Proj proj = {});
``` -/
def Syn.ranges.transform_2 : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2021
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .con "weakly_incrementable" [] "O",
        .con "copy_constructible" [] "F",
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "indirectly_writable" false [.n "O", .a "indirect_result_t" [.lref (.n "F"), .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]]]),
      constexpr := true,
      ret := .a "unary_transform_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "transform",
      params := [.p (.rref (.n "R")) "r", .p (.n "O") "result", .p (.n "F") "op", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2027–2033 (namespace `std::ranges`; specified in [alg.transform]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS,
         copy_constructible F, class Proj = identity>
  requires indirectly_writable<O, indirect_result_t<F&, projected<I, Proj>>>
  unary_transform_result<I, O>
    transform(Ep&& exec, I first1, S last1, O result, OutS result_last,
              F op, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.transform_3 : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2027
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS",
        .con "copy_constructible" [] "F",
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "indirectly_writable" false [.n "O", .a "indirect_result_t" [.lref (.n "F"), .a "projected" [.n "I", .n "Proj"]]]),
      ret := .a "unary_transform_result" [.n "I", .n "O"],
      name := "transform",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first1",
        .p (.n "S") "last1",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .p (.n "F") "op",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2034–2039 (namespace `std::ranges`; specified in [alg.transform]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR,
         copy_constructible F, class Proj = identity>
  requires indirectly_writable<iterator_t<OutR>,
                               indirect_result_t<F&, projected<iterator_t<R>, Proj>>>
  unary_transform_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    transform(Ep&& exec, R&& r, OutR&& result_r, F op, Proj proj = {}); // freestanding-deleted
``` -/
def Syn.ranges.transform_4 : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2034
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR",
        .con "copy_constructible" [] "F",
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "indirectly_writable" false [.a "iterator_t" [.n "OutR"], .a "indirect_result_t" [.lref (.n "F"), .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]]]),
      ret := .a "unary_transform_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "transform",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.rref (.n "OutR")) "result_r",
        .p (.n "F") "op",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2041–2042 (namespace `std::ranges`; specified in [alg.transform]):
```
template<class I1, class I2, class O>
  using binary_transform_result = in_in_out_result<I1, I2, O>;
``` -/
def Syn.ranges.binary_transform_result : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2041
  entity := .aliasTemplate [.cls "I1", .cls "I2", .cls "O"] "binary_transform_result" (.a "in_in_out_result" [.n "I1", .n "I2", .n "O"])

/-- [algorithm.syn], lines 2044–2051 (namespace `std::ranges`; specified in [alg.transform]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         weakly_incrementable O, copy_constructible F, class Proj1 = identity,
         class Proj2 = identity>
  requires indirectly_writable<O, indirect_result_t<F&, projected<I1, Proj1>,
                               projected<I2, Proj2>>>
  constexpr binary_transform_result<I1, I2, O>
    transform(I1 first1, S1 last1, I2 first2, S2 last2, O result,
              F binary_op, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.transform_5 : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2044
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .con "weakly_incrementable" [] "O",
        .con "copy_constructible" [] "F",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_writable" false [.n "O", .a "indirect_result_t" [.lref (.n "F"), .a "projected" [.n "I1", .n "Proj1"], .a "projected" [.n "I2", .n "Proj2"]]]),
      constexpr := true,
      ret := .a "binary_transform_result" [.n "I1", .n "I2", .n "O"],
      name := "transform",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .p (.n "F") "binary_op",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 2052–2058 (namespace `std::ranges`; specified in [alg.transform]):
```
template<input_range R1, input_range R2, weakly_incrementable O,
         copy_constructible F, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_writable<O, indirect_result_t<F&, projected<iterator_t<R1>, Proj1>,
                               projected<iterator_t<R2>, Proj2>>>
  constexpr binary_transform_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>, O>
    transform(R1&& r1, R2&& r2, O result,
              F binary_op, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.transform_6 : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2052
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .con "weakly_incrementable" [] "O",
        .con "copy_constructible" [] "F",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_writable" false [.n "O", .a "indirect_result_t" [.lref (.n "F"), .a "projected" [.a "iterator_t" [.n "R1"], .n "Proj1"], .a "projected" [.a "iterator_t" [.n "R2"], .n "Proj2"]]]),
      constexpr := true,
      ret := .a "binary_transform_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .n "O"],
      name := "transform",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.n "O") "result",
        .p (.n "F") "binary_op",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 2060–2069 (namespace `std::ranges`; specified in [alg.transform]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         random_access_iterator O, sized_sentinel_for<O> OutS,
         copy_constructible F, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_writable<O, indirect_result_t<F&, projected<I1, Proj1>,
                               projected<I2, Proj2>>>
  binary_transform_result<I1, I2, O>
    transform(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
              O result, OutS result_last,
              F binary_op, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.transform_7 : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2060
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I1",
        .con "sized_sentinel_for" [.n "I1"] "S1",
        .con "random_access_iterator" [] "I2",
        .con "sized_sentinel_for" [.n "I2"] "S2",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS",
        .con "copy_constructible" [] "F",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_writable" false [.n "O", .a "indirect_result_t" [.lref (.n "F"), .a "projected" [.n "I1", .n "Proj1"], .a "projected" [.n "I2", .n "Proj2"]]]),
      ret := .a "binary_transform_result" [.n "I1", .n "I2", .n "O"],
      name := "transform",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .p (.n "F") "binary_op",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 2070–2079 (namespace `std::ranges`; specified in [alg.transform]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         sized-random-access-range OutR, copy_constructible F,
         class Proj1 = identity, class Proj2 = identity>
  requires indirectly_writable<iterator_t<OutR>,
                               indirect_result_t<F&, projected<iterator_t<R1>, Proj1>,
                               projected<iterator_t<R2>, Proj2>>>
  binary_transform_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>,
                          borrowed_iterator_t<OutR>>
    transform(Ep&& exec, R1&& r1, R2&& r2, OutR&& result_r,
              F binary_op, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.transform_8 : Decl where
  ns := .ranges
  sec := "alg.transform"
  line := 2070
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .xcon "sized-random-access-range" [] "OutR",
        .con "copy_constructible" [] "F",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_writable" false [.a "iterator_t" [.n "OutR"], .a "indirect_result_t" [.lref (.n "F"), .a "projected" [.a "iterator_t" [.n "R1"], .n "Proj1"], .a "projected" [.a "iterator_t" [.n "R2"], .n "Proj2"]]]),
      ret := .a "binary_transform_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "transform",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.rref (.n "OutR")) "result_r",
        .p (.n "F") "binary_op",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 2083–2085 (namespace `std`; specified in [alg.replace]):
```
template<class ForwardIterator, class T>
  constexpr void replace(ForwardIterator first, ForwardIterator last,
                         const T& old_value, const T& new_value);
``` -/
def Syn.std.replace_1 : Decl where
  ns := .std
  sec := "alg.replace"
  line := 2083
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "T"],
      constexpr := true,
      ret := .void,
      name := "replace",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "old_value",
        .p (.lref (.const (.n "T"))) "new_value"] }

/-- [algorithm.syn], lines 2086–2090 (namespace `std`; specified in [alg.replace]):
```
template<class ExecutionPolicy, class ForwardIterator,
         class T = iterator_traits<ForwardIterator>::value_type>
  void replace(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
               ForwardIterator first, ForwardIterator last,
               const T& old_value, const T& new_value);
``` -/
def Syn.std.replace_2 : Decl where
  ns := .std
  sec := "alg.replace"
  line := 2086
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      ret := .void,
      name := "replace",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "old_value",
        .p (.lref (.const (.n "T"))) "new_value"] }

/-- [algorithm.syn], lines 2091–2094 (namespace `std`; specified in [alg.replace]):
```
template<class ForwardIterator, class Predicate,
         class T = iterator_traits<ForwardIterator>::value_type>
  constexpr void replace_if(ForwardIterator first, ForwardIterator last,
                            Predicate pred, const T& new_value);
``` -/
def Syn.std.replace_if_1 : Decl where
  ns := .std
  sec := "alg.replace"
  line := 2091
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .cls "Predicate",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      constexpr := true,
      ret := .void,
      name := "replace_if",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred",
        .p (.lref (.const (.n "T"))) "new_value"] }

/-- [algorithm.syn], lines 2095–2099 (namespace `std`; specified in [alg.replace]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate,
         class T = iterator_traits<ForwardIterator>::value_type>
  void replace_if(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                  ForwardIterator first, ForwardIterator last,
                  Predicate pred, const T& new_value);
``` -/
def Syn.std.replace_if_2 : Decl where
  ns := .std
  sec := "alg.replace"
  line := 2095
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .cls "Predicate",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      ret := .void,
      name := "replace_if",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred",
        .p (.lref (.const (.n "T"))) "new_value"] }

/-- [algorithm.syn], lines 2102–2107 (namespace `std::ranges`; specified in [alg.replace]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         class T1 = projected_value_t<I, Proj>, class T2 = iter_value_t<I>>
  requires indirectly_writable<I, const T2&> &&
           indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T1*>
  constexpr I
    replace(I first, S last, const T1& old_value, const T2& new_value, Proj proj = {});
``` -/
def Syn.ranges.replace_1 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2102
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T1" (.a "projected_value_t" [.n "I", .n "Proj"]),
        .clsD "T2" (.a "iter_value_t" [.n "I"])],
      requiresClause := some (.and (.atom "indirectly_writable" false [.n "I", .lref (.const (.n "T2"))]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T1"))])),
      constexpr := true,
      ret := .n "I",
      name := "replace",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T1"))) "old_value",
        .p (.lref (.const (.n "T2"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2108–2114 (namespace `std::ranges`; specified in [alg.replace]):
```
template<input_range R, class Proj = identity,
         class T1 = projected_value_t<iterator_t<R>, Proj>, class T2 = range_value_t<R>>
  requires indirectly_writable<iterator_t<R>, const T2&> &&
           indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T1*>
  constexpr borrowed_iterator_t<R>
    replace(R&& r, const T1& old_value, const T2& new_value, Proj proj = {});
``` -/
def Syn.ranges.replace_2 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2108
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T1" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"]),
        .clsD "T2" (.a "range_value_t" [.n "R"])],
      requiresClause := some (.and (.atom "indirectly_writable" false [.a "iterator_t" [.n "R"], .lref (.const (.n "T2"))]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T1"))])),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "replace",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T1"))) "old_value",
        .p (.lref (.const (.n "T2"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2116–2122 (namespace `std::ranges`; specified in [alg.replace]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         class T1 = projected_value_t<I, Proj>, class T2 = iter_value_t<I>>
  requires indirectly_writable<I, const T2&> &&
           indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T1*>
  I replace(Ep&& exec, I first, S last,
            const T1& old_value, const T2& new_value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.replace_3 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2116
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T1" (.a "projected_value_t" [.n "I", .n "Proj"]),
        .clsD "T2" (.a "iter_value_t" [.n "I"])],
      requiresClause := some (.and (.atom "indirectly_writable" false [.n "I", .lref (.const (.n "T2"))]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T1"))])),
      ret := .n "I",
      name := "replace",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T1"))) "old_value",
        .p (.lref (.const (.n "T2"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2123–2130 (namespace `std::ranges`; specified in [alg.replace]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         class T1 = projected_value_t<iterator_t<R>, Proj>, class T2 = range_value_t<R>>
  requires indirectly_writable<iterator_t<R>, const T2&> &&
           indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T1*>
  borrowed_iterator_t<R>
    replace(Ep&& exec, R&& r, const T1& old_value, const T2& new_value,
            Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.replace_4 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2123
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T1" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"]),
        .clsD "T2" (.a "range_value_t" [.n "R"])],
      requiresClause := some (.and (.atom "indirectly_writable" false [.a "iterator_t" [.n "R"], .lref (.const (.n "T2"))]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T1"))])),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "replace",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T1"))) "old_value",
        .p (.lref (.const (.n "T2"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2132–2136 (namespace `std::ranges`; specified in [alg.replace]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = iter_value_t<I>,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_writable<I, const T&>
  constexpr I replace_if(I first, S last, Pred pred, const T& new_value, Proj proj = {});
``` -/
def Syn.ranges.replace_if_1 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2132
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "iter_value_t" [.n "I"]),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_writable" false [.n "I", .lref (.const (.n "T"))]),
      constexpr := true,
      ret := .n "I",
      name := "replace_if",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .p (.lref (.const (.n "T"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2137–2141 (namespace `std::ranges`; specified in [alg.replace]):
```
template<input_range R, class Proj = identity, class T = range_value_t<R>,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_writable<iterator_t<R>, const T&>
  constexpr borrowed_iterator_t<R>
    replace_if(R&& r, Pred pred, const T& new_value, Proj proj = {});
``` -/
def Syn.ranges.replace_if_2 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2137
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "range_value_t" [.n "R"]),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_writable" false [.a "iterator_t" [.n "R"], .lref (.const (.n "T"))]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "replace_if",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .p (.lref (.const (.n "T"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2143–2148 (namespace `std::ranges`; specified in [alg.replace]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, class T = iter_value_t<I>,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_writable<I, const T&>
  I replace_if(Ep&& exec, I first, S last, Pred pred,
               const T& new_value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.replace_if_3 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2143
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "iter_value_t" [.n "I"]),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_writable" false [.n "I", .lref (.const (.n "T"))]),
      ret := .n "I",
      name := "replace_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .p (.lref (.const (.n "T"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2149–2155 (namespace `std::ranges`; specified in [alg.replace]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         class T = range_value_t<R>,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_writable<iterator_t<R>, const T&>
  borrowed_iterator_t<R>
    replace_if(Ep&& exec, R&& r, Pred pred, const T& new_value,
               Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.replace_if_4 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2149
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "range_value_t" [.n "R"]),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_writable" false [.a "iterator_t" [.n "R"], .lref (.const (.n "T"))]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "replace_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .p (.lref (.const (.n "T"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2158–2161 (namespace `std`; specified in [alg.replace]):
```
template<class InputIterator, class OutputIterator, class T>
  constexpr OutputIterator replace_copy(InputIterator first, InputIterator last,
                                        OutputIterator result,
                                        const T& old_value, const T& new_value);
``` -/
def Syn.std.replace_copy_1 : Decl where
  ns := .std
  sec := "alg.replace"
  line := 2158
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator", .cls "T"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "replace_copy",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result",
        .p (.lref (.const (.n "T"))) "old_value",
        .p (.lref (.const (.n "T"))) "new_value"] }

/-- [algorithm.syn], lines 2162–2166 (namespace `std`; specified in [alg.replace]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2, class T>
  ForwardIterator2 replace_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                                ForwardIterator1 first, ForwardIterator1 last,
                                ForwardIterator2 result,
                                const T& old_value, const T& new_value);
``` -/
def Syn.std.replace_copy_2 : Decl where
  ns := .std
  sec := "alg.replace"
  line := 2162
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2", .cls "T"],
      ret := .n "ForwardIterator2",
      name := "replace_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result",
        .p (.lref (.const (.n "T"))) "old_value",
        .p (.lref (.const (.n "T"))) "new_value"] }

/-- [algorithm.syn], lines 2167–2171 (namespace `std`; specified in [alg.replace]):
```
template<class InputIterator, class OutputIterator, class Predicate,
         class T = iterator_traits<OutputIterator>::value_type>
  constexpr OutputIterator replace_copy_if(InputIterator first, InputIterator last,
                                           OutputIterator result,
                                           Predicate pred, const T& new_value);
``` -/
def Syn.std.replace_copy_if_1 : Decl where
  ns := .std
  sec := "alg.replace"
  line := 2167
  entity := .function {
      tparams := [
        .cls "InputIterator",
        .cls "OutputIterator",
        .cls "Predicate",
        .clsD "T" (.member (.a "iterator_traits" [.n "OutputIterator"]) "value_type")],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "replace_copy_if",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result",
        .p (.n "Predicate") "pred",
        .p (.lref (.const (.n "T"))) "new_value"] }

/-- [algorithm.syn], lines 2172–2177 (namespace `std`; specified in [alg.replace]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class Predicate, class T = iterator_traits<ForwardIterator2>::value_type>
  ForwardIterator2 replace_copy_if(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                                   ForwardIterator1 first, ForwardIterator1 last,
                                   ForwardIterator2 result,
                                   Predicate pred, const T& new_value);
``` -/
def Syn.std.replace_copy_if_2 : Decl where
  ns := .std
  sec := "alg.replace"
  line := 2172
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "Predicate",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator2"]) "value_type")],
      ret := .n "ForwardIterator2",
      name := "replace_copy_if",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result",
        .p (.n "Predicate") "pred",
        .p (.lref (.const (.n "T"))) "new_value"] }

/-- [algorithm.syn], lines 2180–2181 (namespace `std::ranges`; specified in [alg.replace]):
```
template<class I, class O>
  using replace_copy_result = in_out_result<I, O>;
``` -/
def Syn.ranges.replace_copy_result : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2180
  entity := .aliasTemplate [.cls "I", .cls "O"] "replace_copy_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2183–2191 (namespace `std::ranges`; specified in [alg.replace]):
```
template<input_iterator I, sentinel_for<I> S, class O,
         class Proj = identity,
         class T1 = projected_value_t<I, Proj>, class T2 = iter_value_t<O>>
  requires indirectly_copyable<I, O> &&
           indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T1*> &&
           output_iterator<O, const T2&>
  constexpr replace_copy_result<I, O>
    replace_copy(I first, S last, O result, const T1& old_value, const T2& new_value,
                 Proj proj = {});
``` -/
def Syn.ranges.replace_copy_1 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2183
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .cls "O",
        .clsD "Proj" (.n "identity"),
        .clsD "T1" (.a "projected_value_t" [.n "I", .n "Proj"]),
        .clsD "T2" (.a "iter_value_t" [.n "O"])],
      requiresClause := some (.and (.and (.atom "indirectly_copyable" false [.n "I", .n "O"]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T1"))])) (.atom "output_iterator" false [.n "O", .lref (.const (.n "T2"))])),
      constexpr := true,
      ret := .a "replace_copy_result" [.n "I", .n "O"],
      name := "replace_copy",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.lref (.const (.n "T1"))) "old_value",
        .p (.lref (.const (.n "T2"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2192–2200 (namespace `std::ranges`; specified in [alg.replace]):
```
template<input_range R, class O, class Proj = identity,
         class T1 = projected_value_t<iterator_t<R>, Proj>, class T2 = iter_value_t<O>>
  requires indirectly_copyable<iterator_t<R>, O> &&
           indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T1*> &&
           output_iterator<O, const T2&>
  constexpr replace_copy_result<borrowed_iterator_t<R>, O>
    replace_copy(R&& r, O result, const T1& old_value, const T2& new_value,
                 Proj proj = {});
``` -/
def Syn.ranges.replace_copy_2 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2192
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .cls "O",
        .clsD "Proj" (.n "identity"),
        .clsD "T1" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"]),
        .clsD "T2" (.a "iter_value_t" [.n "O"])],
      requiresClause := some (.and (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T1"))])) (.atom "output_iterator" false [.n "O", .lref (.const (.n "T2"))])),
      constexpr := true,
      ret := .a "replace_copy_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "replace_copy",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.n "O") "result",
        .p (.lref (.const (.n "T1"))) "old_value",
        .p (.lref (.const (.n "T2"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2202–2211 (namespace `std::ranges`; specified in [alg.replace]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS,
         class Proj = identity,
         class T1 = projected_value_t<I, Proj>, class T2 = iter_value_t<O>>
  requires indirectly_copyable<I, O> &&
           indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T1*> &&
           indirectly_writable<O, const T2&>
  replace_copy_result<I, O>
    replace_copy(Ep&& exec, I first, S last, O result, OutS result_last, const T1& old_value,
                 const T2& new_value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.replace_copy_3 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2202
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS",
        .clsD "Proj" (.n "identity"),
        .clsD "T1" (.a "projected_value_t" [.n "I", .n "Proj"]),
        .clsD "T2" (.a "iter_value_t" [.n "O"])],
      requiresClause := some (.and (.and (.atom "indirectly_copyable" false [.n "I", .n "O"]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T1"))])) (.atom "indirectly_writable" false [.n "O", .lref (.const (.n "T2"))])),
      ret := .a "replace_copy_result" [.n "I", .n "O"],
      name := "replace_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .p (.lref (.const (.n "T1"))) "old_value",
        .p (.lref (.const (.n "T2"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2212–2221 (namespace `std::ranges`; specified in [alg.replace]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR,
         class Proj = identity, class T1 = projected_value_t<iterator_t<R>, Proj>,
         class T2 = range_value_t<OutR>>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>> &&
           indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T1*> &&
           indirectly_writable<iterator_t<OutR>, const T2&>
  replace_copy_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    replace_copy(Ep&& exec, R&& r, OutR&& result_r, const T1& old_value, const T2& new_value,
                 Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.replace_copy_4 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2212
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Proj" (.n "identity"),
        .clsD "T1" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"]),
        .clsD "T2" (.a "range_value_t" [.n "OutR"])],
      requiresClause := some (.and (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T1"))])) (.atom "indirectly_writable" false [.a "iterator_t" [.n "OutR"], .lref (.const (.n "T2"))])),
      ret := .a "replace_copy_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "replace_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.rref (.n "OutR")) "result_r",
        .p (.lref (.const (.n "T1"))) "old_value",
        .p (.lref (.const (.n "T2"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2223–2224 (namespace `std::ranges`; specified in [alg.replace]):
```
template<class I, class O>
  using replace_copy_if_result = in_out_result<I, O>;
``` -/
def Syn.ranges.replace_copy_if_result : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2223
  entity := .aliasTemplate [.cls "I", .cls "O"] "replace_copy_if_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2226–2231 (namespace `std::ranges`; specified in [alg.replace]):
```
template<input_iterator I, sentinel_for<I> S, class O, class T = iter_value_t<O>,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_copyable<I, O> && output_iterator<O, const T&>
  constexpr replace_copy_if_result<I, O>
    replace_copy_if(I first, S last, O result, Pred pred, const T& new_value,
                    Proj proj = {});
``` -/
def Syn.ranges.replace_copy_if_1 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2226
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .cls "O",
        .clsD "T" (.a "iter_value_t" [.n "O"]),
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.n "I", .n "O"]) (.atom "output_iterator" false [.n "O", .lref (.const (.n "T"))])),
      constexpr := true,
      ret := .a "replace_copy_if_result" [.n "I", .n "O"],
      name := "replace_copy_if",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "Pred") "pred",
        .p (.lref (.const (.n "T"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2232–2237 (namespace `std::ranges`; specified in [alg.replace]):
```
template<input_range R, class O, class T = iter_value_t<O>, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_copyable<iterator_t<R>, O> && output_iterator<O, const T&>
  constexpr replace_copy_if_result<borrowed_iterator_t<R>, O>
    replace_copy_if(R&& r, O result, Pred pred, const T& new_value,
                    Proj proj = {});
``` -/
def Syn.ranges.replace_copy_if_2 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2232
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .cls "O",
        .clsD "T" (.a "iter_value_t" [.n "O"]),
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]) (.atom "output_iterator" false [.n "O", .lref (.const (.n "T"))])),
      constexpr := true,
      ret := .a "replace_copy_if_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "replace_copy_if",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.n "O") "result",
        .p (.n "Pred") "pred",
        .p (.lref (.const (.n "T"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2239–2245 (namespace `std::ranges`; specified in [alg.replace]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS, class T = iter_value_t<O>,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_copyable<I, O> && indirectly_writable<O, const T&>
  replace_copy_if_result<I, O>
    replace_copy_if(Ep&& exec, I first, S last, O result, OutS result_last,
                    Pred pred, const T& new_value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.replace_copy_if_3 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2239
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS",
        .clsD "T" (.a "iter_value_t" [.n "O"]),
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.n "I", .n "O"]) (.atom "indirectly_writable" false [.n "O", .lref (.const (.n "T"))])),
      ret := .a "replace_copy_if_result" [.n "I", .n "O"],
      name := "replace_copy_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .p (.n "Pred") "pred",
        .p (.lref (.const (.n "T"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2246–2253 (namespace `std::ranges`; specified in [alg.replace]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR,
         class T = range_value_t<OutR>, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>> &&
           indirectly_writable<iterator_t<OutR>, const T&>
  replace_copy_if_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    replace_copy_if(Ep&& exec, R&& r, OutR&& result_r, Pred pred, const T& new_value,
                    Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.replace_copy_if_4 : Decl where
  ns := .ranges
  sec := "alg.replace"
  line := 2246
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "T" (.a "range_value_t" [.n "OutR"]),
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]) (.atom "indirectly_writable" false [.a "iterator_t" [.n "OutR"], .lref (.const (.n "T"))])),
      ret := .a "replace_copy_if_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "replace_copy_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.rref (.n "OutR")) "result_r",
        .p (.n "Pred") "pred",
        .p (.lref (.const (.n "T"))) "new_value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2257–2258 (namespace `std`; specified in [alg.fill]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type>
  constexpr void fill(ForwardIterator first, ForwardIterator last, const T& value);
``` -/
def Syn.std.fill_1 : Decl where
  ns := .std
  sec := "alg.fill"
  line := 2257
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      constexpr := true,
      ret := .void,
      name := "fill",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2259–2262 (namespace `std`; specified in [alg.fill]):
```
template<class ExecutionPolicy, class ForwardIterator,
         class T = iterator_traits<ForwardIterator>::value_type>
  void fill(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
            ForwardIterator first, ForwardIterator last, const T& value);
``` -/
def Syn.std.fill_2 : Decl where
  ns := .std
  sec := "alg.fill"
  line := 2259
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      ret := .void,
      name := "fill",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2263–2265 (namespace `std`; specified in [alg.fill]):
```
template<class OutputIterator, class Size,
         class T = iterator_traits<OutputIterator>::value_type>
  constexpr OutputIterator fill_n(OutputIterator first, Size n, const T& value);
``` -/
def Syn.std.fill_n_1 : Decl where
  ns := .std
  sec := "alg.fill"
  line := 2263
  entity := .function {
      tparams := [
        .cls "OutputIterator",
        .cls "Size",
        .clsD "T" (.member (.a "iterator_traits" [.n "OutputIterator"]) "value_type")],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "fill_n",
      params := [
        .p (.n "OutputIterator") "first",
        .p (.n "Size") "n",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2266–2269 (namespace `std`; specified in [alg.fill]):
```
template<class ExecutionPolicy, class ForwardIterator,
         class Size, class T = iterator_traits<ForwardIterator>::value_type>
  ForwardIterator fill_n(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                         ForwardIterator first, Size n, const T& value);
``` -/
def Syn.std.fill_n_2 : Decl where
  ns := .std
  sec := "alg.fill"
  line := 2266
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .cls "Size",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      ret := .n "ForwardIterator",
      name := "fill_n",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "Size") "n",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2272–2274 (namespace `std::ranges`; specified in [alg.fill]):
```
template<class O, sentinel_for<O> S, class T = iter_value_t<O>>
  requires output_iterator<O, const T&>
  constexpr O fill(O first, S last, const T& value);
``` -/
def Syn.ranges.fill_1 : Decl where
  ns := .ranges
  sec := "alg.fill"
  line := 2272
  entity := .function {
      tparams := [.cls "O", .con "sentinel_for" [.n "O"] "S", .clsD "T" (.a "iter_value_t" [.n "O"])],
      requiresClause := some (.atom "output_iterator" false [.n "O", .lref (.const (.n "T"))]),
      constexpr := true,
      ret := .n "O",
      name := "fill",
      params := [.p (.n "O") "first", .p (.n "S") "last", .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn]: the declarations of part 6 of the synopsis, in the order
the draft lists them. -/
def Syn.part6 : List Decl := [
  Syn.ranges.transform_2,
  Syn.ranges.transform_3,
  Syn.ranges.transform_4,
  Syn.ranges.binary_transform_result,
  Syn.ranges.transform_5,
  Syn.ranges.transform_6,
  Syn.ranges.transform_7,
  Syn.ranges.transform_8,
  Syn.std.replace_1,
  Syn.std.replace_2,
  Syn.std.replace_if_1,
  Syn.std.replace_if_2,
  Syn.ranges.replace_1,
  Syn.ranges.replace_2,
  Syn.ranges.replace_3,
  Syn.ranges.replace_4,
  Syn.ranges.replace_if_1,
  Syn.ranges.replace_if_2,
  Syn.ranges.replace_if_3,
  Syn.ranges.replace_if_4,
  Syn.std.replace_copy_1,
  Syn.std.replace_copy_2,
  Syn.std.replace_copy_if_1,
  Syn.std.replace_copy_if_2,
  Syn.ranges.replace_copy_result,
  Syn.ranges.replace_copy_1,
  Syn.ranges.replace_copy_2,
  Syn.ranges.replace_copy_3,
  Syn.ranges.replace_copy_4,
  Syn.ranges.replace_copy_if_result,
  Syn.ranges.replace_copy_if_1,
  Syn.ranges.replace_copy_if_2,
  Syn.ranges.replace_copy_if_3,
  Syn.ranges.replace_copy_if_4,
  Syn.std.fill_1,
  Syn.std.fill_2,
  Syn.std.fill_n_1,
  Syn.std.fill_n_2,
  Syn.ranges.fill_1]

end CppStd.Algorithms.Part02
