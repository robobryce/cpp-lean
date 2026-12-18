import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 12 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 3512–3518 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         weakly_incrementable O, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  constexpr set_union_result<I1, I2, O>
    set_union(I1 first1, S1 last1, I2 first2, S2 last2, O result, Comp comp = {},
              Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.set_union_1 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3512
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .con "weakly_incrementable" [] "O",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.n "I1", .n "I2", .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "set_union_result" [.n "I1", .n "I2", .n "O"],
      name := "set_union",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3519–3524 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_range R1, input_range R2, weakly_incrementable O,
         class Comp = ranges::less, class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, O, Comp, Proj1, Proj2>
  constexpr set_union_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>, O>
    set_union(R1&& r1, R2&& r2, O result, Comp comp = {},
              Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.set_union_2 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3519
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .con "weakly_incrementable" [] "O",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "set_union_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .n "O"],
      name := "set_union",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3526–3534 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         random_access_iterator O, sized_sentinel_for<O> OutS, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  set_union_result<I1, I2, O>
    set_union(Ep&& exec, I1 first1, S1 last1,
              I2 first2, S2 last2, O result, OutS result_last,
              Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.set_union_3 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3526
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
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.n "I1", .n "I2", .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      ret := .a "set_union_result" [.n "I1", .n "I2", .n "O"],
      name := "set_union",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3535–3542 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         sized-random-access-range OutR, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, iterator_t<OutR>, Comp, Proj1, Proj2>
  set_union_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>,
                   borrowed_iterator_t<OutR>>
    set_union(Ep&& exec, R1&& r1, R2&& r2, OutR&& result_r, Comp comp = {},
              Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.set_union_4 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3535
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .a "iterator_t" [.n "OutR"], .n "Comp", .n "Proj1", .n "Proj2"]),
      ret := .a "set_union_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "set_union",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.rref (.n "OutR")) "result_r",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3545–3549 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator>
  constexpr OutputIterator
    set_intersection(InputIterator1 first1, InputIterator1 last1,
                     InputIterator2 first2, InputIterator2 last2,
                     OutputIterator result);
``` -/
def Syn.std.set_intersection_1 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3545
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "set_intersection",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 3550–3554 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator, class Compare>
  constexpr OutputIterator
    set_intersection(InputIterator1 first1, InputIterator1 last1,
                     InputIterator2 first2, InputIterator2 last2,
                     OutputIterator result, Compare comp);
``` -/
def Syn.std.set_intersection_2 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3550
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "set_intersection",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3555–3561 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator>
  ForwardIterator
    set_intersection(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                     ForwardIterator1 first1, ForwardIterator1 last1,
                     ForwardIterator2 first2, ForwardIterator2 last2,
                     ForwardIterator result);
``` -/
def Syn.std.set_intersection_3 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3555
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "set_intersection",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result"] }

/-- [algorithm.syn], lines 3562–3568 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator, class Compare>
  ForwardIterator
    set_intersection(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                     ForwardIterator1 first1, ForwardIterator1 last1,
                     ForwardIterator2 first2, ForwardIterator2 last2,
                     ForwardIterator result, Compare comp);
``` -/
def Syn.std.set_intersection_4 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3562
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator",
        .cls "Compare"],
      ret := .n "ForwardIterator",
      name := "set_intersection",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3571–3572 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<class I1, class I2, class O>
  using set_intersection_result = in_in_out_result<I1, I2, O>;
``` -/
def Syn.ranges.set_intersection_result : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3571
  entity := .aliasTemplate [.cls "I1", .cls "I2", .cls "O"] "set_intersection_result" (.a "in_in_out_result" [.n "I1", .n "I2", .n "O"])

/-- [algorithm.syn], lines 3574–3580 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         weakly_incrementable O, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  constexpr set_intersection_result<I1, I2, O>
    set_intersection(I1 first1, S1 last1, I2 first2, S2 last2, O result,
                     Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.set_intersection_1 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3574
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .con "weakly_incrementable" [] "O",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.n "I1", .n "I2", .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "set_intersection_result" [.n "I1", .n "I2", .n "O"],
      name := "set_intersection",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3581–3586 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_range R1, input_range R2, weakly_incrementable O,
         class Comp = ranges::less, class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, O, Comp, Proj1, Proj2>
  constexpr set_intersection_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>, O>
    set_intersection(R1&& r1, R2&& r2, O result,
                     Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.set_intersection_2 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3581
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .con "weakly_incrementable" [] "O",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "set_intersection_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .n "O"],
      name := "set_intersection",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3588–3596 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         random_access_iterator O, sized_sentinel_for<O> OutS, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  set_intersection_result<I1, I2, O>
    set_intersection(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
                     O result, OutS result_last, Comp comp = {}, Proj1 proj1 = {},
                     Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.set_intersection_3 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3588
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
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.n "I1", .n "I2", .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      ret := .a "set_intersection_result" [.n "I1", .n "I2", .n "O"],
      name := "set_intersection",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3597–3604 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         sized-random-access-range OutR, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, iterator_t<OutR>, Comp, Proj1, Proj2>
  set_intersection_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>,
                          borrowed_iterator_t<OutR>>
    set_intersection(Ep&& exec, R1&& r1, R2&& r2, OutR&& result_r, Comp comp = {},
                     Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.set_intersection_4 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3597
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .a "iterator_t" [.n "OutR"], .n "Comp", .n "Proj1", .n "Proj2"]),
      ret := .a "set_intersection_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "set_intersection",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.rref (.n "OutR")) "result_r",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3607–3611 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator>
  constexpr OutputIterator
    set_difference(InputIterator1 first1, InputIterator1 last1,
                   InputIterator2 first2, InputIterator2 last2,
                   OutputIterator result);
``` -/
def Syn.std.set_difference_1 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3607
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "set_difference",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 3612–3616 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator, class Compare>
  constexpr OutputIterator
    set_difference(InputIterator1 first1, InputIterator1 last1,
                   InputIterator2 first2, InputIterator2 last2,
                   OutputIterator result, Compare comp);
``` -/
def Syn.std.set_difference_2 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3612
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "set_difference",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3617–3623 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator>
  ForwardIterator
    set_difference(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                   ForwardIterator1 first1, ForwardIterator1 last1,
                   ForwardIterator2 first2, ForwardIterator2 last2,
                   ForwardIterator result);
``` -/
def Syn.std.set_difference_3 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3617
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "set_difference",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result"] }

/-- [algorithm.syn], lines 3624–3630 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator, class Compare>
  ForwardIterator
    set_difference(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                   ForwardIterator1 first1, ForwardIterator1 last1,
                   ForwardIterator2 first2, ForwardIterator2 last2,
                   ForwardIterator result, Compare comp);
``` -/
def Syn.std.set_difference_4 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3624
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator",
        .cls "Compare"],
      ret := .n "ForwardIterator",
      name := "set_difference",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3633–3634 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<class I, class O>
  using set_difference_result = in_out_result<I, O>;
``` -/
def Syn.ranges.set_difference_result : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3633
  entity := .aliasTemplate [.cls "I", .cls "O"] "set_difference_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 3635–3636 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<class I1, class I2, class O>
  using set_difference_truncated_result = in_in_out_result<I1, I2, O>;
``` -/
def Syn.ranges.set_difference_truncated_result : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3635
  entity := .aliasTemplate [.cls "I1", .cls "I2", .cls "O"] "set_difference_truncated_result" (.a "in_in_out_result" [.n "I1", .n "I2", .n "O"])

/-- [algorithm.syn], lines 3638–3644 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         weakly_incrementable O, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  constexpr set_difference_result<I1, O>
    set_difference(I1 first1, S1 last1, I2 first2, S2 last2, O result,
                   Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.set_difference_1 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3638
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .con "weakly_incrementable" [] "O",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.n "I1", .n "I2", .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "set_difference_result" [.n "I1", .n "O"],
      name := "set_difference",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3645–3650 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_range R1, input_range R2, weakly_incrementable O,
         class Comp = ranges::less, class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, O, Comp, Proj1, Proj2>
  constexpr set_difference_result<borrowed_iterator_t<R1>, O>
    set_difference(R1&& r1, R2&& r2, O result,
                   Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.set_difference_2 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3645
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .con "weakly_incrementable" [] "O",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "set_difference_result" [.a "borrowed_iterator_t" [.n "R1"], .n "O"],
      name := "set_difference",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3652–3660 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         random_access_iterator O, sized_sentinel_for<O> OutS, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  set_difference_truncated_result<I1, I2, O>
    set_difference(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
                   O result, OutS result_last, Comp comp = {}, Proj1 proj1 = {},
                   Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.set_difference_3 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3652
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
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.n "I1", .n "I2", .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      ret := .a "set_difference_truncated_result" [.n "I1", .n "I2", .n "O"],
      name := "set_difference",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3661–3668 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         sized-random-access-range OutR, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, iterator_t<OutR>, Comp, Proj1, Proj2>
  set_difference_truncated_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>,
                                  borrowed_iterator_t<OutR>>
    set_difference(Ep&& exec, R1&& r1, R2&& r2, OutR&& result_r, Comp comp = {},
                   Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.set_difference_4 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3661
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .a "iterator_t" [.n "OutR"], .n "Comp", .n "Proj1", .n "Proj2"]),
      ret := .a "set_difference_truncated_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "set_difference",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.rref (.n "OutR")) "result_r",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3671–3675 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator>
  constexpr OutputIterator
    set_symmetric_difference(InputIterator1 first1, InputIterator1 last1,
                             InputIterator2 first2, InputIterator2 last2,
                             OutputIterator result);
``` -/
def Syn.std.set_symmetric_difference_1 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3671
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "set_symmetric_difference",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 3676–3680 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator, class Compare>
  constexpr OutputIterator
    set_symmetric_difference(InputIterator1 first1, InputIterator1 last1,
                             InputIterator2 first2, InputIterator2 last2,
                             OutputIterator result, Compare comp);
``` -/
def Syn.std.set_symmetric_difference_2 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3676
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "set_symmetric_difference",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3681–3687 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator>
  ForwardIterator
    set_symmetric_difference(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                             ForwardIterator1 first1, ForwardIterator1 last1,
                             ForwardIterator2 first2, ForwardIterator2 last2,
                             ForwardIterator result);
``` -/
def Syn.std.set_symmetric_difference_3 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3681
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "set_symmetric_difference",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result"] }

/-- [algorithm.syn], lines 3688–3694 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator, class Compare>
  ForwardIterator
    set_symmetric_difference(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                             ForwardIterator1 first1, ForwardIterator1 last1,
                             ForwardIterator2 first2, ForwardIterator2 last2,
                             ForwardIterator result, Compare comp);
``` -/
def Syn.std.set_symmetric_difference_4 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3688
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator",
        .cls "Compare"],
      ret := .n "ForwardIterator",
      name := "set_symmetric_difference",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3697–3698 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<class I1, class I2, class O>
  using set_symmetric_difference_result = in_in_out_result<I1, I2, O>;
``` -/
def Syn.ranges.set_symmetric_difference_result : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3697
  entity := .aliasTemplate [.cls "I1", .cls "I2", .cls "O"] "set_symmetric_difference_result" (.a "in_in_out_result" [.n "I1", .n "I2", .n "O"])

/-- [algorithm.syn], lines 3700–3707 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         weakly_incrementable O, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  constexpr set_symmetric_difference_result<I1, I2, O>
    set_symmetric_difference(I1 first1, S1 last1, I2 first2, S2 last2, O result,
                             Comp comp = {}, Proj1 proj1 = {},
                             Proj2 proj2 = {});
``` -/
def Syn.ranges.set_symmetric_difference_1 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3700
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .con "weakly_incrementable" [] "O",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.n "I1", .n "I2", .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "set_symmetric_difference_result" [.n "I1", .n "I2", .n "O"],
      name := "set_symmetric_difference",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3708–3714 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_range R1, input_range R2, weakly_incrementable O,
         class Comp = ranges::less, class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, O, Comp, Proj1, Proj2>
  constexpr set_symmetric_difference_result<borrowed_iterator_t<R1>,
                                            borrowed_iterator_t<R2>, O>
    set_symmetric_difference(R1&& r1, R2&& r2, O result, Comp comp = {},
                             Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.set_symmetric_difference_2 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3708
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .con "weakly_incrementable" [] "O",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "set_symmetric_difference_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .n "O"],
      name := "set_symmetric_difference",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3716–3724 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         random_access_iterator O, sized_sentinel_for<O> OutS, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  set_symmetric_difference_result<I1, I2, O>
    set_symmetric_difference(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
                             O result, OutS result_last, Comp comp = {},
                             Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.set_symmetric_difference_3 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3716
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
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.n "I1", .n "I2", .n "O", .n "Comp", .n "Proj1", .n "Proj2"]),
      ret := .a "set_symmetric_difference_result" [.n "I1", .n "I2", .n "O"],
      name := "set_symmetric_difference",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3725–3732 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         sized-random-access-range OutR, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, iterator_t<OutR>, Comp, Proj1, Proj2>
  set_symmetric_difference_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>,
                                  borrowed_iterator_t<OutR>>
    set_symmetric_difference(Ep&& exec, R1&& r1, R2&& r2, OutR&& result_r, Comp comp = {},
                             Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.set_symmetric_difference_4 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3725
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "mergeable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .a "iterator_t" [.n "OutR"], .n "Comp", .n "Proj1", .n "Proj2"]),
      ret := .a "set_symmetric_difference_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "set_symmetric_difference",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.rref (.n "OutR")) "result_r",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3736–3737 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator>
  constexpr void push_heap(RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.push_heap_1 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3736
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .void,
      name := "push_heap",
      params := [.p (.n "RandomAccessIterator") "first", .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3738–3740 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator, class Compare>
  constexpr void push_heap(RandomAccessIterator first, RandomAccessIterator last,
                           Compare comp);
``` -/
def Syn.std.push_heap_2 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3738
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "push_heap",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3743–3747 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I
    push_heap(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.push_heap_1 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3743
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "push_heap",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3748–3751 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    push_heap(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.push_heap_2 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3748
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "push_heap",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3754–3755 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator>
  constexpr void pop_heap(RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.pop_heap_1 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3754
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .void,
      name := "pop_heap",
      params := [.p (.n "RandomAccessIterator") "first", .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3756–3758 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator, class Compare>
  constexpr void pop_heap(RandomAccessIterator first, RandomAccessIterator last,
                          Compare comp);
``` -/
def Syn.std.pop_heap_2 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3756
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "pop_heap",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3761–3765 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I
    pop_heap(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.pop_heap_1 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3761
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "pop_heap",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn]: the declarations of part 12 of the synopsis, in the order
the draft lists them. -/
def Syn.part12 : List Decl := [
  Syn.ranges.set_union_1,
  Syn.ranges.set_union_2,
  Syn.ranges.set_union_3,
  Syn.ranges.set_union_4,
  Syn.std.set_intersection_1,
  Syn.std.set_intersection_2,
  Syn.std.set_intersection_3,
  Syn.std.set_intersection_4,
  Syn.ranges.set_intersection_result,
  Syn.ranges.set_intersection_1,
  Syn.ranges.set_intersection_2,
  Syn.ranges.set_intersection_3,
  Syn.ranges.set_intersection_4,
  Syn.std.set_difference_1,
  Syn.std.set_difference_2,
  Syn.std.set_difference_3,
  Syn.std.set_difference_4,
  Syn.ranges.set_difference_result,
  Syn.ranges.set_difference_truncated_result,
  Syn.ranges.set_difference_1,
  Syn.ranges.set_difference_2,
  Syn.ranges.set_difference_3,
  Syn.ranges.set_difference_4,
  Syn.std.set_symmetric_difference_1,
  Syn.std.set_symmetric_difference_2,
  Syn.std.set_symmetric_difference_3,
  Syn.std.set_symmetric_difference_4,
  Syn.ranges.set_symmetric_difference_result,
  Syn.ranges.set_symmetric_difference_1,
  Syn.ranges.set_symmetric_difference_2,
  Syn.ranges.set_symmetric_difference_3,
  Syn.ranges.set_symmetric_difference_4,
  Syn.std.push_heap_1,
  Syn.std.push_heap_2,
  Syn.ranges.push_heap_1,
  Syn.ranges.push_heap_2,
  Syn.std.pop_heap_1,
  Syn.std.pop_heap_2,
  Syn.ranges.pop_heap_1]

end CppStd.Algorithms.Part02
