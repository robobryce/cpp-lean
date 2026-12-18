import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 8 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 2509–2512 (namespace `std`; specified in [alg.unique]):
```
template<class InputIterator, class OutputIterator>
  constexpr OutputIterator
    unique_copy(InputIterator first, InputIterator last,
                OutputIterator result);
``` -/
def Syn.std.unique_copy_1 : Decl where
  ns := .std
  sec := "alg.unique"
  line := 2509
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "unique_copy",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 2513–2516 (namespace `std`; specified in [alg.unique]):
```
template<class InputIterator, class OutputIterator, class BinaryPredicate>
  constexpr OutputIterator
    unique_copy(InputIterator first, InputIterator last,
                OutputIterator result, BinaryPredicate pred);
``` -/
def Syn.std.unique_copy_2 : Decl where
  ns := .std
  sec := "alg.unique"
  line := 2513
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "unique_copy",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 2517–2521 (namespace `std`; specified in [alg.unique]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  ForwardIterator2
    unique_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator1 first, ForwardIterator1 last,
                ForwardIterator2 result);
``` -/
def Syn.std.unique_copy_3 : Decl where
  ns := .std
  sec := "alg.unique"
  line := 2517
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator2",
      name := "unique_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result"] }

/-- [algorithm.syn], lines 2522–2527 (namespace `std`; specified in [alg.unique]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class BinaryPredicate>
  ForwardIterator2
    unique_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator1 first, ForwardIterator1 last,
                ForwardIterator2 result, BinaryPredicate pred);
``` -/
def Syn.std.unique_copy_4 : Decl where
  ns := .std
  sec := "alg.unique"
  line := 2522
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "BinaryPredicate"],
      ret := .n "ForwardIterator2",
      name := "unique_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 2530–2531 (namespace `std::ranges`; specified in [alg.unique]):
```
template<class I, class O>
  using unique_copy_result = in_out_result<I, O>;
``` -/
def Syn.ranges.unique_copy_result : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2530
  entity := .aliasTemplate [.cls "I", .cls "O"] "unique_copy_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2533–2540 (namespace `std::ranges`; specified in [alg.unique]):
```
template<input_iterator I, sentinel_for<I> S, weakly_incrementable O, class Proj = identity,
         indirect_equivalence_relation<projected<I, Proj>> C = ranges::equal_to>
  requires indirectly_copyable<I, O> &&
           (forward_iterator<I> ||
            (input_iterator<O> && same_as<iter_value_t<I>, iter_value_t<O>>) ||
            indirectly_copyable_storable<I, O>)
  constexpr unique_copy_result<I, O>
    unique_copy(I first, S last, O result, C comp = {}, Proj proj = {});
``` -/
def Syn.ranges.unique_copy_1 : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2533
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.n "I", .n "Proj"]] "C" (.named ["ranges"] "equal_to" [])],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.n "I", .n "O"]) (.or (.or (.atom "forward_iterator" false [.n "I"]) (.and (.atom "input_iterator" false [.n "O"]) (.atom "same_as" false [.a "iter_value_t" [.n "I"], .a "iter_value_t" [.n "O"]]))) (.atom "indirectly_copyable_storable" false [.n "I", .n "O"]))),
      constexpr := true,
      ret := .a "unique_copy_result" [.n "I", .n "O"],
      name := "unique_copy",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .d (.n "C") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2541–2548 (namespace `std::ranges`; specified in [alg.unique]):
```
template<input_range R, weakly_incrementable O, class Proj = identity,
         indirect_equivalence_relation<projected<iterator_t<R>, Proj>> C = ranges::equal_to>
  requires indirectly_copyable<iterator_t<R>, O> &&
           (forward_iterator<iterator_t<R>> ||
            (input_iterator<O> && same_as<range_value_t<R>, iter_value_t<O>>) ||
            indirectly_copyable_storable<iterator_t<R>, O>)
  constexpr unique_copy_result<borrowed_iterator_t<R>, O>
    unique_copy(R&& r, O result, C comp = {}, Proj proj = {});
``` -/
def Syn.ranges.unique_copy_2 : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2541
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .con "weakly_incrementable" [] "O",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "C" (.named ["ranges"] "equal_to" [])],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]) (.or (.or (.atom "forward_iterator" false [.a "iterator_t" [.n "R"]]) (.and (.atom "input_iterator" false [.n "O"]) (.atom "same_as" false [.a "range_value_t" [.n "R"], .a "iter_value_t" [.n "O"]]))) (.atom "indirectly_copyable_storable" false [.a "iterator_t" [.n "R"], .n "O"]))),
      constexpr := true,
      ret := .a "unique_copy_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "unique_copy",
      params := [.p (.rref (.n "R")) "r", .p (.n "O") "result", .d (.n "C") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2550–2556 (namespace `std::ranges`; specified in [alg.unique]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS, class Proj = identity,
         indirect_equivalence_relation<projected<I, Proj>> C = ranges::equal_to>
  requires indirectly_copyable<I, O>
  unique_copy_result<I, O>
    unique_copy(Ep&& exec, I first, S last, O result, OutS result_last, C comp = {},
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.unique_copy_3 : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2550
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.n "I", .n "Proj"]] "C" (.named ["ranges"] "equal_to" [])],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      ret := .a "unique_copy_result" [.n "I", .n "O"],
      name := "unique_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .d (.n "C") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2557–2563 (namespace `std::ranges`; specified in [alg.unique]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR,
         class Proj = identity,
         indirect_equivalence_relation<projected<iterator_t<R>, Proj>> C = ranges::equal_to>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>>
  unique_copy_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    unique_copy(Ep&& exec, R&& r, OutR&& result_r, C comp = {},
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.unique_copy_4 : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2557
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "C" (.named ["ranges"] "equal_to" [])],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]),
      ret := .a "unique_copy_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "unique_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.rref (.n "OutR")) "result_r",
        .d (.n "C") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2567–2568 (namespace `std`; specified in [alg.reverse]):
```
template<class BidirectionalIterator>
  constexpr void reverse(BidirectionalIterator first, BidirectionalIterator last);
``` -/
def Syn.std.reverse_1 : Decl where
  ns := .std
  sec := "alg.reverse"
  line := 2567
  entity := .function {
      tparams := [.cls "BidirectionalIterator"],
      constexpr := true,
      ret := .void,
      name := "reverse",
      params := [.p (.n "BidirectionalIterator") "first", .p (.n "BidirectionalIterator") "last"] }

/-- [algorithm.syn], lines 2569–2571 (namespace `std`; specified in [alg.reverse]):
```
template<class ExecutionPolicy, class BidirectionalIterator>
  void reverse(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
               BidirectionalIterator first, BidirectionalIterator last);
``` -/
def Syn.std.reverse_2 : Decl where
  ns := .std
  sec := "alg.reverse"
  line := 2569
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "BidirectionalIterator"],
      ret := .void,
      name := "reverse",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "last"] }

/-- [algorithm.syn], lines 2574–2576 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<bidirectional_iterator I, sentinel_for<I> S>
  requires permutable<I>
  constexpr I reverse(I first, S last);
``` -/
def Syn.ranges.reverse_1 : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2574
  entity := .function {
      tparams := [.con "bidirectional_iterator" [] "I", .con "sentinel_for" [.n "I"] "S"],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      constexpr := true,
      ret := .n "I",
      name := "reverse",
      params := [.p (.n "I") "first", .p (.n "S") "last"] }

/-- [algorithm.syn], lines 2577–2579 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<bidirectional_range R>
  requires permutable<iterator_t<R>>
  constexpr borrowed_iterator_t<R> reverse(R&& r);
``` -/
def Syn.ranges.reverse_2 : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2577
  entity := .function {
      tparams := [.con "bidirectional_range" [] "R"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "reverse",
      params := [.p (.rref (.n "R")) "r"] }

/-- [algorithm.syn], lines 2581–2583 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S>
  requires permutable<I>
  I reverse(Ep&& exec, I first, S last);  // freestanding-deleted
``` -/
def Syn.ranges.reverse_3 : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2581
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S"],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      ret := .n "I",
      name := "reverse",
      params := [.p (.rref (.n "Ep")) "exec", .p (.n "I") "first", .p (.n "S") "last"] }

/-- [algorithm.syn], lines 2584–2586 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<execution-policy Ep, sized-random-access-range R>
  requires permutable<iterator_t<R>>
  borrowed_iterator_t<R> reverse(Ep&& exec, R&& r);  // freestanding-deleted
``` -/
def Syn.ranges.reverse_4 : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2584
  comment := .freestandingDeleted
  entity := .function {
      tparams := [.xcon "execution-policy" [] "Ep", .xcon "sized-random-access-range" [] "R"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "reverse",
      params := [.p (.rref (.n "Ep")) "exec", .p (.rref (.n "R")) "r"] }

/-- [algorithm.syn], lines 2589–2592 (namespace `std`; specified in [alg.reverse]):
```
template<class BidirectionalIterator, class OutputIterator>
  constexpr OutputIterator
    reverse_copy(BidirectionalIterator first, BidirectionalIterator last,
                 OutputIterator result);
``` -/
def Syn.std.reverse_copy_1 : Decl where
  ns := .std
  sec := "alg.reverse"
  line := 2589
  entity := .function {
      tparams := [.cls "BidirectionalIterator", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "reverse_copy",
      params := [
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "last",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 2593–2597 (namespace `std`; specified in [alg.reverse]):
```
template<class ExecutionPolicy, class BidirectionalIterator, class ForwardIterator>
  ForwardIterator
    reverse_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                 BidirectionalIterator first, BidirectionalIterator last,
                 ForwardIterator result);
``` -/
def Syn.std.reverse_copy_2 : Decl where
  ns := .std
  sec := "alg.reverse"
  line := 2593
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "BidirectionalIterator", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "reverse_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "last",
        .p (.n "ForwardIterator") "result"] }

/-- [algorithm.syn], lines 2600–2601 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<class I, class O>
  using reverse_copy_result = in_out_result<I, O>;
``` -/
def Syn.ranges.reverse_copy_result : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2600
  entity := .aliasTemplate [.cls "I", .cls "O"] "reverse_copy_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2602–2603 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<class I, class O>
  using reverse_copy_truncated_result = in_in_out_result<I, I, O>;
``` -/
def Syn.ranges.reverse_copy_truncated_result : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2602
  entity := .aliasTemplate [.cls "I", .cls "O"] "reverse_copy_truncated_result" (.a "in_in_out_result" [.n "I", .n "I", .n "O"])

/-- [algorithm.syn], lines 2605–2608 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<bidirectional_iterator I, sentinel_for<I> S, weakly_incrementable O>
  requires indirectly_copyable<I, O>
  constexpr reverse_copy_result<I, O>
    reverse_copy(I first, S last, O result);
``` -/
def Syn.ranges.reverse_copy_1 : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2605
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      constexpr := true,
      ret := .a "reverse_copy_result" [.n "I", .n "O"],
      name := "reverse_copy",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 2609–2612 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<bidirectional_range R, weakly_incrementable O>
  requires indirectly_copyable<iterator_t<R>, O>
  constexpr reverse_copy_result<borrowed_iterator_t<R>, O>
    reverse_copy(R&& r, O result);
``` -/
def Syn.ranges.reverse_copy_2 : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2609
  entity := .function {
      tparams := [.con "bidirectional_range" [] "R", .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]),
      constexpr := true,
      ret := .a "reverse_copy_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "reverse_copy",
      params := [.p (.rref (.n "R")) "r", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 2614–2619 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS>
  requires indirectly_copyable<I, O>
  reverse_copy_truncated_result<I, O>
    reverse_copy(Ep&& exec, I first, S last, O result,
                 OutS result_last);  // freestanding-deleted
``` -/
def Syn.ranges.reverse_copy_3 : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2614
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      ret := .a "reverse_copy_truncated_result" [.n "I", .n "O"],
      name := "reverse_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last"] }

/-- [algorithm.syn], lines 2620–2623 (namespace `std::ranges`; specified in [alg.reverse]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>>
  reverse_copy_truncated_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    reverse_copy(Ep&& exec, R&& r, OutR&& result_r);  // freestanding-deleted
``` -/
def Syn.ranges.reverse_copy_4 : Decl where
  ns := .ranges
  sec := "alg.reverse"
  line := 2620
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]),
      ret := .a "reverse_copy_truncated_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "reverse_copy",
      params := [.p (.rref (.n "Ep")) "exec", .p (.rref (.n "R")) "r", .p (.rref (.n "OutR")) "result_r"] }

/-- [algorithm.syn], lines 2627–2630 (namespace `std`; specified in [alg.rotate]):
```
template<class ForwardIterator>
  constexpr ForwardIterator rotate(ForwardIterator first,
                                   ForwardIterator middle,
                                   ForwardIterator last);
``` -/
def Syn.std.rotate_1 : Decl where
  ns := .std
  sec := "alg.rotate"
  line := 2627
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "rotate",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "middle",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 2631–2635 (namespace `std`; specified in [alg.rotate]):
```
template<class ExecutionPolicy, class ForwardIterator>
  ForwardIterator rotate(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                         ForwardIterator first,
                         ForwardIterator middle,
                         ForwardIterator last);
``` -/
def Syn.std.rotate_2 : Decl where
  ns := .std
  sec := "alg.rotate"
  line := 2631
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "rotate",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "middle",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 2638–2639 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<permutable I, sentinel_for<I> S>
  constexpr subrange<I> rotate(I first, I middle, S last);
``` -/
def Syn.ranges.rotate_1 : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2638
  entity := .function {
      tparams := [.con "permutable" [] "I", .con "sentinel_for" [.n "I"] "S"],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "rotate",
      params := [.p (.n "I") "first", .p (.n "I") "middle", .p (.n "S") "last"] }

/-- [algorithm.syn], lines 2640–2642 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<forward_range R>
  requires permutable<iterator_t<R>>
  constexpr borrowed_subrange_t<R> rotate(R&& r, iterator_t<R> middle);
``` -/
def Syn.ranges.rotate_2 : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2640
  entity := .function {
      tparams := [.con "forward_range" [] "R"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "rotate",
      params := [.p (.rref (.n "R")) "r", .p (.a "iterator_t" [.n "R"]) "middle"] }

/-- [algorithm.syn], lines 2644–2647 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S>
  requires permutable<I>
  subrange<I>
    rotate(Ep&& exec, I first, I middle, S last);  // freestanding-deleted
``` -/
def Syn.ranges.rotate_3 : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2644
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S"],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      ret := .a "subrange" [.n "I"],
      name := "rotate",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "I") "middle",
        .p (.n "S") "last"] }

/-- [algorithm.syn], lines 2648–2651 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<execution-policy Ep, sized-random-access-range R>
  requires permutable<iterator_t<R>>
  borrowed_subrange_t<R>
    rotate(Ep&& exec, R&& r, iterator_t<R> middle);  // freestanding-deleted
``` -/
def Syn.ranges.rotate_4 : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2648
  comment := .freestandingDeleted
  entity := .function {
      tparams := [.xcon "execution-policy" [] "Ep", .xcon "sized-random-access-range" [] "R"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "rotate",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.a "iterator_t" [.n "R"]) "middle"] }

/-- [algorithm.syn], lines 2654–2657 (namespace `std`; specified in [alg.rotate]):
```
template<class ForwardIterator, class OutputIterator>
  constexpr OutputIterator
    rotate_copy(ForwardIterator first, ForwardIterator middle,
                ForwardIterator last, OutputIterator result);
``` -/
def Syn.std.rotate_copy_1 : Decl where
  ns := .std
  sec := "alg.rotate"
  line := 2654
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "rotate_copy",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "middle",
        .p (.n "ForwardIterator") "last",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 2658–2662 (namespace `std`; specified in [alg.rotate]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  ForwardIterator2
    rotate_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator1 first, ForwardIterator1 middle,
                ForwardIterator1 last, ForwardIterator2 result);
``` -/
def Syn.std.rotate_copy_2 : Decl where
  ns := .std
  sec := "alg.rotate"
  line := 2658
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator2",
      name := "rotate_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "middle",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result"] }

/-- [algorithm.syn], lines 2665–2666 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<class I, class O>
  using rotate_copy_result = in_out_result<I, O>;
``` -/
def Syn.ranges.rotate_copy_result : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2665
  entity := .aliasTemplate [.cls "I", .cls "O"] "rotate_copy_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2667–2668 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<class I, class O>
  using rotate_copy_truncated_result = in_in_out_result<I, I, O>;
``` -/
def Syn.ranges.rotate_copy_truncated_result : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2667
  entity := .aliasTemplate [.cls "I", .cls "O"] "rotate_copy_truncated_result" (.a "in_in_out_result" [.n "I", .n "I", .n "O"])

/-- [algorithm.syn], lines 2670–2673 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<forward_iterator I, sentinel_for<I> S, weakly_incrementable O>
  requires indirectly_copyable<I, O>
  constexpr rotate_copy_result<I, O>
    rotate_copy(I first, I middle, S last, O result);
``` -/
def Syn.ranges.rotate_copy_1 : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2670
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      constexpr := true,
      ret := .a "rotate_copy_result" [.n "I", .n "O"],
      name := "rotate_copy",
      params := [.p (.n "I") "first", .p (.n "I") "middle", .p (.n "S") "last", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 2674–2677 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<forward_range R, weakly_incrementable O>
  requires indirectly_copyable<iterator_t<R>, O>
  constexpr rotate_copy_result<borrowed_iterator_t<R>, O>
    rotate_copy(R&& r, iterator_t<R> middle, O result);
``` -/
def Syn.ranges.rotate_copy_2 : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2674
  entity := .function {
      tparams := [.con "forward_range" [] "R", .con "weakly_incrementable" [] "O"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]),
      constexpr := true,
      ret := .a "rotate_copy_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "rotate_copy",
      params := [.p (.rref (.n "R")) "r", .p (.a "iterator_t" [.n "R"]) "middle", .p (.n "O") "result"] }

/-- [algorithm.syn], lines 2679–2684 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS>
  requires indirectly_copyable<I, O>
  rotate_copy_truncated_result<I, O>
    rotate_copy(Ep&& exec, I first, I middle, S last, O result,  // freestanding-deleted
                OutS result_last);
``` -/
def Syn.ranges.rotate_copy_3 : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2679
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      ret := .a "rotate_copy_truncated_result" [.n "I", .n "O"],
      name := "rotate_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "I") "middle",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last"] }

/-- [algorithm.syn], lines 2685–2689 (namespace `std::ranges`; specified in [alg.rotate]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>>
  rotate_copy_truncated_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    rotate_copy(Ep&& exec, R&& r, iterator_t<R> middle,  // freestanding-deleted
                OutR&& result_r);
``` -/
def Syn.ranges.rotate_copy_4 : Decl where
  ns := .ranges
  sec := "alg.rotate"
  line := 2685
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]),
      ret := .a "rotate_copy_truncated_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "rotate_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.a "iterator_t" [.n "R"]) "middle",
        .p (.rref (.n "OutR")) "result_r"] }

/-- [algorithm.syn], lines 2693–2697 (namespace `std`; specified in [alg.random.sample]):
```
template<class PopulationIterator, class SampleIterator,
         class Distance, class UniformRandomBitGenerator>
  SampleIterator sample(PopulationIterator first, PopulationIterator last,
                        SampleIterator out, Distance n,
                        UniformRandomBitGenerator&& g);
``` -/
def Syn.std.sample_1 : Decl where
  ns := .std
  sec := "alg.random.sample"
  line := 2693
  entity := .function {
      tparams := [
        .cls "PopulationIterator",
        .cls "SampleIterator",
        .cls "Distance",
        .cls "UniformRandomBitGenerator"],
      ret := .n "SampleIterator",
      name := "sample",
      params := [
        .p (.n "PopulationIterator") "first",
        .p (.n "PopulationIterator") "last",
        .p (.n "SampleIterator") "out",
        .p (.n "Distance") "n",
        .p (.rref (.n "UniformRandomBitGenerator")) "g"] }

/-- [algorithm.syn], lines 2700–2705 (namespace `std::ranges`; specified in [alg.random.sample]):
```
template<input_iterator I, sentinel_for<I> S,
         weakly_incrementable O, class Gen>
  requires (forward_iterator<I> || random_access_iterator<O>) &&
           indirectly_copyable<I, O> &&
           uniform_random_bit_generator<remove_reference_t<Gen>>
  O sample(I first, S last, O out, iter_difference_t<I> n, Gen&& g);
``` -/
def Syn.ranges.sample_1 : Decl where
  ns := .ranges
  sec := "alg.random.sample"
  line := 2700
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O",
        .cls "Gen"],
      requiresClause := some (.and (.and (.or (.atom "forward_iterator" false [.n "I"]) (.atom "random_access_iterator" false [.n "O"])) (.atom "indirectly_copyable" false [.n "I", .n "O"])) (.atom "uniform_random_bit_generator" false [.a "remove_reference_t" [.n "Gen"]])),
      ret := .n "O",
      name := "sample",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "out",
        .p (.a "iter_difference_t" [.n "I"]) "n",
        .p (.rref (.n "Gen")) "g"] }

/-- [algorithm.syn], lines 2706–2710 (namespace `std::ranges`; specified in [alg.random.sample]):
```
template<input_range R, weakly_incrementable O, class Gen>
  requires (forward_range<R> || random_access_iterator<O>) &&
           indirectly_copyable<iterator_t<R>, O> &&
           uniform_random_bit_generator<remove_reference_t<Gen>>
  O sample(R&& r, O out, range_difference_t<R> n, Gen&& g);
``` -/
def Syn.ranges.sample_2 : Decl where
  ns := .ranges
  sec := "alg.random.sample"
  line := 2706
  entity := .function {
      tparams := [.con "input_range" [] "R", .con "weakly_incrementable" [] "O", .cls "Gen"],
      requiresClause := some (.and (.and (.or (.atom "forward_range" false [.n "R"]) (.atom "random_access_iterator" false [.n "O"])) (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"])) (.atom "uniform_random_bit_generator" false [.a "remove_reference_t" [.n "Gen"]])),
      ret := .n "O",
      name := "sample",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.n "O") "out",
        .p (.a "range_difference_t" [.n "R"]) "n",
        .p (.rref (.n "Gen")) "g"] }

/-- [algorithm.syn], lines 2714–2717 (namespace `std`; specified in [alg.random.shuffle]):
```
template<class RandomAccessIterator, class UniformRandomBitGenerator>
  void shuffle(RandomAccessIterator first,
               RandomAccessIterator last,
               UniformRandomBitGenerator&& g);
``` -/
def Syn.std.shuffle_1 : Decl where
  ns := .std
  sec := "alg.random.shuffle"
  line := 2714
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "UniformRandomBitGenerator"],
      ret := .void,
      name := "shuffle",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.rref (.n "UniformRandomBitGenerator")) "g"] }

/-- [algorithm.syn], lines 2720–2723 (namespace `std::ranges`; specified in [alg.random.shuffle]):
```
template<random_access_iterator I, sentinel_for<I> S, class Gen>
  requires permutable<I> &&
           uniform_random_bit_generator<remove_reference_t<Gen>>
  I shuffle(I first, S last, Gen&& g);
``` -/
def Syn.ranges.shuffle_1 : Decl where
  ns := .ranges
  sec := "alg.random.shuffle"
  line := 2720
  entity := .function {
      tparams := [.con "random_access_iterator" [] "I", .con "sentinel_for" [.n "I"] "S", .cls "Gen"],
      requiresClause := some (.and (.atom "permutable" false [.n "I"]) (.atom "uniform_random_bit_generator" false [.a "remove_reference_t" [.n "Gen"]])),
      ret := .n "I",
      name := "shuffle",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.rref (.n "Gen")) "g"] }

/-- [algorithm.syn], lines 2724–2727 (namespace `std::ranges`; specified in [alg.random.shuffle]):
```
template<random_access_range R, class Gen>
  requires permutable<iterator_t<R>> &&
           uniform_random_bit_generator<remove_reference_t<Gen>>
  borrowed_iterator_t<R> shuffle(R&& r, Gen&& g);
``` -/
def Syn.ranges.shuffle_2 : Decl where
  ns := .ranges
  sec := "alg.random.shuffle"
  line := 2724
  entity := .function {
      tparams := [.con "random_access_range" [] "R", .cls "Gen"],
      requiresClause := some (.and (.atom "permutable" false [.a "iterator_t" [.n "R"]]) (.atom "uniform_random_bit_generator" false [.a "remove_reference_t" [.n "Gen"]])),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "shuffle",
      params := [.p (.rref (.n "R")) "r", .p (.rref (.n "Gen")) "g"] }

/-- [algorithm.syn], lines 2731–2734 (namespace `std`; specified in [alg.shift]):
```
template<class ForwardIterator>
  constexpr ForwardIterator
    shift_left(ForwardIterator first, ForwardIterator last,
               typename iterator_traits<ForwardIterator>::difference_type n);
``` -/
def Syn.std.shift_left_1 : Decl where
  ns := .std
  sec := "alg.shift"
  line := 2731
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "shift_left",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.member (.a "iterator_traits" [.n "ForwardIterator"]) "difference_type") "n"] }

/-- [algorithm.syn], lines 2735–2739 (namespace `std`; specified in [alg.shift]):
```
template<class ExecutionPolicy, class ForwardIterator>
  ForwardIterator
    shift_left(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
               ForwardIterator first, ForwardIterator last,
               typename iterator_traits<ForwardIterator>::difference_type n);
``` -/
def Syn.std.shift_left_2 : Decl where
  ns := .std
  sec := "alg.shift"
  line := 2735
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "shift_left",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.member (.a "iterator_traits" [.n "ForwardIterator"]) "difference_type") "n"] }

/-- [algorithm.syn], lines 2742–2743 (namespace `std::ranges`; specified in [alg.shift]):
```
template<permutable I, sentinel_for<I> S>
  constexpr subrange<I> shift_left(I first, S last, iter_difference_t<I> n);
``` -/
def Syn.ranges.shift_left_1 : Decl where
  ns := .ranges
  sec := "alg.shift"
  line := 2742
  entity := .function {
      tparams := [.con "permutable" [] "I", .con "sentinel_for" [.n "I"] "S"],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "shift_left",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.a "iter_difference_t" [.n "I"]) "n"] }

/-- [algorithm.syn], lines 2744–2746 (namespace `std::ranges`; specified in [alg.shift]):
```
template<forward_range R>
  requires permutable<iterator_t<R>>
  constexpr borrowed_subrange_t<R> shift_left(R&& r, range_difference_t<R> n);
``` -/
def Syn.ranges.shift_left_2 : Decl where
  ns := .ranges
  sec := "alg.shift"
  line := 2744
  entity := .function {
      tparams := [.con "forward_range" [] "R"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "shift_left",
      params := [.p (.rref (.n "R")) "r", .p (.a "range_difference_t" [.n "R"]) "n"] }

/-- [algorithm.syn], lines 2748–2751 (namespace `std::ranges`; specified in [alg.shift]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S>
  requires permutable<I>
  subrange<I>
    shift_left(Ep&& exec, I first, S last, iter_difference_t<I> n);  // freestanding-deleted
``` -/
def Syn.ranges.shift_left_3 : Decl where
  ns := .ranges
  sec := "alg.shift"
  line := 2748
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S"],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      ret := .a "subrange" [.n "I"],
      name := "shift_left",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.a "iter_difference_t" [.n "I"]) "n"] }

/-- [algorithm.syn], lines 2752–2755 (namespace `std::ranges`; specified in [alg.shift]):
```
template<execution-policy Ep, sized-random-access-range R>
  requires permutable<iterator_t<R>>
  borrowed_subrange_t<R>
    shift_left(Ep&& exec, R&& r, range_difference_t<R> n);  // freestanding-deleted
``` -/
def Syn.ranges.shift_left_4 : Decl where
  ns := .ranges
  sec := "alg.shift"
  line := 2752
  comment := .freestandingDeleted
  entity := .function {
      tparams := [.xcon "execution-policy" [] "Ep", .xcon "sized-random-access-range" [] "R"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "shift_left",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.a "range_difference_t" [.n "R"]) "n"] }

/-- [algorithm.syn], lines 2758–2761 (namespace `std`; specified in [alg.shift]):
```
template<class ForwardIterator>
  constexpr ForwardIterator
    shift_right(ForwardIterator first, ForwardIterator last,
                typename iterator_traits<ForwardIterator>::difference_type n);
``` -/
def Syn.std.shift_right_1 : Decl where
  ns := .std
  sec := "alg.shift"
  line := 2758
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "shift_right",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.member (.a "iterator_traits" [.n "ForwardIterator"]) "difference_type") "n"] }

/-- [algorithm.syn], lines 2762–2766 (namespace `std`; specified in [alg.shift]):
```
template<class ExecutionPolicy, class ForwardIterator>
  ForwardIterator
    shift_right(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator first, ForwardIterator last,
                typename iterator_traits<ForwardIterator>::difference_type n);
``` -/
def Syn.std.shift_right_2 : Decl where
  ns := .std
  sec := "alg.shift"
  line := 2762
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "shift_right",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.member (.a "iterator_traits" [.n "ForwardIterator"]) "difference_type") "n"] }

/-- [algorithm.syn], lines 2769–2770 (namespace `std::ranges`; specified in [alg.shift]):
```
template<permutable I, sentinel_for<I> S>
  constexpr subrange<I> shift_right(I first, S last, iter_difference_t<I> n);
``` -/
def Syn.ranges.shift_right_1 : Decl where
  ns := .ranges
  sec := "alg.shift"
  line := 2769
  entity := .function {
      tparams := [.con "permutable" [] "I", .con "sentinel_for" [.n "I"] "S"],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "shift_right",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.a "iter_difference_t" [.n "I"]) "n"] }

/-- [algorithm.syn], lines 2771–2773 (namespace `std::ranges`; specified in [alg.shift]):
```
template<forward_range R>
  requires permutable<iterator_t<R>>
  constexpr borrowed_subrange_t<R> shift_right(R&& r, range_difference_t<R> n);
``` -/
def Syn.ranges.shift_right_2 : Decl where
  ns := .ranges
  sec := "alg.shift"
  line := 2771
  entity := .function {
      tparams := [.con "forward_range" [] "R"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "shift_right",
      params := [.p (.rref (.n "R")) "r", .p (.a "range_difference_t" [.n "R"]) "n"] }

/-- [algorithm.syn]: the declarations of part 8 of the synopsis, in the order
the draft lists them. -/
def Syn.part8 : List Decl := [
  Syn.std.unique_copy_1,
  Syn.std.unique_copy_2,
  Syn.std.unique_copy_3,
  Syn.std.unique_copy_4,
  Syn.ranges.unique_copy_result,
  Syn.ranges.unique_copy_1,
  Syn.ranges.unique_copy_2,
  Syn.ranges.unique_copy_3,
  Syn.ranges.unique_copy_4,
  Syn.std.reverse_1,
  Syn.std.reverse_2,
  Syn.ranges.reverse_1,
  Syn.ranges.reverse_2,
  Syn.ranges.reverse_3,
  Syn.ranges.reverse_4,
  Syn.std.reverse_copy_1,
  Syn.std.reverse_copy_2,
  Syn.ranges.reverse_copy_result,
  Syn.ranges.reverse_copy_truncated_result,
  Syn.ranges.reverse_copy_1,
  Syn.ranges.reverse_copy_2,
  Syn.ranges.reverse_copy_3,
  Syn.ranges.reverse_copy_4,
  Syn.std.rotate_1,
  Syn.std.rotate_2,
  Syn.ranges.rotate_1,
  Syn.ranges.rotate_2,
  Syn.ranges.rotate_3,
  Syn.ranges.rotate_4,
  Syn.std.rotate_copy_1,
  Syn.std.rotate_copy_2,
  Syn.ranges.rotate_copy_result,
  Syn.ranges.rotate_copy_truncated_result,
  Syn.ranges.rotate_copy_1,
  Syn.ranges.rotate_copy_2,
  Syn.ranges.rotate_copy_3,
  Syn.ranges.rotate_copy_4,
  Syn.std.sample_1,
  Syn.ranges.sample_1,
  Syn.ranges.sample_2,
  Syn.std.shuffle_1,
  Syn.ranges.shuffle_1,
  Syn.ranges.shuffle_2,
  Syn.std.shift_left_1,
  Syn.std.shift_left_2,
  Syn.ranges.shift_left_1,
  Syn.ranges.shift_left_2,
  Syn.ranges.shift_left_3,
  Syn.ranges.shift_left_4,
  Syn.std.shift_right_1,
  Syn.std.shift_right_2,
  Syn.ranges.shift_right_1,
  Syn.ranges.shift_right_2]

end CppStd.Algorithms.Part02
