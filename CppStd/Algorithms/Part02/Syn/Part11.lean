import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 11 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 3254–3258 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires permutable<iterator_t<R>>
  borrowed_subrange_t<R>
    stable_partition(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // hosted
``` -/
def Syn.ranges.stable_partition_4 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3254
  comment := .hosted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "stable_partition",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3261–3266 (namespace `std`; specified in [alg.partitions]):
```
template<class InputIterator, class OutputIterator1,
         class OutputIterator2, class Predicate>
  constexpr pair<OutputIterator1, OutputIterator2>
    partition_copy(InputIterator first, InputIterator last,
                   OutputIterator1 out_true, OutputIterator2 out_false,
                   Predicate pred);
``` -/
def Syn.std.partition_copy_1 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3261
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator1", .cls "OutputIterator2", .cls "Predicate"],
      constexpr := true,
      ret := .a "pair" [.n "OutputIterator1", .n "OutputIterator2"],
      name := "partition_copy",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator1") "out_true",
        .p (.n "OutputIterator2") "out_false",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3267–3273 (namespace `std`; specified in [alg.partitions]):
```
template<class ExecutionPolicy, class ForwardIterator, class ForwardIterator1,
         class ForwardIterator2, class Predicate>
  pair<ForwardIterator1, ForwardIterator2>
    partition_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                   ForwardIterator first, ForwardIterator last,
                   ForwardIterator1 out_true, ForwardIterator2 out_false,
                   Predicate pred);
``` -/
def Syn.std.partition_copy_2 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3267
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "Predicate"],
      ret := .a "pair" [.n "ForwardIterator1", .n "ForwardIterator2"],
      name := "partition_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "ForwardIterator1") "out_true",
        .p (.n "ForwardIterator2") "out_false",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3276–3277 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<class I, class O1, class O2>
  using partition_copy_result = in_out_out_result<I, O1, O2>;
``` -/
def Syn.ranges.partition_copy_result : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3276
  entity := .aliasTemplate [.cls "I", .cls "O1", .cls "O2"] "partition_copy_result" (.a "in_out_out_result" [.n "I", .n "O1", .n "O2"])

/-- [algorithm.syn], lines 3279–3285 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<input_iterator I, sentinel_for<I> S,
         weakly_incrementable O1, weakly_incrementable O2,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_copyable<I, O1> && indirectly_copyable<I, O2>
  constexpr partition_copy_result<I, O1, O2>
    partition_copy(I first, S last, O1 out_true, O2 out_false, Pred pred,
                   Proj proj = {});
``` -/
def Syn.ranges.partition_copy_1 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3279
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O1",
        .con "weakly_incrementable" [] "O2",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.n "I", .n "O1"]) (.atom "indirectly_copyable" false [.n "I", .n "O2"])),
      constexpr := true,
      ret := .a "partition_copy_result" [.n "I", .n "O1", .n "O2"],
      name := "partition_copy",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O1") "out_true",
        .p (.n "O2") "out_false",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3286–3292 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<input_range R, weakly_incrementable O1, weakly_incrementable O2,
         class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_copyable<iterator_t<R>, O1> &&
           indirectly_copyable<iterator_t<R>, O2>
  constexpr partition_copy_result<borrowed_iterator_t<R>, O1, O2>
    partition_copy(R&& r, O1 out_true, O2 out_false, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.partition_copy_2 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3286
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .con "weakly_incrementable" [] "O1",
        .con "weakly_incrementable" [] "O2",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O1"]) (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O2"])),
      constexpr := true,
      ret := .a "partition_copy_result" [.a "borrowed_iterator_t" [.n "R"], .n "O1", .n "O2"],
      name := "partition_copy",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.n "O1") "out_true",
        .p (.n "O2") "out_false",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3294–3302 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O1, sized_sentinel_for<O1> OutS1,
         random_access_iterator O2, sized_sentinel_for<O2> OutS2,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_copyable<I, O1> && indirectly_copyable<I, O2>
  partition_copy_result<I, O1, O2>
    partition_copy(Ep&& exec, I first, S last, O1 out_true, OutS1 last_true,
                   O2 out_false, OutS2 last_false, Pred pred,
                   Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.partition_copy_3 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3294
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O1",
        .con "sized_sentinel_for" [.n "O1"] "OutS1",
        .con "random_access_iterator" [] "O2",
        .con "sized_sentinel_for" [.n "O2"] "OutS2",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.n "I", .n "O1"]) (.atom "indirectly_copyable" false [.n "I", .n "O2"])),
      ret := .a "partition_copy_result" [.n "I", .n "O1", .n "O2"],
      name := "partition_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O1") "out_true",
        .p (.n "OutS1") "last_true",
        .p (.n "O2") "out_false",
        .p (.n "OutS2") "last_false",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3303–3312 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<execution-policy Ep, sized-random-access-range R,
         sized-random-access-range OutR1, sized-random-access-range OutR2,
         class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR1>> &&
           indirectly_copyable<iterator_t<R>, iterator_t<OutR2>>
  partition_copy_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR1>,
                        borrowed_iterator_t<OutR2>>
    partition_copy(Ep&& exec, R&& r, OutR1&& out_true_r, OutR2&& out_false_r, Pred pred,
                   Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.partition_copy_4 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3303
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR1",
        .xcon "sized-random-access-range" [] "OutR2",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR1"]]) (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR2"]])),
      ret := .a "partition_copy_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR1"], .a "borrowed_iterator_t" [.n "OutR2"]],
      name := "partition_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.rref (.n "OutR1")) "out_true_r",
        .p (.rref (.n "OutR2")) "out_false_r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3315–3318 (namespace `std`; specified in [alg.partitions]):
```
template<class ForwardIterator, class Predicate>
  constexpr ForwardIterator
    partition_point(ForwardIterator first, ForwardIterator last,
                    Predicate pred);
``` -/
def Syn.std.partition_point_1 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3315
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Predicate"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "partition_point",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3321–3323 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr I partition_point(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.partition_point_1 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3321
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .n "I",
      name := "partition_point",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3324–3327 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<forward_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr borrowed_iterator_t<R>
    partition_point(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.partition_point_2 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3324
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "partition_point",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3331–3335 (namespace `std`; specified in [alg.merge]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator>
  constexpr OutputIterator
    merge(InputIterator1 first1, InputIterator1 last1,
          InputIterator2 first2, InputIterator2 last2,
          OutputIterator result);
``` -/
def Syn.std.merge_1 : Decl where
  ns := .std
  sec := "alg.merge"
  line := 3331
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "merge",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 3336–3341 (namespace `std`; specified in [alg.merge]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator,
         class Compare>
  constexpr OutputIterator
    merge(InputIterator1 first1, InputIterator1 last1,
          InputIterator2 first2, InputIterator2 last2,
          OutputIterator result, Compare comp);
``` -/
def Syn.std.merge_2 : Decl where
  ns := .std
  sec := "alg.merge"
  line := 3336
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "merge",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3342–3348 (namespace `std`; specified in [alg.merge]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator>
  ForwardIterator
    merge(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
          ForwardIterator1 first1, ForwardIterator1 last1,
          ForwardIterator2 first2, ForwardIterator2 last2,
          ForwardIterator result);
``` -/
def Syn.std.merge_3 : Decl where
  ns := .std
  sec := "alg.merge"
  line := 3342
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "merge",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result"] }

/-- [algorithm.syn], lines 3349–3355 (namespace `std`; specified in [alg.merge]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator, class Compare>
  ForwardIterator
    merge(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
          ForwardIterator1 first1, ForwardIterator1 last1,
          ForwardIterator2 first2, ForwardIterator2 last2,
          ForwardIterator result, Compare comp);
``` -/
def Syn.std.merge_4 : Decl where
  ns := .std
  sec := "alg.merge"
  line := 3349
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
      name := "merge",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3358–3359 (namespace `std::ranges`; specified in [alg.merge]):
```
template<class I1, class I2, class O>
  using merge_result = in_in_out_result<I1, I2, O>;
``` -/
def Syn.ranges.merge_result : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3358
  entity := .aliasTemplate [.cls "I1", .cls "I2", .cls "O"] "merge_result" (.a "in_in_out_result" [.n "I1", .n "I2", .n "O"])

/-- [algorithm.syn], lines 3361–3367 (namespace `std::ranges`; specified in [alg.merge]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         weakly_incrementable O, class Comp = ranges::less, class Proj1 = identity,
         class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  constexpr merge_result<I1, I2, O>
    merge(I1 first1, S1 last1, I2 first2, S2 last2, O result,
          Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.merge_1 : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3361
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
      ret := .a "merge_result" [.n "I1", .n "I2", .n "O"],
      name := "merge",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3368–3373 (namespace `std::ranges`; specified in [alg.merge]):
```
template<input_range R1, input_range R2, weakly_incrementable O, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, O, Comp, Proj1, Proj2>
  constexpr merge_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>, O>
    merge(R1&& r1, R2&& r2, O result,
          Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.merge_2 : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3368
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
      ret := .a "merge_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .n "O"],
      name := "merge",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.n "O") "result",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3375–3382 (namespace `std::ranges`; specified in [alg.merge]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         random_access_iterator O, sized_sentinel_for<O> OutS, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<I1, I2, O, Comp, Proj1, Proj2>
  merge_result<I1, I2, O>
    merge(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2, O result, OutS result_last,
          Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.merge_3 : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3375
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
      ret := .a "merge_result" [.n "I1", .n "I2", .n "O"],
      name := "merge",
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

/-- [algorithm.syn], lines 3383–3389 (namespace `std::ranges`; specified in [alg.merge]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         sized-random-access-range OutR, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires mergeable<iterator_t<R1>, iterator_t<R2>, iterator_t<OutR>, Comp, Proj1, Proj2>
  merge_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>, borrowed_iterator_t<OutR>>
    merge(Ep&& exec, R1&& r1, R2&& r2, OutR&& result_r,
          Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.merge_4 : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3383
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
      ret := .a "merge_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "merge",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .p (.rref (.n "OutR")) "result_r",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3392–3395 (namespace `std`; specified in [alg.merge]):
```
template<class BidirectionalIterator>
  constexpr void inplace_merge(BidirectionalIterator first,  // hosted
                               BidirectionalIterator middle,
                               BidirectionalIterator last);
``` -/
def Syn.std.inplace_merge_1 : Decl where
  ns := .std
  sec := "alg.merge"
  line := 3392
  comment := .hosted
  entity := .function {
      tparams := [.cls "BidirectionalIterator"],
      constexpr := true,
      ret := .void,
      name := "inplace_merge",
      params := [
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "middle",
        .p (.n "BidirectionalIterator") "last"] }

/-- [algorithm.syn], lines 3396–3399 (namespace `std`; specified in [alg.merge]):
```
template<class BidirectionalIterator, class Compare>
  constexpr void inplace_merge(BidirectionalIterator first,  // hosted
                               BidirectionalIterator middle,
                               BidirectionalIterator last, Compare comp);
``` -/
def Syn.std.inplace_merge_2 : Decl where
  ns := .std
  sec := "alg.merge"
  line := 3396
  comment := .hosted
  entity := .function {
      tparams := [.cls "BidirectionalIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "inplace_merge",
      params := [
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "middle",
        .p (.n "BidirectionalIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3400–3404 (namespace `std`; specified in [alg.merge]):
```
template<class ExecutionPolicy, class BidirectionalIterator>
  void inplace_merge(ExecutionPolicy&& exec,  // hosted, see [algorithms.parallel.overloads]
                     BidirectionalIterator first,
                     BidirectionalIterator middle,
                     BidirectionalIterator last);
``` -/
def Syn.std.inplace_merge_3 : Decl where
  ns := .std
  sec := "alg.merge"
  line := 3400
  comment := .hosted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "BidirectionalIterator"],
      ret := .void,
      name := "inplace_merge",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "middle",
        .p (.n "BidirectionalIterator") "last"] }

/-- [algorithm.syn], lines 3405–3409 (namespace `std`; specified in [alg.merge]):
```
template<class ExecutionPolicy, class BidirectionalIterator, class Compare>
  void inplace_merge(ExecutionPolicy&& exec,  // hosted, see [algorithms.parallel.overloads]
                     BidirectionalIterator first,
                     BidirectionalIterator middle,
                     BidirectionalIterator last, Compare comp);
``` -/
def Syn.std.inplace_merge_4 : Decl where
  ns := .std
  sec := "alg.merge"
  line := 3405
  comment := .hosted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "BidirectionalIterator", .cls "Compare"],
      ret := .void,
      name := "inplace_merge",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "middle",
        .p (.n "BidirectionalIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3412–3416 (namespace `std::ranges`; specified in [alg.merge]):
```
template<bidirectional_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I
    inplace_merge(I first, I middle, S last, Comp comp = {}, Proj proj = {});  // hosted
``` -/
def Syn.ranges.inplace_merge_1 : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3412
  comment := .hosted
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "inplace_merge",
      params := [
        .p (.n "I") "first",
        .p (.n "I") "middle",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3417–3420 (namespace `std::ranges`; specified in [alg.merge]):
```
template<bidirectional_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    inplace_merge(R&& r, iterator_t<R> middle, Comp comp = {}, Proj proj = {});  // hosted
``` -/
def Syn.ranges.inplace_merge_2 : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3417
  comment := .hosted
  entity := .function {
      tparams := [
        .con "bidirectional_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "inplace_merge",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.a "iterator_t" [.n "R"]) "middle",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3422–3426 (namespace `std::ranges`; specified in [alg.merge]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Comp = ranges::less, class Proj = identity>
  requires sortable<I, Comp, Proj>
  I inplace_merge(Ep&& exec, I first, I middle, S last, Comp comp = {},
                  Proj proj = {});  // hosted
``` -/
def Syn.ranges.inplace_merge_3 : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3422
  comment := .hosted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      ret := .n "I",
      name := "inplace_merge",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "I") "middle",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3427–3432 (namespace `std::ranges`; specified in [alg.merge]):
```
template<execution-policy Ep, sized-random-access-range R, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  borrowed_iterator_t<R>
    inplace_merge(Ep&& exec, R&& r, iterator_t<R> middle, Comp comp = {},
                  Proj proj = {});  // hosted
``` -/
def Syn.ranges.inplace_merge_4 : Decl where
  ns := .ranges
  sec := "alg.merge"
  line := 3427
  comment := .hosted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "inplace_merge",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.a "iterator_t" [.n "R"]) "middle",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3436–3438 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2>
  constexpr bool includes(InputIterator1 first1, InputIterator1 last1,
                          InputIterator2 first2, InputIterator2 last2);
``` -/
def Syn.std.includes_1 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3436
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2"],
      constexpr := true,
      ret := .bool,
      name := "includes",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2"] }

/-- [algorithm.syn], lines 3439–3442 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class Compare>
  constexpr bool includes(InputIterator1 first1, InputIterator1 last1,
                          InputIterator2 first2, InputIterator2 last2,
                          Compare comp);
``` -/
def Syn.std.includes_2 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3439
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "Compare"],
      constexpr := true,
      ret := .bool,
      name := "includes",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3443–3446 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  bool includes(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator1 first1, ForwardIterator1 last1,
                ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.includes_3 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3443
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .bool,
      name := "includes",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 3447–3452 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class Compare>
  bool includes(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator1 first1, ForwardIterator1 last1,
                ForwardIterator2 first2, ForwardIterator2 last2,
                Compare comp);
``` -/
def Syn.std.includes_4 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3447
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2", .cls "Compare"],
      ret := .bool,
      name := "includes",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3455–3460 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         class Proj1 = identity, class Proj2 = identity,
         indirect_strict_weak_order<projected<I1, Proj1>, projected<I2, Proj2>> Comp =
           ranges::less>
  constexpr bool includes(I1 first1, S1 last1, I2 first2, S2 last2, Comp comp = {},
                          Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.includes_1 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3455
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "input_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I1", .n "Proj1"], .a "projected" [.n "I2", .n "Proj2"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "includes",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3461–3466 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<input_range R1, input_range R2, class Proj1 = identity,
         class Proj2 = identity,
         indirect_strict_weak_order<projected<iterator_t<R1>, Proj1>,
                                    projected<iterator_t<R2>, Proj2>> Comp = ranges::less>
  constexpr bool includes(R1&& r1, R2&& r2, Comp comp = {},
                          Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.includes_2 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3461
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R1"], .n "Proj1"], .a "projected" [.a "iterator_t" [.n "R2"], .n "Proj2"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "includes",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3468–3474 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Proj1 = identity, class Proj2 = identity,
         indirect_strict_weak_order<projected<I1, Proj1>, projected<I2, Proj2>> Comp =
           ranges::less>
  bool includes(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
                Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.includes_3 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3468
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I1",
        .con "sized_sentinel_for" [.n "I1"] "S1",
        .con "random_access_iterator" [] "I2",
        .con "sized_sentinel_for" [.n "I2"] "S2",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I1", .n "Proj1"], .a "projected" [.n "I2", .n "Proj2"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .bool,
      name := "includes",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3475–3480 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Proj1 = identity, class Proj2 = identity,
         indirect_strict_weak_order<projected<iterator_t<R1>, Proj1>,
                                    projected<iterator_t<R2>, Proj2>> Comp = ranges::less>
  bool includes(Ep&& exec, R1&& r1, R2&& r2,
                Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.includes_4 : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3475
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R1"], .n "Proj1"], .a "projected" [.a "iterator_t" [.n "R2"], .n "Proj2"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .bool,
      name := "includes",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 3483–3487 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator>
  constexpr OutputIterator
    set_union(InputIterator1 first1, InputIterator1 last1,
              InputIterator2 first2, InputIterator2 last2,
              OutputIterator result);
``` -/
def Syn.std.set_union_1 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3483
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "set_union",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result"] }

/-- [algorithm.syn], lines 3488–3492 (namespace `std`; specified in [alg.set.operations]):
```
template<class InputIterator1, class InputIterator2, class OutputIterator, class Compare>
  constexpr OutputIterator
    set_union(InputIterator1 first1, InputIterator1 last1,
              InputIterator2 first2, InputIterator2 last2,
              OutputIterator result, Compare comp);
``` -/
def Syn.std.set_union_2 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3488
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "OutputIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "set_union",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "OutputIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3493–3499 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator>
  ForwardIterator
    set_union(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
              ForwardIterator1 first1, ForwardIterator1 last1,
              ForwardIterator2 first2, ForwardIterator2 last2,
              ForwardIterator result);
``` -/
def Syn.std.set_union_3 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3493
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "set_union",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result"] }

/-- [algorithm.syn], lines 3500–3506 (namespace `std`; specified in [alg.set.operations]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class ForwardIterator, class Compare>
  ForwardIterator
    set_union(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
              ForwardIterator1 first1, ForwardIterator1 last1,
              ForwardIterator2 first2, ForwardIterator2 last2,
              ForwardIterator result, Compare comp);
``` -/
def Syn.std.set_union_4 : Decl where
  ns := .std
  sec := "alg.set.operations"
  line := 3500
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
      name := "set_union",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "ForwardIterator") "result",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3509–3510 (namespace `std::ranges`; specified in [alg.set.operations]):
```
template<class I1, class I2, class O>
  using set_union_result = in_in_out_result<I1, I2, O>;
``` -/
def Syn.ranges.set_union_result : Decl where
  ns := .ranges
  sec := "alg.set.operations"
  line := 3509
  entity := .aliasTemplate [.cls "I1", .cls "I2", .cls "O"] "set_union_result" (.a "in_in_out_result" [.n "I1", .n "I2", .n "O"])

/-- [algorithm.syn]: the declarations of part 11 of the synopsis, in the order
the draft lists them. -/
def Syn.part11 : List Decl := [
  Syn.ranges.stable_partition_4,
  Syn.std.partition_copy_1,
  Syn.std.partition_copy_2,
  Syn.ranges.partition_copy_result,
  Syn.ranges.partition_copy_1,
  Syn.ranges.partition_copy_2,
  Syn.ranges.partition_copy_3,
  Syn.ranges.partition_copy_4,
  Syn.std.partition_point_1,
  Syn.ranges.partition_point_1,
  Syn.ranges.partition_point_2,
  Syn.std.merge_1,
  Syn.std.merge_2,
  Syn.std.merge_3,
  Syn.std.merge_4,
  Syn.ranges.merge_result,
  Syn.ranges.merge_1,
  Syn.ranges.merge_2,
  Syn.ranges.merge_3,
  Syn.ranges.merge_4,
  Syn.std.inplace_merge_1,
  Syn.std.inplace_merge_2,
  Syn.std.inplace_merge_3,
  Syn.std.inplace_merge_4,
  Syn.ranges.inplace_merge_1,
  Syn.ranges.inplace_merge_2,
  Syn.ranges.inplace_merge_3,
  Syn.ranges.inplace_merge_4,
  Syn.std.includes_1,
  Syn.std.includes_2,
  Syn.std.includes_3,
  Syn.std.includes_4,
  Syn.ranges.includes_1,
  Syn.ranges.includes_2,
  Syn.ranges.includes_3,
  Syn.ranges.includes_4,
  Syn.std.set_union_1,
  Syn.std.set_union_2,
  Syn.std.set_union_3,
  Syn.std.set_union_4,
  Syn.ranges.set_union_result]

end CppStd.Algorithms.Part02
