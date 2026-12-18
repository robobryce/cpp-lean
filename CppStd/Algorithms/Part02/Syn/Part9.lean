import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 9 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 2775–2778 (namespace `std::ranges`; specified in [alg.shift]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S>
  requires permutable<I>
  subrange<I>
    shift_right(Ep&& exec, I first, S last, iter_difference_t<I> n);  // freestanding-deleted
``` -/
def Syn.ranges.shift_right_3 : Decl where
  ns := .ranges
  sec := "alg.shift"
  line := 2775
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S"],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      ret := .a "subrange" [.n "I"],
      name := "shift_right",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.a "iter_difference_t" [.n "I"]) "n"] }

/-- [algorithm.syn], lines 2779–2782 (namespace `std::ranges`; specified in [alg.shift]):
```
template<execution-policy Ep, sized-random-access-range R>
  requires permutable<iterator_t<R>>
  borrowed_subrange_t<R>
    shift_right(Ep&& exec, R&& r, range_difference_t<R> n);  // freestanding-deleted
``` -/
def Syn.ranges.shift_right_4 : Decl where
  ns := .ranges
  sec := "alg.shift"
  line := 2779
  comment := .freestandingDeleted
  entity := .function {
      tparams := [.xcon "execution-policy" [] "Ep", .xcon "sized-random-access-range" [] "R"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "shift_right",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.a "range_difference_t" [.n "R"]) "n"] }

/-- [algorithm.syn], lines 2787–2788 (namespace `std`; specified in [alg.sort]):
```
template<class RandomAccessIterator>
  constexpr void sort(RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.sort_1 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2787
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .void,
      name := "sort",
      params := [.p (.n "RandomAccessIterator") "first", .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 2789–2791 (namespace `std`; specified in [alg.sort]):
```
template<class RandomAccessIterator, class Compare>
  constexpr void sort(RandomAccessIterator first, RandomAccessIterator last,
                      Compare comp);
``` -/
def Syn.std.sort_2 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2789
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "sort",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2792–2794 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class RandomAccessIterator>
  void sort(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
            RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.sort_3 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2792
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator"],
      ret := .void,
      name := "sort",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 2795–2798 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class RandomAccessIterator, class Compare>
  void sort(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
            RandomAccessIterator first, RandomAccessIterator last,
            Compare comp);
``` -/
def Syn.std.sort_4 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2795
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator", .cls "Compare"],
      ret := .void,
      name := "sort",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2801–2805 (namespace `std::ranges`; specified in [alg.sort]):
```
template<random_access_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I
    sort(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.sort_1 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2801
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "sort",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2806–2809 (namespace `std::ranges`; specified in [alg.sort]):
```
template<random_access_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    sort(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.sort_2 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2806
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "sort",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2811–2814 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Comp = ranges::less, class Proj = identity>
  requires sortable<I, Comp, Proj>
  I sort(Ep&& exec, I first, S last, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.sort_3 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2811
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      ret := .n "I",
      name := "sort",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2815–2819 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, sized-random-access-range R, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  borrowed_iterator_t<R>
    sort(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.sort_4 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2815
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "sort",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2822–2823 (namespace `std`; specified in [alg.sort]):
```
template<class RandomAccessIterator>
  constexpr void stable_sort(RandomAccessIterator first, RandomAccessIterator last);  // hosted
``` -/
def Syn.std.stable_sort_1 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2822
  comment := .hosted
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .void,
      name := "stable_sort",
      params := [.p (.n "RandomAccessIterator") "first", .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 2824–2826 (namespace `std`; specified in [alg.sort]):
```
template<class RandomAccessIterator, class Compare>
  constexpr void stable_sort(RandomAccessIterator first, RandomAccessIterator last,  // hosted
                             Compare comp);
``` -/
def Syn.std.stable_sort_2 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2824
  comment := .hosted
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "stable_sort",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2827–2829 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class RandomAccessIterator>
  void stable_sort(ExecutionPolicy&& exec,  // hosted, see [algorithms.parallel.overloads]
                   RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.stable_sort_3 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2827
  comment := .hosted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator"],
      ret := .void,
      name := "stable_sort",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 2830–2833 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class RandomAccessIterator, class Compare>
  void stable_sort(ExecutionPolicy&& exec,  // hosted, see [algorithms.parallel.overloads]
                   RandomAccessIterator first, RandomAccessIterator last,
                   Compare comp);
``` -/
def Syn.std.stable_sort_4 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2830
  comment := .hosted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator", .cls "Compare"],
      ret := .void,
      name := "stable_sort",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2836–2839 (namespace `std::ranges`; specified in [alg.sort]):
```
template<random_access_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I stable_sort(I first, S last, Comp comp = {}, Proj proj = {});  // hosted
``` -/
def Syn.ranges.stable_sort_1 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2836
  comment := .hosted
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "stable_sort",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2840–2843 (namespace `std::ranges`; specified in [alg.sort]):
```
template<random_access_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    stable_sort(R&& r, Comp comp = {}, Proj proj = {});  // hosted
``` -/
def Syn.ranges.stable_sort_2 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2840
  comment := .hosted
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "stable_sort",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2845–2849 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Comp = ranges::less, class Proj = identity>
  requires sortable<I, Comp, Proj>
  I stable_sort(Ep&& exec, I first, S last, Comp comp = {},
                Proj proj = {});  // hosted
``` -/
def Syn.ranges.stable_sort_3 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2845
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
      name := "stable_sort",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2850–2854 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, sized-random-access-range R, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  borrowed_iterator_t<R>
    stable_sort(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // hosted
``` -/
def Syn.ranges.stable_sort_4 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2850
  comment := .hosted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "stable_sort",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2857–2859 (namespace `std`; specified in [alg.sort]):
```
template<class RandomAccessIterator>
  constexpr void partial_sort(RandomAccessIterator first, RandomAccessIterator middle,
                              RandomAccessIterator last);
``` -/
def Syn.std.partial_sort_1 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2857
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .void,
      name := "partial_sort",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "middle",
        .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 2860–2862 (namespace `std`; specified in [alg.sort]):
```
template<class RandomAccessIterator, class Compare>
  constexpr void partial_sort(RandomAccessIterator first, RandomAccessIterator middle,
                              RandomAccessIterator last, Compare comp);
``` -/
def Syn.std.partial_sort_2 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2860
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "partial_sort",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "middle",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2863–2866 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class RandomAccessIterator>
  void partial_sort(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                    RandomAccessIterator first, RandomAccessIterator middle,
                    RandomAccessIterator last);
``` -/
def Syn.std.partial_sort_3 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2863
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator"],
      ret := .void,
      name := "partial_sort",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "middle",
        .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 2867–2870 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class RandomAccessIterator, class Compare>
  void partial_sort(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                    RandomAccessIterator first, RandomAccessIterator middle,
                    RandomAccessIterator last, Compare comp);
``` -/
def Syn.std.partial_sort_4 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2867
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator", .cls "Compare"],
      ret := .void,
      name := "partial_sort",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "middle",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2873–2877 (namespace `std::ranges`; specified in [alg.sort]):
```
template<random_access_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I
    partial_sort(I first, I middle, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.partial_sort_1 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2873
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "partial_sort",
      params := [
        .p (.n "I") "first",
        .p (.n "I") "middle",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2878–2882 (namespace `std::ranges`; specified in [alg.sort]):
```
template<random_access_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    partial_sort(R&& r, iterator_t<R> middle, Comp comp = {},
                 Proj proj = {});
``` -/
def Syn.ranges.partial_sort_2 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2878
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "partial_sort",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.a "iterator_t" [.n "R"]) "middle",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2884–2888 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Comp = ranges::less, class Proj = identity>
  requires sortable<I, Comp, Proj>
  I partial_sort(Ep&& exec, I first, I middle, S last, Comp comp = {},
                 Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.partial_sort_3 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2884
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      ret := .n "I",
      name := "partial_sort",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "I") "middle",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2889–2894 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, sized-random-access-range R,
         class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  borrowed_iterator_t<R>
    partial_sort(Ep&& exec, R&& r, iterator_t<R> middle, Comp comp = {},
                 Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.partial_sort_4 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2889
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "partial_sort",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.a "iterator_t" [.n "R"]) "middle",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2897–2901 (namespace `std`; specified in [alg.sort]):
```
template<class InputIterator, class RandomAccessIterator>
  constexpr RandomAccessIterator
    partial_sort_copy(InputIterator first, InputIterator last,
                      RandomAccessIterator result_first,
                      RandomAccessIterator result_last);
``` -/
def Syn.std.partial_sort_copy_1 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2897
  entity := .function {
      tparams := [.cls "InputIterator", .cls "RandomAccessIterator"],
      constexpr := true,
      ret := .n "RandomAccessIterator",
      name := "partial_sort_copy",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "RandomAccessIterator") "result_first",
        .p (.n "RandomAccessIterator") "result_last"] }

/-- [algorithm.syn], lines 2902–2907 (namespace `std`; specified in [alg.sort]):
```
template<class InputIterator, class RandomAccessIterator, class Compare>
  constexpr RandomAccessIterator
    partial_sort_copy(InputIterator first, InputIterator last,
                      RandomAccessIterator result_first,
                      RandomAccessIterator result_last,
                      Compare comp);
``` -/
def Syn.std.partial_sort_copy_2 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2902
  entity := .function {
      tparams := [.cls "InputIterator", .cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "RandomAccessIterator",
      name := "partial_sort_copy",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "RandomAccessIterator") "result_first",
        .p (.n "RandomAccessIterator") "result_last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2908–2913 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class ForwardIterator, class RandomAccessIterator>
  RandomAccessIterator
    partial_sort_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                      ForwardIterator first, ForwardIterator last,
                      RandomAccessIterator result_first,
                      RandomAccessIterator result_last);
``` -/
def Syn.std.partial_sort_copy_3 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2908
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "RandomAccessIterator"],
      ret := .n "RandomAccessIterator",
      name := "partial_sort_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "RandomAccessIterator") "result_first",
        .p (.n "RandomAccessIterator") "result_last"] }

/-- [algorithm.syn], lines 2914–2921 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class ForwardIterator, class RandomAccessIterator,
         class Compare>
  RandomAccessIterator
    partial_sort_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                      ForwardIterator first, ForwardIterator last,
                      RandomAccessIterator result_first,
                      RandomAccessIterator result_last,
                      Compare comp);
``` -/
def Syn.std.partial_sort_copy_4 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2914
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .cls "RandomAccessIterator",
        .cls "Compare"],
      ret := .n "RandomAccessIterator",
      name := "partial_sort_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "RandomAccessIterator") "result_first",
        .p (.n "RandomAccessIterator") "result_last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2924–2925 (namespace `std::ranges`; specified in [alg.sort]):
```
template<class I, class O>
  using partial_sort_copy_result = in_out_result<I, O>;
``` -/
def Syn.ranges.partial_sort_copy_result : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2924
  entity := .aliasTemplate [.cls "I", .cls "O"] "partial_sort_copy_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2927–2934 (namespace `std::ranges`; specified in [alg.sort]):
```
template<input_iterator I1, sentinel_for<I1> S1,
         random_access_iterator I2, sentinel_for<I2> S2,
         class Comp = ranges::less, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_copyable<I1, I2> && sortable<I2, Comp, Proj2> &&
           indirect_strict_weak_order<Comp, projected<I1, Proj1>, projected<I2, Proj2>>
  constexpr partial_sort_copy_result<I1, I2>
    partial_sort_copy(I1 first, S1 last, I2 result_first, S2 result_last,
                      Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.partial_sort_copy_1 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2927
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "random_access_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.and (.and (.atom "indirectly_copyable" false [.n "I1", .n "I2"]) (.atom "sortable" false [.n "I2", .n "Comp", .n "Proj2"])) (.atom "indirect_strict_weak_order" false [.n "Comp", .a "projected" [.n "I1", .n "Proj1"], .a "projected" [.n "I2", .n "Proj2"]])),
      constexpr := true,
      ret := .a "partial_sort_copy_result" [.n "I1", .n "I2"],
      name := "partial_sort_copy",
      params := [
        .p (.n "I1") "first",
        .p (.n "S1") "last",
        .p (.n "I2") "result_first",
        .p (.n "S2") "result_last",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 2935–2943 (namespace `std::ranges`; specified in [alg.sort]):
```
template<input_range R1, random_access_range R2, class Comp = ranges::less,
         class Proj1 = identity, class Proj2 = identity>
  requires indirectly_copyable<iterator_t<R1>, iterator_t<R2>> &&
           sortable<iterator_t<R2>, Comp, Proj2> &&
           indirect_strict_weak_order<Comp, projected<iterator_t<R1>, Proj1>,
                                      projected<iterator_t<R2>, Proj2>>
  constexpr partial_sort_copy_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>>
    partial_sort_copy(R1&& r, R2&& result_r, Comp comp = {},
                      Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.partial_sort_copy_2 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2935
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "random_access_range" [] "R2",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.and (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"]]) (.atom "sortable" false [.a "iterator_t" [.n "R2"], .n "Comp", .n "Proj2"])) (.atom "indirect_strict_weak_order" false [.n "Comp", .a "projected" [.a "iterator_t" [.n "R1"], .n "Proj1"], .a "projected" [.a "iterator_t" [.n "R2"], .n "Proj2"]])),
      constexpr := true,
      ret := .a "partial_sort_copy_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"]],
      name := "partial_sort_copy",
      params := [
        .p (.rref (.n "R1")) "r",
        .p (.rref (.n "R2")) "result_r",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 2945–2953 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Comp = ranges::less, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_copyable<I1, I2> && sortable<I2, Comp, Proj2> &&
           indirect_strict_weak_order<Comp, projected<I1, Proj1>, projected<I2, Proj2>>
  partial_sort_copy_result<I1, I2>
    partial_sort_copy(Ep&& exec, I1 first, S1 last, I2 result_first, S2 result_last,
                      Comp comp = {}, Proj1 proj1 = {},
                      Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.partial_sort_copy_3 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2945
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I1",
        .con "sized_sentinel_for" [.n "I1"] "S1",
        .con "random_access_iterator" [] "I2",
        .con "sized_sentinel_for" [.n "I2"] "S2",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.and (.and (.atom "indirectly_copyable" false [.n "I1", .n "I2"]) (.atom "sortable" false [.n "I2", .n "Comp", .n "Proj2"])) (.atom "indirect_strict_weak_order" false [.n "Comp", .a "projected" [.n "I1", .n "Proj1"], .a "projected" [.n "I2", .n "Proj2"]])),
      ret := .a "partial_sort_copy_result" [.n "I1", .n "I2"],
      name := "partial_sort_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first",
        .p (.n "S1") "last",
        .p (.n "I2") "result_first",
        .p (.n "S2") "result_last",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 2954–2962 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Comp = ranges::less, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_copyable<iterator_t<R1>, iterator_t<R2>> &&
           sortable<iterator_t<R2>, Comp, Proj2> &&
           indirect_strict_weak_order<Comp, projected<iterator_t<R1>, Proj1>,
                                      projected<iterator_t<R2>, Proj2>>
  partial_sort_copy_result<borrowed_iterator_t<R1>, borrowed_iterator_t<R2>>
    partial_sort_copy(Ep&& exec, R1&& r, R2&& result_r, Comp comp = {},
                      Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.partial_sort_copy_4 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2954
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R1",
        .xcon "sized-random-access-range" [] "R2",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.and (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"]]) (.atom "sortable" false [.a "iterator_t" [.n "R2"], .n "Comp", .n "Proj2"])) (.atom "indirect_strict_weak_order" false [.n "Comp", .a "projected" [.a "iterator_t" [.n "R1"], .n "Proj1"], .a "projected" [.a "iterator_t" [.n "R2"], .n "Proj2"]])),
      ret := .a "partial_sort_copy_result" [.a "borrowed_iterator_t" [.n "R1"], .a "borrowed_iterator_t" [.n "R2"]],
      name := "partial_sort_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r",
        .p (.rref (.n "R2")) "result_r",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 2965–2966 (namespace `std`; specified in [alg.sort]):
```
template<class ForwardIterator>
  constexpr bool is_sorted(ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.is_sorted_1 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2965
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .bool,
      name := "is_sorted",
      params := [.p (.n "ForwardIterator") "first", .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 2967–2969 (namespace `std`; specified in [alg.sort]):
```
template<class ForwardIterator, class Compare>
  constexpr bool is_sorted(ForwardIterator first, ForwardIterator last,
                           Compare comp);
``` -/
def Syn.std.is_sorted_2 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2967
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Compare"],
      constexpr := true,
      ret := .bool,
      name := "is_sorted",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2970–2972 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class ForwardIterator>
  bool is_sorted(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                 ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.is_sorted_3 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2970
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .bool,
      name := "is_sorted",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 2973–2976 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class ForwardIterator, class Compare>
  bool is_sorted(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                 ForwardIterator first, ForwardIterator last,
                 Compare comp);
``` -/
def Syn.std.is_sorted_4 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2973
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Compare"],
      ret := .bool,
      name := "is_sorted",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 2979–2981 (namespace `std::ranges`; specified in [alg.sort]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  constexpr bool is_sorted(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.is_sorted_1 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2979
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "is_sorted",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2982–2984 (namespace `std::ranges`; specified in [alg.sort]):
```
template<forward_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  constexpr bool is_sorted(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.is_sorted_2 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2982
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "is_sorted",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2986–2990 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  bool is_sorted(Ep&& exec, I first, S last, Comp comp = {},
                 Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_sorted_3 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2986
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .bool,
      name := "is_sorted",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2991–2993 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  bool is_sorted(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_sorted_4 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 2991
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .bool,
      name := "is_sorted",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2996–2998 (namespace `std`; specified in [alg.sort]):
```
template<class ForwardIterator>
  constexpr ForwardIterator
    is_sorted_until(ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.is_sorted_until_1 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2996
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "is_sorted_until",
      params := [.p (.n "ForwardIterator") "first", .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 2999–3002 (namespace `std`; specified in [alg.sort]):
```
template<class ForwardIterator, class Compare>
  constexpr ForwardIterator
    is_sorted_until(ForwardIterator first, ForwardIterator last,
                    Compare comp);
``` -/
def Syn.std.is_sorted_until_2 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 2999
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "is_sorted_until",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3003–3006 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class ForwardIterator>
  ForwardIterator
    is_sorted_until(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                    ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.is_sorted_until_3 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 3003
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "is_sorted_until",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 3007–3011 (namespace `std`; specified in [alg.sort]):
```
template<class ExecutionPolicy, class ForwardIterator, class Compare>
  ForwardIterator
    is_sorted_until(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                    ForwardIterator first, ForwardIterator last,
                    Compare comp);
``` -/
def Syn.std.is_sorted_until_4 : Decl where
  ns := .std
  sec := "alg.sort"
  line := 3007
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Compare"],
      ret := .n "ForwardIterator",
      name := "is_sorted_until",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn]: the declarations of part 9 of the synopsis, in the order
the draft lists them. -/
def Syn.part9 : List Decl := [
  Syn.ranges.shift_right_3,
  Syn.ranges.shift_right_4,
  Syn.std.sort_1,
  Syn.std.sort_2,
  Syn.std.sort_3,
  Syn.std.sort_4,
  Syn.ranges.sort_1,
  Syn.ranges.sort_2,
  Syn.ranges.sort_3,
  Syn.ranges.sort_4,
  Syn.std.stable_sort_1,
  Syn.std.stable_sort_2,
  Syn.std.stable_sort_3,
  Syn.std.stable_sort_4,
  Syn.ranges.stable_sort_1,
  Syn.ranges.stable_sort_2,
  Syn.ranges.stable_sort_3,
  Syn.ranges.stable_sort_4,
  Syn.std.partial_sort_1,
  Syn.std.partial_sort_2,
  Syn.std.partial_sort_3,
  Syn.std.partial_sort_4,
  Syn.ranges.partial_sort_1,
  Syn.ranges.partial_sort_2,
  Syn.ranges.partial_sort_3,
  Syn.ranges.partial_sort_4,
  Syn.std.partial_sort_copy_1,
  Syn.std.partial_sort_copy_2,
  Syn.std.partial_sort_copy_3,
  Syn.std.partial_sort_copy_4,
  Syn.ranges.partial_sort_copy_result,
  Syn.ranges.partial_sort_copy_1,
  Syn.ranges.partial_sort_copy_2,
  Syn.ranges.partial_sort_copy_3,
  Syn.ranges.partial_sort_copy_4,
  Syn.std.is_sorted_1,
  Syn.std.is_sorted_2,
  Syn.std.is_sorted_3,
  Syn.std.is_sorted_4,
  Syn.ranges.is_sorted_1,
  Syn.ranges.is_sorted_2,
  Syn.ranges.is_sorted_3,
  Syn.ranges.is_sorted_4,
  Syn.std.is_sorted_until_1,
  Syn.std.is_sorted_until_2,
  Syn.std.is_sorted_until_3,
  Syn.std.is_sorted_until_4]

end CppStd.Algorithms.Part02
