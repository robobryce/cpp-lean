import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 13 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 3766–3769 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    pop_heap(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.pop_heap_2 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3766
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "pop_heap",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3772–3773 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator>
  constexpr void make_heap(RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.make_heap_1 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3772
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .void,
      name := "make_heap",
      params := [.p (.n "RandomAccessIterator") "first", .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3774–3776 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator, class Compare>
  constexpr void make_heap(RandomAccessIterator first, RandomAccessIterator last,
                           Compare comp);
``` -/
def Syn.std.make_heap_2 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3774
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "make_heap",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3779–3783 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I
    make_heap(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.make_heap_1 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3779
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "make_heap",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3784–3787 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    make_heap(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.make_heap_2 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3784
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "make_heap",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3790–3791 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator>
  constexpr void sort_heap(RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.sort_heap_1 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3790
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .void,
      name := "sort_heap",
      params := [.p (.n "RandomAccessIterator") "first", .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3792–3794 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator, class Compare>
  constexpr void sort_heap(RandomAccessIterator first, RandomAccessIterator last,
                           Compare comp);
``` -/
def Syn.std.sort_heap_2 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3792
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "sort_heap",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3797–3801 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I
    sort_heap(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.sort_heap_1 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3797
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "sort_heap",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3802–3805 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    sort_heap(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.sort_heap_2 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3802
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "sort_heap",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3808–3809 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator>
  constexpr bool is_heap(RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.is_heap_1 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3808
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .bool,
      name := "is_heap",
      params := [.p (.n "RandomAccessIterator") "first", .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3810–3812 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator, class Compare>
  constexpr bool is_heap(RandomAccessIterator first, RandomAccessIterator last,
                         Compare comp);
``` -/
def Syn.std.is_heap_2 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3810
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .bool,
      name := "is_heap",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3813–3815 (namespace `std`; specified in [alg.heap.operations]):
```
template<class ExecutionPolicy, class RandomAccessIterator>
  bool is_heap(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
               RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.is_heap_3 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3813
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator"],
      ret := .bool,
      name := "is_heap",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3816–3819 (namespace `std`; specified in [alg.heap.operations]):
```
template<class ExecutionPolicy, class RandomAccessIterator, class Compare>
  bool is_heap(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
               RandomAccessIterator first, RandomAccessIterator last,
               Compare comp);
``` -/
def Syn.std.is_heap_4 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3816
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator", .cls "Compare"],
      ret := .bool,
      name := "is_heap",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3822–3824 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  constexpr bool is_heap(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.is_heap_1 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3822
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "is_heap",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3825–3827 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  constexpr bool is_heap(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.is_heap_2 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3825
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "is_heap",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3829–3833 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  bool is_heap(Ep&& exec, I first, S last, Comp comp = {},
               Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_heap_3 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3829
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .bool,
      name := "is_heap",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3834–3836 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  bool is_heap(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_heap_4 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3834
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .bool,
      name := "is_heap",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3839–3841 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator>
  constexpr RandomAccessIterator
    is_heap_until(RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.is_heap_until_1 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3839
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .n "RandomAccessIterator",
      name := "is_heap_until",
      params := [.p (.n "RandomAccessIterator") "first", .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3842–3845 (namespace `std`; specified in [alg.heap.operations]):
```
template<class RandomAccessIterator, class Compare>
  constexpr RandomAccessIterator
    is_heap_until(RandomAccessIterator first, RandomAccessIterator last,
                  Compare comp);
``` -/
def Syn.std.is_heap_until_2 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3842
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "RandomAccessIterator",
      name := "is_heap_until",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3846–3849 (namespace `std`; specified in [alg.heap.operations]):
```
template<class ExecutionPolicy, class RandomAccessIterator>
  RandomAccessIterator
    is_heap_until(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                  RandomAccessIterator first, RandomAccessIterator last);
``` -/
def Syn.std.is_heap_until_3 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3846
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator"],
      ret := .n "RandomAccessIterator",
      name := "is_heap_until",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3850–3854 (namespace `std`; specified in [alg.heap.operations]):
```
template<class ExecutionPolicy, class RandomAccessIterator, class Compare>
  RandomAccessIterator
    is_heap_until(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                  RandomAccessIterator first, RandomAccessIterator last,
                  Compare comp);
``` -/
def Syn.std.is_heap_until_4 : Decl where
  ns := .std
  sec := "alg.heap.operations"
  line := 3850
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator", .cls "Compare"],
      ret := .n "RandomAccessIterator",
      name := "is_heap_until",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3857–3859 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  constexpr I is_heap_until(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.is_heap_until_1 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3857
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .n "I",
      name := "is_heap_until",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3860–3863 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<random_access_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  constexpr borrowed_iterator_t<R>
    is_heap_until(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.is_heap_until_2 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3860
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "is_heap_until",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3865–3869 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  I is_heap_until(Ep&& exec, I first, S last, Comp comp = {},
                  Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_heap_until_3 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3865
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .n "I",
      name := "is_heap_until",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3870–3873 (namespace `std::ranges`; specified in [alg.heap.operations]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  borrowed_iterator_t<R>
    is_heap_until(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_heap_until_4 : Decl where
  ns := .ranges
  sec := "alg.heap.operations"
  line := 3870
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "is_heap_until",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], line 3877 (namespace `std`; specified in [alg.min.max]):
```
template<class T> constexpr const T& min(const T& a, const T& b);
``` -/
def Syn.std.min_1 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3877
  entity := .function {
      tparams := [.cls "T"],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "min",
      params := [.p (.lref (.const (.n "T"))) "a", .p (.lref (.const (.n "T"))) "b"] }

/-- [algorithm.syn], lines 3878–3879 (namespace `std`; specified in [alg.min.max]):
```
template<class T, class Compare>
  constexpr const T& min(const T& a, const T& b, Compare comp);
``` -/
def Syn.std.min_2 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3878
  entity := .function {
      tparams := [.cls "T", .cls "Compare"],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "min",
      params := [
        .p (.lref (.const (.n "T"))) "a",
        .p (.lref (.const (.n "T"))) "b",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3880–3881 (namespace `std`; specified in [alg.min.max]):
```
template<class T>
  constexpr T min(initializer_list<T> t);
``` -/
def Syn.std.min_3 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3880
  entity := .function {
      tparams := [.cls "T"],
      constexpr := true,
      ret := .n "T",
      name := "min",
      params := [.p (.a "initializer_list" [.n "T"]) "t"] }

/-- [algorithm.syn], lines 3882–3883 (namespace `std`; specified in [alg.min.max]):
```
template<class T, class Compare>
  constexpr T min(initializer_list<T> t, Compare comp);
``` -/
def Syn.std.min_4 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3882
  entity := .function {
      tparams := [.cls "T", .cls "Compare"],
      constexpr := true,
      ret := .n "T",
      name := "min",
      params := [.p (.a "initializer_list" [.n "T"]) "t", .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3886–3888 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<class T, class Proj = identity,
         indirect_strict_weak_order<projected<const T*, Proj>> Comp = ranges::less>
  constexpr const T& min(const T& a, const T& b, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.min_1 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3886
  entity := .function {
      tparams := [
        .cls "T",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.ptr (.const (.n "T")), .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "min",
      params := [
        .p (.lref (.const (.n "T"))) "a",
        .p (.lref (.const (.n "T"))) "b",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3889–3891 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<copyable T, class Proj = identity,
         indirect_strict_weak_order<projected<const T*, Proj>> Comp = ranges::less>
  constexpr T min(initializer_list<T> r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.min_2 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3889
  entity := .function {
      tparams := [
        .con "copyable" [] "T",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.ptr (.const (.n "T")), .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .n "T",
      name := "min",
      params := [.p (.a "initializer_list" [.n "T"]) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3892–3896 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<input_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  requires indirectly_copyable_storable<iterator_t<R>, range_value_t<R>*>
  constexpr range_value_t<R>
    min(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.min_3 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3892
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      requiresClause := some (.atom "indirectly_copyable_storable" false [.a "iterator_t" [.n "R"], .ptr (.a "range_value_t" [.n "R"])]),
      constexpr := true,
      ret := .a "range_value_t" [.n "R"],
      name := "min",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3897–3901 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  requires indirectly_copyable_storable<iterator_t<R>, range_value_t<R>*>
  range_value_t<R>
    min(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.min_4 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3897
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      requiresClause := some (.atom "indirectly_copyable_storable" false [.a "iterator_t" [.n "R"], .ptr (.a "range_value_t" [.n "R"])]),
      ret := .a "range_value_t" [.n "R"],
      name := "min",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], line 3904 (namespace `std`; specified in [alg.min.max]):
```
template<class T> constexpr const T& max(const T& a, const T& b);
``` -/
def Syn.std.max_1 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3904
  entity := .function {
      tparams := [.cls "T"],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "max",
      params := [.p (.lref (.const (.n "T"))) "a", .p (.lref (.const (.n "T"))) "b"] }

/-- [algorithm.syn], lines 3905–3906 (namespace `std`; specified in [alg.min.max]):
```
template<class T, class Compare>
  constexpr const T& max(const T& a, const T& b, Compare comp);
``` -/
def Syn.std.max_2 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3905
  entity := .function {
      tparams := [.cls "T", .cls "Compare"],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "max",
      params := [
        .p (.lref (.const (.n "T"))) "a",
        .p (.lref (.const (.n "T"))) "b",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3907–3908 (namespace `std`; specified in [alg.min.max]):
```
template<class T>
  constexpr T max(initializer_list<T> t);
``` -/
def Syn.std.max_3 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3907
  entity := .function {
      tparams := [.cls "T"],
      constexpr := true,
      ret := .n "T",
      name := "max",
      params := [.p (.a "initializer_list" [.n "T"]) "t"] }

/-- [algorithm.syn], lines 3909–3910 (namespace `std`; specified in [alg.min.max]):
```
template<class T, class Compare>
  constexpr T max(initializer_list<T> t, Compare comp);
``` -/
def Syn.std.max_4 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3909
  entity := .function {
      tparams := [.cls "T", .cls "Compare"],
      constexpr := true,
      ret := .n "T",
      name := "max",
      params := [.p (.a "initializer_list" [.n "T"]) "t", .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3913–3915 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<class T, class Proj = identity,
         indirect_strict_weak_order<projected<const T*, Proj>> Comp = ranges::less>
  constexpr const T& max(const T& a, const T& b, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.max_1 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3913
  entity := .function {
      tparams := [
        .cls "T",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.ptr (.const (.n "T")), .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "max",
      params := [
        .p (.lref (.const (.n "T"))) "a",
        .p (.lref (.const (.n "T"))) "b",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3916–3918 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<copyable T, class Proj = identity,
         indirect_strict_weak_order<projected<const T*, Proj>> Comp = ranges::less>
  constexpr T max(initializer_list<T> r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.max_2 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3916
  entity := .function {
      tparams := [
        .con "copyable" [] "T",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.ptr (.const (.n "T")), .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .n "T",
      name := "max",
      params := [.p (.a "initializer_list" [.n "T"]) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3919–3923 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<input_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  requires indirectly_copyable_storable<iterator_t<R>, range_value_t<R>*>
  constexpr range_value_t<R>
    max(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.max_3 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3919
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      requiresClause := some (.atom "indirectly_copyable_storable" false [.a "iterator_t" [.n "R"], .ptr (.a "range_value_t" [.n "R"])]),
      constexpr := true,
      ret := .a "range_value_t" [.n "R"],
      name := "max",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3924–3928 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  requires indirectly_copyable_storable<iterator_t<R>, range_value_t<R>*>
  range_value_t<R>
    max(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.max_4 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3924
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      requiresClause := some (.atom "indirectly_copyable_storable" false [.a "iterator_t" [.n "R"], .ptr (.a "range_value_t" [.n "R"])]),
      ret := .a "range_value_t" [.n "R"],
      name := "max",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], line 3931 (namespace `std`; specified in [alg.min.max]):
```
template<class T> constexpr pair<const T&, const T&> minmax(const T& a, const T& b);
``` -/
def Syn.std.minmax_1 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3931
  entity := .function {
      tparams := [.cls "T"],
      constexpr := true,
      ret := .a "pair" [.lref (.const (.n "T")), .lref (.const (.n "T"))],
      name := "minmax",
      params := [.p (.lref (.const (.n "T"))) "a", .p (.lref (.const (.n "T"))) "b"] }

/-- [algorithm.syn], lines 3932–3933 (namespace `std`; specified in [alg.min.max]):
```
template<class T, class Compare>
  constexpr pair<const T&, const T&> minmax(const T& a, const T& b, Compare comp);
``` -/
def Syn.std.minmax_2 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3932
  entity := .function {
      tparams := [.cls "T", .cls "Compare"],
      constexpr := true,
      ret := .a "pair" [.lref (.const (.n "T")), .lref (.const (.n "T"))],
      name := "minmax",
      params := [
        .p (.lref (.const (.n "T"))) "a",
        .p (.lref (.const (.n "T"))) "b",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3934–3935 (namespace `std`; specified in [alg.min.max]):
```
template<class T>
  constexpr pair<T, T> minmax(initializer_list<T> t);
``` -/
def Syn.std.minmax_3 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3934
  entity := .function {
      tparams := [.cls "T"],
      constexpr := true,
      ret := .a "pair" [.n "T", .n "T"],
      name := "minmax",
      params := [.p (.a "initializer_list" [.n "T"]) "t"] }

/-- [algorithm.syn], lines 3936–3937 (namespace `std`; specified in [alg.min.max]):
```
template<class T, class Compare>
  constexpr pair<T, T> minmax(initializer_list<T> t, Compare comp);
``` -/
def Syn.std.minmax_4 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3936
  entity := .function {
      tparams := [.cls "T", .cls "Compare"],
      constexpr := true,
      ret := .a "pair" [.n "T", .n "T"],
      name := "minmax",
      params := [.p (.a "initializer_list" [.n "T"]) "t", .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3940–3941 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<class T>
  using minmax_result = min_max_result<T>;
``` -/
def Syn.ranges.minmax_result : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3940
  entity := .aliasTemplate [.cls "T"] "minmax_result" (.a "min_max_result" [.n "T"])

/-- [algorithm.syn], lines 3943–3946 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<class T, class Proj = identity,
         indirect_strict_weak_order<projected<const T*, Proj>> Comp = ranges::less>
  constexpr minmax_result<const T&>
    minmax(const T& a, const T& b, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.minmax_1 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3943
  entity := .function {
      tparams := [
        .cls "T",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.ptr (.const (.n "T")), .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "minmax_result" [.lref (.const (.n "T"))],
      name := "minmax",
      params := [
        .p (.lref (.const (.n "T"))) "a",
        .p (.lref (.const (.n "T"))) "b",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3947–3950 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<copyable T, class Proj = identity,
         indirect_strict_weak_order<projected<const T*, Proj>> Comp = ranges::less>
  constexpr minmax_result<T>
    minmax(initializer_list<T> r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.minmax_2 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3947
  entity := .function {
      tparams := [
        .con "copyable" [] "T",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.ptr (.const (.n "T")), .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "minmax_result" [.n "T"],
      name := "minmax",
      params := [.p (.a "initializer_list" [.n "T"]) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3951–3955 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<input_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  requires indirectly_copyable_storable<iterator_t<R>, range_value_t<R>*>
  constexpr minmax_result<range_value_t<R>>
    minmax(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.minmax_3 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3951
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      requiresClause := some (.atom "indirectly_copyable_storable" false [.a "iterator_t" [.n "R"], .ptr (.a "range_value_t" [.n "R"])]),
      constexpr := true,
      ret := .a "minmax_result" [.a "range_value_t" [.n "R"]],
      name := "minmax",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3956–3960 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  requires indirectly_copyable_storable<iterator_t<R>, range_value_t<R>*>
  minmax_result<range_value_t<R>>
    minmax(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.minmax_4 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3956
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      requiresClause := some (.atom "indirectly_copyable_storable" false [.a "iterator_t" [.n "R"], .ptr (.a "range_value_t" [.n "R"])]),
      ret := .a "minmax_result" [.a "range_value_t" [.n "R"]],
      name := "minmax",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3963–3964 (namespace `std`; specified in [alg.min.max]):
```
template<class ForwardIterator>
  constexpr ForwardIterator min_element(ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.min_element_1 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3963
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "min_element",
      params := [.p (.n "ForwardIterator") "first", .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 3965–3967 (namespace `std`; specified in [alg.min.max]):
```
template<class ForwardIterator, class Compare>
  constexpr ForwardIterator min_element(ForwardIterator first, ForwardIterator last,
                                        Compare comp);
``` -/
def Syn.std.min_element_2 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3965
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "min_element",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3968–3970 (namespace `std`; specified in [alg.min.max]):
```
template<class ExecutionPolicy, class ForwardIterator>
  ForwardIterator min_element(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                              ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.min_element_3 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3968
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "min_element",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 3971–3974 (namespace `std`; specified in [alg.min.max]):
```
template<class ExecutionPolicy, class ForwardIterator, class Compare>
  ForwardIterator min_element(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                              ForwardIterator first, ForwardIterator last,
                              Compare comp);
``` -/
def Syn.std.min_element_4 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3971
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Compare"],
      ret := .n "ForwardIterator",
      name := "min_element",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3977–3979 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  constexpr I min_element(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.min_element_1 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3977
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .n "I",
      name := "min_element",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn]: the declarations of part 13 of the synopsis, in the order
the draft lists them. -/
def Syn.part13 : List Decl := [
  Syn.ranges.pop_heap_2,
  Syn.std.make_heap_1,
  Syn.std.make_heap_2,
  Syn.ranges.make_heap_1,
  Syn.ranges.make_heap_2,
  Syn.std.sort_heap_1,
  Syn.std.sort_heap_2,
  Syn.ranges.sort_heap_1,
  Syn.ranges.sort_heap_2,
  Syn.std.is_heap_1,
  Syn.std.is_heap_2,
  Syn.std.is_heap_3,
  Syn.std.is_heap_4,
  Syn.ranges.is_heap_1,
  Syn.ranges.is_heap_2,
  Syn.ranges.is_heap_3,
  Syn.ranges.is_heap_4,
  Syn.std.is_heap_until_1,
  Syn.std.is_heap_until_2,
  Syn.std.is_heap_until_3,
  Syn.std.is_heap_until_4,
  Syn.ranges.is_heap_until_1,
  Syn.ranges.is_heap_until_2,
  Syn.ranges.is_heap_until_3,
  Syn.ranges.is_heap_until_4,
  Syn.std.min_1,
  Syn.std.min_2,
  Syn.std.min_3,
  Syn.std.min_4,
  Syn.ranges.min_1,
  Syn.ranges.min_2,
  Syn.ranges.min_3,
  Syn.ranges.min_4,
  Syn.std.max_1,
  Syn.std.max_2,
  Syn.std.max_3,
  Syn.std.max_4,
  Syn.ranges.max_1,
  Syn.ranges.max_2,
  Syn.ranges.max_3,
  Syn.ranges.max_4,
  Syn.std.minmax_1,
  Syn.std.minmax_2,
  Syn.std.minmax_3,
  Syn.std.minmax_4,
  Syn.ranges.minmax_result,
  Syn.ranges.minmax_1,
  Syn.ranges.minmax_2,
  Syn.ranges.minmax_3,
  Syn.ranges.minmax_4,
  Syn.std.min_element_1,
  Syn.std.min_element_2,
  Syn.std.min_element_3,
  Syn.std.min_element_4,
  Syn.ranges.min_element_1]

end CppStd.Algorithms.Part02
