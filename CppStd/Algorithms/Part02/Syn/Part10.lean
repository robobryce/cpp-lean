import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 10 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 3014–3016 (namespace `std::ranges`; specified in [alg.sort]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  constexpr I is_sorted_until(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.is_sorted_until_1 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 3014
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .n "I",
      name := "is_sorted_until",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3017–3020 (namespace `std::ranges`; specified in [alg.sort]):
```
template<forward_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  constexpr borrowed_iterator_t<R>
    is_sorted_until(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.is_sorted_until_2 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 3017
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "is_sorted_until",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3022–3026 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  I is_sorted_until(Ep&& exec, I first, S last, Comp comp = {},
                    Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_sorted_until_3 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 3022
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .n "I",
      name := "is_sorted_until",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3027–3030 (namespace `std::ranges`; specified in [alg.sort]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  borrowed_iterator_t<R>
    is_sorted_until(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_sorted_until_4 : Decl where
  ns := .ranges
  sec := "alg.sort"
  line := 3027
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "is_sorted_until",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3034–3036 (namespace `std`; specified in [alg.nth.element]):
```
template<class RandomAccessIterator>
  constexpr void nth_element(RandomAccessIterator first, RandomAccessIterator nth,
                             RandomAccessIterator last);
``` -/
def Syn.std.nth_element_1 : Decl where
  ns := .std
  sec := "alg.nth.element"
  line := 3034
  entity := .function {
      tparams := [.cls "RandomAccessIterator"],
      constexpr := true,
      ret := .void,
      name := "nth_element",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "nth",
        .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3037–3039 (namespace `std`; specified in [alg.nth.element]):
```
template<class RandomAccessIterator, class Compare>
  constexpr void nth_element(RandomAccessIterator first, RandomAccessIterator nth,
                             RandomAccessIterator last, Compare comp);
``` -/
def Syn.std.nth_element_2 : Decl where
  ns := .std
  sec := "alg.nth.element"
  line := 3037
  entity := .function {
      tparams := [.cls "RandomAccessIterator", .cls "Compare"],
      constexpr := true,
      ret := .void,
      name := "nth_element",
      params := [
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "nth",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3040–3043 (namespace `std`; specified in [alg.nth.element]):
```
template<class ExecutionPolicy, class RandomAccessIterator>
  void nth_element(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                   RandomAccessIterator first, RandomAccessIterator nth,
                   RandomAccessIterator last);
``` -/
def Syn.std.nth_element_3 : Decl where
  ns := .std
  sec := "alg.nth.element"
  line := 3040
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator"],
      ret := .void,
      name := "nth_element",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "nth",
        .p (.n "RandomAccessIterator") "last"] }

/-- [algorithm.syn], lines 3044–3047 (namespace `std`; specified in [alg.nth.element]):
```
template<class ExecutionPolicy, class RandomAccessIterator, class Compare>
  void nth_element(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                   RandomAccessIterator first, RandomAccessIterator nth,
                   RandomAccessIterator last, Compare comp);
``` -/
def Syn.std.nth_element_4 : Decl where
  ns := .std
  sec := "alg.nth.element"
  line := 3044
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "RandomAccessIterator", .cls "Compare"],
      ret := .void,
      name := "nth_element",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "RandomAccessIterator") "first",
        .p (.n "RandomAccessIterator") "nth",
        .p (.n "RandomAccessIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3050–3054 (namespace `std::ranges`; specified in [alg.nth.element]):
```
template<random_access_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr I
    nth_element(I first, I nth, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.nth_element_1 : Decl where
  ns := .ranges
  sec := "alg.nth.element"
  line := 3050
  entity := .function {
      tparams := [
        .con "random_access_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .n "I",
      name := "nth_element",
      params := [
        .p (.n "I") "first",
        .p (.n "I") "nth",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3055–3058 (namespace `std::ranges`; specified in [alg.nth.element]):
```
template<random_access_range R, class Comp = ranges::less, class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr borrowed_iterator_t<R>
    nth_element(R&& r, iterator_t<R> nth, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.nth_element_2 : Decl where
  ns := .ranges
  sec := "alg.nth.element"
  line := 3055
  entity := .function {
      tparams := [
        .con "random_access_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "nth_element",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.a "iterator_t" [.n "R"]) "nth",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3060–3064 (namespace `std::ranges`; specified in [alg.nth.element]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Comp = ranges::less, class Proj = identity>
  requires sortable<I, Comp, Proj>
  I nth_element(Ep&& exec, I first, I nth, S last, Comp comp = {},
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.nth_element_3 : Decl where
  ns := .ranges
  sec := "alg.nth.element"
  line := 3060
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
      name := "nth_element",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "I") "nth",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3065–3070 (namespace `std::ranges`; specified in [alg.nth.element]):
```
template<execution-policy Ep, sized-random-access-range R, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  borrowed_iterator_t<R>
    nth_element(Ep&& exec, R&& r, iterator_t<R> nth, Comp comp = {},
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.nth_element_4 : Decl where
  ns := .ranges
  sec := "alg.nth.element"
  line := 3065
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "nth_element",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.a "iterator_t" [.n "R"]) "nth",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3074–3077 (namespace `std`; specified in [alg.binary.search]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type>
  constexpr ForwardIterator
    lower_bound(ForwardIterator first, ForwardIterator last,
                const T& value);
``` -/
def Syn.std.lower_bound_1 : Decl where
  ns := .std
  sec := "alg.binary.search"
  line := 3074
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "lower_bound",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 3078–3082 (namespace `std`; specified in [alg.binary.search]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type,
         class Compare>
  constexpr ForwardIterator
    lower_bound(ForwardIterator first, ForwardIterator last,
                const T& value, Compare comp);
``` -/
def Syn.std.lower_bound_2 : Decl where
  ns := .std
  sec := "alg.binary.search"
  line := 3078
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type"),
        .cls "Compare"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "lower_bound",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3085–3089 (namespace `std::ranges`; specified in [alg.binary.search]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>,
         indirect_strict_weak_order<const T*, projected<I, Proj>> Comp = ranges::less>
  constexpr I lower_bound(I first, S last, const T& value, Comp comp = {},
                          Proj proj = {});
``` -/
def Syn.ranges.lower_bound_1 : Decl where
  ns := .ranges
  sec := "alg.binary.search"
  line := 3085
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"]),
        .conD "indirect_strict_weak_order" [.ptr (.const (.n "T")), .a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .n "I",
      name := "lower_bound",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3090–3095 (namespace `std::ranges`; specified in [alg.binary.search]):
```
template<forward_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>,
         indirect_strict_weak_order<const T*, projected<iterator_t<R>, Proj>> Comp =
           ranges::less>
  constexpr borrowed_iterator_t<R>
    lower_bound(R&& r, const T& value, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.lower_bound_2 : Decl where
  ns := .ranges
  sec := "alg.binary.search"
  line := 3090
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"]),
        .conD "indirect_strict_weak_order" [.ptr (.const (.n "T")), .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "lower_bound",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3098–3101 (namespace `std`; specified in [alg.binary.search]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type>
  constexpr ForwardIterator
    upper_bound(ForwardIterator first, ForwardIterator last,
                const T& value);
``` -/
def Syn.std.upper_bound_1 : Decl where
  ns := .std
  sec := "alg.binary.search"
  line := 3098
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "upper_bound",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 3102–3106 (namespace `std`; specified in [alg.binary.search]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type,
         class Compare>
  constexpr ForwardIterator
    upper_bound(ForwardIterator first, ForwardIterator last,
                const T& value, Compare comp);
``` -/
def Syn.std.upper_bound_2 : Decl where
  ns := .std
  sec := "alg.binary.search"
  line := 3102
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type"),
        .cls "Compare"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "upper_bound",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3109–3112 (namespace `std::ranges`; specified in [alg.binary.search]). The draft omits the comma after the template parameter `T` (line 3111); the declaration is recorded with the comma, as the parallel overload at line 3122 has it:
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>
         indirect_strict_weak_order<const T*, projected<I, Proj>> Comp = ranges::less>
  constexpr I upper_bound(I first, S last, const T& value, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.upper_bound_1 : Decl where
  ns := .ranges
  sec := "alg.binary.search"
  line := 3109
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"]),
        .conD "indirect_strict_weak_order" [.ptr (.const (.n "T")), .a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .n "I",
      name := "upper_bound",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3113–3118 (namespace `std::ranges`; specified in [alg.binary.search]):
```
template<forward_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>,
         indirect_strict_weak_order<const T*, projected<iterator_t<R>, Proj>> Comp =
           ranges::less>
  constexpr borrowed_iterator_t<R>
    upper_bound(R&& r, const T& value, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.upper_bound_2 : Decl where
  ns := .ranges
  sec := "alg.binary.search"
  line := 3113
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"]),
        .conD "indirect_strict_weak_order" [.ptr (.const (.n "T")), .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "upper_bound",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3121–3124 (namespace `std`; specified in [alg.binary.search]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type>
  constexpr pair<ForwardIterator, ForwardIterator>
    equal_range(ForwardIterator first, ForwardIterator last,
                const T& value);
``` -/
def Syn.std.equal_range_1 : Decl where
  ns := .std
  sec := "alg.binary.search"
  line := 3121
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      constexpr := true,
      ret := .a "pair" [.n "ForwardIterator", .n "ForwardIterator"],
      name := "equal_range",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 3125–3129 (namespace `std`; specified in [alg.binary.search]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type,
         class Compare>
  constexpr pair<ForwardIterator, ForwardIterator>
    equal_range(ForwardIterator first, ForwardIterator last,
                const T& value, Compare comp);
``` -/
def Syn.std.equal_range_2 : Decl where
  ns := .std
  sec := "alg.binary.search"
  line := 3125
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type"),
        .cls "Compare"],
      constexpr := true,
      ret := .a "pair" [.n "ForwardIterator", .n "ForwardIterator"],
      name := "equal_range",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3132–3136 (namespace `std::ranges`; specified in [alg.binary.search]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>,
         indirect_strict_weak_order<const T*, projected<I, Proj>> Comp = ranges::less>
  constexpr subrange<I>
    equal_range(I first, S last, const T& value, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.equal_range_1 : Decl where
  ns := .ranges
  sec := "alg.binary.search"
  line := 3132
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"]),
        .conD "indirect_strict_weak_order" [.ptr (.const (.n "T")), .a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "equal_range",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3137–3142 (namespace `std::ranges`; specified in [alg.binary.search]):
```
template<forward_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>,
         indirect_strict_weak_order<const T*, projected<iterator_t<R>, Proj>> Comp =
           ranges::less>
  constexpr borrowed_subrange_t<R>
    equal_range(R&& r, const T& value, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.equal_range_2 : Decl where
  ns := .ranges
  sec := "alg.binary.search"
  line := 3137
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"]),
        .conD "indirect_strict_weak_order" [.ptr (.const (.n "T")), .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "equal_range",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3145–3148 (namespace `std`; specified in [alg.binary.search]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type>
  constexpr bool
    binary_search(ForwardIterator first, ForwardIterator last,
                  const T& value);
``` -/
def Syn.std.binary_search_1 : Decl where
  ns := .std
  sec := "alg.binary.search"
  line := 3145
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      constexpr := true,
      ret := .bool,
      name := "binary_search",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 3149–3153 (namespace `std`; specified in [alg.binary.search]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type,
         class Compare>
  constexpr bool
    binary_search(ForwardIterator first, ForwardIterator last,
                  const T& value, Compare comp);
``` -/
def Syn.std.binary_search_2 : Decl where
  ns := .std
  sec := "alg.binary.search"
  line := 3149
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type"),
        .cls "Compare"],
      constexpr := true,
      ret := .bool,
      name := "binary_search",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 3156–3160 (namespace `std::ranges`; specified in [alg.binary.search]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>,
         indirect_strict_weak_order<const T*, projected<I, Proj>> Comp = ranges::less>
  constexpr bool binary_search(I first, S last, const T& value, Comp comp = {},
                               Proj proj = {});
``` -/
def Syn.ranges.binary_search_1 : Decl where
  ns := .ranges
  sec := "alg.binary.search"
  line := 3156
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"]),
        .conD "indirect_strict_weak_order" [.ptr (.const (.n "T")), .a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "binary_search",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3161–3166 (namespace `std::ranges`; specified in [alg.binary.search]):
```
template<forward_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>,
         indirect_strict_weak_order<const T*, projected<iterator_t<R>, Proj>> Comp =
           ranges::less>
  constexpr bool binary_search(R&& r, const T& value, Comp comp = {},
                               Proj proj = {});
``` -/
def Syn.ranges.binary_search_2 : Decl where
  ns := .ranges
  sec := "alg.binary.search"
  line := 3161
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"]),
        .conD "indirect_strict_weak_order" [.ptr (.const (.n "T")), .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "binary_search",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3170–3171 (namespace `std`; specified in [alg.partitions]):
```
template<class InputIterator, class Predicate>
  constexpr bool is_partitioned(InputIterator first, InputIterator last, Predicate pred);
``` -/
def Syn.std.is_partitioned_1 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3170
  entity := .function {
      tparams := [.cls "InputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .bool,
      name := "is_partitioned",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3172–3174 (namespace `std`; specified in [alg.partitions]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  bool is_partitioned(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                      ForwardIterator first, ForwardIterator last, Predicate pred);
``` -/
def Syn.std.is_partitioned_2 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3172
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .bool,
      name := "is_partitioned",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3177–3179 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr bool is_partitioned(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.is_partitioned_1 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3177
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .bool,
      name := "is_partitioned",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3180–3182 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<input_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr bool is_partitioned(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.is_partitioned_2 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3180
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .bool,
      name := "is_partitioned",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3184–3187 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  bool is_partitioned(Ep&& exec, I first, S last, Pred pred,
                      Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_partitioned_3 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3184
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .bool,
      name := "is_partitioned",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3188–3190 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  bool is_partitioned(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.is_partitioned_4 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3188
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .bool,
      name := "is_partitioned",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3193–3196 (namespace `std`; specified in [alg.partitions]):
```
template<class ForwardIterator, class Predicate>
  constexpr ForwardIterator partition(ForwardIterator first,
                                      ForwardIterator last,
                                      Predicate pred);
``` -/
def Syn.std.partition_1 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3193
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Predicate"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "partition",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3197–3201 (namespace `std`; specified in [alg.partitions]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  ForwardIterator partition(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                            ForwardIterator first,
                            ForwardIterator last,
                            Predicate pred);
``` -/
def Syn.std.partition_2 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3197
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .n "ForwardIterator",
      name := "partition",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3204–3207 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<permutable I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr subrange<I>
    partition(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.partition_1 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3204
  entity := .function {
      tparams := [
        .con "permutable" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "partition",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3208–3212 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<forward_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires permutable<iterator_t<R>>
  constexpr borrowed_subrange_t<R>
    partition(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.partition_2 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3208
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "partition",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3214–3218 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires permutable<I>
  subrange<I>
    partition(Ep&& exec, I first, S last, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.partition_3 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3214
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      ret := .a "subrange" [.n "I"],
      name := "partition",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3219–3223 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires permutable<iterator_t<R>>
  borrowed_subrange_t<R>
    partition(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.partition_4 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3219
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "partition",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3226–3229 (namespace `std`; specified in [alg.partitions]):
```
template<class BidirectionalIterator, class Predicate>
  constexpr BidirectionalIterator stable_partition(BidirectionalIterator first,  // hosted
                                                   BidirectionalIterator last,
                                                   Predicate pred);
``` -/
def Syn.std.stable_partition_1 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3226
  comment := .hosted
  entity := .function {
      tparams := [.cls "BidirectionalIterator", .cls "Predicate"],
      constexpr := true,
      ret := .n "BidirectionalIterator",
      name := "stable_partition",
      params := [
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3230–3234 (namespace `std`; specified in [alg.partitions]):
```
template<class ExecutionPolicy, class BidirectionalIterator, class Predicate>
  BidirectionalIterator stable_partition(ExecutionPolicy&& exec,  // hosted,
                                         BidirectionalIterator first,  // see [algorithms.parallel.overloads]
                                         BidirectionalIterator last,
                                         Predicate pred);
``` -/
def Syn.std.stable_partition_2 : Decl where
  ns := .std
  sec := "alg.partitions"
  line := 3230
  comment := .hosted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "BidirectionalIterator", .cls "Predicate"],
      ret := .n "BidirectionalIterator",
      name := "stable_partition",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 3237–3241 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<bidirectional_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  requires permutable<I>
  constexpr subrange<I> stable_partition(I first, S last, Pred pred,  // hosted
                                         Proj proj = {});
``` -/
def Syn.ranges.stable_partition_1 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3237
  comment := .hosted
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "stable_partition",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3242–3246 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<bidirectional_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires permutable<iterator_t<R>>
  constexpr borrowed_subrange_t<R> stable_partition(R&& r, Pred pred,  // hosted
                                                    Proj proj = {});
``` -/
def Syn.ranges.stable_partition_2 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3242
  comment := .hosted
  entity := .function {
      tparams := [
        .con "bidirectional_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "stable_partition",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3248–3253 (namespace `std::ranges`; specified in [alg.partitions]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires permutable<I>
  subrange<I>
    stable_partition(Ep&& exec, I first, S last, Pred pred,
                     Proj proj = {});  // hosted
``` -/
def Syn.ranges.stable_partition_3 : Decl where
  ns := .ranges
  sec := "alg.partitions"
  line := 3248
  comment := .hosted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      ret := .a "subrange" [.n "I"],
      name := "stable_partition",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn]: the declarations of part 10 of the synopsis, in the order
the draft lists them. -/
def Syn.part10 : List Decl := [
  Syn.ranges.is_sorted_until_1,
  Syn.ranges.is_sorted_until_2,
  Syn.ranges.is_sorted_until_3,
  Syn.ranges.is_sorted_until_4,
  Syn.std.nth_element_1,
  Syn.std.nth_element_2,
  Syn.std.nth_element_3,
  Syn.std.nth_element_4,
  Syn.ranges.nth_element_1,
  Syn.ranges.nth_element_2,
  Syn.ranges.nth_element_3,
  Syn.ranges.nth_element_4,
  Syn.std.lower_bound_1,
  Syn.std.lower_bound_2,
  Syn.ranges.lower_bound_1,
  Syn.ranges.lower_bound_2,
  Syn.std.upper_bound_1,
  Syn.std.upper_bound_2,
  Syn.ranges.upper_bound_1,
  Syn.ranges.upper_bound_2,
  Syn.std.equal_range_1,
  Syn.std.equal_range_2,
  Syn.ranges.equal_range_1,
  Syn.ranges.equal_range_2,
  Syn.std.binary_search_1,
  Syn.std.binary_search_2,
  Syn.ranges.binary_search_1,
  Syn.ranges.binary_search_2,
  Syn.std.is_partitioned_1,
  Syn.std.is_partitioned_2,
  Syn.ranges.is_partitioned_1,
  Syn.ranges.is_partitioned_2,
  Syn.ranges.is_partitioned_3,
  Syn.ranges.is_partitioned_4,
  Syn.std.partition_1,
  Syn.std.partition_2,
  Syn.ranges.partition_1,
  Syn.ranges.partition_2,
  Syn.ranges.partition_3,
  Syn.ranges.partition_4,
  Syn.std.stable_partition_1,
  Syn.std.stable_partition_2,
  Syn.ranges.stable_partition_1,
  Syn.ranges.stable_partition_2,
  Syn.ranges.stable_partition_3]

end CppStd.Algorithms.Part02
