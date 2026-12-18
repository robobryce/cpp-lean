import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 14 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 3980–3983 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<forward_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  constexpr borrowed_iterator_t<R>
    min_element(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.min_element_2 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3980
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "min_element",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3985–3989 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  I min_element(Ep&& exec, I first, S last, Comp comp = {},
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.min_element_3 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3985
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .n "I",
      name := "min_element",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3990–3994 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, sized-random-access-range R,
         class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  borrowed_iterator_t<R>
    min_element(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.min_element_4 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 3990
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "min_element",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 3997–3998 (namespace `std`; specified in [alg.min.max]):
```
template<class ForwardIterator>
  constexpr ForwardIterator max_element(ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.max_element_1 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3997
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "max_element",
      params := [.p (.n "ForwardIterator") "first", .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 3999–4001 (namespace `std`; specified in [alg.min.max]):
```
template<class ForwardIterator, class Compare>
  constexpr ForwardIterator max_element(ForwardIterator first, ForwardIterator last,
                                        Compare comp);
``` -/
def Syn.std.max_element_2 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 3999
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Compare"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "max_element",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4002–4004 (namespace `std`; specified in [alg.min.max]):
```
template<class ExecutionPolicy, class ForwardIterator>
  ForwardIterator max_element(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                              ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.max_element_3 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 4002
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "max_element",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 4005–4008 (namespace `std`; specified in [alg.min.max]):
```
template<class ExecutionPolicy, class ForwardIterator, class Compare>
  ForwardIterator max_element(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                              ForwardIterator first, ForwardIterator last,
                              Compare comp);
``` -/
def Syn.std.max_element_4 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 4005
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Compare"],
      ret := .n "ForwardIterator",
      name := "max_element",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4011–4013 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  constexpr I max_element(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.max_element_1 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4011
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .n "I",
      name := "max_element",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4014–4017 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<forward_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  constexpr borrowed_iterator_t<R>
    max_element(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.max_element_2 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4014
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "max_element",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4019–4023 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  I max_element(Ep&& exec, I first, S last, Comp comp = {},
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.max_element_3 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4019
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .n "I",
      name := "max_element",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4024–4028 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, sized-random-access-range R,
         class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  borrowed_iterator_t<R>
    max_element(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.max_element_4 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4024
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "max_element",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4031–4033 (namespace `std`; specified in [alg.min.max]):
```
template<class ForwardIterator>
  constexpr pair<ForwardIterator, ForwardIterator>
    minmax_element(ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.minmax_element_1 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 4031
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .a "pair" [.n "ForwardIterator", .n "ForwardIterator"],
      name := "minmax_element",
      params := [.p (.n "ForwardIterator") "first", .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 4034–4036 (namespace `std`; specified in [alg.min.max]):
```
template<class ForwardIterator, class Compare>
  constexpr pair<ForwardIterator, ForwardIterator>
    minmax_element(ForwardIterator first, ForwardIterator last, Compare comp);
``` -/
def Syn.std.minmax_element_2 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 4034
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Compare"],
      constexpr := true,
      ret := .a "pair" [.n "ForwardIterator", .n "ForwardIterator"],
      name := "minmax_element",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4037–4040 (namespace `std`; specified in [alg.min.max]):
```
template<class ExecutionPolicy, class ForwardIterator>
  pair<ForwardIterator, ForwardIterator>
    minmax_element(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                   ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.minmax_element_3 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 4037
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .a "pair" [.n "ForwardIterator", .n "ForwardIterator"],
      name := "minmax_element",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 4041–4044 (namespace `std`; specified in [alg.min.max]):
```
template<class ExecutionPolicy, class ForwardIterator, class Compare>
  pair<ForwardIterator, ForwardIterator>
    minmax_element(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                   ForwardIterator first, ForwardIterator last, Compare comp);
``` -/
def Syn.std.minmax_element_4 : Decl where
  ns := .std
  sec := "alg.min.max"
  line := 4041
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Compare"],
      ret := .a "pair" [.n "ForwardIterator", .n "ForwardIterator"],
      name := "minmax_element",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4047–4048 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<class I>
  using minmax_element_result = min_max_result<I>;
``` -/
def Syn.ranges.minmax_element_result : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4047
  entity := .aliasTemplate [.cls "I"] "minmax_element_result" (.a "min_max_result" [.n "I"])

/-- [algorithm.syn], lines 4050–4053 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  constexpr minmax_element_result<I>
    minmax_element(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.minmax_element_1 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4050
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "minmax_element_result" [.n "I"],
      name := "minmax_element",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4054–4057 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<forward_range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  constexpr minmax_element_result<borrowed_iterator_t<R>>
    minmax_element(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.minmax_element_2 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4054
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .a "minmax_element_result" [.a "borrowed_iterator_t" [.n "R"]],
      name := "minmax_element",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4059–4064 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_strict_weak_order<projected<I, Proj>> Comp = ranges::less>
  minmax_element_result<I>
    minmax_element(Ep&& exec, I first, S last, Comp comp = {},
                   Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.minmax_element_3 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4059
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.n "I", .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .a "minmax_element_result" [.n "I"],
      name := "minmax_element",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4065–4068 (namespace `std::ranges`; specified in [alg.min.max]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_strict_weak_order<projected<iterator_t<R>, Proj>> Comp = ranges::less>
  minmax_element_result<borrowed_iterator_t<R>>
    minmax_element(Ep&& exec, R&& r, Comp comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.minmax_element_4 : Decl where
  ns := .ranges
  sec := "alg.min.max"
  line := 4065
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      ret := .a "minmax_element_result" [.a "borrowed_iterator_t" [.n "R"]],
      name := "minmax_element",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4072–4073 (namespace `std`; specified in [alg.clamp]):
```
template<class T>
  constexpr const T& clamp(const T& v, const T& lo, const T& hi);
``` -/
def Syn.std.clamp_1 : Decl where
  ns := .std
  sec := "alg.clamp"
  line := 4072
  entity := .function {
      tparams := [.cls "T"],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "clamp",
      params := [
        .p (.lref (.const (.n "T"))) "v",
        .p (.lref (.const (.n "T"))) "lo",
        .p (.lref (.const (.n "T"))) "hi"] }

/-- [algorithm.syn], lines 4074–4075 (namespace `std`; specified in [alg.clamp]):
```
template<class T, class Compare>
  constexpr const T& clamp(const T& v, const T& lo, const T& hi, Compare comp);
``` -/
def Syn.std.clamp_2 : Decl where
  ns := .std
  sec := "alg.clamp"
  line := 4074
  entity := .function {
      tparams := [.cls "T", .cls "Compare"],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "clamp",
      params := [
        .p (.lref (.const (.n "T"))) "v",
        .p (.lref (.const (.n "T"))) "lo",
        .p (.lref (.const (.n "T"))) "hi",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4078–4081 (namespace `std::ranges`; specified in [alg.clamp]):
```
template<class T, class Proj = identity,
         indirect_strict_weak_order<projected<const T*, Proj>> Comp = ranges::less>
  constexpr const T&
    clamp(const T& v, const T& lo, const T& hi, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.clamp_1 : Decl where
  ns := .ranges
  sec := "alg.clamp"
  line := 4078
  entity := .function {
      tparams := [
        .cls "T",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.ptr (.const (.n "T")), .n "Proj"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .lref (.const (.n "T")),
      name := "clamp",
      params := [
        .p (.lref (.const (.n "T"))) "v",
        .p (.lref (.const (.n "T"))) "lo",
        .p (.lref (.const (.n "T"))) "hi",
        .d (.n "Comp") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4085–4088 (namespace `std`; specified in [alg.lex.comparison]):
```
template<class InputIterator1, class InputIterator2>
  constexpr bool
    lexicographical_compare(InputIterator1 first1, InputIterator1 last1,
                            InputIterator2 first2, InputIterator2 last2);
``` -/
def Syn.std.lexicographical_compare_1 : Decl where
  ns := .std
  sec := "alg.lex.comparison"
  line := 4085
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2"],
      constexpr := true,
      ret := .bool,
      name := "lexicographical_compare",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2"] }

/-- [algorithm.syn], lines 4089–4093 (namespace `std`; specified in [alg.lex.comparison]):
```
template<class InputIterator1, class InputIterator2, class Compare>
  constexpr bool
    lexicographical_compare(InputIterator1 first1, InputIterator1 last1,
                            InputIterator2 first2, InputIterator2 last2,
                            Compare comp);
``` -/
def Syn.std.lexicographical_compare_2 : Decl where
  ns := .std
  sec := "alg.lex.comparison"
  line := 4089
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "Compare"],
      constexpr := true,
      ret := .bool,
      name := "lexicographical_compare",
      params := [
        .p (.n "InputIterator1") "first1",
        .p (.n "InputIterator1") "last1",
        .p (.n "InputIterator2") "first2",
        .p (.n "InputIterator2") "last2",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4094–4098 (namespace `std`; specified in [alg.lex.comparison]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  bool
    lexicographical_compare(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                            ForwardIterator1 first1, ForwardIterator1 last1,
                            ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.lexicographical_compare_3 : Decl where
  ns := .std
  sec := "alg.lex.comparison"
  line := 4094
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .bool,
      name := "lexicographical_compare",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 4099–4105 (namespace `std`; specified in [alg.lex.comparison]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class Compare>
  bool
    lexicographical_compare(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                            ForwardIterator1 first1, ForwardIterator1 last1,
                            ForwardIterator2 first2, ForwardIterator2 last2,
                            Compare comp);
``` -/
def Syn.std.lexicographical_compare_4 : Decl where
  ns := .std
  sec := "alg.lex.comparison"
  line := 4099
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2", .cls "Compare"],
      ret := .bool,
      name := "lexicographical_compare",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4108–4114 (namespace `std::ranges`; specified in [alg.lex.comparison]):
```
template<input_iterator I1, sentinel_for<I1> S1, input_iterator I2, sentinel_for<I2> S2,
         class Proj1 = identity, class Proj2 = identity,
         indirect_strict_weak_order<projected<I1, Proj1>, projected<I2, Proj2>> Comp =
           ranges::less>
  constexpr bool
    lexicographical_compare(I1 first1, S1 last1, I2 first2, S2 last2,
                            Comp comp = {}, Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.lexicographical_compare_1 : Decl where
  ns := .ranges
  sec := "alg.lex.comparison"
  line := 4108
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
      name := "lexicographical_compare",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 4115–4121 (namespace `std::ranges`; specified in [alg.lex.comparison]):
```
template<input_range R1, input_range R2, class Proj1 = identity,
         class Proj2 = identity,
         indirect_strict_weak_order<projected<iterator_t<R1>, Proj1>,
                                    projected<iterator_t<R2>, Proj2>> Comp = ranges::less>
  constexpr bool
    lexicographical_compare(R1&& r1, R2&& r2, Comp comp = {},
                            Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.lexicographical_compare_2 : Decl where
  ns := .ranges
  sec := "alg.lex.comparison"
  line := 4115
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "input_range" [] "R2",
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity"),
        .conD "indirect_strict_weak_order" [.a "projected" [.a "iterator_t" [.n "R1"], .n "Proj1"], .a "projected" [.a "iterator_t" [.n "R2"], .n "Proj2"]] "Comp" (.named ["ranges"] "less" [])],
      constexpr := true,
      ret := .bool,
      name := "lexicographical_compare",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 4123–4130 (namespace `std::ranges`; specified in [alg.lex.comparison]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Proj1 = identity, class Proj2 = identity,
         indirect_strict_weak_order<projected<I1, Proj1>,
                                    projected<I2, Proj2>> Comp = ranges::less>
  bool lexicographical_compare(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2,
                               Comp comp = {}, Proj1 proj1 = {},
                               Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.lexicographical_compare_3 : Decl where
  ns := .ranges
  sec := "alg.lex.comparison"
  line := 4123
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
      name := "lexicographical_compare",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 4131–4136 (namespace `std::ranges`; specified in [alg.lex.comparison]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Proj1 = identity, class Proj2 = identity,
         indirect_strict_weak_order<projected<iterator_t<R1>, Proj1>,
                                    projected<iterator_t<R2>, Proj2>> Comp = ranges::less>
  bool lexicographical_compare(Ep&& exec, R1&& r1, R2&& r2, Comp comp = {},
                               Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.lexicographical_compare_4 : Decl where
  ns := .ranges
  sec := "alg.lex.comparison"
  line := 4131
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
      name := "lexicographical_compare",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Comp") "comp",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 4140–4145 (namespace `std`; specified in [alg.three.way]):
```
template<class InputIterator1, class InputIterator2, class Cmp>
  constexpr auto
    lexicographical_compare_three_way(InputIterator1 b1, InputIterator1 e1,
                                      InputIterator2 b2, InputIterator2 e2,
                                      Cmp comp)
      -> decltype(comp(*b1, *b2));
``` -/
def Syn.std.lexicographical_compare_three_way_1 : Decl where
  ns := .std
  sec := "alg.three.way"
  line := 4140
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2", .cls "Cmp"],
      constexpr := true,
      ret := .auto,
      trailingReturn := some (.decltype (.call (.var "comp") [.deref (.var "b1"), .deref (.var "b2")])),
      name := "lexicographical_compare_three_way",
      params := [
        .p (.n "InputIterator1") "b1",
        .p (.n "InputIterator1") "e1",
        .p (.n "InputIterator2") "b2",
        .p (.n "InputIterator2") "e2",
        .p (.n "Cmp") "comp"] }

/-- [algorithm.syn], lines 4146–4149 (namespace `std`; specified in [alg.three.way]):
```
template<class InputIterator1, class InputIterator2>
  constexpr auto
    lexicographical_compare_three_way(InputIterator1 b1, InputIterator1 e1,
                                      InputIterator2 b2, InputIterator2 e2);
``` -/
def Syn.std.lexicographical_compare_three_way_2 : Decl where
  ns := .std
  sec := "alg.three.way"
  line := 4146
  entity := .function {
      tparams := [.cls "InputIterator1", .cls "InputIterator2"],
      constexpr := true,
      ret := .auto,
      name := "lexicographical_compare_three_way",
      params := [
        .p (.n "InputIterator1") "b1",
        .p (.n "InputIterator1") "e1",
        .p (.n "InputIterator2") "b2",
        .p (.n "InputIterator2") "e2"] }

/-- [algorithm.syn], lines 4152–4154 (namespace `std`; specified in [alg.permutation.generators]):
```
template<class BidirectionalIterator>
  constexpr bool next_permutation(BidirectionalIterator first,
                                  BidirectionalIterator last);
``` -/
def Syn.std.next_permutation_1 : Decl where
  ns := .std
  sec := "alg.permutation.generators"
  line := 4152
  entity := .function {
      tparams := [.cls "BidirectionalIterator"],
      constexpr := true,
      ret := .bool,
      name := "next_permutation",
      params := [.p (.n "BidirectionalIterator") "first", .p (.n "BidirectionalIterator") "last"] }

/-- [algorithm.syn], lines 4155–4157 (namespace `std`; specified in [alg.permutation.generators]):
```
template<class BidirectionalIterator, class Compare>
  constexpr bool next_permutation(BidirectionalIterator first,
                                  BidirectionalIterator last, Compare comp);
``` -/
def Syn.std.next_permutation_2 : Decl where
  ns := .std
  sec := "alg.permutation.generators"
  line := 4155
  entity := .function {
      tparams := [.cls "BidirectionalIterator", .cls "Compare"],
      constexpr := true,
      ret := .bool,
      name := "next_permutation",
      params := [
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4160–4161 (namespace `std::ranges`; specified in [alg.permutation.generators]):
```
template<class I>
  using next_permutation_result = in_found_result<I>;
``` -/
def Syn.ranges.next_permutation_result : Decl where
  ns := .ranges
  sec := "alg.permutation.generators"
  line := 4160
  entity := .aliasTemplate [.cls "I"] "next_permutation_result" (.a "in_found_result" [.n "I"])

/-- [algorithm.syn], lines 4163–4167 (namespace `std::ranges`; specified in [alg.permutation.generators]):
```
template<bidirectional_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr next_permutation_result<I>
    next_permutation(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.next_permutation_1 : Decl where
  ns := .ranges
  sec := "alg.permutation.generators"
  line := 4163
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "next_permutation_result" [.n "I"],
      name := "next_permutation",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4168–4172 (namespace `std::ranges`; specified in [alg.permutation.generators]):
```
template<bidirectional_range R, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr next_permutation_result<borrowed_iterator_t<R>>
    next_permutation(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.next_permutation_2 : Decl where
  ns := .ranges
  sec := "alg.permutation.generators"
  line := 4168
  entity := .function {
      tparams := [
        .con "bidirectional_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "next_permutation_result" [.a "borrowed_iterator_t" [.n "R"]],
      name := "next_permutation",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4175–4177 (namespace `std`; specified in [alg.permutation.generators]):
```
template<class BidirectionalIterator>
  constexpr bool prev_permutation(BidirectionalIterator first,
                                  BidirectionalIterator last);
``` -/
def Syn.std.prev_permutation_1 : Decl where
  ns := .std
  sec := "alg.permutation.generators"
  line := 4175
  entity := .function {
      tparams := [.cls "BidirectionalIterator"],
      constexpr := true,
      ret := .bool,
      name := "prev_permutation",
      params := [.p (.n "BidirectionalIterator") "first", .p (.n "BidirectionalIterator") "last"] }

/-- [algorithm.syn], lines 4178–4180 (namespace `std`; specified in [alg.permutation.generators]):
```
template<class BidirectionalIterator, class Compare>
  constexpr bool prev_permutation(BidirectionalIterator first,
                                  BidirectionalIterator last, Compare comp);
``` -/
def Syn.std.prev_permutation_2 : Decl where
  ns := .std
  sec := "alg.permutation.generators"
  line := 4178
  entity := .function {
      tparams := [.cls "BidirectionalIterator", .cls "Compare"],
      constexpr := true,
      ret := .bool,
      name := "prev_permutation",
      params := [
        .p (.n "BidirectionalIterator") "first",
        .p (.n "BidirectionalIterator") "last",
        .p (.n "Compare") "comp"] }

/-- [algorithm.syn], lines 4183–4184 (namespace `std::ranges`; specified in [alg.permutation.generators]):
```
template<class I>
  using prev_permutation_result = in_found_result<I>;
``` -/
def Syn.ranges.prev_permutation_result : Decl where
  ns := .ranges
  sec := "alg.permutation.generators"
  line := 4183
  entity := .aliasTemplate [.cls "I"] "prev_permutation_result" (.a "in_found_result" [.n "I"])

/-- [algorithm.syn], lines 4186–4190 (namespace `std::ranges`; specified in [alg.permutation.generators]):
```
template<bidirectional_iterator I, sentinel_for<I> S, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<I, Comp, Proj>
  constexpr prev_permutation_result<I>
    prev_permutation(I first, S last, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.prev_permutation_1 : Decl where
  ns := .ranges
  sec := "alg.permutation.generators"
  line := 4186
  entity := .function {
      tparams := [
        .con "bidirectional_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.n "I", .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "prev_permutation_result" [.n "I"],
      name := "prev_permutation",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 4191–4195 (namespace `std::ranges`; specified in [alg.permutation.generators]):
```
template<bidirectional_range R, class Comp = ranges::less,
         class Proj = identity>
  requires sortable<iterator_t<R>, Comp, Proj>
  constexpr prev_permutation_result<borrowed_iterator_t<R>>
    prev_permutation(R&& r, Comp comp = {}, Proj proj = {});
``` -/
def Syn.ranges.prev_permutation_2 : Decl where
  ns := .ranges
  sec := "alg.permutation.generators"
  line := 4191
  entity := .function {
      tparams := [
        .con "bidirectional_range" [] "R",
        .clsD "Comp" (.named ["ranges"] "less" []),
        .clsD "Proj" (.n "identity")],
      requiresClause := some (.atom "sortable" false [.a "iterator_t" [.n "R"], .n "Comp", .n "Proj"]),
      constexpr := true,
      ret := .a "prev_permutation_result" [.a "borrowed_iterator_t" [.n "R"]],
      name := "prev_permutation",
      params := [.p (.rref (.n "R")) "r", .d (.n "Comp") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn]: the declarations of part 14 of the synopsis, in the order
the draft lists them. -/
def Syn.part14 : List Decl := [
  Syn.ranges.min_element_2,
  Syn.ranges.min_element_3,
  Syn.ranges.min_element_4,
  Syn.std.max_element_1,
  Syn.std.max_element_2,
  Syn.std.max_element_3,
  Syn.std.max_element_4,
  Syn.ranges.max_element_1,
  Syn.ranges.max_element_2,
  Syn.ranges.max_element_3,
  Syn.ranges.max_element_4,
  Syn.std.minmax_element_1,
  Syn.std.minmax_element_2,
  Syn.std.minmax_element_3,
  Syn.std.minmax_element_4,
  Syn.ranges.minmax_element_result,
  Syn.ranges.minmax_element_1,
  Syn.ranges.minmax_element_2,
  Syn.ranges.minmax_element_3,
  Syn.ranges.minmax_element_4,
  Syn.std.clamp_1,
  Syn.std.clamp_2,
  Syn.ranges.clamp_1,
  Syn.std.lexicographical_compare_1,
  Syn.std.lexicographical_compare_2,
  Syn.std.lexicographical_compare_3,
  Syn.std.lexicographical_compare_4,
  Syn.ranges.lexicographical_compare_1,
  Syn.ranges.lexicographical_compare_2,
  Syn.ranges.lexicographical_compare_3,
  Syn.ranges.lexicographical_compare_4,
  Syn.std.lexicographical_compare_three_way_1,
  Syn.std.lexicographical_compare_three_way_2,
  Syn.std.next_permutation_1,
  Syn.std.next_permutation_2,
  Syn.ranges.next_permutation_result,
  Syn.ranges.next_permutation_1,
  Syn.ranges.next_permutation_2,
  Syn.std.prev_permutation_1,
  Syn.std.prev_permutation_2,
  Syn.ranges.prev_permutation_result,
  Syn.ranges.prev_permutation_1,
  Syn.ranges.prev_permutation_2]

end CppStd.Algorithms.Part02
