import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 2 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 1036–1039 (namespace `std::ranges`; specified in [alg.find]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  constexpr I find(I first, S last, const T& value, Proj proj = {});
``` -/
def Syn.ranges.find_1 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1036
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .n "I",
      name := "find",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1040–1045 (namespace `std::ranges`; specified in [alg.find]):
```
template<input_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T*>
  constexpr borrowed_iterator_t<R>
    find(R&& r, const T& value, Proj proj = {});
``` -/
def Syn.ranges.find_2 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1040
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "find",
      params := [.p (.rref (.n "R")) "r", .p (.lref (.const (.n "T"))) "value", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1047–1050 (namespace `std::ranges`; specified in [alg.find]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  I find(Ep&& exec, I first, S last, const T& value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_3 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1047
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      ret := .n "I",
      name := "find",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1051–1056 (namespace `std::ranges`; specified in [alg.find]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T*>
  borrowed_iterator_t<R>
    find(Ep&& exec, R&& r, const T& value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_4 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1051
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "find",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1058–1060 (namespace `std::ranges`; specified in [alg.find]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr I find_if(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.find_if_1 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1058
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .n "I",
      name := "find_if",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1061–1064 (namespace `std::ranges`; specified in [alg.find]):
```
template<input_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr borrowed_iterator_t<R>
    find_if(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.find_if_2 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1061
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "find_if",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1066–1068 (namespace `std::ranges`; specified in [alg.find]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  I find_if(Ep&& exec, I first, S last, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_if_3 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1066
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .n "I",
      name := "find_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1069–1072 (namespace `std::ranges`; specified in [alg.find]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  borrowed_iterator_t<R>
    find_if(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_if_4 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1069
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "find_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1074–1076 (namespace `std::ranges`; specified in [alg.find]):
```
template<input_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr I find_if_not(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.find_if_not_1 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1074
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .n "I",
      name := "find_if_not",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1077–1080 (namespace `std::ranges`; specified in [alg.find]):
```
template<input_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr borrowed_iterator_t<R>
    find_if_not(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.find_if_not_2 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1077
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "find_if_not",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1082–1084 (namespace `std::ranges`; specified in [alg.find]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  I find_if_not(Ep&& exec, I first, S last, Pred pred, Proj proj = {}); // freestanding-deleted
``` -/
def Syn.ranges.find_if_not_3 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1082
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .n "I",
      name := "find_if_not",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1085–1088 (namespace `std::ranges`; specified in [alg.find]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  borrowed_iterator_t<R>
    find_if_not(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_if_not_4 : Decl where
  ns := .ranges
  sec := "alg.find"
  line := 1085
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "find_if_not",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1093–1096 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  constexpr subrange<I> find_last(I first, S last, const T& value, Proj proj = {});
``` -/
def Syn.ranges.find_last_1 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1093
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "find_last",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1097–1101 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<forward_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires
    indirect_binary_predicate<ranges::equal_to, projected<iterator_t<R>, Proj>, const T*>
  constexpr borrowed_subrange_t<R> find_last(R&& r, const T& value, Proj proj = {});
``` -/
def Syn.ranges.find_last_2 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1097
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "find_last",
      params := [.p (.rref (.n "R")) "r", .p (.lref (.const (.n "T"))) "value", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1103–1108 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  subrange<I>
    find_last(Ep&& exec, I first, S last, const T& value,
              Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_last_3 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1103
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      ret := .a "subrange" [.n "I"],
      name := "find_last",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1109–1114 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires
    indirect_binary_predicate<ranges::equal_to, projected<iterator_t<R>, Proj>, const T*>
  borrowed_subrange_t<R>
    find_last(Ep&& exec, R&& r, const T& value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_last_4 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1109
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "find_last",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1116–1118 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr subrange<I> find_last_if(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.find_last_if_1 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1116
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "find_last_if",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1119–1121 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<forward_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr borrowed_subrange_t<R> find_last_if(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.find_last_if_2 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1119
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "find_last_if",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1123–1127 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  subrange<I>
    find_last_if(Ep&& exec, I first, S last, Pred pred,
                 Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_last_if_3 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1123
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .a "subrange" [.n "I"],
      name := "find_last_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1128–1132 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<execution-policy Ep, sized-random-access-range R,
         class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  borrowed_subrange_t<R>
    find_last_if(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_last_if_4 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1128
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "find_last_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1134–1136 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<forward_iterator I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr subrange<I> find_last_if_not(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.find_last_if_not_1 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1134
  entity := .function {
      tparams := [
        .con "forward_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "find_last_if_not",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1137–1139 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<forward_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  constexpr borrowed_subrange_t<R> find_last_if_not(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.find_last_if_not_2 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1137
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "find_last_if_not",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1141–1146 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  subrange<I>
    find_last_if_not(Ep&& exec, I first, S last, Pred pred,
                     Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_last_if_not_3 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1141
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      ret := .a "subrange" [.n "I"],
      name := "find_last_if_not",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1147–1150 (namespace `std::ranges`; specified in [alg.find.last]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  borrowed_subrange_t<R>
    find_last_if_not(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_last_if_not_4 : Decl where
  ns := .ranges
  sec := "alg.find.last"
  line := 1147
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "find_last_if_not",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 1154–1157 (namespace `std`; specified in [alg.find.end]):
```
template<class ForwardIterator1, class ForwardIterator2>
  constexpr ForwardIterator1
    find_end(ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.find_end_1 : Decl where
  ns := .std
  sec := "alg.find.end"
  line := 1154
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2"],
      constexpr := true,
      ret := .n "ForwardIterator1",
      name := "find_end",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 1158–1162 (namespace `std`; specified in [alg.find.end]):
```
template<class ForwardIterator1, class ForwardIterator2, class BinaryPredicate>
  constexpr ForwardIterator1
    find_end(ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, ForwardIterator2 last2,
             BinaryPredicate pred);
``` -/
def Syn.std.find_end_2 : Decl where
  ns := .std
  sec := "alg.find.end"
  line := 1158
  entity := .function {
      tparams := [.cls "ForwardIterator1", .cls "ForwardIterator2", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .n "ForwardIterator1",
      name := "find_end",
      params := [
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1163–1167 (namespace `std`; specified in [alg.find.end]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  ForwardIterator1
    find_end(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.find_end_3 : Decl where
  ns := .std
  sec := "alg.find.end"
  line := 1163
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator1",
      name := "find_end",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 1168–1174 (namespace `std`; specified in [alg.find.end]):
```
template<class ExecutionPolicy, class ForwardIterator1,
         class ForwardIterator2, class BinaryPredicate>
  ForwardIterator1
    find_end(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
             ForwardIterator1 first1, ForwardIterator1 last1,
             ForwardIterator2 first2, ForwardIterator2 last2,
             BinaryPredicate pred);
``` -/
def Syn.std.find_end_4 : Decl where
  ns := .std
  sec := "alg.find.end"
  line := 1168
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "BinaryPredicate"],
      ret := .n "ForwardIterator1",
      name := "find_end",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1177–1182 (namespace `std::ranges`; specified in [alg.find.end]):
```
template<forward_iterator I1, sentinel_for<I1> S1, forward_iterator I2, sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  constexpr subrange<I1>
    find_end(I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
             Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.find_end_1 : Decl where
  ns := .ranges
  sec := "alg.find.end"
  line := 1177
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
      ret := .a "subrange" [.n "I1"],
      name := "find_end",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1183–1188 (namespace `std::ranges`; specified in [alg.find.end]):
```
template<forward_range R1, forward_range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  constexpr borrowed_subrange_t<R1>
    find_end(R1&& r1, R2&& r2, Pred pred = {},
             Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.find_end_2 : Decl where
  ns := .ranges
  sec := "alg.find.end"
  line := 1183
  entity := .function {
      tparams := [
        .con "forward_range" [] "R1",
        .con "forward_range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R1"],
      name := "find_end",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1190–1196 (namespace `std::ranges`; specified in [alg.find.end]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  subrange<I1>
    find_end(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
             Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_end_3 : Decl where
  ns := .ranges
  sec := "alg.find.end"
  line := 1190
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
      ret := .a "subrange" [.n "I1"],
      name := "find_end",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1197–1202 (namespace `std::ranges`; specified in [alg.find.end]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  borrowed_subrange_t<R1>
    find_end(Ep&& exec, R1&& r1, R2&& r2, Pred pred = {},
             Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_end_4 : Decl where
  ns := .ranges
  sec := "alg.find.end"
  line := 1197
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
      ret := .a "borrowed_subrange_t" [.n "R1"],
      name := "find_end",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1206–1209 (namespace `std`; specified in [alg.find.first.of]):
```
template<class InputIterator, class ForwardIterator>
  constexpr InputIterator
    find_first_of(InputIterator first1, InputIterator last1,
                  ForwardIterator first2, ForwardIterator last2);
``` -/
def Syn.std.find_first_of_1 : Decl where
  ns := .std
  sec := "alg.find.first.of"
  line := 1206
  entity := .function {
      tparams := [.cls "InputIterator", .cls "ForwardIterator"],
      constexpr := true,
      ret := .n "InputIterator",
      name := "find_first_of",
      params := [
        .p (.n "InputIterator") "first1",
        .p (.n "InputIterator") "last1",
        .p (.n "ForwardIterator") "first2",
        .p (.n "ForwardIterator") "last2"] }

/-- [algorithm.syn], lines 1210–1214 (namespace `std`; specified in [alg.find.first.of]):
```
template<class InputIterator, class ForwardIterator, class BinaryPredicate>
  constexpr InputIterator
    find_first_of(InputIterator first1, InputIterator last1,
                  ForwardIterator first2, ForwardIterator last2,
                  BinaryPredicate pred);
``` -/
def Syn.std.find_first_of_2 : Decl where
  ns := .std
  sec := "alg.find.first.of"
  line := 1210
  entity := .function {
      tparams := [.cls "InputIterator", .cls "ForwardIterator", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .n "InputIterator",
      name := "find_first_of",
      params := [
        .p (.n "InputIterator") "first1",
        .p (.n "InputIterator") "last1",
        .p (.n "ForwardIterator") "first2",
        .p (.n "ForwardIterator") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1215–1219 (namespace `std`; specified in [alg.find.first.of]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2>
  ForwardIterator1
    find_first_of(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                  ForwardIterator1 first1, ForwardIterator1 last1,
                  ForwardIterator2 first2, ForwardIterator2 last2);
``` -/
def Syn.std.find_first_of_3 : Decl where
  ns := .std
  sec := "alg.find.first.of"
  line := 1215
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator1", .cls "ForwardIterator2"],
      ret := .n "ForwardIterator1",
      name := "find_first_of",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2"] }

/-- [algorithm.syn], lines 1220–1226 (namespace `std`; specified in [alg.find.first.of]):
```
template<class ExecutionPolicy, class ForwardIterator1,
         class ForwardIterator2, class BinaryPredicate>
  ForwardIterator1
    find_first_of(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                  ForwardIterator1 first1, ForwardIterator1 last1,
                  ForwardIterator2 first2, ForwardIterator2 last2,
                  BinaryPredicate pred);
``` -/
def Syn.std.find_first_of_4 : Decl where
  ns := .std
  sec := "alg.find.first.of"
  line := 1220
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "BinaryPredicate"],
      ret := .n "ForwardIterator1",
      name := "find_first_of",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first1",
        .p (.n "ForwardIterator1") "last1",
        .p (.n "ForwardIterator2") "first2",
        .p (.n "ForwardIterator2") "last2",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1229–1233 (namespace `std::ranges`; specified in [alg.find.first.of]):
```
template<input_iterator I1, sentinel_for<I1> S1, forward_iterator I2, sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  constexpr I1 find_first_of(I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
                             Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.find_first_of_1 : Decl where
  ns := .ranges
  sec := "alg.find.first.of"
  line := 1229
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I1",
        .con "sentinel_for" [.n "I1"] "S1",
        .con "forward_iterator" [] "I2",
        .con "sentinel_for" [.n "I2"] "S2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.n "I1", .n "I2", .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .n "I1",
      name := "find_first_of",
      params := [
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1234–1239 (namespace `std::ranges`; specified in [alg.find.first.of]):
```
template<input_range R1, forward_range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  constexpr borrowed_iterator_t<R1>
    find_first_of(R1&& r1, R2&& r2, Pred pred = {},
                  Proj1 proj1 = {}, Proj2 proj2 = {});
``` -/
def Syn.ranges.find_first_of_2 : Decl where
  ns := .ranges
  sec := "alg.find.first.of"
  line := 1234
  entity := .function {
      tparams := [
        .con "input_range" [] "R1",
        .con "forward_range" [] "R2",
        .clsD "Pred" (.named ["ranges"] "equal_to" []),
        .clsD "Proj1" (.n "identity"),
        .clsD "Proj2" (.n "identity")],
      requiresClause := some (.atom "indirectly_comparable" false [.a "iterator_t" [.n "R1"], .a "iterator_t" [.n "R2"], .n "Pred", .n "Proj1", .n "Proj2"]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R1"],
      name := "find_first_of",
      params := [
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1241–1246 (namespace `std::ranges`; specified in [alg.find.first.of]):
```
template<execution-policy Ep, random_access_iterator I1, sized_sentinel_for<I1> S1,
         random_access_iterator I2, sized_sentinel_for<I2> S2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<I1, I2, Pred, Proj1, Proj2>
  I1 find_first_of(Ep&& exec, I1 first1, S1 last1, I2 first2, S2 last2, Pred pred = {},
                   Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_first_of_3 : Decl where
  ns := .ranges
  sec := "alg.find.first.of"
  line := 1241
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
      ret := .n "I1",
      name := "find_first_of",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I1") "first1",
        .p (.n "S1") "last1",
        .p (.n "I2") "first2",
        .p (.n "S2") "last2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1247–1252 (namespace `std::ranges`; specified in [alg.find.first.of]):
```
template<execution-policy Ep, sized-random-access-range R1, sized-random-access-range R2,
         class Pred = ranges::equal_to, class Proj1 = identity, class Proj2 = identity>
  requires indirectly_comparable<iterator_t<R1>, iterator_t<R2>, Pred, Proj1, Proj2>
  borrowed_iterator_t<R1>
    find_first_of(Ep&& exec, R1&& r1, R2&& r2, Pred pred = {},
                  Proj1 proj1 = {}, Proj2 proj2 = {});  // freestanding-deleted
``` -/
def Syn.ranges.find_first_of_4 : Decl where
  ns := .ranges
  sec := "alg.find.first.of"
  line := 1247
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
      ret := .a "borrowed_iterator_t" [.n "R1"],
      name := "find_first_of",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R1")) "r1",
        .p (.rref (.n "R2")) "r2",
        .d (.n "Pred") "pred",
        .d (.n "Proj1") "proj1",
        .d (.n "Proj2") "proj2"] }

/-- [algorithm.syn], lines 1256–1258 (namespace `std`; specified in [alg.adjacent.find]):
```
template<class ForwardIterator>
  constexpr ForwardIterator
    adjacent_find(ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.adjacent_find_1 : Decl where
  ns := .std
  sec := "alg.adjacent.find"
  line := 1256
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "adjacent_find",
      params := [.p (.n "ForwardIterator") "first", .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 1259–1262 (namespace `std`; specified in [alg.adjacent.find]):
```
template<class ForwardIterator, class BinaryPredicate>
  constexpr ForwardIterator
    adjacent_find(ForwardIterator first, ForwardIterator last,
                  BinaryPredicate pred);
``` -/
def Syn.std.adjacent_find_2 : Decl where
  ns := .std
  sec := "alg.adjacent.find"
  line := 1259
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "adjacent_find",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 1263–1266 (namespace `std`; specified in [alg.adjacent.find]):
```
template<class ExecutionPolicy, class ForwardIterator>
  ForwardIterator
    adjacent_find(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                  ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.adjacent_find_3 : Decl where
  ns := .std
  sec := "alg.adjacent.find"
  line := 1263
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "adjacent_find",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn]: the declarations of part 2 of the synopsis, in the order
the draft lists them. -/
def Syn.part2 : List Decl := [
  Syn.ranges.find_1,
  Syn.ranges.find_2,
  Syn.ranges.find_3,
  Syn.ranges.find_4,
  Syn.ranges.find_if_1,
  Syn.ranges.find_if_2,
  Syn.ranges.find_if_3,
  Syn.ranges.find_if_4,
  Syn.ranges.find_if_not_1,
  Syn.ranges.find_if_not_2,
  Syn.ranges.find_if_not_3,
  Syn.ranges.find_if_not_4,
  Syn.ranges.find_last_1,
  Syn.ranges.find_last_2,
  Syn.ranges.find_last_3,
  Syn.ranges.find_last_4,
  Syn.ranges.find_last_if_1,
  Syn.ranges.find_last_if_2,
  Syn.ranges.find_last_if_3,
  Syn.ranges.find_last_if_4,
  Syn.ranges.find_last_if_not_1,
  Syn.ranges.find_last_if_not_2,
  Syn.ranges.find_last_if_not_3,
  Syn.ranges.find_last_if_not_4,
  Syn.std.find_end_1,
  Syn.std.find_end_2,
  Syn.std.find_end_3,
  Syn.std.find_end_4,
  Syn.ranges.find_end_1,
  Syn.ranges.find_end_2,
  Syn.ranges.find_end_3,
  Syn.ranges.find_end_4,
  Syn.std.find_first_of_1,
  Syn.std.find_first_of_2,
  Syn.std.find_first_of_3,
  Syn.std.find_first_of_4,
  Syn.ranges.find_first_of_1,
  Syn.ranges.find_first_of_2,
  Syn.ranges.find_first_of_3,
  Syn.ranges.find_first_of_4,
  Syn.std.adjacent_find_1,
  Syn.std.adjacent_find_2,
  Syn.std.adjacent_find_3]

end CppStd.Algorithms.Part02
