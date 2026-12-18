import CppStd.Algorithms.Part02.Decl

/-!
# [algorithm.syn] — `<algorithm>` synopsis, part 7 of 14

Each definition records one declaration of the synopsis; its docstring quotes
the declaration.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn], lines 2275–2277 (namespace `std::ranges`; specified in [alg.fill]):
```
template<class R, class T = range_value_t<R>>
  requires output_range<R, const T&>
  constexpr borrowed_iterator_t<R> fill(R&& r, const T& value);
``` -/
def Syn.ranges.fill_2 : Decl where
  ns := .ranges
  sec := "alg.fill"
  line := 2275
  entity := .function {
      tparams := [.cls "R", .clsD "T" (.a "range_value_t" [.n "R"])],
      requiresClause := some (.atom "output_range" false [.n "R", .lref (.const (.n "T"))]),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "fill",
      params := [.p (.rref (.n "R")) "r", .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2278–2280 (namespace `std::ranges`; specified in [alg.fill]):
```
template<class O, class T = iter_value_t<O>>
  requires output_iterator<O, const T&>
  constexpr O fill_n(O first, iter_difference_t<O> n, const T& value);
``` -/
def Syn.ranges.fill_n_1 : Decl where
  ns := .ranges
  sec := "alg.fill"
  line := 2278
  entity := .function {
      tparams := [.cls "O", .clsD "T" (.a "iter_value_t" [.n "O"])],
      requiresClause := some (.atom "output_iterator" false [.n "O", .lref (.const (.n "T"))]),
      constexpr := true,
      ret := .n "O",
      name := "fill_n",
      params := [
        .p (.n "O") "first",
        .p (.a "iter_difference_t" [.n "O"]) "n",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2282–2285 (namespace `std::ranges`; specified in [alg.fill]):
```
template<execution-policy Ep, random_access_iterator O, sized_sentinel_for<O> S,
         class T = iter_value_t<O>>
  requires indirectly_writable<O, const T&>
  O fill(Ep&& exec, O first, S last, const T& value);  // freestanding-deleted
``` -/
def Syn.ranges.fill_3 : Decl where
  ns := .ranges
  sec := "alg.fill"
  line := 2282
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "S",
        .clsD "T" (.a "iter_value_t" [.n "O"])],
      requiresClause := some (.atom "indirectly_writable" false [.n "O", .lref (.const (.n "T"))]),
      ret := .n "O",
      name := "fill",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "O") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2286–2288 (namespace `std::ranges`; specified in [alg.fill]):
```
template<execution-policy Ep, sized-random-access-range R, class T = range_value_t<R>>
  requires indirectly_writable<iterator_t<R>, const T&>
  borrowed_iterator_t<R> fill(Ep&& exec, R&& r, const T& value);  // freestanding-deleted
``` -/
def Syn.ranges.fill_4 : Decl where
  ns := .ranges
  sec := "alg.fill"
  line := 2286
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "T" (.a "range_value_t" [.n "R"])],
      requiresClause := some (.atom "indirectly_writable" false [.a "iterator_t" [.n "R"], .lref (.const (.n "T"))]),
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "fill",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2289–2291 (namespace `std::ranges`; specified in [alg.fill]):
```
template<execution-policy Ep, random_access_iterator O, class T = iter_value_t<O>>
  requires indirectly_writable<O, const T&>
  O fill_n(Ep&& exec, O first, iter_difference_t<O> n, const T& value); // freestanding-deleted
``` -/
def Syn.ranges.fill_n_2 : Decl where
  ns := .ranges
  sec := "alg.fill"
  line := 2289
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "O",
        .clsD "T" (.a "iter_value_t" [.n "O"])],
      requiresClause := some (.atom "indirectly_writable" false [.n "O", .lref (.const (.n "T"))]),
      ret := .n "O",
      name := "fill_n",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "O") "first",
        .p (.a "iter_difference_t" [.n "O"]) "n",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2295–2297 (namespace `std`; specified in [alg.generate]):
```
template<class ForwardIterator, class Generator>
  constexpr void generate(ForwardIterator first, ForwardIterator last,
                          Generator gen);
``` -/
def Syn.std.generate_1 : Decl where
  ns := .std
  sec := "alg.generate"
  line := 2295
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Generator"],
      constexpr := true,
      ret := .void,
      name := "generate",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Generator") "gen"] }

/-- [algorithm.syn], lines 2298–2301 (namespace `std`; specified in [alg.generate]):
```
template<class ExecutionPolicy, class ForwardIterator, class Generator>
  void generate(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator first, ForwardIterator last,
                Generator gen);
``` -/
def Syn.std.generate_2 : Decl where
  ns := .std
  sec := "alg.generate"
  line := 2298
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Generator"],
      ret := .void,
      name := "generate",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Generator") "gen"] }

/-- [algorithm.syn], lines 2302–2303 (namespace `std`; specified in [alg.generate]):
```
template<class OutputIterator, class Size, class Generator>
  constexpr OutputIterator generate_n(OutputIterator first, Size n, Generator gen);
``` -/
def Syn.std.generate_n_1 : Decl where
  ns := .std
  sec := "alg.generate"
  line := 2302
  entity := .function {
      tparams := [.cls "OutputIterator", .cls "Size", .cls "Generator"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "generate_n",
      params := [.p (.n "OutputIterator") "first", .p (.n "Size") "n", .p (.n "Generator") "gen"] }

/-- [algorithm.syn], lines 2304–2306 (namespace `std`; specified in [alg.generate]):
```
template<class ExecutionPolicy, class ForwardIterator, class Size, class Generator>
  ForwardIterator generate_n(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                             ForwardIterator first, Size n, Generator gen);
``` -/
def Syn.std.generate_n_2 : Decl where
  ns := .std
  sec := "alg.generate"
  line := 2304
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Size", .cls "Generator"],
      ret := .n "ForwardIterator",
      name := "generate_n",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "Size") "n",
        .p (.n "Generator") "gen"] }

/-- [algorithm.syn], lines 2309–2311 (namespace `std::ranges`; specified in [alg.generate]):
```
template<input_or_output_iterator O, sentinel_for<O> S, copy_constructible F>
  requires invocable<F&> && indirectly_writable<O, invoke_result_t<F&>>
  constexpr O generate(O first, S last, F gen);
``` -/
def Syn.ranges.generate_1 : Decl where
  ns := .ranges
  sec := "alg.generate"
  line := 2309
  entity := .function {
      tparams := [
        .con "input_or_output_iterator" [] "O",
        .con "sentinel_for" [.n "O"] "S",
        .con "copy_constructible" [] "F"],
      requiresClause := some (.and (.atom "invocable" false [.lref (.n "F")]) (.atom "indirectly_writable" false [.n "O", .a "invoke_result_t" [.lref (.n "F")]])),
      constexpr := true,
      ret := .n "O",
      name := "generate",
      params := [.p (.n "O") "first", .p (.n "S") "last", .p (.n "F") "gen"] }

/-- [algorithm.syn], lines 2312–2314 (namespace `std::ranges`; specified in [alg.generate]):
```
template<class R, copy_constructible F>
  requires invocable<F&> && output_range<R, invoke_result_t<F&>>
  constexpr borrowed_iterator_t<R> generate(R&& r, F gen);
``` -/
def Syn.ranges.generate_2 : Decl where
  ns := .ranges
  sec := "alg.generate"
  line := 2312
  entity := .function {
      tparams := [.cls "R", .con "copy_constructible" [] "F"],
      requiresClause := some (.and (.atom "invocable" false [.lref (.n "F")]) (.atom "output_range" false [.n "R", .a "invoke_result_t" [.lref (.n "F")]])),
      constexpr := true,
      ret := .a "borrowed_iterator_t" [.n "R"],
      name := "generate",
      params := [.p (.rref (.n "R")) "r", .p (.n "F") "gen"] }

/-- [algorithm.syn], lines 2315–2317 (namespace `std::ranges`; specified in [alg.generate]):
```
template<input_or_output_iterator O, copy_constructible F>
  requires invocable<F&> && indirectly_writable<O, invoke_result_t<F&>>
  constexpr O generate_n(O first, iter_difference_t<O> n, F gen);
``` -/
def Syn.ranges.generate_n_1 : Decl where
  ns := .ranges
  sec := "alg.generate"
  line := 2315
  entity := .function {
      tparams := [.con "input_or_output_iterator" [] "O", .con "copy_constructible" [] "F"],
      requiresClause := some (.and (.atom "invocable" false [.lref (.n "F")]) (.atom "indirectly_writable" false [.n "O", .a "invoke_result_t" [.lref (.n "F")]])),
      constexpr := true,
      ret := .n "O",
      name := "generate_n",
      params := [.p (.n "O") "first", .p (.a "iter_difference_t" [.n "O"]) "n", .p (.n "F") "gen"] }

/-- [algorithm.syn], lines 2321–2323 (namespace `std`; specified in [alg.remove]):
```
template<class ForwardIterator, class T = iterator_traits<ForwardIterator>::value_type>
  constexpr ForwardIterator remove(ForwardIterator first, ForwardIterator last,
                                   const T& value);
``` -/
def Syn.std.remove_1 : Decl where
  ns := .std
  sec := "alg.remove"
  line := 2321
  entity := .function {
      tparams := [
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "remove",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2324–2328 (namespace `std`; specified in [alg.remove]):
```
template<class ExecutionPolicy, class ForwardIterator,
         class T = iterator_traits<ForwardIterator>::value_type>
  ForwardIterator remove(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                         ForwardIterator first, ForwardIterator last,
                         const T& value);
``` -/
def Syn.std.remove_2 : Decl where
  ns := .std
  sec := "alg.remove"
  line := 2324
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator"]) "value_type")],
      ret := .n "ForwardIterator",
      name := "remove",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2329–2331 (namespace `std`; specified in [alg.remove]):
```
template<class ForwardIterator, class Predicate>
  constexpr ForwardIterator remove_if(ForwardIterator first, ForwardIterator last,
                                      Predicate pred);
``` -/
def Syn.std.remove_if_1 : Decl where
  ns := .std
  sec := "alg.remove"
  line := 2329
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "Predicate"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "remove_if",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 2332–2335 (namespace `std`; specified in [alg.remove]):
```
template<class ExecutionPolicy, class ForwardIterator, class Predicate>
  ForwardIterator remove_if(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                            ForwardIterator first, ForwardIterator last,
                            Predicate pred);
``` -/
def Syn.std.remove_if_2 : Decl where
  ns := .std
  sec := "alg.remove"
  line := 2332
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "Predicate"],
      ret := .n "ForwardIterator",
      name := "remove_if",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 2338–2341 (namespace `std::ranges`; specified in [alg.remove]):
```
template<permutable I, sentinel_for<I> S, class Proj = identity,
         class T = projected_value_t<I, Proj>>
  requires indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  constexpr subrange<I> remove(I first, S last, const T& value, Proj proj = {});
``` -/
def Syn.ranges.remove_1 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2338
  entity := .function {
      tparams := [
        .con "permutable" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))]),
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "remove",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2342–2348 (namespace `std::ranges`; specified in [alg.remove]):
```
template<forward_range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires permutable<iterator_t<R>> &&
           indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T*>
  constexpr borrowed_subrange_t<R>
    remove(R&& r, const T& value, Proj proj = {});
``` -/
def Syn.ranges.remove_2 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2342
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.and (.atom "permutable" false [.a "iterator_t" [.n "R"]]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))])),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "remove",
      params := [.p (.rref (.n "R")) "r", .p (.lref (.const (.n "T"))) "value", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2350–2355 (namespace `std::ranges`; specified in [alg.remove]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, class T = projected_value_t<I, Proj>>
  requires permutable<I> &&
           indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  subrange<I> remove(Ep&& exec, I first, S last, const T& value,
                     Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.remove_3 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2350
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.and (.atom "permutable" false [.n "I"]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))])),
      ret := .a "subrange" [.n "I"],
      name := "remove",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2356–2362 (namespace `std::ranges`; specified in [alg.remove]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires permutable<iterator_t<R>> &&
           indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T*>
  borrowed_subrange_t<R>
    remove(Ep&& exec, R&& r, const T& value, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.remove_4 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2356
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.and (.atom "permutable" false [.a "iterator_t" [.n "R"]]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))])),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "remove",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2364–2366 (namespace `std::ranges`; specified in [alg.remove]):
```
template<permutable I, sentinel_for<I> S, class Proj = identity,
         indirect_unary_predicate<projected<I, Proj>> Pred>
  constexpr subrange<I> remove_if(I first, S last, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.remove_if_1 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2364
  entity := .function {
      tparams := [
        .con "permutable" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "remove_if",
      params := [.p (.n "I") "first", .p (.n "S") "last", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2367–2371 (namespace `std::ranges`; specified in [alg.remove]):
```
template<forward_range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires permutable<iterator_t<R>>
  constexpr borrowed_subrange_t<R>
    remove_if(R&& r, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.remove_if_2 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2367
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "remove_if",
      params := [.p (.rref (.n "R")) "r", .p (.n "Pred") "pred", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2373–2377 (namespace `std::ranges`; specified in [alg.remove]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires permutable<I>
  subrange<I>
    remove_if(Ep&& exec, I first, S last, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.remove_if_3 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2373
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
      name := "remove_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2378–2382 (namespace `std::ranges`; specified in [alg.remove]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires permutable<iterator_t<R>>
  borrowed_subrange_t<R>
    remove_if(Ep&& exec, R&& r, Pred pred, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.remove_if_4 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2378
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "remove_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2385–2389 (namespace `std`; specified in [alg.remove]):
```
template<class InputIterator, class OutputIterator,
         class T = iterator_traits<InputIterator>::value_type>
  constexpr OutputIterator
    remove_copy(InputIterator first, InputIterator last,
                OutputIterator result, const T& value);
``` -/
def Syn.std.remove_copy_1 : Decl where
  ns := .std
  sec := "alg.remove"
  line := 2385
  entity := .function {
      tparams := [
        .cls "InputIterator",
        .cls "OutputIterator",
        .clsD "T" (.member (.a "iterator_traits" [.n "InputIterator"]) "value_type")],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "remove_copy",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2390–2395 (namespace `std`; specified in [alg.remove]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class T = iterator_traits<ForwardIterator1>::value_type>
  ForwardIterator2
    remove_copy(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                ForwardIterator1 first, ForwardIterator1 last,
                ForwardIterator2 result, const T& value);
``` -/
def Syn.std.remove_copy_2 : Decl where
  ns := .std
  sec := "alg.remove"
  line := 2390
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .clsD "T" (.member (.a "iterator_traits" [.n "ForwardIterator1"]) "value_type")],
      ret := .n "ForwardIterator2",
      name := "remove_copy",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result",
        .p (.lref (.const (.n "T"))) "value"] }

/-- [algorithm.syn], lines 2396–2399 (namespace `std`; specified in [alg.remove]):
```
template<class InputIterator, class OutputIterator, class Predicate>
  constexpr OutputIterator
    remove_copy_if(InputIterator first, InputIterator last,
                   OutputIterator result, Predicate pred);
``` -/
def Syn.std.remove_copy_if_1 : Decl where
  ns := .std
  sec := "alg.remove"
  line := 2396
  entity := .function {
      tparams := [.cls "InputIterator", .cls "OutputIterator", .cls "Predicate"],
      constexpr := true,
      ret := .n "OutputIterator",
      name := "remove_copy_if",
      params := [
        .p (.n "InputIterator") "first",
        .p (.n "InputIterator") "last",
        .p (.n "OutputIterator") "result",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 2400–2405 (namespace `std`; specified in [alg.remove]):
```
template<class ExecutionPolicy, class ForwardIterator1, class ForwardIterator2,
         class Predicate>
  ForwardIterator2
    remove_copy_if(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                   ForwardIterator1 first, ForwardIterator1 last,
                   ForwardIterator2 result, Predicate pred);
``` -/
def Syn.std.remove_copy_if_2 : Decl where
  ns := .std
  sec := "alg.remove"
  line := 2400
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [
        .cls "ExecutionPolicy",
        .cls "ForwardIterator1",
        .cls "ForwardIterator2",
        .cls "Predicate"],
      ret := .n "ForwardIterator2",
      name := "remove_copy_if",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator1") "first",
        .p (.n "ForwardIterator1") "last",
        .p (.n "ForwardIterator2") "result",
        .p (.n "Predicate") "pred"] }

/-- [algorithm.syn], lines 2408–2409 (namespace `std::ranges`; specified in [alg.remove]):
```
template<class I, class O>
  using remove_copy_result = in_out_result<I, O>;
``` -/
def Syn.ranges.remove_copy_result : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2408
  entity := .aliasTemplate [.cls "I", .cls "O"] "remove_copy_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2411–2416 (namespace `std::ranges`; specified in [alg.remove]):
```
template<input_iterator I, sentinel_for<I> S, weakly_incrementable O,
         class Proj = identity, class T = projected_value_t<I, Proj>>
  requires indirectly_copyable<I, O> &&
           indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  constexpr remove_copy_result<I, O>
    remove_copy(I first, S last, O result, const T& value, Proj proj = {});
``` -/
def Syn.ranges.remove_copy_1 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2411
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.n "I", .n "O"]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))])),
      constexpr := true,
      ret := .a "remove_copy_result" [.n "I", .n "O"],
      name := "remove_copy",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2417–2423 (namespace `std::ranges`; specified in [alg.remove]):
```
template<input_range R, weakly_incrementable O, class Proj = identity,
         class T = projected_value_t<iterator_t<R>, Proj>>
  requires indirectly_copyable<iterator_t<R>, O> &&
           indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T*>
  constexpr remove_copy_result<borrowed_iterator_t<R>, O>
    remove_copy(R&& r, O result, const T& value, Proj proj = {});
``` -/
def Syn.ranges.remove_copy_2 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2417
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .con "weakly_incrementable" [] "O",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))])),
      constexpr := true,
      ret := .a "remove_copy_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "remove_copy",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.n "O") "result",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2425–2432 (namespace `std::ranges`; specified in [alg.remove]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS,
         class Proj = identity, class T = projected_value_t<I, Proj>>
  requires indirectly_copyable<I, O> &&
           indirect_binary_predicate<ranges::equal_to, projected<I, Proj>, const T*>
  remove_copy_result<I, O>
    remove_copy(Ep&& exec, I first, S last, O result, OutS result_last, const T& value,
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.remove_copy_3 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2425
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.n "I", .n "Proj"])],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.n "I", .n "O"]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.n "I", .n "Proj"], .ptr (.const (.n "T"))])),
      ret := .a "remove_copy_result" [.n "I", .n "O"],
      name := "remove_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2433–2440 (namespace `std::ranges`; specified in [alg.remove]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR,
         class Proj = identity, class T = projected_value_t<iterator_t<R>, Proj>>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>> &&
           indirect_binary_predicate<ranges::equal_to,
                                     projected<iterator_t<R>, Proj>, const T*>
  remove_copy_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    remove_copy(Ep&& exec, R&& r, OutR&& result_r, const T& value,
                Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.remove_copy_4 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2433
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Proj" (.n "identity"),
        .clsD "T" (.a "projected_value_t" [.a "iterator_t" [.n "R"], .n "Proj"])],
      requiresClause := some (.and (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]) (.atom "indirect_binary_predicate" false [.named ["ranges"] "equal_to" [], .a "projected" [.a "iterator_t" [.n "R"], .n "Proj"], .ptr (.const (.n "T"))])),
      ret := .a "remove_copy_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "remove_copy",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.rref (.n "OutR")) "result_r",
        .p (.lref (.const (.n "T"))) "value",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2442–2443 (namespace `std::ranges`; specified in [alg.remove]):
```
template<class I, class O>
  using remove_copy_if_result = in_out_result<I, O>;
``` -/
def Syn.ranges.remove_copy_if_result : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2442
  entity := .aliasTemplate [.cls "I", .cls "O"] "remove_copy_if_result" (.a "in_out_result" [.n "I", .n "O"])

/-- [algorithm.syn], lines 2445–2449 (namespace `std::ranges`; specified in [alg.remove]):
```
template<input_iterator I, sentinel_for<I> S, weakly_incrementable O,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_copyable<I, O>
  constexpr remove_copy_if_result<I, O>
    remove_copy_if(I first, S last, O result, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.remove_copy_if_1 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2445
  entity := .function {
      tparams := [
        .con "input_iterator" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .con "weakly_incrementable" [] "O",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      constexpr := true,
      ret := .a "remove_copy_if_result" [.n "I", .n "O"],
      name := "remove_copy_if",
      params := [
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2450–2454 (namespace `std::ranges`; specified in [alg.remove]):
```
template<input_range R, weakly_incrementable O, class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_copyable<iterator_t<R>, O>
  constexpr remove_copy_if_result<borrowed_iterator_t<R>, O>
    remove_copy_if(R&& r, O result, Pred pred, Proj proj = {});
``` -/
def Syn.ranges.remove_copy_if_2 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2450
  entity := .function {
      tparams := [
        .con "input_range" [] "R",
        .con "weakly_incrementable" [] "O",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .n "O"]),
      constexpr := true,
      ret := .a "remove_copy_if_result" [.a "borrowed_iterator_t" [.n "R"], .n "O"],
      name := "remove_copy_if",
      params := [
        .p (.rref (.n "R")) "r",
        .p (.n "O") "result",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2456–2462 (namespace `std::ranges`; specified in [alg.remove]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         random_access_iterator O, sized_sentinel_for<O> OutS,
         class Proj = identity, indirect_unary_predicate<projected<I, Proj>> Pred>
  requires indirectly_copyable<I, O>
  remove_copy_if_result<I, O>
    remove_copy_if(Ep&& exec, I first, S last, O result, OutS result_last, Pred pred,
                   Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.remove_copy_if_3 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2456
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .con "random_access_iterator" [] "O",
        .con "sized_sentinel_for" [.n "O"] "OutS",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.n "I", .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_copyable" false [.n "I", .n "O"]),
      ret := .a "remove_copy_if_result" [.n "I", .n "O"],
      name := "remove_copy_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .p (.n "O") "result",
        .p (.n "OutS") "result_last",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2463–2469 (namespace `std::ranges`; specified in [alg.remove]):
```
template<execution-policy Ep, sized-random-access-range R, sized-random-access-range OutR,
         class Proj = identity,
         indirect_unary_predicate<projected<iterator_t<R>, Proj>> Pred>
  requires indirectly_copyable<iterator_t<R>, iterator_t<OutR>>
  remove_copy_if_result<borrowed_iterator_t<R>, borrowed_iterator_t<OutR>>
    remove_copy_if(Ep&& exec, R&& r, OutR&& result_r, Pred pred,
                   Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.remove_copy_if_4 : Decl where
  ns := .ranges
  sec := "alg.remove"
  line := 2463
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .xcon "sized-random-access-range" [] "OutR",
        .clsD "Proj" (.n "identity"),
        .con "indirect_unary_predicate" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "Pred"],
      requiresClause := some (.atom "indirectly_copyable" false [.a "iterator_t" [.n "R"], .a "iterator_t" [.n "OutR"]]),
      ret := .a "remove_copy_if_result" [.a "borrowed_iterator_t" [.n "R"], .a "borrowed_iterator_t" [.n "OutR"]],
      name := "remove_copy_if",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .p (.rref (.n "OutR")) "result_r",
        .p (.n "Pred") "pred",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2473–2474 (namespace `std`; specified in [alg.unique]):
```
template<class ForwardIterator>
  constexpr ForwardIterator unique(ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.unique_1 : Decl where
  ns := .std
  sec := "alg.unique"
  line := 2473
  entity := .function {
      tparams := [.cls "ForwardIterator"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "unique",
      params := [.p (.n "ForwardIterator") "first", .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 2475–2477 (namespace `std`; specified in [alg.unique]):
```
template<class ForwardIterator, class BinaryPredicate>
  constexpr ForwardIterator unique(ForwardIterator first, ForwardIterator last,
                                   BinaryPredicate pred);
``` -/
def Syn.std.unique_2 : Decl where
  ns := .std
  sec := "alg.unique"
  line := 2475
  entity := .function {
      tparams := [.cls "ForwardIterator", .cls "BinaryPredicate"],
      constexpr := true,
      ret := .n "ForwardIterator",
      name := "unique",
      params := [
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 2478–2480 (namespace `std`; specified in [alg.unique]):
```
template<class ExecutionPolicy, class ForwardIterator>
  ForwardIterator unique(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                         ForwardIterator first, ForwardIterator last);
``` -/
def Syn.std.unique_3 : Decl where
  ns := .std
  sec := "alg.unique"
  line := 2478
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator"],
      ret := .n "ForwardIterator",
      name := "unique",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last"] }

/-- [algorithm.syn], lines 2481–2484 (namespace `std`; specified in [alg.unique]):
```
template<class ExecutionPolicy, class ForwardIterator, class BinaryPredicate>
  ForwardIterator unique(ExecutionPolicy&& exec,  // freestanding-deleted, see [algorithms.parallel.overloads]
                         ForwardIterator first, ForwardIterator last,
                         BinaryPredicate pred);
``` -/
def Syn.std.unique_4 : Decl where
  ns := .std
  sec := "alg.unique"
  line := 2481
  comment := .freestandingDeleted
  seeParallel := true
  entity := .function {
      tparams := [.cls "ExecutionPolicy", .cls "ForwardIterator", .cls "BinaryPredicate"],
      ret := .n "ForwardIterator",
      name := "unique",
      params := [
        .p (.rref (.n "ExecutionPolicy")) "exec",
        .p (.n "ForwardIterator") "first",
        .p (.n "ForwardIterator") "last",
        .p (.n "BinaryPredicate") "pred"] }

/-- [algorithm.syn], lines 2487–2489 (namespace `std::ranges`; specified in [alg.unique]):
```
template<permutable I, sentinel_for<I> S, class Proj = identity,
         indirect_equivalence_relation<projected<I, Proj>> C = ranges::equal_to>
  constexpr subrange<I> unique(I first, S last, C comp = {}, Proj proj = {});
``` -/
def Syn.ranges.unique_1 : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2487
  entity := .function {
      tparams := [
        .con "permutable" [] "I",
        .con "sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.n "I", .n "Proj"]] "C" (.named ["ranges"] "equal_to" [])],
      constexpr := true,
      ret := .a "subrange" [.n "I"],
      name := "unique",
      params := [.p (.n "I") "first", .p (.n "S") "last", .d (.n "C") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2490–2494 (namespace `std::ranges`; specified in [alg.unique]):
```
template<forward_range R, class Proj = identity,
         indirect_equivalence_relation<projected<iterator_t<R>, Proj>> C = ranges::equal_to>
  requires permutable<iterator_t<R>>
  constexpr borrowed_subrange_t<R>
    unique(R&& r, C comp = {}, Proj proj = {});
``` -/
def Syn.ranges.unique_2 : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2490
  entity := .function {
      tparams := [
        .con "forward_range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "C" (.named ["ranges"] "equal_to" [])],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      constexpr := true,
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "unique",
      params := [.p (.rref (.n "R")) "r", .d (.n "C") "comp", .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2496–2501 (namespace `std::ranges`; specified in [alg.unique]):
```
template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S,
         class Proj = identity,
         indirect_equivalence_relation<projected<I, Proj>> C = ranges::equal_to>
  requires permutable<I>
  subrange<I> unique(Ep&& exec, I first, S last, C comp = {},
                     Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.unique_3 : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2496
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .con "random_access_iterator" [] "I",
        .con "sized_sentinel_for" [.n "I"] "S",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.n "I", .n "Proj"]] "C" (.named ["ranges"] "equal_to" [])],
      requiresClause := some (.atom "permutable" false [.n "I"]),
      ret := .a "subrange" [.n "I"],
      name := "unique",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.n "I") "first",
        .p (.n "S") "last",
        .d (.n "C") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn], lines 2502–2506 (namespace `std::ranges`; specified in [alg.unique]):
```
template<execution-policy Ep, sized-random-access-range R, class Proj = identity,
         indirect_equivalence_relation<projected<iterator_t<R>, Proj>> C = ranges::equal_to>
  requires permutable<iterator_t<R>>
  borrowed_subrange_t<R>
    unique(Ep&& exec, R&& r, C comp = {}, Proj proj = {});  // freestanding-deleted
``` -/
def Syn.ranges.unique_4 : Decl where
  ns := .ranges
  sec := "alg.unique"
  line := 2502
  comment := .freestandingDeleted
  entity := .function {
      tparams := [
        .xcon "execution-policy" [] "Ep",
        .xcon "sized-random-access-range" [] "R",
        .clsD "Proj" (.n "identity"),
        .conD "indirect_equivalence_relation" [.a "projected" [.a "iterator_t" [.n "R"], .n "Proj"]] "C" (.named ["ranges"] "equal_to" [])],
      requiresClause := some (.atom "permutable" false [.a "iterator_t" [.n "R"]]),
      ret := .a "borrowed_subrange_t" [.n "R"],
      name := "unique",
      params := [
        .p (.rref (.n "Ep")) "exec",
        .p (.rref (.n "R")) "r",
        .d (.n "C") "comp",
        .d (.n "Proj") "proj"] }

/-- [algorithm.syn]: the declarations of part 7 of the synopsis, in the order
the draft lists them. -/
def Syn.part7 : List Decl := [
  Syn.ranges.fill_2,
  Syn.ranges.fill_n_1,
  Syn.ranges.fill_3,
  Syn.ranges.fill_4,
  Syn.ranges.fill_n_2,
  Syn.std.generate_1,
  Syn.std.generate_2,
  Syn.std.generate_n_1,
  Syn.std.generate_n_2,
  Syn.ranges.generate_1,
  Syn.ranges.generate_2,
  Syn.ranges.generate_n_1,
  Syn.std.remove_1,
  Syn.std.remove_2,
  Syn.std.remove_if_1,
  Syn.std.remove_if_2,
  Syn.ranges.remove_1,
  Syn.ranges.remove_2,
  Syn.ranges.remove_3,
  Syn.ranges.remove_4,
  Syn.ranges.remove_if_1,
  Syn.ranges.remove_if_2,
  Syn.ranges.remove_if_3,
  Syn.ranges.remove_if_4,
  Syn.std.remove_copy_1,
  Syn.std.remove_copy_2,
  Syn.std.remove_copy_if_1,
  Syn.std.remove_copy_if_2,
  Syn.ranges.remove_copy_result,
  Syn.ranges.remove_copy_1,
  Syn.ranges.remove_copy_2,
  Syn.ranges.remove_copy_3,
  Syn.ranges.remove_copy_4,
  Syn.ranges.remove_copy_if_result,
  Syn.ranges.remove_copy_if_1,
  Syn.ranges.remove_copy_if_2,
  Syn.ranges.remove_copy_if_3,
  Syn.ranges.remove_copy_if_4,
  Syn.std.unique_1,
  Syn.std.unique_2,
  Syn.std.unique_3,
  Syn.std.unique_4,
  Syn.ranges.unique_1,
  Syn.ranges.unique_2,
  Syn.ranges.unique_3,
  Syn.ranges.unique_4]

end CppStd.Algorithms.Part02
