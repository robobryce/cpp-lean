/-
Copyright (c) 2026 The C++ Standards Committee Formalization Contributors.
SPDX-License-Identifier: MIT

Formalization of the second unit of [over] (overloading.tex, lines 1820-4341):
overload resolution's best-viable-function selection and the ranking of
implicit conversion sequences, the address of an overload set, overloaded
operators (candidate sets and built-in candidates) and user-defined literals.

The unit is split into helper modules:

* `CppStd.U.Overloading02.Conv` — implicit conversion sequences
  ([over.best.ics], [over.ics.scs], [over.ics.user], [over.ics.ellipsis])
  and the targets in which user-defined conversions are not considered.
* `CppStd.U.Overloading02.Rank` — ranking of conversion sequences
  ([over.ics.rank]).
* `CppStd.U.Overloading02.Match` — reference binding ([over.ics.ref]),
  list-initialization sequences ([over.ics.list]) and the best viable
  function ([over.match.best]).
* `CppStd.U.Overloading02.IcsGeneral` — what an implicit conversion
  sequence is concerned with ([over.best.ics.general]/2) and the final
  analysis of a conversion.
* `CppStd.U.Overloading02.OperGeneral` — the grammar of `operator`, explicit
  calls, default arguments and the remaining notes of [over.oper.general].
* `CppStd.U.Overloading02.IncDefault` — defaulted postfix operator functions
  ([over.inc.default]).
* `CppStd.U.Overloading02.Oper` — the address of an overload set
  ([over.over]), overloaded operators ([over.oper], [over.unary],
  [over.binary], [over.assign], [over.call], [over.sub], [over.ref],
  [over.inc]), built-in operators ([over.built]) and user-defined
  literals ([over.literal]).

All declarations live in the namespace `CppStd.Overloading02`.
-/
import CppStd.U.Overloading02.Conv
import CppStd.U.Overloading02.Rank
import CppStd.U.Overloading02.Match
import CppStd.U.Overloading02.Oper
import CppStd.U.Overloading02.IcsGeneral
import CppStd.U.Overloading02.OperGeneral
import CppStd.U.Overloading02.IncDefault
