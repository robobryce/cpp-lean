import CppStd.Core
import CppStd.U.Iostreams02.Bitmask
import CppStd.U.Iostreams02.Types
import CppStd.U.Iostreams02.IosTypes
import CppStd.U.Iostreams02.IosBase
import CppStd.U.Iostreams02.Fpos
import CppStd.U.Iostreams02.BasicIos
import CppStd.U.Iostreams02.Manipulators
import CppStd.U.Iostreams02.Synopsis

/-!
# Unit iostreams-02: Iostreams base classes ([iostreams.base])

Draft lines 679–2869 of `iostreams.tex`: header `<ios>` synopsis, class
`ios_base` (types, `failure`, `fmtflags`, `iostate`, `openmode`, `seekdir`,
`Init`, state functions, locales, static members, storage, callbacks,
constructor/destructor), class template `fpos`, class template `basic_ios`, the
`ios_base` manipulators and error reporting.

The unit is split into helper modules:

* `Bitmask` — the bitmask type framework ([bitmask.types]) used for `fmtflags`,
  `iostate` and `openmode`.
* `Types` — implementation parameters, `streamoff`/`streamsize`, the
  `<system_error>` entities used by [error.reporting] and `ios_base::failure`.
* `IosTypes` — `fmtflags`, `iostate`, `openmode`, `seekdir`.
* `IosBase` — class `ios_base` and all of its members.
* `Fpos` — class template `fpos`.
* `BasicIos` — class template `basic_ios`.
* `Manipulators` — the `ios_base` manipulators.
* `Synopsis` — the synopsis and summary tables as index data.
-/
