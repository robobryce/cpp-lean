import CppStd.Iostreams.Part05.Model
import CppStd.Iostreams.Part05.General
import CppStd.Iostreams.Part05.Lifetime
import CppStd.Iostreams.Part05.Seeks
import CppStd.Iostreams.Part05.Formatted
import CppStd.Iostreams.Part05.Unformatted
import CppStd.Iostreams.Part05.Inserters
import CppStd.Iostreams.Part05.UnformattedMembers
import CppStd.Iostreams.Part05.Manip
import CppStd.Iostreams.Part05.StdManip
import CppStd.Iostreams.Part05.Print

/-!
# Unit `iostreams-05`: [output.streams] — output streams

Formalization of lines 5897–7921 of `source/iostreams.tex` ([output.streams],
[ostream], [ostream.inserters], [ostream.manip], [std.manip], [ext.manip],
[quoted.manip], [ostream.formatted.print], [print.fun]).

The unit is split into helper modules under `CppStd/Iostreams/Part05/`, all in the
namespace `CppStd.Iostreams.Part05`:

- `Model`: the stream state (`OstreamState`), iostate, formatting flags,
  stream buffer operations and the exception type.
- `General`: the header synopsis, [ostream.general] (member and non-member
  functions, deleted inserters), the virtuals of `basic_streambuf` relied on
  and the character-sequence insertion helper.
- `Lifetime`: [ostream.cons], [ostream.assign] and [ostream.sentry].
- `Seeks`: [ostream.seeks] (`tellp`, `seekp`, `pubseekoff` wrapper).
- `Formatted`: [ostream.formatted], [ostream.formatted.reqmts] and the
  arithmetic inserters [ostream.inserters.arithmetic] (including the extended
  floating-point behavior of [ostream.inserters]).
- `Unformatted`: [ostream.unformatted] (the common unformatted output rule).
- `Inserters`: [ostream.inserters] and [ostream.inserters.character]
  (manipulator inserters, `rdbuf` inserters, `charT`-sequence inserters,
  `const charT*` inserters, `nullptr`).
- `UnformattedMembers`: [ostream.unformatted] members `put`, `write`, `flush`.
- `Manip`: [ostream.manip] (`endl`, `ends`, `flush`, `emit_on_flush`,
  `noemit_on_flush`, `flush_emit`) and [ostream.rvalue].
- `StdManip`: [std.manip] (`resetiosflags`, `setiosflags`, `setbase`,
  `setfill`, `setprecision`, `setw`, `put_money`, `put_time`, `get_money`,
  `get_time`), [ext.manip] and [quoted.manip].
- `Print`: [ostream.formatted.print] (`print`, `println`, `vprint_unicode`,
  `vprint_nonunicode`) and [print.fun] (the `<print>` C-stream functions).
-/
