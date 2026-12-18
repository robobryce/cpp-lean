# cpp-lean

A Lean 4 formalization of the C++ standard working draft
([cplusplus/draft](https://github.com/cplusplus/draft) at commit
`f4ba2442b70de1934f88d00d66d45ada4a26de5c`).

Every clause of the draft, from [intro] through the library clauses and the
annexes, has a corresponding Lean module that states its definitions, rules,
library specifications and tables as Lean definitions, with proofs and
executable checks where the draft implies a property or gives an example.

## Status

| | |
|---|---|
| Draft units formalized | 146 of 146 |
| Subclauses fully covered | 3,092 |
| Subclauses partly covered | 26 |
| Headings with no paragraphs of their own | 385 |
| Numbered paragraphs captured | 17,164 of 17,214 (self-reported) |
| Lean source | about 571,000 lines in 1,510 files |
| Declarations | about 38,000 definitions, 23,500 theorems, 12,700 checks |

The whole project builds with no `sorry`, `axiom`, `unsafe`, `native_decide`
or `opaque`, and has no dependencies beyond Lean itself (no Mathlib).

Read [Limitations](#limitations) before relying on any of it.

## Building

Install [elan](https://github.com/leanprover/elan); it picks up the pinned
toolchain (`leanprover/lean4:v4.36.0`) from `lean-toolchain`.

```sh
git clone https://github.com/robobryce/cpp-lean
cd cpp-lean
lake build                         # everything (about 3,000 modules)
lake build CppStd.U.Containers01   # one unit
```

## Finding a subclause

1. Look up the draft's subclause label (for example `container.reqmts`) in
   [COVERAGE.md](COVERAGE.md). The row gives the unit (`containers-01`), how
   many paragraphs are captured, and any recorded gaps.
2. Open the unit's module: `CppStd/U/Containers01.lean` and the files under
   `CppStd/U/Containers01/`. [docs/UNITS.md](docs/UNITS.md) lists every unit
   with its draft file and line range.
3. Search for the label. Each declaration's docstring cites the label and
   paragraph it formalizes, e.g. `/-- [container.reqmts]/12 ... -/`.

`coverage/<unit-id>.json` holds the same information per unit, including the
names of the Lean declarations for each subclause.

## Layout

| Path | Contents |
|---|---|
| `CppStd/Core.lean` | Shared vocabulary: conformance, behavior classes, cv-qualification, types, value categories, storage duration, linkage, implementation parameters |
| `CppStd/Grammar/` | The draft's grammar rules as a context-free grammar with a derivation relation, generated from the `bnf` blocks |
| `CppStd/Lex/` | Character sets, translation phases 1 and 2, tokens, integer literals |
| `CppStd/U/<Unit>.lean`, `CppStd/U/<Unit>/` | One formalization unit each; see [docs/UNITS.md](docs/UNITS.md) |
| `CppStd/Units.lean` | Imports every unit (generated) |
| `coverage/` | Per-unit coverage records |
| `COVERAGE.md` | Per-subclause coverage report (generated) |
| `units.json` | The unit inventory: draft file, line range and labels of each unit |
| `tools/` | Scripts that generated the inventory and grammar, ran the workers and integrated their output |

More detail: [docs/DESIGN.md](docs/DESIGN.md) for how the draft's text maps
to Lean, and [docs/METHOD.md](docs/METHOD.md) for how the project was
produced and how to regenerate or extend it.

## Limitations

- **Machine-written, lightly reviewed.** Almost all of the Lean was written by
  AI coding agents, one unit per agent. Scripts checked that every unit
  builds, uses no forbidden constructs, and avoids the obvious vacuous
  placeholders. Only a handful of files were read by a person or by the
  integrating agent. That a definition type-checks does not show that it
  says what the draft says.
- **Coverage is self-reported.** Each agent counted the paragraphs it
  captured. The reported total (17,214) is higher than the number of `\pnum`
  markers in the source ranges (17,009), so the counts are not exact.
- **Not one unified semantics.** Each unit builds on `CppStd.Core` and models
  what it needs from other clauses as parameters or local definitions.
  Definitions of the same concept in different units are not proved to agree,
  and there is no single abstract machine that all clauses refer to.
- **Library clauses are specifications over abstract state.** For example a
  container is modeled as a list of values plus an allocator, and each
  operation as a precondition/postcondition specification. They are not C++
  `concept` definitions checked against a model of the type system.
- **Some paragraphs are thin or open.** Scope and introductory paragraphs are
  often formalized only as data describing what the subclause covers. Fifty
  paragraphs, mostly notes and examples, are recorded as not formalized; each
  is listed with its reason in `COVERAGE.md`.
- **Pinned to one draft commit.** The draft changes continuously; nothing
  here tracks it.

This project is not affiliated with or endorsed by ISO/IEC JTC1/SC22/WG21.
