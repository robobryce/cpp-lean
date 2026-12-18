# cpp-lean

**The C++ standard, written down in [Lean 4](https://lean-lang.org).**

The C++ standard is a couple of thousand pages of careful English. This project
restates it in a language a computer can check: every clause of the
[working draft](https://github.com/cplusplus/draft/tree/f4ba2442b70de1934f88d00d66d45ada4a26de5c)
(as of December 2026), from the lexer to the library to the annexes, has a
Lean module that turns its definitions, rules and tables into Lean
definitions, and its examples into checks that run every time the project
builds.

It is an experiment in how far AI agents can take a job like this, and it is
a draft, not an authority. See [What to expect](#what-to-expect).

## A taste

The standard says how an integer literal gets its type: take the list of
candidate types from a table, and use the first one that can represent the
value ([[lex.icon]/3](https://eel.is/c++draft/lex.icon#3)). Here is that
table and rule in Lean, from
[`CppStd/Lex/Integer.lean`](CppStd/Lex/Integer.lean):

```lean
/-- Table [lex.icon.type]: candidate types, in order. -/
def candidateTypes (decimal : Bool) (s : IntSuffix) : List LitIntType :=
  match s.unsigned, s.length, decimal with
  | false, .none, true  => [.int, .long, .llong]
  | false, .none, false => [.int, .uint, .long, .ulong, .llong, .ullong]
  | true,  .none, _     => [.uint, .ulong, .ullong]
  ...

def typeOfIntegerLiteral (W : LitIntWidths) (l : IntegerLiteral) : LitTypeResult :=
  let cands := candidateTypes (l.kind == .decimal) l.suffix
  match cands.find? (W.representable · l.value) with
  | some t => .standard t
  | none   => ...  -- [lex.icon]/4: an extended integer type, or ill-formed
```

Because it is a function, it can be run. These checks are part of the build;
on a platform with 32-bit `int` and 64-bit `long`:

```lean
#guard (parseIntegerLiteral "2147483648").map (typeOfIntegerLiteral lp64) = some (.standard .long)
#guard (parseIntegerLiteral "0x80000000").map (typeOfIntegerLiteral lp64) = some (.standard .uint)
```

And because it is Lean, properties can be proved about it, for every
platform and every literal at once:

```lean
/-- [lex.icon]/3: the chosen standard type is in the list and represents the value. -/
theorem typeOfIntegerLiteral_standard (W : LitIntWidths) (l : IntegerLiteral) (t : LitIntType)
    (h : typeOfIntegerLiteral W l = .standard t) :
    t ∈ candidateTypes (l.kind == .decimal) l.suffix ∧ W.representable t l.value = true
```

## Try it

You need [elan](https://github.com/leanprover/elan), the Lean installer. It
fetches the right Lean version for you.

```sh
git clone https://github.com/robobryce/cpp-lean
cd cpp-lean
lake build CppStd.Lex.Integer      # the example above; quick
lake build CppStd.Containers.Part01   # one part of the standard
lake build                         # all of it; about 3,000 modules, so it takes a while
```

Open the folder in VS Code with the
[Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
to hover over definitions and see checks and proofs evaluated as you read.

## Finding your favorite part of the standard

Every subclause of the standard has a label, such as `[container.reqmts]` or
`[expr.add]`. To find its Lean:

1. Search for the label in [COVERAGE.md](COVERAGE.md). The row tells you
   which unit it is in, e.g. `containers-01`, the first part of the
   containers clause.
2. Open that unit's folder, e.g. `CppStd/Containers/Part01/`.
3. Search there for the label. Every declaration has a comment naming the
   paragraph it comes from, like `/-- [container.reqmts]/12 ... -/`.

Some places to start:

| If you are curious about | Look at |
|---|---|
| Translation phases, line splicing, integer literals | [`CppStd/Lex/`](CppStd/Lex) |
| The grammar of C++ | [`CppStd/Grammar/`](CppStd/Grammar) |
| Types, value categories, behavior classes | [`CppStd/Core.lean`](CppStd/Core.lean) |
| Container requirements | [`CppStd/Containers/Part01/`](CppStd/Containers/Part01) |
| Calendar arithmetic in `<chrono>` | [`CppStd/Time/Part03/`](CppStd/Time/Part03) |
| The preprocessor | [`CppStd/Preprocessor/Part01/`](CppStd/Preprocessor/Part01) |

## How it is organized

The draft is cut into 146 *units*, each a few thousand lines of the
standard's source. Units are grouped by clause: the twelve units of the
containers clause are `CppStd/Containers/Part01` to `Part12`. All are built on a
small shared vocabulary in `CppStd/Core.lean`.

| Path | What is in it |
|---|---|
| `CppStd/Core.lean` | Vocabulary shared by everything |
| `CppStd/Grammar/` | The grammar, extracted from the draft |
| `CppStd/Lex/` | Lexical foundations |
| `CppStd/<Clause>/PartNN` | The 146 units, grouped by clause (`Containers`, `Ranges`, `Time`, ...) |
| `COVERAGE.md` | Which subclause is where, and how complete it is |
| `docs/` | [Design](docs/DESIGN.md), [method](docs/METHOD.md), and the [list of units](docs/UNITS.md) |

## By the numbers

| | |
|---|---|
| Subclauses of the standard | 3,503 |
| ... recorded as fully covered | 3,092 |
| ... recorded as partly covered | 26 |
| ... that are only headings | 385 |
| Lean source | about 571,000 lines in 1,510 files |
| Definitions, theorems, checks | about 38,000, 23,500 and 12,700 |
| Uses of `sorry` or `axiom` | 0 |
| Dependencies | none beyond Lean (no Mathlib) |

## What to expect

This was written almost entirely by AI coding agents, one per unit, in about a
day. Keep that in mind:

- **It type-checks; that does not make it right.** Lean guarantees the
  definitions are consistent and the proofs are valid. It cannot tell whether
  a definition says what the standard says. Very little has been reviewed by
  a person. Expect mistakes and oversimplifications.
- **The coverage numbers are the agents' own.** Each agent reported which
  paragraphs it captured. Nobody has verified the counts.
- **The parts are not yet one whole.** Each unit models what it needs from
  other clauses on its own. Two units that both talk about, say, iterators
  are not proved to mean the same thing, and there is no single abstract
  machine underneath.
- **The library is specified abstractly.** A container is a list of values
  plus an allocator; an operation is a precondition and a postcondition. It
  is not a model of C++ templates and concepts.
- **Some of it is thin.** Introductory paragraphs often become little more
  than a record of what a subclause covers, and about fifty notes and
  examples are listed in `COVERAGE.md` as not done.
- **It is a snapshot.** The draft keeps changing; this does not follow it.

If you find something wrong, an issue or pull request is welcome;
[docs/METHOD.md](docs/METHOD.md) explains how to change a unit.

This project is not affiliated with or endorsed by the C++ standards
committee (ISO/IEC JTC1/SC22/WG21).
