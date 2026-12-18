# Design

How the text of the draft maps to Lean.

## Shared core

`CppStd/Core.lean` is the only vocabulary shared by all units:

- `Conformance`: `wellFormed`, `illFormed`, `illFormedNDR`.
- `BehaviorClass`: `defined`, `unspecified`, `implementationDefined`,
  `localeSpecific`, `conditionallySupported`, `erroneous`, `undefined`.
- `CV`, `Fundamental`, `CppType`, `QualType`: cv-qualification and types,
  including pointers, references, arrays, functions, classes, enumerations
  and pointers to members.
- `ValueCategory`, `StorageDuration`, `Linkage`.
- `Implementation`: implementation parameters and the representable ranges
  derived from them.

## Grammar

`CppStd/Grammar/Basic.lean` defines symbols (`Sym.t` terminal, `Sym.nt`
nonterminal, `Sym.opt` optional, `Sym.prose` for sets the draft describes in
words), rules, and the derivation relations `Derives` and `DerivesSeq`.
`CppStd/Grammar/Rules.lean` holds the rules extracted from the draft's `bnf` blocks by
`tools/extract_grammar.py`.

## Units

A unit is a contiguous line range of one draft source file, at most about
2,600 lines, cut at subclause boundaries (`tools/units.py`). Unit
`containers-01` is module `CppStd.U.Containers01`; large units are split into
helper modules under `CppStd/U/Containers01/`. Declarations live in namespace
`CppStd.<Unit>` or `CppStd.U.<Unit>`.

A unit imports only `CppStd.Core`, `CppStd.Grammar`, `CppStd.Lex.*` and its
own helpers. Anything it needs from another clause is a parameter or a small
local definition whose docstring names the owning subclause.

## Conventions for the draft's kinds of statement

| In the draft | In Lean |
|---|---|
| Definition of a term | `def`, `inductive` or `structure` |
| "shall", "is ill-formed", "no diagnostic required" | A predicate or function returning `Conformance` |
| Undefined, unspecified, implementation-defined behavior | A function returning `BehaviorClass`, or a field of a structure of implementation choices carrying the draft's constraints |
| Precisely specified algorithm | An executable function |
| Library function (*Preconditions*, *Effects*, *Returns*, *Postconditions*, *Throws*, *Complexity*) | A specification structure relating abstract state before and after |
| Class synopsis | The signatures of those specifications |
| Table | Lean data with the same rows |
| Implied property (an equivalence, a strict weak order, a round trip) | A theorem, where tractable |
| Example | `#guard` or `example ... := by decide`, where the model can express it |
| Note | Not formalized separately |

Every declaration has a docstring citing the label and paragraph, for
example `/-- [expr.add]/4 ... -/`.

## What is ruled out

`sorry`, `axiom`, `unsafe`, `native_decide`, `opaque` and `partial` do not
appear. Vacuous placeholders (`def p : Prop := True`, `theorem t : True`,
empty structures, declarations that only restate prose as a string) are not
accepted as coverage; a paragraph without real content is recorded as a gap
in the unit's coverage file.

## Coverage records

`coverage/<unit-id>.json` lists, for each subclause label in the unit, the
number of numbered paragraphs, the number formalized, the Lean declarations
and a free-text description of gaps. `tools/integrate.py` turns these into
`COVERAGE.md` with one status per subclause:

- `full`: every paragraph is recorded as formalized.
- `partial`: some are.
- `heading`: the subclause has no paragraphs or declarations of its own (it
  only contains nested subclauses).
- `none`: paragraphs exist and none are formalized.
