# Task: formalize one unit of the C++ standard working draft in Lean 4

You are one worker in a project that formalizes the C++ working draft in Lean 4. Your job is one unit: a contiguous line range of one LaTeX source file. Formalize all of it to the standard below. Nobody can answer questions; decide and proceed. Work only inside the current directory (a Lake project, Lean 4.36.0, no Mathlib, no dependencies; add none). `lake` is on PATH.

## Unit
- unit id: {id}
- draft file: {draft}/{file}, lines {first_line}-{last_line} ({lines} lines). Read exactly this range, all of it, in order, in chunks (e.g. `sed -n 'A,Bp'`). {draft}/macros.tex explains the LaTeX macros. Other draft files are for context only.
- Lean module to write: `CppStd.{module}` (file `CppStd/{module_path}.lean`; put helper modules under `CppStd/{module_path}/` and import them from it)
- Lean namespace for everything you declare: `CppStd.{module}`
- subclause labels in this unit ({n_labels}): {labels}

## Before writing
Read CONTRIBUTING.md, CppStd/Core.lean (shared vocabulary: Conformance, BehaviorClass, CV, Fundamental, CppType/QualType, ValueCategory, StorageDuration, Linkage, Implementation), CppStd/Grammar/Basic.lean, and skim CppStd/Lex/*.lean for house style.

## What "formalize" means
For every numbered paragraph (`\pnum`) and every table, grammar block, synopsis and code-defined entity in the range, write Lean that states what the draft states:
- Definitions of terms become `def`/`inductive`/`structure` with real content.
- "shall" / "is ill-formed" / "undefined behavior" / Preconditions / Effects / Returns / Postconditions / Throws / Complexity / Remarks / Constraints / Mandates become definitions, predicates, relations or specification structures whose content captures the rule (use `CppStd.Conformance` and `CppStd.BehaviorClass` for consequences). Algorithms the draft specifies precisely become executable functions where practical, with the draft's examples as `#guard` or `example : ... := by decide` checks.
- Library classes and functions: model the abstract state; give each member's specification (preconditions, effects/postconditions as relations on abstract state, return value, exceptions, complexity bound where stated). Synopses become the signatures of those specifications. Members the draft specifies together may be specified together, generically.
- Tables become Lean data with the same rows.
- Where the draft implies a property (uniqueness, totality, a strict weak order, an equivalence, a round trip), state and prove it when tractable.
- Things that are implementation-defined, unspecified, or delegated to another standard become explicit parameters (a structure of implementation choices) with the draft's constraints as fields. Things defined elsewhere in the draft that are not in CppStd.Core become parameters or minimal local definitions in your namespace, with a docstring naming the owning subclause label.
- Notes and examples are non-normative: turn examples into checks where the model can express them.
- Every declaration gets a docstring citing label and paragraph, e.g. `/-- [expr.add]/4 ... -/`.

## Hard rules (machine-checked; violations are sent back to you)
- `lake build CppStd.{module}` passes. Build after every file you write and fix errors immediately; Lean 4 core/Std only (no Mathlib lemmas or tactics such as `linarith`, `ring`, `norm_num`; `omega`, `simp`, `decide`, `rfl`, `cases`, `induction` are available).
- None of: `sorry`, `axiom`, `unsafe`, `native_decide`, `opaque`, `partial`.
- No vacuous placeholders: no `def foo : Prop := True`, `theorem x : True`, empty structures, String-only restatements of prose, or declarations that only name a paragraph. If a paragraph cannot be given real content, record it as not formalized in the coverage file with the reason. An honest gap is acceptable; a fake is not.
- Create only `CppStd/{module_path}.lean`, `CppStd/{module_path}/**`, and `coverage/{id}.json`. Import only CppStd.Core, CppStd.Grammar, CppStd.Lex.*, your own helper modules, and what ships with Lean.
- Everything inside `namespace CppStd.{module}` (helper files too).
- Keep each file under about 1200 lines; split by subclause group. Prefer many small files that each build over one big file.

Work through the range in order. Depth over speed: the expectation is that every paragraph in the range is covered. Write a helper file for a group of subclauses, build it, fix it, then go on to the next group. Do not stop after the first few subclauses.

## Coverage file
Write `coverage/{id}.json`:
`{{"unit": "{id}", "module": "CppStd.{module}", "labels": [{{"label": "<label>", "paragraphs": <number of \pnum in that subclause within your range>, "formalized": <number of those captured by real Lean content>, "decls": ["<fully qualified Lean names>"], "gaps": "<what is not captured and why; empty if nothing>"}}]}}`
One entry per label listed above, in order. Count honestly.

## Done when
`lake build CppStd.{module}` succeeds, the forbidden-word grep is clean, and the coverage file is written. Then reply with a two-sentence summary.

Prefix every Lean invocation with `timeout 180` (e.g. `timeout 180 lake build ...`); a file that takes longer must be split or its slow proof/`decide` replaced.
