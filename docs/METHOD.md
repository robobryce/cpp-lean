# Method

How the project was produced, and how to regenerate or extend it.

## Pipeline

1. **Inventory.** `tools/units.py` reads the draft's LaTeX sources and writes
   `units.json`: 146 units covering all 3,503 subclause labels.
2. **Grammar.** `tools/extract_grammar.py` turns the draft's `bnf` blocks
   into `CppStd/Grammar/Rules.lean`.
3. **Foundation.** `CppStd/Core.lean` and `CppStd/Lex/` were written first,
   so that all units share one vocabulary.
4. **Units.** One AI coding agent per unit read its line range of the draft
   and wrote the unit's module and coverage record, following
   `tools/pi_task.md`. 42 units were written by Devin sessions
   (`tools/workflow.py`) and 104 by the Pi coding agent running the GLM 5.4
   model (`tools/pi_run.py`). The runner rebuilt each unit, scanned it for
   forbidden constructs and placeholder patterns, compared its coverage
   record with the unit's labels, and sent failures back to the agent.
5. **Gap pass.** `tools/pi_gaps.py` sent every subclause with unformalized
   paragraphs back to an agent for a second attempt.
6. **Integration.** `tools/integrate.py` validated each unit's files again,
   copied them into the project, and regenerated `CppStd/Units.lean` and
   `COVERAGE.md`. The full project was then built with `lake build`.

## Regenerating

Check out the draft at the pinned commit and pass its `source` directory to
the generators:

```sh
python3 tools/units.py /path/to/draft/source > units.json
python3 tools/extract_grammar.py /path/to/draft/source > CppStd/Grammar/Rules.lean
python3 tools/integrate.py [unit-archive.tar.gz ...]   # CppStd/Units.lean, COVERAGE.md
lake build
```

`integrate.py` with no arguments only regenerates `CppStd/Units.lean` and
`COVERAGE.md` from the files already in the repository.

`tools/pi_run.py` and `tools/pi_gaps.py` need the `pi` agent on `PATH`,
configured with a model; the endpoint used for this project no longer exists.

## Improving a unit

1. Find the unit and its gaps in `COVERAGE.md`.
2. Edit the files under `CppStd/<Clause>/PartNN/`, keeping to the conventions in
   [DESIGN.md](DESIGN.md).
3. Update `coverage/<unit-id>.json`.
4. Run `lake build CppStd.<Clause>.PartNN`, then `python3 tools/integrate.py` and
   `lake build`.
