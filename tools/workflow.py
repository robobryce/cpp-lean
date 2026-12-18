import os
import asyncio
import json

BASE = os.environ["CPP_LEAN_BASE_URL"]  # URL of a tarball of this repository
COMMIT = "f4ba2442b70de1934f88d00d66d45ada4a26de5c"
UNITS = json.load(open("/home/ubuntu/repos/cpp-lean/units.json"))

SCHEMA = {
    "type": "object",
    "properties": {
        "attachment_url": {"type": "string", "description": "URL returned by upload_attachment for the result tarball"},
        "build_passed": {"type": "boolean"},
        "labels_full": {"type": "integer"},
        "labels_partial": {"type": "integer"},
        "labels_none": {"type": "integer"},
        "summary": {"type": "string"},
    },
    "required": ["attachment_url", "build_passed", "labels_full", "labels_partial", "labels_none", "summary"],
}

PROMPT = """You are one worker in a project that formalizes the C++ standard working draft in Lean 4. Your job is one unit: a contiguous line range of one LaTeX source file of the draft. Formalize all of it, to the standard below, and hand back a tarball. Do not ask the user questions; there is no one to answer. Do not open PRs or create repositories.

## Unit
- unit id: {id}
- draft file: source/{file}, lines {first_line}-{last_line} ({lines} lines)
- Lean module to write: CppStd.{module}  (file CppStd/{module_path}.lean; you may add helper modules under CppStd/{module_path}/ and import them from it)
- Lean namespace for everything you declare: CppStd.{module}
- subclause labels in this unit ({n_labels}): {labels}

## Setup
1. The base project tarball is attached: ATTACHMENT:"{base}"
   Extract it (it unpacks to cpp-lean/). It is a Lake project (Lean 4.36.0, no Mathlib, no dependencies; do not add any).
2. Install Lean: curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y ; then use ~/.elan/bin/lake. Run `lake build` in cpp-lean/ once to confirm the base builds.
3. Get the draft: git clone https://github.com/cplusplus/draft && git -C draft checkout {commit}. Read exactly your line range of source/{file} (all of it, in order; it is LaTeX). source/macros.tex explains the macros. You may read other parts of the draft for context only.
4. Read cpp-lean/CONTRIBUTING.md, CppStd/Core.lean (shared vocabulary: Conformance, BehaviorClass, CV, Fundamental, CppType/QualType, ValueCategory, StorageDuration, Linkage, Implementation), CppStd/Grammar/Basic.lean, and skim CppStd/Lex/*.lean for the house style.

## What "formalize" means here
For every numbered paragraph (\\pnum) and every table, grammar block, synopsis and code-defined entity in your range, write Lean that states what the draft states:
- Definitions of terms become Lean `def`/`inductive`/`structure` definitions with real content.
- "shall"/"is ill-formed"/"undefined behavior"/"Preconditions"/"Effects"/"Returns"/"Postconditions"/"Throws"/"Complexity"/"Remarks"/"Constraints"/"Mandates" rules become definitions, predicates, relations or specification structures whose content captures the rule (use CppStd.Conformance and CppStd.BehaviorClass for consequences). Algorithms the draft specifies precisely become executable functions where practical, with the draft's examples as `#guard`/`example ... := by decide` checks.
- Library classes and functions: model the abstract state, give each member's specification (preconditions, effects/postconditions as relations on abstract state, return value, exceptions, complexity bound where stated). Synopses become the signatures of those specifications. Family members that the draft specifies together may be specified together, generically.
- Tables become Lean data with the same rows.
- Where the draft proves or implies a property (uniqueness, totality, an ordering being a strict weak order, an equivalence, a round-trip), state and prove it when the proof is tractable.
- Things the draft leaves implementation-defined, unspecified, or delegates to another standard (ISO C, Unicode, ISO/IEC 60559, POSIX, ...) become explicit parameters (a structure of implementation choices) with the constraints the draft imposes as fields. Things defined in other parts of the draft that you need and that are not in CppStd.Core become parameters or minimal local definitions in your namespace, with a docstring naming the owning subclause label.
- Notes and examples are non-normative: turn examples into checks where your model can express them; notes need no declaration.
- Every declaration gets a docstring citing the subclause label and paragraph, e.g. `/-- [expr.add]/4 ... -/`.

Hard rules (your output is machine-checked against them and rejected otherwise):
- `lake build` passes with your module imported from CppStd.lean (add `import CppStd.{module}` there for your own build; that edit is not part of your deliverable).
- No `sorry`, no `axiom`, no `unsafe`, no `native_decide`, no `partial def` used to dodge termination of specification functions, no `opaque` or `constant` to hide content.
- No vacuous placeholders: nothing like `def foo : Prop := True`, `theorem x : True`, structures with no meaningful fields, String-only restatements of prose, or declarations that merely name a paragraph. If a paragraph cannot be given real content, record it as not formalized in the coverage file with the reason. An honest gap is acceptable; a fake is not.
- Only create files CppStd/{module_path}.lean, CppStd/{module_path}/**, and coverage/{id}.json. Import only CppStd.Core, CppStd.Grammar, CppStd.Lex.*, your own helper modules, and Lean core/Std that ships with the toolchain. Do not import other CppStd.U modules (they are being written concurrently and you cannot see them).
- Declare everything inside `namespace CppStd.{module}`.
- Keep individual files under about 1500 lines so they compile quickly; split into helper modules as needed.

Work through the range in order. Depth over speed: this unit is your entire job, and the expectation is that every paragraph in the range is covered. Build frequently.

## Coverage file
Write cpp-lean/coverage/{id}.json:
{{"unit": "{id}", "module": "CppStd.{module}", "labels": [{{"label": "<subclause label>", "paragraphs": <number of \\pnum in that subclause within your range>, "formalized": <number of those paragraphs captured by real Lean content>, "decls": ["<fully qualified Lean names>", ...], "gaps": "<what is not captured and why; empty string if nothing>"}}, ...]}}
One entry per label listed above, in order. Count honestly.

## Deliver
1. Final check from cpp-lean/: `lake build` succeeds; `grep -rnE "\\b(sorry|axiom|native_decide|unsafe)\\b" CppStd/{module_path}.lean CppStd/{module_path}/` finds nothing outside comments.
2. From cpp-lean/: tar czf /tmp/{id}.tar.gz CppStd/{module_path}.lean $(test -d CppStd/{module_path} && echo CppStd/{module_path}) coverage/{id}.json
3. Upload /tmp/{id}.tar.gz with the upload_attachment tool and report the returned URL as attachment_url in your structured output, together with build_passed, the number of labels fully formalized (labels_full), partially (labels_partial), not at all (labels_none), and a two-sentence summary.{retry}
"""


def prompt_for(u, retry=""):
    return PROMPT.format(base=BASE, commit=COMMIT, retry=retry,
                         labels=", ".join(u["labels"]),
                         **{k: u[k] for k in ("id", "file", "first_line", "last_line", "lines", "module", "module_path", "n_labels")})


async def run_unit(u):
    for attempt in range(3):
        retry = "" if attempt == 0 else f"\n\n(This is attempt {attempt + 1}; an earlier worker for this unit did not deliver.)"
        try:
            r = await agent(prompt_for(u, retry), phase="formalize", schema=SCHEMA,
                            label=u["id"])
            log(f"{u['id']}: build={r['build_passed']} full={r['labels_full']} partial={r['labels_partial']} "
                f"none={r['labels_none']} url={r['attachment_url']}")
            if r["build_passed"] and r["attachment_url"].startswith("http"):
                return {"id": u["id"], **r}
        except WorkflowAgentError as e:
            log(f"{u['id']}: attempt {attempt + 1} failed: {e}")
    return {"id": u["id"], "failed": True}


async def main():
    await register_workflow({
        "name": "cpp-standard-lean",
        "description": "Formalize the C++ working draft in Lean 4, one unit per contiguous range of a draft source file",
        "product": "CppStd (Lean 4 formalization of cplusplus/draft)",
        "soft_time_limit_minutes": 60,
        "subscribe": "none",
        "phases": [{"title": "formalize",
                    "detail": "Formalize one draft unit, build it, and upload the result tarball",
                    "labels": [u["id"] for u in UNITS]}],
    })
    results = await parallel([(lambda u=u: run_unit(u)) for u in UNITS])
    json.dump(results, open("/home/ubuntu/repos/cpp-lean/workflow-results.json", "w"), indent=1, sort_keys=True)
    failed = [r["id"] for r in results if r.get("failed")]
    log(f"done: {len(results) - len(failed)}/{len(results)} units delivered; failed: {failed}")

asyncio.run(main())
