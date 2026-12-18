import CppStd.Preprocessor.Part02.Token
import CppStd.Preprocessor.Part02.Pragma

/-!
# [cpp.pragma.op] Pragma operator

Unit `preprocessor-02`: `source/preprocessor.tex`, lines 2601–2638.

- [cpp.pragma.op]/1 — `CppStd.Preprocessor.Part02.destringize`, `PragmaOperator`,
  `PragmaOperator.process`, `removePragmaOperators`.
- [cpp.pragma.op]/2 (example) — checks at the end of
  `CppStd/Preprocessor/Part02/Pragma.lean`.

The supporting definitions (a local model of preprocessing tokens and of
translation phase 3, the implementation-defined behavior of pragma directives,
and a local model of stringizing) live in `CppStd/Preprocessor/Part02/`.
-/
