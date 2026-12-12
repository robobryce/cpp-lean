import CppStd.Grammar.Rules

/-! Sanity checks on the extracted grammar, evaluated by the kernel-independent
compiler (`#guard`): the build fails if the draft's grammar changes shape. -/

namespace CppStd.Grammar

#guard rules.length == 423
#guard rules.duplicates == []
/- The only nonterminals the draft uses in productions without a `bnf`
definition: three keywords produced in translation phase 4 ([cpp.module],
[cpp.import]) and `pp-token`, a misspelling of `preprocessing-token` in
[cpp.pre]. -/
#guard rules.undefined == ["import-keyword", "module-keyword", "export-keyword", "pp-token"]

end CppStd.Grammar
