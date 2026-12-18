import CppStd.Basic.Part01.Pre
import CppStd.Basic.Part01.Def
import CppStd.Basic.Part01.Odr
import CppStd.Basic.Part01.Scope
import CppStd.Basic.Part01.ScopeDecl
import CppStd.Basic.Part01.Pdecl
import CppStd.Basic.Part01.Scopes

/-!
# Unit basic-01: [basic] General

Formalization of [basic] ([basic.pre]–[basic.scope.contract]) of the C++
working draft, in Lean 4 without Mathlib. Every declaration lives in the
namespace `CppStd.Basic.Part01`; the unit is split into helper modules:

| Module | Subclause | Content |
|---|---|---|
| `CppStd.Basic.Part01.Pre` | [basic.pre]/1–10 | Equality on the core type vocabulary, names ([basic.pre]/3–4), declarations ([basic.pre]/5), entities ([basic.pre]/8), variables ([basic.pre]/7), local entities ([basic.pre]/9), names in several translation units ([basic.pre]/10). |
| `CppStd.Basic.Part01.Def` | [basic.def]/1–5 | Redeclaration, first declaration ([basic.def]/1), definitions and the non-definition exceptions ([basic.def]/2), the definition examples ([basic.def]/2 example), object definitions ([basic.def]/5). |
| `CppStd.Basic.Part01.Odr` | [basic.def.odr]/1–20 | Definable items, the single-definition rule, potential results, functions named by expressions, odr-use of variables, structured bindings, `*this`, functions, odr-usability, definitions required, definition domains, reachable class definitions, injected declarations, definitions in multiple translation units, unnamed enumerations. |
| `CppStd.Basic.Part01.Scope` | [basic.scope], [basic.scope.scope]/1–2 | The scope graph: global, enclosing, immediate and intervening scopes; parent, inhabiting, target, host, belonging. |
| `CppStd.Basic.Part01.ScopeDecl` | [basic.scope.scope]/3–8 | Corresponding object parameters and signatures, corresponding declarations and overloads, name-independent declarations, potential conflicts, nominable declarations, scopes of instantiated templates. |
| `CppStd.Basic.Part01.Pdecl` | [basic.scope.pdecl]/1–17 | The locus of a declaration of each form, with a model of lookup by locus for the examples. |
| `CppStd.Basic.Part01.Scopes` | [basic.scope.block]–[basic.scope.contract] | Block, function parameter, lambda, namespace, class, enumeration, template parameter and contract-assertion scopes. |

Semantic facts owned by other clauses (name lookup, overload resolution,
linkage, reachability, constant-expression usability) enter as explicit
parameters; see `coverage/basic-01.json`.
-/
