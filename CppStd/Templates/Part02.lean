import CppStd.Templates.Part02.Model
import CppStd.Templates.Part02.Decl
import CppStd.Templates.Part02.Type
import CppStd.Templates.Part02.Variadic
import CppStd.Templates.Part02.Friend
import CppStd.Templates.Part02.Fct
import CppStd.Templates.Part02.Partial
import CppStd.Templates.Part02.Alias
import CppStd.Templates.Part02.Concept

/-!
# Unit templates-02: [temp.type] – [temp.concept]

Draft: `source/templates.tex`, lines 2551–4899, subclauses [temp.type] through
[temp.concept]. The formalization is split by subclause group:

* `CppStd.Templates.Part02.Model`: the semantic model (types, expressions, the pattern
  language used for deduction, constraints, template parameters, constant values).
* `CppStd.Templates.Part02.Decl`: declarations (class templates, function templates,
  members, access, scopes).
* `CppStd.Templates.Part02.Type`: [temp.type], [temp.decls.general], [temp.class.general],
  [temp.mem.*], [temp.deduct.guide], [temp.mem].
* `CppStd.Templates.Part02.Variadic`: [temp.variadic].
* `CppStd.Templates.Part02.Friend`: [temp.friend].
* `CppStd.Templates.Part02.Fct`: [temp.fct.general], [temp.over.link], [temp.func.order].
* `CppStd.Templates.Part02.Partial`: [temp.spec.partial.general], [temp.spec.partial.match],
  [temp.spec.partial.order], [temp.spec.partial.member].
* `CppStd.Templates.Part02.Alias`: [temp.alias].
* `CppStd.Templates.Part02.Concept`: [temp.concept].
-/
