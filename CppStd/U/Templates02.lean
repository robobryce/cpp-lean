import CppStd.U.Templates02.Model
import CppStd.U.Templates02.Decl
import CppStd.U.Templates02.Type
import CppStd.U.Templates02.Variadic
import CppStd.U.Templates02.Friend
import CppStd.U.Templates02.Fct
import CppStd.U.Templates02.Partial
import CppStd.U.Templates02.Alias
import CppStd.U.Templates02.Concept

/-!
# Unit templates-02: [temp.type] – [temp.concept]

Draft: `source/templates.tex`, lines 2551–4899, subclauses [temp.type] through
[temp.concept]. The formalization is split by subclause group:

* `CppStd.U.Templates02.Model`: the semantic model (types, expressions, the pattern
  language used for deduction, constraints, template parameters, constant values).
* `CppStd.U.Templates02.Decl`: declarations (class templates, function templates,
  members, access, scopes).
* `CppStd.U.Templates02.Type`: [temp.type], [temp.decls.general], [temp.class.general],
  [temp.mem.*], [temp.deduct.guide], [temp.mem].
* `CppStd.U.Templates02.Variadic`: [temp.variadic].
* `CppStd.U.Templates02.Friend`: [temp.friend].
* `CppStd.U.Templates02.Fct`: [temp.fct.general], [temp.over.link], [temp.func.order].
* `CppStd.U.Templates02.Partial`: [temp.spec.partial.general], [temp.spec.partial.match],
  [temp.spec.partial.order], [temp.spec.partial.member].
* `CppStd.U.Templates02.Alias`: [temp.alias].
* `CppStd.U.Templates02.Concept`: [temp.concept].
-/
