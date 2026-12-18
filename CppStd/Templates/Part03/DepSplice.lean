import CppStd.Core
import CppStd.Templates.Part03.Syntax
import CppStd.Templates.Part03.Dependence

/-!
# [temp.dep.splice] Dependent splice specifiers, [temp.dep.namespace]
Dependent namespaces, [temp.dep.temp] Dependent template arguments
-/

namespace CppStd.Templates.Part03

/-! ## [temp.dep.splice]/1: dependent splice specifiers -/

/-- [temp.dep.splice]/1: a `splice-specifier` is dependent if its converted
`constant-expression` is value-dependent. -/
theorem spliceDependent_splice (c : Ctx) (fuel : Nat) (e : Expr) :
    spliceDependent c (fuel + 1) (.splice e) = exprValueDependent c fuel e := by
  simp [spliceDependent]

/-- [temp.dep.splice]/1: a `splice-specialization-specifier` is dependent if
its `splice-specifier` is dependent or if any of its template arguments are
dependent. -/
theorem spliceDependent_specialization (c : Ctx) (fuel : Nat) (s : SpliceSpec) (args : List TemplateArg) :
    spliceDependent c (fuel + 1) (.specialization s args) =
      (spliceDependent c fuel s || listArgDependent c fuel args) := by
  simp [spliceDependent]

/-- A `splice-scope-specifier` ([basic.splice]):
`splice-specifier ::` or `splice-specialization-specifier ::`. -/
structure SpliceScopeSpecifier where
  /-- The splice-specifier or splice-specialization-specifier. -/
  inner : SpliceSpec
  deriving Repr, Inhabited

/-- [temp.dep.splice]/1: a `splice-scope-specifier` is dependent if its
`splice-specifier` or `splice-specialization-specifier` is dependent. -/
def spliceScopeDependent (c : Ctx) (fuel : Nat) (s : SpliceScopeSpecifier) : Bool :=
  spliceDependent c fuel s.inner

namespace ExampleSplice

/-- `template<auto T, auto NS> void fn() { using a = [:T:]<1>; ... }`: `T` and
`NS` are constant template parameters, so `T` and `NS` are value-dependent
and `[:T:]`, `[:NS:]` are dependent. -/
def ctx : Ctx := { declsOf := fun n => if n == "T" || n == "NS" then [.constantTemplateParam (.named (.unqualified "std::meta::info" false false []))] else [] }

/-- `[:T:]<1>`. -/
def a : SpliceSpec := .specialization (.splice (.id (.unqualified "T" false false []))) [.constant (.literal "1")]
/-- `[:NS:]::template TCls<1>::v`. -/
def scope : SpliceScopeSpecifier := ⟨.splice (.id (.unqualified "NS" false false []))⟩

end ExampleSplice

namespace ExampleSplice
open ExampleSplice in
#guard exprValueDependent ctx 10 (.id (.unqualified "T" false false [])) == true
#guard spliceDependent ctx 10 (.splice (.id (.unqualified "T" false false []))) == true
-- `[:T:]<1>` is dependent because `[:T:]` is dependent.
#guard spliceDependent ctx 10 a == true
#guard spliceScopeDependent ctx 10 scope == true
-- A splice of a non-dependent constant expression is not dependent.
#guard spliceDependent ctx 10 (.splice (.literal "1")) == false
#guard spliceDependent ctx 10 (.specialization (.splice (.literal "1")) [.type (.param 0)]) == true
#guard spliceDependent ctx 10 (.specialization (.splice (.literal "1")) [.type (.named (.unqualified "int" false false []))]) == false

/-- Example [temp.dep.splice]/3: `template<template<class> class X> struct S { [:^^X:]<int, float> m; };` —
`^^X` is value-dependent since `X` is the name of a template parameter, so
`[:^^X:]` is dependent; `S<V1>` is ill-formed as `V1<int, float>` has too
many template arguments, `S<V2>` is OK. -/
def ctxX : Ctx := { reflectionNameDependent := fun i => i.ident? == some "X" }

#guard exprValueDependent ctxX 10 (.reflectName (.unqualified "X" false false [])) == true
#guard spliceDependent ctxX 10 (.splice (.reflectName (.unqualified "X" false false []))) == true

/-- Whether a template template argument accepts the given number of type
arguments ([temp.arg.template]). -/
def acceptsArity (params : Nat) (args : Nat) : Conformance := if args ≤ params then .wellFormed else .illFormed

-- `template<class> struct V1 {}` and `template<class, class = int> struct V2 {}`.
#guard acceptsArity 1 2 == .illFormed
#guard acceptsArity 2 2 == .wellFormed

end ExampleSplice

/-! ## [temp.dep.namespace]/1: dependent namespaces -/

/-- A `namespace-alias-definition` whose `qualified-namespace-specifier` (if
any) and `splice-specifier` (if any) are as given. -/
structure NamespaceAlias where
  /-- The `qualified-namespace-specifier`, if any. -/
  qualified : Option IdExpr
  /-- The `splice-specifier`, if any. -/
  splice : Option SpliceSpec
  deriving Repr, Inhabited

/-- [temp.dep.namespace]/1: a namespace alias is dependent if it is introduced
by a `namespace-alias-definition` whose `qualified-namespace-specifier` (if
any) is a dependent qualified name or whose `splice-specifier` (if any) is
dependent. -/
def namespaceAliasDependent (c : Ctx) (fuel : Nat) (a : NamespaceAlias) : Bool :=
  (a.qualified.map (qualifiedNameDependent c fuel)).getD false ||
    (a.splice.map (spliceDependent c fuel)).getD false

/-- [temp.dep.namespace]/1: a `namespace-name` is dependent if it names a
dependent namespace alias. -/
def namespaceNameDependent (c : Ctx) (fuel : Nat) (aliases : Name → Option NamespaceAlias) (n : Name) : Bool :=
  (aliases n).map (namespaceAliasDependent c fuel) |>.getD false

namespace ExampleDependentNamespace

/-- `template<std::meta::info R> int fn() { namespace Alias = [:R:]; return typename Alias::T{}; }` -/
def aliases : Name → Option NamespaceAlias := fun n => if n == "Alias" then some ⟨none, some (.splice (.id (.unqualified "R" false false [])))⟩ else none

/-- `R` is a constant template parameter (of type `std::meta::info`), so it is
value-dependent; a context named by a dependent namespace name is dependent. -/
def ctx : Ctx :=
  { declsOf := fun n => if n == "R" then [.constantTemplateParam (.named (.unqualified "std::meta::info" false false []))] else []
    contextDependent := fun ns => ns == ["Alias"] }

end ExampleDependentNamespace

namespace ExampleDependentNamespace
open ExampleDependentNamespace in
-- `[:R:]` is dependent, so `Alias` is dependent, so `typename Alias::T` is a
-- dependent qualified name although `NS::T` is `int` in the instantiation.
#guard spliceDependent ctx 10 (.splice (.id (.unqualified "R" false false []))) == true
#guard namespaceNameDependent ctx 10 aliases "Alias" == true
#guard namespaceNameDependent ctx 10 aliases "NS" == false
#guard qualifiedNameDependent ctx 10 (.qualified ["Alias"] "T" false false []) == true
-- An alias whose qualified-namespace-specifier is not dependent is not dependent.
#guard namespaceAliasDependent ctx 10 ⟨some (.qualified [] "NS" false false []), none⟩ == false

end ExampleDependentNamespace

/-! ## [temp.dep.temp]/1–5: dependent template arguments -/

/-- [temp.dep.temp]/1: a type `template-argument` is dependent if the type it
specifies is dependent. -/
theorem argDependent_type (c : Ctx) (fuel : Nat) (t : TypeExpr) :
    argDependent c (fuel + 1) (.type t) = typeDependent c fuel t := by
  simp [argDependent]

/-- [temp.dep.temp]/2: a constant `template-argument` is dependent if its
type is dependent or the constant expression it specifies is value-dependent. -/
theorem argDependent_constant (c : Ctx) (fuel : Nat) (e : Expr) (h : c.constantArgDesignatesMember e = false) :
    argDependent c (fuel + 1) (.constant e) = (exprTypeDependent c fuel e || exprValueDependent c fuel e) := by
  simp [argDependent, h]

/-- [temp.dep.temp]/3: a constant `template-argument` is also dependent if the
corresponding constant template parameter is of reference or pointer type and
the argument designates or points to a member of the current instantiation or
a member of a dependent type. -/
theorem argDependent_constant_designatesMember (c : Ctx) (fuel : Nat) (e : Expr)
    (h : c.constantArgDesignatesMember e = true) : argDependent c (fuel + 1) (.constant e) = true := by
  simp [argDependent, h]

/-- [temp.dep.temp]/4: a template argument is dependent if it is a pack
expansion. -/
theorem argDependent_packExpansion (c : Ctx) (fuel : Nat) (a : TemplateArg) :
    argDependent c (fuel + 1) (.packExpansion a) = true := by
  simp [argDependent]

/-- [temp.dep.temp]/5: a template template argument is dependent if it names
a template parameter or its terminal name is dependent. -/
theorem argDependent_template_param (c : Ctx) (fuel : Nat) (i : Nat) :
    argDependent c (fuel + 1) (.template (.param i)) = true := by
  simp [argDependent]

theorem argDependent_template_named (c : Ctx) (fuel : Nat) (ns : List Name) (n : Name) (h : c.templateArgTerminalDependent (.named ns n) = true) :
    argDependent c (fuel + 1) (.template (.named ns n)) = true := by
  simp [argDependent, h]

/-- The constant template parameter is of pointer type and the argument
`&C::x` designates a member of a class that is the current instantiation. -/
def ctxPtr : Ctx := { constantArgDesignatesMember := fun e => e matches .unary "&" (.id (.qualified _ "x" _ _ _)) }

#guard argDependent ctxPtr 10 (.constant (.unary "&" (.id (.qualified ["C"] "x" false false [])))) == true
-- A constant template argument that is neither of dependent type nor value-dependent.
#guard argDependent {} 10 (.constant (.literal "1")) == false
-- A constant argument naming a constant template parameter is value-dependent, hence dependent.
#guard argDependent { declsOf := fun n => if n == "N" then [.constantTemplateParam (.named (.unqualified "int" false false []))] else [] } 10
    (.constant (.id (.unqualified "N" false false []))) == true
-- A template template argument whose terminal name is not dependent.
#guard argDependent {} 10 (.template (.named [] "V2")) == false
-- A template argument list is dependent iff some argument is.
#guard listArgDependent {} 10 [.type (.param 0), .constant (.literal "1")] == true
#guard listArgDependent {} 10 [.type (.named (.unqualified "int" false false [])), .constant (.literal "1")] == false

end CppStd.Templates.Part03
