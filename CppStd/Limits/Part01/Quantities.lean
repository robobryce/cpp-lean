import CppStd.Core

/-!
# [implimits] Implementation quantities — the list of quantities

Annex [implimits] is an informative annex. Its single numbered paragraph lists
quantities for which implementations can exhibit limitations; the bracketed
number following each quantity is a potential minimum value for it
([implimits]/1). This file is the list of quantities as an enumerated type,
with the subclauses each entry cross-references.
-/

namespace CppStd.Limits.Part01

/-- One entry of the list in [implimits]/1: a quantity for which an
implementation can exhibit a limitation. The constructors follow the draft's
list in order. -/
inductive Quantity where
  /-- Nesting levels of compound statements [stmt.block], iteration control
  structures [stmt.iter], and selection control structures [stmt.select]. -/
  | controlNesting
  /-- Nesting levels of conditional inclusion [cpp.cond]. -/
  | condIncludeNesting
  /-- Pointer [dcl.ptr], pointer-to-member [dcl.mptr], array [dcl.array], and
  function [dcl.fct] declarators (in any combination) modifying a type in a
  declaration. -/
  | declaratorNesting
  /-- Nesting levels of parenthesized expressions [expr.prim.paren] within a
  full-expression. -/
  | parenNesting
  /-- Number of characters in an internal identifier [lex.name] or macro name
  [cpp.replace]. -/
  | internalIdentifierChars
  /-- Number of characters in an external identifier [lex.name], [basic.link]. -/
  | externalIdentifierChars
  /-- External identifiers [basic.link] in one translation unit. -/
  | externalIdentifiers
  /-- Identifiers with block scope declared in one block [basic.scope.block]. -/
  | blockScopeIdentifiers
  /-- Structured bindings [dcl.struct.bind] introduced in one declaration. -/
  | structuredBindings
  /-- Macro identifiers [cpp.replace] simultaneously defined in one
  translation unit. -/
  | macroIdentifiers
  /-- Parameters in one function definition [dcl.fct.def.general]. -/
  | functionDefinitionParams
  /-- Arguments in one function call [expr.call]. -/
  | callArguments
  /-- Parameters in one macro definition [cpp.replace]. -/
  | macroDefinitionParams
  /-- Arguments in one macro invocation [cpp.replace]. -/
  | macroInvocationArgs
  /-- Characters in one logical source line [lex.phases]. -/
  | logicalSourceLineChars
  /-- Characters in a `string-literal` [lex.string] (after concatenation
  [lex.phases]). -/
  | stringLiteralChars
  /-- Size of an object [intro.object]. -/
  | objectSize
  /-- Nesting levels for `#include` files [cpp.include]. -/
  | includeNesting
  /-- Case labels for a `switch` statement [stmt.switch] (excluding those for
  any nested `switch` statements). -/
  | caseLabels
  /-- Non-static data members (including inherited ones) in a single class
  [class.mem]. -/
  | nonStaticDataMembers
  /-- Lambda-captures in one `lambda-expression` [expr.prim.lambda.capture]. -/
  | lambdaCaptures
  /-- Enumeration constants in a single enumeration [dcl.enum]. -/
  | enumerators
  /-- Levels of nested class definitions [class.nest] in a single
  `member-specification`. -/
  | nestedClassDepth
  /-- Functions registered by `atexit()` [support.start.term]. -/
  | atexitFunctions
  /-- Functions registered by `at_quick_exit()` [support.start.term]. -/
  | atQuickExitFunctions
  /-- Direct and indirect base classes [class.derived]. -/
  | baseClasses
  /-- Direct base classes for a single class [class.derived]. -/
  | directBaseClasses
  /-- Class members declared in a single `member-specification` (including
  member functions) [class.mem]. -/
  | classMembers
  /-- Final overriding virtual functions in a class, accessible or not
  [class.virtual]. -/
  | finalOverriders
  /-- Direct and indirect virtual bases of a class [class.mi]. -/
  | virtualBases
  /-- Static data members of a class [class.static.data]. -/
  | staticDataMembers
  /-- Friend declarations in a class [class.friend]. -/
  | friendDeclarations
  /-- Access control declarations in a class [class.access.spec]. -/
  | accessDeclarations
  /-- Member initializers in a constructor definition [class.base.init]. -/
  | memberInitializers
  /-- `initializer-clause`s in one `braced-init-list` [dcl.init]. -/
  | initializerClauses
  /-- Scope qualifications of one identifier [expr.prim.id.qual]. -/
  | scopeQualifications
  /-- Nested `linkage-specification`s [dcl.link]. -/
  | nestedLinkageSpecs
  /-- Recursive constexpr function invocations [dcl.constexpr]. -/
  | constexprRecursion
  /-- Full-expressions evaluated within a core constant expression
  [expr.const.core]. -/
  | constexprFullExpressions
  /-- Template parameters in a template declaration [temp.param]. -/
  | templateParameters
  /-- Recursively nested template instantiations [temp.inst], including
  substitution during template argument deduction [temp.deduct]. -/
  | nestedInstantiations
  /-- Handlers per `try` block [except.handle]. -/
  | handlersPerTryBlock
  /-- Number of placeholders [func.bind.place]. -/
  | placeholders
  /-- Number of hazard-protectable possibly-reclaimable objects
  [saferecl.hp.general]. -/
  | hazardProtectableObjects
  deriving Repr, DecidableEq, Inhabited

namespace Quantity

/-- Subclauses cross-referenced by an entry of the list, in the order the
draft's `\iref`s appear. -/
def refs : Quantity → List String
  | controlNesting => ["stmt.block", "stmt.iter", "stmt.select"]
  | condIncludeNesting => ["cpp.cond"]
  | declaratorNesting => ["dcl.ptr", "dcl.mptr", "dcl.array", "dcl.fct"]
  | parenNesting => ["expr.prim.paren"]
  | internalIdentifierChars => ["lex.name", "cpp.replace"]
  | externalIdentifierChars => ["lex.name", "basic.link"]
  | externalIdentifiers => ["basic.link"]
  | blockScopeIdentifiers => ["basic.scope.block"]
  | structuredBindings => ["dcl.struct.bind"]
  | macroIdentifiers => ["cpp.replace"]
  | functionDefinitionParams => ["dcl.fct.def.general"]
  | callArguments => ["expr.call"]
  | macroDefinitionParams => ["cpp.replace"]
  | macroInvocationArgs => ["cpp.replace"]
  | logicalSourceLineChars => ["lex.phases"]
  | stringLiteralChars => ["lex.string", "lex.phases"]
  | objectSize => ["intro.object"]
  | includeNesting => ["cpp.include"]
  | caseLabels => ["stmt.switch"]
  | nonStaticDataMembers => ["class.mem"]
  | lambdaCaptures => ["expr.prim.lambda.capture"]
  | enumerators => ["dcl.enum"]
  | nestedClassDepth => ["class.nest"]
  | atexitFunctions => ["support.start.term"]
  | atQuickExitFunctions => ["support.start.term"]
  | baseClasses => ["class.derived"]
  | directBaseClasses => ["class.derived"]
  | classMembers => ["class.mem"]
  | finalOverriders => ["class.virtual"]
  | virtualBases => ["class.mi"]
  | staticDataMembers => ["class.static.data"]
  | friendDeclarations => ["class.friend"]
  | accessDeclarations => ["class.access.spec"]
  | memberInitializers => ["class.base.init"]
  | initializerClauses => ["dcl.init"]
  | scopeQualifications => ["expr.prim.id.qual"]
  | nestedLinkageSpecs => ["dcl.link"]
  | constexprRecursion => ["dcl.constexpr"]
  | constexprFullExpressions => ["expr.const.core"]
  | templateParameters => ["temp.param"]
  | nestedInstantiations => ["temp.inst", "temp.deduct"]
  | handlersPerTryBlock => ["except.handle"]
  | placeholders => ["func.bind.place"]
  | hazardProtectableObjects => ["saferecl.hp.general"]

/-- The name of the grammar nonterminal an entry is phrased in terms of
(`\grammarterm`), if any. -/
def grammarTerm? : Quantity → Option String
  | stringLiteralChars => some "string-literal"
  | lambdaCaptures => some "lambda-expression"
  | nestedClassDepth => some "member-specification"
  | classMembers => some "member-specification"
  | initializerClauses => some "braced-init-list"
  | nestedLinkageSpecs => some "linkage-specification"
  | _ => none

/-- Nonterminals of the C++ grammar ([syntax]) that the entry names explicitly
as `\grammarterm`s. -/
def grammarTerms (q : Quantity) : List String :=
  match q.grammarTerm? with
  | some n => [n]
  | none => []

/-- Every entry cross-references at least one subclause. -/
theorem refs_ne_nil (q : Quantity) : q.refs ≠ [] := by
  cases q <;> decide

/-- Every entry's cross-references are distinct. -/
theorem refs_nodup (q : Quantity) : q.refs.Nodup := by
  cases q <;> decide

end Quantity

/-- The quantities of [implimits]/1 in the order of the draft's list. -/
def quantityList : List Quantity :=
  [.controlNesting, .condIncludeNesting, .declaratorNesting, .parenNesting,
   .internalIdentifierChars, .externalIdentifierChars, .externalIdentifiers,
   .blockScopeIdentifiers, .structuredBindings, .macroIdentifiers,
   .functionDefinitionParams, .callArguments, .macroDefinitionParams,
   .macroInvocationArgs, .logicalSourceLineChars, .stringLiteralChars,
   .objectSize, .includeNesting, .caseLabels, .nonStaticDataMembers,
   .lambdaCaptures, .enumerators, .nestedClassDepth, .atexitFunctions,
   .atQuickExitFunctions, .baseClasses, .directBaseClasses, .classMembers,
   .finalOverriders, .virtualBases, .staticDataMembers, .friendDeclarations,
   .accessDeclarations, .memberInitializers, .initializerClauses,
   .scopeQualifications, .nestedLinkageSpecs, .constexprRecursion,
   .constexprFullExpressions, .templateParameters, .nestedInstantiations,
   .handlersPerTryBlock, .placeholders, .hazardProtectableObjects]

/-- The list of [implimits]/1 has 44 entries, as `\begin{itemize}` of the
draft source. -/
theorem quantityList_length : quantityList.length = 44 := by decide

/-- Entries are listed once. -/
theorem quantityList_nodup : quantityList.Nodup := by decide

/-- Every quantity is one of the listed entries. -/
theorem mem_quantityList (q : Quantity) : q ∈ quantityList := by
  cases q <;> decide

end CppStd.Limits.Part01
