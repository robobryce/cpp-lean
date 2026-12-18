import CppStd.Basic.Part01.ScopeDecl

/-!
# [basic.scope.pdecl] Point of declaration

The *locus* of a declaration of each form, and the consequences for name
lookup at the locus ([basic.scope.pdecl]/1–17).
-/

namespace CppStd.Basic.Part01

/-- Where the locus of a declaration lies relative to the constructs that
form it ([basic.scope.pdecl]). -/
inductive Locus where
  /-- A declaration that is a declarator: immediately after the complete
  declarator [dcl.decl]. -/
  | afterCompleteDeclarator
  /-- A `class-specifier`: immediately after the `identifier` or
  `simple-template-id` (if any) in its `class-head` [class.pre]. -/
  | afterClassHeadName
  /-- An `enum-specifier`: immediately after its `enum-head`. -/
  | afterEnumHead
  /-- An `opaque-enum-declaration`: immediately after it [dcl.enum]. -/
  | afterOpaqueEnumDeclaration
  /-- An `alias-declaration`: immediately after it. -/
  | afterAliasDeclaration
  /-- A `using-declarator` that does not name a constructor: immediately
  after the `using-declarator` [namespace.udecl]. -/
  | afterUsingDeclarator
  /-- An `enumerator-definition`: immediately after it. -/
  | afterEnumeratorDefinition
  /-- An `elaborated-type-specifier` that is a declaration: immediately
  after it [dcl.type.elab]. -/
  | afterElaboratedTypeSpecifier
  /-- An injected-class-name declaration: immediately following the opening
  brace of the class definition [class.pre]. -/
  | afterOpeningBrace
  /-- The implicit declaration of a function-local predefined variable:
  immediately before the `function-body` of its function's definition
  [dcl.fct.def.general]. -/
  | beforeFunctionBody
  /-- A structured binding: immediately after the `sb-identifier-list`
  [dcl.struct.bind]. -/
  | afterSbIdentifierList
  /-- A `for-range-declaration` of a range-based `for` statement:
  immediately after the `for-range-initializer` [stmt.ranged]. -/
  | afterForRangeInitializer
  /-- A `for-range-declaration` of an `expansion-statement`: immediately
  after the `expansion-initializer` [stmt.expand]. -/
  | afterExpansionInitializer
  /-- A `template-parameter`: immediately after it. -/
  | afterTemplateParameter
  /-- A `result-name-introducer`: immediately after it [dcl.contract.res]. -/
  | afterResultNameIntroducer
  /-- A `concept-definition`: immediately after its `concept-name`
  [temp.concept]. -/
  | afterConceptName
  /-- A `namespace-definition` with an `identifier`: immediately after the
  `identifier`; an identifier is invented for an `unnamed-namespace-definition`
  [namespace.unnamed]. -/
  | afterNamespaceIdentifier
  deriving Repr, DecidableEq, Inhabited

/-- [basic.scope.pdecl]/1, /3–/13, /15: the locus of a declaration of the
given form, when the form fixes it. -/
def locusOfForm : DeclarationForm → Option Locus
  | .nameDeclaration => some .afterCompleteDeclarator
  | .blockDeclaration => some .afterCompleteDeclarator
  | .initDeclarator => some .afterCompleteDeclarator
  | .structuredBindingIdentifier => some .afterSbIdentifierList
  | .resultNameIntroducer => some .afterResultNameIntroducer
  | .initCapture => some .afterCompleteDeclarator
  | .conditionWithDeclarator => some .afterCompleteDeclarator
  | .memberDeclarator => some .afterCompleteDeclarator
  | .usingDeclarator => some .afterUsingDeclarator
  | .parameterDeclaration => some .afterCompleteDeclarator
  | .typeParameter => some .afterTemplateParameter
  | .typeTtParameter => some .afterTemplateParameter
  | .variableTtParameter => some .afterTemplateParameter
  | .conceptTtParameter => some .afterTemplateParameter
  | .elaboratedTypeSpecifier => some .afterElaboratedTypeSpecifier
  | .classSpecifier => some .afterClassHeadName
  | .enumSpecifier => some .afterEnumHead
  | .enumeratorDefinition => some .afterEnumeratorDefinition
  | .exceptionDeclaration => some .afterCompleteDeclarator
  | .injectedClassName => some .afterOpeningBrace
  | .memberDeclaration => none

/-! ## A model of lookup by locus -/

/-- A declared name with the position of its locus: a name is visible from
its locus onward ([basic.scope.pdecl]/2 note). -/
structure LookupEntry where
  /-- The name declared. -/
  name : String
  /-- Position of the locus of the declaration. -/
  locus : Nat
  /-- Last position at which the declaration is visible, for a declaration
  whose scope is left (e.g. a block variable at the end of its block). -/
  visibleUntil : Option Nat := none
  /-- What the name denotes. -/
  denotes : String
  deriving Repr, DecidableEq, Inhabited

/-- The declaration of `n` visible at position `p`: the one with the greatest
locus not after `p` ([basic.lookup], owned by [basic.lookup]; this is the
locus-dependent part). -/
def lookupAt (entries : List LookupEntry) (n : String) (p : Nat) : Option LookupEntry :=
  (entries.filter fun e => e.name == n && e.locus ≤ p && e.visibleUntil.all (p < ·)).foldl
    (fun best e => match best with
      | none => some e
      | some b => if b.locus < e.locus then some e else best) none

/-- [basic.scope.pdecl]/1 example: `unsigned char x = 12; { unsigned char x = x; }`.
The inner `x` has its locus after its declarator and before its initializer,
so the initializer accesses the second `x` outside its lifetime: undefined
behavior. -/
def exampleInnerX : List LookupEntry :=
  [{ name := "x", locus := 0, denotes := "outer x" }, { name := "x", locus := 2, denotes := "inner x" }]

#guard (lookupAt exampleInnerX "x" 2).map (·.denotes) == some "inner x"
#guard (lookupAt exampleInnerX "x" 1).map (·.denotes) == some "outer x"

/-- [basic.scope.pdecl]/2 note: a name from an outer scope remains visible up
to the locus of the declaration that hides it. `const int i = 2; { int i[i]; }`
declares a block-scope array of two integers: the `i` in the array bound
precedes the locus of the inner `i`. -/
def exampleI : List LookupEntry :=
  [{ name := "i", locus := 0, denotes := "const int = 2" }, { name := "i", locus := 5, denotes := "array" }]

#guard (lookupAt exampleI "i" 4).map (·.denotes) == some "const int = 2"
#guard (lookupAt exampleI "i" 5).map (·.denotes) == some "array"

/-- [basic.scope.pdecl]/5 example: `const int x = 12; { enum { x = x }; }` —
the enumerator `x` is initialized with the value of the constant `x`, namely
12, because the locus of an `enumerator-definition` is immediately after it. -/
def exampleEnumeratorX : List LookupEntry :=
  [{ name := "x", locus := 0, denotes := "12" }, { name := "x", locus := 3, denotes := "enumerator" }]

#guard (lookupAt exampleEnumeratorX "x" 2).map (·.denotes) == some "12"

/-- [basic.scope.pdecl]/6 note: after the declaration of a class member, the
member name can be found in the scope of its class even if the class is an
incomplete class: in `struct X { enum E { z = 16 }; int b[X::z]; };` the
member `X::z` is found at the array bound. -/
def exampleX_members : List LookupEntry :=
  [{ name := "X::z", locus := 10, denotes := "16" }]

#guard (lookupAt exampleX_members "X::z" 11).map (·.denotes) == some "16"

/-- [basic.scope.pdecl]/11 example: `template<class T = T, T N = 0>` — the
locus of a `template-parameter` is immediately after it, so the default
argument of the first `T` finds the `typedef-name`, while the second `T`
finds the template parameter. -/
inductive LookupResult where
  /-- The `typedef-name` `unsigned char T`. -/
  | typedefName
  /-- The template parameter. -/
  | templateParameter
  deriving Repr, DecidableEq, Inhabited

def exampleT : List LookupEntry :=
  [{ name := "T", locus := 0, denotes := "typedef" }, { name := "T", locus := 4, denotes := "parameter" }]

#guard (lookupAt exampleT "T" 3).map (·.denotes) == some "typedef"
#guard (lookupAt exampleT "T" 5).map (·.denotes) == some "parameter"

/-- [basic.scope.pdecl]/14 note: friend declarations can introduce functions
or classes that belong to the nearest enclosing namespace or block scope, but
they do not bind names anywhere [class.friend]. Function declarations at
block scope and variable declarations with `extern` at block scope declare
entities that belong to the nearest enclosing namespace, but they do not bind
names in it. -/
inductive BlockScopeDeclarationClass where
  /-- A friend declaration: belongs to the nearest enclosing namespace or
  block scope, binds no name. -/
  | friendDeclaration
  /-- A function declaration at block scope: belongs to the nearest enclosing
  namespace, binds no name there (binds in its immediate scope). -/
  | blockScopeFunction
  /-- An `extern` variable declaration at block scope: same. -/
  | blockScopeExternVariable
  deriving Repr, DecidableEq, Inhabited

/-- Whether declarations of the class bind names in the scope they belong
to ([basic.scope.pdecl]/14 note, [basic.scope.scope]/2 note). -/
def BlockScopeDeclarationClass.bindsNamesInTarget : BlockScopeDeclarationClass → Bool
  | .friendDeclaration => false
  | .blockScopeFunction => false
  | .blockScopeExternVariable => false

#guard !BlockScopeDeclarationClass.bindsNamesInTarget .friendDeclaration
#guard !BlockScopeDeclarationClass.bindsNamesInTarget .blockScopeFunction

-- [basic.scope.pdecl]/16 note: for the point of instantiation of a template,
-- see [temp.point] (owned by [temp.point]); the locus of the instantiated
-- declarations is determined there.

end CppStd.Basic.Part01
