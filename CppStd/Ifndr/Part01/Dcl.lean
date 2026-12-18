import CppStd.Ifndr.Part01.Basic

/-! # [ifndr.dcl]: Declarations -/

namespace CppStd.Ifndr.Part01

/-! ## [dcl.constinit.specifier.not.reachable] -/

/-- A declaration of a variable with its `constinit` state ([dcl.constinit]). -/
structure ConstinitDecl extends Decl where
  /-- `constinit` specifier present. -/
  constinit : Bool := false
  /-- Whether the declaration is the initializing declaration. -/
  initializing : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.dcl]/1 [dcl.constinit.specifier.not.reachable]: the initializing
declaration of a variable has no `constinit` specifier, and the specifier is
applied to declarations of the variable that are not reachable from that
initializing declaration. -/
def constinitViolation (P : Program ConstinitDecl) : Bool :=
  P.decls.any fun d =>
    d.initializing && !d.constinit &&
      P.decls.any fun d' =>
        (P.toDecl d').entity == (P.toDecl d).entity && d'.constinit && !P.reachableAt d' d

/-- [dcl.constinit.specifier.not.reachable]: ill-formed, no diagnostic
required. -/
def constinitRule (P : Program ConstinitDecl) : Requirement := noDiagRule (constinitViolation P)

/-- Example [ifndr.dcl]/2. -/
def constinitExample : Program ConstinitDecl :=
  twoUnitProgram ConstinitDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, initializing := true, isDefinition := true },
       { entity := 1, unit := 1, pos := 0, constinit := true } ] : List ConstinitDecl)

#guard constinitViolation constinitExample = true
#guard constinitViolation { constinitExample with decls := [{ constinitExample.decls[0]! with constinit := true }, constinitExample.decls[1]!] } = false
#guard constinitViolation { constinitExample with decls := [constinitExample.decls[0]!, { constinitExample.decls[1]! with unit := 0, pos := 1 }] } = false

/-! ## [dcl.inline.missing.on.definition] -/

/-- A declaration of a function or variable carrying the properties the
`inline` rules need ([dcl.inline]). -/
structure InlineDecl extends Decl where
  inline : Bool := false
  /-- Linkage of the entity ([basic.link]). -/
  linkage : Linkage := .external
  deriving Repr, DecidableEq, Inhabited

/-- Whether an entity has external or module linkage. -/
def externalOrModuleLinkage (l : Linkage) : Bool := l == .external || l == .module

/-- [ifndr.dcl]/3 [dcl.inline.missing.on.definition]: a function or
variable with external or module linkage is declared inline, and no inline
declaration of it is reachable from the end of some definition domain. -/
def inlineMissingViolation (P : Program InlineDecl) : Bool :=
  P.decls.any fun d =>
    d.inline && externalOrModuleLinkage d.linkage &&
      P.domains.any fun dd =>
        !P.decls.any fun d' => d'.inline && (P.toDecl d').entity == (P.toDecl d).entity && P.reachFromDomainEnd dd d'

/-- [dcl.inline.missing.on.definition]: ill-formed, no diagnostic required. -/
def inlineMissingRule (P : Program InlineDecl) : Requirement := noDiagRule (inlineMissingViolation P)

/-- Example [ifndr.dcl]/4. -/
def inlineMissingExample : Program InlineDecl :=
  twoUnitProgram InlineDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, inline := true },
       { entity := 1, unit := 1, pos := 0, isDefinition := true } ] : List InlineDecl)

#guard inlineMissingViolation inlineMissingExample = true
-- `#1` is not reachable from the end of translation unit 2
#guard inlineMissingExample.reachFromUnitEnd 1 (inlineMissingExample.decls[0]!) = false

/-- Example [ifndr.dcl]/4 with an import of the unit declaring `f` inline. -/
def inlineMissingImport : Program InlineDecl :=
  Program.mkSimple [.plain 100, .plain 100] InlineDecl.toDecl inlineMissingExample.decls (imports := [(1, 0)])

#guard inlineMissingViolation inlineMissingImport = false

/-! ## [dcl.fct.default.inline.same.defaults] -/

/-- A function declaration with default arguments ([dcl.fct.default]). -/
structure FunDecl extends Decl where
  inline : Bool := false
  /-- Default argument for each parameter, in order. -/
  defaults : List (Option Int) := []
  /-- Number of parameters. -/
  arity : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.default]/4: the accumulated set of default arguments of the
declarations of a function in a translation unit: each declaration adds the
default arguments it specifies. -/
def accumulateDefaults (ds : List FunDecl) : List (Option Int) :=
  ds.foldl (fun acc d =>
    List.zipWith (fun a b => match a with | some _ => a | none => b) acc d.defaults ++
      (acc.drop d.defaults.length) ++ (d.defaults.drop acc.length)) []

/-- The declarations of entity `e` reachable from the end of translation
unit `u`, in source order. -/
def declsReachableFromUnitEnd (P : Program D) (u : Tu) (e : Nat) : List D :=
  List.mergeSort (P.decls.filter fun d => (P.toDecl d).entity == e && P.reachFromUnitEnd u d)
    (fun a b => (P.toDecl a).pos ≤ (P.toDecl b).pos)

/-- The accumulated default arguments of inline function `e` at the end of
translation unit `u`. -/
def accumulatedDefaults (P : Program FunDecl) (u : Tu) (e : Nat) : List (Option Int) :=
  accumulateDefaults (declsReachableFromUnitEnd P u e)

/-- Whether `e` has definitions in more than one translation unit. -/
def definedInMultipleUnits (P : Program D) (e : Nat) : Bool :=
  ((P.decls.filter fun d => (P.toDecl d).entity == e && (P.toDecl d).isDefinition).map (fun d => (P.toDecl d).unit)).eraseDups.length > 1

/-- [ifndr.dcl]/5 [dcl.fct.default.inline.same.defaults]: for an inline
function defined in different translation units, the accumulated sets of
default arguments at the end of different translation units differ. -/
def defaultArgsViolation (P : Program FunDecl) : Bool :=
  P.decls.any fun d =>
    d.inline && definedInMultipleUnits P (P.toDecl d).entity &&
      P.units.zipIdx.any fun (_, u) =>
        P.units.zipIdx.any fun (_, v) =>
          u ≠ v && accumulatedDefaults P u (P.toDecl d).entity != accumulatedDefaults P v (P.toDecl d).entity

/-- [dcl.fct.default.inline.same.defaults]: ill-formed, no diagnostic
required. -/
def defaultArgsRule (P : Program FunDecl) : Requirement := noDiagRule (defaultArgsViolation P)

/-- Example [ifndr.dcl]/6. -/
def defaultArgsExample : Program FunDecl :=
  twoUnitProgram FunDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, inline := true, arity := 2, defaults := [none, some 2], isDefinition := true },
       { entity := 1, unit := 0, pos := 1, inline := true, arity := 2, defaults := [some 1, none] },
       { entity := 1, unit := 1, pos := 0, inline := true, arity := 2, defaults := [some 3, some 4], isDefinition := true } ] :
      List FunDecl)

#guard defaultArgsViolation defaultArgsExample = true
#guard accumulatedDefaults defaultArgsExample 0 1 = [some 1, some 2]
#guard accumulatedDefaults defaultArgsExample 1 1 = [some 3, some 4]
#guard defaultArgsViolation { defaultArgsExample with decls := [defaultArgsExample.decls[0]!, defaultArgsExample.decls[1]!, { defaultArgsExample.decls[2]! with defaults := [some 1, some 2] }] } = false
#guard defaultArgsViolation { defaultArgsExample with decls := [{ defaultArgsExample.decls[0]! with inline := false }, { defaultArgsExample.decls[1]! with inline := false }, { defaultArgsExample.decls[2]! with inline := false }] } = false

/-! ## Function contract specifiers -/

/-- A predicate of a contract ([dcl.contract]) over the function's
parameters, with parameters named by index so that `x <= 0` and `y <= 0`
compare equal ([dcl.contract.func]/...). -/
inductive PredExpr where
  /-- The parameter with the given index. -/
  | param (i : Nat)
  /-- An integer constant. -/
  | const (n : Int)
  /-- Comparison. -/
  | cmp (op : String) (lhs rhs : PredExpr)
  /-- A lambda-expression in the predicate; identified by its closure type. -/
  | lambda (closureType : Nat) (body : PredExpr)
  deriving Repr, DecidableEq, Inhabited

/-- One `pre`, `post` or `catch` contract specifier. -/
structure Contract where
  kind : String := "pre"
  predicate : PredExpr := .const 0
  deriving Repr, DecidableEq, Inhabited

/-- A function declaration with function-contract specifiers
([dcl.contract.func]). -/
structure ContractDecl extends FunDecl where
  contracts : List Contract := []
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.contract.func]/2: two function-contract-specifier-seqs are the same
if they consist of the same specifiers with equivalent predicates. -/
def contractsMatch (d₁ d₂ : ContractDecl) : Bool := d₁.contracts == d₂.contracts

/-- [ifndr.dcl]/7 [dcl.contract.func.mismatched.redeclaration]: a function
not attached to a named module has a redeclaration in a different translation
unit with mismatched function-contract specifiers. -/
def contractRedeclarationViolation (P : Program ContractDecl) : Bool :=
  P.anyPair fun d₁ d₂ =>
    (!P.attachedToNamedModule d₁ || !P.attachedToNamedModule d₂) && P.diffUnits d₁ d₂ && !contractsMatch d₁ d₂

/-- [dcl.contract.func.mismatched.redeclaration]: ill-formed, no diagnostic
required. -/
def contractRedeclarationRule (P : Program ContractDecl) : Requirement :=
  noDiagRule (contractRedeclarationViolation P)

/-- [ifndr.dcl]/9 [dcl.contract.func.mismatched.contract.specifiers]: two
first declarations of a function in different translation units (hence not
reachable from one another) do not have equivalent function contract
specifiers. -/
def contractSpecifiersViolation (P : Program ContractDecl) : Bool :=
  P.anyPair fun d₁ d₂ =>
    P.firstDeclaration d₁ && P.firstDeclaration d₂ && !P.mutuallyReachable d₁ d₂ && !contractsMatch d₁ d₂

/-- [dcl.contract.func.mismatched.contract.specifiers]: ill-formed, no
diagnostic required. -/
def contractSpecifiersRule (P : Program ContractDecl) : Requirement :=
  noDiagRule (contractSpecifiersViolation P)

/-- Example [ifndr.dcl]/8: `f` has a contract in the module unit only. -/
def contractRedeclarationExample : Program ContractDecl :=
  Program.mkSimple
    [ { module := "M", isInterface := true, endPos := 100 }, .plain 100 ] (fun d : ContractDecl => d.toFunDecl.toDecl)
    ([ { entity := 1, unit := 0, pos := 0, contracts := [{ kind := "pre", predicate := .cmp ">=" (.param 0) (.const 0) }] },
       { entity := 1, unit := 1, pos := 0, contracts := [{ kind := "pre", predicate := .cmp "!=" (.param 0) (.const 0) }] } ] :
      List ContractDecl)
    (imports := [(1, 0)])

#guard contractRedeclarationViolation contractRedeclarationExample = true
-- the declaration in `M` is reachable from the redeclaration
#guard contractRedeclarationExample.mutuallyReachable (contractRedeclarationExample.decls[0]!) (contractRedeclarationExample.decls[1]!) = true
#guard contractRedeclarationViolation { contractRedeclarationExample with decls := [{ contractRedeclarationExample.decls[0]! with module := some "M" }, { contractRedeclarationExample.decls[1]! with module := some "M" }] } = false

/-- Example [ifndr.dcl]/10: `f`, `g` mismatch, `h` is equivalent. -/
def contractSpecifiersExample : Program ContractDecl :=
  twoUnitProgram (fun d : ContractDecl => d.toFunDecl.toDecl)
    ([ { entity := 1, unit := 0, pos := 0, contracts := [{ predicate := .cmp ">=" (.param 0) (.const 0) }] },
       { entity := 2, unit := 0, pos := 1, contracts := [{ predicate := .cmp "==" (.param 0) (.const 0) }] },
       { entity := 3, unit := 0, pos := 2, contracts := [{ predicate := .cmp "<=" (.param 0) (.const 0) }] },
       { entity := 1, unit := 1, pos := 0 },
       { entity := 2, unit := 1, pos := 1, contracts := [{ predicate := .cmp "!=" (.param 0) (.const 0) }] },
       { entity := 3, unit := 1, pos := 2, contracts := [{ predicate := .cmp "<=" (.param 0) (.const 0) }] } ] : List ContractDecl)

#guard contractSpecifiersViolation contractSpecifiersExample = true
#guard contractsMatch (contractSpecifiersExample.decls[2]!) (contractSpecifiersExample.decls[5]!) = true
#guard contractsMatch (contractSpecifiersExample.decls[1]!) (contractSpecifiersExample.decls[4]!) = false
#guard contractSpecifiersViolation { contractSpecifiersExample with decls := [contractSpecifiersExample.decls[2]!, contractSpecifiersExample.decls[5]!] } = false
#guard (contractSpecifiersExample.decls.map fun d => contractSpecifiersExample.firstDeclaration d) = [true, true, true, true, true, true]

/-- [dcl.contract.func]/2: two contract specifier sequences match when their
predicates are identical up to the identity of nested closure types. -/
def PredExpr.sameModuloLambdas : PredExpr → PredExpr → Bool
  | .param i, .param j => i == j
  | .const a, .const b => a == b
  | .cmp o₁ a₁ b₁, .cmp o₂ a₂ b₂ => o₁ == o₂ && a₁.sameModuloLambdas a₂ && b₁.sameModuloLambdas b₂
  | .lambda _ b₁, .lambda _ b₂ => b₁.sameModuloLambdas b₂
  | _, _ => false

/-- Whether two contract specifier sequences match modulo closure identity. -/
def matchModuloLambdas (d₁ d₂ : ContractDecl) : Bool :=
  d₁.contracts.length == d₂.contracts.length &&
    (List.zipWith (fun a b : Contract => a.kind == b.kind && a.predicate.sameModuloLambdas b.predicate) d₁.contracts d₂.contracts).all id

/-- [ifndr.dcl]/11 [dcl.contract.func.mismatched.lambda]: the
function-contract specifiers must compare equal, do not match, and the
mismatch is solely due to the comparison of nested lambda-expressions. -/
def lambdaMismatch (contractsMustBeEqual : Bool) (d₁ d₂ : ContractDecl) : Bool :=
  contractsMustBeEqual && !contractsMatch d₁ d₂ && matchModuloLambdas d₁ d₂

/-- [dcl.contract.func.mismatched.lambda]: no diagnostic is required. -/
def lambdaMismatchRule (contractsMustBeEqual : Bool) (d₁ d₂ : ContractDecl) : Requirement :=
  noDiagRule (lambdaMismatch contractsMustBeEqual d₁ d₂)

/-- Example [ifndr.dcl]/12: two declarations of `f` whose `pre` predicates
contain closures of different types. -/
def lambdaMismatchExample : ContractDecl × ContractDecl :=
  ({ entity := 1, unit := 0, pos := 0, contracts := [{ predicate := .lambda 1 (.const 1) }] },
   { entity := 1, unit := 0, pos := 1, contracts := [{ predicate := .lambda 2 (.const 1) }] })

#guard lambdaMismatch true lambdaMismatchExample.1 lambdaMismatchExample.2 = true
#guard contractsMatch lambdaMismatchExample.1 lambdaMismatchExample.2 = false
#guard matchModuloLambdas lambdaMismatchExample.1 lambdaMismatchExample.2 = true
#guard lambdaMismatch false lambdaMismatchExample.1 lambdaMismatchExample.2 = false
#guard lambdaMismatch true (lambdaMismatchExample.1) { lambdaMismatchExample.2 with contracts := [{ predicate := .const 2 }] } = false

/-! ## [dcl.fct.def.replace.bad.replacement] -/

/-- A declaration of a replaceable function ([dcl.fct.def.replace]). -/
structure ReplaceDecl extends ReplacementDecl where
  /-- Whether the function declared is a replaceable function. -/
  replaceable : Bool := false
  /-- The declaration of the function in the standard library header, if
  any ([dcl.fct.def.replace]/1). -/
  libraryDeclaration : Option ReplacementDecl := none
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.replace]/1: a declaration of a replacement function shall
not be inline, shall be attached to the global module, shall have C++
language linkage, shall have the same return type as the replaceable
function and shall be valid as a redeclaration of the declaration in the
standard library header (if there is one). -/
def validReplacement (d : ReplaceDecl) : Bool :=
  !d.inline && (d.toDecl).module.isNone && d.languageLinkage == .cpp &&
    (d.libraryDeclaration).all (fun h => d.returnType == h.returnType) &&
    (d.libraryDeclaration).all (fun h => d.parameterTypes == h.parameterTypes && d.noexcept == h.noexcept)

/-- [ifndr.dcl]/13 [dcl.fct.def.replace.bad.replacement]: a declaration of
a replaceable function that is inline, not attached to the global module,
does not have C++ language linkage, does not have the required return type,
or is not a valid redeclaration of the library declaration. -/
def badReplacementViolation (P : Program ReplaceDecl) : Bool :=
  P.decls.any fun d => d.replaceable && !validReplacement d

/-- [dcl.fct.def.replace.bad.replacement]: ill-formed, no diagnostic
required. -/
def badReplacementRule (P : Program ReplaceDecl) : Requirement := noDiagRule (badReplacementViolation P)

/-- Example [ifndr.dcl]/14: the contract-violation handler and
`operator new`. -/
def badReplacementExample : Program ReplaceDecl :=
  twoUnitProgram (fun d : ReplaceDecl => d.toReplacementDecl.toDecl)
    ([ { replaceable := true, name := "handle_contract_violation", unit := 0, pos := 0, inline := true, languageLinkage := .c, returnType := "int", parameterTypes := ["const contract_violation&"], libraryDeclaration := some { returnType := "void", parameterTypes := ["const contract_violation&"] } },
       { replaceable := true, name := "operator new", unit := 0, pos := 1, languageLinkage := .cpp, returnType := "void*", parameterTypes := ["size_t"], noexcept := some true, libraryDeclaration := some { returnType := "void*", parameterTypes := ["size_t"], noexcept := some false } } ] :
      List ReplaceDecl)

#guard badReplacementViolation badReplacementExample = true
#guard validReplacement (badReplacementExample.decls[0]!) = false
#guard validReplacement (badReplacementExample.decls[1]!) = false
#guard validReplacement { badReplacementExample.decls[0]! with inline := false, languageLinkage := .cpp, returnType := "void" } = true
#guard badReplacementViolation { badReplacementExample with decls := [{ badReplacementExample.decls[0]! with replaceable := false }] } = false

/-! ## [dcl.link.mismatched.language.linkage] -/

/-- A declaration carrying the language linkage of its entity ([dcl.link]). -/
structure LangLinkDecl extends Decl where
  languageLinkage : LangLinkage := .cpp
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.dcl]/15 [dcl.link.mismatched.language.linkage]: two
declarations of an entity give it different language linkages and neither
is reachable from the other. -/
def languageLinkageViolation (P : Program LangLinkDecl) : Bool :=
  P.anyPair fun d₁ d₂ => P.unreachablePair d₁ d₂ && d₁.languageLinkage != d₂.languageLinkage

/-- [dcl.link.mismatched.language.linkage]: ill-formed, no diagnostic
required. -/
def languageLinkageRule (P : Program LangLinkDecl) : Requirement := noDiagRule (languageLinkageViolation P)

/-- Example [ifndr.dcl]/16. -/
def languageLinkageExample : Program LangLinkDecl :=
  twoUnitProgram LangLinkDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, languageLinkage := .c },
       { entity := 1, unit := 1, pos := 0, languageLinkage := .cpp } ] : List LangLinkDecl)

#guard languageLinkageViolation languageLinkageExample = true
#guard languageLinkageViolation { languageLinkageExample with decls := [{ languageLinkageExample.decls[0]! with unit := 1, pos := 1 }, languageLinkageExample.decls[1]!] } = false

/-! ## [dcl.align.diff.translation.units] -/

/-- A declaration carrying the alignment of its entity ([dcl.align]). -/
structure AlignDecl extends Decl where
  /-- `alignas(N)`, if any. -/
  alignment : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.dcl]/17 [dcl.align.diff.translation.units]: declarations of an
entity in different translation units have different alignment-specifiers. -/
def alignmentViolation (P : Program AlignDecl) : Bool :=
  P.anyPair fun d₁ d₂ => P.diffUnits d₁ d₂ && d₁.alignment != d₂.alignment

/-- [dcl.align.diff.translation.units]: no diagnostic is required. -/
def alignmentRule (P : Program AlignDecl) : Requirement := noDiagRule (alignmentViolation P)

/-- Example [ifndr.dcl]/18. -/
def alignmentExample : Program AlignDecl :=
  twoUnitProgram AlignDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, isDefinition := true },
       { entity := 1, unit := 1, pos := 0, alignment := some 16 } ] : List AlignDecl)

#guard alignmentViolation alignmentExample = true
#guard alignmentViolation { alignmentExample with decls := [{ alignmentExample.decls[0]! with alignment := some 16 }, alignmentExample.decls[1]!] } = false

/-! ## [dcl.attr.indet.mismatched.declarations] -/

/-- A function declaration carrying the `indeterminate` attribute on its
parameters ([dcl.attr.indet], [dcl.attr.noreturn]). -/
structure AttrDecl extends Decl where
  /-- For each parameter, whether it is declared `[[indeterminate]]`. -/
  paramIndeterminate : List Bool := []
  /-- Whether the function is declared `[[noreturn]]`. -/
  noreturn : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.dcl]/19 [dcl.attr.indet.mismatched.declarations]: two first
declarations of a function declare a parameter with mismatched uses of the
`indeterminate` attribute. -/
def indeterminateViolation (P : Program AttrDecl) : Bool :=
  P.anyPair fun d₁ d₂ =>
    P.firstDeclaration d₁ && P.firstDeclaration d₂ && !P.mutuallyReachable d₁ d₂ &&
      d₁.paramIndeterminate != d₂.paramIndeterminate

/-- [dcl.attr.indet.mismatched.declarations]: ill-formed, no diagnostic
required. -/
def indeterminateRule (P : Program AttrDecl) : Requirement := noDiagRule (indeterminateViolation P)

/-- Example [ifndr.dcl]/20. -/
def indeterminateExample : Program AttrDecl :=
  twoUnitProgram AttrDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, paramIndeterminate := [true] },
       { entity := 1, unit := 1, pos := 0, paramIndeterminate := [false] } ] : List AttrDecl)

#guard indeterminateViolation indeterminateExample = true
#guard indeterminateViolation { indeterminateExample with decls := [{ indeterminateExample.decls[0]! with paramIndeterminate := [false] }, indeterminateExample.decls[1]!] } = false

/-! ## [dcl.attr.noreturn.trans.unit.mismatch] -/

/-- [ifndr.dcl]/21 [dcl.attr.noreturn.trans.unit.mismatch]: a function is
declared in one translation unit with the `noreturn` attribute and has
declarations in other translation units without the attribute. -/
def noreturnViolation (P : Program AttrDecl) : Bool :=
  P.anyPair fun d₁ d₂ => P.diffUnits d₁ d₂ && d₁.noreturn != d₂.noreturn

/-- [dcl.attr.noreturn.trans.unit.mismatch]: no diagnostic is required. -/
def noreturnRule (P : Program AttrDecl) : Requirement := noDiagRule (noreturnViolation P)

/-- Example [ifndr.dcl]/22. -/
def noreturnExample : Program AttrDecl :=
  twoUnitProgram AttrDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, isDefinition := true, noreturn := true },
       { entity := 1, unit := 1, pos := 0 } ] : List AttrDecl)

#guard noreturnViolation noreturnExample = true
#guard noreturnViolation { noreturnExample with decls := [{ noreturnExample.decls[0]! with noreturn := false }, noreturnExample.decls[1]!] } = false

end CppStd.Ifndr.Part01
