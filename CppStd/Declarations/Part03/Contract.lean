import CppStd.Declarations.Part03.Syntax

/-!
# Function contract specifiers ([dcl.contract])

Assertions ([basic.contract.general]) that follow a function declaration are
modelled as data over a small language of predicates, so that "the same
function-contract-specifier" ([dcl.contract.func]/5) and the evaluation of
postconditions ([dcl.contract.res]/1) can be computed.
-/

namespace CppStd.Declarations.Part03

/-- An `assertion-control-specifier` (`< id-expression >`,
[basic.contract.control]): a named semantic control. -/
abbrev AssertionControl := String

/-- Attribute in an `attribute-specifier-seq`. -/
abbrev Attribute := String

/-- The `conditional-expression` that is the predicate of a contract
assertion ([dcl.contract.func]/2), contextually converted to `bool`.
Parameters are positional, so that renaming them does not change a predicate. -/
inductive PredExpr where
  /-- An integer literal. -/
  | lit (v : Int)
  /-- The parameter at position `i` of the function. -/
  | param (i : Nat)
  /-- The result binding ([dcl.contract.res]), if any. -/
  | result
  /-- A named variable ([basic.def]). -/
  | global (name : String)
  /-- `! e` -/
  | not (e : PredExpr)
  /-- `a && b` -/
  | and (a b : PredExpr)
  /-- `a == b` -/
  | eq (a b : PredExpr)
  /-- `a < b` -/
  | lt (a b : PredExpr)
  /-- An invocation `e()`. -/
  | call (e : PredExpr)
  /-- A `lambda-expression` ([expr.prim.lambda]); closures have unique types. -/
  | lambda (body : PredExpr)
  deriving Repr, DecidableEq

namespace PredExpr

/-- Whether the predicate contains a `lambda-expression`. -/
def containsLambda : PredExpr → Bool
  | lambda _ => true
  | not e => e.containsLambda
  | and a b | eq a b | lt a b => a.containsLambda || b.containsLambda
  | call e => e.containsLambda
  | _ => false

/-- Whether the predicate uses parameter `i`. -/
def usesParam (i : Nat) : PredExpr → Bool
  | param j => j == i
  | not e => e.usesParam i
  | and a b | eq a b | lt a b => a.usesParam i || b.usesParam i
  | call e => e.usesParam i
  | lambda body => body.usesParam i
  | _ => false

/-- Whether the predicate names the result binding. -/
def usesResult : PredExpr → Bool
  | result => true
  | not e => e.usesResult
  | and a b | eq a b | lt a b => a.usesResult || b.usesResult
  | call e => e.usesResult
  | lambda body => body.usesResult
  | _ => false

/-- The predicate with every `lambda-expression` replaced by a literal. -/
def maskLambdas : PredExpr → PredExpr
  | lambda _ => .lit 0
  | not e => .not e.maskLambdas
  | and a b => .and a.maskLambdas b.maskLambdas
  | eq a b => .eq a.maskLambdas b.maskLambdas
  | lt a b => .lt a.maskLambdas b.maskLambdas
  | call e => .call e.maskLambdas
  | e => e

/-- Whether two predicates differ only within `lambda-expression`s. -/
def lambdaOnlyDiffers (a b : PredExpr) : Bool := a != b && a.maskLambdas == b.maskLambdas

/-- Value of a predicate, if it has one: `i`th parameter, result binding and
named variables are looked up in the given environments; comparison and
boolean connectives yield `0` or `1`. -/
def eval (params : List Int) (result : Option Int) (globals : String → Int) : PredExpr → Option Int
  | lit v => some v
  | param i => params[i]?
  | .result => result
  | global n => some (globals n)
  | not e => (eval params result globals e).map fun v => if v == 0 then 1 else 0
  | and a b =>
      match eval params result globals a, eval params result globals b with
      | some x, some y => some (if x != 0 && y != 0 then 1 else 0)
      | _, _ => none
  | eq a b => match eval params result globals a, eval params result globals b with
    | some x, some y => some (if x == y then 1 else 0)
    | _, _ => none
  | lt a b => match eval params result globals a, eval params result globals b with
    | some x, some y => some (if x < y then 1 else 0)
    | _, _ => none
  | call e => eval params result globals e
  | lambda _ => none

/-- Whether the predicate evaluates to `true`. -/
def holds (params : List Int) (result : Option Int) (globals : String → Int) (e : PredExpr) : Bool :=
  (eval params result globals e) == some 1

end PredExpr

/-- A `precondition-specifier`. -/
structure PreSpec where
  control : Option AssertionControl := none
  attrs : List Attribute := []
  /-- The predicate, a `conditional-expression` contextually converted to `bool`. -/
  pred : PredExpr
  deriving Repr, DecidableEq

/-- A `postcondition-specifier`. -/
structure PostSpec where
  control : Option AssertionControl := none
  attrs : List Attribute := []
  /-- The `result-name-introducer` (`identifier :`), if present. -/
  resultName : Option (String × List Attribute) := none
  pred : PredExpr
  deriving Repr, DecidableEq

/-- A `function-contract-specifier`. -/
inductive ContractSpec where
  /-- A precondition assertion: associated with entering a function. -/
  | pre (p : PreSpec)
  /-- A postcondition assertion: associated with exiting a function normally. -/
  | post (p : PostSpec)
  deriving Repr, DecidableEq

/-- A `function-contract-specifier-seq`. -/
abbrev ContractSeq := List ContractSpec

/-! ## Same function-contract-specifiers ([dcl.contract.func]/5) -/

/-- The predicate of a specifier. -/
def ContractSpec.pred : ContractSpec → PredExpr
  | pre p => p.pred
  | post p => p.pred

/-- Whether the predicates `p₁` and `p₂` would satisfy the one-definition rule
([basic.def.odr]) if placed in the function definitions: they are the same
token sequence after the renaming of parameters, template parameters and
result bindings (positional encoding makes this equality), and, unless the
declarations are in the same translation unit, contain no `lambda-expression`
(closures in different translation units have different types). -/
def predicatesOdrEquivalent (sameTranslationUnit : Bool) (p₁ p₂ : PredExpr) : Bool :=
  p₁ == p₂ && (sameTranslationUnit || !p₁.containsLambda)

/-- Whether both specifiers are preconditions or both are postconditions. -/
def ContractSpec.sameKind (C₁ C₂ : ContractSpec) : Bool :=
  (C₁ matches .pre _) == (C₂ matches .pre _)

/-- The `assertion-control-specifier` of a specifier, if any. -/
def ContractSpec.controlKey (C : ContractSpec) : Option AssertionControl :=
  match C with
  | pre p => p.control
  | post p => p.control

/-- Whether a postcondition-specifier has a `result-name-introducer`. -/
def ContractSpec.hasResultName (C : ContractSpec) : Bool :=
  match C with
  | post p => p.resultName.isSome
  | pre _ => false

/-- A `function-contract-specifier` `C₁` on `D₁` is the same as `C₂` on `D₂`
([dcl.contract.func]/5): both have `assertion-control-specifier`s or neither
does, their predicates would satisfy the one-definition rule, and both specify
a `result-name-introducer` or neither does. -/
def ContractSpec.sameOn (sameTranslationUnit : Bool) (C₁ C₂ : ContractSpec) : Bool :=
  C₁.sameKind C₂ && (C₁.controlKey.isSome == C₂.controlKey.isSome) &&
    (C₁.hasResultName == C₂.hasResultName) && predicatesOdrEquivalent sameTranslationUnit C₁.pred C₂.pred

/-- A `function-contract-specifier-seq` `S₁` is the same as `S₂` if they
consist of the same `function-contract-specifier`s in the same order. -/
def ContractSeq.sameAs (sameTranslationUnit : Bool) (S₁ S₂ : ContractSeq) : Bool :=
  S₁.length == S₂.length && (S₁.zip S₂).all fun (a, b) => a.sameOn sameTranslationUnit b

/-- Whether the specifiers differ only within `lambda-expression`s. -/
def specifiersLambdaOnlyDiffers (C₁ C₂ : ContractSpec) : Bool :=
  (match C₁, C₂ with
    | .pre a, .pre b => a.control.isSome == b.control.isSome
    | .post a, .post b => a.control.isSome == b.control.isSome && a.resultName.isSome == b.resultName.isSome
    | _, _ => false) && PredExpr.lambdaOnlyDiffers C₁.pred C₂.pred

/-- The consequence of two specifiers not being the same: if the condition is
not met solely due to the comparison of two `lambda-expression`s in their
predicates, no diagnostic is required. -/
def ContractSpec.mismatchConsequence (C₁ C₂ : ContractSpec) : Conformance :=
  if specifiersLambdaOnlyDiffers C₁ C₂ then .illFormedNDR else .illFormed

/-! ## Redeclaration ([dcl.contract.func]/3–4, /6–9) -/

/-- A declaration of a function, as the contract rules see it. -/
structure ContractDecl where
  /-- The `function-contract-specifier-seq` of the declaration, if any. -/
  contracts : ContractSeq := []
  /-- Whether this is a first declaration ([basic.def]). -/
  isFirst : Bool := false
  /-- The translation unit ([lex.phases]) the declaration is in. -/
  tu : Nat := 0
  /-- Whether the declaration is attached to a named module ([module.unit]). -/
  attachedToNamedModule : Bool := false
  /-- Whether the function is deleted ([dcl.fct.def.delete]). -/
  isDeleted : Bool := false
  /-- Whether the function is defaulted on its first declaration
  ([dcl.fct.def.default]). -/
  defaultedOnFirstDeclaration : Bool := false

/-- [dcl.contract.func]/3: each `function-contract-specifier` of a
`function-contract-specifier-seq` of a first declaration introduces a
corresponding function contract assertion. -/
def ContractDecl.introduces (D : ContractDecl) : ContractSeq :=
  if D.isFirst then D.contracts else []

/-- [dcl.contract.func]/4: a declaration `D` of a function that is not a first
declaration shall have either no `function-contract-specifier-seq` or the same
as any first declaration `F` reachable from `D`; if `D` and `F` are in
different translation units, a diagnostic is required only if `D` is attached
to a named module. -/
def redeclarationConformance (D F : ContractDecl) : Conformance :=
  if !D.isFirst then
    if D.contracts.isEmpty then .wellFormed
    else if D.contracts.sameAs (D.tu == F.tu) F.contracts then .wellFormed
    else if D.tu != F.tu && !D.attachedToNamedModule then .illFormedNDR
    else .illFormed
  else .wellFormed

/-- [dcl.contract.func]/4: two first declarations `F₁` and `F₂` of a function in
different translation units shall specify the same
`function-contract-specifier-seq`, no diagnostic required. -/
def firstDeclarationsConformance (F₁ F₂ : ContractDecl) : Conformance :=
  if F₁.contracts.sameAs false F₂.contracts then .wellFormed else .illFormedNDR

/-- [dcl.contract.func]/6: a deleted function, or a function defaulted on its
first declaration, shall not have a `function-contract-specifier-seq`. -/
def specialMemberConformance (D : ContractDecl) : Conformance :=
  if (D.isDeleted || D.defaultedOnFirstDeclaration) && !D.contracts.isEmpty then .illFormed
  else .wellFormed

/-- [dcl.contract.func]/7: if the predicate of a postcondition assertion
odr-uses a non-reference parameter of `f`, that parameter and the
corresponding parameter on all declarations of `f` shall have `const` type. -/
def postconditionParameterConformance (params : List QualType) (declarations : List ContractDecl) : Conformance :=
  let used := (List.range params.length).filter fun i =>
    declarations.any fun D =>
      D.contracts.any fun c => c matches .post _ && c.pred.usesParam i
  if used.all fun i => (params[i]?).all fun q => q.ty.isReference || q.cv.const then .wellFormed
  else .illFormed

/-- [dcl.contract.func]/9: the function contract assertions of a function are
needed ([temp.inst]) when the function is odr-used, declared virtual, or defined. -/
def contractAssertionsNeeded (odrUsed : Bool) (isVirtual : Bool) (isDefined : Bool) : Bool :=
  odrUsed || isVirtual || isDefined

/-- Overload resolution does not consider `function-contract-specifier`s: the
overload key of a declaration is its type. -/
def overloadKey (ty : QualType) (_ : ContractSeq) : QualType := ty

/-! ## Result bindings ([dcl.contract.res]) -/

/-- A result binding: introduced by the `result-name-introducer` of a
postcondition assertion; it denotes the object or reference returned by an
invocation of the function and has the function's return type. -/
structure ResultBinding where
  name : String
  attrs : List Attribute
  /-- The return type of the associated function. -/
  ty : QualType
  deriving Repr, BEq

/-- The result binding introduced by a `postcondition-specifier` of a function
with return type `ret`, if any. -/
def PostSpec.resultBinding (ret : QualType) (p : PostSpec) : Option ResultBinding :=
  p.resultName.map fun (n, attrs) => ⟨n, attrs, ret⟩

/-- [dcl.contract.res]/1: if a postcondition assertion has a
`result-name-introducer` and the return type of the function is `cv void`, the
program is ill-formed. -/
def resultBindingConformance (ret : QualType) (p : PostSpec) : Conformance :=
  if p.resultName.isSome && ret.ty.isVoid then .illFormed else .wellFormed

/-- An `id-expression` that names a result binding is a `const` lvalue
([expr.prim.id.unqual]): its type and value category. -/
def ResultBinding.idExpression (r : ResultBinding) : QualType × ValueCategory :=
  (r.ty.addCV CV.c, .lvalue)

/-- A placeholder type ([dcl.spec.auto]): `auto`, `auto &&` or `decltype(auto)`. -/
def isPlaceholderType (q : QualType) : Bool := q.ty == CppType.class_ (cid 2001) || q.ty == CppType.reference .rvalue (.unqual (.class_ (cid 2001)))

/-- [dcl.contract.res]/2: when the declared return type of a non-templated
function contains a placeholder type, a `postcondition-specifier` with a
`result-name-introducer` shall be present only on a definition. -/
def placeholderReturnConformance (isTemplate : Bool) (isDefinition : Bool) (ret : QualType)
    (specs : ContractSeq) : Conformance :=
  if !isTemplate && isPlaceholderType ret && !isDefinition &&
    specs.any (fun c =>
      match c with
      | .post p => p.resultName.isSome
      | .pre _ => false) then .illFormed
  else .wellFormed

/-! ## Checks on the examples of [dcl.contract.func] and [dcl.contract.res] -/

namespace ContractExamples

/-- `void f() pre (b1) pre ([]{ return b2; }());` -/
def fSeq : ContractSeq := [.pre {pred := .global "b1"}, .pre {pred := .call (.lambda (.global "b2"))}]
/-- `void f() pre (b1);` -/
def fSeqPartial : ContractSeq := [.pre {pred := .global "b1"}]

-- `void f();` (no specifiers) is OK as a redeclaration.
#guard ({contracts := [], isFirst := false, tu := 0} : ContractDecl).contracts.isEmpty
-- Repeating the specifiers in the same translation unit is fine.
#guard redeclarationConformance {contracts := fSeq, isFirst := false, tu := 0} {contracts := fSeq, isFirst := true, tu := 0} == .wellFormed
-- In another translation unit the closures have different types: ill-formed, no diagnostic required.
#guard redeclarationConformance {contracts := fSeq, isFirst := false, tu := 1} {contracts := fSeq, isFirst := true, tu := 0} == .illFormedNDR
-- `void f() pre (b1);` after `void f() pre (b1) pre (...)`: error (partially repeated).
#guard redeclarationConformance {contracts := fSeqPartial, isFirst := false, tu := 0} {contracts := fSeq, isFirst := true, tu := 0} == .illFormed
-- First declarations in different translation units with the same specifiers: OK.
-- Closures in different translation units have different types, so the
-- specifiers are not the same: no diagnostic required.
#guard firstDeclarationsConformance { contracts := fSeq, isFirst := true } { contracts := fSeq, isFirst := true, tu := 1 } == .illFormedNDR
#guard firstDeclarationsConformance { contracts := fSeqPartial, isFirst := true } { contracts := fSeqPartial, isFirst := true, tu := 1 } == .wellFormed
#guard firstDeclarationsConformance {contracts := fSeq, isFirst := true, tu := 0} {contracts := fSeqPartial, isFirst := true, tu := 1} == .illFormedNDR

/-- `int g() post(r : b1);` and `int g() post(b1);` -/
def g1 : ContractSeq := [.post {resultName := some ("r", []), pred := .global "b1"}]
def g2 : ContractSeq := [.post {pred := .global "b1"}]

-- Mismatched result-name-introducer presence: error.
#guard redeclarationConformance {contracts := g2, isFirst := false} {contracts := g1, isFirst := true} == .illFormed
-- `void h() pre (b1)` in namespace N where `b1` is declared later: the predicates name
-- different entities, so the specifiers differ according to the one-definition rule.
#guard redeclarationConformance {contracts := [.pre {pred := .global "N::b1"}], isFirst := false}
    {contracts := [.pre {pred := .global "::b1"}], isFirst := true} == .illFormed
-- Specifiers differing only in a lambda: no diagnostic required.
#guard ContractSpec.mismatchConsequence (.pre {pred := .call (.lambda (.global "b1"))})
    (.pre {pred := .call (.lambda (.global "b2"))}) == .illFormedNDR
#guard ContractSpec.mismatchConsequence (.pre {pred := .global "b1"}) (.pre {pred := .global "b2"}) == .illFormed

-- Deleted and defaulted-on-first-declaration functions have no specifiers.
#guard specialMemberConformance {contracts := fSeqPartial, isDeleted := true} == .illFormed
#guard specialMemberConformance {contracts := fSeqPartial, defaultedOnFirstDeclaration := true} == .illFormed
#guard specialMemberConformance {contracts := [], isDeleted := true} == .wellFormed

/-- `int f(const int i[10]) post(r : r == i[0]);`: `i` has type `const int *`
(not `int * const`), so the parameter is not `const`: error. -/
def iParam : QualType := .unqual (.pointer (constT intT))

#guard postconditionParameterConformance [iParam] [{contracts := [.post {resultName := some ("r", []), pred := .eq .result (.param 0)}]}] == .illFormed
-- A `const` parameter used by a postcondition on every declaration: OK.
#guard postconditionParameterConformance [constT intT]
    [{contracts := [.post {pred := .lt (.param 0) .result}]}, {contracts := []}] == .wellFormed
-- A non-reference parameter odr-used by a postcondition of a declaration that
-- omits it still has to be `const` on that declaration.
#guard postconditionParameterConformance [intT, constT intT] [{contracts := [.post {pred := .eq (.param 1) (.lit 0)}]}] == .wellFormed

-- Contract assertions are needed for odr-used, virtual or defined functions.
#guard contractAssertionsNeeded true false false == true
#guard contractAssertionsNeeded false true false == true
#guard contractAssertionsNeeded false false true == true
#guard contractAssertionsNeeded false false false == false

-- `int f() post(r : r == 1) { return 1; }`: the postcondition check succeeds.
def fPost : PostSpec := {resultName := some ("r", []), pred := .eq .result (.lit 1)}

#guard PredExpr.holds [] (some 1) (fun _ => 0) fPost.pred == true
#guard PredExpr.holds [] (some 2) (fun _ => 0) fPost.pred == false
#guard fPost.resultBinding intT == some ⟨"r", [], intT⟩
#guard (fPost.resultBinding intT).map ResultBinding.idExpression == some (constT intT, ValueCategory.lvalue)
-- A result binding with return type `cv void` is ill-formed.
#guard resultBindingConformance voidT fPost == .illFormed
#guard resultBindingConformance (constT voidT) fPost == .illFormed
#guard resultBindingConformance intT fPost == .wellFormed
#guard resultBindingConformance voidT {pred := .lit 1} == .wellFormed

-- The `auto g(auto&) post (r: r >= 0);` (a template), `auto h() post (r: r >= 0);`
-- (error) and `auto k() post (r: r >= 0) { return 0; }` (OK) example.
def autoT : QualType := classT 2001

#guard placeholderReturnConformance true false autoT g1 == .wellFormed
#guard placeholderReturnConformance false false autoT g1 == .illFormed
#guard placeholderReturnConformance false true autoT g1 == .wellFormed
#guard placeholderReturnConformance false false intT g1 == .wellFormed

-- `template <typename T> void f(T t) pre(t == "");` and `template <typename T> void f(T&& t);`
-- have the same overload key up to their types: contract specifiers do not
-- participate in overload resolution.
#guard overloadKey (lrefT intT) fSeq == lrefT intT

end ContractExamples
