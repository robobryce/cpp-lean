import CppStd.Core
import CppStd.Templates.Part03.Syntax

/-!
# Dependence of expressions and types on template parameters

The recursive rules of [temp.dep.expr] (type-dependent expressions),
[temp.dep.constexpr] (value-dependent expressions), [temp.dep.splice]
(dependent splice specifiers), [temp.dep.temp] (dependent template
arguments) and [temp.dep.type]/7–10 (dependent initializers, placeholders and
types), as computable predicates on the syntax of `Syntax.lean`. Facts that
come from name lookup or from the enclosing template are supplied by `Ctx`.
-/

namespace CppStd.Templates.Part03

/-- What lookup for a member name finds ([temp.dep.type]/4). -/
inductive MemberDecl where
  /-- A member declaration of a class that is the current instantiation. -/
  | member
  /-- A `using-declarator` whose terminal name is dependent (`true`) or not. -/
  | usingDeclarator (terminalDependent : Bool)
  /-- A member of some other class. -/
  | otherMember
  deriving Repr, DecidableEq, Inhabited

/-- Facts about the enclosing template and about names, as determined by
lookup. Each field cites the paragraph that uses it. -/
structure Ctx where
  /-- [temp.dep.expr]/2: the current class is dependent. -/
  currentClassDependent : Bool := false
  /-- [temp.dep.general]/2, [temp.dep.type]/5: the current class is a
  templated entity. -/
  currentClassTemplated : Bool := false
  /-- [temp.dep.type]/5: the lookup context (nested-name-specifier) of a
  qualified name denotes a dependent type. -/
  contextDependent : List Name → Bool := fun _ => false
  /-- [temp.dep.type]/4–5: the lookup context is the current instantiation. -/
  contextIsCurrentInst : List Name → Bool := fun _ => false
  /-- [temp.dep.type]/5: the lookup context (the current instantiation) has
  at least one dependent base class. -/
  contextHasDependentBase : List Name → Bool := fun _ => false
  /-- [temp.dep.type]/5: qualified name lookup for the name finds nothing. -/
  qualifiedLookupFindsNothing : List Name → Name → Bool := fun _ _ => false
  /-- [temp.dep.expr]/3, [temp.dep.constexpr]/2: what unqualified lookup
  associates a name with. -/
  declsOf : Name → List DeclKind := fun _ => []
  /-- [temp.dep.expr]/3: the name denotes a dependent name
  ([temp.dep.general]/2: a `conversion-function-id` with dependent
  conversion-type-id, or `operator=` in a templated class). -/
  nameDependent : Name → Bool := fun _ => false
  /-- [temp.dep.type]/4: what lookup for a member name finds. -/
  memberLookup : Name → List MemberDecl := fun _ => []
  /-- [temp.dep.expr]/3: the name names a dependent member of the current
  instantiation that is a static data member of type "array of unknown
  bound of `T`" ([temp.static]). -/
  staticDataMemberUnknownBound : Name → Bool := fun _ => false
  /-- [temp.dep.expr]/5: a member access refers to a member of the current
  instantiation whose type is dependent. -/
  memberOfTypeDependent : Expr → Name → Bool := fun _ _ => false
  /-- [temp.dep.type]/8: an alias template is a member of the current
  instantiation. -/
  aliasIsMemberOfCurrentInst : Name → Bool := fun _ => false
  /-- [temp.dep.constexpr]/6: `&` qualified-id where the qualified-id names a
  dependent member of the current instantiation. -/
  namesDependentMember : IdExpr → Bool := fun _ => false
  /-- [temp.dep.constexpr]/6: evaluating the expression as a core constant
  expression succeeds and the result refers to a templated entity that is an
  object with static or thread storage duration or a member function. -/
  addressRefersToTemplatedObject : Expr → Bool := fun _ => false
  /-- [temp.dep.constexpr]/7: lookup for the reflection-name finds a
  declaration inhabiting a scope corresponding to a templated entity, or the
  name is a dependent qualified name, a dependent namespace-name, or the
  name of a template parameter. -/
  reflectionNameDependent : IdExpr → Bool := fun _ => false
  /-- [temp.dep.temp]/3: for a constant template argument corresponding to
  a constant template parameter of reference or pointer type: the argument
  designates or points to a member of the current instantiation or a member
  of a dependent type. -/
  constantArgDesignatesMember : Expr → Bool := fun _ => false
  /-- [temp.dep.temp]/5: the terminal name of a template template argument
  is dependent. -/
  templateArgTerminalDependent : TemplateNameRef → Bool := fun _ => false

mutual
/-- Whether a type contains a placeholder type ([dcl.spec.auto]). -/
def containsPlaceholder : TypeExpr → Bool
  | .placeholderFrom _ => true
  | .deducedClass _ => true
  | .cv _ t => containsPlaceholder t
  | .pointer t => containsPlaceholder t
  | .reference _ t => containsPlaceholder t
  | .array t _ => containsPlaceholder t
  | .function ret params _ => containsPlaceholder ret || paramsContainPlaceholder params
  | _ => false

/-- Whether any of a parameter list has a type containing a placeholder. -/
def paramsContainPlaceholder : List Param → Bool
  | [] => false
  | (t, _) :: ps => containsPlaceholder t || paramsContainPlaceholder ps
end

/- Every function of this block takes a `fuel : Nat` and returns `false`
at fuel zero; the recursion is well-founded in the fuel because the rules
recurse into declarations reached through `Ctx.declsOf`, which is not a
structural subterm. -/

mutual

  /-- [temp.dep.general]/2: whether any initializer of a call's
  expression-list is a pack expansion or type-dependent. -/
  def listInitDependentCall (c : Ctx) (fuel : Nat) (x : List Init) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | .expr (.packExpansion _) :: _ => true
      | .expr e :: is => exprTypeDependent c fuel e || listInitDependentCall c fuel is
      | .braced es :: is => listExprTypeDependent c fuel es || listInitDependentCall c fuel is

  termination_by fuel
  /-- Whether any template argument of a list is dependent. -/
  def listArgDependent (c : Ctx) (fuel : Nat) (x : List TemplateArg) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | a :: as => argDependent c fuel a || listArgDependent c fuel as

  termination_by fuel
  /-- Whether any initializer of a list is type-dependent. -/
  def listInitTypeDependent (c : Ctx) (fuel : Nat) (x : List Init) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | i :: is => initTypeDependent c fuel i || listInitTypeDependent c fuel is

  termination_by fuel
  /-- Whether any initializer of a list is value-dependent. -/
  def listInitValueDependent (c : Ctx) (fuel : Nat) (x : List Init) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | i :: is => initValueDependent c fuel i || listInitValueDependent c fuel is

  termination_by fuel
  /-- Whether any expression of a list is type-dependent. -/
  def listExprTypeDependent (c : Ctx) (fuel : Nat) (x : List Expr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | e :: es => exprTypeDependent c fuel e || listExprTypeDependent c fuel es

  termination_by fuel
  /-- Whether any expression of a list is value-dependent. -/
  def listExprValueDependent (c : Ctx) (fuel : Nat) (x : List Expr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | e :: es => exprValueDependent c fuel e || listExprValueDependent c fuel es

  termination_by fuel
  /-- [temp.dep.expr]/6: elements of a braced-init-list. -/
  def listBracedTypeDependent (c : Ctx) (fuel : Nat) (x : List Expr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | .packExpansion _ :: es => true
      | e :: es => exprTypeDependent c fuel e || listBracedTypeDependent c fuel es

  termination_by fuel
  /-- Whether any parameter of a function type has a dependent type or is a
  pack. -/
  def listParamDependent (c : Ctx) (fuel : Nat) (x : List Param) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | (t, pack) :: ps => typeDependent c fuel t || pack || listParamDependent c fuel ps

  termination_by fuel
  /-- Whether any declaration of a list makes a name type-dependent. -/
  def anyDeclMakesTypeDependent (c : Ctx) (fuel : Nat) (n : Name) (x : List DeclKind) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | d :: ds => declMakesTypeDependent c fuel n d || anyDeclMakesTypeDependent c fuel n ds

  termination_by fuel
  /-- Whether any declaration of a list makes a name value-dependent. -/
  def anyDeclMakesValueDependent (c : Ctx) (fuel : Nat) (x : List DeclKind) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | [] => false
      | d :: ds => declMakesValueDependent c fuel d || anyDeclMakesValueDependent c fuel ds

  termination_by fuel
  /-- [temp.dep.splice]/1: a `splice-specifier` is dependent if its converted
  `constant-expression` is value-dependent; a
  `splice-specialization-specifier` is dependent if its `splice-specifier` is
  dependent or any of its template arguments are dependent. -/
  def spliceDependent (c : Ctx) (fuel : Nat) (x : SpliceSpec) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .splice e => exprValueDependent c fuel e
      | .specialization s args => spliceDependent c fuel s || (listArgDependent c fuel args)

  termination_by fuel
  /-- [temp.dep.temp]/1–5: dependence of a template argument. -/
  def argDependent (c : Ctx) (fuel : Nat) (x : TemplateArg) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .type t => typeDependent c fuel t
      | .constant e =>
          -- its type is dependent or the constant expression is value-dependent
          exprTypeDependent c fuel e || exprValueDependent c fuel e ||
          -- or: the parameter is of reference/pointer type and the argument
          -- designates a member of the current instantiation / of a dependent type
          c.constantArgDesignatesMember e
      | .template r => -- names a template parameter or its terminal name is dependent
          r matches .param _ || c.templateArgTerminalDependent r
      | .packExpansion _ => true

  termination_by fuel
  /-- [temp.dep.general]/2: a call whose postfix-expression is an
  unqualified-id is a *dependent call* if any expression in the
  expression-list is a pack expansion, any expression or braced-init-list in
  it is type-dependent, or the unqualified-id is a template-id with a
  dependent template argument. -/
  def isDependentCall (c : Ctx) (fuel : Nat) (callee : IdExpr) (args : List Init) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      listInitDependentCall c fuel args ||
      (callee.isTemplateId && ((listArgDependent c fuel callee.targs)))

  termination_by fuel
  /-- [temp.dep.general]/2: the component name of an unqualified-id is
  dependent if it is a `conversion-function-id` whose conversion-type-id is
  dependent, it is `operator=` and the current class is a templated entity,
  or the unqualified-id is the postfix-expression of a dependent call. -/
  def componentNameDependent (c : Ctx) (fuel : Nat) (x : IdExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .conversionFunction _ t => typeDependent c fuel t
      | .unqualified "operator=" false _ _ => false
      | i => (i.ident? == some "operator=" && c.currentClassTemplated) ||
          isDependentCall c fuel i []

  termination_by fuel
  /-- [temp.dep.type]/5: a qualified name is dependent if it is a
  `conversion-function-id` whose conversion-type-id is dependent; or its
  lookup context is dependent and is not the current instantiation; or its
  lookup context is the current instantiation and it is `operator=`; or its
  lookup context is the current instantiation and has at least one dependent
  base class, and qualified name lookup for the name finds nothing. -/
  def qualifiedNameDependent (c : Ctx) (fuel : Nat) (i : IdExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match i with
      | .conversionFunction _ t => typeDependent c fuel t
      | .unqualified n isTid _ args => qualifiedCoreDependent c fuel [] n isTid args
      | .qualified ns n isTid _ args => qualifiedCoreDependent c fuel ns n isTid args

  termination_by fuel
  /-- The rule for a (possibly unqualified) non-conversion name. -/
  def qualifiedCoreDependent (c : Ctx) (fuel : Nat) (ns : List Name) (n : Name) (isTemplateId : Bool)
      (args : List TemplateArg) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      (isTemplateId && (listArgDependent c fuel args)) || (n == "operator=" && c.currentClassTemplated) ||
      (ns != [] && c.contextDependent ns && !c.contextIsCurrentInst ns) ||
      (ns != [] && c.contextIsCurrentInst ns && n == "operator=") ||
      (ns != [] && c.contextIsCurrentInst ns && c.contextHasDependentBase ns && c.qualifiedLookupFindsNothing ns n) ||
      (ns != [] && listArgDependent c fuel args)
  termination_by fuel

  /-- [temp.dep.type]/7–8: a placeholder type is dependent if it designates
  a type deduced from a dependent initializer; a placeholder for a deduced
  class type is dependent if it has a dependent initializer, refers to a
  type template template parameter, or refers to an alias template that is a
  member of the current instantiation whose defining-type-id is dependent. -/
  def placeholderDependent (c : Ctx) (fuel : Nat) (x : TypeExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .placeholderFrom init => exprTypeDependent c fuel init
      | .deducedClass p =>
          match p with
          | .fromInitializer init => exprTypeDependent c fuel init
          | .templateTemplateParam _ => true
          | .aliasMember n t => c.aliasIsMemberOfCurrentInst n && typeDependent c fuel t
      | _ => false

  termination_by fuel
  /-- [temp.dep.expr]/3: an id-expression is type-dependent if it is a
  template-id that is not a concept-id and is dependent, or if its terminal
  name is associated by lookup with the listed kinds of declarations. -/
  def idTypeDependent (c : Ctx) (fuel : Nat) (i : IdExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match i with
      | .conversionFunction _ t => typeDependent c fuel t
      | .unqualified n isTid isCid args =>
          (isTid && !isCid && (listArgDependent c fuel args)) ||
          anyDeclMakesTypeDependent c fuel n (c.declsOf n)
      | .qualified ns n isTid isCid args =>
          qualifiedCoreDependent c fuel ns n isTid args || (listArgDependent c fuel args) ||
          anyDeclMakesTypeDependent c fuel n (c.declsOf n)

  termination_by fuel
  /-- [temp.dep.expr]/3: whether a declaration makes a name associated with
  it type-dependent. -/
  def declMakesTypeDependent (c : Ctx) (fuel : Nat) (n : Name) (x : DeclKind) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .entity t => typeDependent c fuel t
      | .constantTemplateParam t => containsPlaceholder t
      | .variablePlaceholder (some init) => exprTypeDependent c fuel init
      | .memberFunctionOfCurrentInst => true
      | .structuredBinding init => exprTypeDependent c fuel init
      | .structuredBindingPack => true
      | .capturedByCopy dep => dep
      | .func enclosing => enclosing
      | .resultBinding ret => typeDependent c fuel ret
      | .forRange placeholder iterating initDep => placeholder && (!iterating || initDep)
      | .staticDataMember _ _ => c.staticDataMemberUnknownBound n
      | .typedefMemberOfCurrentInst t => typeDependent c fuel t
      | _ => c.nameDependent n

  termination_by fuel
  /-- [temp.dep.constexpr]/2: an id-expression is value-dependent if it is
  a concept-id and its concept-name is dependent or any of its arguments are
  dependent; it is type-dependent; it is the name of a constant template
  parameter; it is a name introduced by the for-range-declaration of an
  expansion statement; it names a static data member that is a dependent
  member of the current instantiation and is not initialized in a
  member-declarator; it names a static member function that is a dependent
  member of the current instantiation; or it names a potentially-constant
  variable that is initialized with an expression that is value-dependent. -/
  def idValueDependent (c : Ctx) (fuel : Nat) (i : IdExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match i with
      | .conversionFunction _ t => typeDependent c fuel t
      | .unqualified n isTid isCid args =>
          (isCid && (c.nameDependent n || (listArgDependent c fuel args))) ||
          ((isTid && !isCid && (listArgDependent c fuel args)) ||
            anyDeclMakesTypeDependent c fuel n (c.declsOf n)) ||
          anyDeclMakesValueDependent c fuel (c.declsOf n)
      | .qualified ns n isTid isCid args =>
          (isCid && (c.nameDependent n || (listArgDependent c fuel args))) ||
          (qualifiedCoreDependent c fuel ns n isTid args || (listArgDependent c fuel args) ||
            anyDeclMakesTypeDependent c fuel n (c.declsOf n)) ||
          anyDeclMakesValueDependent c fuel (c.declsOf n)

  termination_by fuel
  /-- [temp.dep.constexpr]/2: the declaration kinds that make a name
  value-dependent. -/
  def declMakesValueDependent (c : Ctx) (fuel : Nat) (x : DeclKind) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .constantTemplateParam _ => true
      | .forRange _ _ _ => true
      | .staticDataMember dep initInDeclarator => dep && !initInDeclarator
      | .staticMemberFunction dep => dep
      | .potentiallyConstantVariable init => exprValueDependent c fuel init
      | .typedefMemberOfCurrentInst t => typeDependent c fuel t
      | _ => false

  termination_by fuel
  /-- [temp.dep.type]/7: an initializer is dependent if any constituent
  expression of it is type-dependent. -/
  def initTypeDependent (c : Ctx) (fuel : Nat) (x : Init) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .expr e => exprTypeDependent c fuel e
      | .braced es => listExprTypeDependent c fuel es

  termination_by fuel
  /-- [temp.dep.constexpr]/3: value dependence of an initializer list. -/
  def initValueDependent (c : Ctx) (fuel : Nat) (x : Init) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .expr e => exprValueDependent c fuel e
      | .braced es => listExprValueDependent c fuel es

  termination_by fuel
  /-- [temp.dep.expr]/3, [temp.dep.constexpr]/3: the type specified by a
  `type-id`, `nofun-type-id`, `simple-type-specifier`, `typename-specifier`
  or `new-type-id` is dependent. -/
  def typeSpecifierDependent (c : Ctx) (fuel : Nat) (x : TypeSpecifier) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .simple t => typeDependent c fuel t
      | .typename_ t => typeDependent c fuel t

  termination_by fuel
  /-- [temp.dep.expr]/1–9, [temp.dep.constexpr]/1–8: whether an expression is
  type-dependent. -/
  def exprTypeDependent (c : Ctx) (fuel : Nat) (x : Expr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .literal _ => false
      | .this => c.currentClassDependent
      | .id i => idTypeDependent c fuel i
      | .memberAccess obj id =>
          (match id with | some i => c.nameDependent (i.ident?.getD "") || idTypeDependent c fuel i | none => false) ||
          exprTypeDependent c fuel obj ||
          (match id with | some i => c.memberOfTypeDependent obj (i.ident?.getD "") | none => false)
      | .spliceExpression s => spliceDependent c fuel s
      | .packExpansion e => exprTypeDependent c fuel e
      | .fold => true
      | .packIndex i => idTypeDependent c fuel i
      | .call callee args => idTypeDependent c fuel callee || listInitTypeDependent c fuel args
      | .unary _ e => exprTypeDependent c fuel e
      | .binary _ a b => exprTypeDependent c fuel a || exprTypeDependent c fuel b
      | .conditional x y z => exprTypeDependent c fuel x || exprTypeDependent c fuel y || exprTypeDependent c fuel z
      | .cast _ t _ => typeDependent c fuel t
      | .typeConstruct ts _ => typeSpecifierDependent c fuel ts
      | .new_ ts _ => typeSpecifierDependent c fuel ts
      | .sizeofExpr _ => false
      | .sizeofType _ => false
      | .sizeofPack _ => false
      | .alignof _ => false
      | .typeidExpr _ => false
      | .typeidType _ => false
      | .delete_ _ _ => false
      | .throw_ _ => false
      | .noexcept_ _ => false
      | .requires_ => false
      | .reflectName _ => false
      | .reflectType _ => false
      | .reflectExpr _ => false
      | .braced es => listBracedTypeDependent c fuel es

  termination_by fuel
  /-- [temp.dep.expr]/1–9, [temp.dep.constexpr]/1–8: whether an expression is
  value-dependent. -/
  def exprValueDependent (c : Ctx) (fuel : Nat) (x : Expr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .literal _ => false
      | .this => exprTypeDependent c fuel .this
      | .id i => idValueDependent c fuel i
      | .memberAccess obj id =>
          (match id with | some i => c.nameDependent (i.ident?.getD "") || idValueDependent c fuel i | none => false) ||
          exprValueDependent c fuel obj || exprTypeDependent c fuel obj
      | .spliceExpression s => spliceDependent c fuel s
      | .packExpansion e => exprValueDependent c fuel e
      | .fold => true
      | .packIndex i => idValueDependent c fuel i
      | .call callee args => idValueDependent c fuel callee || listInitValueDependent c fuel args
      | .unary "&" (.id i) => c.namesDependentMember i || idValueDependent c fuel i
      | .unary "&" e => c.addressRefersToTemplatedObject e || exprValueDependent c fuel e
      | .unary _ e => exprValueDependent c fuel e || exprTypeDependent c fuel e
      | .binary _ a b => exprValueDependent c fuel a || exprValueDependent c fuel b
      | .conditional x y z => exprValueDependent c fuel x || exprValueDependent c fuel y || exprValueDependent c fuel z
      | .cast _ t e => typeDependent c fuel t || exprValueDependent c fuel e
      | .typeConstruct ts args => typeSpecifierDependent c fuel ts || listInitValueDependent c fuel args
      | .new_ ts args => typeSpecifierDependent c fuel ts || listInitValueDependent c fuel args
      | .sizeofExpr e => exprTypeDependent c fuel e || exprValueDependent c fuel e
      | .sizeofType t => typeDependent c fuel t
      | .sizeofPack _ => true
      | .alignof t => typeDependent c fuel t
      | .typeidExpr e => exprTypeDependent c fuel e || exprValueDependent c fuel e
      | .typeidType t => typeDependent c fuel t
      | .delete_ _ e => exprValueDependent c fuel e || exprTypeDependent c fuel e
      | .throw_ e => (match e with | some e => exprValueDependent c fuel e || exprTypeDependent c fuel e | none => false)
      | .noexcept_ e => exprValueDependent c fuel e || exprTypeDependent c fuel e
      | .requires_ => false
      | .reflectName i => c.reflectionNameDependent i
      | .reflectType t => typeDependent c fuel t
      | .reflectExpr e => exprValueDependent c fuel e
      | .braced es => listExprValueDependent c fuel es

  termination_by fuel
  /-- [temp.dep.type]/10: a type is dependent. -/
  def typeDependent (c : Ctx) (fuel : Nat) (x : TypeExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match x with
      | .param _ => true
      | .named (.qualified ns n tid _ args) => qualifiedCoreDependent c fuel ns n tid args
      | .named (.conversionFunction _ t) => typeDependent c fuel t
      | .named i => idTypeDependent c fuel i
      | .directMember _ => true
      | .cv _ t => typeDependent c fuel t
      | .pointer t => typeDependent c fuel t
      | .reference _ t => typeDependent c fuel t
      | .array t bound => typeDependent c fuel t || (match bound with | some e => exprValueDependent c fuel e | none => false)
      | .function ret params exn =>
          typeDependent c fuel ret || listParamDependent c fuel params ||
          (match exn with | some e => exprValueDependent c fuel e | none => false)
      | .placeholderFrom init => exprTypeDependent c fuel init
      | .deducedClass (.fromInitializer init) => exprTypeDependent c fuel init
      | .deducedClass (.templateTemplateParam _) => true
      | .deducedClass (.aliasMember n t) => c.aliasIsMemberOfCurrentInst n && typeDependent c fuel t
      | .templateId tmpl args => tmpl matches .param _ || (listArgDependent c fuel args)
      | .packIndex i => idTypeDependent c fuel i
      | .decltype e => exprTypeDependent c fuel e
      | .splice s => spliceDependent c fuel s


  termination_by fuel

end


/-- [temp.dep.type]/7: a placeholder type is dependent exactly when the
initializer it designates a deduced type from is type-dependent. -/
theorem typeDependent_placeholderFrom (c : Ctx) (fuel : Nat) (init : Expr) :
    typeDependent c (fuel + 1) (.placeholderFrom init) = exprTypeDependent c fuel init := by
  simp [typeDependent, exprTypeDependent]
-- (the placeholder rules of [temp.dep.type]/7–8 are inlined in `typeDependent`;
-- `placeholderDependent` states them on their own)

/-- [temp.dep.type]/8: a placeholder for a deduced class type with an
initializer is dependent exactly when the initializer is type-dependent. -/
theorem typeDependent_deducedFromInitializer (c : Ctx) (fuel : Nat) (init : Expr) :
    typeDependent c (fuel + 1) (.deducedClass (.fromInitializer init)) = exprTypeDependent c fuel init := by
  simp [typeDependent, exprTypeDependent]

/-- [temp.dep.expr]/4: expressions of the listed forms are never
type-dependent, whatever their operands. -/
theorem neverTypeDependent (c : Ctx) (fuel : Nat) (e : Expr) (t : TypeExpr)
    (h : e = .sizeofExpr (.literal "1") ∨ e = .sizeofType t ∨ e = .sizeofPack "p" ∨ e = .alignof t ∨
      e = .typeidExpr (.literal "1") ∨ e = .typeidType t ∨ e = .delete_ false (.literal "1") ∨
      e = .delete_ true (.literal "1") ∨ e = .throw_ (some (.literal "1")) ∨ e = .noexcept_ (.literal "1") ∨
      e = .requires_ ∨ e = .reflectName (.unqualified "x" false false []) ∨ e = .reflectType t ∨
      e = .reflectExpr (.literal "1") ∨ e = .literal "1") :
    exprTypeDependent c fuel e = false := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> cases fuel <;> simp [exprTypeDependent]

end CppStd.Templates.Part03
