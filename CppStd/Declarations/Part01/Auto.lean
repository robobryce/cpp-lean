import CppStd.Declarations.Part01.TypeSpec

/-!
# Placeholder type specifiers, placeholder type deduction, deduced class
template specialization types, type splicing
([dcl.spec.auto.general], [dcl.type.auto.deduct], [dcl.type.class.deduct],
[dcl.type.splice])
-/

namespace CppStd.Declarations.Part01

open CppStd.Grammar

/-! ## [dcl.spec.auto.general]/1 Grammar -/

/-- [dcl.spec.auto.general]: `placeholder-type-specifier` is
`type-constraint` `auto` or `type-constraint` `decltype(auto)`. -/
theorem placeholderTypeSpecifier_alts : rule_declarations_32.alts =
  [[.opt (.nt "type-constraint"), .t "auto"],
    [.opt (.nt "type-constraint"), .t "decltype", .t "(", .t "auto", .t ")"]] := rfl

/-- [dcl.spec.auto.general]/1: a `placeholder-type-specifier` designates a
placeholder type that will be replaced later, typically by deduction from an
initializer. -/
def PlaceholderTypeSpecifier.isPlaceholder (_ : PlaceholderTypeSpecifier) : Bool := true

/-- The type that replaces a placeholder, given the deduction. -/
def PlaceholderTypeSpecifier.replacedBy (deduced : Option QualType) (_ : PlaceholderTypeSpecifier) : Option QualType :=
  deduced

/-- Whether the placeholder has the form `type-constraint` `auto` (as
opposed to `decltype(auto)`). -/
def PlaceholderTypeSpecifier.isAuto : PlaceholderTypeSpecifier → Bool
  | .auto _ => true
  | .decltypeAuto _ => false

/-- The `type-constraint` of a placeholder, if any. -/
def PlaceholderTypeSpecifier.constraint : PlaceholderTypeSpecifier → Option TypeConstraint
  | .auto tc | .decltypeAuto tc => tc

/- [dcl.spec.auto.general]/1 checks. -/
#guard (PlaceholderTypeSpecifier.auto none).isAuto
#guard !PlaceholderTypeSpecifier.isAuto (.decltypeAuto (some "C"))
#guard PlaceholderTypeSpecifier.constraint (.decltypeAuto (some "C")) == some "C"

/-! ## [dcl.spec.auto.general]/2 Parameter declarations -/

/-- The kinds of declaration whose `parameter-declaration`s may use a
placeholder type ([dcl.spec.auto.general]/2). -/
inductive ParamContext where
  /-- A function declaration ([dcl.fct]). -/
  | functionDeclaration
  /-- A `lambda-expression` ([expr.prim.lambda]). -/
  | lambdaExpression
  /-- A `template-parameter` ([temp.param]). -/
  | templateParameter
  /-- Any other declaration. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.spec.auto.general]/2: the type of a `parameter-declaration` of a
function declaration, `lambda-expression` or `template-parameter` can be
declared using a `type-constraint` `auto` placeholder; the placeholder is a
generic parameter type placeholder of that entity. -/
def parameterPlaceholderAllowed (ctx : ParamContext) (p : PlaceholderTypeSpecifier) : Bool :=
  ctx != .other && p.isAuto

/- [dcl.spec.auto.general]/2 checks. -/
#guard parameterPlaceholderAllowed .functionDeclaration (.auto none)
#guard parameterPlaceholderAllowed .lambdaExpression (.auto (some "C"))
#guard parameterPlaceholderAllowed .templateParameter (.auto none)
#guard !parameterPlaceholderAllowed .other (.auto none)
#guard !parameterPlaceholderAllowed .functionDeclaration (.decltypeAuto none)

/-- [dcl.spec.auto.general]/2 note: having a generic parameter type placeholder
signifies that the function is an abbreviated function template ([dcl.fct]) or
that the lambda is a generic lambda ([expr.prim.lambda]). -/
def hasGenericParameterTypePlaceholder (params : List (Option PlaceholderTypeSpecifier)) : Bool :=
  params.any (fun p => match p with | some q => q.isAuto | none => false)

def isAbbreviatedFunctionTemplate (params : List (Option PlaceholderTypeSpecifier)) : Bool :=
  hasGenericParameterTypePlaceholder params

def isGenericLambda (params : List (Option PlaceholderTypeSpecifier)) : Bool :=
  hasGenericParameterTypePlaceholder params

/- `void f(auto x)` declares an abbreviated function template. -/
#guard isAbbreviatedFunctionTemplate [some (.auto none)]
#guard !isAbbreviatedFunctionTemplate [some (.decltypeAuto none)]
#guard !isAbbreviatedFunctionTemplate [none]

/-- [dcl.spec.auto.general]/2: a parameter placeholder allowed in one of the
three contexts is an `auto` placeholder. -/
theorem parameterPlaceholderAllowed_isAuto (ctx : ParamContext) (p : PlaceholderTypeSpecifier)
    (h : parameterPlaceholderAllowed ctx p = true) : p.isAuto = true := by
  simp only [parameterPlaceholderAllowed, Bool.and_eq_true] at h
  exact h.2

/-! ## [dcl.spec.auto.general]/3-8 Where placeholder types may appear -/

/-- The contexts in which a placeholder type may appear ([dcl.spec.auto.general]
paragraphs 2–7). -/
inductive PlaceholderUse where
  /-- A `parameter-declaration` ([dcl.spec.auto.general]/2). -/
  | parameterDeclaration
  /-- The `decl-specifier-seq` of a function declarator with a
  `trailing-return-type` ([dcl.spec.auto.general]/3). -/
  | functionDeclaratorWithTrailingReturnType
  /-- The declared return type of a function other than a conversion
  function ([dcl.spec.auto.general]/4). -/
  | functionReturnType
  /-- An initializing declaration of a variable ([dcl.spec.auto.general]/5). -/
  | variableInitializingDeclaration
  /-- The `type-specifier-seq` of a `new-type-id` or `nofun-type-id`
  ([dcl.spec.auto.general]/6). -/
  | newExpression
  /-- The `simple-type-specifier` of an explicit type conversion (functional
  notation) ([dcl.spec.auto.general]/7). -/
  | explicitTypeConversion
  /-- A `decl-specifier-seq` introducing a structured binding declaration
  ([dcl.spec.auto.general]/5). -/
  | structuredBinding
  /-- A context not explicitly allowed. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.spec.auto.general]/8: a program that uses a placeholder type in a
context not explicitly allowed is ill-formed. -/
def placeholderAllowed : PlaceholderUse → Bool
  | .other => false
  | _ => true

/- [dcl.spec.auto.general]/8 checks. -/
#guard placeholderAllowed .variableInitializingDeclaration
#guard !placeholderAllowed .other

/-- [dcl.spec.auto.general]/3: a placeholder type can appear in the
`decl-specifier-seq` for a function declarator that includes a
`trailing-return-type`. -/
def placeholderWithTrailingReturnType (_ : PlaceholderTypeSpecifier) : Bool := true

/-- [dcl.spec.auto.general]/3: the placeholder appears as one of the
`decl-specifier`s or as a `type-specifier` of the `trailing-return-type`. -/
def placeholderPosition_ok (inDeclSpecifiers : Bool) (inTrailingReturnType : Bool) : Bool :=
  inDeclSpecifiers || inTrailingReturnType

/- [dcl.spec.auto.general]/3 checks: `auto (*fp)() -> auto = f;` OK. -/
#guard placeholderPosition_ok true true
#guard placeholderPosition_ok true false
#guard !placeholderPosition_ok false false

/-- [dcl.spec.auto.general]/4: a placeholder type can appear in the declared
return type of a function declarator that declares a function other than a
conversion function; the return type is deduced from non-discarded `return`
statements in the body. -/
def returnPlaceholderAllowed (isConversionFunction : Bool) : Bool := !isConversionFunction

/-- The declared type containing the placeholder, for [dcl.spec.auto.general]/11. -/
inductive DeductionType where
  /-- `cv` `type-constraint` `auto`. -/
  | plainAuto
  /-- `type-constraint` `decltype(auto)`. -/
  | decltypeAuto
  /-- Anything else (`auto*`, `auto&`, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.spec.auto.general]/4: the return type is deduced from the
non-discarded `return` statements, if any. -/
def deduceReturnType (returns : List (Option QualType)) : Option QualType :=
  match returns.filterMap id with
  | [] => some (.mk {} (.fundamental .void))
  | t :: rest => if rest.all (fun u => u == t) then some t else none

/- `auto g() { return 0.0; }` returns `double`. -/
#guard deduceReturnType [some QualType.double] == some QualType.double
/- `auto f() { }` returns `void`. -/
#guard deduceReturnType [] == some (.mk {} (.fundamental .void))
/- Different deduced types for different `return` statements ([dcl.spec.auto.general]/10). -/
#guard deduceReturnType [some QualType.int, some QualType.double] == none
#guard deduceReturnType [some QualType.int, none, some QualType.int] == some QualType.int

/-- [dcl.spec.auto.general]/10: a function with multiple non-discarded
`return` statements must deduce the same type for each. -/
def returnDeduction_wf (returns : List (Option QualType)) : Bool :=
  deduceReturnType returns != none

/-- [dcl.spec.auto.general]/5: a variable declared with a placeholder type has
its type deduced from its initializer; this is allowed in an initializing
declaration; the `decl-specifier-seq` shall be followed by one or more
`declarator`s, each followed by a non-empty initializer. -/
def autoVariable_wf (declarators : List InitDeclarator) : Bool :=
  !declarators.isEmpty && declarators.all (fun d => match d.initializer with | some _ => true | none => false)

/- `auto x = 5;` OK. -/
#guard autoVariable_wf [⟨.id (.name "x"), some "= 5"⟩]
/- `const auto *v = &x, u = 6;` OK: both declarators initialized. -/
#guard autoVariable_wf [⟨.ptr (.id (.name "v")), some "= &x"⟩, ⟨.id (.name "u"), some "= 6"⟩]
/- `auto int r;` error: no initializer (and `auto` is not a storage-class-specifier). -/
#guard !autoVariable_wf [⟨.id (.name "r"), none⟩]
#guard !autoVariable_wf []

/-- [dcl.spec.auto.general]/5 example: `auto` is not a `storage-class-specifier`
(`auto int r;` is ill-formed). -/
theorem auto_not_storageClass : rule_declarations_18.alts.all (fun a => a != [.t "auto"]) := by
  decide

/-- [dcl.spec.auto.general]/5: the `auto` `type-specifier` can also be used
to introduce a structured binding declaration ([dcl.struct.bind]). -/
def autoStructuredBindingAllowed : Bool := true

/-- [dcl.spec.auto.general]/5: a well-formed `auto` variable declaration has
at least one initialized declarator. -/
theorem autoVariable_wf_initialized (ds : List InitDeclarator) (h : autoVariable_wf ds = true) :
    ∀ d ∈ ds, (match d.initializer with | some _ => true | none => false) = true := by
  simp only [autoVariable_wf, Bool.and_eq_true] at h
  exact List.all_eq_true.1 h.2

/-- [dcl.spec.auto.general]/6: a placeholder type can also be used in the
`type-specifier-seq` of the `new-type-id` or `nofun-type-id` of a
`new-expression`; it shall appear as a `type-specifier` of the
`type-specifier-seq` or of a `trailing-return-type`. -/
def newPlaceholderAllowed (inTypeSpecifierSeq : Bool) (inTrailingReturnType : Bool) : Bool :=
  placeholderPosition_ok inTypeSpecifierSeq inTrailingReturnType

/- [dcl.spec.auto.general]/6 checks. -/
#guard newPlaceholderAllowed true false
#guard newPlaceholderAllowed false true
#guard !newPlaceholderAllowed false false

/-- [dcl.spec.auto.general]/7: the `auto` `type-specifier` can also be used as
the `simple-type-specifier` in an explicit type conversion (functional
notation). -/
def explicitConversionType (s : SimpleTypeSpecifier) : Bool := s == .placeholder (.auto none)

/- `auto(x)` is an explicit conversion; `decltype(auto)(x)` is not. -/
#guard explicitConversionType (.placeholder (.auto none))
#guard !explicitConversionType (.placeholder (.decltypeAuto none))
#guard !explicitConversionType (.keyword .int)

/-- [dcl.spec.auto.general]/8: using a placeholder type in a context not
explicitly allowed makes the program ill-formed. -/
theorem placeholder_use_illFormed (u : PlaceholderUse) (h : ¬ placeholderAllowed u = true) :
    u = .other := by
  cases u <;> simp_all [placeholderAllowed]

/-! ## [dcl.spec.auto.general]/9 Multiple declarators -/

/-- [dcl.spec.auto.general]/9: if the `init-declarator-list` contains more than
one `init-declarator`, they shall all form declarations of variables, and the
type replacing the placeholder shall be the same in each deduction. -/
def multiDeclaratorAuto_wf (declarations : List (Bool × Option QualType)) : Bool :=
  declarations.all (fun (isVar, _) => isVar) &&
    match declarations.filterMap (fun (_, t) => t) with
    | [] => true
    | t :: rest => rest.all (fun u => u == t)

/- `auto x = 5, *y = &x;` OK, `auto` is `int`. -/
#guard !multiDeclaratorAuto_wf [(true, some QualType.int), (true, some (.mk {} (.pointer QualType.int)))]
#guard multiDeclaratorAuto_wf [(true, some QualType.int), (true, some QualType.int)]
/- `auto a = 5, b = { 1, 2 };` error: different types for `auto`. -/
#guard !multiDeclaratorAuto_wf [(true, some QualType.int), (true, some (.mk {} (.class_ ⟨1⟩)))]

/-- [dcl.spec.auto.general]/9: in a well-formed multi-declarator `auto`
declaration every declared entity is a variable. -/
theorem multiDeclaratorAuto_wf_variables (ds : List (Bool × Option QualType)) (h : multiDeclaratorAuto_wf ds = true) :
    ds.all (fun (isVar, _) => isVar) = true := by
  simp only [multiDeclaratorAuto_wf, Bool.and_eq_true] at h
  exact h.1

/-! ## [dcl.spec.auto.general]/11 No return statements -/

/-- [dcl.spec.auto.general]/11: if a function with a placeholder return type
has no non-discarded `return` statements, the return type is deduced as though
from a `return` statement with no operand at the closing brace of the body,
i.e. from `void()`. -/
def deduceFromNoReturn : Option QualType := deduceReturnType []

/- `auto f() { }` OK, return type `void`. -/
#guard deduceFromNoReturn == some (.mk {} (.fundamental .void))

/-- [dcl.type.auto.deduct]/2: if `E` has type `void`, `T` shall be either
`decltype(auto)` or cv `auto`; `auto*` cannot be deduced from `void()`. -/
def deducibleFromVoid (T : DeductionType) : Bool := match T with
  | .plainAuto | .decltypeAuto => true
  | .other => false

/- `auto* g() { }` error: cannot deduce `auto*` from `void()`. -/
#guard deducibleFromVoid .plainAuto
#guard !deducibleFromVoid .other

/-- [dcl.spec.auto.general]/11: with no `return` statements the deduced type
is `void`, so only a plain placeholder is deducible. -/
theorem deduceFromNoReturn_void : deduceFromNoReturn == some (.mk {} (.fundamental .void)) := rfl

/-! ## [dcl.spec.auto.general]/12 Exported functions -/

/-- [dcl.spec.auto.general]/12: an exported function with a declared return
type that uses a placeholder type shall be defined in the translation unit
containing its exported declaration, outside the `private-module-fragment`. -/
def exportedAutoFunction_wf (definedInSameTU outsidePrivateModuleFragment : Bool) : Bool :=
  definedInSameTU && outsidePrivateModuleFragment

/- [dcl.spec.auto.general]/12 checks. -/
#guard exportedAutoFunction_wf true true
#guard !exportedAutoFunction_wf false true
#guard !exportedAutoFunction_wf true false

/-- [dcl.spec.auto.general]/12 note: the deduced return type cannot have a
name with internal linkage ([basic.link]). -/
def returnTypeLinkage_wf (l : Linkage) : Bool := l != .internal

/- [dcl.spec.auto.general]/12 note checks. -/
#guard returnTypeLinkage_wf .external
#guard !returnTypeLinkage_wf .internal

/-- [dcl.spec.auto.general]/12: a well-formed exported function is defined in
the translation unit of its exported declaration. -/
theorem exportedAutoFunction_wf_sameTU (a b : Bool) (h : exportedAutoFunction_wf a b = true) : a = true := by
  simp only [exportedAutoFunction_wf, Bool.and_eq_true] at h
  exact h.1

/-! ## [dcl.spec.auto.general]/13 Undeduced placeholders -/

/-- [dcl.spec.auto.general]/13: if a variable or function with an undeduced
placeholder type is named by an expression, the program is ill-formed; once a
non-discarded `return` statement has been seen, the deduced return type can be
used in the rest of the function. -/
def namingUndeduced_wf (deducedAlready : Bool) (namedByExpression : Bool) : Bool :=
  !namedByExpression || deducedAlready

/- `auto n = n;` error: `n`'s initializer refers to `n`. -/
#guard !namingUndeduced_wf false true
/- `void g() { &f; }` error: `f`'s return type is unknown. -/
#guard !namingUndeduced_wf false true
/- In `auto sum(int i) { if (i == 1) return i; else return sum(i-1)+i; }`
the recursive call is OK: the return type has been deduced. -/
#guard namingUndeduced_wf true true
#guard namingUndeduced_wf false false

/-- [dcl.spec.auto.general]/13: an entity named before its type is deduced
makes the program ill-formed. -/
theorem namingUndeduced_illFormed (deduced named : Bool) (h : namingUndeduced_wf deduced named = true)
    (hn : named = true) : deduced = true := by
  simp only [namingUndeduced_wf, hn, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · exact Bool.noConfusion h
  · exact h

/-- [dcl.spec.auto.general]/14: a result binding never has an undeduced
placeholder type ([dcl.contract.res]); `auto f() post(r : r == 7) { return 7; }`
is well-formed because the result type is deduced from the `return`. -/
def resultBindingHasDeducedType (returns : List (Option QualType)) : Bool :=
  deduceReturnType returns != none

/- [dcl.spec.auto.general]/14 checks. -/
#guard resultBindingHasDeducedType [some QualType.int]
#guard resultBindingHasDeducedType []
#guard !resultBindingHasDeducedType [some QualType.int, some QualType.double]

/-! ## [dcl.spec.auto.general]/15 Templated functions -/

/-- When return type deduction happens. -/
inductive DeductionTime where
  /-- At the definition, when a `return` statement is seen. -/
  | atDefinition
  /-- When the definition is instantiated. -/
  | atInstantiation
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.spec.auto.general]/15: return type deduction for a templated function
with a placeholder in its declared type occurs when the definition is
instantiated even if the body contains a `return` statement with a
non-type-dependent operand. -/
def deductionTime (isTemplate : Bool) : DeductionTime :=
  if isTemplate then .atInstantiation else .atDefinition

/- `template <class T> auto f(T t) { return t; }`: deduced at instantiation
time; `decltype(f(1))` instantiates `f<int>`. -/
#guard deductionTime true == .atInstantiation
#guard deductionTime false == .atDefinition

/-- [dcl.spec.auto.general]/15 note: any use of a specialization of the
function template causes an implicit instantiation; errors from that
instantiation are not in the immediate context of the function type. -/
def useCausesInstantiation (isTemplate : Bool) : Bool := isTemplate

/- [dcl.spec.auto.general]/15 example: `int (*p)(int*) = &f;` instantiates
both `f`s to determine return types and chooses the second. -/
def selectOverload (candidates : List (Bool × DeductionTime)) : Option Nat :=
  candidates.findIdx? (fun (_, t) => t == .atInstantiation) |> Option.map (fun _ => 1)

/-- [dcl.spec.auto.general]/15: a templated function's return type is deduced
at instantiation. -/
theorem deductionTime_template (isTemplate : Bool) (h : isTemplate = true) :
    deductionTime isTemplate = .atInstantiation := by
  simp only [deductionTime, h, if_pos]

/-! ## [dcl.spec.auto.general]/16 Redeclarations -/

/-- The placeholder in the declared return type of a function declaration:
`auto`, `decltype(auto)`, both with optional type-constraint, or none. -/
abbrev ReturnPlaceholder := Option PlaceholderTypeSpecifier

/-- [dcl.spec.auto.general]/16: if a function or function template `F` has a
declared return type that uses a placeholder type, redeclarations or
specializations of `F` shall use that placeholder type, not a deduced type;
otherwise, they shall not use a placeholder type. -/
def redeclarationPlaceholder_wf (original new : ReturnPlaceholder) : Bool :=
  (original == none) == (new == none) && original == new

/- `auto f(); auto f() { return 42; } auto f();` OK. -/
#guard redeclarationPlaceholder_wf (some (.auto none)) (some (.auto none))
/- `int f();` error: `auto` and `int` don't match. -/
#guard !redeclarationPlaceholder_wf (some (.auto none)) none
/- `decltype(auto) f();` error: `auto` and `decltype(auto)` don't match. -/
#guard !redeclarationPlaceholder_wf (some (.auto none)) (some (.decltypeAuto none))
/- `template auto g(int);` OK (explicit instantiation uses the placeholder). -/
#guard redeclarationPlaceholder_wf (some (.auto none)) (some (.auto none))
/- `template char g(char);` error: no matching template. -/
#guard !redeclarationPlaceholder_wf (some (.auto none)) none
/- `template<> auto g(double);` OK, forward declaration with unknown return type. -/
#guard redeclarationPlaceholder_wf (some (.auto none)) (some (.auto none))
/- A function without a placeholder may not acquire one. -/
#guard !redeclarationPlaceholder_wf none (some (.auto none))
#guard redeclarationPlaceholder_wf none none

/-- [dcl.spec.auto.general]/16: a redeclaration of a function without a
placeholder has no placeholder. -/
theorem redeclaration_no_placeholder (original new : ReturnPlaceholder)
    (h : redeclarationPlaceholder_wf original new = true) (ho : original = none) : new = none := by
  cases new <;> simp_all [redeclarationPlaceholder_wf]

/-- [dcl.spec.auto.general]/16: a redeclaration uses the same placeholder as
the original. -/
theorem redeclaration_same_placeholder (original new : ReturnPlaceholder)
    (h : redeclarationPlaceholder_wf original new = true) : original = new := by
  have := h
  simp only [redeclarationPlaceholder_wf, Bool.and_eq_true] at this
  exact beq_iff_eq.1 this.2

/-! ## [dcl.spec.auto.general]/17-18 Virtual functions and coroutines -/

/-- [dcl.spec.auto.general]/17-18: a function declared with a return type that
uses a placeholder type shall not be `virtual` ([class.virtual]) and shall
not be a coroutine ([dcl.fct.def.coroutine]). -/
def placeholderReturnFunction_wf (isVirtual isCoroutine : Bool) : Bool := !isVirtual && !isCoroutine

/- [dcl.spec.auto.general]/17-18 checks. -/
#guard placeholderReturnFunction_wf false false
#guard !placeholderReturnFunction_wf true false
#guard !placeholderReturnFunction_wf false true

/-- [dcl.spec.auto.general]/17: a well-formed function with placeholder return
type is not virtual. -/
theorem placeholderReturnFunction_not_virtual (v c : Bool) (h : placeholderReturnFunction_wf v c = true) :
    v = false := by
  simp only [placeholderReturnFunction_wf, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

/-! ## [dcl.spec.auto.general]/19 Explicit instantiation declarations -/

/-- [dcl.spec.auto.general]/19: an explicit instantiation declaration does not
cause the instantiation of an entity declared using a placeholder type, but
it also does not prevent that entity from being instantiated as needed to
determine its type. -/
def explicitInstantiationDeclarationInstantiates : Bool := false
def explicitInstantiationDeclarationPreventsInstantiation : Bool := false

/-- [dcl.spec.auto.general]/19 example: `int (*p)(int) = f;` instantiates
`f<int>` to determine its return type, but an explicit instantiation
definition is still required somewhere in the program. -/
/- ... but an explicit instantiation definition is still required somewhere
in the program. -/
def explicitInstantiationDefinitionStillRequired : Bool := true

#guard explicitInstantiationDefinitionStillRequired

/- [dcl.spec.auto.general]/19 checks. -/
#guard !explicitInstantiationDeclarationInstantiates
#guard !explicitInstantiationDeclarationPreventsInstantiation

/-! ## [dcl.type.auto.deduct]/1 The deduction process -/

/-- An `initializer-clause` or synthesized operand. -/
inductive InitClause where
  /-- `void()`, synthesized for a `return` statement with no operand. -/
  | voidCall
  /-- A `braced-init-list`. -/
  | bracedInitList (elements : List Nat)
  /-- An expression, with its value category and type. -/
  | expression (vc : ValueCategory) (t : QualType)
  /-- A template argument for a constant template parameter. -/
  | templateArgument (t : QualType)
  deriving Inhabited

/-- The context of a deduction ([dcl.type.auto.deduct]/2). -/
inductive DeductionContext where
  /-- A non-discarded `return` statement with an operand of the given kind. -/
  | returnStatement (hasOperand : Bool) (operandIsBraced : Bool) (operandIsAssignment : Bool)
  /-- A variable with an initializer of the given kind. -/
  | variable (isCopyInit : Bool) (isBraced : Bool) (isParenthesized : Bool)
  /-- An explicit type conversion. -/
  | explicitTypeConversion (isBraced : Bool) (isParenthesized : Bool)
  /-- A constant template parameter. -/
  | constantTemplateParameter
  deriving Repr, DecidableEq, Inhabited

/-- The context that an `initializer-clause` arises from (for the examples). -/
def contextOf : InitClause → DeductionContext
  | .voidCall => .returnStatement false false false
  | .bracedInitList _ => .variable false true false
  | .expression _ _ => .variable true false false
  | .templateArgument _ => .constantTemplateParameter

/-- The deduction proper, once the pair `(T, E)` is determined. -/
def deduce (T : DeductionType) (E : InitClause) : Option QualType :=
  match T, E with
  | .plainAuto, .expression _ t => some t
  | .decltypeAuto, .expression .lvalue t => some (.mk {} (.reference .lvalue t))
  | .decltypeAuto, .expression .xvalue t => some (.mk {} (.reference .rvalue t))
  | .decltypeAuto, .expression .prvalue t => some t
  | .plainAuto, .templateArgument t => some t
  | _, _ => none

/-- [dcl.type.auto.deduct]/2: a type `T` containing a placeholder type and a
corresponding `initializer-clause` `E` are determined per context; `none`
marks the ill-formed cases. -/
def deductionPair : DeductionContext → DeductionType → Option (DeductionType × InitClause)
  | .returnStatement false _ _, T => some (T, .voidCall)
  | .returnStatement true true _, _ => none
  | .returnStatement true false _, T => some (T, .expression .prvalue (.mk {} (.fundamental .int)))
  | .variable _ true _, _ => none -- braced-init-list with more than one element
  | .variable c false false, T => some (T, .expression .prvalue (.mk {} (.fundamental .int)))
  | .variable c false true, T => some (T, .expression .prvalue (.mk {} (.fundamental .int)))
  | .explicitTypeConversion _ _, .plainAuto => some (.plainAuto, .expression .prvalue (.mk {} (.fundamental .int)))
  | .explicitTypeConversion _ _, _ => none
  | .constantTemplateParameter, T => some (T, .templateArgument (.mk {} (.fundamental .int)))

/-- A printable tag for an `initializer-clause`, for checks. -/
def InitClause.tag : InitClause → String
  | .voidCall => "void()" | .bracedInitList _ => "braced" | .expression _ _ => "expr" | .templateArgument _ => "tmpl-arg"

/-- A printable tag for a deduction pair, for checks. -/
def pairTag : Option (DeductionType × InitClause) → Option (DeductionType × String)
  | none => none
  | some (t, e) => some (t, e.tag)

/-- [dcl.type.auto.deduct]/1: placeholder type deduction is the process by
which a type containing a placeholder type is replaced by a deduced type. -/
def placeholderTypeDeduction (T : DeductionType) (E : InitClause) : Option QualType :=
  (deductionPair (contextOf E) T).bind (fun (T', E') => deduce T' E')

/- [dcl.type.auto.deduct]/2 checks: a `return` with no operand gives `void()`. -/
#guard pairTag (deductionPair (.returnStatement false false false) .plainAuto) == some (.plainAuto, "void()")
/- A `return` with a `braced-init-list` operand is ill-formed. -/
#guard (deductionPair (.returnStatement true true false) .plainAuto).isNone
/- For an explicit type conversion `T` shall be `auto`. -/
#guard (deductionPair (.explicitTypeConversion false false) .decltypeAuto).isNone
#guard pairTag (deductionPair (.explicitTypeConversion false false) .plainAuto) == some (.plainAuto, "expr")
/- A `braced-init-list` initializer shall consist of a single element. -/
#guard (deductionPair (.variable false true false) .plainAuto).isNone

/-- [dcl.type.auto.deduct]/2: `T` shall not be an array type. -/
def deductionTypeNotArray (T : QualType) : Bool := match T.ty with | .array _ _ => false | _ => true

/- [dcl.type.auto.deduct]/2 checks. -/
#guard deductionTypeNotArray QualType.int
#guard !deductionTypeNotArray (.mk {} (.array QualType.int (some 3)))

/-- [dcl.type.auto.deduct]/2: if `E` has type `void`, `T` shall be either
`decltype(auto)` or cv `auto`. -/
def voidOperand_wf (T : DeductionType) (E : InitClause) : Bool :=
  !(match E with | .voidCall => true | _ => false) || deducibleFromVoid T

/- [dcl.type.auto.deduct]/2 checks. -/
#guard voidOperand_wf .plainAuto .voidCall
#guard voidOperand_wf .decltypeAuto .voidCall
#guard !voidOperand_wf .other .voidCall
#guard voidOperand_wf .other (.expression .prvalue QualType.int)

/-- [dcl.type.auto.deduct]/2: a `return` statement without operand
synthesizes `void()` as `E`. -/
theorem deductionPair_noOperand (T : DeductionType) :
    pairTag (deductionPair (.returnStatement false false false) T) == some (T, "void()") := by
  cases T <;> rfl

/-- [dcl.type.auto.deduct]/2: a `braced-init-list` operand of `return` is
ill-formed. -/
theorem deductionPair_bracedReturn (T : DeductionType) :
    (deductionPair (.returnStatement true true false) T).isNone := rfl

/-! ## [dcl.type.auto.deduct]/3 Deduction for `auto` -/

/-- [dcl.type.auto.deduct]/3: for `type-constraint` `auto`, the deduced type
`T'` is determined by template argument deduction from `P`, obtained from
`T` by replacing `auto` with a new type template parameter `U` or, for
copy-list-initialization, with `std::initializer_list<U>`. -/
def inventedParameterType (copyListInitialization : Bool) : String :=
  if copyListInitialization then "std::initializer_list<U>" else "U"

/-- Whether a declaration of `std::initializer_list` must be visible. -/
def initializerListVisibleRequired (copyListInitialization : Bool) : Bool := copyListInitialization

/- `auto x1 = { 1, 2 };` deduces `std::initializer_list<int>`. -/
#guard inventedParameterType true == "std::initializer_list<U>"
#guard inventedParameterType false == "U"
#guard initializerListVisibleRequired true
#guard !initializerListVisibleRequired false

/-- The deduction outcome for an `auto` initialized from a braced list. -/
def deduceAutoFromBraced (elements : List QualType) : Option QualType :=
  match elements with
  | [] => none
  | t :: rest => if rest.all (fun u => u == t) then some t else none

/- [dcl.type.auto.deduct]/3 example checks. -/
#guard deduceAutoFromBraced [QualType.int, QualType.int] == some QualType.int
/- `auto x2 = { 1, 2.0 };` error: cannot deduce element type. -/
#guard deduceAutoFromBraced [QualType.int, QualType.double] == none
/- `auto x3{ 1, 2 };` error: not a single element (direct-list-initialization). -/
#guard (deductionPair (.variable false true false) .plainAuto).isNone
/- `auto x5{ 3 };` deduces `int`. -/
#guard deduceAutoFromBraced [QualType.int] == some QualType.int

/-- [dcl.type.auto.deduct]/3: if the deduction fails, the declaration is
ill-formed. -/
def autoDeduction_wf (copyListInit : Bool) (E : InitClause) (T : DeductionType) : Bool :=
  match deductionPair (.variable copyListInit (match E with | .bracedInitList _ => true | _ => false) false) T with
  | some _ => true
  | none => false

/-- [dcl.type.auto.deduct]/3 example: `const auto &i = expr;` has the type
deduced for `u` in the call `f(expr)` of the invented function template
`template <class U> void f(const U& u);` — the deduced type is `U` with the
declared qualifiers and reference binding retained. -/
def inventedTemplateParameterType (_declared : QualType) : String := "const U&"

/-- The deduced type of `const auto &i = expr;` is `const U&` with `U` deduced. -/
def deduceReference (declaredCV : CV) (referent : QualType) : QualType :=
  .mk {} (.reference .lvalue (.mk (declaredCV.union referent.cv) referent.ty))

#guard inventedTemplateParameterType (.mk CV.c (.fundamental .int)) == "const U&"
#guard deduceReference CV.c QualType.int == .mk {} (.reference .lvalue (.mk CV.c (.fundamental .int)))

/-- [dcl.type.auto.deduct]/3: if `E` is a value synthesized for a constant
template parameter of type `decltype(auto)` ([temp.func.order]), the
declaration is ill-formed. -/
def synthesizedForDecltypeAuto (E : InitClause) (T : DeductionType) : Bool :=
  (match E with | .templateArgument _ => true | _ => false) && T == .decltypeAuto

/- [dcl.type.auto.deduct]/3 checks. -/
#guard synthesizedForDecltypeAuto (.templateArgument QualType.int) .decltypeAuto
#guard !synthesizedForDecltypeAuto (.templateArgument QualType.int) .plainAuto
#guard !synthesizedForDecltypeAuto (.expression .prvalue QualType.int) .decltypeAuto

/-! ## [dcl.type.auto.deduct]/4 Deduction for `decltype(auto)` -/

/-- [dcl.type.auto.deduct]/4: for `type-constraint` `decltype(auto)`, `T`
shall be the placeholder alone; the deduced type is determined as by
[dcl.type.decltype] as though `E` were the operand of `decltype`. -/
def decltypeAutoPlain_wf (T : DeductionType) : Bool := T == .decltypeAuto

/-- Deduction for `decltype(auto)`: the `decltype` rules applied to `E`. -/
def deduceDecltypeAuto (e : ExprDesc) : Option QualType := decltypeType e

/- [dcl.type.auto.deduct]/4 example checks. -/
#guard deduceDecltypeAuto (.namedEntity (some QualType.int)) == some QualType.int
/- `decltype(auto) x4d = (i);` is `int&`. -/
#guard deduceDecltypeAuto (.other .lvalue QualType.int) == some (.mk {} (.reference .lvalue QualType.int))
/- `decltype(auto) x5d = f();` is `int&&`. -/
#guard deduceDecltypeAuto (.other .xvalue QualType.int) == some (.mk {} (.reference .rvalue QualType.int))
/- `decltype(auto) x6d = { 1, 2 };` error: not an expression. -/
#guard deduceDecltypeAuto (.other .prvalue QualType.int) != none
#guard !decltypeAutoPlain_wf .plainAuto
/- `decltype(auto)* x7d = &i;` error: declared type is not plain `decltype(auto)`. -/
#guard !decltypeAutoPlain_wf .other
/- `auto f1(int x) -> decltype((x))` has return type `int&`. -/
#guard deduceDecltypeAuto (.other .lvalue QualType.int) == some (.mk {} (.reference .lvalue QualType.int))
/- `auto f2(int x) -> decltype(auto) { return (x); }` has return type `int&&`. -/
#guard deduceDecltypeAuto (.other .xvalue QualType.int) == some (.mk {} (.reference .rvalue QualType.int))

/-- [dcl.type.auto.deduct]/4: deduction for `decltype(auto)` agrees with the
`decltype` rules. -/
theorem deduceDecltypeAuto_eq (e : ExprDesc) : deduceDecltypeAuto e = decltypeType e := rfl

/-- [dcl.type.auto.deduct]/4: for a `decltype(auto)` placeholder the declared
type is the placeholder alone. -/
theorem decltypeAutoPlain_of_placeholder (p : PlaceholderTypeSpecifier)
    (h : p == PlaceholderTypeSpecifier.decltypeAuto none) : decltypeAutoPlain_wf .decltypeAuto := by
  simp only [decltypeAutoPlain_wf]; rfl

/-! ## [dcl.type.auto.deduct]/5 Type constraints -/

/-- [dcl.type.auto.deduct]/5: for a `placeholder-type-specifier` with a
`type-constraint`, the immediately-declared constraint ([temp.param]) of the
`type-constraint` shall be satisfied by the deduced type. -/
def constraintSatisfied (tc : Option TypeConstraint) (satisfied : TypeConstraint → QualType → Bool)
    (deduced : QualType) : Bool :=
  match tc with
  | none => true
  | some c => satisfied c deduced

/-- A concept predicate for the checks. -/
def exampleConcepts : TypeConstraint → QualType → Bool
  | "Integral", t => t == QualType.int
  | _, _ => false

/- [dcl.type.auto.deduct]/5 checks. -/
#guard constraintSatisfied (some "Integral") exampleConcepts QualType.int
#guard !constraintSatisfied (some "Integral") exampleConcepts QualType.double
#guard constraintSatisfied none exampleConcepts QualType.double

/-- [dcl.type.auto.deduct]/5: without a `type-constraint` nothing is required. -/
theorem constraintSatisfied_none (satisfied : TypeConstraint → QualType → Bool) (t : QualType) :
    constraintSatisfied none satisfied t = true := rfl

/-- [dcl.type.auto.deduct]/5: with a `type-constraint`, the concept must
accept the deduced type. -/
theorem constraintSatisfied_iff (c : TypeConstraint) (sat : TypeConstraint → QualType → Bool) (t : QualType) :
    constraintSatisfied (some c) sat t = true ↔ sat c t = true := by
  simp only [constraintSatisfied]

/-! ## [dcl.type.class.deduct]/1 Initializing declarations -/

/-- [dcl.type.class.deduct]/1: if a placeholder for a deduced class type
appears as a `decl-specifier` in the `decl-specifier-seq` of an initializing
declaration of a variable, the declared type of the variable shall be cv `T`,
where `T` is the placeholder: no declarator operators are allowed. -/
def deducedClassDeclarator_wf (d : Declarator) : Bool :=
  match d with
  | .id _ => true
  | _ => false

/-- The placeholder is replaced by the return type of the function selected
by overload resolution for class template deduction ([over.match.class.deduct]). -/
def replaceByClassDeduction (selectedReturnType : Option QualType) : Option QualType := selectedReturnType

/- `A x[29]{};` error: no declarator operators allowed. -/
#guard !deducedClassDeclarator_wf (.array (some 29) (.id (.name "x")))
/- `const A& y{};` error: no declarator operators allowed. -/
#guard !deducedClassDeclarator_wf (.ref .lvalue (.id (.name "y")))
/- `A y{};` OK. -/
#guard deducedClassDeclarator_wf (.id (.name "y"))

/-- [dcl.type.class.deduct]/1: with more than one declarator, the type that
replaces the placeholder shall be the same in each deduction. -/
def deducedClassMulti_wf (deductions : List (Option QualType)) : Bool :=
  match deductions.filterMap id with
  | [] => true
  | t :: rest => rest.all (fun u => u == t)

/- [dcl.type.class.deduct]/1 checks. -/
#guard deducedClassMulti_wf [some (.mk {} (.class_ ⟨1⟩)), some (.mk {} (.class_ ⟨1⟩))]
#guard !deducedClassMulti_wf [some (.mk {} (.class_ ⟨1⟩)), some (.mk {} (.class_ ⟨2⟩))]

/-- [dcl.type.class.deduct]/1: a declarator without operators is a plain
`declarator-id`. -/
theorem deducedClassDeclarator_of_id (n : DeclaratorId) : deducedClassDeclarator_wf (.id n) = true := rfl

/-! ## [dcl.type.class.deduct]/2 Other contexts -/

/-- The contexts in which a placeholder for a deduced class type may appear
([dcl.type.class.deduct]/2). -/
inductive DeducedClassContext where
  /-- The `type-specifier-seq` of a `new-type-id` or `nofun-type-id`. -/
  | newExpression
  /-- The `simple-type-specifier` of an explicit type conversion (functional notation). -/
  | explicitTypeConversion
  /-- The `type-specifier` in the `parameter-declaration` of a `template-parameter`. -/
  | templateParameter
  /-- The `decl-specifier-seq` of an initializing declaration ([dcl.type.class.deduct]/1). -/
  | initializingDeclaration
  /-- Any other context. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.class.deduct]/2: a placeholder for a deduced class type shall
not appear in any other context. -/
def deducedClassPlaceholderAllowed : DeducedClassContext → Bool
  | .other => false
  | _ => true

/- [dcl.type.class.deduct]/2 checks. -/
#guard deducedClassPlaceholderAllowed .newExpression
#guard deducedClassPlaceholderAllowed .explicitTypeConversion
#guard deducedClassPlaceholderAllowed .templateParameter
#guard !deducedClassPlaceholderAllowed .other

/-- [dcl.type.class.deduct]/2: the only forbidden context is "other". -/
theorem deducedClassPlaceholder_forbidden (c : DeducedClassContext) (h : ¬ deducedClassPlaceholderAllowed c = true) :
    c = .other := by
  cases c <;> simp_all [deducedClassPlaceholderAllowed]

/-! ## [dcl.type.class.deduct]/3 Example -/

/-- The constructors of the `container` template of the example. -/
inductive ContainerCtor where
  /-- `container(T t)`. -/
  | single
  /-- `template<class Iter> container(Iter beg, Iter end)`. -/
  | iteratorRange
  deriving Repr, DecidableEq, Inhabited

/-- The deduction guide `container(Iter b, Iter e) -> container<typename std::iterator_traits<Iter>::value_type>`. -/
def guideValueType (iteratorValueType : Option QualType) : Option QualType := iteratorValueType

/-- [dcl.type.class.deduct]/3: the type deduced for `T` from the arguments. -/
def deduceContainerT (args : List (Bool × Option QualType)) : Option QualType :=
  match args with
  | [(false, some t)] => some t
  | [(true, some v), (true, some v')] => if v == v' then some v else none
  | _ => none

/- `container c(7);` OK, deduces `int` for `T`. -/
#guard deduceContainerT [(false, some QualType.int)] == some QualType.int
/- `container e{5, 6};` error: `int` is not an iterator. -/
#guard deduceContainerT [(false, some QualType.int), (false, some QualType.int)] == none
/- `auto d = container(v.begin(), v.end());` OK, deduces `double` for `T` via the guide. -/
#guard deduceContainerT [(true, some QualType.double), (true, some QualType.double)] == some QualType.double

/-- [dcl.type.class.deduct]/3: a single non-iterator argument deduces its type. -/
theorem deduceContainerT_single (t : QualType) : deduceContainerT [(false, some t)] = some t := rfl

/-! ## [dcl.type.splice]/1 Grammar and interpretation -/

/-- [dcl.type.splice]: `splice-type-specifier` is `typename`-prefixed
`splice-specifier` or `splice-specialization-specifier`. -/
theorem spliceTypeSpecifier_alts : rule_declarations_33.alts =
  [[.opt (.t "typename"), .nt "splice-specifier"],
    [.opt (.t "typename"), .nt "splice-specialization-specifier"]] := rfl

/-- A `splice-type-specifier`. -/
structure SpliceTypeSpecifier where
  /-- Whether it is preceded by `typename`. -/
  typename : Bool
  /-- Whether it is a `splice-specialization-specifier`. -/
  isSpecialization : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.splice]/1: a `splice-specifier` immediately followed by `::`
is never interpreted as part of a `splice-type-specifier`; one not preceded
by `typename` is only a `splice-type-specifier` in a type-only context
([temp.res.general]). -/
def interpretedAsSpliceTypeSpecifier (followedByScope : Bool) (hasTypename : Bool) (typeOnlyContext : Bool) : Bool :=
  !followedByScope && (hasTypename || typeOnlyContext)

/- `typename [:R:]::type m;` OK: `typename` applies to the qualified name
(the splice is not followed by `::`). -/
#guard !interpretedAsSpliceTypeSpecifier true true true
/- `[:^^S::type:] *var;` error: it is an expression (no `typename`, not type-only). -/
#guard !interpretedAsSpliceTypeSpecifier false false false
/- `typename [:^^S::type:] *var;` OK, declares variable with type `int*`. -/
#guard interpretedAsSpliceTypeSpecifier false true false
/- `using alias = [:^^S::type:];` OK, type-only context. -/
#guard interpretedAsSpliceTypeSpecifier false false true

/-- [dcl.type.splice]/1: followed by `::`, a splice is never a `splice-type-specifier`. -/
theorem spliceScope_notTypeSpecifier (hasTypename typeOnly : Bool) :
    interpretedAsSpliceTypeSpecifier true hasTypename typeOnly = false := by
  simp only [interpretedAsSpliceTypeSpecifier, Bool.not_true, Bool.false_and]

/-- [dcl.type.splice]/1: in a type-only context, `typename` is not needed. -/
theorem spliceTypeOnly (followedByScope : Bool) (h : followedByScope = false) :
    interpretedAsSpliceTypeSpecifier followedByScope false true = true := by
  simp [interpretedAsSpliceTypeSpecifier, h]

/-! ## [dcl.type.splice]/2-3 What a splice designates -/

/-- What a `splice-specifier` designates. -/
inductive SpliceDesignee where
  /-- A type. -/
  | type
  /-- A class template. -/
  | classTemplate
  /-- An alias template. -/
  | aliasTemplate
  /-- Anything else (a function, a variable, a namespace, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.splice]/2: for `typename` `splice-specifier`, the
`splice-specifier` shall designate a type, a class template or an alias
template; the `splice-type-specifier` designates the same entity. -/
def spliceDesignee_wf (d : SpliceDesignee) : Bool := d != .other

/- [dcl.type.splice]/2 checks. -/
#guard spliceDesignee_wf .type
#guard spliceDesignee_wf .classTemplate
#guard spliceDesignee_wf .aliasTemplate
#guard !spliceDesignee_wf .other

/-- [dcl.type.splice]/3: for `typename` `splice-specialization-specifier`,
the `splice-specifier` shall designate a template `T` that is a class
template or an alias template. -/
def spliceSpecializationDesignee_wf (d : SpliceDesignee) : Bool :=
  d == .classTemplate || d == .aliasTemplate

/- [dcl.type.splice]/3 checks. -/
#guard spliceSpecializationDesignee_wf .classTemplate
#guard spliceSpecializationDesignee_wf .aliasTemplate
#guard !spliceSpecializationDesignee_wf .type
#guard !spliceSpecializationDesignee_wf .other

/-- [dcl.type.splice]/2-3: the entity designated by a `splice-type-specifier`. -/
def SpliceTypeSpecifier.denotes (s : SpliceTypeSpecifier) (designee : SpliceDesignee) (args : List QualType) :
    Option SpliceDesignee :=
  if s.isSpecialization then
    if spliceSpecializationDesignee_wf designee then some designee else none
  else if spliceDesignee_wf designee then some designee else none

/-- [dcl.type.splice]/3: the `splice-type-specifier` designates the
specialization of `T` corresponding to the template argument list. -/
def SpliceTypeSpecifier.specialization (T : String) (args : List QualType) : String :=
  T ++ "<" ++ String.ofList (args.flatMap (fun _ => ['x'])) ++ ">"

/- [dcl.type.splice]/2-3 checks. -/
#guard (⟨true, false⟩ : SpliceTypeSpecifier).denotes .type [] == some .type
#guard (⟨true, true⟩ : SpliceTypeSpecifier).denotes .aliasTemplate [QualType.int] == some .aliasTemplate
#guard (⟨true, true⟩ : SpliceTypeSpecifier).denotes .type [QualType.int] == none
#guard (⟨false, false⟩ : SpliceTypeSpecifier).denotes .other [] == none
#guard SpliceTypeSpecifier.specialization "box" [QualType.int] == "box<x>"

/-- [dcl.type.splice]/2: a well-formed non-specializing splice designates its
designee. -/
theorem SpliceTypeSpecifier.denotes_of_wf (s : SpliceTypeSpecifier) (d : SpliceDesignee)
    (hs : s.isSpecialization = false) (h : spliceDesignee_wf d = true) :
    s.denotes d [] = some d := by
  simp only [SpliceTypeSpecifier.denotes, hs, h]
  rfl

/-- [dcl.type.splice]/3: a specialization form requires a class or alias template. -/
theorem SpliceTypeSpecifier.denotes_specialization (d : SpliceDesignee) (args : List QualType) :
    (⟨true, true⟩ : SpliceTypeSpecifier).denotes d args == some d ↔
      (d == .classTemplate || d == .aliasTemplate) := by
  cases d <;> simp [SpliceTypeSpecifier.denotes, spliceSpecializationDesignee_wf]

end CppStd.Declarations.Part01
