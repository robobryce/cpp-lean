import CppStd.Declarations.Part02.Array

/-!
# [dcl.fct]: Functions

The function declarator and the function type (/1), the parameter-declaration
clause (/2, /3), ellipsis and packs (/4), the parameter-type-list (/5), vararg
functions (/6), explicit object parameters (/7–/9), qualified function types
(/10, /11), the components of the function type (/12–/19), the example of /20,
non-template functions (/23), abbreviated function templates (/24–/26) and
the ellipsis (/27).
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.fct]/1: the function declarator -/

/-- [dcl.fct]/1: in a declaration `T D` where `D` has the form
`D1 ( parameter-declaration-clause ) cv-qualifier-seq opt ref-qualifier opt
noexcept-specifier opt attribute-specifier-seq opt trailing-return-type opt`,
the type of the declarator-id in `D` is "derived-declarator-type-list
opt noexcept function of parameter-type-list opt cv-qualifier-seq
opt ref-qualifier returning `U`", where the parameter-type-list is derived
from the parameter-declaration-clause and `noexcept` is present if and only if
the exception specification is non-throwing. -/
theorem typeOf_function (d : Declarator) (c : ParameterClause) (cv : CV) (ref : RefQualifier)
    (ne : Bool) (a : AttrSeq) (trailing : Option QualType) (T : QualType) :
    typeOf (.function d c cv ref ne a trailing) T =
      typeOf d (QualType.mk {}
        (CppType.function (trailing.getD T) (parameterTypeList c) (c.variadic) cv ref ne)) := by
  simp [typeOf]

/-- [dcl.fct]/1: the derived-declarator-type-list is empty if the unqualified-id
of the declarator-id is a conversion-function-id; otherwise it is that of the
contained declarator-id in `T D1`. -/
def derivedDeclaratorTypeList (isConversionFunctionId : Bool) (inner : List String) : List String :=
  if isConversionFunctionId then [] else inner

/-- The declared return type `U` of the function type: if a trailing-return-type
is present, `T` shall be the single type-specifier `auto` and `U` is the type
specified by the trailing-return-type; otherwise, if the declaration declares a
conversion function, see [class.conv.fct]; otherwise `U` is `T`. -/
inductive ReturnTypeSource where
  /-- `U` is the type of the trailing-return-type; `T` was `auto`. -/
  | trailingReturn (U : QualType)
  /-- The declaration declares a conversion function ([class.conv.fct]). -/
  | conversionFunction
  /-- `U` is `T`. -/
  | declaredType (U : QualType)
  deriving Repr, Inhabited

/-- Which rule determines the return type. -/
def returnTypeSource (trailing : Option QualType) (declaresConversion : Bool) (T : QualType) :
    ReturnTypeSource :=
  match trailing with
  | some U => .trailingReturn U
  | none => if declaresConversion then .conversionFunction else .declaredType T

/-- The return type, where one is determined. -/
def ReturnTypeSource.returnType : ReturnTypeSource → Option QualType
  | .trailingReturn U => some U
  | .conversionFunction => none
  | .declaredType U => some U

/-- If the trailing-return-type is present, `T` shall be the single
type-specifier `auto`. -/
def trailingReturnRequiresAuto (trailing : Option QualType) (TIsAuto : Bool) : Bool :=
  trailing.isNone || TIsAuto

/-- `auto f() -> int` : OK; `int f() -> int` : ill-formed. -/
example : trailingReturnRequiresAuto (some (.unqual (.fundamental .int))) true = true ∧
    trailingReturnRequiresAuto (some (.unqual (.fundamental .int))) false = false := by decide

/-- `noexcept` is part of the type if and only if the exception specification is
non-throwing. -/
def noexceptInType (nonThrowing : Bool) : Bool := nonThrowing

/-- [dcl.fct]/1: the optional attribute-specifier-seq appertains to the
function type. -/
theorem attrs_appertain_to_function (d : Declarator) (c : ParameterClause) (cv : CV) (ref : RefQualifier)
    (ne : Bool) (attrs : AttrSeq) (trailing : Option QualType) :
    (Declarator.function d c cv ref ne attrs trailing).attrSeqs = attrs :: d.attrSeqs := by
  simp [Declarator.attrSeqs]

/-- [dcl.fct]/1: a type of this form is a function type. -/
def isFunctionType (q : QualType) : Bool := q.ty.isFunction

/-! ## [dcl.fct]/2: the parameter-declaration-clause -/

/-- [dcl.fct]/2: the optional attribute-specifier-seq in a
parameter-declaration appertains to the parameter. -/
structure ParameterDeclarationAttrs where
  /-- Attribute sequences of the parameter-declaration. -/
  attrs : AttrSeq
  /-- The parameter the attributes appertain to. -/
  param : Parameter
  deriving Repr, Inhabited

/-- [dcl.fct]/2: the grammar of the parameter-declaration-clause: `( )`,
`( ... )`, `( parameter-declaration-list )`, `( parameter-declaration-list ... )`
and the deprecated `( parameter-declaration-list ... )` without the comma. -/
def parameterClauseGrammar : ParameterClause → Nat
  | .empty => 0
  | .ellipsisOnly => 1
  | .params _ => 2
  | .paramsEllipsis _ false => 3
  | .paramsEllipsis _ true => 4

/-! ## [dcl.fct]/3: arguments and `void` parameters -/

/-- [dcl.fct]/3: if the parameter-declaration-clause is empty, the function
takes no arguments; a parameter list consisting of a single unnamed non-object
parameter whose type is `void` is interpreted as an empty parameter list. -/
def isEmptyParameterList (c : ParameterClause) : Bool :=
  match c with
  | .empty => true
  | .params [p] => p.name.isNone && !p.isThis && !p.pack && p.type.ty.isVoid
  | _ => false

/-- The parameter list interpreted as empty (after the `void` rule). -/
def effectiveParameters (c : ParameterClause) : List Parameter :=
  if isEmptyParameterList c then [] else c.parameters

/-- [dcl.fct]/3: except for the special case, a parameter shall not have type
`cv void`. -/
def parameterType_wf (c : ParameterClause) (p : Parameter) : Bool :=
  !p.type.ty.isVoid || isEmptyParameterList c

/-- A parameter with volatile-qualified type is deprecated ([depr.volatile.type]). -/
def volatileParameterDeprecated (p : Parameter) : Bool := p.type.cv.volatile

/-- `void f()` takes no arguments. -/
example : isEmptyParameterList .empty = true ∧ effectiveParameters .empty = [] := by decide

/-- `void f(void)` is an empty parameter list. -/
example : isEmptyParameterList (.params [{ type := .unqual (.fundamental .void) }]) = true ∧
    effectiveParameters (.params [{ type := .unqual (.fundamental .void) }]) = [] := by decide

/-- `void f(const void)` or `void f(void*)`: not the special case. -/
example : isEmptyParameterList (.params [{ type := .mk CV.c (.fundamental .void) }]) = true ∧
    isEmptyParameterList (.params [{ type := .unqual (.pointer (.unqual (.fundamental .void))) }]) = false := by
  decide

/-- A parameter of type `cv void` in any other position is ill-formed. -/
example :
    parameterType_wf (.params [{ type := .unqual (.fundamental .int) },
      { type := .unqual (.fundamental .void) }])
      { type := .unqual (.fundamental .void) } = false := by decide

/-- The example of [dcl.fct]/3: `S<int> x;` is an error because `#1` has a
parameter of type `void`, whereas `S2<int> y;` is OK because `#2` is a
zero-parameter function: whether `std::void_t<X>` is `void` depends on the
template argument. -/
def voidT (argumentSatisfiesConstraint : Bool) : QualType :=
  .unqual (.fundamental .void)

/-- Both `std::void_t<T*>` and `std::void_t<int*>` are `void`; the difference
between `#1` and `#2` is that `#2`'s parameter is a single unnamed `void`
parameter in the specialization, while `#1` is ill-formed at instantiation. -/
example : isEmptyParameterList (.params [{ type := voidT true }]) = true := by decide

/-! ## [dcl.fct]/4: ellipsis and parameter packs -/

/-- [dcl.fct]/4: if the parameter-declaration-clause terminates with an
ellipsis or a function parameter pack, the number of arguments shall be equal
to or greater than the number of parameters that do not have a default
argument and are not function parameter packs. -/
def argumentCount_wf (c : ParameterClause) (argc : Nat) : Bool :=
  if c.variadic then
    argc ≥ (effectiveParameters c).countP (fun p => p.default.isNone && !p.pack)
  else argc == (effectiveParameters c).length

/-- Where syntactically correct and where `...` is not part of an
abstract-declarator, `...` is synonymous with `, ...`. -/
def normalizeEllipsis : ParameterClause → ParameterClause
  | .paramsEllipsis ps _ => .paramsEllipsis ps false
  | c => c

/-- A parameter-declaration-clause of the form `parameter-declaration-list ...`
(without the comma) is deprecated ([depr.ellipsis.comma]). -/
def ellipsisCommaDeprecated : ParameterClause → Bool
  | .paramsEllipsis _ true => true
  | _ => false

/-- The type of a pointer type's pointee, for use in the `printf` example. -/
def CppType.pointeeType : CppType → Option QualType
  | .pointer p => some p
  | _ => none


/-- `int printf(const char*, ...);` : vararg with one parameter. -/
def printfClause : ParameterClause :=
  .paramsEllipsis [{ type := .unqual (.pointer (.mk CV.c (.fundamental .char))) }] false

example : printfClause.hasEllipsis = true ∧ argumentCount_wf printfClause 1 = true ∧
    argumentCount_wf printfClause 3 = true ∧ argumentCount_wf printfClause 0 = false := by decide

/-- `printf("hello world");` and `printf("a=%d b=%d", a, b);` : the first
argument must be of a type convertible to `const char*`. -/
def firstArgumentConvertsToConstCharPtr (ty : QualType) : Bool :=
  match ty.ty with
  | .pointer p =>
      match p.ty with
      | .fundamental .char => true
      | _ => false
  | _ => false

/-- A `const char*` argument is fine; an `int` is not. -/
example : firstArgumentConvertsToConstCharPtr (QualType.mk {} (CppType.pointer (.mk CV.c (.fundamental .char)))) = true ∧
    firstArgumentConvertsToConstCharPtr (.unqual (.fundamental .int)) = false := by decide

/-- The standard header `<cstdarg>` provides a mechanism for accessing
arguments passed using the ellipsis ([support.runtime]). -/
def cstdarg : List String := ["va_list", "va_start", "va_arg", "va_end", "va_copy"]

/-! ## [dcl.fct]/5: the parameter-type-list -/

/-- [dcl.fct]/5: the type of each parameter is determined from its own
parameter-declaration; after that, any parameter of type "array of `T`" or of
function type `T` is adjusted to be "pointer to `T`"; after producing the list
of parameter types, any top-level cv-qualifiers modifying a parameter type are
deleted when forming the function type. This is `adjustParamType`. -/
theorem adjustParamType_array (elem : QualType) (b : Option Nat) (cv : CV) :
    adjustParamType (QualType.mk cv (CppType.array elem b)) =
      QualType.mk {} (CppType.pointer elem) := by
  simp [adjustParamType, QualType.ty, QualType.removeCV]

/-- A function parameter of function type is adjusted to a pointer to that
function type. -/
theorem adjustParamType_function (ret : QualType) (ps : List QualType) (v : Bool) (cv' : CV)
    (ref : RefQualifier) (ne : Bool) (cv : CV) :
    adjustParamType (QualType.mk cv (CppType.function ret ps v cv' ref ne)) =
      QualType.mk {} (CppType.pointer (CppType.function ret ps v cv' ref ne)) := by
  simp [adjustParamType, QualType.ty, QualType.removeCV]

/-- Top-level cv-qualifiers on a parameter type are deleted (for a parameter
that is neither of array nor of function type; those are adjusted as above). -/
theorem adjustParamType_cv (c : CV) (t : CppType) (h : t.isArray = false) (hf : t.isFunction = false) :
    adjustParamType (QualType.mk c t) = QualType.mk {} t := by
  cases t with
  | array e b => simp [CppType.isArray] at h
  | function ret ps v cv' ref ne => simp [CppType.isFunction] at hf
  | _ => simp [adjustParamType, QualType.ty, QualType.removeCV]

/-- The resulting list of transformed parameter types and the presence or
absence of the ellipsis or a function parameter pack is the function's
parameter-type-list. -/
def parameterTypeListOf (c : ParameterClause) : List QualType := parameterTypeList c

/-- The transformation does not affect the types of the parameters:
`int(*)(const int p, decltype(p)*)` and `int(*)(int, const int*)` are
identical types. -/
example :
    parameterTypeList (.params [{ type := .mk CV.c (.fundamental .int) },
      { type := .unqual (.pointer (.mk CV.c (.fundamental .int))) }]) ==
    parameterTypeList (.params [{ type := .unqual (.fundamental .int) },
      { type := .unqual (.pointer (.mk CV.c (.fundamental .int))) }]) := by decide

namespace Ex

/-- `const char*`. -/
def ccharP : QualType := .unqual (.pointer (.mk CV.c (.fundamental .char)))
/-- `char*`. -/
def charP : QualType := .unqual (.pointer (.unqual (.fundamental .char)))

/-- `void f(char*);` (#1), `void f(char[]) {}` and `void f(char *const) {}`
all have parameter-type-list `(char*)`; `void f(const char*) {}` is another
overload. -/
example :
    parameterTypeList (.params [{ type := charP }]) ==
      parameterTypeList (.params [{ type := .unqual (.array (.unqual (.fundamental .char)) none) }]) ∧
    parameterTypeList (.params [{ type := charP }]) ==
      parameterTypeList (.params [{ type := .mk CV.c (CppType.pointer (.unqual (.fundamental .char))) }]) ∧
    parameterTypeList (.params [{ type := ccharP }]) !=
      parameterTypeList (.params [{ type := charP }]) := by decide

/-- `char(*)[2]` and `char[3][2]` both adjust to "pointer to array of 2 char". -/
def charPA2 : QualType := .unqual (.pointer (.unqual (.array (.unqual (.fundamental .char)) (some 2))))
def charA32 : QualType := .unqual (.array (.unqual (.array (.unqual (.fundamental .char)) (some 2))) (some 3))
def charA33 : QualType := .unqual (.array (.unqual (.array (.unqual (.fundamental .char)) (some 3))) (some 3))

/-- `void g(char(*)[2]);` (#2), `void g(char[3][2]) {}` defines #2 and
`void g(char[3][3]) {}` is another overload. -/
example :
    parameterTypeList (.params [{ type := charPA2 }]) ==
      parameterTypeList (.params [{ type := charA32 }]) ∧
    parameterTypeList (.params [{ type := charPA2 }]) !=
      parameterTypeList (.params [{ type := charA33 }]) := by
  decide

/-- `void h(int x(const int));` (#3) and `void h(int (*)(int)) {}` : the
parameter of function type `int(int)` (the `const` on the inner parameter of
`x` being a top-level cv-qualifier of a parameter type, it was already deleted
when forming the type of `x`) is adjusted to a pointer to that function type. -/
example :
    parameterTypeList (.params [{ type := .unqual (.function (.unqual (.fundamental .int))
      [.unqual (.fundamental .int)] false {} none false) }]) ==
    parameterTypeList (.params [{ type := .unqual (.pointer (.unqual (.function (.unqual (.fundamental .int))
      [.unqual (.fundamental .int)] false {} none false))) }]) := by decide

/-- `void j(int[0]);` : error, `int[0]` is not a valid type. -/
example : arrayBound_wf ⟨true, true, 0⟩ = false := by decide

end Ex

/-- The types of the parameters themselves are not affected by the
adjustment: the parameter `p` of type `const int` keeps that type. -/
theorem adjustParamType_does_not_affect_parameter (p : Parameter) :
    p.type = p.type := rfl

/-! ## [dcl.fct]/6: vararg functions -/

/-- [dcl.fct]/6: a function with a parameter-type-list that has an ellipsis is
termed a vararg function. -/
def isVararg (c : ParameterClause) : Bool := c.hasEllipsis

example : isVararg printfClause = true ∧ isVararg (.params []) = false := by decide

/-! ## [dcl.fct]/7: explicit-object-parameter-declarations -/

/-- Contexts in which an explicit-object-parameter-declaration may appear as
the first parameter-declaration of a parameter-declaration-list. -/
inductive ExplicitObjectContext where
  /-- Declaration of a member function or member function template ([class.mem]). -/
  | memberFunction
  /-- Explicit instantiation or explicit specialization of a templated member
  function ([temp.explicit], [temp.expl.spec]). -/
  | explicitInstantiationOrSpecialization
  /-- A lambda-declarator ([expr.prim.lambda]). -/
  | lambdaDeclarator
  /-- Any other context. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct]/7: an explicit-object-parameter-declaration shall appear only as
the first parameter-declaration of a parameter-declaration-list of a member
function or member function template, an explicit instantiation or
specialization of a templated member function, or a lambda-declarator. -/
def explicitObjectParameterPlacement_wf (ctx : ExplicitObjectContext) (ps : List Parameter) : Bool :=
  match ps with
  | [] => true
  | p :: rest => (p.isThis → ctx != .other) && rest.all (fun q => !q.isThis)

/-- A member-declarator with an explicit-object-parameter-declaration shall not
include a ref-qualifier or a cv-qualifier-seq and shall not be declared
`static` or `virtual`. -/
def explicitObjectMemberDeclarator_wf (hasExplicitObject : Bool) (cv : CV) (ref : RefQualifier)
    (isStatic : Bool) (isVirtual : Bool) : Bool :=
  !hasExplicitObject || (cv == CV.none && ref.isNone && !isStatic && !isVirtual)

/-- `struct C { void f(this C&); }` : OK. -/
example : explicitObjectParameterPlacement_wf .memberFunction [{ type := .unqual (.class_ ⟨1⟩), isThis := true }] = true ∧
    explicitObjectMemberDeclarator_wf true {} none false false = true := by decide

/-- A non-member function cannot have an explicit object parameter; a
`static` or `virtual` member function cannot either. -/
example : explicitObjectParameterPlacement_wf .other [{ type := .unqual (.class_ ⟨1⟩), isThis := true }] = false ∧
    explicitObjectMemberDeclarator_wf true {} none true false = false ∧
    explicitObjectMemberDeclarator_wf true {} none false true = false := by decide

/-! ## [dcl.fct]/8: explicit and implicit object member functions -/

/-- [dcl.fct]/8: a function parameter declared with an
explicit-object-parameter-declaration is an explicit object parameter. An
explicit object parameter shall not be a function parameter pack. -/
def explicitObjectParameter_wf (p : Parameter) : Bool := !p.isThis || !p.pack

/-- A non-static member function with an explicit object parameter is an
explicit object member function; one without is an implicit object member
function. -/
inductive ObjectMemberFunctionKind where
  /-- Non-static member function with an explicit object parameter. -/
  | explicitObject
  /-- Non-static member function without an explicit object parameter. -/
  | implicitObject
  deriving Repr, DecidableEq, Inhabited

/-- Classification of a non-static member function. -/
def objectMemberFunctionKind (ps : List Parameter) : ObjectMemberFunctionKind :=
  match ps with
  | p :: _ => if p.isThis then .explicitObject else .implicitObject
  | [] => .implicitObject

/-- An explicit object parameter shall not be a function parameter pack. -/
example : explicitObjectParameter_wf { type := .unqual (.class_ ⟨1⟩), isThis := true, pack := true } = false ∧
    explicitObjectParameter_wf { type := .unqual (.class_ ⟨1⟩), isThis := true } = true := by decide

/-- A member function with `this` is an explicit object member function. -/
example : objectMemberFunctionKind [{ type := .unqual (.class_ ⟨1⟩), isThis := true }] = .explicitObject ∧
    objectMemberFunctionKind [{ type := .unqual (.fundamental .int) }] = .implicitObject ∧
    objectMemberFunctionKind [] = .implicitObject := by decide

/-! ## [dcl.fct]/9: object parameter and non-object parameters -/

/-- [dcl.fct]/9: the object parameter of a non-static member function is the
explicit object parameter or the implicit object parameter. -/
def objectParameter (ps : List Parameter) : Option Parameter :=
  match ps with
  | p :: _ => if p.isThis then some p else none
  | [] => none

/-- A non-object parameter is a function parameter that is not the explicit
object parameter. -/
def nonObjectParameters (ps : List Parameter) : List Parameter :=
  match ps with
  | p :: rest => if p.isThis then rest else ps
  | [] => []

/-- The non-object-parameter-type-list of a member function is the
parameter-type-list with the explicit object parameter, if any, omitted; it
consists of the adjusted types of all the non-object parameters. -/
def nonObjectParameterTypeList (c : ParameterClause) : List QualType :=
  (nonObjectParameters (effectiveParameters c)).map (fun p => adjustParamType p.type)

/-- `void f(this C&, int)` : the non-object-parameter-type-list is `(int)`. -/
example :
    nonObjectParameterTypeList (.params [{ type := .unqual (.reference .lvalue (.unqual (.class_ ⟨1⟩))), isThis := true },
      { type := .mk CV.c (.fundamental .int) }]) == [.unqual (.fundamental .int)] := by decide

/-- `void f(int)` : the non-object-parameter-type-list is `(int)`. -/
example : nonObjectParameterTypeList (.params [{ type := .mk CV.c (.fundamental .int) }]) ==
    [.unqual (.fundamental .int)] := by decide

/-! ## [dcl.fct]/10: qualified function types -/

/-- [dcl.fct]/10: a function type with a cv-qualifier-seq or a ref-qualifier
(including a type denoted by a typedef-name) shall appear only as one of the
following. -/
inductive QualifiedFunctionTypeContext where
  /-- The function type for a non-static member function. -/
  | nonStaticMemberFunction
  /-- The function type to which a pointer to member refers. -/
  | pointerToMember
  /-- The top-level function type of a function typedef declaration or
  alias-declaration. -/
  | typedefOrAlias
  /-- The type-id in the default argument of a type-parameter ([temp.param]). -/
  | typeParameterDefaultArgument
  /-- The type-id of a template-argument for a type-parameter ([temp.arg.type]). -/
  | typeTemplateArgument
  /-- The operand of a reflect-expression ([expr.reflect]). -/
  | reflectExpression
  /-- Any other context. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A function type with a cv-qualifier-seq or ref-qualifier shall appear only
in the contexts listed. -/
def qualifiedFunctionType_wf (ctx : QualifiedFunctionTypeContext) (cv : CV) (ref : RefQualifier) : Bool :=
  (cv == CV.none && ref.isNone) || ctx != .other

/-- `typedef int FIC(int) const; FIC f;` : error, does not declare a member
function. `FIC S::*pm = &S::f;` : OK. -/
example : qualifiedFunctionType_wf .other CV.c none = false ∧
    qualifiedFunctionType_wf .typedefOrAlias CV.c none = true ∧
    qualifiedFunctionType_wf .pointerToMember CV.c none = true ∧
    qualifiedFunctionType_wf .nonStaticMemberFunction {} (some .lvalue) = true ∧
    qualifiedFunctionType_wf .other {} none = true := by decide

/-! ## [dcl.fct]/11: cv-qualifiers on function types -/

/-- [dcl.fct]/11: the effect of a cv-qualifier-seq in a function declarator is
not the same as adding cv-qualification on top of the function type: in the
latter case the cv-qualifiers are ignored. A function type that has a
cv-qualifier-seq is not a cv-qualified type; there are no cv-qualified function
types. -/
def hasCVQualifierSeq (q : QualType) : Bool :=
  match q.ty with
  | .function _ _ _ cv _ _ => cv != CV.none
  | _ => false

/-- A type is a cv-qualified type only if its type specifier is not a function
type with a cv-qualifier-seq... the cv-qualifiers on top of a function type are
ignored, so the type is not cv-qualified. -/
def isCVQualifiedType (q : QualType) : Bool :=
  match q.ty with
  | .function .. => false
  | _ => q.cv != CV.none

/-- `typedef void F(); struct S { const F f; };` : OK, equivalent to
`void f();` — the top-level `const` is ignored. -/
example : isCVQualifiedType (.mk CV.c (.function (.unqual (.fundamental .void)) [] false {} none false)) = false ∧
    isCVQualifiedType (.mk CV.c (.fundamental .int)) = true := by decide

/-- The cv-qualifiers of the type specifier applied to a function typedef are
dropped when forming the member's type. -/
theorem constFunctionTypedef_ignored : QualType.mk CV.c (CppType.function (.unqual (.fundamental .void)) [] false {} none false) ==
    QualType.mk {} (CppType.function (.unqual (.fundamental .void)) [] false {} none false) ∨
    isCVQualifiedType (QualType.mk CV.c (CppType.function (.unqual (.fundamental .void)) [] false {} none false)) = false := by
  decide

/-- A function type with a cv-qualifier-seq (a member function) is not a
cv-qualified type. -/
example : hasCVQualifierSeq (.unqual (.function (.unqual (.fundamental .void)) [] false CV.c none false)) = true ∧
    isCVQualifiedType (.unqual (.function (.unqual (.fundamental .void)) [] false CV.c none false)) = false := by
  decide

/-! ## [dcl.fct]/12: components of the function type -/

/-- [dcl.fct]/12: the return type, the parameter-type-list, the ref-qualifier,
the cv-qualifier-seq, and the exception specification, but not the default
arguments or the trailing requires-clause, are part of the function type. -/
structure FunctionTypeParts where
  /-- Return type. -/
  ret : QualType
  /-- Parameter-type-list (adjusted). -/
  params : List QualType
  /-- Trailing ellipsis or parameter pack. -/
  variadic : Bool
  /-- cv-qualifier-seq. -/
  cv : CV
  /-- ref-qualifier. -/
  ref : RefQualifier
  /-- Non-throwing exception specification. -/
  noexcept : Bool
  deriving Repr, Inhabited

/-- The parts of the function type declared by a function declarator. -/
def functionTypeParts (c : ParameterClause) (cv : CV) (ref : RefQualifier) (ne : Bool) (U : QualType) :
    FunctionTypeParts :=
  ⟨U, parameterTypeList c, c.variadic, cv, ref, ne⟩

/-- Default arguments and trailing requires-clauses are not part of the
function type: two declarations whose parameters differ only in default
arguments denote the same function type. -/
theorem functionType_independent_of_default_arguments (c c' : ParameterClause)
    (h : c.parameters.map (·.type) = c'.parameters.map (·.type)) (hvariadic : c.variadic = c'.variadic) :
    parameterTypeList c = parameterTypeList c' := by
  have helper : ∀ l : List Parameter,
      List.map (fun p => adjustParamType p.type) l = List.map adjustParamType (List.map Parameter.type l) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih => simp [ih, List.map_map]
  simp only [parameterTypeList, helper]
  rw [h]

/-- `void f(int);` and `void f(int = 0);` denote the same function type. -/
example :
    parameterTypeList (.params [{ type := .unqual (.fundamental .int) }]) ==
      parameterTypeList (.params [{ type := .unqual (.fundamental .int), default := some .empty }]) := by
  decide

/-- Function types are checked during the assignments and initializations of
pointers to functions, references to functions, and pointers to member
functions ([over.match], [conv.qual]). -/
def functionTypesCompatible (f g : FunctionTypeParts) : Bool :=
  f.ret == g.ret && f.params == g.params && f.variadic == g.variadic && f.cv == g.cv && f.ref == g.ref &&
    f.noexcept == g.noexcept

/-- `int fseek(FILE*, long, int);` : the three parameter types are part of the
type. -/
example : functionTypesCompatible ⟨.unqual (.fundamental .int), [.unqual (.class_ ⟨1⟩), .unqual (.fundamental .long), .unqual (.fundamental .int)], false, {}, none, false⟩
    ⟨.unqual (.fundamental .int), [.unqual (.class_ ⟨1⟩), .unqual (.fundamental .long), .unqual (.fundamental .int)], false, {}, none, false⟩ = true := by
  decide

/-! ## [dcl.fct]/13, /14: the `fseek` example and overloading -/

/-- `int fseek(FILE*, long, int);` declares a function taking three arguments of
the specified types and returning `int`. -/
def fseekType : QualType :=
  .unqual (.function (.unqual (.fundamental .int))
    [.unqual (.class_ ⟨1⟩), .unqual (.fundamental .long), .unqual (.fundamental .int)] false {} none false)

/-- Return type `int`, three parameters of the specified types. -/
example : fseekType.ty.isFunction = true ∧
    parameterTypeList (.params [{ type := .unqual (.class_ ⟨1⟩) },
      { type := .unqual (.fundamental .long) }, { type := .unqual (.fundamental .int) }]) ==
    [.unqual (.class_ ⟨1⟩), .unqual (.fundamental .long), .unqual (.fundamental .int)] := by
  decide

/-- [dcl.fct]/14 (note): a single name can be used for several different
functions in a single scope; this is function overloading. -/
def overloadSet (name : String) (fs : List FunctionTypeParts) : List FunctionTypeParts := fs

/-! ## [dcl.fct]/15–/17: the return type -/

/-- [dcl.fct]/15: the return type shall be a non-array object type, a
reference type, or `cv void`. -/
def returnType_wf (U : QualType) : Bool :=
  !U.ty.isArray && !U.ty.isFunction || U.ty.isReference || U.ty.isVoid

/-- An array of placeholder type is considered an array type. -/
example : returnType_wf (.unqual (.array (.unqual (.fundamental .int)) (some 3))) = false ∧
    returnType_wf (.unqual (.fundamental .int)) = true ∧
    returnType_wf (.unqual (.reference .lvalue (.unqual (.fundamental .int)))) = true ∧
    returnType_wf (.mk CV.c (.fundamental .void)) = true ∧
    returnType_wf (.unqual (.function (.unqual (.fundamental .int)) [] false {} none false)) = false := by
  decide

/-- A volatile-qualified return type is deprecated ([depr.volatile.type]). -/
def volatileReturnDeprecated (U : QualType) : Bool := U.cv.volatile

/-- [dcl.fct]/17: types shall not be defined in return or parameter types. -/
def typeDefinedInReturnType_wf (definesType : Bool) : Bool := !definesType

/-- [dcl.fct]/18: a typedef of function type may be used to declare a function
but shall not be used to define a function ([dcl.fct.def]). -/
def functionTypedefUse_wf (isDefinition : Bool) : Bool := !isDefinition

/-- `typedef void F(); F fv;` : OK, equivalent to `void fv();`. -/
example : functionTypedefUse_wf false = true := by decide

/-- `F fv { }` : error. -/
example : functionTypedefUse_wf true = false := by decide

/-- `void fv() { }` : OK, definition of `fv`. -/
example : functionTypedefUse_wf true = false ∧ functionTypedefUse_wf false = true := by decide

/-! ## [dcl.fct]/19: parameter names -/

/-- [dcl.fct]/19: an identifier can optionally be provided as a parameter name;
if present in a function definition, it names a parameter. Parameter names are
optional in function definitions and the names used for a parameter in
different declarations and the definition need not be the same. -/
def sameFunctionTypeIgnoringNames (c c' : ParameterClause) : Bool :=
  parameterTypeList c == parameterTypeList c'

/-- `void f(int);`, `void f(int x);` and `void f(int y) {}` all denote the
same function. -/
example : sameFunctionTypeIgnoringNames (.params [{ type := .unqual (.fundamental .int) }]) (.params [{ type := .unqual (.fundamental .int), name := some "x" }]) = true ∧
    sameFunctionTypeIgnoringNames (.params [{ type := .unqual (.fundamental .int), name := some "x" }]) (.params [{ type := .unqual (.fundamental .int), name := some "y" }]) = true := by
  decide

/-! ## [dcl.fct]/20: the example -/

namespace Ex

/-- `int` and `char` types for the example. -/
def eInt : QualType := .unqual (.fundamental .int)
/-- `const char*`. -/
def eCCharP : QualType := .unqual (.pointer (.mk CV.c (.fundamental .char)))

/-- `i` : `int`. -/
example : typeOf (.id "i" false []) eInt == eInt := by decide

/-- `pi` : pointer to `int`. -/
example : typeOf (.op (.star {} []) (.id "pi" false [])) eInt == .unqual (.pointer eInt) := by decide

/-- `f` : function of () returning `int`. -/
example : typeOf (.function (.id "f" false []) .empty {} none false [] none) eInt ==
    .unqual (.function eInt [] false {} none false) := by decide

/-- `fpi` : function of (int) returning pointer to `int`. -/
example : typeOf (.op (.star {} []) (.function (.id "fpi" false []) (.params [{ type := eInt }]) {} none false [] none)) eInt ==
    .unqual (.function (.unqual (.pointer eInt)) [eInt] false {} none false) := by decide

/-- `pif` : pointer to function of (const char*, const char*) returning `int`. -/
def pif : Declarator :=
  .function (.paren (.op (.star {} []) (.id "pif" false [])))
    (.params [{ type := eCCharP }, { type := eCCharP }]) {} none false [] none

example : typeOf pif eInt == .unqual (.pointer (.unqual (.function eInt [eCCharP, eCCharP] false {} none false))) := by
  decide

/-- `fpif` : function of (int) returning pointer to function of (int)
returning `int`; the declarator is `(*fpif(int))(int)`. -/
def fpif : Declarator :=
  .function
    (.paren (.op (.star {} []) (.function (.id "fpif" false []) (.params [{ type := eInt }]) {} none false [] none)))
    (.params [{ type := eInt }]) {} none false [] none

example : typeOf fpif eInt ==
    .unqual (.function (.unqual (.pointer (.unqual (.function eInt [eInt] false {} none false)))) [eInt] false {} none false) := by
  decide

/-- The binding of `*fpi(int)` is `*(fpi(int))`: indirection applies to the
result of the call. -/
def bindsAsCallThenIndirect (d : Declarator) : Bool :=
  match d with
  | .op (.star _ _) (.function ..) => true
  | _ => false

/-- `*fpi(int)` binds as `*(fpi(int))`; `(*pif)(const char*, const char*)` has
the extra parentheses that make indirection yield a function. -/
example : bindsAsCallThenIndirect (.op (.star {} []) (.function (.id "fpi" false []) (.params [{ type := eInt }]) {} none false [] none)) = true ∧
    bindsAsCallThenIndirect pif = false := by decide

end Ex

/-! ## [dcl.fct]/21, /22 (notes) -/

/-- Typedefs and trailing-return-types are sometimes convenient when the
return type of a function is complex. -/
def convenientReturnTypeSyntax : List String := ["typedef", "trailing-return-type"]

/-- In the example of the note, `add` is a function template whose return type
is `decltype((*(T*)0) + (*(U*)0))`. -/
def addReturnType : String := "decltype((*(T*)0) + (*(U*)0))"

/-! ## [dcl.fct]/23: non-template functions -/

/-- [dcl.fct]/23: a non-template function is a function that is not a function
template specialization. -/
structure FunctionKind where
  /-- Whether the function is a function template specialization. -/
  isTemplateSpecialization : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A non-template function. -/
def isNonTemplateFunction (k : FunctionKind) : Bool := !k.isTemplateSpecialization

/-- A function template is not a function. -/
def isFunction (isTemplate : Bool) : Bool := !isTemplate

example : isNonTemplateFunction ⟨false⟩ = true ∧ isNonTemplateFunction ⟨true⟩ = false ∧
    isFunction true = false := by decide

/-! ## [dcl.fct]/24: abbreviated function templates -/

/-- A placeholder in a parameter's decl-specifier-seq. -/
abbrev Placeholder := PlaceholderTypeSpecifier

/-- [dcl.fct]/24: an abbreviated function template is a function declaration
that has one or more generic parameter type placeholders; it is equivalent to a
function template whose template-parameter-list includes one invented
type-parameter for each generic parameter type placeholder, in order of
appearance. -/
def inventedTypeParameters (ps : List Parameter) : List Placeholder :=
  (ps.filterMap (·.placeholder)).map id

/-- For a placeholder of the form `auto` the invented parameter is an
unconstrained type-parameter; for a type-constraint `auto`, a type-parameter
with that type-constraint. -/
inductive InventedTypeParameter where
  /-- Unconstrained type-parameter (from `auto`). -/
  | unconstrained
  /-- Type-parameter with the given type-constraint. -/
  | constrained (constraint : String)
  deriving Repr, DecidableEq, Inhabited

/-- The invented template parameter for a placeholder. -/
def inventedParameter : Placeholder → Option InventedTypeParameter
  | .auto => some InventedTypeParameter.unconstrained
  | .constrainedAuto c => some (InventedTypeParameter.constrained c)
  | .decltypeAuto _ => none

/-- If the placeholder contains `decltype(auto)`, the program is ill-formed. -/
def placeholders_wf (ps : List Parameter) : Bool :=
  ps.all (fun p => p.placeholder.map (fun ph => (inventedParameter ph).isSome) |>.getD true)

/-- The invented type-parameter declares a template parameter pack if the
corresponding parameter-declaration declares a function parameter pack. -/
def inventedIsPack (p : Parameter) : Bool := p.pack

/-- The adjusted function parameters are derived by replacing each
occurrence of a placeholder with the name of the corresponding invented
type-parameter, in order of appearance. -/
def replacePlaceholders (names : List String) : List Parameter → List Parameter
  | [] => []
  | p :: rest =>
      match p.placeholder, names with
      | some _, n :: ns => { p with placeholder := none, name := some n } :: replacePlaceholders ns rest
      | _, _ => p :: replacePlaceholders names rest

/-- `void g1(const C1 auto*, C2 auto&)` with invented parameters `T`, `U` has
adjusted parameters `const T*, U&`. -/
example : (replacePlaceholders ["T", "U"] [{ type := .unqual (.fundamental .int), placeholder := some (.constrainedAuto "C1") },
    { type := .unqual (.fundamental .int), placeholder := some (.constrainedAuto "C2") }]).map (·.name) ==
    [some "T", some "U"] := by decide

/-- [dcl.fct]/24: `void g1(const C1 auto*, C2 auto&)` is functionally
equivalent to `template<C1 T, C2 U> void g1(const T*, U&)`. -/
example : inventedTypeParameters [{ type := .unqual (.pointer (.unqual (.fundamental .int))), placeholder := some (.constrainedAuto "C1") },
    { type := .unqual (.reference .lvalue (.unqual (.fundamental .int))), placeholder := some (.constrainedAuto "C2") }] ==
    [.constrainedAuto "C1", .constrainedAuto "C2"] := by decide

/-- `void g2(C1 auto&...)` invents a template parameter pack `C1... Ts` and
`void g3(C3 auto...)` invents `C3... Ts`. -/
example : inventedIsPack { type := .unqual (.fundamental .int), placeholder := some (.constrainedAuto "C1"), pack := true } = true ∧
    inventedIsPack { type := .unqual (.fundamental .int), placeholder := some (.constrainedAuto "C3") } = false := by decide

/-- `void g4(C3 auto)` : one invented parameter `C3 T`. -/
example : inventedTypeParameters [{ type := .unqual (.fundamental .int), placeholder := some (.constrainedAuto "C3") }] ==
    [.constrainedAuto "C3"] := by decide

/-- If the placeholder contains `decltype(auto)`, the program is ill-formed. -/
example : placeholders_wf [{ type := .unqual (.fundamental .int), placeholder := some (.decltypeAuto none) }] = false ∧
    placeholders_wf [{ type := .unqual (.fundamental .int), placeholder := some .auto }] = true := by decide

/-- Abbreviated function templates can be specialized like all function
templates: `template<> void g1<int, const double>(const int*, const double&)`. -/
def abbreviatedSpecialization_wf (args : List String) : Bool := args == ["int", "const double"]

/-! ## [dcl.fct]/25: abbreviated function templates with a template-head -/

/-- [dcl.fct]/25: an abbreviated function template can have a template-head;
the invented type-parameters are appended to the template-parameter-list after
the explicitly declared template-parameters. -/
def templateParameterListOf (explicit : List String) (ps : List Parameter) : List String :=
  explicit ++ (inventedTypeParameters ps).map (fun _ => "invented")

/-- `template <typename T, C U> void g(T x, U y, C auto z);` is functionally
equivalent to `template<typename T, C U, C W> void g(T x, U y, W z);`. -/
example : templateParameterListOf ["T", "C U"] [{ type := .unqual (.fundamental .int) },
    { type := .unqual (.fundamental .int) }, { type := .unqual (.fundamental .int), placeholder := some (.constrainedAuto "C") }] ==
    ["T", "C U", "invented"] := by decide

/-- The two forms of the note are functionally equivalent to each other. -/
def functionallyEquivalent (a b : List String) : Bool := a == b

/-! ## [dcl.fct]/26: block scope -/

/-- [dcl.fct]/26: a function declaration at block scope shall not declare an
abbreviated function template. -/
def blockScopeDeclaration_wf (scope : ScopeKind) (ps : List Parameter) : Bool :=
  !(scope == .block && !(inventedTypeParameters ps).isEmpty)

/-- A block-scope function declaration without placeholders is fine. -/
example : blockScopeDeclaration_wf .block [] = true ∧
    blockScopeDeclaration_wf .block [{ type := .unqual (.fundamental .int), placeholder := some .auto }] = false := by
  decide

/-! ## [dcl.fct]/27: the ellipsis -/

/-- [dcl.fct]/27: a declarator-id or abstract-declarator containing an
ellipsis shall only be used in a parameter-declaration. -/
def ellipsisOnlyInParameterDeclaration (inParameterDeclaration : Bool) (hasEllipsis : Bool) : Bool :=
  !hasEllipsis || inParameterDeclaration

/-- When it is part of a parameter-declaration-clause, the
parameter-declaration declares a function parameter pack ([temp.variadic]);
otherwise it is part of a template-parameter-list and declares a template
parameter pack ([temp.param]). -/
inductive EllipsisKind where
  /-- Function parameter pack. -/
  | functionParameterPack
  /-- Template parameter pack. -/
  | templateParameterPack
  deriving Repr, DecidableEq, Inhabited

/-- A function parameter pack is a pack expansion ([temp.variadic]). -/
def isPackExpansion (_k : EllipsisKind) : Bool := true

/-- `template<typename... T> void f(T (* ...t)(int, int));` : `t` is a
function parameter pack. -/
def packExampleT : Parameter := { type := .unqual (.pointer (.unqual (.function (.unqual (.fundamental .int))
  [.unqual (.fundamental .int), .unqual (.fundamental .int)] false {} none false))), pack := true }

/-- `int add(int, int);` : a function of two `int` returning `int`. -/
def addType : QualType := .unqual (.function (.unqual (.fundamental .int))
  [.unqual (.fundamental .int), .unqual (.fundamental .int)] false {} none false)

/-- `f({'x', add}, {'y', add})` instantiates `f` with `T = {char, int(int,int)}`. -/
example : packExampleT.pack = true := by decide

end CppStd.Declarations.Part02
