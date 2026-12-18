import CppStd.Core

/-!
# Shared vocabulary of [over]: arguments, parameters, candidate functions, oracles

Everything overload resolution manipulates is modelled abstractly: an argument is
a type together with a value category, a candidate function is a function
declaration whose parameter list has been adjusted for the implicit object
parameter, and the facts owned by other subclauses (implicit conversion
sequences, constraint satisfaction, accessibility, name lookup) are supplied to
the resolution functions through explicit oracle structures.
-/

namespace CppStd.Overloading.Part01

/-! ## Structural equality of types -/

mutual
/-- Structural equality of possibly cv-qualified types. -/
def QualType.beq : QualType → QualType → Bool
  | .mk c₁ t₁, .mk c₂ t₂ => c₁ == c₂ && CppType.beq t₁ t₂

/-- Structural equality of types. -/
def CppType.beq : CppType → CppType → Bool
  | .fundamental a, .fundamental b => a == b
  | .pointer a, .pointer b => QualType.beq a b
  | .reference k₁ a, .reference k₂ b => k₁ == k₂ && QualType.beq a b
  | .array a n₁, .array b n₂ => n₁ == n₂ && QualType.beq a b
  | .function r₁ ps₁ v₁ cv₁ rf₁ n₁, .function r₂ ps₂ v₂ cv₂ rf₂ n₂ =>
      v₁ == v₂ && cv₁ == cv₂ && rf₁ == rf₂ && n₁ == n₂ && QualType.beq r₁ r₂ &&
      QualType.beqList ps₁ ps₂
  | .class_ a, .class_ b => a == b
  | .enum a, .enum b => a == b
  | .memberPointer c₁ m₁, .memberPointer c₂ m₂ => c₁ == c₂ && QualType.beq m₁ m₂
  | _, _ => false

/-- Pointwise structural equality of type lists. -/
def QualType.beqList : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => QualType.beq a b && QualType.beqList as bs
  | _, _ => false
end

instance : BEq QualType := ⟨QualType.beq⟩
instance : BEq CppType := ⟨CppType.beq⟩

/-- `void`. -/
def voidType : QualType := .mk {} (.fundamental .void)

mutual
/-- Name of a fundamental type. -/
def Fundamental.name : Fundamental → String
  | .void => "void" | .nullptrT => "std::nullptr_t" | .bool => "bool"
  | .char => "char" | .signedChar => "signed char" | .unsignedChar => "unsigned char"
  | .char8T => "char8_t" | .char16T => "char16_t" | .char32T => "char32_t"
  | .wcharT => "wchar_t" | .short => "short" | .unsignedShort => "unsigned short"
  | .int => "int" | .unsignedInt => "unsigned int" | .long => "long"
  | .unsignedLong => "unsigned long" | .longLong => "long long"
  | .unsignedLongLong => "unsigned long long"
  | .extSigned i => s!"extSigned {i}" | .extUnsigned i => s!"extUnsigned {i}"
  | .float => "float" | .double => "double" | .longDouble => "long double"
  | .extFloat i => s!"extFloat {i}" | .metaInfo => "std::meta::info"

/-- A readable spelling of a type, for displaying resolution results. -/
def CppType.show : CppType → String
  | .fundamental f => Fundamental.name f
  | .pointer p => QualType.show p ++ "*"
  | .reference .lvalue p => QualType.show p ++ "&"
  | .reference .rvalue p => QualType.show p ++ "&&"
  | .array e n => s!"{QualType.show e}[{n.getD 0}]"
  | .function r ps v _ _ _ =>
      s!"{QualType.show r}({String.intercalate ", " (ps.map QualType.show)}{if v then ", ..." else ""})"
  | .class_ c => s!"class[{c.id}]"
  | .enum c => s!"enum[{c.id}]"
  | .memberPointer c m => s!"{QualType.show m} class[{c.id}].*"

/-- A readable spelling of a possibly cv-qualified type. -/
def QualType.show : QualType → String
  | .mk cv t =>
      (if cv.const then "const " else "") ++ (if cv.volatile then "volatile " else "") ++ CppType.show t
end

instance : Repr QualType := ⟨fun q _ => QualType.show q⟩
instance : Repr CppType := ⟨fun t _ => CppType.show t⟩

/-- A type is a class or enumeration type ([basic.compound]). -/
def isClassOrEnum (q : QualType) : Bool := q.ty.isClass || q.ty.isEnum

/-- The class id of a class type. -/
def classId? (q : QualType) : Option EntityId :=
  match q.ty with
  | .class_ c => some c
  | _ => none

/-- `cv T` where `T` is a class type. -/
def classQual (cv : CV) (X : EntityId) : QualType := .mk cv (.class_ X)

/-- Lvalue reference to `cv T`. -/
def lvalueRefTo (q : QualType) : QualType := .unqual (.reference .lvalue q)

/-- Rvalue reference to `cv T`. -/
def rvalueRefTo (q : QualType) : QualType := .unqual (.reference .rvalue q)

/-- True if `q` is "reference to `cv T`" for the given `T`, returning the cv-qualification. -/
def referentCV? (q : QualType) : Option CV :=
  match q.ty with
  | .reference _ r => some r.cv
  | _ => none

/-! ## Arguments and parameters ([over.match.funcs.general]/2–6) -/

/-- An argument submitted to overload resolution: the type of the argument
expression and its value category. Implied object arguments are ordinary
arguments ([over.match.funcs.general]/5). -/
structure Argument where
  /-- Type of the argument expression. -/
  type : QualType
  /-- Value category of the argument expression. -/
  category : ValueCategory
  deriving Repr, Inhabited

/-- An lvalue argument of the given type. -/
def lval (t : QualType) : Argument := { type := t, category := .lvalue }

/-- A prvalue argument of the given type. -/
def prval (t : QualType) : Argument := { type := t, category := .prvalue }

/-- An xvalue argument of the given type. -/
def xval (t : QualType) : Argument := { type := t, category := .xvalue }

/-- Which implicit conversion sequences may be used to convert an argument to a
parameter. -/
inductive ConversionRestriction where
  /-- Any implicit conversion sequence. -/
  | all
  /-- No user-defined conversion may be applied: the implicit object parameter
  ([over.match.funcs.general]/5). -/
  | noUserDefined
  /-- Only standard conversion sequences are considered: the first parameter of
  the built-in assignment operators ([over.match.oper]/5). -/
  | standardOnly
  deriving Repr, DecidableEq, Inhabited

/-- A parameter of a candidate function as overload resolution sees it. -/
structure Param where
  /-- Type of the parameter. -/
  type : QualType := voidType
  /-- Which conversions may be used for this parameter. -/
  restriction : ConversionRestriction := .all
  /-- The implicit object parameter of a static member function when the
  argument list includes an implied object argument: it matches any object and
  no conversion sequence is determined for it ([over.match.funcs.general]/4). -/
  matchesAnyObject : Bool := false
  /-- This is the implicit object parameter of a function declared without a
  ref-qualifier ([over.match.funcs.general]/5): an rvalue argument can be
  bound to it as long as in all other respects it can be converted. -/
  unqualifiedObjectParam : Bool := false
  deriving Repr

/-- A parameter of an ordinary (non-implicit-object) parameter. -/
def Param.ofType (t : QualType) : Param := { type := t }

/-! ## Function declarations -/

/-- Host scope of a declaration, for the default-argument rule of
[over.match.viable]/2. -/
structure Scope where
  /-- Identity of the scope. -/
  id : Nat
  /-- Whether the scope is a block scope. -/
  isBlock : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A declaration of a function considered by an overload resolution, with the
indices (1-based, in the full parameter list) of the parameters for which it
specifies a default argument ([dcl.fct.default]). -/
structure Declaration where
  /-- Host scope of the declaration. -/
  scope : Scope
  /-- 1-based indices of parameters with a default argument in this declaration. -/
  defaults : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- How a function declaration relates to a class. -/
inductive FunctionKind where
  /-- A non-member function (or a surrogate call function). -/
  | nonMember
  /-- A static member function of the class. -/
  | staticMember (cls : EntityId)
  /-- An implicit object member function (non-static, not a constructor) of
  the class, i.e. a direct member. -/
  | implicitObjectMember (cls : EntityId)
  /-- A constructor of the class. -/
  | constructor (cls : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- A function declaration as used by overload resolution. Function template
specializations are modelled as functions ([over.match.funcs.general]/8
footnote). -/
structure Function where
  /-- Name (for operator functions, `operator@`). -/
  name : String := "f"
  kind : FunctionKind := .nonMember
  /-- The declared parameter-type-list. -/
  params : List QualType := []
  /-- Trailing ellipsis in the parameter list. -/
  variadic : Bool := false
  /-- cv-qualification on the member function declaration. -/
  cv : CV := {}
  /-- ref-qualifier. -/
  ref : RefQualifier := none
  /-- `explicit`-specifier present. -/
  explicit : Bool := false
  /-- Defined as deleted. -/
  deleted : Bool := false
  /-- A defaulted move special member function ([class.copy.ctor],
  [class.copy.assign]) defined as deleted. -/
  defaultedMoveDeleted : Bool := false
  /-- A constructor inherited from this class by a `using`-declaration
  ([class.inhctor.init]). -/
  inheritedFrom : Option EntityId := none
  /-- A conversion function; `returnType` is its conversion-type-id. -/
  isConversionFunction : Bool := false
  /-- The declaration is a function template, whose specializations are
  generated by template argument deduction. -/
  isTemplate : Bool := false
  /-- Return type. -/
  returnType : QualType := voidType
  /-- Declarations of the function considered, for default arguments. -/
  declarations : List Declaration := []
  deriving Repr

instance : Inhabited Function := ⟨{}⟩

/-- The class of which `f` is a member, if any. -/
def Function.memberOf? : Function → Option EntityId
  | { kind := .staticMember c, .. } => some c
  | { kind := .implicitObjectMember c, .. } => some c
  | { kind := .constructor c, .. } => some c
  | _ => none

/-- True if `f` is an implicit object member function that is not a
constructor ([over.match.funcs.general]/2). -/
def Function.isImplicitObjectMember : Function → Bool
  | { kind := .implicitObjectMember _, .. } => true
  | _ => false

def Function.isStaticMember : Function → Bool
  | { kind := .staticMember _, .. } => true
  | _ => false

theorem Function.isStaticMember_not_implicitObjectMember (f : Function) (h : f.isStaticMember) :
    f.isImplicitObjectMember = false := by
  cases f with
  | mk _ k => cases k <;> simp_all [Function.isStaticMember, Function.isImplicitObjectMember]

def Function.isConstructor : Function → Bool
  | { kind := .constructor _, .. } => true
  | _ => false

/-! ## Candidate functions -/

/-- Where a candidate function comes from. -/
inductive CandidateOrigin where
  /-- A (non-template) function or a function template specialization. -/
  | function
  /-- A built-in candidate for an operator ([over.built]); not a function. -/
  | builtIn
  /-- A surrogate call function ([over.call.object]/2). -/
  | surrogateCallFunction
  /-- A rewritten candidate: a synthesized candidate with the two parameters
  reversed ([over.match.oper]/3). -/
  | reversed
  deriving Repr, DecidableEq, Inhabited

/-- A candidate function: a function declaration whose parameter list is that
seen by overload resolution (with the implicit object parameter, if any,
first), together with the facts about it that other subclauses determine. -/
structure Candidate where
  /-- Identity of the candidate, distinct for distinct candidates of one
  resolution (a reversed candidate has a different identity from the original). -/
  id : Nat := 0
  /-- The underlying declaration; built-in candidates carry the operator's
  signature. -/
  fn : Function := {}
  /-- Parameters as seen by overload resolution. -/
  params : List Param := []
  variadic : Bool := false
  /-- Declarations considered, with default arguments ([over.match.viable]/2). -/
  declarations : List Declaration := []
  origin : CandidateOrigin := .function
  deriving Repr

instance : Inhabited Candidate := ⟨{}⟩

/-- Identity of a candidate: its origin and its declaration. -/
def Candidate.name (c : Candidate) : String :=
  match c.origin with
  | .function => c.fn.name
  | .builtIn => "built-in " ++ c.fn.name
  | .surrogateCallFunction => "call-function"
  | .reversed => "reversed " ++ c.fn.name

/-- A candidate that is a function (possibly a surrogate call function), as
opposed to a built-in candidate ([over.match.general]/4). -/
def Candidate.isFunction (c : Candidate) : Bool := c.origin != .builtIn

/-! ## Oracles for facts owned by other subclauses -/

/-- The facts about arguments, candidates and the context that overload
resolution needs but that are defined in other subclauses. `ICS` is the type of
implicit conversion sequences of [over.best.ics]. -/
structure Oracles (ICS : Type) where
  /-- The implicit conversion sequence converting an argument to a parameter,
  or `none` if there is none ([over.best.ics]). The operation of binding a
  reference is part of the sequence ([over.match.viable]/4). -/
  ics : Argument → Param → Option ICS
  /-- The sequence with which an argument "matches the ellipsis"
  ([over.ics.ellipsis]). -/
  ellipsis : ICS
  /-- Whether the associated constraints of the candidate ([temp.constr.decl])
  are satisfied ([temp.constr.constr]). -/
  satisfied : Candidate → Bool
  /-- Whether the candidate is accessible from the context in which overload
  resolution is performed ([class.access]). -/
  accessible : Candidate → Bool
  /-- `better o f g args`: `f` is a better function than `g` for the argument
  list ([over.match.best]). -/
  better : Candidate → Candidate → List Argument → Bool
  /-- Number of user-defined conversion sequences of [over.ics.user] that make
  up an implicit conversion sequence. -/
  userDefinedConversions : ICS → Nat

/-! ## Resolution contexts ([over.match.general]/2) -/

/-- The seven contexts in which overload resolution selects a function
([over.match.general]/2). -/
inductive ResolutionKind where
  /-- Invocation of a function named in the function call syntax ([over.call.func]). -/
  | callDesignated
  /-- Invocation of a function call operator or a conversion function on a
  class object named in the function call syntax ([over.call.object]). -/
  | callObject
  /-- Invocation of the operator referenced in an expression ([over.match.oper]). -/
  | operator
  /-- Invocation of a constructor for default- or direct-initialization
  ([over.match.ctor]). -/
  | constructorInitialization
  /-- Invocation of a user-defined conversion for copy-initialization
  ([over.match.copy]). -/
  | copyInitialization
  /-- Invocation of a conversion function for initialization of an object of
  non-class type from an expression of class type ([over.match.conv]). -/
  | conversionInitialization
  /-- Invocation of a conversion function for a conversion in which a reference
  is directly bound ([over.match.ref]). -/
  | referenceBinding
  deriving Repr, DecidableEq, Inhabited

/-- The input of overload resolution in one of the seven contexts: the set of
candidate functions and the argument list, each defined by its context "in its
own unique way" ([over.match.general]/2). -/
structure OverloadContext where
  kind : ResolutionKind
  /-- The candidate functions ([over.match.funcs]). -/
  candidates : List Candidate
  /-- The argument list, with the implied object argument first if any. -/
  arguments : List Argument
  deriving Repr

end CppStd.Overloading.Part01
