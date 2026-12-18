import CppStd.Core

/-!
# Syntax of the template constructs this unit reasons about

A compact abstract syntax of the *written* forms that [temp.res]–[temp.point]
classify as dependent or non-dependent, current instantiation or not, and so
on. It is not the full grammar ([temp.decls] owns that); it records exactly
the distinctions the paragraphs of this unit make.
-/

namespace CppStd.Templates.Part03

/-- An identifier spelling. -/
abbrev Name := String

/-- Terminal names of an id-expression ([expr.prim.id]). -/
inductive TerminalName where
  /-- `identifier`. -/
  | identifier (n : Name)
  /-- `operator` *op* (operator-function-id, including `operator=`). -/
  | operator (op : Name)
  /-- `~` *identifier* (destructor). -/
  | destructor (n : Name)
  deriving Repr, DecidableEq, Inhabited

/-- A reference to a template: a template parameter or a (possibly
dependent) name. -/
inductive TemplateNameRef where
  /-- A template template parameter. -/
  | param (i : Nat)
  /-- A named template (`X`, `T::X`, `::X`). -/
  | named (nested : List Name) (n : Name)
  deriving Repr, DecidableEq, Inhabited

/-- The cast forms of [temp.dep.expr]/3–4 and [temp.dep.constexpr]/2–3. -/
inductive CastKind where
  | static_ | const_ | reinterpret_ | dynamic_ | cStyle
  deriving Repr, DecidableEq

mutual

  /-- A type as written, with the distinctions [temp.dep.type]/10 needs. -/
  inductive TypeExpr where
    /-- A type template parameter. -/
    | param (i : Nat)
    /-- A type denoted by a (possibly qualified) name. -/
    | named (id : IdExpr)
    /-- A nested class or enumeration that is a direct member of a class
    that is the current instantiation. -/
    | directMember (n : Name)
    /-- cv-qualified type. -/
    | cv (c : CV) (t : TypeExpr)
    /-- Compound types built from a dependent type. -/
    | pointer (t : TypeExpr)
    | reference (kind : RefKind) (t : TypeExpr)
    /-- Array; the bound (if any) may be value-dependent. -/
    | array (t : TypeExpr) (bound : Option Expr)
    /-- Function type; parameters may include packs, the exception
    specification may be value-dependent. -/
    | function (ret : TypeExpr) (params : List (TypeExpr × Bool)) (exn : Option Expr)
    /-- A placeholder type designating a type deduced from an initializer. -/
    | placeholderFrom (init : Expr)
    /-- A placeholder for a deduced class type ([dcl.type.class.deduct]). -/
    | deducedClass (p : DeducedClassPlaceholder)
    /-- A `simple-template-id`. -/
    | templateId (tmpl : TemplateNameRef) (args : List TemplateArg)
    /-- A `pack-index-specifier`. -/
    | packIndex (id : IdExpr)
    /-- `decltype(`expression`)`. -/
    | decltype (e : Expr)
    /-- A `splice-type-specifier`. -/
    | splice (s : SpliceSpec)
    deriving Repr

  /-- A function parameter: type and whether it is a pack. -/
  inductive DeducedClassPlaceholder where
    /-- Deduced from the initializer of a variable. -/
    | fromInitializer (init : Expr)
    /-- Refers to a type template template parameter. -/
    | templateTemplateParam (i : Nat)
    /-- Refers to an alias template that is a member of the current
    instantiation, with its defining-type-id. -/
    | aliasMember (n : Name) (definingTypeId : TypeExpr)
    deriving Repr

  /-- Splice specifiers ([basic.splice]). -/
  inductive SpliceSpec where
    /-- `[:` constant-expression `:]`. -/
    | splice (e : Expr)
    /-- `[:` constant-expression `:]` `<` template-argument-list `>`. -/
    | specialization (s : SpliceSpec) (args : List TemplateArg)
    deriving Repr

  /-- An id-expression ([expr.prim.id]). -/
  inductive IdExpr where
    /-- `identifier` or `identifier` `<` args `>` (a template-id iff
    `isTemplateId`; a concept-id iff `isConceptId`). -/
    | unqualified (n : Name) (isTemplateId : Bool) (isConceptId : Bool)
        (args : List TemplateArg)
    /-- `nested-name-specifier` `identifier` or `...` `<` args `>`. -/
    | qualified (nested : List Name) (n : Name) (isTemplateId : Bool)
        (isConceptId : Bool) (args : List TemplateArg)
    /-- `conversion-function-id`: `nested-name-specifier_opt operator`
    `conversion-type-id`. -/
    | conversionFunction (nested : List Name) (t : TypeExpr)
    deriving Repr

  /-- A template argument ([temp.arg]). -/
  inductive TemplateArg where
    | type (t : TypeExpr)
    | constant (e : Expr)
    | template (r : TemplateNameRef)
    | packExpansion (a : TemplateArg)
    deriving Repr

  /-- An initializer element. -/
  inductive Init where
    | expr (e : Expr)
    | braced (es : List Expr)
    deriving Repr

  /-- An expression, with the forms this unit classifies. -/
  inductive Expr where
    /-- A literal (including `this`? no: see `this`). -/
    | literal (s : String)
    /-- `this`. -/
    | this
    /-- An id-expression. -/
    | id (i : IdExpr)
    /-- `x.y`, `xp->y`, `x.y<T>()`; also `x.[:::splice:::]` with `id = none`. -/
    | memberAccess (obj : Expr) (id : Option IdExpr)
    /-- A `splice-expression`. -/
    | spliceExpression (s : SpliceSpec)
    /-- A pack expansion `x...`. -/
    | packExpansion (e : Expr)
    /-- A fold-expression. -/
    | fold
    /-- A pack-index-expression `x...[i]`. -/
    | packIndex (i : IdExpr)
    /-- A call whose postfix-expression is an unqualified-id. -/
    | call (callee : IdExpr) (args : List Init)
    /-- Any other unary operation. -/
    | unary (op : String) (e : Expr)
    /-- Any other binary operation. -/
    | binary (op : String) (a b : Expr)
    /-- A conditional expression. -/
    | conditional (c t e : Expr)
    /-- `static_cast<T>(e)` and friends; a C-style cast is `cStyle`. -/
    | cast (k : CastKind) (t : TypeExpr) (e : Expr)
    /-- `simple-type-specifier ( ... )` or `typename-specifier ( ... )`. -/
    | typeConstruct (ts : TypeSpecifier) (args : List Init)
    /-- `new` `new-type-id` ... -/
    | new_ (ts : TypeSpecifier) (args : List Init)
    /-- `sizeof` unary-expression. -/
    | sizeofExpr (e : Expr)
    /-- `sizeof(T)`. -/
    | sizeofType (t : TypeExpr)
    /-- `sizeof...(identifier)`. -/
    | sizeofPack (n : Name)
    /-- `alignof(T)`. -/
    | alignof (t : TypeExpr)
    /-- `typeid(E)`. -/
    | typeidExpr (e : Expr)
    /-- `typeid(T)`. -/
    | typeidType (t : TypeExpr)
    /-- `delete p`. -/
    | delete_ (array : Bool) (e : Expr)
    /-- `throw` `E_opt`. -/
    | throw_ (e : Option Expr)
    /-- `noexcept(E)`. -/
    | noexcept_ (e : Expr)
    /-- A requires-expression. -/
    | requires_
    /-- `^^` reflection-name. -/
    | reflectName (i : IdExpr)
    /-- `^^` type-id. -/
    | reflectType (t : TypeExpr)
    /-- `^^` id-expression. -/
    | reflectExpr (e : Expr)
    /-- A braced-init-list. -/
    | braced (es : List Expr)
    deriving Repr

  /-- A type as it appears in `simple-type-specifier ( ... )`, `new`, casts:
      either a `type-id` or a `typename-specifier`. -/
  inductive TypeSpecifier where
    | simple (t : TypeExpr)
    | typename_ (t : TypeExpr)
    deriving Repr

end

/-- A function parameter: its type and whether it is a pack. -/
abbrev Param := TypeExpr × Bool

/-- Syntactic equality of syntax trees. The mutual inductive types above
cannot derive `DecidableEq`, so they are compared through their `repr`
(constructor names and fields), which is faithful for these types. -/
def synEq [Repr α] (a b : α) : Bool := toString (repr a) == toString (repr b)

/-- Inhabited instances with a non-circular default for the mutually
recursive syntax. -/
instance : Inhabited IdExpr := ⟨.unqualified "" false false []⟩
instance : Inhabited TypeExpr := ⟨.param 0⟩
instance : Inhabited TemplateArg := ⟨.type default⟩
instance : Inhabited Expr := ⟨.literal ""⟩
instance : Inhabited SpliceSpec := ⟨.splice default⟩

namespace IdExpr

/-- The terminal name of an id-expression ([temp.res.general]/3). -/
def terminal : IdExpr → TerminalName
  | unqualified n _ _ _ => .identifier n
  | qualified _ n _ _ _ => .identifier n
  | conversionFunction _ _ => .operator "conversion"

/-- The nested-name-specifier (lookup context) of an id-expression. -/
def nested : IdExpr → List Name
  | unqualified _ _ _ _ => []
  | qualified ns _ _ _ _ => ns
  | conversionFunction ns _ => ns

/-- Whether the id-expression is a template-id. -/
def isTemplateId : IdExpr → Bool
  | unqualified _ b _ _ => b
  | qualified _ _ b _ _ => b
  | _ => false

/-- Whether the id-expression is a concept-id. -/
def isConceptId : IdExpr → Bool
  | unqualified _ _ b _ => b
  | qualified _ _ _ b _ => b
  | _ => false

/-- The template arguments of a template-id. -/
def targs : IdExpr → List TemplateArg
  | unqualified _ _ _ as => as
  | qualified _ _ _ _ as => as
  | _ => []

/-- The terminal identifier of an id-expression, if it is a plain
identifier. -/
def ident? : IdExpr → Option Name
  | unqualified n _ _ _ => some n
  | qualified _ n _ _ _ => some n
  | _ => none

end IdExpr

namespace TypeExpr

/-- Whether the type is written as a placeholder for a deduced class type. -/
def isDeducedClassPlaceholder : TypeExpr → Bool
  | deducedClass _ => true
  | _ => false

end TypeExpr

/-! ## Facts about names supplied by the surrounding model -/

/-- What a declaration a name is associated with looks like, as far as the
dependence rules of [temp.dep.expr]/3, [temp.dep.constexpr]/2 and
[temp.dep.type]/2 need to know. -/
inductive DeclKind where
  /-- Declared with a (possibly dependent) type. -/
  | entity (t : TypeExpr)
  /-- A constant template parameter declared with a type. -/
  | constantTemplateParam (t : TypeExpr)
  /-- A variable declared with a type containing a placeholder, with its
  initializer. -/
  | variablePlaceholder (init : Option Expr)
  /-- A member function of a class that is the current instantiation whose
  return type contains a placeholder. -/
  | memberFunctionOfCurrentInst
  /-- A structured binding declaration with its brace-or-equal-initializer. -/
  | structuredBinding (init : Expr)
  /-- A structured binding pack. -/
  | structuredBindingPack
  /-- An entity captured by copy in a lambda with explicit object parameter
  whose type is dependent (`dep`). -/
  | capturedByCopy (objParamDependent : Bool)
  /-- `__func__`; whether any enclosing function is a template, a member of
  a class template, or a generic lambda. -/
  | func (enclosingTemplated : Bool)
  /-- A result binding of a function with the given return type. -/
  | resultBinding (ret : TypeExpr)
  /-- A static data member of a class that is the current instantiation:
  whether it is a dependent member and whether it is initialized in a
  member-declarator. -/
  | staticDataMember (dependentMember : Bool) (initInMemberDeclarator : Bool)
  /-- A static member function of a class that is the current instantiation:
  whether it is a dependent member. -/
  | staticMemberFunction (dependentMember : Bool)
  /-- A potentially-constant variable ([expr.const.init]) with its initializer. -/
  | potentiallyConstantVariable (init : Expr)
  /-- A name introduced by the for-range-declaration of an expansion
  statement: whether its specified type contains a placeholder, whether
  the statement is an iterating expansion statement, and whether its
  expansion-initializer is type-dependent. -/
  | forRange (placeholder : Bool) (iterating : Bool) (initTypeDependent : Bool)
  /-- A typedef-name that is a member of the current instantiation. -/
  | typedefMemberOfCurrentInst (t : TypeExpr)
  /-- Something else (a non-dependent entity). -/
  | other
  deriving Repr, Inhabited

end CppStd.Templates.Part03
