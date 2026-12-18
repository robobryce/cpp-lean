import CppStd.Expressions.Part04.Common

/-!
# The reflection operator ([expr.reflect])
-/

namespace CppStd.Expressions.Part04

/-- [expr.reflect]/1: the unary `^^` operator (the reflection operator) yields
a prvalue of type `std::meta::info`. -/
def reflectResult : TypedExpr := ⟨.unqual (.fundamental .metaInfo), .prvalue⟩

theorem reflectResult_prvalue : reflectResult.isPrvalue := rfl

theorem reflectResult_metaInfo : reflectResult.ty = .unqual (.fundamental .metaInfo) := rfl

/-- The kinds of names a `reflection-name` can have ([expr.reflect]/2). -/
structure ReflectionName where
  /-- Component names of the nested-name-specifier, if any. -/
  components : List String
  /-- The terminal identifier. -/
  identifier : String
  /-- Whether the form `nested-name-specifier template identifier` is used. -/
  hasTemplateKeyword : Bool
  deriving Repr

/-- [expr.reflect]/2: the terminal name of a reflection-name of the form
`nested-name-specifier template identifier` shall denote a template. -/
def ReflectionName.terminalDenotesTemplate (n : ReflectionName) (denotesTemplate : String → Bool) :
    Prop := n.hasTemplateKeyword → denotesTemplate n.identifier

/-- [expr.reflect]/3: a reflect-expression is parsed as the longest possible
sequence of tokens that could syntactically form a reflect-expression. -/
def ReflectExpr.longestParse (tokens : List String) (isReflectPrefix : List String → Bool) :
    List String :=
  match tokens with
  | [] => []
  | t :: ts =>
      if isReflectPrefix [t] then
        t :: longestParse ts (fun l => isReflectPrefix (t :: l))
      else []

/-- [expr.reflect]/3: an unparenthesized reflect-expression representing a
template shall not be followed by `<`. -/
def ReflectExpr.templateFollowedByLess (parenthesized representsTemplate followedByLess : Bool) :
    Prop := ¬(¬parenthesized ∧ representsTemplate ∧ followedByLess)

/-- [expr.reflect]/4: a reflect-expression of the form `^^ ::` represents the
global namespace. -/
inductive ReflectionEntity where
  /-- The global namespace (`^^ ::`). -/
  | globalNamespace
  /-- A namespace alias. -/
  | namespaceAlias (target : String)
  /-- A namespace. -/
  | namespace (name : String)
  /-- A concept. -/
  | concept (name : String)
  /-- A class template (via an injected-class-name with `template`). -/
  | classTemplate (name : String)
  /-- A class template specialization (via an unambiguous injected-class-name). -/
  | classTemplateSpecialization (name : String)
  /-- A unique function template `F` of an overload set. -/
  | functionTemplate (name : String)
  /-- A class, variable or alias template. -/
  | template (name : String)
  /-- The underlying entity of a template parameter `T`. -/
  | templateParameterEntity (name : String)
  /-- A type alias. -/
  | typeAlias (name : String)
  /-- A type (class or enumeration). -/
  | type (name : String)
  /-- A class member of an anonymous union. -/
  | anonymousUnionMember (name : String)
  /-- An entity denoted by an id-expression (`^^ I`). -/
  | idExpression (name : String)
  /-- Ill-formed. -/
  | illFormed
  deriving DecidableEq, Repr

inductive LookupResult where
  /-- A declaration that replaced a using-declarator. -/
  | usingDeclarator
  /-- A namespace alias with the given target scope. -/
  | namespaceAlias (target : String)
  /-- A namespace. -/
  | namespace
  /-- A concept. -/
  | concept
  /-- An injected-class-name. -/
  | injectedClassName
  /-- An overload set containing only a unique function template. -/
  | overloadSetOfUniqueFunctionTemplate
  /-- A class template, variable template or alias template. -/
  | classVariableOrAliasTemplate
  /-- A type alias whose declaration is of a template parameter. -/
  | typeAliasOfTemplateParameter
  /-- A type alias. -/
  | typeAlias
  /-- A class or an enumeration. -/
  | classOrEnumeration
  /-- A class member of an anonymous union. -/
  | anonymousUnionMember
  /-- Anything else: the reflection-name shall be an id-expression. -/
  | other
deriving DecidableEq, Repr

/-- [expr.reflect]/4: the representation of `^^ reflection-name` is determined
by what name lookup finds. -/
def ReflectionName.representation (n : ReflectionName)
    (finds : String → Option LookupResult) : ReflectionEntity :=
  match finds n.identifier with
  | some .usingDeclarator => .illFormed   -- U shall be reflection-transparent
  | some (.namespaceAlias t) => .namespaceAlias t
  | some .namespace => .namespace n.identifier
  | some .concept => .concept n.identifier
  | some .injectedClassName =>
      if n.hasTemplateKeyword then .classTemplate n.identifier
      else .classTemplateSpecialization n.identifier
  | some .overloadSetOfUniqueFunctionTemplate => .functionTemplate n.identifier
  | some .classVariableOrAliasTemplate => .template n.identifier
  | some .typeAliasOfTemplateParameter => .templateParameterEntity n.identifier
  | some .typeAlias => .typeAlias n.identifier
  | some .classOrEnumeration => .type n.identifier
  | some .anonymousUnionMember => .anonymousUnionMember n.identifier
  | some .other => .idExpression n.identifier
  | none => .idExpression n.identifier

/-- [expr.reflect]/5: a reflect-expression `^^ type-id` represents an entity
determined as follows: a placeholder type is ill-formed; a simple-template-id
whose terminal name names an alias template represents that alias; otherwise
the type denoted by the type-id. -/
inductive TypeIdReflection where
  /-- The type-id designates a placeholder type: ill-formed. -/
  | illFormedPlaceholder
  /-- The terminal name names an alias template: represents the type alias. -/
  | aliasTemplate (name : String)
  /-- Otherwise: represents the type denoted by the type-id. -/
  | type (ty : QualType)

/-- [expr.reflect]/6: a reflect-expression `^^ id-expression` represents an
entity determined as follows. -/
inductive IdExpressionReflection where
  /-- The id-expression denotes an init-capture, a function-local predefined
  variable, a local parameter of a requires-expression, or a local entity with
  an intervening lambda scope: ill-formed. -/
  | illFormedLocal
  /-- The id-expression denotes an overload set `S`: `&S` shall be
  well-formed as an unevaluated operand (the selected function `F` may be
  deleted); represents `F`. -/
  | overloadSet (F : String)
  /-- The id-expression denotes a variable, structured binding, enumerator or
  non-static data member: represents that entity. -/
  | entity (name : String)
  /-- Otherwise ill-formed. -/
  | illFormed
  deriving DecidableEq, Repr

/-- [expr.reflect]/6: the id-expression of a reflect-expression is an
unevaluated operand: its value is not computed, only the entity it denotes
matters. -/
def ReflectExpr.ofIdExpression (denotes : String → IdExpressionReflection) (name : String)
    (_value : Option Value) : IdExpressionReflection := denotes name

theorem ReflectExpr.ofIdExpression_unevaluated (denotes : String → IdExpressionReflection)
    (name : String) (v w : Option Value) :
    ReflectExpr.ofIdExpression denotes name v = ReflectExpr.ofIdExpression denotes name w := rfl

end CppStd.Expressions.Part04
