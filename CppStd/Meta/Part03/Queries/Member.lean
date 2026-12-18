import CppStd.Meta.Part03.Queries.Type
import CppStd.Meta.Part03.Exception

/-!
# [meta.reflection.queries]: members, functions and templates

The predicates on functions, class members, templates and parameters, and
the queries `has_parent`, `parent_of`, `template_of`, `template_arguments_of`,
`parameters_of`, `variable_of` and `return_type_of`.
-/

namespace CppStd.Meta.Part03

/-! ### Generic accessors -/

/-- The result of a predicate `q` on the function represented by `r`;
`false` if `r` represents no function. -/
def Program.onFunction (P : Program) (r : Reflection) (q : Function → Bool) : Bool :=
  match P.function? r with
  | some f => q f
  | none => false

/-- The result of a predicate `q` on the non-static data member represented
by `r`; `false` otherwise. -/
def Program.onDataMember (P : Program) (r : Reflection) (q : DataMember → Bool) : Bool :=
  match P.dataMember? r with
  | some m => q m
  | none => false

/-- The result of a predicate `q` on the entity represented by `r`; `false`
if `r` represents no entity. -/
def Program.onEntity (P : Program) (r : Reflection) (q : Entity → Bool) : Bool :=
  match P.representedEntity? r with
  | some e => q e
  | none => false

/-- A disjunction of entity predicates distributes over `onEntity`. -/
theorem Program.onEntity_or (P : Program) (r : Reflection) (f g : Entity → Bool) :
    P.onEntity r (fun e => f e || g e) = (P.onEntity r f || P.onEntity r g) := by
  cases h : P.representedEntity? r with
  | none => simp [Program.onEntity, h]
  | some e => simp [Program.onEntity, h]

/-- `q` holds of the entity represented by `r` iff `r` represents an entity
of which `q` holds. -/
theorem Program.onEntity_iff (P : Program) (r : Reflection) (q : Entity → Bool) :
    P.onEntity r q = true ↔ ∃ e, P.representedEntity? r = some e ∧ q e = true := by
  cases h : P.representedEntity? r with
  | none => simp [Program.onEntity, h]
  | some e => simp [Program.onEntity, h]

/-- The access of a class member or of a base class relationship, if any. -/
def Program.accessOf (P : Program) (r : Reflection) : Option Access :=
  match r with
  | .base _ b => some b.access
  | _ =>
      match P.representedEntity? r with
      | some (.function f) => if f.scope.isClassScope then some f.access else none
      | some (.dataMember m) => some m.access
      | _ => none

/-! ### Access -/

/-- [meta.reflection.queries] `is_public(r)`: `true` if `r` represents a
class member or unnamed bit-field that is public, or a direct base class
relationship `(D, B)` for which `B` is a public base class of `D`. -/
def Program.isPublic (P : Program) (r : Reflection) : Bool :=
  match r with
  | .unnamedBitField _ _ _ => true
  | _ => P.accessOf r == some .pub

/-- [meta.reflection.queries] `is_protected(r)`. -/
def Program.isProtected (P : Program) (r : Reflection) : Bool :=
  match r with
  | .unnamedBitField _ _ _ => false
  | _ => P.accessOf r == some .prot

/-- [meta.reflection.queries] `is_private(r)`. -/
def Program.isPrivate (P : Program) (r : Reflection) : Bool :=
  match r with
  | .unnamedBitField _ _ _ => false
  | _ => P.accessOf r == some .priv

/-- An unnamed bit-field declared in the member-specification of a class is
public ([class.mem.general]: it can only be declared in a `public` part... in
this model its access is `public`). -/
example (P : Program) (o : EntityId) : P.isPublic (.unnamedBitField o 3 (.unqual (CppType.fundamental .int))) = true := rfl

/-- Exactly one of the three access queries holds for a class member. -/
theorem Program.access_exclusive (P : Program) (r : Reflection) (a : Access) (h : P.accessOf r = some a) :
    (P.isPublic r == (a == .pub)) ∧ (P.isProtected r == (a == .prot)) ∧ (P.isPrivate r == (a == .priv)) := by
  cases r with
  | unnamedBitField _ _ _ => exact absurd h (by simp [Program.accessOf, Program.representedEntity?])
  | _ =>
      cases a <;> simp only [Program.isPublic, Program.isProtected, Program.isPrivate, h] <;> simp

/-! ### Function and member properties -/

/-- [meta.reflection.queries] `is_virtual(r)`: `true` if `r` represents a
virtual member function or a direct base class relationship `(D, B)` for
which `B` is a virtual base class of `D`. -/
def Program.isVirtual (P : Program) (r : Reflection) : Bool :=
  match r with
  | .base _ b => b.virtual
  | _ => P.onFunction r (·.isVirtual)

/-- [meta.reflection.queries] `is_pure_virtual(r)`. -/
def Program.isPureVirtual (P : Program) (r : Reflection) : Bool := P.onFunction r (·.isPureVirtual)

/-- [meta.reflection.queries] `is_override(r)`. -/
def Program.isOverride (P : Program) (r : Reflection) : Bool := P.onFunction r (·.isOverride)

/-- [meta.reflection.queries] `is_final(r)`: `true` if `r` represents a final
class or a final member function. -/
def Program.isFinal (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (·.isFinal) || P.onEntity r (fun e => match e with | .class_ c => c.isFinal | _ => false)

/-- [meta.reflection.queries] `is_deleted(r)`: `r` represents a deleted
function ([dcl.fct.def.delete]). -/
def Program.isDeleted (P : Program) (r : Reflection) : Bool := P.onFunction r (·.isDeleted)

/-- [meta.reflection.queries] `is_defaulted(r)`: a defaulted function
([dcl.fct.def.default]). -/
def Program.isDefaulted (P : Program) (r : Reflection) : Bool := P.onFunction r (·.isDefaulted)

/-- [meta.reflection.queries] `is_user_provided(r)`: a user-provided function. -/
def Program.isUserProvided (P : Program) (r : Reflection) : Bool := P.onFunction r (·.isUserProvided)

/-- [meta.reflection.queries] `is_user_declared(r)`: a user-declared function. -/
def Program.isUserDeclared (P : Program) (r : Reflection) : Bool := P.onFunction r (·.isUserDeclared)

/-- [meta.reflection.queries] `is_explicit(r)`: a member function declared
`explicit`. (A member function template declared `explicit` gives `false`,
since queries on templates cannot in general be answered.) -/
def Program.isExplicit (P : Program) (r : Reflection) : Bool := P.onFunction r (·.isExplicit)

/-- [meta.reflection.queries] `is_noexcept(r)`: `true` if `r` represents a
`noexcept` function type or a function with a non-throwing exception
specification ([except.spec]). -/
def Program.isNoexcept (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => f.isNoexcept || f.isNoexceptType) ||
    (match r with
      | .type_ (.mk _ (.function _ _ _ _ _ n)) => n
      | _ => false)

/-- A function with a non-throwing exception specification. -/
example (P : Program) (f : EntityId)
    (hf : P.entity? f = some (.function {
      ty := .function (.unqual (CppType.fundamental .void)) [] false {} none true, isNoexcept := true })) :
    P.isNoexcept (.entity f) = true := by
  simp only [Program.isNoexcept, Program.onFunction, Program.function?, Program.representedEntity?, hf,
    Function.isNoexceptType]
  rfl

/-- [meta.reflection.queries] `is_bit_field(r)`: `true` if `r` represents a
bit-field, or a data member description $(T, N, A, W, \mathit{NUA}, \mathit{ANN})$
for which $W$ is not $\bot$. -/
def Program.isBitField (P : Program) (r : Reflection) : Bool :=
  match r with
  | .unnamedBitField _ _ _ => true
  | .dataMemberDescription d => d.W.isSome
  | _ => P.onDataMember r (·.width.isSome)

/-- [meta.reflection.queries] `is_enumerator(r)`. -/
def Program.isEnumerator (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .enumerator _ _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_annotation(r)`. -/
def Reflection.isAnnotation : Reflection → Bool
  | .annotation _ => true
  | _ => false

/-- [meta.reflection.queries] `is_mutable_member(r)`: a `mutable` non-static
data member. -/
def Program.isMutableMember (P : Program) (r : Reflection) : Bool := P.onDataMember r (·.isMutable)

/-! ### What is represented -/

/-- [meta.reflection.queries] `is_variable(r)`. -/
def Program.isVariable (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .variable _ => true | _ => false)

/-- [meta.reflection.queries] `is_type(r)`: `r` represents an entity whose
underlying entity is a type. -/
def Program.isType (P : Program) (r : Reflection) : Bool := (P.dealiasedType? r).isSome

/-- [meta.reflection.queries] `is_namespace(r)`. -/
def Program.isNamespace (P : Program) (r : Reflection) : Bool := P.onEntity r (·.isNamespace)

/-- [meta.reflection.queries] `is_type_alias(r)`: a type alias
([dcl.typedef]); a specialization of an alias template is one. -/
def Program.isTypeAlias (P : Program) (r : Reflection) : Bool := P.onEntity r (·.isTypeAlias)

/-- [meta.reflection.queries] `is_namespace_alias(r)`. -/
def Program.isNamespaceAlias (P : Program) (r : Reflection) : Bool := P.onEntity r (·.isNamespaceAlias)

/-- [meta.reflection.queries] `is_function(r)`. -/
def Program.isFunction (P : Program) (r : Reflection) : Bool := (P.function? r).isSome

/-- [meta.reflection.queries] `is_conversion_function(r)`: a conversion
function ([class.conv.fct]). -/
def Program.isConversionFunction (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .conversion => true | _ => false)

/-- [meta.reflection.queries] `is_operator_function(r)`: an operator function
([over.oper]). -/
def Program.isOperatorFunction (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .operator _ => true | _ => false)

/-- [meta.reflection.queries] `is_literal_operator(r)`: a literal operator
([over.literal]). -/
def Program.isLiteralOperator (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .literalOperator _ => true | _ => false)

/-- [meta.reflection.queries] `is_special_member_function(r)`
([special]). -/
def Program.isSpecialMemberFunction (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with
    | .defaultConstructor | .copyConstructor | .moveConstructor | .copyAssignment | .moveAssignment
    | .destructor => true
    | _ => false)

/-- [meta.reflection.queries] `is_constructor(r)`. -/
def Program.isConstructor (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with
    | .constructor | .defaultConstructor | .copyConstructor | .moveConstructor => true
    | _ => false)

/-- [meta.reflection.queries] `is_default_constructor(r)`. -/
def Program.isDefaultConstructor (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .defaultConstructor => true | _ => false)

/-- [meta.reflection.queries] `is_copy_constructor(r)`. -/
def Program.isCopyConstructor (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .copyConstructor => true | _ => false)

/-- [meta.reflection.queries] `is_move_constructor(r)`. -/
def Program.isMoveConstructor (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .moveConstructor => true | _ => false)

/-- [meta.reflection.queries] `is_assignment(r)`: an assignment operator. -/
def Program.isAssignment (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .copyAssignment | .moveAssignment => true | _ => false)

/-- [meta.reflection.queries] `is_copy_assignment(r)`. -/
def Program.isCopyAssignment (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .copyAssignment => true | _ => false)

/-- [meta.reflection.queries] `is_move_assignment(r)`. -/
def Program.isMoveAssignment (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .moveAssignment => true | _ => false)

/-- [meta.reflection.queries] `is_destructor(r)`. -/
def Program.isDestructor (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (fun f => match f.kind with | .destructor => true | _ => false)

/-- A constructor is a special member function, and so is a destructor;
a plain function is neither. -/
example (P : Program) (f g : EntityId)
    (hf : P.entity? f = some (.function { kind := .copyConstructor, ty := default }))
    (hg : P.entity? g = some (.function { ty := default })) :
    P.isConstructor (.entity f) = true ∧ P.isCopyConstructor (.entity f) = true ∧
      P.isSpecialMemberFunction (.entity f) = true ∧
      P.isDestructor (.entity f) = false ∧
      P.isSpecialMemberFunction (.entity g) = false ∧ P.isFunction (.entity g) = true := by
  simp only [Program.isConstructor, Program.isCopyConstructor, Program.isSpecialMemberFunction,
    Program.isDestructor, Program.isFunction, Program.onFunction, Program.function?, hf,
    Program.representedEntity?, hg, Option.isSome_some]
  simp

/-- [meta.reflection.queries] `is_function_parameter(r)`. -/
def Reflection.isFunctionParameter : Reflection → Bool
  | .parameter _ _ => true
  | _ => false

/-- [meta.reflection.queries] `is_explicit_object_parameter(r)`: a function
parameter that is an explicit object parameter ([dcl.fct]). -/
def Program.isExplicitObjectParameter (P : Program) (r : Reflection) : Bool :=
  match r with
  | .parameter fn i =>
      match P.function? fn with
      | some f => match f.decls.head?.bind (·.params[i]?) with
        | some prm => prm.isExplicitObject
        | none => false
      | none => false
  | _ => false

/-- The declarations of the function entity `id` (with declarations `decls`)
that are reachable from a point in the evaluation context, in order. -/
def Program.reachableFunctionDecls (C : EvalContext) (id : EntityId) (decls : List FunctionDecl) :
    List FunctionDecl :=
  (decls.zipIdx.filter (fun d => C.reachable (id, d.2))).map (·.1)

/-- The declarations that [meta.reflection.queries] and
[meta.reflection.names] consider for the `i`-th parameter of the function
represented by `fn`: the declarations of the templated function `T` of which
the function is a specialization, if it is one, that are reachable from a
point in the evaluation context (explicit instantiations excluded);
otherwise those of the function itself (explicit instantiations excluded). -/
def Program.parameterDecls (P : Program) (C : EvalContext) (fn : Reflection) : List FunctionDecl :=
  match fn with
  | .entity id =>
      match P.entity? id with
      | some (.function f) =>
          match f.isSpecOf with
          | some (T, _) =>
              match P.entity? T with
              | some (.function tf) =>
                  Program.reachableFunctionDecls C T (tf.decls.filter (!·.isExplicitInstantiation))
              | _ => []
          | none => Program.reachableFunctionDecls C id (f.decls.filter (!·.isExplicitInstantiation))
      | _ => []
  | .specialization T _ =>
      match P.entity? T with
      | some (.function tf) =>
          Program.reachableFunctionDecls C T (tf.decls.filter (!·.isExplicitInstantiation))
      | _ => []
  | _ => []

/-- The `i`-th parameter of each declaration in `ds` that has one. -/
def Program.nthParameters (ds : List FunctionDecl) (i : Nat) : List Parameter :=
  ds.filterMap (·.params[i]?)

/-- [meta.reflection.queries] `has_default_argument(r)`: if `r` represents a
parameter $P$ of a function $F$, `true` if some reachable declaration of $F$
(or of the templated function of which $F$ is a specialization) specifies a
default argument for the parameter corresponding to $P`; otherwise `false`. -/
def Program.hasDefaultArgument (P : Program) (C : EvalContext) (r : Reflection) : Bool :=
  match r with
  | .parameter fn i => (Program.nthParameters (P.parameterDecls C fn) i).any (·.hasDefaultArgument)
  | _ => false

/-- [meta.reflection.queries] `is_vararg_function(r)`: a function or function
type that is a vararg function ([dcl.fct]). -/
def Program.isVarargFunction (P : Program) (r : Reflection) : Bool :=
  P.onFunction r (·.isVararg) ||
    (match r with
      | .type_ (.mk _ (.function _ _ v _ _ _)) => v
      | _ => false)

/-- [meta.reflection.queries] `is_template(r)`: `r` represents a function
template, class template, variable template, alias template, or concept. A
template specialization is not a template. -/
def Program.isTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => e.isTemplate || e.isConcept)

/-- [meta.reflection.queries] `is_function_template(r)`. -/
def Program.isFunctionTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .template _ .function _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_variable_template(r)`. -/
def Program.isVariableTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .template _ .variable _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_class_template(r)`. -/
def Program.isClassTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .template _ .class_ _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_alias_template(r)`. -/
def Program.isAliasTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .template _ .alias _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_conversion_function_template(r)`. -/
def Program.isConversionFunctionTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .template _ .conversionFunction _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_operator_function_template(r)`. -/
def Program.isOperatorFunctionTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .template _ (.operatorFunction _) _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_literal_operator_template(r)`. -/
def Program.isLiteralOperatorTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .template _ (.literalOperator _) _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_constructor_template(r)`. -/
def Program.isConstructorTemplate (P : Program) (r : Reflection) : Bool :=
  P.onEntity r (fun e => match e with | .template _ .constructor _ _ => true | _ => false)

/-- [meta.reflection.queries] `is_concept(r)`: a concept ([temp.concept]). -/
def Program.isConcept (P : Program) (r : Reflection) : Bool := P.onEntity r (·.isConcept)

/-- Every templated entity is a template, and no specialization is. -/
theorem Program.isTemplate_iff (P : Program) (r : Reflection) :
    P.isTemplate r = true ↔
      P.isFunctionTemplate r = true ∨ P.isVariableTemplate r = true ∨ P.isClassTemplate r = true ∨
        P.isAliasTemplate r = true ∨ P.isConversionFunctionTemplate r = true ∨
        P.isOperatorFunctionTemplate r = true ∨ P.isLiteralOperatorTemplate r = true ∨
        P.isConstructorTemplate r = true ∨ P.isConcept r = true := by
  have hk : (fun e : Entity => e.isTemplate || e.isConcept) =
      (fun e => (match e with | .template _ .function _ _ => true | _ => false) ||
        ((match e with | .template _ .variable _ _ => true | _ => false) ||
        ((match e with | .template _ .class_ _ _ => true | _ => false) ||
        ((match e with | .template _ .alias _ _ => true | _ => false) ||
        ((match e with | .template _ .conversionFunction _ _ => true | _ => false) ||
        ((match e with | .template _ (.operatorFunction _) _ _ => true | _ => false) ||
        ((match e with | .template _ (.literalOperator _) _ _ => true | _ => false) ||
        ((match e with | .template _ .constructor _ _ => true | _ => false) ||
        (match e with | .concept _ _ => true | _ => false))))))))) := by
    funext e
    cases e with
    | «template» _ k _ _ => cases k <;> rfl
    | «concept» _ _ => rfl
    | _ => rfl
  rw [show Program.isTemplate P r = P.onEntity r (fun e => e.isTemplate || e.isConcept) from rfl, hk]
  simp only [Program.onEntity_or, Program.isFunctionTemplate, Program.isVariableTemplate,
    Program.isClassTemplate, Program.isAliasTemplate, Program.isConversionFunctionTemplate,
    Program.isOperatorFunctionTemplate, Program.isLiteralOperatorTemplate,
    Program.isConstructorTemplate, Program.isConcept, Bool.or_eq_true]
  rfl

/-- Note of [meta.reflection.queries] `is_template`: a template
specialization is not a template: `is_template(^^std::vector)` is `true`
but `is_template(^^std::vector<int>)` is `false`. -/
example (P : Program) (vec inst : EntityId) (c : Class)
    (h : P.entity? vec = some (.template (some "vector") .class_ none .global))
    (hin : P.instantiate vec [.type_ (.unqual (CppType.fundamental .int))] = some inst ∧
      P.entity? inst = some (.class_ c)) :
    P.isTemplate (.entity vec) = true ∧ P.isTemplate (.specialization vec [.type_ (.unqual (CppType.fundamental .int))]) = false := by
  simp only [Program.isTemplate, Program.onEntity, Program.representedEntity?, h, hin.1, hin.2,
    Entity.isTemplate, Entity.isConcept, Option.bind_some]
  simp

/-- [meta.reflection.queries] `is_value(r)`. -/
def Reflection.isValue : Reflection → Bool
  | .value _ _ => true
  | _ => false

/-- [meta.reflection.queries] `is_object(r)`. -/
def Reflection.isObject : Reflection → Bool
  | .object _ => true
  | _ => false

/-- [meta.reflection.queries] `is_structured_binding(r)`: a structured
binding ([dcl.struct.bind]). -/
def Program.isStructuredBinding (P : Program) (r : Reflection) : Bool := P.onEntity r (·.isStructuredBinding)

/-- [meta.reflection.queries] `is_class_member(r)`: a class member, i.e. an
entity declared in a class scope ([basic.scope.class]); an unnamed bit-field
is one. -/
def Program.isClassMember (P : Program) (r : Reflection) : Bool :=
  match r with
  | .unnamedBitField _ _ _ => true
  | _ => P.onEntity r (·.isClassMember)

/-- [meta.reflection.queries] `is_namespace_member(r)`: a namespace member,
i.e. an entity declared in a namespace scope ([basic.scope.ns]). -/
def Program.isNamespaceMember (P : Program) (r : Reflection) : Bool := P.onEntity r (·.isNamespaceMember)

/-- [meta.reflection.queries] `is_nonstatic_data_member(r)`. -/
def Program.isNonstaticDataMember (P : Program) (r : Reflection) : Bool := (P.dataMember? r).isSome

/-- [meta.reflection.queries] `is_static_member(r)`: a class member that is
not a non-static data member (a static data member, a static member
function, or a member type, template or enumeration). -/
def Program.isStaticMember (P : Program) (r : Reflection) : Bool :=
  match r with
  | .unnamedBitField _ _ _ => false
  | _ => P.isClassMember r && !P.isNonstaticDataMember r

/-- [meta.reflection.queries] `is_base(r)`: a direct base class
relationship. -/
def Reflection.isBase : Reflection → Bool
  | .base _ _ => true
  | _ => false

/-- [meta.reflection.queries] `has_default_member_initializer(r)`: a
non-static data member that has a default member initializer. -/
def Program.hasDefaultMemberInitializer (P : Program) (r : Reflection) : Bool :=
  P.onDataMember r (·.hasDefaultMemberInitializer)

/-! ### `has_parent` and `parent_of` -/

/-- The innermost scope enclosing `s` (or `s` itself) that is a class scope,
a function parameter scope introduced by a function declaration, or a
namespace scope: the scope "corresponding to" a class, function or
namespace. Block scopes, lambda scopes, `consteval`-block scopes and
template parameter scopes are skipped ([basic.scope]). -/
def Scope.innermostEntityScope? : Scope → Option EntityId
  | .namespace id _ | .class_ id _ _ | .function id _ _ => some id
  | .lambda _ _ _ p | .block p | .constevalBlock p | .templateParam p => p.innermostEntityScope?
  | .global => none

/-- Whether the entity is an anonymous union. -/
def Entity.isAnonymousUnion : Entity → Bool
  | .class_ c => c.isAnonymousUnion
  | _ => false

/-- [meta.reflection.queries] `has_parent(r)`:
* the global namespace: `false`;
* an entity with C language linkage ([dcl.link]): `false`;
* an entity with a language linkage other than C++: implementation-defined;
* a type that is neither a class nor an enumeration type: `false`;
* otherwise, an entity or a direct base class relationship: `true`;
* otherwise (a value, object, data member description, parameter, ...):
  `false`. -/
def Program.hasParent (P : Program) (impl : MetaImpl) (r : Reflection) : Bool :=
  match P.representedEntity? r with
  | some (.namespace true _ _) => false
  | some e =>
      match e.languageLinkage? with
      | some .c => false
      | some (.other _) => impl.hasParentOtherLinkage r
      | _ =>
          if P.isType r then
            match P.dealiasedType? r with
            | some (.mk _ (.class_ _)) | some (.mk _ (.enum _)) => true
            | _ => false
          else true
  | none =>
      match r with
      | .base _ _ => true
      | .unnamedBitField _ _ _ => true
      | _ => false

/-- [meta.reflection.queries] `parent_of(r)`, first three cases: a non-static
data member that is a direct member of an anonymous union, or an unnamed
bit-field declared within the member-specification of such a union: the
innermost enclosing anonymous union; an enumerator: the enumeration type; a
direct base class relationship `(D, B)`: `D`. -/
def Program.parentOfSpecial (P : Program) (r : Reflection) : Option Reflection :=
  match r with
  | .entity id =>
      match P.entity? id with
      | some (.dataMember m) =>
          match P.entity? m.owner with
          | some e => if e.isAnonymousUnion then some (.entity m.owner) else none
          | none => none
      | some (.enumerator _ enum _) => some (.entity enum)
      | _ => none
  | .unnamedBitField owner _ _ =>
      match P.entity? owner with
      | some e => if e.isAnonymousUnion then some (.entity owner) else none
      | none => none
  | .base d _ => some (.entity d)
  | _ => none

/-- [meta.reflection.queries] `parent_of(r)`, general case: $E$ is the class,
function or namespace whose class scope, function parameter scope or
namespace scope is the innermost such scope that either is, or encloses, the
target scope of a declaration of what is represented by `r`; the result is
`^^E`, except that if $E$ is the function call operator of a closure type
for a `consteval-block-declaration` ([dcl.pre]), it is
`parent_of(parent_of(^^E))`. -/
def Program.parentOfGeneral (P : Program) (r : Reflection) : Option Reflection :=
  match P.representedEntity? r with
  | some e =>
      match e.declaredScope.innermostEntityScope? with
      | some id =>
          match P.entity? id with
          | some (.function f) =>
              if f.isConstevalBlockClosureOp then
                match e.declaredScope with
                | .class_ _ _ p => p.innermostEntityScope?.map (fun id => .entity id)
                | _ => some (.entity id)
              else some (.entity id)
          | _ => some (.entity id)
      | none => none
  | none => none

/-- [meta.reflection.queries] `parent_of(r)`. -/
def Program.parentOf (P : Program) (r : Reflection) : Option Reflection :=
  match P.parentOfSpecial r with
  | some p => some p
  | none => P.parentOfGeneral r

/-- `parent_of` of a direct base class relationship `(D, B)` is `^^D`, and
a direct base class relationship has a parent. -/
theorem Program.parentOf_base (P : Program) (d : EntityId) (b : BaseSpec) :
    P.parentOf (.base d b) = some (.entity d) ∧ P.hasParent default (.base d b) = true := by
  simp only [Program.parentOf, Program.parentOfSpecial, Program.hasParent, Program.representedEntity?]
  simp

/-- `parent_of` of an enumerator is its enumeration type. -/
theorem Program.parentOf_enumerator (P : Program) (n : Option String) (enum : EntityId) (s : Scope)
    (id : EntityId) (h : P.entity? id = some (.enumerator n enum s)) :
    P.parentOf (.entity id) = some (.entity enum) := by
  simp only [Program.parentOf, Program.parentOfSpecial,  h]

/-- A value, object, type other than class or enumeration, parameter, or
data member description has no parent, so `parent_of` throws. -/
theorem Program.hasParent_notEntity (P : Program) (impl : MetaImpl) (r : Reflection)
    (h : P.representedEntity? r = none) (hnot : ∀ d b, r ≠ .base d b) (hnot₂ : ∀ o w t, r ≠ .unnamedBitField o w t) :
    P.hasParent impl r = false := by
  cases r with
  | value _ _ | object _ | type_ _ | dataMemberDescription _ | parameter _ _ | paramVariable _ _
  | annotation _ | implSpecific _ => simp only [Program.hasParent, Program.representedEntity?]
  | base d b => exact absurd rfl (hnot d b)
  | unnamedBitField o w t => exact absurd rfl (hnot₂ o w t)
  | entity id =>
      simp only [Program.representedEntity?] at h
      simp only [Program.hasParent, Program.representedEntity?, h]
  | specialization t a =>
      simp only [Program.representedEntity?] at h
      simp only [Program.hasParent, Program.representedEntity?, h]

/-- Example of [meta.reflection.queries] `parent_of`: for
`struct F : I { union { int o; }; enum N { A }; }` the parent of the base
relationship is `F`, that of the enumerator `A` is `N`, that of the
enumeration `N` (declared in `F`) is `F`. -/
example (I F N A : EntityId)
    (hF : ({} : Program).entity? F = some (.class_ { name := some "F", bases := [{ base := .unqual (.class_ I) }] }))
    (hN : ({} : Program).entity? N = some (.enum_ { name := some "N", scope := .class_ F false .global }))
    (hA : ({} : Program).entity? A = some (.enumerator (some "A") N (.class_ F false .global))) :
    ({} : Program).parentOf (.base F { base := .unqual (.class_ I) }) = some (.entity F) ∧
      ({} : Program).parentOf (.entity A) = some (.entity N) ∧
      ({} : Program).parentOf (.entity N) = some (.entity F) ∧
      ({} : Program).hasParent default (.base F { base := .unqual (.class_ I) }) = true ∧
      ({} : Program).hasParent default (.type_ (.unqual (CppType.fundamental .int))) = false := by
  simp only [Program.parentOf, Program.parentOfSpecial, Program.parentOfGeneral, Program.representedEntity?,
    Program.hasParent, hF, hN, hA, Entity.declaredScope,  
       Scope.innermostEntityScope?]
  simp

/-! ### Template arguments and parameters -/

/-- [meta.reflection.queries] `has_template_arguments(r)`: `r` represents a
specialization of a function template, variable template, class template,
or an alias template. -/
def Program.hasTemplateArguments (_P : Program) (r : Reflection) : Bool :=
  match r with
  | .specialization _ _ => true
  | _ => false

/-- [meta.reflection.queries] `template_of(r)`: a reflection of the template
of the specialization represented by `r`; throws unless
`has_template_arguments(r)`. -/
def Program.templateOf (_P : Program) (r : Reflection) : Option Reflection :=
  match r with
  | .specialization templ _ => some (.entity templ)
  | _ => none

/-- [meta.reflection.queries] `template_arguments_of`: the reflection of a
template argument $A$: if $A$ denotes a type or type alias, the underlying
entity of $A$ (a type, never an alias); if $A$ denotes a class template,
variable template, concept or alias template, $A$ itself; otherwise $A$ is
a constant template argument: the object or function referred to by $A$ if
the corresponding template parameter has reference type, the template
parameter object if it has class type, and the value of $A$ otherwise. -/
def TemplateArg.reflection : TemplateArg → Reflection
  | .type_ t => .type_ t
  | .aliasType t => .type_ t
  | .template id => .entity id
  | .refObject o => .object o
  | .refFunction fn => .entity fn
  | .classObject o => .object o
  | .value ty v => .value ty v

/-- [meta.reflection.queries] `template_arguments_of(r)`: the reflections of
the template arguments, in the order in which they appear in the template
argument list; throws unless `has_template_arguments(r)`. -/
def Program.templateArgumentsOf (_P : Program) (r : Reflection) : Option (List Reflection) :=
  match r with
  | .specialization _ args => some (args.map (·.reflection))
  | _ => none

/-- Example of [meta.reflection.queries]: for
`template<int, int&, S, template<class> class> struct X {};` and
`^^X<1, i, S{}, PairPtr>`, the first argument is a value, the second and
third are objects, and the fourth is the alias template itself. -/
example : (TemplateArg.reflection (TemplateArg.value (.mk CV.c (CppType.fundamental .int)) (Value.int 1))).isValue = true ∧
    (TemplateArg.reflection (TemplateArg.refObject { id := 0, ty := .unqual (CppType.fundamental .int) })).isObject = true ∧
    (TemplateArg.reflection (TemplateArg.classObject { id := 1, ty := .unqual (.class_ ⟨7⟩) })).isObject = true ∧
    TemplateArg.reflection (TemplateArg.template ⟨9⟩) = .entity ⟨9⟩ ∧
    TemplateArg.reflection (TemplateArg.aliasType (.unqual (CppType.fundamental .int))) =
      .type_ (.unqual (CppType.fundamental .int)) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A type alias argument is reflected as a type, never as an alias. -/
theorem TemplateArg.reflection_aliasType_isType (P : Program) (t : QualType) :
    P.isType (TemplateArg.reflection (.aliasType t)) = true := by
  simp only [TemplateArg.reflection, Program.isType, Program.dealiasedType?, Program.dealias,
    Program.typeQualType?]
  rfl

/-- [meta.reflection.queries] `parameters_of(r)`: if `r` represents a
function $F$, reflections of the parameters of $F$, in the order in which
they appear in a declaration of $F`; if `r` represents a function type $T$,
reflections of the types in the parameter-type-list of $T$. Throws unless
`r` represents a function or a function type. -/
def Program.parametersOf (P : Program) (r : Reflection) : Option (List Reflection) :=
  match P.function? r with
  | some f => some (f.paramTypes.zipIdx.map (fun (_q, i) => .parameter r i))
  | none =>
      match r with
      | .type_ (.mk _ (.function _ ps _ _ _ _)) => some (ps.map (fun q => .type_ q))
      | _ => none

/-- The innermost scope enclosing `s` (or `s`) that is not a block scope. -/
def Scope.innermostNonBlockScope? : Scope → Option Scope
  | .block p => p.innermostNonBlockScope?
  | s => some s

/-- [meta.reflection.queries] `variable_of(r)`: the reflection of the
parameter variable corresponding to `r`; throws unless `r` represents a
parameter of a function $F$ and there is a point $P$ in the evaluation
context for which the innermost non-block scope enclosing $P$ is the function
parameter scope associated with $F`. -/
def Program.variableOf (P : Program) (C : EvalContext) (r : Reflection) : Option Reflection :=
  match r with
  | .parameter fn i =>
      match P.function? fn with
      | none => none
      | some _ =>
          let ids : List EntityId :=
            match fn with
            | .entity id => [id]
            | .specialization templ args => [templ] ++ (P.instantiate templ args).toList
            | _ => []
          if C.anyPoint (fun p => match p.scope.innermostNonBlockScope? with
              | some (.function id _ _) => id ∈ ids
              | _ => false)
          then some (.paramVariable fn i) else none
  | _ => none

/-- [meta.reflection.queries] `return_type_of(r)`: the reflection of the
return type of the function or function type represented by `r`; throws
unless `r` represents a function and `has-type(r)`, or a function type. -/
def Program.returnTypeOf (P : Program) (C : EvalContext) (r : Reflection) : Option Reflection :=
  match r with
  | .type_ (.mk _ (.function ret _ _ _ _ _)) => some (.type_ ret)
  | _ =>
      match P.typeOf C r with
      | some (.type_ (.mk _ (.function ret _ _ _ _ _))) => some (.type_ ret)
      | _ => none

/-- The return type of a function type. -/
example (P : Program) (C : EvalContext) :
    P.returnTypeOf C (.type_ (QualType.mk CV.none lvalueRefFunctionType)) =
      some (.type_ (QualType.mk CV.none (CppType.fundamental .void))) := rfl

/-- The parameters of a function type are its parameter types. -/
example (P : Program) :
    P.parametersOf (.type_ (QualType.mk CV.none lvalueRefFunctionType)) = some [] ∧
      P.parametersOf (.type_ (QualType.mk CV.none (.function (QualType.mk CV.none (CppType.fundamental .void))
        [QualType.mk CV.none (CppType.fundamental .int)] false CV.none none false))) =
        some [.type_ (QualType.mk CV.none (CppType.fundamental .int))] := by
  simp only [Program.parametersOf, Program.function?, Program.representedEntity?, lvalueRefFunctionType,
    List.map_cons, List.map_nil]
  simp

end CppStd.Meta.Part03
