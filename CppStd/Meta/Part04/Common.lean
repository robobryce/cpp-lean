import CppStd.Core
import CppStd.Meta.Part04.TypeEq

/-!
# Shared vocabulary for [meta.reflection.access.context] … [meta.reflection.traits]

This unit formalizes the tail of Clause 20 (reflection) and Clause 21 (`<ratio>`).
The reflection type `std::meta::info` and most of its queries are specified in
[meta.reflection] (unit meta-02/03). They are not part of `CppStd.Core`, so a
minimal local model lives here: a reflection is a `Construct` (what it
represents) wrapped in `Info`, and the facts that depend on the program being
translated (class membership, accessibility, completeness at a point, layout,
...) are collected in the `Model` structure.
-/

namespace CppStd.Meta.Part04

/-! ## Results of reflection functions -/

/-- Reflection functions exit with an exception of type `std::meta::exception`
when their *Throws* condition is violated ([meta.reflection.exception],
[meta.reflection]/2). `MetaResult α` is either a value or that exit. -/
inductive MetaResult (α : Type) where
  | ok (a : α)
  | throwsMetaException
  deriving Repr

namespace MetaResult

instance (α : Type) [Inhabited α] : Inhabited (MetaResult α) := ⟨.ok default⟩

variable {α β : Type}

/-- Mapping a function over a result. -/
def map (f : α → β) : MetaResult α → MetaResult β
  | .ok a => .ok (f a)
  | .throwsMetaException => .throwsMetaException

/-- Sequencing: a thrown `meta::exception` propagates. -/
def bind (f : α → MetaResult β) : MetaResult α → MetaResult β
  | .ok a => f a
  | .throwsMetaException => .throwsMetaException

/-- A function that checks a *Throws* condition before producing a value. -/
def guard (ok : Bool) (a : α) : MetaResult α :=
  if ok then .ok a else .throwsMetaException

theorem map_map (f : α → β) (g : β → α) (r : MetaResult α) :
    map g (map f r) = map (fun x => g (f x)) r := by
  cases r <;> rfl

theorem bind_ok (f : α → MetaResult β) (a : α) : bind f (.ok a) = f a := rfl
theorem bind_throws (f : α → MetaResult β) : bind f (.throwsMetaException) = .throwsMetaException := rfl

theorem guard_true (a : α) : guard true a = .ok a := rfl
theorem guard_false (a : α) : guard false a = .throwsMetaException := rfl

/-- `guard` with the condition as a `Prop`: `holds` must be decidable. -/
def guardProp (P : Prop) [Decidable P] (a : α) : MetaResult α :=
  guard P a

theorem guardProp_ok (P : Prop) [Decidable P] (a : α) (h : P) : guardProp P a = .ok a := by
  simp [guardProp, guard, h]

theorem guardProp_false (P : Prop) [Decidable P] (a : α) (h : ¬P) : guardProp P a = .throwsMetaException := by
  simp [guardProp, guard, h]

/-- Sequencing a sequence of guarded results: the first failing guard throws. -/
def allOk : List (MetaResult Unit) → MetaResult Unit
  | [] => .ok ()
  | r :: rs => bind (fun _ => allOk rs) r

theorem allOk_nil : allOk [] = .ok () := rfl
theorem allOk_cons_ok (r : MetaResult Unit) (rs : List (MetaResult Unit)) (h : r = .ok ()) :
    allOk (r :: rs) = allOk rs := by rw [h, allOk, bind_ok]
theorem allOk_cons_throws (r : MetaResult Unit) (rs : List (MetaResult Unit))
    (h : r = .throwsMetaException) : allOk (r :: rs) = .throwsMetaException := by
  rw [h, allOk, bind_throws]

end MetaResult

instance [BEq α] : BEq (MetaResult α) where
  beq
    | .ok a, .ok b => a == b
    | .throwsMetaException, .throwsMetaException => true
    | _, _ => false

instance : Bind MetaResult where bind x f := MetaResult.bind f x
instance : Functor MetaResult where map := MetaResult.map

/-! ## Access specifiers ([class.access.spec]) -/

/-- The access of a class member or base class relationship
([class.access.spec]). -/
inductive Access where
  | «public» | «protected» | «private»
  deriving Repr, DecidableEq, Inhabited

/-! ## Values and data member descriptions -/

/-- A spelling of an identifier ([lex.name]). -/
abbrev Identifier := String

mutual
  inductive Value where
    | integral (v : Int)
    | boolean (b : Bool)
    | nullPointer
    | pointer (target : Option EntityId)
    | memberPointer (cls : EntityId) (member : Option Identifier)
    | aggregate (fields : ValueList)
    | enumeration (v : Int)
    deriving DecidableEq, Repr

  /-- A sequence of values (constituent values of an aggregate). -/
  inductive ValueList where
    | nil
    | cons (head : Value) (tail : ValueList)
    deriving DecidableEq, Repr
end

namespace ValueList

def toList : ValueList → List Value
  | .nil => []
  | .cons h t => h :: t.toList

def ofList : List Value → ValueList
  | [] => .nil
  | h :: t => .cons h (ofList t)

@[simp] theorem toList_ofList (l : List Value) : (ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [ofList, toList, ih]

end ValueList

/-! ## Constructs and reflections -/

/-- Kind of a template ([temp.pre]). -/
inductive TemplateKind where
  | classTemplate | functionTemplate | variableTemplate | aliasTemplate | concept
  deriving Repr, DecidableEq, Inhabited

/-- How a function is a member ([dcl.fct]/[class.mem.fn]). -/
inductive FunctionKind where
  | nonMember
  | implicitObjectMember
  | explicitObjectMember
  | staticMember
  deriving Repr, DecidableEq, Inhabited

mutual
  /-- A *data member description* $(T, N, A, W, \mathit{NUA}, \mathit{ANN})$
  ([class.mem.general]/6): the potential declaration of a non-static data
  member. `none` is $\bot$. Two descriptions are equal if each component is
  the same entity, identifier, value or sequence, or both $\bot$. -/
  inductive DataMemberDescription where
    /-- $T$ the type, $N$ the identifier or $\bot$, $A$ the alignment or
    $\bot$, $W$ the bit-field width or $\bot$, $\mathit{NUA}$ whether declared
    with `[[no_unique_address]]`, $\mathit{ANN}$ the annotations. -/
    | mk (type : QualType) (name : Option Identifier) (alignment : Option Int)
        (width : Option Int) (noUniqueAddress : Bool) (annotations : InfoList)
    deriving DecidableEq

  /-- What a reflection represents ([expr.const.reflect]). The payloads carry
  the facts the subclauses of this unit need. -/
  inductive Construct where
    /-- The null reflection ([basic.fundamental]/10). -/
    | null
    /-- A type (not an alias). -/
    | type (t : QualType)
    /-- A template-id naming a specialization: `spec` identifies the
    specialized entity, `tmpl` is the template and `args` the template
    arguments ([temp.names]). -/
    | templateId (spec : EntityId) (tmpl : Construct) (args : InfoList)
    /-- A type alias ([dcl.typedef]) naming `target`. -/
    | typeAlias (id : EntityId) (target : Construct)
    /-- An object with its type and current value. -/
    | object (id : EntityId) (ty : QualType) (v : Value)
    /-- A value. -/
    | value (ty : QualType) (v : Value)
    /-- A variable; `owner` is the class of which it is a direct member, if
    any (a static data member). -/
    | variable (id : EntityId) (owner : Option EntityId) (ty : QualType)
    /-- A function or function specialization. -/
    | function (id : EntityId) (owner : Option EntityId) (kind : FunctionKind) (ty : QualType)
    /-- The `index`-th parameter of the function `fn`. -/
    | functionParameter (fn : EntityId) (index : Nat)
    /-- A namespace; id `0` is the global namespace. -/
    | namespace (id : EntityId)
    /-- A namespace alias ([namespace.alias]) naming `target`. -/
    | namespaceAlias (id : EntityId) (target : Construct)
    /-- An enumerator of the enumeration `enum`. -/
    | enumerator (id : EntityId) (enum : EntityId)
    /-- A named non-static data member that is a direct member of `owner`. -/
    | nonstaticDataMember (id : Identifier) (owner : EntityId) (dmd : DataMemberDescription)
    /-- An unnamed bit-field of `owner` ([class.mem.general]/6). -/
    | unnamedBitField (owner : EntityId) (dmd : DataMemberDescription)
    /-- A direct base class relationship $(D, B)$ ([class.mem.general]/7). -/
    | directBaseClassRelationship (derived : EntityId) (base : QualType)
    /-- A data member description. -/
    | dataMemberDescription (dmd : DataMemberDescription)
    /-- A template. -/
    | template (id : EntityId) (kind : TemplateKind)
    /-- An annotation occurrence ([dcl.attr.annotation]): `occ` identifies the
    syntactic annotation, `subject` the specialized entity whose declaration
    it appertains to (if any), `arg` its underlying constant. -/
    | annotation (occ : Nat) (subject : Option EntityId) (arg : Construct)
    deriving DecidableEq

  /-- `std::meta::info`: a reflection. Identity of reflections is identity of
  the construct represented ([expr.const.reflect], `operator==`). -/
  inductive Info where
    /-- Wraps the construct represented. -/
    | mk (construct : Construct)
    deriving DecidableEq

  /-- A sequence of reflections (`std::vector<info>`). -/
  inductive InfoList where
    | nil
    | cons (head : Info) (tail : InfoList)
    deriving DecidableEq
end

instance : Inhabited Info := ⟨⟨.null⟩⟩
instance : Inhabited Construct := ⟨.null⟩
instance : Coe Construct Info := ⟨fun c => ⟨c⟩⟩

/-- The global namespace. -/
def globalNamespace : Construct := .namespace ⟨0⟩

namespace InfoList

def toList : InfoList → List Info
  | .nil => []
  | .cons h t => h :: t.toList

def ofList : List Info → InfoList
  | [] => .nil
  | h :: t => .cons h (ofList t)

@[simp] theorem toList_ofList (l : List Info) : (ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [ofList, toList, ih]

end InfoList

namespace Construct

/-- The class a construct represents, if it is a class type ([class.name]). -/
def classId? : Construct → Option EntityId
  | .type (.mk _ (.class_ c)) => some c
  | .templateId spec (.template _ .classTemplate) _ => some spec
  | _ => none

/-- The id of the entity represented, if it has one. -/
def entityId? : Construct → Option EntityId
  | .object id .. | .variable id .. | .function id .. | .namespace id | .namespaceAlias id ..
    | .enumerator id .. | .template id .. | .type (.mk _ (.class_ id)) | .type (.mk _ (.enum id)) => some id
  | .templateId spec .. => some spec
  | .typeAlias id .. => some id
  | _ => none

/-- The class of which the construct is a direct member, if any. -/
def ownerOf? : Construct → Option EntityId
  | .nonstaticDataMember _ o _ | .unnamedBitField o _ | .variable _ (some o) _ | .function _ (some o) _ _ => some o
  | _ => none

/-- The type of an entity-bearing construct, if declared with one. -/
def declaredType? : Construct → Option QualType
  | .object _ ty _ | .value ty _ | .variable _ _ ty | .function _ _ _ ty => some ty
  | .nonstaticDataMember _ _ (.mk ty _ _ _ _ _) | .unnamedBitField _ (.mk ty _ _ _ _ _)
    | .dataMemberDescription (.mk ty _ _ _ _ _) => some ty
  | .directBaseClassRelationship _ b => some b
  | .type t => some t
  | _ => none

end Construct

namespace Info

/-- The construct represented. -/
def construct : Info → Construct
  | ⟨c⟩ => c

/-- [expr.const.const]/1: a reflection value that is not the null reflection is
a consteval-only value. -/
def isConstevalOnly (r : Info) : Bool := match r.construct with | .null => false | _ => true

/-- Whether `r` is the null reflection. -/
def isNull (r : Info) : Bool := match r.construct with | .null => true | _ => false

/-- The null reflection ([basic.fundamental]/10). -/
def null : Info := ⟨.null⟩

theorem isNull_null : isNull null = true := rfl
theorem isConstevalOnly_null : isConstevalOnly null = false := rfl
theorem isConstevalOnly_iff (r : Info) : isConstevalOnly r = true ↔ r ≠ null := by
  cases r with | mk c => cases c <;> simp [isConstevalOnly, null, construct]

/-- `dealias(r)`: the reflection of the entity an alias names ([meta.reflection]
`dealias`); other reflections are unchanged. -/
def dealias : Info → Info
  | ⟨.typeAlias _ t⟩ => dealias ⟨t⟩
  | r => r

/-- The id of the class represented, if any. -/
def classId? (r : Info) : Option EntityId := r.dealias.construct.classId?

/-- `is_type(r)`: `r` represents a type (possibly through an alias or a
template-id naming a class or alias template specialization). -/
def isType (r : Info) : Bool :=
  match r.dealias.construct with
  | .type _ | .templateId _ _ _ => true
  | _ => false

def isTypeAlias (r : Info) : Bool := match r.construct with | .typeAlias .. => true | _ => false
def isObject (r : Info) : Bool := match r.construct with | .object .. => true | _ => false
def isValue (r : Info) : Bool := match r.construct with | .value .. => true | _ => false
def isVariable (r : Info) : Bool := match r.construct with | .variable .. => true | _ => false
def isFunction (r : Info) : Bool := match r.construct with | .function .. => true | _ => false
def isFunctionParameter (r : Info) : Bool := match r.construct with | .functionParameter .. => true | _ => false
def isNamespace (r : Info) : Bool := match r.construct with | .namespace .. => true | _ => false
def isNamespaceAlias (r : Info) : Bool := match r.construct with | .namespaceAlias .. => true | _ => false
def isEnumerator (r : Info) : Bool := match r.construct with | .enumerator .. => true | _ => false
def isNonstaticDataMember (r : Info) : Bool :=
  match r.construct with | .nonstaticDataMember .. => true | _ => false
def isUnnamedBitField (r : Info) : Bool := match r.construct with | .unnamedBitField .. => true | _ => false
def isDirectBaseClassRelationship (r : Info) : Bool :=
  match r.construct with | .directBaseClassRelationship .. => true | _ => false
def isDataMemberSpec (r : Info) : Bool :=
  match r.construct with | .dataMemberDescription .. => true | _ => false
def isTemplate (r : Info) : Bool := match r.construct with | .template .. => true | _ => false
def isAnnotation (r : Info) : Bool := match r.construct with | .annotation .. => true | _ => false
def isAliasTemplate (r : Info) : Bool := match r.construct with | .template _ .aliasTemplate => true | _ => false

/-- `r` represents a class member: a non-static data member, an unnamed
bit-field, or a member function or static data member (an entity with an
owning class). -/
def isClassMember (r : Info) : Bool := r.construct.ownerOf?.isSome

/-- `r` represents a direct base class relationship $(D,B)$ or a class
member. -/
def isMemberOrBaseRelationship (r : Info) : Bool :=
  isClassMember r || isDirectBaseClassRelationship r

/-- `is_bit_field(r)` ([meta.reflection.queries]). -/
def isBitField (r : Info) : Bool :=
  match r.construct with
  | .unnamedBitField _ (.mk _ _ _ w _ _) | .nonstaticDataMember _ _ (.mk _ _ _ w _ _)
    | .dataMemberDescription (.mk _ _ _ w _ _) => w.isSome
  | _ => false

/-- The data member description of `r` when it has one. -/
def dmd? : Info → Option DataMemberDescription
  | ⟨.nonstaticDataMember _ _ d⟩ | ⟨.unnamedBitField _ d⟩ | ⟨.dataMemberDescription d⟩ => some d
  | _ => none

/-- `parent_of(r)` ([meta.reflection] queries): the class of a non-static data
member, unnamed bit-field, member function or static data member; the
enumeration of an enumerator; the function of a parameter; the derived class
of a base relationship; the null reflection otherwise. -/
def parentOf (r : Info) : Info :=
  match r.construct.ownerOf? with
  | some o => ⟨.type (.unqual (.class_ o))⟩
  | none =>
    match r.construct with
    | .enumerator _ e => ⟨.type (.unqual (.enum e))⟩
    | .functionParameter fn _ => ⟨.function fn none .nonMember default⟩
    | .directBaseClassRelationship d _ => ⟨.type (.unqual (.class_ d))⟩
    | _ => null

/-- The parent of a class member is the class of which it is a member. -/
theorem parentOf_classMember (r : Info) (o : EntityId) (h : r.construct.ownerOf? = some o) :
    parentOf r = ⟨.type (.unqual (.class_ o))⟩ := by
  simp [parentOf, h]

theorem parentOf_isClassMember (r : Info) (h : isClassMember r = true) : (parentOf r).classId?.isSome := by
  unfold isClassMember at h
  cases h' : r.construct.ownerOf? with
  | none => rw [h'] at h; exact absurd h (by simp)
  | some o =>
      rw [parentOf_classMember r o h']
      unfold Info.classId? Construct.classId? Info.dealias Info.construct
      rfl

/-- The parent of a type is the null reflection. -/
theorem parentOf_type (q : QualType) : parentOf ⟨.type q⟩ = null := rfl

theorem parentOf_base (d : EntityId) (b : QualType) :
    parentOf ⟨.directBaseClassRelationship d b⟩ = ⟨.type (.unqual (.class_ d))⟩ := rfl

/-- `type_of(r)` ([meta.reflection.queries]): the type of an object, value,
variable, function, enumerator, non-static data member, unnamed bit-field,
direct base class relationship, data member description or annotation; the
null reflection otherwise. -/
def typeOf : Info → Info
  | ⟨.object _ ty _⟩ | ⟨.value ty _⟩ | ⟨.variable _ _ ty⟩ | ⟨.function _ _ _ ty⟩ => ⟨.type ty⟩
  | ⟨.nonstaticDataMember _ _ (.mk ty _ _ _ _ _)⟩ | ⟨.unnamedBitField _ (.mk ty _ _ _ _ _)⟩
    | ⟨.dataMemberDescription (.mk ty _ _ _ _ _)⟩ => ⟨.type ty⟩
  | ⟨.enumerator _ e⟩ => ⟨.type (.unqual (.enum e))⟩
  | ⟨.directBaseClassRelationship _ b⟩ => ⟨.type b⟩
  | ⟨.annotation _ _ arg⟩ => typeOf ⟨arg⟩
  | _ => null

/-- The type represented by a reflection, if any (`type_of(r)` being a type). -/
def qualTypeOf (r : Info) : Option QualType :=
  match typeOf r with
  | ⟨.type q⟩ => some q
  | _ => none

/-- `template_arguments_of(r)` ([meta.reflection]): the arguments of a
template-id; the empty sequence otherwise. -/
def templateArgumentsOf : Info → List Info
  | ⟨.templateId _ _ args⟩ => args.toList
  | _ => []

/-- The underlying constant of an annotation; other reflections are
returned unchanged. -/
def underlyingConstant : Info → Info
  | ⟨.annotation _ _ arg⟩ => ⟨arg⟩
  | r => r

/-- The spelling of an identifier-bearing construct ([meta.reflection.names]
`identifier_of`). -/
def identifierOf : Info → Option Identifier
  | ⟨.nonstaticDataMember n _ _⟩ => some n
  | ⟨.dataMemberDescription (.mk _ n _ _ _ _)⟩ => n
  | _ => none

/-- The value of a reflection of an object or value, if any. -/
def value? : Info → Option Value
  | ⟨.object _ _ v⟩ | ⟨.value _ v⟩ => some v
  | _ => none

end Info

/-! ## Program points, scopes, declarations -/

/-- A scope ([basic.scope.scope]): global namespace, namespace, class, function
or function parameter scope. -/
inductive Scope where
  | global
  | ns (id : EntityId)
  | cls (id : EntityId)
  | func (id : EntityId)
  | funcParam (fn : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- The function parameter scope, class scope or namespace scope corresponding
to a function, class or namespace reflection. -/
def Scope.ofInfo : Info → Option Scope
  | ⟨.function fn _ _ _⟩ => some (.funcParam fn)
  | ⟨.namespace ⟨0⟩⟩ => some .global
  | ⟨.namespace id⟩ => some (.ns id)
  | ⟨.typeAlias _ t⟩ => Scope.ofInfo ⟨t⟩
  | ⟨.type (.mk _ (.class_ c))⟩ => some (.cls c)
  | _ => none

/-- A program point ([basic.def.odr], [expr.const.reflect]): its translation
unit, its source position and its immediate scope. -/
structure Point where
  tu : Nat
  pos : Nat
  scope : Scope
  deriving Repr, DecidableEq, Inhabited

/-- The evaluation context ([expr.const.reflect]): the set of program points
from which declarations may be reachable. -/
abbrev EvalContext := List Point

/-- A base class specifier of a class ([class.derive]: access, virtuality,
type, annotations). -/
structure BaseSpec where
  access : Access
  virtual : Bool
  base : QualType
  annotations : List Info
  deriving DecidableEq

/-- A declaration in the program: what it declares, the scope in which it
appears ([basic.scope.scope] host scope), and its source position. -/
structure Declaration where
  ent : Construct
  /-- Host scope of the declaration. -/
  hostScope : Scope
  isFriend : Bool
  /-- Whether the declaration is an explicit instantiation ([temp.explicit]). -/
  isExplicitInstantiation : Bool
  /-- Declared inside the member-specification of a nested anonymous union
  of the host class ([class.union.anon]). -/
  inNestedAnonymousUnion : Bool
  /-- Whether the declared entity is a closure type
  ([expr.prim.lambda.closure]). -/
  declaresClosureType : Bool
  /-- Whether the declared entity is a function call operator (template) of a
  closure type. -/
  declaresCallOperator : Bool
  /-- Whether the declared entity is a specialization of a template
  ([temp.pre]). -/
  declaresSpecialization : Bool
  tu : Nat
  pos : Nat
  /-- Annotations appertaining to the declaration, in source order
  ([dcl.attr.annotation]). -/
  annotations : List Info
  deriving DecidableEq, Inhabited

/-! ## The model: facts about the program being translated -/

/-- The `consteval bool` functions of [meta.reflection.traits], each associated
with a class template of [meta.unary] or [meta.rel]. Those taking a
`reflection_range` of type arguments are marked by `BoolTrait.takesRange`. -/
inductive BoolTrait where
  /-- `is_void_type`. -/
  | IsVoidType
  /-- `is_null_pointer_type`. -/
  | IsNullPointerType
  /-- `is_integral_type`. -/
  | IsIntegralType
  /-- `is_floating_point_type`. -/
  | IsFloatingPointType
  /-- `is_array_type`. -/
  | IsArrayType
  /-- `is_pointer_type`. -/
  | IsPointerType
  /-- `is_lvalue_reference_type`. -/
  | IsLvalueReferenceType
  /-- `is_rvalue_reference_type`. -/
  | IsRvalueReferenceType
  /-- `is_member_object_pointer_type`. -/
  | IsMemberObjectPointerType
  /-- `is_member_function_pointer_type`. -/
  | IsMemberFunctionPointerType
  /-- `is_enum_type`. -/
  | IsEnumType
  /-- `is_union_type`. -/
  | IsUnionType
  /-- `is_class_type`. -/
  | IsClassType
  /-- `is_function_type`. -/
  | IsFunctionType
  /-- `is_reflection_type`. -/
  | IsReflectionType
  /-- `is_reference_type`. -/
  | IsReferenceType
  /-- `is_arithmetic_type`. -/
  | IsArithmeticType
  /-- `is_fundamental_type`. -/
  | IsFundamentalType
  /-- `is_object_type`. -/
  | IsObjectType
  /-- `is_scalar_type`. -/
  | IsScalarType
  /-- `is_compound_type`. -/
  | IsCompoundType
  /-- `is_member_pointer_type`. -/
  | IsMemberPointerType
  /-- `is_const_type`. -/
  | IsConstType
  /-- `is_volatile_type`. -/
  | IsVolatileType
  /-- `is_trivially_copyable_type`. -/
  | IsTriviallyCopyableType
  /-- `is_standard_layout_type`. -/
  | IsStandardLayoutType
  /-- `is_empty_type`. -/
  | IsEmptyType
  /-- `is_polymorphic_type`. -/
  | IsPolymorphicType
  /-- `is_abstract_type`. -/
  | IsAbstractType
  /-- `is_final_type`. -/
  | IsFinalType
  /-- `is_aggregate_type`. -/
  | IsAggregateType
  /-- `is_structural_type`. -/
  | IsStructuralType
  /-- `is_signed_type`. -/
  | IsSignedType
  /-- `is_unsigned_type`. -/
  | IsUnsignedType
  /-- `is_bounded_array_type`. -/
  | IsBoundedArrayType
  /-- `is_unbounded_array_type`. -/
  | IsUnboundedArrayType
  /-- `is_scoped_enum_type`. -/
  | IsScopedEnumType
  /-- `is_constructible_type`. -/
  | IsConstructibleType
  /-- `is_default_constructible_type`. -/
  | IsDefaultConstructibleType
  /-- `is_copy_constructible_type`. -/
  | IsCopyConstructibleType
  /-- `is_move_constructible_type`. -/
  | IsMoveConstructibleType
  /-- `is_assignable_type`. -/
  | IsAssignableType
  /-- `is_copy_assignable_type`. -/
  | IsCopyAssignableType
  /-- `is_move_assignable_type`. -/
  | IsMoveAssignableType
  /-- `is_swappable_with_type`. -/
  | IsSwappableWithType
  /-- `is_swappable_type`. -/
  | IsSwappableType
  /-- `is_destructible_type`. -/
  | IsDestructibleType
  /-- `is_trivially_constructible_type`. -/
  | IsTriviallyConstructibleType
  /-- `is_trivially_default_constructible_type`. -/
  | IsTriviallyDefaultConstructibleType
  /-- `is_trivially_copy_constructible_type`. -/
  | IsTriviallyCopyConstructibleType
  /-- `is_trivially_move_constructible_type`. -/
  | IsTriviallyMoveConstructibleType
  /-- `is_trivially_assignable_type`. -/
  | IsTriviallyAssignableType
  /-- `is_trivially_copy_assignable_type`. -/
  | IsTriviallyCopyAssignableType
  /-- `is_trivially_move_assignable_type`. -/
  | IsTriviallyMoveAssignableType
  /-- `is_trivially_destructible_type`. -/
  | IsTriviallyDestructibleType
  /-- `is_nothrow_constructible_type`. -/
  | IsNothrowConstructibleType
  /-- `is_nothrow_default_constructible_type`. -/
  | IsNothrowDefaultConstructibleType
  /-- `is_nothrow_copy_constructible_type`. -/
  | IsNothrowCopyConstructibleType
  /-- `is_nothrow_move_constructible_type`. -/
  | IsNothrowMoveConstructibleType
  /-- `is_nothrow_assignable_type`. -/
  | IsNothrowAssignableType
  /-- `is_nothrow_copy_assignable_type`. -/
  | IsNothrowCopyAssignableType
  /-- `is_nothrow_move_assignable_type`. -/
  | IsNothrowMoveAssignableType
  /-- `is_nothrow_swappable_with_type`. -/
  | IsNothrowSwappableWithType
  /-- `is_nothrow_swappable_type`. -/
  | IsNothrowSwappableType
  /-- `is_nothrow_destructible_type`. -/
  | IsNothrowDestructibleType
  /-- `is_implicit_lifetime_type`. -/
  | IsImplicitLifetimeType
  /-- `has_virtual_destructor`. -/
  | HasVirtualDestructor
  /-- `has_unique_object_representations`. -/
  | HasUniqueObjectRepresentations
  /-- `reference_constructs_from_temporary`. -/
  | ReferenceConstructsFromTemporary
  /-- `reference_converts_from_temporary`. -/
  | ReferenceConvertsFromTemporary
  /-- `is_same_type`. -/
  | IsSameType
  /-- `is_base_of_type`. -/
  | IsBaseOfType
  /-- `is_virtual_base_of_type`. -/
  | IsVirtualBaseOfType
  /-- `is_convertible_type`. -/
  | IsConvertibleType
  /-- `is_nothrow_convertible_type`. -/
  | IsNothrowConvertibleType
  /-- `is_layout_compatible_type`. -/
  | IsLayoutCompatibleType
  /-- `is_pointer_interconvertible_base_of_type`. -/
  | IsPointerInterconvertibleBaseOfType
  /-- `is_invocable_type`. -/
  | IsInvocableType
  /-- `is_invocable_r_type`. -/
  | IsInvocableRType
  /-- `is_nothrow_invocable_type`. -/
  | IsNothrowInvocableType
  /-- `is_nothrow_invocable_r_type`. -/
  | IsNothrowInvocableRType deriving Repr, DecidableEq, Inhabited

/-- Whether the trait takes a `reflection_range` of type arguments in addition to its `info` parameters. -/
def BoolTrait.takesRange : BoolTrait → Bool
  | IsConstructibleType => true
  | IsTriviallyConstructibleType => true
  | IsNothrowConstructibleType => true
  | IsInvocableType => true
  | IsInvocableRType => true
  | IsNothrowInvocableType => true
  | IsNothrowInvocableRType => true
  | _ => false

/-- Whether the trait takes two `info` parameters. -/
def BoolTrait.takesTwo : BoolTrait → Bool
  | IsAssignableType => true
  | IsSwappableWithType => true
  | IsTriviallyAssignableType => true
  | IsNothrowAssignableType => true
  | IsNothrowSwappableWithType => true
  | ReferenceConstructsFromTemporary => true
  | ReferenceConvertsFromTemporary => true
  | IsSameType => true
  | IsBaseOfType => true
  | IsVirtualBaseOfType => true
  | IsConvertibleType => true
  | IsNothrowConvertibleType => true
  | IsLayoutCompatibleType => true
  | IsPointerInterconvertibleBaseOfType => true
  | IsInvocableRType => true
  | IsNothrowInvocableRType => true
  | _ => false

/-- The `consteval info` transformation functions of [meta.reflection.traits], each associated
with a class template of [meta.trans]. -/
inductive InfoTrait where
  /-- `remove_const`. -/
  | RemoveConst
  /-- `remove_volatile`. -/
  | RemoveVolatile
  /-- `remove_cv`. -/
  | RemoveCv
  /-- `add_const`. -/
  | AddConst
  /-- `add_volatile`. -/
  | AddVolatile
  /-- `add_cv`. -/
  | AddCv
  /-- `remove_reference`. -/
  | RemoveReference
  /-- `add_lvalue_reference`. -/
  | AddLvalueReference
  /-- `add_rvalue_reference`. -/
  | AddRvalueReference
  /-- `make_signed`. -/
  | MakeSigned
  /-- `make_unsigned`. -/
  | MakeUnsigned
  /-- `remove_extent`. -/
  | RemoveExtent
  /-- `remove_all_extents`. -/
  | RemoveAllExtents
  /-- `remove_pointer`. -/
  | RemovePointer
  /-- `add_pointer`. -/
  | AddPointer
  /-- `remove_cvref`. -/
  | RemoveCvref
  /-- `decay`. -/
  | Decay
  /-- `common_type`. -/
  | CommonType
  /-- `common_reference`. -/
  | CommonReference
  /-- `underlying_type`. -/
  | UnderlyingType
  /-- `invoke_result`. -/
  | InvokeResult
  /-- `unwrap_reference`. -/
  | UnwrapReference
  /-- `unwrap_ref_decay`. -/
  | UnwrapRefDecay deriving Repr, DecidableEq, Inhabited

/-- Whether the transformation takes a `reflection_range` of type arguments. -/
def InfoTrait.takesRange : InfoTrait → Bool
  | CommonType => true
  | CommonReference => true
  | InvokeResult => true
  | _ => false
/-- Whether the transformation takes an additional `info` parameter before the range. -/
def InfoTrait.takesInfo : InfoTrait → Bool
  | .InvokeResult => true
  | _ => false

/-- Facts about the program being translated that the reflection functions of
this unit query. Each field names the subclause that owns the concept. -/
structure Model where
  /-- Direct base class specifiers of a class, in `base-specifier-list` order
  ([class.derive]). -/
  baseSpecs : EntityId → List BaseSpec
  /-- Declarations in a class or namespace scope in declaration order,
  including implicitly-declared special members after all user-declared
  members ([class.mem.general], [special]). -/
  declarationsIn : Scope → List Declaration
  /-- The declarations of an entity or construct: for a function $F$, the
  declarations in $S(F)$ (ignoring explicit instantiations); for a function
  parameter, its declaration in each declaration of the function; for a
  direct base class relationship, the base-specifier in the definition of
  the derived class ([meta.reflection.annotation]/1). -/
  declarationsOf : Construct → List Declaration
  /-- For a declaration of a function, the annotations of each of its
  parameters ([dcl.attr.func]); `none` entries denote parameters without
  annotations. -/
  parameterAnnotations : Declaration → List (Option InfoList)
  /-- Enumerators of an enumeration type in declaration order ([dcl.enum]). -/
  enumeratorsOf : EntityId → List Info
  /-- Whether an entity is a closure type ([expr.prim.lambda.closure]). -/
  isClosureType : EntityId → Bool
  /-- Whether a class type is a complete type at a point ([class.mem.general]/7:
  the definition is reachable from the point or the point is in a
  complete-class context of the class). -/
  completeAt : EntityId → Point → Bool
  /-- Whether an enumeration type is defined by a declaration reachable from
  a point that does not occur within its `enum-specifier` ([meta.reflection]
  `is_enumerable_type`). -/
  enumerableAt : EntityId → Point → Bool
  /-- Whether a declaration is reachable from a point ([module.reach]). -/
  reachable : Declaration → Point → Bool
  /-- The point immediately following the `class-specifier` of the outermost
  class for which a point is in a complete-class context, if any
  ([class.mem.general]/7). -/
  afterCompleteClassContext : Point → Option Point
  /-- Whether a declaration precedes a point ([basic.lookup], [basic.scope.scope]). -/
  precedes : Declaration → Point → Bool
  /-- [class.access.base]: whether the class member `M` is accessible at a
  point whose immediate scope is `S` with designating class `D`, the effect of
  any `using-declaration` ([namespace.udecl]) being ignored. -/
  memberAccessibleAt : Info → EntityId → Info → Bool
  /-- [class.access.base]: whether the base class `B` of class `D` is
  accessible at a point whose immediate scope is `S`. -/
  baseAccessibleAt : EntityId → EntityId → Info → Bool
  /-- Whether a type is a structural type ([temp.param]). -/
  isStructuralType : QualType → Bool
  /-- Whether an object of type `T` is copy-constructible
  ([concept.copyconstructible], `is_copy_constructible_v`). -/
  isCopyConstructible : QualType → Bool
  /-- Whether a type contains an undeduced placeholder type
  ([dcl.type.auto.deduct]). -/
  hasUndeducedPlaceholder : QualType → Bool
  /-- Whether the constraints of a function are satisfied ([temp.constr]). -/
  constraintsSatisfied : Info → Bool
  /-- Whether a function is a prospective destructor ([class.dtor]). -/
  isProspectiveDestructor : Info → Bool
  /-- Whether a function is the selected destructor of its class
  ([class.dtor]). -/
  isSelectedDestructor : Info → Bool
  /-- Template-argument-equivalence of reflections ([temp.type]). -/
  tae : Info → Info → Bool
  tae_refl : ∀ r, tae r r
  tae_symm : ∀ a b, tae a b → tae b a
  tae_trans : ∀ a b c, tae a b → tae b c → tae a c
  /-- `CHAR_BIT` ([cpp.replace]), the number of bits in the smallest object
  that is not a bit-field; at least 8. -/
  charBit : Nat
  charBit_pos : 8 ≤ charBit
  /-- `sizeof(T)` for an object type ([expr.sizeof]); at least 1. -/
  sizeof : CppType → Nat
  sizeof_pos : ∀ t, 0 < sizeof t
  /-- The alignment of the direct member subobject of a non-static data member
  within a complete object of its class ([meta.reflection.layout]/8). -/
  dataMemberAlignment : Construct → Nat
  /-- Whether two types are *similar* ([conv.qual]). -/
  similarTypes : CppType → CppType → Bool
  /-- `is_convertible_v<T, U>` ([conv.convert]). -/
  isConvertible : CppType → CppType → Bool
  /-- Whether a value of type `U` is convertible to a pointer of type `T`
  (`is_convertible_v<U, T>` for pointer and array to pointer conversions). -/
  valueConvertible : CppType → Value → CppType → Bool
  /-- Whether `Z<Args...>` is a valid template-id that does not name a
  function whose type contains an undeduced placeholder type
  ([meta.reflection.substitute]/2); `Z` is given by its entity. -/
  templateIdValid : EntityId → List Info → Bool
  /-- The constituent of a class value that is template-argument-equivalent
  to `v` ([meta.reflection.result]/3). -/
  taEquivalentObject : Value → Value
  /-- Whether the identifier spelled by a string is a valid identifier
  ([lex.name]). -/
  isValidIdentifier : String → Bool
  /-- Whether `v` is an alignment value ([basic.align]). -/
  isAlignmentValue : Int → Bool
  /-- [meta.reflection.traits]/3: `S::value` for the specialization `S` of the
  class template associated with a boolean trait; `throwsMetaException` models
  a `meta::exception` (Mandates violation, no member `value`, or `value` not
  a valid converted constant expression). -/
  boolTrait : BoolTrait → List Info → MetaResult Bool
  /-- [meta.reflection.traits]/3: `S::type` for a transformation trait;
  `throwsMetaException` when `S` has no member `type`. -/
  infoTrait : InfoTrait → List Info → MetaResult Info
  /-- `is_convertible_v<remove_reference_t<U>(*)[], remove_reference_t<T>(*)[]>`:
  only a qualification conversion is needed from `U` to `T`. -/
  qualificationConvertible : QualType → QualType → Bool
  /-- The alignment requirement of a type ([expr.alignof]). -/
  alignof : CppType → Nat
  /-- The alignment requirement of a variable or object ([basic.align]). -/
  entityAlignment : EntityId → Nat
  /-- Offset in bits from the beginning of a complete object of the type of
  `parent_of(r)` to the subobject represented by `r` ([meta.reflection.layout]/2);
  implementation-defined. -/
  offsetBits : Info → Option Int
  /-- Whether a variable is usable in constant expressions ([expr.const]). -/
  usableInConstantExpressions : EntityId → Bool
  /-- Whether an object's lifetime began within the core constant expression
  currently under evaluation ([expr.const]). -/
  lifetimeBeganInCurrentEvaluation : Info → Bool
  /-- Whether a reflection is usable as a template argument ([temp.arg]). -/
  usableAsTemplateArgument : Info → Bool
  /-- Whether the template-id `Z<A...>` is valid ([temp.names]); the
  reflection it denotes otherwise. -/
  instantiate : Info → List Info → Option Info
  /-- Whether a function's type contains an undeduced placeholder type. -/
  functionHasUndeducedPlaceholder : Info → Bool
  /-- Whether an object type is abstract ([class.abstract]). -/
  isAbstract : EntityId → Bool
  /-- Whether a value of type `T` is suitable as a constant template
  argument ([temp.arg.nontype]). -/
  suitableConstantTemplateArgument : QualType → Info → Bool
  /-- Whether a point is enclosed by a scope corresponding to a templated
  entity ([temp.dep.constexpr], [temp.pre]). -/
  enclosedByTemplatedEntity : Point → Bool
  /-- Access of a class member or unnamed bit-field reflection ([class.access.spec]). -/
  accessOf : Info → Access
  /-- Variant members of a class: the non-static data members of its nested
  anonymous unions ([class.union.anon], [class.mem.general]). -/
  variantMembers : EntityId → List Info
  /-- Every class of the program; bounds the depth of the base-class graph. -/
  allClasses : List EntityId
  /-- [meta.reflection.member.queries]/2: implementation-defined whether
  declarations of members of a closure type other than its function call
  operators are members-of-eligible. -/
  closureOtherMembersEligible : EntityId → Bool
  /-- The class in whose scope the entity a construct represents is declared
  ([class.member]); for constructs carrying their owner (`ownerOf?`) this is
  the owner, for types, aliases and templates it is determined by their
  declarations. -/
  memberOwner : Construct → Option EntityId

/-- A model with every predicate false and every function empty: a starting
point for examples, which override the fields they exercise. -/
instance : Inhabited Model where
  default :=
    { baseSpecs := fun _ => []
      declarationsIn := fun _ => []
      declarationsOf := fun _ => []
      parameterAnnotations := fun _ => []
      enumeratorsOf := fun _ => []
      isClosureType := fun _ => false
      completeAt := fun _ _ => false
      enumerableAt := fun _ _ => false
      reachable := fun _ _ => false
      afterCompleteClassContext := fun _ => none
      precedes := fun _ _ => false
      memberAccessibleAt := fun _ _ _ => false
      baseAccessibleAt := fun _ _ _ => false
      isStructuralType := fun _ => false
      isCopyConstructible := fun _ => false
      hasUndeducedPlaceholder := fun _ => false
      constraintsSatisfied := fun _ => false
      isProspectiveDestructor := fun _ => false
      isSelectedDestructor := fun _ => false
      tae := fun _ _ => true
      tae_refl := fun _ => rfl
      tae_symm := fun _ _ h => h
      tae_trans := fun _ _ _ h₁ _ => h₁
      charBit := 8
      charBit_pos := Nat.le_refl 8
      sizeof := fun _ => 1
      sizeof_pos := fun _ => Nat.zero_lt_succ 0
      dataMemberAlignment := fun _ => 1
      similarTypes := fun _ _ => false
      isConvertible := fun _ _ => false
      valueConvertible := fun _ _ _ => false
      templateIdValid := fun _ _ => false
      taEquivalentObject := fun v => v
      isValidIdentifier := fun _ => false
      isAlignmentValue := fun _ => false
      boolTrait := fun _ _ => .ok false
      infoTrait := fun _ _ => .ok .null
      qualificationConvertible := fun _ _ => false
      alignof := fun _ => 1
      entityAlignment := fun _ => 1
      offsetBits := fun _ => none
      usableInConstantExpressions := fun _ => false
      lifetimeBeganInCurrentEvaluation := fun _ => false
      usableAsTemplateArgument := fun _ => false
      instantiate := fun _ _ => none
      functionHasUndeducedPlaceholder := fun _ => false
      isAbstract := fun _ => false
      suitableConstantTemplateArgument := fun _ _ => false
      enclosedByTemplatedEntity := fun _ => false
      accessOf := fun _ => .«private»
      variantMembers := fun _ => []
      allClasses := []
      closureOtherMembersEligible := fun _ => false
      memberOwner := Construct.ownerOf? }

namespace Model

/-- A class type is complete from some point in the evaluation context
([class.mem.general]/7). -/
def completeFromSomePoint (m : Model) (ec : EvalContext) (c : EntityId) : Bool :=
  ec.any (m.completeAt c)

/-- The class represented by `r` (after dealiasing) is complete from some
point in the evaluation context. -/
def completeClassFromSomePoint (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  match r.dealias.classId? with
  | some c => m.completeFromSomePoint ec c
  | none => false

/-- `is_complete_type(r)`: `dealias(r)` represents a class type complete from
some point in the evaluation context or an enumeration type enumerable from
some such point ([meta.reflection] `is_complete_type`). -/
def isCompleteType (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  match r.dealias.construct with
  | .type (.mk _ (.class_ c)) => m.completeFromSomePoint ec c
  | .type (.mk _ (.enum e)) => ec.any (m.enumerableAt e)
  | _ => false

/-- `is_enumerable_type(r)` ([meta.reflection] member queries). -/
def isEnumerableType (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  match r.dealias.construct with
  | .type (.mk _ (.enum e)) => ec.any (m.enumerableAt e)
  | .type (.mk _ (.class_ c)) => m.completeFromSomePoint ec c
  | _ => false

/-- The parent reflection of `r` according to the declarations of the
program ([meta.reflection.queries] `parent_of`); for constructs without an
owner in `memberOwner` it is `Info.parentOf`. -/
def parentOf (m : Model) (r : Info) : Info :=
  match m.memberOwner r.construct with
  | some o => ⟨.type (.unqual (.class_ o))⟩
  | none => Info.parentOf r

/-- `r` represents a class member ([meta.reflection.queries] `is_class_member`):
its entity is declared in class scope. -/
def isClassMember (m : Model) (r : Info) : Bool := (m.memberOwner r.construct).isSome

/-- [meta.reflection.access.queries]/1 `PARENT-CLS(r)`: if `parent_of(r)`
represents a class `C`, then `C`; otherwise `PARENT-CLS(parent_of(r))`. -/
def parentCls (m : Model) (r : Info) : Info :=
  if (m.parentOf r).dealias.classId?.isSome then m.parentOf r
  else if (m.parentOf (m.parentOf r)).dealias.classId?.isSome then m.parentOf (m.parentOf r)
  else Info.null

/-- All points of the evaluation context at which a declaration is
reachable, or at the point following the `class-specifier` of the outermost
class for which that point is in a complete-class context. -/
def reachableFromContext (m : Model) (ec : EvalContext) (d : Declaration) : Bool :=
  ec.any fun P => m.reachable d P || (match m.afterCompleteClassContext P with
    | some Q => m.reachable d Q
    | none => false)

end Model

end CppStd.Meta.Part04
