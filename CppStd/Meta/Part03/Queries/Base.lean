import CppStd.Meta.Part03.Model

/-!
# Common vocabulary for [meta.reflection.queries]

Every query of [meta.reflection.queries] takes a reflection and, for those
whose result depends on the evaluation context ([intro.execution],
[basic.def]), the context. In this model a query is a function

`Program → EvalContext → Reflection → Option α`

where `none` is the outcome "throws `meta::exception`" (see
`CppStd.Meta.Part03.Result.exceptionOfOption`, which turns it into the exception
object required by [meta.syn]/2).

This file defines the common projections: the entity a reflection represents,
`dealias`-style underlying entities, the type a reflection represents, the
declared scope, name and linkage of an entity, and the pieces of a function
type that several queries inspect.
-/

namespace CppStd.Meta.Part03

/-! ### Entities -/

/-- The entity represented by `r`, if `r` represents an entity: a declared
entity, or the specialization (instantiated declaration, [temp.inst]) of a
template. Aliases are not stripped (`dealias` does that). -/
def Program.representedEntity? (P : Program) : Reflection → Option Entity
  | .entity id => P.entity? id
  | .specialization templ args => Option.bind (P.instantiate templ args) P.entity?
  | _ => none

/-- The identity of the entity represented by `r`, if any. -/
def Program.representedEntityId? (P : Program) : Reflection → Option EntityId
  | .entity id => some id
  | .specialization templ args => P.instantiate templ args
  | _ => none

/-- The function represented by `r`, if `r` represents a function (a
declared one or a specialization of a function template). -/
def Program.function? (P : Program) (r : Reflection) : Option Function :=
  match P.representedEntity? r with
  | some (.function f) => some f
  | _ => none

/-- The variable represented by `r`, if any. -/
def Program.variable? (P : Program) (r : Reflection) : Option Variable :=
  match P.representedEntity? r with
  | some (.variable v) => some v
  | _ => none

/-- The non-static data member represented by `r`, if any. -/
def Program.dataMember? (P : Program) (r : Reflection) : Option DataMember :=
  match P.representedEntity? r with
  | some (.dataMember m) => some m
  | _ => none

/-- The target scope of a declaration of the entity: the scope in which the
entity is declared ([basic.scope]), i.e. the innermost scope enclosing the
locus of its declaration. -/
def Entity.declaredScope : Entity → Scope
  | .variable v => v.scope
  | .function f => f.scope
  | .namespace _ _ p => p
  | .typeAlias _ _ s _ => s
  | .namespaceAlias _ _ s => s
  | .enumerator _ _ s => s
  | .dataMember m => m.scope
  | .structuredBinding _ => .global
  | .template _ _ _ s => s
  | .concept _ s => s
  | .class_ c => c.scope
  | .enum_ e => e.scope

/-- The identifier introduced by the declaration of the entity, if it has
one. -/
def Entity.identifier? : Entity → Option String
  | .variable v => v.name
  | .function f => f.name
  | .typeAlias n _ _ _ => n
  | .namespaceAlias n _ _ => n
  | .enumerator n _ _ => n
  | .dataMember m => m.name
  | .class_ c => c.name
  | .enum_ e => e.name
  | .namespace g _ _ => if g then some "" else none
  | .structuredBinding _ => none
  | .template n _ _ _ => n
  | .concept n _ => n

/-- Linkage of the entity's name ([basic.link]); `none` if the name has no
linkage or the entity has no name. -/
def Entity.nameLinkage? : Entity → Option Linkage
  | .variable v => v.nameLinkage
  | .function f => f.nameLinkage
  | .namespace _ l _ => l
  | .template _ _ l _ => l
  | .class_ c => c.nameLinkage
  | .enum_ e => e.nameLinkage
  | .typeAlias _ _ _ _ | .namespaceAlias _ _ _ | .enumerator _ _ _
  | .dataMember _ | .structuredBinding _ | .concept _ _ => none

/-- Whether the entity is a namespace (the global namespace included). -/
def Entity.isNamespace : Entity → Bool
  | .namespace _ _ _ => true
  | _ => false

/-- Whether the entity is a namespace alias. -/
def Entity.isNamespaceAlias : Entity → Bool
  | .namespaceAlias _ _ _ => true
  | _ => false

/-- Whether the entity is a type alias ([dcl.typedef]); a specialization of
an alias template is one. -/
def Entity.isTypeAlias : Entity → Bool
  | .typeAlias _ _ _ _ => true
  | _ => false

/-- Whether the entity is a class type ([class]); a specialization of a
class template is one. -/
def Entity.isClass : Entity → Bool
  | .class_ _ => true
  | _ => false

/-- Whether the entity is an enumeration type. -/
def Entity.isEnum : Entity → Bool
  | .enum_ _ => true
  | _ => false

/-- Whether the entity is a template ([temp]). -/
def Entity.isTemplate : Entity → Bool
  | .template _ _ _ _ => true
  | _ => false

/-- Whether the entity is a concept ([temp.concept]). -/
def Entity.isConcept : Entity → Bool
  | .concept _ _ => true
  | _ => false

/-- Whether the entity is a structured binding ([dcl.struct.bind]). -/
def Entity.isStructuredBinding : Entity → Bool
  | .structuredBinding _ => true
  | _ => false

/-- Whether the scope is a class scope ([basic.scope.class]). -/
def Scope.isClassScope : Scope → Bool
  | .class_ _ _ _ => true
  | _ => false

/-- Whether the entity is a class member: declared in a class scope
([basic.scope.class]). -/
def Entity.isClassMember (e : Entity) : Bool := e.declaredScope.isClassScope

theorem Entity.isClassMember_dataMember (m : DataMember) : Entity.isClassMember (.dataMember m) = m.scope.isClassScope := rfl

/-- Whether the entity is a namespace member: declared in a namespace scope
([basic.scope.ns]). -/
def Entity.isNamespaceMember (e : Entity) : Bool :=
  match e.declaredScope with
  | .namespace _ _ => true
  | _ => false

/-- Whether the entity has a typedef name for linkage purposes
([dcl.typedef]): a class or enumeration with such a name. -/
def Entity.hasTypedefNameForLinkage : Entity → Bool
  | .class_ c => c.typedefName.isSome
  | .enum_ e => e.typedefName.isSome
  | _ => false

/-- The typedef name for linkage purposes of the entity, if any. -/
def Entity.typedefNameForLinkage? : Entity → Option String
  | .class_ c => c.typedefName
  | .enum_ e => e.typedefName
  | _ => none

/-! ### `dealias` -/

/-- [meta.reflection.queries] `dealias(r)`: if `r` represents an entity, a
reflection representing the underlying entity of what `r` represents;
otherwise `r`. Only type aliases ([dcl.typedef], including specializations
of alias templates) have an underlying entity different from themselves. -/
def Program.dealias (P : Program) : Reflection → Reflection
  | .entity id =>
      match P.entity? id with
      | some (.typeAlias _ underlying _ _) => underlying
      | _ => .entity id
  | .specialization templ args =>
      match P.instantiate templ args >>= P.entity? with
      | some (.typeAlias _ underlying _ _) => underlying
      | _ => .specialization templ args
  | r => r

/-- `dealias` fixes a reflection that is not an alias. -/
theorem Program.dealias_of_notAlias (P : Program) (r : Reflection)
    (h₁ : ∀ id e, r = .entity id → P.entity? id = some e → e.isTypeAlias = false)
    (h₂ : ∀ templ args e, r = .specialization templ args →
      (P.instantiate templ args >>= P.entity?) = some e → e.isTypeAlias = false) :
    P.dealias r = r := by
  cases r with
  | entity id =>
      cases he : P.entity? id with
      | none => simp only [Program.dealias, he]
      | some e =>
          have hf := h₁ id e rfl he
          cases e with
          | typeAlias _ _ _ _ => simp [Entity.isTypeAlias] at hf
          | _ => simp only [Program.dealias, he]
  | specialization templ args =>
      cases he : (P.instantiate templ args >>= P.entity?) with
      | none => simp only [Program.dealias, he]
      | some e =>
          have hf := h₂ templ args e rfl he
          cases e with
          | typeAlias _ _ _ _ => simp [Entity.isTypeAlias] at hf
          | _ => simp only [Program.dealias, he]
  | value _ _ | object _ | type_ _ | base _ _ | unnamedBitField _ _ _
  | dataMemberDescription _ | parameter _ _ | paramVariable _ _
  | annotation _ | implSpecific _ => rfl

/-- [dcl.typedef]: the underlying entity of a type alias is a type, not
another alias: `dealias` fixes the underlying reflection of every alias. -/
def Program.NoAliasChains (P : Program) : Prop :=
  (∀ id n u s sp, P.entity? id = some (.typeAlias n u s sp) → P.dealias u = u) ∧
    ∀ templ args n u s sp, (P.instantiate templ args >>= P.entity?) = some (.typeAlias n u s sp) →
      P.dealias u = u

/-- `dealias` is idempotent: the underlying entity of an alias is never an
alias, and no other reflection changes. -/
theorem Program.dealias_idem (P : Program) (h : P.NoAliasChains) (r : Reflection) :
    P.dealias (P.dealias r) = P.dealias r := by
  have main : ∀ r' u, P.dealias r' = u → P.dealias u = u → P.dealias (P.dealias r') = P.dealias r' := by
    intro r' u h₁ h₂; rw [h₁, h₂]
  cases r with
  | entity id =>
      cases he : P.entity? id with
      | none => simp only [Program.dealias, he]
      | some e =>
          cases e with
          | typeAlias n underlying s sp =>
              refine main _ underlying ?_ (h.1 id n underlying s sp he)
              simp only [Program.dealias, he]
          | _ => simp only [Program.dealias, he]
  | specialization templ args =>
      cases he : (P.instantiate templ args >>= P.entity?) with
      | none => simp only [Program.dealias, he]
      | some e =>
          cases e with
          | typeAlias n underlying s sp =>
              refine main _ underlying ?_ (h.2 templ args n underlying s sp he)
              simp only [Program.dealias, he]
          | _ => simp only [Program.dealias, he]
  | value _ _ | object _ | type_ _ | base _ _ | unnamedBitField _ _ _
  | dataMemberDescription _ | parameter _ _ | paramVariable _ _
  | annotation _ | implSpecific _ => rfl

/-- Example of [meta.reflection.queries] `dealias`: `using X = int; using Y = X;`
then `dealias(^^X)` and `dealias(^^Y)` are both `^^int`. -/
example (P : Program) (X Y : EntityId)
    (hX : P.entity? X = some (.typeAlias (some "X") (.type_ (.unqual (CppType.fundamental .int))) .global none))
    (hY : P.entity? Y = some (.typeAlias (some "Y") (.type_ (.unqual (CppType.fundamental .int))) .global none)) :
    P.dealias (.entity X) = .type_ (QualType.unqual (CppType.fundamental .int)) ∧
      P.dealias (.entity Y) = .type_ (QualType.unqual (CppType.fundamental .int)) ∧
      P.dealias (.type_ (QualType.unqual (CppType.fundamental .int))) =
        .type_ (QualType.unqual (CppType.fundamental .int)) := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [Program.dealias, hX]
  · simp only [Program.dealias, hY]

/-- `dealias` leaves values, objects, types, ... unchanged. -/
theorem Program.dealias_type (P : Program) (q : QualType) : P.dealias (.type_ q) = .type_ q := rfl

/-! ### Types -/

/-- The type that `r` represents, when `r` represents a type: a type
reflection, or an entity that is a class type, an enumeration type, or
(after `dealias`) a type alias. `none` if `r` represents no type. -/
def Program.typeQualType? (P : Program) (r : Reflection) : Option QualType :=
  match r with
  | .type_ q => some q
  | .entity id =>
      match P.entity? id with
      | some (.class_ _) => some (.mk {} (.class_ id))
      | some (.enum_ _) => some (.mk {} (.enum id))
      | _ => none
  | .specialization templ args =>
      match P.instantiate templ args with
      | some id =>
          match P.entity? id with
          | some (.class_ _) => some (.mk {} (.class_ id))
          | some (.enum_ _) => some (.mk {} (.enum id))
          | _ => none
      | none => none
  | _ => none

/-- The type of a function type: its parameter-type-list ([dcl.fct]). -/
def Function.paramTypes (f : Function) : List QualType :=
  match f.ty with
  | .function _ ps _ _ _ _ => ps
  | _ => []

/-- The return type of a function type. -/
def Function.returnType? (f : Function) : Option QualType :=
  match f.ty with
  | .function ret _ _ _ _ _ => some ret
  | _ => none

/-- Whether the function type is that of a vararg function. -/
def Function.isVararg (f : Function) : Bool :=
  match f.ty with
  | .function _ _ v _ _ _ => v
  | _ => false

/-- The cv-qualifier-seq of the function type ([dcl.fct]). -/
def Function.cvOf (f : Function) : CV :=
  match f.ty with
  | .function _ _ _ c _ _ => c
  | _ => {}

/-- The ref-qualifier of the function type ([dcl.fct]). -/
def Function.refQualifier (f : Function) : RefQualifier :=
  match f.ty with
  | .function _ _ _ _ r _ => r
  | _ => none

/-- Whether the function type is `noexcept`. -/
def Function.isNoexceptType (f : Function) : Bool :=
  match f.ty with
  | .function _ _ _ _ _ n => n
  | _ => false

/-- The type that a type reflection or a function/function type reflection
represents, for the queries whose argument is a type: `none` unless `r`
represents a type (after `dealias`). -/
def Program.dealiasedType? (P : Program) (r : Reflection) : Option QualType :=
  P.typeQualType? (P.dealias r)

/-- The type of a parameter of a function reflection: the `i`-th type in
the parameter-type-list of the function represented by `fn`; `none` if `fn`
represents no function or there is no `i`-th parameter. -/
def Program.parameterType? (P : Program) (fn : Reflection) (i : Nat) : Option QualType :=
  match P.function? fn with
  | some f => f.paramTypes[i]?
  | none => none

/-- Whether `fn` represents a function with an `i`-th parameter. -/
def Program.isParameterOf (P : Program) (fn : Reflection) (i : Nat) : Bool :=
  (P.parameterType? fn i).isSome

/-! ### Values -/

/-- The value of what `r` represents, when it has one that is usable in a
constant expression: a value, an object, or a variable's object. -/
def Program.value? (P : Program) : Reflection → Option Value
  | .value _ v => some v
  | .object o => o.value
  | .annotation u => value? P u
  | .entity id =>
      match P.entity? id with
      | some (.variable v) => (v.object <|> v.refersTo).bind (·.value)
      | _ => none
  | .specialization templ args =>
      match P.instantiate templ args >>= P.entity? with
      | some (.variable v) => (v.object <|> v.refersTo).bind (·.value)
      | _ => none
  | _ => none

/-- The object that `r` represents, when `r` represents an object or a
variable that declares or refers to one. -/
def Program.object? (P : Program) : Reflection → Option Object
  | .object o => some o
  | .entity id =>
      match P.entity? id with
      | some (.variable v) => v.object <|> v.refersTo
      | _ => none
  | .specialization templ args =>
      match P.instantiate templ args >>= P.entity? with
      | some (.variable v) => v.object <|> v.refersTo
      | _ => none
  | _ => none

/-! ### Reachability -/

/-- Whether some point `p` of the evaluation context satisfies `q`. -/
def EvalContext.anyPoint (C : EvalContext) (q : Point → Bool) : Bool :=
  C.points.any q

end CppStd.Meta.Part03
