import CppStd.Meta.Part03.Queries.Base

/-!
# [meta.reflection.queries]: types, values and objects

The queries `has-type`, `type_of`, `object_of`, `constant_of`, the
cv- and ref-qualification queries, completeness and enumerability, storage
duration and linkage. Each is a function of the program (and, where the
draft speaks of the evaluation context, of an `EvalContext`); `none` is the
outcome "throws `meta::exception`".
-/

namespace CppStd.Meta.Part03

/-! ### `has-type` and `type_of` -/

/-- Whether the kind of function is a constructor (of any kind) or a
destructor: such functions have no `type_of` ([meta.reflection.queries]). -/
def FunctionKind.isConstructorOrDestructor : FunctionKind → Bool
  | .constructor | .defaultConstructor | .copyConstructor | .moveConstructor
  | .destructor => true
  | _ => false

/-- Whether `id` is an enumeration type entity. In a well-formed program
an enumerator is always declared by an `enum-specifier` of an enumeration
type, so this holds for every `r` of the form `Reflection.enumerator`. -/
def Program.isEnumerationEntity (P : Program) (id : EntityId) : Bool :=
  match P.entity? id with
  | some (.enum_ _) => true
  | _ => false

/-- The exposition-only `has-type(r)`: `true` if `r` represents a value,
annotation, object, variable, function whose type does not contain an
undeduced placeholder type and that is not a constructor or destructor,
enumerator, non-static data member, unnamed bit-field, direct base class
relationship, data member description, or function parameter; otherwise
`false`. (An enumerator whose enumeration is not an enumeration type
entity, which cannot occur in a well-formed program, has no type.) -/
def Program.hasType (P : Program) : Reflection → Bool
  | .value _ _ | .object _ | .annotation _ | .base _ _ | .dataMemberDescription _
  | .unnamedBitField _ _ _ => true
  | .parameter fn i => P.isParameterOf fn i
  | .paramVariable fn i => P.isParameterOf fn i
  | .entity id =>
      match P.entity? id with
      | some (.variable _) => true
      | some (.function f) => !f.hasPlaceholder && !f.kind.isConstructorOrDestructor
      | some (.dataMember _) => true
      | some (.enumerator _ enum _) => P.isEnumerationEntity enum
      | _ => false
  | .specialization templ args =>
      match Option.bind (P.instantiate templ args) P.entity? with
      | some (.variable _) => true
      | some (.function f) => !f.hasPlaceholder && !f.kind.isConstructorOrDestructor
      | some (.dataMember _) => true
      | some (.enumerator _ enum _) => P.isEnumerationEntity enum
      | _ => false
  | .type_ _ | .implSpecific _ => false

/-- The type of an enumerator `N` of an enumeration `E` whose entity is
`enumId` ([meta.reflection.queries] `type_of`): if `E` is defined by a
declaration reachable from a point of the evaluation context that does not
occur within an `enum-specifier` of that declaration, a reflection of `E`;
otherwise a reflection of the type of `N` prior to the closing brace of the
`enum-specifier` ([dcl.enum]). -/
def Program.enumeratorTypeOf (_P : Program) (C : EvalContext) (enumId : EntityId)
    (e : Enum) : Reflection :=
  if C.anyPoint (fun p => enumId ∈ p.reachableEntities && p.inEnumSpecifier != some enumId) then
    .entity enumId
  else
    .type_ e.enumeratorTypeInSpecifier

/-- The type of the entity represented by `r`, when `has-type(r)` holds
for it: the common part of `type_of` for declared entities and for
specializations. -/
def Program.typeOfEntity (P : Program) (C : EvalContext) : Entity → Option Reflection
  | .variable v => some (.type_ v.ty)
  | .function f =>
      if !f.hasPlaceholder && !f.kind.isConstructorOrDestructor then some (.type_ (.mk {} f.ty))
      else none
  | .dataMember m => some (.type_ m.ty)
  | .enumerator _ enumId _ =>
      match P.entity? enumId with
      | some (.enum_ e) => some (P.enumeratorTypeOf C enumId e)
      | _ => none
  | _ => none

/-- [meta.reflection.queries] `type_of(r)`: the `i`-th type in the
parameter-type-list of `F` for the `i`-th parameter of a function `F`;
the type of what is represented by `r` for a value, object, variable,
function, non-static data member or unnamed bit-field; `type_of(constant_of(r))`
for an annotation; the type of an enumerator as above; `B` for a direct
base class relationship `(D, B)`; `T` for a data member description
`(T, N, A, W, NUA, ANN)`. -/
def Program.typeOf (P : Program) (C : EvalContext) : Reflection → Option Reflection
  | .value ty _ => some (.type_ ty)
  | .object o => some (.type_ o.ty)
  | .unnamedBitField _ _ ty => some (.type_ ty)
  | .annotation u => typeOf P C u
  | .base _ b => some (.type_ b.base)
  | .dataMemberDescription d => some (.type_ d.T)
  | .parameter fn i | .paramVariable fn i => (P.parameterType? fn i).map (fun q => .type_ q)
  | .entity id => Option.bind (P.entity? id) (P.typeOfEntity C)
  | .specialization templ args =>
      Option.bind (Option.bind (P.instantiate templ args) P.entity?) (P.typeOfEntity C)
  | .type_ _ | .implSpecific _ => none

theorem Program.hasType_isParameter (P : Program) (fn : Reflection) (i : Nat) :
    P.hasType (.parameter fn i) = P.isParameterOf fn i := rfl

/-- Every annotation occurring in `r` has an underlying constant that
represents a value or object, hence has a type ([meta.reflection.annotation]). -/
def Reflection.annotationsTyped (P : Program) (C : EvalContext) : Reflection → Prop
  | .annotation u => ∃ t, P.typeOf C u = some t ∧ Reflection.annotationsTyped P C u
  | .parameter fn _ | .paramVariable fn _ => Reflection.annotationsTyped P C fn
  | _ => True

theorem Reflection.annotationsTyped_typeOf (P : Program) (C : EvalContext) {r : Reflection}
    (h : r.annotationsTyped P C) {u : Reflection} (hr : r = .annotation u) : (P.typeOf C u).isSome = true := by
  subst hr
  obtain ⟨t, ht, _⟩ := h
  rw [ht]
  rfl

/-- For a declared or instantiated entity, `has-type` and `type_of` agree. -/
theorem Program.hasType_iff_typeOf_entity (P : Program) (C : EvalContext) (e : Entity) :
    (match e with
      | .variable _ => true
      | .function f => !f.hasPlaceholder && !f.kind.isConstructorOrDestructor
      | .dataMember _ => true
      | .enumerator _ enum _ => P.isEnumerationEntity enum
      | _ => false) = (P.typeOfEntity C e).isSome := by
  cases e with
  | «variable» v => rfl
  | «function» f =>
      simp only [Program.typeOfEntity]
      cases h : (!f.hasPlaceholder && !f.kind.isConstructorOrDestructor) <;> simp
  | «namespace» g l p => rfl
  | «typeAlias» n u s sp => rfl
  | «namespaceAlias» n t s => rfl
  | «enumerator» n enumId s =>
      simp only [Program.typeOfEntity, Program.isEnumerationEntity]
      cases he₂ : P.entity? enumId with
      | none => rfl
      | some e₂ =>
          cases e₂ with
          | «enum_» e => simp only [Option.isSome_some]
          | _ => rfl
  | «dataMember» m => rfl
  | «structuredBinding» b => rfl
  | «template» n k l s => rfl
  | «concept» n s => rfl
  | «class_» c => rfl
  | «enum_» e => rfl

/-- `has-type(r)` holds exactly when `type_of(r)` does not throw: the list
of [meta.reflection.queries] and the `Returns` clause of `type_of` agree
(for annotations, provided every annotation has a typed underlying
constant, as [meta.reflection.annotation] guarantees). -/
theorem Program.hasType_iff_typeOf (P : Program) (C : EvalContext) (r : Reflection)
    (hw : r.annotationsTyped P C) : P.hasType r = (P.typeOf C r).isSome := by
  induction r with
  | value ty v => rfl
  | object o => rfl
  | type_ q => rfl
  | base d b => rfl
  | unnamedBitField o w ty => rfl
  | dataMemberDescription d => rfl
  | implSpecific i => rfl
  | annotation u ih =>
      have ht := Reflection.annotationsTyped_typeOf P C hw rfl
      simp only [Program.hasType, Program.typeOf, ht]
  | parameter fn i ih =>
      simp only [Program.hasType, Program.typeOf, Program.isParameterOf, Program.parameterType?]
      cases hf : P.function? fn with
      | none => rfl
      | some f => cases hq : f.paramTypes[i]? <;> simp [hq]
  | paramVariable fn i ih =>
      simp only [Program.hasType, Program.typeOf, Program.isParameterOf, Program.parameterType?]
      cases hf : P.function? fn with
      | none => rfl
      | some f => cases hq : f.paramTypes[i]? <;> simp [hq]
  | entity id =>
      simp only [Program.hasType, Program.typeOf]
      cases he : P.entity? id with
      | none => rfl
      | some e =>
          cases e <;> simp only [Option.bind_some, Program.typeOfEntity, Program.isEnumerationEntity]
          all_goals (try split) <;> simp_all
  | specialization templ args =>
      simp only [Program.hasType, Program.typeOf]
      cases he : Option.bind (P.instantiate templ args) P.entity? with
      | none => rfl
      | some e =>
          rw [Option.bind_some]
          cases e <;> simp only [ Program.typeOfEntity, Program.isEnumerationEntity]
          all_goals (try split) <;> simp_all

/-- [meta.reflection.queries] `type_of`, `Throws`: `meta::exception` unless
`has-type(r)`; with the contract of [meta.syn]/2, the thrown exception
reports the function and the call site. -/
theorem Program.typeOf_throws_iff (P : Program) (C : EvalContext) (r : Reflection)
    (hw : r.annotationsTyped P C) : P.typeOf C r = none ↔ P.hasType r = false := by
  rw [Program.hasType_iff_typeOf P C r hw]
  cases P.typeOf C r with
  | none => simp
  | some a => simp

/-- A type has no type: `type_of(^^int)` throws. -/
example (P : Program) (C : EvalContext) :
    P.hasType (.type_ (.unqual (CppType.fundamental .int))) = false ∧
      P.typeOf C (.type_ (.unqual (CppType.fundamental .int))) = none := ⟨rfl, rfl⟩

/-- `type_of` of a parameter is the parameter's type in the
parameter-type-list; there is no second parameter. -/
example (P : Program) (C : EvalContext) (f : Function)
    (hf : f.ty = .function (.unqual (CppType.fundamental .void))
      [.unqual (CppType.fundamental .int)] false {} none false)
    (he : P.entity? ⟨3⟩ = some (.function f)) :
    P.typeOf C (.parameter (.entity ⟨3⟩) 0) = some (.type_ (.unqual (CppType.fundamental .int))) ∧
      P.typeOf C (.parameter (.entity ⟨3⟩) 1) = none := by
  simp only [Program.typeOf, Program.parameterType?, Program.function?, Program.representedEntity?,
    he, Function.paramTypes, hf, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
    List.getElem?_nil, Option.map_none]
  exact ⟨trivial, trivial⟩

/-- [meta.reflection.queries] `object_of`, `Throws`: `r` represents an
object with static storage duration, or a variable that declares or refers
to such an object, and if that variable is a reference `R`, either `R` is
usable in constant expressions ([expr.const.init]) or the lifetime of `R`
began within the core constant expression currently under evaluation. -/
def Program.objectOfVariable (v : Variable) : Option Reflection :=
  match v.object, v.refersTo with
  | some o, _ => if o.storage == .static then some (.object o) else none
  | none, some o =>
      if o.storage == .static && (o.usableInConstExpr || o.lifetimeBeganInExpr) then some (.object o)
      else none
  | none, none => none

/-- [meta.reflection.queries] `object_of(r)`: `r` if `r` represents an
object; otherwise, if `r` represents a reference, a reflection of the object
referred to by that reference; otherwise `r` represents a variable and the
result is a reflection of the object declared by that variable. -/
def Program.objectOf (P : Program) : Reflection → Option Reflection
  | .object o => if o.storage == .static then some (.object o) else none
  | .entity id =>
      match P.entity? id with
      | some (.variable v) => objectOfVariable v
      | _ => none
  | .specialization templ args =>
      match P.instantiate templ args >>= P.entity? with
      | some (.variable v) => objectOfVariable v
      | _ => none
  | _ => none

/-- Example of [meta.reflection.queries] `object_of`: `int x; int& y = x;`
then `^^x != ^^y` but `object_of(^^x) == object_of(^^y)`. -/
example (P : Program) (x y : EntityId) (o : Object) (ho : o.storage = .static)
    (hu : o.usableInConstExpr = true)
    (hx : P.entity? x = some (.variable { name := some "x", ty := QualType.unqual (CppType.fundamental .int), object := some o }))
    (hy : P.entity? y = some (.variable {
        name := some "y", ty := .mk CV.none (.reference .lvalue (.unqual (CppType.fundamental .int))), refersTo := some o })) (hxy : x ≠ y) :
    (.entity x : Reflection) ≠ .entity y ∧ P.objectOf (.entity x) = some (.object o) ∧
      P.objectOf (.entity y) = some (.object o) ∧ P.objectOf (.object o) = some (.object o) := by
  refine ⟨fun h => hxy (Reflection.entity.inj h), ?_, ?_, ?_⟩
  · simp [Program.objectOf, hx, Program.objectOfVariable, ho]
  · simp only [Program.objectOf, hy, Program.objectOfVariable, ho]
    simp [hu]
  · simp [Program.objectOf, ho]

/-- An object with automatic storage duration is not a valid argument:
`object_of` throws. -/
example (o : Object) (ho : o.storage = .automatic) : ({} : Program).objectOf (.object o) = none := by
  simp [Program.objectOf, ho]

/-! ### `constant_of` -/

/-- The template parameter object ([temp.param]) representing the constant
value `v` of type `q`: what `reflect_constant` ([meta.reflection.result])
returns for a class type, and what `reflect_constant_array` returns for an
array type (then potentially non-unique, [meta.define.static]/18). Its
identity is derived from the value only: two such objects with the same
value are the same object. -/
def templateParameterObjectOf (q : QualType) (v : Value) : Object where
  id := 1000003 * (v.hash + 1)
  ty := q.addCV CV.c
  storage := .static
  usableInConstExpr := true
  value := some v
  isTemplateParameterObject := true
  potentiallyNonUnique := q.ty.isArray

theorem templateParameterObjectOf_isTPO (q : QualType) (v : Value) :
    (templateParameterObjectOf q v).isTemplateParameterObject = true := rfl

theorem templateParameterObjectOf_value (q : QualType) (v : Value) :
    (templateParameterObjectOf q v).value = some v := rfl

theorem templateParameterObjectOf_congr (q : QualType) (v₁ v₂ : Value) (h : v₁ = v₂) :
    templateParameterObjectOf q v₁ = templateParameterObjectOf q v₂ := by rw [h]

/-- [meta.reflection.queries] `constant_of(r)` is equivalent to:
```
if constexpr (is_annotation(R)) return C;                        // the underlying constant
else if constexpr (is_array_type(type_of(R))) return reflect_constant_array([: R :]);
else if constexpr (is_function_type(type_of(R))) return reflect_function([: R :]);
else return reflect_constant([: R :]);
```
where `[: R :]` denotes the represented construct: its value is the value
of what `r` represents. `none` when `r` represents an annotation neither,
nor something whose splice is valid (it has no constant value). -/
def Program.constantOf (P : Program) (C : EvalContext) : Reflection → Option Reflection
  | .annotation u => some u
  | r =>
      match P.typeOf C r, P.value? r with
      | some (.type_ q), some v =>
          if q.ty.isArray then some (.object (templateParameterObjectOf q v))
          else if q.ty.isFunction then if P.function? r |>.isSome then some r else none
          else if q.ty.isClass then some (.object (templateParameterObjectOf q v))
          else some (.value q v)
      | _, _ => none

/-- The underlying constant of an annotation. -/
theorem Program.constantOf_annotation (P : Program) (C : EvalContext) (u : Reflection) :
    P.constantOf C (.annotation u) = some u := rfl

/-- Example of [meta.reflection.queries] `constant_of`: for `constexpr int x = 0;
constexpr int y = 0;` the variables have different reflections but
`constant_of` of each is the value `0`, equal to `reflect_constant(0)`. -/
example (P : Program) (C : EvalContext) (x y : EntityId) (o₁ o₂ : Object) (hxy : x ≠ y)
    (ho₁ : o₁.value = some (Value.int 0)) (ho₂ : o₂.value = some (Value.int 0))
    (hx : P.entity? x = some (.variable { ty := .mk CV.c (CppType.fundamental .int), object := some o₁ }))
    (hy : P.entity? y = some (.variable { ty := .mk CV.c (CppType.fundamental .int), object := some o₂ })) :
    (.entity x : Reflection) ≠ .entity y ∧
      P.constantOf C (.entity x) = P.constantOf C (.entity y) ∧
      P.constantOf C (.entity x) = some (.value (.mk CV.c (CppType.fundamental .int)) (Value.int 0)) := by
  refine ⟨fun h => hxy (Reflection.entity.inj h), ?_, ?_⟩
  · simp [Program.constantOf, Program.typeOf, hx, hy, Program.typeOfEntity, Program.value?, ho₁, ho₂,
      QualType.ty, CppType.isArray, CppType.isFunction, CppType.isClass]
  · simp [Program.constantOf, Program.typeOf, hx, Program.typeOfEntity, Program.value?, ho₁,
      QualType.ty, CppType.isArray, CppType.isFunction, CppType.isClass]

/-- Example, continued: for `struct S { int m; }; constexpr S s{42};`
`constant_of(^^s)` is an object (the template parameter object) with the
same value as `s`, but a different object from `s`. -/
example (P : Program) (C : EvalContext) (S : EntityId) (s : EntityId) (o : Object)
    (_hs : P.entity? S = some (.class_ { name := some "S" }))
    (hsv : o.value = some (Value.aggregate S (ValueList.ofList [Value.int 42])) ∧ o.isTemplateParameterObject = false)
    (hoty : o.ty = QualType.mk CV.c (CppType.class_ S))
    (hx : P.entity? s = some (.variable { ty := .mk CV.c (.class_ S), object := some o })) :
    P.constantOf C (.entity s) = some (.object (templateParameterObjectOf (.mk CV.c (.class_ S))
        (Value.aggregate S (ValueList.ofList [Value.int 42])))) ∧
      P.constantOf C (.entity s) ≠ some (.object o) ∧
      P.constantOf C (.object o) = P.constantOf C (.entity s) := by
  obtain ⟨hsv, htpo⟩ := hsv
  have h₁ : P.constantOf C (.entity s) = some (.object (templateParameterObjectOf (QualType.mk CV.c (CppType.class_ S))
      (Value.aggregate S (ValueList.ofList [Value.int 42])))) := by
    simp [Program.constantOf, Program.typeOf, hx, Program.typeOfEntity, Program.value?, hsv, QualType.ty,
      CppType.isArray, CppType.isFunction, CppType.isClass]
  have h₂ : P.constantOf C (.object o) = some (.object (templateParameterObjectOf (QualType.mk CV.c (CppType.class_ S))
      (Value.aggregate S (ValueList.ofList [Value.int 42])))) := by
    simp [Program.constantOf, Program.typeOf, Program.value?, hsv, hoty, QualType.ty,
      CppType.isArray, CppType.isFunction, CppType.isClass]
  refine ⟨h₁, ?_, ?_⟩
  · intro h
    rw [h₁, Option.some.injEq] at h
    injection h with h'
    rw [← h', templateParameterObjectOf] at htpo
    simp at htpo
  · rw [h₂, h₁]

/-- `constant_of` of a local variable of automatic storage duration whose
lifetime has ended (the draft's `fn()` example) throws: it has no value. -/
example (P : Program) (C : EvalContext) (x : EntityId) :
    P.entity? x = some (.variable { ty := .unqual (CppType.fundamental .int) }) →
    P.constantOf C (.entity x) = none := by
  intro h
  simp only [Program.constantOf, Program.typeOf,   Program.value?, h]
  rfl

/-! ### cv- and ref-qualification -/

/-- The reflection `T` of [meta.reflection.queries] `is_const`, `is_volatile`,
`is_lvalue_reference_qualified` and `is_rvalue_reference_qualified`:
`type_of(r)` if `has-type(r)` is `true`, otherwise `dealias(r)`. -/
def Program.queriedType (P : Program) (C : EvalContext) (r : Reflection) : Reflection :=
  if P.hasType r then P.typeOf C r |>.getD r else P.dealias r

theorem Program.queriedType_hasType (P : Program) (C : EvalContext) (r : Reflection)
    (hw : r.annotationsTyped P C) (h : P.typeOf C r = some t) : P.queriedType C r = t := by
  rw [Program.queriedType, Program.hasType_iff_typeOf P C r hw, h]
  rfl

theorem Program.queriedType_notHasType (P : Program) (C : EvalContext) (r : Reflection)
    (h : P.hasType r = false) : P.queriedType C r = P.dealias r := by
  simp [Program.queriedType, h]

/-- The cv-qualifiers of the type that `T` represents, when `T` represents a
type; `none` otherwise. -/
def Program.cvOf (P : Program) (T : Reflection) : Option CV :=
  match P.typeQualType? T with
  | some (.mk _ (.function _ _ _ fcv _ _)) => some fcv
  | some (.mk cv _) => some cv
  | none => none

/-- [meta.reflection.queries] `is_const(r)`: `true` if `T` represents a const
type or a const-qualified function type; otherwise `false`. -/
def Program.isConst (P : Program) (C : EvalContext) (r : Reflection) : Bool :=
  match P.cvOf (P.queriedType C r) with
  | some cv => cv.const
  | none => false

/-- [meta.reflection.queries] `is_volatile(r)`. -/
def Program.isVolatile (P : Program) (C : EvalContext) (r : Reflection) : Bool :=
  match P.cvOf (P.queriedType C r) with
  | some cv => cv.volatile
  | none => false

/-- The ref-qualifier of the function type that `T` represents, if any. -/
def Program.refQualifierOf (P : Program) (T : Reflection) : RefQualifier :=
  match P.typeQualType? T with
  | some (.mk _ (.function _ _ _ _ r _)) => r
  | _ => none

/-- [meta.reflection.queries] `is_lvalue_reference_qualified(r)`: `true` if
`T` represents an lvalue-qualified function type; otherwise `false`. -/
def Program.isLvalueReferenceQualified (P : Program) (C : EvalContext) (r : Reflection) : Bool :=
  P.refQualifierOf (P.queriedType C r) == some .lvalue

/-- [meta.reflection.queries] `is_rvalue_reference_qualified(r)`. -/
def Program.isRvalueReferenceQualified (P : Program) (C : EvalContext) (r : Reflection) : Bool :=
  P.refQualifierOf (P.queriedType C r) == some .rvalue

/-- A function type that is both const and lvalue-qualified. -/
def lvalueRefFunctionType : CppType :=
  .function (.unqual (CppType.fundamental .void)) [] false CV.c (some .lvalue) false

example (P : Program) (C : EvalContext) :
    P.isConst C (.type_ (.unqual lvalueRefFunctionType)) = true ∧
      P.isLvalueReferenceQualified C (.type_ (.unqual lvalueRefFunctionType)) = true ∧
      P.isRvalueReferenceQualified C (.type_ (.unqual lvalueRefFunctionType)) = false ∧
      P.isVolatile C (.type_ (.unqual lvalueRefFunctionType)) = false := by
  simp [Program.isConst, Program.isLvalueReferenceQualified, Program.isRvalueReferenceQualified,
    Program.isVolatile, Program.queriedType, Program.hasType, Program.dealias, Program.cvOf,
    Program.typeQualType?, Program.refQualifierOf, lvalueRefFunctionType,  ]
  decide

/-- A cv-qualified function entity: `T` is `type_of(r)` (a function type),
so the qualifiers of the function type are queried, not those of `r`'s
declared type. -/
example (P : Program) (C : EvalContext) (f : EntityId)
    (hf : P.entity? f = some (.function { ty := lvalueRefFunctionType })) :
    P.isLvalueReferenceQualified C (.entity f) = true := by
  simp [Program.isLvalueReferenceQualified, Program.queriedType, Program.hasType, hf,
    FunctionKind.isConstructorOrDestructor, Program.typeOf, Program.typeOfEntity, Program.refQualifierOf,
    Program.typeQualType?, lvalueRefFunctionType]

/-- For a reflection with no type, `T` is `dealias(r)`: a cv-qualified
enumeration type is const. -/
example (P : Program) (C : EvalContext) (E : EntityId) (hE : P.entity? E = some (.enum_ { name := some "E" })) :
    P.isConst C (.type_ (.mk CV.c (.enum E))) = true ∧
      P.isConst C (.entity E) = false ∧ P.hasType (.entity E) = false := by
  simp [Program.isConst, Program.queriedType, Program.hasType,  hE,
     Program.dealias, Program.cvOf, Program.typeQualType?,  ]
  decide

/-! ### Completeness and enumerability -/

/-- Whether the type is complete at the point: class and enumeration types
are complete when their definitions are reachable ([basic.types], [basic.def]);
arrays, references and functions are complete when their component types
are; other compound and fundamental types are always complete. -/
def Point.completesType (p : Point) : QualType → Bool
  | .mk _ (.fundamental _) => true
  | .mk _ (.pointer _) => true
  | .mk _ (.memberPointer _ q) => p.completesType q
  | .mk _ (.reference _ q) => p.completesType q
  | .mk _ (.array e _) => p.completesType e
  | .mk _ (.function ret ps _ _ _ _) => p.completesType ret && ps.all p.completesType
  | .mk _ (.class_ id) => id ∈ p.complete
  | .mk _ (.enum id) => id ∈ p.complete

/-- [meta.reflection.queries] `is_complete_type(r)`: `true` if `r` represents
a type and there is some point in the evaluation context from which the type
represented by `dealias(r)` is not an incomplete type. -/
def Program.isCompleteType (P : Program) (C : EvalContext) (r : Reflection) : Bool :=
  match P.dealiasedType? r with
  | some q => C.anyPoint (fun p => p.completesType q)
  | none => false

/-- A type $T$ is *enumerable* from a point $P$ if either $T$ is a class
type complete at $P$, or $T$ is an enumeration type defined by a
declaration $D$ such that $D$ is reachable from $P$ but $P$ does not occur
within an `enum-specifier` of $D$ ([dcl.enum]). -/
def Point.enumeratesType (p : Point) : QualType → Bool
  | .mk _ (.class_ id) => id ∈ p.complete
  | .mk _ (.enum id) => id ∈ p.reachableEntities && p.inEnumSpecifier != some id
  | _ => false

/-- [meta.reflection.queries] `is_enumerable_type(r)`: `true` if
`dealias(r)` represents a type that is enumerable from some point in the
evaluation context; otherwise `false`. -/
def Program.isEnumerableType (P : Program) (C : EvalContext) (r : Reflection) : Bool :=
  match P.dealiasedType? r with
  | some q => C.anyPoint (fun p => p.enumeratesType q)
  | none => false

/-- An enumerable class type is complete; an enumerable enumeration type
is not necessarily complete at any single point of the context (its
`enum-specifier` may be the only reachable declaration). -/
theorem Program.isEnumerableType_complete (P : Program) (C : EvalContext) (r : Reflection)
    (q : QualType) (id : EntityId) (hq : P.dealiasedType? r = some q)
    (hcls : q = .mk {} (.class_ id)) (h : P.isEnumerableType C r = true) :
    P.isCompleteType C r = true := by
  simp only [Program.isEnumerableType, hq, hcls, EvalContext.anyPoint, Point.enumeratesType,
    List.any_eq_true] at h
  simp only [Program.isCompleteType, hq, hcls, EvalContext.anyPoint, Point.completesType, List.any_eq_true]
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p, hp, ?_⟩
  simpa using hp'

/-- Example of [meta.reflection.queries]: `class S; enum class E;` at a
point where neither is defined: neither type is enumerable. -/
example (P : Program) (S E : EntityId) (hS : P.entity? S = some (.class_ { name := some "S" }))
    (hE : P.entity? E = some (.enum_ { name := some "E" })) (p : Point)
    (hp : p.complete = []) (hr : p.reachableEntities = []) :
    P.isEnumerableType { points := [p] } (.entity S) = false ∧
      P.isEnumerableType { points := [p] } (.entity E) = false := by
  have h₁ : Point.enumeratesType p (QualType.mk {} (CppType.class_ S)) = false := by
    simp [Point.enumeratesType, hp]
  have h₂ : Point.enumeratesType p (QualType.mk {} (CppType.enum E)) = false := by
    simp [Point.enumeratesType, hr]
  simp [Program.isEnumerableType, Program.dealiasedType?, Program.typeQualType?, Program.dealias, hS, hE,
    EvalContext.anyPoint, h₁, h₂]

/-- Example, continued: inside `enum class E { A = ... };` the type `E` is
not enumerable (the point occurs within the `enum-specifier`), but at a
point after the declaration it is. -/
example (P : Program) (E : EntityId) (hE : P.entity? E = some (.enum_ { name := some "E" }))
    (p : Point) (hr : p.reachableEntities = [E]) (hin : p.inEnumSpecifier = some E) :
    P.isEnumerableType { points := [p] } (.entity E) = false := by
  have he : Point.enumeratesType p (QualType.mk {} (CppType.enum E)) = false := by
    simp [Point.enumeratesType, hr, hin]
  simp [Program.isEnumerableType, Program.dealiasedType?, Program.typeQualType?, Program.dealias, hE,
    EvalContext.anyPoint, he]

/-! ### Storage duration and linkage -/

/-- The storage duration of the object or variable represented by `r`
([basic.stc]), if `r` represents one. -/
def Program.storageDurationOf (P : Program) (r : Reflection) : Option StorageDuration :=
  (P.object? r).map (·.storage)

/-- [meta.reflection.queries] `has_static_storage_duration(r)`: `true` if `r`
represents an object or variable that has static storage duration. -/
def Program.hasStaticStorageDuration (P : Program) (r : Reflection) : Bool :=
  P.storageDurationOf r == some .static

/-- [meta.reflection.queries] `has_thread_storage_duration(r)`. -/
def Program.hasThreadStorageDuration (P : Program) (r : Reflection) : Bool :=
  P.storageDurationOf r == some .thread

/-- [meta.reflection.queries] `has_automatic_storage_duration(r)`. -/
def Program.hasAutomaticStorageDuration (P : Program) (r : Reflection) : Bool :=
  P.storageDurationOf r == some .automatic

/-- [meta.reflection.queries] note: it is not possible to have a reflection
representing an object or variable having dynamic storage duration: the
three predicates are exhaustive on the storage durations a reflected
object can have. -/
theorem Program.storageDuration_cases (P : Program) (r : Reflection)
    (h : P.storageDurationOf r = some d) (hd : d ≠ .dynamic) :
    P.hasStaticStorageDuration r = true ∨ P.hasThreadStorageDuration r = true ∨
      P.hasAutomaticStorageDuration r = true := by
  cases d with
  | static => exact Or.inl (by simp [Program.hasStaticStorageDuration, h])
  | thread => exact Or.inr (Or.inl (by simp [Program.hasThreadStorageDuration, h]))
  | automatic => exact Or.inr (Or.inr (by simp [Program.hasAutomaticStorageDuration, h]))
  | dynamic => exact absurd rfl hd

/-- The linkage of the name of the entity represented by `r`
([basic.link]), if it has one. A name with no linkage (`Linkage.none`) has
no linkage. -/
def Program.linkageOf (P : Program) (r : Reflection) : Option Linkage :=
  match (P.representedEntity? r).bind Entity.nameLinkage? with
  | some .none => none
  | l => l

/-- [meta.reflection.queries] `has_internal_linkage(r)`: `true` if `r`
represents a variable, function, type, template, or namespace whose name has
internal linkage. -/
def Program.hasInternalLinkage (P : Program) (r : Reflection) : Bool :=
  P.linkageOf r == some .internal

/-- [meta.reflection.queries] `has_module_linkage(r)`. -/
def Program.hasModuleLinkage (P : Program) (r : Reflection) : Bool :=
  P.linkageOf r == some .module

/-- [meta.reflection.queries] `has_external_linkage(r)`. -/
def Program.hasExternalLinkage (P : Program) (r : Reflection) : Bool :=
  P.linkageOf r == some .external

/-- [meta.reflection.queries] `has_linkage(r)`: the name has any linkage. -/
def Program.hasLinkage (P : Program) (r : Reflection) : Bool := (P.linkageOf r).isSome

/-- `has_linkage(r)` holds iff one of the three specific linkage queries
does: a name has internal, module, or external linkage, or none. -/
theorem Program.hasLinkage_iff (P : Program) (r : Reflection) :
    P.hasLinkage r = true ↔
      P.hasInternalLinkage r = true ∨ P.hasModuleLinkage r = true ∨ P.hasExternalLinkage r = true := by
  simp only [Program.hasLinkage, Program.linkageOf, Program.hasInternalLinkage, Program.hasModuleLinkage,
    Program.hasExternalLinkage, Option.isSome_iff_exists]
  cases he : P.representedEntity? r with
  | none => simp
  | some e =>
      rw [Option.bind_some]
      cases hl : Entity.nameLinkage? e with
      | none => simp
      | some l => cases l <;> simp

/-- The language linkage ([dcl.link]) of the entity represented by `r`, if
it is a variable or function. -/
def Entity.languageLinkage? : Entity → Option LanguageLinkage
  | .variable v => some v.languageLinkage
  | .function f => some f.languageLinkage
  | _ => none

/-- The language linkage of function types, which [dcl.link] attaches to
function types but [CppStd.Core]'s `CppType.function` does not record: a
parameter of this formalization. -/
structure FunctionTypeLinkage where
  /-- Language linkage of a function type. -/
  ofCppType : CppType → Option LanguageLinkage

/-- [meta.reflection.queries] `has_c_language_linkage(r)`: `true` if `r`
represents a variable, function, or function type with C language linkage. -/
def Program.hasCLanguageLinkage (P : Program) (ftl : FunctionTypeLinkage) (r : Reflection) : Bool :=
  match P.representedEntity? r with
  | some e => e.languageLinkage? == some .c
  | none =>
      match r with
      | .type_ (.mk _ t) => ftl.ofCppType t == some .c
      | _ => false

example (P : Program) (ftl : FunctionTypeLinkage) (f : EntityId)
    (hf : P.entity? f = some (.function {
      ty := .function (.unqual (CppType.fundamental .void)) [] false {} none false, languageLinkage := .c })) :
    P.hasCLanguageLinkage ftl (.entity f) = true := by
  simp only [Program.hasCLanguageLinkage, Program.representedEntity?, hf, Entity.languageLinkage?]
  rfl

end CppStd.Meta.Part03
