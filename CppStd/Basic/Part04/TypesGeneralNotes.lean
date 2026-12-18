import CppStd.Basic.Part04.TypesGeneral
import CppStd.Basic.Part04.Fundamental

/-!
# [basic.types.general]/1 and /6: scope notes

The introductory note ([basic.types.general]/1): [basic.types] imposes
requirements on implementations regarding the representation of types; there
are two kinds of types (fundamental and compound); types describe objects,
references or functions. The note of [basic.types.general]/6: the rules for
declarations and expressions describe in which contexts incomplete types are
prohibited.
-/

namespace CppStd.Basic.Part04

/-! ## [basic.types.general]/1: what the subclause constrains -/

/-- A requirement that [basic.types] imposes on implementations regarding the
representation of types ([basic.types.general]/1): a predicate on the layout of
a program. -/
abbrev ReprRequirement := ProgramLayout → Prop

/-- The requirement drawn from [basic.types.general]/2 and /4: every complete
object type has an object representation of `sizeof(T)` `unsigned char`
objects, and only object types have one. -/
def sizeRequirement (ctx : TypeContext) : ReprRequirement := fun P =>
  ∀ T, isIncompletelyDefinedObjectType ctx T = false →
    (T.isObjectType → ∃ n, P.layout.sizeOf T = some n ∧ 0 < n) ∧
      (¬T.isObjectType → P.layout.sizeOf T = none)

/-- The requirement drawn from [basic.types.general]/2: every value bit lies
in the object representation, so the padding bits are exactly the remaining
object bits. -/
def valueBitsRequirement : ReprRequirement := fun P =>
  ∀ T p, P.layout.isValueBit T p = true → P.layout.IsObjectBit T p ∧ ¬P.layout.IsPaddingBit T p

/-- The requirement drawn from [basic.types.general]/3: size and the presence
and placement of padding do not vary within a program. -/
def constancyRequirement : ReprRequirement := fun P =>
  (∀ τ₁ τ₂ T, (P.observed τ₁).sizeOf T = (P.observed τ₂).sizeOf T) ∧
    (∀ τ₁ τ₂ T p, (P.observed τ₁).isValueBit T p = (P.observed τ₂).isValueBit T p)

/-- A layout observed in a context satisfies the size and value-bit
requirements. -/
theorem contextLayout_satisfies (ctx : TypeContext) (L : ContextLayout ctx)
    (P : ProgramLayout) (h : P.layout = L.toTypeLayout) :
    sizeRequirement ctx P ∧ valueBitsRequirement P := by
  constructor
  · intro T hT
    rw [h]
    exact ⟨fun ho => L.complete_object_size T hT ho, fun ho => L.nonObject_size_unknown T ho⟩
  · intro T p hv
    rw [h] at hv ⊢
    obtain ⟨n, hn, hb, hbit⟩ := L.isValueBit_mem _ p hv
    exact ⟨⟨n, hn, hb, hbit⟩, fun hp => hp.2 hv⟩

/-- Every program layout satisfies the constancy requirement. -/
theorem programLayout_constancy (P : ProgramLayout) : constancyRequirement P :=
  ⟨P.sizeOf_constant, fun _ _ _ _ => by rw [P.does_not_vary, P.does_not_vary]⟩

/-- [basic.types.general]/1 (note): there are two kinds of types, fundamental
types and compound types; every type is exactly one of them. -/
theorem two_kinds_of_types (t : CppType) :
    (isFundamentalType t = true ∧ isCompound t = false) ∨
      (isFundamentalType t = false ∧ isCompound t = true) := by
  cases t <;> simp [isFundamentalType, isCompound]

/-- What a type describes ([basic.types.general]/1, note): an object
([intro.object]), a reference ([dcl.ref]) or a function ([dcl.fct]). -/
inductive Described where
  /-- The type describes objects. -/
  | object
  /-- The type describes references. -/
  | reference
  /-- The type describes functions. -/
  | function
  /-- The type describes no entity: `cv void` ([basic.fundamental]/15). -/
  | nothing
  deriving Repr, DecidableEq, Inhabited

/-- Types describe objects, references or functions: fundamental, pointer,
array, class, enumeration and pointer-to-member types describe objects;
reference types describe references; function types describe functions. -/
def describes : CppType → Described
  | .fundamental .void => .nothing
  | .fundamental _ | .pointer _ | .array _ _ | .class_ _ | .enum _ | .memberPointer _ _ => .object
  | .reference _ _ => .reference
  | .function _ _ _ _ _ _ => .function

/-- A type describes objects exactly when it is an object type
([basic.types.general]/7). -/
theorem describes_object_iff (t : CppType) : describes t = .object ↔ t.isObjectType = true := by
  cases t with
  | fundamental f =>
      cases f <;>
        simp [describes, CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid]
  | _ => simp [describes, CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid]

/-- Only `cv void` describes nothing. -/
theorem describes_nothing_iff (t : CppType) : describes t = .nothing ↔ t.isVoid = true := by
  cases t with
  | fundamental f => cases f <;> simp [describes, CppType.isVoid]
  | _ => simp [describes, CppType.isVoid]

/-- A type describes references exactly when it is a reference type. -/
theorem describes_reference_iff (t : CppType) : describes t = .reference ↔ t.isReference = true := by
  cases t with
  | fundamental f => cases f <;> simp [describes, CppType.isReference]
  | _ => simp [describes, CppType.isReference]

/-- A type describes functions exactly when it is a function type. -/
theorem describes_function_iff (t : CppType) : describes t = .function ↔ t.isFunction = true := by
  cases t with
  | fundamental f => cases f <;> simp [describes, CppType.isFunction]
  | _ => simp [describes, CppType.isFunction]

/-- Every type describes objects, references or functions, except `cv void`,
which describes nothing. -/
theorem describes_total (t : CppType) :
    describes t = .object ∨ describes t = .reference ∨ describes t = .function ∨ t.isVoid = true := by
  cases t with
  | fundamental f =>
      cases f <;>
        first
          | exact Or.inr (Or.inr (Or.inr rfl))
          | exact Or.inl rfl
  | reference _ _ => exact Or.inr (Or.inl rfl)
  | function _ _ _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | _ => exact Or.inl rfl

/-- Fundamental types other than `void` describe objects. -/
theorem fundamental_describes_object (f : Fundamental) (h : f ≠ .void) :
    describes (.fundamental f) = .object := by cases f <;> first | rfl | exact absurd rfl h


/-! ## [basic.types.general]/6: contexts prohibiting incomplete types -/

/-- Contexts of declarations and expressions whose rules prohibit an
incomplete type ([basic.types.general]/6, note). The rules themselves belong to
the subclauses named on each constructor. -/
inductive CompleteTypeContext where
  /-- Defining an object of type `T` ([basic.def]). -/
  | objectDefinition
  /-- The operand of `sizeof` ([expr.sizeof]/2). -/
  | sizeofOperand
  /-- Allocating an object of type `T` with `new` ([expr.new]). -/
  | newExpression
  /-- The type-id of a `delete` with `T` or "array of `T`" ([expr.delete]). -/
  | deleteOperand
  /-- The parameter type or return type of a function definition ([dcl.fct]/12). -/
  | functionDefinition
  /-- A thrown exception ([except.throw]/1). -/
  | thrownType
  deriving Repr, DecidableEq, Inhabited

/-- [basic.types.general]/6 (note): the rules for declarations and expressions
say in which contexts incomplete types are prohibited. `usedIn T c` says that
the program uses `T` as the type of context `c`; `prohibited c T` says that
the rule governing `c` prohibits `T`. -/
structure IncompleteTypeRules (ctx : TypeContext) where
  /-- The program's use of a type in each context. -/
  usedIn : QualType → CompleteTypeContext → Bool
  /-- The rule governing each context prohibits a type. -/
  prohibited : CompleteTypeContext → QualType → Bool
  /-- Translation-time conformance of the whole program ([intro.compliance]). -/
  conformance : Conformance
  /-- Only incomplete types are prohibited by these rules: a complete type is
  never prohibited by a rule about incomplete types. -/
  prohibited_only_incomplete : ∀ c T, prohibited c T = true → isIncompleteType ctx T = true
  /-- [basic.def]: an object cannot be defined with an incomplete type, so the
  definition rule prohibits exactly the incomplete types. -/
  objectDefinition_rule : ∀ T, prohibited .objectDefinition T = isIncompleteType ctx T
  /-- [expr.sizeof]/2: the `sizeof` operator shall not be applied to an
  incomplete type. -/
  sizeof_rule : ∀ T, T.ty.isObjectType → prohibited .sizeofOperand T = isIncompleteType ctx T
  /-- A well-formed program does not use a type in a context whose rule
  prohibits it; otherwise it is ill-formed (a diagnostic is required). -/
  wellFormed_avoids : conformance = .wellFormed → ∀ c T, usedIn T c = true → prohibited c T = false

/-- A well-formed program never defines an object of incomplete type. -/
theorem IncompleteTypeRules.wellFormed_objectDefinition_complete (R : IncompleteTypeRules ctx)
    (hw : R.conformance = .wellFormed) (T : QualType) (h : R.usedIn T .objectDefinition = true) :
    isIncompleteType ctx T = false := by
  have hp := R.wellFormed_avoids hw .objectDefinition T h
  rw [R.objectDefinition_rule T] at hp
  simpa using hp

/-- In a well-formed program, `sizeof` is never applied to an incomplete
object type. -/
theorem IncompleteTypeRules.wellFormed_sizeof_complete (R : IncompleteTypeRules ctx)
    (hw : R.conformance = .wellFormed) (T : QualType) (ho : T.ty.isObjectType = true)
    (h : R.usedIn T .sizeofOperand = true) : isIncompleteType ctx T = false := by
  have hp := R.wellFormed_avoids hw .sizeofOperand T h
  rw [R.sizeof_rule T ho] at hp
  simpa using hp

/-- Conversely, a program that defines an object of incomplete type violates
the requirement `objectDefinitionRequiresCompleteType` ([basic.types.general]/4,
note) and is ill-formed: a diagnostic is required. -/
theorem IncompleteTypeRules.incompleteDefinition_violates (R : IncompleteTypeRules ctx) (T : QualType)
    (h : R.usedIn T .objectDefinition = true) (hi : isIncompleteType ctx T = true) :
    (objectDefinitionRequiresCompleteType ctx T).holds = false ∧ R.conformance ≠ .wellFormed := by
  refine ⟨by simp [objectDefinitionRequiresCompleteType, hi], fun hw => ?_⟩
  have hp := R.wellFormed_avoids hw .objectDefinition T h
  rw [R.objectDefinition_rule T, hi] at hp
  exact Bool.noConfusion hp

/-- The context rules never prohibit a complete object type such as `int`
or an array of known bound of complete element type. -/
theorem IncompleteTypeRules.complete_not_prohibited (R : IncompleteTypeRules ctx) (c : CompleteTypeContext)
    (T : QualType) (h : isIncompleteType ctx T = false) : prohibited R c T = false := by
  cases hb : prohibited R c T with
  | false => rfl
  | true => exact absurd (R.prohibited_only_incomplete c T hb) (fun he => Bool.noConfusion (h ▸ he))

/-- `int` is complete in every context, so it is never prohibited. -/
theorem IncompleteTypeRules.int_not_prohibited (R : IncompleteTypeRules ctx) (c : CompleteTypeContext)
    (cv : CV) : R.prohibited c (.mk cv (.fundamental .int)) = false :=
  R.complete_not_prohibited c _ (fundamental_complete ctx .int (by decide))

/-- `class X` before its definition is incomplete, so it cannot be defined,
but `X*` can. -/
theorem IncompleteTypeRules.pointer_not_prohibited (R : IncompleteTypeRules ctx) (id : EntityId)
    (h : ctx.classComplete id = false) (c : CompleteTypeContext) :
    isIncompleteType ctx (.mk {} (.class_ id)) = true ∧
      isIncompleteType ctx (.mk {} (.pointer (.mk {} (.class_ id)))) = false ∧
        R.prohibited c (.mk {} (.pointer (.mk {} (.class_ id)))) = false := by
  refine ⟨by simp [isIncompleteType, h], by simp [isIncompleteType], R.complete_not_prohibited c _ ?_⟩
  simp [isIncompleteType]

end CppStd.Basic.Part04
