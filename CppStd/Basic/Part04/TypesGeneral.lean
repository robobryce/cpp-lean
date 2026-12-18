import CppStd.Core

set_option linter.unusedSimpArgs false

/-!
# [basic.types.general] General

Object representation, value representation, padding bits, incomplete types,
object types, scalar / trivially copyable / standard-layout / implicit-lifetime
types, literal types and layout-compatible types.
-/

namespace CppStd.Basic.Part04

/-! ## Object and value representation ([basic.types.general]/2) -/

/-- A bit position within an object representation ([basic.types.general]/2):
the `byte`-th `unsigned char` object of the sequence, bit `bit` of it. -/
structure BitPos where
  byte : Nat
  bit : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The object representation of a non-bit-field complete object
([basic.types.general]/2): the sequence of `N = sizeof(T)` `unsigned char`
objects taken up by the object, modelled as the bytes' values. -/
abbrev ObjectRepresentation := List Nat

/-- A byte of storage ([intro.memory]) holds at least eight bits; the value
representation of a bit-field is a sequence of single bits. -/
structure BitFieldRepresentation where
  /-- Width `N` of the bit-field ([class.bit]). -/
  width : Nat
  /-- Which of the `N` bits of the object representation participate in
  representing its value ([basic.types.general]/2). -/
  isValueBit : Nat → Bool
  /-- Value bits lie inside the object representation. -/
  isValueBit_mem : ∀ i, isValueBit i = true → i < width

/-- Representation of types within one program ([basic.types.general]/2–3). -/
structure TypeLayout where
  /-- Number of bits in a byte (`CHAR_BIT`), at least 8 ([intro.memory]). -/
  bitsPerByte : Nat
  bitsPerByte_ge : 8 ≤ bitsPerByte
  /-- `sizeof(T)` for a complete object type `T` ([expr.sizeof]); `none` if
  `T` is not a complete object type. -/
  sizeOf : CppType → Option Nat
  /-- Alignment requirement of `T` ([basic.align]). -/
  alignOf : CppType → Option Nat
  /-- The value representation of `T`: the bits of its object representation
  that participate in representing a value of type `T`. -/
  isValueBit : CppType → BitPos → Bool
  /-- Every value bit is inside the object representation of `T`. -/
  isValueBit_mem : ∀ T p, isValueBit T p = true →
    ∃ n, sizeOf T = some n ∧ p.byte < n ∧ p.bit < bitsPerByte
  /-- Alignment is known exactly for the types whose size is known. -/
  alignOf_iff_sizeOf : ∀ T n, sizeOf T = some n → ∃ a, alignOf T = some a

namespace TypeLayout

/-- `sizeof(T)`. -/
def size (L : TypeLayout) (T : CppType) : Option Nat := L.sizeOf T

/-- The value representation of type `T`: a set of bit positions. -/
def ValueRepresentation (L : TypeLayout) (T : CppType) : BitPos → Prop :=
  fun p => L.isValueBit T p = true

/-- A bit of the object representation of `T` ([basic.types.general]/2). -/
def IsObjectBit (L : TypeLayout) (T : CppType) (p : BitPos) : Prop :=
  ∃ n, L.sizeOf T = some n ∧ p.byte < n ∧ p.bit < L.bitsPerByte

/-- Padding bits ([basic.types.general]/2): bits of the object representation
that are not part of the value representation. -/
def IsPaddingBit (L : TypeLayout) (T : CppType) (p : BitPos) : Prop :=
  L.IsObjectBit T p ∧ ¬ L.ValueRepresentation T p

/-- Every bit of the object representation is either a value bit or a padding
bit, and never both. -/
theorem objectBit_value_or_padding (L : TypeLayout) (T : CppType) (p : BitPos)
    (h : L.IsObjectBit T p) : L.ValueRepresentation T p ∨ L.IsPaddingBit T p := by
  by_cases v : L.ValueRepresentation T p
  · exact Or.inl v
  · exact Or.inr ⟨h, v⟩

theorem padding_not_value (L : TypeLayout) (T : CppType) (p : BitPos)
    (h : L.IsPaddingBit T p) : ¬ L.ValueRepresentation T p := h.2

/-- Padding bits of a bit-field of width `N` are the bits in `0..N` that are
not value bits. -/
def bitfieldIsPadding (b : BitFieldRepresentation) (i : Nat) : Prop :=
  i < b.width ∧ ¬ b.isValueBit i = true

theorem bitfield_value_or_padding (b : BitFieldRepresentation) (i : Nat)
    (h : i < b.width) : b.isValueBit i = true ∨ bitfieldIsPadding b i := by
  by_cases v : b.isValueBit i = true
  · exact Or.inl v
  · exact Or.inr ⟨h, v⟩

/-- The object representation of a (non-bit-field) object is determined by
its type: an object of type `T` occupies `sizeof(T)` bytes. -/
def ObjectReprOf (L : TypeLayout) (T : CppType) (bytes : ObjectRepresentation) : Prop :=
  ∃ n, L.sizeOf T = some n ∧ bytes.length = n

end TypeLayout

/-! ## Constancy of size and padding ([basic.types.general]/3) -/

/-- Moments at which the properties of a type can be observed: during constant
evaluation ([expr.const]) and at other times. -/
inductive EvalTime where
  | constantEvaluation
  | translationTime
  | runtime
  deriving Repr, DecidableEq, Inhabited

/-- [basic.types.general]/3: for any complete object type, its size and the
presence and placement of padding does not vary within a program, including
during constant evaluation. -/
structure ProgramLayout where
  /-- The one layout of the program. -/
  layout : TypeLayout
  /-- Layout observed at a given time. -/
  observed : EvalTime → TypeLayout
  /-- It does not vary. -/
  does_not_vary : ∀ τ, observed τ = layout

/-- A program has a single `sizeof` for each type. -/
theorem ProgramLayout.sizeOf_constant (P : ProgramLayout) (τ₁ τ₂ : EvalTime) (T : CppType) :
    (P.observed τ₁).sizeOf T = (P.observed τ₂).sizeOf T := by
  rw [P.does_not_vary, P.does_not_vary]

/-- Padding placement is the same during constant evaluation as at runtime. -/
theorem ProgramLayout.valueBits_constant (P : ProgramLayout) (τ : EvalTime) (T : CppType)
    (p : BitPos) : (P.observed τ).isValueBit T p = P.layout.isValueBit T p := by
  rw [P.does_not_vary]

/-- In particular, size and padding seen during constant evaluation are those
of the whole program. -/
example (P : ProgramLayout) (T : CppType) :
    (P.observed .constantEvaluation).sizeOf T = (P.observed .runtime).sizeOf T :=
  P.sizeOf_constant _ _ _

/-! ## Incomplete types ([basic.types.general]/4–6) -/

/-- What the types of a translation unit know about declared entities at one
point of the translation unit. Completeness of a class can change
([basic.types.general]/5). -/
structure TypeContext where
  /-- Whether the class is complete at this point ([class]). -/
  classComplete : EntityId → Bool
  /-- Whether the enumeration type is complete at this point ([dcl.enum]). -/
  enumComplete : EntityId → Bool
  deriving Inhabited

/-- Whether a fundamental type is `void`. -/
def isVoidF : Fundamental → Bool
  | .void => true
  | _ => false

/-- [basic.types.general]/4: an incomplete type is an incompletely-defined
object type — a class that has been declared but not defined, an enumeration
type in certain contexts ([dcl.enum]), or an array of unknown bound or of
incomplete element type — or cv `void`. -/
def isIncompleteType (ctx : TypeContext) : QualType → Bool
  | .mk _ (.class_ id) => !ctx.classComplete id
  | .mk _ (.enum id) => !ctx.enumComplete id
  | .mk _ (.array el bound) => isIncompleteType ctx el || bound.isNone
  | .mk _ (.fundamental f) => isVoidF f
  | .mk _ (.pointer _) | .mk _ (.reference _ _) | .mk _ (.function _ _ _ _ _ _)
  | .mk _ (.memberPointer _ _) => false

/-- [basic.types.general]/4: an incompletely-defined object type: an incomplete
type that is not cv `void`. -/
def isIncompletelyDefinedObjectType (ctx : TypeContext) (T : CppType) : Bool :=
  isIncompleteType ctx (.mk {} T) && !T.isVoid

/-- cv-qualification of the type does not affect whether it is an
incompletely-defined object type. -/
theorem incompletelyDefined_cv (ctx : TypeContext) (c : CV) (T : CppType) :
    isIncompleteType ctx (.mk c T) = isIncompleteType ctx (.mk {} T) := by
  cases c with
  | mk cc vv => cases cc <;> cases vv <;> cases T <;> rfl

/-- [basic.types.general]/4: incompletely-defined object types and cv `void`
are exactly the incomplete types. -/
theorem incomplete_iff (ctx : TypeContext) (q : QualType) :
    isIncompleteType ctx q = true ↔
      isIncompletelyDefinedObjectType ctx q.ty = true ∨ q.ty.isVoid = true := by
  cases q with
  | mk c t =>
      cases c with
      | mk cc vv =>
          cases cc <;> cases vv <;>
          cases t with
          | fundamental f =>
              cases f <;>
              simp [isIncompleteType, isIncompletelyDefinedObjectType, QualType.ty, CppType.isVoid, isVoidF,
                Bool.and_eq_true, Bool.not_eq_true, Bool.not_eq_false, Bool.or_eq_true]
          | _ =>
              simp [isIncompleteType, isIncompletelyDefinedObjectType, QualType.ty, CppType.isVoid,
                Bool.and_eq_true, Bool.not_eq_true, Bool.not_eq_false, Bool.or_eq_true]

/-- cv-qualification does not affect completeness. -/
theorem incomplete_cv (ctx : TypeContext) (c : CV) (t : CppType) :
    isIncompleteType ctx (.mk c t) = isIncompleteType ctx (.mk {} t) := by
  cases c with
  | mk cc vv => cases cc <;> cases vv <;> cases t <;> rfl

/-- `void` is not an object type ([basic.types.general]/7). -/
theorem void_not_objectType : ¬CppType.isObjectType (.fundamental .void) := by decide

/-- Function types and reference types are not object types. -/
theorem function_isObjectType_eq (q : QualType) :
    CppType.isObjectType (.function q [] false {} none false) = false := rfl

theorem function_not_objectType (q : QualType) : ¬CppType.isObjectType (.function q [] false {} none false) := by
  rw [function_isObjectType_eq]; exact fun h => Bool.noConfusion h

theorem reference_isObjectType_eq (k : RefKind) (q : QualType) :
    CppType.isObjectType (.reference k q) = false := rfl

theorem reference_not_objectType (k : RefKind) (q : QualType) :
    ¬CppType.isObjectType (.reference k q) := by
  rw [reference_isObjectType_eq]; exact fun h => Bool.noConfusion h

/-- [basic.types.general]/4 (footnote): the size and layout of an instance of an
incompletely-defined object type is unknown; a complete object type has a
known, non-zero size. -/
structure ContextLayout (ctx : TypeContext) extends TypeLayout where
  /-- Incompletely-defined object types have unknown size. -/
  incomplete_size_unknown : ∀ T, isIncompletelyDefinedObjectType ctx T = true → sizeOf T = none
  /-- Complete object types have a known size, and it is non-zero
  ([expr.sizeof]/1). -/
  complete_object_size : ∀ T, isIncompletelyDefinedObjectType ctx T = false → T.isObjectType →
    ∃ n, sizeOf T = some n ∧ 0 < n
  /-- Types that are not object types (functions, references, cv `void`) have
  no size ([expr.sizeof]). -/
  nonObject_size_unknown : ∀ T, ¬T.isObjectType → sizeOf T = none

namespace ContextLayout

/-- Void is never complete ([basic.fundamental]/15), so it has no size. -/
theorem void_size_unknown (L : ContextLayout ctx) : L.sizeOf (.fundamental .void) = none :=
  L.nonObject_size_unknown _ void_not_objectType

/-- Function types have no size. -/
theorem function_size_unknown (L : ContextLayout ctx) (q : QualType) :
    L.sizeOf (.function q [] false {} none false) = none :=
  L.nonObject_size_unknown _ (function_not_objectType q)

/-- Reference types have no size. -/
theorem reference_size_unknown (L : ContextLayout ctx) (k : RefKind) (q : QualType) :
    L.sizeOf (.reference k q) = none :=
  L.nonObject_size_unknown _ (reference_not_objectType k q)

/-- The size of an array of known bound whose element is complete is known. -/
theorem array_size_known (L : ContextLayout ctx) (el : QualType) (n : Nat)
    (h : isIncompleteType ctx el = false) :
    ∃ m, L.sizeOf (.array el (some n)) = some m ∧ 0 < m :=
  L.complete_object_size _ (by
    simp [isIncompletelyDefinedObjectType, isIncompleteType, h, CppType.isVoid]) (by rfl)

/-- A class type is incomplete exactly when the context says it is not complete;
then its size is unknown. -/
theorem class_size_unknown (L : ContextLayout ctx) (id : EntityId)
    (h : ctx.classComplete id = false) : L.sizeOf (.class_ id) = none :=
  L.incomplete_size_unknown _ (by
    simp [isIncompletelyDefinedObjectType, isIncompleteType, h, CppType.isVoid, isVoidF])

end ContextLayout

/-- [basic.types.general]/4 (note): objects cannot be defined to have an
incomplete type ([basic.def]). -/
def objectDefinitionRequiresCompleteType (ctx : TypeContext) (T : QualType) : Requirement where
  holds := isIncompleteType ctx T = false

/-- [basic.types.general]/4: `cv void` is incomplete. -/
theorem cv_void_incomplete (ctx : TypeContext) (c : CV) :
    isIncompleteType ctx (.mk c (.fundamental .void)) = true := rfl

/-- A fundamental type other than `void` is complete. -/
theorem fundamental_complete (ctx : TypeContext) (f : Fundamental) (h : f ≠ .void) :
    isIncompleteType ctx (.mk {} (.fundamental f)) = false := by
  cases f <;> simp_all [isIncompleteType, isVoidF]

/-! ### Same type, later complete ([basic.types.general]/5) -/

/-- [basic.types.general]/5: the type `class X` is the same type whether `X`
is complete or not; only its completeness changes. -/
theorem class_same_type_when_completed (ctx₁ ctx₂ : TypeContext) (id : EntityId)
    (h₁ : ctx₁.classComplete id = false) (h₂ : ctx₂.classComplete id = true) :
    isIncompleteType ctx₁ (.mk {} (.class_ id)) = true ∧
    isIncompleteType ctx₂ (.mk {} (.class_ id)) = false := by
  simp [isIncompleteType, isIncompletelyDefinedObjectType, h₁, h₂]

/-- The declared type of an array object can be an array of incomplete class
type and therefore incomplete; if the class type is completed later on in the
translation unit, the array type becomes complete, and the array type at those
two points is the same type. -/
theorem array_of_class_completes_with_class (ctx₁ ctx₂ : TypeContext) (id : EntityId) (n : Nat) :
    isIncompleteType ctx₁ (.mk {} (.array (.mk {} (.class_ id)) (some n))) =
      !ctx₁.classComplete id ∧
    isIncompleteType ctx₂ (.mk {} (.array (.mk {} (.class_ id)) (some n))) =
      !ctx₂.classComplete id := by
  simp [isIncompleteType, isIncompletelyDefinedObjectType]

/-- Array types of unknown bound and of known bound are different types. -/
theorem array_unknownBound_ne (el : QualType) (n : Nat) :
    CppType.array el none ≠ CppType.array el (some n) := by
  cases n <;> simp

/-- Two array types of known bound are the same type only if the bounds and
element types agree. -/
theorem array_injective (el₁ el₂ : QualType) (n₁ n₂ : Nat)
    (h : CppType.array el₁ (some n₁) = CppType.array el₂ (some n₂)) : el₁ = el₂ ∧ n₁ = n₂ := by
  cases n₁ <;> cases n₂ <;> simp_all

/-- The type of a pointer to array of unknown bound permanently points to an
incomplete type ([basic.types.general]/5, note): no context completes it. -/
theorem pointer_to_unknownBound_permanently_incomplete (ctx : TypeContext) (el : QualType) :
    isIncompleteType ctx (.mk {} (.array el none)) = true ∧
    isIncompleteType ctx (.mk {} (.pointer (.mk {} (.array el none)))) = false := by
  simp [isIncompleteType, CppType.isVoid]

/-- Pointer arithmetic (`p++`) requires the pointee to be a complete object
type ([expr.add]); `sizeof` of a pointer type is known even when the pointee is
incomplete. -/
def pointerArithmeticRequiresCompletePointee (ctx : TypeContext) (L : ContextLayout ctx)
    (p : QualType) : Requirement where
  holds := ∀ pt, p.ty = .pointer pt →
    isIncompletelyDefinedObjectType ctx pt.ty = false ∧ L.sizeOf pt.ty ≠ none

/-! The example of [basic.types.general]/5. -/
namespace IncompleteExample

/-- `class X;` then `struct X { int i; };` -/
def X : EntityId := ⟨0⟩
/-- `enum Enum { A };` is not used; `int` is a fundamental type. -/
def ctxBefore : TypeContext := ⟨fun _ => false, fun _ => true⟩
/-- After `struct X { int i; };`. -/
def ctxAfter : TypeContext := ⟨fun _ => true, fun _ => true⟩

/-- `extern X* xp;`: `xp` is a pointer to an incomplete type. -/
example : isIncompleteType ctxBefore (.mk {} (.pointer (.mk {} (.class_ X)))) = false := by decide
/-- `extern int arr[];`: the type of `arr` is incomplete. -/
example : isIncompleteType ctxBefore (.mk {} (.array (.mk {} (.fundamental .int)) none)) = true := by decide
/-- `typedef int UNKA[];`: `UNKA` is an incomplete type. -/
abbrev UNKA : CppType := .array (.mk {} (.fundamental .int)) none
example : isIncompleteType ctxAfter (.mk {} UNKA) = true := by decide
/-- `UNKA* arrp;`: a pointer to an incomplete type; `arrp++` is an error. -/
example : isIncompleteType ctxBefore (.mk {} (.pointer (.mk {} UNKA))) = false := by decide
/-- `arrpp++` is fine: `UNKA*` is complete. -/
example : isIncompletelyDefinedObjectType ctxBefore (.pointer (.mk {} UNKA)) = false := by decide
/-- `int arr[10]`: the type of `arr` is complete. -/
example : isIncompleteType ctxBefore (.mk {} (.array (.mk {} (.fundamental .int)) (some 10))) = false := by
  decide
/-- `X` is incomplete before its definition and complete after. -/
example : isIncompleteType ctxBefore (.mk {} (.class_ X)) = true ∧
    isIncompleteType ctxAfter (.mk {} (.class_ X)) = false := by decide
/-- `UNKA` cannot be completed: it is incomplete in every context. -/
example (ctx : TypeContext) : isIncompleteType ctx (.mk {} UNKA) = true := by
  simp [isIncompleteType, isIncompletelyDefinedObjectType, UNKA]

end IncompleteExample

/-! ## Object types ([basic.types.general]/7) -/

/-- [basic.types.general]/7: an object type is a (possibly cv-qualified) type
that is not a function type, not a reference type, and not cv `void`. -/
def isObjectTypeQ (q : QualType) : Bool := q.ty.isObjectType

theorem isObjectTypeQ_iff (q : QualType) : isObjectTypeQ q = true ↔
    q.ty.isFunction = false ∧ q.ty.isReference = false ∧ q.ty.isVoid = false := by
  cases q with
  | mk c t =>
      cases c with
      | mk cc vv =>
          cases cc <;> cases vv <;>
          cases t with
          | fundamental f =>
              cases f <;>
              simp [isObjectTypeQ, CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid,
                QualType.ty]
          | _ =>
              simp [isObjectTypeQ, CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid,
                QualType.ty]

/-- Every fundamental type but `void` is an object type. -/
theorem fundamental_isObjectType (f : Fundamental) (h : f ≠ .void) : CppType.isObjectType (.fundamental f) := by
  cases f <;> first | rfl | exact absurd rfl h

/-- Arrays, pointers, enumerations, classes and pointers to members are object types. -/
theorem array_isObjectType (el : QualType) (n : Option Nat) : CppType.isObjectType (.array el n) = true := rfl

theorem pointer_isObjectType (pt : QualType) : CppType.isObjectType (.pointer pt) = true := rfl

theorem enum_isObjectType (id : EntityId) : CppType.isObjectType (.enum id) = true := rfl

theorem class_isObjectType (id : EntityId) : CppType.isObjectType (.class_ id) = true := rfl

theorem memberPointer_isObjectType (id : EntityId) (m : QualType) :
    CppType.isObjectType (.memberPointer id m) = true := rfl

/-- Object type-ness ignores cv-qualification. -/
theorem isObjectTypeQ_cv (c : CV) (t : CppType) : isObjectTypeQ (.mk c t) = t.isObjectType := rfl

/-! ## Scalar, trivially copyable, standard-layout and implicit-lifetime types
([basic.types.general]/8) -/

/-- Properties of class types owned by [class.prop] and [class.mem]. -/
structure ClassPredicates where
  /-- Trivially copyable class type ([class.prop]). -/
  triviallyCopyable : EntityId → Bool
  /-- Standard-layout class type ([class.mem]). -/
  standardLayout : EntityId → Bool
  /-- Implicit-lifetime class type ([class.prop]). -/
  implicitLifetime : EntityId → Bool
  deriving Inhabited

/-- [basic.types.general]/8: scalar types — arithmetic types, enumeration
types, pointer types, pointer-to-member types, `std::meta::info`,
`std::nullptr_t` and cv-qualified versions of these types. -/
def isScalarType (q : QualType) : Bool := q.ty.isScalar

/-- Scalar types are object types. -/
theorem CppType.isScalar_isObjectType (t : CppType) (h : t.isScalar = true) : t.isObjectType = true := by
  cases t with
  | fundamental f => cases f <;> first | rfl | exact absurd h (fun h' => Bool.noConfusion h')
  | _ => first | rfl | exact absurd h (fun h' => Bool.noConfusion h')

/-- Scalar types are object types. -/
theorem scalar_isObjectType (q : QualType) (h : isScalarType q = true) : isObjectTypeQ q = true :=
  CppType.isScalar_isObjectType _ h

/-- [basic.types.general]/8: trivially copyable types — scalar types,
trivially copyable class types, arrays of such types, and cv-qualified versions
of these types. -/
def isTriviallyCopyableType (P : ClassPredicates) : QualType → Bool
  | .mk _ (.array el _) => isTriviallyCopyableType P el
  | .mk _ (.class_ id) => P.triviallyCopyable id
  | .mk _ t => t.isScalar

/-- [basic.types.general]/8: standard-layout types — scalar types,
standard-layout class types, arrays of such types, and cv-qualified versions of
these types. -/
def isStandardLayoutType (P : ClassPredicates) : QualType → Bool
  | .mk _ (.array el _) => isStandardLayoutType P el
  | .mk _ (.class_ id) => P.standardLayout id
  | .mk _ t => t.isScalar

/-- [basic.types.general]/8: implicit-lifetime types — scalar types,
implicit-lifetime class types, array types, and cv-qualified versions of these
types. Note that every array type is an implicit-lifetime type, regardless of
its element type. -/
def isImplicitLifetimeType (P : ClassPredicates) : QualType → Bool
  | .mk _ (.array _ _) => true
  | .mk _ (.class_ id) => P.implicitLifetime id
  | .mk _ t => t.isScalar

/-- Every scalar type is trivially copyable. -/
theorem scalar_triviallyCopyable (P : ClassPredicates) (q : QualType) :
    isScalarType q = true → isTriviallyCopyableType P q = true := by
  intro h
  cases q with
  | mk c t =>
      cases c with
      | mk cc vv => cases cc <;> cases vv <;>
          cases t with
          | fundamental f => cases f <;> first | rfl | exact absurd h (fun h' => Bool.noConfusion h')
          | _ => first | rfl | exact absurd h (fun h' => Bool.noConfusion h')

/-- Every scalar type is standard-layout. -/
theorem scalar_standardLayout (P : ClassPredicates) (q : QualType) :
    isScalarType q = true → isStandardLayoutType P q = true := by
  intro h
  cases q with
  | mk c t =>
      cases c with
      | mk cc vv => cases cc <;> cases vv <;>
          cases t with
          | fundamental f => cases f <;> first | rfl | exact absurd h (fun h' => Bool.noConfusion h')
          | _ => first | rfl | exact absurd h (fun h' => Bool.noConfusion h')

/-- Every scalar type is an implicit-lifetime type. -/
theorem scalar_implicitLifetime (P : ClassPredicates) (q : QualType) :
    isScalarType q = true → isImplicitLifetimeType P q = true := by
  intro h
  cases q with
  | mk c t =>
      cases c with
      | mk cc vv => cases cc <;> cases vv <;>
          cases t with
          | fundamental f => cases f <;> first | rfl | exact absurd h (fun h' => Bool.noConfusion h')
          | _ => first | rfl | exact absurd h (fun h' => Bool.noConfusion h')

/-- Trivially copyable is closed under cv-qualification. -/
theorem triviallyCopyable_cv (P : ClassPredicates) (c : CV) (t : CppType) :
    isTriviallyCopyableType P (.mk c t) = isTriviallyCopyableType P (.mk {} t) := by
  cases t with
  | array el n => simp [isTriviallyCopyableType]
  | class_ id => simp [isTriviallyCopyableType]
  | _ => rfl

/-- An array is trivially copyable iff its element type is. -/
theorem array_triviallyCopyable_iff (P : ClassPredicates) (el : QualType) (n : Option Nat) :
    isTriviallyCopyableType P (.mk {} (.array el n)) = isTriviallyCopyableType P el := by
  cases n <;> rfl

/-- An array is standard-layout iff its element type is. -/
theorem array_standardLayout_iff (P : ClassPredicates) (el : QualType) (n : Option Nat) :
    isStandardLayoutType P (.mk {} (.array el n)) = isStandardLayoutType P el := by
  cases n <;> rfl

/-- Reference and function types are not trivially copyable. -/
theorem reference_not_triviallyCopyable (P : ClassPredicates) (k : RefKind) (q : QualType) :
    isTriviallyCopyableType P (.mk {} (.reference k q)) = false := rfl

theorem function_not_triviallyCopyable (P : ClassPredicates) (q : QualType) :
    isTriviallyCopyableType P (.mk {} (.function q [] false {} none false)) = false := rfl

/-- Every array type is implicit-lifetime. -/
theorem array_implicitLifetime (P : ClassPredicates) (el : QualType) (n : Option Nat) :
    isImplicitLifetimeType P (.mk {} (.array el n)) = true := by cases n <;> rfl

/-- A trivially copyable type is an object type. -/
theorem triviallyCopyable_isObjectType (P : ClassPredicates) (q : QualType) :
    isTriviallyCopyableType P q = true → isObjectTypeQ q = true := by
  intro h
  cases q with
  | mk c t =>
      cases c with
      | mk cc vv => cases cc <;> cases vv <;>
          cases t with
          | fundamental f => cases f <;> first | rfl | exact absurd h (fun h' => Bool.noConfusion h')
          | _ => first | rfl | exact absurd h (fun h' => Bool.noConfusion h')

/-- A standard-layout type is an object type. -/
theorem standardLayout_isObjectType (P : ClassPredicates) (q : QualType) :
    isStandardLayoutType P q = true → isObjectTypeQ q = true := by
  intro h
  cases q with
  | mk c t =>
      cases c with
      | mk cc vv => cases cc <;> cases vv <;>
          cases t with
          | fundamental f => cases f <;> first | rfl | exact absurd h (fun h' => Bool.noConfusion h')
          | _ => first | rfl | exact absurd h (fun h' => Bool.noConfusion h')

/-- A trivially copyable class type that is also standard-layout gives
standard-layout arrays. -/
theorem standardLayoutClass_array (P : ClassPredicates) (id : EntityId) (n : Nat)
    (h : P.standardLayout id = true) :
    isStandardLayoutType P (.mk {} (.array (.mk {} (.class_ id)) (some n))) = true := by
  simp [isStandardLayoutType, h]

/-! ## Literal types ([basic.types.general]/9) -/

/-- Properties of class types that [basic.types.general]/9 uses to define
literal types; owned by [dcl.constexpr], [expr.prim.lambda.closure] and
[class.prop]. -/
structure LiteralClassFacts where
  /-- The class has a constexpr destructor ([dcl.constexpr]). -/
  constexprDtor : EntityId → Bool
  /-- All of its non-variant non-static data members and base classes are of
  non-volatile literal types. -/
  membersLiteral : EntityId → Bool
  /-- The class is a closure type ([expr.prim.lambda.closure]). -/
  closure : EntityId → Bool
  /-- The class is an aggregate union type that has either no variant members
  or at least one variant member of non-volatile literal type. -/
  aggregateUnionOk : EntityId → Bool
  /-- The class is a non-union aggregate type for which each of its anonymous
  union members satisfies the requirements for an aggregate union type. -/
  nonUnionAggregateOk : EntityId → Bool
  /-- The class has at least one constexpr constructor or constructor template
  (possibly inherited ([namespace.udecl]) from a base class) that is not a copy
  or move constructor. -/
  hasConstexprCtor : EntityId → Bool
  deriving Inhabited

/-- [basic.types.general]/9: a type is a literal type if it is cv `void`, a
scalar type, a reference type, an array of literal type, or a possibly
cv-qualified class type with a constexpr destructor, literal members, and one of
four further properties. -/
def isLiteralClass (F : LiteralClassFacts) (id : EntityId) : Bool :=
  (F.constexprDtor id && F.membersLiteral id) &&
    (F.closure id || F.aggregateUnionOk id || F.nonUnionAggregateOk id || F.hasConstexprCtor id)

/-- The four alternatives of [basic.types.general]/9 for a class type. -/
inductive LiteralClassReason where
  | closure | aggregateUnion | nonUnionAggregate | constexprCtor
  deriving Repr, DecidableEq, Inhabited

/-- A class satisfies the common requirements and the named alternative. -/
def literalClassBecause (F : LiteralClassFacts) (id : EntityId) : LiteralClassReason → Bool
  | .closure => (F.constexprDtor id && F.membersLiteral id) && F.closure id
  | .aggregateUnion => (F.constexprDtor id && F.membersLiteral id) && F.aggregateUnionOk id
  | .nonUnionAggregate => (F.constexprDtor id && F.membersLiteral id) && F.nonUnionAggregateOk id
  | .constexprCtor => (F.constexprDtor id && F.membersLiteral id) && F.hasConstexprCtor id

theorem and3 {a b c : Bool} (h : ((a && b) && c) = true) : a = true ∧ b = true ∧ c = true := by
  simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem and3' {a b c : Bool} (h₁ : a = true) (h₂ : b = true) (h₃ : c = true) : ((a && b) && c) = true := by
  simp only [h₁, h₂, h₃, Bool.true_and]

/-- The three parts of `literalClassBecause`: the two common requirements and
the named alternative. -/
def becauseParts (F : LiteralClassFacts) (id : EntityId) : LiteralClassReason → Bool × Bool × Bool
  | .closure => (F.constexprDtor id, F.membersLiteral id, F.closure id)
  | .aggregateUnion => (F.constexprDtor id, F.membersLiteral id, F.aggregateUnionOk id)
  | .nonUnionAggregate => (F.constexprDtor id, F.membersLiteral id, F.nonUnionAggregateOk id)
  | .constexprCtor => (F.constexprDtor id, F.membersLiteral id, F.hasConstexprCtor id)

theorem literalClassBecause_eq (F : LiteralClassFacts) (id : EntityId) (r : LiteralClassReason) :
    literalClassBecause F id r =
      (((becauseParts F id r).1 && (becauseParts F id r).2.1) && (becauseParts F id r).2.2) := by
  cases r <;> rfl

/-- A class is a literal type iff the common requirements and one of the four
alternatives hold. -/
theorem literalClass_iff (F : LiteralClassFacts) (id : EntityId) :
    isLiteralClass F id = true ↔ ∃ r : LiteralClassReason, literalClassBecause F id r = true := by
  constructor
  · intro h
    rcases and3 h with ⟨h₁, h₂, h⟩
    simp only [Bool.or_eq_true] at h
    match h with
    | Or.inl (Or.inl (Or.inl h)) => exact ⟨.closure, and3' h₁ h₂ h⟩
    | Or.inl (Or.inl (Or.inr h)) => exact ⟨.aggregateUnion, and3' h₁ h₂ h⟩
    | Or.inl (Or.inr h) => exact ⟨.nonUnionAggregate, and3' h₁ h₂ h⟩
    | Or.inr h => exact ⟨.constexprCtor, and3' h₁ h₂ h⟩
  · rintro ⟨r, h⟩
    rw [literalClassBecause_eq] at h
    rcases and3 h with ⟨h₁, h₂, h₃⟩
    exact match r, h₁, h₂, h₃ with
      | .closure, h₁, h₂, h₃ => by
          have h₁' : F.constexprDtor id = true := h₁
          have h₂' : F.membersLiteral id = true := h₂
          have h₃' : F.closure id = true := h₃
          show ((F.constexprDtor id && F.membersLiteral id) && _) = true
          rw [h₁', h₂']; simp [h₃']
      | .aggregateUnion, h₁, h₂, h₃ => by
          have h₁' : F.constexprDtor id = true := h₁
          have h₂' : F.membersLiteral id = true := h₂
          have h₃' : F.aggregateUnionOk id = true := h₃
          show ((F.constexprDtor id && F.membersLiteral id) && _) = true
          rw [h₁', h₂']; simp [h₃']
      | .nonUnionAggregate, h₁, h₂, h₃ => by
          have h₁' : F.constexprDtor id = true := h₁
          have h₂' : F.membersLiteral id = true := h₂
          have h₃' : F.nonUnionAggregateOk id = true := h₃
          show ((F.constexprDtor id && F.membersLiteral id) && _) = true
          rw [h₁', h₂']; simp [h₃']
      | .constexprCtor, h₁, h₂, h₃ => by
          have h₁' : F.constexprDtor id = true := h₁
          have h₂' : F.membersLiteral id = true := h₂
          have h₃' : F.hasConstexprCtor id = true := h₃
          show ((F.constexprDtor id && F.membersLiteral id) && _) = true
          rw [h₁', h₂']; simp [h₃']

/-- [basic.types.general]/9. -/
def isLiteralType (F : LiteralClassFacts) : QualType → Bool
  | .mk _ (.fundamental _) => true
  | .mk _ (.reference _ _) => true
  | .mk _ (.array el _) => isLiteralType F el
  | .mk _ (.class_ id) => isLiteralClass F id
  | .mk _ (.pointer _) | .mk _ (.enum _) | .mk _ (.memberPointer _ _) => true
  | .mk _ (.function _ _ _ _ _ _) => false

/-- cv `void` is a literal type. -/
theorem void_literal (F : LiteralClassFacts) (c : CV) : isLiteralType F (.mk c (.fundamental .void)) = true := rfl

/-- Every fundamental type is a literal type. -/
theorem fundamental_literal (F : LiteralClassFacts) (c : CV) (f : Fundamental) :
    isLiteralType F (.mk c (.fundamental f)) = true := rfl

/-- A reference type is a literal type. -/
theorem reference_literal (F : LiteralClassFacts) (c : CV) (k : RefKind) (q : QualType) :
    isLiteralType F (.mk c (.reference k q)) = true := rfl

/-- An array of literal type is a literal type. -/
theorem array_literal_iff (F : LiteralClassFacts) (el : QualType) (n : Option Nat) :
    isLiteralType F (.mk {} (.array el n)) = isLiteralType F el := by cases n <;> rfl

/-- Every scalar type is a literal type. -/
theorem scalar_literal (F : LiteralClassFacts) (q : QualType) (h : isScalarType q = true) :
    isLiteralType F q = true := by
  cases q with
  | mk c t =>
      cases c with
      | mk cc vv =>
          cases cc <;> cases vv <;>
          cases t with
          | fundamental f => rfl
          | _ => first | rfl | exact absurd h (fun h' => Bool.noConfusion h')

/-- A class type is literal iff it satisfies the class requirements of
[basic.types.general]/9. -/
theorem class_literal_iff (F : LiteralClassFacts) (c : CV) (id : EntityId) :
    isLiteralType F (.mk c (.class_ id)) = isLiteralClass F id := rfl

/-- Function types are not literal types. -/
theorem function_not_literal (F : LiteralClassFacts) (c : CV) (q : QualType) :
    isLiteralType F (.mk c (.function q [] false {} none false)) = false := rfl

/-- Literal type-ness ignores cv-qualification. -/
theorem literal_cv (F : LiteralClassFacts) (c : CV) (t : CppType) :
    isLiteralType F (.mk c t) = isLiteralType F (.mk {} t) := by
  cases c with
  | mk cc vv => cases cc <;> cases vv <;> cases t <;> rfl

/-! The example: a non-aggregate class with a constexpr destructor and a
constexpr constructor is a literal type; one lacking all four properties is
not, even though its members are literal. -/
namespace LiteralExample
  def S : EntityId := ⟨1⟩
  def facts : LiteralClassFacts :=
    { constexprDtor := fun _ => true, membersLiteral := fun _ => true, closure := fun _ => false,
      aggregateUnionOk := fun _ => false, nonUnionAggregateOk := fun _ => false,
      hasConstexprCtor := fun id => id == S }
  example : isLiteralType facts (.mk {} (.class_ S)) = true := by decide
  example : isLiteralType facts (.mk {} (.array (.mk {} (.class_ S)) (some 2))) = true := by
    simp [isLiteralType, facts, isLiteralClass]
  example : isLiteralType facts (.mk {} (.fundamental .int)) = true := rfl
  example : isLiteralType facts (.mk {} (.class_ ⟨2⟩)) = false := by decide
end LiteralExample

/-! ## Layout-compatible types ([basic.types.general]/10) -/

/-- [basic.types.general]/10: two types `cv1 T1` and `cv2 T2` are
layout-compatible if `T1` and `T2` are the same type, layout-compatible
enumerations ([dcl.enum]), or layout-compatible standard-layout class types
([class.mem]). The latter two relations are owned by other subclauses and are
parameters here. -/
structure LayoutCompatibility where
  /-- Layout-compatible enumerations ([dcl.enum]/8). -/
  enums : EntityId → EntityId → Prop
  /-- Layout-compatible standard-layout class types ([class.mem]/18). -/
  classes : EntityId → EntityId → Prop

/-- Layout compatibility of two possibly cv-qualified types. -/
def LayoutCompatible (L : LayoutCompatibility) (q₁ q₂ : QualType) : Prop :=
  q₁.ty = q₂.ty ∨
    (∃ a b, q₁.ty = .enum a ∧ q₂.ty = .enum b ∧ L.enums a b) ∨
    (∃ a b, q₁.ty = .class_ a ∧ q₂.ty = .class_ b ∧ L.classes a b)

/-- Reflexive. -/
theorem layoutCompatible_refl (L : LayoutCompatibility) (q : QualType) : LayoutCompatible L q q :=
  Or.inl rfl

/-- Symmetric if the parameters are. -/
theorem layoutCompatible_symm (L : LayoutCompatibility) (q₁ q₂ : QualType)
    (he : ∀ a b, L.enums a b → L.enums b a) (hc : ∀ a b, L.classes a b → L.classes b a)
    (h : LayoutCompatible L q₁ q₂) : LayoutCompatible L q₂ q₁ := by
  rcases h with h | ⟨a, b, e₁, e₂, e⟩ | ⟨a, b, e₁, e₂, c⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨b, a, e₂, e₁, he _ _ e⟩)
  · exact Or.inr (Or.inr ⟨b, a, e₂, e₁, hc _ _ c⟩)

/-- cv-qualifiers do not matter. -/
theorem layoutCompatible_cv (L : LayoutCompatibility) (c₁ c₂ : CV) (t₁ t₂ : CppType) :
    LayoutCompatible L (.mk c₁ t₁) (.mk c₂ t₂) ↔ LayoutCompatible L (.mk {} t₁) (.mk {} t₂) := by
  simp [LayoutCompatible, QualType.ty]

/-- A type is layout-compatible with itself under any cv-qualification. -/
example (L : LayoutCompatibility) (c : CV) (t : CppType) : LayoutCompatible L (.mk c t) (.mk {} t) :=
  Or.inl rfl

end CppStd.Basic.Part04
