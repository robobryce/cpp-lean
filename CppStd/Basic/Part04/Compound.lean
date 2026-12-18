import CppStd.Core
import CppStd.Basic.Part04.TypesGeneral

/-!
# [basic.compound] Compound types

Compound types (arrays, functions, pointers, references, classes, unions,
enumerations, pointers to members), the construction recursion and its size
limit, pointer types and pointer values, association with an evaluation,
validity in the context of an evaluation, pointer-interconvertibility,
reachability, and pointers to `void`.
-/

namespace CppStd.Basic.Part04

/-! ## Constructing compound types ([basic.compound]/1–2) -/

/-- [basic.compound]/1: the ways of constructing compound types. -/
inductive CompoundKind where
  /-- Arrays of objects of a given type ([dcl.array]). -/
  | array
  /-- Functions with parameters of given types returning `void` or a result
  of a given type ([dcl.fct]). -/
  | function
  /-- Pointers to `void` or to objects or functions (including static
  members of classes) of a given type ([dcl.ptr]). -/
  | pointer
  /-- Lvalue references to objects or functions of a given type ([dcl.ref]). -/
  | lvalueReference
  /-- Rvalue references to objects or functions of a given type ([dcl.ref]). -/
  | rvalueReference
  /-- Classes containing a sequence of members and access restrictions
  ([class], [class.mem], [class.access]). -/
  | class
  /-- Unions: classes capable of containing objects of different types at
  different times ([class.union]). -/
  | union
  /-- Enumerations: a set of named constant values ([dcl.enum]). -/
  | enumeration
  /-- Pointers to non-static class members ([dcl.mptr]); pointers to data
  members and to member functions are collectively pointer-to-member types. -/
  | memberPointer
  deriving Repr, DecidableEq, Inhabited

/-- An object of the program ([intro.object]); the object model itself is
kept abstract and identified by a natural number. -/
structure Object where
  /-- Object identity. -/
  id : Nat
  /-- Storage duration ([basic.stc]). -/
  duration : StorageDuration
  deriving Repr, DecidableEq, Inhabited

/-- Facts about classes and objects owned by [class], [class.union] and
[class.mem], used throughout this subclause. -/
structure ClassFacts where
  /-- Whether a class is a union ([class.union]). -/
  isUnion : EntityId → Bool
  /-- Whether a class is a standard-layout class ([class.mem]/13). -/
  isStandardLayoutClass : EntityId → Bool
  /-- `m` is a non-static data member of the class object `o`. -/
  memberOf : Object → Object → Prop
  /-- `b` is a base class subobject of the class object `o`. -/
  baseSubobjectOf : Object → Object → Prop
  /-- `e` is an element of the array object `a`. -/
  elementOfArray : Object → Object → Prop
  /-- The immediately-enclosing array object of an array element, if any. -/
  enclosingArray : Object → Option Object
  /-- Whether an object is a union object. -/
  isUnionObject : Object → Bool
  /-- Whether an object is a standard-layout class object. -/
  isStandardLayoutObject : Object → Bool
  /-- The first non-static data member of a class object, if any. -/
  firstMember : Object → Option Object

/-- [basic.compound]/1: the kind of a compound type; `none` for fundamental
types. -/
def compoundKind (C : ClassFacts) : CppType → Option CompoundKind
  | .fundamental _ => none
  | .array _ _ => some .array
  | .function .. => some .function
  | .pointer _ => some .pointer
  | .reference .lvalue _ => some .lvalueReference
  | .reference .rvalue _ => some .rvalueReference
  | .class_ id => if C.isUnion id then some .union else some .class
  | .enum _ => some .enumeration
  | .memberPointer .. => some .memberPointer

/-- A compound type is one whose kind is determined. -/
def isCompoundType (C : ClassFacts) (t : CppType) : Prop := (compoundKind C t).isSome = true

/-- The bullets of [basic.compound]/1 are exhaustive for `CppType` apart
from the fundamental types. -/
theorem isCompoundType_iff (C : ClassFacts) (t : CppType) :
    isCompoundType C t ↔ ¬∃ f, t = .fundamental f := by
  cases t <;> simp [isCompoundType, compoundKind]
  case class_ _ => split <;> simp
  case reference kind _ => cases kind <;> simp

/-- [basic.compound]/2: these methods of constructing types can be applied
recursively, e.g. arrays of arrays and pointers to arrays. -/
theorem compoundKind_array_of_array (C : ClassFacts) (el : QualType) (n : Option Nat) :
    compoundKind C (.array (.mk {} (.array el n)) none) = some .array := rfl

theorem compoundKind_pointer_to_array (C : ClassFacts) (el : QualType) (n : Option Nat) :
    compoundKind C (.pointer (.mk {} (.array el n))) = some .pointer := rfl

/-- [basic.compound]/2: constructing a type whose object representation has
more bytes than the maximum value representable in `std::size_t`
([support.types]) is ill-formed. -/
structure SizeLimit (L : TypeLayout) where
  /-- The maximum value representable in `std::size_t`. -/
  sizeTMax : Nat
  /-- `size_t` is an unsigned type so its maximum is at least 1. -/
  sizeTMax_pos : 1 ≤ sizeTMax

/-- The size of `T` exceeds the `size_t` maximum. -/
def SizeLimit.exceeds (S : SizeLimit L) (T : CppType) : Prop :=
  ∃ n, L.sizeOf T = some n ∧ S.sizeTMax < n

/-- [basic.compound]/2: such a type shall not be constructed; violation is
ill-formed (a diagnosable rule). -/
def SizeLimit.notExceeds (S : SizeLimit L) (T : CppType) : Requirement where
  holds := ¬S.exceeds T
  onViolation := .illFormed

/-- An incomplete type has no size, so it cannot exceed the limit. -/
theorem SizeLimit.notExceeds_of_no_size (S : SizeLimit L) (T : CppType) (h : L.sizeOf T = none) :
    S.notExceeds T |>.holds := by
  simp [SizeLimit.notExceeds, SizeLimit.exceeds, h]

/-- A type whose size is at most the `size_t` maximum satisfies the rule. -/
theorem SizeLimit.notExceeds_of_le (S : SizeLimit L) (T : CppType) (n : Nat)
    (h : L.sizeOf T = some n) (hle : n ≤ S.sizeTMax) : S.notExceeds T |>.holds := by
  simp [SizeLimit.notExceeds, SizeLimit.exceeds]
  intro n' h'
  have hn : n = n' := Option.some.inj (h.symm.trans h')
  omega

/-! ## Pointer types and pointer values ([basic.compound]/3) -/

/-- A pointer value ([basic.compound]/3). -/
inductive PointerValue where
  /-- A pointer to an object or function; the pointer is said to point to
  it. -/
  | pointsTo (o : Object)
  /-- A pointer past the end of an object ([expr.add]). -/
  | pastEnd (o : Object)
  /-- The null pointer value for that type. -/
  | null
  /-- An invalid pointer value. -/
  | invalid
  deriving Repr, DecidableEq, Inhabited

instance : Inhabited Object := ⟨⟨0, .automatic⟩⟩

/-- The object a pointer value points to or points past, if any. -/
def PointerValue.target : PointerValue → Option Object
  | .pointsTo o => some o
  | .pastEnd o => some o
  | .null | .invalid => none

/-- A pointer value is a pointer to or past the end of an object. -/
def PointerValue.pointsToOrPast (P : PointerValue) (o : Object) : Prop :=
  P = .pointsTo o ∨ P = .pastEnd o

/-- The four kinds of pointer values of [basic.compound]/3 are exhaustive. -/
theorem pointerValue_exhaustive (P : PointerValue) :
    (∃ o, P = .pointsTo o) ∨ (∃ o, P = .pastEnd o) ∨ P = .null ∨ P = .invalid := by
  cases P <;> simp

/-- [basic.compound]/3: the type of a pointer to `void` or a pointer to an
object type is an object pointer type. (A pointer to `void` does not have a
pointer-to-object type, because `void` is not an object type.) -/
def isObjectPointerType (pt : QualType) : Prop := pt.ty.isVoid = true ∨ pt.ty.isObjectType = true

/-- A pointer to `void` is an object pointer type but not a pointer to an
object type. -/
theorem isObjectPointerType_void : isObjectPointerType (.mk {} (.fundamental .void)) := Or.inl rfl

theorem isObjectPointerType_not_object_void : CppType.isObjectType (.fundamental .void) = false := by
  decide

/-- [basic.compound]/3: the type of a pointer that can designate a function
is a function pointer type. -/
def isFunctionPointerType (pt : QualType) : Prop := pt.ty.isFunction = true

/-- A pointer to an object of type `T` is referred to as "pointer to `T`". -/
def isPointerTo (T : QualType) : CppType := .pointer T

/-- Pointers to incomplete types are allowed ([basic.compound]/3), although
there are restrictions on what can be done with them
([basic.types.general]). -/
theorem pointer_to_incomplete_allowed (ctx : TypeContext) (T : QualType) :
    isIncompleteType ctx (.mk {} (isPointerTo T)) = false := by
  simp [isPointerTo, isIncompleteType]

/-- Text referring to "pointers" does not apply to pointers to members,
except for pointers to static members: a static member is an object or
function and a pointer to it is an ordinary pointer. -/
def isOrdinaryPointer (t : CppType) : Prop := ∃ pt, t = .pointer pt

theorem memberPointer_not_ordinary (id : EntityId) (q : QualType) : ¬isOrdinaryPointer (.memberPointer id q) := by
  rintro ⟨pt, h⟩; cases h

/-- The byte address represented by a pointer value ([intro.memory]). -/
abbrev Address := Nat

/-- [basic.compound]/3: a pointer value that is a pointer to or past the end
of an object represents the address of the first byte in memory occupied by
the object or the first byte in memory after the end of the storage occupied
by the object, respectively. -/
structure PointerModel where
  /-- The first byte in memory occupied by an object (or that it will
  occupy or used to occupy, if not within its lifetime). -/
  addressOf : Object → Address
  /-- Number of bytes of storage an object occupies; positive. -/
  extentOf : Object → Nat
  /-- Every object occupies at least one byte ([intro.memory]). -/
  extentOf_pos : ∀ o, 0 < extentOf o
  /-- The address represented by a pointer value, if it is not null or
  invalid. -/
  address : PointerValue → Option Address
  /-- A pointer to an object represents the address of its first byte. -/
  address_pointsTo : ∀ o, address (.pointsTo o) = some (addressOf o)
  /-- A pointer past the end represents the first byte after the object's
  storage. -/
  address_pastEnd : ∀ o, address (.pastEnd o) = some (addressOf o + extentOf o)
  /-- Null and invalid pointer values represent no address. -/
  address_null : address .null = none ∧ address .invalid = none

/-- The address represented by a pointer value. -/
def PointerModel.represents (M : PointerModel) (P : PointerValue) (a : Address) : Prop :=
  M.address P = some a

/-- A byte is within the storage occupied by an object. -/
def PointerModel.withinStorage (M : PointerModel) (o : Object) (b : Address) : Prop :=
  M.addressOf o ≤ b ∧ b < M.addressOf o + M.extentOf o

/-- A pointer to an object represents the address of its first byte. -/
theorem PointerModel.pointsTo_represents (M : PointerModel) (o : Object) :
    M.represents (.pointsTo o) (M.addressOf o) := M.address_pointsTo o

/-- A pointer past the end represents the first byte after the storage. -/
theorem PointerModel.pastEnd_represents (M : PointerModel) (o : Object) :
    M.represents (.pastEnd o) (M.addressOf o + M.extentOf o) := M.address_pastEnd o

/-- For pointer arithmetic and comparison, a pointer past the end of the
last element of an array `x` of `n` elements is considered equivalent to a
pointer to a hypothetical array element `n` of `x`, and an object of type `T`
that is not an array element is considered to belong to an array with one
element of type `T`: so a pointer past the end represents the address just
after the storage of the (possibly hypothetical) array, which for a
non-array object is the address just after the object itself. -/
theorem PointerModel.pastEnd_one_element_array (M : PointerModel) (o : Object) :
    M.represents (.pastEnd o) (M.addressOf o + M.extentOf o) ∧
      M.withinStorage o (M.addressOf o) := by
  refine ⟨M.pastEnd_represents o, ?_⟩
  show M.withinStorage o (M.addressOf o)
  unfold PointerModel.withinStorage
  exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (M.extentOf_pos o)⟩

/-- [basic.compound]/3: a pointer past the end of an object is not considered
to point to an unrelated object of the object's type, even if the unrelated
object is located at that address. -/
theorem PointerModel.pastEnd_not_pointsTo (M : PointerModel) (o o' : Object)
    (h : M.addressOf o + M.extentOf o = M.addressOf o') (hne : o ≠ o') :
    M.represents (.pastEnd o) (M.addressOf o') ∧ ¬PointerValue.pointsToOrPast (.pastEnd o) o' := by
  rw [PointerModel.represents, M.address_pastEnd, h]
  refine ⟨rfl, ?_⟩
  rintro (h | h)
  · cases h
  · injection h with h; exact hne h

/-- Pointers to layout-compatible types shall have the same value
representation and alignment requirements ([basic.compound]/3, [basic.align]).
The value representation of pointer types is implementation-defined. -/
structure PointerRepr (L : TypeLayout) (LC : LayoutCompatibility) where
  /-- Two types have the same value representation: the same value bits. -/
  sameValueRepr : CppType → CppType → Prop := fun a b =>
    ∀ p, L.isValueBit a p = L.isValueBit b p
  /-- Pointers to layout-compatible types have the same value representation. -/
  pointers_layoutCompatible_sameValueRepr : ∀ q₁ q₂, LayoutCompatible LC q₁ q₂ →
    sameValueRepr (.pointer q₁) (.pointer q₂)
  /-- Pointers to layout-compatible types have the same alignment. -/
  pointers_layoutCompatible_sameAlign : ∀ q₁ q₂, LayoutCompatible LC q₁ q₂ →
    L.alignOf (.pointer q₁) = L.alignOf (.pointer q₂)

/-- A type is layout-compatible with itself, so pointers to it share value
representation and alignment with themselves under any cv-qualification. -/
theorem PointerRepr.self (R : PointerRepr L LC) (q : QualType) :
    R.sameValueRepr (.pointer q) (.pointer q) ∧ L.alignOf (.pointer q) = L.alignOf (.pointer q) :=
  ⟨R.pointers_layoutCompatible_sameValueRepr q q (layoutCompatible_refl LC q), rfl⟩

/-- Pointers to over-aligned types ([basic.align]) have no special
representation: their value representation is that of pointers to the
unqualified type; only their range of valid values is restricted. -/
theorem PointerRepr.overAlignedNoSpecialRepr (R : PointerRepr L LC) (c : CV) (t : CppType) :
    R.sameValueRepr (.pointer (.mk c t)) (.pointer (.mk {} t)) :=
  R.pointers_layoutCompatible_sameValueRepr _ _ (Or.inl rfl)

/-! ## Association with an evaluation ([basic.compound]/4) -/

/-- An evaluation in the program ([intro.execution]). -/
structure Evaluation where
  /-- Evaluation identity. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [basic.compound]/4: the kinds of evaluation a pointer value can be
associated with. -/
inductive AssociationSource where
  /-- The evaluation of a `string-literal` ([lex.string]) that resulted in
  the string literal object. -/
  | stringLiteral
  /-- The evaluation of an initializer list ([dcl.init.list]) that resulted in
  the backing array. -/
  | initializerList
  /-- The initialization of a template parameter object ([temp.arg.nontype],
  [meta.define.static]). -/
  | templateParameterObject
  deriving Repr, DecidableEq, Inhabited

/-- [basic.compound]/4: a pointer value pointing to a potentially non-unique
object `O` is associated with the evaluation of a string literal, an
initializer list or a template parameter object initialization that is `O`
or of which `O` is a subobject. -/
structure PointerAssociation (C : ClassFacts) where
  /-- Evaluation `E` is of source `s` and resulted in object `o`. -/
  resultedIn : Evaluation → AssociationSource → Object → Prop
  /-- `O` is a subobject of `o`, or equal to it ([intro.object]). -/
  subobjectOf : Object → Object → Prop
  /-- Every object is a subobject of itself. -/
  subobjectOf_refl : ∀ o, subobjectOf o o
  /-- Members, base subobjects and array elements are subobjects. -/
  subobjectOf_members : ∀ o m, C.memberOf o m → subobjectOf m o
  /-- Pointer arithmetic from `P` yields `Q` ([expr.add]). -/
  pointerArithmeticFrom : PointerValue → PointerValue → Prop
/-- [basic.compound]/4: a pointer value `P` is associated with the evaluation
`E` if it points to or past the end of an object `O` and `E` is the evaluation
of a string literal, an initializer list or a template parameter object
initialization that resulted in `O` or in an object of which `O` is a
subobject. -/
def AssociatedWith (A : PointerAssociation C) (P : PointerValue) (E : Evaluation) : Prop :=
  ∃ o, PointerValue.pointsToOrPast P o ∧
    ∃ s o', A.resultedIn E s o' ∧ A.subobjectOf o o'

/-- Pointer arithmetic preserves association: a pointer value obtained by
pointer arithmetic from a pointer value associated with an evaluation `E` is
also associated with `E` ([basic.compound]/4 note). -/
structure PointerAssociation.Arithmetic (C : ClassFacts) extends PointerAssociation C where
  /-- Pointer arithmetic from a value associated with `E` yields a value
  associated with `E`. -/
  arithmetic_preserves : ∀ P Q E, pointerArithmeticFrom P Q →
    AssociatedWith toPointerAssociation P E → AssociatedWith toPointerAssociation Q E

/-- A pointer to the object an evaluation resulted in is associated with it. -/
theorem PointerAssociation.associated_result (A : PointerAssociation C) (E : Evaluation)
    (s : AssociationSource) (o : Object) (h : A.resultedIn E s o) :
    AssociatedWith A (.pointsTo o) E := ⟨o, Or.inl rfl, s, o, h, A.subobjectOf_refl o⟩

/-- A pointer to a member of the object an evaluation resulted in is
associated with it. -/
theorem PointerAssociation.associated_member (A : PointerAssociation C) (E : Evaluation)
    (s : AssociationSource) (o m : Object) (h : A.resultedIn E s o) (hm : C.memberOf o m) :
    AssociatedWith A (.pointsTo m) E := ⟨m, Or.inl rfl, s, o, h, A.subobjectOf_members o m hm⟩

/-- Association is invariant under pointer arithmetic
([basic.compound]/4 note]). -/
theorem PointerAssociation.Arithmetic.associated_arithmetic (A : PointerAssociation.Arithmetic C)
    (P Q : PointerValue) (E : Evaluation) (hp : A.pointerArithmeticFrom P Q)
    (h : AssociatedWith A.toPointerAssociation P E) : AssociatedWith A.toPointerAssociation Q E :=
  A.arithmetic_preserves P Q E hp h

/-! ## Pointers produced before the storage duration ([basic.compound]/5) -/

/-- Moments in time ([intro.execution]); an ordering on them is a parameter. -/
structure Time where
  /-- Time identity. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The model of storage duration and happens-before used by
[basic.compound]/5–6. -/
structure PointerLifetime (M : PointerModel) where
  /-- The beginning of the duration of the region of storage for an object. -/
  storageBegin : Object → Time
  /-- The end of the duration of the region of storage for an object. -/
  storageEnd : Object → Time
  /-- Evaluation `E` happens before time `t`. -/
  happensBefore : Evaluation → Time → Prop
  /-- Evaluation `E` happens after time `t`. -/
  happensAfter : Evaluation → Time → Prop
  /-- Happens-before and happens-after are exclusive. -/
  exclusive : ∀ E t, happensBefore E t → ¬happensAfter E t
  /-- Every evaluation is either before or after a given time. -/
  total : ∀ E t, happensBefore E t ∨ happensAfter E t
  /-- Pointer values produced by an evaluation, or caused to be held by an
  object. -/
  produces : Evaluation → PointerValue → Prop
  /-- The type of an object ([intro.object]). -/
  objectType : Object → CppType
  /-- The class of the behavior of an evaluation. -/
  behaviorOf : Evaluation → BehaviorClass
  /-- [basic.compound]/5: if an evaluation produces or causes an object to
  have a pointer value to or past the end of an object `O` and happens before
  the beginning of the duration of the region of storage for `O`, the
  behavior is undefined. -/
  producesBeforeStorage_undefined : ∀ E o P, produces E P → PointerValue.pointsToOrPast P o →
    happensBefore E (storageBegin o) → behaviorOf E = .undefined

/-- Producing a pointer to an object before its storage duration begins has
undefined behavior ([basic.compound]/5). -/
theorem PointerLifetime.beforeStorage_undefined (Λ : PointerLifetime M) (E : Evaluation) (o : Object)
    (h : Λ.produces E (.pointsTo o)) (hb : Λ.happensBefore E (Λ.storageBegin o)) :
    Λ.behaviorOf E = .undefined :=
  Λ.producesBeforeStorage_undefined E o _ h (Or.inl rfl) hb

/-- Likewise for a pointer past the end. -/
theorem PointerLifetime.beforeStorage_undefined_pastEnd (Λ : PointerLifetime M) (E : Evaluation)
    (o : Object) (h : Λ.produces E (.pastEnd o)) (hb : Λ.happensBefore E (Λ.storageBegin o)) :
    Λ.behaviorOf E = .undefined :=
  Λ.producesBeforeStorage_undefined E o _ h (Or.inr rfl) hb

/-- Relaxed atomic operations ([atomics.order]) can produce such values;
conversions from integers avoid producing them ([expr.reinterpret.cast]): both
are constraints on `produces`, expressed as parameters. -/
def PointerLifetime.integerConversionAvoids (Λ : PointerLifetime M)
    (fromInteger : Int → PointerValue) : Prop :=
  ∀ E o v, Λ.produces E (fromInteger v) → ¬Λ.happensBefore E (Λ.storageBegin o)

/-! ## Validity in the context of an evaluation ([basic.compound]/6) -/

/-- Kinds of evaluation that use a pointer value ([basic.compound]/6). -/
inductive PointerUseKind where
  /-- Indirection (unary `*`) ([expr.unary.op]). -/
  | indirection
  /-- Boolean conversion ([conv.bool]). -/
  | booleanConversion
  /-- Performed by a unary `+`, additive, three-way comparison, relational
  or equality operator ([expr.compound]). -/
  | arithmeticOrComparison
  /-- Any other use. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [basic.compound]/6: a pointer value `P` is valid in the context of an
evaluation `E` if `P` is a pointer to a function or a null pointer value, or
if it is a pointer to or past the end of an object `O` and `E` happens after
the beginning and happens before the end of the duration of the region of
storage for `O`. -/
def ValidInContext (Λ : PointerLifetime M) (P : PointerValue) (E : Evaluation) : Prop :=
  (∃ o, P = .pointsTo o ∧ (Λ.objectType o).isFunction = true) ∨ P = .null ∨
    (∃ o, PointerValue.pointsToOrPast P o ∧ Λ.happensAfter E (Λ.storageBegin o) ∧
      Λ.happensBefore E (Λ.storageEnd o))

/-- The null pointer value is valid in any context. -/
theorem validInContext_null (Λ : PointerLifetime M) (E : Evaluation) : ValidInContext Λ .null E :=
  Or.inr (Or.inl rfl)

/-- A pointer to a function is valid in any context. -/
theorem validInContext_function (Λ : PointerLifetime M) (E : Evaluation) (o : Object)
    (hf : (Λ.objectType o).isFunction = true) : ValidInContext Λ (.pointsTo o) E := Or.inl ⟨o, rfl, hf⟩

/-- An invalid pointer value is never valid in the context of an evaluation. -/
theorem invalid_not_validInContext (Λ : PointerLifetime M) (E : Evaluation) :
    ¬ValidInContext Λ .invalid E := by
  rintro (⟨o, h, _⟩ | ⟨h | ⟨o, h, _, _⟩⟩) <;> nomatch h

/-- [basic.compound]/6: the behavior when `P` is used in `E` and is not valid
in the context of `E`: undefined for indirection; implementation-defined for a
boolean conversion or an evaluation performed by unary `+`, additive,
three-way comparison, relational or equality operators. -/
def invalidPointerBehavior (k : PointerUseKind) : BehaviorClass :=
  match k with
  | .indirection => .undefined
  | .booleanConversion | .arithmeticOrComparison => .implementationDefined
  | .other => .defined

/-- Indirection through an invalid pointer value has undefined behavior. -/
theorem invalidPointerBehavior_indirection : invalidPointerBehavior .indirection = .undefined := rfl

/-- The listed conversions and operators have implementation-defined behavior
on an invalid pointer value. -/
theorem invalidPointerBehavior_conversion (k : PointerUseKind)
    (hk : k = .booleanConversion ∨ k = .arithmeticOrComparison) :
    invalidPointerBehavior k = .implementationDefined := by rcases hk with rfl | rfl <;> rfl

/-- The constraint on the behavior of a program: whenever a pointer value
not valid in the context of an evaluation is used there, the behavior has the
class given by the kind of use. -/
structure PointerUseRules (Λ : PointerLifetime M) where
  /-- Uses of pointer values in evaluations. -/
  uses : Evaluation → PointerValue → PointerUseKind → Prop
  /-- [basic.compound]/6: using a pointer value not valid in the context of
  the evaluation yields the stated behavior class. -/
  invalid_use_behavior : ∀ E P k, uses E P k → ¬ValidInContext Λ P E →
    Λ.behaviorOf E = invalidPointerBehavior k

/-- If an invalid pointer value is used by indirection, the behavior is
undefined ([basic.compound]/6). -/
theorem PointerUseRules.invalid_indirection (R : PointerUseRules Λ) (E : Evaluation)
    (P : PointerValue) (h : R.uses E P .indirection) (hv : ¬ValidInContext Λ P E) :
    Λ.behaviorOf E = .undefined := by
  rw [R.invalid_use_behavior E P .indirection h hv, invalidPointerBehavior_indirection]

/-- If an invalid pointer value is used by a boolean conversion or one of the
listed operators, the behavior is implementation-defined
([basic.compound]/6). -/
theorem PointerUseRules.invalid_conversion (R : PointerUseRules Λ) (E : Evaluation)
    (P : PointerValue) (k : PointerUseKind)
    (hk : k = .booleanConversion ∨ k = .arithmeticOrComparison)
    (h : R.uses E P k) (hv : ¬ValidInContext Λ P E) :
    Λ.behaviorOf E = .implementationDefined := by
  rw [R.invalid_use_behavior E P k h hv]
  exact invalidPointerBehavior_conversion k hk

/-- `P` can be valid in the context of `E` even if it points to a type
unrelated to that of `O` or if `O` is not within its lifetime
([basic.compound]/6 note): validity depends only on the storage duration. -/
theorem validInContext_unrelated_type (Λ : PointerLifetime M) (o : Object) (E : Evaluation)
    (h₁ : Λ.happensAfter E (Λ.storageBegin o)) (h₂ : Λ.happensBefore E (Λ.storageEnd o)) :
    ValidInContext Λ (.pointsTo o) E := Or.inr (Or.inr ⟨o, (Or.inl rfl : PointerValue.pointsToOrPast _ o), h₁, h₂⟩)

/-- An evaluation cannot both happen before the beginning and after the
beginning of a storage duration, so a pointer produced before the duration
is not valid in the context of that evaluation unless it is null or points
to a function. -/
theorem producedBefore_not_valid (Λ : PointerLifetime M) (E : Evaluation) (o : Object)
    (hb : Λ.happensBefore E (Λ.storageBegin o)) :
    ¬(Λ.happensAfter E (Λ.storageBegin o)) := Λ.exclusive E _ hb

/-! ## Pointer-interconvertibility ([basic.compound]/7) -/

/-- [basic.compound]/7: two objects `a` and `b` are pointer-interconvertible
if they are the same object, or one is a union object and the other a
non-static data member of that object, or one is a standard-layout class
object and the other the first non-static data member of that object or any
base class subobject of that object, or there is an object `c` such that `a`
and `c` are pointer-interconvertible and `c` and `b` are
pointer-interconvertible. -/
inductive PointerInterconvertible (C : ClassFacts) : Object → Object → Prop where
  /-- They are the same object. -/
  | same (a : Object) : PointerInterconvertible C a a
  /-- One is a union object and the other a non-static data member of that
  object ([class.union]). -/
  | unionMember (u m : Object) (h : C.memberOf u m ∧ C.isUnionObject u = true) :
      PointerInterconvertible C u m
  /-- One is a standard-layout class object and the other the first
  non-static data member of that object or any base class subobject of that
  object ([class.mem]). -/
  | standardLayoutMember (c m : Object)
      (h : (C.memberOf c m ∧ C.firstMember c = some m) ∨ C.baseSubobjectOf c m) (hs : C.isStandardLayoutObject c = true) :
      PointerInterconvertible C c m
  /-- Symmetry: "two objects a and b are pointer-interconvertible if one is
  ... and the other ..." is a statement about the unordered pair. -/
  | symm {a b : Object} : PointerInterconvertible C a b → PointerInterconvertible C b a
  /-- Transitivity through an intermediate object `c`. -/
  | trans {a c b : Object} : PointerInterconvertible C a c → PointerInterconvertible C c b →
      PointerInterconvertible C a b

/-- The relation is reflexive. -/
theorem PointerInterconvertible.refl (C : ClassFacts) (a : Object) : PointerInterconvertible C a a :=
  .same a

/-- The relation is symmetric. -/
theorem PointerInterconvertible.symm' (C : ClassFacts) {a b : Object}
    (h : PointerInterconvertible C a b) : PointerInterconvertible C b a := .symm h

/-- The relation is transitive. -/
theorem PointerInterconvertible.trans' (C : ClassFacts) {a c b : Object}
    (h₁ : PointerInterconvertible C a c) (h₂ : PointerInterconvertible C c b) :
    PointerInterconvertible C a b := .trans h₁ h₂

/-- [basic.compound]/7: if two objects are pointer-interconvertible, then they
have the same address, and it is possible to obtain a pointer to one from a
pointer to the other via `reinterpret_cast` ([expr.reinterpret.cast]). -/
structure PointerInterconvertibilityFacts (M : PointerModel) (C : ClassFacts) where
  /-- `reinterpret_cast` of a pointer value. -/
  reinterpretCast : PointerValue → PointerValue
  /-- Pointer-interconvertible objects have the same address. -/
  same_address : ∀ a b, PointerInterconvertible C a b → M.addressOf a = M.addressOf b
  /-- A pointer to one is obtainable from a pointer to the other via
  `reinterpret_cast`. -/
  cast_obtains : ∀ a b, PointerInterconvertible C a b →
    reinterpretCast (.pointsTo a) = .pointsTo b

/-- Casting a pointer to an object gives a pointer to the same object. -/
theorem PointerInterconvertibilityFacts.cast_self (F : PointerInterconvertibilityFacts M C)
    (a : Object) : F.reinterpretCast (.pointsTo a) = .pointsTo a :=
  F.cast_obtains a a (.same a)

/-- Pointer-interconvertibility is invariant under the symmetry of the
relation: the addresses agree in both directions. -/
theorem PointerInterconvertibilityFacts.same_address_symm (F : PointerInterconvertibilityFacts M C)
    (a b : Object) (h : PointerInterconvertible C a b) : M.addressOf b = M.addressOf a :=
  F.same_address b a h.symm

/-- An array object and its first element have the same address but are not
pointer-interconvertible ([basic.compound]/7 note). -/
structure ArrayFacts (M : PointerModel) (C : ClassFacts) where
  /-- `e` is the first element of array object `a`. -/
  firstElement : Object → Object → Prop
  /-- A first element is an element of the array. -/
  firstElement_is_element : ∀ a e, firstElement a e → C.elementOfArray a e
  /-- They have the same address. -/
  same_address : ∀ a e, firstElement a e → M.addressOf a = M.addressOf e
  /-- They are not pointer-interconvertible. -/
  not_pi : ∀ a e, firstElement a e → ¬PointerInterconvertible C a e

/-- An array and its first element have the same address yet are not
pointer-interconvertible. -/
theorem ArrayFacts.firstElement_not_pi (A : ArrayFacts M C) (a e : Object)
    (h : A.firstElement a e) : M.addressOf a = M.addressOf e ∧ ¬PointerInterconvertible C a e :=
  ⟨A.same_address a e h, A.not_pi a e h⟩

/-- A byte of storage `b` is reachable through a pointer value that points to
an object `x` if there is an object `y`, pointer-interconvertible with `x`,
such that `b` is within the storage occupied by `y`, or the
immediately-enclosing array object if `y` is an array element
([basic.compound]/8). -/
def Reachable (C : ClassFacts) (M : PointerModel) (P : PointerValue) (b : Address) : Prop :=
  ∃ x y, P = .pointsTo x ∧ PointerInterconvertible C x y ∧
    (M.withinStorage y b ∨
      ∃ a, C.enclosingArray y = some a ∧ C.elementOfArray a y ∧ M.withinStorage a b)

/-- A byte within the storage of the object a pointer points to is reachable
through it. -/
theorem reachable_within (C : ClassFacts) (M : PointerModel) (o : Object) (b : Address)
    (h : M.withinStorage o b) : Reachable C M (.pointsTo o) b :=
  ⟨o, o, rfl, .same o, Or.inl h⟩

/-- A null or invalid pointer value reaches no byte. -/
theorem reachable_null (C : ClassFacts) (M : PointerModel) (b : Address) :
    ¬Reachable C M .null b := by
  rintro ⟨x, y, h, _, _⟩; cases h

/-- Reachability is closed under pointer-interconvertibility of the pointee:
the bytes of storage reachable through a pointer to `y` are reachable through
a pointer to any `x` pointer-interconvertible with `y`. -/
theorem reachable_pi (C : ClassFacts) (M : PointerModel) (x y : Object) (b : Address)
    (h : PointerInterconvertible C x y) (hr : Reachable C M (.pointsTo y) b) :
    Reachable C M (.pointsTo x) b := by
  rcases hr with ⟨y', z, hy, hpi, hw⟩
  injection hy with hy
  subst hy

  exact ⟨x, z, rfl, h.trans hpi, hw⟩

/-! ## Pointers to `void` ([basic.compound]/9) -/

/-- [basic.compound]/9: a pointer to `void` can be used to point to objects
of unknown type. -/
structure VoidPointer (L : TypeLayout) where
  /-- Conversion of an object pointer value to a pointer to `void`. -/
  toVoid : PointerValue → PointerValue
  /-- Such a pointer shall be able to hold any object pointer: converting an
  object pointer to `void*` and back yields the original value. -/
  holds_any : ∀ (P : PointerValue) (o : Object), P = .pointsTo o →
    ∃ Q, toVoid P = Q ∧ PointerValue.target Q = some o
  /-- An object of type "pointer to `void`" shall have the same representation
  and alignment requirements as an object of type "pointer to `char`". -/
  same_size : L.sizeOf (.pointer (.mk {} (.fundamental .void))) =
    L.sizeOf (.pointer (.mk {} (.fundamental .char)))
  /-- Same alignment requirements. -/
  same_align : L.alignOf (.pointer (.mk {} (.fundamental .void))) =
    L.alignOf (.pointer (.mk {} (.fundamental .char)))
  /-- Same representation: the same value bits. -/
  same_repr : ∀ p, L.isValueBit (.pointer (.mk {} (.fundamental .void))) p =
    L.isValueBit (.pointer (.mk {} (.fundamental .char))) p

/-- The requirement of [basic.compound]/9 on an implementation: the two
pointer types have the same representation and alignment requirements. -/
def VoidPointer.requirement (L : TypeLayout) : Requirement where
  holds := L.sizeOf (.pointer (.mk {} (.fundamental .void))) =
      L.sizeOf (.pointer (.mk {} (.fundamental .char))) ∧
    L.alignOf (.pointer (.mk {} (.fundamental .void))) =
      L.alignOf (.pointer (.mk {} (.fundamental .char))) ∧
    ∀ p, L.isValueBit (.pointer (.mk {} (.fundamental .void))) p =
      L.isValueBit (.pointer (.mk {} (.fundamental .char))) p
  onViolation := .illFormed

/-- Every `VoidPointer` structure satisfies the requirement. -/
theorem VoidPointer.satisfies (V : VoidPointer L) : (VoidPointer.requirement L).holds :=
  ⟨V.same_size, V.same_align, V.same_repr⟩

/-- Converting a pointer to an object to `void*` yields a pointer value that
still designates the object: a pointer to `void` can hold any object pointer. -/
theorem VoidPointer.holds_object_pointer (V : VoidPointer L) (o : Object) :
    ∃ Q, V.toVoid (.pointsTo o) = Q ∧ PointerValue.target Q = some o :=
  V.holds_any _ o rfl

end CppStd.Basic.Part04
