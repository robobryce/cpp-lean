import CppStd.Support.Part01.CHeaders

/-!
# [cstddef.syn], [support.types.nullptr], [support.types.layout]

Header `<cstddef>`, null pointers, and the sizes, alignments and offsets
that the header provides.
-/

namespace CppStd.Support.Part01

/-! ## [cstddef.syn] Header `<cstddef>` synopsis -/

/-- `std::byte` ([cstddef.syn]): `enum class byte : unsigned char {}`. -/
def byteType : CppType := .enum (EntityId.mk 0xFF)

/-- The type `std::nullptr_t` is `decltype(nullptr)` ([support.types.nullptr]/1). -/
def nullptrT : CppType := .fundamental .nullptrT

/-- The `<cstddef>` type aliases ([cstddef.syn]): names and the entities they
denote. `ptrdiff_t` and `size_t` are implementation-defined
([support.types.layout]/2–3); `max_align_t` is described in
[support.types.layout]/5. -/
def cstddefTypes : List String := ["ptrdiff_t", "size_t", "max_align_t", "nullptr_t", "byte"]

/-- `std::byte` operations declared by `<cstddef>` ([support.types.byteops]);
specified in `CppStd.Support.Part01.Byte`. -/
def byteOpNames : List String :=
  ["operator<<=", "operator<<", "operator>>=", "operator>>", "operator|=", "operator|",
   "operator&=", "operator&", "operator^=", "operator^", "operator~", "to_integer"]

/-- The declarations of the header `<cstddef>` that are not in C `<stddef.h>`:
`byte` and its operations ([cstddef.syn]/1). -/
def cstddefAdded : List CDecl :=
  CDecl.ofTypes ["byte"] ++ CDecl.ofFunctions byteOpNames

/-- Properties of class types owned by [class.prop] that this clause needs. -/
structure ClassProps where
  /-- [class.prop]/1: `T` is a standard-layout class. -/
  isStandardLayout : CppType → Bool
  /-- [class.mem]: `m` names a non-static data member of `T`. -/
  hasNonStaticDataMember : CppType → MemberDesignator → Bool

/-- The header `<cstddef>` ([cstddef.syn]/1): its contents and meaning are
those of C `<stddef.h>` except that `wchar_t` is not declared, the macro
`unreachable` is not defined, `byte` and its operations are declared, and
`NULL`, `ptrdiff_t`, `size_t` are constrained in [support.types.nullptr] and
[support.types.layout]; `offsetof` accepts a restricted set of types. -/
structure CstddefHeader (C : CStandardLibrary) (P : ClassProps) extends CHeader Unit where
  /-- Contents: C `<stddef.h>` minus `wchar_t` and `unreachable`, plus `byte`
  and its operations. -/
  sameContents : C.stddef_h.sameExcept toCHeader ["wchar_t"] ["unreachable"] cstddefAdded
  /-- "and meaning": shared declarations have the C meaning, except `offsetof`
  whose type argument set is restricted. -/
  sameMeaning : C.stddef_h.sameMeaning toCHeader ["offsetof"]
  /-- Value of `offsetof(type, member)` in C++ ([support.types.layout]/1:
  the same semantics as the C macro). -/
  offsetof : CppType → MemberDesignator → Option Int
  /-- [support.types.layout]/1: where C++ accepts `offsetof(T, m)` (a
  standard-layout class and a non-static data member), its semantics are the
  C semantics. -/
  offsetof_same : ∀ T m, P.isStandardLayout T → P.hasNonStaticDataMember T m →
      offsetof T m = C.offsetof T m

/-- C++ `offsetof` accepts a standard-layout class type and a non-static
data member ([support.types.layout]/1). -/
def CstddefHeader.accepts (h : CstddefHeader C P) (T : CppType) (m : MemberDesignator) : Prop :=
  P.isStandardLayout T ∧ P.hasNonStaticDataMember T m

/-- [cstddef.syn]/1: the header declares `byte`. -/
theorem cstddef_declares_byte (h : CstddefHeader C P) : h.toCHeader.declaresType "byte" := by
  rw [h.sameContents.1 "byte"]
  exact Or.inr (by decide)

/-- [cstddef.syn]/1: the header does not declare `wchar_t`. -/
theorem cstddef_no_wchar_t (h : CstddefHeader C P) : ¬ h.toCHeader.declaresType "wchar_t" := by
  rw [h.sameContents.1 "wchar_t"]
  have h1 : ¬ CDecl.mk .type "wchar_t" ∈ cstddefAdded := by decide
  simp [h1]

/-- [cstddef.syn]/1: the header does not define `unreachable`. -/
theorem cstddef_no_unreachable (h : CstddefHeader C P) : ¬ h.toCHeader.definesMacro "unreachable" := by
  rw [h.sameContents.2.1 "unreachable"]
  have h1 : ¬ CDecl.mk .macro "unreachable" ∈ cstddefAdded := by decide
  simp [h1]

/-- [cstddef.syn]/1: the header declares every `byte` operation. -/
theorem cstddef_declares_byte_ops (h : CstddefHeader C P) {n : String} (hn : n ∈ byteOpNames) :
    h.toCHeader.declaresFunction n := by
  rw [h.sameContents.2.2 n]
  simp only [cstddefAdded, List.mem_append, CDecl.mem_ofFunctions]
  exact Or.inr (Or.inr hn)

/-- [cstddef.syn]/1: the header declares `ptrdiff_t`, `size_t`, `max_align_t`
and `nullptr_t` (as C `<stddef.h>` does, [library.c]). -/
theorem cstddef_declares_C_types (h : CstddefHeader C P) {n : String}
    (hn : n ∈ ["ptrdiff_t", "size_t", "max_align_t", "nullptr_t"]) :
    h.toCHeader.declaresType n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  all_goals
    rw [h.sameContents.1 _]
    refine Or.inl ⟨C.stddef_types _ (by simp), by simp⟩

/-- [cstddef.syn]/1: the header defines the macro `NULL`. -/
theorem cstddef_defines_NULL (h : CstddefHeader C P) : h.toCHeader.definesMacro "NULL" := by
  rw [h.sameContents.2.1 "NULL"]
  exact Or.inl ⟨C.stddef_macros "NULL" (by simp), by simp⟩

/-- [cstddef.syn]/1: the header defines the macro `offsetof`. -/
theorem cstddef_defines_offsetof (h : CstddefHeader C P) : h.toCHeader.definesMacro "offsetof" := by
  rw [h.sameContents.2.1 "offsetof"]
  exact Or.inl ⟨C.stddef_macros "offsetof" (by simp), by simp⟩

/-- [cstddef.syn]/1: `NULL` has the C meaning. -/
theorem cstddef_NULL_meaning (h : CstddefHeader C P) :
    h.toCHeader.meaning ⟨.macro, "NULL"⟩ = C.stddef_h.meaning ⟨.macro, "NULL"⟩ := by
  have h1 : CDecl.mk .macro "NULL" ∈ C.stddef_h.decls := C.stddef_macros "NULL" (by simp)
  exact (h.sameMeaning ⟨.macro, "NULL"⟩ h1 (cstddef_defines_NULL h) (by decide)).symm

/-! ## [support.types.nullptr] Null pointers -/

/-- A minimal expression grammar for the typing facts about `nullptr` and
`&` ([support.types.nullptr]/1 note, [expr.unary.op]). -/
inductive NullExpr where
  /-- The literal `nullptr`. -/
  | nullptrLit
  /-- An id-expression naming an object. -/
  | obj (T : CppType) (isLvalue : Bool)
  /-- Unary `&`. -/
  | addrOf (e : NullExpr)

/-- Whether an expression is an lvalue ([basic.lval]); a literal is a
prvalue, the result of unary `&` is a prvalue. -/
def NullExpr.isLvalue : NullExpr → Bool
  | nullptrLit => false
  | obj _ l => l
  | addrOf _ => false

/-- Static type of an expression; `none` if the expression is ill-formed
(the operand of `&` shall be an lvalue, [expr.unary.op]/2). -/
def NullExpr.typeOf : NullExpr → Option CppType
  | nullptrLit => some nullptrT
  | obj T _ => some T
  | addrOf e => match e.typeOf with
    | some T => if e.isLvalue then some (.pointer (.mk {} T)) else none
    | none => none

/-- [support.types.nullptr]/1: `nullptr_t` is a synonym for the type of a
`nullptr` expression. -/
theorem nullptrLit_type : NullExpr.typeOf .nullptrLit = some nullptrT := rfl

/-- [support.types.nullptr]/1 note: `nullptr`'s address cannot be taken. -/
theorem cannotTakeNullptrAddress : NullExpr.typeOf (.addrOf .nullptrLit) = none := by
  simp [NullExpr.typeOf, NullExpr.isLvalue]

/-- [support.types.nullptr]/1 note: the address of a `nullptr_t` object that
is an lvalue can be taken; it has type `nullptr_t*`. -/
theorem canTakeNullptrTObjectAddress :
    NullExpr.typeOf (.addrOf (.obj nullptrT true)) = some (.pointer ⟨{}, nullptrT⟩) := rfl

/-- The operand of `&` shall be an lvalue ([expr.unary.op]); a prvalue of
type `nullptr_t` converted to an xvalue cannot have its address taken. -/
theorem cannotTakePrvalueAddress :
    NullExpr.typeOf (.addrOf (.obj nullptrT false)) = none := by
  simp [NullExpr.typeOf, NullExpr.isLvalue]

/-- Candidate spellings of the macro `NULL`: an integer literal, the
`nullptr` literal, or a cast expression (which is not a literal,
[expr.post.typeid], [lex.literal]). -/
inductive NullDef where
  /-- `0`, `0L`, ... with the literal's value. -/
  | intLit (value : Int)
  /-- `nullptr`. -/
  | nullptrLit
  /-- `(void*)0`: a cast expression, not a literal. -/
  | castToVoidPtr (value : Int)
  deriving Repr, DecidableEq

/-- A null pointer constant ([conv.ptr]): an integer literal with value zero
or a prvalue of type `nullptr_t`. -/
def NullDef.isNullPointerConstant : NullDef → Bool
  | intLit v => v == 0
  | nullptrLit => true
  | castToVoidPtr _ => false

/-- [support.types.nullptr]/2: `NULL` is a literal ([lex.icon], [lex.nullptr]). -/
def NullDef.isLiteral : NullDef → Bool
  | intLit _ | nullptrLit => true
  | castToVoidPtr _ => false

/-- [support.types.nullptr]/2: the implementation-defined `NULL` is a null
pointer constant that is a literal. -/
structure NullMacro where
  /-- Implementation-defined definition of `NULL`. -/
  definition : NullDef
  is_null_pointer_constant : definition.isNullPointerConstant = true
  is_literal : definition.isLiteral = true

/-- Footnote to [support.types.nullptr]/2: `nullptr`, `0` and `0L` are
possible definitions. -/
example : (NullDef.intLit 0).isNullPointerConstant && (NullDef.intLit 0).isLiteral = true := by decide
example : (NullDef.intLit 0).isNullPointerConstant && (NullDef.intLit 0).isLiteral := by decide

/-- Footnote to [support.types.nullptr]/2: `(void*)0` is not a possible
definition because it is not a literal. -/
example : (NullDef.castToVoidPtr 0).isLiteral = false := by decide

/-- Footnote to [support.types.nullptr]/2: a nonzero integer literal is a
literal but not a null pointer constant. -/
example : (NullDef.intLit 1).isNullPointerConstant = false := by decide

/-! ## [support.types.layout] Sizes, alignments, and offsets -/

/-- A type argument of `offsetof` as seen from a template: the type and
whether it is dependent ([temp.dep.type]). -/
structure TypeArg where
  /-- The `type` argument. -/
  type : CppType
  /-- [temp.dep.type]: whether the type is dependent. -/
  dependent : Bool

/-- A small expression grammar with dependency information ([temp.dep.expr],
[temp.dep.constexpr]). -/
inductive DepExpr where
  /-- `offsetof(type, member-designator)`. -/
  | offsetofE (T : TypeArg) (m : MemberDesignator)
  /-- Any other expression with its dependency. -/
  | other (typeDependent valueDependent : Bool)

/-- [temp.dep.expr]: whether an expression is type-dependent. -/
def DepExpr.typeDependent : DepExpr → Bool
  | offsetofE _ _ => false
  | other td _ => td

/-- [temp.dep.constexpr]: whether an expression is value-dependent. -/
def DepExpr.valueDependent : DepExpr → Bool
  | offsetofE T _ => T.dependent
  | other _ vd => vd

/-- [support.types.layout]/1: `offsetof(T, m)` is never type-dependent. -/
theorem offsetof_not_type_dependent (T : TypeArg) (m : MemberDesignator) :
    (DepExpr.offsetofE T m).typeDependent = false := rfl

/-- [support.types.layout]/1: `offsetof(T, m)` is value-dependent if and only
if `T` is dependent. -/
theorem offsetof_value_dependent_iff (T : TypeArg) (m : MemberDesignator) :
    (DepExpr.offsetofE T m).valueDependent = true ↔ T.dependent = true := by
  simp [DepExpr.valueDependent]

/-- `noexcept(E)` for the grammar above ([expr.unary.noexcept]). -/
def DepExpr.noexcept : DepExpr → Bool
  | offsetofE _ _ => true
  | other _ _ => false

/-- [support.types.layout]/1: no operation invoked by `offsetof` throws and
`noexcept(offsetof(T, m))` is `true`. -/
theorem offsetof_noexcept (T : TypeArg) (m : MemberDesignator) :
    (DepExpr.offsetofE T m).noexcept = true := rfl

/-- [support.types.layout]/1: behavior of `offsetof(T, m)` for a type and a
member designator: undefined for a static data member or a function member,
defined for a standard-layout class, conditionally-supported otherwise. -/
def offsetofBehavior (P : ClassProps) (T : TypeArg) (m : MemberDesignator) : BehaviorClass :=
  if m.kind ≠ .nonStaticData then .undefined
  else if P.isStandardLayout T.type then .defined else .conditionallySupported

/-- The result of applying `offsetof` to a static data member or a function
member is undefined ([support.types.layout]/1). -/
theorem offsetof_static_or_function_undefined (P : ClassProps) (T : TypeArg) (m : MemberDesignator)
    (h : m.kind = .staticData ∨ m.kind = .memberFunction) :
    offsetofBehavior P T m = .undefined := by
  simp [offsetofBehavior] <;> cases h <;> simp_all

/-- Use of `offsetof` with a non-standard-layout type is conditionally
supported ([support.types.layout]/1). -/
theorem offsetof_non_standard_layout (P : ClassProps) (T : TypeArg) (m : MemberDesignator)
    (h : ¬ P.isStandardLayout T.type) (hm : m.kind = .nonStaticData) :
    offsetofBehavior P T m = .conditionallySupported := by
  simp [offsetofBehavior, h, hm]

/-- [support.types.layout]/2–3: `ptrdiff_t` and `size_t` are
implementation-defined integer types with the stated capacity; both the
implementation ([basic.fundamental] widths) and the C library are parameters. -/
structure LayoutImpl (I : Implementation) where
  /-- The type `ptrdiff_t`. -/
  ptrdiffT : Fundamental
  /-- `ptrdiff_t` is a signed integer type. -/
  ptrdiffT_signed : I.isSigned ptrdiffT = true
  /-- The type `size_t`. -/
  sizeT : Fundamental
  /-- `size_t` is an unsigned integer type. -/
  sizeT_unsigned : sizeT.isUnsignedInteger = true
  /-- Size in bytes of the largest object ([expr.sizeof]/2, implementation-defined). -/
  maxObjectSize : Nat
  /-- Maximum number of elements of any array object ([expr.add]/2). -/
  maxArrayLength : Nat
  /-- [support.types.layout]/3: `size_t` is large enough to contain the size
  in bytes of any object. -/
  sizeT_holds : maxObjectSize < 2 ^ I.width sizeT
  /-- [support.types.layout]/2: `ptrdiff_t` can hold the difference of two
  subscripts in an array object ([expr.add]/2: `P - Q` is `i - j`). -/
  ptrdiffT_holds : ∀ n ≤ maxArrayLength, ∀ i j, i < n → j < n →
      I.representable ptrdiffT (i - j)

/-- Difference of two subscripts in an array object ([expr.add]/2). -/
def subarrayDiff (i j : Nat) : Int := i - j

/-- [support.types.layout]/4 (recommended): integer conversion rank
([conv.rank]) of the standard types; `bool` has the lowest rank, the
character types share a rank, and the signed/unsigned pair of a rank is equal.
Extended types rank above `long long`. -/
def convRank : Fundamental → Nat
  | .bool => 0
  | .char | .signedChar | .unsignedChar | .wcharT | .char8T | .char16T | .char32T => 1
  | .short | .unsignedShort => 2
  | .int | .unsignedInt => 3
  | .long | .unsignedLong => 4
  | .longLong | .unsignedLongLong => 5
  | .extSigned _ | .extUnsigned _ => 6
  | _ => 7

/-- Whether a signed integer type is large enough to hold every array
subscript difference ("a larger size is necessary", [support.types.layout]/4). -/
def largeEnoughForPtrdiff (I : Implementation) (L : LayoutImpl I) (t : Fundamental) : Prop :=
  I.isSigned t = true ∧ ∀ n ≤ L.maxArrayLength, ∀ i j, i < n → j < n → I.representable t (subarrayDiff i j)

/-- Whether an unsigned integer type is large enough to hold the size of any
object ([support.types.layout]/4). -/
def largeEnoughForSize (I : Implementation) (L : LayoutImpl I) (t : Fundamental) : Prop :=
  t.isUnsignedInteger = true ∧ L.maxObjectSize < 2 ^ I.width t

/-- [support.types.layout]/4 (recommended, "should"): the ranks of `ptrdiff_t`
and `size_t` are no greater than that of `signed long int` unless a larger
size is necessary. -/
def recommendedLayoutChoice (I : Implementation) (L : LayoutImpl I) : Prop :=
  (convRank L.ptrdiffT ≤ convRank .long ∨ ¬ largeEnoughForPtrdiff I L .long) ∧
    (convRank L.sizeT ≤ convRank .long ∨ ¬ largeEnoughForSize I L .unsignedLong)

/-- Properties of types owned by [basic.align], [class.prop] and
[class.default.ctor] that [support.types.layout]/5 needs. -/
structure TypeProps where
  /-- Alignment requirement of a type ([basic.align]/2). -/
  alignment : CppType → Nat
  /-- [basic.types]: trivially copyable ([class.prop]). -/
  isTriviallyCopyable : CppType → Bool
  /-- [class.prop]/1: standard-layout class. -/
  isStandardLayout : CppType → Bool
  /-- [class.default.ctor]: trivially default constructible. -/
  isTriviallyDefaultConstructible : CppType → Bool
  /-- [basic.align]: the alignment of the type is supported in every context. -/
  alignmentSupported : CppType → Prop

/-- [support.types.layout]/5: `max_align_t` is a trivially copyable
standard-layout type whose alignment requirement is at least as great as that
of every scalar type and is supported in every context;
`is_trivially_default_constructible_v<max_align_t>` is `true`. -/
structure MaxAlignT (P : TypeProps) where
  /-- The type `max_align_t`. -/
  type : CppType
  triviallyCopyable : P.isTriviallyCopyable type = true
  standardLayout : P.isStandardLayout type = true
  /-- Alignment at least as great as that of every scalar type. -/
  alignGeScalar : ∀ t : CppType, t.isScalar → P.alignment t ≤ P.alignment type
  /-- Alignment requirement supported in every context ([basic.align]). -/
  supported : P.alignmentSupported type
  /-- `std::is_trivially_default_constructible_v<max_align_t>` is `true`. -/
  triviallyDefaultConstructible : P.isTriviallyDefaultConstructible type = true

end CppStd.Support.Part01
