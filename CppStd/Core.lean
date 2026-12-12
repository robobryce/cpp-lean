/-!
# Shared vocabulary

Definitions that many clauses of the draft refer to. Each is owned by a
subclause (cited in its docstring); it lives here so that the formalization
of every clause can use the same types.

Clause files may extend this vocabulary in their own namespace but must not
redefine these names.
-/

namespace CppStd

/-! ## [intro.compliance], [intro.abstract], [defns] -/

/-- Translation-time status of a program ([intro.compliance.general],
[defns.well.formed], [defns.ill.formed]). -/
inductive Conformance where
  | wellFormed
  /-- Violates a diagnosable rule: a diagnostic is required. -/
  | illFormed
  /-- Ill-formed, no diagnostic required. -/
  | illFormedNDR
  deriving Repr, DecidableEq, Inhabited

/-- Classification of behavior ([defns.undefined], [defns.unspecified],
[defns.impl.defined], [defns.erroneous], [defns.cond.supp],
[defns.locale.specific]). -/
inductive BehaviorClass where
  | defined
  | unspecified
  | implementationDefined
  | localeSpecific
  | conditionallySupported
  | erroneous
  | undefined
  deriving Repr, DecidableEq, Inhabited

/-- A requirement of the draft: a proposition together with what follows when
it does not hold. Use this to state "shall" rules uniformly. -/
structure Requirement where
  holds : Prop
  /-- Consequence of violation at translation time, if it is a translation
  rule. -/
  onViolation : Conformance := .illFormed

/-! ## [basic.type.qualifier] -/

/-- cv-qualification. -/
structure CV where
  const : Bool := false
  volatile : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace CV
def none : CV := {}
def c : CV := { const := true }
def v : CV := { volatile := true }
def cv : CV := { const := true, volatile := true }

/-- [basic.type.qualifier]/5: the partial ordering "more cv-qualified". -/
instance : LE CV := ⟨fun a b => (a.const → b.const) ∧ (a.volatile → b.volatile)⟩
instance : LT CV := ⟨fun a b => a ≤ b ∧ a ≠ b⟩
instance (a b : CV) : Decidable (a ≤ b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : CV) : Decidable (a < b) := inferInstanceAs (Decidable (_ ∧ _))

/-- Union of qualifiers. -/
def union (a b : CV) : CV := ⟨a.const || b.const, a.volatile || b.volatile⟩

theorem le_refl (a : CV) : a ≤ a := ⟨id, id⟩
theorem le_trans {a b c : CV} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  ⟨fun h => h₂.1 (h₁.1 h), fun h => h₂.2 (h₁.2 h)⟩
theorem le_antisymm {a b : CV} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  cases a with | mk ac av => cases b with | mk bc bv =>
  cases ac <;> cases av <;> cases bc <;> cases bv <;> first | rfl | (exfalso; revert h₁ h₂; decide)
end CV

/-! ## [basic.fundamental] -/

/-- Fundamental types. Extended integer and floating-point types are indexed
by an implementation-chosen identifier. -/
inductive Fundamental where
  | void | nullptrT | bool
  | char | signedChar | unsignedChar
  | char8T | char16T | char32T | wcharT
  | short | unsignedShort | int | unsignedInt
  | long | unsignedLong | longLong | unsignedLongLong
  | extSigned (id : Nat) | extUnsigned (id : Nat)
  | float | double | longDouble
  /-- Extended floating-point types ([basic.extended.fp]), e.g.
  `std::float32_t`. -/
  | extFloat (id : Nat)
  /-- `std::meta::info`. -/
  | metaInfo
  deriving Repr, DecidableEq, Inhabited

namespace Fundamental

/-- Standard signed integer types ([basic.fundamental]/1). -/
def isStandardSigned : Fundamental → Bool
  | signedChar | short | int | long | longLong => true
  | _ => false

/-- Standard unsigned integer types ([basic.fundamental]/2). -/
def isStandardUnsigned : Fundamental → Bool
  | unsignedChar | unsignedShort | unsignedInt | unsignedLong | unsignedLongLong => true
  | _ => false

def isSignedInteger : Fundamental → Bool
  | extSigned _ => true
  | t => t.isStandardSigned

def isUnsignedInteger : Fundamental → Bool
  | extUnsigned _ => true
  | t => t.isStandardUnsigned

/-- Character types ([basic.fundamental]/11). -/
def isCharacter : Fundamental → Bool
  | char | wcharT | char8T | char16T | char32T => true
  | _ => false

/-- Integral types ([basic.fundamental]/11): `bool`, character types, signed
and unsigned integer types. -/
def isIntegral (t : Fundamental) : Bool :=
  t == bool || t.isCharacter || t.isSignedInteger || t.isUnsignedInteger

/-- Floating-point types ([basic.fundamental]/12). -/
def isFloatingPoint : Fundamental → Bool
  | float | double | longDouble | extFloat _ => true
  | _ => false

/-- Arithmetic types ([basic.fundamental]/14 note via [basic.types]). -/
def isArithmetic (t : Fundamental) : Bool := t.isIntegral || t.isFloatingPoint

/-- The corresponding unsigned type of a standard signed type
([basic.fundamental]/2). -/
def toUnsigned : Fundamental → Fundamental
  | signedChar => unsignedChar | short => unsignedShort | int => unsignedInt
  | long => unsignedLong | longLong => unsignedLongLong
  | extSigned i => extUnsigned i
  | t => t

def toSigned : Fundamental → Fundamental
  | unsignedChar => signedChar | unsignedShort => short | unsignedInt => int
  | unsignedLong => long | unsignedLongLong => longLong
  | extUnsigned i => extSigned i
  | t => t

end Fundamental

/-! ## Types ([basic.types], [basic.compound], [dcl.meaning]) -/

/-- Identity of a class, enumeration, or other declared entity. What an id
denotes is given by an environment owned by the clause that uses it. -/
structure EntityId where
  id : Nat
  deriving Repr, DecidableEq, Inhabited, Hashable

inductive RefKind where
  | lvalue | rvalue
  deriving Repr, DecidableEq, Inhabited

/-- Optional ref-qualifier of a function type ([dcl.fct]). -/
abbrev RefQualifier := Option RefKind

mutual
/-- A possibly cv-qualified type. -/
inductive QualType where
  | mk (cv : CV) (ty : CppType)

/-- C++ types ([basic.types.general], [basic.compound]). Named `CppType`
because `Type` is a Lean keyword. -/
inductive CppType where
  | fundamental (t : Fundamental)
  /-- Pointer to object or function ([dcl.ptr]). -/
  | pointer (pointee : QualType)
  /-- Reference ([dcl.ref]). -/
  | reference (kind : RefKind) (referent : QualType)
  /-- Array of known (`some n`) or unknown bound ([dcl.array]). -/
  | array (element : QualType) (bound : Option Nat)
  /-- Function type ([dcl.fct]): return type, parameter-type-list, trailing
  ellipsis, cv-qualifier-seq, ref-qualifier, exception specification. -/
  | function (ret : QualType) (params : List QualType) (variadic : Bool)
      (cv : CV) (ref : RefQualifier) (isNoexcept : Bool)
  /-- Class type (class, struct or union) ([class]). -/
  | class_ (id : EntityId)
  /-- Enumeration type ([dcl.enum]). -/
  | enum (id : EntityId)
  /-- Pointer to non-static member ([dcl.mptr]). -/
  | memberPointer (cls : EntityId) (member : QualType)
end

namespace QualType
def cv : QualType → CV | .mk c _ => c
def ty : QualType → CppType | .mk _ t => t
/-- An unqualified type. -/
def unqual (t : CppType) : QualType := .mk {} t
/-- Add qualifiers. -/
def addCV (q : QualType) (c : CV) : QualType := .mk (q.cv.union c) q.ty
/-- Strip top-level qualifiers ([basic.type.qualifier]). -/
def removeCV (q : QualType) : QualType := .mk {} q.ty
end QualType

instance : Coe CppType QualType := ⟨QualType.unqual⟩
instance : Coe Fundamental CppType := ⟨CppType.fundamental⟩
instance : Inhabited CppType := ⟨.fundamental .void⟩
instance : Inhabited QualType := ⟨.mk {} default⟩

namespace CppType

def isReference : CppType → Bool | reference .. => true | _ => false
def isFunction : CppType → Bool | function .. => true | _ => false
def isArray : CppType → Bool | array .. => true | _ => false
def isPointer : CppType → Bool | pointer .. => true | _ => false
def isClass : CppType → Bool | class_ .. => true | _ => false
def isEnum : CppType → Bool | enum .. => true | _ => false
def isMemberPointer : CppType → Bool | memberPointer .. => true | _ => false
def isVoid : CppType → Bool | fundamental .void => true | _ => false

/-- [basic.types.general]/8: an object type is a type that is not a function
type, not a reference type, and not *cv* `void`. -/
def isObjectType (t : CppType) : Bool := !t.isFunction && !t.isReference && !t.isVoid

def isArithmetic : CppType → Bool
  | fundamental f => f.isArithmetic
  | _ => false

def isIntegral : CppType → Bool
  | fundamental f => f.isIntegral
  | _ => false

def isFloatingPoint : CppType → Bool
  | fundamental f => f.isFloatingPoint
  | _ => false

def isNullptrT : CppType → Bool | fundamental .nullptrT => true | _ => false

/-- [basic.types.general]/9: scalar types — arithmetic, enumeration, pointer,
pointer-to-member, `std::meta::info`, `std::nullptr_t`. -/
def isScalar (t : CppType) : Bool :=
  t.isArithmetic || t.isEnum || t.isPointer || t.isMemberPointer || t.isNullptrT ||
  (match t with | fundamental .metaInfo => true | _ => false)

end CppType

/-! ## [basic.lval] -/

/-- Value categories ([basic.lval]/1). -/
inductive ValueCategory where
  | lvalue | xvalue | prvalue
  deriving Repr, DecidableEq, Inhabited

namespace ValueCategory
/-- A glvalue is an lvalue or an xvalue. -/
def isGlvalue : ValueCategory → Bool | prvalue => false | _ => true
/-- An rvalue is a prvalue or an xvalue. -/
def isRvalue : ValueCategory → Bool | lvalue => false | _ => true

theorem glvalue_or_prvalue (c : ValueCategory) : c.isGlvalue = true ∨ c = prvalue := by
  cases c <;> simp [isGlvalue]
theorem lvalue_or_rvalue (c : ValueCategory) : c = lvalue ∨ c.isRvalue = true := by
  cases c <;> simp [isRvalue]
end ValueCategory

/-! ## [basic.stc], [basic.link] -/

/-- Storage duration ([basic.stc.general]/1). -/
inductive StorageDuration where
  | static | thread | automatic | dynamic
  deriving Repr, DecidableEq, Inhabited

/-- Linkage of a name ([basic.link]/2). -/
inductive Linkage where
  | none | internal | module | external
  deriving Repr, DecidableEq, Inhabited

/-! ## Implementation parameters -/

/-- The implementation-defined quantities of [basic.fundamental] that most
clauses need. Clause files that need further implementation-defined choices
take their own parameter structure. -/
structure Implementation where
  /-- Number of bits in a byte (`CHAR_BIT`), at least 8 ([intro.memory]). -/
  charBit : Nat
  charBit_ge : 8 ≤ charBit
  /-- Width of each integral type ([basic.fundamental]/3–5). -/
  width : Fundamental → Nat
  /-- Whether plain `char` is signed ([basic.fundamental]/7). -/
  charIsSigned : Bool
  /-- Whether `wchar_t`'s underlying type is signed. -/
  wcharIsSigned : Bool
  /-- Minimum widths of Table [basic.fundamental.width]. -/
  width_schar : 8 ≤ width .signedChar
  width_short : 16 ≤ width .short
  width_int : 16 ≤ width .int
  width_long : 32 ≤ width .long
  width_llong : 64 ≤ width .longLong
  /-- Each signed type provides at least as much as the preceding one. -/
  width_mono : width .signedChar ≤ width .short ∧ width .short ≤ width .int ∧
    width .int ≤ width .long ∧ width .long ≤ width .longLong
  /-- Unsigned types have the same width as the corresponding signed type. -/
  width_unsigned : ∀ t, width (Fundamental.toUnsigned t) = width t

namespace Implementation

/-- Signedness of an integral type under this implementation. -/
def isSigned (I : Implementation) : Fundamental → Bool
  | .char => I.charIsSigned
  | .wcharT => I.wcharIsSigned
  | t => t.isSignedInteger

/-- Range of representable values of an integral type
([basic.fundamental]/1–2): `[-2^(N-1), 2^(N-1))` if signed, `[0, 2^N)`
otherwise; `bool` holds 0 and 1. -/
def representable (I : Implementation) (t : Fundamental) (v : Int) : Prop :=
  if t = .bool then v = 0 ∨ v = 1
  else if I.isSigned t then -(2 ^ (I.width t - 1) : Int) ≤ v ∧ v < 2 ^ (I.width t - 1)
  else 0 ≤ v ∧ v < 2 ^ I.width t

instance (I : Implementation) (t : Fundamental) (v : Int) : Decidable (I.representable t v) := by
  unfold representable; split <;> (try split) <;> infer_instance

end Implementation

end CppStd
