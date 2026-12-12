import CppStd.Core
import CppStd.U.Basic04.TypesGeneral
import CppStd.U.Basic04.TypesTrivial
import CppStd.U.Basic04.Fundamental
import CppStd.U.Basic04.ExtendedFP
import CppStd.U.Basic04.Compound
import CppStd.U.Basic04.TypeQualifier
import CppStd.U.Basic04.ConvRank

/-!
# [basic.types] Types

Unit basic-04: [basic.types.general] (object and value representation,
cv-qualified types, object types, scalar/trivially-copyable/standard-layout
types, layout compatibility), [basic.types.trivial], [basic.fundamental],
[basic.extended.fp], [basic.compound], [basic.type.qualifier] and [conv.rank].
The helper modules hold the formalization; this module ties them together
into one implementation model.
-/

namespace CppStd.Basic04

/-- The implementation-defined facts about types that this unit depends on:
the integer widths and signedness (`Implementation`), the layout of every
type (`TypeLayout` through `SignedUnsignedLayout`), the underlying types of
the fundamental types and the integer conversion rank. -/
structure TypeModel where
  /-- Widths, signedness and representable ranges ([basic.fundamental]). -/
  impl : Implementation
  /-- Layout, including the signed/unsigned correspondence. -/
  layout : SignedUnsignedLayout impl
  /-- Underlying types of the fundamental types ([basic.fundamental]/6–10). -/
  underlying : UnderlyingTypes impl
  /-- The layout is the one the underlying types refer to. -/
  underlying_layout : underlying.toSignedUnsignedLayout.toTypeLayout = layout.toTypeLayout
  /-- Character types and their underlying types. -/
  characters : CharacterTypes impl underlying
  /-- Narrow character representations ([basic.fundamental]/7). -/
  narrow : NarrowCharacterRepr layout.toTypeLayout impl underlying
  /-- Support of the named extended floating-point types. -/
  extFP : ExtFPSupport
  /-- Layout compatibility of enumerations and standard-layout classes
  ([basic.types.general]/16). -/
  layoutCompat : LayoutCompatibility
  /-- Pointers to layout-compatible types have the same value representation
  and alignment requirements ([basic.compound]/3). -/
  pointerRepr : PointerRepr layout.toTypeLayout layoutCompat

/-- Every named extended floating-point type the model supports is an extended
floating-point type with exactly the format's parameters. -/
theorem TypeModel.supported_named (m : TypeModel) (n : NamedFormat) (f : Fundamental)
    (h : m.extFP.alias n = some f) : (∃ i, f = .extFloat i) ∧ m.extFP.format f = some (NamedFormat.params n) :=
  ⟨m.extFP.format_only_extFloat f _ (m.extFP.alias_format n f h), m.extFP.alias_format n f h⟩

/-- The layout of the model, as a plain `TypeLayout`. -/
def TypeModel.typeLayout (m : TypeModel) : TypeLayout := m.layout.toTypeLayout

/-- Every complete object type of the model has a known, positive size in its
own layout; the model's layout is a program layout whose size does not vary. -/
def TypeModel.programLayout (m : TypeModel) : ProgramLayout where
  layout := m.typeLayout
  observed := fun _ => m.typeLayout
  does_not_vary := fun _ => rfl

/-- `sizeof` is the same at every time. -/
theorem TypeModel.sizeOf_constant (m : TypeModel) (τ₁ τ₂ : EvalTime) (T : CppType) :
    (m.programLayout.observed τ₁).sizeOf T = (m.programLayout.observed τ₂).sizeOf T :=
  m.programLayout.sizeOf_constant τ₁ τ₂ T

/-- Signed and unsigned corresponding types have the same width
([basic.fundamental]/2), the same object and value representation and the same
alignment, in every model. -/
theorem TypeModel.signed_unsigned_same (m : TypeModel) (t : Fundamental)
    (h : t.isSignedInteger = true) :
    m.impl.width (Fundamental.toUnsigned t) = m.impl.width t ∧
      m.typeLayout.sizeOf (.fundamental (Fundamental.toUnsigned t)) = m.typeLayout.sizeOf (.fundamental t) ∧
      m.typeLayout.alignOf (.fundamental (Fundamental.toUnsigned t)) = m.typeLayout.alignOf (.fundamental t) ∧
      ∀ p, m.typeLayout.isValueBit (.fundamental (Fundamental.toUnsigned t)) p =
        m.typeLayout.isValueBit (.fundamental t) p :=
  ⟨m.impl.width_unsigned t, m.layout.same_size t h, m.layout.same_align t h, m.layout.same_valueBits t h⟩

/-- Every standard signed integer type has at least its minimum width from
Table [basic.fundamental.width] in every model. -/
theorem TypeModel.minimum_widths (m : TypeModel) :
    8 ≤ m.impl.width .signedChar ∧ 16 ≤ m.impl.width .short ∧ 16 ≤ m.impl.width .int ∧
      32 ≤ m.impl.width .long ∧ 64 ≤ m.impl.width .longLong :=
  ⟨m.impl.width_schar, m.impl.width_short, m.impl.width_int, m.impl.width_long, m.impl.width_llong⟩

/-- Pointers to layout-compatible types have the same value representation and
alignment requirements ([basic.compound]/3); the value representation of
pointers is implementation-defined. -/
theorem TypeModel.pointers_layoutCompatible (m : TypeModel) (q₁ q₂ : QualType)
    (h : LayoutCompatible m.layoutCompat q₁ q₂) :
    m.pointerRepr.sameValueRepr (.pointer q₁) (.pointer q₂) ∧
      m.typeLayout.alignOf (.pointer q₁) = m.typeLayout.alignOf (.pointer q₂) :=
  ⟨m.pointerRepr.pointers_layoutCompatible_sameValueRepr q₁ q₂ h,
    m.pointerRepr.pointers_layoutCompatible_sameAlign q₁ q₂ h⟩

/-- The cv-qualified versions of a type have the same representation and
alignment requirements ([basic.type.qualifier]/1): in this model layout is a
function of the unqualified type. -/
def TypeModel.cvGroupLayout (m : TypeModel) : CvGroupLayout m.typeLayout where
  sizeOf := fun q => m.typeLayout.sizeOf q.ty
  alignOf := fun q => m.typeLayout.alignOf q.ty
  isValueBit := fun q => m.typeLayout.isValueBit q.ty
  same_size := fun _ _ _ => rfl
  same_align := fun _ _ _ => rfl
  same_repr := fun _ _ _ _ => rfl

/-- [basic.type.qualifier]/2–3 hold in this model: compound types are not
cv-qualified by their component types, and cv-qualifiers applied to an array
attach to its element type. -/
theorem applyCV_array' (c : CV) (el : QualType) (n : Option Nat) :
    applyCV c (.mk {} (CppType.array el n)) = .mk {} (CppType.array (applyCV c el) n) := rfl

/-- A type `T` that is too large for `size_t` cannot be constructed in a
model whose `size_t` maximum is `sizeTMax`. -/
def TypeModel.sizeLimit (m : TypeModel) (sizeTMax : Nat) (h : 1 ≤ sizeTMax) : SizeLimit m.typeLayout where
  sizeTMax := sizeTMax
  sizeTMax_pos := h

end CppStd.Basic04
