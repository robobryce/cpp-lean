import CppStd.Classes.Part02.Model

/-!
# [class.bit] Bit-fields
-/

namespace CppStd.Classes.Part02

/-- [class.bit]/1: a `member-declarator` of the form
`opt identifier opt attribute-specifier-seq : constant-expression opt brace-or-equal-initializer`. -/
structure BitField where
  /-- The optional `identifier`. -/
  name : Option String := none
  /-- The optional `attribute-specifier-seq`; it appertains to the entity
  being declared. -/
  attributes : List String := []
  /-- The value of the `constant-expression`: the width of the bit-field. It
  is an integral constant expression with a non-negative value. -/
  width : Nat := 0
  /-- The optional `brace-or-equal-initializer`. -/
  hasInitializer : Bool := false
  /-- Type of the bit-field. -/
  ty : QualType := .unqual (.fundamental .int)
  /-- Declared `static`. -/
  isStatic : Bool := false
  deriving Inhabited

/-- A bit-field that omits the `identifier` is an unnamed bit-field
([class.bit]/2). -/
def BitField.isUnnamed (b : BitField) : Bool := b.name.isNone

/-- A named bit-field is a member; an unnamed one is not. -/
def BitField.isMember (b : BitField) : Bool := !b.isUnnamed

/-- The bit-field semantic property is not part of the type of the class
member: the member's type is `ty`. -/
def BitField.memberType (b : BitField) : QualType := b.ty

/-- [class.bit]/1: a bit-field shall have integral or (possibly cv-qualified)
enumeration type. -/
def BitField.hasValidType (b : BitField) : Bool := b.ty.ty.isIntegral || b.ty.ty.isEnum

/-- [class.bit]/1: a bit-field shall not be a static member, shall have
integral or enumeration type, and its width shall be a non-negative integral
constant expression (encoded by `width : Nat`). -/
def BitField.wellFormed (b : BitField) : Prop :=
  ¬b.isStatic ∧ b.hasValidType

instance instDecidableBitfield1 (b : BitField) : Decidable b.wellFormed := by
  unfold BitField.wellFormed; infer_instance

/-- A `static int : 3;` is ill-formed. -/
example : ¬({ isStatic := true } : BitField).wellFormed := by decide

/-- A bit-field of pointer type is ill-formed. -/
example : ¬({ ty := .unqual (.pointer (.unqual (.fundamental .void))) } : BitField).wellFormed := by decide

/-- An `int : 3` or an enumeration bit-field is well-formed. -/
example : ({ width := 3 } : BitField).wellFormed := by decide
example : ({ width := 1, ty := .unqual (.enum ⟨7⟩) } : BitField).wellFormed := by decide

/-- Width of a type: the width of an integral type, or of the underlying type
of an enumeration type ([dcl.enum]/4). -/
def typeWidth (I : Implementation) (enumUnderlying : ClassId → Fundamental) : QualType → Option Nat
  | .mk _ (.fundamental f) => some (I.width f)
  | .mk _ (.enum e) => some (I.width (enumUnderlying e))
  | _ => none

/-- Signedness of a bit-field's type: that of the integral type, or of the
underlying type of an enumeration type. -/
def typeIsSigned (I : Implementation) (enumUnderlying : ClassId → Fundamental) : QualType → Bool
  | .mk _ (.fundamental f) => I.isSigned f
  | .mk _ (.enum e) => I.isSigned (enumUnderlying e)
  | _ => false

/-- [class.bit]/1: if the width of a bit-field is larger than the width of the
bit-field's type (or, for an enumeration type, of its underlying type), the
extra bits are padding bits ([term.padding.bits]). -/
def BitField.paddingBits (I : Implementation) (enumUnderlying : ClassId → Fundamental) (b : BitField) : Nat :=
  b.width - (typeWidth I enumUnderlying b.ty).getD 0

/-- Assignment order of bit-fields within an allocation unit. -/
inductive BitOrder where
  /-- Bits are assigned right-to-left. -/
  | rightToLeft
  /-- Bits are assigned left-to-right. -/
  | leftToRight
  deriving Repr, DecidableEq, Inhabited
/-- [class.bit]/1: allocation of bit-fields within a class object and the
alignment of bit-fields are implementation-defined; bit-fields are packed
into some addressable allocation unit. -/
structure BitFieldLayout where
  /-- Size in bits of the addressable allocation unit into which bit-fields
  are packed; at least one bit. -/
  allocationUnitBits : Nat
  allocationUnit_nonzero : 1 ≤ allocationUnitBits
  /-- Whether bit-fields may straddle allocation units. -/
  straddles : Bool
  /-- Order in which bits are assigned within a unit. -/
  order : BitOrder
  /-- Alignment in bits of a bit-field of a given type. -/
  alignment : QualType → Nat

/-- The behaviour class of the allocation of bit-fields. -/
def BitFieldLayout.behaviorClass : BehaviorClass := .implementationDefined

/-! ## [class.bit]/2 Unnamed bit-fields -/

/-- [class.bit]/2: an unnamed bit-field is not a member and cannot be
initialized; it shall not be declared with a cv-qualified type; and only an
unnamed bit-field may have a width of zero. -/
def BitField.unnamedRules (b : BitField) : Prop :=
  (b.isUnnamed → ¬b.hasInitializer ∧ b.ty.cv = CV.none) ∧ (b.width = 0 → b.isUnnamed)

instance instBitfield1 (b : BitField) : Decidable b.unnamedRules := by
  unfold BitField.unnamedRules; infer_instance

/-- [class.bit]/2: a well-formed bit-field declaration. -/
def BitField.declarationWellFormed (b : BitField) : Prop := b.wellFormed ∧ b.unnamedRules

instance instDecidableBitfield2 (b : BitField) : Decidable b.declarationWellFormed := by
  unfold BitField.declarationWellFormed; infer_instance

/-- `int : 0;` specifies alignment of the next bit-field at an allocation
unit boundary. -/
example : ({ width := 0 } : BitField).declarationWellFormed := by decide

/-- `int i : 0;` is ill-formed: only unnamed bit-fields may have width zero. -/
example : ¬({ width := 0, name := some "i" } : BitField).declarationWellFormed := by decide

/-- `const int : 3;` is ill-formed: an unnamed bit-field shall not have a
cv-qualified type. -/
example : ¬({ width := 3, ty := .mk CV.c (.fundamental .int) } : BitField).declarationWellFormed := by decide

/-- An unnamed bit-field cannot be initialized. -/
example : ¬({ width := 3, hasInitializer := true } : BitField).declarationWellFormed := by decide

/-- [class.bit]/2: an unnamed bit-field with a width of zero specifies
alignment of the next bit-field at an allocation unit boundary. -/
def alignsNextToUnit (L : BitFieldLayout) (offset : Nat) : Nat :=
  if offset % L.allocationUnitBits = 0 then offset else offset + (L.allocationUnitBits - offset % L.allocationUnitBits)

/-- The result is a multiple of the allocation unit size. -/
theorem alignsNextToUnit_mod (L : BitFieldLayout) (offset : Nat) :
    alignsNextToUnit L offset % L.allocationUnitBits = 0 := by
  unfold alignsNextToUnit
  split
  · rename_i h; exact h
  · rename_i h
    have hdiv := Nat.div_add_mod offset L.allocationUnitBits
    have hlt : offset % L.allocationUnitBits < L.allocationUnitBits :=
      Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one L.allocationUnit_nonzero)
    have heq : offset + (L.allocationUnitBits - offset % L.allocationUnitBits) =
        L.allocationUnitBits * (offset / L.allocationUnitBits) + L.allocationUnitBits := by omega
    rw [heq, ← Nat.mul_succ]
    exact Nat.mul_mod_right _ _

/-- Already at a unit boundary, the next bit-field stays there. -/
theorem alignsNextToUnit_of_multiple (L : BitFieldLayout) (n : Nat) :
    alignsNextToUnit L (n * L.allocationUnitBits) = n * L.allocationUnitBits := by
  unfold alignsNextToUnit
  rw [Nat.mul_mod_left]
  rfl

/-! ## [class.bit]/3 No pointers or references to bit-fields -/

/-- The kind of an lvalue operand of the unary `&` operator. -/
inductive OperandKind where
  /-- An lvalue designating a bit-field. -/
  | bitfield
  /-- An lvalue designating an object that is not a bit-field. -/
  | object
  /-- A prvalue, or no operand of that form. -/
  | other
  deriving Repr, DecidableEq

/-- [class.bit]/3: the address-of operator shall not be applied to a
bit-field, so there are no pointers to bit-fields. -/
def AddressOf.wellFormed (k : OperandKind) : Prop := k != .bitfield

instance instDecidableBitfield3 (k : OperandKind) : Decidable (AddressOf.wellFormed k) := by
  unfold AddressOf.wellFormed; infer_instance

/-- The address of `a.b` where `b` is a bit-field cannot be taken. -/
example : ¬AddressOf.wellFormed .bitfield := by decide
example : AddressOf.wellFormed .object := by decide

/-- Consequently, the type of the result is never pointer to a bit-field. -/
def AddressOf.resultType (ok : Bool) (pointee : QualType) : Option QualType :=
  if ok then some (.unqual (.pointer pointee)) else none

example : (AddressOf.resultType false (.unqual (.fundamental .int))).isNone := by decide

/-- [class.bit]/3: a non-const reference shall not bind to a bit-field
([dcl.init.ref]); a `const T&` binds to a temporary initialized to hold the
value of the bit-field, not to the bit-field itself. -/
def Reference.bindsDirectly (_refIsConst : Bool) (toBitField : Bool) : Bool :=
  !toBitField

/-- Whether the reference can be initialized from the operand at all. -/
def Reference.canBind (refIsConst : Bool) (toBitField : Bool) : Bool :=
  !toBitField || refIsConst

/-- A non-const reference cannot bind to a bit-field. -/
example : !Reference.canBind false true := by decide

/-- A const reference can be initialized from a bit-field, ... -/
example : Reference.canBind true true := by decide

/-- ... but is not bound to the bit-field directly. -/
example : !Reference.bindsDirectly true true := by decide
example : Reference.bindsDirectly true false := by decide

/-- [class.bit]/3: well-formedness of binding a reference of cv-qualification
`refCV` to an operand. -/
def Reference.wellFormed (refCV : CV) (toBitField : Bool) : Prop :=
  refCV.const ∨ ¬toBitField

instance instDecidableBitfield4 (refCV : CV) (b : Bool) : Decidable (Reference.wellFormed refCV b) := by
  unfold Reference.wellFormed; infer_instance

/-! ## [class.bit]/4 Storing into bit-fields -/

/-- A hypothetical signed or unsigned integer type of width `n` ([class.bit]/4). -/
def hypotheticalRepresentable (signed : Bool) (n : Nat) (v : Int) : Prop :=
  if signed then -(2 ^ (n - 1) : Int) ≤ v ∧ v < 2 ^ (n - 1) else 0 ≤ v ∧ v < 2 ^ n

instance instBitfield2 (signed : Bool) (n : Nat) (v : Int) : Decidable (hypotheticalRepresentable signed n v) := by
  unfold hypotheticalRepresentable; split <;> infer_instance

/-- The value stored in an unsigned bit-field of width `n`: the low `n` bits. -/
def storeUnsigned (n : Nat) (v : Int) : Int := v % 2 ^ n

/-- The value stored in a signed bit-field of width `n` (two's complement). -/
def storeSigned (n : Nat) (v : Int) : Int := ((v + 2 ^ (n - 1)) % 2 ^ n) - 2 ^ (n - 1)

/-- [class.bit]/4: the value of a bit-field of width `n` and the given
signedness after storing `v`. -/
def store (signed : Bool) (n : Nat) (v : Int) : Int :=
  if signed then storeSigned n v else storeUnsigned n v

theorem two_pow_succ (n : Nat) (hn : 1 ≤ n) : (2 ^ n : Int) = 2 * 2 ^ (n - 1) := by
  have hk : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [hk]
  have hp : (2 : Nat) ^ (n - 1 + 1) = 2 * 2 ^ (n - 1) := by
    rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm]
  exact_mod_cast hp

/-- [class.bit]/4: if a value of integral type (other than `bool`) is stored
into a bit-field of width `n` and the value would be representable in a
hypothetical signed or unsigned integer type with width `n` and the same
signedness as the bit-field's type, the original value and the value of the
bit-field compare equal. -/
theorem store_eq_of_representable (signed : Bool) (n : Nat) (hn : 1 ≤ n) (v : Int)
    (h : hypotheticalRepresentable signed n v) : store signed n v = v := by
  unfold store
  split
  · rename_i hs
    have hpow := two_pow_succ n hn
    have h1 : (0 : Int) ≤ v + 2 ^ (n - 1) := by
      simp only [hypotheticalRepresentable, hs, ite_true] at h
      omega
    have h2 : v + 2 ^ (n - 1) < 2 ^ n := by
      simp only [hypotheticalRepresentable, hs, ite_true] at h
      omega
    unfold storeSigned
    rw [Int.emod_eq_of_lt h1 h2]
    omega
  · rename_i hs
    simp only [hypotheticalRepresentable, hs, Bool.false_eq_true, ite_false] at h
    unfold storeUnsigned
    exact Int.emod_eq_of_lt h.1 h.2

/-- A non-representable value is truncated: storing `2^n` into an unsigned
bit-field of width `n` yields zero. -/
example : store false 4 16 = 0 := by decide

/-- And storing `-1` into a signed bit-field of width 4 yields `-1`. -/
example : store true 4 (-1) = -1 := by decide

/-- Storing `-9` into a signed bit-field of width 4 yields `7` (two's complement wrap). -/
example : store true 4 (-9) = 7 := by decide

/-- Storing `8` into an unsigned bit-field of width 3 yields `0`. -/
example : store false 3 8 = 0 := by decide

/-- [class.bit]/4: if `true` or `false` is stored into a bit-field of type
`bool` of any size (including a one-bit bit-field), the original `bool`
value and the value of the bit-field compare equal. -/
def storeBool (n : Nat) (v : Int) : Bool := v % 2 ^ n != 0

theorem storeBool_true (n : Nat) (hn : 1 ≤ n) : storeBool n 1 = true := by
  have hq : (1 : Int) ≤ 2 ^ (n - 1) := by
    have h2 : (1 : Int) ≤ ((2 ^ (n - 1) : Nat) : Int) := by exact_mod_cast Nat.one_le_two_pow (n := n - 1)
    have h3 : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := rfl
    rw [h3] at h2
    exact h2
  have hlt : (1 : Int) < 2 ^ n := by rw [two_pow_succ n hn]; omega
  show (1 % 2 ^ n != 0) = true
  rw [Int.emod_eq_of_lt (by decide) hlt]
  decide

theorem storeBool_false (n : Nat) : storeBool n 0 = false := by
  show ((0 : Int) % 2 ^ n != 0) = false
  rw [Int.zero_emod]
  rfl

/-- [class.bit]/4: if a value of an enumeration type is stored into a
bit-field of the same type and the width is large enough to hold all the
values of that enumeration type, the original value and the value of the
bit-field compare equal. -/
def widthHoldsAllValues (signed : Bool) (n : Nat) (values : List Int) : Prop :=
  ∀ v ∈ values, hypotheticalRepresentable signed n v

/-- Decision procedure for `widthHoldsAllValues`. -/
def widthHoldsAllValuesB (signed : Bool) (n : Nat) (values : List Int) : Bool :=
  values.all (fun v => decide (hypotheticalRepresentable signed n v))

theorem widthHoldsAllValues_iff (signed : Bool) (n : Nat) (values : List Int) :
    widthHoldsAllValuesB signed n values = true ↔ widthHoldsAllValues signed n values := by
  simp only [widthHoldsAllValuesB, widthHoldsAllValues, List.all_eq_true, decide_eq_true_eq]

instance instBitfield3 (signed : Bool) (n : Nat) (values : List Int) : Decidable (widthHoldsAllValues signed n values) :=
  decidable_of_iff _ (widthHoldsAllValues_iff signed n values)

/-- The round trip preserves every value of the enumeration. -/
theorem store_enum_of_widthHoldsAll (signed : Bool) (n : Nat) (hn : 1 ≤ n) (values : List Int)
    (h : widthHoldsAllValues signed n values) (v : Int) (hv : v ∈ values) : store signed n v = v :=
  store_eq_of_representable signed n hn v (h v hv)

/-! ### Example of [class.bit]/4 -/

/-- `enum BOOL { FALSE=0, TRUE=1 };` -/
def BOOLValues : List Int := [0, 1]

/-- One bit suffices for the values of `BOOL` in an unsigned bit-field. -/
example : widthHoldsAllValues false 1 BOOLValues := by decide

/-- It does not in a signed one-bit bit-field. -/
example : ¬widthHoldsAllValues true 1 BOOLValues := by decide

/-- `struct A { BOOL b:1; }; a.b = TRUE; a.b == TRUE` yields `true`
(with the underlying type of `BOOL` unsigned). -/
example : store false 1 1 = 1 := by decide
example : storeBool 1 1 = true := by decide

/-- The original value and the value of the bit-field compare equal for every
value of `BOOL`. -/
example : ∀ v ∈ BOOLValues, store false 1 v = v := by decide

end CppStd.Classes.Part02
