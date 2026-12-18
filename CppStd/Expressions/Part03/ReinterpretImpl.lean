import CppStd.Expressions.Part03.ReinterpretCast

/-!
# [expr.reinterpret.cast] Implementation-defined mappings and round trips

The implementation-defined mapping between pointer and integer values
([expr.reinterpret.cast]/3, /4), the alignment requirement of /6, and the
round-trip guarantees of /6 (object pointers), /7 (function pointers) and
/10 (member pointers).
-/

namespace CppStd.Expressions.Part03

/-- A pointer value ([basic.compound]): a null pointer, the address of a
byte in the address space, or an invalid pointer value. -/
inductive PointerRep where
  /-- The null pointer value. -/
  | null
  /-- A valid address in the implementation's address space. -/
  | addr (a : Nat)
  /-- An invalid pointer value. -/
  | invalid
  deriving Repr, DecidableEq, Inhabited

/-- The implementation-defined mapping between pointers and integers of a
given integral type ([expr.reinterpret.cast]/3, /4). -/
structure PtrIntMap where
  /-- The mapping of pointer values to integer values; /3 requires it to
  distinguish all value representations of the pointer type. -/
  toInt : PointerRep → Int
  /-- The integers that are images of pointer values; /4 selects among the
  pointers mapping to the integer, if any. -/
  ofInt : Int → Option PointerRep
  /-- The round trip `ofInt (toInt p)` recovers `p`: the mapping is
  injective on the value representations. -/
  roundTrip : ∀ p, ofInt (toInt p) = some p
  /-- Every integer that is the image of a pointer is the integer value of
  that pointer (`ofInt` selects among the pointers mapping to `i`). -/
  ofInt_toInt : ∀ i p, ofInt i = some p → toInt p = i

/-- The example implementation: addresses are mapped to their integer value,
null to `0` is excluded by using `-1` for null. -/
def examplePtrIntMap : PtrIntMap where
  toInt
    | .null => -1
    | .addr a => a
    | .invalid => -2
  ofInt
    | -1 => some .null
    | -2 => some .invalid
    | i => if 0 ≤ i then some (.addr i.toNat) else none
  roundTrip := by
    intro p
    cases p with
    | null => rfl
    | addr a => simp
    | invalid => rfl
  ofInt_toInt := by
    intro i p h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.some.injEq] at h; subst h; rfl
    · by_cases hn : 0 ≤ i
      · rw [if_pos hn] at h
        simp only [Option.some.injEq] at h
        subst h
        exact Int.toNat_of_nonneg hn
      · rw [if_neg hn] at h; exact absurd h (by simp)

/-- [expr.reinterpret.cast]/3: a pointer can be converted to an integral type
whose range includes the images of all pointer values. -/
def integralHoldsPointers (m : PtrIntMap) (lo hi : Int) : Prop :=
  ∀ p, lo ≤ m.toInt p ∧ m.toInt p ≤ hi

/-- An integral type that holds all pointer values gives defined behavior
for every pointer operand. -/
theorem integralHoldsPointers_defined (m : PtrIntMap) (lo hi : Int) (h : integralHoldsPointers m lo hi)
    (p : PointerRep) : lo ≤ m.toInt p ∧ m.toInt p ≤ hi := h p

/-- The mapping distinguishes distinct pointer values (/3: "large enough to
distinguish all value representations of its type"). -/
theorem PtrIntMap.injective (m : PtrIntMap) (p q : PointerRep) (h : m.toInt p = m.toInt q) : p = q := by
  have hp := m.roundTrip p
  have hq := m.roundTrip q
  rw [h, hq] at hp
  simp only [Option.some.injEq] at hp
  exact hp.symm

/-- [expr.reinterpret.cast]/4: an integer value is a valid operand if it is
the image of some pointer value; the result is a pointer value mapping to
it. -/
def intToPointer (m : PtrIntMap) (i : Int) : Except BehaviorClass PointerRep :=
  match m.ofInt i with
  | some p => Except.ok p
  | none => Except.error .undefined

/-- An integer produced from a pointer converts back to a pointer with the
same value: the round trip of /4 yields the original pointer. -/
theorem intToPointer_of_toInt (m : PtrIntMap) (p : PointerRep) : intToPointer m (m.toInt p) = Except.ok p := by
  simp only [intToPointer, m.roundTrip p]

/-- Any pointer the integer maps to has the same integer value. -/
theorem intToPointer_toInt (m : PtrIntMap) (i : Int) (p : PointerRep) (h : intToPointer m i = Except.ok p) :
    m.toInt p = i := by
  simp only [intToPointer] at h
  split at h
  · next hp => simp only [Except.ok.injEq] at h; exact m.ofInt_toInt i p (h ▸ hp)
  · exact absurd h (by simp)

/-- An integer that is not the image of any pointer value gives undefined
behavior ([expr.reinterpret.cast]/4). -/
theorem intToPointer_undefined (m : PtrIntMap) (i : Int) (h : m.ofInt i = none) :
    intToPointer m i = Except.error .undefined := by
  simp only [intToPointer, h]

/- `reinterpret_cast<void*>(reinterpret_cast<int*>(p))` in the example:
the address is preserved through the integer representation. -/
#guard result? (intToPointer examplePtrIntMap (examplePtrIntMap.toInt (.addr 42))) == some (.addr 42)
#guard (result? (intToPointer examplePtrIntMap (-5))).isNone

/-! ## Object pointers and alignment ([expr.reinterpret.cast]/6) -/

/-- Alignment requirement of a type, in bytes ([expr.alignof]). -/
def alignOf : CppType → Nat
  | .fundamental .char | .fundamental .signedChar | .fundamental .unsignedChar | .fundamental .bool => 1
  | .fundamental .short | .fundamental .unsignedShort => 2
  | .fundamental .int | .fundamental .unsignedInt | .fundamental .float => 4
  | _ => 8

/-- The alignment requirements of `T2` are no stricter than those of `T1`. -/
def alignNoStricter (T1 T2 : CppType) : Bool := alignOf T2 ≤ alignOf T1

theorem alignNoStricter_refl (T : CppType) : alignNoStricter T T = true := by simp [alignNoStricter]

theorem alignNoStricter_int_char : alignNoStricter (.fundamental .int) (.fundamental .char) = true := by decide

/-- Converting a prvalue `v` of object pointer type to "pointer to `cv T`"
gives `static_cast<cv T*>(static_cast<cv void*>(v))`: the address is
unchanged. -/
def castObjectPtr (p : PointerRep) : PointerRep := p

/-- A null pointer stays the null pointer. -/
theorem castObjectPtr_null : castObjectPtr .null = .null := rfl

/-- [expr.reinterpret.cast]/6 note: converting `T1*` to `T2*` and back yields
the original pointer value, provided `T2`'s alignment requirements are no
stricter than `T1`'s. -/
theorem castObjectPtr_roundTrip (T1 T2 : CppType) (_h : alignNoStricter T1 T2 = true) (p : PointerRep) :
    castObjectPtr (castObjectPtr p) = p := rfl

/-- If the alignment requirements of `T2` are stricter, the conversion may
not preserve the value: the behavior is undefined when the result is
dereferenced ([expr.reinterpret.cast]/6 note, [basic.align]). -/
def misalignedCastUB (T1 T2 : CppType) : BehaviorClass :=
  if alignNoStricter T1 T2 then .defined else .undefined

theorem misalignedCastUB_aligned (T1 T2 : CppType) (h : alignNoStricter T1 T2 = true) :
    misalignedCastUB T1 T2 = .defined := by simp only [misalignedCastUB, h, reduceIte]

theorem misalignedCastUB_misaligned (T1 T2 : CppType) (h : alignNoStricter T1 T2 = false) :
    misalignedCastUB T1 T2 = .undefined := by simp only [misalignedCastUB, h, Bool.false_eq_true, if_false]

/- `char*` → `int*` has stricter alignment: undefined if dereferenced. -/
#guard misalignedCastUB (.fundamental .char) (.fundamental .int) == BehaviorClass.undefined

/-! ## Function pointers and object pointers ([expr.reinterpret.cast]/7) -/

/-- A function pointer value: which function it designates, or null. -/
inductive FnPointerRep where
  | null
  | fn (f : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The implementation-defined conversions between function pointers and
object pointers, when supported in both directions. -/
structure FnObjPtrMap where
  /-- Converts a function pointer value to an object pointer value. -/
  toObjPtr : FnPointerRep → PointerRep
  /-- Converts back. -/
  toFnPtr : PointerRep → FnPointerRep
  /-- /7: converting to the other type and back yields the original value. -/
  roundTrip : ∀ f, toFnPtr (toObjPtr f) = f

/-- The null function pointer converts to a null object pointer and back. -/
def exampleFnObjPtrMap : FnObjPtrMap where
  toObjPtr
    | .null => .null
    | .fn f => .addr (f + 4096)
  toFnPtr
    | .null => .null
    | .addr a => .fn (a - 4096)
    | .invalid => .null
  roundTrip := by
    intro f
    cases f with
    | null => rfl
    | fn f => simp [Nat.add_sub_cancel]

/-- [expr.reinterpret.cast]/7: if the implementation supports conversions in
both directions, converting a prvalue of one type to the other and back
shall yield the original pointer value. -/
theorem FnObjPtrMap_roundTrip (m : FnObjPtrMap) (f : FnPointerRep) : m.toFnPtr (m.toObjPtr f) = f :=
  m.roundTrip f

/-- The conversion to an object pointer is injective: distinct functions
have distinct object pointer representations. -/
theorem FnObjPtrMap.injective (m : FnObjPtrMap) (f g : FnPointerRep) (h : m.toObjPtr f = m.toObjPtr g) : f = g := by
  have hf := m.roundTrip f
  have hg := m.roundTrip g
  rw [h] at hf
  exact hf.symm.trans hg

/-- The behavior of a call through a function pointer of a type not
call-compatible with the definition is undefined ([expr.reinterpret.cast]/5
note). -/
def callThroughIncompatibleUB (compatible : Bool) : BehaviorClass :=
  if compatible then .defined else .undefined

theorem callThroughIncompatibleUB_true {compatible : Bool} (h : compatible = true) :
    callThroughIncompatibleUB compatible = .defined := by simp only [callThroughIncompatibleUB, h, reduceIte]

theorem callThroughIncompatibleUB_false {compatible : Bool} (h : compatible = false) :
    callThroughIncompatibleUB compatible = .undefined := by
  simp only [callThroughIncompatibleUB, h, Bool.false_eq_true, if_false]

/-- The null pointer value is converted to the null pointer value of the
destination type ([expr.reinterpret.cast]/8). -/
def convertNullPtr (p : PointerRep) : PointerRep :=
  if p = .null then .null else p

theorem convertNullPtr_null : convertNullPtr .null = .null := by simp [convertNullPtr]

theorem convertNullPtr_other (p : PointerRep) (h : p ≠ .null) : convertNullPtr p = p := by
  simp only [convertNullPtr, if_neg h]

/-- A null pointer constant of type `std::nullptr_t` cannot be converted to
a pointer type by `reinterpret_cast`: ill-formed, no diagnostic required
([expr.reinterpret.cast]/8 note). -/
def nullptrTToPointer : Except Conformance PointerRep := Except.error .illFormedNDR

end CppStd.Expressions.Part03
