/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: [basic.indet] Indeterminate and erroneous values.
-/

import CppStd.Core
import CppStd.Basic.Part03.Memory
import CppStd.Basic.Part03.Behavior

/-!
# Indeterminate and erroneous values ([basic.indet])
-/

namespace CppStd.Basic.Part03

/-! ## [basic.indet]/1 Initial values of bytes -/

/-- The per-byte initial state of storage when it is obtained. -/
inductive ByteValue where
  /-- An indeterminate value. -/
  | indeterminate
  /-- An erroneous value, determined by the implementation independently of
  the state of the program. -/
  | erroneous (impl : Nat)
  /-- A determined value. -/
  | determined (v : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Whether a byte value is indeterminate. -/
def ByteValue.isIndeterminate : ByteValue → Bool
  | .indeterminate => true
  | _ => false

/-- Whether a byte value is erroneous. -/
def ByteValue.isErroneous : ByteValue → Bool
  | .erroneous _ => true
  | _ => false

/-- Why storage was obtained ([basic.indet]/1). -/
inductive StorageObtainedFor where
  /-- An object with dynamic storage duration. -/
  | dynamic
  /-- An object associated with a variable or function parameter whose first
  declaration is marked with `[[indeterminate]]`. -/
  | indeterminateAttr
  /-- An object with automatic storage duration (not marked). -/
  | automatic
  /-- An object with static or thread storage duration (zero-initialized). -/
  | staticOrThread
  deriving Repr, DecidableEq, Inhabited

/-- When storage for an object is obtained, the bytes comprising the storage
have an initial value ([basic.indet]/1): indeterminate for dynamic storage
duration or `[[indeterminate]]`-marked entities, erroneous otherwise (each
determined by the implementation independently of the state of the program). -/
def initialByteValue (reason : StorageObtainedFor) (impl : Nat) : ByteValue :=
  match reason with
  | .dynamic | .indeterminateAttr => .indeterminate
  | .automatic => .erroneous impl
  | .staticOrThread => .determined 0

theorem initialByteValue_dynamic (impl : Nat) :
    initialByteValue .dynamic impl = .indeterminate := rfl

theorem initialByteValue_indeterminateAttr (impl : Nat) :
    initialByteValue .indeterminateAttr impl = .indeterminate := rfl

theorem initialByteValue_automatic (impl : Nat) :
    (initialByteValue .automatic impl).isErroneous = true := rfl

theorem initialByteValue_automatic_independent (impl : Nat) :
    ∃ e, initialByteValue .automatic impl = .erroneous e := ⟨impl, rfl⟩

/-- Objects with static or thread storage duration are zero-initialized
([basic.start.static]). -/
theorem initialByteValue_staticOrThread (impl : Nat) :
    initialByteValue .staticOrThread impl = .determined 0 := rfl

/-- If no initialization is performed for an object (including subobjects),
such a byte retains its initial value until that value is replaced
([basic.indet]/1): with no write performed, the bytes equal their initial
values. -/
def RetainsInitialValue (initial bytes : List ByteValue) (writes : Nat) : Prop :=
  writes = 0 → bytes = initial

theorem retainsInitialValue_of_noWrite {initial bytes : List ByteValue}
    (h : RetainsInitialValue initial bytes 0) : bytes = initial := h rfl

/-- The value category of an object according to its value representation
([basic.indet]/1): if any bit in the value representation has an indeterminate
value, the object has an indeterminate value; otherwise, if any bit has an
erroneous value, the object has an erroneous value. -/
inductive ObjectValue where
  /-- Some bit of the value representation is indeterminate. -/
  | indeterminate (bit : Nat)
  /-- Some bit of the value representation is erroneous. -/
  | erroneous (bit : Nat) (impl : Nat)
  /-- All bits of the value representation are determined. -/
  | determined
  deriving Repr, DecidableEq, Inhabited

/-- The value of an object from the per-byte state of its storage
([basic.indet]/1): if any byte has an indeterminate value the object has an
indeterminate value; otherwise, if any byte has an erroneous value the object
has an erroneous value; otherwise it is determined. -/
def objectValue (bits : List ByteValue) : ObjectValue :=
  if bits.any ByteValue.isIndeterminate then
    .indeterminate (bits.findIdx ByteValue.isIndeterminate)
  else if bits.any ByteValue.isErroneous then
    .erroneous (bits.findIdx ByteValue.isErroneous) 0
  else .determined

/-- The value of an object is determined iff no byte is indeterminate or
erroneous. -/
theorem objectValue_determined_iff (bits : List ByteValue) :
    objectValue bits = .determined ↔ ∀ b ∈ bits, b.isIndeterminate = false ∧ b.isErroneous = false := by
  simp only [objectValue]
  constructor
  · intro h b hb
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2
        have h1' := List.any_eq_false.mp (Bool.eq_false_iff.mpr h1)
        have h2' := List.any_eq_false.mp (Bool.eq_false_iff.mpr h2)
        exact ⟨Bool.eq_false_iff.mpr (h1' _ hb), Bool.eq_false_iff.mpr (h2' _ hb)⟩
  · intro h
    split
    · rename_i hany
      obtain ⟨b, hb, hb'⟩ := List.any_eq_true.mp hany
      have := (h b hb).1
      rw [hb'] at this
      exact Bool.noConfusion this
    · split
      · rename_i hany
        obtain ⟨b, hb, hb'⟩ := List.any_eq_true.mp hany
        have := (h b hb).2
        rw [hb'] at this
        exact Bool.noConfusion this
      · rfl

theorem objectValue_indeterminate_of_indeterminate {bits : List ByteValue} {b : ByteValue}
    (hb : b ∈ bits) (h : b.isIndeterminate = true) :
    ∃ i, objectValue bits = .indeterminate i := by
  simp only [objectValue]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨b, hb, h⟩)]
  exact ⟨_, rfl⟩

theorem objectValue_erroneous_of_erroneous {bits : List ByteValue} {b : ByteValue}
    (hb : b ∈ bits) (h : b.isErroneous = true)
    (hnone : ¬ bits.any ByteValue.isIndeterminate) :
    ∃ i e, objectValue bits = .erroneous i e := by
  simp only [objectValue, hnone]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨b, hb, h⟩)]
  exact ⟨_, _, rfl⟩

/-! ## [basic.indet]/2 Evaluation producing indeterminate or erroneous values -/

/-- The kinds of evaluation that may produce an indeterminate or erroneous
value of unsigned ordinary character type or `std::byte` type, to which the
exceptions of [basic.indet]/2 apply. -/
inductive ExceptionContext where
  /-- The second or third operand of a conditional expression. -/
  | conditionalOperand
  /-- The right operand of a comma expression. -/
  | commaRightOperand
  /-- The operand of a cast or conversion to unsigned ordinary character
  type or `std::byte`. -/
  | castToByte
  /-- A discarded-value expression. -/
  | discardedValue
  /-- The right operand of a simple assignment whose left operand is an
  lvalue of unsigned ordinary character type or `std::byte`. -/
  | assignmentRight
  /-- The initialization expression when initializing an object of unsigned
  ordinary character type or `std::byte`. -/
  | initialization
  deriving Repr, DecidableEq, Inhabited

/-- Whether the type is one to which the exceptions apply: unsigned ordinary
character type or `std::byte`. -/
def IsUnsignedOrdinaryChar (t : CppType) : Bool :=
  match t with
  | .fundamental .unsignedChar | .fundamental .char8T => true
  | _ => false

/-- `std::byte`, identified by its entity id. -/
def isStdByte (byteId : EntityId) (t : CppType) : Bool :=
  match t with
  | .class_ id => id == byteId
  | _ => false

/-- The value produced by a built-in operator whose operand, evaluated and not
discarded, produces an erroneous value is erroneous. -/
def propagatesErroneous (operandErroneous : Bool) (evaluated : Bool) (discarded : Bool) : Bool :=
  operandErroneous && evaluated && !discarded

/-- Behavior of an evaluation producing an indeterminate or erroneous value
([basic.indet]/2): undefined for an indeterminate value; erroneous with that
value as the result for an erroneous value; except in the listed cases for
unsigned ordinary character type and `std::byte`, where the result is
indeterminate or that erroneous value respectively. -/
inductive EvalOutcome where
  /-- Undefined behavior. -/
  | undefined
  /-- Erroneous behavior; the result is that erroneous value. -/
  | erroneousBehavior (v : Nat)
  /-- No erroneous behavior; the value is indeterminate. -/
  | indeterminateValue
  /-- No erroneous behavior; the value is that erroneous value. -/
  | erroneousValue (v : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The outcome of an evaluation. -/
def evalOutcome (value : ObjectValue) (exception : Bool) : Option EvalOutcome :=
  match value with
  | .determined => none
  | .indeterminate _ => some (if exception then .indeterminateValue else .undefined)
  | .erroneous _ e => some (if exception then .erroneousValue e else .erroneousBehavior e)

theorem evalOutcome_determined (exception : Bool) :
    evalOutcome .determined exception = none := rfl

theorem evalOutcome_indeterminate_default (bit : Nat) :
    evalOutcome (.indeterminate bit) false = some .undefined := rfl

theorem evalOutcome_erroneous_default (bit e : Nat) :
    evalOutcome (.erroneous bit e) false = some (.erroneousBehavior e) := rfl

theorem evalOutcome_indeterminate_exception (bit : Nat) :
    evalOutcome (.indeterminate bit) true = some .indeterminateValue := rfl

theorem evalOutcome_erroneous_exception (bit e : Nat) :
    evalOutcome (.erroneous bit e) true = some (.erroneousValue e) := rfl

/-- The exception contexts apply only to values of unsigned ordinary character
type or `std::byte`. -/
def exceptionApplies (_ctx : ExceptionContext) (t : CppType) (byteId : EntityId) : Bool :=
  IsUnsignedOrdinaryChar t || isStdByte byteId t

/-- The example of [basic.indet]/2: `int e = d` where `d` has an indeterminate
value is undefined behavior; the conversion to `int` is not one of the
exception contexts. -/
theorem example_int_e_is_ub : evalOutcome (.indeterminate 0) false = some .undefined := rfl

/-- In the example, `unsigned char d = *c` is well-defined because the
initialization of an `unsigned char` is an exception context. -/
theorem example_d_is_ok : evalOutcome (.indeterminate 0) true = some .indeterminateValue := rfl

/-- `assert(c == d)` holds: both integral promotions have erroneous behavior
and produce the same erroneous value. -/
theorem example_erroneous_equal (e : Nat) :
    evalOutcome (.erroneous 0 e) false = some (.erroneousBehavior e) := rfl

/-- `std::memcpy(&d2, &d1, sizeof(int))` has no erroneous behavior but `d2` has
an erroneous value ([basic.indet]/2 example): copying bytes does not evaluate
them, so no evaluation produces the erroneous value; the destination simply
receives the source bytes and hence the same value class. -/
def memcpyNoErroneousBehavior (dst src : List ByteValue) : Prop := dst = src

/-- The destination receives the source bytes, hence the same value class. -/
theorem memcpy_preserves_value {dst src : List ByteValue} (h : memcpyNoErroneousBehavior dst src) :
    objectValue dst = objectValue src := by rw [h]

/-- Converting an indeterminate or erroneous value of unsigned ordinary
character type or `std::byte` produces an indeterminate or erroneous value,
respectively; in the latter case the result is the value of the converted
operand. -/
def convertByteLike : ObjectValue → ObjectValue
  | .indeterminate b => .indeterminate b
  | .erroneous b e => .erroneous b e
  | .determined => .determined

theorem convertByteLike_indeterminate (b : Nat) :
    convertByteLike (.indeterminate b) = .indeterminate b := rfl

theorem convertByteLike_erroneous_keeps_value (b e : Nat) :
    convertByteLike (.erroneous b e) = .erroneous b e := rfl

/-- Lvalue-to-rvalue conversion has undefined behavior if the erroneous value
of an object is not valid for its type ([conv.lval]). -/
def LvalueToRvalueUB (v : Nat) (validForType : Nat → Bool) : Prop :=
  ¬ validForType v = true

theorem lvalueToRvalueUB (v : Nat) (validForType : Nat → Bool) (h : LvalueToRvalueUB v validForType) :
    ubIf (LvalueToRvalueUB v validForType) = .undefined := behaviorIf_of_cond _ h

end CppStd.Basic.Part03
