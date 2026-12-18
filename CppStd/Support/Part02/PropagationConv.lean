import CppStd.Support.Part02.Propagation

/-!
# [propagation]/5 and [propagation]/6: implicit conversions of `exception_ptr`,
and the reference-counted representation
-/

namespace CppStd.Support.Part02

/-! ## [propagation]/5: no implicit conversion to arithmetic, enumeration or pointer types -/

/-- The types to which `exception_ptr` shall not be implicitly convertible
([propagation]/5): arithmetic types ([basic.fundamental]/14), enumeration
types ([basic.enum]) and pointer types ([basic.compound]). -/
def conversionForbidden (T : CppType) : Bool := T.isArithmetic || T.isEnum || T.isPointer

/-- [propagation]/5, classification of the forbidden target types: integral
and floating-point types, enumeration types and pointer types are forbidden;
class types, references, arrays, functions, pointers to members, `void` and
`std::nullptr_t` are not (they are not arithmetic, enumeration or pointer
types). -/
theorem conversionForbidden_iff (T : CppType) :
    conversionForbidden T = true ↔
      T.isIntegral ∨ T.isFloatingPoint ∨ T.isEnum ∨ T.isPointer := by
  cases T with
  | fundamental f =>
    simp [conversionForbidden, CppType.isArithmetic, CppType.isIntegral, CppType.isFloatingPoint,
      CppType.isEnum, CppType.isPointer, Fundamental.isArithmetic]
  | pointer _ | enum _ | reference _ _ | array _ _ | function _ _ _ _ _ _ | class_ _ =>
    simp [conversionForbidden, CppType.isArithmetic, CppType.isIntegral, CppType.isFloatingPoint,
      CppType.isEnum, CppType.isPointer]
  | memberPointer _ _ =>
    simp [conversionForbidden, CppType.isArithmetic, CppType.isIntegral, CppType.isFloatingPoint,
      CppType.isEnum, CppType.isPointer]

/-- Class types are never forbidden targets. -/
theorem conversionForbidden_of_isClass {T : CppType} (h : T.isClass = true) :
    conversionForbidden T = false := by
  cases T with
  | class_ _ => rfl
  | _ => simp [CppType.isClass] at h

#guard conversionForbidden (CppType.fundamental .int) = true
#guard conversionForbidden (CppType.fundamental .bool) = true
#guard conversionForbidden (CppType.fundamental .double) = true
#guard conversionForbidden (CppType.enum ⟨1⟩) = true
#guard conversionForbidden (CppType.pointer (CppType.fundamental .int)) = true
#guard conversionForbidden (CppType.fundamental .nullptrT) = false
#guard conversionForbidden (CppType.fundamental .void) = false
#guard conversionForbidden (CppType.memberPointer ⟨1⟩ (CppType.fundamental .int)) = false

/-- Standard conversion sequences ([conv]) applicable to an expression of
class type `C`: the identity (lvalue transformation, qualification
conversion) and the derived-to-base class conversion ([class.derived]) to a
base class subobject of `C`. No other standard conversion applies to a class
type: promotions and arithmetic conversions need an arithmetic operand,
array-to-pointer an array, function-to-pointer a function. -/
def classStandardConversion (baseOf : CppType → CppType → Prop) (C T : CppType) : Prop :=
  T = C ∨ baseOf C T

/-- No standard conversion of a class type has a forbidden target: the type
is preserved or replaced by a base class type, which is a class type. -/
theorem classStandardConversion_not_forbidden {baseOf : CppType → CppType → Prop}
    (hbase : ∀ C T, baseOf C T → T.isClass = true) {C T : CppType} (hC : C.isClass = true)
    (h : classStandardConversion baseOf C T) : conversionForbidden T = false := by
  rcases h with rfl | hb
  · exact conversionForbidden_of_isClass hC
  · exact conversionForbidden_of_isClass (hbase C T hb)

/-- Copy-initialization ([dcl.init.general]): `copyInitWellFormed T S` holds
when the declaration `T t = e;` is well-formed for an expression `e` of
type `S`. By [conv]/2 this is exactly implicit convertibility of `S` to
`T`, so the requirement of [propagation]/5 is stated on this relation. -/
abbrev ImplicitConversion := CppType → CppType → Prop

/-- [propagation]/5: `exception_ptr` (the type `ep`) shall not be implicitly
convertible to any arithmetic, enumeration, or pointer type. -/
def noImplicitForbiddenConversion (implicit : ImplicitConversion) (ep : CppType) : Prop :=
  ∀ T, conversionForbidden T = true → ¬ implicit ep T

/-- The integral and floating-point types are exactly the arithmetic types. -/
theorem isArithmetic_iff_integral_or_floating (T : CppType) :
    T.isArithmetic = true ↔ T.isIntegral = true ∨ T.isFloatingPoint = true := by
  cases T with
  | fundamental f =>
    simp [CppType.isArithmetic, CppType.isIntegral, CppType.isFloatingPoint, Fundamental.isArithmetic]
  | pointer _ | enum _ | reference _ _ | array _ _ | function _ _ _ _ _ _ | class_ _ =>
    simp [CppType.isArithmetic, CppType.isIntegral, CppType.isFloatingPoint]
  | memberPointer _ _ =>
    simp [CppType.isArithmetic, CppType.isIntegral, CppType.isFloatingPoint]

/-- The requirement in terms of the draft's three categories. -/
theorem noImplicitForbiddenConversion_iff (implicit : ImplicitConversion) (ep : CppType) :
    noImplicitForbiddenConversion implicit ep ↔
      (∀ T, T.isArithmetic = true → ¬ implicit ep T) ∧
      (∀ T, T.isEnum = true → ¬ implicit ep T) ∧
      (∀ T, T.isPointer = true → ¬ implicit ep T) := by
  constructor
  · intro h
    refine ⟨fun T hT => h T ?_, fun T hT => h T ?_, fun T hT => h T ?_⟩
    · rw [conversionForbidden_iff T]
      rw [isArithmetic_iff_integral_or_floating T] at hT
      rcases hT with hi | hi
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
    · rw [conversionForbidden_iff T]; exact Or.inr (Or.inr (Or.inl hT))
    · rw [conversionForbidden_iff T]; exact Or.inr (Or.inr (Or.inr hT))
  · rintro ⟨h₁, h₂, h₃⟩ T hT
    rcases (conversionForbidden_iff T).1 hT with h | h | h | h
    · exact h₁ T ((isArithmetic_iff_integral_or_floating T).2 (Or.inl h))
    · exact h₁ T ((isArithmetic_iff_integral_or_floating T).2 (Or.inr h))
    · exact h₂ T h
    · exact h₃ T h

/-- [propagation]/5 restated with the arithmetic types as the integral and
floating-point types: no implicit conversion to any integral,
floating-point, enumeration or pointer type. -/
theorem noImplicitForbiddenConversion_iff' (implicit : ImplicitConversion) (ep : CppType) :
    noImplicitForbiddenConversion implicit ep ↔
      ∀ T, (T.isIntegral ∨ T.isFloatingPoint ∨ T.isEnum ∨ T.isPointer) → ¬ implicit ep T := by
  constructor
  · intro h T hT
    refine h T ?_
    rw [conversionForbidden_iff T]
    rcases hT with hi | hi | hi | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  · intro h T hT
    rw [conversionForbidden_iff T] at hT
    rcases hT with hi | hi | hi | hi
    · exact h T (Or.inl hi)
    · exact h T (Or.inr (Or.inl hi))
    · exact h T (Or.inr (Or.inr (Or.inl hi)))
    · exact h T (Or.inr (Or.inr (Or.inr hi)))

/-- The unspecified `exception_ptr` as a class type, the representation
the reference-counted note ([propagation]/6) and the `NullablePointer`
requirements ([propagation]/2) are natural for. -/
def exceptionPtrTypeImplementation (id : EntityId) : CppType := .class_ id

/-- A type system's implicit conversions from a class type `C`: the standard
conversions of a class type and its conversion functions. -/
def classImplicitConversion (baseOf : CppType → CppType → Prop) (convFn : CppType → Prop)
    (C T : CppType) : Prop :=
  classStandardConversion baseOf C T ∨ convFn T

/-- [propagation]/5 holds for a class-type `exception_ptr` whose conversion
functions (if any) do not target arithmetic, enumeration or pointer types;
its standard conversions never do. -/
theorem noImplicitForbiddenConversion_of_class {baseOf : CppType → CppType → Prop}
    {convFn : CppType → Prop} (id : EntityId)
    (hbase : ∀ C T, baseOf C T → T.isClass = true)
    (hfn : ∀ T, conversionForbidden T = true → ¬ convFn T) :
    noImplicitForbiddenConversion (classImplicitConversion baseOf convFn)
      (exceptionPtrTypeImplementation id) := by
  intro T hT h
  rcases h with h | h
  · rw [classStandardConversion_not_forbidden hbase
      (by simp [exceptionPtrTypeImplementation, CppType.isClass]) h] at hT
    exact absurd hT (by simp)
  · exact hfn T hT h

/-- The common representation (`class exception_ptr;` with no base and no
conversion functions, only the operations of [propagation]) conforms. -/
example : noImplicitForbiddenConversion (classImplicitConversion (fun _ _ => False) (fun _ => False))
    (exceptionPtrTypeImplementation ⟨0⟩) :=
  noImplicitForbiddenConversion_of_class (baseOf := fun _ _ => False) (convFn := fun _ => False)
    ⟨0⟩ (fun _ _ h => h.elim) (fun _ _ h => h.elim)

/-- [conv]/3: contextual conversion to `bool` of `E` is well-formed iff
`bool t(E);` is well-formed, which also considers explicit conversion
functions; so a conforming `exception_ptr` may have an `explicit operator
bool`. But [propagation]/5 together with copy-initialization ([dcl.init]):
a *non-explicit* conversion function of `C` to `T` makes `T t = e;`
well-formed ([over.match.class]), hence an implicit conversion to `T`. -/
theorem no_nonexplicit_conversion_to_arithmetic {implicit : ImplicitConversion}
    {nonExplicitConvFn : CppType → CppType → Prop} {ep : CppType}
    (hdcl : ∀ C T, nonExplicitConvFn C T → implicit C T)
    (h : noImplicitForbiddenConversion implicit ep) {T : CppType} (hT : conversionForbidden T = true) :
    ¬ nonExplicitConvFn ep T := fun hconv => h T hT (hdcl ep T hconv)

/-- Hence any conversion function of `exception_ptr` to `bool` is explicit:
`bool b = p;` is ill-formed even where `if (p)` is well-formed. -/
theorem conversion_to_bool_is_explicit {implicit : ImplicitConversion}
    {nonExplicitConvFn : CppType → CppType → Prop} {ep : CppType}
    (hdcl : ∀ C T, nonExplicitConvFn C T → implicit C T)
    (h : noImplicitForbiddenConversion implicit ep) : ¬ nonExplicitConvFn ep (CppType.fundamental Fundamental.bool) :=
  no_nonexplicit_conversion_to_arithmetic hdcl h (by decide)

/-! ## [propagation]/6 (note): a reference-counted representation -/

/-- [propagation]/6 (note): an implementation can use a reference-counted
smart pointer as `exception_ptr`. Model: each pointer object holds the
identity of the exception it refers to (or null); a control block associated
with each exception counts the `exception_ptr` objects referring to it. -/
structure RefCountedStore where
  /-- Number of `exception_ptr` objects referring to each exception. -/
  count : ExceptionId → Nat
  deriving Inhabited

/-- Location of the control block of an exception, given by the
implementation; control blocks are distinct from exception objects. -/
abbrev ControlBlockOf := ExceptionId → Location

/-- The exception objects, as locations. -/
def exceptionLocation (e : ExceptionId) : Location := e

/-- Incrementing the count: the effect of copying an `exception_ptr`. -/
def RefCountedStore.inc (s : RefCountedStore) (e : ExceptionId) : RefCountedStore :=
  { s with count := fun x => if x = e then s.count e + 1 else s.count x }

/-- Decrementing the count: the effect of destroying an `exception_ptr`. -/
def RefCountedStore.dec (s : RefCountedStore) (e : ExceptionId) : RefCountedStore :=
  { s with count := fun x => if x = e then s.count e - 1 else s.count x }

theorem RefCountedStore.inc_count (s : RefCountedStore) (e : ExceptionId) :
    (s.inc e).count e = s.count e + 1 := by simp [RefCountedStore.inc]

theorem RefCountedStore.dec_count (s : RefCountedStore) (e : ExceptionId) :
    (s.dec e).count e = s.count e - 1 := by simp [RefCountedStore.dec]

/-- Copying and destroying leave other exceptions' counts unchanged. -/
theorem RefCountedStore.inc_other (s : RefCountedStore) (e x : ExceptionId) (h : x ≠ e) :
    (s.inc e).count x = s.count x := by simp [RefCountedStore.inc, h]

theorem RefCountedStore.dec_other (s : RefCountedStore) (e x : ExceptionId) (h : x ≠ e) :
    (s.dec e).count x = s.count x := by simp [RefCountedStore.dec, h]

/-- Copying then destroying a pointer restores the count: the number of
pointers referring to the exception is the invariant of the store. -/
theorem RefCountedStore.dec_inc (s : RefCountedStore) (e : ExceptionId) :
    (s.inc e).dec e = s := by
  have h : ∀ x, ((s.inc e).dec e).count x = s.count x := by
    intro x
    by_cases h : x = e
    · subst h; rw [dec_count, inc_count]; simp
    · rw [dec_other _ _ _ h, inc_other _ _ _ h]
  cases s with
  | mk c => exact congrArg RefCountedStore.mk (funext h)

/-- The representation of the `exception_ptr` objects themselves: the
exception referred to, or `none` for the null value ([propagation]/4). -/
structure RefCountedPtr where
  /-- The exception referred to. -/
  exception : Option ExceptionId
  deriving Repr, DecidableEq, Inhabited

/-- Copying a pointer creates a second pointer to the same exception and
increments the count. -/
def RefCountedPtr.copy (s : RefCountedStore) (p : RefCountedPtr) :
    RefCountedStore × RefCountedPtr × RefCountedPtr :=
  match p.exception with
  | none => (s, p, p)
  | some e => (s.inc e, p, p)

/-- Destroying a pointer decrements the count of its exception. -/
def RefCountedPtr.destroy (s : RefCountedStore) (p : RefCountedPtr) : RefCountedStore :=
  match p.exception with
  | none => s
  | some e => s.dec e

/-- The count of a non-null pointer's exception is positive after the copy
that created the pair, so the referred object stays valid while referred
([propagation]/9]). -/
theorem RefCountedPtr.copy_count_positive (s : RefCountedStore) (e : ExceptionId) :
    ((s.inc e).count e) = s.count e + 1 := RefCountedStore.inc_count s e

/-- Copying the null pointer leaves the store unchanged. -/
theorem RefCountedPtr.copy_null (s : RefCountedStore) :
    (RefCountedPtr.copy s ⟨none⟩).1 = s := rfl

/-- Destroying the null pointer leaves the store unchanged. -/
theorem RefCountedPtr.destroy_null (s : RefCountedStore) : destroy s ⟨none⟩ = s := rfl

/-- [propagation]/3 in the reference-counted model: two pointers compare
equal exactly when they refer to the same exception, irrespective of the
counts. -/
def RefCountedPtr.eq (p q : RefCountedPtr) : Bool := p.exception == q.exception

/-- The model's equality is the `ExceptionPtr` equality of [propagation]/3. -/
theorem RefCountedPtr.eq_as_ExceptionPtr (p q : RefCountedPtr) :
    (⟨p.exception⟩ : ExceptionPtr).eq ⟨q.exception⟩ = p.eq q := rfl

/-- Equality is an equivalence relation in the model. -/
theorem RefCountedPtr.eq_refl (p : RefCountedPtr) : p.eq p = true := by simp [RefCountedPtr.eq]

theorem RefCountedPtr.eq_symm {p q : RefCountedPtr} (h : p.eq q = true) : q.eq p = true := by
  simp [RefCountedPtr.eq] at h ⊢; exact h.symm

theorem RefCountedPtr.eq_trans {p q r : RefCountedPtr} (h₁ : p.eq q = true) (h₂ : q.eq r = true) :
    p.eq r = true := by
  simp [RefCountedPtr.eq] at h₁ h₂ ⊢; rw [h₁, h₂]

/-- Non-null pointers that compare equal refer to the same exception. -/
theorem RefCountedPtr.eq_iff_same_exception {p q : RefCountedPtr} (_hp : p.exception.isSome = true)
    (_hq : q.exception.isSome = true) : p.eq q = true ↔ p.exception = q.exception := by
  simp [RefCountedPtr.eq]

/-- Copying a non-null pointer yields a pointer referring to the same
exception. -/
theorem RefCountedPtr.copy_same_exception (s : RefCountedStore) (e : ExceptionId) :
    (copy s ⟨some e⟩).2.2 = ⟨some e⟩ ∧ (copy s ⟨some e⟩).2.2.eq ⟨some e⟩ = true := by
  refine ⟨rfl, ?_⟩; simp [RefCountedPtr.eq, RefCountedPtr.copy]

/-- Accesses of the reference-counted implementation, per operation: a
pointer operation accesses its pointer objects (including the control blocks
that are part of their representation); `rethrow_exception` and
`exception_ptr_cast` on a pointer object `o` access `o` and the exception
object `e` they refer to, as in `accessesOnly`. -/
def rcAccessed (_cb : ControlBlockOf) : PtrOperation → List Location
  | .pointerOp objs => objs
  | .rethrow o e => [o, e]
  | .cast o e => [o, e]

/-- Modifications of the reference-counted implementation: a pointer operation
(copy, assignment, destruction) modifies the pointer objects, including the
control block that is part of their representation and holds the count;
`rethrow_exception` and `exception_ptr_cast` modify nothing ([propagation]/7]). -/
def rcModified (_cb : ControlBlockOf) : PtrOperation → List Location
  | .pointerOp objs => objs
  | .rethrow _ _ => []
  | .cast _ _ => []

/-- [propagation]/6 (note) and [propagation]/7 (note): control blocks are
located apart from the exception objects they count references to, so a
change to a control block is never a change to an exception object. -/
def controlBlocksApart (cb : ControlBlockOf) : Prop := ∀ e x, cb e ≠ exceptionLocation x

/-- Copying or destroying the pointer object at `p` referring to `x`: the
operation on the objects `[p, cb x]` (the pointer and its control block). -/
def rcCountChange (cb : ControlBlockOf) (p : Location) (x : ExceptionId) : PtrOperation :=
  .pointerOp [p, cb x]

/-- The count change modifies exactly the pointer object and its control
block. -/
theorem rcModified_count_change (cb : ControlBlockOf) (p : Location) (x : ExceptionId) :
    rcModified cb (rcCountChange cb p x) = [p, cb x] := rfl

/-- Everything modified is accessed. -/
theorem rcModified_subset_rcAccessed (cb : ControlBlockOf) (op : PtrOperation) :
    ∀ l, l ∈ rcModified cb op → l ∈ rcAccessed cb op := by
  cases op with
  | pointerOp objs => intro l h; exact h
  | rethrow o e => intro l h; simp [rcModified] at h
  | cast o e => intro l h; simp [rcModified] at h

/-- `rethrow_exception` and `exception_ptr_cast` modify nothing in this
implementation, so they never race with anything through modifications. -/
theorem rcModified_rethrow_cast (cb : ControlBlockOf) (o : Location) (e : ExceptionId) :
    rcModified cb (.rethrow o e) = [] ∧ rcModified cb (.cast o e) = [] := ⟨rfl, rfl⟩

/-- [propagation]/6 (note) and [propagation]/7 (note): a change in the number of
`exception_ptr` objects referring to `x` modifies the pointer object and its
control block only; since the control block is not the exception object
(apartness) and the reading pointer object is a different object, the count
change does not introduce a data race with an operation that accesses the
exception object `x` through another pointer object `q`. -/
theorem no_race_count_change_with_read (cb : ControlBlockOf) (hb : Location → Location → Prop)
    (hapart : controlBlocksApart cb) (p q : Location) (x : ExceptionId)
    (hq : q ≠ p ∧ q ≠ cb x) (hp : p ≠ exceptionLocation x) :
    ¬ racesWith hb (rcModified cb) (rcCountChange cb p x) (.cast q x) (rcAccessed cb) := by
  apply no_race_of_disjoint_modified hb (rcAccessed cb) (rcModified cb) (rcModified_subset_rcAccessed cb)
  · intro l hl hacc
    simp only [rcModified_count_change, List.mem_cons] at hl
    rcases hl with hl | hl | hl
    · subst hl; rcases List.mem_cons.mp hacc with h | h
      · exact hq.1 h.symm
      · exact hp (List.mem_singleton.mp h)
    · subst hl; rcases List.mem_cons.mp hacc with h | h
      · exact hq.2 h.symm
      · exact hapart x x (List.mem_singleton.mp h)
    · simp at hl
  · intro l hl hacc; simp [rcModified] at hl

/-- The control-block placement is itself an implementation choice; a
function with a range disjoint from the exception locations (e.g.
`cb e = 2 * e + 1` against exceptions at even locations) satisfies the
condition, so it is not vacuous. -/
theorem controlBlocksApart_example (cb : ControlBlockOf)
    (heven : ∀ e, exceptionLocation e = 2 * e) (hcb : ∀ e, cb e = 2 * e + 1) :
    controlBlocksApart cb := by
  intro e x h
  rw [heven, hcb] at h
  have h' : (2 * e + 1 : Nat) = 2 * x := h
  omega

/-- A control block that is the exception object itself (`cb e = e`) does
not satisfy the condition: the model distinguishes the two placements. -/
theorem not_controlBlocksApart_self : ¬ controlBlocksApart (fun e => e) := by
  intro h
  exact h 0 0 rfl

end CppStd.Support.Part02
