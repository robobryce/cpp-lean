import CppStd.Core
import CppStd.Support.Part02.Exception

/-!
# [propagation] Exception propagation
-/

namespace CppStd.Support.Part02

/-! ## [propagation]/1–8: `exception_ptr` -/

/-- Identity of an exception object ([except.throw]). -/
abbrev ExceptionId := Nat

/-- [propagation]/1, /3–4: the value of an `exception_ptr` is either null or
identifies the exception object it refers to. -/
structure ExceptionPtr where
  /-- The exception referred to, `none` for the null value. -/
  refersTo : Option ExceptionId
  deriving Repr, DecidableEq, Inhabited

/-- [propagation]/4: the default constructor produces the null value. -/
def ExceptionPtr.null : ExceptionPtr := ⟨none⟩

/-- [propagation]/3: two non-null values are equivalent and compare equal if
and only if they refer to the same exception. -/
def ExceptionPtr.eq (p q : ExceptionPtr) : Bool := p.refersTo == q.refersTo

/-- Inequality. -/
def ExceptionPtr.ne (p q : ExceptionPtr) : Bool := !(p.eq q)

/-- [propagation]/2: `exception_ptr` meets the `NullablePointer` requirements
([cpp17.nullablepointer]): equality is an equivalence relation, `p == nullptr`
holds exactly for the null value, and the default constructor gives null. -/
theorem ExceptionPtr.eq_refl (p : ExceptionPtr) : p.eq p = true := by simp [ExceptionPtr.eq]

theorem ExceptionPtr.eq_symm {p q : ExceptionPtr} (h : p.eq q = true) : q.eq p = true := by
  simp [ExceptionPtr.eq] at h ⊢; exact h.symm

theorem ExceptionPtr.eq_trans {p q r : ExceptionPtr} (h₁ : p.eq q = true) (h₂ : q.eq r = true) :
    p.eq r = true := by
  simp [ExceptionPtr.eq] at h₁ h₂ ⊢; rw [h₁, h₂]

/-- Equality to the null value is being null. -/
theorem ExceptionPtr.eq_null_iff (p : ExceptionPtr) : p.eq .null = true ↔ p = .null := by
  cases p with
  | mk r => simp [ExceptionPtr.eq, ExceptionPtr.null]

/-- [propagation]/3: equal non-null values refer to the same exception. -/
theorem ExceptionPtr.eq_iff_same_exception {p q : ExceptionPtr} (_hp : p.refersTo.isSome = true)
    (_hq : q.refersTo.isSome = true) : p.eq q = true ↔ p.refersTo = q.refersTo := by
  simp [ExceptionPtr.eq]

/-- Inequality is the negation of equality. -/
theorem ExceptionPtr.ne_iff (p q : ExceptionPtr) : p.ne q = true ↔ p.eq q = false := by
  simp [ExceptionPtr.ne]

/-- [propagation]/2: `p != nullptr` iff `p` is not null. -/
theorem ExceptionPtr.ne_null_iff (p : ExceptionPtr) : p.ne .null = true ↔ p ≠ .null := by
  cases p with
  | mk r => cases r <;> simp [ExceptionPtr.ne, ExceptionPtr.eq, ExceptionPtr.null]

/-- The memory an `exception_ptr` object occupies. -/
abbrev Location := Nat

/-- An operation involving `exception_ptr` objects. -/
inductive PtrOperation where
  /-- Copying, assigning, comparing or destroying `exception_ptr` objects. -/
  | pointerOp (objects : List Location)
  /-- `rethrow_exception` on `exception_ptr` objects referring to the same
  exception object. -/
  | rethrow (object : Location) (exception : Location)
  /-- `exception_ptr_cast` on `exception_ptr` objects referring to the same
  exception object. -/
  | cast (object : Location) (exception : Location)
  deriving Repr, DecidableEq, Inhabited

/-- [propagation]/7: operations on `exception_ptr` objects access and modify
only the `exception_ptr` objects themselves and not the exceptions they
refer to; `rethrow_exception` and `exception_ptr_cast` on objects referring
to the same exception object shall not introduce a data race. -/
def accessesOnly (accessed : PtrOperation → List Location) : Prop :=
  (∀ objs, accessed (.pointerOp objs) = objs) ∧
  (∀ o e, accessed (.rethrow o e) = [o, e]) ∧ (∀ o e, accessed (.cast o e) = [o, e])

/-- A data race ([intro.multithread]) between two operations requires that
they access the same location, that at least one modifies it, and that
they are not ordered by happens-before; operations on `exception_ptr`
never modify an exception object, so concurrent reads of the referred
exception do not race. -/
def racesWith (hb : Location → Location → Prop) (modified : PtrOperation → List Location)
    (a b : PtrOperation) (accessed : PtrOperation → List Location) : Prop :=
  ∃ l, l ∈ accessed a ∧ l ∈ accessed b ∧ (l ∈ modified a ∨ l ∈ modified b) ∧ ¬ hb l l

/-- [propagation]/7: pointer operations modify only the pointer objects;
`rethrow_exception` and `exception_ptr_cast` modify no exception object. -/
def modifiesOnlyPointers (modified : PtrOperation → List Location) : Prop :=
  (∀ objs, modified (.pointerOp objs) = objs) ∧
    (∀ o e l, l ∈ modified (.rethrow o e) → l = o) ∧ (∀ o e l, l ∈ modified (.cast o e) → l = o)

/-- Two operations that modify no common location do not race. -/
theorem no_race_of_disjoint_modified (hb : Location → Location → Prop)
    (accessed modified : PtrOperation → List Location)
    (_hmod : ∀ op l, l ∈ modified op → l ∈ accessed op)
    (a b : PtrOperation) (h : ∀ l, l ∈ modified a → l ∈ accessed b → False)
    (h' : ∀ l, l ∈ modified b → l ∈ accessed a → False) :
    ¬ racesWith hb modified a b accessed := by
  rintro ⟨l, hal, hbl, hm, _⟩
  rcases hm with hm | hm
  · exact h l hm hbl
  · exact h' l hm hal

/-! ## [propagation]/9: `current_exception` -/

/-- The outcome of copying the currently handled exception object. -/
inductive CopyOutcome where
  /-- The copy succeeded. -/
  | copied (o' : ExceptionObject)
  /-- Allocating memory for the copy failed. -/
  | allocFailed
  /-- Copying threw an exception. -/
  | threw (e : ExceptionObject)
  deriving Repr, DecidableEq

/-- The result of a call to `current_exception`. -/
inductive CurrentExceptionResult where
  /-- No exception is being handled: a null `exception_ptr`. -/
  | null
  /-- Refers to the currently handled exception or a copy of it. -/
  | handledException
  /-- Allocation failed: refers to an instance of `bad_alloc`. -/
  | badAlloc
  /-- The copy threw: refers to the thrown exception. -/
  | thrown (e : ExceptionObject)
  /-- The copy threw and the thrown exception cannot be referred to: refers
  to an instance of `bad_exception`. -/
  | badException
  deriving Repr, DecidableEq, Inhabited

/-- [propagation]/9 (Returns): the results `current_exception` may produce,
given the currently handled exception and how copying it behaves. Whether
two successive calls refer to the same exception object is unspecified. -/
def currentExceptionAllowed (handled : Option ExceptionId) (copy : ExceptionId → CopyOutcome) :
    List CurrentExceptionResult :=
  match handled with
  | none => [.null]
  | some o =>
    match copy o with
    | .copied _ => [.handledException]
    | .allocFailed => [.badAlloc]
    | .threw e => [.thrown e, .badException]

/-- A deterministic reading: the copy refers to the handled exception, and
the "not possible" alternative of referring to `bad_exception` is not
taken. -/
def currentException (handled : Option ExceptionId) (copy : ExceptionId → CopyOutcome) :
    CurrentExceptionResult :=
  match handled with
  | none => .null
  | some o =>
    match copy o with
    | .copied _ => .handledException
    | .allocFailed => .badAlloc
    | .threw e => .thrown e

/-- The deterministic reading is among the allowed results. -/
theorem currentException_mem (handled : Option ExceptionId) (copy : ExceptionId → CopyOutcome) :
    currentException handled copy ∈ currentExceptionAllowed handled copy := by
  cases handled with
  | none => simp [currentException, currentExceptionAllowed]
  | some o =>
    cases hco : copy o with
    | copied o' => simp [currentException, currentExceptionAllowed, hco]
    | allocFailed => simp [currentException, currentExceptionAllowed, hco]
    | threw e => simp [currentException, currentExceptionAllowed, hco]

/- [propagation]/9: no exception being handled gives a null `exception_ptr`;
a failing allocation gives one referring to `bad_alloc`. -/
#guard currentException none (fun _ => .copied .default) == .null
#guard currentException (some 7) (fun _ => .allocFailed) == .badAlloc
#guard currentException (some 7) (fun _ => .threw ⟨"X", ""⟩) == .thrown ⟨"X", ""⟩

/-- The `exception_ptr` produced for each result: the exception it refers
to. `badAlloc` and `badException` refer to instances of the corresponding
class, which a copying implementation creates. -/
def CurrentExceptionResult.refersTo (badAllocId badExceptionId : ExceptionId) :
    CurrentExceptionResult → ExceptionPtr
  | .null => .null
  | .handledException => ⟨some 0⟩
  | .badAlloc => ⟨some badAllocId⟩
  | .thrown _ => ⟨some 0⟩
  | .badException => ⟨some badExceptionId⟩

/-- [propagation]/9: the referenced object remains valid at least as long as
there is an `exception_ptr` object that refers to it. -/
def referentValidWhileReferred (valid : ExceptionId → Prop) (live : ExceptionPtr → Bool) :
    Prop :=
  ∀ p o, p.refersTo = some o → live p = true → valid o

/-! ## [propagation]/10–11: `rethrow_exception` -/

/-- The outcome of `rethrow_exception(p)`. -/
inductive RethrowOutcome where
  /-- `p` was null: the precondition was violated. -/
  | preconditionViolated
  /-- Allocating memory to form the exception object failed. -/
  | throwsBadAlloc
  /-- Threw the exception object (or a copy of it). -/
  | throws (o : ExceptionObject)
  deriving Repr, DecidableEq

/-- [propagation]/11 (Effects): let `u` be the exception object to which
`p` refers, or a copy; if allocating memory to form `u` fails, throws
`bad_alloc`; otherwise if copying throws, throws that exception; otherwise
throws `u`. Whether a copy is made is unspecified. -/
def rethrowException (p : ExceptionPtr) (makeU : ExceptionId → CopyOutcome) : RethrowOutcome :=
  match p.refersTo with
  | none => .preconditionViolated
  | some o =>
    match makeU o with
    | .allocFailed => .throwsBadAlloc
    | .threw e => .throws e
    | .copied o' => .throws o'

/-- [propagation]/10 (Preconditions): `p` is not a null pointer. -/
theorem rethrowException_of_nonnull (p : ExceptionPtr) (makeU : ExceptionId → CopyOutcome)
    (h : p.refersTo.isSome = true) : rethrowException p makeU ≠ .preconditionViolated := by
  cases hpr : p.refersTo with
  | none => rw [hpr] at h; exact absurd h (by simp)
  | some o => simp [rethrowException, hpr]; split <;> rintro ⟨rfl⟩

#guard rethrowException .null (fun _ => .copied .default) == .preconditionViolated
#guard rethrowException ⟨some 3⟩ (fun _ => .allocFailed) == .throwsBadAlloc
#guard rethrowException ⟨some 3⟩ (fun _ => .threw ⟨"E", ""⟩) == .throws ⟨"E", ""⟩
#guard rethrowException ⟨some 3⟩ (fun _ => .copied ⟨"O", ""⟩) == .throws ⟨"O", ""⟩

/-- [propagation]/11: it is unspecified whether a copy is made, and memory
for the copy is allocated in an unspecified way. -/
def rethrowCopy : CppStd.BehaviorClass := .unspecified

/-! ## [propagation]/12: `make_exception_ptr` -/

/-- [propagation]/12 (Effects): creates an `exception_ptr` referring to a
copy of `e`, as if `try { throw e; } catch(...) { return current-exception(); }`:
the result of `current_exception` when `e` is the handled exception. -/
def makeExceptionPtr (e : ExceptionObject) (copy : ExceptionObject → CopyOutcome) :
    CurrentExceptionResult :=
  match copy e with
  | .copied _ => .handledException
  | .allocFailed => .badAlloc
  | .threw e' => .thrown e'

/- With a successful copy the result refers to a copy of `e`; nothing is
thrown out of `make_exception_ptr` (it is `noexcept`). -/
#guard makeExceptionPtr ⟨"E", ""⟩ (fun e => .copied e) == .handledException

/-! ## [propagation]/13–14: `exception_ptr_cast` -/

/-- Whether a handler of type `const E&` would match an exception object
([except.handle]); supplied by the program's class hierarchy. -/
abbrev HandlerMatch := CppType → ExceptionObject → Bool

/-- [propagation]/13 (Mandates): `E` is a cv-unqualified complete object type,
not an array type, not a pointer or pointer-to-member type. Completeness
is owned by [basic.defs.complete]. -/
def exceptionPtrCastMandate (complete : CppType → Prop) (E : QualType) : Prop :=
  E.cv = CV.none ∧ complete E.ty ∧ E.ty.isObjectType ∧ !E.ty.isArray ∧ !E.ty.isPointer ∧
    !E.ty.isMemberPointer

/-- [propagation]/14 (Returns): an `optional<const E&>` containing a reference
to the exception object referred to by `p` if `p` is not null and a handler
of type `const E&` would be a match for that exception object; otherwise
`nullopt`. -/
def exceptionPtrCast (matchHandler : HandlerMatch) (E : CppType) (p : ExceptionPtr)
    (objectOf : ExceptionId → ExceptionObject) : Option ExceptionObject :=
  match p.refersTo with
  | none => none
  | some o => if matchHandler E (objectOf o) then some (objectOf o) else none

#guard exceptionPtrCast (fun _ _ => true) (.fundamental .int) .null (fun _ => .default) == none
#guard exceptionPtrCast (fun _ _ => true) (.fundamental .int) ⟨some 1⟩ (fun _ => ⟨"int", ""⟩) == some ⟨"int", ""⟩
#guard exceptionPtrCast (fun _ _ => false) (.fundamental .int) ⟨some 1⟩ (fun _ => ⟨"int", ""⟩) == none

/-- A null `p` always gives `nullopt`. -/
theorem exceptionPtrCast_null (matchHandler : HandlerMatch) (E : CppType) (objectOf : ExceptionId → ExceptionObject) :
    exceptionPtrCast matchHandler E .null objectOf = none := rfl

/-- A non-null `p` gives the object exactly when the handler matchHandler. -/
theorem exceptionPtrCast_eq_some_iff (matchHandler : HandlerMatch) (E : CppType) (o : ExceptionId)
    (objectOf : ExceptionId → ExceptionObject) :
    exceptionPtrCast matchHandler E ⟨some o⟩ objectOf = some (objectOf o) ↔ matchHandler E (objectOf o) = true := by
  simp [exceptionPtrCast]

/-! ## [propagation]/8 -/

/- [propagation]/8: all member functions of `exception_ptr` are marked
`constexpr`; so are the `exception_ptr` functions of the synopsis. -/
#guard (exceptionSynopsis.filter fun e => e.isConstexpr) ==
  [.current_exception_expos, .current_exception, .rethrow_exception, .make_exception_ptr, .exception_ptr_cast]

end CppStd.Support.Part02
