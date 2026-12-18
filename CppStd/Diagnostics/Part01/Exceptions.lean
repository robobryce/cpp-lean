import CppStd.Diagnostics.Part01.Basic

/-!
# [diagnostics.general], [std.exceptions] Exception classes
-/

namespace CppStd.Diagnostics.Part01

/-! ## [diagnostics.general] -/

/-- Headers of the diagnostics library, Table [tab:diagnostics.summary]. -/
inductive Header where
  | stdexcept | cassert | cerrno | systemError | stacktrace | debugging
  deriving Repr, DecidableEq, Inhabited

/-- Spelling of a header name. -/
def Header.name : Header → String
  | .stdexcept => "<stdexcept>" | .cassert => "<cassert>" | .cerrno => "<cerrno>"
  | .systemError => "<system_error>" | .stacktrace => "<stacktrace>"
  | .debugging => "<debugging>"

/-- A row of a library summary table: subclause label, subclause title and
header. -/
structure SummaryRow where
  subclause : String
  title : String
  header : Header
  deriving Repr, DecidableEq

/-- [diagnostics.general]/2, Table [tab:diagnostics.summary]
"Diagnostics library summary". -/
def summaryTable : List SummaryRow :=
  [ ⟨"std.exceptions", "Exception classes", .stdexcept⟩,
    ⟨"assertions", "Assertions", .cassert⟩,
    ⟨"errno", "Error numbers", .cerrno⟩,
    ⟨"syserr", "System error support", .systemError⟩,
    ⟨"stacktrace", "Stacktrace", .stacktrace⟩,
    ⟨"debugging", "Debugging", .debugging⟩ ]

/-- [diagnostics.general]/2: each subclause of the summary has its own
header and no header is listed twice. -/
theorem summaryTable_headers_nodup : (summaryTable.map (·.header)).Nodup := by decide

/-! ## [std.exceptions.general], [stdexcept.syn] -/

/-- [std.exceptions.general]/1: the two broad categories of the error model
reflected in the `<stdexcept>` classes. -/
inductive ErrorKind where
  /-- /2: due to errors in the internal logic of the program; in theory
  preventable. -/
  | logic
  /-- /3: due to events beyond the scope of the program; not easily
  predicted in advance. -/
  | runtime
  deriving Repr, DecidableEq, Inhabited

/-- [std.exceptions.general]/2–3, [logic.error]/1, [runtime.error]/1: when an
error of the given kind is presumably detectable. -/
inductive Detectability where
  /-- Detectable before the program executes (preventable). -/
  | beforeExecution
  /-- Detectable only when the program executes. -/
  | onlyDuringExecution
  deriving Repr, DecidableEq, Inhabited

/-- [std.exceptions.general]/2–3: logic errors are preventable in theory,
runtime errors cannot easily be predicted in advance. -/
def ErrorKind.detectability : ErrorKind → Detectability
  | .logic => .beforeExecution
  | .runtime => .onlyDuringExecution

/-- [stdexcept.syn]: the classes declared by `<stdexcept>`. -/
inductive StdExcept where
  | logicError | domainError | invalidArgument | lengthError | outOfRange
  | runtimeError | rangeError | overflowError | underflowError
  deriving Repr, DecidableEq, Inhabited

/-- All classes of [stdexcept.syn], in synopsis order. -/
def StdExcept.all : List StdExcept :=
  [.logicError, .domainError, .invalidArgument, .lengthError, .outOfRange,
   .runtimeError, .rangeError, .overflowError, .underflowError]

/-- [stdexcept.syn]: the synopsis declares each class. -/
theorem StdExcept.mem_all (c : StdExcept) : c ∈ StdExcept.all := by cases c <;> decide

/-- C++ name of a `<stdexcept>` class. -/
def StdExcept.name : StdExcept → String
  | .logicError => "logic_error" | .domainError => "domain_error"
  | .invalidArgument => "invalid_argument" | .lengthError => "length_error"
  | .outOfRange => "out_of_range" | .runtimeError => "runtime_error"
  | .rangeError => "range_error" | .overflowError => "overflow_error"
  | .underflowError => "underflow_error"

/-- A class in the hierarchy rooted at `std::exception` ([exception]) that
[std.exceptions.general]/3 says relates the `<stdexcept>` classes "by
inheritance". -/
inductive ExceptionClass where
  /-- `std::exception`, owned by [exception]. -/
  | exception
  | std (c : StdExcept)
  deriving Repr, DecidableEq, Inhabited

/-- The (public, direct) base class given in each class synopsis:
[logic.error], [domain.error], [invalid.argument], [length.error],
[out.of.range], [runtime.error], [range.error], [overflow.error],
[underflow.error]. -/
def StdExcept.base : StdExcept → ExceptionClass
  | .logicError => .exception
  | .domainError | .invalidArgument | .lengthError | .outOfRange => .std .logicError
  | .runtimeError => .exception
  | .rangeError | .overflowError | .underflowError => .std .runtimeError

/-- Direct base of a class in the hierarchy (`none` for `std::exception`). -/
def ExceptionClass.base : ExceptionClass → Option ExceptionClass
  | .exception => none
  | .std c => some c.base

/-- Proper and improper base classes of `c`, most derived first. The
hierarchy has depth at most 2 below `std::exception`. -/
def ExceptionClass.ancestors (c : ExceptionClass) : List ExceptionClass :=
  let step (l : List ExceptionClass) (x : ExceptionClass) :=
    match x.base with | some b => l ++ [b] | none => l
  let l₁ := step [c] c
  let l₂ := step l₁ (l₁.getLast?.getD c)
  if l₂.length = l₁.length then l₂ else step l₂ (l₂.getLast?.getD c)

/-- `d` is `b` or is derived from `b` ([class.derived]); a handler of type
`b` matches an exception of type `d` ([except.handle]). -/
def ExceptionClass.derivesFrom (d b : ExceptionClass) : Bool := d.ancestors.contains b

#guard (ExceptionClass.std .outOfRange).ancestors =
  [.std .outOfRange, .std .logicError, .exception]
#guard (ExceptionClass.std .runtimeError).ancestors = [.std .runtimeError, .exception]

/-- [std.exceptions.general]/3: the exceptions are related by inheritance:
every `<stdexcept>` class derives from `std::exception`. -/
theorem StdExcept.derivesFrom_exception (c : StdExcept) :
    (ExceptionClass.std c).derivesFrom .exception = true := by cases c <;> decide

/-- `derivesFrom` is reflexive. -/
theorem ExceptionClass.derivesFrom_refl (c : ExceptionClass) : c.derivesFrom c = true := by
  cases c with
  | exception => decide
  | std c => cases c <;> decide

/-- `derivesFrom` contains the direct-base relation. -/
theorem StdExcept.derivesFrom_base (c : StdExcept) :
    (ExceptionClass.std c).derivesFrom c.base = true := by cases c <;> decide

/-- `derivesFrom` is transitive on the `<stdexcept>` hierarchy. -/
theorem ExceptionClass.derivesFrom_trans (a b c : ExceptionClass) :
    a.derivesFrom b = true → b.derivesFrom c = true → a.derivesFrom c = true := by
  cases a with
  | exception =>
    cases b with
    | exception => cases c with
      | exception => decide
      | std c => cases c <;> decide
    | std b => cases b <;> (intro h; exact absurd h (by decide))
  | std a =>
    cases b with
    | exception => cases c with
      | exception => cases a <;> decide
      | std c => cases a <;> cases c <;> decide
    | std b => cases c with
      | exception => cases a <;> cases b <;> decide
      | std c => cases a <;> cases b <;> cases c <;> decide

/-- `derivesFrom` is antisymmetric: there are no inheritance cycles. -/
theorem ExceptionClass.derivesFrom_antisymm (a b : ExceptionClass) :
    a.derivesFrom b = true → b.derivesFrom a = true → a = b := by
  cases a with
  | exception => cases b with
    | exception => intros; rfl
    | std b => cases b <;> decide
  | std a => cases b with
    | exception => cases a <;> decide
    | std b => cases a <;> cases b <;> decide

/-- [std.exceptions.general]/1: the category of error each class reports:
`logic_error` and the classes derived from it report logic errors,
`runtime_error` and the classes derived from it report runtime errors. -/
def StdExcept.kind : StdExcept → ErrorKind
  | .logicError | .domainError | .invalidArgument | .lengthError | .outOfRange => .logic
  | .runtimeError | .rangeError | .overflowError | .underflowError => .runtime

/-- [std.exceptions.general]/1: the division into the two categories is the
division of the hierarchy below `logic_error` and below `runtime_error`. -/
theorem StdExcept.kind_eq_logic_iff (c : StdExcept) :
    c.kind = .logic ↔ (ExceptionClass.std c).derivesFrom (.std .logicError) = true := by
  cases c <;> decide

/-- [std.exceptions.general]/1: see `StdExcept.kind_eq_logic_iff`. -/
theorem StdExcept.kind_eq_runtime_iff (c : StdExcept) :
    c.kind = .runtime ↔ (ExceptionClass.std c).derivesFrom (.std .runtimeError) = true := by
  cases c <;> decide

/-- [std.exceptions.general]/1: no class reports both categories: no class
derives from both `logic_error` and `runtime_error`. -/
theorem StdExcept.not_logic_and_runtime (c : StdExcept) :
    ¬ ((ExceptionClass.std c).derivesFrom (.std .logicError) = true ∧
       (ExceptionClass.std c).derivesFrom (.std .runtimeError) = true) := by
  cases c <;> decide

/-- [logic.error]/1, [runtime.error]/1: `logic_error` objects report errors
presumably detectable before the program executes; `runtime_error` objects
report errors presumably detectable only when the program executes. Derived
classes inherit the classification. -/
def StdExcept.detectability (c : StdExcept) : Detectability := c.kind.detectability

/-- [logic.error]/1. -/
theorem logicError_detectability :
    StdExcept.logicError.detectability = .beforeExecution := rfl

/-- [runtime.error]/1. -/
theorem runtimeError_detectability :
    StdExcept.runtimeError.detectability = .onlyDuringExecution := rfl

/-- [length.error]/1: the condition `length_error` reports: an attempt to
produce an object whose length exceeds its maximum allowable size. -/
def LengthErrorCondition (requestedLength maxSize : Nat) : Prop := maxSize < requestedLength

instance (r m : Nat) : Decidable (LengthErrorCondition r m) :=
  inferInstanceAs (Decidable (m < r))

/-- [out.of.range]/1: the condition `out_of_range` reports: an argument
value not in its expected range `[lo, hi)`. -/
def OutOfRangeCondition (lo hi arg : Int) : Prop := ¬ (lo ≤ arg ∧ arg < hi)

instance (lo hi arg : Int) : Decidable (OutOfRangeCondition lo hi arg) :=
  inferInstanceAs (Decidable (¬ _))

/-! ## Constructors

All nine classes have the same two constructors with the same
postconditions; they are specified together, indexed by the class. -/

/-- The abstract state of an object of a `<stdexcept>` class `c`: the NTBS
returned by `what()` ([exception]/`what`). -/
structure ExceptionObject (c : StdExcept) where
  /-- The characters of the NTBS `what()`. -/
  what : CppString
  deriving Repr, DecidableEq

/-- Postcondition of `constexpr explicit C(const string& what_arg)`:
`strcmp(what(), what_arg.c_str()) == 0`. [logic.error]/2, [domain.error]/2,
[invalid.argument]/2, [length.error]/2, [out.of.range]/2, [runtime.error]/2,
[range.error]/2, [overflow.error]/2, [underflow.error]/2. -/
def EnsuresFromString {c : StdExcept} (whatArg : CppString) (obj : ExceptionObject c) : Prop :=
  strcmp obj.what (cStr whatArg) = 0

/-- Postcondition of `constexpr explicit C(const char* what_arg)`:
`strcmp(what(), what_arg) == 0`, where `whatArg` holds the characters of the
NTBS `what_arg` points to. [logic.error]/3, [domain.error]/3,
[invalid.argument]/3, [length.error]/3, [out.of.range]/3, [runtime.error]/3,
[range.error]/3, [overflow.error]/3, [underflow.error]/3. -/
def EnsuresFromCStr {c : StdExcept} (whatArg : CppString) (obj : ExceptionObject c) : Prop :=
  strcmp obj.what whatArg = 0

instance {c : StdExcept} (a : CppString) (o : ExceptionObject c) :
    Decidable (EnsuresFromString a o) := inferInstanceAs (Decidable (_ = _))
instance {c : StdExcept} (a : CppString) (o : ExceptionObject c) :
    Decidable (EnsuresFromCStr a o) := inferInstanceAs (Decidable (_ = _))

/-- An implementation of the constructors of the `<stdexcept>` classes: the
two constructors of each class synopsis together with their
postconditions. -/
structure StdExceptImpl where
  /-- `C(const string& what_arg)`. -/
  fromString : (c : StdExcept) → CppString → ExceptionObject c
  /-- `C(const char* what_arg)`; the argument holds the characters of the
  NTBS. -/
  fromCStr : (c : StdExcept) → CppString → ExceptionObject c
  /-- Paragraph 2 of each class subclause. -/
  fromString_ensures : ∀ c s, EnsuresFromString s (fromString c s)
  /-- Paragraph 3 of each class subclause. -/
  fromCStr_ensures : ∀ c s, IsNtbs s → EnsuresFromCStr s (fromCStr c s)

/-- The constructor from `const string&`: `what()` is the argument up to its
first null character. -/
def ExceptionObject.ofString (c : StdExcept) (whatArg : CppString) : ExceptionObject c :=
  ⟨cStr whatArg⟩

/-- The constructor from `const char*`. -/
def ExceptionObject.ofCStr (c : StdExcept) (whatArg : CppString) : ExceptionObject c :=
  ⟨whatArg⟩

/-- The postconditions are satisfiable: the reference implementation. -/
def StdExceptImpl.reference : StdExceptImpl where
  fromString := ExceptionObject.ofString
  fromCStr := ExceptionObject.ofCStr
  fromString_ensures := fun _ _ => (strcmp_eq_zero_iff _ _).mpr rfl
  fromCStr_ensures := fun _ _ _ => (strcmp_eq_zero_iff _ _).mpr rfl

/-- The postcondition of the `const string&` constructor determines `what()`
uniquely. -/
theorem EnsuresFromString.what_eq {c : StdExcept} {s : CppString} {o : ExceptionObject c}
    (h : EnsuresFromString s o) : o.what = cStr s := (strcmp_eq_zero_iff _ _).mp h

/-- The postcondition of the `const char*` constructor determines `what()`
uniquely. -/
theorem EnsuresFromCStr.what_eq {c : StdExcept} {s : CppString} {o : ExceptionObject c}
    (h : EnsuresFromCStr s o) : o.what = s := (strcmp_eq_zero_iff _ _).mp h

/-- Every conforming implementation agrees with the reference one. -/
theorem StdExceptImpl.fromString_eq (I : StdExceptImpl) (c : StdExcept) (s : CppString) :
    I.fromString c s = .ofString c s := by
  have h := (I.fromString_ensures c s).what_eq
  cases h' : I.fromString c s with
  | mk w => rw [h'] at h; simp at h; simp [ExceptionObject.ofString, h]

/-- Every conforming implementation agrees with the reference one. -/
theorem StdExceptImpl.fromCStr_eq (I : StdExceptImpl) (c : StdExcept) (s : CppString)
    (hs : IsNtbs s) : I.fromCStr c s = .ofCStr c s := by
  have h := (I.fromCStr_ensures c s hs).what_eq
  cases h' : I.fromCStr c s with
  | mk w => rw [h'] at h; simp at h; simp [ExceptionObject.ofCStr, h]

/-- Both constructors agree when the `string` holds no null character:
`C(string(p))` and `C(p)` have the same `what()`. -/
theorem StdExceptImpl.fromString_eq_fromCStr (I : StdExceptImpl) (c : StdExcept)
    (s : CppString) (hs : IsNtbs s) : I.fromString c s = I.fromCStr c s := by
  rw [I.fromString_eq, I.fromCStr_eq _ _ hs, ExceptionObject.ofString, cStr_of_isNtbs hs]
  rfl

/-- `what()` of a `<stdexcept>` object is an NTBS. -/
theorem StdExceptImpl.what_isNtbs (I : StdExceptImpl) (c : StdExcept) (s : CppString) :
    IsNtbs (I.fromString c s).what := by
  rw [I.fromString_eq]; exact cStr_isNtbs s

example : EnsuresFromCStr (lit "bad index")
    (ExceptionObject.ofCStr .outOfRange (lit "bad index")) := by decide
example : (ExceptionObject.ofString .logicError ['a', '\x00', 'b']).what = ['a'] := by decide

end CppStd.Diagnostics.Part01
