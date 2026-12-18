import CppStd.Core

/-!
# [support.srcloc] Source location
-/

namespace CppStd.Support.Part02

/-! ## [source.location.syn] Header `<source_location>` synopsis -/

/-- `std::uint_least32_t` ([cstdint.syn]): an unsigned integer type of at
least 32 bits; modelled as the natural numbers. -/
abbrev UIntLeast32 := Nat

/-- The members of `std::source_location` as listed in [source.location.syn]
and [support.srcloc.class.general]/1. -/
inductive SlMember where
  /-- `static consteval source_location current() noexcept;` -/
  | current
  /-- `constexpr source_location() noexcept;` -/
  | defaultCtor
  /-- `constexpr source_location(const source_location&) noexcept = default;` -/
  | copyCtor
  /-- `constexpr source_location& operator=(const source_location&) noexcept = default;` -/
  | assign
  /-- `constexpr uint_least32_t line() const noexcept;` -/
  | line
  /-- `constexpr uint_least32_t column() const noexcept;` -/
  | column
  /-- `constexpr const char* file_name() const noexcept;` -/
  | fileName
  /-- `constexpr const char* function_name() const noexcept;` -/
  | functionName
  deriving Repr, DecidableEq, Inhabited

/-- Whether the member is declared `static`. -/
def SlMember.isStatic : SlMember → Bool
  | .current => true
  | _ => false

/-- Whether the member is declared `consteval`. -/
def SlMember.isConsteval : SlMember → Bool
  | .current => true
  | _ => false

/-- Whether the member is declared `constexpr`. -/
def SlMember.isConstexpr : SlMember → Bool
  | .current => false
  | _ => true

/-- Whether the member is declared `noexcept`. -/
def SlMember.isNoexcept : SlMember → Bool := fun _ => true

/-- Whether the member is a non-static member function with a trailing
`const`. -/
def SlMember.isConstObserver : SlMember → Bool
  | .line | .column | .fileName | .functionName => true
  | _ => false

/-- [source.location.syn]: the header defines the class
`std::source_location` (all freestanding); these are its members. -/
def sourceLocationSynopsis : List SlMember :=
  [.current, .defaultCtor, .copyCtor, .assign, .line, .column, .fileName, .functionName]

#guard sourceLocationSynopsis.length == 8
#guard (sourceLocationSynopsis.filter SlMember.isStatic) == [.current]
#guard (sourceLocationSynopsis.filter SlMember.isConsteval) == [.current]
#guard sourceLocationSynopsis.all SlMember.isNoexcept
#guard (sourceLocationSynopsis.filter SlMember.isConstObserver).length == 4
#guard (sourceLocationSynopsis.filter (fun m => !m.isConstexpr)) == [.current]

/-! ## [support.srcloc.class.general] General -/

/-- A null-terminated byte string ([defns.ntbs]) that does not contain the
terminator: modelled as a string without NUL characters. -/
def isNTBS (s : String) : Bool := !(s.toList.any (· == Char.ofNat 0))

/-- The NTBSs, as a subtype of `String`. -/
def NTBS := { s : String // isNTBS s = true }
  deriving Repr, DecidableEq

instance : Inhabited NTBS := ⟨⟨"", by decide⟩⟩

/-- The empty NTBS. -/
def NTBS.empty : NTBS := ⟨"", by decide⟩

/-- An NTBS contains no NUL character. -/
theorem NTBS.not_mem (s : NTBS) : ¬ (s.val.toList.any (· == Char.ofNat 0)) = true := by
  have h := s.property
  unfold isNTBS at h
  simp only [Bool.not_eq_true'] at h
  intro ha; rw [h] at ha; cases ha

/-- [support.srcloc.class.general]/1: the abstract state of a
`source_location` object: the four exposition-only members. -/
structure SourceLocation where
  /-- `line_`. -/
  line_ : UIntLeast32
  /-- `column_`. -/
  column_ : UIntLeast32
  /-- `file_name_`: always refers to an NTBS. -/
  file_name_ : String
  /-- `function_name_`: always refers to an NTBS. -/
  function_name_ : String
  deriving Repr, DecidableEq, Inhabited

/-- [support.srcloc.class.general]/2: the data members `file_name_` and
`function_name_` always each refer to an NTBS. -/
def SourceLocation.valid (s : SourceLocation) : Prop :=
  isNTBS s.file_name_ = true ∧ isNTBS s.function_name_ = true

/-- [support.srcloc.class.general]/1: the copy constructor. -/
def SourceLocation.copy (s : SourceLocation) : SourceLocation := s

/-- [support.srcloc.class.general]/1: the copy assignment operator. -/
def SourceLocation.assign (_lhs : SourceLocation) (rhs : SourceLocation) : SourceLocation := rhs

/-- [support.srcloc.class.general]/1: `source_location` models
`semiregular` ([concepts.object]): it is default constructible
([support.srcloc.cons]/2), copy and move constructible and assignable by
the identity functions above, and equality is `BEq`-decidable. -/
instance : BEq SourceLocation := ⟨fun a b => decide (a = b)⟩

theorem SourceLocation.beq_iff (a b : SourceLocation) : (a == b) = true ↔ a = b := by
  simp [BEq.beq]

/-- [support.srcloc.class.general]/1: `is_nothrow_swappable_v<source_location>` is
`true`: swapping two objects exchanges them and swapping twice restores
them. -/
def SourceLocation.swap (a b : SourceLocation) : SourceLocation × SourceLocation := (b, a)

theorem SourceLocation.swap_swap (a b : SourceLocation) : (a.swap b).1.swap (a.swap b).2 = (a, b) := rfl

/-- [support.srcloc.class.general]/1 note: it is unspecified whether the
copy/move constructors and the copy/move assignment operators are trivial. -/
def sourceLocationSpecialMembersTrivial : CppStd.BehaviorClass := .unspecified

/-- `strcmp` ([cstring.syn]) in the form the postconditions use: 0 exactly
when the strings are equal. -/
def strcmpZero (a b : String) : Prop := a = b

/-- [support.srcloc.class.general]/3: the copy/move constructors and the
copy/move assignment operators satisfy the postconditions: for `lhs` a
copy/move result of `rhs`, with `rhs_p` the state of `rhs` before the
operation, the file names and function names compare equal with `strcmp`
and the line and column are equal. -/
theorem SourceLocation.copy_postconditions (rhs : SourceLocation) :
    let lhs := rhs.copy
    strcmpZero lhs.file_name_ rhs.file_name_ ∧ strcmpZero lhs.function_name_ rhs.function_name_ ∧
      lhs.line_ = rhs.line_ ∧ lhs.column_ = rhs.column_ := by
  simp [SourceLocation.copy, strcmpZero]

theorem SourceLocation.assign_postconditions (lhs rhs : SourceLocation) :
    strcmpZero (lhs.assign rhs).file_name_ rhs.file_name_ ∧
      strcmpZero (lhs.assign rhs).function_name_ rhs.function_name_ ∧
      (lhs.assign rhs).line_ = rhs.line_ ∧ (lhs.assign rhs).column_ = rhs.column_ := by
  simp [SourceLocation.assign, strcmpZero]

/-- Copying preserves validity. -/
theorem SourceLocation.valid_of_valid {s : SourceLocation} (h : s.valid) : s.copy.valid := h

/-! ## [support.srcloc.cons] Creation -/

/-- How a call to `source_location::current` was written. -/
inductive CallContext where
  /-- Invoked by a function-call-expression whose postfix-expression is a
  (possibly parenthesized) id-expression naming `current`. -/
  | direct
  /-- Invoked in some other way (e.g. through a pointer to it). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The implementation-defined value of `current` ([support.srcloc.cons]/1):
one row per entry of Table [support.srcloc.current]. -/
structure CurrentImpl (Site : Type) where
  /-- `line_`: a presumed line number ([cpp.predefined]); presumed to be
  1-indexed, with 0 encouraged when the line number is unknown. -/
  line : Site → UIntLeast32
  line_presumed : ∀ s, line s = 0 ∨ 1 ≤ line s
  /-- `column_`: an implementation-defined value denoting some offset from
  the start of the line denoted by `line_`; presumed 1-indexed, 0
  encouraged when unknown. -/
  column : Site → UIntLeast32
  column_presumed : ∀ s, column s = 0 ∨ 1 ≤ column s
  /-- `file_name_`: a presumed name of the current source file as an NTBS. -/
  fileName : Site → NTBS
  /-- `function_name_`: a name of the current function such as in
  `__func__` if any, an empty string otherwise. -/
  hasFunction : Site → Bool
  functionName : Site → NTBS
  functionName_if_any : ∀ s, hasFunction s = false → functionName s = NTBS.empty

/-- [support.srcloc.cons]/1 (Returns): the `source_location` with the
implementation-defined value for a direct call at a source location. -/
def CurrentImpl.value (I : CurrentImpl Site) (s : Site) : SourceLocation :=
  ⟨I.line s, I.column s, (I.fileName s).val, (I.functionName s).val⟩

/-- The value is valid: its strings are NTBS. -/
theorem CurrentImpl.value_valid (I : CurrentImpl Site) (s : Site) : (I.value s).valid :=
  ⟨(I.fileName s).property, (I.functionName s).property⟩

/-- [support.srcloc.cons]/1, second bullet: when invoked in some other way,
returns a `source_location` whose data members are initialized with valid
but unspecified values. -/
structure CurrentOther where
  /-- The unspecified value. -/
  value : SourceLocation
  /-- The values are valid: the strings are NTBS. -/
  valid : value.valid
  deriving Repr

/-- [support.srcloc.cons]/1: `source_location::current()`. -/
def current (I : CurrentImpl Site) (o : CurrentOther) (ctx : CallContext) (s : Site) :
    SourceLocation :=
  match ctx with
  | .direct => I.value s
  | .other => o.value

/-- The result is always valid. -/
theorem current_valid (I : CurrentImpl Site) (o : CurrentOther) (ctx : CallContext) (s : Site) :
    (current I o ctx s).valid := by
  cases ctx with
  | direct => exact I.value_valid s
  | other => exact o.valid

/-- [support.srcloc.cons]/2 (Remarks): a call to `current` appearing as a
default member initializer (or subexpression thereof) should correspond to
the location of the constructor definition or aggregate initialization that
uses the initializer; a call appearing as a default argument (or
subexpression thereof) should correspond to the location of the invocation
of the function that uses the default argument. The source location `s`
handed to `current` encodes this choice. -/
def CurrentImpl.correspondsTo (_I : CurrentImpl Site) (recommended : Site → Site → Prop)
    (_ctx : CallContext) (s s' : Site) : Prop := recommended s s'

/-! ### The example of [support.srcloc.cons]/2 -/

/-- A source location in the example of [support.srcloc.cons]/2: a call to
`current` written directly at a line, used as a default argument, or in a
default member initializer. -/
structure ExampleSite where
  /-- The line the call is written on, or the line of the constructor
  definition / function invocation that uses it. -/
  line : UIntLeast32
  /-- The file. -/
  file : NTBS
  /-- The enclosing function, if any. -/
  fn : Option NTBS
  deriving Repr, DecidableEq, Inhabited

/-- The implementation's `current` for the example: the presumed line, the
column (1), the file, and the function name or the empty string. -/
def exampleCurrent : CurrentImpl ExampleSite where
  line s := s.line
  line_presumed s := (Nat.eq_zero_or_pos s.line).imp id Nat.succ_le_of_lt
  column _ := 1
  column_presumed _ := Or.inr (Nat.le_refl 1)

  fileName s := s.file
  hasFunction s := s.fn.isSome
  functionName s := s.fn.getD NTBS.empty
  functionName_if_any s := by
    show s.fn.isSome = false → s.fn.getD NTBS.empty = NTBS.empty
    cases s.fn with
    | none => intro _; rfl
    | some f => intro h; cases h

/-- The "other" (unspecified but valid) value used by the example checks. -/
def exampleOther : CurrentOther := ⟨⟨0, 0, "", ""⟩, by rw [SourceLocation.valid]; exact ⟨by decide, by decide⟩⟩

/- In `void f(source_location a = source_location::current())`, a call
`f()` makes `f`'s first argument correspond to the line of the call, so the
default-argument value equals the direct value at that line; `f(c)` passes
`c`'s values unchanged. -/
#guard current exampleCurrent exampleOther .direct ⟨42, ⟨"a.cpp", by decide⟩, some ⟨"g", by decide⟩⟩
  == ⟨42, 1, "a.cpp", "g"⟩
#guard current exampleCurrent exampleOther .other ⟨42, ⟨"a.cpp", by decide⟩, some ⟨"g", by decide⟩⟩
  == ⟨0, 0, "", ""⟩
#guard current exampleCurrent exampleOther .direct ⟨42, ⟨"a.cpp", by decide⟩, none⟩
  == ⟨42, 1, "a.cpp", ""⟩

/-- [support.srcloc.cons]/3: the default constructor; the data members are
initialized with valid but unspecified values, here 0, 0 and the empty
strings. -/
def SourceLocation.default : SourceLocation := ⟨0, 0, "", ""⟩

theorem SourceLocation.default_valid : SourceLocation.default.valid := by
  rw [SourceLocation.default, SourceLocation.valid]; exact ⟨by decide, by decide⟩

/-- The values are unspecified: any valid value is allowed. -/
def defaultCtorValues : CppStd.BehaviorClass := .unspecified

/-! ## [support.srcloc.obs] Observers -/

/-- [support.srcloc.obs]/1: `line()` returns `line_`. -/
def SourceLocation.line (s : SourceLocation) : UIntLeast32 := s.line_

/-- [support.srcloc.obs]/2: `column()` returns `column_`. -/
def SourceLocation.column (s : SourceLocation) : UIntLeast32 := s.column_

/-- [support.srcloc.obs]/3: `file_name()` returns `file_name_`. -/
def SourceLocation.fileName (s : SourceLocation) : String := s.file_name_

/-- [support.srcloc.obs]/4: `function_name()` returns `function_name_`. -/
def SourceLocation.functionName (s : SourceLocation) : String := s.function_name_

theorem SourceLocation.line_eq (s : SourceLocation) : s.line = s.line_ := rfl

theorem SourceLocation.column_eq (s : SourceLocation) : s.column = s.column_ := rfl

theorem SourceLocation.fileName_eq (s : SourceLocation) : s.fileName = s.file_name_ := rfl

theorem SourceLocation.functionName_eq (s : SourceLocation) : s.functionName = s.function_name_ := rfl

/- The observers of a default-constructed object. -/
#guard SourceLocation.default.line == 0
#guard SourceLocation.default.column == 0
#guard SourceLocation.default.fileName == ""
#guard SourceLocation.default.functionName == ""

end CppStd.Support.Part02
