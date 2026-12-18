import CppStd.Core

/-!
# [format.error] Class `format_error`

The exception type thrown by the formatting library. Functions of this
formalization that the draft says "throw `format_error`" return
`Except FormatError _`.
-/

namespace CppStd.Text.Part04

/-- [runtime.error]: the base of `format_error`; `what()` returns a NTBS. -/
structure RuntimeError where
  /-- The value returned by `what()`. -/
  what_ : String
  deriving Repr, DecidableEq, Inhabited

/-- The characters of a NTBS ([defns.ntcts]): everything before the first
NUL. `strcmp(a, b) == 0` holds exactly when `ntbs a = ntbs b`. -/
def ntbs (s : String) : List Char :=
  s.toList.takeWhile (· ≠ '\x00')

/-- `s` contains no NUL; then it is determined by its NTBS. -/
def NoNul (s : String) : Prop := ntbs s = s.toList

/-- [format.error]/1: `format_error` is derived from `runtime_error` and
defines the type of objects thrown as exceptions to report errors from the
formatting library. -/
structure FormatError extends RuntimeError where
  deriving Repr, DecidableEq, Inhabited

/-- A computation threw `format_error` ([format.error]/1). -/
def Thrown {α : Type} (r : Except FormatError α) : Prop :=
  match r with
  | .error _ => True
  | .ok _ => False

/-- [format.error]/2: `constexpr explicit format_error(const string& what_arg)`. -/
def format_error (what_arg : String) : FormatError where
  what_ := what_arg

/-- [format.error]/3: `constexpr explicit format_error(const char* what_arg)`;
a `const char*` is modelled as the NTBS it points to. -/
def format_error_cstr (what_arg : List Char) : FormatError where
  what_ := String.ofList (what_arg.takeWhile (· ≠ '\x00'))

/-- The postcondition of both constructors ([format.error]/2, /3):
`strcmp(what(), what_arg.c_str()) == 0`. -/
def FormatError.Ensures (e : FormatError) (what_arg : String) : Prop :=
  ntbs e.what_ = ntbs what_arg

theorem takeWhile_idem {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.takeWhile p).takeWhile p = l.takeWhile p := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a = true
    · simp [List.takeWhile, h, ih]
    · simp [List.takeWhile, h]

theorem ntbs_takeWhile (l : List Char) :
    ntbs (String.ofList (l.takeWhile (· ≠ '\x00'))) = l.takeWhile (· ≠ '\x00') := by
  simp only [ntbs]
  simpa using takeWhile_idem (· ≠ '\x00') l

theorem format_error_ensures (what_arg : String) :
    FormatError.Ensures (format_error what_arg) what_arg := rfl

theorem format_error_cstr_ensures (what_arg : List Char) :
    ntbs (format_error_cstr what_arg).what_ = what_arg.takeWhile (· ≠ '\x00') :=
  ntbs_takeWhile what_arg

/-- `strcmp` equality pins the message when neither string contains a NUL. -/
theorem FormatError.Ensures.eq_of_noNul {e : FormatError} {arg : String}
    (h : e.Ensures arg) (he : NoNul e.what_) (hn : NoNul arg) : e.what_ = arg := by
  have he' := he
  have hn' := hn
  simp only [FormatError.Ensures, ntbs, NoNul] at h he' hn'
  rw [he'] at h
  rw [hn'] at h
  exact String.toList_injective h

end CppStd.Text.Part04
