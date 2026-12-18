import CppStd.Core
import CppStd.Iostreams.Part11.Path

/-!
# Error reporting for filesystem operation functions

The two overloads of nearly every function in [fs.op.funcs] are specified
through the error reporting rules of [fs.err.report] (another unit): the
`error_code&` overload sets its argument, the throwing overload throws
`filesystem_error`. Both rules are captured once, generically, here: every
operation function is given as a *core* `Outcome` that reports an error
value, and its two overloads are derived from the core by `ecOverload` and
`throwingOverload`.
-/

namespace CppStd.Iostreams.Part11

/-- An operating-system-dependent error reported through `error_code`
([fs.err.report]/2–3: "set as appropriate for the specific operating system
dependent error"). The spellings follow the POSIX `errno` names used by the
draft's "as if by POSIX" wording. -/
inductive OSErr where
  /-- A component of the path does not exist (`ENOENT`). -/
  | noent
  /-- The file exists (`EEXIST`). -/
  | eexist
  /-- A component that is not a directory is used as one (`ENOTDIR`). -/
  | enotdir
  /-- Too many symbolic links were encountered (`ELOOP`). -/
  | eloop
  /-- Operation not permitted (`EPERM`). -/
  | eperm
  /-- I/O error (`EIO`). -/
  | eio
  /-- Directory not empty (`ENOTEMPTY`). -/
  | enotempty
  /-- Is a directory (`EISDIR`). -/
  | eisdir
  /-- Operation not supported (`ENOTSUP`). -/
  | enotsup
  /-- Too many links (`EMLINK`). -/
  | emlink
  /-- Invalid argument (`EINVAL`). -/
  | einval
  /-- No space left (`ENOSPC`). -/
  | enospc
  /-- `errc::is_a_directory`, the error `copy` reports for a directory and
  `copy_options::create_symlinks` ([fs.op.copy]/5). -/
  | isADirectory
  /-- An error the draft leaves unspecified: it only says "an error is
  reported as specified in [fs.err.report]" ([fs.op.copy]/5,
  [fs.op.copy.file]/3). -/
  | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- `error_code` as used here: `none` is `error_code()`; `some e` is set. -/
abbrev ErrorCode := Option OSErr

namespace ErrorCode

/-- `error_code()`. -/
def ok : ErrorCode := none

/-- `ec.clear()`. -/
def clear (ec : ErrorCode) : ErrorCode := none

/-- `ec != error_code()`. -/
def isSet (ec : ErrorCode) : Bool := ec.isSome

theorem clear_idem (ec : ErrorCode) : ec.clear.clear = ec.clear := rfl

end ErrorCode

/-- The exception `filesystem_error` ([fs.class.filesystem.error], owned by
another unit): an `error_code`, the paths it was constructed with, and an
implementation-supplied message. -/
structure FileSystemError where
  /-- The operating system dependent error. -/
  code : OSErr
  /-- The first path argument, if the function has one. -/
  path1 : Option Path := none
  /-- The second path argument, if the function has two. -/
  path2 : Option Path := none
  /-- An implementation-supplied message. -/
  message : String := ""
  deriving Repr, DecidableEq

/-- Structural equality on `Except`. -/
instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e, .error f => e == f
    | _, _ => false

/-- Equality on `Unit` (every value is equal). -/
instance : BEq Unit where beq _ _ := true

/-! ## Outcomes -/

/-- The outcome of a filesystem operation on an abstract state `σ`: the state
after the call — including whatever effects happened before an error —
and either a result or the error the implementation would report. -/
def Outcome (σ : Type) (α : Type) : Type := σ → σ × Except OSErr α

namespace Outcome

/-- A result without effects. -/
def pure {σ α} (a : α) : Outcome σ α := fun s => (s, .ok a)

/-- Sequencing: a later step sees the state produced by an earlier one; an
error stops the sequence. -/
def bind {σ α β} (x : Outcome σ α) (f : α → Outcome σ β) : Outcome σ β :=
  fun s =>
    match x s with
    | (s', .ok a) => f a s'
    | (s', .error e) => (s', .error e)

/-- A step that fails with `e`, leaving the state unchanged. -/
def fail {σ α} (e : OSErr) : Outcome σ α := fun s => (s, .error e)

instance {σ} : Monad (Outcome σ) where
  pure := Outcome.pure
  bind := Outcome.bind

/-- An error from a pure computation: `none` means "fails with `e`". -/
def ofOption {σ α} (e : OSErr) : Option α → Outcome σ α
  | some a => .pure a
  | none => .fail e

/-- Run and discard the result. -/
def ignore {σ α} (x : Outcome σ α) : Outcome σ Unit := x *> pure ()

end Outcome

/-! ## The two overloads of [fs.err.report] -/

/-- The overload with an argument of type `error_code&` ([fs.err.report]/3):
if the implementation reports an error that prevents the function from meeting
its specifications, `ec` is set to that error and the function returns
`onErr e` (the "returns X if an error occurs" clause of the function);
otherwise `ec.clear()` is called and the result is returned. Partial effects
before an error remain. -/
def ecOverload {σ α} (onErr : OSErr → α) (f : Outcome σ α) : σ → σ × (α × ErrorCode) :=
  fun s =>
    match f s with
    | (s', .ok a) => (s', (a, ErrorCode.ok))
    | (s', .error e) => (s', (onErr e, some e))

/-- Variant of `ecOverload` whose error value may depend on the state (the
`static_cast<uintmax_t>(-1)` and `file_time_type::min()` cases). -/
def ecOverloadState {σ α} (onErr : σ → OSErr → α) (f : Outcome σ α) : σ → σ × (α × ErrorCode) :=
  fun s =>
    match f s with
    | (s', .ok a) => (s', (a, ErrorCode.ok))
    | (s', .error e) => (s', (onErr s e, some e))

/-- `ecOverloadState` returns the core's value with a cleared `ec` exactly
when the core succeeds. -/
theorem ecOverloadState_ok_iff {σ α} (onErr : σ → OSErr → α) (f : Outcome σ α) (s : σ) (a : α) :
    (ecOverloadState onErr f s).2 = (a, ErrorCode.ok) ↔ ∃ s', f s = (s', .ok a) := by
  unfold ecOverloadState
  cases h : f s with
  | mk s' r =>
    cases r with
    | ok => simp
    | error => simp [ErrorCode.ok]

/-- The overload without an `error_code&` argument ([fs.err.report]/2):
an error that prevents the function from meeting its specifications throws
`filesystem_error`, constructed with the first path argument as `path1` and
the second, if any, as `path2`; otherwise the result is returned. -/
def throwingOverload {σ α} (path1 path2 : Option Path) (f : Outcome σ α) :
    σ → σ × Except FileSystemError α :=
  fun s =>
    match f s with
    | (s', .ok a) => (s', .ok a)
    | (s', .error e) =>
      (s', .error { code := e, path1 := path1, path2 := path2 })

/-- The `ecOverload` returns the core's value with a cleared `ec` exactly
when the core succeeds. -/
theorem ecOverload_ok_iff {σ α} (onErr : OSErr → α) (f : Outcome σ α) (s : σ) (a : α) :
    (ecOverload onErr f s).2 = (a, ErrorCode.ok) ↔ ∃ s', f s = (s', .ok a) := by
  unfold ecOverload
  cases h : f s with
  | mk s' r =>
    cases r with
    | ok => simp [Prod.mk.injEq, ErrorCode.ok]
    | error => simp [ErrorCode.ok]

/-- The `ecOverload` sets `ec` exactly when the core reports an error, and
then returns the error value. -/
theorem ecOverload_err_iff {σ α} (onErr : OSErr → α) (f : Outcome σ α) (s : σ) (e : OSErr) :
    (ecOverload onErr f s).2.2 = some e ↔ ∃ s', f s = (s', .error e) := by
  unfold ecOverload
  cases h : f s with
  | mk s' r =>
    cases r with
    | ok => simp [Prod.mk.injEq, ErrorCode.ok]
    | error => simp [ErrorCode.ok]

/-- The throwing overload returns a value exactly when the core succeeds. -/
theorem throwingOverload_ok_iff {σ α} (p1 p2 : Option Path) (f : Outcome σ α) (s : σ) (a : α) :
    (throwingOverload p1 p2 f s).2 = .ok a ↔ ∃ s', f s = (s', .ok a) := by
  unfold throwingOverload
  cases h : f s with
  | mk s' r =>
    cases r with
    | ok => simp [Prod.mk.injEq, ErrorCode.ok]
    | error => simp [ErrorCode.ok]

/-- The throwing overload throws exactly when the core reports an error, with
the paths it was given. -/
theorem throwingOverload_throws_iff {σ α} (p1 p2 : Option Path) (f : Outcome σ α) (s : σ)
    (e : OSErr) :
    (throwingOverload p1 p2 f s).2 = .error { code := e, path1 := p1, path2 := p2 } ↔
      ∃ s', f s = (s', .error e) := by
  unfold throwingOverload
  cases h : f s with
  | mk s' r =>
    cases r with
    | ok => simp [Prod.mk.injEq, ErrorCode.ok]
    | error => simp [ErrorCode.ok]

/-- When the core succeeds, both overloads return the same value and the
state is the same. -/
theorem overloads_agree {σ α} (onErr : OSErr → α) (p1 p2 : Option Path) (f : Outcome σ α)
    (s : σ) (a : α) (h : f s = (s, .ok a)) :
    (ecOverload onErr f s).2.1 = a ∧ (throwingOverload p1 p2 f s).2 = .ok a := by
  simp [ecOverload, throwingOverload, h]

end CppStd.Iostreams.Part11
