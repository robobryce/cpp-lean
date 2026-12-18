import CppStd.Core
import CppStd.Iostreams.Part11.FileSystem

/-!
# Status queries: [fs.op.status], [fs.op.status.known], [fs.op.symlink.status],
# [fs.op.exists], the `is_*` functions, [fs.op.equivalent], [fs.op.file.size]
# and [fs.op.hard.lk.ct]

Every function has a *core* (`Outcome FS α`) that reports the operating
system error; its `error_code&` overload is derived by `ecOverload` and its
throwing overload by `throwingOverload` ([fs.err.report]).
-/

namespace CppStd.Iostreams.Part11

/-! ## [fs.op.status] and [fs.op.symlink.status] -/

/-- The file types of existing files ([fs.enum.file.type]): everything but
`none` and `not_found`; `unknown` is an existing file whose type could not be
determined. -/
def FileType.isRealType (t : FileType) : Bool :=
  !(t == .none || t == .notFound)

/-- The `file_type` returned when the underlying API reports an error
([fs.op.status]/6): if the error indicates that `p` cannot be resolved because
some element does not exist, `not_found`; if `p` can be resolved but its
attributes cannot be determined, `unknown`; otherwise `none`. -/
def errorFileType : OSErr → FileType
  | .noent | .enotdir => .notFound
  | .eperm | .eio => .unknown
  | _ => .none

namespace FS

/-- The node at a location: the root directory when the location has no
entry. -/
def locationNode (fs : FS) (loc : Location) : Node :=
  match loc.entry with
  | none => fs.root
  | some (_, e) => e

end FS

/-- A location is *sound* in `fs` when every file id it names is that of a
file in the table of files. Every location produced by resolving a path in a
state whose directory entries only name existing files is sound; the state
is never observed to be unsound by the primitives, which only create entries
with fresh ids. -/
def Location.sound (fs : FS) (loc : Location) : Prop :=
  ∀ id, fs.locationNode loc = .file id → (fs.file? id).isSome = true

namespace FS

/-- The type of the file at a sound location is a real file type. -/
theorem nodeType_isRealType (fs : FS) (loc : Location) (h : Location.sound fs loc) :
    (fs.nodeType (fs.locationNode loc)).isRealType = true := by
  cases hl : fs.locationNode loc with
  | file id =>
      have h := h id hl
      simp only [nodeType, hl]
      cases hf : fs.file? id with
      | none => simp [hf] at h
      | some n =>
          show (n.kind.toFileType).isRealType = true
          cases n.kind <;> simp [FileKind.toFileType, FileType.isRealType]
  | dir _ _ _ => rfl
  | symlink _ _ => rfl

end FS


/-- The `file_status` for obtained attributes ([fs.op.status]/5–6): the type
of the file and `m & perms::mask` where `m` is `st_mode` as `perms`. -/
def statusOfNode (fs : FS) (n : Node) : FileStatus :=
  ⟨fs.nodeType n, fs.nodePerms n &&& Perms.mask⟩

/-- `status(p, ec)` ([fs.op.status]/4–6): determines the attributes of the
file `p` resolves to as if by POSIX `stat`, sets `ec` if the API reports an
error (otherwise clears it), and returns the status per the error class. -/
def statusEc (p : Path) (fs : FS) : FS × (FileStatus × ErrorCode) :=
  match fs.resolve p with
  | .ok loc => (fs, (statusOfNode fs (fs.locationNode loc), ErrorCode.ok))
  | .error e => (fs, (⟨errorFileType e, Perms.unknown⟩, some e))

/-- `symlink_status(p, ec)` ([fs.op.symlink.status]/1–4): same as `status`,
except that the attributes are determined as if by POSIX `lstat`; a symbolic
link yields `file_status(file_type::symlink, prms)`. -/
def symlinkStatusEc (p : Path) (fs : FS) : FS × (FileStatus × ErrorCode) :=
  match fs.resolveNoFollow p with
  | .ok loc => (fs, (statusOfNode fs (fs.locationNode loc), ErrorCode.ok))
  | .error e => (fs, (⟨errorFileType e, Perms.unknown⟩, some e))

/-- `status(p)` ([fs.op.status]/1–3): as if by
`error_code ec; file_status result = status(p, ec); if (result.type() ==
file_type::none) throw filesystem_error(implementation-supplied-message, p, ec);
return result;`. Values `not_found` and `unknown` are not failures. -/
def statusThrowing (p : Path) (fs : FS) : FS × Except FileSystemError FileStatus :=
  let (fs', (s, ec)) := statusEc p fs
  if s.type = .none then (fs', .error ⟨ec.getD .eio, some p, none, "status: " ++ p.toString⟩)
  else (fs', .ok s)

/-- `symlink_status(p)` ([fs.op.symlink.status]/4): throws as specified in
[fs.err.report]. -/
def symlinkStatusThrowing (p : Path) (fs : FS) : FS × Except FileSystemError FileStatus :=
  let (fs', (s, ec)) := symlinkStatusEc p fs
  if s.type = .none then (fs', .error ⟨ec.getD .eio, some p, none, "symlink_status: " ++ p.toString⟩)
  else (fs', .ok s)

/-- Both overloads of `status` agree when no error prevents determining the
type; the throwing one throws exactly when the `ec` one returns
`file_type::none`. -/
theorem statusThrowing_iff (p : Path) (fs : FS) (s : FileStatus) :
    (statusThrowing p fs).2 = .ok s ↔ (statusEc p fs).2.1 = s ∧ s.type ≠ .none := by
  simp only [statusThrowing]
  cases h : statusEc p fs with
  | mk fs' r =>
      cases r with
      | mk st ec =>
          simp only [Prod.mk.injEq, Prod.fst, Prod.snd]
          split
          · rename_i ht
            constructor
            · intro hcon; exact absurd hcon (by simp)
            · intro ⟨h1, h2⟩
              exact absurd (h1 ▸ ht) h2
          · rename_i ht
            constructor
            · intro hcon
              have hst : st = s := Except.ok.inj hcon
              exact ⟨hst, fun h => ht (by rw [hst]; exact h)⟩
            · intro ⟨hcon, _⟩; simp [hcon]

/-- On a resolved path the `ec` overload of `status` returns the status of
the attributes with a cleared `ec`. -/
theorem statusEc_ok (p : Path) (fs : FS) (loc : Location) (h : fs.resolve p = .ok loc) :
    (statusEc p fs).2 = (statusOfNode fs (fs.locationNode loc), ErrorCode.ok) := by
  simp [statusEc, h]

/-- When the API reports an error the `ec` overload sets `ec` and returns
the classifying type. -/
theorem statusEc_err (p : Path) (fs : FS) (e : OSErr) (h : fs.resolve p = .error e) :
    (statusEc p fs).2 = (⟨errorFileType e, Perms.unknown⟩, some e) := by
  simp [statusEc, h]

/-- The `ec` overload of `status` either returns a real file type with a
cleared `ec` (when the resolved location is sound), or an error class with
`ec` set. -/
theorem statusEc_cases (p : Path) (fs : FS) :
    ((statusEc p fs).2.2 = ErrorCode.ok ∧ ∃ loc, fs.resolve p = .ok loc) ∨
      (∃ e, (statusEc p fs).2.2 = some e ∧ (statusEc p fs).2.1.type = errorFileType e) := by
  cases h : fs.resolve p with
  | ok loc => rw [statusEc_ok p fs loc h]; exact Or.inl ⟨rfl, loc, rfl⟩
  | error e => rw [statusEc_err p fs e h]; exact Or.inr ⟨e, rfl, rfl⟩

/-- When the resolved location is sound, the status has a real file type. -/
theorem statusEc_realType (p : Path) (fs : FS) (loc : Location) (h : fs.resolve p = .ok loc)
    (hs : Location.sound fs loc) : (statusEc p fs).2.1.type.isRealType = true := by
  rw [statusEc_ok p fs loc h]
  exact FS.nodeType_isRealType fs loc hs

/-! ## [fs.op.status.known] and [fs.op.exists] on `file_status` -/

/-- `status_known(s)` ([fs.op.status.known]/1): `s.type() != file_type::none`. -/
def statusKnown (s : FileStatus) : Bool := s.type != .none

/-- `exists(file_status s)` ([fs.op.exists]/1):
`status_known(s) && s.type() != file_type::not_found`. -/
def existsStatus (s : FileStatus) : Bool := statusKnown s && s.type != .notFound

theorem statusKnown_iff (s : FileStatus) : statusKnown s = true ↔ s.type ≠ .none := by
  simp [statusKnown]

theorem existsStatus_iff (s : FileStatus) :
    existsStatus s = true ↔ s.type ≠ .none ∧ s.type ≠ .notFound := by
  simp [existsStatus, statusKnown]

/-- A status whose type is one of the actual file types describes an existing
file, and conversely. -/
theorem existsStatus_iff_realType (s : FileStatus) :
    existsStatus s = true ↔ s.type.isRealType = true := by
  simp only [existsStatus, statusKnown, FileType.isRealType]
  cases s.type <;> simp

/-! ## The `is_*` functions on `file_status` -/

/-- `is_block_file(file_status s)` ([fs.op.is.block.file]/1). -/
def isBlockFileStatus (s : FileStatus) : Bool := s.type == .block
/-- `is_character_file(file_status s)` ([fs.op.is.char.file]/1). -/
def isCharacterFileStatus (s : FileStatus) : Bool := s.type == .character
/-- `is_directory(file_status s)` ([fs.op.is.directory]/1). -/
def isDirectoryStatus (s : FileStatus) : Bool := s.type == .directory
/-- `is_fifo(file_status s)` ([fs.op.is.fifo]/1). -/
def isFifoStatus (s : FileStatus) : Bool := s.type == .fifo
/-- `is_regular_file(file_status s)` ([fs.op.is.regular.file]/1). -/
def isRegularFileStatus (s : FileStatus) : Bool := s.type == .regular
/-- `is_socket(file_status s)` ([fs.op.is.socket]/1). -/
def isSocketStatus (s : FileStatus) : Bool := s.type == .socket
/-- `is_symlink(file_status s)` ([fs.op.is.symlink]/1). -/
def isSymlinkStatus (s : FileStatus) : Bool := s.type == .symlink
/-- `is_other(file_status s)` ([fs.op.is.other]/1):
`exists(s) && !is_regular_file(s) && !is_directory(s) && !is_symlink(s)`. -/
def isOtherStatus (s : FileStatus) : Bool :=
  existsStatus s && !isRegularFileStatus s && !isDirectoryStatus s && !isSymlinkStatus s

/-- The `is_*` predicates on a `file_status` each imply `exists(s)` and are
mutually exclusive; every existing file is a regular file, a directory, a
symbolic link or "other". -/
theorem isX_partition (s : FileStatus) :
    (isBlockFileStatus s → existsStatus s) ∧ (isCharacterFileStatus s → existsStatus s) ∧
    (isDirectoryStatus s → existsStatus s) ∧ (isFifoStatus s → existsStatus s) ∧
    (isRegularFileStatus s → existsStatus s) ∧ (isSocketStatus s → existsStatus s) ∧
    (isSymlinkStatus s → existsStatus s) ∧ (isOtherStatus s → existsStatus s) ∧
    (existsStatus s → (isRegularFileStatus s || isDirectoryStatus s || isSymlinkStatus s || isOtherStatus s)) ∧
    (isRegularFileStatus s → !isDirectoryStatus s && !isSymlinkStatus s) := by
  simp only [isBlockFileStatus, isCharacterFileStatus, isDirectoryStatus, isFifoStatus,
    isRegularFileStatus, isSocketStatus, isSymlinkStatus, isOtherStatus, existsStatus, statusKnown]
  cases s.type <;> simp

/-- `is_other(s)` holds exactly when the file exists and is none of a regular
file, a directory or a symbolic link. -/
theorem isOtherStatus_iff (s : FileStatus) :
    isOtherStatus s = true ↔ existsStatus s = true ∧ s.type ≠ .regular ∧ s.type ≠ .directory ∧ s.type ≠ .symlink := by
  simp only [isOtherStatus, isRegularFileStatus, isDirectoryStatus, isSymlinkStatus]
  cases s.type <;> simp

/-! ## The path overloads -/

namespace FS

/-- `exists(p, ec)` and `exists(p)` share this core ([fs.op.exists]/2–5): let
`s` be `status(p, ec)`; the `ec` overload clears `ec` if `status_known(s)`
and returns `exists(s)`. An error is reported only when the type is `none`. -/
def existsCore (p : Path) : Outcome FS Bool := fun fs =>
  let (fs', (s, ec)) := statusEc p fs
  if s.type != .none then (fs', .ok (existsStatus s))
  else match ec with
    | some e => (fs', .error e)
    | none => (fs', .ok (existsStatus s))

/-- The `ec` overload of an `is_*` function ([fs.op.is.block.file]/2,
[fs.op.is.char.file]/2, [fs.op.is.directory]/2, [fs.op.is.fifo]/2,
[fs.op.is.other]/2, [fs.op.is.regular.file]/4, [fs.op.is.socket]/2,
[fs.op.is.symlink]/2): `is_X(status(p, ec))` or `is_X(symlink_status(p, ec))`;
`ec` is set exactly as `status(p, ec)` sets it and the result is `false`
when an error occurs (the type is then `none`). -/
def isXEc (statusOf : Path → FS → FS × (FileStatus × ErrorCode)) (f : FileStatus → Bool)
    (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  let (fs', (s, ec)) := statusOf p fs
  (fs', (f s, ec))

/-- The throwing overload of an `is_*` function: returns `is_X(status(p))`;
the error of `status(p)` is reported as specified in [fs.err.report]. -/
def isXThrowing (statusOf : Path → FS → FS × (FileStatus × ErrorCode)) (f : FileStatus → Bool)
    (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  let (fs', (s, ec)) := statusOf p fs
  if s.type = .none then (fs', .error ⟨ec.getD .eio, some p, none, "is_X: " ++ p.toString⟩)
  else (fs', .ok (f s))

/-- Core for composition: fails exactly when the status type is `none`. -/
def isXCore (statusOf : Path → FS → FS × (FileStatus × ErrorCode)) (f : FileStatus → Bool)
    (p : Path) : Outcome FS Bool := fun fs =>
  let (fs', (s, ec)) := statusOf p fs
  if s.type = .none then (fs', .error (ec.getD .eio)) else (fs', .ok (f s))

/-- The `ec` overload of an `is_*` function returns `is_X` of the status,
with `ec` exactly as `status(p, ec)` leaves it. -/
theorem isXEc_eq (statusOf : Path → FS → FS × (FileStatus × ErrorCode)) (f : FileStatus → Bool)
    (p : Path) (fs : FS) :
    (isXEc statusOf f p fs).2 = (f (statusOf p fs).2.1, (statusOf p fs).2.2) := rfl

/-- The throwing overload of an `is_*` function returns `is_X` of the status
exactly when the type is not `none`. -/
theorem isXThrowing_eq (statusOf : Path → FS → FS × (FileStatus × ErrorCode)) (f : FileStatus → Bool)
    (p : Path) (fs : FS) (h : (statusOf p fs).2.1.type ≠ .none) :
    (isXThrowing statusOf f p fs).2 = .ok (f (statusOf p fs).2.1) := by
  simp only [isXThrowing]
  simp [h]

/-- The core either succeeds with `is_X` of the status, or fails with the
error `status(p, ec)` reported, in which case the type is `none`. -/
theorem isXCore_ok_or_err (statusOf : Path → FS → FS × (FileStatus × ErrorCode)) (f : FileStatus → Bool)
    (p : Path) (fs : FS) :
    (isXCore statusOf f p fs).2 = .ok (f (statusOf p fs).2.1) ∨
      ((isXCore statusOf f p fs).2 = .error ((statusOf p fs).2.2.getD .eio) ∧
        (statusOf p fs).2.1.type = .none) := by
  simp only [isXCore]
  split
  · rename_i ht; exact Or.inr ⟨rfl, ht⟩
  · rename_i ht; exact Or.inl rfl

/-- When the status is known the core succeeds with `is_X` of it. -/
theorem isXCore_ok (statusOf : Path → FS → FS × (FileStatus × ErrorCode)) (f : FileStatus → Bool)
    (p : Path) (fs : FS) (h : (statusOf p fs).2.1.type ≠ .none) :
    (isXCore statusOf f p fs).2 = .ok (f (statusOf p fs).2.1) := by
  simp only [isXCore]
  simp [h]

end FS

export FS (existsCore)

/-- A resolved path exists: the result is `exists(file_status)` of its
status. -/
theorem existsCore_true (p : Path) (fs : FS) (loc : Location) (h : fs.resolve p = .ok loc) :
    (existsCore p fs).2 = .ok (existsStatus (statusOfNode fs (fs.locationNode loc))) := by
  simp only [existsCore, statusEc, h]
  split <;> rfl

/-- A resolved path whose location is sound exists. -/
theorem existsCore_true_sound (p : Path) (fs : FS) (loc : Location) (h : fs.resolve p = .ok loc)
    (hs : Location.sound fs loc) : (existsCore p fs).2 = .ok true := by
  rw [existsCore_true p fs loc h]
  rw [(existsStatus_iff_realType (statusOfNode fs (fs.locationNode loc))).mpr
    (FS.nodeType_isRealType fs loc hs)]

/-- A path whose status cannot be determined because it cannot be resolved
(`not_found`) does not exist. -/
theorem not_exists_of_resolve_error (p : Path) (fs : FS) (e : OSErr)
    (h : fs.resolve p = .error e) (he : errorFileType e = .notFound) :
    (existsCore p fs).2 = .ok false := by
  simp only [existsCore]
  rw [show (statusEc p fs).2.1 = ⟨errorFileType e, Perms.unknown⟩ by simp [statusEc, h], he]
  simp [existsStatus, statusKnown]

/-- A path whose status cannot be determined although it may exist
(`unknown`) exists. -/
theorem exists_of_resolve_error_unknown (p : Path) (fs : FS) (e : OSErr)
    (h : fs.resolve p = .error e) (he : errorFileType e = .unknown) :
    (existsCore p fs).2 = .ok true := by
  simp only [existsCore]
  rw [show (statusEc p fs).2.1 = ⟨errorFileType e, Perms.unknown⟩ by simp [statusEc, h], he]
  simp [existsStatus, statusKnown]

/-- `equivalent(p1, p2)` core ([fs.op.equivalent]/2): `true` if `p1` and `p2`
resolve to the same file system entity; an error when either cannot be
resolved (a candidate entity is needed on both sides). -/
def equivalentCore (p1 p2 : Path) : Outcome FS Bool := fun fs =>
  match fs.resolve p1, fs.resolve p2 with
  | .ok a, .ok b => (fs, .ok (Location.sameEntity a b))
  | .error e, _ => (fs, .error e)
  | .ok _, .error e => (fs, .error e)

/-- `equivalent` reports an error exactly when one of the paths cannot be
resolved, and the error is the first such failure. -/
theorem equivalentCore_err_iff (p1 p2 : Path) (fs : FS) :
    (∃ e, (equivalentCore p1 p2 fs).2 = .error e) ↔
      (∃ e, (fs.resolve p1 = .error e) ∨ (fs.resolve p2 = .error e)) := by
  cases h1 : fs.resolve p1 with
  | ok a =>
      cases h2 : fs.resolve p2 with
      | ok b => simp [equivalentCore, h1, h2]
      | error e => simp [equivalentCore, h1, h2]
  | error e =>
      simp only [equivalentCore, h1, Except.error.injEq]
      cases h2 : fs.resolve p2 with
      | ok b => simp [equivalentCore, h1, h2]
      | error e' => simp [equivalentCore, h1, h2]

/-- [fs.op.equivalent]/4: `!exists(p1) || !exists(p2)` is an error: a path
that cannot be resolved because it does not exist makes `equivalent` fail. -/
theorem equivalentCore_not_exists_error (p1 p2 : Path) (fs : FS) (e : OSErr)
    (h : fs.resolve p1 = .error e) (he : errorFileType e = .notFound) :
    (existsCore p1 fs).2 = .ok false ∧ ∃ e', (equivalentCore p1 p2 fs).2 = .error e' := by
  exact ⟨not_exists_of_resolve_error p1 fs e h he, e, by simp [equivalentCore, h]⟩

/-- `file_size(p)` core ([fs.op.file.size]/2–3): if `exists(p)` is `false` an
error is reported; the size in bytes (`st_size`) of a regular file; the
implementation-defined `otherSize` for any other existing file. -/
def fileSizeCore (otherSize : FS → Path → Nat) (p : Path) : Outcome FS Nat := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok loc =>
      match fs.nodeSize (fs.locationNode loc) with
      | some n => (fs, .ok n)
      | none => (fs, .ok (otherSize fs p))

/-- A regular file's size is `st_size`. -/
theorem fileSizeCore_regular (otherSize : FS → Path → Nat) (p : Path) (fs : FS) (loc : Location)
    (id : Nat) (n : FileNode) (nm : String) (h : fs.resolve p = .ok ⟨loc.dir, some (nm, .file id)⟩)
    (hf : fs.file? id = some n) (hk : n.kind = .regular) :
    (fileSizeCore otherSize p fs).2 = .ok n.size := by
  simp [fileSizeCore, h, FS.nodeSize, hf, hk, FS.locationNode]

/-- `hard_link_count(p)` core ([fs.op.hard.lk.ct]/2): the number of hard links
for `p`. -/
def hardLinkCountCore (p : Path) : Outcome FS Nat := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok loc => (fs, .ok (fs.nodeLinkCount loc))


/-! ## The `is_*` functions on paths -/

namespace FS

/-- `is_block_file(p, ec)` ([fs.op.is.block.file]/2). -/
def isBlockFileEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  isXEc statusEc isBlockFileStatus p fs
/-- `is_character_file(p, ec)` ([fs.op.is.char.file]/2). -/
def isCharacterFileEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  isXEc statusEc isCharacterFileStatus p fs
/-- `is_directory(p, ec)` ([fs.op.is.directory]/2). -/
def isDirectoryEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  isXEc statusEc isDirectoryStatus p fs
/-- `is_fifo(p, ec)` ([fs.op.is.fifo]/2). -/
def isFifoEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  isXEc statusEc isFifoStatus p fs
/-- `is_other(p, ec)` ([fs.op.is.other]/2). -/
def isOtherEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  isXEc statusEc isOtherStatus p fs
/-- `is_regular_file(p, ec)` ([fs.op.is.regular.file]/2). -/
def isRegularFileEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  isXEc statusEc isRegularFileStatus p fs
/-- `is_socket(p, ec)` ([fs.op.is.socket]/2). -/
def isSocketEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  isXEc statusEc isSocketStatus p fs
/-- `is_symlink(p, ec)` ([fs.op.is.symlink]/2): uses `symlink_status(p, ec)`. -/
def isSymlinkEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  isXEc symlinkStatusEc isSymlinkStatus p fs

/-- `is_block_file(p)` ([fs.op.is.block.file]/1). -/
def isBlockFile (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  isXThrowing statusEc isBlockFileStatus p fs
/-- `is_character_file(p)` ([fs.op.is.char.file]/1). -/
def isCharacterFile (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  isXThrowing statusEc isCharacterFileStatus p fs
/-- `is_directory(p)` ([fs.op.is.directory]/1). -/
def isDirectory (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  isXThrowing statusEc isDirectoryStatus p fs
/-- `is_fifo(p)` ([fs.op.is.fifo]/1). -/
def isFifo (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  isXThrowing statusEc isFifoStatus p fs
/-- `is_other(p)` ([fs.op.is.other]/1). -/
def isOther (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  isXThrowing statusEc isOtherStatus p fs
/-- `is_regular_file(p)` ([fs.op.is.regular.file]/1). -/
def isRegularFile (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  isXThrowing statusEc isRegularFileStatus p fs
/-- `is_socket(p)` ([fs.op.is.socket]/1). -/
def isSocket (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  isXThrowing statusEc isSocketStatus p fs
/-- `is_symlink(p)` ([fs.op.is.symlink]/1): `is_symlink(symlink_status(p))`. -/
def isSymlink (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  isXThrowing symlinkStatusEc isSymlinkStatus p fs

/-- [fs.op.is.other]/3: an existing file is a regular file, a directory, a
symbolic link or other; hence for an existing file `is_other(s)` is the
negation of the other three predicates. -/
theorem isOtherStatus_eq (s : FileStatus) (h : existsStatus s = true) :
    isOtherStatus s = (!isRegularFileStatus s && !isDirectoryStatus s && !isSymlinkStatus s) := by
  simp only [isOtherStatus, isRegularFileStatus, isDirectoryStatus, isSymlinkStatus, h]
  simp only [Bool.and_true, Bool.true_and]

/-- [fs.op.is.regular.file]/3: `is_regular_file(p)` is `false` for directories
and symbolic links. -/
theorem isRegularFileStatus_not_dir_or_symlink (s : FileStatus) :
    isRegularFileStatus s → !isDirectoryStatus s && !isSymlinkStatus s := by
  simp only [isRegularFileStatus, isDirectoryStatus, isSymlinkStatus]
  cases s.type <;> simp

end FS

end CppStd.Iostreams.Part11
