import CppStd.Core
import CppStd.Iostreams.Part11.Path
import CppStd.Iostreams.Part11.Errors

/-!
# Vocabulary owned by other subclauses

The operation functions of [fs.op.funcs] are specified in terms of
`file_type`, `perms`, `copy_options`, `perm_options`, `file_status` and
`space_info` ([fs.enum], [fs.class.file.status], [fs.filesystem.syn]), which
are owned by other units. This file gives the minimal local definitions this
unit needs, with the draft's tables as data.
-/

namespace CppStd.Iostreams.Part11

/-! ## Implementation parameters -/

/-- The degree to which an operating system or file system supports symbolic
links ([fs.op.create.symlink]/4, [fs.op.create.dir.symlk]/5). -/
inductive SymlinkSupport where
  /-- Symbolic links are not supported. -/
  | none
  /-- Symbolic links to regular files only. -/
  | regularOnly
  /-- Symbolic links to any file are supported. -/
  | all
  deriving Repr, DecidableEq, Inhabited

/-- Quantities the draft leaves to the implementation that this unit's
functions return or compare. -/
structure Impl where
  /-- Width of `uintmax_t` ([support.initlist]); at least 64 bits. -/
  uintmaxBits : Nat := 64
  uintmaxBits_ge : 64 ≤ uintmaxBits := by omega
  /-- `file_time_type::min()` ([fs.filesystem.syn]/5: the range reflects the
  operating system dependent range of file time values). -/
  fileTimeMin : Int := -(2 ^ 63)
  /-- Resolution of file time values, in units of the model's clock
  ([fs.filesystem.syn]/5). -/
  fileTimeResolution : Nat := 1
  fileTimeResolution_pos : 0 < fileTimeResolution := by omega
  /-- Granularity of file time values ([fs.op.last.write.time]/5: a
  postcondition `last_write_time(p) == new_time` need not hold for file
  systems with coarse granularity). Times are stored rounded down to a
  multiple of this granularity. -/
  timeGranularity : Nat := 1
  timeGranularity_pos : 0 < timeGranularity := by omega
  /-- Whether the operating system / file system supports symbolic links at
  all, only to regular files, or not at all ([fs.op.create.symlink]/4,
  [fs.op.create.dir.symlk]/5). -/
  symlinkSupport : SymlinkSupport := SymlinkSupport.all
  /-- Whether the operating system requires symbolic link creation to identify
  that the link is to a directory, so that `create_symlink` cannot reliably
  create directory symlinks ([fs.op.create.dir.symlk]/4). -/
  symlinkDirFlag : Bool := false
  /-- Whether hard links are supported at all ([fs.op.create.hard.lk]/4). -/
  supportsHardLinks : Bool := true
  /-- A limit on the number of links per file, if the file system imposes one
  ([fs.op.create.hard.lk]/4). -/
  maxHardLinks : Option Nat := none

/-- `file_time_type`: a time point of `file_clock`. Modelled as an integer
count. -/
abbrev FileTime := Int

/-- `static_cast<uintmax_t>(-1)`: the value returned on error by the functions
returning `uintmax_t`. -/
def Impl.uintmaxTop (I : Impl) : Nat := 2 ^ I.uintmaxBits - 1

/-- A time value rounded down to the file system's granularity
([fs.op.last.write.time]/5). -/
def Impl.roundTime (I : Impl) (t : Int) : Int := (t / I.timeGranularity) * I.timeGranularity

/-- With unit granularity no rounding occurs. -/
theorem Impl.roundTime_of_granularity_one (I : Impl) (h : I.timeGranularity = 1) (t : Int) :
    I.roundTime t = t := by
  simp only [Impl.roundTime, h]
  rw [show (1 : Nat) = 1 from rfl]
  simp

/-- A rounded time is a multiple of the granularity. -/
theorem Impl.roundTime_isMultiple (I : Impl) (t : Int) : ∃ k, I.roundTime t = k * I.timeGranularity :=
  ⟨t / I.timeGranularity, rfl⟩

/-- The POSIX `st_mtime` converted through a clock of resolution
`fileTimeResolution`. -/
def Impl.fileTimeOf (I : Impl) (mtime : Int) : FileTime := mtime / I.fileTimeResolution

/-! ## [fs.enum.file.type]: enum class `file_type` -/

/-- `enum class file_type` ([fs.enum.file.type], Table [fs.enum.file.type]).
The values are distinct. -/
inductive FileType where
  /-- The type of the file has not been determined or an error occurred while
  trying to determine the type. -/
  | none
  /-- Pseudo-type indicating the file was not found. -/
  | notFound
  /-- Regular file. -/
  | regular
  /-- Directory file. -/
  | directory
  /-- Symbolic link file. -/
  | symlink
  /-- Block special file. -/
  | block
  /-- Character special file. -/
  | character
  /-- FIFO or pipe file. -/
  | fifo
  /-- Socket file. -/
  | socket
  /-- An implementation-defined enumerator for an additional file type
  ([fs.enum.file.type], last table row but one). -/
  | other (id : Nat)
  /-- The file exists but the type cannot be determined. -/
  | unknown
  deriving Repr, DecidableEq, Inhabited

/-- The rows of Table [fs.enum.file.type]: constant and meaning. -/
def fileTypeTable : List (FileType × String) :=
  [ (.none, "The type of the file has not been determined or an error occurred while trying to determine the type."),
    (.notFound, "Pseudo-type indicating the file was not found."),
    (.regular, "Regular file"),
    (.directory, "Directory file"),
    (.symlink, "Symbolic link file"),
    (.block, "Block special file"),
    (.character, "Character special file"),
    (.fifo, "FIFO or pipe file"),
    (.socket, "Socket file"),
    (.unknown, "The file exists but the type cannot be determined") ]

/-- The degree to which the implementation can create a symbolic link whose
target has file type `t` ([fs.op.create.symlink]/4, [fs.op.create.dir.symlk]/5). -/
def SymlinkSupport.supports (s : SymlinkSupport) (t : FileType) : Bool :=
  match s, t with
  | none, _ => false
  | regularOnly, .regular => true
  | regularOnly, _ => false
  | all, _ => true
/-- Whether `create_symlink` can reliably create a link to a directory: the
operating system must not require a directory flag and must support links to
directories ([fs.op.create.dir.symlk]/4). -/
def Impl.symlinkToDirReliable (I : Impl) : Bool :=
  !I.symlinkDirFlag && I.symlinkSupport.supports FileType.directory

/-- Quantities the draft leaves to the implementation that this unit's
functions return or compare. -/
def Impl.canCreateSymlink (I : Impl) (t : FileType) : Bool := I.symlinkSupport.supports t

-- A filesystem supporting all symbolic links can create a link to a
-- directory when no directory flag is required.
#guard ({ symlinkSupport := SymlinkSupport.all } : Impl).canCreateSymlink FileType.directory
#guard ({ symlinkSupport := SymlinkSupport.all } : Impl).symlinkToDirReliable
-- A filesystem without symbolic links cannot create any.
#guard !({ symlinkSupport := SymlinkSupport.none } : Impl).canCreateSymlink FileType.regular
-- An operating system requiring a directory flag makes `create_symlink` unreliable for directories.
#guard !({ symlinkDirFlag := true } : Impl).symlinkToDirReliable

/-- The constant names of Table [fs.enum.file.type] in order. -/
def FileType.names : FileType → String
  | none => "none" | notFound => "not_found" | regular => "regular" | directory => "directory"
  | symlink => "symlink" | block => "block" | character => "character" | fifo => "fifo"
  | socket => "socket" | other _ => "implementation-defined" | unknown => "unknown"

/-- An implementation-defined file type ([fs.enum.file.type]): one of the
enumerators an implementation supplies for file types beyond the above. -/
def FileType.isImplementationDefined : FileType → Bool
  | other _ => true
  | _ => false

/-! ## [fs.enum.perms]: enum class `perms` -/

/-- `perms` is a bitmask type ([fs.enum.perms]); modelled as the bit pattern
of Table [fs.enum.perms]. -/
abbrev Perms := Nat

/-- The rows of Table [fs.enum.perms]: name, value and definition. -/
def permsTable : List (String × Nat × String) :=
  [ ("none", 0, "There are no permissions set for the file."),
    ("owner_read", 0o400, "Read permission, owner"),
    ("owner_write", 0o200, "Write permission, owner"),
    ("owner_exec", 0o100, "Execute/search permission, owner"),
    ("owner_all", 0o700, "owner_read | owner_write | owner_exec"),
    ("group_read", 0o40, "Read permission, group"),
    ("group_write", 0o20, "Write permission, group"),
    ("group_exec", 0o10, "Execute/search permission, group"),
    ("group_all", 0o70, "group_read | group_write | group_exec"),
    ("others_read", 0o4, "Read permission, others"),
    ("others_write", 0o2, "Write permission, others"),
    ("others_exec", 0o1, "Execute/search permission, others"),
    ("others_all", 0o7, "others_read | others_write | others_exec"),
    ("all", 0o777, "owner_all | group_all | others_all"),
    ("set_uid", 0o4000, "Set-user-ID on execution"),
    ("set_gid", 0o2000, "Set-group-ID on execution"),
    ("sticky_bit", 0o1000, "Operating system dependent"),
    ("mask", 0o7777, "all | set_uid | set_gid | sticky_bit"),
    ("unknown", 0xFFFF, "The permissions are not known") ]

namespace Perms

/-- `perms::none`. -/
def none : Perms := 0
/-- `perms::owner_read`. -/
def ownerRead : Perms := 0o400
/-- `perms::owner_write`. -/
def ownerWrite : Perms := 0o200
/-- `perms::owner_exec`. -/
def ownerExec : Perms := 0o100
/-- `perms::group_read`. -/
def groupRead : Perms := 0o40
/-- `perms::group_write`. -/
def groupWrite : Perms := 0o20
/-- `perms::group_exec`. -/
def groupExec : Perms := 0o10
/-- `perms::others_read`. -/
def othersRead : Perms := 0o4
/-- `perms::others_write`. -/
def othersWrite : Perms := 0o2
/-- `perms::others_exec`. -/
def othersExec : Perms := 0o1
/-- `perms::owner_all`. -/
def ownerAll : Perms := 0o700
/-- `perms::group_all`. -/
def groupAll : Perms := 0o70
/-- `perms::others_all`. -/
def othersAll : Perms := 0o7
/-- `perms::all`. -/
def all : Perms := 0o777
/-- `perms::set_uid`. -/
def setUid : Perms := 0o4000
/-- `perms::set_gid`. -/
def setGid : Perms := 0o2000
/-- `perms::sticky_bit`. -/
def stickyBit : Perms := 0o1000
/-- `perms::mask`. -/
def mask : Perms := 0o7777
/-- `perms::unknown`. -/
def unknown : Perms := 0xFFFF

/-- Bitwise or, as for a bitmask type ([bitmask.types]). -/
def or (a b : Perms) : Perms := a ||| b
/-- Bitwise and. -/
def and (a b : Perms) : Perms := a &&& b
/-- Bitwise complement restricted to `mask` (the complement of a `perms`
value has bits only where `mask` does). -/
def compl (a : Perms) : Perms := mask ^^^ (a &&& mask)

-- Table [fs.enum.perms]: `owner_all = owner_read | owner_write | owner_exec`.
#guard ownerAll = ownerRead ||| ownerWrite ||| ownerExec
#guard groupAll = groupRead ||| groupWrite ||| groupExec
#guard othersAll = othersRead ||| othersWrite ||| othersExec
#guard all = ownerAll ||| groupAll ||| othersAll
#guard mask = all ||| setUid ||| setGid ||| stickyBit
#guard compl ownerRead = 0o7777 ^^^ 0o400
#guard compl 0o7777 = 0

-- Table [fs.enum.perms] has the stated values.
#guard permsTable.all (fun r => (permsTable.map (·.2.1)).contains r.2.1 && LT.lt r.2.1 0x10000)

end Perms

/-! ## [fs.enum.copy.opts]: enum class `copy_options` -/

/-- `copy_options` as the set of bitmask elements that are set ([fs.enum.copy.opts]).
The element `none` is the empty set. The internal element
`in-recursive-copy` ([fs.op.copy]/5) is not in Table [fs.enum.copy.opts]. -/
structure CopyOptions where
  /-- `skip_existing`: do not overwrite existing file, do not report an error. -/
  skipExisting : Bool := false
  /-- `overwrite_existing`: overwrite the existing file. -/
  overwriteExisting : Bool := false
  /-- `update_existing`: overwrite the existing file if it is older. -/
  updateExisting : Bool := false
  /-- `recursive`: recursively copy subdirectories and their contents. -/
  recursive : Bool := false
  /-- `copy_symlinks`: copy symbolic links as symbolic links. -/
  copySymlinks : Bool := false
  /-- `skip_symlinks`: ignore symbolic links. -/
  skipSymlinks : Bool := false
  /-- `directories_only`: copy directory structure only. -/
  directoriesOnly : Bool := false
  /-- `create_symlinks`: make symbolic links instead of copies of files. -/
  createSymlinks : Bool := false
  /-- `create_hard_links`: make hard links instead of copies of files. -/
  createHardLinks : Bool := false
  /-- The exposition-only element `in-recursive-copy` ([fs.op.copy]/5),
  present in the options passed to the recursive copies. -/
  inRecursive : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Table [fs.enum.copy.opts]: option group, constant and meaning. -/
def copyOptionsTable : List (String × CopyOptions × String) :=
  [ ("Option group controlling copy_file function effects for existing target files", {}, "(Default) Error; file already exists."),
    ("Option group controlling copy_file function effects for existing target files", { skipExisting := true }, "Do not overwrite existing file, do not report an error."),
    ("Option group controlling copy_file function effects for existing target files", { overwriteExisting := true }, "Overwrite the existing file."),
    ("Option group controlling copy_file function effects for existing target files", { updateExisting := true }, "Overwrite the existing file if it is older than the replacement file."),
    ("Option group controlling copy function effects for subdirectories", {}, "(Default) Do not copy subdirectories."),
    ("Option group controlling copy function effects for subdirectories", { recursive := true }, "Recursively copy subdirectories and their contents."),
    ("Option group controlling copy function effects for symbolic links", {}, "(Default) Follow symbolic links."),
    ("Option group controlling copy function effects for symbolic links", { copySymlinks := true }, "Copy symbolic links as symbolic links rather than copying the files that they point to."),
    ("Option group controlling copy function effects for symbolic links", { skipSymlinks := true }, "Ignore symbolic links."),
    ("Option group controlling copy function effects for choosing the form of copying", {}, "(Default) Copy content."),
    ("Option group controlling copy function effects for choosing the form of copying", { directoriesOnly := true }, "Copy directory structure only, do not copy non-directory files."),
    ("Option group controlling copy function effects for choosing the form of copying", { createSymlinks := true }, "Make symbolic links instead of copies of files. The source path shall be an absolute path unless the destination path is in the current directory."),
    ("Option group controlling copy function effects for choosing the form of copying", { createHardLinks := true }, "Make hard links instead of copies of files.") ]

namespace CopyOptions

/-- `copy_options::none`. -/
def none : CopyOptions := {}

/-- The four option groups of Table [fs.enum.copy.opts]. -/
inductive Group where
  | existingFile | subdirectories | symlinks | formOfCopying
  deriving Repr, DecidableEq, Inhabited

/-- The number of elements set in `o` within a group. -/
def countInGroup (o : CopyOptions) : Group → Nat
  | .existingFile => [o.skipExisting, o.overwriteExisting, o.updateExisting].count true
  | .subdirectories => [o.recursive].count true
  | .symlinks => [o.copySymlinks, o.skipSymlinks].count true
  | .formOfCopying => [o.directoriesOnly, o.createSymlinks, o.createHardLinks].count true

/-- `options & X != copy_options::none` for the element `X`. -/
def hasExistingGroup (o : CopyOptions) : Bool := 0 < o.countInGroup .existingFile

/-- [fs.op.copy]/3, [fs.op.copy.file]/3 (expects): at most one element from
each option group is set in `o`. -/
def wellFormed (o : CopyOptions) : Bool :=
  o.countInGroup .existingFile ≤ 1 && o.countInGroup .subdirectories ≤ 1 &&
    o.countInGroup .symlinks ≤ 1 && o.countInGroup .formOfCopying ≤ 1

-- `copy_options::none` is well-formed.
#guard CopyOptions.wellFormed CopyOptions.none
-- Setting one element per group is well-formed.
#guard CopyOptions.wellFormed { recursive := true, copySymlinks := true, skipExisting := true, directoriesOnly := true }
-- Two elements of the existing-file group make the options ill-formed.
#guard !CopyOptions.wellFormed { skipExisting := true, overwriteExisting := true }

end CopyOptions

/-! ## [fs.enum.perm.opts]: enum class `perm_options` -/

/-- `perm_options` as the set of elements set ([fs.enum.perm.opts]). -/
structure PermOptions where
  /-- `replace`: replace the file's permission bits with `perm`. -/
  replace : Bool := false
  /-- `add`: replace them with `perm | current`. -/
  add : Bool := false
  /-- `remove`: replace them with `~perm & current`. -/
  remove : Bool := false
  /-- `nofollow`: change the permissions of a symbolic link itself. -/
  nofollow : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Table [fs.enum.perm.opts]. -/
def permOptionsTable : List (PermOptions × String) :=
  [ ({ replace := true }, "permissions shall replace the file's permission bits with perm"),
    ({ add := true }, "permissions shall replace the file's permission bits with the bitwise or of perm and the file's current permission bits."),
    ({ remove := true }, "permissions shall replace the file's permission bits with the bitwise and of the complement of perm and the file's current permission bits."),
    ({ nofollow := true }, "permissions shall change the permissions of a symbolic link itself rather than the permissions of the file the link resolves to.") ]

namespace PermOptions

/-- `perm_options::replace`. -/
def replaceOnly : PermOptions := { replace := true }

/-- Exactly one of `replace`, `add`, `remove` is present ([fs.op.permissions]/1). -/
def exactlyOne (o : PermOptions) : Bool :=
  [o.replace, o.add, o.remove].count true = 1

/-- The permission bits resulting from applying `o` to `prms` and the current
bits `cur` (Table [fs.enum.perm.opts]); `none` if the precondition
[fs.op.permissions]/1 is violated. -/
def resultingPerms (o : PermOptions) (prms cur : Perms) : Option Perms :=
  if o.exactlyOne then
    some (if o.replace then prms else if o.add then prms ||| cur else cur &&& Perms.compl prms)
  else none

#guard resultingPerms { add := true } 0o400 0o600 = some 0o600
#guard resultingPerms { add := true } 0o400 0o200 = some 0o600
#guard resultingPerms { remove := true } 0o400 0o600 = some 0o200
#guard resultingPerms { replace := true } 0o400 0o600 = some 0o400

/-- [fs.op.permissions]/1 (expects): the count of set elements among
`replace`, `add`, `remove` is exactly one in a well-formed `perm_options`. -/
theorem PermOptions.count_set (o : PermOptions) (he : o.exactlyOne) :
    [o.replace, o.add, o.remove].count true = 1 := of_decide_eq_true he

/-- The count of a two-element Boolean list. -/
theorem count_true_pair (a b : Bool) : [a, b].count true = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> simp

/-- [fs.op.permissions]/1: with `add` set, `replace` is not set. -/
theorem PermOptions.replace_eq_false_of_add (o : PermOptions) (h : o.add = true) (he : o.exactlyOne) :
    o.replace = false := by
  have h2 := PermOptions.count_set o he
  simp only [h] at h2
  cases hr : o.replace <;> cases hm : o.remove <;>
    simp [List.count_cons_self, List.count_cons, List.count_nil, hr, hm] at h2 ⊢ <;> omega

/-- [fs.op.permissions]/1: with `add` set, `remove` is not set. -/
theorem PermOptions.remove_eq_false_of_add (o : PermOptions) (h : o.add = true) (he : o.exactlyOne) :
    o.remove = false := by
  have h2 := PermOptions.count_set o he
  simp only [h] at h2
  cases hr : o.replace <;> cases hm : o.remove <;>
    simp [List.count_cons_self, List.count_cons, List.count_nil, hr, hm] at h2 ⊢ <;> omega

/-- [fs.op.permissions]/1: with `remove` set, `replace` is not set. -/
theorem PermOptions.replace_eq_false_of_remove (o : PermOptions) (h : o.remove = true) (he : o.exactlyOne) :
    o.replace = false := by
  have h2 := PermOptions.count_set o he
  simp only [h] at h2
  cases hr : o.replace <;> cases hm : o.add <;>
    simp [List.count_cons_self, List.count_cons, List.count_nil, hr, hm] at h2 ⊢ <;> omega

/-- [fs.op.permissions]/1: with `remove` set, `add` is not set. -/
theorem PermOptions.add_eq_false_of_remove (o : PermOptions) (h : o.remove = true) (he : o.exactlyOne) :
    o.add = false := by
  have h2 := PermOptions.count_set o he
  simp only [h] at h2
  cases hr : o.replace <;> cases hm : o.add <;>
    simp [List.count_cons_self, List.count_cons, List.count_nil, hr, hm] at h2 ⊢ <;> omega

/-- [fs.op.permissions]/3 (note: permissions are conceptually viewed as
bits): `add` combines the current bits with `prms`. -/
theorem resultingPerms_add (o : PermOptions) (prms cur : Perms) (h : o.add = true)
    (he : o.exactlyOne) : resultingPerms o prms cur = some (prms ||| cur) := by
  have hr := PermOptions.replace_eq_false_of_add o h he
  have hm := PermOptions.remove_eq_false_of_add o h he
  simp only [resultingPerms, he, reduceIte, hr, hm, h, reduceIte]
  rfl

/-- [fs.op.permissions]/3: `remove` clears the bits of `prms` from the
current ones. -/
theorem resultingPerms_remove (o : PermOptions) (prms cur : Perms) (h : o.remove = true)
    (he : o.exactlyOne) : resultingPerms o prms cur = some (cur &&& Perms.compl prms) := by
  have hr := PermOptions.replace_eq_false_of_remove o h he
  have ha := PermOptions.add_eq_false_of_remove o h he
  simp only [resultingPerms, he, reduceIte, hr, ha, h, reduceIte]
  rfl

/-- [fs.op.permissions]/3: `replace` yields `prms` itself. -/
theorem resultingPerms_replace (prms cur : Perms) :
    resultingPerms PermOptions.replaceOnly prms cur = some prms := by
  simp [PermOptions.replaceOnly, resultingPerms, PermOptions.exactlyOne]
#guard resultingPerms {} 0o400 0o600 = none
#guard resultingPerms { replace := true, nofollow := true } 0o400 0o600 = some 0o400

end PermOptions

/-! ## [fs.class.file.status]: class `file_status` -/

/-- `file_status` stores the type and permissions of a file
([fs.class.file.status.general]/2). -/
structure FileStatus where
  /-- `type()`. -/
  type : FileType := .none
  /-- `permissions()`; `perms::unknown` by default ([fs.file.status.cons]). -/
  permissions : Perms := Perms.unknown
  deriving Repr, DecidableEq, Inhabited

/-- `file_status(file_type ft, perms prms)`. -/
def FileStatus.mk' (ft : FileType) (prms : Perms := Perms.unknown) : FileStatus := ⟨ft, prms⟩

/-! ## [fs.filesystem.syn]: `space_info` -/

/-- `struct space_info` ([fs.filesystem.syn]/2). -/
structure SpaceInfo where
  capacity : Nat
  free : Nat
  available : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The POSIX `struct statvfs` members `space` uses ([fs.op.space]/2):
`f_blocks`, `f_bfree`, `f_bavail` and `f_frsize`; `none` when the value cannot
be determined. -/
structure Statvfs where
  frsize : Nat := 4096
  blocks : Option Nat := none
  bfree : Option Nat := none
  bavail : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

end CppStd.Iostreams.Part11
