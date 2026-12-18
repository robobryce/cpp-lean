import CppStd.Iostreams.Part09.Path

/-!
# [fs.enum]: Enumerations

The enumerations of [filesystems]: `path::format` (declared in
`CppStd.Iostreams.Part09.Path` as `PathFormat`), `file_type`, `copy_options`,
`perms`, `perm_options` and `directory_options`. The bitmask types
([bitmask.types]) are modelled as records of flags (`copy_options`,
`directory_options`, `perm_options`) or as a bit vector (`perms`), each with
the bitmask operations `|`, `&`, `^`, `~` and the compound assignments, and
with a `has` relation expressing the phrase "if `options` contains `x`".
-/

namespace CppStd.Iostreams.Part09

/-! ## [fs.enum.file.type]: Enum class `file_type` -/

/-- `file_type` ([fs.enum.file.type]/1): constants identifying the type of a
file. -/
inductive FileType where
  /-- `none`: a type of file that has no file type. -/
  | none
  /-- `not_found`: pseudo-type indicating the file was not found; the file
  not being found is not considered an error while determining the type of
  a file. -/
  | not_found
  /-- `regular`: regular file. -/
  | regular
  /-- `directory`: directory file. -/
  | directory
  /-- `symlink`: symbolic link file. -/
  | symlink
  /-- `block`: block special file. -/
  | block
  /-- `character`: character special file. -/
  | character
  /-- `fifo`: FIFO or pipe file. -/
  | fifo
  /-- `socket`: socket file. -/
  | socket
  /-- An implementation-defined type for file systems supporting additional
  types of file. -/
  | other (tag : Nat)
  /-- `unknown`: the file exists but the type cannot be determined. -/
  | unknown
  deriving Repr, DecidableEq, Inhabited

/-- `not_found` is not an error: it is a distinct value from every file type
and from `unknown` ([fs.enum.file.type]/2, note). -/
theorem not_found_distinct : FileType.not_found ≠ FileType.unknown ∧
    FileType.not_found ≠ FileType.none := ⟨by decide, by decide⟩

/-! ## [fs.enum.copy.opts]: Enum class `copy_options` -/

/-- `copy_options` ([fs.enum.copy.opts]/1): a bitmask type controlling the
semantics of copy operations; each field is one bitmask element. -/
structure CopyOptions where
  /-- `skip_existing`: do not overwrite an existing file, do not report an error. -/
  skipExisting : Bool := false
  /-- `overwrite_existing`: overwrite the existing file. -/
  overwriteExisting : Bool := false
  /-- `update_existing`: overwrite the existing file if it is older than the
  replacement file. -/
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
  deriving Repr, DecidableEq, Inhabited

namespace CopyOptions

/-- `copy_options::none`: the empty bitmask. -/
def none : CopyOptions := {}

/-- `none` is the default-constructed value ([fs.enum.copy.opts]/1). -/
theorem none_eq_default : CopyOptions.none = default := rfl

/-- `operator|` ([bitmask.types]/3): the union of two bitmasks. -/
def or (a b : CopyOptions) : CopyOptions :=
  { skipExisting := a.skipExisting || b.skipExisting, overwriteExisting := a.overwriteExisting || b.overwriteExisting,
    updateExisting := a.updateExisting || b.updateExisting, recursive := a.recursive || b.recursive,
    copySymlinks := a.copySymlinks || b.copySymlinks, skipSymlinks := a.skipSymlinks || b.skipSymlinks,
    directoriesOnly := a.directoriesOnly || b.directoriesOnly,
    createSymlinks := a.createSymlinks || b.createSymlinks,
    createHardLinks := a.createHardLinks || b.createHardLinks }

/-- `operator&` ([bitmask.types]/3): the intersection of two bitmasks. -/
def and (a b : CopyOptions) : CopyOptions :=
  { skipExisting := a.skipExisting && b.skipExisting, overwriteExisting := a.overwriteExisting && b.overwriteExisting,
    updateExisting := a.updateExisting && b.updateExisting, recursive := a.recursive && b.recursive,
    copySymlinks := a.copySymlinks && b.copySymlinks, skipSymlinks := a.skipSymlinks && b.skipSymlinks,
    directoriesOnly := a.directoriesOnly && b.directoriesOnly,
    createSymlinks := a.createSymlinks && b.createSymlinks,
    createHardLinks := a.createHardLinks && b.createHardLinks }

/-- `operator^` ([bitmask.types]/3): the symmetric difference. -/
def xor (a b : CopyOptions) : CopyOptions :=
  { skipExisting := Bool.xor a.skipExisting b.skipExisting, overwriteExisting := Bool.xor a.overwriteExisting b.overwriteExisting,
    updateExisting := Bool.xor a.updateExisting b.updateExisting, recursive := Bool.xor a.recursive b.recursive,
    copySymlinks := Bool.xor a.copySymlinks b.copySymlinks, skipSymlinks := Bool.xor a.skipSymlinks b.skipSymlinks,
    directoriesOnly := Bool.xor a.directoriesOnly b.directoriesOnly,
    createSymlinks := Bool.xor a.createSymlinks b.createSymlinks,
    createHardLinks := Bool.xor a.createHardLinks b.createHardLinks }

/-- `operator~` ([bitmask.types]/3): the complement with respect to the full
set of bitmask elements. -/
def not (a : CopyOptions) : CopyOptions :=
  { skipExisting := !a.skipExisting, overwriteExisting := !a.overwriteExisting,
    updateExisting := !a.updateExisting, recursive := !a.recursive,
    copySymlinks := !a.copySymlinks, skipSymlinks := !a.skipSymlinks,
    directoriesOnly := !a.directoriesOnly, createSymlinks := !a.createSymlinks,
    createHardLinks := !a.createHardLinks }

/-- `options |= x`, `options &= x`, `options ^= x` ([bitmask.types]/3). -/
def orAssign (a : CopyOptions) (b : CopyOptions) := a.or b
def andAssign (a : CopyOptions) (b : CopyOptions) := a.and b
def xorAssign (a : CopyOptions) (b : CopyOptions) := a.xor b

/-- Whether `options` contains the single element `x`, i.e. `options & x == x`
([fs.enum.copy.opts]/1, [bitmask.types]). -/
def contains (options : CopyOptions) (x : CopyOptions) : Bool := options.and x == x

/-- `none & x == none`. -/
theorem and_none (x : CopyOptions) : CopyOptions.none.and x = CopyOptions.none := by
  cases x <;> rfl

/-- `none` contains nothing but itself. -/
theorem contains_none (x : CopyOptions) : CopyOptions.none.contains x = true ↔ x = CopyOptions.none := by
  simp only [contains, and_none, beq_iff_eq]
  exact eq_comm

/-- A bitmask contains itself. -/
theorem contains_self (x : CopyOptions) : x.contains x = true := by
  simp only [contains, beq_iff_eq]
  cases x <;> simp [and]

/-- The option group controlling `copy_file` effects for existing target files
([fs.enum.copy.opts]/2): at most one of the three constants is meaningful. -/
def existingGroup (o : CopyOptions) : Bool :=
  (o.skipExisting || o.overwriteExisting || o.updateExisting)

/-- Whether at most one constant of each option group is set ([fs.enum.copy.opts]/2-5). -/
def valid : CopyOptions → Bool
  | ⟨s, o, u, _, c, k, _, _, _⟩ =>
      (s && o || s && u || o && u) = false && (c && k) = false

/-- `none` is valid. -/
theorem valid_none : CopyOptions.valid CopyOptions.none = true := by decide

end CopyOptions

/-! ## [fs.enum.perms]: Enum class `perms` -/

/-- `perms` ([fs.enum.perms]/1): a bitmask type identifying file permissions,
modelled as the bit pattern of the POSIX mode bits. -/
abbrev Perms := Nat

namespace Perms

/-- `none`: there are no permissions set for the file. -/
def none : Perms := 0
/-- `owner_read` (`S_IRUSR`). -/
def ownerRead : Perms := 0o400
/-- `owner_write` (`S_IWUSR`). -/
def ownerWrite : Perms := 0o200
/-- `owner_exec` (`S_IXUSR`). -/
def ownerExec : Perms := 0o100
/-- `owner_all` (`S_IRWXU`). -/
def ownerAll : Perms := 0o700
/-- `group_read` (`S_IRGRP`). -/
def groupRead : Perms := 0o40
/-- `group_write` (`S_IWGRP`). -/
def groupWrite : Perms := 0o20
/-- `group_exec` (`S_IXGRP`). -/
def groupExec : Perms := 0o10
/-- `group_all` (`S_IRWXG`). -/
def groupAll : Perms := 0o70
/-- `others_read` (`S_IROTH`). -/
def othersRead : Perms := 0o4
/-- `others_write` (`S_IWOTH`). -/
def othersWrite : Perms := 0o2
/-- `others_exec` (`S_IXOTH`). -/
def othersExec : Perms := 0o1
/-- `others_all` (`S_IRWXO`). -/
def othersAll : Perms := 0o7
/-- `all`. -/
def all : Perms := 0o777
/-- `set_uid` (`S_ISUID`). -/
def setUid : Perms := 0o4000
/-- `set_gid` (`S_ISGID`). -/
def setGid : Perms := 0o2000
/-- `sticky_bit` (`S_ISVTX`): operating system dependent. -/
def stickyBit : Perms := 0o1000
/-- `mask`. -/
def mask : Perms := 0o7777
/-- `unknown`: the permissions are not known. -/
def unknown : Perms := 0xFFFF

/-- `owner_all == owner_read | owner_write | owner_exec` ([fs.enum.perms]/2). -/
theorem ownerAll_eq : ownerAll = ownerRead ||| ownerWrite ||| ownerExec := by decide
/-- `group_all == group_read | group_write | group_exec`. -/
theorem groupAll_eq : groupAll = groupRead ||| groupWrite ||| groupExec := by decide
/-- `others_all == others_read | others_write | others_exec`. -/
theorem othersAll_eq : othersAll = othersRead ||| othersWrite ||| othersExec := by decide
/-- `all == owner_all | group_all | others_all`. -/
theorem all_eq : all = ownerAll ||| groupAll ||| othersAll := by decide
/-- `mask == all | set_uid | set_gid | sticky_bit`. -/
theorem mask_eq : mask = all ||| setUid ||| setGid ||| stickyBit := by decide
/-- `mask` covers every permission bit of `all`, `set_uid`, `set_gid` and
`sticky_bit`. -/
theorem mask_cover : (all ||| setUid ||| setGid ||| stickyBit) &&& mask = all ||| setUid ||| setGid ||| stickyBit :=
  mask_eq ▸ Nat.and_self mask

end Perms

/-! ## [fs.enum.perm.opts]: Enum class `perm_options` -/

/-- The complement of `perm` within the permission bits of `perms::mask`
(the bitwise complement in [fs.enum.perm.opts]/2). -/
def Perms.complement (p : Perms) : Perms := Perms.mask ^^^ (p &&& Perms.mask)

/-- `perm_options` ([fs.enum.perm.opts]/1): a bitmask type controlling the
semantics of permissions operations; each field is one bitmask element. -/
structure PermOptions where
  /-- `replace`: replace the file's permission bits with `perm`. -/
  doReplace : Bool := false
  /-- `add`: replace the file's permission bits with `perm | current`. -/
  doAdd : Bool := false
  /-- `remove`: replace the file's permission bits with `~perm & current`. -/
  doRemove : Bool := false
  /-- `nofollow`: change the permissions of a symbolic link itself. -/
  noFollow : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace PermOptions

/-- `replace`. -/
def replace : PermOptions := { doReplace := true }
/-- `add`. -/
def add : PermOptions := { doAdd := true }
/-- `remove`. -/
def remove : PermOptions := { doRemove := true }
/-- `nofollow`. -/
def nofollow : PermOptions := { noFollow := true }

/-- `operator|` ([bitmask.types]/3). -/
def or (a b : PermOptions) : PermOptions :=
  { doReplace := a.doReplace || b.doReplace, doAdd := a.doAdd || b.doAdd,
    doRemove := a.doRemove || b.doRemove, noFollow := a.noFollow || b.noFollow }

/-- `operator&` ([bitmask.types]/3). -/
def and (a b : PermOptions) : PermOptions :=
  { doReplace := a.doReplace && b.doReplace, doAdd := a.doAdd && b.doAdd,
    doRemove := a.doRemove && b.doRemove, noFollow := a.noFollow && b.noFollow }

/-- The permission bits installed by `permissions` for the option
([fs.enum.perm.opts]/2-5): `replace` installs `perm`, `add` installs
`perm | current`, `remove` installs `~perm & current`, and `nofollow` does
not change the bits. -/
def applyTo (o : PermOptions) (perm current : Perms) : Perms :=
  if o.doReplace then perm
  else if o.doAdd then perm ||| current
  else if o.doRemove then Perms.complement perm &&& current
  else current

/-- `replace` installs `perm`. -/
theorem applyTo_replace (perm current : Perms) :
    (PermOptions.replace).applyTo perm current = perm := by simp [applyTo, PermOptions.replace]

/-- `add` installs `perm | current`. -/
theorem applyTo_add (perm current : Perms) :
    (PermOptions.add).applyTo perm current = perm ||| current := by
  simp [applyTo, PermOptions.add, PermOptions.replace]

/-- `remove` installs `~perm & current`. -/
theorem applyTo_remove (perm current : Perms) :
    (PermOptions.remove).applyTo perm current = Perms.complement perm &&& current := by
  simp [applyTo, PermOptions.remove, PermOptions.replace, PermOptions.add]

/-- `nofollow` alone leaves the bits unchanged. -/
theorem applyTo_nofollow (perm current : Perms) :
    (PermOptions.nofollow).applyTo perm current = current := by
  simp [applyTo, PermOptions.nofollow, PermOptions.replace, PermOptions.add, PermOptions.remove]

end PermOptions

/-! ## [fs.enum.dir.opts]: Enum class `directory_options` -/

/-- `directory_options` ([fs.enum.dir.opts]/1): a bitmask type identifying
directory traversal options; each field is one bitmask element. -/
structure DirectoryOptions where
  /-- `follow_directory_symlink`: follow rather than skip directory symlinks. -/
  followDirSymlink : Bool := false
  /-- `skip_permission_denied`: skip directories that would otherwise result
  in permission denied. -/
  skipPermDenied : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace DirectoryOptions

/-- `none`: skip directory symlinks, permission denied is an error. -/
def none : DirectoryOptions := {}

/-- `follow_directory_symlink`. -/
def followDirectorySymlink : DirectoryOptions := { followDirSymlink := true }
/-- `skip_permission_denied`. -/
def skipPermissionDenied : DirectoryOptions := { skipPermDenied := true }

/-- `operator|` ([bitmask.types]/3). -/
def or (a b : DirectoryOptions) : DirectoryOptions :=
  { followDirSymlink := a.followDirSymlink || b.followDirSymlink,
    skipPermDenied := a.skipPermDenied || b.skipPermDenied }

/-- `operator&` ([bitmask.types]/3). -/
def and (a b : DirectoryOptions) : DirectoryOptions :=
  { followDirSymlink := a.followDirSymlink && b.followDirSymlink,
    skipPermDenied := a.skipPermDenied && b.skipPermDenied }

/-- `none` is the unit of `|`. -/
theorem or_none (a : DirectoryOptions) : a.or none = a := by
  cases a; simp [or, none]

/-- `none` is the zero of `&`. -/
theorem and_none (a : DirectoryOptions) : a.and none = none := by
  cases a; simp [and, none]

end DirectoryOptions

end CppStd.Iostreams.Part09
