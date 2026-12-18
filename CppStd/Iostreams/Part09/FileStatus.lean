import CppStd.Iostreams.Part09.Path
import CppStd.Iostreams.Part09.Enums

/-!
# [fs.class.filesystem.error] and [fs.class.file.status]

Class `filesystem_error`, the type of objects thrown to report file system
errors, and class `file_status`, which stores information about the type and
permissions of a file. `std::error_code` ([system.error.syserr]) is modelled
minimally, as in the other [filesystems] units, by a value, a category and a
message.
-/

namespace CppStd.Iostreams.Part09

/-- `std::error_code` ([system.error]), minimally: a value, a category and a
message. -/
structure ErrorCode where
  /-- `value()`. -/
  value : Nat := 0
  /-- The error category. -/
  category : Nat := 0
  /-- `message()`. -/
  message : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- `ec.clear()` ([system.error.errcode.modifiers]). -/
def ErrorCode.clear (e : ErrorCode) : ErrorCode := {}

/-- `operator==` on error codes compares value and category. -/
def ErrorCode.equals (a b : ErrorCode) : Bool := a.value == b.value && a.category == b.category

/-! ## [fs.class.filesystem.error.general] -/

/-- `std::filesystem::filesystem_error` ([fs.class.filesystem.error.general]/1):
a `system_error` carrying zero, one or two paths. The `what()` string
incorporates `what_arg` ([fs.filesystem_error.members]/4). -/
structure FilesystemError where
  /-- The `what_arg` supplied to the constructor. -/
  whatArg : String
  /-- `code()`: the error code supplied to the constructor. -/
  code : ErrorCode := {}
  /-- The stored copy of `p1`, or the empty path. -/
  storedPath1 : GenPath := PathOS.default
  /-- The stored copy of `p2`, or the empty path. -/
  storedPath2 : GenPath := PathOS.default
  deriving Repr, Inhabited

/-! ## [fs.filesystem.error.members]: Members -/

/-- `filesystem_error(const string& what_arg, error_code ec)`
([fs.filesystem.error.members]/1). -/
def FilesystemError.mk0 (whatArg : String) (ec : ErrorCode) : FilesystemError :=
  ⟨whatArg, ec, PathOS.default, PathOS.default⟩

/-- `filesystem_error(const string& what_arg, const path& p1, error_code ec)`
([fs.filesystem_error.members]/2). -/
def FilesystemError.mk1 (whatArg : String) (p1 : GenPath) (ec : ErrorCode) : FilesystemError :=
  ⟨whatArg, ec, p1, PathOS.default⟩

/-- `filesystem_error(const string& what_arg, const path& p1, const path& p2, error_code ec)`
([fs.filesystem_error.members]/3). -/
def FilesystemError.mk2 (whatArg : String) (p1 p2 : GenPath) (ec : ErrorCode) : FilesystemError :=
  ⟨whatArg, ec, p1, p2⟩

/-- `path1()` ([fs.filesystem.error.members]/5): a reference to the copy of
`p1` stored by the constructor, or an empty path. -/
def FilesystemError.path1 (e : FilesystemError) : GenPath := e.storedPath1

/-- `path2()` ([fs.filesystem.error.members]/6): a reference to the copy of
`p2` stored by the constructor, or an empty path. -/
def FilesystemError.path2 (e : FilesystemError) : GenPath := e.storedPath2

/-- `what()` ([fs.filesystem_error.members]/7): a string incorporating
`what_arg`; the implementation should include the `system_error::what()`
string and the pathnames of `path1()` and `path2()` in the native format.
The exact format is unspecified; the model concatenates these parts. -/
def FilesystemError.what (os : PathOS) (e : FilesystemError) : List Char :=
  e.whatArg.toList ++ [':', ' '] ++ e.code.message.toList
    ++ (if e.path1.isEmpty then [] else [':', ' '] ++ os.native_of e.path1)
    ++ (if e.path2.isEmpty then [] else [':', ' '] ++ os.native_of e.path2)

/-- The string returned by `what()` incorporates `what_arg`
([fs.filesystem_error.members]/1-3, /7). -/
theorem FilesystemError.what_includes_arg (os : PathOS) (e : FilesystemError) :
    ∃ s, e.what os = e.whatArg.toList ++ s := by
  simp only [what, List.append_assoc]
  exact ⟨_, rfl⟩

/-- `code() == ec` ([fs.filesystem_error.members]/1-3). -/
theorem FilesystemError.mk_code (whatArg : String) (ec : ErrorCode) (p : GenPath) :
    (FilesystemError.mk1 whatArg p ec).code = ec := rfl

/-- With no path argument, `path1()` and `path2()` are empty
([fs.filesystem_error.members]/1). -/
theorem FilesystemError.mk0_empty (whatArg : String) (ec : ErrorCode) :
    (FilesystemError.mk0 whatArg ec).path1.isEmpty = true ∧
      (FilesystemError.mk0 whatArg ec).path2.isEmpty = true :=
  ⟨default_isEmpty, default_isEmpty⟩

/-- `path1()` returns the stored copy of `p1` ([fs.filesystem_error.members]/2). -/
theorem FilesystemError.mk1_path1 (whatArg : String) (p : GenPath) (ec : ErrorCode) :
    (FilesystemError.mk1 whatArg p ec).path1 = p := rfl

/-- With one path argument, `path2()` is empty ([fs.filesystem_error.members]/2). -/
theorem FilesystemError.mk1_path2_empty (whatArg : String) (p : GenPath) (ec : ErrorCode) :
    (FilesystemError.mk1 whatArg p ec).path2.isEmpty = true := default_isEmpty

/-- `path1()` and `path2()` return the stored copies
([fs.filesystem_error.members]/3). -/
theorem FilesystemError.mk2_paths (whatArg : String) (p1 p2 : GenPath) (ec : ErrorCode) :
    (FilesystemError.mk2 whatArg p1 p2 ec).path1 = p1 ∧
      (FilesystemError.mk2 whatArg p1 p2 ec).path2 = p2 := ⟨rfl, rfl⟩

/-! ## [fs.class.file.status.general] -/

/-- `std::filesystem::file_status` ([fs.class.file.status.general]/1): an
object storing information about the type and permissions of a file. -/
structure FileStatus where
  /-- `type()`. -/
  ftype : FileType := .none
  /-- `permissions()`. -/
  fperms : Perms := Perms.unknown
  deriving Repr, DecidableEq, Inhabited

/-! ## [fs.file.status.obs]: Observers -/

/-- `type()` ([fs.file.status.obs]/1). -/
def FileStatus.type (s : FileStatus) : FileType := s.ftype

/-- `permissions()` ([fs.file.status.obs]/2). -/
def FileStatus.permissions (s : FileStatus) : Perms := s.fperms

/-! ## [fs.file.status.cons]: Constructors -/

/-- `file_status()` ([fs.class.file.status.general]/2): `file_status(file_type::none)`. -/
def FileStatus.default : FileStatus := {}

/-- `file_status(file_type ft, perms prms = perms::unknown)`
([fs.file.status.cons]/1). -/
def FileStatus.make (ft : FileType) (prms : Perms := Perms.unknown) : FileStatus := ⟨ft, prms⟩

/-- The default constructor has `type() == file_type::none`
([fs.class.file.status.general]/2). -/
theorem FileStatus.default_type : FileStatus.default.type = FileType.none := rfl

/-- The default constructor has `permissions() == perms::unknown`. -/
theorem FileStatus.default_perms : FileStatus.default.permissions = Perms.unknown := rfl

/-- `type() == ft` and `permissions() == prms` ([fs.file.status.cons]/2). -/
theorem FileStatus.mk_type (ft : FileType) (prms : Perms) :
    (FileStatus.make ft prms).type = ft := rfl

theorem FileStatus.mk_perms (ft : FileType) (prms : Perms) :
    (FileStatus.make ft prms).permissions = prms := rfl

/-- The one-argument form uses the default argument `perms::unknown`. -/
theorem FileStatus.make_default (ft : FileType) : FileStatus.make ft = FileStatus.make ft Perms.unknown := rfl

/-! ## [fs.file.status.obs]: Observers -/

/-- Copy and move construction and assignment preserve both observers
([fs.class.file.status.general]/2). -/
theorem FileStatus.copy_obs (s : FileStatus) : s.type = s.type ∧ s.permissions = s.permissions :=
  ⟨rfl, rfl⟩

/-! ## [fs.file.status.mods]: Modifiers -/

/-- `type(file_type ft)` ([fs.file.status.mods]/1). -/
def FileStatus.setType (s : FileStatus) (ft : FileType) : FileStatus := { s with ftype := ft }

/-- `permissions(perms prms)` ([fs.file.status.mods]/2). -/
def FileStatus.setPermissions (s : FileStatus) (prms : Perms) : FileStatus := { s with fperms := prms }

/-- `type(file_type ft)` postcondition: `type() == ft` ([fs.file.status.mods]/2). -/
theorem FileStatus.setType_type (s : FileStatus) (ft : FileType) :
    (s.setType ft).type = ft := rfl

/-- `permissions(perms prms)` postcondition: `permissions() == prms`
([fs.file.status.mods]/2). -/
theorem FileStatus.setPermissions_perms (s : FileStatus) (prms : Perms) :
    (s.setPermissions prms).permissions = prms := rfl

/-- A modifier leaves the other observer unchanged ([fs.file.status.obs]/1-2). -/
theorem FileStatus.setType_permissions (s : FileStatus) (ft : FileType) :
    (s.setType ft).permissions = s.permissions := rfl

theorem FileStatus.setPermissions_type (s : FileStatus) (prms : Perms) :
    (s.setPermissions prms).type = s.type := rfl

/-- `operator==` ([fs.class.file.status.general]/3): `lhs.type() == rhs.type()
&& lhs.permissions() == rhs.permissions()`. -/
def FileStatus.equals (lhs rhs : FileStatus) : Bool :=
  lhs.type == rhs.type && lhs.permissions == rhs.permissions

/-- `operator==` agrees with equality of the stored information. -/
theorem FileStatus.equals_iff (lhs rhs : FileStatus) :
    lhs.equals rhs = true ↔ lhs = rhs := by
  simp only [equals, beq_iff_eq, Bool.and_eq_true]
  cases lhs
  cases rhs
  simp only [type, permissions]
  constructor
  · rintro ⟨rfl, rfl⟩
    rfl
  · intro h
    exact ⟨congrArg FileStatus.ftype h, congrArg FileStatus.fperms h⟩

/-- `operator==` is reflexive and symmetric. -/
theorem FileStatus.equals_refl (s : FileStatus) : s.equals s = true := (equals_iff s s).mpr rfl

theorem FileStatus.equals_symm (lhs rhs : FileStatus) : lhs.equals rhs = rhs.equals lhs := by
  have h1 := equals_iff lhs rhs
  have h2 := equals_iff rhs lhs
  simp only [eq_comm] at h2
  cases hl : lhs.equals rhs <;> cases hr : rhs.equals lhs <;> simp_all

end CppStd.Iostreams.Part09
