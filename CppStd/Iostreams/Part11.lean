/-
  Copyright (c) 2026 The C++ Standard Formalization Contributors.
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
/-
  # [fs.op.funcs] Filesystem operation functions and [c.files] C library files

  Unit `iostreams-11`: [iostreams.tex] lines 17131–19158 of the C++ working
  draft, i.e. the operation functions of the Filesystems library
  ([fs.op.funcs], [fs.op.funcs.general] through [fs.op.weakly.canonical]) and
  the end of the C library files clause ([c.files]: [cstdio.syn],
  [cinttypes.syn] and [cinttypes]).

  ## Structure

  The module is a pure re-export; the content lives in the helper modules
  under `CppStd/Iostreams/Part11/`, each of which states the draft's rules in
  the namespace `CppStd.Iostreams.Part11`:

  * `Types.lean` — the enumerations and option types the operations use:
    `FileType` ([fs.enum.file.type]), `Perms` ([fs.enum.perms]),
    `CopyOptions` ([fs.enum.copy.opts]), `PermOptions` ([fs.enum.perm.opts]),
    `FileStatus` ([fs.class.file.status]), `SpaceInfo` ([fs.class.space]),
    `Impl` ([fs.conform.os], [fs.impl]), the `Statvfs` record.
  * `Path.lean` — lexical pathname operations ([fs.class.path]): `Path`,
    `PathOS` ([fs.os], [fs.fs.os.pathname]), `isAbsolute`, `append`,
    `lexicallyNormal` ([fs.path.normalize]), `lexicallyRelative` /
    `lexicallyProximate` ([fs.path.lexically.relative]).
  * `Errors.lean` — error reporting ([fs.err.report], [fs.err.exception]):
    `OSErr`, `ErrorCode`, `FileSystemError`, the `Outcome` monad and the
    `ecOverload` / `throwingOverload` derivations with their correctness
    lemmas.
  * `FileSystem.lean` — the abstract filesystem state ([fs.class.directory_entry],
    [fs.op.status]): `Node`, `FS`, pathname resolution following and not
    following symbolic links ([fs.op.status], [fs.op.symlink.status],
    [fs.op.canonical]), directory lookup/update lemmas, and the POSIX
    primitives ([fs.op.funcs.general]/2 "as if by POSIX") the operations are
    specified in terms of.
  * `OpsStatus.lean` — `status`, `symlink_status`, `exists`, `equivalent`,
    `file_size`, `hard_link_count`, `is_*` functions.
  * `OpsPath.lean` — `absolute`, `canonical`, `weakly_canonical`, `relative`,
    `proximate`, `current_path`, `temp_directory_path`, `read_symlink`.
  * `OpsCreate.lean` — `create_directory`, `create_directories`,
    `create_symlink`, `create_directory_symlink`, `create_hard_link`,
    `copy_symlink`.
  * `OpsFile.lean` — `copy`, `copy_file`, `remove`, `remove_all`, `rename`,
    `resize_file`, `permissions`, `last_write_time`, `space`, `is_empty`.
  * `CFiles.lean` — [cinttypes.syn]: `imaxdiv_t`, `imaxabs`, `imaxdiv`,
    `strtoimax`, `strtoumax`, `wcstoimax`, `wcstoumax`, and the [cinttypes]
    changes relative to the C header.
  * `CStdio.lean` — [cstdio.syn]: `FILE`, `fpos_t`, the macros as an
    implementation record, and the C stream functions (character I/O,
    positioning, buffering, formatted I/O) with the [cstdio.syn]/3–6 rules.
-/
import CppStd.Core
import CppStd.Iostreams.Part11.Types
import CppStd.Iostreams.Part11.Path
import CppStd.Iostreams.Part11.Errors
import CppStd.Iostreams.Part11.FileSystem
import CppStd.Iostreams.Part11.OpsStatus
import CppStd.Iostreams.Part11.OpsPath
import CppStd.Iostreams.Part11.OpsCreate
import CppStd.Iostreams.Part11.OpsFile
import CppStd.Iostreams.Part11.CFiles
import CppStd.Iostreams.Part11.Remarks
import CppStd.Iostreams.Part11.Notes
import CppStd.Iostreams.Part11.CStdio

namespace CppStd.Iostreams.Part11

/-! ## [fs.op.funcs.general] General -/

/-- [fs.op.funcs.general]/1: the filesystem operation functions are the
functions of [fs.op.absolute] … [fs.op.weakly_canonical]. This list records
the subclause label of each operation together with the name of its `Outcome`
core function (or, for the generic `is_*` functions, the family of overloads);
every operation is given as a core function modelling the "as if by POSIX"
effects, with the `error_code` and throwing overloads derived from it
([fs.err.report]). -/
def operationFunctions : List (String × String) :=
  [ ("fs.op.absolute", "absoluteCore"), ("fs.op.canonical", "canonicalCore"),
    ("fs.op.copy", "copyCore"), ("fs.op.copy.file", "copyFileCore"),
    ("fs.op.copy.symlink", "copySymlinkCore"), ("fs.op.create.directories", "createDirectoriesCore"),
    ("fs.op.create.directory", "createDirectoryCore"),
    ("fs.op.create.dir.symlk", "createDirectorySymlinkCore"),
    ("fs.op.create.hard.lk", "createHardLinkCore"), ("fs.op.create.symlink", "createSymlinkCore"),
    ("fs.op.current.path", "currentPathEc / currentPathSetCore"), ("fs.op.equivalent", "equivalentCore"),
    ("fs.op.exists", "existsCore"), ("fs.op.file.size", "fileSizeCore"),
    ("fs.op.hard.lk.ct", "hardLinkCountCore"), ("fs.op.is.block.file", "isBlockFileEc"),
    ("fs.op.is.char.file", "isCharacterFileEc"), ("fs.op.is.directory", "isDirectoryEc"),
    ("fs.op.is.empty", "isEmptyCore"), ("fs.op.is.fifo", "isFifoEc"), ("fs.op.is.other", "isOtherEc"),
    ("fs.op.is.regular.file", "isRegularFileEc"), ("fs.op.is.socket", "isSocketEc"),
    ("fs.op.is.symlink", "isSymlinkEc"), ("fs.op.last.write.time", "lastWriteTimeCore / setLastWriteTimeCore"),
    ("fs.op.permissions", "permissionsCore"), ("fs.op.proximate", "proximateCore"),
    ("fs.op.read.symlink", "readSymlinkCore"), ("fs.op.relative", "relativeCore"),
    ("fs.op.remove", "removeCore"), ("fs.op.remove.all", "removeAllCore"),
    ("fs.op.rename", "renameCore"), ("fs.op.resize.file", "resizeFileCore"),
    ("fs.op.space", "spaceCore"), ("fs.op.status", "statusEc"), ("fs.op.status.known", "statusKnown"),
    ("fs.op.symlink.status", "symlinkStatusEc"), ("fs.op.temp.dir.path", "tempDirectoryPathCore"),
    ("fs.op.weakly.canonical", "weaklyCanonicalCore") ]

-- [fs.op.funcs.general]/1 (the draft's list of operations): there are 39
-- operation functions in [fs.op.funcs], from `absolute` to `weakly_canonical`.
#guard operationFunctions.length = 39

-- [fs.op.funcs.general]/2: "The functions in this subclause report errors as
-- described in [fs.err.report]." Every core function returns an `Outcome FS α`
-- (see `Errors.lean`), and the `error_code` and throwing overloads are derived
-- from it by `ecOverload` / `throwingOverload`, whose `_ok` and `_err` lemmas
-- state the two error-reporting forms.

end CppStd.Iostreams.Part11
