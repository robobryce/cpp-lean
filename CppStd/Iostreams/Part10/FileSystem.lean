import CppStd.Iostreams.Part10.Common

/-!
# The file system the directory iterators operate on

[fs.op.funcs] defines the query functions the `directory_entry` observers and
the iterators call (`status`, `symlink_status`, `file_size`,
`hard_link_count`, `last_write_time`). They are modelled here as total
functions on an in-memory file system: a list of files (path and attributes)
and a set of paths for which the underlying API reports "permission denied".
Where the draft leaves the result implementation-defined, the choice is a
field of `Impl`.
-/

namespace CppStd.Iostreams.Part10

/-- A file and the attributes the POSIX `stat` class reports for it. -/
structure FileNode where
  /-- `st_mode` file type. -/
  kind : FileType := .regular
  /-- `st_size`. -/
  size : Uintmax := 0
  /-- `st_nlink`. -/
  hardLinks : Uintmax := 1
  /-- `st_mtime`, as a count of ticks of the file clock. -/
  writeTime : FileTime := 0
  /-- `st_mode` permission bits. -/
  perms : Perms := 0
  /-- The target of a symbolic link, if the file is one. -/
  target : Option Path := none
  deriving Repr, DecidableEq, Inhabited

/-- An in-memory file system: the files that exist and the paths for which
the underlying API reports "permission denied". -/
structure FileSystem where
  /-- The existing files. -/
  nodes : List (Path × FileNode) := []
  /-- Paths whose access is denied. -/
  denied : List Path := []
  deriving Repr, DecidableEq, Inhabited

/-- Implementation-defined choices of [fs.class.directory.entry],
[fs.class.directory.iterator] and [fs.op.funcs]. -/
structure Impl where
  /-- [fs.class.directory.iterator.general]/1: the directory-like file types
  that a `directory_iterator` can iterate. -/
  directoryLike : FileType → Bool
  /-- A directory is directory-like. -/
  directoryLike_directory : directoryLike .directory = true
  /-- [fs.op.file.size]/2: `file_size` of a file that is not regular. -/
  fileSizeOfNonRegular : FileNode → Uintmax
  /-- [fs.class.directory.entry.general]/2: the attributes the implementation
  caches during directory iteration and `refresh()`. -/
  caches : AttrSet
  /-- The error code reported for "permission denied" (POSIX `EACCES`). -/
  accessDenied : ErrorCode
  accessDenied_isError : accessDenied.value ≠ 0
  /-- The error code reported for a path that does not exist (POSIX `ENOENT`). -/
  noSuchFile : ErrorCode
  noSuchFile_isError : noSuchFile.value ≠ 0
  /-- The error code reported for iterating a non-directory (POSIX `ENOTDIR`). -/
  notDirectory : ErrorCode
  notDirectory_isError : notDirectory.value ≠ 0
  /-- The limit on symbolic links followed while resolving a path (POSIX
  `SYMLOOP_MAX`); exceeding it is an error. -/
  maxSymbolicLinks : Nat := 8
  /-- Width of `uintmax_t`. -/
  uintmaxBits : Nat := 64

/-- An implementation together with the file system it operates on. -/
structure Ctx where
  impl : Impl
  fs : FileSystem

namespace FileSystem

/-- The node stored at `p`, if any (no symbolic links followed). -/
def lookup (fs : FileSystem) (p : Path) : Option FileNode := fs.nodes.lookup p

/-- Whether the underlying API reports "permission denied" for `p`. -/
def isDenied (fs : FileSystem) (p : Path) : Bool := fs.denied.contains p

/-- One step of resolving a path: `acc` is a resolved prefix (contains no
symbolic links), `remaining` the elements still to append. Following a link
consumes one unit of `fuel`; `none` is returned when an element does not
exist or the fuel runs out. -/
def resolveAux (fs : FileSystem) : Nat → Path → List String → Option Path
  | 0, _, _ => none
  | _ + 1, acc, [] => some acc
  | fuel + 1, acc, c :: rest =>
    let q := acc.append ⟨false, [c]⟩
    match fs.lookup q with
    | none => none
    | some n =>
      match n.target with
      | none => resolveAux fs fuel q rest
      | some t =>
        resolveAux fs fuel (if t.absolute then ⟨true, []⟩ else acc) (t.components ++ rest)
termination_by fuel => fuel

/-- `path p resolves to`: follows the symbolic links among the elements of
`p` ([fs.class.path], [fs.op.status] "as if by POSIX stat"). `none` if some
element does not exist or too many links are followed. -/
def resolve (fs : FileSystem) (i : Impl) (p : Path) : Option Path :=
  resolveAux fs (p.components.length + i.maxSymbolicLinks) ⟨p.absolute, []⟩ p.components

/-- The node `p` resolves to, with its resolved path. Reports an error if
access to `p` is denied. -/
def nodeOf (fs : FileSystem) (i : Impl) (p : Path) : EcResult (Option (Path × FileNode)) :=
  if fs.isDenied p then Except.error i.accessDenied
  else
    match fs.resolve i p with
    | none => Except.ok none
    | some q => Except.ok ((fs.lookup q).map (q, ·))

/-- The names in the directory `q` as POSIX `readdir` reports them: the
current and parent directory, then the names of the files directly in `q`. -/
def readdir (fs : FileSystem) (q : Path) : List String :=
  "." :: ".." :: fs.nodes.filterMap fun (r, _) =>
    if r.hasFilename && r.parentPath = q then some r.filename else none

/-- The names of the files directly in the directory `q`. -/
def childNames (fs : FileSystem) (q : Path) : List String :=
  (fs.readdir q).filter fun n => n != "." && n != ".."

/-- The nodes in `fs` with duplicate paths, used to state that a file system
is well-formed. -/
def duplicatePaths (fs : FileSystem) : List Path :=
  (fs.nodes.map Prod.fst).filter fun p => (fs.nodes.map Prod.fst).count p > 1

end FileSystem

/-! ## The query functions of [fs.op.funcs], `error_code` overloads -/

namespace Ctx

/-- `status(p, ec)` ([fs.op.status]/5): the attributes of the file `p`
resolves to; `not_found` if it does not exist. -/
def status (k : Ctx) (p : Path) : EcResult FileStatus :=
  match k.fs.nodeOf k.impl p with
  | Except.error ec => Except.error ec
  | Except.ok none => Except.ok ⟨.notFound, 0⟩
  | Except.ok (some (_, n)) => Except.ok ⟨n.kind, n.perms⟩

/-- `symlink_status(p, ec)` ([fs.op.symlink.status]): like `status` but a
symbolic link is itself the file whose status is reported. -/
def symlinkStatus (k : Ctx) (p : Path) : EcResult FileStatus :=
  if k.fs.isDenied p then Except.error k.impl.accessDenied
  else
    match k.fs.lookup p with
    | none => Except.ok ⟨.notFound, 0⟩
    | some n => Except.ok ⟨n.kind, n.perms⟩

/-- `file_size(p, ec)` ([fs.op.file.size]/2): an error if `p` does not exist;
otherwise the size of a regular file and the implementation-defined value
for other files. -/
def fileSize (k : Ctx) (p : Path) : EcResult Uintmax :=
  match k.fs.nodeOf k.impl p with
  | Except.error ec => Except.error ec
  | Except.ok none => Except.error k.impl.noSuchFile
  | Except.ok (some (_, n)) =>
    Except.ok (if n.kind == .regular then n.size else k.impl.fileSizeOfNonRegular n)

/-- `hard_link_count(p, ec)` ([fs.op.hard.lk.ct]): an error if `p` does not
exist. -/
def hardLinkCount (k : Ctx) (p : Path) : EcResult Uintmax :=
  match k.fs.nodeOf k.impl p with
  | Except.error ec => Except.error ec
  | Except.ok none => Except.error k.impl.noSuchFile
  | Except.ok (some (_, n)) => Except.ok n.hardLinks

/-- `last_write_time(p, ec)` ([fs.op.last.write.time]): an error if `p` does
not exist. -/
def lastWriteTime (k : Ctx) (p : Path) : EcResult FileTime :=
  match k.fs.nodeOf k.impl p with
  | Except.error ec => Except.error ec
  | Except.ok none => Except.error k.impl.noSuchFile
  | Except.ok (some (_, n)) => Except.ok n.writeTime

/-- The query that yields the value of attribute `k` for the file at `p`
(the `error_code` overload of the corresponding function). -/
def query (k : Ctx) : AttrKind → Path → EcResult AttrValue
  | .fileSize, p => k.fileSize p |>.map AttrValue.uintmax
  | .hardLinkCount, p => k.hardLinkCount p |>.map AttrValue.uintmax
  | .lastWriteTime, p => k.lastWriteTime p |>.map AttrValue.time
  | .status, p => k.status p |>.map AttrValue.status
  | .symlinkStatus, p => k.symlinkStatus p |>.map AttrValue.status

/-- The raw directory listing of `p`: an error if `p` cannot be resolved or
is not directory-like; otherwise the names `readdir` reports. -/
def readdir (k : Ctx) (p : Path) : EcResult (List String) :=
  match k.fs.nodeOf k.impl p with
  | Except.error ec => Except.error ec
  | Except.ok none => Except.error k.impl.noSuchFile
  | Except.ok (some (q, n)) =>
    if k.impl.directoryLike n.kind then Except.ok (k.fs.readdir q)
    else Except.error k.impl.notDirectory

/-- `status(p)` for a path that does not resolve to a node reports `not_found`
([fs.op.status]). -/
theorem status_of_notFound (k : Ctx) (p : Path) (h : k.fs.resolve k.impl p = none)
    (hnot : k.fs.isDenied p = false) :
    k.status p = Except.ok ⟨.notFound, 0⟩ := by
  simp [status, FileSystem.nodeOf, hnot, h]

/-- `status` of an existing file reports its type and permissions. -/
theorem status_of_node (k : Ctx) (p q : Path) (n : FileNode)
    (h : k.fs.resolve k.impl p = some q) (hl : k.fs.lookup q = some n)
    (hnot : k.fs.isDenied p = false) :
    k.status p = Except.ok ⟨n.kind, n.perms⟩ := by
  simp [status, FileSystem.nodeOf, hnot, h, hl, Option.map_some]

/-- `exists(p)` is false for a file that does not exist ([fs.op.exists]). -/
theorem existsStatus_of_notFound (k : Ctx) (p : Path) (h : k.fs.resolve k.impl p = none)
    (hnot : k.fs.isDenied p = false) :
    (k.status p).map FileStatus.existsStatus = Except.ok false := by
  rw [status_of_notFound k p h hnot]; rfl

end Ctx

/-! ## Examples -/

/-- A file system with a directory `/a` containing a file `b` and a
subdirectory `c`, and a symbolic link `/l` to `/a/b`. -/
def exampleFs : FileSystem :=
  { nodes :=
      [("/a", { kind := .directory, perms := 0o755 }),
       ("/a/b", { kind := .regular, size := 12, writeTime := 3, perms := 0o644 }),
       ("/a/c", { kind := .directory }),
       ("/l", { kind := .symlink, target := some "/a/b" })]
    denied := ["/a/c"] }

/-- An implementation that caches the file size and status, treats
directories as directory-like and reports POSIX error values. -/
def exampleImpl : Impl :=
  { directoryLike := fun t => t == .directory
    directoryLike_directory := rfl
    fileSizeOfNonRegular := fun _ => 0
    caches := fun k => k == .fileSize || k == .status
    accessDenied := ⟨13, 1⟩
    accessDenied_isError := by decide
    noSuchFile := ⟨2, 1⟩
    noSuchFile_isError := by decide
    notDirectory := ⟨20, 1⟩
    notDirectory_isError := by decide }

/-- The context used by the `#guard` checks: the example file system with the
example implementation. -/
def exampleCtx : Ctx := ⟨exampleImpl, exampleFs⟩

#guard exampleCtx.status "/a/b" = .ok ⟨.regular, 0o644⟩
#guard exampleCtx.status "/a/x" = .ok ⟨.notFound, 0⟩
#guard exampleCtx.status "/a/c" = .error ⟨13, 1⟩
-- a symbolic link is followed by status ...
#guard exampleCtx.status "/l" = .ok ⟨.regular, 0o644⟩
-- ... but not by symlink_status
#guard exampleCtx.symlinkStatus "/l" = .ok ⟨.symlink, 0⟩
#guard exampleCtx.fileSize "/a/b" = .ok 12
#guard exampleCtx.fileSize "/a/x" = .error ⟨2, 1⟩
#guard exampleCtx.fileSize "/a" = .ok 0
#guard exampleCtx.readdir "/a" = .ok [".", "..", "b", "c"]
#guard exampleCtx.readdir "/a/b" = .error ⟨20, 1⟩
#guard exampleCtx.readdir "/a/c" = .error ⟨13, 1⟩
#guard exampleFs.childNames "/a" = ["b", "c"]
#guard exampleFs.resolve exampleImpl "/l" = some "/a/b"
#guard exampleFs.resolve exampleImpl "/a/x" = none

end CppStd.Iostreams.Part10
