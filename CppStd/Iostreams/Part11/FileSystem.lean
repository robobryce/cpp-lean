import CppStd.Core
import CppStd.Iostreams.Part11.Path
import CppStd.Iostreams.Part11.Errors
import CppStd.Iostreams.Part11.Types

/-!
# Abstract file-system state and POSIX primitives

Every filesystem operation function of [fs.op.funcs] is specified in terms of
queries and modifications of external storage "as if by" POSIX calls
(`stat`, `lstat`, `mkdir`, `symlink`, `link`, `remove`, `rename`,
`truncate`, `fchmodat`, `futimens`, `statvfs`, `getcwd`, `chdir`,
`futimens`). To give those specifications content, the external storage is
modelled by an abstract state `FS`:

* directories form a tree (directories cannot be hard-linked, so a directory
  is identified by its position);
* other files live in a table indexed by a *file id*, so that several
  directory entries (hard links) can denote the same file — this is what
  `equivalent` ([fs.op.equivalent]/1) calls "the same device at the same
  location";
* a symbolic link is a directory entry holding the path it contains.

Pathname resolution follows symbolic links except for the last element when
`lstat` semantics are requested; `..` names the physical parent of the
directory reached.
-/

namespace CppStd.Iostreams.Part11

/-- The kinds of a file that is not a directory: the POSIX `st_mode` file
type bits after `S_ISREG`, `S_ISBLK`, `S_ISCHR`, `S_ISFIFO`, `S_ISSOCK`, or
an implementation-defined type. -/
inductive FileKind where
  | regular | block | character | fifo | socket
  /-- An implementation-defined file type ([fs.enum.file.type]). -/
  | other (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The `file_type` constant for the attributes of a file ([fs.op.status]/6). -/
def FileKind.toFileType : FileKind → FileType
  | regular => .regular | block => .block | character => .character
  | fifo => .fifo | socket => .socket | other i => .other i

/-- A file that is not a directory: the contents are summarized by the size,
  as the operation functions only observe the size, permissions and time of
  last data modification. -/
structure FileNode where
  kind : FileKind := .regular
  /-- Permission bits (`st_mode` masked by `perms::mask`). -/
  perms : Perms := 0o644
  /-- Size in bytes (`st_size`). -/
  size : Nat := 0
  /-- Time of last data modification (`st_mtime`). -/
  mtime : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- An entry of the file system tree: a hard link to a file that is not a
directory, a directory with its entries, or a symbolic link. -/
inductive Node where
  /-- A hard link to the file with the given id. -/
  | file (id : Nat)
  /-- A directory: permission bits, time of last data modification, and its
  entries in an unspecified order. -/
  | dir (perms : Perms) (mtime : Int) (entries : List (String × Node))
  /-- A symbolic link containing the path `target` ("an unspecified
  representation of `to`", [fs.op.create.symlink]/2). -/
  | symlink (target : Path) (perms : Perms)
  deriving Repr, Inhabited

mutual
/-- Structural equality test for nodes (decidable equality is not derivable
for a nested inductive type). -/
def Node.beq : Node → Node → Bool
  | .file i, .file j => i == j
  | .dir p m es, .dir q n es' => p == q && m == n && beqList es es'
  | .symlink t p, .symlink t' q => t == t' && p == q
  | _, _ => false
  termination_by a b => sizeOf a + sizeOf b
  decreasing_by all_goals simp_wf <;> omega

/-- Equality test for entry lists. -/
def beqList : List (String × Node) → List (String × Node) → Bool
  | [], [] => true
  | (x, n) :: as, (y, m) :: bs => x == y && n.beq m && beqList as bs
  | _, _ => false
  termination_by a b => sizeOf a + sizeOf b
  decreasing_by all_goals simp_wf <;> omega
end

instance : BEq Node := ⟨Node.beq⟩

/-- External storage as seen by the operation functions, together with the
implementation-dependent parameters they consult. -/
structure FS where
  /-- The root directory. -/
  root : Node := .dir 0o755 0 []
  /-- Files that can be hard-linked, by file id. -/
  files : List (Nat × FileNode) := []
  /-- The current working directory ([fs.op.current.path]/4), an absolute
  path. -/
  cwd : Path := Path.root
  /-- Operating system dependent pathname semantics. -/
  os : PathOS := PathOS.posix
  /-- Implementation parameters. -/
  impl : Impl := {}
  /-- The unspecified directory path suitable for temporary files
  ([fs.op.temp.dir.path]/1). -/
  tempDir : Path := Path.ofString "/tmp"
  /-- The POSIX `struct statvfs` of the file system ([fs.op.space]/2). -/
  statvfs : Statvfs := {}
  /-- Id for the next created file. -/
  nextId : Nat := 0

/-! ## Looking up and updating -/

namespace Node

/-- The entries of a directory; `[]` for other nodes. -/
def children (n : Node) : List (String × Node) :=
  match n with
  | .dir _ _ es => es
  | _ => []

/-- Permission bits. -/
def perms (n : Node) : Perms :=
  match n with
  | .dir p _ _ => p
  | .symlink _ p => p
  | .file _ => Perms.unknown

/-- Time of last data modification of a directory. -/
def mtime (n : Node) : Int :=
  match n with
  | .dir _ m _ => m
  | _ => 0

/-- Whether a node is a directory. -/
def isDir (n : Node) : Bool :=
  match n with
  | .dir _ _ _ => true
  | _ => false

/-- The entry of a directory with the given name. -/
def lookup? (n : Node) (name : String) : Option Node := (n.children.lookup name)

/-- Add an entry at the end of a directory. -/
def addChild (n : Node) (name : String) (e : Node) : Node :=
  match n with
  | .dir p m es => .dir p m (es ++ [(name, e)])
  | _ => n

/-- Remove the entry with the given name from a directory. -/
def removeChild (n : Node) (name : String) : Node :=
  match n with
  | .dir p m es => .dir p m (es.filter fun (k, _) => k != name)
  | _ => n

/-- Replace the entry with the given name in a directory. -/
def replaceChild (n : Node) (name : String) (e : Node) : Node :=
  match n with
  | .dir p m es => .dir p m (es.map fun (k, e') => if k = name then (k, e) else (k, e'))
  | _ => n

mutual
/-- Number of directory entries that are hard links to the file `id`. -/
def countRefs (id : Nat) : Node → Nat
  | .file i => if i = id then 1 else 0
  | .dir _ _ es => countRefsList id es
  | .symlink _ _ => 0

/-- Number of entries of a list that are hard links to the file `id`. -/
def countRefsList (id : Nat) : List (String × Node) → Nat
  | [] => 0
  | (_, n) :: rest => n.countRefs id + countRefsList id rest
end

/-- Number of entries that are directories. -/
def countSubdirs (n : Node) : Nat :=
  (n.children.filter fun (_, e) => e.isDir).length

end Node

namespace FS

/-- The file with the given id. -/
def file? (fs : FS) (id : Nat) : Option FileNode := (fs.files.lookup id)

/-- Update the file with the given id; unchanged if there is none. -/
def modifyFile (fs : FS) (id : Nat) (f : FileNode → FileNode) : FS :=
  { fs with files := fs.files.map fun (i, n) => if i = id then (i, f n) else (i, n) }

/-- Add a file with a fresh id. -/
def addFile (fs : FS) (n : FileNode) : FS × Nat :=
  ({ fs with files := fs.files ++ [(fs.nextId, n)], nextId := fs.nextId + 1 }, fs.nextId)

/-- The directory at the end of a directory chain (`[]` is the root; the head
of the chain is the name nearest to the root). -/
def lookupDir? (fs : FS) : List String → Option Node
  | [] => some fs.root
  | n :: ns =>
      match fs.lookupDir? ns with
      | none => none
      | some d => match d.lookup? n with
        | some d' => if d'.isDir then some d' else none
        | none => none

/-- Update the directory at the end of a chain; unchanged if there is none. -/
def modifyDir (fs : FS) (ns : List String) (f : Node → Node) : FS :=
  match ns with
  | [] => { fs with root := f fs.root }
  | n :: ns' =>
      match fs.lookupDir? ns' with
      | none => fs
      | some _ => fs.modifyDir ns' (fun d => d.replaceChild n (f ((d.lookup? n).getD (.dir 0 0 []))))
  termination_by ns.length

/-- The number of hard links to the file `id`: one per directory entry
referring to it. -/
def hardLinkCount (fs : FS) (id : Nat) : Nat := fs.root.countRefs id

end FS

/-! ## Pathname resolution -/

/-- Whether a node is a symbolic link. -/
def Node.isSymlink (n : Node) : Bool :=
  match n with
  | .symlink _ _ => true
  | _ => false

/-- Where a path resolves to: the directory containing the final entry and
that entry; `none` for the root directory itself. -/
structure Location where
  /-- Names from the root directory down to the containing directory, the
  name nearest to the root first; `[]` is the root directory. -/
  dir : List String := []
  /-- The final entry, `none` if the path names the root directory. -/
  entry : Option (String × Node) := none
  deriving Repr, Inhabited

instance : BEq Location where
  beq l₁ l₂ := l₁.dir == l₂.dir && l₁.entry == l₂.entry

/-- The chain of the directory named by this location (for an entry that is a
directory, its own chain). -/
def Location.dirChain (l : Location) : List String :=
  match l.entry with
  | some (n, e) => if e.isDir then n :: l.dir else l.dir
  | _ => l.dir

/-- Whether this location names a directory. -/
def Location.isDir (l : Location) : Bool :=
  match l.entry with
  | none => true
  | some (_, e) => e.isDir

/-- [fs.op.equivalent]/1: two paths resolve to the same file system entity if
the two candidate entities reside on the same device at the same location. In
this model the device is the file system itself and the location is the
file id (for files that can be hard-linked) or the position in the directory
tree (for directories and symbolic links). -/
def Location.sameEntity (l₁ l₂ : Location) : Bool :=
  match l₁.entry, l₂.entry with
  | none, none => true
  | some (_, .file a), some (_, .file b) => a = b
  | some (n₁, e₁), some (n₂, _) => if e₁.isDir || e₁.isSymlink then l₁.dir = l₂.dir && n₁ = n₂ else false
  | _, _ => false


/-- Maximum number of symbolic links followed during one resolution (the
POSIX `SYMLOOP_MAX` idea). -/
def symLoopMax : Nat := 40

/-- Walk the filenames `rest` starting from the location `loc`, which shall
name a directory. Dot and a trailing separator name the current directory;
dot-dot names the parent of the directory reached; a symbolic link is
followed, except in the final element when `follow` is `false` (POSIX
`lstat`). `fuel` bounds the number of symbolic links followed. -/
def walk (fs : FS) (follow : Bool) (fuel : Nat) (loc : Location) (rest : List String) :
    Except OSErr Location :=
  match rest with
  | [] => .ok loc
  | s :: rest =>
      if s = "." || s = "" then walk fs follow fuel loc rest
      else match loc.entry with
        | some (_, .file _) => .error .enotdir
        | some (_, .symlink _ _) => .error .enotdir
        | _ =>
          if s = ".." then
            -- the parent of the root is the root; the parent of the directory at
            -- chain `c` is the directory at `c.tail`
            if loc.entry.isNone then
              if loc.dir = [] then walk fs follow fuel loc rest
              else walk fs follow fuel ⟨loc.dir.tail, none⟩ rest
            else walk fs follow fuel ⟨loc.dir, none⟩ rest
          else
            match fs.lookupDir? loc.dirChain with
            | none => .error .enotdir
            | some d =>
                match d.lookup? s with
                | none => .error .noent
                | some (.symlink target perms) =>
                    if rest = [] && !follow then .ok ⟨loc.dirChain, some (s, .symlink target perms)⟩
                    else match fuel with
                      | 0 => .error .eloop
                      | fuel' + 1 =>
                          let base := if fs.os.isAbsolute target then ⟨[], none⟩ else ⟨loc.dirChain, none⟩
                          walk fs follow fuel' base (target.entries ++ rest)
                | some e => walk fs follow fuel ⟨loc.dirChain, some (s, e)⟩ rest
termination_by (fuel, rest.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have h : (target.entries ++ rest).length = target.entries.length + rest.length := List.length_append _ _
       simp only [h, List.length_cons]
       omega)
    | omega

namespace FS

/-- The starting location for resolving `p`: the root directory if `p` is
absolute, otherwise the current working directory ([fs.op.current.path]/4). -/
def startLocation (fs : FS) (p : Path) : Except OSErr Location :=
  if fs.os.isAbsolute p then .ok ⟨[], none⟩
  else walk fs true symLoopMax ⟨[], none⟩ fs.cwd.entries

/-- Resolve `p`, following symbolic links in every element (POSIX `stat`). -/
def resolve (fs : FS) (p : Path) : Except OSErr Location := do
  let start ← fs.startLocation p
  walk fs true symLoopMax start p.entries

/-- Resolve `p` without following a symbolic link in the last element (POSIX
`lstat`). -/
def resolveNoFollow (fs : FS) (p : Path) : Except OSErr Location := do
  let start ← fs.startLocation p
  walk fs false symLoopMax start p.entries

/-- Split off the last filename of `p`: `none` when `p` has no filename
(the root directory, an empty path or a path ending in a separator). -/
def parent? (p : Path) : Option (Path × String) :=
  match p.filename? with
  | none => none
  | some n =>
      some ({ rootName := p.rootName, rootDirectory := p.rootDirectory,
              entries := p.entries.take (p.entries.length - 1) }, n)

/-- Resolve the directory in which the last element of `p` is an entry,
following symbolic links in the leading elements. Fails with `eexist` when
`p` has no filename (it is the root directory): POSIX `mkdir("/")` fails
with `EEXIST`. -/
def parentLocation (fs : FS) (p : Path) : Except OSErr (List String × String) :=
  match parent? p with
  | none => .error .eexist
  | some (pp, n) =>
      (fs.startLocation pp).bind fun st =>
        match walk fs true symLoopMax st pp.entries with
        | .ok loc => if loc.isDir then .ok (loc.dirChain, n) else .error .enotdir
        | .error e => .error e

/-- The entry `n` of the directory with chain `c`. -/
def entryAt? (fs : FS) (c : List String) (n : String) : Option Node :=
  (fs.lookupDir? c).bind (·.lookup? n)

/-- Whether the directory with chain `c` has an entry `n`. -/
def existsAt (fs : FS) (c : List String) (n : String) : Bool := (fs.entryAt? c n).isSome

/-- The entries of the directory with chain `c` ([fs.class.directory.iterator]:
iteration order is unspecified). -/
def dirEntries (fs : FS) (c : List String) : List (String × Node) :=
  ((fs.lookupDir? c).map (·.children)).getD []

/-- The file type of a node ([fs.op.status]/6, [fs.op.symlink.status]/4). -/
def nodeType (fs : FS) : Node → FileType
  | .file id => (fs.file? id).map (fun n => n.kind.toFileType) |>.getD .unknown
  | .dir _ _ _ => .directory
  | .symlink _ _ => .symlink

/-- The permission bits of a node (`prms` of [fs.op.status]/5). -/
def nodePerms (fs : FS) : Node → Perms
  | .file id => (fs.file? id).map (·.perms) |>.getD Perms.unknown
  | n => n.perms

/-- The time of last data modification of a node ([fs.op.last.write.time]/2). -/
def nodeMtime (fs : FS) : Node → Int
  | .file id => (fs.file? id).map (·.mtime) |>.getD 0
  | n => n.mtime

/-- The size of a node: `st_size` for a regular file; `none` for anything
else, the result of `file_size` then being implementation-defined
([fs.op.file.size]/3). -/
def nodeSize (fs : FS) : Node → Option Nat
  | .file id => (fs.file? id).bind fun n => if n.kind = .regular then some n.size else none
  | _ => none

/-- The number of hard links of a node ([fs.op.hard.lk.ct]/2): one per
directory entry for a file; for a directory, itself (`.`), its parent's entry
for it, and one `..` per subdirectory, as on POSIX. -/
def nodeLinkCount (fs : FS) (l : Location) : Nat :=
  match l.entry with
  | none => 1
  | some (_, .file id) => fs.hardLinkCount id
  | some (_, e) => if e.isDir then 2 + e.countSubdirs else 1

/-- The target contained in a symbolic link ([fs.op.read.symlink]/2). -/
def symlinkTarget : Node → Option Path
  | .symlink t _ => some t
  | _ => none

end FS

/-! ## POSIX primitives -/

namespace FS

/-- POSIX `mkdir(p, mode)` ([fs.op.create.directory]/1): creates the directory
`p` resolves to. Fails with `eexist` if `p` already exists, `enotdir` or
`noent` if its parent is not an existing directory. -/
def mkdirPrim (p : Path) (mode : Perms) : Outcome FS Unit := fun fs =>
  match fs.parentLocation p with
  | .error e => (fs, .error e)
  | .ok (c, n) =>
      if fs.existsAt c n then (fs, .error .eexist)
      else (fs.modifyDir c (·.addChild n (.dir mode 0 [])), .ok ())

/-- POSIX `symlink(target, new)` ([fs.op.create.symlink]/1). -/
def symlinkPrim (target : Path) (p : Path) : Outcome FS Unit := fun fs =>
  match fs.parentLocation p with
  | .error e => (fs, .error e)
  | .ok (c, n) =>
      if fs.existsAt c n then (fs, .error .eexist)
      else
        -- [fs.op.create.symlink]/4: some systems support symbolic links only for regular files
        let tt : FileType := match fs.resolve target with
          | .ok ⟨_, some (_, e)⟩ => fs.nodeType e
          | .ok ⟨_, none⟩ => fs.nodeType fs.root
          | .error _ => .unknown
        if !fs.impl.canCreateSymlink tt then (fs, .error .enotsup)
        else (fs.modifyDir c (·.addChild n (.symlink target 0o777)), .ok ())

/-- The part of POSIX `link` after the decision to link: `to` resolves to the
file `id`; `new` must not exist. -/
def linkExisting (id : Nat) (p : Path) : Outcome FS Unit := fun fs =>
  match fs.parentLocation p with
  | .error e => (fs, .error e)
  | .ok (c, n) =>
      if fs.existsAt c n then (fs, .error .eexist)
      else (fs.modifyDir c (·.addChild n (.file id)), .ok ())

/-- POSIX `link(to, new)` ([fs.op.create.hard.lk]/1): `to` is resolved
following symbolic links; a directory cannot be linked (`eperm`). -/
def linkPrim (to : Path) (p : Path) : Outcome FS Unit := fun fs =>
  match fs.resolve to with
  | .error e => (fs, .error e)
  | .ok loc =>
      match loc.entry with
      | some (_, .file id) =>
          if !fs.impl.supportsHardLinks then (fs, .error .eperm)
          else match fs.impl.maxHardLinks with
            | some m => if m ≤ fs.hardLinkCount id then (fs, .error .emlink)
                       else FS.linkExisting id p fs
            | none => FS.linkExisting id p fs
      | _ => (fs, .error .eperm)

/-- POSIX `remove(p)` restricted to what `remove` and `remove_all` use
([fs.op.remove]/1, [fs.op.remove.all]/2): the symbolic link itself is
removed, not the file it resolves to. Returns `false` when `p` does not
exist (the library treats absence as no error); fails with `enotempty` for a
non-empty directory. -/
def unlinkPrim (p : Path) : Outcome FS Bool := fun fs =>
  match fs.parentLocation p with
  | .error _ => (fs, .ok false)
  | .ok (c, n) =>
      match fs.entryAt? c n with
      | none => (fs, .ok false)
      | some (.dir _ _ es) =>
          if es != [] then (fs, .error .enotempty)
          else (fs.modifyDir c (·.removeChild n), .ok true)
      | some _ => (fs.modifyDir c (·.removeChild n), .ok true)

/-- POSIX `rename(old, new)` ([fs.op.rename]/1): the notes of [fs.op.rename]/1
are the POSIX behaviour. `old` and `new` are not followed if they are symbolic
links. Fails with `einval` when `old` is a directory and `new` is inside it. -/
def renamePrim (old new : Path) : Outcome FS Unit := fun fs =>
  match fs.parentLocation old, fs.parentLocation new with
  | .error e, _ => (fs, .error e)
  | _, .error e => (fs, .error e)
  | .ok (co, no), .ok (cn, nn) =>
      match fs.entryAt? co no with
      | none => (fs, .error .noent)
      | some eo =>
          let oldLoc : Location := ⟨co, some (no, eo)⟩
          -- renaming a directory into its own subtree is invalid
          if eo.isDir && cn.drop (cn.length - (no :: co).length) = (no :: co) then (fs, .error .einval)
          else
            match fs.entryAt? cn nn with
            | some en =>
                if oldLoc.sameEntity ⟨cn, some (nn, en)⟩ then (fs, .ok ())
                else match eo, en with
                  | .dir _ _ _, .dir _ _ des =>
                      if des = [] then
                        (fs.modifyDir cn (·.removeChild nn) |>.modifyDir co (·.removeChild no)
                          |>.modifyDir cn (·.addChild nn eo), .ok ())
                      else (fs, .error .enotempty)
                  | .dir _ _ _, _ => (fs, .error .enotdir)
                  | _, .dir _ _ _ => (fs, .error .eisdir)
                  | _, _ =>
                      (fs.modifyDir cn (·.removeChild nn) |>.modifyDir co (·.removeChild no)
                        |>.modifyDir cn (·.addChild nn eo), .ok ())
            | none =>
                (fs.modifyDir co (·.removeChild no) |>.modifyDir cn (·.addChild nn eo), .ok ())

/-- POSIX `truncate(p, new_size)` ([fs.op.resize.file]/1): fails unless `p`
resolves to a regular file. -/
def truncatePrim (p : Path) (newSize : Nat) : Outcome FS Unit := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok loc =>
      match loc.entry with
      | some (_, .file id) =>
          match fs.file? id with
          | some n =>
              if n.kind = .regular then
                (fs.modifyFile id (fun n => { n with size := newSize }), .ok ())
              else (fs, .error .einval)
          | none => (fs, .error .eio)
      | some (_, .dir _ _ _) => (fs, .error .eisdir)
      | _ => (fs, .error .einval)

/-- POSIX `fchmodat(p, mode, flags)` ([fs.op.permissions]/2): applies to the
file `p` resolves to, or to `p` itself when it is a symbolic link and
`nofollow` is set. -/
def chmodPrim (p : Path) (nofollow : Bool) (mode : Perms) : Outcome FS Unit := fun fs =>
  match (if nofollow then fs.resolveNoFollow p else fs.resolve p) with
  | .error e => (fs, .error e)
  | .ok loc =>
      match loc.entry with
      | none => (fs.modifyDir [] (fun d => match d with
          | .dir _ _ es => .dir mode es.length es
          | d => d), .ok ())
      | some (n, e) =>
          match e with
          | .file id => (fs.modifyFile id (fun n => { n with perms := mode }), .ok ())
          | .dir _ m es => (fs.modifyDir loc.dir (fun d => match d with
              | .dir _ _ _ => d.replaceChild n (.dir mode m es)
              | d => d), .ok ())
          | .symlink t _ => (fs.modifyDir loc.dir (fun d => match d with
              | .dir _ _ _ => d.replaceChild n (.symlink t mode)
              | d => d), .ok ())

/-- POSIX `futimens(p, times)` ([fs.op.last.write.time]/4): sets the time of
last data modification of the file `p` resolves to. -/
def futimensPrim (p : Path) (newTime : Int) : Outcome FS Unit := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok loc =>
      let t := fs.impl.roundTime newTime
      match loc.entry with
      | none => (fs.modifyDir [] (fun d => match d with
          | .dir p m es => .dir p t es
          | d => d), .ok ())
      | some (n, e) =>
          match e with
          | .file id => (fs.modifyFile id (fun n => { n with mtime := t }), .ok ())
          | .dir p m es => (fs.modifyDir loc.dir (fun d => match d with
              | .dir _ _ _ => d.replaceChild n (.dir p t es)
              | d => d), .ok ())
          | .symlink _ _ => (fs, .error .eperm)

/-- POSIX `statvfs(p)` ([fs.op.space]/2). -/
def statvfsPrim (p : Path) : Outcome FS Statvfs := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok _ => (fs, .ok fs.statvfs)

/-- POSIX `getcwd()`: the current path is maintained by the state
([fs.op.current.path]/2). -/
def getcwdPrim : Outcome FS Path := fun fs => (fs, .ok fs.cwd)

/-- POSIX `chdir(p)` ([fs.op.current.path]/5): fails unless `p` resolves to a
directory. The recorded current path is the composed path
`current_path() / p`. -/
def chdirPrim (p : Path) : Outcome FS Unit := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok loc =>
      if loc.isDir then
        let abs := if fs.os.isAbsolute p then p else fs.os.append fs.cwd p
        ({ fs with cwd := abs }, .ok ())
      else (fs, .error .enotdir)

/-- POSIX `readlink(p)` ([fs.op.read.symlink]/2): fails with `einval` unless
`p` is itself a symbolic link. -/
def readlinkPrim (p : Path) : Outcome FS Path := fun fs =>
  match fs.resolveNoFollow p with
  | .error e => (fs, .error e)
  | .ok loc =>
      match loc.entry with
      | some (_, e) =>
          match FS.symlinkTarget e with
          | some t => (fs, .ok t)
          | none => (fs, .error .einval)
      | none => (fs, .error .einval)

end FS

end CppStd.Iostreams.Part11


namespace CppStd.Iostreams.Part11

/-! ## Lemmas about directory updates -/

/-- Lookup of a replaced entry finds the replacement. -/
theorem Node.lookup?_replaceChild {d : Node} {x : String} {y z : Node} (hx : d.lookup? x = some y) :
    (d.replaceChild x z).lookup? x = some z := by
  obtain ⟨l₁, l₂, hxsplit, hkeys⟩ := List.lookup_eq_some_iff.mp hx
  cases d with
  | dir p m es =>
      simp only [Node.lookup?, Node.replaceChild, Node.children] at hxsplit ⊢
      rw [hxsplit]
      simp only [List.map_append, List.map_cons, List.map_nil]
      have h1 : (l₁.map fun (k, e') => if k = x then (k, z) else (k, e')).lookup x = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        obtain ⟨q, hq, hmap⟩ := List.mem_map.mp hp
        cases q with
        | mk k e' =>
            have hp1 : p.1 = k := by
              rw [← hmap]
              by_cases hke : k = x <;> simp [hke]
            rw [hp1]
            exact hkeys (k, e') hq
      rw [List.lookup_append, h1]
      simp
  | file id => simp [Node.children] at hxsplit
  | symlink _ _ => simp [Node.children] at hxsplit

/-- Every directory found by lookup along a chain is a directory. -/
theorem FS.lookupDir?_isDir (fs : FS) (hroot : fs.root.isDir = true) :
    ∀ (c : List String) (d : Node), fs.lookupDir? c = some d → d.isDir = true := by
  intro c
  induction c with
  | nil => intro d h; simp only [FS.lookupDir?, Option.some.injEq] at h; rw [← h]; exact hroot
  | cons x c ih =>
      intro d h
      simp only [FS.lookupDir?] at h
      split at h
      · simp at h
      · next d0 h0 =>
        cases hdx : d0.lookup? x with
        | none => rw [hdx] at h; simp at h
        | some dx =>
          rw [hdx] at h
          dsimp only at h
          cases hdi : dx.isDir with
          | true =>
            simp only [hdi, ↓reduceIte, Option.some.injEq] at h
            rw [← h]; exact hdi
          | false => rw [hdi] at h; simp at h

/-- Updating the directory at chain `c` with `f` yields `f` of that directory,
provided `f` maps the directory to a directory. -/
theorem FS.lookupDir?_modifyDir (fs : FS) (hroot : fs.root.isDir = true) :
    ∀ (c : List String) (f : Node → Node) (d : Node),
      fs.lookupDir? c = some d → (f d).isDir = true →
      FS.lookupDir? (fs.modifyDir c f) c = some (f d) := by
  intro c
  induction c with
  | nil =>
      intro f d h hf
      simp only [FS.lookupDir?, Option.some.injEq] at h
      subst h
      cases hd : fs.root with
      | dir p m es => simp only [FS.modifyDir, FS.lookupDir?]; rw [hd]
      | file id => rw [hd] at hroot; simp [Node.isDir] at hroot
      | symlink _ _ => rw [hd] at hroot; simp [Node.isDir] at hroot
  | cons x c ih =>
      intro f d h hf
      simp only [FS.lookupDir?] at h
      split at h
      · simp at h
      · next d0 h0 =>
        have hd0dir : d0.isDir = true := fs.lookupDir?_isDir hroot c d0 h0
        cases hdx : d0.lookup? x with
        | none => rw [hdx] at h; simp at h
        | some dx =>
          rw [hdx] at h
          dsimp only at h
          cases hdi : dx.isDir with
          | false => rw [hdi] at h; simp at h
          | true =>
            simp only [hdi, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [FS.modifyDir, h0, hdx, FS.lookupDir?]
            rw [ih (fun d => d.replaceChild x (f ((d.lookup? x).getD (.dir 0 0 [])))) d0 h0 (by
              simp only [Node.isDir, Node.replaceChild, hdx, Option.getD_some]
              cases hd0' : d0 with
              | dir p m es => rfl
              | file id => rw [hd0'] at hd0dir; simp [Node.isDir] at hd0dir
              | symlink _ _ => rw [hd0'] at hd0dir; simp [Node.isDir] at hd0dir)]
            simp only [Option.bind_some, hdx, Option.getD_some]
            rw [Node.lookup?_replaceChild hdx]
            simp only [Option.bind_some, hf, reduceIte]

/-- Adding an entry `n` to the directory at chain `c`, when `n` is not yet an
entry, makes it the entry `n`. -/
theorem FS.entryAt?_addChild (fs : FS) (c : List String) (d : Node) (n : String) (e : Node)
    (hroot : fs.root.isDir = true) (h : fs.lookupDir? c = some d) (hne : d.lookup? n = none) :
    (fs.modifyDir c (·.addChild n e)).entryAt? c n = some e := by
  have hd : d.isDir = true := fs.lookupDir?_isDir hroot c d h
  have hf : (d.addChild n e).isDir = true := by
    cases hd' : d with
    | dir p m es => rw [hd'] at hd; rfl
    | file id => rw [hd'] at hd; simp [Node.isDir] at hd
    | symlink _ _ => rw [hd'] at hd; simp [Node.isDir] at hd
  simp only [FS.entryAt?, FS.lookupDir?_modifyDir fs hroot c (·.addChild n e) d h hf]
  cases d with
  | dir p m es =>
      simp only [Node.lookup?, Node.addChild, Node.children] at *
      simp only [Option.bind_some, List.lookup_append, hne, List.lookup_cons_self]
      simp
  | file id =>
      have := fs.lookupDir?_isDir hroot c _ h
      simp [Node.isDir] at this
  | symlink _ _ =>
      have := fs.lookupDir?_isDir hroot c _ h
      simp [Node.isDir] at this

/-- Removing an entry from the directory at chain `c` removes the entry `n`. -/
theorem FS.entryAt?_removeChild (fs : FS) (c : List String) (d : Node) (n : String)
    (hroot : fs.root.isDir = true) (h : fs.lookupDir? c = some d) :
    (fs.modifyDir c (·.removeChild n)).entryAt? c n = none := by
  have hf : (d.removeChild n).isDir = true := by
    have hd := fs.lookupDir?_isDir hroot c d h
    cases hd' : d with
    | dir p m es => rw [hd'] at hd; rfl
    | file id => rw [hd'] at hd; simp [Node.isDir] at hd
    | symlink _ _ => rw [hd'] at hd; simp [Node.isDir] at hd
  simp only [FS.entryAt?, FS.lookupDir?_modifyDir fs hroot c (·.removeChild n) d h hf]
  cases d with
  | dir p m es =>
      simp only [Node.lookup?, Node.removeChild, Node.children, Option.bind_some]
      rw [List.lookup_eq_none_iff]
      intro q hq
      rw [List.mem_filter] at hq
      have hq2 := hq.2
      simp only [bne_iff_ne] at hq2 ⊢
      exact fun h => hq2 h.symm
  | file id =>
      have := fs.lookupDir?_isDir hroot c _ h
      simp [Node.isDir] at this
  | symlink _ _ =>
      have := fs.lookupDir?_isDir hroot c _ h
      simp [Node.isDir] at this

/-- [fs.op.status]/7 (remarks): if a symbolic link is encountered during
pathname resolution (in a non-final element), resolution continues using the
contents of the symbolic link. -/
theorem walk_follows_symlink (fs : FS) (follow : Bool) (fuel' : Nat) (c : List String)
    (s : String) (rest : List String) (t : Path) (m : Perms) (d : Node)
    (hl : fs.lookupDir? c = some d) (he : d.lookup? s = some (.symlink t m))
    (hne : rest ≠ []) (h1 : s ≠ ".") (h2 : s ≠ "") (h3 : s ≠ "..") :
    walk fs follow (fuel' + 1) ⟨c, none⟩ (s :: rest) =
      walk fs follow fuel' (if fs.os.isAbsolute t then ⟨[], none⟩ else ⟨c, none⟩)
        (t.entries ++ rest) := by
  simp only [walk, hne, h1, h2, h3, Bool.not_eq_true, reduceIte, hl, he, Bool.false_and,
    reduceIte, Location.dirChain]
  rw [if_neg (by simp), if_neg (by simp)]

/-- Walking a chain followed by one more element `s` first walks the chain:
/-- Walking a chain followed by one more element `s` first walks the chain:
the walk of the last element starts where the walk of the chain ends (with the
fuel remaining). -/
theorem walk_append_last (fs : FS) (follow : Bool) : ∀ fuel loc a s,
    walk fs follow fuel loc (a ++ [s]) =
      (match walk fs follow fuel loc a with
       | .ok l => walk fs follow fuel l [s]
       | .error e => .error e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro loc a s
    induction a generalizing loc with
    | nil => simp [walk]
    | cons x a' ih =>
      simp only [walk, List.append_cons, List.singleton_append]
      cases h1 : (x = "." || x = "") = true with
      | true => rw [ih loc s]; simp only [walk, h1, reduceIte]
      | false =>
        rw [if_neg (by simp [h1])]
        cases hle : loc.entry with
        | some (nx, Node.file _) => simp only [walk, h1, hle, reduceIte]
        | some (nx, Node.symlink _ _) => simp only [walk, h1, hle, reduceIte]
        | none => simp only [walk, h1, hle, reduceIte]
        | some (nx, Node.dir _ _ _) => simp only [walk, h1, hle, reduceIte]
  | succ fuel' ih =>
    intro loc a s
    induction a generalizing loc with
    | nil => simp [walk]
    | cons x a' ih' =>
      simp only [walk, List.append_cons, List.singleton_append]
      cases h1 : (x = "." || x = "") = true with
      | true => rw [ih' loc s]; simp only [walk, h1, reduceIte]
      | false =>
        rw [if_neg (by simp [h1])]
        cases hle : loc.entry with
        | some (nx, Node.file _) => simp only [walk, h1, hle, reduceIte]
        | some (nx, Node.symlink _ _) => simp only [walk, h1, hle, reduceIte]
        | none => simp only [walk, h1, hle, reduceIte]
        | some (nx, Node.dir _ _ _) =>
          cases h2 : (x = "..") = true with
          | true =>
            rw [if_pos h2]
            simp only [walk, h1, hle, h2, if_pos]
            split
            · next hc =>
              split
              · rw [ih' _ s]; simp only [walk, hc, reduceIte]
              · rw [ih' _ s]; simp only [walk, hc, reduceIte]
            · next he =>
              rw [ih' _ s]; simp only [walk, he, reduceIte]
          | false =>
            rw [if_neg (by simp [h2])]
            cases hld : fs.lookupDir? loc.dirChain with
            | none => simp only [walk, h1, hle, h2, hld, reduceIte]
            | some d =>
              cases hl : d.lookup? x with
              | none => simp only [walk, h1, hle, h2, hld, hl, reduceIte]
              | some (Node.symlink target perms) =>
                simp only [walk, h1, hle, h2, hld, hl, reduceIte]
                split
                · next hrest hfollow =>
                  rw [ih' _ s]; simp only [walk, hrest, hfollow, reduceIte]
                · next hrest hfuel =>
                  rw [List.append_assoc, ih fuel' _ (target.entries ++ a') s]
                  simp only [walk, hrest, hfuel, reduceIte, List.append_assoc]
              | some (Node.file _) => rw [ih' _ s]; simp only [walk, h1, hle, h2, hld, hl, reduceIte]
              | some (Node.dir _ _ _) => rw [ih' _ s]; simp only [walk, h1, hle, h2, hld, hl, reduceIte]

/-- [fs.op.symlink.status]/5 (remarks): pathname resolution terminates if `p`
names a symbolic link: `resolveNoFollow` of an absolute path whose parent
chain resolves to the directory `c` and whose last element is a symbolic link
in `c` yields that link itself. -/
theorem FS.resolveNoFollow_symlink (fs : FS) (c : List String) (s : String) (pp : Path)
    (t : Path) (m : Perms) (d : Node) (hs : pp.entries = c ++ [s]) (hp : fs.os.isAbsolute pp = true)
    (hw : walk fs false symLoopMax ⟨[], none⟩ c = .ok ⟨c, none⟩)
    (hl : fs.lookupDir? c = some d) (he : d.lookup? s = some (.symlink t m)) :
    fs.resolveNoFollow pp = .ok ⟨c, some (s, .symlink t m)⟩ := by
  simp only [FS.resolveNoFollow, FS.startLocation, hp, hs]
  rw [walk_append_last, hw]
  simp only [walk, hl, he]
  simp

/-- [fs.op.status]/7 (remarks): if a symbolic link is encountered during
pathname resolution (in a non-final element), resolution continues using the
contents of the symbolic link. -/
theorem FS.walk_follows_symlink (fs : FS) (follow : Bool) (fuel' : Nat) (c : List String)
    (s : String) (rest : List String) (t : Path) (m : Perms) (d : Node)
    (hl : fs.lookupDir? c = some d) (he : d.lookup? s = some (.symlink t m))
    (hne : rest ≠ []) (h1 : s ≠ ".") (h2 : s ≠ "") (h3 : s ≠ "..") :
    walk fs follow (fuel' + 1) ⟨c, none⟩ (s :: rest) =
      walk fs follow fuel' (if fs.os.isAbsolute t then ⟨[], none⟩ else ⟨c, none⟩)
        (t.entries ++ rest) := by
  simp only [walk, hne, h1, h2, h3, Bool.not_eq_true, reduceIte, hl, he, Bool.false_and,
    reduceIte, Location.dirChain]
  rw [if_neg (by simp), if_neg (by simp)]

in its parent directory no longer exists, so `exists(symlink_status(p))` is
`false`. -/
theorem FS.unlinkPrim_ensures (p : Path) (fs : FS) (c : List String) (n : String) (d : Node)
    (e : Node) (hroot : fs.root.isDir = true) (hp : fs.parentLocation p = .ok (c, n))
    (hl : fs.lookupDir? c = some d) (he : fs.entryAt? c n = some e)
    (hok : FS.unlinkPrim p fs = (fs.modifyDir c (·.removeChild n), .ok true)) :
    (fs.modifyDir c (·.removeChild n)).entryAt? c n = none ∧
      FS.unlinkPrim p fs = (fs.modifyDir c (·.removeChild n), .ok true) :=
  ⟨FS.entryAt?_removeChild fs c d n hroot hl, hok⟩

/-- [fs.op.create.hard.lk]/4: when the implementation does not support hard
links, `link` fails with `eperm`. -/
theorem FS.linkPrim_unsupported (to p : Path) (fs : FS) (c : List String) (n : String) (id : Nat)
    (h : fs.impl.supportsHardLinks = false) (hr : fs.resolve to = .ok ⟨c, some (n, .file id)⟩) :
    FS.linkPrim to p fs = (fs, .error .eperm) := by
  simp only [FS.linkPrim, hr, h, Bool.not_false, reduceIte]

/-- [fs.op.create.hard.lk]/4: when the file already has the maximum number of
links the file system allows, `link` fails with `emlink`. -/
theorem FS.linkPrim_emlink (to p : Path) (fs : FS) (c : List String) (n : String) (id : Nat) (m : Nat)
    (hs : fs.impl.supportsHardLinks = true) (hm : fs.impl.maxHardLinks = some m)
    (hc : m ≤ fs.hardLinkCount id) (hr : fs.resolve to = .ok ⟨c, some (n, .file id)⟩) :
    FS.linkPrim to p fs = (fs, .error .emlink) := by
  simp only [FS.linkPrim, hr, hs, hm, hc, reduceIte]
  simp

/-- Resolution is the walk from the start location: the `do` block of
`resolve` reduced once the start location is known. -/
theorem FS.resolve_eq_walk (fs : FS) (p : Path) (loc : Location)
    (h : fs.startLocation p = .ok loc) :
    fs.resolve p = walk fs true symLoopMax loc p.entries := by
  simp only [FS.resolve]
  change Except.bind (fs.startLocation p) _ = _
  rw [h]
  rfl

/-- The `lstat`-style resolution is the non-following walk from the start
location. -/
theorem FS.resolveNoFollow_eq_walk (fs : FS) (p : Path) (loc : Location)
    (h : fs.startLocation p = .ok loc) :
    fs.resolveNoFollow p = walk fs false symLoopMax loc p.entries := by
  simp only [FS.resolveNoFollow]
  change Except.bind (fs.startLocation p) _ = _
  rw [h]
  rfl

/-- The root directory always resolves when the current directory does. -/
theorem FS.resolve_root (fs : FS) (hc : ∃ l, walk fs true symLoopMax {} fs.cwd.entries = .ok l) :
    ∃ loc, fs.resolve Path.root = .ok loc := by
  obtain ⟨l, hl⟩ := hc
  cases hb : fs.os.isAbsolute Path.root with
  | true =>
    refine ⟨{}, ?_⟩
    rw [fs.resolve_eq_walk Path.root {} (by simp [FS.startLocation, hb]),
      show Path.root.entries = [] from rfl]
    simp [walk]
  | false =>
    have hsl : fs.startLocation Path.root = .ok l := by simp only [FS.startLocation, hb, reduceIte]; exact hl
    refine ⟨l, ?_⟩
    rw [fs.resolve_eq_walk Path.root l hsl, show Path.root.entries = [] from rfl]
    simp [walk]

end CppStd.Iostreams.Part11
