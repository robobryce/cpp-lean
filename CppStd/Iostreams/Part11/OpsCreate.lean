import CppStd.Core
import CppStd.Iostreams.Part11.OpsPath

/-!
# Creating files: [fs.op.create.directory], [fs.op.create.directories],
# [fs.op.create.directory.symlink], [fs.op.create.hard.lk],
# [fs.op.create.symlink] and [fs.op.copy.symlink]

Every function has a core (`Outcome FS α`) reporting the operating-system
error; its `error_code&` overload is derived by `ecOverload` and its throwing
overload by `throwingOverload` ([fs.err.report]).
-/

namespace CppStd.Iostreams.Part11

/-! ## [fs.op.create.directory] -/

/-- Core of `create_directory(p)` ([fs.op.create.directory]/1–4): establishes
the postcondition as if by POSIX `mkdir` with mode `perms::all`.
Returns `true` if a new directory was created; `false` if `p` already
resolves to a directory; an error otherwise (`eexist` when a non-directory
exists at `p`, or the error of resolving the parent directory). -/
def createDirectoryCore (p : Path) : Outcome FS Bool := fun fs =>
  match fs.parentLocation p with
  | .error e => (fs, .error e)
  | .ok (c, n) =>
      match fs.entryAt? c n with
      | some (.dir _ _ _) => (fs, .ok false)
      | some _ => (fs, .error .eexist)
      | none => (fs.modifyDir c (·.addChild n (.dir Perms.all 0 [])), .ok true)

/-- `bool create_directory(const path& p, error_code& ec) noexcept;` returns
`false` if an error occurs. -/
def createDirectoryEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  ecOverload (fun _ => false) (createDirectoryCore p) fs

/-- `bool create_directory(const path& p);` -/
def createDirectory (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  throwingOverload (some p) none (createDirectoryCore p) fs

/-- [fs.op.create.directory]/2–3: when `p` does not exist and its parent is a
directory, a new empty directory `p` with mode `perms::all` is created, the
result is `true` and the postcondition `is_directory(p)` holds. -/
theorem createDirectoryCore_ok (p : Path) (fs : FS) (c : List String) (n : String) (d : Node)
    (hroot : fs.root.isDir = true) (hp : fs.parentLocation p = .ok (c, n))
    (hd : fs.lookupDir? c = some d) (hne : fs.entryAt? c n = none) :
    createDirectoryCore p fs = (fs.modifyDir c (·.addChild n (.dir Perms.all 0 [])), .ok true) ∧
      (fs.modifyDir c (·.addChild n (.dir Perms.all 0 []))).entryAt? c n = some (.dir Perms.all 0 []) := by
  simp only [createDirectoryCore, hp, hne, FS.existsAt, Option.isSome_none]
  refine ⟨trivial, FS.entryAt?_addChild fs c d n _ hroot hd ?_⟩
  simp only [FS.entryAt?, hd, Option.bind_some] at hne
  exact hne

/-- [fs.op.create.directory]/3: when `p` already resolves to a directory
nothing is created and the result is `false`. -/
theorem createDirectoryCore_exists_dir (p : Path) (fs : FS) (c : List String) (n : String)
    (m : Perms) (t : Int) (es : List (String × Node))
    (hp : fs.parentLocation p = .ok (c, n)) (he : fs.entryAt? c n = some (.dir m t es)) :
    createDirectoryCore p fs = (fs, .ok false) := by
  simp [createDirectoryCore, hp, he]

/-- A non-directory at `p` makes `create_directory(p)` fail with `eexist`. -/
theorem createDirectoryCore_exists_file (p : Path) (fs : FS) (c : List String) (n : String)
    (e : Node) (hne : ∀ m t es, e ≠ .dir m t es)
    (hp : fs.parentLocation p = .ok (c, n)) (he : fs.entryAt? c n = some e) :
    createDirectoryCore p fs = (fs, .error .eexist) := by
  cases e with
  | dir m t es => exact absurd rfl (hne m t es)
  | file id => simp [createDirectoryCore, hp, he]
  | symlink _ _ => simp [createDirectoryCore, hp, he]

/-- A parent directory that cannot be resolved makes `create_directory(p)`
fail with that error. -/
theorem createDirectoryCore_parent_err (p : Path) (fs : FS) (e : OSErr)
    (hp : fs.parentLocation p = .error e) : createDirectoryCore p fs = (fs, .error e) := by
  simp [createDirectoryCore, hp]

/-! ## [fs.op.create.directories] -/

/-- The parent path used by `create_directories`: `p` without its last
filename. -/
def createDirectoriesParent (p : Path) : Path :=
  { rootName := p.rootName, rootDirectory := p.rootDirectory,
    entries := p.entries.take (p.entries.length - 1) }

/-- Taking at most `n` elements from a long enough list yields exactly `n`. -/
theorem List.length_take_of_le' : ∀ (n : Nat) (l : List α), n ≤ l.length → (l.take n).length = n
  | 0, _ => fun _ => rfl
  | _ + 1, [] => fun h => absurd h (by simp)
  | n + 1, a :: l => by
      intro h
      rw [List.take_cons (Nat.succ_pos _), List.length_cons]
      exact congrArg (· + 1) (List.length_take_of_le' n l (Nat.le_of_succ_le_succ h))

/-- Taking at most `n` elements yields at most `n` elements. -/
theorem List.length_take_le' : ∀ (n : Nat) (l : List α), (l.take n).length ≤ n
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.zero_le _
  | n + 1, a :: l => by
      rw [List.take_cons (Nat.succ_pos _), List.length_cons]
      exact Nat.succ_le_succ (List.length_take_le' n l)

/-- Core of `create_directories(p)` ([fs.op.create.directories]/1–4): calls
`create_directory` for each element of `p` that does not exist (the parent
first); `true` if any new directory was created. -/
def createDirectoriesCoreFuel : Nat → Path → Outcome FS Bool
  | 0, _ => fun fs => (fs, .ok false)
  | n + 1, p => fun fs =>
      match fs.resolveNoFollow p with
      | .ok loc => if loc.isDir then (fs, .ok false) else (fs, .error .eexist)
      | .error _ =>
          match p.filename? with
          | none => (fs, .ok false)
          | some _ =>
              match createDirectoriesCoreFuel n (createDirectoriesParent p) fs with
              | (fs', .error e) => (fs', .error e)
              | (fs', .ok cp) =>
                  match createDirectoryCore p fs' with
                  | (fs'', .ok c) => (fs'', .ok (cp || c))
                  | (fs'', .error e) => (fs'', .error e)

/-- Core of `create_directories(p)` ([fs.op.create.directories]/1–4): calls
`create_directory` for each element of `p` that does not exist (the parent
first); `true` if any new directory was created. -/
def createDirectoriesCore (p : Path) : Outcome FS Bool :=
  createDirectoriesCoreFuel p.entries.length p

/-- The parent of a nonempty path has one fewer element. -/
theorem createDirectoriesParent_length (p : Path) (x : String) (xs : List String)
    (hp : p.entries = x :: xs) : (createDirectoriesParent p).entries.length = xs.length := by
  simp only [createDirectoriesParent, hp, List.length_cons, Nat.add_sub_cancel]
  exact List.length_take_of_le' _ _ (by simp)

/-- `bool create_directories(const path& p, error_code& ec);` -/
def createDirectoriesEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  ecOverload (fun _ => false) (createDirectoriesCore p) fs

/-- `bool create_directories(const path& p);` -/
def createDirectories (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  throwingOverload (some p) none (createDirectoriesCore p) fs

/-- [fs.op.create.directories]/2: if `p` resolves to an existing directory
nothing is created and the result is `false`. -/
theorem createDirectoriesCore_exists_dir (p : Path) (fs : FS) (loc : Location) (x : String) (xs : List String)
    (hp : p.entries = x :: xs) (h : fs.resolveNoFollow p = .ok loc) (hd : loc.isDir = true) :
    createDirectoriesCore p fs = (fs, .ok false) := by
  simp only [createDirectoriesCore, hp, List.length_cons]
  rw [← Nat.succ_eq_add_one]
  simp only [createDirectoriesCoreFuel, h, hd, ite_true]

/-- A path without a filename needs no directories. -/
theorem createDirectoriesCore_no_filename (p : Path) (fs : FS) (e : OSErr) (x : String) (xs : List String)
    (hp : p.entries = x :: xs) (hr : fs.resolveNoFollow p = .error e) (hn : p.filename? = none) :
    createDirectoriesCore p fs = (fs, .ok false) := by
  simp only [createDirectoriesCore, hp, List.length_cons]
  rw [← Nat.succ_eq_add_one]
  simp only [createDirectoriesCoreFuel, hr, hn]

/-- A parent that fails makes `create_directories` fail with the same error. -/
theorem createDirectoriesCore_parent_err (p : Path) (fs : FS) (n : String) (e e' : OSErr) (x : String)
    (xs : List String) (hp : p.entries = x :: xs) (hn : p.filename? = some n)
    (hr : fs.resolveNoFollow p = .error e')
    (hpar : createDirectoriesCoreFuel xs.length (createDirectoriesParent p) fs = (fs, .error e)) :
    createDirectoriesCore p fs = (fs, .error e) := by
  simp only [createDirectoriesCore, hp, List.length_cons]
  rw [← Nat.succ_eq_add_one]
  simp only [createDirectoriesCoreFuel, hr, hn]
  rw [hpar]

/-- [fs.op.create.directories]/2–3: creating the parent and then `p` creates
`p` and reports whether anything was created. -/
theorem createDirectoriesCore_ok (p : Path) (fs fs' fs'' : FS) (n : String) (e : OSErr) (cp c : Bool)
    (x : String) (xs : List String) (hp : p.entries = x :: xs) (hn : p.filename? = some n)
    (hr : fs.resolveNoFollow p = .error e)
    (hpar : createDirectoriesCoreFuel xs.length (createDirectoriesParent p) fs = (fs', .ok cp))
    (hd : createDirectoryCore p fs' = (fs'', .ok c)) :
    createDirectoriesCore p fs = (fs'', .ok (cp || c)) := by
  simp only [createDirectoriesCore, hp, List.length_cons]
  rw [← Nat.succ_eq_add_one]
  simp only [createDirectoriesCoreFuel, hr, hn]
  rw [hpar]
  simp [hd]

/-! ## [fs.op.create.symlink] and [fs.op.create.directory.symlink] -/

/-- Core of `create_symlink(to, new_symlink)` ([fs.op.create.symlink]/1–2):
establishes the postcondition as if by POSIX `symlink`. -/
def createSymlinkCore (to : Path) (newSymlink : Path) : Outcome FS Unit :=
  FS.symlinkPrim to newSymlink

/-- `void create_symlink(const path& to, const path& new_symlink, error_code& ec) noexcept;` -/
def createSymlinkEc (to newSymlink : Path) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (createSymlinkCore to newSymlink) fs

/-- `void create_symlink(const path& to, const path& new_symlink);` -/
def createSymlink (to newSymlink : Path) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some to) (some newSymlink) (createSymlinkCore to newSymlink) fs

/-- [fs.op.create.symlink]/2: `new_symlink` resolves to a symbolic link
containing `to`. -/
theorem createSymlinkCore_ensures (to : Path) (p : Path) (fs : FS) (c : List String) (n : String)
    (d : Node) (hroot : fs.root.isDir = true) (hp : fs.parentLocation p = .ok (c, n))
    (hd : fs.lookupDir? c = some d) (hne : fs.entryAt? c n = none)
    (hc : fs.impl.symlinkSupport = SymlinkSupport.all) :
    createSymlinkCore to p fs = (fs.modifyDir c (·.addChild n (.symlink to 0o777)), .ok ()) ∧
      (fs.modifyDir c (·.addChild n (.symlink to 0o777))).entryAt? c n = some (.symlink to 0o777) := by
  simp only [createSymlinkCore, FS.symlinkPrim, hp, hne, FS.existsAt, Option.isSome_none]
  simp only [Impl.canCreateSymlink, SymlinkSupport.supports, hc, Bool.not_true, reduceIte]
  refine ⟨rfl, FS.entryAt?_addChild fs c d n _ hroot hd ?_⟩
  simp only [FS.entryAt?, hd, Option.bind_some] at hne
  exact hne

/-- An existing entry at `new_symlink` makes `create_symlink` fail with
`eexist`. -/
theorem createSymlinkCore_exists (to : Path) (p : Path) (fs : FS) (c : List String) (n : String)
    (e : Node) (hp : fs.parentLocation p = .ok (c, n)) (he : fs.entryAt? c n = some e) :
    createSymlinkCore to p fs = (fs, .error .eexist) := by
  simp [createSymlinkCore, FS.symlinkPrim, hp, he, FS.existsAt]

/-- Core of `create_directory_symlink(to, new_symlink)`
([fs.op.create.directory.symlink]/1–2): as if by POSIX `symlink`; the
postcondition is that `new_symlink` resolves to a directory, which holds
when `to` does. -/
def createDirectorySymlinkCore (to : Path) (newSymlink : Path) : Outcome FS Unit :=
  FS.symlinkPrim to newSymlink

/-- `void create_directory_symlink(const path& to, const path& new_symlink, error_code& ec) noexcept;` -/
def createDirectorySymlinkEc (to newSymlink : Path) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (createDirectorySymlinkCore to newSymlink) fs

/-- `void create_directory_symlink(const path& to, const path& new_symlink);` -/
def createDirectorySymlink (to newSymlink : Path) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some to) (some newSymlink) (createDirectorySymlinkCore to newSymlink) fs

/-- [fs.op.create.directory.symlink]/2: `new_symlink` resolves to a symbolic
link whose target is `to`. -/
theorem createDirectorySymlinkCore_ensures (to : Path) (p : Path) (fs : FS) (c : List String)
    (n : String) (d : Node) (hroot : fs.root.isDir = true) (hp : fs.parentLocation p = .ok (c, n))
    (hd : fs.lookupDir? c = some d) (hne : fs.entryAt? c n = none)
    (hc : fs.impl.symlinkSupport = SymlinkSupport.all) :
    createDirectorySymlinkCore to p fs = (fs.modifyDir c (·.addChild n (.symlink to 0o777)), .ok ()) ∧
      (fs.modifyDir c (·.addChild n (.symlink to 0o777))).entryAt? c n = some (.symlink to 0o777) :=
  createSymlinkCore_ensures to p fs c n d hroot hp hd hne hc

/-- [fs.op.create.dir.symlk]/4: on an operating system that requires link
creation to identify directory links, `create_symlink` is not a reliable way
to create a directory symlink: the implementation records this in
`Impl.symlinkDirFlag`, and `symlinkToDirReliable` is false exactly then (or
when directory links are unsupported). -/
theorem Impl.symlinkToDirReliable_iff (I : Impl) :
    I.symlinkToDirReliable = true ↔ I.symlinkDirFlag = false ∧ I.symlinkSupport.supports FileType.directory = true := by
  simp only [Impl.symlinkToDirReliable, Bool.and_eq_true, Bool.not_eq_true']

/-- [fs.op.create.symlink]/4, [fs.op.create.dir.symlk]/5: a symbolic link can
be created only if the implementation supports it; `create_symlink` reports
`enotsup` otherwise. -/
theorem createSymlinkCore_unsupported (to : Path) (p : Path) (fs : FS) (c : List String) (n : String)
    (hp : fs.parentLocation p = .ok (c, n)) (hne : fs.entryAt? c n = none)
    (hu : fs.impl.symlinkSupport = SymlinkSupport.none) :
    createSymlinkCore to p fs = (fs, .error .enotsup) := by
  simp only [createSymlinkCore, FS.symlinkPrim, hp, hne, FS.existsAt, Option.isSome_none, hu,
    Impl.canCreateSymlink, SymlinkSupport.supports, Bool.not_false]
  rw [if_neg (by simp)]
  simp only [if_true]

/-! ## [fs.op.create.hard.lk] -/

/-- Core of `create_hard_link(to, new_hard_link)` ([fs.op.create.hard.lk]/1–2):
establishes the postcondition as if by POSIX `link`. -/
def createHardLinkCore (to : Path) (newHardLink : Path) : Outcome FS Unit :=
  FS.linkPrim to newHardLink

/-- `void create_hard_link(const path& to, const path& new_hard_link, error_code& ec) noexcept;` -/
def createHardLinkEc (to newHardLink : Path) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (createHardLinkCore to newHardLink) fs

/-- `void create_hard_link(const path& to, const path& new_hard_link);` -/
def createHardLink (to newHardLink : Path) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some to) (some newHardLink) (createHardLinkCore to newHardLink) fs

/-- [fs.op.create.hard.lk]/2: postcondition `exists(to) && exists(new_hard_link)
&& equivalent(to, new_hard_link)`: the new entry refers to the same file id
as the entry `to` resolves to, and `to` is unchanged. -/
theorem createHardLinkCore_ensures (to : Path) (p : Path) (fs : FS) (ca : List String) (na : String)
    (id : Nat) (c : List String) (n : String) (d : Node) (hroot : fs.root.isDir = true)
    (hres : fs.resolve to = .ok ⟨ca, some (na, .file id)⟩)
    (hp : fs.parentLocation p = .ok (c, n)) (hd : fs.lookupDir? c = some d)
    (hne : fs.entryAt? c n = none) (hs : fs.impl.supportsHardLinks = true)
    (hl : ∀ m, fs.impl.maxHardLinks = some m → fs.hardLinkCount id < m) :
    createHardLinkCore to p fs = (fs.modifyDir c (·.addChild n (.file id)), .ok ()) ∧
      (fs.modifyDir c (·.addChild n (.file id))).entryAt? c n = some (.file id) := by
  have hent : (fs.modifyDir c (·.addChild n (.file id))).entryAt? c n = some (.file id) :=
    FS.entryAt?_addChild fs c d n _ hroot hd (by simpa only [FS.entryAt?, hd, Option.bind_some] using hne)
  simp only [createHardLinkCore, FS.linkPrim, hres, hs, Option.isSome_none]
  rw [ite_eq_right (by simp)]
  simp only [FS.linkExisting, hp, hne, FS.existsAt, Option.isSome_none]
  rw [ite_eq_right (by simp)]
  cases hm : fs.impl.maxHardLinks with
  | none => exact ⟨rfl, hent⟩
  | some m =>
    have hlt := hl m hm
    simp only [hm, reduceIte]
    rw [ite_eq_right (by omega)]
    exact ⟨rfl, hent⟩

/-- [fs.op.create.hard.lk]/4: without hard link support the operation fails
with `eperm`. -/
theorem createHardLinkCore_unsupported (to p : Path) (fs : FS) (ca : List String) (na : String)
    (id : Nat) (hs : fs.impl.supportsHardLinks = false)
    (hres : fs.resolve to = .ok ⟨ca, some (na, .file id)⟩) :
    createHardLinkCore to p fs = (fs, .error .eperm) :=
  FS.linkPrim_unsupported to p fs ca na id hs hres

/-- [fs.op.create.hard.lk]/4: a file that already has the maximum number of
links allowed by the file system cannot be linked again (`emlink`). -/
theorem createHardLinkCore_tooManyLinks (to p : Path) (fs : FS) (ca : List String) (na : String)
    (id m : Nat) (hs : fs.impl.supportsHardLinks = true) (hm : fs.impl.maxHardLinks = some m)
    (hc : m ≤ fs.hardLinkCount id) (hres : fs.resolve to = .ok ⟨ca, some (na, .file id)⟩) :
    createHardLinkCore to p fs = (fs, .error .emlink) :=
  FS.linkPrim_emlink to p fs ca na id m hs hm hc hres

/-- A directory cannot be hard-linked ([fs.op.create.hard.lk]/2 remark, POSIX
`EPERM`). -/
theorem createHardLinkCore_dir (to : Path) (p : Path) (fs : FS) (ca : List String) (na : String)
    (m : Perms) (t : Int) (es : List (String × Node))
    (hres : fs.resolve to = .ok ⟨ca, some (na, .dir m t es)⟩) :
    createHardLinkCore to p fs = (fs, .error .eperm) := by
  simp [createHardLinkCore, FS.linkPrim, hres]

/-! ## [fs.op.copy.symlink] -/

/-- Core of `copy_symlink(existing_symlink, new_symlink)`
([fs.op.copy.symlink]/1–2): `read_symlink(existing)` followed by
`create_symlink` (or `create_directory_symlink` when the link resolves to a
directory) with the new path. -/
def copySymlinkCore (existing newSymlink : Path) : Outcome FS Unit := fun fs =>
  match readSymlinkCore existing fs with
  | (_, .error e) => (fs, .error e)
  | (_, .ok t) =>
      if (FS.isDirectoryEc existing fs).2.1 then
        createDirectorySymlinkCore t newSymlink fs
      else createSymlinkCore t newSymlink fs

/-- `void copy_symlink(const path& existing_symlink, const path& new_symlink, error_code& ec) noexcept;` -/
def copySymlinkEc (existing newSymlink : Path) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (copySymlinkCore existing newSymlink) fs

/-- `void copy_symlink(const path& existing_symlink, const path& new_symlink);` -/
def copySymlink (existing newSymlink : Path) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some existing) (some newSymlink) (copySymlinkCore existing newSymlink) fs

/-- If `existing_symlink` is not a symbolic link, the error of `read_symlink`
is reported. -/
theorem copySymlinkCore_not_symlink (existing newSymlink : Path) (fs : FS) (e : OSErr)
    (h : (readSymlinkCore existing fs).2 = .error e) :
    (copySymlinkCore existing newSymlink fs).2 = .error e := by
  simp only [copySymlinkCore]
  have h' : readSymlinkCore existing fs = ((readSymlinkCore existing fs).1, .error e) := by
    simp [Prod.ext_iff, h]
  rw [h']

/-- The copy of a symbolic link to a non-directory is a symbolic link with
the same target. -/
theorem copySymlinkCore_ok (existing newSymlink : Path) (fs fs' : FS) (t : Path)
    (h : (readSymlinkCore existing fs).2 = .ok t)
    (hd : (FS.isDirectoryEc existing fs).2.1 = false)
    (hc : createSymlinkCore t newSymlink fs = (fs', .ok ())) :
    (copySymlinkCore existing newSymlink fs) = (fs', .ok ()) := by
  simp only [copySymlinkCore]
  have h' : readSymlinkCore existing fs = ((readSymlinkCore existing fs).1, .ok t) := by
    simp [Prod.ext_iff, h]
  rw [h']
  simp only [hd, Bool.false_eq_true, ite_false]
  exact hc

/-- The copy of a symbolic link to a directory is a directory symbolic link
with the same target. -/
theorem copySymlinkCore_dir_ok (existing newSymlink : Path) (fs fs' : FS) (t : Path)
    (h : (readSymlinkCore existing fs).2 = .ok t)
    (hd : (FS.isDirectoryEc existing fs).2.1 = true)
    (hc : createDirectorySymlinkCore t newSymlink fs = (fs', .ok ())) :
    (copySymlinkCore existing newSymlink fs) = (fs', .ok ()) := by
  simp only [copySymlinkCore]
  have h' : readSymlinkCore existing fs = ((readSymlinkCore existing fs).1, .ok t) := by
    simp [Prod.ext_iff, h]
  rw [h']
  simp only [hd, ite_true]
  exact hc

end CppStd.Iostreams.Part11
