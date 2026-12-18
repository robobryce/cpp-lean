/-
  Copyright (c) 2026 The C++ Standard Formalization Contributors.
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
/-
  # Filesystem operations: copying, removal, renaming and attribute updates

  Source: [iostreams.tex] lines 17228–17412 ([fs.op.copy]), 17413–17492
  ([fs.op.copy.file]), 18002–18043 ([fs.op.is.empty]), 18221–18266
  ([fs.op.last.write.time]), 18267–18305 ([fs.op.permissions]), 18413–18481
  ([fs.op.remove], [fs.op.remove.all]), 18482–18517 ([fs.op.rename]),
  18518–18537 ([fs.op.resize.file]), 18538–18574 ([fs.op.space]).

  Every operation is given as a core `Outcome FS α` function modelling the
  "as if by POSIX" effects, with the `error_code` and throwing overloads
  derived from it through `ecOverload` / `throwingOverload`.
-/
import CppStd.Core
import CppStd.Iostreams.Part11.Path
import CppStd.Iostreams.Part11.Errors
import CppStd.Iostreams.Part11.Types
import CppStd.Iostreams.Part11.FileSystem
import CppStd.Iostreams.Part11.OpsStatus
import CppStd.Iostreams.Part11.OpsCreate

namespace CppStd.Iostreams.Part11

/-! ## [fs.op.copy.file] -/

/-- The `copy_options` passed to `copy_file` by `copy`: the existing-file
options of `o`, with `skip_existing` when inside a recursive copy
([fs.op.copy]/5: "the copy is skipped" for existing files in a recursive copy). -/
def copyOptionsForFile (o : CopyOptions) : CopyOptions :=
  { skipExisting := o.inRecursive || o.skipExisting, overwriteExisting := o.overwriteExisting,
    updateExisting := o.updateExisting }

/-- Core of `copy_file(from, to, options)` ([fs.op.copy.file]/3–6): reports
an error when `from` is not a regular file, when `to` exists but is not a
regular file, when `to` is equivalent to `from`, or when `to` exists and none
of `skip_existing`, `overwrite_existing`, `update_existing` is set; otherwise
copies the contents and attributes of `from` to `to` (a new file with the
same size, kind, permissions and time as the file `from` resolves to) unless
`to` exists with `skip_existing` set, or with `update_existing` set and
`from` not more recent than `to`. Returns `true` if the file was copied. -/
def copyFileCore (src dst : Path) (options : CopyOptions) : Outcome FS Bool := fun fs =>
  match fs.resolve src with
  | .error e => (fs, .error e)
  | .ok loc₁ =>
      match loc₁.entry with
      | some (_, .file id₁) =>
          match fs.file? id₁ with
          | none => (fs, .error .eio)
          | some f₁ =>
              if FileKind.regular = f₁.kind then (
                match fs.parentLocation dst with
                | .error e => (fs, .error e)
                | .ok (c₂, n₂) =>
                    match fs.entryAt? c₂ n₂ with
                    | none =>
                        let r := fs.addFile f₁
                        (r.1.modifyDir c₂ (fun d => d.addChild n₂ (Node.file r.2)), .ok true)
                    | some (Node.dir _ _ _) => (fs, .error .eisdir)
                    | some (Node.symlink _ _) => (fs, .error .einval)
                    | some (Node.file id₂) =>
                        if id₂ = id₁ then (fs, .error .eperm)
                        else if options.skipExisting then (fs, .ok false)
                        else if options.overwriteExisting then
                          (fs.modifyFile id₂ (fun _ => f₁), .ok true)
                        else if options.updateExisting then
                          match fs.file? id₂ with
                          | some f₂ => if f₂.mtime < f₁.mtime then (fs.modifyFile id₂ (fun _ => f₁), .ok true)
                                        else (fs, .ok false)
                          | none => (fs, .error .eio)
                        else (fs, .error .eexist))
              else (fs, .error .einval)
      | some (_, .dir _ _ _) => (fs, .error .einval)
      | _ => (fs, .error .einval)

/-- `bool copy_file(const path& from, const path& to, copy_options options, error_code& ec) noexcept;` -/
def copyFileOptionsEc (src dst : Path) (options : CopyOptions) (fs : FS) : FS × (Bool × ErrorCode) :=
  ecOverload (fun _ => false) (copyFileCore src dst options) fs

/-- `bool copy_file(const path& from, const path& to, copy_options options);` -/
def copyFileOptions (src dst : Path) (options : CopyOptions) (fs : FS) : FS × Except FileSystemError Bool :=
  throwingOverload (some src) (some dst) (copyFileCore src dst options) fs

/-- `bool copy_file(const path& from, const path& to, error_code& ec) noexcept;`:
`copy_file(from, to, copy_options::none, ec)`. -/
def copyFileEc (src dst : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  copyFileOptionsEc src dst CopyOptions.none fs

/-- `bool copy_file(const path& from, const path& to);` -/
def copyFile (src dst : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  copyFileOptions src dst CopyOptions.none fs

/-- `copy_file` reports an error when `to` exists and none of the three
existing-file options is set ([fs.op.copy.file]/4, `eexist`). -/
theorem copyFileCore_exists_none (src dst : Path) (fs : FS) (c₁ c₂ : List String) (n₁ n₂ : String)
    (id₁ id₂ : Nat) (f₁ : FileNode)
    (h₁ : fs.resolve src = .ok ⟨c₁, some (n₁, .file id₁)⟩)
    (hs : fs.file? id₁ = some f₁) (hr : f₁.kind = .regular)
    (h₂ : fs.parentLocation dst = .ok (c₂, n₂)) (he : fs.entryAt? c₂ n₂ = some (.file id₂))
    (hne : id₂ ≠ id₁) : copyFileCore src dst {} fs = (fs, .error .eexist) := by
  simp only [copyFileCore, h₁, hs, hr, h₂, he, hne]
  simp [CopyOptions.none]

/-- With `skip_existing` set and `to` an existing regular file, nothing is
copied and the result is `false` ([fs.op.copy.file]/6 "no effects"). -/
theorem copyFileCore_skip_existing (src dst : Path) (fs : FS) (c₁ c₂ : List String) (n₁ n₂ : String)
    (id₁ id₂ : Nat) (f₁ : FileNode)
    (h₁ : fs.resolve src = .ok ⟨c₁, some (n₁, .file id₁)⟩)
    (hs : fs.file? id₁ = some f₁) (hr : f₁.kind = .regular)
    (h₂ : fs.parentLocation dst = .ok (c₂, n₂)) (he : fs.entryAt? c₂ n₂ = some (.file id₂))
    (hne : id₂ ≠ id₁) : copyFileCore src dst { skipExisting := true } fs = (fs, .ok false) := by
  simp only [copyFileCore, h₁, hs, hr, h₂, he, hne]
  simp

/-- With `overwrite_existing` set, the contents and attributes of `from`
replace those of `to` and the result is `true` ([fs.op.copy.file]/5). -/
theorem copyFileCore_overwrite_existing (src dst : Path) (fs : FS) (c₁ c₂ : List String) (n₁ n₂ : String)
    (id₁ id₂ : Nat) (f₁ : FileNode)
    (h₁ : fs.resolve src = .ok ⟨c₁, some (n₁, .file id₁)⟩)
    (hs : fs.file? id₁ = some f₁) (hr : f₁.kind = .regular)
    (h₂ : fs.parentLocation dst = .ok (c₂, n₂)) (he : fs.entryAt? c₂ n₂ = some (.file id₂))
    (hne : id₂ ≠ id₁) :
    copyFileCore src dst { overwriteExisting := true } fs = (fs.modifyFile id₂ (fun _ => f₁), .ok true) := by
  simp only [copyFileCore, h₁, hs, hr, h₂, he, hne]
  simp

/-- With `update_existing` set, an older `to` is overwritten ([fs.op.copy.file]/5,
"from is more recent than to"). -/
theorem copyFileCore_update_existing_older (src dst : Path) (fs : FS) (c₁ c₂ : List String)
    (n₁ n₂ : String) (id₁ id₂ : Nat) (f₁ f₂ : FileNode)
    (h₁ : fs.resolve src = .ok ⟨c₁, some (n₁, .file id₁)⟩)
    (hs : fs.file? id₁ = some f₁) (hr : f₁.kind = .regular)
    (h₂ : fs.parentLocation dst = .ok (c₂, n₂)) (he : fs.entryAt? c₂ n₂ = some (.file id₂))
    (hne : id₂ ≠ id₁) (hd : fs.file? id₂ = some f₂) (hm : f₂.mtime < f₁.mtime) :
    copyFileCore src dst { updateExisting := true } fs = (fs.modifyFile id₂ (fun _ => f₁), .ok true) := by
  simp only [copyFileCore, h₁, hs, hr, h₂, he, hne, hd, hm]
  simp

/-- With `update_existing` set and `to` not older than `from`, nothing is
copied ([fs.op.copy.file]/6). -/
theorem copyFileCore_update_existing_newer (src dst : Path) (fs : FS) (c₁ c₂ : List String)
    (n₁ n₂ : String) (id₁ id₂ : Nat) (f₁ f₂ : FileNode)
    (h₁ : fs.resolve src = .ok ⟨c₁, some (n₁, .file id₁)⟩)
    (hs : fs.file? id₁ = some f₁) (hr : f₁.kind = .regular)
    (h₂ : fs.parentLocation dst = .ok (c₂, n₂)) (he : fs.entryAt? c₂ n₂ = some (.file id₂))
    (hne : id₂ ≠ id₁) (hd : fs.file? id₂ = some f₂) (hm : ¬ f₂.mtime < f₁.mtime) :
    copyFileCore src dst { updateExisting := true } fs = (fs, .ok false) := by
  simp only [copyFileCore, h₁, hs, hr, h₂, he, hne, hd, hm]
  simp

/-- An existing directory at `to` is an error (`eisdir`, [fs.op.copy.file]/4:
`exists(to) && !is_regular_file(to)`). -/
theorem copyFileCore_to_dir (src dst : Path) (options : CopyOptions) (fs : FS) (c₁ c₂ : List String)
    (n₁ n₂ : String) (id₁ : Nat) (f₁ : FileNode) (p : Perms) (t : Int) (es : List (String × Node))
    (h₁ : fs.resolve src = .ok ⟨c₁, some (n₁, .file id₁)⟩)
    (hs : fs.file? id₁ = some f₁) (hr : f₁.kind = .regular)
    (h₂ : fs.parentLocation dst = .ok (c₂, n₂)) (he : fs.entryAt? c₂ n₂ = some (.dir p t es)) :
    copyFileCore src dst options fs = (fs, .error .eisdir) := by
  simp only [copyFileCore, h₁, hs, hr, h₂, he, ite_true]

/-- A directory `from` is not a regular file ([fs.op.copy.file]/4). -/
theorem copyFileCore_from_dir (src dst : Path) (options : CopyOptions) (fs : FS) (c₁ : List String)
    (n₁ : String) (p : Perms) (t : Int) (es : List (String × Node))
    (h₁ : fs.resolve src = .ok ⟨c₁, some (n₁, .dir p t es)⟩) :
    copyFileCore src dst options fs = (fs, .error .einval) := by
  simp only [copyFileCore, h₁]

/-- When `to` does not exist, a new file with the attributes of `from` is
created and the result is `true` ([fs.op.copy.file]/5). -/
theorem copyFileCore_new_file (src dst : Path) (options : CopyOptions) (fs : FS) (c₁ c₂ : List String)
    (n₁ n₂ : String) (id₁ : Nat) (f₁ : FileNode)
    (h₁ : fs.resolve src = .ok ⟨c₁, some (n₁, .file id₁)⟩)
    (hs : fs.file? id₁ = some f₁) (hr : f₁.kind = .regular)
    (h₂ : fs.parentLocation dst = .ok (c₂, n₂)) (he : fs.entryAt? c₂ n₂ = none) :
    copyFileCore src dst options fs =
      ((fs.addFile f₁).1.modifyDir c₂ (fun d => d.addChild n₂ (Node.file (fs.addFile f₁).2)), .ok true) := by
  simp only [copyFileCore, h₁, hs, hr, h₂, he, ite_true]

/-! ## [fs.op.copy] -/

/-- Core of `copy(from, to, options)` ([fs.op.copy]/4–7), with an explicit
fuel bounding the depth of recursive directory copies (symbolic link loops
are already cut off by the resolver, so the fuel only bounds traversal). -/
def copyCoreFuel : Nat → Path → Path → CopyOptions → Outcome FS Unit
  | 0, _, _, _ => fun fs => (fs, .error .eloop)
  | f + 1, src, dst, options => fun fs =>
      -- the status of `from` is a `symlink_status` when symbolic links are not followed
      match (if options.copySymlinks || options.skipSymlinks || options.createSymlinks then
          fs.resolveNoFollow src else fs.resolve src) with
      | .error e => (fs, .error e)
      | .ok loc =>
          match loc.entry with
          | some (_, .symlink _ _) =>
              if options.skipSymlinks then (fs, .ok ())
              else if options.createSymlinks then createSymlinkCore src dst fs
              else copySymlinkCore src dst fs
          | _ =>
              if loc.isDir then
                match equivalentCore src dst fs with
                | (_, .ok true) => (fs, .error .eperm)
                | _ =>
                  match fs.resolveNoFollow dst with
                  | .ok tloc => if tloc.isDir then copyDirFuel f src dst loc options fs else (fs, .error .eisdir)
                  | .error _ => copyDirFuel f src dst loc options fs
              else if options.directoriesOnly then (fs, .ok ())
              else if options.createHardLinks then createHardLinkCore src dst fs
              else
                match copyFileCore src dst (copyOptionsForFile options) fs with
                | (fs', .ok _) => (fs', .ok ())
                | (fs', .error e) => (fs', .error e)
where
  /-- Create the directory `to` (unless it exists as a directory) and, when
  `recursive` is set, copy each entry of the directory `loc`. -/
  copyDirFuel (f : Nat) (src dst : Path) (loc : Location) (options : CopyOptions) : Outcome FS Unit := fun fs =>
    match FS.mkdirPrim dst Perms.all fs with
    | (fs', .error e) =>
        if e = .eexist then copyEntriesFuel f src dst loc options fs' else (fs', .error e)
    | (fs', .ok _) => copyEntriesFuel f src dst loc options fs'
  /-- Copy the entries of the directory `loc` when `recursive` is set. -/
  copyEntriesFuel (f : Nat) (src dst : Path) (loc : Location) (options : CopyOptions) : Outcome FS Unit := fun fs =>
    if options.recursive then
      match loc.entry with
      | none => (fs, .ok ())
      | some (n, e) =>
          match fs.lookupDir? (n :: loc.dir) with
          | none => (fs, .error .enotdir)
          | some d =>
              d.children.foldl (fun acc (name, _) =>
                match acc with
                | (fs'', .error _) => acc
                | (fs'', .ok ()) =>
                    copyCoreFuel f (fs.os.appendElement src name) (fs.os.appendElement dst name)
                      { options with inRecursive := true } fs'')
            (fs, .ok ())
    else (fs, .ok ())

/-- Core of `copy(from, to, options)`. -/
def copyCore (src dst : Path) (options : CopyOptions) : Outcome FS Unit :=
  copyCoreFuel symLoopMax src dst options

/-- `void copy(const path& from, const path& to, copy_options options, error_code& ec);` -/
def copyOptionsEc (src dst : Path) (options : CopyOptions) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (copyCore src dst options) fs

/-- `void copy(const path& from, const path& to, error_code& ec);`:
`copy(from, to, copy_options::none, ec)`. -/
def copyEc (src dst : Path) (fs : FS) : FS × (Unit × ErrorCode) := copyOptionsEc src dst CopyOptions.none fs

/-- `void copy(const path& from, const path& to, copy_options options);` -/
def copyOptions (src dst : Path) (options : CopyOptions) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some src) (some dst) (copyCore src dst options) fs

/-- `void copy(const path& from, const path& to);` -/
def copy (src dst : Path) (fs : FS) : FS × Except FileSystemError Unit := copyOptions src dst CopyOptions.none fs

/-- An unresolvable `from` reports the resolution error ([fs.op.copy]/5:
"exists(f) is false"). -/
theorem copyCore_not_exists (src dst : Path) (options : CopyOptions) (fs : FS) (e : OSErr)
    (h : (if options.copySymlinks || options.skipSymlinks || options.createSymlinks then
          fs.resolveNoFollow src else fs.resolve src) = .error e) :
    copyCore src dst options fs = (fs, .error e) := by
  simp only [copyCore, symLoopMax, copyCoreFuel, h]

/-- Copying a directory onto an existing non-directory reports `eisdir`
([fs.op.copy]/5: "is_directory(f) && is_regular_file(t)"). -/
theorem copyCore_dir_to_file (src dst : Path) (options : CopyOptions) (fs : FS) (loc : Location)
    (tloc : Location) (n : String) (p : Perms) (m : Int) (es : List (String × Node))
    (h : (if options.copySymlinks || options.skipSymlinks || options.createSymlinks then
          fs.resolveNoFollow src else fs.resolve src) = .ok loc)
    (hle : loc.entry = some (n, Node.dir p m es))
    (he : (equivalentCore src dst fs).2 ≠ .ok true)
    (hd : loc.isDir = true)
    (ht : fs.resolveNoFollow dst = .ok tloc) (htnd : tloc.isDir = false) :
    copyCore src dst options fs = (fs, .error .eisdir) := by
  simp only [copyCore, symLoopMax, copyCoreFuel, h, hle, hd]
  rcases heq : equivalentCore src dst fs with ⟨_, e⟩
  cases e with
  | ok b =>
      cases b with
      | true => exact (he (by rw [heq])).elim
      | false =>
        rw [ht]
        simp only [htnd, Bool.false_eq_true, ite_false, ite_true]
  | error _ =>
    rw [ht]
    simp only [htnd, Bool.false_eq_true, ite_false, ite_true]
/-- Skipping symbolic links: a symbolic link `from` is ignored ([fs.op.copy]/5
with `skip_symlinks`). -/
theorem copyCore_skip_symlink (src dst : Path) (options : CopyOptions) (fs : FS) (loc : Location)
    (n : String) (t : Path) (m : Perms) (h : fs.resolveNoFollow src = .ok loc)
    (he : loc.entry = some (n, Node.symlink t m))
    (hs : options.skipSymlinks = true)
    (ho : options.copySymlinks || options.skipSymlinks || options.createSymlinks = true) :
    copyCore src dst options fs = (fs, .ok ()) := by
  simp only [copyCore, symLoopMax, copyCoreFuel, h, he, hs, Bool.or_true, Bool.true_or, reduceIte]

/-- A regular file is copied by `copy_file` with the existing-file options
([fs.op.copy]/5). -/
theorem copyCore_regular_file (src dst : Path) (options : CopyOptions) (fs fs' : FS) (loc : Location)
    (n : String) (id : Nat) (hd : loc.isDir = false) (he : loc.entry = some (n, .file id))
    (h : (if options.copySymlinks || options.skipSymlinks || options.createSymlinks then
          fs.resolveNoFollow src else fs.resolve src) = .ok loc)
    (hdo : options.directoriesOnly = false) (hhl : options.createHardLinks = false)
    (hc : copyFileCore src dst (copyOptionsForFile options) fs = (fs', .ok true)) :
    copyCore src dst options fs = (fs', .ok ()) := by
  simp only [copyCore, symLoopMax, copyCoreFuel, h, he, hd, Bool.false_eq_true, ite_false, hdo, hhl, ite_true]
  rw [hc]

/-- Only the directory structure is copied with `directories_only`
([fs.op.copy]/5: non-directory files are not copied). -/
theorem copyCore_directories_only (src dst : Path) (options : CopyOptions) (fs : FS) (loc : Location)
    (n : String) (id : Nat) (hd : loc.isDir = false) (he : loc.entry = some (n, .file id))
    (h : (if options.copySymlinks || options.skipSymlinks || options.createSymlinks then
          fs.resolveNoFollow src else fs.resolve src) = .ok loc)
    (hdo : options.directoriesOnly = true) :
    copyCore src dst options fs = (fs, .ok ()) := by
  simp only [copyCore, symLoopMax, copyCoreFuel, h, he, hd, Bool.false_eq_true, ite_false, hdo, ite_true]

/-! ## [fs.op.remove] and [fs.op.remove.all] -/

/-- Core of `remove(p)` ([fs.op.remove]/1–3): removes `p` as if by POSIX
`remove`. A symbolic link is removed, not the file it resolves to. Returns
`false` when `p` does not exist. -/
def removeCore (p : Path) : Outcome FS Bool := FS.unlinkPrim p

/-- `bool remove(const path& p, error_code& ec) noexcept;` -/
def removeEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  ecOverload (fun _ => false) (removeCore p) fs

/-- `bool remove(const path& p);` -/
def remove (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  throwingOverload (some p) none (removeCore p) fs

mutual
  /-- The number of entries removed by `remove_all` for a directory: the
  directory itself, each entry, and recursively the contents of subdirectories. -/
  def removeAllCount : Node → Nat
    | .dir _ _ es => es.length + removeAllCountList es
    | _ => 1

  def removeAllCountList : List (String × Node) → Nat
    | [] => 0
    | e :: es => removeAllCount e.2 + removeAllCountList es
end

/-- Core of `remove_all(p)` ([fs.op.remove.all]/2–3): removes `p` and its
contents recursively, as if by POSIX `remove` applied to each entry; returns
the number of entries removed (0 if `p` does not exist). -/
def removeAllCore (p : Path) : Outcome FS Nat := fun fs =>
  match fs.parentLocation p with
  | .error _ => (fs, .ok 0)
  | .ok (c, n) =>
      match fs.entryAt? c n with
      | none => (fs, .ok 0)
      | some e =>
          match FS.unlinkPrim p fs with
          | (fs', .ok _) => (fs', .ok (removeAllCount e))
          | (fs', .error err) => (fs', .error err)

/-- `uintmax_t remove_all(const path& p, error_code& ec) noexcept;` -/
def removeAllEc (p : Path) (fs : FS) : FS × (Nat × ErrorCode) :=
  ecOverload (fun _ => 0) (removeAllCore p) fs

/-- `uintmax_t remove_all(const path& p);` -/
def removeAll (p : Path) (fs : FS) : FS × Except FileSystemError Nat :=
  throwingOverload (some p) none (removeAllCore p) fs

/-- Removing a path that does not exist removes nothing ([fs.op.remove.all]/2
"otherwise removes nothing"). -/
theorem removeAllCore_not_exists (p : Path) (fs : FS) (c : List String) (n : String)
    (hp : fs.parentLocation p = .ok (c, n)) (he : fs.entryAt? c n = none) :
    removeAllCore p fs = (fs, .ok 0) := by
  simp only [removeAllCore, hp, he]

/-- Removing a regular file removes exactly one entry ([fs.op.remove.all]/2). -/
theorem removeAllCore_file (p : Path) (fs fs' : FS) (c : List String) (n : String) (id : Nat)
    (hp : fs.parentLocation p = .ok (c, n)) (he : fs.entryAt? c n = some (.file id))
    (hu : FS.unlinkPrim p fs = (fs', .ok true)) :
    removeAllCore p fs = (fs', .ok 1) := by
  simp only [removeAllCore, hp, he, hu]
  rfl

/-! ## [fs.op.rename] -/

/-- Core of `rename(old, new_p)` ([fs.op.rename]/1–2): the semantics of
POSIX `rename`: `old` must exist; if `new_p` exists it is replaced; a
directory can only be replaced by an empty directory; renaming a directory
into its own subtree fails with `einval`. -/
def renameCore (old new_p : Path) : Outcome FS Unit := FS.renamePrim old new_p

/-- `void rename(const path& old_p, const path& new_p, error_code& ec) noexcept;` -/
def renameEc (old new_p : Path) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (renameCore old new_p) fs

/-- `void rename(const path& old_p, const path& new_p);` -/
def rename (old new_p : Path) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some old) (some new_p) (renameCore old new_p) fs

/-- Renaming a non-existent path fails with `noent` ([fs.op.rename]/1: "if
`old_p` does not exist an error is reported"). -/
theorem renameCore_not_exists (old new_p : Path) (fs : FS) (co cn : List String) (no nn : String)
    (ho : fs.parentLocation old = .ok (co, no)) (hn : fs.parentLocation new_p = .ok (cn, nn))
    (he : fs.entryAt? co no = none) : renameCore old new_p fs = (fs, .error .noent) := by
  simp only [renameCore, FS.renamePrim, ho, hn, he]

/-- Renaming to the same existing entity is a no-op ([fs.op.rename]/1: "if
`new_p` resolves to an existing file identical to `old_p` ... no effect"). -/
theorem renameCore_same_entity (old new_p : Path) (fs : FS) (co cn : List String) (no nn : String)
    (eo en : Node) (ho : fs.parentLocation old = .ok (co, no)) (hn : fs.parentLocation new_p = .ok (cn, nn))
    (heo : fs.entryAt? co no = some eo) (hen : fs.entryAt? cn nn = some en)
    (hs : (⟨co, some (no, eo)⟩ : Location).sameEntity ⟨cn, some (nn, en)⟩)
    (hd : eo.isDir = false) :
    renameCore old new_p fs = (fs, .ok ()) := by
  simp only [renameCore, FS.renamePrim, ho, hn, heo, hen, hs, hd]
  rfl

/-! ## [fs.op.resize.file] -/

/-- Core of `resize_file(p, new_size)` ([fs.op.resize.resize]/1–2): as if by
POSIX `truncate`. -/
def resizeFileCore (p : Path) (newSize : Nat) : Outcome FS Unit := FS.truncatePrim p newSize

/-- `void resize_file(const path& p, uintmax_t new_size, error_code& ec) noexcept;` -/
def resizeFileEc (p : Path) (newSize : Nat) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (resizeFileCore p newSize) fs

/-- `void resize_file(const path& p, uintmax_t new_size);` -/
def resizeFile (p : Path) (newSize : Nat) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some p) none (resizeFileCore p newSize) fs

/-- Resizing a regular file sets its size ([fs.op.resize.file]/1: "the
file is truncated or zero-filled as necessary"). -/
theorem resizeFileCore_regular (p : Path) (newSize : Nat) (fs : FS) (c : List String) (n : String)
    (id : Nat) (f : FileNode) (h : fs.resolve p = .ok ⟨c, some (n, .file id)⟩)
    (hf : fs.file? id = some f) (hr : f.kind = .regular) :
    resizeFileCore p newSize fs = (fs.modifyFile id (fun n => { n with size := newSize }), .ok ()) := by
  simp [resizeFileCore, FS.truncatePrim, h, hf, hr]

/-- Resizing a directory fails with `eisdir` (POSIX `truncate` on a directory
fails with `EISDIR`; [fs.op.resize.file]/1 reports the error). -/
theorem resizeFileCore_dir (p : Path) (newSize : Nat) (fs : FS) (c : List String) (n : String)
    (pm : Perms) (t : Int) (es : List (String × Node)) (h : fs.resolve p = .ok ⟨c, some (n, .dir pm t es)⟩) :
    resizeFileCore p newSize fs = (fs, .error .eisdir) := by
  simp only [resizeFileCore, FS.truncatePrim, h]

/-! ## [fs.op.permissions] -/

/-- Core of `permissions(p, prms, permopts)` ([fs.op.permissions]/2–5): as
if by POSIX `fchmodat`. The new permission bits are `resultingPerms(prms, prms,
current)` applied to the file `p` resolves to (to `p` itself when it is a
symbolic link and `perm_options::nofollow` is set); an error is reported when
`exactly_one(opts)` is not satisfied ([fs.op.permissions]/1). -/
def permissionsCore (p : Path) (prms : Perms) (opts : PermOptions) : Outcome FS Unit := fun fs =>
  match (if opts.nofollow then fs.resolveNoFollow p else fs.resolve p) with
  | .error e => (fs, .error e)
  | .ok loc =>
      let cur := match loc.entry with
        | some (_, e) => fs.nodePerms e
        | none => fs.nodePerms fs.root
      match PermOptions.resultingPerms opts prms cur with
      | none => (fs, .error .einval)
      | some newPerms => FS.chmodPrim p opts.nofollow newPerms fs

/-- `void permissions(const path& p, perms prms, perm_options opts, error_code& ec) noexcept;` -/
def permissionsOptsEc (p : Path) (prms : Perms) (opts : PermOptions) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (permissionsCore p prms opts) fs

/-- `void permissions(const path& p, perms prms, perm_options opts);` -/
def permissionsOpts (p : Path) (prms : Perms) (opts : PermOptions) (fs : FS) :
    FS × Except FileSystemError Unit :=
  throwingOverload (some p) none (permissionsCore p prms opts) fs

/-- `void permissions(const path& p, perms prms, error_code& ec) noexcept;`:
`permissions(p, prms, perm_options::replace, ec)`. -/
def permissionsEc (p : Path) (prms : Perms) (fs : FS) : FS × (Unit × ErrorCode) :=
  permissionsOptsEc p prms PermOptions.replaceOnly fs

/-- `void permissions(const path& p, perms prms);` -/
def permissions (p : Path) (prms : Perms) (fs : FS) : FS × Except FileSystemError Unit :=
  permissionsOpts p prms PermOptions.replaceOnly fs

/-- [fs.op.permissions]/3: with `perm_options::replace`, the file's
permissions become `prms`. -/
theorem permissionsCore_replace (p : Path) (prms : Perms) (fs : FS) (c : List String) (n : String)
    (id : Nat) (f : FileNode) (h : fs.resolve p = .ok ⟨c, some (n, .file id)⟩)
    (hf : fs.file? id = some f) :
    permissionsCore p prms PermOptions.replaceOnly fs =
      (fs.modifyFile id (fun n => { n with perms := prms }), .ok ()) := by
  simp only [permissionsCore, PermOptions.replaceOnly, h, hf, PermOptions.resultingPerms,
    PermOptions.exactlyOne, reduceIte, FS.chmodPrim]
  simp

/-- When more than one or none of `replace`, `add`, `remove` is set, an
error is reported ([fs.op.permissions]/1, [fs.op.permissions]/2). -/
theorem permissionsCore_bad_opts (p : Path) (prms : Perms) (opts : PermOptions) (fs : FS)
    (h : ¬opts.exactlyOne) :
    permissionsCore p prms opts fs =
      (match (if opts.nofollow then fs.resolveNoFollow p else fs.resolve p) with
       | .error e => (fs, .error e)
       | .ok _ => (fs, .error .einval)) := by
  simp only [permissionsCore]
  cases hr : (if opts.nofollow then fs.resolveNoFollow p else fs.resolve p) with
  | error _ => simp
  | ok _ =>
    simp only [PermOptions.resultingPerms, h]
    rfl

/-! ## [fs.op.last.write.time] -/

/-- Core of `last_write_time(p)` ([fs.op.last.write.time]/1–2): the time of
last data modification of the file `p` resolves to (an error if `p` cannot be
resolved); a symbolic link is followed. -/
def lastWriteTimeCore (p : Path) : Outcome FS FileTime := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok loc =>
      match loc.entry with
      | some (_, e) => (fs, .ok (FS.nodeMtime fs e))
      | none => (fs, .ok (FS.nodeMtime fs fs.root))

/-- Core of `last_write_time(p, new_time)` ([fs.op.last.write.time]/4–5): as
if by POSIX `futimens` on the file `p` resolves to. -/
def setLastWriteTimeCore (p : Path) (newTime : FileTime) : Outcome FS Unit :=
  FS.futimensPrim p newTime

/-- `file_time_type last_write_time(const path& p, error_code& ec) noexcept;` -/
def lastWriteTimeEc (p : Path) (fs : FS) : FS × (FileTime × ErrorCode) :=
  ecOverload (fun _ => 0) (lastWriteTimeCore p) fs

/-- `file_time_type last_write_time(const path& p);` -/
def lastWriteTime (p : Path) (fs : FS) : FS × Except FileSystemError FileTime :=
  throwingOverload (some p) none (lastWriteTimeCore p) fs

/-- `void last_write_time(const path& p, file_time_type new_time, error_code& ec) noexcept;` -/
def setLastWriteTimeEc (p : Path) (newTime : FileTime) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (setLastWriteTimeCore p newTime) fs

/-- `void last_write_time(const path& p, file_time_type new_time);` -/
def setLastWriteTime (p : Path) (newTime : FileTime) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some p) none (setLastWriteTimeCore p newTime) fs

/-- `last_write_time(p)` returns the modification time of the file `p`
resolves to ([fs.op.last.write.time]/2). -/
theorem lastWriteTimeCore_ok (p : Path) (fs : FS) (c : List String) (n : String) (e : Node)
    (h : fs.resolve p = .ok ⟨c, some (n, e)⟩) : lastWriteTimeCore p fs = (fs, .ok (FS.nodeMtime fs e)) := by
  simp only [lastWriteTimeCore, h]

/-- A path that cannot be resolved reports the resolution error. -/
theorem lastWriteTimeCore_err (p : Path) (fs : FS) (e : OSErr) (h : fs.resolve p = .error e) :
    lastWriteTimeCore p fs = (fs, .error e) := by
  simp only [lastWriteTimeCore, h]

/-- Setting the time of a regular file updates its modification time to the
new time rounded to the file system's granularity
([fs.op.last.write.time]/5: the postcondition `last_write_time(p) == new_time`
is not guaranteed because of coarse time granularity). -/
theorem setLastWriteTimeCore_regular (p : Path) (newTime : FileTime) (fs : FS) (c : List String)
    (n : String) (id : Nat) (h : fs.resolve p = .ok ⟨c, some (n, .file id)⟩) :
    setLastWriteTimeCore p newTime fs =
      (fs.modifyFile id (fun n => { n with mtime := fs.impl.roundTime newTime }), .ok ()) := by
  simp only [setLastWriteTimeCore, FS.futimensPrim, h]

/-- [fs.op.last.write.time]/5: with unit time granularity, the postcondition
`last_write_time(p) == new_time` does hold. -/
theorem setLastWriteTimeCore_regular_unit (p : Path) (newTime : FileTime) (fs : FS) (c : List String)
    (n : String) (id : Nat) (h : fs.resolve p = .ok ⟨c, some (n, .file id)⟩)
    (hg : fs.impl.timeGranularity = 1) :
    setLastWriteTimeCore p newTime fs = (fs.modifyFile id (fun n => { n with mtime := newTime }), .ok ()) := by
  rw [setLastWriteTimeCore_regular p newTime fs c n id h, fs.impl.roundTime_of_granularity_one hg]

/-! ## [fs.op.space] -/

/-- Core of `space(p)` ([fs.op.space]/2–3): as if by POSIX `statvfs` on `p`;
the members of the result are `frsize * blocks`, `frsize * bfree`,
`frsize * bavail`, with `0` where the corresponding `statvfs` member cannot be
determined (`none`). -/
def spaceCore (p : Path) : Outcome FS SpaceInfo := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok _ =>
      let v := fs.statvfs
      (fs, .ok ⟨v.blocks.map (fun b => v.frsize * b) |>.getD 0,
        v.bfree.map (fun b => v.frsize * b) |>.getD 0,
        v.bavail.map (fun b => v.frsize * b) |>.getD 0⟩)

/-- `space_info space(const path& p, error_code& ec) noexcept;` -/
def spaceEc (p : Path) (fs : FS) : FS × (SpaceInfo × ErrorCode) :=
  ecOverload (fun _ => ⟨0, 0, 0⟩) (spaceCore p) fs

/-- `space_info space(const path& p);` -/
def space (p : Path) (fs : FS) : FS × Except FileSystemError SpaceInfo :=
  throwingOverload (some p) none (spaceCore p) fs

/-- A path that cannot be resolved reports the resolution error
([fs.op.space]/3: "an error is reported if `p` does not resolve to an
existing file"). -/
theorem spaceCore_err (p : Path) (fs : FS) (e : OSErr) (h : fs.resolve p = .error e) :
    spaceCore p fs = (fs, .error e) := by
  simp only [spaceCore, h]

/-- For an existing path the result is derived from `statvfs` as specified
in [fs.op.space]/2. -/
theorem spaceCore_ok (p : Path) (fs : FS) (loc : Location) (h : fs.resolve p = .ok loc) :
    spaceCore p fs = (fs, .ok ⟨fs.statvfs.blocks.map (fun b => fs.statvfs.frsize * b) |>.getD 0,
      fs.statvfs.bfree.map (fun b => fs.statvfs.frsize * b) |>.getD 0,
      fs.statvfs.bavail.map (fun b => fs.statvfs.frsize * b) |>.getD 0⟩) := by
  simp only [spaceCore, h]

/-! ## [fs.op.is.empty] -/

/-- Core of `is_empty(p)` ([fs.op.is.empty]/2): `true` if `p` resolves to a
directory with no entries or to a regular file of size zero; an error
otherwise (including when `p` does not exist). -/
def isEmptyCore (p : Path) : Outcome FS Bool := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok loc =>
      match loc.entry with
      | some (_, .dir _ _ es) => (fs, .ok (es = []))
      | some (_, .file id) =>
          match fs.file? id with
          | some f => (fs, .ok (f.size = 0))
          | none => (fs, .error .eio)
      | none => (fs, .ok false)
      | _ => (fs, .error .einval)

/-- `bool is_empty(const path& p, error_code& ec);` -/
def isEmptyEc (p : Path) (fs : FS) : FS × (Bool × ErrorCode) :=
  ecOverload (fun _ => false) (isEmptyCore p) fs

/-- `bool is_empty(const path& p);` -/
def isEmpty (p : Path) (fs : FS) : FS × Except FileSystemError Bool :=
  throwingOverload (some p) none (isEmptyCore p) fs

/-- An empty directory is empty ([fs.op.is.empty]/2: `is_directory(p) &&
directory_iterator(p) == directory_iterator()`). -/
theorem isEmptyCore_dir (p : Path) (fs : FS) (c : List String) (n : String) (pm : Perms) (t : Int)
    (es : List (String × Node)) (h : fs.resolve p = .ok ⟨c, some (n, .dir pm t es)⟩) :
    isEmptyCore p fs = (fs, .ok (es = [])) := by
  simp only [isEmptyCore, h]

/-- A file is empty iff its size is zero ([fs.op.is.empty]/2: `!is_directory(p)
&& file_size(p) == 0`). -/
theorem isEmptyCore_file (p : Path) (fs : FS) (c : List String) (n : String) (id : Nat) (f : FileNode)
    (h : fs.resolve p = .ok ⟨c, some (n, .file id)⟩) (hf : fs.file? id = some f) :
    isEmptyCore p fs = (fs, .ok (f.size = 0)) := by
  simp only [isEmptyCore, h, hf]

/-- A path that does not resolve to an existing file is an error
([fs.op.is.empty]/3). -/
theorem isEmptyCore_err (p : Path) (fs : FS) (e : OSErr) (h : fs.resolve p = .error e) :
    isEmptyCore p fs = (fs, .error e) := by
  simp only [isEmptyCore, h]

end CppStd.Iostreams.Part11
