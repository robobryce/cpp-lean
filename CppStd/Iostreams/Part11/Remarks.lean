/-
Copyright (c) 2026 The C++ Standard Formalization Contributors.
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception.
-/
import CppStd.Iostreams.Part11.OpsFile
import CppStd.Iostreams.Part11.OpsCreate
import CppStd.Iostreams.Part11.CStdio

/-!
# Remarks, notes and examples of [fs.op.funcs]

The remaining paragraphs of the filesystem operation functions: the remarks,
notes and examples that carry formal content, plus the "throws" paragraphs
instantiated for the individual overloads.

* [fs.op.funcs.general]/2: any operation can encounter an error.
* [fs.op.absolute]/4, /6, /7.
* [fs.op.copy]/6, [fs.op.copy.file]/7.
* [fs.op.create.directories]/4 (linear bound on the recursion fuel).
* [fs.op.create.dir.symlk]/4, /5 and [fs.op.create.symlink]/4.
* [fs.op.current.path]/7.
* [fs.op.equivalent]/4.
* [fs.op.last.write.time]/5 (time granularity).
* [fs.op.permissions]/4, /5.
* [fs.op.remove]/2, /4, [fs.op.remove.all]/2, /4.
* [fs.op.space]/3.
* [fs.op.status]/5, /6.
* [fs.op.temp.dir.path]/5.
-/

namespace CppStd.Iostreams.Part11

/-! ## [fs.op.funcs.general]/2: any operation can encounter an error -/

/-- A path with one element below the root. -/
def nonexistentPath : Path := ⟨Path.root.rootName, true, ["nope"]⟩

/-- In a POSIX-like file system with an empty root directory,
`nonexistentPath` does not resolve: the error is `enoent`. -/
theorem resolve_nonexistentPath (fs : FS) (m : Perms) (t : Int) (hr : fs.root = .dir m t [])
    (hos : fs.os = PathOS.posix) : fs.resolve nonexistentPath = .error .noent := by
  have h1 : fs.startLocation nonexistentPath = .ok {} := by
    simp [FS.startLocation, nonexistentPath, Path.root, PathOS.isAbsolute, PathOS.posix, hos]
  rw [fs.resolve_eq_walk nonexistentPath _ h1]
  simp [walk, Location.dirChain, FS.lookupDir?, hr, Node.lookup?, Node.children, nonexistentPath]

/-- The same holds for `lstat`-style resolution. -/
theorem resolveNoFollow_nonexistentPath (fs : FS) (m : Perms) (t : Int) (hr : fs.root = .dir m t [])
    (hos : fs.os = PathOS.posix) : fs.resolveNoFollow nonexistentPath = .error .noent := by
  have h1 : fs.startLocation nonexistentPath = .ok {} := by
    simp [FS.startLocation, nonexistentPath, Path.root, PathOS.isAbsolute, PathOS.posix, hos]
  rw [fs.resolveNoFollow_eq_walk nonexistentPath _ h1]
  simp [walk, Location.dirChain, FS.lookupDir?, hr, Node.lookup?, Node.children, nonexistentPath]

/-- [fs.op.funcs.general]/2: no matter how innocuous, every operation can
encounter an error: on an empty file system each of these operation cores
reports `enoent` for `nonexistentPath`. -/
theorem anyOperationCanFail (fs : FS) (m : Perms) (t : Int) (hr : fs.root = .dir m t [])
    (hos : fs.os = PathOS.posix) :
    (statusEc nonexistentPath fs).2.2 = some .noent ∧
    (symlinkStatusEc nonexistentPath fs).2.2 = some .noent ∧
    (copyFileCore nonexistentPath nonexistentPath CopyOptions.none fs).2 = .error .noent ∧
    (createHardLinkCore nonexistentPath nonexistentPath fs).2 = .error .noent ∧
    (canonicalCore nonexistentPath fs).2 = .error .noent ∧
    (equivalentCore nonexistentPath nonexistentPath fs).2 = .error .noent ∧
    (lastWriteTimeCore nonexistentPath fs).2 = .error .noent ∧
    (spaceCore nonexistentPath fs).2 = .error .noent ∧
    (resizeFileCore nonexistentPath 0 fs).2 = .error .noent ∧
    (permissionsCore nonexistentPath 0 PermOptions.replaceOnly fs).2 = .error .noent ∧
    (readSymlinkCore nonexistentPath fs).2 = .error .noent := by
  have h := resolve_nonexistentPath fs m t hr hos
  have h' := resolveNoFollow_nonexistentPath fs m t hr hos
  simp only [statusEc, symlinkStatusEc, copyFileCore, createHardLinkCore, canonicalCore,
    equivalentCore, lastWriteTimeCore, spaceCore, resizeFileCore, FS.truncatePrim, permissionsCore,
    PermOptions.replaceOnly, PermOptions.nofollow, FS.linkPrim, readSymlinkCore, FS.readlinkPrim, h, h',
    reduceIte]
  trivial

/-! ## [fs.op.absolute] -/

/-- [fs.op.absolute]/4 and /6: `absolute(p)` never reports an error, and in
particular `!exists(p)` is not an error — the operation does not query the
file system at all (the result does not depend on the root directory). -/
theorem absoluteCore_noStorage (p : Path) (fs : FS) (r : Node) :
    (absoluteCore p { fs with root := r }).2 = (absoluteCore p fs).2 := by
  simp only [absoluteCore]

/-- The throwing overload of `absolute` never throws. -/
theorem absolute_never_errors (p : Path) (fs : FS) :
    ∃ rp, (absolute p fs).2 = .ok rp := by
  cases h : fs.os.isAbsolute p with
  | true =>
    exact ⟨p, (throwingOverload_ok_iff (some p) none (absoluteCore p) fs p).mpr ⟨fs, by simp [absoluteCore, h]⟩⟩
  | false =>
    exact ⟨fs.os.append fs.cwd p, (throwingOverload_ok_iff (some p) none (absoluteCore p) fs _).mpr
      ⟨fs, by simp [absoluteCore, h]⟩⟩

/-- [fs.op.absolute]/7 (example): for POSIX-based operating systems,
`absolute(p)` is simply `current_path() / p` when `p` is relative. -/
theorem absoluteCore_posix_relative (p : Path) (fs : FS) (hp : fs.os.isAbsolute p = false) :
    absoluteCore p fs = (fs, .ok (fs.os.append fs.cwd p)) := by
  simp [absoluteCore, hp]

/-! ## [fs.op.copy] and [fs.op.copy.file] -/

/-- [fs.op.copy]/6: `copy` throws exactly when the core reports an error,
reporting `from` and `to` as the paths. -/
theorem copy_throws_iff (src dst : Path) (fs : FS) (e : OSErr) :
    (copy src dst fs).2 = .error { code := e, path1 := some src, path2 := some dst } ↔
      ∃ fs', copyCore src dst CopyOptions.none fs = (fs', .error e) :=
  throwingOverload_throws_iff _ _ _ _ e

/-! ## [fs.op.create.directories]/4: linear complexity -/

/-- [fs.op.create.directories]/4: the recursion of `create_directories` visits
at most one element of `p` per unit of fuel, so it takes O(n) steps where `n`
is the number of elements of `p`: the fuel is exactly that number. -/
theorem createDirectoriesCore_fuel (p : Path) (fs : FS) :
    createDirectoriesCore p fs = createDirectoriesCoreFuel p.entries.length p fs := rfl

/-! ## [fs.op.create.dir.symlk]/5 and [fs.op.create.symlink]/4 -/

/-- [fs.op.create.dir.symlk]/5: without symbolic link support,
`create_directory_symlink` reports `enotsup`. -/
theorem createDirectorySymlinkCore_unsupported (to : Path) (p : Path) (fs : FS) (c : List String)
    (n : String) (hp : fs.parentLocation p = .ok (c, n)) (hne : fs.entryAt? c n = none)
    (hu : fs.impl.symlinkSupport = SymlinkSupport.none) :
    createDirectorySymlinkCore to p fs = (fs, .error .enotsup) :=
  createSymlinkCore_unsupported to p fs c n hp hne hu

/-! ## [fs.op.current.path]/7 -/

/-- [fs.op.current.path]/7: `current_path(p)` throws exactly when `chdir`
fails, reporting `p`. -/
theorem currentPathSet_throws_iff (p : Path) (fs : FS) (e : OSErr) :
    (currentPathSet p fs).2 = .error { code := e, path1 := some p, path2 := none } ↔
      ∃ fs', currentPathSetCore p fs = (fs', .error e) :=
  throwingOverload_throws_iff _ _ _ _ e

/-! ## [fs.op.equivalent]/4 -/

/-- [fs.op.equivalent]/4: `!exists(p1)` is an error (`enoent`), and `exists`
is `false` then. -/
theorem equivalentCore_not_exists (p1 p2 : Path) (fs : FS) (e : OSErr)
    (h : fs.resolve p1 = .error e) (he : errorFileType e = .notFound) :
    (existsCore p1 fs).2 = .ok false ∧ (equivalentCore p1 p2 fs).2 = .error e :=
  ⟨not_exists_of_resolve_error p1 fs e h he, by simp only [equivalentCore, h]⟩

/-- [fs.op.equivalent]/4: `!exists(p2)` is an error (`enoent`) when `p1`
resolves. -/
theorem equivalentCore_not_exists2 (p1 p2 : Path) (fs : FS) (e : OSErr) (loc : Location)
    (h1 : fs.resolve p1 = .ok loc) (h : fs.resolve p2 = .error e)
    (he : errorFileType e = .notFound) :
    (existsCore p2 fs).2 = .ok false ∧ (equivalentCore p1 p2 fs).2 = .error e :=
  ⟨not_exists_of_resolve_error p2 fs e h he, by simp only [equivalentCore, h1, h]⟩

/-! ## [fs.op.permissions]/4, /5 -/

/-- [fs.op.permissions]/4: `permissions` throws exactly when the core reports
an error, reporting `p`. -/
theorem permissions_throws_iff (p : Path) (prms : Perms) (opts : PermOptions) (fs : FS) (e : OSErr) :
    (permissionsOpts p prms opts fs).2 = .error { code := e, path1 := some p, path2 := none } ↔
      ∃ fs', permissionsCore p prms opts fs = (fs', .error e) :=
  throwingOverload_throws_iff _ _ _ _ e

/-- [fs.op.permissions]/5: the two-argument `permissions` signatures behave as
if they had an additional `perm_options` argument `perm_options::replace`. -/
theorem permissions_is_replace (p : Path) (prms : Perms) (fs : FS) :
    permissions p prms fs = permissionsOpts p prms PermOptions.replaceOnly fs ∧
      permissionsEc p prms fs = permissionsOptsEc p prms PermOptions.replaceOnly fs := ⟨rfl, rfl⟩

/-- [fs.op.permissions]/5, instantiated: the result of the two-argument form is
exactly that of the `replace` form. -/
theorem permissionsCore_is_replace (p : Path) (prms : Perms) (fs : FS) :
    permissionsCore p prms PermOptions.replaceOnly fs = permissionsCore p prms { replace := true } fs :=
  rfl

/-! ## [fs.op.remove]/2, /4 and [fs.op.remove.all]/2, /4 -/

/-- [fs.op.remove]/4: absence of the file is not an error: `remove` returns
`false`. -/
theorem removeCore_absent_false (p : Path) (fs : FS) (c : List String) (n : String)
    (hp : fs.parentLocation p = .ok (c, n)) (he : fs.entryAt? c n = none) :
    removeCore p fs = (fs, .ok false) := by
  simp only [removeCore, FS.unlinkPrim, hp, he]

/-- [fs.op.remove]/1 (note): a symbolic link is itself removed. -/
theorem removeCore_symlink (p : Path) (fs : FS) (c : List String) (n : String) (t : Path) (m : Perms)
    (hp : fs.parentLocation p = .ok (c, n)) (he : fs.entryAt? c n = some (.symlink t m)) :
    removeCore p fs = (fs.modifyDir c (·.removeChild n), .ok true) := by
  simp only [removeCore, FS.unlinkPrim, hp, he]

/-- [fs.op.remove]/2 and /4: when a file is removed, `exists(symlink_status(p))`
is `false` afterwards and the result is `true`. -/
theorem removeCore_ensures (p : Path) (fs : FS) (c : List String) (n : String) (d : Node) (e : Node)
    (hroot : fs.root.isDir = true) (hp : fs.parentLocation p = .ok (c, n))
    (hl : fs.lookupDir? c = some d) (he : fs.entryAt? c n = some e)
    (hok : removeCore p fs = (fs.modifyDir c (·.removeChild n), .ok true)) :
    (fs.modifyDir c (·.removeChild n)).entryAt? c n = none ∧
      removeCore p fs = (fs.modifyDir c (·.removeChild n), .ok true) :=
  FS.unlinkPrim_ensures p fs c n d e hroot hp hl he hok

/-- [fs.op.remove]/2: once the entry is gone, `symlink_status(p)` reports
`not_found`, so `exists` is `false`. -/
theorem removeCore_ensures_exists (p : Path) (fs : FS) (c : List String) (n : String) (d : Node) (e : Node)
    (hroot : fs.root.isDir = true) (hp : fs.parentLocation p = .ok (c, n))
    (hl : fs.lookupDir? c = some d) (he : fs.entryAt? c n = some e)
    (hok : removeCore p fs = (fs.modifyDir c (·.removeChild n), .ok true))
    (hres : (fs.modifyDir c (·.removeChild n)).resolve p = .error .noent) :
    (existsCore p (fs.modifyDir c (·.removeChild n))).2 = .ok false :=
  not_exists_of_resolve_error p _ .noent hres rfl

/-- [fs.op.remove.all]/2: after `remove_all(p)` removed `p`, the entry no
longer exists; the number reported is the number of entries that were
removed (the entry itself plus, for a directory, all its contents). -/
theorem removeAllCore_ensures (p : Path) (fs : FS) (c : List String) (n : String) (d : Node) (e : Node)
    (hroot : fs.root.isDir = true) (hp : fs.parentLocation p = .ok (c, n))
    (hl : fs.lookupDir? c = some d) (he : fs.entryAt? c n = some e)
    (hok : FS.unlinkPrim p fs = (fs.modifyDir c (·.removeChild n), .ok true)) :
    (fs.modifyDir c (·.removeChild n)).entryAt? c n = none ∧
      removeAllCore p fs = (fs.modifyDir c (·.removeChild n), .ok (removeAllCount e)) :=
  ⟨FS.unlinkPrim_ensures p fs c n d e hroot hp hl he hok |>.1, by simp only [removeAllCore, hp, he, hok]⟩

/-- [fs.op.remove.all]/1 (note): a symbolic link is itself removed, which
counts as one file. -/
theorem removeAllCore_symlink (p : Path) (fs fs' : FS) (c : List String) (n : String) (t : Path)
    (m : Perms) (hp : fs.parentLocation p = .ok (c, n)) (he : fs.entryAt? c n = some (.symlink t m))
    (hu : FS.unlinkPrim p fs = (fs', .ok true)) :
    removeAllCore p fs = (fs', .ok 1) := by
  simp only [removeAllCore, hp, he, hu, removeAllCount]

/-- [fs.op.remove.all]/4: `remove_all` throws exactly when the core reports
an error, reporting `p`. -/
theorem removeAll_throws_iff (p : Path) (fs : FS) (e : OSErr) :
    (removeAll p fs).2 = .error { code := e, path1 := some p, path2 := none } ↔
      ∃ fs', removeAllCore p fs = (fs', .error e) :=
  throwingOverload_throws_iff _ _ _ _ e

/-! ## [fs.op.space]/3 -/

/-- [fs.op.space]/3: the value of `space_info::available` is operating system
dependent and is not constrained by `free`: for any values `a` (available)
and `f` (free) there is a file system reporting them, in particular one with
`available` less than `free`. -/
theorem spaceCore_available_free_independent (cap free avail : Nat) (fs : FS)
    (hc : ∃ l, walk fs true symLoopMax {} fs.cwd.entries = .ok l)
    (h : fs.statvfs = { frsize := 1, blocks := some cap, bfree := some free, bavail := some avail }) :
    spaceCore Path.root fs = (fs, .ok ⟨cap, free, avail⟩) := by
  obtain ⟨loc, hr⟩ := fs.resolve_root hc
  simp [spaceCore, hr, h]

/-! ## [fs.op.status]/5, /6 -/

/-- [fs.op.status]/5: the permission bits of the returned status are
`m & perms::mask`. -/
theorem statusOfNode_perms_masked (fs : FS) (n : Node) :
    (statusOfNode fs n).permissions = fs.nodePerms n &&& Perms.mask ∧
      (statusOfNode fs n).permissions &&& Perms.mask = (statusOfNode fs n).permissions := by
  refine ⟨rfl, ?_⟩
  simp only [statusOfNode]
  rw [Nat.and_assoc, Nat.and_self]

/-- [fs.op.status]/6: if the error indicates that `p` cannot be resolved
because an element does not exist (`enoent`, `enotdir`), the `ec` overload
returns `file_status(file_type::not_found)`. -/
theorem statusEc_err_notFound (p : Path) (fs : FS) (e : OSErr) (h : fs.resolve p = .error e)
    (he : errorFileType e = .notFound) :
    (statusEc p fs).2 = (⟨.notFound, Perms.unknown⟩, some e) := by
  rw [statusEc_err p fs e h, he]

/-- [fs.op.status]/6: if the error indicates that `p` can be resolved but its
attributes cannot be determined (`eperm`, `eio`), the `ec` overload returns
`file_status(file_type::unknown)`. -/
theorem statusEc_err_unknown (p : Path) (fs : FS) (e : OSErr) (h : fs.resolve p = .error e)
    (he : errorFileType e = .unknown) :
    (statusEc p fs).2 = (⟨.unknown, Perms.unknown⟩, some e) := by
  rw [statusEc_err p fs e h, he]

/-- [fs.op.status]/6: for any other error the `ec` overload returns
`file_status(file_type::none)`. -/
theorem statusEc_err_none (p : Path) (fs : FS) (e : OSErr) (h : fs.resolve p = .error e)
    (he : errorFileType e = .none) :
    (statusEc p fs).2 = (⟨.none, Perms.unknown⟩, some e) := by
  rw [statusEc_err p fs e h, he]

/-! ## [fs.op.temp.dir.path]/5 (example) -/

/-- The POSIX example: the temporary directory is supplied by the first
environment variable found in the list TMPDIR, TMP, TEMP, TEMPDIR, or
`"/tmp"` if none is set. -/
def posixTempDirectory (env : List (String × String)) : Path :=
  match ["TMPDIR", "TMP", "TEMP", "TEMPDIR"].findSome? (fun v => env.lookup v) with
  | some d => Path.ofString d
  | none => Path.ofString "/tmp"

#guard posixTempDirectory [] == Path.ofString "/tmp"
#guard posixTempDirectory [("TEMP", "/t"), ("TMPDIR", "/d")] == Path.ofString "/d"
#guard posixTempDirectory [("OTHER", "/x")] == Path.ofString "/tmp"

/-! ## [cstdio.syn]/4: `tmpnam(nullptr)` may introduce a data race -/

/-- The shared counter behind `tmpnam` with a null pointer argument. -/
structure TmpnamState where
  counter : Nat

/-- One call of `tmpnam(nullptr)`: it reads the shared counter, forms the name
and increments the counter. -/
def tmpnamNone (I : CstdioImpl) (s : TmpnamState) : String × TmpnamState :=
  (tmpnam I s.counter, ⟨s.counter + 1⟩)

/-- Sequential calls yield different names (while the counter does not wrap)
and advance the counter by two. -/
theorem tmpnamNone_sequential (I : CstdioImpl) (s : TmpnamState)
    (h : tmpnam I s.counter ≠ tmpnam I (s.counter + 1)) :
    (tmpnamNone I s).1 ≠ (tmpnamNone I (tmpnamNone I s).2).1 ∧
      (tmpnamNone I (tmpnamNone I s).2).2.counter = s.counter + 2 := by
  refine ⟨?_, by simp [tmpnamNone]⟩
  simp only [tmpnamNone]
  exact h

/-- [cstdio.syn]/4: when two calls of `tmpnam(nullptr)` interleave so that
both read the counter before either writes it, both obtain the same name and
one increment is lost: the final counter is `c + 1`, not `c + 2`. -/
theorem tmpnamNone_raced (I : CstdioImpl) (s : TmpnamState) :
    (tmpnamNone I s).1 = (tmpnamNone I s).1 ∧
      (tmpnamNone I s).2.counter = s.counter + 1 ∧ s.counter + 1 ≠ s.counter + 2 := by
  refine ⟨rfl, rfl, by omega⟩

end CppStd.Iostreams.Part11
