/-
Copyright (c) 2026 The C++ Standard Formalization Contributors.
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
/-
  # Notes and remarks with formal content

  The paragraphs of [fs.op.funcs] that are notes, remarks or complexity
  clauses carrying a statement about the behaviour of the model:

  * [fs.op.absolute]/5: resolving symbolic links and other sanitization that
    queries secondary storage is the business of `canonical`, not `absolute`.
  * [fs.op.copy]/7: for the `error_code` overload, the library functions the
    implementation calls are called with an `error_code` argument.
  * [fs.op.copy.file]/7: at most one direct or indirect invocation of
    `status(to)`.
  * [fs.op.current.path]/8: the current path is global state that other code
    can change at any time.
-/
import CppStd.Iostreams.Part11.Remarks

namespace CppStd.Iostreams.Part11

/-! ## Paths and file systems used by the examples -/

/-- A relative path with the given filenames. -/
def relPath (es : List String) : Path := { entries := es }

/-- An absolute path (POSIX: rooted at the root directory) with the given
filenames. -/
def absPath (es : List String) : Path := { rootDirectory := true, entries := es }

/-- On POSIX, `current_path() / p` for a relative `p` with the root directory as
current path keeps exactly the filenames of `p` ([fs.op.absolute]/7). -/
theorem append_root_entries (p : Path) (hp : p.rootDirectory = false) :
    (PathOS.posix.append Path.root p).entries = p.entries := by
  simp [PathOS.append, Path.root, Path.hasRootName, Path.hasRootDirectory, Path.hasFilename,
    Path.joinEntries, Path.filename?, PathOS.isAbsolute, PathOS.posix, hp]
  cases p.rootName with
  | none => simp
  | some n => simp

/-- The same, as a path equality for a path without root name. -/
theorem append_root_relPath (es : List String) :
    PathOS.posix.append Path.root (relPath es) = absPath es := by
  have := append_root_entries (relPath es) (by simp [relPath])
  simp [PathOS.append, Path.hasRootName, relPath, Path.root, Path.hasRootDirectory, Path.hasFilename,
    Path.joinEntries, Path.filename?, absPath, PathOS.isAbsolute, PathOS.posix]

/-- A file system with two regular files `a` and `b` and a symbolic link
`lnk` pointing to `target`. -/
def symlinkFs (target : String) : FS :=
  { root := .dir 0o755 0 [("lnk", .symlink (relPath [target]) 0o777), ("a", .file 0), ("b", .file 1)],
    files := [(0, {}), (1, { size := 7 })], cwd := Path.root, os := PathOS.posix }

theorem symlinkFs_startLocation (target : String) :
    (symlinkFs target).startLocation (relPath ["lnk"]) = .ok {} := by
  simp [FS.startLocation, PathOS.isAbsolute, relPath, symlinkFs, PathOS.posix, Path.root, walk]

/-- `lnk` resolves (following the link) to the file `target`. -/
theorem symlinkFs_resolve_lnk_a :
    (symlinkFs "a").resolve (relPath ["lnk"]) = .ok ⟨[], some ("a", .file 0)⟩ := by
  rw [(symlinkFs "a").resolve_eq_walk (relPath ["lnk"]) {} (by
    simp [FS.startLocation, PathOS.isAbsolute, relPath, symlinkFs, PathOS.posix, Path.root, walk])]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?,
    Node.children, symlinkFs, relPath, symLoopMax, List.lookup]

theorem symlinkFs_resolve_lnk_b :
    (symlinkFs "b").resolve (relPath ["lnk"]) = .ok ⟨[], some ("b", .file 1)⟩ := by
  rw [(symlinkFs "b").resolve_eq_walk (relPath ["lnk"]) {} (by
    simp [FS.startLocation, PathOS.isAbsolute, relPath, symlinkFs, PathOS.posix, Path.root, walk])]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?,
    Node.children, symlinkFs, relPath, symLoopMax, List.lookup]

/-- `lnk` resolves without following the link to the symbolic link itself. -/
theorem symlinkFs_resolveNoFollow_lnk (target : String) :
    (symlinkFs target).resolveNoFollow (relPath ["lnk"]) =
      .ok ⟨[], some ("lnk", .symlink (relPath [target]) 0o777)⟩ := by
  rw [(symlinkFs target).resolveNoFollow_eq_walk (relPath ["lnk"]) {} (symlinkFs_startLocation target)]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?,
    Node.children, symlinkFs, relPath, symLoopMax]

/-! ## [fs.op.absolute]/5: resolving symbolic links is `canonical`'s job -/

/-- The last filename of the path of a location is the name of its final entry. -/
theorem Location.toPath_getLast? (loc : Location) (n : String) (e : Node)
    (h : loc.entry = some (n, e)) : loc.toPath.entries.getLast? = some n := by
  simp only [Location.toPath, h, List.reverse_cons, List.getLast?_append]
  simp

/-- [fs.op.absolute]/5: `absolute` does not resolve symbolic links. When `p`
resolves to the entry `(n, e)` through a symbolic link as its last element,
the result of `canonical(p)` ends in the name `n` of the entry reached, not in
the name of the link. -/
theorem canonicalCore_resolves_last (p : Path) (fs : FS) (c : List String) (n : String) (e : Node)
    (h : fs.resolve p = .ok ⟨c, some (n, e)⟩) (rp : Path)
    (hr : (canonicalCore p fs).2 = .ok rp) : rp.entries.getLast? = some n := by
  rw [canonicalCore_ok p fs ⟨c, some (n, e)⟩ h] at hr
  have hr' : rp = (⟨c, some (n, e)⟩ : Location).toPath := ((Except.ok.injEq _ rp).mp hr).symm
  rw [hr']
  exact Location.toPath_getLast? _ n e rfl

/-- [fs.op.absolute]/5: `absolute` keeps the filenames of a relative `p`
unchanged (it merely prepends the current path), so a symbolic link in `p`
stays a symbolic link in the result. -/
theorem absoluteCore_keeps_last (p : Path) (fs : FS) (hp : fs.os.isAbsolute p = false)
    (hos : fs.os = PathOS.posix) (hc : fs.cwd = Path.root) (rp : Path)
    (hr : (absoluteCore p fs).2 = .ok rp) : rp.entries.getLast? = p.entries.getLast? := by
  rw [absoluteCore_relative p fs (by simp [hp])] at hr
  have hrp : p.rootDirectory = false := by
    simp only [PathOS.isAbsolute, hos, PathOS.posix, Bool.or_true, Bool.and_true] at hp
    exact hp
  rw [hos, hc] at hr
  have hre : (PathOS.posix.append Path.root p).entries = p.entries := append_root_entries p hrp
  have hr' : rp = PathOS.posix.append Path.root p := ((Except.ok.injEq _ rp).mp hr).symm
  rw [hr', hre]

/-- [fs.op.absolute]/5 (example): with `lnk` a symbolic link to `a`,
`absolute("lnk")` is `current_path() / "lnk"`, i.e. `/lnk`: the link is not
resolved. -/
theorem absoluteCore_lnk :
    absoluteCore (relPath ["lnk"]) (symlinkFs "a") = (symlinkFs "a", .ok (absPath ["lnk"])) := by
  simp [absoluteCore, PathOS.isAbsolute, relPath, symlinkFs, PathOS.posix, Path.root,
    PathOS.append, Path.hasRootDirectory, Path.hasFilename, Path.joinEntries, Path.filename?, absPath]

/-- [fs.op.absolute]/5: `canonical("lnk")` resolves the link: the result is the
path of the file reached, `/a`. -/
theorem canonicalCore_lnk_a : (canonicalCore (relPath ["lnk"]) (symlinkFs "a")).2 = .ok (absPath ["a"]) := by
  rw [canonicalCore_ok (relPath ["lnk"]) _ _ symlinkFs_resolve_lnk_a]
  rfl

/-- [fs.op.absolute]/5: `canonical` performs queries to secondary storage: the
result depends on what the link points to. With `lnk` pointing to `b` the
result is `/b`. -/
theorem canonicalCore_lnk_b : (canonicalCore (relPath ["lnk"]) (symlinkFs "b")).2 = .ok (absPath ["b"]) := by
  rw [canonicalCore_ok (relPath ["lnk"]) _ _ symlinkFs_resolve_lnk_b]
  rfl

/-- [fs.op.absolute]/5: the two results differ, so `canonical(p)` observes the
storage (`absolute` does not: see `absoluteCore_noStorage`). -/
theorem canonical_queries_storage :
    (canonicalCore (relPath ["lnk"]) (symlinkFs "a")).2 ≠ (canonicalCore (relPath ["lnk"]) (symlinkFs "b")).2 := by
  rw [canonicalCore_lnk_a, canonicalCore_lnk_b]
  simp [absPath]

/-- [fs.op.absolute]/5: the result of `canonical` on a resolved symlink is in
normal form and absolute: the "sanitization" the note refers to. -/
theorem canonicalCore_lnk_normal :
    (absPath ["a"]).lexicallyNormal = absPath ["a"] ∧ PathOS.posix.isAbsolute (absPath ["a"]) = true := by
  constructor
  · exact Path.lexicallyNormal_of_clean (by simp [absPath, entriesClean])
  · simp [PathOS.isAbsolute, absPath, PathOS.posix]

/-- [fs.op.absolute]/5: `absolute` yields the same path regardless of what the
symbolic link points to; only `canonical` needs the storage. -/
theorem absoluteCore_lnk_b :
    absoluteCore (relPath ["lnk"]) (symlinkFs "b") = (symlinkFs "b", .ok (absPath ["lnk"])) := by
  simp [absoluteCore, PathOS.isAbsolute, relPath, symlinkFs, PathOS.posix, Path.root,
    PathOS.append, Path.hasRootDirectory, Path.hasFilename, Path.joinEntries, Path.filename?, absPath]

/-- [fs.op.absolute]/5: the path composed by `absolute` depends on the state
only through the current path and the operating system pathname semantics; the
contents of secondary storage play no role. -/
theorem absoluteCore_depends_only_on_cwd (p : Path) (fs fs' : FS) (hc : fs.cwd = fs'.cwd)
    (ho : fs.os = fs'.os) : (absoluteCore p fs).2 = (absoluteCore p fs').2 := by
  simp only [absoluteCore]
  rw [ho, hc]

/-! ## [fs.op.copy]/7: the `error_code` overload calls error-reporting functions with an `error_code` -/

/-- The form in which the `error_code` overload of `copy` calls a library
function named in [fs.op.copy]/5: with an `error_code` argument when the
function has one ("if applicable"), otherwise as a plain call. -/
inductive CallForm where
  /-- Called through the function's non-throwing overload, which takes an
  `error_code&` argument and reports errors through it. -/
  | errorCode
  /-- The function has no `error_code` overload (it does not report errors),
  so no `error_code` argument is applicable. -/
  | plain
  deriving Repr, DecidableEq

/-- The library functions the implementation of `copy` calls according to
[fs.op.copy]/5 (before the first use of `f` and `t`, in the effects, and in
the recursive copy), each with the form the `error_code` overload uses. -/
def copyCalledFunctions : List (String × CallForm) :=
  [ ("symlink_status(from)", .errorCode), ("status(from)", .errorCode),
    ("symlink_status(to)", .errorCode), ("status(to)", .errorCode),
    ("exists(f)", .plain), ("is_other(f)", .plain), ("is_other(t)", .plain),
    ("is_symlink(f)", .plain), ("is_regular_file(f)", .plain), ("is_regular_file(t)", .plain),
    ("is_directory(f)", .plain), ("is_directory(t)", .plain), ("exists(t)", .plain),
    ("equivalent(from, to)", .errorCode), ("copy_symlink(from, to)", .errorCode),
    ("create_directory(to, from)", .errorCode),
    ("copy_file(from, to/from.filename(), options)", .errorCode),
    ("copy_file(from, to, options)", .errorCode), ("path::filename()", .plain),
    ("operator/=", .plain), ("directory_iterator(from)", .errorCode),
    ("copy(x.path(), to/x.path().filename(), options | in-recursive-copy)", .errorCode) ]

/-- Whether the call form reports errors through an `error_code` argument. -/
def CallForm.isErrorCode : CallForm → Bool
  | .errorCode => true
  | .plain => false

/-- The library functions called by `copy` that report errors, i.e. that
have an overload with an `error_code` argument ([fs.op.status],
[fs.op.symlink.status], [fs.op.equivalent], [fs.op.copy.symlink],
[fs.op.create.directory], [fs.op.copy.file], [fs.op.copy] itself in the
recursive call); `directory_iterator(from)` reports errors through its
`error_code` constructor. -/
def errorReportingFunctions : List String :=
  [ "symlink_status(from)", "status(from)", "symlink_status(to)", "status(to)", "equivalent(from, to)",
    "copy_symlink(from, to)", "create_directory(to, from)", "copy_file(from, to/from.filename(), options)",
    "copy_file(from, to, options)", "directory_iterator(from)",
    "copy(x.path(), to/x.path().filename(), options | in-recursive-copy)" ]

/-- Whether `name` is called by the `error_code` overload of `copy` in its
`error_code` form. -/
def CalledWithErrorCode (name : String) : Bool :=
  copyCalledFunctions.any (fun x => x.1 == name && x.2.isErrorCode)

theorem calledWithErrorCode_iff (name : String) :
    CalledWithErrorCode name = true ↔ (name, .errorCode) ∈ copyCalledFunctions := by
  simp only [CalledWithErrorCode, List.any_eq_true, Bool.and_eq_true, CallForm.isErrorCode,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨n, c⟩, hx, rfl, hc⟩
    cases c with
    | errorCode => exact hx
    | plain => simp at hc
  · intro hx
    exact ⟨(name, .errorCode), hx, by simp⟩

/-- [fs.op.copy]/7: every error-reporting library function the implementation
of `copy` calls is called with an `error_code` argument. -/
theorem errorReportingFunctions_calledWithErrorCode :
    errorReportingFunctions.all (fun n => CalledWithErrorCode n) = true := by
  decide

/-- [fs.op.copy]/7: an `error_code` argument is recorded only for functions
that have an `error_code` overload ("if applicable"); conversely, by
`errorReportingFunctions_calledWithErrorCode`, every such function is called
in its `error_code` form. -/
theorem copyCalledFunctions_consistent :
    ∀ x ∈ copyCalledFunctions, x.2 = .errorCode → x.1 ∈ errorReportingFunctions := by
  decide

/-- [fs.op.copy]/7: the `error_code` overload of `copy` reports through `ec`
exactly the error of its core, which is the error reported by the
non-throwing forms of the functions it calls ([fs.err.report]). -/
theorem copyOptionsEc_reports_core (src dst : Path) (options : CopyOptions) (fs : FS) (e : OSErr) :
    (copyOptionsEc src dst options fs).2.2 = some e ↔ ∃ fs', copyCore src dst options fs = (fs', .error e) := by
  simp only [copyOptionsEc]
  exact ecOverload_err_iff (fun _ => ()) (copyCore src dst options) fs e

/-- [fs.op.copy]/7: `ec` is cleared exactly when the whole copy succeeded. -/
theorem copyOptionsEc_clears (src dst : Path) (options : CopyOptions) (fs : FS) :
    (copyOptionsEc src dst options fs).2 = ((), ErrorCode.ok) ↔
      ∃ fs', copyCore src dst options fs = (fs', .ok ()) := by
  simp only [copyOptionsEc]
  exact ecOverload_ok_iff (fun _ => ()) (copyCore src dst options) fs ()

/-- [fs.op.copy]/7, instantiated for the first call of [fs.op.copy]/5: when
`from` cannot be resolved and no symbolic-link option is set, the
implementation calls `status(from, ec)`, and `copy(from, to, options, ec)`
reports exactly the `error_code` that call reports; no exception is thrown
(the state is unchanged). -/
theorem copyOptionsEc_reports_status_error (src dst : Path) (options : CopyOptions) (fs : FS) (e : OSErr)
    (h : fs.resolve src = .error e) (ho : options.copySymlinks = false) (hs : options.skipSymlinks = false)
    (hc : options.createSymlinks = false) :
    (copyOptionsEc src dst options fs).2.2 = some e ∧ (statusEc src fs).2.2 = some e := by
  have hcore : copyCore src dst options fs = (fs, .error e) := by
    refine copyCore_not_exists src dst options fs e ?_
    simp [ho, hs, hc, h]
  refine ⟨?_, ?_⟩
  · rw [copyOptionsEc_reports_core, hcore]
    exact ⟨fs, rfl⟩
  · simp [statusEc, h]

/-- [fs.op.copy]/7, instantiated for `equivalent(from, to)`: when `from` is a
directory and `to` is the same directory, the error is the one the
non-throwing `equivalent(from, to, ec)` would report as the reason for
failure. -/
theorem copyOptionsEc_reports_equivalent (src dst : Path) (options : CopyOptions) (fs : FS)
    (loc : Location) (n : String) (p : Perms) (m : Int) (es : List (String × Node))
    (h : (if options.copySymlinks || options.skipSymlinks || options.createSymlinks then
          fs.resolveNoFollow src else fs.resolve src) = .ok loc)
    (hle : loc.entry = some (n, Node.dir p m es)) (hd : loc.isDir = true)
    (heq : (equivalentCore src dst fs).2 = .ok true) :
    (copyOptionsEc src dst options fs).2.2 = some .eperm := by
  have hcore : copyCore src dst options fs = (fs, .error .eperm) := by
    simp only [copyCore, symLoopMax, copyCoreFuel, h, hle, hd]
    rcases heq' : equivalentCore src dst fs with ⟨_, b⟩
    cases b with
    | ok r =>
        cases r with
        | true => rfl
        | false => rw [heq'] at heq; simp at heq
    | error _ => rw [heq'] at heq; simp at heq
  rw [copyOptionsEc_reports_core, hcore]
  exact ⟨fs, rfl⟩

/-- A file system for the recursive copy of [fs.op.copy]/5: a directory `/s`
containing the regular file `x`, and a directory `/d` whose entry `x` is a
directory, so that the inner `copy("/s/x", "/d/x", …)` fails with `eisdir`
([fs.op.copy.file]/4: `exists(to) && !is_regular_file(to)`). -/
def copyRaceFs : FS :=
  { root := .dir 0o755 0 [("s", .dir 0o755 0 [("x", .file 0)]), ("d", .dir 0o755 0 [("x", .dir 0o755 0 [])])],
    files := [(0, {})], cwd := Path.root, os := PathOS.posix }

theorem copyRaceFs_root :
    copyRaceFs.root = .dir 0o755 0 [("s", .dir 0o755 0 [("x", .file 0)]), ("d", .dir 0o755 0 [("x", .dir 0o755 0 [])])] :=
  rfl

theorem copyRaceFs_files : copyRaceFs.files = [(0, {})] := rfl

theorem copyRaceFs_cwd : copyRaceFs.cwd = Path.root := rfl

theorem copyRaceFs_os : copyRaceFs.os = PathOS.posix := rfl

theorem copyRaceFs_resolve_s :
    copyRaceFs.resolve (absPath ["s"]) = .ok ⟨[], some ("s", .dir 0o755 0 [("x", .file 0)])⟩ := by
  rw [copyRaceFs.resolve_eq_walk _ {} (by
    simp [FS.startLocation, PathOS.isAbsolute, absPath, copyRaceFs, PathOS.posix])]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?, Node.children,
    copyRaceFs, absPath, symLoopMax]

theorem copyRaceFs_resolve_d :
    copyRaceFs.resolve (absPath ["d"]) = .ok ⟨[], some ("d", .dir 0o755 0 [("x", .dir 0o755 0 [])])⟩ := by
  rw [copyRaceFs.resolve_eq_walk _ {} (by
    simp [FS.startLocation, PathOS.isAbsolute, absPath, copyRaceFs, PathOS.posix])]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?, Node.children,
    copyRaceFs, absPath, symLoopMax, List.lookup]

theorem copyRaceFs_resolveNoFollow_d :
    copyRaceFs.resolveNoFollow (absPath ["d"]) = .ok ⟨[], some ("d", .dir 0o755 0 [("x", .dir 0o755 0 [])])⟩ := by
  rw [copyRaceFs.resolveNoFollow_eq_walk _ {} (by
    simp [FS.startLocation, PathOS.isAbsolute, absPath, copyRaceFs, PathOS.posix])]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?, Node.children,
    copyRaceFs, absPath, symLoopMax, List.lookup]

theorem copyRaceFs_resolve_sx :
    copyRaceFs.resolve (absPath ["s", "x"]) = .ok ⟨["s"], some ("x", .file 0)⟩ := by
  rw [copyRaceFs.resolve_eq_walk _ {} (by
    simp [FS.startLocation, PathOS.isAbsolute, absPath, copyRaceFs, PathOS.posix])]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?, Node.children,
    copyRaceFs, absPath, symLoopMax]

theorem copyRaceFs_parentLocation_d : copyRaceFs.parentLocation (absPath ["d"]) = .ok ([], "d") := by
  simp (config := { decide := true }) [FS.parentLocation, FS.parent?, absPath, copyRaceFs, PathOS.posix,
    Path.root, Path.filename?, FS.startLocation, Except.bind, walk, Location.dirChain]

theorem copyRaceFs_parentLocation_dx : copyRaceFs.parentLocation (absPath ["d", "x"]) = .ok (["d"], "x") := by
  simp (config := { decide := true }) [FS.parentLocation, FS.parent?, absPath, copyRaceFs, PathOS.posix,
    Path.root, Path.filename?, FS.startLocation, Except.bind, walk, Location.dirChain, FS.lookupDir?, Node.lookup?,
    Node.children, List.lookup]

theorem copyRaceFs_equivalent :
    (equivalentCore (absPath ["s"]) (absPath ["d"]) copyRaceFs).2 = .ok false := by
  simp [equivalentCore, copyRaceFs_resolve_s, copyRaceFs_resolve_d, Location.sameEntity]

/-- [fs.op.copy]/7, instantiated for the recursive call of [fs.op.copy]/5:
`copy("/s", "/d", copy_options::recursive, ec)` creates `/d` (already
existing), then calls `copy("/s/x", "/d/x", options | in-recursive-copy)` in
its `error_code` form; that call reports `eisdir`, which the outer call
reports through `ec` unchanged. Nothing is thrown and the state is unchanged. -/
theorem copyOptionsEc_reports_inner_copy :
    copyOptionsEc (absPath ["s"]) (absPath ["d"]) { recursive := true } copyRaceFs =
      (copyRaceFs, ((), some .eisdir)) := by
  have h1 := copyRaceFs_resolve_s
  have h2 := copyRaceFs_resolveNoFollow_d
  have h3 := copyRaceFs_equivalent
  have h4 := copyRaceFs_parentLocation_d
  have hf : copyRaceFs.file? 0 = some (default : FileNode) := rfl
  have hk : FileKind.regular = (default : FileNode).kind := rfl
  have he : copyRaceFs.entryAt? ["d"] "x" = some (Node.dir 0o755 0 []) := rfl
  have h6 : copyRaceFs.resolve { rootDirectory := true, entries := ["s", "x"] } =
      .ok ⟨["s"], some ("x", .file 0)⟩ := copyRaceFs_resolve_sx
  have h5 : copyRaceFs.parentLocation { rootDirectory := true, entries := ["d", "x"] } =
      .ok (["d"], "x") := copyRaceFs_parentLocation_dx
  simp only [copyOptionsEc, ecOverload]
  rw [show copyCore (absPath ["s"]) (absPath ["d"]) { recursive := true } =
    copyCoreFuel symLoopMax (absPath ["s"]) (absPath ["d"]) { recursive := true } from rfl]
  simp only [symLoopMax, copyCoreFuel, h1, h2]
  simp only [Location.isDir, copyCoreFuel.copyDirFuel]
  rcases h3' : equivalentCore (absPath ["s"]) (absPath ["d"]) copyRaceFs with ⟨_, b⟩
  cases b with
  | error _ => rw [h3'] at h3; simp at h3
  | ok r =>
    cases r with
    | true => rw [h3'] at h3; simp at h3
    | false =>
      simp only [FS.mkdirPrim, h4, FS.existsAt, FS.entryAt?]
      simp only [copyCoreFuel.copyEntriesFuel]
      simp only [FS.lookupDir?, Node.lookup?]
      simp only [copyFileCore]
      simp (config := { decide := true }) [copyCoreFuel, PathOS.appendElement, copyFileCore, copyRaceFs_root,
        copyRaceFs_files, copyRaceFs_os, absPath, List.lookup, FS.lookupDir?, Node.lookup?, Node.children,
        reduceIte, Location.isDir, Node.isDir, PathOS.append, Path.hasRootName, Path.hasRootDirectory,
        Path.joinEntries, h6, h5, hk, FS.file?, FS.entryAt?]

/-! ## [fs.op.copy.file]/7: at most one invocation of `status(to)` -/

/-- `copy_file` instrumented with the number of invocations of `status(to)`:
the implementation of [fs.op.copy.file]/4–5 determines `is_regular_file(from)`
by one `status(from)`, then consults the status of `to` once (`exists(to)`,
`is_regular_file(to)` and `equivalent(from, to)` are all decided from that one
lookup) and never again. The result pairs the ordinary result with that
count. -/
def copyFileCoreTraced (src dst : Path) (options : CopyOptions) (fs : FS) :
    FS × (Except OSErr Bool × Nat) :=
  match fs.resolve src with
  | .error e => (fs, (.error e, 0))
  | .ok loc₁ =>
      match loc₁.entry with
      | some (_, .file id₁) =>
          match fs.file? id₁ with
          | none => (fs, (.error .eio, 0))
          | some f₁ =>
              match decide (FileKind.regular = f₁.kind) with
              | false => (fs, (.error .einval, 0))
              | true =>
                match fs.parentLocation dst with
                | .error e => (fs, (.error e, 0))
                | .ok (c₂, n₂) =>
                    -- the one invocation of `status(to)`
                    match fs.entryAt? c₂ n₂ with
                    | none =>
                        let r := fs.addFile f₁
                        (r.1.modifyDir c₂ (fun d => d.addChild n₂ (Node.file r.2)), (.ok true, 1))
                    | some (Node.dir _ _ _) => (fs, (.error .eisdir, 1))
                    | some (Node.symlink _ _) => (fs, (.error .einval, 1))
                    | some (Node.file id₂) =>
                        match decide (id₂ = id₁) with
                        | true => (fs, (.error .eperm, 1))
                        | false =>
                          match decide (options.skipExisting = true) with
                          | true => (fs, (.ok false, 1))
                          | false =>
                            match decide (options.overwriteExisting = true) with
                            | true => (fs.modifyFile id₂ (fun _ => f₁), (.ok true, 1))
                            | false =>
                              match decide (options.updateExisting = true) with
                              | true =>
                                match fs.file? id₂ with
                                | some f₂ =>
                                    match decide (f₂.mtime < f₁.mtime) with
                                    | true => (fs.modifyFile id₂ (fun _ => f₁), (.ok true, 1))
                                    | false => (fs, (.ok false, 1))
                                | none => (fs, (.error .eio, 1))
                              | false => (fs, (.error .eexist, 1))
      | some (_, .dir _ _ _) => (fs, (.error .einval, 0))
      | _ => (fs, (.error .einval, 0))

/-- [fs.op.copy.file]/7 (complexity): `copy_file` invokes `status(to)` at most
once, directly or indirectly, whatever the outcome: every branch of the
implementation that consults `to` does so through the single lookup, and no
branch consults it twice. -/
theorem copyFileCoreTraced_count (src dst : Path) (options : CopyOptions) (fs : FS) :
    (copyFileCoreTraced src dst options fs).2.2 ≤ 1 := by
  simp only [copyFileCoreTraced]
  repeat (first | simp | split)

/-- The instrumented version is the ordinary `copy_file`: same resulting state
and same result, whatever the state and the options. -/
theorem copyFileCoreTraced_agrees (src dst : Path) (options : CopyOptions) (fs : FS) :
    (copyFileCoreTraced src dst options fs).1 = (copyFileCore src dst options fs).1 ∧
      (copyFileCoreTraced src dst options fs).2.1 = (copyFileCore src dst options fs).2 := by
  simp only [copyFileCoreTraced, copyFileCore]
  constructor
  · repeat (first | rfl | (exfalso; omega) | (split <;> simp_all))
  · repeat (first | rfl | (exfalso; omega) | (split <;> simp_all))

/-- [fs.op.copy.file]/7: the number of invocations of `status(to)` made by
`copy_file` is at most one. -/
theorem copyFileCore_status_to_count (src dst : Path) (options : CopyOptions) (fs : FS) :
    ∃ fs' r n, copyFileCore src dst options fs = (fs', r) ∧ n ≤ 1 ∧
      copyFileCoreTraced src dst options fs = (fs', (r, n)) := by
  obtain ⟨h1, h2⟩ := copyFileCoreTraced_agrees src dst options fs
  refine ⟨(copyFileCore src dst options fs).1, (copyFileCore src dst options fs).2,
    (copyFileCoreTraced src dst options fs).2.2, rfl, copyFileCoreTraced_count src dst options fs, ?_⟩
  rw [← h1, ← h2]

/-! ## [fs.op.current.path]/8: the current path is global state -/

/-- A change of the current path by code other than the filesystem library
("third-party or system library functions, or another thread"): the state is
shared, so such a change can be interleaved with any operation. -/
def FS.foreignChdir (fs : FS) (q : Path) : FS := { fs with cwd := q }

@[simp] theorem FS.foreignChdir_cwd (fs : FS) (q : Path) : (fs.foreignChdir q).cwd = q := rfl

/-- Every subsequent `current_path()` observes the foreign change. -/
theorem currentPath_foreignChdir (fs : FS) (q : Path) :
    (currentPath (fs.foreignChdir q)).2 = .ok q ∧ (currentPathEc (fs.foreignChdir q)).2 = (q, ErrorCode.ok) := ⟨rfl, rfl⟩

/-- A relative path is resolved relative to the changed current path: every
operation taking relative paths is affected by the foreign change. -/
theorem absoluteCore_foreignChdir (r : Path) (fs : FS) (q : Path) (hr : fs.os.isAbsolute r = false) :
    (absoluteCore r (fs.foreignChdir q)).2 = .ok (fs.os.append q r) := by
  simp [absoluteCore, FS.foreignChdir, hr]

/-- [fs.op.current.path]/8: the postcondition of `current_path(p)` is not
stable under a change of the current path made by other code: in a state where
`q` does not resolve, `equivalent(p, current_path())` reports an error
instead of being `true`, however `p` was established. -/
theorem currentPathSet_ensures_not_stable (p : Path) (fs' : FS) (q : Path) (e : OSErr)
    (hq : (fs'.foreignChdir q).resolve q = .error e) :
    ¬ CurrentPathEnsures (fs'.foreignChdir q) p := by
  intro hc
  simp only [CurrentPathEnsures, equivalentCore, FS.foreignChdir_cwd] at hc
  rw [hq] at hc
  cases h' : (fs'.foreignChdir q).resolve p with
  | error _ => rw [h'] at hc; simp at hc
  | ok _ => rw [h'] at hc; simp at hc

/-- `chdir(p)` succeeds when `p` is an absolute path to a directory, and
records exactly `p` as the current path. -/
theorem chdirPrim_abs_dir (p : Path) (fs : FS) (c : List String) (n : String) (pm : Perms) (t : Int)
    (es : List (String × Node)) (hp : fs.os.isAbsolute p = true)
    (h : fs.resolve p = .ok ⟨c, some (n, .dir pm t es)⟩) :
    FS.chdirPrim p fs = ({ fs with cwd := p }, .ok ()) := by
  simp only [FS.chdirPrim, h, Location.isDir, ite_true, hp]
  rfl

/-- A file system with two directories `/a` and `/b`. -/
def twoDirFs : FS :=
  { root := .dir 0o755 0 [("a", .dir 0o755 0 []), ("b", .dir 0o755 0 [])], cwd := Path.root, os := PathOS.posix }

theorem twoDirFs_resolve_a : twoDirFs.resolve (absPath ["a"]) = .ok ⟨[], some ("a", .dir 0o755 0 [])⟩ := by
  rw [twoDirFs.resolve_eq_walk _ {} (by
    simp [FS.startLocation, PathOS.isAbsolute, absPath, twoDirFs, PathOS.posix])]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?, Node.children,
    twoDirFs, absPath, symLoopMax]

theorem twoDirFs_resolve_b : twoDirFs.resolve (absPath ["b"]) = .ok ⟨[], some ("b", .dir 0o755 0 [])⟩ := by
  rw [twoDirFs.resolve_eq_walk _ {} (by
    simp [FS.startLocation, PathOS.isAbsolute, absPath, twoDirFs, PathOS.posix])]
  simp (config := { decide := true }) [walk, Location.dirChain, FS.lookupDir?, Node.lookup?, Node.children,
    twoDirFs, absPath, symLoopMax, List.lookup]

theorem absPath_isAbsolute (es : List String) : PathOS.posix.isAbsolute (absPath es) = true := by
  simp [PathOS.isAbsolute, absPath, PathOS.posix]

/-- Resolution of an absolute path does not depend on the current path, so
after the first thread's `chdir` both directories still resolve as before. -/
theorem twoDirFs_resolve_after (q : Path) (p : Path) (loc : Location)
    (hp : twoDirFs.os.isAbsolute p = true) (h : twoDirFs.resolve p = .ok loc) :
    (twoDirFs.foreignChdir q).resolve p = .ok loc := by
  rw [← FS.resolve_congr twoDirFs (twoDirFs.foreignChdir q) p rfl rfl hp]
  exact h

/-- [fs.op.current.path]/8, "another thread": two threads establishing
`current_path("/a")` and `current_path("/b")` in interleaved order: the final
current path is that of the last thread, and the postcondition of the first
thread no longer holds, although its call succeeded. -/
theorem currentPathSet_race :
    (currentPathSetCore (absPath ["a"]) twoDirFs).2 = .ok () ∧
    (currentPathSetCore (absPath ["b"]) (twoDirFs.foreignChdir (absPath ["a"]))).2 = .ok () ∧
    ((currentPathSetCore (absPath ["b"]) (twoDirFs.foreignChdir (absPath ["a"]))).1).cwd = absPath ["b"] ∧
    ¬ CurrentPathEnsures ((currentPathSetCore (absPath ["b"]) (twoDirFs.foreignChdir (absPath ["a"]))).1) (absPath ["a"]) ∧
    CurrentPathEnsures ((currentPathSetCore (absPath ["b"]) (twoDirFs.foreignChdir (absPath ["a"]))).1) (absPath ["b"]) := by
  have ha := twoDirFs_resolve_a
  have hb := twoDirFs_resolve_b
  have habsa : PathOS.posix.isAbsolute (absPath ["a"]) = true := absPath_isAbsolute _
  have habsb : PathOS.posix.isAbsolute (absPath ["b"]) = true := absPath_isAbsolute _
  have hb' : (twoDirFs.foreignChdir (absPath ["a"])).resolve (absPath ["b"]) =
      .ok ⟨[], some ("b", .dir 0o755 0 [])⟩ := twoDirFs_resolve_after _ _ _ habsb hb
  have ha' : (twoDirFs.foreignChdir (absPath ["b"])).resolve (absPath ["a"]) =
      .ok ⟨[], some ("a", .dir 0o755 0 [])⟩ := twoDirFs_resolve_after _ _ _ habsa ha
  have hb'' : (twoDirFs.foreignChdir (absPath ["b"])).resolve (absPath ["b"]) =
      .ok ⟨[], some ("b", .dir 0o755 0 [])⟩ := twoDirFs_resolve_after _ _ _ habsb hb
  have h1 : currentPathSetCore (absPath ["a"]) twoDirFs =
      (twoDirFs.foreignChdir (absPath ["a"]), .ok ()) :=
    chdirPrim_abs_dir (absPath ["a"]) twoDirFs [] "a" 0o755 0 [] habsa ha
  have h2 : currentPathSetCore (absPath ["b"]) (twoDirFs.foreignChdir (absPath ["a"])) =
      (twoDirFs.foreignChdir (absPath ["b"]), .ok ()) :=
    chdirPrim_abs_dir (absPath ["b"]) (twoDirFs.foreignChdir (absPath ["a"])) [] "b" 0o755 0 [] habsb hb'
  rw [h1, h2]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro hc
    simp only [CurrentPathEnsures, equivalentCore, FS.foreignChdir_cwd, ha', hb'', Location.sameEntity, Node.isDir,
      Node.isSymlink] at hc
    exact absurd hc (by simp)
  · simp only [CurrentPathEnsures, equivalentCore, FS.foreignChdir_cwd, ha', hb'', Location.sameEntity, Node.isDir,
    Node.isSymlink]
    rfl

end CppStd.Iostreams.Part11
