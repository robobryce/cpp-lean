import CppStd.Core
import CppStd.Iostreams.Part11.OpsStatus

/-!
# Path operations: [fs.op.absolute], [fs.op.canonical], [fs.op.weakly.canonical],
# [fs.op.relative], [fs.op.proximate], [fs.op.current.path],
# [fs.op.temp.dir.path] and [fs.op.read.symlink]

Every function has a core (`Outcome FS α`) reporting the operating-system
error; its `error_code&` overload returns `path()` on error and its throwing
overload reports as specified in [fs.err.report].
-/

namespace CppStd.Iostreams.Part11

/-! ## Locations as paths -/

/-- The absolute path naming a location. Directory chains are stored with the
name nearest the location first, so the entries of the path are the reversal
of the chain extended by the final name. -/
def Location.toPath (loc : Location) : Path :=
  { rootDirectory := true,
    entries := (match loc.entry with
      | none => loc.dir
      | some (n, _) => n :: loc.dir).reverse }

/-- The path of a location has no dot or dot-dot elements and is absolute
(on POSIX, where a bare root directory makes a path absolute). -/
theorem Location.toPath_isAbsolute (loc : Location) :
    PathOS.posix.isAbsolute loc.toPath = true := by
  simp [Location.toPath, PathOS.isAbsolute, PathOS.posix, Path.hasRootDirectory]

/-- A location naming the root has the root path. -/
@[simp] theorem Location.toPath_root : (⟨[], none⟩ : Location).toPath = Path.root := by
  simp [Location.toPath, Path.root]

/-! ## [fs.op.absolute] -/

/-- Core of `absolute(p)` ([fs.op.absolute]/1–2): composes an absolute path
referencing the same file system location as `p` as the operating system
does: `p` if it is already absolute, otherwise `current_path() / p`. No
query of secondary storage is made and `!exists(p)` is not an error. -/
def absoluteCore (p : Path) : Outcome FS Path := fun fs =>
  (fs, .ok (if fs.os.isAbsolute p then p else fs.os.append fs.cwd p))

/-- The `ec` overload returns `path()` if an error occurs. -/
def absoluteEc (p : Path) (fs : FS) : FS × (Path × ErrorCode) :=
  ecOverload (fun _ => Path.nil) (absoluteCore p) fs

/-- `path absolute(const path& p);` -/
def absolute (p : Path) (fs : FS) : FS × Except FileSystemError Path :=
  throwingOverload (some p) none (absoluteCore p) fs

/-- [fs.op.absolute]/3: the composed path is absolute. An absolute `cwd`
composes with a relative path into an absolute path. -/
theorem append_isAbsolute_of_isAbsolute (os : PathOS) (p q : Path) (hp : os.isAbsolute p = true)
    (hq : q.rootName = p.rootName) : os.isAbsolute (os.append p q) = true := by
  simp only [PathOS.isAbsolute, Bool.and_eq_true, Bool.or_eq_true] at hp
  have hr : (p.rootName.isSome || os.bareRootDirIsAbsolute) = true :=
    Bool.or_eq_true _ _ |>.mpr hp.2
  simp only [PathOS.append]
  split
  · rename_i h
    rw [Bool.or_eq_true] at h
    cases h with
    | inl h => exact h
    | inr h =>
      simp only [Bool.and_eq_true] at h
      have h2 := h.2
      simp [hq] at h2
  · rename_i _
    split
    · simp [PathOS.isAbsolute, hr]
    · simp [PathOS.isAbsolute, hp.1, hr]

/-- [fs.op.absolute]/3: for the returned path `rp`, `rp.is_absolute()` is
true unless an error occurs. -/
theorem absoluteCore_ok (p : Path) (fs : FS) (hc : fs.os.isAbsolute fs.cwd = true)
    (hrn : p.rootName = fs.cwd.rootName) :
    ∃ rp, (absoluteCore p fs).2 = .ok rp ∧ fs.os.isAbsolute rp = true := by
  simp only [absoluteCore]
  split
  · next h => exact ⟨p, rfl, h⟩
  · next _ =>
      exact ⟨fs.os.append fs.cwd p, rfl, append_isAbsolute_of_isAbsolute fs.os fs.cwd p hc hrn⟩

/-- The `ec` overload never reports an error. -/
theorem absoluteEc_never_errors (p : Path) (fs : FS) :
    ∃ rp, (absoluteEc p fs).2 = (rp, ErrorCode.ok) := by
  exact ⟨_, (ecOverload_ok_iff (fun _ => Path.nil) (absoluteCore p) fs
    (if fs.os.isAbsolute p then p else fs.os.append fs.cwd p)).mpr ⟨fs, rfl⟩⟩

/-- For POSIX, `absolute(p)` is `current_path() / p` for a relative `p`. -/
theorem absoluteCore_relative (p : Path) (fs : FS) (h : ¬fs.os.isAbsolute p) :
    (absoluteCore p fs).2 = .ok (fs.os.append fs.cwd p) := by
  simp [absoluteCore, h]

/-! ## [fs.op.canonical] -/

/-- Whether `p` resolves to an existing file system object. -/
def FS.resolves (fs : FS) (p : Path) : Bool :=
  match fs.resolve p with
  | .ok _ => true
  | .error _ => false

@[simp] theorem FS.resolves_ok (fs : FS) (p : Path) (loc : Location) (h : fs.resolve p = .ok loc) :
    fs.resolves p = true := by simp [FS.resolves, h]

@[simp] theorem FS.resolves_error (fs : FS) (p : Path) (e : OSErr) (h : fs.resolve p = .error e) :
    fs.resolves p = false := by simp [FS.resolves, h]

/-- Core of `canonical(p)` ([fs.op.canonical]/1–3): converts `p` to an
absolute path naming the same file system object, obtained by resolving
every element (symbolic links, dot and dot-dot) and composing the path of
the location reached. `!exists(p)` is an error. -/
def canonicalCore (p : Path) : Outcome FS Path := fun fs =>
  match fs.resolve p with
  | .error e => (fs, .error e)
  | .ok loc => (fs, .ok loc.toPath)

/-- `path canonical(const path& p, error_code& ec);` returns `path()` if an
error occurs. -/
def canonicalEc (p : Path) (fs : FS) : FS × (Path × ErrorCode) :=
  ecOverload (fun _ => Path.nil) (canonicalCore p) fs

/-- `path canonical(const path& p);` -/
def canonical (p : Path) (fs : FS) : FS × Except FileSystemError Path :=
  throwingOverload (some p) none (canonicalCore p) fs

/-- [fs.op.canonical]/2: the result refers to the same file system object as
`absolute(p)`: it is the path of the location `p` resolves to. -/
theorem canonicalCore_ok (p : Path) (fs : FS) (loc : Location) (h : fs.resolve p = .ok loc) :
    (canonicalCore p fs).2 = .ok loc.toPath := by simp [canonicalCore, h]

/-- [fs.op.canonical]/3: `!exists(p)` is an error. -/
theorem canonicalCore_not_exists (p : Path) (fs : FS) (e : OSErr)
    (h : fs.resolve p = .error e) (he : errorFileType e = .notFound) :
    (existsCore p fs).2 = .ok false ∧ (canonicalCore p fs).2 = .error e :=
  ⟨not_exists_of_resolve_error p fs e h he, by simp [canonicalCore, h]⟩

/-- `canonical` fails exactly when `p` cannot be resolved. -/
theorem canonicalCore_err_iff (p : Path) (fs : FS) (e : OSErr) :
    (canonicalCore p fs).2 = .error e ↔ fs.resolve p = .error e := by
  simp only [canonicalCore]
  cases h : fs.resolve p with
  | ok loc => simp [h]
  | error e' => simp [h]

/-- The result of `canonical` is an absolute path (on POSIX). -/
theorem canonicalCore_isAbsolute (p : Path) (fs : FS) (loc : Location) (h : fs.resolve p = .ok loc) :
    ∃ rp, (canonicalCore p fs).2 = .ok rp ∧ PathOS.posix.isAbsolute rp = true := by
  exact ⟨loc.toPath, canonicalCore_ok p fs loc h, Location.toPath_isAbsolute loc⟩

/-! ## [fs.op.weakly.canonical] -/

/-- Auxiliary recursion for `leadingExisting`: the largest `k' ≤ k` such
that the first `k'` elements of `p` resolve to an existing file. -/
def FS.leadingExistingAux (fs : FS) (p : Path) : Nat → Nat
  | 0 => 0
  | k + 1 => if fs.resolves (p.take (k + 1)) then k + 1 else fs.leadingExistingAux p k

/-- The number of leading filename elements of `p` that exist: the largest
`k ≤ p.filename().size()` such that the path composed of the first `k`
elements resolves to an existing file. -/
def FS.leadingExisting (fs : FS) (p : Path) : Nat := fs.leadingExistingAux p p.entries.length

theorem FS.leadingExistingAux_le (fs : FS) (p : Path) : ∀ k, fs.leadingExistingAux p k ≤ k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      simp only [FS.leadingExistingAux]
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le ih

theorem FS.leadingExisting_le (fs : FS) (p : Path) : fs.leadingExisting p ≤ p.entries.length :=
  fs.leadingExistingAux_le p _

/-! ## Normal form of clean paths -/

/-- A list of filenames containing neither `.`, `..` nor an empty name. -/
def entriesClean (es : List String) : Prop := ∀ s ∈ es, s ≠ "." ∧ s ≠ ".." ∧ s ≠ ""

/-- `normGo` over clean filenames just accumulates them. -/
theorem Path.normGo_clean {es : List String} (h : entriesClean es) (acc : List String) (tr : Bool) :
    normGo acc tr es = (acc.reverse ++ es, tr) := by
  induction es generalizing acc with
  | nil => simp [normGo]
  | cons s rest ih =>
      obtain ⟨h1, h2, h3⟩ := h s List.mem_cons_self
      have hrest : entriesClean rest := fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp only [normGo, h1, h2, h3, ite_false, ite_true]
      rw [ih hrest]
      simp [List.reverse_cons, List.append_assoc]

/-- [fs.path.generic]/6: a path whose filenames are clean is already in
normal form. -/
theorem Path.lexicallyNormal_of_clean {p : Path} (h : entriesClean p.entries) :
    p.lexicallyNormal = p := by
  have hf : List.filter (fun x => decide (x ≠ "..")) p.entries = p.entries :=
    List.filter_eq_self.mpr fun s hs => by
      exact decide_eq_true (h s hs).2.1
  cases p with
  | mk rn rd es =>
      simp only [Path.lexicallyNormal, normGo_clean h [] false, List.reverse_nil, List.nil_append,
        hf, Bool.false_and, ite_false, ite_true]
      split
      · rfl
      · next houter =>
        split
        · next h => simp_all
        · split <;> rfl

/-- A location is clean when every name on its path is a proper filename. -/
def Location.clean (loc : Location) : Prop :=
  entriesClean (match loc.entry with
    | none => loc.dir
    | some (n, _) => n :: loc.dir)

/-- The path of a clean location has clean filenames. -/
theorem Location.toPath_entriesClean (loc : Location) (h : loc.clean) :
    entriesClean loc.toPath.entries := by
  intro s hs
  simp only [Location.toPath, List.mem_reverse] at hs
  exact h s hs

/-- The path of a clean location is in normal form. -/
theorem Location.toPath_normal (loc : Location) (h : loc.clean) : loc.toPath.lexicallyNormal = loc.toPath :=
  Path.lexicallyNormal_of_clean (loc.toPath_entriesClean h)

/-- Core of `weakly_canonical(p)` ([fs.op.weakly.canonical]/1–4): the result
of `canonical` applied to the leading elements of `p` that exist, followed
by `operator/=` with each of the remaining elements, normalized. -/
def weaklyCanonicalCore (p : Path) : Outcome FS Path := fun fs =>
  match fs.resolve (p.take (fs.leadingExisting p)) with
  | .error e => (fs, .error e)
  | .ok loc =>
      let tail := p.entries.drop (fs.leadingExisting p)
      (fs, .ok ((appendEntries loc.toPath fs.os tail).lexicallyNormal))
where
  /-- `r /= s` for each element of `es`. -/
  appendEntries (r : Path) (os : PathOS) : List String → Path
    | [] => r
    | s :: es => appendEntries (os.appendElement r s) os es

/-- `path weakly_canonical(const path& p, error_code& ec);` -/
def weaklyCanonicalEc (p : Path) (fs : FS) : FS × (Path × ErrorCode) :=
  ecOverload (fun _ => Path.nil) (weaklyCanonicalCore p) fs

/-- `path weakly_canonical(const path& p);` -/
def weaklyCanonical (p : Path) (fs : FS) : FS × Except FileSystemError Path :=
  throwingOverload (some p) none (weaklyCanonicalCore p) fs

/-- [fs.op.weakly.canonical]/3: the result is in normal form: it is the
result of `lexically_normal()`. -/
theorem weaklyCanonicalCore_normal (p : Path) (fs : FS) (rp : Path)
    (h : (weaklyCanonicalCore p fs).2 = .ok rp) : ∃ base, rp = Path.lexicallyNormal base := by
  simp only [weaklyCanonicalCore] at h
  split at h
  · exact absurd h (by simp)
  · next loc _ =>
      simp only [Except.ok.injEq] at h
      subst h; exact ⟨_, rfl⟩
theorem Path.lexicallyNormal_apply (p : Path) : Path.lexicallyNormal p = p.lexicallyNormal := rfl

/-- If `p` exists, `weakly_canonical(p)` is `canonical(p)`. -/
theorem weaklyCanonicalCore_of_resolves (p : Path) (fs : FS) (loc : Location)
    (h : fs.resolve p = .ok loc) (hc : loc.clean) :
    (weaklyCanonicalCore p fs).2 = (canonicalCore p fs).2 := by
  have hres : fs.resolves p = true := by simp [h]
  have ht : p.take p.entries.length = p := by simp [Path.take]
  have hl : fs.leadingExisting p = p.entries.length := by
    simp only [FS.leadingExisting]
    cases he : p.entries with
    | nil => rfl
    | cons e rest =>
        have ht2 : p.take (rest.length + 1) = p := by
          cases p with
          | mk rn rd es =>
              have he' : es = e :: rest := he
              subst he'
              simp [Path.take, List.take_cons]
        simp only [List.length_cons, FS.leadingExistingAux, ht2, hres, ite_true]
  simp only [weaklyCanonicalCore, canonicalCore, hl, ht, List.drop_length]
  rw [h]
  simp only [weaklyCanonicalCore.appendEntries]
  exact congrArg _ (loc.toPath_normal hc)

/-! ## [fs.op.relative] and [fs.op.proximate] -/

/-- Core of `relative(p, base)` ([fs.op.relative]/1–4):
`weakly_canonical(p).lexically_relative(weakly_canonical(base))`, or an
error at the first failing `weakly_canonical`. -/
def relativeCore (p base : Path) : Outcome FS Path := fun fs =>
  match weaklyCanonicalCore p fs with
  | (_, .error e) => (fs, .error e)
  | (_, .ok cp) =>
      match weaklyCanonicalCore base fs with
      | (_, .error e) => (fs, .error e)
      | (_, .ok cb) => (fs, .ok (fs.os.lexicallyRelative cp cb))

/-- Core of `proximate(p, base)` ([fs.op.proximate]/1–4):
`weakly_canonical(p).lexically_proximate(weakly_canonical(base))`. -/
def proximateCore (p base : Path) : Outcome FS Path := fun fs =>
  match weaklyCanonicalCore p fs with
  | (_, .error e) => (fs, .error e)
  | (_, .ok cp) =>
      match weaklyCanonicalCore base fs with
      | (_, .error e) => (fs, .error e)
      | (_, .ok cb) => (fs, .ok (fs.os.lexicallyProximate cp cb))

/-- `path relative(const path& p, const path& base, error_code& ec);` returns
`path()` at the first error occurrence. -/
def relativeEc (p base : Path) (fs : FS) : FS × (Path × ErrorCode) :=
  ecOverload (fun _ => Path.nil) (relativeCore p base) fs

/-- `path relative(const path& p, const path& base = current_path());` -/
def relative (p base : Path) (fs : FS) : FS × Except FileSystemError Path :=
  throwingOverload (some p) (some base) (relativeCore p base) fs

/-- `path proximate(const path& p, const path& base, error_code& ec);` -/
def proximateEc (p base : Path) (fs : FS) : FS × (Path × ErrorCode) :=
  ecOverload (fun _ => Path.nil) (proximateCore p base) fs

/-- `path proximate(const path& p, const path& base = current_path());` -/
def proximate (p base : Path) (fs : FS) : FS × Except FileSystemError Path :=
  throwingOverload (some p) (some base) (proximateCore p base) fs

/-- `relative` and `proximate` succeed exactly when both `weakly_canonical`
calls succeed, with the value specified in [fs.op.relative]/3,
[fs.op.proximate]/3. -/
theorem relativeCore_ok (p base cp cb : Path) (fs : FS)
    (hp : (weaklyCanonicalCore p fs).2 = .ok cp) (hb : (weaklyCanonicalCore base fs).2 = .ok cb) :
    (relativeCore p base fs).2 = .ok (fs.os.lexicallyRelative cp cb) := by
  simp only [relativeCore]
  have hp' : weaklyCanonicalCore p fs = ((weaklyCanonicalCore p fs).1, .ok cp) := by
    simp [Prod.ext_iff, hp]
  have hb' : weaklyCanonicalCore base fs = ((weaklyCanonicalCore base fs).1, .ok cb) := by
    simp [Prod.ext_iff, hb]
  rw [hp', hb']

theorem proximateCore_ok (p base cp cb : Path) (fs : FS)
    (hp : (weaklyCanonicalCore p fs).2 = .ok cp) (hb : (weaklyCanonicalCore base fs).2 = .ok cb) :
    (proximateCore p base fs).2 = .ok (fs.os.lexicallyProximate cp cb) := by
  simp only [proximateCore]
  have hp' : weaklyCanonicalCore p fs = ((weaklyCanonicalCore p fs).1, .ok cp) := by
    simp [Prod.ext_iff, hp]
  have hb' : weaklyCanonicalCore base fs = ((weaklyCanonicalCore base fs).1, .ok cb) := by
    simp [Prod.ext_iff, hb]
  rw [hp', hb']

theorem relativeCore_err (p base : Path) (fs : FS) (e : OSErr)
    (hp : (weaklyCanonicalCore p fs).2 = .error e) :
    (relativeCore p base fs).2 = .error e := by
  simp only [relativeCore]
  have hp' : weaklyCanonicalCore p fs = ((weaklyCanonicalCore p fs).1, .error e) := by
    simp [Prod.ext_iff, hp]
  rw [hp']

theorem proximateCore_err (p base : Path) (fs : FS) (e : OSErr)
    (hp : (weaklyCanonicalCore p fs).2 = .error e) :
    (proximateCore p base fs).2 = .error e := by
  simp only [proximateCore]
  have hp' : weaklyCanonicalCore p fs = ((weaklyCanonicalCore p fs).1, .error e) := by
    simp [Prod.ext_iff, hp]
  rw [hp']

/-! ## [fs.op.current.path] -/

/-- `path current_path(error_code& ec);` ([fs.op.current.path]/1–3): the
absolute path of the current working directory as if by POSIX `getcwd`. -/
def currentPathEc (fs : FS) : FS × (Path × ErrorCode) :=
  ecOverload (fun _ => Path.nil) FS.getcwdPrim fs

/-- `path current_path();` -/
def currentPath (fs : FS) : FS × Except FileSystemError Path :=
  throwingOverload none none FS.getcwdPrim fs

/-- Core of `current_path(p)` ([fs.op.current.path]/4–6): establishes the
postcondition as if by POSIX `chdir(p)`. -/
def currentPathSetCore (p : Path) : Outcome FS Unit := FS.chdirPrim p

/-- `void current_path(const path& p, error_code& ec) noexcept;` -/
def currentPathSetEc (p : Path) (fs : FS) : FS × (Unit × ErrorCode) :=
  ecOverload (fun _ => ()) (currentPathSetCore p) fs

/-- `void current_path(const path& p);` -/
def currentPathSet (p : Path) (fs : FS) : FS × Except FileSystemError Unit :=
  throwingOverload (some p) none (currentPathSetCore p) fs

/-- [fs.op.current.path]/5: postcondition `equivalent(p, current_path())`. -/
def CurrentPathEnsures (fs : FS) (p : Path) : Prop := (equivalentCore p fs.cwd fs).2 = .ok true

/-- A location is the same entity as itself. -/
theorem Location.sameEntity_refl (loc : Location) : loc.sameEntity loc = true := by
  unfold Location.sameEntity
  cases h : loc.entry with
  | none => rfl
  | some e =>
      simp only [h]
      cases e with
      | mk n nd => cases nd <;> simp [Node.isDir, Node.isSymlink]

/-- Directory lookup depends only on the root directory. -/
theorem FS.lookupDir?_congr (fs fs' : FS) (hr : fs.root = fs'.root) (c : List String) :
    fs.lookupDir? c = fs'.lookupDir? c := by
  induction c with
  | nil => simp [FS.lookupDir?, hr]
  | cons n c ih =>
      simp only [FS.lookupDir?, ih]
      all_goals first
        | rfl
        | (split <;> first | rfl | (next h => rw [h]; rfl) | (next h => rw [← h]; rfl))


/-- Resolving a path depends only on the root directory and the operating
system pathname semantics, not on the current working directory. -/
theorem FS.walk_congr (fs fs' : FS) (follow : Bool) (hr : fs.root = fs'.root)
    (ho : fs.os = fs'.os) :
    ∀ fuel loc rest, walk fs follow fuel loc rest = walk fs' follow fuel loc rest := by
  intro fuel
  induction fuel with
  | zero =>
      intro loc rest
      induction rest generalizing loc with
      | nil => simp only [walk]
      | cons s rest ih =>
          simp only [walk]
          split
          · exact ih _
          · split
            · rfl
            · rfl
            · split
              · next hdot =>
                split
                · split
                  · exact ih _
                  · exact ih _
                · exact ih _
              · next hdot =>
                rw [← FS.lookupDir?_congr fs fs' hr]
                cases hld : fs.lookupDir? loc.dirChain with
                | none => rfl
                | some d =>
                    dsimp only
                    cases hd : d.lookup? s with
                    | none => rfl
                    | some n =>
                      cases n with
                      | file id => exact ih _
                      | dir _ _ _ => exact ih _
                      | symlink _ _ =>
                        first
                          | rfl
                          | (dsimp only; split <;> rfl)
  | succ fuel ih =>
      intro loc rest
      induction rest generalizing loc with
      | nil => simp only [walk]
      | cons s rest ih' =>
          simp only [walk]
          split
          · exact ih' _
          · split
            · rfl
            · rfl
            · split
              · next hdot =>
                split
                · split
                  · exact ih' _
                  · exact ih' _
                · exact ih' _
              · next hdot =>
                rw [← FS.lookupDir?_congr fs fs' hr]
                cases hld : fs.lookupDir? loc.dirChain with
                | none => rfl
                | some d =>
                    dsimp only
                    cases hd : d.lookup? s with
                    | none => rfl
                    | some n =>
                      cases n with
                      | file id => exact ih' _
                      | dir _ _ _ => exact ih' _
                      | symlink t pr =>
                        dsimp only
                        split
                        · rfl
                        · try dsimp only
                          rw [ho]
                          exact ih _ _

/-- Resolution of an absolute path does not depend on the current working
directory. -/
theorem FS.resolve_congr (fs fs' : FS) (p : Path) (hr : fs.root = fs'.root)
    (ho : fs.os = fs'.os) (hp : fs.os.isAbsolute p = true) : fs.resolve p = fs'.resolve p := by
  have hp' : fs'.os.isAbsolute p = true := ho ▸ hp
  simp only [FS.resolve, FS.startLocation, ho, hp', ite_true]
  have hw := FS.walk_congr fs fs' true hr ho symLoopMax (⟨[], none⟩ : Location) p.entries
  show walk fs true symLoopMax (⟨[], none⟩ : Location) p.entries =
    walk fs' true symLoopMax (⟨[], none⟩ : Location) p.entries
  exact hw

/-- [fs.op.current.path]/5: after `current_path(p)` succeeds for an absolute
`p`, `equivalent(p, current_path())` holds. -/
theorem currentPathSet_ensures (p : Path) (fs fs' : FS) (hp : fs.os.isAbsolute p = true)
    (h : currentPathSetCore p fs = (fs', .ok ())) : CurrentPathEnsures fs' p := by
  simp only [currentPathSetCore, FS.chdirPrim] at h
  split at h
  · exact absurd h (by simp)
  · next l hl =>
      split at h
      · next hdir =>
        have hp' : fs.os.isAbsolute p = true := hp
        simp only [hp', ite_true, Prod.mk.injEq, Except.ok.injEq] at h
        have hroot : fs'.root = fs.root := h.1 ▸ rfl
        have hos : fs'.os = fs.os := h.1 ▸ rfl
        have hcwd : fs'.cwd = p := h.1 ▸ rfl
        have hres' : fs'.resolve p = fs.resolve p := FS.resolve_congr fs' fs p hroot hos (hos ▸ hp')
        simp only [CurrentPathEnsures, equivalentCore, hres', hcwd]
        cases hrl : fs.resolve p with
        | ok a => simp [Location.sameEntity_refl]
        | error e => rw [hl] at hrl; exact absurd hrl (by simp)
      · exact absurd h (by simp)

/-- `current_path()` never fails in this model: the state records it. -/
theorem currentPath_ok (fs : FS) : (currentPath fs).2 = .ok fs.cwd := rfl

/-! ## [fs.op.temp.dir.path] -/

/-- Core of `temp_directory_path()` ([fs.op.temp.dir.path]/1–4): the
unspecified directory path `p` suitable for temporary files; an error is
reported if `exists(p)` or `is_directory(p)` is `false`. -/
def tempDirectoryPathCore : Outcome FS Path := fun fs =>
  match fs.resolve fs.tempDir with
  | .error e => (fs, .error e)
  | .ok loc => if loc.isDir then (fs, .ok fs.tempDir) else (fs, .error .enotdir)

/-- `path temp_directory_path(error_code& ec);` -/
def tempDirectoryPathEc (fs : FS) : FS × (Path × ErrorCode) :=
  ecOverload (fun _ => Path.nil) tempDirectoryPathCore fs

/-- `path temp_directory_path();` -/
def tempDirectoryPath (fs : FS) : FS × Except FileSystemError Path :=
  throwingOverload (some fs.tempDir) none tempDirectoryPathCore fs

/-- Whether a location names a directory is a property of its node's type. -/
theorem Location.isDir_eq_nodeType (fs : FS) (loc : Location) (hroot : fs.root.isDir = true) :
    loc.isDir = (fs.nodeType (fs.locationNode loc) == .directory) := by
  cases he : loc.entry with
  | none =>
      simp only [Location.isDir, FS.locationNode, he]
      cases hr : fs.root with
      | dir _ _ _ => rfl
      | file id => rw [hr] at hroot; simp [Node.isDir] at hroot
      | symlink _ _ => rw [hr] at hroot; simp [Node.isDir] at hroot
  | some e =>
      cases e with
      | mk n nd =>
        simp only [FS.locationNode, he]
        cases nd with
        | dir _ _ _ => simp [Location.isDir, FS.nodeType, he, Node.isDir]
        | file id =>
            simp [Location.isDir, FS.nodeType, he, Node.isDir]
            cases hf : fs.file? id with
            | none => simp
            | some f =>
                show ¬f.kind.toFileType = FileType.directory
                cases f.kind <;> first
                  | decide
                  | (intro h; exact FileType.noConfusion h)
        | symlink _ _ => simp [Location.isDir, FS.nodeType, he, Node.isDir]

/-- The result is the temporary directory, and it is a directory. -/
theorem tempDirectoryPathCore_ok (fs : FS) (loc : Location) (hroot : fs.root.isDir = true)
    (h : fs.resolve fs.tempDir = .ok loc) (hd : loc.isDir = true) :
    (tempDirectoryPathCore fs).2 = .ok fs.tempDir ∧ (FS.isDirectoryEc fs.tempDir fs).2.1 = true := by
  refine ⟨by simp [tempDirectoryPathCore, h, hd], ?_⟩
  simp only [FS.isDirectoryEc, FS.isXEc, statusEc_ok fs.tempDir fs loc h]
  simp only [statusOfNode, FileStatus.type, isDirectoryStatus]
  rw [← Location.isDir_eq_nodeType fs loc hroot, hd]

/-! ## [fs.op.read.symlink] -/

/-- Core of `read_symlink(p)` ([fs.op.read.symlink]/1–4): the path contained
in the symbolic link `p` resolves to; an error if `p` does not resolve to a
symbolic link. -/
def readSymlinkCore (p : Path) : Outcome FS Path := FS.readlinkPrim p

/-- `path read_symlink(const path& p, error_code& ec);` -/
def readSymlinkEc (p : Path) (fs : FS) : FS × (Path × ErrorCode) :=
  ecOverload (fun _ => Path.nil) (readSymlinkCore p) fs

/-- `path read_symlink(const path& p);` -/
def readSymlink (p : Path) (fs : FS) : FS × Except FileSystemError Path :=
  throwingOverload (some p) none (readSymlinkCore p) fs

/-- If `p` resolves to a symbolic link whose target is `t`, the result is
`t`. -/
theorem readSymlinkCore_ok (p : Path) (fs : FS) (c : List String) (n : String) (t : Path) (prms : Perms)
    (h : fs.resolveNoFollow p = .ok ⟨c, some (n, .symlink t prms)⟩) :
    (readSymlinkCore p fs).2 = .ok t := by
  simp [readSymlinkCore, FS.readlinkPrim, h, FS.symlinkTarget]

/-- It is an error if `p` does not resolve to a symbolic link. -/
theorem readSymlinkCore_not_symlink (p : Path) (fs : FS) (c : List String) (n : String) (e : Node)
    (ht : FS.symlinkTarget e = none)
    (h : fs.resolveNoFollow p = .ok ⟨c, some (n, e)⟩) :
    (readSymlinkCore p fs).2 = .error .einval := by
  simp only [readSymlinkCore, FS.readlinkPrim, h]
  split
  · next t ht' =>
    rw [ht] at ht'
    exact absurd ht' (by simp)
  · rfl

end CppStd.Iostreams.Part11
