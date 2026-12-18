import CppStd.Iostreams.Part09.Obs

/-!
# Generation, iterators and non-member functions: the remaining paragraphs

The Windows forms of the examples of [fs.path.modifiers]/4, /8, /11, the
Windows forms of the generation examples ([fs.path.gen]/2, /5) together with
the remark that the preferred separator does not affect path equality, a model
of the file system that distinguishes path equality from path equivalence
([fs.path.gen]/6, /9, [fs.path.nonmember]/4), and the invalidation of iterators
by non-const member functions ([fs.path.itr]/3).
-/

namespace CppStd.Iostreams.Part09

open GenPath

/-! ## The modifiers' examples on Windows, [fs.path.modifiers]/4, /8, /11 -/

/-- The native pathname after `make_preferred()` on Windows uses the
preferred separator. -/
example :
    makePreferredNative windows (windows.N (windows.parse "foo/bar".toList)) = "foo\\bar".toList := by
  decide

/-- The preferred separator does not affect path equality ([fs.path.modifiers]/4,
[fs.path.gen]/2): `path("foo/bar")` and `path("foo\\bar")` compare equal on
Windows because the generic form of both is `foo/bar`. -/
theorem windows_eq_of_makePreferred :
    PathOS.pathEq windows (windows.parse "foo/bar".toList) (windows.parse "foo\\bar".toList) = true := by
  decide

/-- More generally, `make_preferred()` changes the native pathname only: a
well-formed path compares equal to the path parsed back from its preferred
native pathname, because the generic form is unchanged ([fs.path.modifiers]/4). -/
theorem windows_eq_preferred (g : GenPath) (hw : g.Wf windows) (hr : windows.NoRootPrefix g) :
    PathOS.pathEq windows g (windows.parse (makePreferredNative windows (windows.N g))) = true := by
  have hparse : windows.parse (makePreferredNative windows (windows.N g)) = windows.parse (windows.N g) := by
    simp only [makePreferredNative]
    congr 1
    refine (List.map_congr_left (fun c hc => ?_)).trans (List.map_id _)
    have hc' : c ≠ '/' := by
      intro h'
      obtain ⟨x, _, hx⟩ := List.mem_map.mp (h' ▸ hc)
      by_cases hx' : (x == '/') = true
      · rw [hx'] at hx; simp at hx
      · simp [hx'] at hx
        exact hx' (by rw [hx]; rfl)
    by_cases h : windows.isSep c = true
    · have h' : c = '/' ∨ c = '\\' := by simpa [windows, windowsCore] using h
      rcases h' with h' | h'
      · exact absurd h' hc'
      · simp [windows, windowsCore, h']
    · simp [h]
  have hpt : windows.parse (windows.N g) = g := windows_G_N hw hr
  rw [hparse, hpt]
  simp only [PathOS.pathEq, beq_iff_eq, PathOS.compareG_eq_iff]
  exact ⟨trivial, trivial, trivial⟩

/-- [fs.path.modifiers]/8: `path("/foo").replace_filename("bar")` yields
`/bar` on Windows as well (`/` is a directory-separator there). -/
example :
    (windows.parse "/foo".toList).replaceFilename windows (windows.parse "bar".toList) =
      windows.parse "/bar".toList := by decide

/-- [fs.path.modifiers]/8: `path("/").replace_filename("bar")` yields `/bar` on
Windows. -/
example :
    (windows.parse "/".toList).replaceFilename windows (windows.parse "bar".toList) =
      windows.parse "/bar".toList := by decide

/-- [fs.path.modifiers]/11: `path("/foo").replace_filename("bar")` yields
`/bar` on POSIX. -/
example :
    (posix.parse "/foo".toList).replaceFilename posix (posix.parse "bar".toList) =
      posix.parse "/bar".toList := by decide

/-- [fs.path.modifiers]/11: `path("/").replace_filename("bar")` yields `/bar`
on POSIX. -/
example :
    (posix.parse "/".toList).replaceFilename posix (posix.parse "bar".toList) =
      posix.parse "/bar".toList := by decide

/-! ## A file system model: path equality versus path equivalence -/

/-- A file system: the resolution of native pathnames to file system entities
(`Exists`), used to define path equivalence ([fs.class.path]/4: two paths are
equivalent if they resolve to the same file system entity). -/
structure FileSystem where
  /-- The canonical native pathname of the file system entity a pathname
  resolves to, if any. -/
  resolve : List Char → Option (List Char)
  deriving Inhabited

/-- `equivalent(p, q)` ([fs.class.path]/4): the two paths resolve to the same
file system entity. -/
def equivalent (os : PathOS) (fs : FileSystem) (p q : GenPath) : Bool :=
  (fs.resolve (os.N p)).isSome && fs.resolve (os.N p) = fs.resolve (os.N q)

/-- A list of non-empty elements does not end with the empty element. -/
theorem getLast?_ne_nil_of_nonempty {l : List (List Char)} (h : ∀ n ∈ l, n ≠ []) :
    l.getLast? ≠ some ([] : List Char) := by
  intro hl
  obtain ⟨_, hn⟩ := List.getLast?_eq_some_iff.mp hl
  exact h _ (List.mem_of_getLast? hl) rfl

/-- Equal relative paths have equal filenames and trailing separators (a
filename is never empty). -/
theorem names_trailing_of_relElems_eq (os : PathOS) {p q : GenPath} (hp : p.Wf os) (hq : q.Wf os)
    (h : p.relElems = q.relElems) : p.names = q.names ∧ p.trailing = q.trailing := by
  have hne : ∀ g : GenPath, g.Wf os → ∀ n ∈ g.names, n ≠ [] := fun g hw n hn => (hw.1 n hn).1
  rw [relElems, relElems] at h
  cases ht : p.trailing with
  | true =>
    simp only [ht, if_true] at h
    cases ht' : q.trailing with
    | true =>
      simp only [ht', if_true] at h
      refine ⟨(List.append_inj' h rfl).left, ht' ▸ rfl⟩
    | false =>
      simp only [ht', Bool.false_eq_true, ite_false] at h
      have hl : q.names.getLast? = some ([] : List Char) := by
        have hl := List.getLast?_concat (l := p.names) (a := ([] : List Char))
        rw [h, List.append_nil] at hl
        exact hl
      exact absurd hl (getLast?_ne_nil_of_nonempty (hne q hq))
  | false =>
    simp only [ht, Bool.false_eq_true, ite_false] at h
    cases ht' : q.trailing with
    | true =>
      simp only [ht', if_true] at h
      have hl : p.names.getLast? = some ([] : List Char) := by
        have hl := List.getLast?_concat (l := q.names) (a := ([] : List Char))
        rw [← h, List.append_nil] at hl
        exact hl
      exact absurd hl (getLast?_ne_nil_of_nonempty (hne p hp))
    | false =>
      simp only [ht', Bool.false_eq_true, ite_false] at h
      simp only [List.append_nil] at h
      exact ⟨h, ht ▸ rfl⟩

/-- The generic pathname depends only on the four fields of a path. -/
theorem text_eq_of_fields {p q : GenPath} (h : p.rootName = q.rootName ∧ p.rootDir = q.rootDir ∧
    p.names = q.names ∧ p.trailing = q.trailing) : p.text = q.text := by
  cases p with | mk rn rd ns tr => cases q with | mk rn' rd' ns' tr' =>
    simp only at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

/-- The native pathname of a path is determined by its generic pathname
(`N` is a function of `text`). -/
theorem N_text_eq (os : PathOS) (htext : ∀ g₁ g₂ : GenPath, g₁.text = g₂.text → os.N g₁ = os.N g₂)
    {p q : GenPath} (h : p.text = q.text) : os.N p = os.N q := htext p q h

/-- On POSIX the native pathname is the generic pathname. -/
theorem posix_N_text (g₁ g₂ : GenPath) (h : g₁.text = g₂.text) : posix.N g₁ = posix.N g₂ := by
  show g₁.text = g₂.text
  exact h

/-- On Windows the native pathname is the generic pathname with the preferred
separator substituted, so equal generic pathnames give equal native pathnames. -/
theorem windows_N_text (g₁ g₂ : GenPath) (h : g₁.text = g₂.text) : windows.N g₁ = windows.N g₂ := by
  show (g₁.text).map _ = (g₂.text).map _
  rw [h]

/-- The root-name is the prefix of the generic pathname. -/
theorem text_take_rootName (g : GenPath) : g.text.take g.rootName.length = g.rootName := by
  show (((g.rootName ++ (if g.rootDir then ['/'] else []) ++ joinSep g.names) ++
      (if g.trailing then ['/'] else []) : List Char)).take g.rootName.length = _
  rw [List.append_assoc, List.append_assoc, List.take_left]

/-- When the native pathname determines the root-name of well-formed paths,
equal paths have equal native pathnames. -/
theorem N_eq_of_pathEq (os : PathOS)
    (hroot : ∀ g₁ g₂ : GenPath, g₁.Wf os → g₂.Wf os →
      os.N g₁.rootNamePath = os.N g₂.rootNamePath → g₁.rootName = g₂.rootName)
    {p q : GenPath} (hp : p.Wf os) (hq : q.Wf os) (h : PathOS.pathEq os p q = true) (htext : ∀ g₁ g₂ : GenPath,
    g₁.text = g₂.text → os.N g₁ = os.N g₂) : os.N p = os.N q := by
  obtain ⟨h1, h2, h3⟩ := (PathOS.compareG_eq_iff os p q).mp (by simpa [PathOS.pathEq, PathOS.pathCmp] using h)
  obtain ⟨h4, h5⟩ := names_trailing_of_relElems_eq os hp hq h3
  exact N_text_eq os htext (text_eq_of_fields ⟨hroot p q hp hq h1, h2, h4, h5⟩)

/-- The generic pathname of the root-name path is the root-name. -/
theorem rootNamePath_text (p : GenPath) : p.rootNamePath.text = p.rootName := by
  simp only [rootNamePath]
  cases h : p.rootName with
  | nil => simp [text]; decide
  | cons a l => simp [h, text, joinSep]

/-- On POSIX the native pathname of the root-name path is the root-name. -/
theorem posix_N_rootNamePath (g : GenPath) : posix.N g.rootNamePath = g.rootName := rootNamePath_text g

/-- [fs.path.nonmember]/4: path equality implies path equivalence, since
equal paths have the same native pathname. -/
theorem pathEq_implies_equivalent (os : PathOS)
    (hroot : ∀ g₁ g₂ : GenPath, g₁.Wf os → g₂.Wf os →
      os.N g₁.rootNamePath = os.N g₂.rootNamePath → g₁.rootName = g₂.rootName)
    (htext : ∀ g₁ g₂ : GenPath, g₁.text = g₂.text → os.N g₁ = os.N g₂)
    (fs : FileSystem) {p q : GenPath} (hp : p.Wf os) (hq : q.Wf os) (h : PathOS.pathEq os p q = true)
    (hr : (fs.resolve (os.N p)).isSome = true) : equivalent os fs p q = true := by
  simp only [equivalent, hr, Bool.and_true]
  exact decide_eq_true_iff.mpr (congrArg fs.resolve (N_eq_of_pathEq os hroot hp hq h htext))

/-- [fs.path.nonmember]/4 on POSIX: equal paths are equivalent. -/
theorem posix_pathEq_implies_equivalent (fs : FileSystem) {p q : GenPath} (hp : p.Wf posix) (hq : q.Wf posix)
    (h : PathOS.pathEq posix p q = true) (hr : (fs.resolve (posix.N p)).isSome = true) :
    equivalent posix fs p q = true :=
  pathEq_implies_equivalent posix
    (fun g₁ g₂ _ _ h' => by rw [posix_N_rootNamePath, posix_N_rootNamePath] at h'; exact h')
    posix_N_text fs hp hq h hr

/-- Path equivalence does not imply path equality ([fs.path.nonmember]/4): two
different pathnames can resolve to the same entity (for example through a
symbolic link or a hard link). -/
theorem equivalent_not_implies_pathEq :
    ∃ fs, equivalent posix fs (posix.parse "foo".toList) (posix.parse "bar".toList) = true ∧
      PathOS.pathEq posix (posix.parse "foo".toList) (posix.parse "bar".toList) = false := by
  refine ⟨{ resolve := fun s => if s = "foo".toList ∨ s = "bar".toList then some "file".toList else none }, ?_, ?_⟩ <;>
    decide

/-- [fs.path.nonmember]/4: `path("foo") == "bar"` is never `true`. -/
theorem path_foo_ne_bar : PathOS.pathEq posix (posix.parse "foo".toList) (posix.parse "bar".toList) = false := by
  decide

/-- `equivalent("foo", "bar")` is `true` when both paths resolve to the same
file ([fs.path.nonmember]/4). -/
theorem equivalent_foo_bar :
    equivalent posix { resolve := fun s => if s = "foo".toList ∨ s = "bar".toList then some "file".toList else none }
      (posix.parse "foo".toList) (posix.parse "bar".toList) = true := by decide

/-! ## Generation: lexical operations do not resolve symlinks, [fs.path.gen]/6, /9 -/

/-- The operational function `relative(p, base)` of [fs.op.relative] resolves
symlinks: in the model it is `lexically_relative` applied to the canonical
pathnames that the file system records for the entities the paths resolve to. -/
def relativeOperational (os : PathOS) (fs : FileSystem) (p base : GenPath) : GenPath :=
  match fs.resolve (os.N p), fs.resolve (os.N base) with
  | some cp, some cb => PathOS.lexicallyRelative os (os.parse cp) (os.parse cb)
  | _, _ => PathOS.default

/-- Two file systems can give different operational results for the same pair
of paths (when the paths are symbolic links to different entities), while
`lexically_relative` gives one result for all file systems: the lexical
operation does not resolve symlinks ([fs.path.gen]/6, /9). -/
theorem lexicallyRelative_not_operational :
    relativeOperational posix { resolve := fun s => if s = "a".toList then some "x/y".toList else none }
        (posix.parse "a".toList) (posix.parse "b".toList) = PathOS.default ∧
      relativeOperational posix
        { resolve := fun s => some (if s = "a".toList then "x/y".toList else "x/z".toList) }
        (posix.parse "a".toList) (posix.parse "b".toList) ≠ PathOS.default ∧
      PathOS.lexicallyRelative posix (posix.parse "a".toList) (posix.parse "b".toList) =
        PathOS.lexicallyRelative posix (posix.parse "a".toList) (posix.parse "b".toList) := by
  refine ⟨?_, ?_, rfl⟩
  · decide
  · decide

/-! ## The generation examples on Windows, [fs.path.gen]/2, /5 -/

/-- [fs.path.gen]/2: `path("foo/./bar/..").lexically_normal() == "foo/"` on
Windows (the preferred separators of the result do not affect equality). -/
theorem windows_lexicallyNormal_example1 :
    PathOS.pathEq windows ((windows.parse "foo/./bar/..".toList).lexicallyNormal) (windows.parse "foo/".toList) = true := by
  decide

/-- [fs.path.gen]/2: `path("foo/.///bar/../").lexically_normal() == "foo/"` on
Windows. -/
theorem windows_lexicallyNormal_example2 :
    PathOS.pathEq windows ((windows.parse "foo/.///bar/../".toList).lexicallyNormal) (windows.parse "foo/".toList) = true := by
  decide

/-- The normal form itself has `/` as directory-separator: the generic format
pathname is the same on every operating system. -/
theorem lexicallyNormal_text_windows_example1 :
    (windows.parse "foo/./bar/..".toList).lexicallyNormal.text = "foo/".toList := by decide

/-- [fs.path.gen]/5 on Windows: `path("/a/d").lexically_relative("/a/b/c") ==
"../../d"`. -/
theorem windows_lexicallyRelative_example1 :
    PathOS.pathEq windows (PathOS.lexicallyRelative windows (windows.parse "/a/d".toList) (windows.parse "/a/b/c".toList))
      (windows.parse "../../d".toList) = true := by decide

/-- [fs.path.gen]/5 on Windows: `path("a/b/c").lexically_relative("a") == "b/c"`. -/
theorem windows_lexicallyRelative_example2 :
    PathOS.pathEq windows (PathOS.lexicallyRelative windows (windows.parse "a/b/c".toList) (windows.parse "a".toList))
      (windows.parse "b/c".toList) = true := by decide

/-- [fs.path.gen]/5 on Windows: `path("a/b").lexically_relative("c/d") ==
"../../a/b"`. -/
theorem windows_lexicallyRelative_example3 :
    PathOS.pathEq windows (PathOS.lexicallyRelative windows (windows.parse "a/b".toList) (windows.parse "c/d".toList))
      (windows.parse "../../a/b".toList) = true := by decide

/-- [fs.path.gen]/5 on Windows: `path("a/b/c").lexically_relative("a/b/c") ==
"."`. -/
theorem windows_lexicallyRelative_example4 :
    PathOS.pathEq windows (PathOS.lexicallyRelative windows (windows.parse "a/b/c".toList) (windows.parse "a/b/c".toList))
      (windows.parse ".".toList) = true := by decide

/-! ## Invalidation of iterators, [fs.path.itr]/3 -/

/-- The non-const member functions of `path` ([fs.path.modifiers], [fs.path.append],
[fs.path.concat], [fs.path.assign]/2-3). -/
inductive NonConstMember where
  /-- `clear()` -/
  | clear
  /-- `make_preferred()` -/
  | makePreferred
  /-- `remove_filename()` -/
  | removeFilename
  /-- `replace_filename()` -/
  | replaceFilename
  /-- `remove_extension()` -/
  | removeExtension
  /-- `replace_extension()` -/
  | replaceExtension
  /-- `operator/=` -/
  | append
  /-- `operator+=` (`concat`) -/
  | concat
  /-- copy or move assignment -/
  | assign
  /-- `swap()` -/
  | swap
  deriving Repr, DecidableEq, Inhabited

/-- A path object together with the revision counter that records how many
non-const member functions have been called on it. -/
structure TrackedPath (os : PathOS) where
  /-- The current value. -/
  value : GenPath
  /-- The revision: incremented by every non-const member call. -/
  revision : Nat
  deriving Repr

/-- An iterator refers to the elements of a path at the revision at which it
was obtained ([fs.path.itr]/3). -/
structure TrackedIterator (os : PathOS) (p : TrackedPath os) where
  /-- The position in the element list. -/
  idx : Nat
  hidx : idx ≤ p.value.elems.length
  /-- The revision of the path the iterator refers to. -/
  revision : Nat
  deriving Repr

/-- An iterator is valid for a path object while the object's revision is the
revision the iterator was created at: calling any non-const member function
invalidates it ([fs.path.itr]/3). -/
def TrackedIterator.Valid (os : PathOS) (p : TrackedPath os) (it : TrackedIterator os p) : Prop :=
  it.revision = p.revision

/-- `begin()`: an iterator at the current revision. -/
def TrackedIterator.begin' (os : PathOS) (p : TrackedPath os) : TrackedIterator os p :=
  ⟨0, Nat.zero_le _, p.revision⟩

/-- Calling a non-const member function replaces the value (by the member's
effect `f`) and increments the revision. -/
def TrackedPath.callNonConst (os : PathOS) (m : NonConstMember) (f : GenPath → GenPath)
    (p : TrackedPath os) : TrackedPath os := { p with value := f p.value, revision := p.revision + 1 }

/-- [fs.path.itr]/3: after a call of any non-const member function, every
iterator referring to the object before the call (at most its current
revision) is invalid: its revision is not the object's revision any more. -/
theorem TrackedPath.callNonConst_invalidates (os : PathOS) (m : NonConstMember) (f : GenPath → GenPath)
    (p : TrackedPath os) (it : TrackedIterator os (p.callNonConst os m f))
    (h : it.revision ≤ p.revision) : ¬it.Valid os (p.callNonConst os m f) := by
  intro h'
  simp only [TrackedIterator.Valid, TrackedPath.callNonConst] at h'
  omega

/-- Every non-const member invalidates: the revision is incremented by exactly
one; const observers (`begin()`, `end()`, `native()`, ...) leave it unchanged. -/
theorem TrackedPath.callNonConst_revision (os : PathOS) (m : NonConstMember) (f : GenPath → GenPath)
    (p : TrackedPath os) : (p.callNonConst os m f).revision = p.revision + 1 := rfl

/-- Iterators obtained after the call are valid again: `begin()` yields a
valid iterator for the current object. -/
theorem TrackedIterator.begin'_valid (os : PathOS) (p : TrackedPath os) :
    (TrackedIterator.begin' os p).Valid os p := rfl

/-- The end iterator is valid too; it refers to the current object. -/
theorem TrackedIterator.end'_valid (os : PathOS) (p : TrackedPath os) :
    (⟨p.value.elems.length, Nat.le_refl _, p.revision⟩ : TrackedIterator os p).Valid os p := rfl

end CppStd.Iostreams.Part09
