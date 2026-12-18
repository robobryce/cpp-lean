import CppStd.Iostreams.Part10.ResolveLemmas

/-!
# [fs.class.directory.iterator.general]/8, /10, /11 and [fs.dir.itr.nonmembers]/1

The notes and the unspecified order of the directory iterator, and the
range-access loop enabled by `begin`/`end`, as facts about the model.
-/

namespace CppStd.Iostreams.Part10

/-! ## Range access ([fs.dir.itr.nonmembers]/1) -/

/-- The entries visited from the iterator state with pending names `names`
and current entry `e`: `*it` for `e`, then the loop on `++it`; with no names
left the increment gives the end iterator and the loop ends. -/
def DirectoryIterator.rangeFrom (k : Ctx) (p : Option Path) :
    List String → Option DirectoryEntry → List DirectoryEntry
  | [], none => []
  | [], some e => [e]
  | _ :: _, none => []
  | n :: rest, some e =>
    match p with
    | none => [e]
    | some q => e :: rangeFrom k p rest (some (DirectoryEntry.cached k (childPath q n)))

/-- The entries visited by `for (auto& x : range)`: `*it` for `it = begin(range)`,
then `++it`, until `it == end(range)` ([stmt.ranged], whose expansion uses
exactly `begin`, `end`, `!=`, `++` and `*`). -/
def DirectoryIterator.rangeFor (d : DirectoryIterator) : List DirectoryEntry :=
  rangeFrom d.ctx d.dir d.remaining d.entry

/-- Unfold `rangeFor` to the entries visited from the iterator's state. -/
theorem DirectoryIterator.rangeFor_eq (d : DirectoryIterator) :
    rangeFor d = rangeFrom d.ctx d.dir d.remaining d.entry := rfl

/-- The loop steps with the iterator's increment: `*it`, then the loop on `++it`. -/
theorem DirectoryIterator.rangeFor_step (d : DirectoryIterator) :
    rangeFor d = match d.deref with
      | none => []
      | some e => e :: rangeFor (increment d) := by
  obtain ⟨k, dir, entry, rem, opts⟩ := d
  have hd : (⟨k, dir, entry, rem, opts⟩ : DirectoryIterator).deref = entry := rfl
  rw [hd]
  cases entry with
  | none => cases rem <;> rfl
  | some e =>
    cases rem with
    | nil =>
      have hinc : (⟨k, dir, some e, [], opts⟩ : DirectoryIterator).increment = endOf k :=
        incrementEc_past_last _ rfl
      rw [hinc]
      rfl
    | cons n rest =>
      cases dir with
      | none =>
        have hinc : (⟨k, none, some e, n :: rest, opts⟩ : DirectoryIterator).increment = endOf k := by
          simp only [DirectoryIterator.increment, DirectoryIterator.incrementEc]
        rw [hinc]
        rfl
      | some p =>
        have hinc : (⟨k, some p, some e, n :: rest, opts⟩ : DirectoryIterator).increment =
            ⟨k, some p, some (DirectoryEntry.cached k (childPath p n)), rest, opts⟩ := by
          simp only [DirectoryIterator.increment, DirectoryIterator.incrementEc]
        rw [hinc]
        rfl

/-- `begin(iter)` starts the loop at `iter` ([fs.dir.itr.nonmembers]/2). -/
theorem DirectoryIterator.rangeFor_begin (iter : DirectoryIterator) :
    rangeFor (begin iter) = rangeFor iter := rfl

/-- `end(iter)` ends the loop: nothing is visited from the end iterator
([fs.dir.itr.nonmembers]/3, [fs.class.directory.iterator.general]/4). -/
theorem DirectoryIterator.rangeFor_rangeEnd (iter : DirectoryIterator) (k : Ctx) :
    rangeFor (rangeEnd iter k) = [] := by
  simp only [DirectoryIterator.rangeEnd, DirectoryIterator.endOf, DirectoryIterator.rangeFor,
    DirectoryIterator.rangeFrom]

/-- The loop visits exactly the file names the iterator has to yield, in
order: the current entry's, then those of the pending entries. -/
theorem DirectoryIterator.rangeFor_yields (d : DirectoryIterator) (hc : d.Consistent) :
    (rangeFor d).map (fun e => e.pathObject.filename) = d.yields := by
  induction hn : d.remaining.length generalizing d with
  | zero =>
    rw [DirectoryIterator.rangeFor_eq]
    cases hr : d.remaining with
    | nil =>
      cases he : d.entry with
      | none => rw [DirectoryIterator.rangeFrom, DirectoryIterator.yields, he, hr]; rfl
      | some e => rw [DirectoryIterator.rangeFrom, DirectoryIterator.yields, he, hr]; rfl
    | cons m rest => rw [hr] at hn; exact absurd hn (by simp)
  | succ n ih =>
    cases hr : d.remaining with
    | nil => rw [hr] at hn; exact absurd hn (by simp)
    | cons m rest =>
      cases he : d.entry with
      | none =>
        have hpend := hc.endNoPending (by show d.atEnd = true; rw [DirectoryIterator.atEnd, he]; rfl)
        rw [hr] at hpend
        exact absurd hpend (List.cons_ne_nil m rest)
      | some e =>
        rw [DirectoryIterator.rangeFor_step, DirectoryIterator.deref, he, List.map_cons]
        have hnext := DirectoryIterator.incrementEc_next d m rest hr hc
        obtain ⟨p, hp, hd1, hd2, _⟩ := hnext
        have hy : (increment d).yields = m :: rest := by
          show ((match (increment d).deref with
            | none => []
            | some e => [e.pathObject.filename]) ++ (increment d).remaining) = _
          simp only [DirectoryIterator.increment, hd1, hd2, DirectoryEntry.cached_path, childPath_filename]
          rfl
        have hgoals : d.yields = e.pathObject.filename :: m :: rest := by
          show ((match d.entry with
            | none => []
            | some e => [e.pathObject.filename]) ++ d.remaining) = _
          rw [he, hr]
          rfl
        rw [hgoals, ← hy]
        have hn' : rest.length = n := by
          rw [hr] at hn
          simp only [List.length_cons] at hn
          omega
        have hlen : (increment d).remaining.length = n := by
          simp only [DirectoryIterator.increment, hd2]; exact hn'
        congr 1
        exact ih (increment d) (DirectoryIterator.incrementEc_consistent d hc) hlen

/-! ## [fs.class.directory.iterator.general]/8: the order of entries is unspecified -/

/-- A listing of ordinary file names yields exactly those names. -/
theorem DirectoryIterator.yieldedNames_of_forall (names : List String)
    (h : ∀ n ∈ names, n ≠ "" ∧ n ≠ "." ∧ n ≠ "..") : yieldedNames names = names := by
  unfold yieldedNames
  rw [List.filter_eq_self.mpr]
  intro n hn
  have h1 := (h n hn).2.1
  have h2 := (h n hn).2.2
  simp [bne_iff_ne, h1, h2]

/-- The current and parent directory are never yielded. -/
theorem DirectoryIterator.yieldedNames_dots (ns : List String) :
    yieldedNames ("." :: ".." :: ns) = yieldedNames ns := by
  unfold yieldedNames
  rfl

/-- The `error_code` listing of the root of `rootWithChildren ns`. -/
theorem FileSystem.readdir_rootWithChildren_ec (i : Impl) (hSym : i.maxSymbolicLinks ≥ 1)
    (ns : List String) (h : ∀ n ∈ ns, n ≠ "") :
    (⟨i, FileSystem.rootWithChildren ns⟩ : Ctx).readdir ⟨true, []⟩ =
      Except.ok ("." :: ".." :: ns) := by
  simp only [Ctx.readdir, FileSystem.nodeOf,
    show (FileSystem.rootWithChildren ns).isDenied ⟨true, []⟩ = false from rfl,
    FileSystem.rootWithChildren_resolve ns i hSym, FileSystem.rootWithChildren_lookup ns]
  show (if i.directoryLike ({ kind := .directory } : FileNode).kind = true then
      Except.ok (FileSystem.readdir (FileSystem.rootWithChildren ns) ⟨true, []⟩)
    else Except.error i.notDirectory) = _
  rw [i.directoryLike_directory]
  show Except.ok (FileSystem.readdir (FileSystem.rootWithChildren ns) ⟨true, []⟩) = _
  rw [FileSystem.readdir_rootWithChildren ns h]

/-- An iterator constructed for the root of `rootWithChildren ns` has `ns` to
yield, in that order: the order is the order of the implementation's
directory listing (`Ctx.readdir`). -/
theorem DirectoryIterator.constructEc_yields_root (i : Impl) (hSym : i.maxSymbolicLinks ≥ 1)
    (ns : List String) (h : ∀ n ∈ ns, n ≠ "" ∧ n ≠ "." ∧ n ≠ "..") :
    (DirectoryIterator.constructEc ⟨i, FileSystem.rootWithChildren ns⟩ ⟨true, []⟩
      DirectoryOptions.none).1.yields = ns := by
  have h' : ∀ n ∈ ns, n ≠ "" := fun n hn => (h n hn).1
  simp only [DirectoryIterator.constructEc, FileSystem.readdir_rootWithChildren_ec i hSym ns h',
    DirectoryIterator.yieldedNames_dots, DirectoryIterator.yieldedNames_of_forall ns h]
  simp only [DirectoryIterator.ofNames]
  cases ns with
  | nil => rfl
  | cons m rest => rfl

/-- [fs.class.directory.iterator.general]/8: the order of the entries obtained by
dereferencing successive increments is unspecified. Any ordering of a set of
file names is the order of some directory listing: for every permutation
`perm` of `ns` there is a file system with the same nodes (hence the same
files) whose iteration yields `perm`, and the entries are visited in exactly
that order. -/
theorem DirectoryIterator.order_unspecified (i : Impl) (hSym : i.maxSymbolicLinks ≥ 1)
    (ns perm : List String) (hperm : List.Perm ns perm)
    (h : ∀ n ∈ ns, n ≠ "" ∧ n ≠ "." ∧ n ≠ "..") :
    ∃ fs : FileSystem, List.Perm fs.nodes (FileSystem.rootWithChildren ns).nodes ∧
      ((DirectoryIterator.constructEc ⟨i, fs⟩ ⟨true, []⟩ DirectoryOptions.none).1.rangeFor).map
        (fun e => e.pathObject.filename) = perm := by
  have hmem : ∀ n ∈ perm, n ≠ "" ∧ n ≠ "." ∧ n ≠ ".." := by
    intro n hn
    exact h n ((List.Perm.mem_iff hperm).mpr hn)
  refine ⟨FileSystem.rootWithChildren perm, ?_, ?_⟩
  · show List.Perm (FileSystem.rootNode :: List.map (fun n => (childPath ⟨true, []⟩ n, {})) perm) _
    exact List.Perm.cons _ (List.Perm.map _ hperm.symm)
  rw [DirectoryIterator.rangeFor_yields _ (DirectoryIterator.constructEc_consistent _ _ _)]
  exact DirectoryIterator.constructEc_yields_root i hSym perm hmem

/-- The simplest instance: a two-entry directory can be listed in either
order, by two file systems with the same nodes. -/
theorem DirectoryIterator.order_two_ways (i : Impl) (hSym : i.maxSymbolicLinks ≥ 1) :
    ∃ fs₁ fs₂ : FileSystem, List.Perm fs₁.nodes fs₂.nodes ∧
      ((DirectoryIterator.constructEc ⟨i, fs₁⟩ ⟨true, []⟩ DirectoryOptions.none).1.rangeFor).map
          (fun e => e.pathObject.filename) = ["b", "c"] ∧
      ((DirectoryIterator.constructEc ⟨i, fs₂⟩ ⟨true, []⟩ DirectoryOptions.none).1.rangeFor).map
          (fun e => e.pathObject.filename) = ["c", "b"] := by
  have hbc : ∀ n ∈ ["b", "c"], n ≠ "" ∧ n ≠ "." ∧ n ≠ ".." := by
    intro n hn
    have hn' : n = "b" ∨ n = "c" := by
      rcases List.mem_cons.1 hn with rfl | h
      · exact Or.inl rfl
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr rfl
        · exact absurd h (by simp)
    rcases hn' with rfl | rfl <;> exact ⟨by simp, by simp⟩
  have hcb : ∀ n ∈ ["c", "b"], n ≠ "" ∧ n ≠ "." ∧ n ≠ ".." := by
    intro n hn
    have hn' : n = "c" ∨ n = "b" := by
      rcases List.mem_cons.1 hn with rfl | h
      · exact Or.inl rfl
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr rfl
        · exact absurd h (by simp)
    rcases hn' with rfl | rfl <;> exact ⟨by simp, by simp⟩
  have hperm : List.Perm (FileSystem.rootWithChildren ["b", "c"]).nodes
      (FileSystem.rootWithChildren ["c", "b"]).nodes := by
    show List.Perm (FileSystem.rootNode :: List.map (fun n => (childPath ⟨true, []⟩ n, {})) ["b", "c"]) _
    exact List.Perm.cons _ (List.Perm.map _ (List.Perm.swap' "c" "b" (List.Perm.refl _)))
  refine ⟨FileSystem.rootWithChildren ["b", "c"], FileSystem.rootWithChildren ["c", "b"], hperm, ?_, ?_⟩ <;>
  rw [DirectoryIterator.rangeFor_yields _ (DirectoryIterator.constructEc_consistent _ _ _)] <;>
  exact DirectoryIterator.constructEc_yields_root i hSym _ (by assumption)

/-! ## [fs.class.directory.iterator.general]/10: a yielded path might not exist -/

/-- A directory `/d` containing only a symbolic link `x` to a path that does
not exist ([fs.class.directory.iterator.general]/10, first note). -/
def FileSystem.danglingFs : FileSystem where
  nodes := [("/d", { kind := .directory }), ("/d/x", { kind := .symlink, target := some "/nope" })]
  denied := []

/-- The example implementation on `danglingFs`. -/
def danglingCtx : Ctx := ⟨exampleImpl, FileSystem.danglingFs⟩

-- A yielded path might not exist: the iterator over `/d` yields the entry
-- `/d/x`, whose path does not exist (it is a symbolic link to a non-existent
-- file, so `status()` reports `not_found` and `exists()` is `false`).
#guard (DirectoryIterator.constructEc danglingCtx "/d" DirectoryOptions.none).1.deref =
  some (DirectoryEntry.cached danglingCtx "/d/x")
#guard danglingCtx.status (DirectoryEntry.cached danglingCtx "/d/x").pathObject = .ok ⟨.notFound, 0⟩
#guard DirectoryEntry.existsObserver danglingCtx (DirectoryEntry.cached danglingCtx "/d/x") = .ok false

/-! ## [fs.class.directory.iterator.general]/11: files removed or added after construction -/

/-- The names a constructed iterator has to yield are fixed at construction:
they are the names of the directory listing read then. -/
theorem DirectoryIterator.constructEc_yields (k : Ctx) (p : Path) (opts : DirectoryOptions)
    (names : List String) (h : k.readdir p = Except.ok names) :
    (DirectoryIterator.constructEc k p opts).1.yields = yieldedNames names := by
  simp only [DirectoryIterator.constructEc, h]
  cases hl : yieldedNames names with
  | nil => rfl
  | cons m rest =>
    simp only [DirectoryIterator.ofNames, DirectoryIterator.yields]
    rw [DirectoryEntry.cached_path, childPath_filename]
    rfl

/-- Every entry visited by the loop over an iterator constructed before a
file was removed from or added to the directory is one of the names of the
listing read at construction ([fs.class.directory.iterator.general]/11): the
standard leaves it unspecified whether such entries are seen, and this model
never sees them (the directory is read once). -/
theorem DirectoryIterator.snapshot (k : Ctx) (p : Path) (opts : DirectoryOptions)
    (names : List String) (h : k.readdir p = Except.ok names)
    (e : DirectoryEntry) (he : e ∈ (DirectoryIterator.constructEc k p opts).1.rangeFor) :
    e.pathObject.filename ∈ yieldedNames names := by
  have he' : e.pathObject.filename ∈
      ((DirectoryIterator.constructEc k p opts).1.rangeFor).map (fun e => e.pathObject.filename) :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  rw [DirectoryIterator.rangeFor_yields _ (DirectoryIterator.constructEc_consistent k p opts),
    DirectoryIterator.constructEc_yields k p opts names h] at he'
  exact he'

-- Removing `/a/c` from the example file system after construction leaves
-- the names the iterator still yields unchanged (`["b", "c"]`).
#guard ((DirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.rangeFor).map
  (fun e => e.pathObject.filename) = ["b", "c"]
#guard ({ exampleFs with nodes := exampleFs.nodes.filter fun (p, _) => p ≠ "/a/c" }).childNames "/a" = ["b"]

-- Adding `/a/z` to the example file system after construction does not make
-- the iterator yield it: the listing now contains `z`, the iterator does not.
#guard ((DirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.rangeFor).map
    (fun e => e.pathObject.filename) ≠
  ({ exampleFs with nodes := exampleFs.nodes ++ [(("/a/z" : Path), ({} : FileNode))] }).childNames "/a"

#guard ((DirectoryIterator.constructEc ⟨exampleImpl, FileSystem.rootWithChildren ["b", "c"]⟩ ⟨true, []⟩ DirectoryOptions.none).1.rangeFor).map
  (fun e => e.pathObject.filename) = ["b", "c"]
#guard ((DirectoryIterator.constructEc danglingCtx "/d" DirectoryOptions.none).1.rangeFor).map
  (fun e => e.pathObject) = [("/d/x" : Path)]
#guard (DirectoryEntry.statusObserver danglingCtx (DirectoryEntry.cached danglingCtx "/d/x") = .ok ⟨.notFound, 0⟩)

end CppStd.Iostreams.Part10
