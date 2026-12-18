import CppStd.Iostreams.Part10.DirectoryIterator

/-!
# Lemmas about path resolution used by the directory-iterator notes

These are facts about the local file-system model of `FileSystem.lean`
([fs.class.path] "resolves to", as if by POSIX `stat`), collected here because
several notes of [fs.class.directory.iterator.general] and
[fs.class.rec.dir.itr.general] are stated as checks over concrete file
systems.
-/

namespace CppStd.Iostreams.Part10

/-- With no components left, resolution succeeds as soon as there is fuel. -/
theorem FileSystem.resolveAux_nil (fs : FileSystem) (fuel : Nat) (acc : Path) (h : fuel ≥ 1) :
    FileSystem.resolveAux fs fuel acc [] = some acc := by
  cases fuel with
  | zero => omega
  | succ n => rw [FileSystem.resolveAux]

/-- The root directory resolves to itself whenever the implementation follows
at least one symbolic link (`maxSymbolicLinks ≥ 1`). -/
theorem FileSystem.resolve_root (fs : FileSystem) (i : Impl) (h : i.maxSymbolicLinks ≥ 1) :
    FileSystem.resolve fs i ⟨true, []⟩ = some ⟨true, []⟩ := by
  show FileSystem.resolveAux fs ([].length + i.maxSymbolicLinks) ⟨true, []⟩ [] = _
  rw [List.length_nil, Nat.zero_add]
  exact FileSystem.resolveAux_nil fs _ _ h

/-- A one-component path whose element is an existing non-link node resolves
to itself (given at least one unit of fuel). -/
theorem FileSystem.resolveAux_single (fs : FileSystem) (abs : Bool) (c : String) (fuel : Nat)
    (n : FileNode) (h : fs.lookup ⟨abs, [c]⟩ = some n) (ht : n.target = none) (hf : fuel ≥ 2) :
    FileSystem.resolveAux fs fuel ⟨abs, []⟩ [c] = some ⟨abs, [c]⟩ := by
  cases fuel with
  | zero => omega
  | succ f =>
    cases f with
    | zero => omega
    | succ f' =>
      rw [FileSystem.resolveAux]
      simp only [Path.append, Bool.false_eq_true, ite_false, List.nil_append]
      cases n with
      | mk k sz hl wt ps t =>
        have ht' : t = none := ht
        rw [ht'] at h
        rw [h]
        exact FileSystem.resolveAux_nil fs _ _ (by omega)

/-- A one-component path resolves to itself when its element is an existing
directory. -/
theorem FileSystem.resolve_single (fs : FileSystem) (i : Impl) (abs : Bool) (c : String)
    (h : fs.lookup ⟨abs, [c]⟩ = some ({ kind := .directory } : FileNode)) (hf : i.maxSymbolicLinks ≥ 1) :
    FileSystem.resolve fs i ⟨abs, [c]⟩ = some ⟨abs, [c]⟩ := by
  show FileSystem.resolveAux fs ([c].length + i.maxSymbolicLinks) ⟨abs, []⟩ [c] = _
  rw [List.length_cons, List.length_nil, Nat.zero_add]
  exact FileSystem.resolveAux_single fs abs c _ _ h rfl (by omega)

/-- The children of the root: `childPath "/" n` is `/n`. -/
theorem childPath_root (n : String) : childPath (⟨true, []⟩ : Path) n = ⟨true, [n]⟩ := rfl

/-- A file system whose only nodes are the root directory and the files named
`ns` directly below it, in that order. -/
def FileSystem.rootNode : Path × FileNode := (⟨true, []⟩, { kind := .directory })

/-- See `FileSystem.rootWithChildren`. -/
def FileSystem.rootWithChildren (ns : List String) : FileSystem where
  nodes := FileSystem.rootNode :: ns.map (fun n => (childPath ⟨true, []⟩ n, {}))
  denied := []

/-- The lookup of the root in `rootWithChildren ns`. -/
theorem FileSystem.rootWithChildren_lookup (ns : List String) :
    (FileSystem.rootWithChildren ns).lookup ⟨true, []⟩ = some { kind := .directory } := rfl

/-- The root of `rootWithChildren ns` resolves to itself. -/
theorem FileSystem.rootWithChildren_resolve (ns : List String) (i : Impl) (h : i.maxSymbolicLinks ≥ 1) :
    FileSystem.resolve (FileSystem.rootWithChildren ns) i ⟨true, []⟩ = some ⟨true, []⟩ :=
  FileSystem.resolve_root _ _ h

/-- `filterMap` respects pointwise equality of the functions. -/
theorem List.filterMap_congr' {α β : Type} (f g : α → Option β) : ∀ (l : List α),
    (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a List.mem_cons_self, List.filterMap_cons,
      List.filterMap_congr' f g l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- `filterMap` over a mapped list, with the function composed eagerly. -/
theorem List.filterMap_map' {α β γ : Type} (f : α → β) (g : β → Option γ) : ∀ (l : List α),
    (l.map f).filterMap g = l.filterMap (fun a => g (f a))
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, List.filterMap_map' f g l]

/-- The root node is not a child of the root. -/
theorem FileSystem.filterMap_rootNode :
    (match FileSystem.rootNode with
      | (r, _snd) => if (r.hasFilename && decide (r.parentPath = (⟨true, []⟩ : Path))) = true
        then some r.filename else none) = none := by decide

/-- The file `n` directly below the root is reported by `readdir` for the
root, provided `n` is a filename. -/
theorem FileSystem.readdir_child (n : String) (hnn : n ≠ "") :
    (match (childPath (⟨true, []⟩ : Path) n, ({} : FileNode)) with
      | (r, _snd) => if (r.hasFilename && decide (r.parentPath = (⟨true, []⟩ : Path))) = true
        then some r.filename else none) = some n := by
  have hne : (n != "") = true := by
    simp only [bne_iff_ne]
    exact hnn
  rw [childPath_root n]
  show (if ((⟨true, [n]⟩ : Path).hasFilename &&
      decide ((⟨true, [n]⟩ : Path).parentPath = (⟨true, []⟩ : Path))) = true then
      some (⟨true, [n]⟩ : Path).filename else none) = some n
  rw [Path.hasFilename, Path.filename, show ([n].getLastD "") = n from rfl, hne, Bool.true_and,
    show decide ((⟨true, [n]⟩ : Path).parentPath = (⟨true, []⟩ : Path)) = true from rfl,
    ]
  rfl

/-- The `readdir` selection over the nodes of `rootWithChildren ns` yields
exactly `ns`, in order. -/
theorem FileSystem.filterMap_rootChildren (ns : List String) (h : ∀ n ∈ ns, n ≠ "") :
    List.filterMap (fun (x : Path × FileNode) =>
        match x with
        | (r, _snd) =>
          if (r.hasFilename && decide (r.parentPath = (⟨true, []⟩ : Path))) = true then
            some r.filename else none)
      (FileSystem.rootNode :: ns.map (fun n => (childPath ⟨true, []⟩ n, {}))) = ns := by
  rw [List.filterMap_cons, FileSystem.filterMap_rootNode, List.filterMap_map',
    List.filterMap_congr' _ (fun m => some m) ns (fun m hm => FileSystem.readdir_child m (h m hm)),
    List.filterMap_some]

/-- The names POSIX `readdir` reports for the root directory of
`rootWithChildren ns`: the current and parent directory, then those files in
that order. -/
theorem FileSystem.readdir_rootWithChildren (ns : List String) (h : ∀ n ∈ ns, n ≠ "") :
    (FileSystem.rootWithChildren ns).readdir ⟨true, []⟩ = "." :: ".." :: ns := by
  show "." :: ".." ::
    List.filterMap (fun (x : Path × FileNode) =>
        match x with
        | (r, _snd) =>
          if (r.hasFilename && decide (r.parentPath = (⟨true, []⟩ : Path))) = true then
            some r.filename else none)
      (FileSystem.rootNode :: ns.map (fun n => (childPath ⟨true, []⟩ n, {}))) = _
  rw [FileSystem.filterMap_rootChildren ns h]

end CppStd.Iostreams.Part10
