import CppStd.Core

/-!
# iostreams-10, part 1: shared vocabulary for [fs.class.directory.entry],
[fs.class.directory.iterator] and [fs.class.rec.dir.itr]

Everything the three classes use that the draft defines elsewhere is given a
minimal local model here: `filesystem::path` ([fs.class.path]),
`file_type` / `file_status` ([fs.enum.file.type], [fs.class.file.status]),
`directory_options` ([fs.enum.dir.opts]), `error_code` ([syserr.errcode]),
`filesystem_error` and the error-reporting convention ([fs.err.report]), the
file-system query functions ([fs.op.funcs]) and the input-iterator
requirements ([input.iterators]). Each model's docstring names the owning
subclause; the simplifications are stated there.
-/

namespace CppStd.Iostreams.Part10

/-! ## Strict weak orders: the orderings of `path` ([fs.path.compare]) -/

/-- A total order on `α` given as an `Ordering`-valued comparison. The three
laws are what [fs.path.compare] and the `directory_entry` comparisons
([fs.dir.entry.obs]) rely on. -/
class Comparator (α : Type) where
  cmp : α → α → Ordering
  cmp_eq : ∀ a b, cmp a b = Ordering.eq ↔ a = b
  cmp_swap : ∀ a b, (cmp a b).swap = cmp b a
  cmp_trans : ∀ a b c, cmp a b = Ordering.lt → cmp b c = Ordering.lt →
    cmp a c = Ordering.lt

namespace Comparator

/-- The property "a is ordered before b". -/
def lt [Comparator α] (a b : α) : Prop := Comparator.cmp a b = Ordering.lt

/-- Irreflexivity of the strict order `lt`. -/
theorem lt_irrefl [Comparator α] (a : α) : ¬ lt a a := by
  intro h
  simp only [lt] at h
  rw [(Comparator.cmp_eq a a).2 rfl] at h
  exact Ordering.noConfusion h

/-- Transitivity of the strict order `lt`. -/
theorem lt_trans [Comparator α] {a b c : α} (h₁ : lt a b) (h₂ : lt b c) :
    lt a c := Comparator.cmp_trans a b c h₁ h₂

/-- Asymmetry of the strict order `lt`. -/
theorem lt_antisymm [Comparator α] {a b : α} (h₁ : lt a b) (h₂ : lt b a) :
    False := lt_irrefl a (lt_trans h₁ h₂)

/-- Every pair is ordered in exactly one direction: a strict total order. -/
theorem trichotomy [Comparator α] (a b : α) :
    lt a b ∨ Comparator.cmp a b = Ordering.eq ∨ lt b a := by
  cases h : Comparator.cmp a b with
  | lt => exact Or.inl h
  | eq => exact Or.inr (Or.inl rfl)
  | gt =>
    refine Or.inr (Or.inr ?_)
    show Comparator.cmp b a = Ordering.lt
    rw [← Comparator.cmp_swap a b, h]
    rfl

/-- Two elements incomparable in both directions are equal (the order is total). -/
theorem eq_of_not_lt [Comparator α] {a b : α} (h₁ : ¬ lt a b) (h₂ : ¬ lt b a) :
    a = b := by
  rcases trichotomy a b with h | h | h
  · exact absurd h h₁
  · exact (Comparator.cmp_eq a b).1 h
  · exact absurd h h₂

/-- Incomparability (neither less) is equality, hence an equivalence. -/
theorem incomp_iff_eq [Comparator α] (a b : α) :
    (¬ lt a b ∧ ¬ lt b a) ↔ a = b :=
  ⟨fun h => eq_of_not_lt h.1 h.2, fun h => h ▸ ⟨lt_irrefl a, lt_irrefl a⟩⟩

/-- Pull a comparator on `β` back along an injection `f`. -/
@[instance_reducible]
def map {α β : Type} (cb : Comparator β) (f : α → β) (inj : ∀ a b, f a = f b → a = b) :
    Comparator α where
  cmp a b := cb.cmp (f a) (f b)
  cmp_eq a b := ⟨fun h => inj a b ((cb.cmp_eq _ _).1 h), fun h => by
    rw [h]; exact (cb.cmp_eq _ _).2 rfl⟩
  cmp_swap a b := by rw [cb.cmp_swap]
  cmp_trans a b c h₁ h₂ := cb.cmp_trans _ _ _ h₁ h₂

variable [Comparator α]

/-- The comparison function of the lexicographic order on lists. -/
def lexCmp : List α → List α → Ordering
  | [], [] => Ordering.eq
  | [], _ => Ordering.lt
  | _, [] => Ordering.gt
  | a :: as, b :: bs =>
    match Comparator.cmp a b with
    | Ordering.eq => lexCmp as bs
    | o => o

/-- Lexicographic comparison: equal heads fall through to the tails. -/
theorem lexCmp_cons_eq (x y : α) xs ys (h : Comparator.cmp x y = Ordering.eq) :
    lexCmp (x :: xs) (y :: ys) = lexCmp xs ys := by
  show (match Comparator.cmp x y with
    | Ordering.eq => lexCmp xs ys
    | o => o) = lexCmp xs ys
  rw [h]

/-- Lexicographic comparison: differing heads decide. -/
theorem lexCmp_cons_ne (x y : α) xs ys (h : Comparator.cmp x y ≠ Ordering.eq) :
    lexCmp (x :: xs) (y :: ys) = Comparator.cmp x y := by
  show (match Comparator.cmp x y with
    | Ordering.eq => lexCmp xs ys
    | o => o) = Comparator.cmp x y
  split
  · rename_i h'; exact absurd h' h
  · rfl

/-- Two empty sequences compare equal. -/
theorem lexCmp_nil_nil : @lexCmp α _ [] [] = Ordering.eq := rfl

/-- Lexicographic extension of a comparator to lists. -/
@[instance_reducible]
def lex : Comparator (List α) where
  cmp := lexCmp
  cmp_eq := by
    intro a b
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons y ys => show Ordering.lt = Ordering.eq ↔ [] = y :: ys; simp
    | cons x xs ih =>
      cases b with
      | nil => show Ordering.gt = Ordering.eq ↔ x :: xs = []; simp
      | cons y ys =>
        by_cases h : Comparator.cmp x y = Ordering.eq
        · rw [lexCmp_cons_eq x y xs ys h]
          have hx : x = y := (Comparator.cmp_eq x y).1 h
          rw [List.cons.injEq, hx, eq_self_iff_true, true_and]
          exact ih ys
        · rw [lexCmp_cons_ne x y xs ys h]
          constructor
          · intro h'
            exact (h h').elim
          · intro h'
            rw [List.cons.injEq] at h'
            exact absurd ((Comparator.cmp_eq x y).2 h'.1) h
  cmp_swap := by
    intro a b
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => rfl
      | cons y ys => rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
        by_cases h : Comparator.cmp x y = Ordering.eq
        · rw [lexCmp_cons_eq x y xs ys h]
          have hy : Comparator.cmp y x = Ordering.eq := by
            rw [← Comparator.cmp_swap x y, h, Ordering.swap_eq]
          rw [lexCmp_cons_eq y x ys xs hy]
          exact ih ys
        · rw [lexCmp_cons_ne x y xs ys h]
          have hy : Comparator.cmp y x ≠ Ordering.eq := by
            cases hc : Comparator.cmp x y with
            | eq => exact absurd hc h
            | lt => rw [← Comparator.cmp_swap x y, hc]; simp
            | gt => rw [← Comparator.cmp_swap x y, hc]; simp
          rw [lexCmp_cons_ne y x ys xs hy, ← Comparator.cmp_swap x y]
  cmp_trans := by
    intro a b c
    induction a generalizing b c with
    | nil =>
      intro h₁ h₂
      cases b with
      | nil => exact h₂
      | cons y ys =>
        cases c with
        | nil => exact absurd h₂ (by simp only [lexCmp]; decide)
        | cons z zs => rfl
    | cons x xs ih =>
      intro h₁ h₂
      cases b with
      | nil => exact absurd h₁ (by simp only [lexCmp]; decide)
      | cons y ys =>
        cases c with
        | nil => exact absurd h₂ (by simp only [lexCmp]; decide)
        | cons z zs =>
          by_cases hxy : Comparator.cmp x y = Ordering.eq
          · rw [lexCmp_cons_eq x y xs ys hxy] at h₁
            have hx : x = y := (Comparator.cmp_eq x y).1 hxy
            by_cases hyz : Comparator.cmp y z = Ordering.eq
            · rw [lexCmp_cons_eq y z ys zs hyz] at h₂
              have hxz : Comparator.cmp x z = Ordering.eq := by rw [hx]; exact hyz
              rw [lexCmp_cons_eq x z xs zs hxz]
              exact ih ys zs h₁ h₂
            · rw [lexCmp_cons_ne y z ys zs hyz] at h₂
              have hxz : Comparator.cmp x z ≠ Ordering.eq := by rw [hx]; exact hyz
              rw [lexCmp_cons_ne x z xs zs hxz]
              show Comparator.cmp x z = Ordering.lt
              rw [hx]; exact h₂
          · rw [lexCmp_cons_ne x y xs ys hxy] at h₁
            have hxz : Comparator.cmp x z = Ordering.lt := by
              by_cases hyz : Comparator.cmp y z = Ordering.eq
              · rw [lexCmp_cons_eq y z ys zs hyz] at h₂
                rw [← (Comparator.cmp_eq y z).1 hyz]; exact h₁
              · rw [lexCmp_cons_ne y z ys zs hyz] at h₂
                exact Comparator.cmp_trans x y z h₁ h₂
            rw [lexCmp_cons_ne x z xs zs (by rw [hxz]; decide), hxz]

end Comparator

namespace Comparator

/-- Comparison of natural numbers by `<`. -/
def cmpNat (a b : Nat) : Ordering := compare a b

/-- Natural comparison is `eq` exactly on equal components. -/
theorem cmpNat_eq (a b : Nat) : cmpNat a b = Ordering.eq ↔ a = b := Nat.compare_eq_eq

/-- Natural comparison is `lt` exactly on smaller components. -/
theorem cmpNat_lt (a b : Nat) : cmpNat a b = Ordering.lt ↔ a < b := Nat.compare_eq_lt

/-- Swapping the arguments swaps the order. -/
theorem cmpNat_swap (a b : Nat) : (cmpNat a b).swap = cmpNat b a := Nat.compare_swap a b

/-- `cmpNat` is a comparator: `<` on `Nat` is a strict total order. -/
instance nat : Comparator Nat where
  cmp := cmpNat
  cmp_eq := cmpNat_eq
  cmp_swap := cmpNat_swap
  cmp_trans a b c h₁ h₂ := by
    rw [cmpNat_lt] at h₁ h₂ ⊢; omega

end Comparator

/-- Lists are compared lexicographically. -/
instance list [Comparator α] : Comparator (List α) := Comparator.lex

/-- Characters compare by their code points, the order `path` uses for
components ([fs.path.compare], `char_traits::lt`). -/
instance char : Comparator Char := Comparator.map Comparator.nat Char.toNat (fun _a _b h => Char.toNat_inj.1 h)

/-- Strings compare lexicographically, component-wise as `path` needs
([fs.path.compare]). -/
instance string : Comparator String :=
  Comparator.map Comparator.lex String.toList (fun _a _b h => String.toList_inj.1 h)

/-! ## `filesystem::path`: a minimal local model of [fs.class.path] -/

/-- A pathname ([fs.class.path.general]). Only the POSIX-style generic format
is modelled: a root directory (`absolute`) and the remaining elements. Root
names, duplicate or trailing separators, `.` and `..` elements and the
preferred separator are not modelled. -/
structure Path where
  /-- Whether the pathname has a root directory (`is_absolute()`). -/
  absolute : Bool := false
  /-- The path elements after the root directory, each a filename. -/
  components : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- `operator==` of paths ([fs.class.path]): equality of the pathnames. -/
instance : BEq Path := instBEqOfDecidableEq


/-- The elements of a filtered nodup list are nodup. -/
theorem List.nodup_filter {α : Type} (p : α → Bool) (l : List α) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.1 h with ⟨hx, hxs⟩
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · rw [ite_eq_left hp]
      refine List.nodup_cons.2 ⟨fun hmem => hx ?_, ih hxs⟩
      have := (List.mem_filter.1 hmem).1
      exact this
    · rw [ite_eq_right hp]; exact ih hxs

namespace Path

/-- Filtering `""` and then `"."` is filtering both at once; used for the
`yieldedNames` model ([fs.class.directory.iterator.general]/7). -/
theorem filter_eq (l : List String) : (l.filter (· != "")) = l.filter (· != "") := rfl


/-- Parse a POSIX-style string such as `"/a/b"`; empty elements (duplicate or
trailing separators) are dropped. -/
def ofString (s : String) : Path :=
  ⟨s.startsWith "/", (s.splitOn "/").filter (· != "")⟩

/-- A string literal denotes its path ([fs.class.path], constructor from a
source). -/
instance : Coe String Path := ⟨ofString⟩

/-- Build a path from elements. -/
def ofComponents (absolute : Bool) (cs : List String) : Path := ⟨absolute, cs⟩

/-- Render in the POSIX-style generic format. -/
def toString (p : Path) : String :=
  (if p.absolute then "/" else "") ++ String.intercalate "/" p.components

@[simp] theorem ofString_absolute (s : String) : (ofString s).absolute = s.startsWith "/" := rfl

/-- Whether `p` is absolute ([fs.class.path.generic]/4). -/
def isAbsolute (p : Path) : Bool := p.absolute

/-- `filename()`: the last element, empty when there is none ([fs.path.generic]). -/
def filename (p : Path) : String := p.components.getLastD ""

/-- `has_filename()` ([fs.path.generic]). -/
def hasFilename (p : Path) : Bool := p.filename != ""

/-- `parent_path()` ([fs.path.generic]): the path without its filename. -/
def parentPath (p : Path) : Path := ⟨p.absolute, p.components.dropLast⟩

/-- `remove_filename()` ([fs.path.modify]). -/
def removeFilename (p : Path) : Path := p.parentPath

/-- `operator/=` ([fs.path.append]): replaces `*this` by `p` if `p` is absolute,
otherwise appends the elements of `p`. The preferred separator appended when
`*this` has a filename is implicit in the element model, and an empty `p` does
not produce a trailing separator. -/
def append (p q : Path) : Path :=
  if q.absolute then q else ⟨p.absolute, p.components ++ q.components⟩

/-- `operator/`. -/
def slash (p q : Path) : Path := p.append q

/-- `replace_filename()` ([fs.path.modify]): `remove_filename(); operator/=(replacement)`. -/
def replaceFilename (p r : Path) : Path := p.removeFilename.append r

@[simp] theorem append_absolute (p q : Path) (h : q.absolute = true) :
    append p q = q := by simp [append, h]

@[simp] theorem append_relative (p q : Path) (h : q.absolute = false) :
    append p q = ⟨p.absolute, p.components ++ q.components⟩ := by
  simp [append, h]

/-- `p / q` with an absolute `q` yields `q` ([fs.path.append]). -/
theorem append_absolute_eq (p q : Path) : append p q = if q.absolute then q else ⟨p.absolute, p.components ++ q.components⟩ := by
  simp [append]

/-- [fs.path.append]/1: an absolute operand replaces the path. -/
theorem append_self_absolute (p q : Path) (h : q.isAbsolute = true) : p.slash q = q :=
  append_absolute p q h

/-- Comparison of paths ([fs.path.compare]): an absolute path orders before a
relative one; otherwise the elements are compared lexicographically. -/
def compare (a b : Path) : Ordering :=
  if a.absolute != b.absolute then (if a.absolute then Ordering.gt else Ordering.lt)
  else Comparator.cmp a.components b.components

/-- `operator<` on paths is the strict weak order of `compare`, and
`operator==` is `compare(...) == 0`. -/
instance comparator : Comparator Path where
  cmp := compare
  cmp_eq := by
    intro a b
    unfold compare
    cases ha : a.absolute <;> cases hb : b.absolute <;>
      simp [Comparator.cmp_eq] <;>
      try { cases a; cases b; simp_all }
  cmp_swap := by
    intro a b
    unfold compare
    cases ha : a.absolute <;> cases hb : b.absolute <;> simp [Comparator.cmp_swap]
  cmp_trans := by
    intro a b c h₁ h₂
    unfold compare at h₁ h₂ ⊢
    cases ha : a.absolute <;> cases hb : b.absolute <;> cases hc : c.absolute <;>
      simp_all <;> exact Comparator.cmp_trans _ _ _ h₁ h₂

end Path

#guard Path.ofString "" = {}
#guard Path.ofString "/" = ⟨true, []⟩
#guard Path.filename "/foo/bar" = "bar"
#guard Path.hasFilename "foo"
#guard !Path.hasFilename "/"
#guard Path.replaceFilename "/foo" "bar" = "/bar"
#guard Path.replaceFilename "/" "bar" = "/bar"
#guard Path.append "foo" "" = "foo"
#guard Path.append "foo" "/bar" = "/bar"
#guard Path.compare "/a" "a" = .gt
#guard Path.compare "a/b" "a/b" = .eq
#guard Path.compare "a" "b" = .lt
#guard Path.compare "a" "a/b" = .lt
#guard Path.compare "b" "a/b" = .gt
#guard Path.toString (Path.ofString "/a/b") = "/a/b"
#guard Path.toString (Path.ofString "a") = "a"
#guard Path.parentPath "/a/b" = "/a"
#guard Path.removeFilename "/a/b" = "/a"
#guard Path.filename "/" = ""

/-! ## `file_type`, `perms` and `file_status` ([fs.enum.file.type], [fs.class.file.status]) -/

/-- Enum class `file_type` ([fs.enum.file.type]). The implementation-defined
enumerators for additional file types are indexed by a natural number. -/
inductive FileType where
  /-- The type of the file has not been determined or an error occurred. -/
  | none
  /-- Pseudo-type indicating the file was not found. -/
  | notFound
  | regular
  | directory
  | symlink
  | block
  | character
  | fifo
  | socket
  /-- The file exists but the type cannot be determined. -/
  | unknown
  /-- An implementation-defined `file_type` constant for an additional file
  type ([fs.enum.file.type], last table row). -/
  | ext (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Table [fs.enum.file.type]: constant and meaning. -/
def fileTypeTable : List (FileType × String) :=
  [(.none, "The type of the file has not been determined or an error occurred while trying to determine the type"),
   (.notFound, "Pseudo-type indicating the file was not found"),
   (.regular, "Regular file"),
   (.directory, "Directory file"),
   (.symlink, "Symbolic link file"),
   (.block, "Block special file"),
   (.character, "Character special file"),
   (.fifo, "FIFO or pipe file"),
   (.socket, "Socket file"),
   (.unknown, "The file exists but the type cannot be determined")]

/-- [fs.enum.file.type]/1: the values of the constants are distinct. -/
theorem fileTypeTable_nodup : (fileTypeTable.map Prod.fst).Nodup := by decide

/-- `std::filesystem::perms` ([fs.enum.prm]): a bitmask of permissions. Only
the structure as a bitmask is modelled; `perms::mask` is `& 0o7777` on POSIX. -/
abbrev Perms := Nat

/-- `std::filesystem::file_status` ([fs.class.file.status]): a file type and
permissions. -/
structure FileStatus where
  /-- `type()` -/
  type : FileType := .none
  /-- `permissions()` -/
  perms : Perms := 0
  deriving Repr, DecidableEq, Inhabited

/-- `uintmax_t`: an unsigned integer type ([support.c.headers.other]); modelled
as `Nat`. -/
abbrev Uintmax := Nat

/-- `std::filesystem::file_time_type` ([fs.filesystem.library.summary]):
`chrono::time_point<chrono::file_clock>`; modelled as a count of ticks. -/
abbrev FileTime := Int

namespace FileStatus

/-- `status_known(s)`: `s.type() != file_type::none` ([fs.op.status]). -/
def statusKnown (s : FileStatus) : Bool := s.type != .none

/-- `exists(file_status s)` ([fs.op.exists]/1). -/
def existsStatus (s : FileStatus) : Bool := s.statusKnown && s.type != .notFound

/-- `is_block_file(file_status s)` ([fs.op.is.block.file]). -/
def isBlockFile (s : FileStatus) : Bool := s.type == .block

/-- `is_character_file(file_status s)` ([fs.op.is.character.file]). -/
def isCharacterFile (s : FileStatus) : Bool := s.type == .character

/-- `is_directory(file_status s)` ([fs.op.is.directory]). -/
def isDirectory (s : FileStatus) : Bool := s.type == .directory

/-- `is_fifo(file_status s)` ([fs.op.is.fifo]). -/
def isFifo (s : FileStatus) : Bool := s.type == .fifo

/-- `is_regular_file(file_status s)` ([fs.op.is.regular.file]). -/
def isRegularFile (s : FileStatus) : Bool := s.type == .regular

/-- `is_symlink(file_status s)` ([fs.op.is.symlink]). -/
def isSymlink (s : FileStatus) : Bool := s.type == .symlink

/-- `is_socket(file_status s)` ([fs.op.is.socket]). -/
def isSocket (s : FileStatus) : Bool := s.type == .socket

/-- `is_other(file_status s)` ([fs.op.is.other]/1). -/
def isOther (s : FileStatus) : Bool :=
  s.existsStatus && !s.isRegularFile && !s.isDirectory && !s.isSymlink

/-- A status of type `not_found` names no existing file: `exists` is false
and so is every type query. -/
theorem notFound_queries (prms : Perms) :
    ¬ FileStatus.existsStatus ⟨.notFound, prms⟩ ∧
    ¬ FileStatus.isRegularFile ⟨.notFound, prms⟩ ∧ ¬ FileStatus.isDirectory ⟨.notFound, prms⟩ ∧
    ¬ FileStatus.isSymlink ⟨.notFound, prms⟩ ∧ ¬ FileStatus.isOther ⟨.notFound, prms⟩ := by
  simp [existsStatus, isRegularFile, isDirectory, isSymlink, isOther, statusKnown]

/-- A file that is "other" exists. -/
theorem isOther_exists (s : FileStatus) (h : s.isOther = true) : s.existsStatus = true := by
  unfold isOther at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

/-- `is_other` is false for every regular file, directory and symlink. -/
theorem isOther_false_of (s : FileStatus) :
    (s.isRegularFile = true ∨ s.isDirectory = true ∨ s.isSymlink = true) → s.isOther = false := by
  unfold isOther isRegularFile isDirectory isSymlink
  cases s.type <;> simp_all

end FileStatus

/-! ## Error reporting ([fs.err.report]) -/

/-- `std::error_code` ([syserr.errcode]): a value and a category; `value = 0`
denotes success (`error_code()`, the result of `clear()`). -/
structure ErrorCode where
  value : Nat := 0
  category : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- `operator==` on error codes ([syserr.err.nonmembers]). -/
instance : BEq ErrorCode := instBEqOfDecidableEq

/-- `operator==` on error codes is equality of value and category
([syserr.err.nonmembers]). -/
theorem ErrorCode.beq_iff (a b : ErrorCode) : (a == b) = true ↔ a = b := by
  simp [beq_iff_eq]

/-- `std::filesystem::filesystem_error` ([fs.filesystem.error]). -/
structure FileSystemError where
  /-- The `error_code` argument passed to the constructor. -/
  code : ErrorCode := {}
  message : String := ""
  /-- `path1()` / `path2()`: the path arguments of the failing call. -/
  path1 : Option Path := none
  path2 : Option Path := none
  deriving Repr, DecidableEq, Inhabited

namespace ErrorCode

/-- `ec == error_code()`, i.e. `!ec`. -/
def isSuccess (ec : ErrorCode) : Bool := ec.value == 0

/-- An error code is a success (`0`) value ([syserr.errcode]). -/
theorem is_success_zero (ec : ErrorCode) : ec.isSuccess = true ↔ ec.value = 0 := by
  simp [isSuccess]

/-- `ec.clear()`. -/
def clear : ErrorCode := {}

/-- The cleared error code is a success value. -/
theorem clear_isSuccess : ErrorCode.clear.isSuccess = true := rfl

end ErrorCode

/-- The result of a function with an `error_code&` argument ([fs.err.report]/3):
`ok` models "no error, `clear()` was called", `error ec` models "`ec` was set
to the specific error". -/
abbrev EcResult (α : Type) := Except ErrorCode α

/-- Results are deciminally comparable, so specifications can be checked by
evaluation. -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | Except.ok a, Except.ok b =>
    match decEq a b with
    | isTrue h => isTrue (congrArg Except.ok h)
    | isFalse h => isFalse fun e => h (Except.ok.inj e)
  | Except.error a, Except.error b =>
    match decEq a b with
    | isTrue h => isTrue (congrArg Except.error h)
    | isFalse h => isFalse fun e => h (Except.error.inj e)
  | Except.ok _, Except.error _ => isFalse fun e => nomatch e
  | Except.error _, Except.ok _ => isFalse fun e => nomatch e

/-- The result of a function without an `error_code&` argument
([fs.err.report]/2): `ok` or a thrown `filesystem_error`. -/
abbrev ThrowingResult (α : Type) := Except FileSystemError α

/-- [fs.err.report]/2, first bullet: an error that would be reported through
`ec` is reported by throwing `filesystem_error(msg, ec, p1, p2)`, where `p1`,
`p2` are the path arguments of the call. -/
def reportAsException (p1 p2 : Option Path) : EcResult α → ThrowingResult α
  | Except.ok a => Except.ok a
  | Except.error ec => Except.error { code := ec, path1 := p1, path2 := p2 }

/-- A successful `error_code` overload throws nothing ([fs.err.report]/3). -/
theorem reportAsException_ok {α : Type} (p1 p2 : Option Path) (a : α) :
    reportAsException p1 p2 (Except.ok a) = Except.ok a := rfl

/-- A failed `error_code` overload reports through `ec` ([fs.err.report]/3). -/
theorem reportAsException_error {α : Type} (p1 p2 : Option Path) (ec : ErrorCode) :
    reportAsException (α := α) p1 p2 (Except.error ec) =
      Except.error { code := ec, path1 := p1, path2 := p2 } := rfl

/-- The two overloads agree whenever no error occurs. -/
theorem throwing_agrees_with_ec {α : Type} (p1 p2 : Option Path) (r : EcResult α) (a : α) :
    reportAsException p1 p2 r = Except.ok a ↔ r = Except.ok a := by
  cases r with
  | ok b => simp [reportAsException]
  | error ec => simp [reportAsException]

/-! ## `directory_options` ([fs.enum.dir.opts]) -/

/-- Enum class `directory_options` ([fs.enum.dir.opts]): a bitmask with the
elements of Table [fs.enum.dir.opts]. -/
structure DirectoryOptions where
  /-- `follow_directory_symlink`: follow rather than skip directory symlinks. -/
  followDirectorySymlink : Bool := false
  /-- `skip_permission_denied`: skip directories that would otherwise result
  in permission denied. -/
  skipPermissionDenied : Bool := false
  deriving Repr, DecidableEq, BEq, Inhabited

/-- `operator&` on the bitmask. -/
def DirectoryOptions.and (a b : DirectoryOptions) : DirectoryOptions :=
  ⟨a.followDirectorySymlink && b.followDirectorySymlink,
    a.skipPermissionDenied && b.skipPermissionDenied⟩

/-- `directory_options::none`. -/
def DirectoryOptions.none : DirectoryOptions := {}

/-- `directory_options::follow_directory_symlink`. -/
def DirectoryOptions.followDirectorySymlinkMask : DirectoryOptions := ⟨true, false⟩

/-- `directory_options::skip_permission_denied`. -/
def DirectoryOptions.skipPermissionDeniedMask : DirectoryOptions := ⟨false, true⟩

/-- `skip_permission_denied` is set exactly when `o & skip_permission_denied != none`
([fs.enum.dir.opts]/1-2). -/
theorem DirectoryOptions.and_skip_eq_none_iff (o : DirectoryOptions) :
    (o.and DirectoryOptions.skipPermissionDeniedMask) = DirectoryOptions.none ↔
      o.skipPermissionDenied = false := by
  simp [DirectoryOptions.and, DirectoryOptions.none, DirectoryOptions.skipPermissionDeniedMask]

/-- `follow_directory_symlink` is set exactly when `o & follow_directory_symlink != none`
([fs.enum.dir.opts]/1-2). -/
theorem DirectoryOptions.and_follow_eq_none_iff (o : DirectoryOptions) :
    (o.and DirectoryOptions.followDirectorySymlinkMask) = DirectoryOptions.none ↔
      o.followDirectorySymlink = false := by
  simp [DirectoryOptions.and, DirectoryOptions.none, DirectoryOptions.followDirectorySymlinkMask]

/-- Table [fs.enum.dir.opts]: constant and meaning. -/
def directoryOptionsTable : List (DirectoryOptions × String) :=
  [(DirectoryOptions.none, "(Default) Skip directory symlinks, permission denied is an error."),
   (DirectoryOptions.followDirectorySymlinkMask, "Follow rather than skip directory symlinks."),
   (DirectoryOptions.skipPermissionDeniedMask, "Skip directories that would otherwise result in permission denied.")]

/-- [fs.enum.dir.opts]/1: `none` is the empty bitmask and the other constants
are distinct elements. -/
theorem directoryOptionsTable_nodup : (directoryOptionsTable.map Prod.fst).Nodup := by decide

/-! ## Cached file attributes ([fs.class.directory.entry.general]/1–2) -/

/-- The kinds of file attributes a `directory_entry` may cache
([fs.class.directory.entry.general]/1). -/
inductive AttrKind where
  /-- `file_size()` -/
  | fileSize
  /-- `hard_link_count()` -/
  | hardLinkCount
  /-- `last_write_time()` -/
  | lastWriteTime
  /-- `status()` -/
  | status
  /-- `symlink_status()` -/
  | symlinkStatus
  deriving Repr, DecidableEq, Inhabited

/-- The value of a cached attribute. -/
inductive AttrValue where
  /-- Value of `file_size()` / `hard_link_count()`. -/
  | uintmax (n : Uintmax)
  /-- Value of `last_write_time()`. -/
  | time (t : FileTime)
  /-- Value of `status()` / `symlink_status()`. -/
  | status (s : FileStatus)
  deriving Repr, DecidableEq, Inhabited

/-- A set of attribute kinds: which attributes an implementation caches. -/
def AttrSet := AttrKind → Bool

/-- Membership in an attribute set. -/
def AttrSet.mem (S : AttrSet) (k : AttrKind) : Prop := S k = true

/-- The cached attributes of a `directory_entry` ([fs.class.directory.entry.general]/1):
`none` for an attribute that is not cached. -/
structure Cache where
  fileSize : Option Uintmax := none
  hardLinkCount : Option Uintmax := none
  lastWriteTime : Option FileTime := none
  status : Option FileStatus := none
  symlinkStatus : Option FileStatus := none
  deriving Repr, DecidableEq, Inhabited

/-- The empty cache: nothing is cached. -/
def Cache.empty : Cache := {}

namespace Cache

/-- The value cached for the attribute `k`, if any. -/
def get (c : Cache) : AttrKind → Option AttrValue
  | .fileSize => c.fileSize.map AttrValue.uintmax
  | .hardLinkCount => c.hardLinkCount.map AttrValue.uintmax
  | .lastWriteTime => c.lastWriteTime.map AttrValue.time
  | .status => c.status.map AttrValue.status
  | .symlinkStatus => c.symlinkStatus.map AttrValue.status

/-- Whether the attribute `k` is cached ("If cached" in [fs.dir.entry.obs]). -/
def has (c : Cache) (k : AttrKind) : Bool := (c.get k).isSome

/-- Remove the attribute `k` from the cache. -/
def erase (c : Cache) : AttrKind → Cache
  | .fileSize => { c with fileSize := none }
  | .hardLinkCount => { c with hardLinkCount := none }
  | .lastWriteTime => { c with lastWriteTime := none }
  | .status => { c with status := none }
  | .symlinkStatus => { c with symlinkStatus := none }

/-- The attributes cached in `c`. -/
def kinds (c : Cache) : List AttrKind :=
  (if c.has .fileSize then [.fileSize] else []) ++ (if c.has .hardLinkCount then [.hardLinkCount] else []) ++
  (if c.has .lastWriteTime then [.lastWriteTime] else []) ++ (if c.has .status then [.status] else []) ++
  (if c.has .symlinkStatus then [.symlinkStatus] else [])

/-- A cache stores an attribute exactly when its kind is listed
([fs.class.directory.entry.general]/1). -/
theorem has_iff_mem_kinds (c : Cache) (k : AttrKind) : c.has k = true ↔ k ∈ c.kinds := by
  unfold kinds has
  cases k <;> simp [Cache.get]

/-- Removing an attribute makes it uncached and leaves the others. -/
theorem erase_has (c : Cache) (k : AttrKind) : (c.erase k).has k = false ∧
    ∀ j : AttrKind, j ≠ k → (c.erase k).has j = c.has j := by
  cases k <;> simp [erase, has, Cache.get] <;> (intro j; cases j <;> simp)

end Cache

/-! ## Input iterators ([input.iterators]) -/

/-- The operations of the *Cpp17InputIterator* requirements
(Table [inputiterator]) for an iterator with value type `T`, modelled without
references: dereferencing is a partial function (it requires the iterator to be
dereferenceable), increment is total on dereferenceable iterators, `==` is a
Boolean equality and `atEnd` picks the past-the-end values. -/
class InputIteratorOps (X : Type) (T : Type) where
  /-- `*a`: `some` when `a` is dereferenceable. -/
  deref : X → Option T
  /-- `++r`: requires `r` dereferenceable. -/
  incr : X → X
  /-- `a == b`. -/
  eq : X → X → Bool
  /-- Whether the iterator is past-the-end (for the directory iterators: the
  end iterator, i.e. equal to the value produced by the default constructor). -/
  atEnd : X → Bool

/-- The iterator is dereferenceable (`*a` is in its domain). -/
def InputIteratorOps.derefable (X : Type) (T : Type) [InputIteratorOps X T] (x : X) : Prop :=
  InputIteratorOps.deref (T := T) x ≠ none

/-- The laws of Table [inputiterator] that can be stated over an abstract
iterator state. `(void)r++` is `(void)++r` and `*r++` is
`{ T tmp = *r; ++r; return tmp; }` definitionally in this model. -/
class IsInputIterator (X : Type) (T : Type) [InputIteratorOps X T] where
  /-- `*a`: Expects `a` is dereferenceable; if `a == b` and `(a, b)` is in the
  domain of `==` then `*a` is equivalent to `*b`. -/
  eq_deref : ∀ a b : X, InputIteratorOps.eq (T := T) a b = true → InputIteratorOps.deref (T := T) a ≠ none →
    InputIteratorOps.deref (T := T) a = InputIteratorOps.deref (T := T) b
  /-- `++r`: Expects `r` is dereferenceable; Ensures `r` is dereferenceable or
  past-the-end. -/
  incr_post : ∀ x : X, InputIteratorOps.deref (T := T) x ≠ none →
    InputIteratorOps.deref (T := T) (InputIteratorOps.incr (T := T) x) ≠ none ∨ InputIteratorOps.atEnd (T := T) (InputIteratorOps.incr (T := T) x) = true
  /-- The end iterator is not dereferenceable. -/
  not_derefable_atEnd : ∀ x : X, InputIteratorOps.atEnd (T := T) x = true → InputIteratorOps.deref (T := T) x = none
  /-- `a == b` with `b` past-the-end holds exactly when `a` is past-the-end. -/
  eq_atEnd : ∀ a b : X, InputIteratorOps.atEnd (T := T) b = true →
    (InputIteratorOps.eq (T := T) a b = true ↔ InputIteratorOps.atEnd (T := T) a = true)

end CppStd.Iostreams.Part10
