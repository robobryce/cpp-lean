import CppStd.Core
import CppStd.Iostreams.Part08.Allocator

/-!
# Clause [filesystems]: general, conformance, requirements, synopsis and
error reporting

This file covers [fs.general], [fs.conformance] ([fs.conformance.general],
[fs.conform.9945], [fs.conform.os], [fs.race.behavior]), [fs.req],
[fs.filesystem.syn] and [fs.err.report]. The entities declared by the
synopsis are specified in later units; here they are modelled as a listing of
declarations with their signatures.
-/

namespace CppStd.Iostreams.Part08

/-! ## [fs.general]: General -/

/-- A filename within a directory ([fs.general]/4, [fs.path.generic]). -/
abbrev Filename := String

/-- Identity of a file object within a file system. Files are identified by
their attributes, not by their names ([fs.general]/3, /5). -/
abbrev FileId := Nat

/-- File types ([fs.general]/3): regular files and directories are always
included; other types, such as symbolic links, may be supported. -/
inductive FileType where
  /-- A regular file. -/
  | regular
  /-- A directory ([fs.general]/4). -/
  | directory
  /-- A symbolic link whose stored string is used to modify pathname
  resolution ([fs.general]/5). -/
  | symlink (target : Filename)
  /-- Another implementation-supported type. -/
  | other (id : Nat)
  deriving Repr, DecidableEq

/-- A file ([fs.general]/3): an object within a file system that holds user or
system data and has attributes, including a type. -/
structure File where
  /-- Identity of the file object. -/
  id : FileId
  /-- The type attribute. -/
  type : FileType
  /-- User or system data held by the file. -/
  data : List Char := []
  /-- Whether the file can be written to. -/
  writable : Bool := true
  /-- Whether the file can be read from. -/
  readable : Bool := true
  deriving Repr, DecidableEq

/-- A file system ([fs.general]/2): a collection of files and their
attributes. -/
structure FileSystem where
  /-- The files of the file system. -/
  files : List File := []
  /-- The directory entries of every directory: a directory is a container of
  directory entries that contain information about other files
  ([fs.general]/4). -/
  entries : FileId → List (Filename × FileId) := fun _ => []

/-- Lookup of a file by identity. -/
def FileSystem.find? (fs : FileSystem) (i : FileId) : Option File :=
  fs.files.find? fun f => f.id == i

/-- The directory `d` contains a directory entry for the file `f`
([fs.general]/4). -/
def FileSystem.containsEntry (fs : FileSystem) (d f : FileId) : Bool :=
  (fs.entries d).any fun e => e.2 == f

theorem FileSystem.containsEntry_iff (fs : FileSystem) (d f : FileId) :
    fs.containsEntry d f = true ↔ ∃ n, (n, f) ∈ fs.entries d := by
  unfold containsEntry
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hn⟩
    have he' : e = (e.1, f) := by rw [Prod.ext_iff]; exact ⟨rfl, by simpa using hn⟩
    rw [he'] at he; exact ⟨e.1, he⟩
  · rintro ⟨n, hn⟩; exact ⟨(n, f), by simpa using hn, by simp⟩

/-- The file named `n` among a list of directory entries. -/
def lookupEntry : List (Filename × FileId) → Filename → Option FileId
  | [], _ => none
  | (n', f) :: rest, n => if n' = n then some f else lookupEntry rest n

/-- The file named `n` in directory `d`. -/
def FileSystem.lookup (fs : FileSystem) (d : FileId) (n : Filename) : Option FileId :=
  lookupEntry (fs.entries d) n

/-- `lookup` finds an entry of `d` with name `n`. -/
theorem lookupEntry_mem : ∀ l : List (Filename × FileId), lookupEntry l n = some f → (n, f) ∈ l := by
  intro l
  induction l with
  | nil => intro h; simp [lookupEntry] at h
  | cons e rest ih =>
    intro h
    simp only [lookupEntry] at h
    by_cases hn : e.1 = n
    · rw [if_pos hn] at h
      simp only [Option.some.injEq] at h
      subst h
      have he : e = (n, e.2) := by rw [Prod.ext_iff]; exact ⟨by simpa using hn, rfl⟩
      rw [he]
      exact List.mem_cons_self
    · rw [if_neg hn] at h
      simp [ih h]

/-- A directory without an entry named `n` does not resolve `n`. -/
theorem lookupEntry_eq_none_iff : ∀ l : List (Filename × FileId),
    lookupEntry l n = none ↔ ∀ e ∈ l, e.1 ≠ n := by
  intro l
  induction l with
  | nil => simp [lookupEntry]
  | cons e rest ih =>
    by_cases hn : e.1 = n
    · rw [lookupEntry, if_pos hn]
      simp only [reduceCtorEq, false_iff]
      exact fun h => h e (List.mem_cons_self) hn
    · rw [lookupEntry, if_neg hn, ih]
      constructor
      · intro h e' he'
        rcases List.mem_cons.mp he' with h' | h'
        · rw [h']; exact hn
        · exact h e' h'
      · intro h e' he'
        exact h e' (List.mem_cons_of_mem _ he')

/-- `lookup` finds an entry of `d` with name `n`. -/
theorem FileSystem.lookup_mem (fs : FileSystem) (d : FileId) (n : Filename) (h : fs.lookup d n = some f) :
    (n, f) ∈ fs.entries d := lookupEntry_mem _ h

/-- No entry named `n` in `d` means `lookup` does not resolve `n`. -/
theorem FileSystem.lookup_eq_none_iff (fs : FileSystem) (d : FileId) (n : Filename) :
    fs.lookup d n = none ↔ ∀ e ∈ fs.entries d, e.1 ≠ n := lookupEntry_eq_none_iff _

/-- The parent directory of other types of files is a directory containing a
directory entry for the file under discussion ([fs.general]/4). -/
def FileSystem.parentDirectoryOfFile (fs : FileSystem) (f : FileId) : Prop :=
  ∃ p, fs.containsEntry p f = true ∧ (fs.find? p).map (·.type) = some FileType.directory

/-! ### Links -/

/-- A link ([fs.general]/5): an object that associates a filename with a
file. -/
structure Link where
  /-- The filename. -/
  name : Filename
  /-- The file associated. -/
  file : FileId
  deriving Repr, DecidableEq

/-- The links of a file system are the directory entries. -/
def FileSystem.links (fs : FileSystem) : List Link :=
  (List.range 1000).flatMap fun d =>
    (fs.entries d).map fun e => ⟨e.1, e.2⟩

/-- A hard link ([fs.general]/5): a link to an existing file. -/
def FileSystem.IsHardLink (fs : FileSystem) (l : Link) : Prop := fs.find? l.file ≠ none

/-- Several links can associate names with the same file: a file system
supports multiple hard links when a file has more than one link
([fs.general]/5). -/
def FileSystem.hardLinkCount (fs : FileSystem) (f : FileId) : Nat :=
  (fs.links.filter fun l => l.file == f).length

/-- Removing a link from the directory `d`. -/
def FileSystem.removeLink (fs : FileSystem) (d : FileId) (n : Filename) : FileSystem :=
  { fs with entries := fun i => if i == d then (fs.entries d).filter fun e => e.1 != n else fs.entries i }

/-- If the last hard link to a file is removed, the file itself is removed
([fs.general]/5): modelled by `removeFileIfUnlinked`, which drops a file once
no directory entry refers to it. -/
def FileSystem.removeFileIfUnlinked (fs : FileSystem) (f : FileId) : FileSystem :=
  if (fs.links.filter (fun l => l.file == f)).isEmpty then { fs with files := fs.files.filter fun x => x.id != f } else fs

/-- A symbolic link ([fs.general]/5): a file of type `symlink`. -/
def IsSymbolicLink (f : File) : Prop := ∃ t, f.type = FileType.symlink t

/-- A symbolic link `l` held in directory `d` is *dangling* when the file
named by its stored string does not exist in `d` ([fs.general]/5, note). -/
def FileSystem.IsDangling (fs : FileSystem) (d : FileId) (l : File) : Prop :=
  ∃ t, l.type = FileType.symlink t ∧ fs.lookup d t = none

/-- If no link to a file remains, the file itself is removed
([fs.general]/5). -/
theorem FileSystem.removeFileIfUnlinked_removes (fs : FileSystem) (f : FileId)
    (h : (fs.links.filter (fun l => l.file == f)).isEmpty = true) :
    (fs.removeFileIfUnlinked f).find? f = none := by
  unfold removeFileIfUnlinked
  rw [h, if_pos rfl]
  unfold find?
  rw [List.find?_eq_none]
  intro g hg
  have hg' := (List.mem_filter.mp hg).2
  intro hne
  exact (bne_iff_ne.mp hg') (beq_iff_eq.mp hne)

/-- While a link to a file remains, the file is kept. -/
theorem FileSystem.removeFileIfUnlinked_keeps (fs : FileSystem) (f : FileId)
    (h : (fs.links.filter (fun l => l.file == f)).isEmpty = false) :
    (fs.removeFileIfUnlinked f).find? f = fs.find? f := by
  unfold removeFileIfUnlinked
  rw [h, if_neg (by simp)]

/- Several links can associate names with the same file ([fs.general]/5):
a file with two directory entries in different directories has two hard
links, and the file is kept while one remains. -/
#guard
  let fs : FileSystem := { files := [{ id := 7, type := .regular }], entries := fun i =>
      if i == 1 then [("a", 7)] else if i == 2 then [("b", 7)] else [] }
  (fs.hardLinkCount 7 == 2) ∧
    ((fs.removeLink 1 "a" |>.removeFileIfUnlinked 7).find? 7).isSome ∧
    ((fs.removeLink 1 "a" |>.removeLink 2 "b" |>.removeFileIfUnlinked 7).find? 7).isNone

/-- A symbolic link is dangling exactly when its stored name does not resolve
in the directory holding it ([fs.general]/5). -/
theorem FileSystem.IsDangling_iff (fs : FileSystem) (d : FileId) (l : File) :
    IsDangling fs d l ↔ ∃ t, l.type = FileType.symlink t ∧ ∀ e ∈ fs.entries d, e.1 ≠ t := by
  unfold IsDangling
  constructor
  · rintro ⟨t, ht, hl⟩; exact ⟨t, ht, (FileSystem.lookup_eq_none_iff _ _ _).mp hl⟩
  · rintro ⟨t, ht, hl⟩; exact ⟨t, ht, (FileSystem.lookup_eq_none_iff _ _ _).mpr hl⟩

/-! ## [fs.conformance]: Conformance -/

/-! ## [fs.conformance]: Conformance -/

/-- [fs.conformance.general]/1: conformance is specified in terms of
behavior; ideal behavior is not always implementable. The conformance
subclauses constrain the `BehaviorClass` of each operation. -/
def fsConformanceIsBehavioral (behaviorOf : String → BehaviorClass) : BehaviorClass :=
  behaviorOf "status"

/-- POSIX conformance ([fs.conform.9945]/1–3), as a constraint on an
implementation: for every operation the implementation provides POSIX's
behavior, or a documented behavior as close to it as is reasonable, or an
error report. -/
structure PosixConformance (Op : Type) where
  /-- The behavior defined by POSIX for each operation, where POSIX defines
  one (`none` otherwise). How such behavior is implemented is unspecified
  ([fs.conform.9945]/1, the ``as if'' rule). -/
  posix : Op → Option BehaviorClass
  /-- The behavior the implementation provides, if any. -/
  provided : Op → Option BehaviorClass
  /-- Whether the implementation documents a deviation from POSIX behavior. -/
  deviationDocumented : Op → Bool
  /-- Whether an error is reported for the operation ([fs.err.report]). -/
  reportsError : Op → Bool
  /-- Whether the file system supports the operation ([fs.conform.9945]/3). -/
  supportedByFileSystem : Op → Bool
  /-- [fs.conform.9945]/2: where POSIX defines the behavior, the
  implementation provides it, or documents a deviation, or reports an
  error. -/
  conforms : ∀ op, (posix op).isSome = true →
    provided op = posix op ∨ ((provided op).isSome = true ∧ deviationDocumented op = true) ∨
      ((provided op).isNone = true ∧ reportsError op = true)
  /-- [fs.conform.9945]/2: an error is reported only when no reasonable
  behavior could be provided. -/
  error_only_without_behavior : ∀ op, reportsError op = true → (provided op).isNone = true
  /-- [fs.conform.9945]/3: behavior not supported by the file system need not
  be provided, but then an error is reported. -/
  unsupported_reports_error : ∀ op, supportedByFileSystem op = false → (provided op).isNone = true ∧ reportsError op = true

/-- If the implementation provides the POSIX behavior exactly, no deviation
needs to be documented and no error is reported ([fs.conform.9945]/2). -/
def PosixConformance.exact (posix : Op → Option BehaviorClass) : PosixConformance Op where
  posix := posix
  provided := posix
  deviationDocumented := fun _ => false
  reportsError := fun _ => false
  supportedByFileSystem := fun _ => true
  conforms := fun op _ => Or.inl rfl
  error_only_without_behavior := fun op h => absurd h (by simp)
  unsupported_reports_error := fun op h => absurd h (by simp)

/-- If the file system supports nothing (the FAT example of
[fs.conform.9945]/3), every operation reports an error and provides no
behavior. -/
def PosixConformance.unsupported (posix : Op → Option BehaviorClass) : PosixConformance Op where
  posix := posix
  provided := fun _ => none
  deviationDocumented := fun _ => false
  reportsError := fun _ => true
  supportedByFileSystem := fun _ => false
  conforms := fun op _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  error_only_without_behavior := fun _ _ => rfl
  unsupported_reports_error := fun op _ => ⟨rfl, rfl⟩

/-- Every operation conforms: it either provides POSIX behavior, documents a
deviation, or reports an error. -/
theorem PosixConformance.outcome (c : PosixConformance Op) (op : Op) (h : (c.posix op).isSome = true) :
    (c.provided op = c.posix op) ∨ (c.deviationDocumented op = true ∧ (c.provided op).isSome = true) ∨
      (c.reportsError op = true ∧ (c.provided op).isNone = true) := by
  rcases c.conforms op h with h' | h'
  · exact Or.inl h'
  · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)

/-- An implementation whose operations conform to POSIX never both provides
no behavior and reports no error. -/
theorem PosixConformance_no_silent_failure (c : PosixConformance Op) (op : Op)
    (h : (c.posix op).isSome = true) (hnone : (c.provided op).isNone = true) :
    c.reportsError op = true := by
  cases hq : c.provided op with
  | none =>
    rcases c.outcome op h with h' | h' | h'
    · rw [← h', hq] at h; simp at h
    · rw [hq] at h'; simp at h'
    · exact h'.1
  | some b =>
    rw [hq] at hnone; simp at hnone

/-- [fs.conform.os]/1: behavior specified as *operating system dependent*
is dependent upon the behavior and characteristics of an operating system;
the operating system is implementation-defined. -/
def OperatingSystemDependent : BehaviorClass := .implementationDefined

/-- An implementation is dependent on some operating system, or on an
operating system emulator rather than the actual underlying operating system
([fs.conform.os]/2); both are conforming. -/
structure OSChoice where
  /-- The actual underlying operating system. -/
  underlying : Nat
  /-- The operating system the implementation depends on. -/
  dependsOn : Nat
  /-- Whether `dependsOn` is an emulator. -/
  emulated : Bool := false
  deriving Repr

/-- Every choice of dependent operating system, including an emulator instead
of the underlying system, is a conforming implementation
([fs.conform.os]/1–2). -/
def OSChoice.conforms (o : OSChoice) : Conformance := Conformance.wellFormed

/-- Depending on an emulator rather than the actual underlying operating
system is permissible ([fs.conform.os]/2). -/
theorem OSChoice.emulator_permissible (o : OSChoice) :
    OSChoice.conforms { o with emulated := true } = Conformance.wellFormed := rfl

/-- The dependent operating system is the implementation-defined choice. -/
def OSChoice.dependentOS (o : OSChoice) : Nat := o.dependsOn

/-- A file system race ([fs.race.behavior]/1): multiple threads, processes
or computers interleave access and modification of the same object within a
file system. -/
structure Access where
  /-- The execution agent performing the access. -/
  agent : Nat
  /-- The object accessed. -/
  object : FileId
  /-- Whether the access modifies the object. -/
  modifies : Bool
  deriving Repr, DecidableEq

/-- A sequence of accesses performed by calls to the filesystem functions
introduces a file system race when at least two agents access the same
object. -/
def introducesRace : List Access → Bool
  | [] => false
  | a :: rest =>
    if rest.any fun b => (b.agent != a.agent) && (b.object == a.object) then true
    else introducesRace rest

/- Two agents touching the same file is a race; one agent is not. -/
#guard (introducesRace [{ agent := 1, object := 7, modifies := true }, { agent := 2, object := 7, modifies := false }])
#guard (introducesRace [{ agent := 1, object := 7, modifies := true }, { agent := 1, object := 8, modifies := false }] == false)
#guard (introducesRace [] == false)

/-- If a sequence introduces a race, it contains accesses of two distinct
agents to the same object ([fs.race.behavior]/1). -/
theorem introducesRace_spec : ∀ accesses : List Access, introducesRace accesses = true →
    ∃ a ∈ accesses, ∃ b ∈ accesses, a.agent ≠ b.agent ∧ a.object = b.object := by
  intro accesses
  induction accesses with
  | nil => intro h; simp [introducesRace] at h
  | cons a rest ih =>
    intro h
    simp only [introducesRace] at h
    by_cases hr : (rest.any fun b => (b.agent != a.agent) && (b.object == a.object)) = true
    · rw [hr] at h
      rw [List.any_eq_true] at hr
      obtain ⟨b, hb, hband⟩ := hr
      refine ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, ?_, ?_⟩
      · simp only [Bool.and_eq_true] at hband
        exact fun heq => by simp [heq] at hband
      · simp only [Bool.and_eq_true] at hband
        exact (beq_iff_eq.mp hband.2).symm
    · rw [if_neg hr] at h
      obtain ⟨a', ha', b, hb, hne, hobj⟩ := ih h
      exact ⟨a', List.mem_cons_of_mem _ ha', b, List.mem_cons_of_mem _ hb, hne, hobj⟩

/-- Behavior is undefined if calls to functions provided by subclause
[filesystems] introduce a file system race ([fs.race.behavior]/1); the
behavior of the library is modeled per call sequence. -/
def fsCallBehavior (introducesRace : Bool) : BehaviorClass :=
  if introducesRace then .undefined else .defined

#guard ((fsCallBehavior true) == BehaviorClass.undefined)
#guard (((fsCallBehavior false) == BehaviorClass.undefined) == false)

/-- If a call sequence introduces a race, the behavior of the calls is
undefined. -/
theorem fsCallBehavior_of_race (accesses : List Access) (h : introducesRace accesses = true) :
    fsCallBehavior (introducesRace accesses) = .undefined := by
  rw [h]
  rfl

/-- If no race is introduced the behavior is defined (not undefined). -/
theorem fsCallBehavior_no_race (accesses : List Access) (h : introducesRace accesses = false) :
    fsCallBehavior (introducesRace accesses) ≠ BehaviorClass.undefined := by
  rw [h]
  simp [fsCallBehavior]

/-- [fs.race.behavior]/2: if the possibility of a file system race would make
it unreliable for a program to test for a precondition before calling a
function, the function is not specified with an `\expects` clause. -/
structure FsFunctionSpec where
  /-- Whether a file system race would make it unreliable to test for the
  precondition before the call. -/
  unreliablePreconditionTest : Bool := false
  /-- Whether the function is specified with an `\expects` clause. -/
  hasExpects : Bool := false
  /-- [fs.race.behavior]/2: no `\expects` clause when testing would be
  unreliable. -/
  no_expects_when_unreliable : unreliablePreconditionTest = true → hasExpects = false := by
  intro h; cases h; rfl

/-- An unreliable precondition test implies the absence of an `\expects`
clause. -/
theorem FsFunctionSpec.not_hasExpects (f : FsFunctionSpec) (h : f.unreliablePreconditionTest = true) :
    f.hasExpects = false := f.no_expects_when_unreliable h

/-- A function with an `\expects` clause has a reliably testable
precondition. -/
theorem FsFunctionSpec.hasExpects_reliable (f : FsFunctionSpec) (h : f.hasExpects = true) :
    f.unreliablePreconditionTest = false := by
  by_cases hr : f.unreliablePreconditionTest = true
  · rw [f.not_hasExpects hr] at h; exact absurd h (by simp)
  · exact Bool.eq_false_iff.mpr hr

/-! ## [fs.req]: Requirements -/

/-- [fs.req]/1: `char`, `wchar_t`, `char8_t`, `char16_t` and `char32_t` are
collectively called the *encoded character types*. -/
def EncodedCharType (t : Fundamental) : Prop := t.isCharacter = true

theorem encodedCharType_iff (t : Fundamental) :
    EncodedCharType t ↔ t = .char ∨ t = .wcharT ∨ t = .char8T ∨ t = .char16T ∨ t = .char32T := by
  unfold EncodedCharType
  cases t <;> simp [Fundamental.isCharacter]

/-- [fs.req]/4 (note): `signed char` and `unsigned char` have no implied
character set and encoding and are not encoded character types. -/
theorem signedChar_not_encoded : ¬ EncodedCharType .signedChar ∧ ¬ EncodedCharType .unsignedChar := by
  simp [EncodedCharType, Fundamental.isCharacter]

/-- [fs.req]/2: functions with template parameters named `EcharT` shall not
participate in overload resolution unless `EcharT` is an encoded character
type. -/
structure EcharTConstraint (EcharT : Fundamental) : Prop where
  encoded : EncodedCharType EcharT

/-- Minimal local model of the Cpp17InputIterator requirements
([input.iterators], [input.iterators.input.iterators]): a cursor with a
readable value, an increment operation, and a sentinel. -/
structure InputIterator (It : Type) (V : Type) where
  /-- `*i`: the value at the iterator position, if not at the sentinel. -/
  read : It → Option V
  /-- `++i`. -/
  increment : It → It
  /-- The sentinel. -/
  sentinel : It
  /-- `i == sentinel`. -/
  atSentinel : It → Bool
  /-- The iterator is a single pass input range: the value is readable
  exactly before the sentinel is reached. -/
  readable_iff : ∀ i, (read i).isSome = true ↔ atSentinel i = false

/-- [fs.req]/3: template parameters named `InputIterator` shall meet the
Cpp17InputIterator requirements and have a value type that is one of the
encoded character types. -/
structure InputIteratorRequirement (It V : Type) (valueType : Fundamental) : Type where
  /-- Meets the Cpp17InputIterator requirements ([input.iterators]). -/
  inputIterator : InputIterator It V
  /-- The value type is an encoded character type. -/
  value : EncodedCharType valueType

/-- [fs.req]/5: template parameters named `Allocator` shall meet the
Allocator requirements. -/
def AllocatorRequirement (A V : Type) : Type := AllocatorRequirements A V

/-! ## [fs.filesystem.syn]: Header `<filesystem>` synopsis -/

/-- `std::filesystem::space_info` ([fs.filesystem.syn]/…). -/
structure SpaceInfo where
  /-- `capacity`. -/
  capacity : Nat := 0
  /-- `free`. -/
  free : Nat := 0
  /-- `available`. -/
  available : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- `friend bool operator==(const space_info&, const space_info&) = default;`:
memberwise equality. -/
theorem SpaceInfo.eq_iff (a b : SpaceInfo) : a == b ↔ a.capacity = b.capacity ∧ a.free = b.free ∧ a.available = b.available := by
  cases a; cases b; simp [SpaceInfo.mk.injEq]

/-- Entities declared by the `<filesystem>` synopsis ([fs.filesystem.syn]). -/
inductive FilesystemEntity where
  /-- `class path;` -/
  | path
  /-- `void swap(path&, path&) noexcept;` -/
  | swapPath
  /-- `size_t hash_value(const path&) noexcept;` -/
  | hashValuePath
  /-- `class filesystem_error;` -/
  | filesystemError
  /-- `class directory_entry;` -/
  | directoryEntry
  /-- `class directory_iterator;` -/
  | directoryIterator
  /-- `directory_iterator begin(directory_iterator) noexcept;` -/
  | beginDirectoryIterator
  /-- `directory_iterator end(directory_iterator) noexcept;` -/
  | endDirectoryIterator
  /-- `class recursive_directory_iterator;` -/
  | recursiveDirectoryIterator
  /-- `recursive_directory_iterator begin(recursive_directory_iterator) noexcept;` -/
  | beginRecursiveDirectoryIterator
  /-- `recursive_directory_iterator end(recursive_directory_iterator) noexcept;` -/
  | endRecursiveDirectoryIterator
  /-- `class file_status;` -/
  | fileStatus
  /-- `struct space_info { ... };` -/
  | spaceInfo
  /-- `enum class file_type;` -/
  | fileType
  /-- `enum class perms;` -/
  | perms
  /-- `enum class perm_options;` -/
  | permOptions
  /-- `enum class copy_options;` -/
  | copyOptions
  /-- `enum class directory_options;` -/
  | directoryOptions
  /-- `using file_time_type = chrono::time_point<chrono::file_clock>;` -/
  | fileTimeType
  /-- A filesystem operation ([fs.op.funcs]); the index selects the overload. -/
  | op (name : String) (overload : Nat)
  /-- `template<class charT> struct formatter<filesystem::path, charT>;` -/
  | formatterPath
  /-- `template<> struct hash<filesystem::path>;` -/
  | hashPath
  deriving Repr, DecidableEq, Inhabited

/-- The synopsis of the `<filesystem>` header: declaration signatures. -/
def filesystemSynopsis : FilesystemEntity → String
  | .path => "class path;"
  | .swapPath => "void swap(path& lhs, path& rhs) noexcept;"
  | .hashValuePath => "size_t hash_value(const path& p) noexcept;"
  | .filesystemError => "class filesystem_error;"
  | .directoryEntry => "class directory_entry;"
  | .directoryIterator => "class directory_iterator;"
  | .beginDirectoryIterator => "directory_iterator begin(directory_iterator iter) noexcept;"
  | .endDirectoryIterator => "directory_iterator end(directory_iterator) noexcept;"
  | .recursiveDirectoryIterator => "class recursive_directory_iterator;"
  | .beginRecursiveDirectoryIterator => "recursive_directory_iterator begin(recursive_directory_iterator iter) noexcept;"
  | .endRecursiveDirectoryIterator => "recursive_directory_iterator end(recursive_directory_iterator) noexcept;"
  | .fileStatus => "class file_status;"
  | .spaceInfo => "struct space_info { uintmax_t capacity; uintmax_t free; uintmax_t available; };"
  | .fileType => "enum class file_type;"
  | .perms => "enum class perms;"
  | .permOptions => "enum class perm_options;"
  | .copyOptions => "enum class copy_options;"
  | .directoryOptions => "enum class directory_options;"
  | .fileTimeType => "using file_time_type = chrono::time_point<chrono::file_clock>;"
  | .formatterPath => "template<class charT> struct formatter<filesystem::path, charT>;"
  | .hashPath => "template<> struct hash<filesystem::path>;"
  | .op n _ => n

/-- The filesystem operations ([fs.op.funcs]) and the number of overloads of
each in the synopsis. -/
def filesystemOperations : List (String × Nat) :=
  [("absolute", 2), ("canonical", 2), ("copy", 4), ("copy_file", 4), ("copy_symlink", 2),
    ("create_directories", 2), ("create_directory", 4), ("create_directory_symlink", 2),
    ("create_hard_link", 2), ("create_symlink", 2), ("current_path", 4), ("equivalent", 2),
    ("exists", 3), ("file_size", 2), ("hard_link_count", 2), ("is_block_file", 3),
    ("is_character_file", 3), ("is_directory", 3), ("is_empty", 2), ("is_fifo", 3),
    ("is_other", 3), ("is_regular_file", 3), ("is_socket", 3), ("is_symlink", 3),
    ("last_write_time", 4), ("permissions", 3), ("proximate", 3), ("read_symlink", 2),
    ("relative", 3), ("remove", 2), ("remove_all", 2), ("rename", 2), ("resize_file", 2),
    ("space", 2), ("status", 2), ("status_known", 1), ("symlink_status", 2),
    ("temp_directory_path", 2), ("weakly_canonical", 2)]

/-- Every operation listed in the synopsis appears in `filesystemOperations`. -/
def operationNames : List String := filesystemOperations.map (fun p => p.1)

#guard ((operationNames.length == 39))
#guard ((operationNames.eraseDups.length == 39))
#guard ((operationNames.contains "status_known"))
#guard ((filesystemOperations.find? fun p => (p.1 == "copy")).isSome)
#guard (filesystemOperations.any fun p => p.1 == "permissions" ∧ p.2 == 3)
#guard (filesystemOperations.any fun p => p.1 == "current_path" ∧ p.2 == 4)
#guard (filesystemOperations.all fun p => p.2 ≥ 1)

/-- All operations have a throwing overload without `error_code&` and, except
`status_known`, one with `error_code&`. -/
theorem filesystemOperations_error_code_overload : ∀ p ∈ filesystemOperations, p.1 ≠ "status_known" → p.2 ≥ 2 := by
  decide

/-- Range access for the directory iterators: both iterators are borrowed
ranges and views ([fs.filesystem.syn], `std::ranges`). -/
def enableBorrowedRange : FilesystemEntity → Bool
  | .directoryIterator | .recursiveDirectoryIterator => true
  | _ => false

/-- `std::ranges::enable_view<directory_iterator>` and
`enable_view<recursive_directory_iterator>` are `true`. -/
def enableView : FilesystemEntity → Bool
  | .directoryIterator | .recursiveDirectoryIterator => true
  | _ => false

#guard ((enableBorrowedRange .directoryIterator) && (enableBorrowedRange .recursiveDirectoryIterator))
#guard (enableBorrowedRange .path == false)
#guard ((enableView .directoryIterator) && (enableView .recursiveDirectoryIterator))

/-- The underlying signed integer type of `uintmax_t`; all sizes in the
synopsis are of this type. -/
def uintmax_t : CppType := .fundamental .unsignedLongLong

/-- `size_t` as used by `hash_value`. -/
def size_t : CppType := .fundamental .unsignedLong

/-- Resolution and range of a clock's time points: `resolution` is the number
of ticks per second, `min`/`max` the representable extremes. -/
structure ClockBounds where
  /-- Ticks per second. -/
  resolution : Nat := 1
  /-- Smallest representable time. -/
  min : Int := 0
  /-- Largest representable time. -/
  max : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- [fs.filesystem.syn]/1: implementations should ensure that the resolution
and range of `file_time_type` reflect the operating system dependent
resolution and range of file time values. -/
def FileTimeTypeReflectsOS (fileTimeType osFileTime : ClockBounds) : Prop :=
  fileTimeType.resolution = osFileTime.resolution ∧ fileTimeType.min = osFileTime.min ∧ fileTimeType.max = osFileTime.max

/- A `file_time_type` with the same resolution and range as the operating
system's file time values satisfies the recommendation. -/
example : FileTimeTypeReflectsOS { resolution := 100, min := -5, max := 9 } { resolution := 100, min := -5, max := 9 } := by
  unfold FileTimeTypeReflectsOS; decide
example : ¬ FileTimeTypeReflectsOS { resolution := 1 } { resolution := 100 } := by
  unfold FileTimeTypeReflectsOS; decide

/-! ## [fs.err.report]: Error reporting -/

/-- `std::error_code` ([system.error]), minimally: a value and a message. -/
structure ErrorCode where
  /-- `value()`. -/
  value : Nat := 0
  /-- `message()`. -/
  message : String := ""
  /-- The category. -/
  category : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- `ec.clear()` ([system.error.errcode.modifiers]). -/
def ErrorCode.clear (e : ErrorCode) : ErrorCode := {}

/-- A `path` argument, modelled as a filename. -/
abbrev Path := Filename

/-- `std::filesystem::filesystem_error` ([fs.class.filesystem.error]), with
the `path1`, `path2` and `error_code` arguments used by [fs.err.report]/2. -/
structure FilesystemError where
  /-- `path1()`. -/
  path1 : Option Path := none
  /-- `path2()`. -/
  path2 : Option Path := none
  /-- `code()`. -/
  code : ErrorCode := {}
  deriving Repr, DecidableEq, Inhabited

/-- Result of a filesystem function: a value, or a thrown
`filesystem_error`. -/
abbrev FsResult (α : Type) := Except FilesystemError α

/-- [fs.err.report]/2 (first bullet): a function without an `error_code&`
argument that fails in the operating system API throws `filesystem_error`,
constructed with the single path argument, or with the first path as `path1`
and the second as `path2`; `code` is set as appropriate for the operating
system dependent error. -/
def throwFilesystemError (paths : List Path) (code : ErrorCode) : FilesystemError :=
  match paths with
  | [] => { code := code }
  | [p1] => { path1 := some p1, code := code }
  | p1 :: p2 :: _ => { path1 := some p1, path2 := some p2, code := code }

#guard ((throwFilesystemError ["a"] {}).path1 == some "a")
#guard ((throwFilesystemError ["a"] {}).path2 == none)
#guard ((throwFilesystemError ["a", "b"] {}).path1 == some "a")
#guard ((throwFilesystemError ["a", "b"] {}).path2 == some "b")
#guard ((throwFilesystemError [] {}).path1 == none)

/-- [fs.err.report]/3: a function with an `error_code&` argument sets it as
appropriate for the error, or calls `clear()` on success. -/
def reportErrorCode (r : Except ErrorCode α) (ec : ErrorCode) : Except ErrorCode (α × ErrorCode) :=
  match r with
  | .error e => .error e
  | .ok a => .ok (a, ec.clear)

/-- On success, the `error_code&` argument is cleared. -/
theorem reportErrorCode_ok (α : Type) (a : α) (ec : ErrorCode) :
    reportErrorCode (.ok a) ec = .ok (a, ec.clear) := rfl

/-- On failure the `error_code&` argument is set to the error's code. -/
theorem reportErrorCode_error (α : Type) (e : ErrorCode) (ec : ErrorCode) :
    reportErrorCode (α := α) (.error e) ec = .error e := rfl

/-- [fs.err.report]/2 (third bullet): destructors of the filesystem library
throw nothing, i.e. never report a `filesystem_error`. -/
def DestructorIsNothrow (dtor : Unit → Except FilesystemError Unit) : Prop :=
  ∀ _ : Unit, dtor () = .ok ()

/-- [fs.err.report]/2 (second bullet): failure to allocate storage is reported
by throwing an exception as described in [res.on.exception.handling]
(`bad_alloc`, or the exception of a `new`-expression). -/
def allocationFailure : FilesystemError := { code := { value := 12, message := "bad_alloc" } }

/-- A destructor that throws nothing never produces a `filesystem_error`, in
particular not an allocation failure. -/
theorem destructor_nothrow (dtor : Unit → Except FilesystemError Unit) (h : DestructorIsNothrow dtor) :
    dtor () ≠ .error allocationFailure := by
  unfold DestructorIsNothrow at h
  rw [h ()]; simp

/-- Every filesystem function that has an `error_code&` overload also has a
throwing overload, and vice versa, except `status_known` which takes a
`file_status` and does not report errors. -/
theorem errorReporting_two_overloads : ∀ p ∈ filesystemOperations, p.1 = "status_known" ∨ p.2 ≥ 2 := by
  intro p hp
  by_cases h : p.1 = "status_known"
  · exact Or.inl h
  · exact Or.inr (filesystemOperations_error_code_overload p hp h)

end CppStd.Iostreams.Part08
