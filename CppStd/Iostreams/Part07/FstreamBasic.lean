import CppStd.Iostreams.Part07.SpanStreams

/-!
# [file.streams]: shared vocabulary for file-based streams — header synopsis,
native handles, the state of `basic_filebuf`, the C standard file interface
and Table [filebuf.open.modes].
-/

namespace CppStd.Iostreams.Part07

/-! ## [fstream.syn] Header `<fstream>` synopsis -/

/-- The declarations of header `<fstream>` ([fstream.syn]), in order: four
class templates, four `swap` functions and eight aliases. -/
def fstreamSynopsis : List (DeclKind × String) :=
  [(.classTemplate, "basic_filebuf"), (.swapFunction, "swap<basic_filebuf>"),
   (.alias, "filebuf"), (.alias, "wfilebuf"),
   (.classTemplate, "basic_ifstream"), (.swapFunction, "swap<basic_ifstream>"),
   (.alias, "ifstream"), (.alias, "wifstream"),
   (.classTemplate, "basic_ofstream"), (.swapFunction, "swap<basic_ofstream>"),
   (.alias, "ofstream"), (.alias, "wofstream"),
   (.classTemplate, "basic_fstream"), (.swapFunction, "swap<basic_fstream>"),
   (.alias, "fstream"), (.alias, "wfstream")]

/-- [fstream.syn]/1: the header defines four class templates and eight types
that associate stream buffers with files and assist reading and writing
files. -/
theorem fstreamSynopsis_counts :
    (fstreamSynopsis.filter fun d => d.1 == DeclKind.classTemplate).length = 4 ∧
      (fstreamSynopsis.filter fun d => d.1 == DeclKind.alias).length = 8 ∧
      (fstreamSynopsis.filter fun d => d.1 == DeclKind.swapFunction).length = 4 := by
  decide

/-- The target of each alias of [fstream.syn]: `C<char>` or `C<wchar_t>`. -/
def fstreamAliasTarget : String → Option String
  | "filebuf" => some "basic_filebuf<char>"
  | "wfilebuf" => some "basic_filebuf<wchar_t>"
  | "ifstream" => some "basic_ifstream<char>"
  | "wifstream" => some "basic_ifstream<wchar_t>"
  | "ofstream" => some "basic_ofstream<char>"
  | "wofstream" => some "basic_ofstream<wchar_t>"
  | "fstream" => some "basic_fstream<char>"
  | "wfstream" => some "basic_fstream<wchar_t>"
  | _ => none

#guard fstreamAliasTarget "filebuf" == some "basic_filebuf<char>"
#guard fstreamAliasTarget "wfstream" == some "basic_fstream<wchar_t>"

/-- [fstream.syn]/3: member functions taking `const filesystem::path::value_type*`
are only provided on systems where `filesystem::path::value_type` is not
`char`. -/
structure FileSystemPath where
  /-- The type `filesystem::path::value_type` ([fs.class.path]). -/
  ValueType : Type
  /-- Whether `value_type` is `char`; if so, the `value_type*` overloads
  coincide with the `const char*` ones and are not provided. -/
  isChar : Bool

/-- [fstream.syn]/3: whether the `const filesystem::path::value_type*`
overloads are provided. -/
def FileSystemPath.providesValueTypeOverloads (fs : FileSystemPath) : Bool := !fs.isChar

/-- The systems of the note: `value_type` is `wchar_t` on Windows-like
systems, `char` on POSIX-like ones. -/
def posixPath : FileSystemPath where
  ValueType := Char
  isChar := true

def windowsPath : FileSystemPath where
  ValueType := Char -- stands for `wchar_t`
  isChar := false

#guard posixPath.providesValueTypeOverloads = false
#guard windowsPath.providesValueTypeOverloads = true

/-! ## [file.native] Native handles -/

/-- The constraints [file.native]/2 places on the type
`native_handle_type`: it is trivially copyable and models
`std::semiregular` ([concepts.object]); in a total language every type is
movable and copyable, so the content is default constructibility, together
with the copying operation itself. -/
structure NativeHandleType (H : Type) extends Inhabited H where
  /-- Copying a handle value; trivially copyable ([file.native]/2) means the
  copy has the same value, which the default (identity) records. -/
  copy : H → H := fun h => h

/-- POSIX: `native_handle_type` is `int` ([file.native]/2 note). -/
def posixNativeHandle : NativeHandleType Int := ⟨⟨0⟩, fun h => h⟩

/-- Windows: `native_handle_type` is `HANDLE`, modelled as an address. -/
def windowsNativeHandle : NativeHandleType Nat := ⟨⟨0⟩, fun h => h⟩

@[simp] theorem posixNativeHandle_copy (h : Int) : posixNativeHandle.copy h = h := rfl
@[simp] theorem windowsNativeHandle_copy (h : Nat) : windowsNativeHandle.copy h = h := rfl

/-- Which classes of [file.streams] have a `native_handle_type` member
([file.native]/1). -/
def classesWithNativeHandle : List String :=
  ["basic_filebuf", "basic_ifstream", "basic_ofstream", "basic_fstream"]

#guard classesWithNativeHandle.length = 4

/-! ## [filebuf.general]: the state of `basic_filebuf` -/

/-- Which virtual function of [filebuf.virtuals] was called last on the
object; `close()` consults it ([filebuf.members]/7). -/
inductive LastOp where
  /-- No such call since construction or opening. -/
  | none
  | underflow
  | overflow
  | seekoff
  | seekpos
  deriving DecidableEq, Repr

/-- The state of `basic_filebuf<charT, traits>` ([filebuf.general]/1): the
`basic_streambuf` sequences and locale, the open file (modelled by its
native handle; `none` when not open), the open mode passed to the last
`open()`, the last virtual function called and whether the stream is
unbuffered ([filebuf.virtuals] `setbuf`). -/
structure FileBufState (H : Type) extends StreamBufState where
  /-- The associated file while open; `fclose` sets it to `none`. -/
  file : Option H := none
  /-- `om`: the open mode passed to the last call to `open()`. -/
  om : OpenMode := OpenMode.zero
  /-- The last virtual member function called on `*this`. -/
  lastOp : LastOp := LastOp.none
  /-- `true` after `setbuf(0, 0)` before any I/O. -/
  unbuffered : Bool := false
  deriving DecidableEq, Repr

/-- [filebuf.cons]/1 postcondition: `is_open() == false` after the default
constructor. -/
def FileBufState.init (H : Type) : FileBufState H := {}

namespace FileBufState

/-- `bool is_open() const` ([filebuf.members]/1): `true` if a previous call
to `open` succeeded and there has been no intervening call to `close`. -/
def isOpen (st : FileBufState H) : Bool := st.file.isSome

@[simp] theorem isOpen_init (H : Type) : (FileBufState.init H).isOpen = false := rfl

/-- `basic_streambuf::swap(rhs)` plus the state of `basic_filebuf`:
exchanges everything ([filebuf.assign]/2). -/
def swap (a b : FileBufState H) : FileBufState H × FileBufState H := (b, a)

@[simp] theorem swap_swap (a b : FileBufState H) : ((a.swap b).1.swap (a.swap b).2) = (a, b) := by
  simp [swap]

end FileBufState

/-! ## [cstdio]: the C standard file interface used by [filebuf] -/

/-- The operations of the C standard library ([cstdio], referenced by
[filebuf.members] and [filebuf.virtuals]) as parameters: `W` is the state
of the file system, `H` the handle type. A failure is a `false` or `none`
result, as in C. -/
structure CStdio (W H : Type) where
  /-- `fopen(s, mode)`: a null pointer (failure) is `none`. -/
  fopen : W → List Char → String → Option (H × W)
  /-- `fclose(file)`: returns nonzero on failure. -/
  fclose : W → H → Bool × W
  /-- `fseek(file, offset, whence)`: returns nonzero on failure. -/
  fseek : W → H → Int → SeekDir → Bool × W
  /-- `fflush(file)`. -/
  fflush : W → H → Bool × W
  /-- Writing an extern byte sequence to the file; `false` when output
  fails. -/
  fwrite : W → H → List Char → Bool × W
  /-- Reading up to `n` extern bytes from the file. -/
  fread : W → H → Nat → List Char × W

/-! ## Table [filebuf.open.modes]: file open modes -/

/-- Table [filebuf.open.modes]: the `ios_base` flag combination (without
`ate`) and its `stdio` equivalent. -/
def openModeTable : List (OpenMode × String) :=
  [({ out := true }, "w"),
   ({ out := true, noreplace := true }, "wx"),
   ({ out := true, trunc := true }, "w"),
   ({ out := true, trunc := true, noreplace := true }, "wx"),
   ({ out := true, app := true }, "a"),
   ({ app := true }, "a"),
   ({ «in» := true }, "r"),
   ({ «in» := true, out := true }, "r+"),
   ({ «in» := true, out := true, trunc := true }, "w+"),
   ({ «in» := true, out := true, trunc := true, noreplace := true }, "w+x"),
   ({ «in» := true, out := true, app := true }, "a+"),
   ({ «in» := true, app := true }, "a+"),
   ({ out := true, binary := true }, "wb"),
   ({ out := true, noreplace := true, binary := true }, "wbx"),
   ({ out := true, trunc := true, binary := true }, "wb"),
   ({ out := true, trunc := true, noreplace := true, binary := true }, "wbx"),
   ({ out := true, app := true, binary := true }, "ab"),
   ({ app := true, binary := true }, "ab"),
   ({ «in» := true, binary := true }, "rb"),
   ({ «in» := true, out := true, binary := true }, "r+b"),
   ({ «in» := true, out := true, trunc := true, binary := true }, "w+b"),
   ({ «in» := true, out := true, trunc := true, noreplace := true, binary := true }, "w+bx"),
   ({ «in» := true, out := true, app := true, binary := true }, "a+b"),
   ({ «in» := true, app := true, binary := true }, "a+b")]

#guard openModeTable.length = 24

/-- Every row's flag combination leaves `ate` unset. -/
theorem openModeTable_no_ate (r : OpenMode × String) (h : r ∈ openModeTable) : r.1.ate = false := by
  have : openModeTable.map (fun r => r.1.ate) = List.replicate 24 false := by decide
  have h2 := List.mem_map_of_mem (f := fun r : OpenMode × String => r.1.ate) h
  simp only [this, List.mem_replicate] at h2
  exact h2.2

/-- The second argument of `fopen` for a mode ([filebuf.members]/2):
determined from `mode & ~ios_base::ate` as indicated in Table
[filebuf.open.modes]; `none` when `mode` is not a combination of flags shown
in the table, in which case the open fails. -/
def stdioMode (mode : OpenMode) : Option String :=
  ((openModeTable.filter fun r => r.1 == mode.withoutAte).map Prod.snd).head?

/-- `stdioMode` depends on `mode & ~ios_base::ate` only. -/
theorem stdioMode_withoutAte (mode : OpenMode) : stdioMode mode = stdioMode mode.withoutAte := by
  unfold stdioMode
  rw [OpenMode.withoutAte_withoutAte]

/-- A mode is in the table iff it has a `stdio` equivalent. -/
theorem stdioMode_eq_none_iff (mode : OpenMode) :
    stdioMode mode = none ↔ mode.withoutAte ∉ openModeTable.map Prod.fst := by
  simp [stdioMode]
  constructor
  · intro h x hx
    exact h _ x hx rfl
  · intro h a b hab ha
    exact h b (ha ▸ hab)

/-- Every row of the table is honored: the first matching row is the row
itself (checked for all 24 rows). -/
theorem openModeTable_honored :
    openModeTable.all (fun r => stdioMode r.1 == some r.2) = true := by
  decide

/-- Every row of the table is honored. -/
theorem stdioMode_of_mem (m : OpenMode) (s : String) (h : (m, s) ∈ openModeTable) :
    stdioMode m = some s := by
  have := List.all_eq_true.1 openModeTable_honored (m, s) h
  simp only [beq_iff_eq] at this
  exact this

/- Table [filebuf.open.modes] is not injective: `out` and `out | trunc`
both map to `"w"`, so the `trunc` flag is absorbed by the `stdio` mode. -/
theorem stdioMode_out_trunc :
    stdioMode { out := true } = some "w" ∧ stdioMode { out := true, trunc := true } = some "w" := by
  decide

/-- A mode with a flag combination absent from the table, e.g. `app | trunc`,
makes the open fail. -/
theorem stdioMode_app_trunc : stdioMode { app := true, trunc := true } = none := by
  decide

/-- The binary flag selects the `b` variants. -/
theorem stdioMode_binary_in : stdioMode { «in» := true, binary := true } = some "rb" := by decide
theorem stdioMode_in : stdioMode { «in» := true } = some "r" := by decide
theorem stdioMode_ate_ignored : stdioMode { «in» := true, ate := true } = some "r" := by decide

end CppStd.Iostreams.Part07
