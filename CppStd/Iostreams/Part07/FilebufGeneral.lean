import CppStd.Iostreams.Part07.Fstreams

/-!
# Gap coverage for [fstream.syn]/1–2, [filebuf.general]/2–3 and [filebuf.cons]/3–5:
the purpose of header `<fstream>`, the note on `basic_filebuf` as a byte
source/sink with multibyte conversion, the C `FILE` restrictions on reading,
writing and the joint file position, the postconditions of the move
constructor and the destructor.
-/

namespace CppStd.Iostreams.Part07

/-! ## [fstream.syn]/1: the purpose of header `<fstream>` -/

/-- The four class templates of header `<fstream>` ([fstream.syn]/2). -/
inductive FstreamEntity where
  /-- `basic_filebuf<charT, traits>`. -/
  | filebuf
  /-- `basic_ifstream<charT, traits>`. -/
  | ifstream
  /-- `basic_ofstream<charT, traits>`. -/
  | ofstream
  /-- `basic_fstream<charT, traits>`. -/
  | fstream
  deriving DecidableEq, Repr

/-- What [fstream.syn]/1 says of the header's contents: the entities
associate stream buffers with files and assist reading and writing files. -/
structure FstreamEntityDesc where
  /-- `true` for `basic_filebuf` itself, which associates its input and
  output sequences with a file ([filebuf.general]/1). -/
  isStreamBuffer : Bool
  /-- The entity associates a `basic_filebuf` (its own `sb`, or itself)
  with a file. -/
  associatesBufferWithFile : Bool
  /-- The entity assists reading files: a stream whose base class has
  input operations, or the buffer itself. -/
  assistsReading : Bool
  /-- The entity assists writing files: a stream whose base class has
  output operations, or the buffer itself. -/
  assistsWriting : Bool
  deriving DecidableEq, Repr

/-- The description of each class template of the header ([fstream.syn]/1):
`basic_filebuf` is the stream buffer associated with a file, `basic_ifstream`
assists reading only, `basic_ofstream` writing only, `basic_fstream` both. -/
def fstreamEntityTable : List (FstreamEntity × FstreamEntityDesc) :=
  [(.filebuf, ⟨true, true, true, true⟩),
   (.ifstream, ⟨false, true, true, false⟩),
   (.ofstream, ⟨false, true, false, true⟩),
   (.fstream, ⟨false, true, true, true⟩)]

/-- The description of a class template of the header, by cases. -/
def fstreamEntityDesc : FstreamEntity → FstreamEntityDesc
  | .filebuf => ⟨true, true, true, true⟩
  | .ifstream => ⟨false, true, true, false⟩
  | .ofstream => ⟨false, true, false, true⟩
  | .fstream => ⟨false, true, true, true⟩

/-- The table lists the description of every class template, and nothing
else: it is the graph of `fstreamEntityDesc`. -/
theorem fstreamEntityTable_eq (e : FstreamEntity) (d : FstreamEntityDesc) :
    (e, d) ∈ fstreamEntityTable ↔ d = fstreamEntityDesc e := by
  cases e <;> cases d <;> decide +revert

/-- Every class template of the header is described exactly once. -/
theorem fstreamEntityTable_complete (e : FstreamEntity) :
    (fstreamEntityTable.filter fun r => r.1 == e).length = 1 := by
  cases e <;> decide

/-- The class template an alias of the header names ([fstream.syn]/2). -/
def fstreamAliasEntity : String → Option FstreamEntity
  | "filebuf" | "wfilebuf" => some .filebuf
  | "ifstream" | "wifstream" => some .ifstream
  | "ofstream" | "wofstream" => some .ofstream
  | "fstream" | "wfstream" => some .fstream
  | _ => none

/-- Every alias names one of the four class templates (eight aliases, two
per template: `C<char>` and `C<wchar_t>`). -/
theorem fstreamAliasEntity_total :
    fstreamSynopsis.all (fun d =>
      d.1 != DeclKind.alias || (fstreamAliasEntity d.2).isSome) = true := by
  decide

/-- The class template each alias of the header instantiates, with the
character type (`char` or `wchar_t`) substituted for `charT`. -/
def FstreamEntity.templateName : FstreamEntity → String → String
  | .filebuf, "char" => "basic_filebuf<char>"
  | .filebuf, _ => "basic_filebuf<wchar_t>"
  | .ifstream, "char" => "basic_ifstream<char>"
  | .ifstream, _ => "basic_ifstream<wchar_t>"
  | .ofstream, "char" => "basic_ofstream<char>"
  | .ofstream, _ => "basic_ofstream<wchar_t>"
  | .fstream, "char" => "basic_fstream<char>"
  | .fstream, _ => "basic_fstream<wchar_t>"

/-- The character type of an alias: `wchar_t` for the `w`-prefixed
aliases, `char` otherwise. -/
def fstreamAliasCharType : String → String
  | "wfilebuf" | "wifstream" | "wofstream" | "wfstream" => "wchar_t"
  | _ => "char"

/-- Every alias of the header agrees with `fstreamAliasTarget` ([fstream.syn]/2):
its target is the class template named by `fstreamAliasEntity`, instantiated
with the alias's character type. -/
theorem fstreamAliasEntity_target :
    fstreamSynopsis.all (fun d =>
      d.1 == DeclKind.alias →
        fstreamAliasTarget d.2 =
          (fstreamAliasEntity d.2).map (fun e => e.templateName (fstreamAliasCharType d.2))) = true := by
  decide

/-- [fstream.syn]/1: every entity of the header associates a stream buffer
with a file. -/
theorem fstreamEntityTable_all_associate :
    fstreamEntityTable.all (fun r => r.2.associatesBufferWithFile) = true := by
  decide

/-- [fstream.syn]/1: three class templates assist reading (`basic_filebuf`,
`basic_ifstream`, `basic_fstream`) and three assist writing (`basic_filebuf`,
`basic_ofstream`, `basic_fstream`); two assist both, and `basic_filebuf` is
the only stream buffer. -/
theorem fstreamEntityTable_reading_writing :
    (fstreamEntityTable.filter fun r => r.2.assistsReading).length = 3 ∧
      (fstreamEntityTable.filter fun r => r.2.assistsWriting).length = 3 ∧
      (fstreamEntityTable.filter fun r => r.2.assistsReading && r.2.assistsWriting).length = 2 ∧
      (fstreamEntityTable.filter fun r => r.2.isStreamBuffer).length = 1 := by
  decide

/-- Exactly `basic_filebuf` is the stream buffer; the other entities are
streams that assist reading and writing as described. -/
theorem fstreamEntityDesc_isStreamBuffer (e : FstreamEntity) :
    (fstreamEntityDesc e).isStreamBuffer = true ↔ e = .filebuf := by
  cases e <;> simp [fstreamEntityDesc]

theorem fstreamEntityDesc_assists (e : FstreamEntity) :
    (fstreamEntityDesc e).assistsReading = true ↔ e ≠ .ofstream := by
  cases e <;> simp [fstreamEntityDesc]

theorem fstreamEntityDesc_assistsWriting (e : FstreamEntity) :
    (fstreamEntityDesc e).assistsWriting = true ↔ e = .filebuf ∨ e = .ofstream ∨ e = .fstream := by
  cases e <;> simp [fstreamEntityDesc]

/-- Which operations the base class of a file stream offers:
`basic_istream` has input operations only, `basic_ostream` output
operations only, `basic_iostream` both ([istream], [ostream], [iostream]). -/
def baseClassSupports : String → Bool × Bool
  | "basic_istream<charT, traits>" => (true, false)
  | "basic_ostream<charT, traits>" => (false, true)
  | "basic_iostream<charT, traits>" => (true, true)
  | _ => (false, false)

/-- The file stream classes of the model ([ifstream], [ofstream],
[fstream]) hold their `basic_filebuf` as the exposition-only `sb` and hand
their `open()`/`close()` to it: that is how they associate a stream buffer
with a file. -/
theorem FStream_associatesBuffer (k : FStreamKind) (s : FStream k α H) :
    s.rdbuf = (s.sb, s.addr) := rfl

/-- Each file stream kind of the model is one of the header's stream
entities (the buffer is `basic_filebuf`). -/
def FStreamKind.entity : FStreamKind → FstreamEntity
  | .ifstream => .ifstream
  | .ofstream => .ofstream
  | .fstream => .fstream

/-- The stream kinds are described by the table, as streams that are not
stream buffers themselves. -/
theorem FStreamKind_entity_desc (k : FStreamKind) (d : FstreamEntityDesc)
    (h : (k.entity, d) ∈ fstreamEntityTable) : d.isStreamBuffer = false := by
  rw [fstreamEntityTable_eq] at h
  cases k <;> subst h <;> simp [FStreamKind.entity, fstreamEntityDesc]

/-- The description of a file stream class is read off its base class
([ifstream.general]/1, [ofstream.general]/1, [fstream.general]/1): a stream
assists reading iff its base class has input operations, and writing iff it
has output operations. -/
theorem FStreamKind_entity_desc_assists (k : FStreamKind) :
    (baseClassSupports k.baseClass).1 = (fstreamEntityDesc k.entity).assistsReading ∧
      (baseClassSupports k.baseClass).2 = (fstreamEntityDesc k.entity).assistsWriting := by
  cases k <;> simp [FStreamKind.entity, fstreamEntityDesc, FStreamKind.baseClass, baseClassSupports]

/-! ## [fstream.syn]/2 (note): the file as a source or sink of bytes -/

/-- A codecvt whose encoding is two bytes per character ([locale.codecvt]):
the file holds pairs of bytes and `basic_filebuf` turns each pair into one
wide character. -/
def Codecvt.wide2 : Codecvt Nat Unit where
  encoding := 2
  inConv := fun bytes _ =>
    match bytes with
    | [] => (CodecvtResult.ok, 0, [])
    | [b1, b2] => (CodecvtResult.ok, 2, [b1.toNat * 256 + b2.toNat])
    | _ => (CodecvtResult.error, 0, [])
  outConv := fun cs _ =>
    match cs with
    | [] => (CodecvtResult.ok, 0, [])
    | [c] => (CodecvtResult.ok, 1, [Char.ofNat (c / 256), Char.ofNat (c % 256)])
    | _ => (CodecvtResult.error, 0, [])
  unshift := fun _ => none
  posOf := fun _ _ => ⟨0, ()⟩
  stateAfter := fun _ => ()

#guard Codecvt.wide2.encoding = 2
/- Two extern bytes become one intern character. -/
#guard Codecvt.wide2.inConv [Char.ofNat 1, Char.ofNat 2] 1 = (CodecvtResult.ok, 2, [258])
/- One intern character becomes two extern bytes. -/
#guard Codecvt.wide2.outConv [258] 2 = (CodecvtResult.ok, 1, [Char.ofNat 1, Char.ofNat 2])

/-- With the two-byte facet every character consumed or produced accounts
for exactly two extern bytes: the file holds a multibyte sequence although
the sequences controlled by the stream buffer hold wide characters. -/
theorem Codecvt.wide2_in_bytes_per_char (bytes : List Char) (cap n : Nat) (out : List Nat)
    (h : Codecvt.wide2.inConv bytes cap = (CodecvtResult.ok, n, out)) : n = 2 * out.length := by
  cases bytes with
  | nil => simp_all [Codecvt.wide2] <;> (rcases h with ⟨rfl, rfl⟩; simp)
  | cons b1 rest =>
    cases rest with
    | nil => simp [Codecvt.wide2] at h
    | cons b2 rest =>
      cases rest with
      | nil => simp_all [Codecvt.wide2] <;> (rcases h with ⟨rfl, rfl⟩; simp)
      | cons _ _ => simp [Codecvt.wide2] at h

theorem Codecvt.wide2_out_bytes_per_char (cs : List Nat) (cap n : Nat) (bytes : List Char)
    (h : Codecvt.wide2.outConv cs cap = (CodecvtResult.ok, n, bytes)) : n * 2 = bytes.length := by
  cases cs with
  | nil => simp_all [Codecvt.wide2] <;> (rcases h with ⟨rfl, rfl⟩; simp)
  | cons c rest =>
    cases rest with
    | nil => simp_all [Codecvt.wide2] <;> (rcases h with ⟨rfl, rfl⟩; simp)
    | cons _ _ => simp [Codecvt.wide2] at h

/-- With the identity facet (`charT` = `char`) a character is one byte:
whatever the character type, the file is a source or sink of bytes and the
facet decides how bytes and characters correspond. -/
theorem Codecvt.identity_bytes_per_char (bytes : List Char) (cap n : Nat) (out : List Char)
    (h : Codecvt.identity.inConv bytes cap = (CodecvtResult.ok, n, out)) :
    n = out.length := by
  simp [Codecvt.identity] at h
  split at h <;> simp_all

/-! ## [filebuf.general]/2–3: the C `FILE` restrictions -/

/-- The file is open for reading: open, with `ios_base::in` in the mode
passed to `open()` (the mode `fopen` received, Table [filebuf.open.modes]). -/
def FileBufState.openForReading (st : FileBufState H) : Bool := st.isOpen && st.om.«in»

/-- The file is open for writing: open, with `ios_base::out` or `ios_base::app`
in the mode (the `stdio` modes `w`, `a`, `r+`, … all permit writing). -/
def FileBufState.openForWriting (st : FileBufState H) : Bool := st.isOpen && (st.om.out || st.om.app)

/-- Every row of Table [filebuf.open.modes] permits reading (`in`) or
writing (`out` or `app`): a file opened with such a mode is open for reading
or for writing. -/
theorem openModeTable_in_or_out (r : OpenMode × String) (h : r ∈ openModeTable) :
    r.1.«in» = true ∨ r.1.out = true ∨ r.1.app = true := by
  have ht : openModeTable.all (fun r => r.1.«in» || r.1.out || r.1.app) = true := by decide
  have := List.all_eq_true.mp ht r h
  simpa [or_assoc] using this

/-- After a successful `open()` the file is open for reading iff `mode` has
`in`, and for writing iff `mode` has `out`. -/
theorem openSuccessState_openFor (f : Filebuf α H) (h : H) (mode : OpenMode) :
    (Filebuf.openSuccessState f h mode).openForReading = mode.«in» ∧
      (Filebuf.openSuccessState f h mode).openForWriting = (mode.out || mode.app) := by
  simp [Filebuf.openSuccessState, FileBufState.openForReading, FileBufState.openForWriting, FileBufState.isOpen]

/-- Not open: neither reading nor writing. -/
theorem openForReading_not_open (st : FileBufState H) (h : st.isOpen = false) :
    st.openForReading = false ∧ st.openForWriting = false := by
  simp [FileBufState.openForReading, FileBufState.openForWriting, h]

/-- A closed file is never open for reading. -/
@[simp] theorem openForReading_init (H : Type) : (FileBufState.init H).openForReading = false := by
  simp [FileBufState.openForReading]

/-- Reading from the file of a `basic_filebuf` under the C `FILE`
restrictions ([filebuf.general]/2–3): if the file is not open for reading,
the input sequence cannot be read — nothing is read and the file system is
untouched; otherwise up to `n` extern bytes are read with `fread`. The
handle is the object's own file, so the position advanced is the one
position of that file. -/
def FileBufState.readInput (cs : CStdio W H) (st : FileBufState H) (w : W) (n : Nat) :
    Option (List Char × FileBufState H × W) :=
  if st.openForReading then
    match st.file with
    | some h => let r := cs.fread w h n; some (r.1, st, r.2)
    | none => none
  else none

/-- Writing to the file: if the file is not open for writing, the output
sequence cannot be written — nothing is written and the file system is
untouched; otherwise the extern bytes are written with `fwrite`. -/
def FileBufState.writeOutput (cs : CStdio W H) (st : FileBufState H) (w : W) (bs : List Char) :
    Option (Bool × FileBufState H × W) :=
  if st.openForWriting then
    match st.file with
    | some h => let r := cs.fwrite w h bs; some (r.1, st, r.2)
    | none => none
  else none

/-- [filebuf.general]/3, first bullet: if the file is not open for reading,
the input sequence cannot be read. -/
theorem readInput_of_not_openForReading (cs : CStdio W H) (st : FileBufState H) (w : W) (n : Nat)
    (h : st.openForReading = false) : st.readInput cs w n = none := by
  simp [FileBufState.readInput, h]

/-- [filebuf.general]/3, second bullet: if the file is not open for writing,
the output sequence cannot be written. -/
theorem writeOutput_of_not_openForWriting (cs : CStdio W H) (st : FileBufState H) (w : W)
    (bs : List Char) (h : st.openForWriting = false) : st.writeOutput cs w bs = none := by
  simp [FileBufState.writeOutput, h]

/-- Conversely, with a file open for reading, `fread` is performed on the
object's handle. -/
theorem readInput_openForReading (cs : CStdio W H) (st : FileBufState H) (w : W) (n : Nat)
    (h : st.openForReading = true) (hf : st.file = some h') :
    st.readInput cs w n = some ((cs.fread w h' n).1, st, (cs.fread w h' n).2) := by
  simp [FileBufState.readInput, h, hf]

/-- With a file open for writing, `fwrite` is performed on the object's
handle. -/
theorem writeOutput_openForWriting (cs : CStdio W H) (st : FileBufState H) (w : W) (bs : List Char)
    (h : st.openForWriting = true) (hf : st.file = some h') :
    st.writeOutput cs w bs = some ((cs.fwrite w h' bs).1, st, (cs.fwrite w h' bs).2) := by
  simp [FileBufState.writeOutput, h, hf]

/-- A successful read leaves the stream buffer's own state unchanged (the
characters are only in the result, to be placed in the input sequence). -/
theorem readInput_state (cs : CStdio W H) (st : FileBufState H) (w : W) (n : Nat)
    (r : List Char × FileBufState H × W) (h : st.readInput cs w n = some r) : r.2.1 = st := by
  simp only [FileBufState.readInput] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      cases h
      rfl
    · simp at h
  · simp at h

/-- A write leaves the stream buffer's own state unchanged. -/
theorem writeOutput_state (cs : CStdio W H) (st : FileBufState H) (w : W) (bs : List Char)
    (r : Bool × FileBufState H × W) (h : st.writeOutput cs w bs = some r) : r.2.1 = st := by
  simp only [FileBufState.writeOutput] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      cases h
      rfl
    · simp at h
  · simp at h

/-- The one file position of the C `FILE` ([filebuf.general]/3, third
bullet): each open handle `h` has a single position in the file system
state, and reading, writing and seeking all move that one position. -/
structure CFilePositions (cs : CStdio W H) where
  /-- The length of the file of handle `h`. -/
  size : W → H → Int
  /-- The file position of handle `h`: the position of both the input and
  the output sequence. -/
  pos : W → H → Int
  /-- `fread` of `n` bytes advances the position by the number of bytes
  read. -/
  fread_moves : ∀ w h n, let r := cs.fread w h n; pos r.2 h = pos w h + (r.1.length : Int)
  /-- A successful `fwrite` advances the position by the number of bytes
  written. -/
  fwrite_moves : ∀ w h bs, (cs.fwrite w h bs).1 = true →
      pos (cs.fwrite w h bs).2 h = pos w h + (bs.length : Int)
  /-- `fseek(h, off, SEEK_SET)` positions at `off`. -/
  fseek_beg : ∀ w h off w', cs.fseek w h off SeekDir.beg = (true, w') → pos w' h = off
  /-- `fseek(h, off, SEEK_CUR)` positions at `off` relative to the current
  position. -/
  fseek_cur : ∀ w h off w', cs.fseek w h off SeekDir.cur = (true, w') → pos w' h = pos w h + off
  /-- `fseek(h, off, SEEK_END)` positions at `off` relative to the end. -/
  fseek_end : ∀ w h off w', cs.fseek w h off SeekDir.end = (true, w') → pos w' h = size w' h + off

/-- A read followed by a write on the same file continues from where the
read ended: the two sequences share one position. -/
theorem CFilePositions_read_then_write (cs : CStdio W H) (p : CFilePositions cs) (w : W) (h : H) (n : Nat)
    (bs : List Char) (hok : (cs.fwrite (cs.fread w h n).2 h bs).1 = true) :
    p.pos (cs.fwrite (cs.fread w h n).2 h bs).2 h = p.pos w h + ((cs.fread w h n).1.length : Int) + (bs.length : Int) := by
  rw [p.fwrite_moves _ _ _ hok, p.fread_moves]

/-- A write followed by a read on the same file likewise continues from the
end of the written bytes. -/
theorem CFilePositions_write_then_read (cs : CStdio W H) (p : CFilePositions cs) (w : W) (h : H) (n : Nat)
    (bs : List Char) (hok : (cs.fwrite w h bs).1 = true) :
    p.pos (cs.fread (cs.fwrite w h bs).2 h n).2 h = p.pos w h + (bs.length : Int) + ((cs.fread (cs.fwrite w h bs).2 h n).1.length : Int) := by
  rw [p.fread_moves, p.fwrite_moves _ _ _ hok]

/-- A seek moves the position for both the next read and the next write:
after `fseek(h, off, SEEK_SET)` a read of `k` bytes and a write of `m`
bytes each start at `off`, whatever was read or written before. -/
theorem CFilePositions_seek_then_read (cs : CStdio W H) (p : CFilePositions cs) (w : W) (h : H) (off : Int) (n : Nat)
    (w' : W) (hs : cs.fseek w h off SeekDir.beg = (true, w')) (k : Nat)
    (hk : (cs.fread w' h n).1.length = k) :
    p.pos (cs.fread w' h n).2 h = off + (k : Int) := by
  rw [p.fread_moves, p.fseek_beg w h off w' hs, hk]

theorem CFilePositions_seek_then_write (cs : CStdio W H) (p : CFilePositions cs) (w : W) (h : H) (off : Int) (bs : List Char)
    (w' : W) (hs : cs.fseek w h off SeekDir.beg = (true, w'))
    (hok : (cs.fwrite w' h bs).1 = true) :
    p.pos (cs.fwrite w' h bs).2 h = off + (bs.length : Int) := by
  rw [p.fwrite_moves _ _ _ hok, p.fseek_beg w h off w' hs]

/-- The joint position through the gated operations: a permitted read of
`k` bytes followed by a permitted write of `m` bytes moves the one
position of the object's file by `k + m`. -/
theorem readInput_then_writeOutput_joint (cs : CStdio W H) (p : CFilePositions cs)
    (st : FileBufState H) (w : W) (n : Nat) (bs : List Char)
    (hr : st.openForReading = true) (hw : st.openForWriting = true) (hf : st.file = some h)
    (r : List Char × FileBufState H × W) (h1 : st.readInput cs w n = some r)
    (r' : Bool × FileBufState H × W) (h2 : st.writeOutput cs r.2.2 bs = some r')
    (hok : (cs.fwrite r.2.2 h bs).1 = true) :
    p.pos r'.2.2 h = p.pos w h + (r.1.length : Int) + (bs.length : Int) := by
  rw [readInput_openForReading cs st w n hr hf] at h1
  simp only [Option.some.injEq] at h1
  obtain ⟨rfl, -, rfl⟩ := h1
  rw [writeOutput_openForWriting cs st _ bs hw hf] at h2
  simp only [Option.some.injEq] at h2
  obtain ⟨-, -, rfl⟩ := h2
  exact CFilePositions_read_then_write cs p w h n bs hok

/-! ## [filebuf.cons]/3–4: the move constructor -/

/-- `egptr() - eback()` / `epptr() - pbase()`. -/
def Area.extent (a : Area) : Nat := Ptr.diff a.finish a.begin

@[simp] theorem Area.extent_null : Area.extent Area.null = 0 := rfl

/-- The two sequences use separate buffers: every non-null pointer of `x`
differs from the corresponding pointer of `y`. -/
def Area.separateFrom (x y : Area) : Prop :=
  (x.begin.isSome = true → x.begin ≠ y.begin) ∧ (x.next.isSome = true → x.next ≠ y.next) ∧
    (x.finish.isSome = true → x.finish ≠ y.finish)

theorem Area.separateFrom_of_null_left (y : Area) : Area.null.separateFrom y := by
  simp [Area.separateFrom, Area.null]

theorem Area.separateFrom_of_null_right (x : Area) : x.separateFrom Area.null := by
  simp only [Area.separateFrom, Area.null]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · intro e
    rw [e] at h
    simp at h
  · intro e
    rw [e] at h
    simp at h
  · intro e
    rw [e] at h
    simp at h

/-- [filebuf.cons]/4 (ensures) together with the effects of /3 that fix
the file and the copied state: `this` is open iff `rhs_p` was, `rhs_a` is
closed, the five differences are those of `rhs_p`, the sequences of `this`
and `rhs_a` are separate, `this` references the file `rhs_p` did and has
the open mode, locale and other state of `rhs_p`. -/
def FilebufMoveEnsures (rhs_p this rhs_a : FileBufState H) : Prop :=
  this.isOpen = rhs_p.isOpen ∧
    rhs_a.isOpen = false ∧
    this.get.offset = rhs_p.get.offset ∧
    this.get.extent = rhs_p.get.extent ∧
    this.put.offset = rhs_p.put.offset ∧
    this.put.extent = rhs_p.put.extent ∧
    this.get.separateFrom rhs_a.get ∧ this.put.separateFrom rhs_a.put ∧
    this.file = rhs_p.file ∧ rhs_a.file = none ∧
    this.om = rhs_p.om ∧ this.loc = rhs_p.loc ∧ this.unbuffered = rhs_p.unbuffered ∧
    this.lastOp = rhs_p.lastOp

/-- Whether the sequences of `rhs` are empty (all differences zero). -/
def FileBufState.sequencesEmpty (st : FileBufState H) : Prop :=
  st.get.offset = 0 ∧ st.get.extent = 0 ∧ st.put.offset = 0 ∧ st.put.extent = 0

/-- A model of the move constructor ([filebuf.cons]/3). `copied` is the
implementation-defined choice whether the sequence pointers of `*this`
obtain the values `rhs` had. If they do, `rhs_a` is left with null
pointers; if not, `*this` has null pointers and `rhs` keeps its own
pointers. In both cases `*this` references the file `rhs_p` did, `rhs_a`
references no file, and the open mode, locale and remaining state are
copied. -/
def Filebuf.moveConstructModel (copied : Bool) (rhs : FileBufState H) : FileBufState H × FileBufState H :=
  if copied then
    (rhs, { rhs with file := none, get := Area.null, put := Area.null })
  else
    ({ rhs with get := Area.null, put := Area.null }, { rhs with file := none })

/-- The file moves to `*this` and `rhs_a` is closed, whatever the choice. -/
theorem Filebuf.moveConstructModel_file (copied : Bool) (rhs : FileBufState H) :
    (Filebuf.moveConstructModel copied rhs).1.file = rhs.file ∧
      (Filebuf.moveConstructModel copied rhs).2.file = none := by
  cases copied <;> simp [Filebuf.moveConstructModel]

theorem Filebuf.moveConstructModel_state (copied : Bool) (rhs : FileBufState H) :
    ((Filebuf.moveConstructModel copied rhs).1.om = rhs.om ∧
      (Filebuf.moveConstructModel copied rhs).1.loc = rhs.loc ∧
      (Filebuf.moveConstructModel copied rhs).1.unbuffered = rhs.unbuffered ∧
      (Filebuf.moveConstructModel copied rhs).1.lastOp = rhs.lastOp) := by
  cases copied <;> simp [Filebuf.moveConstructModel]

/-- If the pointers are copied, the postconditions of [filebuf.cons]/4
hold for every `rhs_p`. -/
theorem Filebuf.moveConstructModel_copied_ensures (rhs : FileBufState H) :
    FilebufMoveEnsures rhs (Filebuf.moveConstructModel true rhs).1 (Filebuf.moveConstructModel true rhs).2 := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, Area.separateFrom_of_null_right _,
    Area.separateFrom_of_null_right _, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · rfl
  · rfl

/-- If the pointers are not copied, the postconditions hold whenever the
sequences of `rhs_p` are empty (the differences of `*this` are then all
zero); with `moveConstructModel_notCopied_nonEmpty` this means the choice
is admissible exactly then. -/
theorem Filebuf.moveConstructModel_notCopied_ensures (rhs : FileBufState H)
    (h : rhs.sequencesEmpty) :
    FilebufMoveEnsures rhs (Filebuf.moveConstructModel false rhs).1 (Filebuf.moveConstructModel false rhs).2 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, Area.separateFrom_of_null_left _, Area.separateFrom_of_null_left _,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [Filebuf.moveConstructModel, FileBufState.isOpen]
  · simp [Filebuf.moveConstructModel, h.1]
  · simp [Filebuf.moveConstructModel, h.2.1]
  · simp [Filebuf.moveConstructModel, h.2.2.1]
  · simp [Filebuf.moveConstructModel, h.2.2.2]

/-- Conversely, with non-empty sequences in `rhs_p` the choice of not
copying the pointers would violate the ensures clause. -/
theorem Filebuf.moveConstructModel_notCopied_nonEmpty (rhs : FileBufState H)
    (h : ¬rhs.sequencesEmpty) :
    ¬FilebufMoveEnsures rhs (Filebuf.moveConstructModel false rhs).1 (Filebuf.moveConstructModel false rhs).2 := by
  intro he
  rcases he with ⟨-, -, ho, he, hp, hx, -⟩
  simp only [Filebuf.moveConstructModel, Bool.false_eq_true, ite_false, Area.offset_null, Area.extent_null] at ho he hp hx
  exact h ⟨ho.symm, he.symm, hp.symm, hx.symm⟩

/-- Every model satisfying the ensures clause copies the open mode, locale
and file ([filebuf.cons]/3). -/
theorem FilebufMoveEnsures_copies (rhs_p this rhs_a : FileBufState H)
    (h : FilebufMoveEnsures rhs_p this rhs_a) :
    this.file = rhs_p.file ∧ this.om = rhs_p.om ∧ this.loc = rhs_p.loc :=
    ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The simple model `Filebuf.moveConstruct` (the file moves to `*this`,
`rhs` left as a default-constructed buffer) also satisfies the ensures
clause: `rhs_a` is closed with null sequences, so the sequences are separate. -/
theorem Filebuf.moveConstruct_ensures (rhs : Filebuf α H) :
    FilebufMoveEnsures rhs.st (Filebuf.moveConstruct rhs).1.st (Filebuf.moveConstruct rhs).2.st := by
  refine ⟨rfl, FileBufState.isOpen_init H, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Area.separateFrom_of_null_right _
  · exact Area.separateFrom_of_null_right _

/-! ## [filebuf.cons]/5: the destructor -/

/-- `virtual ~basic_filebuf()` ([filebuf.cons]/5): calls `close()` and
discards its result; an exception that occurs during the destruction,
including from `close()`, is caught and not rethrown. -/
def Filebuf.destroyWith (prim : CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W))
    (f : Filebuf α H) (w : W) : FileBufState H × W := (Filebuf.closeWith prim f w).2

/-- The destruction performs exactly the effect of `close()` on the
state and the file system. -/
theorem Filebuf.destroyWith_eq_close (prim) (f : Filebuf α H) (w : W) :
    (Filebuf.destroyWith prim f w) = (Filebuf.closeWith prim f w).2 := rfl

/-- If `close()` throws (`rethrow`), the destruction still completes with
the state and file system `close()` produced: the exception is caught and
not rethrown ([filebuf.cons]/5, [res.on.exception.handling]). -/
theorem Filebuf.destroyWith_of_rethrow (prim) (f : Filebuf α H) (w : W) (st : FileBufState H) (w' : W)
    (h : Filebuf.closeWith prim f w = (CloseOutcome.rethrow, st, w')) :
    Filebuf.destroyWith prim f w = (st, w') := by
  rw [Filebuf.destroyWith, h]

/-- Likewise when `close()` fails (returns a null pointer). -/
theorem Filebuf.destroyWith_of_fail (prim) (f : Filebuf α H) (w : W) (st : FileBufState H) (w' : W)
    (h : Filebuf.closeWith prim f w = (CloseOutcome.fail, st, w')) :
    Filebuf.destroyWith prim f w = (st, w') := by
  rw [Filebuf.destroyWith, h]

/-- Likewise after a successful `close()`. -/
theorem Filebuf.destroyWith_of_ok (prim) (f : Filebuf α H) (w : W) (st : FileBufState H) (w' : W)
    (h : Filebuf.closeWith prim f w = (CloseOutcome.ok, st, w')) :
    Filebuf.destroyWith prim f w = (st, w') := by
  rw [Filebuf.destroyWith, h]

/-- The destruction is a function of the initial state and the file system
only; the outcome of `close()` (success, failure or exception) does not
change it: in each case the result is the state and world `close()` left. -/
theorem Filebuf.destroyWith_of_outcome (prim) (f : Filebuf α H) (w : W) (o : CloseOutcome)
    (st : FileBufState H) (w' : W) (h : Filebuf.closeWith prim f w = (o, st, w')) :
    Filebuf.destroyWith prim f w = (st, w') := by
  rw [Filebuf.destroyWith, h]

/-- [filebuf.cons]/5 with [filebuf.members]/7: the destruction closes the
file, whatever the steps of `close()` do. -/
theorem Filebuf.destroyWith_closes_file {H W : Type}
    (prim : CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W))
    (hstep : ∀ step st w ok st' w', prim step st w = some (ok, st', w') → st'.file = st.file)
    (hfclose : ∀ st w, ∃ r w', prim CloseStep.fclose st w = some (r, { st with file := none }, w'))
    (f : Filebuf α H) (w : W) : (Filebuf.destroyWith prim f w).1.isOpen = false :=
  Filebuf.closeWith_closes_file prim hstep hfclose f w

/-- A closed `basic_filebuf` is destroyed without any effect. -/
theorem Filebuf.destroyWith_not_open {H W : Type} (prim) (f : Filebuf α H) (w : W) (h : f.isOpen = false) :
    Filebuf.destroyWith prim f w = (f.st, w) :=
  congrArg Prod.snd (Filebuf.closeWith_not_open prim f w h)

/-- [filebuf.general]/6: the native handle of an open `basic_filebuf f` is
invalidated when `f` is destroyed — no handle is valid for the state
afterwards. -/
theorem Filebuf.destroyWith_invalidates_handle {H W : Type}
    (prim : CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W))
    (hstep : ∀ step st w ok st' w', prim step st w = some (ok, st', w') → st'.file = st.file)
    (hfclose : ∀ st w, ∃ r w', prim CloseStep.fclose st w = some (r, { st with file := none }, w'))
    (f : Filebuf α H) (w : W) (h : H) :
    ¬NativeHandleValid (⟨(Filebuf.destroyWith prim f w).1⟩ : Filebuf α H) h := by
  intro hv
  have h0 := Filebuf.nativeHandle_valid_of_isOpen _ h hv
  simp only [Filebuf.isOpen] at h0
  rw [Filebuf.destroyWith_closes_file prim hstep hfclose f w] at h0
  exact absurd h0 (by simp)

end CppStd.Iostreams.Part07
