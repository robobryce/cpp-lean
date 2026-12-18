import CppStd.Iostreams.Part07.FstreamBasic

/-!
# [filebuf.general], [filebuf.cons], [filebuf.assign] and [filebuf.members]:
the class template `basic_filebuf` — construction, move assignment and swap,
`is_open`, `open`, `close` and `native_handle`.
-/

namespace CppStd.Iostreams.Part07

/-! ## [filebuf.general] -/

/-- The parameters under which the operations of [filebuf] that may throw
are specified: the C standard file interface (`W` is the state of the file
system, `H` the native handle type) and the codecvt facet `a_codecvt`
([filebuf.general]/1, [locale.codecvt]). -/
structure FilebufEnv (W H α State : Type) [Inhabited State] where
  /-- The C standard library operations used. -/
  cs : CStdio W H
  /-- `a_codecvt`. -/
  cv : Codecvt α State

/-- `basic_filebuf<charT, traits>` ([filebuf.general]/1): its
`basic_streambuf` sequences and locale, and the associated file. -/
structure Filebuf (α H : Type) where
  /-- The `basic_streambuf` subobject's state. -/
  st : FileBufState H := {}
  deriving DecidableEq, Repr, Inhabited

/-- [filebuf.general]/1–3: the four member functions of [filebuf] (and
[ifstream], [ofstream], [fstream]) that open a file are each specified by a
name argument of one of four types. -/
inductive FileName where
  /-- `const char* s` -/
  | cstr (cs : List Char)
  /-- `const filesystem::path::value_type* s` (wide systems only). -/
  | native (cs : List Char)
  /-- `const string& s` -/
  | string (cs : List Char)
  /-- `const filesystem::path& s` -/
  | path (cs : List Char)
  deriving DecidableEq, Repr

/-- [filebuf.members]/3, /4: the `std::string` and `filesystem::path`
overloads call `open(s.c_str(), mode)`. -/
def FileName.toCstr : FileName → List Char
  | .cstr cs | .native cs | .string cs | .path cs => cs

/-- [filebuf.general]/4: an instance of `basic_filebuf` behaves as described
in [filebuf] provided `traits::pos_type` is `fpos<traits::state_type>`;
otherwise the behavior is undefined. -/
def filebufBehavior (posTypeIsFpos : Bool) : CppStd.BehaviorClass :=
  if posTypeIsFpos then .defined else .undefined

#guard filebufBehavior true = CppStd.BehaviorClass.defined
#guard filebufBehavior false = CppStd.BehaviorClass.undefined

/-- [filebuf.general]/5–6: the file associated with an open `basic_filebuf`
has a native handle, obtained by `native_handle()`; for any opened
`basic_filebuf f`, the handle returned by `f.native_handle()` is invalidated
when `f.close()` is called or `f` is destroyed. -/
def NativeHandleValid (f : Filebuf α H) (h : H) : Prop := f.st.file = some h

/-! ## [filebuf.cons] Constructors -/

namespace Filebuf

/-- `basic_filebuf()` ([filebuf.cons]/1): initializes the base class with
`basic_streambuf<charT, traits>()`. -/
def default (α H : Type) : Filebuf α H := {}

/-- [filebuf.cons]/2 (ensures): `is_open() == false`. -/
theorem default_isOpen (α H : Type) : (Filebuf.default α H).st.isOpen = false := rfl

/-- The base class state is that of a default-constructed
`basic_streambuf`. -/
theorem default_st (α H : Type) : (Filebuf.default α H).st = FileBufState.init H := rfl

/-- [filebuf.general] synopsis: the special members of `basic_filebuf`: copy
constructor and copy assignment are deleted, move constructor, move
assignment and the virtual destructor are declared. -/
def filebufMembers : SpecialMembers := ⟨false, false, true, true⟩

/-- [filebuf.cons]/2: the copy constructor is deleted; the move constructor
`basic_filebuf(basic_filebuf&& rhs)` and the move assignment operator are
declared without further specification here, so their content is the
`basic_streambuf` move ([streambuf.cons]) of the sequences plus the file
association: `rhs` is left closed. -/
def moveConstruct (rhs : Filebuf α H) : Filebuf α H × Filebuf α H :=
  (rhs, { st := FileBufState.init H })

/-- The moved-to object is open iff `rhs` was open. -/
theorem moveConstruct_isOpen (rhs : Filebuf α H) :
    (moveConstruct rhs).1.st.isOpen = rhs.st.isOpen := rfl

/-- The moved-from object is closed afterwards. -/
theorem moveConstruct_source_closed (rhs : Filebuf α H) :
    (moveConstruct rhs).2.st.isOpen = false := FileBufState.isOpen_init H

end Filebuf

/-! ## [filebuf.assign] Assignment and swap -/

namespace Filebuf

/-- [filebuf.assign]/1: `basic_filebuf& operator=(const basic_filebuf&)` is
deleted. -/
theorem copyAssign_deleted : filebufMembers.copyAssign = false := rfl

/-- `void swap(basic_filebuf& rhs)` ([filebuf.assign]/2): exchanges the
state of `*this` and `rhs`: `basic_streambuf<charT, traits>::swap(rhs)`
plus the file association, the open mode and the last operation. -/
def swap (x y : Filebuf α H) : Filebuf α H × Filebuf α H :=
  let s := FileBufState.swap x.st y.st
  (⟨s.1⟩, ⟨s.2⟩)

/-- [filebuf.assign]/3: `swap(x, y)` is equivalent to `x.swap(y)`. -/
def swapFree (x y : Filebuf α H) : Filebuf α H × Filebuf α H := x.swap y

theorem swapFree_eq (x y : Filebuf α H) : swapFree x y = x.swap y := rfl

/-- The exchange is involutive. -/
@[simp] theorem swap_swap (x y : Filebuf α H) : ((x.swap y).1.swap (x.swap y).2) = (x, y) := by
  simp [swap]

/-- The exchange swaps every component. -/
@[simp] theorem swap_fst (x y : Filebuf α H) : (x.swap y).1.st = y.st := by
  simp [swap, FileBufState.swap]

@[simp] theorem swap_snd (x y : Filebuf α H) : (x.swap y).2.st = x.st := by
  simp [swap, FileBufState.swap]

/-- Open-ness is exchanged. -/
theorem swap_isOpen (x y : Filebuf α H) :
    (x.swap y).1.st.isOpen = y.st.isOpen ∧ (x.swap y).2.st.isOpen = x.st.isOpen := by
  simp

/-- `basic_filebuf& operator=(basic_filebuf&& rhs)` ([filebuf.general]
synopsis) moves from `rhs`: as with the move constructor, `rhs` is left
closed. -/
def moveAssign (_x rhs : Filebuf α H) : Filebuf α H × Filebuf α H :=
  moveConstruct rhs

theorem moveAssign_source_closed (x rhs : Filebuf α H) :
    (moveAssign x rhs).2.st.isOpen = false := moveConstruct_source_closed rhs

end Filebuf

/-! ## [filebuf.members] Member functions -/

namespace Filebuf

/-- `bool is_open() const` ([filebuf.members]/1). -/
def isOpen (f : Filebuf α H) : Bool := f.st.isOpen

/-- `native_handle_type native_handle() const noexcept` ([filebuf.members]/9):
the native handle of the associated file ([filebuf.general]/5). -/
def nativeHandle (f : Filebuf α H) : Option H := f.st.file

/-- A valid handle implies the file is open. -/
theorem nativeHandle_valid_of_isOpen (f : Filebuf α H) (h : H) (h : NativeHandleValid f h) :
    f.isOpen = true := by
  simp only [isOpen, FileBufState.isOpen]
  unfold NativeHandleValid at h
  rw [h]
  rfl

/-- While the file is open, some handle is valid. -/
theorem isOpen_iff_nativeHandle_valid (f : Filebuf α H) :
    f.isOpen = true ↔ ∃ h, NativeHandleValid f h := by
  simp only [NativeHandleValid, isOpen, FileBufState.isOpen, Option.isSome_iff_exists]

/-- A null handle while closed. -/
theorem nativeHandle_not_open (f : Filebuf α H) (h : f.isOpen = false) :
    f.nativeHandle = none := by
  simp only [nativeHandle, isOpen, FileBufState.isOpen] at h ⊢
  match f.st.file, h with
  | none, _ => rfl
  | some _, h => exact absurd h (by simp)

/-- The steps `close()` performs, in order ([filebuf.members]/7): first
`overflow(traits::eof())` if a put area exists, then — if the last
operation was `overflow()` — `a_codecvt.unshift(...)` followed by
`overflow(traits::eof())` again, and finally `fclose(file)`. -/
inductive CloseStep where
  /-- `overflow(traits::eof())`. -/
  | overflow
  /-- `a_codecvt.unshift(...)` (whose result is then output). -/
  | unshift
  /-- `fclose(file)`. -/
  | fclose
  deriving DecidableEq, Repr

/-- The list of steps `close()` performs on a given state. -/
def closeSteps (st : FileBufState H) : List CloseStep :=
  (if st.put.hasBuffer then [CloseStep.overflow] else []) ++
    (if st.lastOp == LastOp.overflow then [CloseStep.unshift, CloseStep.overflow] else []) ++
    [CloseStep.fclose]

#guard closeSteps ({ put := Area.ofSpan ⟨some 0, 4⟩ 2, lastOp := .overflow } : FileBufState Nat) =
  [CloseStep.overflow, CloseStep.unshift, CloseStep.overflow, CloseStep.fclose]
#guard closeSteps ({} : FileBufState Nat) = [CloseStep.fclose]

/-- `fclose(file)` is always the last step, so the file is closed in every
case. -/
theorem closeSteps_fclose_last (st : FileBufState H) :
    ∃ l, closeSteps st = l ++ [CloseStep.fclose] := ⟨_, rfl⟩

/-- The outcome of `close()` ([filebuf.members]/7). -/
inductive CloseOutcome where
  /-- Returns `this`. -/
  | ok
  /-- Returns a null pointer: one of the calls failed. -/
  | fail
  /-- An exception was thrown by one of the calls and is rethrown after the
  file is closed. -/
  | rethrow
  deriving DecidableEq, Repr

/-- Runs a list of close steps. Each step is executed by `prim`, which
returns `none` when it throws and otherwise `some (succeeded, state, world)`.
Regardless of failure or exception, all remaining steps (in particular
`fclose`) are performed. The result is `(all succeeded, exception, state,
world)`. -/
def runCloseSteps (prim : CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W)) :
    List CloseStep → FileBufState H → W → Bool × Option Unit × FileBufState H × W
  | [], st, w => (true, none, st, w)
  | step :: rest, st, w =>
    match prim step st w with
    | some (ok, st', w') =>
      let r := runCloseSteps prim rest st' w'
      (ok && r.1, r.2.1, r.2.2.1, r.2.2.2)
    | none =>
      let r := runCloseSteps prim rest st w
      (false, some (), r.2.2.1, r.2.2.2)

/-- The outcome is determined by whether an exception was thrown (rethrown
after closing) and otherwise by whether every call succeeded. -/
def CloseOutcome.ofRun (r : Bool × Option Unit × FileBufState H × W) : CloseOutcome :=
  if r.2.1.isSome then .rethrow else if r.1 then .ok else .fail

/-- [filebuf.members]/7: `basic_filebuf* close()`. `prim` is the primitive
execution of each step (given the facet, the C interface and the stream
state). -/
def closeWith (prim : CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W))
    (f : Filebuf α H) (w : W) : CloseOutcome × FileBufState H × W :=
  if f.isOpen then
    let r := runCloseSteps prim (closeSteps f.st) f.st w
    (CloseOutcome.ofRun r, r.2.2.1, r.2.2.2)
  else (CloseOutcome.fail, f.st, w)

/-- Running a list of steps ending in `fclose` closes the file, whatever the
earlier steps do: a thrown exception leaves the state unchanged and the
remaining steps still run. -/
theorem runCloseSteps_closes_file {H W : Type}
    (prim : CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W))
    (hstep : ∀ step st w ok st' w', prim step st w = some (ok, st', w') → st'.file = st.file)
    (hfclose : ∀ st w, ∃ r w', prim CloseStep.fclose st w = some (r, { st with file := none }, w')) :
    ∀ (l : List CloseStep) st w, (runCloseSteps prim (l ++ [CloseStep.fclose]) st w).2.2.1.file = none := by
  intro l
  induction l with
  | nil =>
    intro st w
    obtain ⟨r, w', h⟩ := hfclose st w
    simp only [List.nil_append, runCloseSteps, h]
  | cons step rest ih =>
    intro st w
    simp only [List.cons_append, runCloseSteps]
    split
    · rename_i ok st' w' h
      have hf := hstep step st w ok st' w' h
      rw [ih st' w']
    · rw [ih st w]

/-- If `!is_open()`, `close()` returns a null pointer and does nothing else. -/
theorem closeWith_not_open {H W : Type} (prim) (f : Filebuf α H) (w : W) (h : f.isOpen = false) :
    closeWith prim f w = (CloseOutcome.fail, f.st, w) := by
  simp [closeWith, h]

/-- [filebuf.members]/7: regardless of whether any of the preceding calls
fails or throws an exception, the function closes the file. The `fclose`
step is the last step and sets the file to `none` (the `prim` passed by
`close` does so). -/
theorem closeWith_closes_file {H W : Type}
    (prim : CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W))
    (hstep : ∀ step st w ok st' w', prim step st w = some (ok, st', w') → st'.file = st.file)
    (hfclose : ∀ st w, ∃ r w', prim CloseStep.fclose st w = some (r, { st with file := none }, w'))
    (f : Filebuf α H) (w : W) :
    (closeWith prim f w).2.1.isOpen = false := by
  by_cases h : f.isOpen = true
  · rw [closeWith, ite_eq_left_iff.2 (fun h' => absurd h' (by simp [h]))]
    simp only
    obtain ⟨l, hl⟩ := closeSteps_fclose_last f.st
    rw [hl]
    rw [show (runCloseSteps prim (l ++ [CloseStep.fclose]) f.st w).2.2.1.isOpen =
        (runCloseSteps prim (l ++ [CloseStep.fclose]) f.st w).2.2.1.file.isSome from rfl,
      runCloseSteps_closes_file prim hstep hfclose l f.st w]
    rfl
  · rw [closeWith_not_open prim f w ((Bool.not_eq_true _).mp h)]
    exact (Bool.not_eq_true _).mp h


/-- The result of `open()`: the state, the file system and whether a
non-null pointer was returned. -/
structure OpenResult (H W : Type) where
  /-- The state of the object after the call. -/
  st : FileBufState H
  /-- The file system after the call. -/
  world : W
  /-- `true` when `this` is returned, `false` for a null pointer. -/
  ok : Bool
  deriving Repr

/-- The core of `open()` ([filebuf.members]/2): calls `fopen(s, stdio_mode)`
where `stdio_mode` is determined from `mode & ~ios_base::ate` as in Table
[filebuf.open.modes]. A failing `fopen` yields `none`. If the open
succeeds and `mode` has `ate` set, `fseek(file, 0, SEEK_END)` is called to
move to the end; if that fails, `close()` is called (which performs
`fclose`) and the result is `none`. -/
def fopenAndSeek (cs : CStdio W H) (w : W) (s : List Char) (mode : OpenMode) : Option H × W :=
  match stdioMode mode with
  | none => (none, w)
  | some sm =>
    match cs.fopen w s sm with
    | none => (none, w)
    | some (h, w1) =>
      if mode.ate then
        match cs.fseek w1 h 0 SeekDir.end with
        | (true, w2) => (some h, w2)
        | (false, w2) => (none, (cs.fclose w2 h).2)
      else (some h, w1)

/-- The state of a successful open. -/
def openSuccessState (f : Filebuf α H) (h : H) (mode : OpenMode) : FileBufState H :=
  { f.st with file := some h, om := mode, lastOp := LastOp.none }

/-- `basic_filebuf* open(const char* s, ios_base::openmode mode)`
([filebuf.members]/2–5; the other three overloads call it, see
`FileName.toCstr`). Effects: calls `fopen` as above. If the open succeeds,
sets `om` to `mode` and returns `this`; if the open fails, returns a null
pointer. If `is_open() != false`, the call has no effect and returns a
null pointer. -/
def openWith (cs : CStdio W H) (f : Filebuf α H) (w : W) (s : List Char) (mode : OpenMode) :
    OpenResult H W :=
  if f.isOpen then ⟨f.st, w, false⟩
  else
    match fopenAndSeek cs w s mode with
    | (none, w') => ⟨f.st, w', false⟩
    | (some h', w') => ⟨openSuccessState f h' mode, w', true⟩

/-- [filebuf.members]/2: if `is_open() != false`, returns a null pointer
and does nothing. -/
theorem openWith_of_isOpen (cs : CStdio W H) (f : Filebuf α H) (w : W) (s : List Char) (mode : OpenMode)
    (h : f.isOpen = true) : openWith cs f w s mode = ⟨f.st, w, false⟩ := by
  simp [openWith, h]

/-- If the mode is not a combination of flags in Table [filebuf.open.modes],
the open fails without touching the file system. -/
theorem fopenAndSeek_of_mode_not_in_table (cs : CStdio W H) (w : W) (s : List Char) (mode : OpenMode)
    (hm : stdioMode mode = none) : fopenAndSeek cs w s mode = (none, w) := by
  simp [fopenAndSeek, hm]

/-- If `fopen` fails (returns null), the open fails. -/
theorem fopenAndSeek_of_fopen_none (cs : CStdio W H) (w : W) (s : List Char) (mode : OpenMode)
    (sm : String) (hm : stdioMode mode = some sm) (hf : cs.fopen w s sm = none) :
    fopenAndSeek cs w s mode = (none, w) := by
  simp [fopenAndSeek, hm, hf]

/-- A successful `fopen` with `ate` unset: the file is open and the file
system is that after `fopen`. -/
theorem fopenAndSeek_success_no_ate (cs : CStdio W H) (w : W) (s : List Char) (mode : OpenMode)
    (sm : String) (hm : stdioMode mode = some sm) (hf : cs.fopen w s sm = some (h', w1))
    (hate : mode.ate = false) : fopenAndSeek cs w s mode = (some h', w1) := by
  simp [fopenAndSeek, hm, hf, hate]

/-- With `ate` set, the position is moved to the end with `fseek(file, 0,
SEEK_END)` before returning. -/
theorem fopenAndSeek_success_ate (cs : CStdio W H) (w : W) (s : List Char) (mode : OpenMode)
    (sm : String) (hm : stdioMode mode = some sm) (hf : cs.fopen w s sm = some (h', w1))
    (hate : mode.ate = true) (hs : cs.fseek w1 h' 0 SeekDir.end = (true, w2)) :
    fopenAndSeek cs w s mode = (some h', w2) := by
  simp [fopenAndSeek, hm, hf, hate, hs]

/-- With `ate` set, if the seek fails the function calls `close()` (which
performs `fclose`) and returns a null pointer. -/
theorem fopenAndSeek_ate_seek_fails (cs : CStdio W H) (w : W) (s : List Char) (mode : OpenMode)
    (sm : String) (hm : stdioMode mode = some sm) (hf : cs.fopen w s sm = some (h', w1))
    (hate : mode.ate = true) (hs : cs.fseek w1 h' 0 SeekDir.end = (false, w2))
    (hcl : cs.fclose w2 h' = (ok', w3)) : fopenAndSeek cs w s mode = (none, w3) := by
  simp [fopenAndSeek, hm, hf, hate, hs, hcl]

/-- The open fails in each failing case, leaving the state unchanged. -/
theorem openWith_of_fopenAndSeek_none (cs : CStdio W H) (f : Filebuf α H) (w : W) (s : List Char) (mode : OpenMode)
    (h : f.isOpen = false) (hr : fopenAndSeek cs w s mode = (none, w')) :
    openWith cs f w s mode = ⟨f.st, w', false⟩ := by
  simp [openWith, h, hr]

/-- A successful `fopen` yields a successful open with the state above. -/
theorem openWith_success (cs : CStdio W H) (f : Filebuf α H) (w : W) (s : List Char) (mode : OpenMode)
    (h : f.isOpen = false) (hr : fopenAndSeek cs w s mode = (some h', w')) :
    openWith cs f w s mode = ⟨openSuccessState f h' mode, w', true⟩ := by
  simp [openWith, openSuccessState, h, hr]

/-- [filebuf.members]/2: the postcondition of a successful open — the file
is open with the requested mode and a valid native handle. -/
theorem openWith_ok (cs : CStdio W H) (f : Filebuf α H) (w : W) (s : List Char) (mode : OpenMode)
    (h : (openWith cs f w s mode).ok = true) :
    (openWith cs f w s mode).st.isOpen = true ∧ (openWith cs f w s mode).st.om = mode ∧
      (openWith cs f w s mode).st.lastOp = LastOp.none := by
  cases hnot : f.isOpen with
  | true =>
    rw [openWith_of_isOpen cs f w s mode hnot] at h
    simp at h
  | false =>
    simp only [openWith, hnot] at h ⊢
    rcases hr : fopenAndSeek cs w s mode with ⟨r, w'⟩
    rw [hr] at h
    cases r with
    | none => simp at h
    | some h' => simp [openSuccessState, FileBufState.isOpen]

/-- A failed open leaves the state unchanged. -/
theorem openWith_fail_state (cs : CStdio W H) (f : Filebuf α H) (w : W) (s : List Char) (mode : OpenMode)
    (h : (openWith cs f w s mode).ok = false) : (openWith cs f w s mode).st = f.st := by
  cases hnot : f.isOpen with
  | true =>
    rw [openWith_of_isOpen cs f w s mode hnot]
  | false =>
    simp only [openWith, hnot] at h ⊢
    rcases hr : fopenAndSeek cs w s mode with ⟨r, w'⟩
    rw [hr] at h
    cases r with
    | none => rfl
    | some h' => simp at h

/-- A successful open associates the native handle. -/
theorem openWith_ok_nativeHandle (cs : CStdio W H) (f : Filebuf α H) (w : W) (s : List Char) (mode : OpenMode)
    (h : (openWith cs f w s mode).ok = true) :
    ∃ h', NativeHandleValid ((⟨(openWith cs f w s mode).st⟩ : Filebuf α H)) h' :=
  (isOpen_iff_nativeHandle_valid _).1 (openWith_ok cs f w s mode h).1

/-- The `std::string` and `filesystem::path` overloads
([filebuf.members]/3–8) are equivalent to the `const char*` overload
applied to `s.c_str()` / `s.native().c_str()`. -/
def openWithString (cs : CStdio W H) (f : Filebuf α H) (w : W) (name : FileName) (mode : OpenMode) :
    OpenResult H W := openWith cs f w name.toCstr mode

theorem openWithString_eq (cs : CStdio W H) (f : Filebuf α H) (w : W) (name : FileName) (mode : OpenMode) :
    openWithString cs f w name mode = openWith cs f w name.toCstr mode := rfl

end Filebuf

end CppStd.Iostreams.Part07
