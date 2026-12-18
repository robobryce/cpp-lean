import CppStd.Iostreams.Part07.FilebufVirtuals

/-!
# [ifstream], [ofstream], [fstream]: the three file stream class templates.

Like the span streams, they are specified identically up to their base
class, their default open mode and the open mode they pass to the file
buffer, so they are modelled together, parametrized by `FStreamKind`.
-/

namespace CppStd.Iostreams.Part07

/-- The three class templates of header `<fstream>` that wrap a
`basic_filebuf`. -/
inductive FStreamKind where
  /-- `basic_ifstream` ([ifstream]). -/
  | ifstream
  /-- `basic_ofstream` ([ofstream]). -/
  | ofstream
  /-- `basic_fstream` ([fstream]). -/
  | fstream
  deriving DecidableEq, Repr

namespace FStreamKind

/-- The base class ([ifstream.general]/1, [ofstream.general]/1,
[fstream.general]/1). -/
def baseClass : FStreamKind → String
  | .ifstream => "basic_istream<charT, traits>"
  | .ofstream => "basic_ostream<charT, traits>"
  | .fstream => "basic_iostream<charT, traits>"

/-- The default argument `mode` of the constructors and of `open`. -/
def defaultMode : FStreamKind → OpenMode
  | .ifstream => OpenMode.inMode
  | .ofstream => OpenMode.outMode
  | .fstream => OpenMode.inOut

/-- The open mode passed to `rdbuf()->open(s, …)`:
`mode | ios_base::in` ([ifstream.cons]/2, [ifstream.members]/4),
`mode | ios_base::out` ([ofstream.cons]/2, [ofstream.members]/4), `mode`
([fstream.cons]/2, [fstream.members]/4). -/
def bufferMode (k : FStreamKind) (mode : OpenMode) : OpenMode :=
  match k with
  | .ifstream => OpenMode.or mode OpenMode.inMode
  | .ofstream => OpenMode.or mode OpenMode.outMode
  | .fstream => mode

@[simp] theorem bufferMode_default (k : FStreamKind) : k.bufferMode k.defaultMode = k.defaultMode := by
  cases k <;> simp [bufferMode, defaultMode, OpenMode.inMode, OpenMode.outMode, OpenMode.inOut, OpenMode.or]

theorem bufferMode_in_of_ifstream (mode : OpenMode) :
    FStreamKind.bufferMode .ifstream mode = { mode with «in» := true } := by
  simp [bufferMode, OpenMode.inMode, OpenMode.or]

theorem bufferMode_out_of_ofstream (mode : OpenMode) :
    FStreamKind.bufferMode .ofstream mode = { mode with out := true } := by
  simp [bufferMode, OpenMode.outMode, OpenMode.or]

end FStreamKind

/-- The special members of each file stream class: copy operations are
deleted ([ifstream.general]/1, [ofstream.general]/1, [fstream.general]/1). -/
def fstreamMembers : SpecialMembers := ⟨false, false, true, true⟩

/-- The state of `basic_ifstream`/`basic_ofstream`/`basic_fstream`: the base
class's `basic_ios` state, the exposition-only `sb` (a
`basic_filebuf<charT, traits>`), and the address of `sb` within the object. -/
structure FStream (k : FStreamKind) (α H : Type) where
  /-- The base class state. -/
  ios : IosState := {}
  /-- `sb`, the `basic_filebuf` object. -/
  sb : Filebuf α H := {}
  /-- `addressof(sb)`. -/
  addr : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace FStream

/-- Invariant: `rdbuf()` is the contained `sb`. -/
def rdbufIsOwn (x : FStream k α H) : Prop := x.ios.rdbuf = some x.addr

/-- The exposition-only `sb` is initialized with `basic_filebuf<charT,
traits>()` and the base class with `basic_…stream<charT,
traits>(addressof(sb))` ([ifstream.cons]/1, [ofstream.cons]/1,
[fstream.cons]/1). -/
def default (k : FStreamKind) (α H : Type) (a : Nat) : FStream k α H :=
  { ios := IosState.init (some a), sb := Filebuf.default α H, addr := a }

@[simp] theorem default_rdbuf (k : FStreamKind) (α H : Type) (a : Nat) :
    (default k α H a).ios.rdbuf = some a := rfl

/-- [ifstream.cons]/1: `is_open()` is `false` after the default constructor. -/
theorem default_isOpen (k : FStreamKind) (α H : Type) (a : Nat) :
    (default k α H a).sb.isOpen = false := Filebuf.default_isOpen α H

theorem default_rdstate (k : FStreamKind) (α H : Type) (a : Nat) :
    (default k α H a).ios.rdstate = Iostate.goodbit := rfl

/-- `explicit basic_…stream(const char* s, ios_base::openmode mode = …)`
([ifstream.cons]/2, [ofstream.cons]/2, [fstream.cons]/2; the
`filesystem::path::value_type*`, `std::string` and `filesystem::path`
overloads are equivalent): initializes as the default constructor, then
calls `rdbuf()->open(s, bufferMode mode)`; if that returns a null pointer,
calls `setstate(failbit)`. -/
def construct (k : FStreamKind) (α H W : Type) (cs : CStdio W H) (a : Nat) (w : W) (s : List Char) (mode : OpenMode) :
    FStream k α H × W :=
  let d := default k α H a
  let r := Filebuf.openWith cs d.sb w s (k.bufferMode mode)
  let ios := if r.ok then d.ios else (d.ios.setstate Iostate.fail).1
  ({ ios := ios, sb := ⟨r.st⟩, addr := a }, r.world)

/-- The object is constructed with `rdbuf() == addressof(sb)`. -/
theorem construct_rdbufIsOwn (k : FStreamKind) (α H W : Type) (cs : CStdio W H) (a : Nat) (w : W) (s : List Char) (mode : OpenMode) :
    (construct k α H W cs a w s mode).1.rdbufIsOwn := by
  simp only [rdbufIsOwn, construct]
  cases h : (Filebuf.openWith cs (default k α H a).sb w s (k.bufferMode mode)).ok <;>
    simp [IosState.setstate, IosState.clear, IosState.cleared]

/-- A successful open leaves `rdstate()` at `goodbit` and the file open
with the requested mode. -/
theorem construct_open_ok (k : FStreamKind) (α H W : Type) (cs : CStdio W H) (a : Nat) (w : W) (s : List Char) (mode : OpenMode)
    (h : (Filebuf.openWith cs (default k α H a).sb w s (k.bufferMode mode)).ok = true) :
    (construct k α H W cs a w s mode).1.ios.rdstate = Iostate.goodbit ∧
      (construct k α H W cs a w s mode).1.sb.isOpen = true ∧
      (construct k α H W cs a w s mode).1.sb.st.om = k.bufferMode mode := by
  simp only [construct, h]
  exact ⟨rfl, (Filebuf.openWith_ok cs _ w s _ h).1, (Filebuf.openWith_ok cs _ w s _ h).2.1⟩

/-- A failed open makes the constructor call `setstate(failbit)`: `rdstate()`
has `failbit` set. -/
theorem construct_open_fail (k : FStreamKind) (α H W : Type) (cs : CStdio W H) (a : Nat) (w : W) (s : List Char) (mode : OpenMode)
    (h : (Filebuf.openWith cs (default k α H a).sb w s (k.bufferMode mode)).ok = false) :
    Iostate.and ((construct k α H W cs a w s mode).1.ios.rdstate) Iostate.fail = Iostate.fail := by
  simp only [construct, h]
  exact IosState.setstate_sets _ _

/-- In particular a mode that is not in Table [filebuf.open.modes] fails,
and so does an open of an already open file. -/
theorem construct_mode_not_in_table (k : FStreamKind) (α H W : Type) (cs : CStdio W H) (a : Nat) (w : W) (s : List Char) (mode : OpenMode)
    (hm : stdioMode (k.bufferMode mode) = none) :
    Iostate.and ((construct k α H W cs a w s mode).1.ios.rdstate) Iostate.fail = Iostate.fail :=
  construct_open_fail k α H W cs a w s mode (by
    have ho : ((default k α H a).sb).isOpen = false := Filebuf.default_isOpen α H
    rw [Filebuf.openWith_of_fopenAndSeek_none cs _ w s _ ho
      (Filebuf.fopenAndSeek_of_mode_not_in_table cs w s _ hm)])

/-- `basic_…stream(basic_…stream&& rhs)` ([ifstream.cons]/6,
[ofstream.cons]/6, [fstream.cons]/6): move constructs the base class and
the contained `basic_filebuf`, then calls `set_rdbuf(addressof(sb))`. -/
def moveConstruct (k : FStreamKind) (a' : Nat) (rhs : FStream k α H) : FStream k α H × FStream k α H :=
  let mi := IosState.moveFrom rhs.ios
  let ms := rhs.sb.moveConstruct
  ({ ios := mi.1.setRdbuf a', sb := ms.1, addr := a' }, { rhs with ios := mi.2, sb := ms.2 })

/-- The new object has the state of `rhs` with `rdbuf()` its own `sb`, and
is open iff `rhs` was. -/
theorem moveConstruct_this (k : FStreamKind) (a' : Nat) (rhs : FStream k α H) :
    (moveConstruct k a' rhs).1.rdbufIsOwn ∧
      (moveConstruct k a' rhs).1.ios.rdstate = rhs.ios.rdstate ∧
      (moveConstruct k a' rhs).1.sb.isOpen = rhs.sb.isOpen :=
  ⟨rfl, rfl, Filebuf.moveConstruct_isOpen rhs.sb⟩

/-- The moved-from object keeps its `rdbuf()` with a null `tie()` and is
closed. -/
theorem moveConstruct_source (k : FStreamKind) (a' : Nat) (rhs : FStream k α H) :
    (moveConstruct k a' rhs).2.ios.rdbuf = rhs.ios.rdbuf ∧
      (moveConstruct k a' rhs).2.ios.tie = none ∧
      (moveConstruct k a' rhs).2.sb.isOpen = false :=
  ⟨rfl, rfl, Filebuf.moveConstruct_source_closed rhs.sb⟩

/-- `void swap(basic_…stream& rhs)` ([ifstream.swap]/1, [ofstream.swap]/1,
[fstream.swap]/1): exchanges the state by calling the base class's `swap`
and `sb.swap(rhs.sb)`. -/
def swap (x y : FStream k α H) : FStream k α H × FStream k α H :=
  let bi := x.ios.swap y.ios
  let bs := x.sb.swap y.sb
  ({ x with ios := bi.1, sb := bs.1 }, { y with ios := bi.2, sb := bs.2 })

/-- The free `swap(x, y)` is equivalent to `x.swap(y)`
([ifstream.swap]/2, [ofstream.swap]/2, [fstream.swap]/2). -/
def swapFree (x y : FStream k α H) : FStream k α H × FStream k α H := x.swap y

theorem swapFree_eq (x y : FStream k α H) : swapFree x y = x.swap y := rfl

@[simp] theorem swap_fst (x y : FStream k α H) : (x.swap y).1.sb = y.sb := rfl

@[simp] theorem swap_snd (x y : FStream k α H) : (x.swap y).2.sb = x.sb := rfl

/-- Each object keeps its own `rdbuf()` and so its own `sb`. -/
theorem swap_rdbufIsOwn (x y : FStream k α H) (hx : x.rdbufIsOwn) (hy : y.rdbufIsOwn) :
    (x.swap y).1.rdbufIsOwn ∧ (x.swap y).2.rdbufIsOwn :=
  ⟨(IosState.swap_keeps_rdbuf x.ios y.ios).1.trans hx,
    (IosState.swap_keeps_rdbuf x.ios y.ios).2.trans hy⟩

/-- The files (and open-ness) are exchanged. -/
theorem swap_isOpen (x y : FStream k α H) :
    (x.swap y).1.sb.isOpen = y.sb.isOpen ∧ (x.swap y).2.sb.isOpen = x.sb.isOpen := by
  simp

theorem swap_swap (x y : FStream k α H) : ((x.swap y).1.swap (x.swap y).2) = (x, y) := by
  simp only [swap]
  cases x <;> cases y <;> simp [IosState.swap_swap, Filebuf.swap_swap]

/-- `basic_filebuf<charT, traits>* rdbuf() const` ([ifstream.members]/1,
[ofstream.members]/1, [fstream.members]/1):
`const_cast<basic_filebuf<charT, traits>*>(addressof(sb))`. -/
def rdbuf (x : FStream k α H) : Filebuf α H × Nat := (x.sb, x.addr)

/-- `native_handle_type native_handle() const noexcept` ([ifstream.members]/2,
[ofstream.members]/2, [fstream.members]/2): equivalent to
`return rdbuf()->native_handle();`. -/
def nativeHandle (x : FStream k α H) : Option H := (x.rdbuf).1.nativeHandle

/-- `bool is_open() const` ([ifstream.members]/3, [ofstream.members]/3,
[fstream.members]/3): equivalent to `return rdbuf()->is_open();`. -/
def isOpen (x : FStream k α H) : Bool := (x.rdbuf).1.isOpen

/-- [filebuf.general]/6: the native handle of an open stream is invalidated
when `close()` is called. -/
theorem isOpen_iff_nativeHandle (x : FStream k α H) :
    x.isOpen = true ↔ ∃ h, x.nativeHandle = some h :=
  Filebuf.isOpen_iff_nativeHandle_valid _

/-- `void open(const char* s, ios_base::openmode mode = …)`
([ifstream.members]/4, [ofstream.members]/4, [fstream.members]/4): calls
`rdbuf()->open(s, bufferMode mode)`; if that returns a null pointer, calls
`setstate(failbit)`. -/
def openFile (k : FStreamKind) (α H W : Type) (cs : CStdio W H) (x : FStream k α H) (w : W) (s : List Char) (mode : OpenMode) :
    FStream k α H × W :=
  let r := Filebuf.openWith cs x.sb w s (k.bufferMode mode)
  let ios := if r.ok then x.ios else (x.ios.setstate Iostate.fail).1
  ({ x with ios := ios, sb := ⟨r.st⟩ }, r.world)

/-- A failed open (including an open of an already open stream) sets
`failbit`; the buffer is as `open` left it. -/
theorem open_fail_sets_failbit (k : FStreamKind) (α H W : Type) (cs : CStdio W H) (x : FStream k α H) (w : W) (s : List Char) (mode : OpenMode)
    (h : (Filebuf.openWith cs x.sb w s (k.bufferMode mode)).ok = false) :
    Iostate.and ((openFile k α H W cs x w s mode).1.ios.rdstate) Iostate.fail = Iostate.fail ∧
      (openFile k α H W cs x w s mode).1.sb.st = (Filebuf.openWith cs x.sb w s (k.bufferMode mode)).st := by
  simp only [openFile, h]
  exact ⟨IosState.setstate_sets _ _, trivial⟩

/-- A successful open leaves the stream state and opens the file. -/
theorem open_ok (k : FStreamKind) (α H W : Type) (cs : CStdio W H) (x : FStream k α H) (w : W) (s : List Char) (mode : OpenMode)
    (h : (Filebuf.openWith cs x.sb w s (k.bufferMode mode)).ok = true) :
    (openFile k α H W cs x w s mode).1.ios = x.ios ∧ (openFile k α H W cs x w s mode).1.isOpen = true := by
  simp only [openFile, h, isOpen, rdbuf]
  exact ⟨rfl, (Filebuf.openWith_ok cs _ w s _ h).1⟩

/-- `void close()` ([ifstream.members]/5, [ofstream.members]/5,
[fstream.members]/5): calls `rdbuf()->close()` and, if that function
returns a null pointer, calls `setstate(failbit)`. -/
def closeFile (k : FStreamKind) (α H W : Type) (prim : Filebuf.CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W))
    (x : FStream k α H) (w : W) : FStream k α H × W :=
  match Filebuf.closeWith prim x.sb w with
  | (outcome, st, w') =>
    let ios := if outcome == Filebuf.CloseOutcome.ok then x.ios else (x.ios.setstate Iostate.fail).1
    ({ x with ios := ios, sb := ⟨st⟩ }, w')

/-- A failed `close()` (including the case of a stream that is not open)
sets `failbit`. -/
theorem close_fail_sets_failbit (k : FStreamKind) (α H W : Type) (prim) (x : FStream k α H) (w : W)
    (h : (Filebuf.closeWith prim x.sb w).1 ≠ Filebuf.CloseOutcome.ok) :
    Iostate.and ((closeFile k α H W prim x w).1.ios.rdstate) Iostate.fail = Iostate.fail := by
  rw [closeFile]
  cases hc : Filebuf.closeWith prim x.sb w with
  | mk o rest =>
    cases rest with
    | mk st w' =>
      rw [hc] at h
      dsimp only
      have ho : o ≠ Filebuf.CloseOutcome.ok := h
      rw [show (o == Filebuf.CloseOutcome.ok) = false from by simp [ho]]
      simp only [Bool.false_eq_true, ite_false]
      exact IosState.setstate_sets _ _

/-- A successful `close()` closes the file and keeps the stream state. -/
theorem close_ok (k : FStreamKind) (α H W : Type)
    (prim : Filebuf.CloseStep → FileBufState H → W → Option (Bool × FileBufState H × W))
    (hstep : ∀ step st w ok st' w', prim step st w = some (ok, st', w') → st'.file = st.file)
    (hfclose : ∀ st w, ∃ r w', prim Filebuf.CloseStep.fclose st w = some (r, { st with file := none }, w'))
    (x : FStream k α H) (w : W) (h : (Filebuf.closeWith prim x.sb w).1 = Filebuf.CloseOutcome.ok) :
    (closeFile k α H W prim x w).1.ios = x.ios ∧ (closeFile k α H W prim x w).1.isOpen = false := by
  rw [closeFile]
  cases hc : Filebuf.closeWith prim x.sb w with
  | mk o rest =>
    cases rest with
    | mk st w' =>
      rw [hc] at h
      dsimp only
      simp only [isOpen, rdbuf]
      have ho : o = Filebuf.CloseOutcome.ok := h
      rw [ho]
      simp only [beq_self_eq_true, ite_true]
      refine ⟨trivial, ?_⟩
      have hcl := Filebuf.closeWith_closes_file prim hstep hfclose x.sb w
      rw [hc] at hcl
      exact hcl

end FStream

end CppStd.Iostreams.Part07
