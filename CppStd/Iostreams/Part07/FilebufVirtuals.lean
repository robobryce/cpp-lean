import CppStd.Iostreams.Part07.Filebuf

/-!
# [filebuf.virtuals]: the overridden virtual functions of `basic_filebuf` —
`showmanyc`, `underflow`, `uflow`, `pbackfail`, `overflow`, `setbuf`,
`seekoff`, `seekpos`, `sync` and `imbue`.

The C standard file interface `CStdio W H` and the facet `a_codecvt`
(`Codecvt α State`) are parameters of the operations, as in the draft; the
intern characters are of type `α` and `IntType` is modelled by `Option α`
(`none` is `traits::eof()`, `some c` is `traits::not_eof(c)` for the
character `c` returned).
-/

namespace CppStd.Iostreams.Part07

/-! ## [filebuf.virtuals]/1–2 `showmanyc` -/

/-- [filebuf.virtuals]/1–2: `showmanyc()` behaves like
`basic_streambuf::showmanyc()` ([streambuf.virtuals]: returns the number of
characters known to be available, 0 by default); an implementation may
override it when it can determine whether more characters can be read. -/
def showmanycDefault : Int := 0

/-! ## [filebuf.virtuals]/2–4 `underflow` -/

/-- The outcome of the conversion loop of `underflow`. -/
inductive UnderflowResult (α State : Type) where
  /-- The input sequence is at end-of-file: returns `traits::eof()`. -/
  | eof
  /-- The conversion failed: returns `traits::eof()`. -/
  | error
  /-- `out` are the characters between `intern_buf` and `intern_end`,
  converted from the extern bytes consumed; `positions` is the position
  (`fpos_t`) corresponding to each of them. -/
  | chars (out : List α) (positions : List (FPos State))

/-- The positions recovered by a successful conversion, if any. -/
def UnderflowResult.positions? : UnderflowResult α State → Option (List (FPos State))
  | .chars _ ps => some ps
  | _ => none

/-- The conversion step of `underflow` ([filebuf.virtuals]/2):
`a_codecvt.in(state, extern_buf, extern_buf + XSIZE, extern_end, intern_buf,
intern_buf + ISIZE, intern_end)` applied to the extern bytes read into
`extern_buf` and an intern buffer of capacity `isize`. If the result
indicates that the intern buffer ran out of space (`incomplete`), the call is
retried with a larger intern buffer; `fuel` bounds the number of
retries. -/
def underflowLoop (cv : Codecvt α State) (bytes : List Char) (isize : Nat) (fuel : Nat) :
    UnderflowResult α State :=
  match fuel with
  | 0 => .error
  | fuel + 1 =>
    match cv.inConv bytes isize with
    | (CodecvtResult.error, _, _) => .error
    | (CodecvtResult.incomplete, _, _) => underflowLoop cv bytes (2 * isize + 1) fuel
    | (_, n, out) =>
      if bytes.isEmpty then .eof
      else .chars out ((List.range out.length).map fun k => cv.posOf (bytes.take n) k)

/-- If the conversion succeeds (`ok` or `noconv`) on non-empty input, the
loop stops with the characters produced and one recovered position per
character. -/
theorem underflowLoop_of_ok (cv : Codecvt α State) (bytes : List Char) {isize : Nat} (fuel : Nat)
    {r : CodecvtResult} {n : Nat} {out : List α} (h : cv.inConv bytes isize = (r, n, out))
    (hr : r = CodecvtResult.ok ∨ r = CodecvtResult.noconv) (hb : bytes.isEmpty = false) :
    underflowLoop cv bytes isize (fuel + 1) =
      .chars out ((List.range out.length).map fun k => cv.posOf (bytes.take n) k) := by
  rcases hr with rfl | rfl
  · rw [underflowLoop, h]; simp [hb]
  · simp only [underflowLoop, h]
    simp [hb]

/-- [filebuf.virtuals]/2: the class can recover the position
corresponding to each character between `intern_buf` and `intern_end`:
one position per character, computed from the extern bytes consumed. -/
theorem underflowLoop_positions (cv : Codecvt α State) (bytes : List Char) {isize : Nat}
    {r : CodecvtResult} {n : Nat} {out : List α} (h : cv.inConv bytes isize = (r, n, out))
    (hr : r = CodecvtResult.ok ∨ r = CodecvtResult.noconv) (hb : bytes.isEmpty = false) :
    (underflowLoop cv bytes isize 1).positions? = some ((List.range out.length).map fun k => cv.posOf (bytes.take n) k) ∧
      ((underflowLoop cv bytes isize 1).positions?).map List.length = some out.length := by
  rw [underflowLoop_of_ok cv bytes 0 h hr hb]
  simp [UnderflowResult.positions?]

/-- End of file (an empty `extern_buf`) never produces characters. -/
theorem underflowLoop_empty (cv : Codecvt α State) (fuel : Nat) :
    ∀ isize (out : List α) (ps : List (FPos State)), underflowLoop cv [] isize fuel ≠ .chars out ps := by
  induction fuel with
  | zero => intro isize out ps h; simp [underflowLoop] at h
  | succ n ih =>
    intro isize out ps
    simp only [underflowLoop]
    split
    · intro h; cases h
    · intro h; exact ih _ _ _ h
    · simp only [List.isEmpty_nil, ite_true]
      intro h; cases h

/-- `incomplete` makes the loop retry with a larger intern buffer. -/
theorem underflowLoop_of_incomplete (cv : Codecvt α State) (bytes : List Char) (isize : Nat) (fuel : Nat)
    {n : Nat} {out : List α} (h : cv.inConv bytes isize = (CodecvtResult.incomplete, n, out)) :
    underflowLoop cv bytes isize (fuel + 1) =
      underflowLoop cv bytes (2 * isize + 1) fuel := by
  simp [underflowLoop, h]

/-- `error` from the conversion makes `underflow` fail. -/
theorem underflowLoop_of_error (cv : Codecvt α State) (bytes : List Char) (isize : Nat) (fuel : Nat)
    {n : Nat} {out : List α} (h : cv.inConv bytes isize = (CodecvtResult.error, n, out)) :
    underflowLoop cv bytes isize (fuel + 1) = .error := by
  simp [underflowLoop, h]

/-- The get area of a freshly read sequence of `n` characters starting at
address `a`: nothing consumed yet, so the first character is the one
returned. -/
def Area.ofChars (a : Nat) (n : Nat) : Area := ⟨some a, some a, some (a + n)⟩

@[simp] theorem Area.ofChars_offset (a n : Nat) : (Area.ofChars a n).offset = 0 := by
  simp [Area.ofChars, Area.offset]

/-- `gptr()--`: the next pointer of the get area is decremented. -/
def Area.decNext (a : Area) : Area := { a with next := a.begin.add (a.offset - 1) }

theorem Area.decNext_offset (a : Area) (h : 0 < a.offset) : a.decNext.offset = a.offset - 1 := by
  rcases hb : a.begin with _ | b
  · simp only [Area.offset, Ptr.diff, hb] at h
    simp at h
  · simp [Area.decNext, Area.offset, hb, Ptr.add, Ptr.add_diff]

/-- Whether `gptr() - eback() > 0`: a putback position is available in the
get area. -/
def Area.putbackAvailable (a : Area) : Bool :=
  match a.next, a.begin with
  | some n, some b => n > b
  | _, _ => false

theorem Area.putbackAvailable_iff (a : Area) : a.putbackAvailable = true ↔ 0 < a.offset := by
  simp only [Area.putbackAvailable, Area.offset, Ptr.diff]
  cases a.next <;> cases a.begin <;> simp <;> omega

/-- The three ways of putting back a character, in the order of the draft. -/
inductive PbackfailWay where
  /-- `c` is not eof, a putback position is available and
  `eq(to_char_type(c), gptr()[-1])`: `gptr()` is decremented. -/
  | sameChar
  /-- `c` is not eof, a putback position is available and the function may
  assign to it: `gptr()` is decremented and `c` stored there. -/
  | store
  /-- `c` is eof` and a putback position is (or can be made) available:
  `gptr()` is decremented. -/
  | eof
  /-- Failure: `traits::eof()` is returned. -/
  | fail
  deriving DecidableEq, Repr

/-- `int_type pbackfail(int_type c = traits::eof()) override`
([filebuf.virtuals]/4). Parameters: whether the function may make a putback
position available (`makePutback`; `gptr() - eback() > 0` is read from the
state), whether the previous character equals `to_char_type(c)`
(`prevEq`), whether the function is permitted to assign to the putback
position (`mayAssign`), and the value `traits::not_eof(traits::eof())`
(`notEofVal`). The result is the way chosen, the value returned (`none` =
`traits::eof()`) and the new state. -/
def pbackfail (f : Filebuf α H) (makePutback prevEq mayAssign : Bool) (notEofVal : α) (c : Option α) :
    PbackfailWay × Option α × FileBufState H :=
  if !f.isOpen then (PbackfailWay.fail, none, f.st)
  else match c with
    | none => if f.st.get.putbackAvailable || makePutback then
        (PbackfailWay.eof, some notEofVal, { f.st with get := f.st.get.decNext })
      else (PbackfailWay.fail, none, f.st)
    | some c =>
      if (f.st.get.putbackAvailable || makePutback) && prevEq then
        (PbackfailWay.sameChar, some c, { f.st with get := f.st.get.decNext })
      else if (f.st.get.putbackAvailable || makePutback) && mayAssign then
        (PbackfailWay.store, some c, { f.st with get := f.st.get.decNext })
      else (PbackfailWay.fail, none, f.st)

/-- Whether a putback position is available (`gptr() - eback() > 0`) or
can be made available. -/
def Filebuf.putbackPosition (f : Filebuf α H) (makePutback : Bool) : Bool :=
  f.st.get.putbackAvailable || makePutback

/-- If `is_open() == false`, the function always fails. -/
theorem pbackfail_not_open (f : Filebuf α H) (makePutback prevEq mayAssign : Bool) (notEofVal : α) (c : Option α)
    (h : f.isOpen = false) : pbackfail f makePutback prevEq mayAssign notEofVal c = (PbackfailWay.fail, none, f.st) := by
  simp [pbackfail, h]

/-- Way 1: the character is put back by decrementing the next pointer and
`c` is returned; nothing is stored. -/
theorem pbackfail_sameChar (f : Filebuf α H) (makePutback mayAssign : Bool) (notEofVal : α) (c : α)
    (h : f.isOpen = true) (hpos : f.putbackPosition makePutback = true) (heq : prevEq = true) :
    pbackfail f makePutback prevEq mayAssign notEofVal (some c) =
      (PbackfailWay.sameChar, some c, { f.st with get := f.st.get.decNext }) := by
  simp only [Filebuf.putbackPosition] at hpos
  simp [pbackfail, h, hpos, heq]

/-- Way 2: if the previous character differs and the function may assign,
`c` is stored at the decremented putback position and returned. -/
theorem pbackfail_store (f : Filebuf α H) (makePutback : Bool) (mayAssign : Bool) (notEofVal : α) (c : α)
    (h : f.isOpen = true) (hpos : f.putbackPosition makePutback = true) (heq : prevEq = false) (hm : mayAssign = true) :
    pbackfail f makePutback prevEq mayAssign notEofVal (some c) =
      (PbackfailWay.store, some c, { f.st with get := f.st.get.decNext }) := by
  simp only [Filebuf.putbackPosition] at hpos
  simp [pbackfail, h, hpos, heq, hm]

/-- Way 3: `c == eof()` with a putback position available: `not_eof(c)` is
returned and the next pointer decremented. -/
theorem pbackfail_eof (f : Filebuf α H) (makePutback prevEq mayAssign : Bool) (notEofVal : α)
    (h : f.isOpen = true) (hpos : f.putbackPosition makePutback = true) :
    pbackfail f makePutback prevEq mayAssign notEofVal none =
      (PbackfailWay.eof, some notEofVal, { f.st with get := f.st.get.decNext }) := by
  simp only [Filebuf.putbackPosition] at hpos
  simp [pbackfail, h, hpos]

/-- Without a putback position the function fails. -/
theorem pbackfail_none_no_position (f : Filebuf α H) (makePutback prevEq mayAssign : Bool) (notEofVal : α)
    (h : f.isOpen = true) (hpos : f.st.get.putbackAvailable = false) (hm : makePutback = false) :
    pbackfail f makePutback prevEq mayAssign notEofVal none = (PbackfailWay.fail, none, f.st) := by
  simp only [pbackfail, h, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by simp [hpos, hm])]

/-- Without a putback position the function fails. -/
theorem pbackfail_some_no_position (f : Filebuf α H) (makePutback prevEq mayAssign : Bool) (notEofVal : α) (c : α)
    (h : f.isOpen = true) (hpos : f.st.get.putbackAvailable = false) (hm : makePutback = false) :
    pbackfail f makePutback prevEq mayAssign notEofVal (some c) = (PbackfailWay.fail, none, f.st) := by
  simp only [pbackfail, h, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by simp [hpos, hm]),
      ite_eq_right (by simp [hpos, hm])]

/-- [filebuf.virtuals]/4 (remarks): the function does not put back a
character directly to the input sequence — in the model the file is never
written by `pbackfail` (no file operation is performed). -/
theorem pbackfail_no_file_write (f : Filebuf α H) (makePutback prevEq mayAssign : Bool) (notEofVal : α) (c : Option α) :
    (pbackfail f makePutback prevEq mayAssign notEofVal c).2.2.file = f.st.file := by
  cases ho : f.isOpen <;> simp only [pbackfail, ho, Bool.not_true, Bool.not_false, ite_true]
  · cases c with
    | none => cases hh : (f.st.get.putbackAvailable || makePutback) <;> simp
    | some c =>
      cases hh : (f.st.get.putbackAvailable || makePutback) <;>
        cases hp : prevEq <;> cases hm : mayAssign <;> simp [*]

/-! ## [filebuf.virtuals]/5 `overflow` -/

/-- The conversion loop of `overflow` ([filebuf.virtuals]/5): consuming
`chars` (the intern characters `b .. p`) by converting `XSIZE`
characters at a time and writing the extern bytes to the file. Returns the
file system and whether output succeeded. `fuel` bounds the number of
rounds. -/
def overflowLoop (cs : CStdio W H) (cv : Codecvt α State) (h : H) (xsize : Nat) :
    List α → Nat → W → W × Bool
  | [], _, w => (w, true)
  | _ :: _, 0, w => (w, false)
  | chars, fuel + 1, w =>
    let write (xs : List Char) (w : W) : W × Bool :=
      ((cs.fwrite w h xs).2, (cs.fwrite w h xs).1)
    match cv.outConv chars xsize with
    | (CodecvtResult.error, _, _) => (w, false)
    | (CodecvtResult.noconv, _, xs) =>
      -- output characters from `b` up to (and not including) `p`
      write xs w
    | (r, n, xs) =>
      let (w1, ok1) := write xs w
      if !ok1 then (w1, false) -- output failed: fail without repeating
      else if r == CodecvtResult.incomplete then
        -- repeat using characters from `end` to `p`
        overflowLoop cs cv h xsize (chars.drop n) fuel w1
      else if n == 0 && !(chars.isEmpty) then
        -- `b != p` and `b == end`: xbuf is not large enough
        overflowLoop cs cv h (2 * xsize) chars fuel w1
      else (w1, true)

/-- `int_type overflow(int_type c = traits::eof()) override`
([filebuf.virtuals]/5): `chars` are the intern characters in the put area
(`pbase() .. pptr()`, plus `c` unless `c` is eof). Fails if
`is_open() == false` or when the conversion or output fails; on success
the put area is consumed (`pptr() == pbase()`), the last operation is
recorded as `overflow` and an observable checkpoint is established. -/
def overflow (cs : CStdio W H) (cv : Codecvt α State) (f : Filebuf α H) (h : H) (xsize fuel : Nat)
    (chars : List α) (w : W) : Bool × FileBufState H × W :=
  if !f.isOpen then (false, f.st, w)
  else
    let r := overflowLoop cs cv h xsize chars fuel w
    if r.2 then (true, { f.st with put := f.st.put.setNext f.st.put.begin, lastOp := LastOp.overflow }, r.1)
    else (false, { f.st with lastOp := LastOp.overflow }, r.1)

/-- If `is_open() == false`, the function always fails and does not touch
the file system. -/
theorem overflow_not_open (cs : CStdio W H) (cv : Codecvt α State) (f : Filebuf α H) (h : H)
    (xsize fuel : Nat) (chars : List α) (w : W) (ho : f.isOpen = false) :
    overflow cs cv f h xsize fuel chars w = (false, f.st, w) := by
  simp [overflow, ho]

/-- With the identity facet and nothing to write, output succeeds
without touching the file. -/
theorem overflow_identity_nil (cs : CStdio W H) (f : Filebuf Char H) (h : H) (xsize : Nat)
    (w : W) (ho : f.isOpen = true) :
    overflow cs Codecvt.identity f h xsize 1 [] w =
      (true, { f.st with put := f.st.put.setNext f.st.put.begin, lastOp := LastOp.overflow }, w) := by
  simp [overflow, overflowLoop, ho]

/-- With the identity facet and a successful write, output consumes all
characters and succeeds: the put area is emptied. -/
theorem overflow_identity (cs : CStdio W H) (f : Filebuf Char H) (h : H) (xsize : Nat)
    (c : Char) (cs' : List Char) (w : W) (hw : cs.fwrite w h (c :: cs') = (true, w'))
    (ho : f.isOpen = true) :
    overflow cs Codecvt.identity f h xsize 1 (c :: cs') w =
      (true, { f.st with put := f.st.put.setNext f.st.put.begin, lastOp := LastOp.overflow }, w') := by
  simp only [overflow, ho, Bool.not_true]
  have hc : Codecvt.identity.outConv (c :: cs') xsize =
      (CodecvtResult.noconv, (c :: cs').length, c :: cs') := by
    simp [Codecvt.identity]
  simp [overflowLoop, hc, hw]

/-- A failed write fails `overflow` without writing further. -/
theorem overflow_write_fails (cs : CStdio W H) (f : Filebuf Char H) (h : H) (xsize : Nat)
    (c : Char) (cs' : List Char) (w : W) (hw : cs.fwrite w h (c :: cs') = (false, w'))
    (ho : f.isOpen = true) :
    overflow cs Codecvt.identity f h xsize 1 (c :: cs') w = (false, { f.st with lastOp := LastOp.overflow }, w') := by
  simp only [overflow, ho, Bool.not_true]
  have hconv : Codecvt.identity.outConv (c :: cs') xsize =
      (CodecvtResult.noconv, (c :: cs').length, c :: cs') := by
    simp [Codecvt.identity]
  simp [overflowLoop, hconv, hw]

/-- [filebuf.virtuals]/5: after a successful call an observable
checkpoint has been established ([intro.abstract]) — recorded by a
`true` result together with the consumed put area. -/
def observableCheckpoint (r : Bool × FileBufState H × W) : Prop :=
  r.1 = true → r.2.1.put.next = r.2.1.put.begin ∧ r.2.1.lastOp = LastOp.overflow

theorem overflow_checkpoint (cs : CStdio W H) (cv : Codecvt α State) (f : Filebuf α H) (h : H)
    (xsize fuel : Nat) (chars : List α) (w : W) : observableCheckpoint (overflow cs cv f h xsize fuel chars w) := by
  by_cases ho : f.isOpen = true
  · by_cases hs : (overflowLoop cs cv h xsize chars fuel w).2 = true <;>
      simp [overflow, observableCheckpoint, ho, hs, Area.setNext]
  · simp [overflow, observableCheckpoint, ho]

/-! ## [filebuf.virtuals]/6 `setbuf` -/

/-- `basic_streambuf* setbuf(char_type* s, streamsize n) override`
([filebuf.virtuals]/6): `setbuf(0, 0)` before any I/O makes the stream
unbuffered; otherwise the result is implementation-defined. `s == nullptr`
is `none`. -/
def setbuf (f : Filebuf α H) (s : Option Ptr) (n : Nat) : FileBufState H × CppStd.BehaviorClass :=
  if s.isNone && n == 0 then
    if f.st.lastOp == LastOp.none && !f.st.get.hasBuffer && !f.st.put.hasBuffer then
      ({ f.st with unbuffered := true }, .defined)
    else (f.st, .implementationDefined)
  else (f.st, .implementationDefined)

/-- `setbuf(0, 0)` before any I/O makes the stream unbuffered. -/
theorem setbuf_zero_zero_before_io (f : Filebuf α H) (h : f.st.lastOp = LastOp.none)
    (hg : f.st.get.hasBuffer = false) (hp : f.st.put.hasBuffer = false) :
    setbuf f none 0 = ({ f.st with unbuffered := true }, .defined) := by
  simp [setbuf, h, hg, hp]

/-- ``Unbuffered'' means that `pbase()` and `pptr()` always return null:
the model records it in the `unbuffered` flag, and an unbuffered stream
produces output as soon as possible ([filebuf.virtuals]/6). -/
theorem setbuf_zero_zero_unbuffered (f : Filebuf α H) (h : f.st.lastOp = LastOp.none)
    (hg : f.st.get.hasBuffer = false) (hp : f.st.put.hasBuffer = false) :
    (setbuf f none 0).1.unbuffered = true := by
  rw [setbuf_zero_zero_before_io f h hg hp]

/-- `setbuf(0, 0)` after I/O has occurred is implementation-defined. -/
theorem setbuf_zero_zero_after_io (f : Filebuf α H) (h : f.st.lastOp ≠ LastOp.none) :
    setbuf f none 0 = (f.st, .implementationDefined) := by
  have : ¬(f.st.lastOp == LastOp.none && !f.st.get.hasBuffer && !f.st.put.hasBuffer) := by
    simp [h]
  simp [setbuf, this]

/-- After any I/O, or with other arguments, the effect is
implementation-defined and the state is not changed by this model. -/
theorem setbuf_otherwise (f : Filebuf α H) (s : Option Ptr) (n : Nat) (h : ¬(s.isNone && n == 0)) :
    setbuf f s n = (f.st, .implementationDefined) := by
  simp [setbuf, h]

/-! ## [filebuf.virtuals]/7 `seekoff` -/

/-- Table [filebuf.seekoff]: the `stdio` equivalent of `way`. -/
def seekoffWhence : SeekDir → String
  | .beg => "SEEK_SET"
  | .cur => "SEEK_CUR"
  | .«end» => "SEEK_END"

#guard seekoffWhence SeekDir.beg = "SEEK_SET"
#guard seekoffWhence SeekDir.cur = "SEEK_CUR"
#guard seekoffWhence SeekDir.«end» = "SEEK_END"

/-- ``The last operation was output'': the last virtual operation was
`overflow` or the put buffer is non-empty. -/
def lastOpWasOutput (st : FileBufState H) : Bool := st.lastOp == LastOp.overflow || st.put.offset > 0

/-- `pos_type seekoff(off_type off, ios_base::seekdir way, ios_base::openmode which)`
([filebuf.virtuals]/7). `width` is `a_codecvt.encoding()`. The
positioning fails if `is_open() == false` or `off != 0 && width <= 0`.
Otherwise, if `way != cur` or `off != 0`, and the last operation was
output, the output sequence is updated (`updateOutput`, i.e.
`overflow(eof)`) and any unshift sequence is written (`writeUnshift`, done
when `width < 0`). Then the position is sought with `fseek(file, width *
off, whence)` if `width > 0`, otherwise `fseek(file, 0, whence)`. The
result is the position stored by the seek (`mkPos`), if representable;
otherwise `pos_type(off_type(-1))`. -/
def seekoff (cs : CStdio W H) (cv : Codecvt α State)
    (updateOutput : FileBufState H → W → FileBufState H × W)
    (writeUnshift : FileBufState H → W → FileBufState H × W)
    (mkPos : W → Option (FPos State))
    (f : Filebuf α H) (h : H) (w : W) (off : Int) (way : SeekDir) :
    Option (FPos State) × FileBufState H × W :=
  let width := cv.encoding
  if !f.isOpen || (off != 0 && width <= 0) then (none, f.st, w)
  else
    let st1 := f.st
    -- update the output sequence and write any unshift sequence, if the
    -- last operation was output and (way != cur || off != 0)
    let p1 : FileBufState H × W :=
      if (way != SeekDir.cur || off != 0) && lastOpWasOutput st1 then
        let (st2, w2) := updateOutput st1 w
        if width < 0 then writeUnshift st2 w2 else (st2, w2)
      else (st1, w)
    let (st3, w3) := p1
    let (ok, w4) := cs.fseek w3 h (if width > 0 then width * off else 0) way
    if ok then
      match mkPos w4 with
      | some p => (some p, { st3 with lastOp := LastOp.seekoff }, w4)
      | none => (none, st3, w4)
    else (none, st3, w4)

/-- `pos_type(off_type(-1))`: the result of a failed positioning
operation. -/
def posTypeFail : Option (FPos State) := none

/-- The positioning fails without touching the file if the file is not
open. -/
theorem seekoff_not_open (cs : CStdio W H) (cv : Codecvt α State)
    (updateOutput : FileBufState H → W → FileBufState H × W)
    (writeUnshift : FileBufState H → W → FileBufState H × W)
    (mkPos : W → Option (FPos State)) (f : Filebuf α H) (h : H) (w : W) (off : Int) (way : SeekDir)
    (ho : f.isOpen = false) : seekoff cs cv updateOutput writeUnshift mkPos f h w off way = (none, f.st, w) := by
  simp [seekoff, ho]

/-- The positioning fails if `off != 0 && width <= 0`. -/
theorem seekoff_width_nonpos (cs : CStdio W H) (cv : Codecvt α State)
    (updateOutput : FileBufState H → W → FileBufState H × W)
    (writeUnshift : FileBufState H → W → FileBufState H × W)
    (mkPos : W → Option (FPos State)) (f : Filebuf α H) (h : H) (w : W) (off : Int) (way : SeekDir)
    (ho : f.isOpen = true) (hoff : off != 0) (hw : cv.encoding <= 0) :
    seekoff cs cv updateOutput writeUnshift mkPos f h w off way = (none, f.st, w) := by
  simp only [seekoff, ho, Bool.not_true, Bool.false_or]
  have h : (off != 0 && cv.encoding <= 0) = true := by simp [hoff, decide_eq_true, hw]
  simp [h]

/-- With a positive constant-width encoding the seek is `fseek(file, width
* off, whence)`; if it fails, `pos_type(off_type(-1))` is returned. -/
theorem seekoff_seek_fails (cs : CStdio W H) (cv : Codecvt α State)
    (updateOutput : FileBufState H → W → FileBufState H × W)
    (writeUnshift : FileBufState H → W → FileBufState H × W)
    (mkPos : W → Option (FPos State)) (f : Filebuf α H) (h : H) (w : W) (off : Int) (way : SeekDir)
    (ho : f.isOpen = true) (hw : cv.encoding > 0)
    (h1 : (if (way != SeekDir.cur || off != 0) && lastOpWasOutput f.st then
            if cv.encoding < 0 then writeUnshift (updateOutput f.st w).1 (updateOutput f.st w).2 else updateOutput f.st w
          else (f.st, w)) = (st', w'))
    (h2 : cs.fseek w' h (cv.encoding * off) way = (false, w'')) :
    seekoff cs cv updateOutput writeUnshift mkPos f h w off way = (none, st', w'') := by
  simp only [seekoff, ho, Bool.not_true, Bool.false_or]
  have h : (off != 0 && cv.encoding <= 0) = false := by
    have hp : 0 < cv.encoding := by omega
    cases hoff : (off != 0) with
    | false => simp
    | true => simp [hp]
  rw [ite_eq_right (by simp [h])]
  simp only [hw, ite_true]
  simp only [h1, h2]
  simp

/-- With a positive constant-width encoding, a successful seek whose
position is representable returns that position. -/
theorem seekoff_seek_succeeds (cs : CStdio W H) (cv : Codecvt α State)
    (updateOutput : FileBufState H → W → FileBufState H × W)
    (writeUnshift : FileBufState H → W → FileBufState H × W)
    (mkPos : W → Option (FPos State)) (f : Filebuf α H) (h : H) (w : W) (off : Int) (way : SeekDir)
    (ho : f.isOpen = true) (hw : cv.encoding > 0)
    (h1 : (if (way != SeekDir.cur || off != 0) && lastOpWasOutput f.st then
            if cv.encoding < 0 then writeUnshift (updateOutput f.st w).1 (updateOutput f.st w).2 else updateOutput f.st w
          else (f.st, w)) = (st', w'))
    (h2 : cs.fseek w' h (cv.encoding * off) way = (true, w''))
    (h3 : mkPos w'' = some p) :
    seekoff cs cv updateOutput writeUnshift mkPos f h w off way = (some p, { st' with lastOp := LastOp.seekoff }, w'') := by
  simp only [seekoff, ho, Bool.not_true, Bool.false_or]
  have h : (off != 0 && cv.encoding <= 0) = false := by
    have hp : 0 < cv.encoding := by omega
    cases hoff : (off != 0) with
    | false => simp
    | true => simp [hp]
  rw [ite_eq_right (by simp [h])]
  simp only [hw, ite_true]
  simp only [h1, h2, h3]
  simp

/-! ## [filebuf.virtuals]/8 `seekpos` -/

/-- `pos_type seekpos(pos_type sp, ios_base::openmode which)` ([filebuf.virtuals]/8):
alters the file position to `sp` by (1) updating the output sequence and
writing any unshift sequence if `(om & out) != 0`, (2) `fsetpos(file, sp)`,
(3) updating the input sequence if `(om & in) != 0`. Fails if
`is_open()` is `false`, if `sp` is invalid (`off == -1`), or if neither
sequence is positioned. Returns `sp` on success (`none` models
`pos_type(off_type(-1))`). -/
def seekpos (_cs : CStdio W H) (cv : Codecvt α State)
    (updateOutput : FileBufState H → W → FileBufState H × W)
    (writeUnshift : FileBufState H → W → FileBufState H × W)
    (updateInput : FileBufState H → FileBufState H)
    (fsetpos : W → H → FPos State → Bool × W)
    (f : Filebuf α H) (h : H) (w : W) (sp : FPos State) : Option (FPos State) × FileBufState H × W :=
  if !f.isOpen || sp.off == -1 || !(f.st.om.out || f.st.om.«in») then (none, f.st, w)
  else
    let p1 : FileBufState H × W :=
      if f.st.om.out then
        let (st2, w2) := updateOutput f.st w
        if cv.encoding < 0 then writeUnshift st2 w2 else (st2, w2)
      else (f.st, w)
    let (ok, w3) := fsetpos p1.2 h sp
    if ok then
      (some sp, { (if f.st.om.«in» then updateInput p1.1 else p1.1) with lastOp := LastOp.seekpos }, w3)
    else (none, p1.1, w3)

/-- A valid position is one produced by a previous `seekoff`/`seekpos`
(`off != -1`). -/
def FPos.isValid (sp : FPos State) : Prop := sp.off != -1

/-- Failure if the file is not open: nothing changes. -/
theorem seekpos_not_open (cs : CStdio W H) (cv : Codecvt α State)
    (updateOutput : FileBufState H → W → FileBufState H × W)
    (writeUnshift : FileBufState H → W → FileBufState H × W)
    (updateInput : FileBufState H → FileBufState H)
    (fsetpos : W → H → FPos State → Bool × W)
    (f : Filebuf α H) (h : H) (w : W) (sp : FPos State) (ho : f.isOpen = false) :
    seekpos cs cv updateOutput writeUnshift updateInput fsetpos f h w sp = (none, f.st, w) := by
  simp [seekpos, ho]

/-- [filebuf.virtuals]/8: if `sp` is an invalid stream position the
operation fails. -/
theorem seekpos_invalid (cs : CStdio W H) (cv : Codecvt α State)
    (updateOutput : FileBufState H → W → FileBufState H × W)
    (writeUnshift : FileBufState H → W → FileBufState H × W)
    (updateInput : FileBufState H → FileBufState H)
    (fsetpos : W → H → FPos State → Bool × W)
    (f : Filebuf α H) (h : H) (w : W) (sp : FPos State) (ho : f.isOpen = true)
    (hi : sp.off == -1) :
    seekpos cs cv updateOutput writeUnshift updateInput fsetpos f h w sp = (none, f.st, w) := by
  simp [seekpos, ho, hi]

/-- If `sp` has not been obtained by a previous positioning function on
the file the effects are undefined. -/
def seekposBehavior (spValid : Bool) : CppStd.BehaviorClass :=
  if spValid then .defined else .undefined

/-! ## [filebuf.virtuals]/9 `sync` -/

/-- `int sync() override` ([filebuf.virtuals]/9): if a put area exists,
calls `overflow` to write the characters and then `fflush(file)`; if a get
area exists, the effect is implementation-defined. Returns 0 on success,
-1 on failure. -/
def sync (cs : CStdio W H) (cv : Codecvt α State) (f : Filebuf α H) (h : H) (xsize fuel : Nat)
    (chars : List α) (w : W) : Int × CppStd.BehaviorClass × FileBufState H × W :=
  if f.st.put.hasBuffer then
    let r := overflow cs cv f h xsize fuel chars w
    if !r.1 then (-1, .defined, r.2.1, r.2.2)
    else
      let (ok, w') := cs.fflush r.2.2 h
      (if ok then 0 else -1, .defined, r.2.1, w')
  else (0, if f.st.get.hasBuffer then .implementationDefined else .defined, f.st, w)

/-- With neither area, `sync` succeeds and changes nothing. -/
theorem sync_no_areas (cs : CStdio W H) (cv : Codecvt α State) (f : Filebuf α H) (h : H) (xsize fuel : Nat)
    (chars : List α) (w : W) (hp : f.st.put.hasBuffer = false) (hg : f.st.get.hasBuffer = false) :
    sync cs cv f h xsize fuel chars w = (0, .defined, f.st, w) := by
  simp [sync, hp, hg]

/-- With a get area only, the effect is implementation-defined. -/
theorem sync_get_area (cs : CStdio W H) (cv : Codecvt α State) (f : Filebuf α H) (h : H) (xsize fuel : Nat)
    (chars : List α) (w : W) (hp : f.st.put.hasBuffer = false) (hg : f.st.get.hasBuffer = true) :
    sync cs cv f h xsize fuel chars w = (0, .implementationDefined, f.st, w) := by
  simp [sync, hp, hg]

/-! ## [filebuf.virtuals]/10 `imbue` -/

/-- `void imbue(const locale& loc) override` ([filebuf.virtuals]/10):
causes characters inserted or extracted after the call to be converted
according to `loc` until another call of `imbue`: the codecvt facet is
replaced. -/
def imbue (f : Filebuf α H) (loc : Nat) : Filebuf α H :=
  { f with st := { f.st with loc := loc } }

/-- [filebuf.virtuals]/10 (expects): if the file is not positioned at its
beginning and the encoding of the current locale is state-dependent
(`a_codecvt.encoding() == -1`), then that facet is the same as the
corresponding facet of `loc`. -/
def ImbuePrecondition (cv : Codecvt α State) (atBeginning : Bool) (cvSame : Prop) : Prop :=
  (atBeginning = false && cv.encoding == -1) → cvSame

theorem stateDependentImbueRequiresSameFacet (cv : Codecvt α State)
    (atBeginning : Bool) (cvSame : Prop) (h : atBeginning = false) (he : cv.encoding = -1) :
    ImbuePrecondition cv atBeginning cvSame → cvSame := by
  intro hp
  exact hp (by simp [h, he])

end CppStd.Iostreams.Part07
