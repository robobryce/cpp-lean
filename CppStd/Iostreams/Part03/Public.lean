import CppStd.Iostreams.Part03.Virtuals

/-!
# [streambuf.locales], [streambuf.buffer], [streambuf.pub.get], [streambuf.pub.pback]
# and [streambuf.pub.put]: the public member functions of `basic_streambuf`

Every public member function of `basic_streambuf` is a (possibly trivial)
wrapper around the state in `Members` and the virtual functions supplied by a
derived class (`Virtuals`). Each function below is stated with the "returns",
"effects" and "ensures" clauses of the draft; the virtual functions are
threaded through a `Virtuals` value so that derived-class behavior stays a
parameter.
-/

namespace CppStd.Iostreams.Part03

open Ptr Outcome

variable {charT Locale Self : Type} {tr : CharTraits charT}

/-! ## [streambuf.locales]: locales -/

/-- [streambuf.locales]/1 `locale pubimbue(const locale& loc);`:
\effects
Calls `imbue(loc)` and copies `loc` into the locale object held by `*this`.
\ensures
`loc == getloc()`. -/
def pubimbue (v : Virtuals tr Locale Self) (loc : Locale) (w : World charT Locale) :
    World charT Locale :=
  { w with st := { w.st with loc := loc, buf := v.imbue loc w.st.buf } }

theorem pubimbue_getloc (v : Virtuals tr Locale Self) (loc : Locale) (w : World charT Locale) :
    (pubimbue v loc w).st.loc = loc := rfl

theorem pubimbue_imbue (v : Virtuals tr Locale Self) (loc : Locale) (w : World charT Locale) :
    (pubimbue v loc w).st.buf = v.imbue loc w.st.buf := rfl

theorem pubimbue_store (v : Virtuals tr Locale Self) (loc : Locale) (w : World charT Locale) :
    (pubimbue v loc w).store = w.store := rfl

/-- [streambuf.locales]/2 `locale getloc() const;`:
\returns
A copy of the locale that was last passed to `pubimbue()`, or, if none has
been passed, a copy of a default-constructed `locale`. -/
def getloc (m : Members Locale) : Locale := m.loc

theorem getloc_defaultMembers (gl : Locale) : getloc (Members.defaultMembers gl) = gl := rfl

theorem getloc_after_pubimbue (v : Virtuals tr Locale Self) (loc : Locale) (w : World charT Locale) :
    getloc (pubimbue v loc w).st = loc := rfl

/-- [streambuf.locales]/3: `getloc()` returns the locale last passed to
`pubimbue()`, or a default-constructed `locale` if none has been passed. -/
theorem getloc_spec (v : Virtuals tr Locale Self) (loc : Locale) (w : World charT Locale) :
    getloc (pubimbue v loc w).st = loc := rfl

/-! ## [streambuf.buffer]: buffer management and positioning -/

/-- [streambuf.buffer]/1 `basic_streambuf* pubsetbuf(char_type* s, streamsize n);`:
\returns
`setbuf(s, n)`. -/
def pubsetbuf (v : Virtuals tr Locale Self) (s : Ptr) (n : Streamsize) (w : World charT Locale) :=
  v.setbuf s n w

theorem pubsetbuf_forwards (v : Virtuals tr Locale Self) (s : Ptr) (n : Streamsize) (w : World charT Locale) :
    pubsetbuf v s n w = v.setbuf s n w := rfl

/-- [streambuf.buffer]/2 `pos_type pubseekoff(off_type off, ios_base::seekdir way, ios_base::openmode which = in | out);`
\returns
`seekoff(off, way, which)`. -/
def pubseekoff (v : Virtuals tr Locale Self) (off : tr.off_type) (way : SeekDir) (which : OpenMode)
    : World charT Locale → Outcome tr.pos_type × World charT Locale := v.seekoff off way which

theorem pubseekoff_forwards (v : Virtuals tr Locale Self) (off : tr.off_type) (way : SeekDir)
    (which : OpenMode) : pubseekoff v off way which = v.seekoff off way which := rfl

/-- [streambuf.buffer]/3 `pos_type pubseekpos(pos_type sp, ios_base::openmode which = in | out);`
\returns
`seekpos(sp, which)`. -/
def pubseekpos (v : Virtuals tr Locale Self) (sp : tr.pos_type) (which : OpenMode)
    : World charT Locale → Outcome tr.pos_type × World charT Locale := v.seekpos sp which

theorem pubseekpos_forwards (v : Virtuals tr Locale Self) (sp : tr.pos_type) (which : OpenMode)
    : pubseekpos v sp which = v.seekpos sp which := rfl

/-- [streambuf.buffer]/4 `int pubsync();`
\returns
`sync()`. -/
def pubsync (v : Virtuals tr Locale Self) (w : World charT Locale) := v.sync w

theorem pubsync_forwards (v : Virtuals tr Locale Self) (w : World charT Locale) :
    pubsync v w = v.sync w := rfl

/-- The default `which` argument of `pubseekoff` and `pubseekpos` is
`ios_base::in | ios_base::out` ([streambuf.buffer]). -/
def inOrOutMode : OpenMode := { hasIn := true, hasOut := true }

/-! ## [streambuf.pub.get]: getting characters -/

/-- [streambuf.pub.get]/1 `streamsize in_avail();`
\returns
If a read position is available, `egptr() - gptr()`; otherwise `showmanyc()`. -/
def in_avail (v : Virtuals tr Locale Self) (w : World charT Locale) : Outcome Streamsize × World charT Locale :=
  if w.st.readPositionAvailable then (.returns (w.st.egptr.diff w.st.gptr), w)
  else v.showmanyc w

theorem in_avail_of_available (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.readPositionAvailable = true) :
    in_avail v w = (.returns (w.st.egptr.diff w.st.gptr), w) := by
  simp [in_avail, h]

theorem in_avail_of_unavailable (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.readPositionAvailable = false) :
    in_avail v w = v.showmanyc w := by
  simp [in_avail, h]

/-- [streambuf.pub.get]/4 `int_type sgetc();`
\returns
If the input sequence read position is not available, `underflow()`;
otherwise `traits::to_int_type(*gptr())`. -/
def sgetc [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale) :
    Outcome tr.int_type × World charT Locale :=
  if w.st.readPositionAvailable then (.returns (tr.to_int_type (w.store.read w.st.gptr)), w)
  else v.underflow w

/-- `int_type sbumpc();`: if the read position is unavailable returns
`uflow()`; otherwise returns `traits::to_int_type(*gptr())` and advances
the next pointer of the input sequence ([streambuf.pub.get]/3). -/
def sbumpc [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale) :
    Outcome tr.int_type × World charT Locale :=
  if w.st.readPositionAvailable then
    (.returns (tr.to_int_type (w.store.read w.st.gptr)), { w with st := w.st.gbump 1 })
  else v.uflow w

/-- [streambuf.pub.get]/2 `int_type snextc();`
\effects
Calls `sbumpc()`.
\returns
`traits::eof()` if that function returns `traits::eof()`; otherwise `sgetc()`. -/
def snextc [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale) :
    Outcome tr.int_type × World charT Locale :=
  match sbumpc v w with
  | (.throws, w') => (.throws, w')
  | (.returns c, w') =>
      if tr.IsEof c then (.returns tr.eof, w') else sgetc v w'

theorem snextc_eof [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (hr : sbumpc v w = (.returns c, w')) (he : tr.IsEof c = true) :
    snextc v w = (.returns tr.eof, w') := by
  simp [snextc, hr, he]

theorem snextc_next [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (hr : sbumpc v w = (.returns c, w')) (he : tr.IsEof c = false) :
    snextc v w = sgetc v w' := by
  simp [snextc, hr, he]

theorem snextc_throws [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (hr : sbumpc v w = (.throws, w')) : snextc v w = (.throws, w') := by
  simp only [snextc, hr]

/-- [streambuf.pub.get]/3 `int_type sbumpc();`
\effects
If the input sequence read position is not available, returns `uflow()`.
Otherwise, returns `traits::to_int_type(*gptr())` and increments the next
pointer for the input sequence. -/
theorem sbumpc_of_available [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.readPositionAvailable = true) :
    sbumpc v w =
      (.returns (tr.to_int_type (w.store.read w.st.gptr)), { w with st := w.st.gbump 1 }) := by
  simp [sbumpc, h]

theorem sbumpc_of_unavailable [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.readPositionAvailable = false) : sbumpc v w = v.uflow w := by
  simp [sbumpc, h]

theorem sgetc_of_available [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.readPositionAvailable = true) :
    sgetc v w = (.returns (tr.to_int_type (w.store.read w.st.gptr)), w) := by
  simp [sgetc, h]

theorem sgetc_of_unavailable [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.readPositionAvailable = false) : sgetc v w = v.underflow w := by
  simp [sgetc, h]

/-- [streambuf.pub.get]/5 `streamsize sgetn(char_type* s, streamsize n);`
\returns
`xsgetn(s, n)`. -/
def sgetn (v : Virtuals tr Locale Self) (n : Streamsize) (w : World charT Locale) :=
  v.xsgetn n w

theorem sgetn_forwards (v : Virtuals tr Locale Self) (n : Streamsize) (w : World charT Locale) :
    sgetn v n w = v.xsgetn n w := rfl

/-- [streambuf.pub.get]/6: `sgetc()` and `sbumpc()` behave as one another
when no read position is available, except that `sbumpc()` consults `uflow()`
rather than `underflow()`. -/
theorem sgetc_sbumpc_unavailable [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.readPositionAvailable = false) (hu : v.uflow w = v.underflow w) :
    sgetc v w = sbumpc v w := by
  simp [sgetc, sbumpc, h, hu]

/-! ## [streambuf.pub.pback]: putback -/

/-- The putback position of the input sequence is available and the character
`c` equals the character before the read position: the precondition for the
non-`pbackfail` branch of `sputbackc()` and `sungetc()`. -/
def putbackOk [Inhabited charT] (tr : CharTraits charT) (w : World charT Locale) (c : charT) : Bool :=
  w.st.putbackPositionAvailable && tr.eq c (w.store.read w.st.gptr.pred)

theorem putbackOk_iff [Inhabited charT] (tr : CharTraits charT) (w : World charT Locale) (c : charT) :
    putbackOk tr w c = true ↔
      w.st.putbackPositionAvailable = true ∧ tr.eq c (w.store.read w.st.gptr.pred) = true := by
  simp [putbackOk, Bool.and_eq_true]

/-- [streambuf.pub.pback]/1 `int_type sputbackc(char_type c);`
\effects
If the input sequence putback position is not available, or if
`traits::eq(c, gptr()[-1])` is `false`, returns
`pbackfail(traits::to_int_type(c))`. Otherwise, decrements the next pointer
for the input sequence and returns `traits::to_int_type(*gptr())`. -/
def sputbackc [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale) :
    Outcome tr.int_type × World charT Locale :=
  if putbackOk tr w c then
    let w' := { w with st := w.st.gbump (-1) }
    (.returns (tr.to_int_type (w'.store.read w'.st.gptr)), w')
  else v.pbackfail (tr.to_int_type c) w

/-- [streambuf.pub.pback]/2 `int_type sungetc();`
\effects
If the input sequence putback position is not available, returns `pbackfail()`.
Otherwise, decrements the next pointer for the input sequence and returns
`traits::to_int_type(*gptr())`. -/
def sungetc [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale) :
    Outcome tr.int_type × World charT Locale :=
  if w.st.putbackPositionAvailable then
    let w' := { w with st := w.st.gbump (-1) }
    (.returns (tr.to_int_type (w'.store.read w'.st.gptr)), w')
  else v.pbackfail tr.eof w

theorem sputbackc_of_ok [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale)
    (h : putbackOk tr w c = true) :
    sputbackc v c w =
      (.returns (tr.to_int_type (({ w with st := w.st.gbump (-1) }).store.read
        ({ w with st := w.st.gbump (-1) }).st.gptr)), { w with st := w.st.gbump (-1) }) := by
  simp [sputbackc, h]

theorem sputbackc_of_fail [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale)
    (h : putbackOk tr w c = false) : sputbackc v c w = v.pbackfail (tr.to_int_type c) w := by
  simp [sputbackc, h]

theorem sungetc_of_ok [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.putbackPositionAvailable = true) :
    sungetc v w =
      (.returns (tr.to_int_type (({ w with st := w.st.gbump (-1) }).store.read
        ({ w with st := w.st.gbump (-1) }).st.gptr)), { w with st := w.st.gbump (-1) }) := by
  simp [sungetc, h]

theorem sungetc_of_fail [Inhabited charT] (v : Virtuals tr Locale Self) (w : World charT Locale)
    (h : w.st.putbackPositionAvailable = false) : sungetc v w = v.pbackfail tr.eof w := by
  simp [sungetc, h]

/-- [streambuf.pub.pback]/1: when the putback position is unavailable,
`sputbackc(c)` reduces to `pbackfail(traits::to_int_type(c))`. -/
theorem sputbackc_fail_of_no_putback [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale)
    (h : w.st.putbackPositionAvailable = false) :
    sputbackc v c w = v.pbackfail (tr.to_int_type c) w := by
  have hf : putbackOk tr w c = false := by
    simp [putbackOk, h]
  exact sputbackc_of_fail v c w hf

/-- [streambuf.pub.pback]/1: when the putback position is available but
`traits::eq(c, gptr()[-1])` is `false`, `sputbackc(c)` reduces to
`pbackfail(traits::to_int_type(c))`. -/
theorem sputbackc_fail_of_ne [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale)
    (hp : w.st.putbackPositionAvailable = true)
    (he : tr.eq c (w.store.read w.st.gptr.pred) = false) :
    sputbackc v c w = v.pbackfail (tr.to_int_type c) w := by
  have hf : putbackOk tr w c = false := by
    simp [putbackOk, hp, he]
  exact sputbackc_of_fail v c w hf

/-! ## [streambuf.pub.put]: putting characters -/

/-- [streambuf.pub.put]/1 `int_type sputc(char_type c);`
\effects
If the output sequence write position is not available, returns `overflow(c)`.
Otherwise, stores `c` at the next pointer of the output sequence, increments
the next pointer and returns `traits::to_int_type(c)`. -/
def sputc [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale) :
    Outcome tr.int_type × World charT Locale :=
  if w.st.writePositionAvailable then
    (.returns (tr.to_int_type c),
      { w with st := w.st.pbump 1, store := w.store.write w.st.pptr c })
  else v.overflow (tr.to_int_type c) w

/-- [streambuf.pub.put]/2 `streamsize sputn(const char_type* s, streamsize n);`
\returns
`xsputn(s, n)`. -/
def sputn (v : Virtuals tr Locale Self) (s : List charT) (n : Streamsize) (w : World charT Locale) :=
  v.xsputn s n w

theorem sputc_of_available [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale)
    (h : w.st.writePositionAvailable = true) :
    sputc v c w =
      (.returns (tr.to_int_type c),
        { w with st := w.st.pbump 1, store := w.store.write w.st.pptr c }) := by
  simp [sputc, h]

theorem sputc_of_unavailable [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale)
    (h : w.st.writePositionAvailable = false) : sputc v c w = v.overflow (tr.to_int_type c) w := by
  simp [sputc, h]

/-- [streambuf.pub.put]/1: on the available-write-position branch the next
pointer of the output sequence is incremented by one. -/
theorem sputc_pptr [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale)
    (h : w.st.writePositionAvailable = true) (r : Outcome tr.int_type × World charT Locale)
    (hr : sputc v c w = r) : r.2.st.pptr = w.st.pptr.succ := by
  rw [sputc_of_available v c w h] at hr
  subst hr
  rfl

/-- [streambuf.pub.put]/1: on the available-write-position branch `c` is
stored at the next pointer of the output sequence. -/
theorem sputc_stores [Inhabited charT] (v : Virtuals tr Locale Self) (c : charT) (w : World charT Locale)
    (h : w.st.writePositionAvailable = true) (r : Outcome tr.int_type × World charT Locale)
    (hr : sputc v c w = r) : r.2.store = w.store.write w.st.pptr c := by
  rw [sputc_of_available v c w h] at hr
  subst hr
  rfl

theorem sputn_forwards (v : Virtuals tr Locale Self) (s : List charT) (n : Streamsize)
    (w : World charT Locale) : sputn v s n w = v.xsputn s n w := rfl



/-! ## Default behaviors of the put-back and put virtual functions -/

variable [Inhabited charT]

/-- [streambuf.virt.pback]/1: the default `pbackfail(int_type c)` returns
`traits::eof()` (and leaves the object unchanged). -/
def Virtuals.defaultPbackfail (tr : CharTraits charT) (v : Virtuals tr Locale Self)
    (c : tr.int_type) (w : World charT Locale) : Outcome tr.int_type × World charT Locale :=
  (.returns tr.eof, w)

/-- [streambuf.virt.pback]/1–4: `pbackfail()` is called only when the
putback position is unavailable, `gptr()` is null, `gptr() == eback()`, or
`traits::eq(to_char_type(c), gptr()[-1])` is false. -/
def PbackfailCondition (tr : CharTraits charT) (w : World charT Locale) (c : tr.int_type) : Prop :=
  w.st.putbackPositionAvailable = false ∨ w.st.gptr.isNull = true ∨ w.st.gptr = w.st.eback ∨
    tr.eq (tr.to_char_type c) (w.store.read w.st.gptr.pred) = false

/-- [streambuf.virt.put]/3–5: the default `overflow(int_type c)` returns
`traits::eof()`, thereby reporting that no characters were consumed. -/
def Virtuals.defaultOverflow (tr : CharTraits charT) (v : Virtuals tr Locale Self)
    (c : tr.int_type) (w : World charT Locale) : Outcome tr.int_type × World charT Locale :=
  (.returns tr.eof, w)

/-- [streambuf.virt.put]/3: the *pending sequence* for `overflow(c)` is the
concatenation of the `pptr() - pbase()` characters beginning at `pbase()`
(or the empty sequence if `pbase()` is null) and, unless `c` denotes
`traits::eof()`, the sequence consisting of `c`. -/
def PutPendingSequence (tr : CharTraits charT) (w : World charT Locale) (c : tr.int_type) :
    List charT :=
  (if w.st.pbase.isNull then [] else w.store.chars w.st.pbase w.st.pptr) ++
    (if tr.IsEof c then [] else [tr.to_char_type c])

theorem putPendingSequence_of_eof (tr : CharTraits charT) (w : World charT Locale) {c : tr.int_type}
    (he : tr.IsEof c = true) : PutPendingSequence tr w c =
      (if w.st.pbase.isNull then [] else w.store.chars w.st.pbase w.st.pptr) := by
  simp [PutPendingSequence, he]

/-- [streambuf.virt.put]/1: `xsputn(s, n)` writes up to `n` characters as if
by repeated calls to `sputc(c)`, stopping when `n` characters have been
written or a call to `sputc(c)` would return `traits::eof()`. Whether
`overflow()` is called when `pptr() == epptr()` becomes true is unspecified. -/
def defaultXsputn (v : Virtuals tr Locale Self) : Nat → List charT → World charT Locale →
    Outcome Streamsize × World charT Locale
  | 0, _, w => (.returns 0, w)
  | k + 1, cs, w =>
      match cs.head? with
      | none => (.returns 0, w)
      | some c =>
        match sputc v c w with
        | (.throws, w') => (.throws, w')
        | (.returns e, w') =>
          if tr.IsEof e then (.returns 0, w')
          else
            match defaultXsputn v k cs.tail w' with
            | (.throws, w'') => (.throws, w'')
            | (.returns n, w'') => (.returns (n + 1), w'')

theorem defaultXsputn_zero (v : Virtuals tr Locale Self) (cs : List charT) (w : World charT Locale) :
    defaultXsputn v 0 cs w = (.returns 0, w) := rfl

theorem defaultXsputn_nil (v : Virtuals tr Locale Self) (k : Nat) (w : World charT Locale) :
    defaultXsputn v k [] w = (.returns 0, w) := by
  cases k with
  | zero => rfl
  | succ k => rfl

/-- [streambuf.virt.put]/2: the default `xsputn` returns the number of
characters written, which is at most `n` and at most the number of characters
supplied. -/
theorem defaultXsputn_le (v : Virtuals tr Locale Self) :
    ∀ (k : Nat) (cs : List charT) (w : World charT Locale),
      (∃ (m : Nat) (w' : World charT Locale), defaultXsputn v k cs w = (.returns (Int.ofNat m : Streamsize), w') ∧
          m ≤ k ∧ m ≤ cs.length) ∨
        (∃ w' : World charT Locale, defaultXsputn v k cs w = (.throws, w')) := by
  intro k
  induction k with
  | zero => intro cs w; exact Or.inl ⟨0, w, rfl, Nat.zero_le _, Nat.zero_le _⟩
  | succ k ih =>
    intro cs w
    match cs with
    | [] =>
      refine Or.inl ⟨0, w, ?_, Nat.zero_le _, Nat.zero_le _⟩
      simp only [defaultXsputn, List.head?_nil]
      rfl
    | c :: cs =>
      cases hs : sputc v c w with
      | mk r w2 =>
        cases r with
        | throws =>
          refine Or.inr ⟨w2, ?_⟩
          simp only [defaultXsputn, List.head?_cons, hs]
        | returns e =>
          cases he : tr.IsEof e with
          | true =>
            refine Or.inl ⟨0, w2, ?_, Nat.zero_le _, Nat.zero_le _⟩
            simp only [defaultXsputn, List.head?_cons, hs, he, ite_true]
            rfl
          | false =>
            rcases ih cs w2 with ⟨m, w3, hr, hm, hl⟩ | ⟨w3, hr⟩
            · simp only [defaultXsputn, List.head?_cons, List.tail_cons, hs, he, Bool.false_eq_true, ite_false, hr, List.length_cons]
              exact Or.inl ⟨m + 1, w3, rfl, Nat.succ_le_succ hm, Nat.succ_le_succ hl⟩
            · simp only [defaultXsputn, List.head?_cons, List.tail_cons, hs, he, Bool.false_eq_true, ite_false, hr]
              exact Or.inr ⟨w3, rfl⟩

/-- [streambuf.virt.put]/4–7: constraints on every overriding definition of
`overflow(c)`. After the call, with `r` the number of characters of the
pending sequence not consumed:
- if `r` is nonzero, `pbase()` and `pptr()` are set so that
  `pptr() - pbase() == r` and the `r` characters starting at `pbase()` are
  the associated output stream;
- if `r` is zero, either `pbase()` is null or `pbase() == pptr()` is a
  non-null value;
- the function may fail if appending a character fails or these rules
  cannot be established. -/
def OverflowConstraint (w w' : World charT Locale) (r : Int) : Prop :=
  (r ≠ 0 → w'.st.pptr.diff w'.st.pbase = r ∧ w'.st.pbase.sameArray w'.st.pptr) ∧
    (r = 0 → w'.st.pbase.isNull = true ∨
      (w'.st.pbase.isNull = false ∧ w'.st.pbase = w'.st.pptr))

/-- [streambuf.virt.put]/8: the default `overflow` returns `traits::eof()`,
which reports failure ([streambuf.virt.put]/8). -/
theorem defaultOverflow_eq (tr : CharTraits charT) (v : Virtuals tr Locale Self) (c : tr.int_type)
    (w : World charT Locale) : Virtuals.defaultOverflow tr v c w = (.returns tr.eof, w) := rfl

/-- [streambuf.virt.put]/5–6: the default `overflow` consumes nothing, so
`r` equals the length of the pending sequence and the pointers are
unchanged; the constraint is discharged by `r ≠ 0` only if the pointers were
already consistent, which the default guarantees trivially by never being
called with a pending sequence. -/
theorem defaultOverflow_no_consume (tr : CharTraits charT) (v : Virtuals tr Locale Self)
    (c : tr.int_type) (w : World charT Locale) :
    (Virtuals.defaultOverflow tr v c w).2.st = w.st := rfl

end CppStd.Iostreams.Part03
