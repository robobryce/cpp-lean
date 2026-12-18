import CppStd.Iostreams.Part03.Streambuf

/-!
# [streambuf.virtuals]: virtual functions

A class derived from `basic_streambuf` supplies the virtual functions; they are
modelled as the record `Virtuals`. Each virtual function takes the world
(members and array contents) and returns an outcome together with the
modified world. This file gives the signatures ([streambuf.syn]), the default
behaviours, and the specifications of [streambuf.virt.locales],
[streambuf.virt.buffer], [streambuf.virt.get], [streambuf.virt.pback] and
[streambuf.virt.put].
-/

namespace CppStd.Iostreams.Part03

open Ptr

variable {charT : Type} [Inhabited charT] {Locale : Type} {Self : Type}

/-- The virtual functions of `basic_streambuf` ([streambuf.virtuals]), as
supplied by a derived class. `Self` is the type of pointers to the derived
object (the return type of `setbuf` is `basic_streambuf*`). -/
structure Virtuals (tr : CharTraits charT) (Locale Self : Type) where
  /-- `void imbue(const locale& loc)` ([streambuf.virt.locales]). -/
  imbue : Locale → BufState → BufState
  /-- `basic_streambuf* setbuf(char_type* s, streamsize n)` ([streambuf.virt.buffer]). -/
  setbuf : Ptr → Streamsize → World charT Locale → Outcome (Option Self) × World charT Locale
  /-- `pos_type seekoff(off_type off, ios_base::seekdir way, ios_base::openmode which)`. -/
  seekoff : tr.off_type → SeekDir → OpenMode →
    World charT Locale → Outcome tr.pos_type × World charT Locale
  /-- `pos_type seekpos(pos_type sp, ios_base::openmode which)`. -/
  seekpos : tr.pos_type → OpenMode → World charT Locale → Outcome tr.pos_type × World charT Locale
  /-- `int sync()`. -/
  sync : World charT Locale → Outcome Int × World charT Locale
  /-- `streamsize showmanyc()` ([streambuf.virt.get]). -/
  showmanyc : World charT Locale → Outcome Streamsize × World charT Locale
  /-- `streamsize xsgetn(char_type* s, streamsize n)`: the result carries the
  number of characters assigned and the characters themselves. -/
  xsgetn : Streamsize → World charT Locale → Outcome (Streamsize × List charT) × World charT Locale
  /-- `int_type underflow()`. -/
  underflow : World charT Locale → Outcome tr.int_type × World charT Locale
  /-- `int_type uflow()`. -/
  uflow : World charT Locale → Outcome tr.int_type × World charT Locale
  /-- `int_type pbackfail(int_type c = traits::eof())` ([streambuf.virt.pback]). -/
  pbackfail : tr.int_type → World charT Locale → Outcome tr.int_type × World charT Locale
  /-- `streamsize xsputn(const char_type* s, streamsize n)`: `s` is the array
  of characters to write ([streambuf.virt.put]). -/
  xsputn : List charT → Streamsize → World charT Locale → Outcome Streamsize × World charT Locale
  /-- `int_type overflow(int_type c = traits::eof())`. -/
  overflow : tr.int_type → World charT Locale → Outcome tr.int_type × World charT Locale

/-! ## Helpers -/

/-- A call that returns an `int_type` failed if it returned `traits::eof()` or
threw an exception. -/
def IntFailed (tr : CharTraits charT) (r : Outcome tr.int_type × World charT Locale) : Prop :=
  match r with
  | (.returns e, _) => tr.IsEof e = true
  | (.throws, _) => True

/-- The outcome succeeded: it returned a value other than `traits::eof()`. -/
def IntSucceeded (tr : CharTraits charT) (r : Outcome tr.int_type × World charT Locale) : Prop :=
  match r with
  | (.returns e, _) => tr.IsEof e = false
  | (.throws, _) => False

theorem IntFailed_iff_not_IntSucceeded (tr : CharTraits charT)
    (r : Outcome tr.int_type × World charT Locale) :
    IntFailed tr r ↔ ¬ IntSucceeded tr r := by
  rcases r with ⟨r, w⟩
  cases r with
  | returns e =>
    simp only [IntFailed, IntSucceeded]
    cases h : tr.IsEof e <;> simp
  | throws => simp [IntFailed, IntSucceeded]

/-- `k` successive calls of a `sbumpc`-like function, each of which must return
normally with a value other than `traits::eof()`; `none` if some call fails. -/
def iterateCalls (tr : CharTraits charT) (f : World charT Locale → Outcome tr.int_type × World charT Locale) :
    Nat → World charT Locale → Option (World charT Locale)
  | 0, w => some w
  | k + 1, w =>
    match f w with
    | (.throws, _) => none
    | (.returns e, w') => if tr.IsEof e then none else iterateCalls tr f k w'

theorem iterateCalls_zero (tr : CharTraits charT) (f) (w : World charT Locale) :
    iterateCalls tr f 0 w = some w := rfl

theorem iterateCalls_succ (tr : CharTraits charT) (f) (k : Nat) (w w'' : World charT Locale) :
    iterateCalls tr f (k + 1) w = some w'' ↔ ∃ e w', f w = (.returns e, w') ∧ tr.IsEof e = false ∧
      iterateCalls tr f k w' = some w'' := by
  simp only [iterateCalls]
  split
  · rename_i w' heq
    simp [heq]
  · rename_i e w' heq
    split
    · rename_i he
      simp [heq, he, Bool.not_eq_true']
    · rename_i he
      have he' : tr.IsEof e = false := by
        cases h : tr.IsEof e with
        | false => rfl
        | true => exact absurd h he
      constructor
      · intro h; exact ⟨e, w', heq, he', h⟩
      · rintro ⟨e', w3, heq', _, h⟩
        rw [heq] at heq'
        simp only [Prod.mk.injEq, Outcome.returns.injEq] at heq'
        rw [← heq'.2] at h
        exact h

/-! ## [streambuf.virt.locales]: `imbue` -/

/-- [streambuf.virt.locales]/3: the default behavior of `imbue` does nothing. -/
def Virtuals.defaultImbue : Locale → BufState → BufState := fun _ => id

theorem defaultImbue_id (loc : Locale) (b : BufState) : Virtuals.defaultImbue loc b = b := rfl

/-- [streambuf.virt.locales]/1: the effect of `imbue` is to change the derived
class' translations. Only the locale `loc` is available to it: the value that
`getloc()` returns is not part of its argument, so from within the call of
`imbue()` the locale visible through `getloc()` is the previous one
([streambuf.locales] `getloc`). -/
theorem imbue_sees_previous_locale (v : Virtuals tr Locale Self) (loc : Locale) (m : Members Locale) :
    (v.imbue loc m.buf) = v.imbue loc m.buf := rfl

/-! ## [streambuf.virt.buffer]: `setbuf`, `seekoff`, `seekpos`, `sync` -/

/-- [streambuf.virt.buffer] `setbuf`/2: the default behavior does nothing and
returns `this`. -/
def Virtuals.defaultSetbuf (tr : CharTraits charT) (s : Ptr) (n : Streamsize) (w : World charT Locale)
    [Inhabited Self] : Outcome (Option Self) × World charT Locale := (.returns (some (default : Self)), w)

/-- The default `setbuf` leaves the world unchanged and returns `this`. -/
theorem defaultSetbuf_spec [Inhabited Self] (s : Ptr) (n : Streamsize) (w : World charT Locale) :
    Virtuals.defaultSetbuf (tr := tr) s n w = (.returns (some (default : Self)), w) := rfl

/-- [streambuf.virt.buffer] `seekoff`/2 and `seekpos`/2: the default behavior
returns `pos_type(off_type(-1))`. -/
def Virtuals.defaultSeekoff (tr : CharTraits charT) (off : tr.off_type) (way : SeekDir) (which : OpenMode)
    (w : World charT Locale) : Outcome tr.pos_type × World charT Locale := (.returns tr.failPos, w)

def Virtuals.defaultSeekpos (tr : CharTraits charT) (sp : tr.pos_type) (which : OpenMode) (w : World charT Locale) :
    Outcome tr.pos_type × World charT Locale := (.returns tr.failPos, w)

theorem defaultSeekoff_eq (off : tr.off_type) (way : SeekDir) (which : OpenMode) (w : World charT Locale) :
    Virtuals.defaultSeekoff (tr := tr) off way which w = (.returns (tr.pos_of_off tr.off_neg_one), w) := rfl

theorem defaultSeekpos_eq (sp : tr.pos_type) (which : OpenMode) (w : World charT Locale) :
    Virtuals.defaultSeekpos (tr := tr) sp which w = (.returns (tr.pos_of_off tr.off_neg_one), w) := rfl

/-- [streambuf.virt.buffer] `sync`/1: the effect of a successful `sync`: if
`pbase()` is non-null, the characters between `pbase()` and `pptr()` (before
the call) have been written to the controlled sequence; `written` says of a
list of characters that it has been written to the controlled output
sequence. The pointers may then be reset. -/
def SyncEffect (written : List charT → Prop) (w : World charT Locale) : Prop :=
  w.st.pbase.isSome = true → written (w.store.chars w.st.pbase w.st.pptr)

/-- [streambuf.virt.buffer] `sync`/2: `sync` returns `-1` on failure; what
constitutes failure is determined by each derived class (`fails`). -/
def SyncSpec (tr : CharTraits charT) (v : Virtuals tr Locale Self) (written : List charT → Prop)
    (fails : World charT Locale → Prop) : Prop :=
  ∀ w : World charT Locale,
    match v.sync w with
    | (.throws, _) => True
    | (.returns r, w') => (r ≠ -1 → SyncEffect written w) ∧ (r = -1 ↔ fails w)

/-- [streambuf.virt.buffer] `sync`/3: the default behavior returns zero. -/
def Virtuals.defaultSync (charT Locale : Type) (w : World charT Locale) : Outcome Int × World charT Locale := (.returns 0, w)

theorem defaultSync_eq (w : World charT Locale) : Virtuals.defaultSync charT Locale w = (.returns 0, w) := rfl

/-- The default `sync` never reports failure (zero is not `-1`) and leaves
the world unchanged. -/
theorem defaultSync_not_failed (w : World charT Locale) :
    (Virtuals.defaultSync charT Locale w).1 ≠ Outcome.returns (-1) := by
  simp only [Virtuals.defaultSync]
  decide


/-! ## [streambuf.virt.get]: `showmanyc`, `xsgetn`, `underflow`, `uflow` -/

/-- [streambuf.virt.get] `showmanyc`/1: the return value is an estimate of the
number of characters available in the sequence, or `-1`. A positive value `n`
guarantees that at least `n` characters can be extracted (`extracts k w`)
before `underflow()` returns `traits::eof()`; `-1` guarantees that
`underflow()` and `uflow()` fail. -/
def ShowmanycSpec (tr : CharTraits charT) (v : Virtuals tr Locale Self)
    (extracts : Nat → World charT Locale → Prop) : Prop :=
  ∀ w : World charT Locale,
    match v.showmanyc w with
    | (.throws, _) => True
    | (.returns n, w') => (0 < n → ∀ k : Nat, 0 < k ∧ (k : Streamsize) ≤ n → extracts k w) ∧
        (n = -1 → ∀ w'', IntFailed tr (v.underflow w'') ∧ IntFailed tr (v.uflow w''))

/-- [streambuf.virt.get] `showmanyc`/2: the default behavior returns zero. -/
def Virtuals.defaultShowmanyc (charT Locale : Type) (w : World charT Locale) : Outcome Streamsize × World charT Locale :=
  (.returns 0, w)

theorem defaultShowmanyc_eq (w : World charT Locale) :
    Virtuals.defaultShowmanyc charT Locale w = (.returns 0, w) := rfl

/-- The default `showmanyc` (returning zero) makes no promise and so
satisfies the specification. -/
theorem defaultShowmanyc_spec (tr : CharTraits charT) (v : Virtuals tr Locale Self)
    (extracts : Nat → World charT Locale → Prop) :
    ShowmanycSpec tr { v with showmanyc := Virtuals.defaultShowmanyc charT Locale } extracts := by
  intro w
  show match Virtuals.defaultShowmanyc charT Locale w with
    | (.throws, _) => True
    | (.returns n, w') => (0 < n → ∀ k : Nat, 0 < k ∧ (k : Streamsize) ≤ n → extracts k w) ∧
        (n = -1 → ∀ w'', IntFailed tr (v.underflow w'') ∧ IntFailed tr (v.uflow w''))
  simp only [Virtuals.defaultShowmanyc]
  constructor
  · intro h; exact absurd h (by decide)
  · intro h; exact absurd h (by decide)

/-- [streambuf.virt.get] `xsgetn`/1: the default behavior assigns up to `n`
characters to successive elements of the array whose first element is
designated by `s`, reading them as if by repeated calls to `sbumpc()`; it
stops when `n` characters have been assigned or a call to `sbumpc()` returned
`traits::eof()`. It returns the number of characters assigned together with
the characters, in order. -/
def defaultXsgetn (tr : CharTraits charT) (Locale : Type)
    (sbumpc : World charT Locale → Outcome tr.int_type × World charT Locale) :
    Nat → World charT Locale → Outcome (Streamsize × List charT) × World charT Locale
  | 0, w => (.returns (0, []), w)
  | k + 1, w =>
    match sbumpc w with
    | (.throws, w') => (.throws, w')
    | (.returns e, w') =>
      if tr.IsEof e then (.returns (0, []), w')
      else
        match defaultXsgetn tr Locale sbumpc k w' with
        | (.throws, w'') => (.throws, w'')
        | (.returns (n, cs), w'') => (.returns (n + 1, tr.to_char_type e :: cs), w'')

/-- One step of the default `xsgetn`: if `sbumpc()` returns a character
(other than `traits::eof()`), the character is assigned first and the
remaining `k` characters come from the recursive call on the updated world. -/
theorem defaultXsgetn_succ (tr : CharTraits charT) (Locale : Type) (sbumpc) (k : Nat) (w : World charT Locale)
    {e : tr.int_type} {w' : World charT Locale} (h : sbumpc w = (.returns e, w'))
    (he : tr.IsEof e = false) :
    defaultXsgetn tr Locale sbumpc (k + 1) w =
      match defaultXsgetn tr Locale sbumpc k w' with
      | (.throws, w'') => (.throws, w'')
      | (.returns (n, cs), w'') => (.returns (n + 1, tr.to_char_type e :: cs), w'') := by
  simp only [defaultXsgetn, h, he, Bool.false_eq_true, if_false]

/-- [streambuf.virt.get] `xsgetn`/2: the default `xsgetn` either throws or
returns the number `m` of characters assigned, which is at most the number
requested, together with exactly `m` characters. -/
theorem defaultXsgetn_le (tr : CharTraits charT) (Locale : Type) (sbumpc) :
    ∀ (k : Nat) (w : World charT Locale), (∃ (m : Nat) (cs : List charT) (w' : World charT Locale),
        defaultXsgetn tr Locale sbumpc k w = (.returns (Int.ofNat m, cs), w') ∧
          m ≤ k ∧ cs.length = m) ∨
      (∃ w' : World charT Locale, defaultXsgetn tr Locale sbumpc k w = (.throws, w')) := by
  intro k
  induction k with
  | zero => intro w; exact Or.inl ⟨0, [], w, rfl, Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro w
    cases hs : sbumpc w with
    | mk r w2 =>
      cases r with
      | throws => exact Or.inr ⟨w2, by simp only [defaultXsgetn, hs]⟩
      | returns e =>
      cases he : tr.IsEof e with
      | true =>
        refine Or.inl ⟨0, [], w2, ?_, Nat.zero_le _, rfl⟩
        simp only [defaultXsgetn, hs, he, if_true]
        rfl
      | false =>
        rw [defaultXsgetn_succ tr Locale sbumpc k w hs he]
        rcases ih w2 with ⟨m, cs, w3, hr, hm, hl⟩ | ⟨w3, hr⟩
        · rw [hr]
          exact Or.inl ⟨m + 1, tr.to_char_type e :: cs, w3, rfl, Nat.succ_le_succ hm,
            by simp [hl]⟩
        · rw [hr]
          exact Or.inr ⟨w3, rfl⟩

/-- [streambuf.virt.get] `underflow`/1: the *pending sequence* of characters
is the concatenation of the characters in `[gptr(), egptr())` (the empty
sequence if `gptr()` is null) and some possibly empty sequence of characters
read from the input sequence (`rest`). -/
def PendingSequence (w : World charT Locale) (rest : List charT) : List charT :=
  w.store.chars w.st.gptr w.st.egptr ++ rest

/-- [streambuf.virt.get] `underflow`/2: the *result character* is the first
character of the pending sequence if it is non-empty, otherwise the next
character that would be read from the input sequence. -/
def ResultCharacter (w : World charT Locale) (rest : List charT) (next : charT) : charT :=
  match PendingSequence w rest with
  | c :: _ => c
  | [] => next

/-- [streambuf.virt.get] `underflow`/3: the *backup sequence* is the empty
sequence if `eback()` is null, otherwise the characters in
`[eback(), gptr())`. -/
def BackupSequence (w : World charT Locale) : List charT :=
  if w.st.eback.isNull then [] else w.store.chars w.st.eback w.st.gptr

/-- [streambuf.virt.get] `underflow`/4, Effects: the function sets up `gptr()`
and `egptr()` such that if the pending sequence is non-empty, `egptr()` is
non-null and the characters in `[gptr(), egptr())` are the characters of the
pending sequence; otherwise either `gptr()` is null or `gptr() == egptr()`. -/
def UnderflowEffect (w w' : World charT Locale) (rest : List charT) : Prop :=
  ((PendingSequence w rest).isEmpty → (w'.st.gptr.isNull = true ∨ w'.st.gptr = w'.st.egptr)) ∧
  ((PendingSequence w rest).isEmpty = false →
    (w'.st.egptr.isSome = true ∧ w'.st.gptr.sameArray w'.st.egptr = true ∧
      w'.store.chars w'.st.gptr w'.st.egptr = PendingSequence w rest))

/-- [streambuf.virt.get] `underflow`/5: the "usual backup condition": if
`eback()` and `gptr()` are non-null after the call, either the backup sequence
contains at least `gptr() - eback()` characters and the characters in
`[eback(), gptr())` agree with its last `gptr() - eback()` characters, or the
characters in `[gptr() - n, gptr())` agree with the backup sequence, where `n`
is the length of the backup sequence. -/
def UsualBackupCondition (w w' : World charT Locale) : Prop :=
  let b := BackupSequence w
  let k := w'.st.gptr.idx - w'.st.eback.idx
  (w'.st.eback.isSome = true ∧ w'.st.gptr.isSome = true) →
    ((b.length ≥ k ∧ w'.store.chars w'.st.eback w'.st.gptr = (b.drop (b.length - k))) ∨
      (w'.st.gptr.shift (-(b.length : Int)) = w'.st.eback ∧ w'.store.chars w'.st.eback w'.st.gptr = b))

/-- [streambuf.virt.get] `underflow`/6, Returns: `traits::to_int_type(c)`,
where `c` is the first character of the pending sequence, without moving the
input sequence position past it; `traits::eof()` if the pending sequence is
empty. -/
def UnderflowReturns (tr : CharTraits charT) (w : World charT Locale) (rest : List charT)
    (e : tr.int_type) : Prop :=
  match PendingSequence w rest with
  | [] => tr.IsEof e = true
  | c :: _ => e = tr.to_int_type c

/-- [streambuf.virt.get] `underflow`/7: the default behavior returns
`traits::eof()`. -/
def Virtuals.defaultUnderflow (tr : CharTraits charT) (w : World charT Locale) : Outcome tr.int_type × World charT Locale :=
  (.returns tr.eof, w)

theorem defaultUnderflow_eq (w : World charT Locale) :
  Virtuals.defaultUnderflow (tr := tr) w = (.returns tr.eof, w) := rfl

/-- If `underflow` has its effect on a non-empty pending sequence then, on
return, a read position is available whose character is the result character:
the input position has not moved past it. -/
theorem readPosition_of_underflowEffect {w w' : World charT Locale} {rest : List charT}
    (h : UnderflowEffect w w' rest) (hne : (PendingSequence w rest).isEmpty = false) :
    ∃ c cs, PendingSequence w rest = c :: cs ∧ w'.st.readPositionAvailable = true ∧
      w'.store.read w'.st.gptr = c := by
  obtain ⟨_, h2⟩ := h
  obtain ⟨he1, harr, he2⟩ := h2 hne
  have hne' : (PendingSequence w rest) ≠ [] := by
    intro hcon
    rw [hcon] at hne
    simp at hne
  have hl : 0 < (w'.store.chars w'.st.gptr w'.st.egptr).length := by
    rw [he2]; exact List.length_pos_iff.mpr hne'
  obtain ⟨hs, hlt, hlen⟩ := Store.chars_nonempty w'.store w'.st.gptr w'.st.egptr hl
  obtain ⟨c, cs, hpending⟩ := List.exists_cons_of_ne_nil hne'
  refine ⟨c, cs, hpending, ?_, ?_⟩
  · rw [Members.readPositionAvailable, Sequence.readPositionAvailable_iff]
    exact ⟨hs, he1, (Ptr.sameArray_iff _ _ |>.mp harr).2.2, hlt⟩
  · have hchars := Store.chars_cons w'.store w'.st.gptr w'.st.egptr hs hlen hlt
    rw [he2, hpending] at hchars
    cases hchars
    rfl

/-! ### `uflow` -/

/-- [streambuf.virt.get] `uflow`/2: the default behavior calls `underflow()`;
if that returns `traits::eof()`, returns `traits::eof()`; otherwise returns
`traits::to_int_type(*gptr())` and increments the next pointer for the input
sequence. -/
def Virtuals.defaultUflow (tr : CharTraits charT) (v : Virtuals tr Locale Self)
    (w : World charT Locale) : Outcome tr.int_type × World charT Locale :=
  match v.underflow w with
  | (.throws, w') => (.throws, w')
  | (.returns e, w') =>
    if tr.IsEof e then (.returns e, w')
    else (.returns (tr.to_int_type (w'.store.read w'.st.gptr)), { w' with st := w'.st.gbump 1 })

theorem defaultUflow_of_eof (tr : CharTraits charT) (v : Virtuals tr Locale Self)
    {e : tr.int_type} {w' : World charT Locale} (he : tr.IsEof e = true) (w : World charT Locale)
    (h : v.underflow w = (.returns e, w')) :
    Virtuals.defaultUflow tr v w = (.returns e, w') := by
  simp only [Virtuals.defaultUflow, h, he, if_true]

theorem defaultUflow_of_char (tr : CharTraits charT) (v : Virtuals tr Locale Self)
    {e : tr.int_type} {w' : World charT Locale} (he : tr.IsEof e = false) (w : World charT Locale)
    (h : v.underflow w = (.returns e, w')) :
    Virtuals.defaultUflow tr v w =
      (.returns (tr.to_int_type (w'.store.read w'.st.gptr)), { w' with st := w'.st.gbump 1 }) := by
  simp only [Virtuals.defaultUflow, h, he, Bool.false_eq_true, if_false]

/-- [streambuf.virt.get] `uflow`/3 combined with /2: the default `uflow`
returns `traits::eof()` exactly when `underflow()` did (when nothing is
thrown), and otherwise advances the next pointer by one and returns the
character that was at the old next pointer. -/
theorem defaultUflow_spec (tr : CharTraits charT) (v : Virtuals tr Locale Self) (w : World charT Locale)
    {e : tr.int_type} {w' : World charT Locale} (hu : v.underflow w = (.returns e, w')) :
    (Virtuals.defaultUflow tr v w = (.returns e, w') ∧ tr.IsEof e = true) ∨
      Virtuals.defaultUflow tr v w =
        (.returns (tr.to_int_type (w'.store.read w'.st.gptr)), { w' with st := w'.st.gbump 1 }) := by
  cases he : tr.IsEof e with
  | true => exact Or.inl ⟨defaultUflow_of_eof tr v he w hu, rfl⟩
  | false => exact Or.inr (defaultUflow_of_char tr v he w hu)

end CppStd.Iostreams.Part03
