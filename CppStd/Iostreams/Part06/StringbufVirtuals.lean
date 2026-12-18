import CppStd.Iostreams.Part06.StringbufMembers

/-!
# [stringbuf.virtuals]: overridden virtual functions

The input sequence has a read position available if `gptr() < egptr()`, a
putback position available if `gptr() > eback()`, and the output sequence has
a write position available if `pptr() < epptr()` ([streambuf.get.area],
[streambuf.put.area]).
-/

namespace CppStd.Iostreams.Part06

section
variable {α ι A : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq A]
variable (t : CharTraits α ι)

/-- Read position available: `gptr() < egptr()`. -/
def hasReadPosition (s : StringBuf α ι A) : Bool :=
  match s.gptr, s.egptr with
  | some n, some e => n < e
  | _, _ => false

/-- Putback position available: `gptr() > eback()`. -/
def hasPutbackPosition (s : StringBuf α ι A) : Bool :=
  match s.gptr, s.eback with
  | some n, some b => b < n
  | _, _ => false

/-- Write position available: `pptr() < epptr()`. -/
def hasWritePosition (s : StringBuf α ι A) : Bool :=
  match s.pptr, s.epptr with
  | some p, some e => p < e
  | _, _ => false

/-- The character at offset `p` of the storage, if any. -/
def StringBuf.charAt (s : StringBuf α ι A) (p : Nat) : Option α := s.buf.store[p]?

/-! ### underflow -/

/-- `int_type underflow() override` ([stringbuf.virtuals]/1): if the input
sequence has a read position available, returns `traits::to_int_type(*gptr())`;
otherwise `traits::eof()`. -/
def underflow (s : StringBuf α ι A) : ι :=
  if hasReadPosition s then
    match s.charAt (s.gptr.getD 0) with
    | some c => t.toIntType c
    | none => t.eof
  else t.eof

theorem hasReadPosition_iff (s : StringBuf α ι A) :
    hasReadPosition s = true ↔ ∃ n e, s.gptr = some n ∧ s.egptr = some e ∧ n < e := by
  cases hg : s.gptr <;> cases he : s.egptr <;> simp [hasReadPosition, hg, he]

/-- The result is `traits::to_int_type(*gptr())` (never the end-of-file value)
when a read position is available; otherwise it is `traits::eof()`. -/
theorem underflow_spec (s : StringBuf α ι A) (h : StringBufInv s) :
    (hasReadPosition s = true → ∃ c, s.charAt (s.gptr.getD 0) = some c ∧ underflow t s = t.toIntType c) ∧
    (hasReadPosition s = false → underflow t s = t.eof) := by
  constructor
  · intro hr
    obtain ⟨n, e, hn, he, hlt⟩ := (hasReadPosition_iff s).mp hr
    simp only [StringBuf.gptr, StringBuf.egptr] at hn he
    have hcap : s.capacity = s.buf.store.length := rfl
    have hlen : e ≤ s.buf.store.length := by
      rcases StringBufInv.getArea s h with ⟨_, h2, _⟩ | ⟨b, n', e', hb, hn', he', _, _, hle⟩
      · rw [h2] at hn; exact absurd hn (by simp)
      · have hee : e = e' := Option.some.inj (he' ▸ he.symm)
        rw [← hee] at hle
        omega
    have hlt' : n < s.buf.store.length := Nat.lt_of_lt_of_le hlt hlen
    have hg0 : s.gptr.getD 0 = n := by simp only [StringBuf.gptr, hn, Option.getD_some]
    have hr' : hasReadPosition s = true := (hasReadPosition_iff s).mpr ⟨n, e, by
      simp only [StringBuf.gptr, hn], by simp only [StringBuf.egptr, he], hlt⟩
    refine ⟨s.buf.store[n], ?_, ?_⟩
    · simp only [StringBuf.charAt, hg0, List.getElem?_eq_getElem hlt']
    · simp only [underflow]
      rw [if_pos hr']
      simp only [StringBuf.charAt, hg0, List.getElem?_eq_getElem hlt']
  · intro hr
    simp only [underflow, hr, Bool.false_eq_true, ite_false]

/-! ### pbackfail -/

/-- Move `gptr()` one position back. -/
def moveBack (s : StringBuf α ι A) : StringBuf α ι A :=
  { s with get := ⟨s.get.beg, some (s.gptr.getD 0 - 1), s.get.stop⟩ }

/-- Overwrite the character before `gptr()` with `to_char_type(c)`. -/
def overwritePrev (t : CharTraits α ι) (s : StringBuf α ι A) (c : ι) : StringBuf α ι A :=
  let p := s.gptr.getD 0 - 1
  if h : p < s.buf.store.length then
    { s with get := ⟨s.get.beg, some p, s.get.stop⟩, buf := ⟨s.buf.store.set p (t.toCharType c), s.buf.size, s.buf.alloc⟩ }
  else moveBack s

/-- The three ways `pbackfail(c)` may succeed ([stringbuf.virtuals]/2), as the
list of possible `(state, result)` outcomes. An empty list means the function
returns `traits::eof()` with the state unchanged ([stringbuf.virtuals]/3). -/
def pbackfailOutcomes (s : StringBuf α ι A) (c : ι) : List (StringBuf α ι A × ι) :=
  let putback := hasPutbackPosition s
  let notEof := !(c = t.eof)
  let w1 := putback && notEof && (s.charAt (s.gptr.getD 0 - 1) = some (t.toCharType c))
  let w2 := putback && notEof && s.mode.wr
  let w3 := putback && (c = t.eof)
  (if w1 then [(moveBack s, c)] else []) ++
  (if w2 then [(overwritePrev t s c, c)] else []) ++
  (if w3 then [(moveBack s, t.notEof c)] else [])

/-- A deterministic implementation of `pbackfail`: the first way that can
succeed, in the order of the draft's list; if none can, `traits::eof()`. -/
def pbackfail (s : StringBuf α ι A) (c : ι) : StringBuf α ι A × ι :=
  match pbackfailOutcomes t s c with
  | o :: _ => o
  | [] => (s, t.eof)

theorem pbackfail_outcome (s : StringBuf α ι A) (c : ι) :
    pbackfail t s c ∈ pbackfailOutcomes t s c ∨ pbackfail t s c = (s, t.eof) := by
  simp only [pbackfail]
  cases h : pbackfailOutcomes t s c with
  | nil => exact Or.inr rfl
  | cons o os => exact Or.inl (List.mem_cons_self ..)

theorem mem_if_singleton {X : Type} (w : Bool) (a x : X) : x ∈ (if w then [a] else []) ↔ w = true ∧ x = a := by
  cases w <;> simp

theorem pbackfailOutcomes_spec (s : StringBuf α ι A) (c : ι) :
    ∀ o ∈ pbackfailOutcomes t s c,
      o.2 ≠ t.eof ∧ hasPutbackPosition s = true ∧
      (o.2 = c ∧ c ≠ t.eof ∨ o.2 = t.notEof c) := by
  intro o ho
  simp only [pbackfailOutcomes, List.mem_append, mem_if_singleton] at ho
  simp only [Bool.and_eq_true] at ho
  have hp : hasPutbackPosition s = true := by
    rcases ho with (⟨⟨⟨hp, _⟩, _⟩, _⟩ | ⟨⟨⟨hp, _⟩, _⟩, _⟩) | ⟨⟨hp, _⟩, _⟩ <;> exact hp
  rcases ho with (h | h) | h
  · obtain ⟨⟨⟨_, hne⟩, _⟩, rfl⟩ := h
    have hc : c ≠ t.eof := by simpa using hne
    exact ⟨hc, hp, Or.inl ⟨rfl, hc⟩⟩
  · obtain ⟨⟨⟨_, hne⟩, _⟩, rfl⟩ := h
    have hc : c ≠ t.eof := by simpa using hne
    exact ⟨hc, hp, Or.inl ⟨rfl, hc⟩⟩
  · obtain ⟨⟨_, _⟩, rfl⟩ := h
    exact ⟨t.notEof_ne_eof c, hp, Or.inr rfl⟩

theorem pbackfail_spec (s : StringBuf α ι A) (c : ι) :
    (pbackfail t s c).2 ≠ t.eof ∨ (pbackfail t s c).2 = t.eof ∧ (pbackfail t s c).1 = s := by
  rcases pbackfail_outcome t s c with h | h
  · exact Or.inl (pbackfailOutcomes_spec t s c _ h).1
  · rw [h]; exact Or.inr ⟨rfl, rfl⟩

/-- `pbackfail` fails (returns `traits::eof()`, state unchanged) exactly when
no way can succeed. -/
theorem pbackfail_fail_iff (s : StringBuf α ι A) (c : ι) :
    pbackfail t s c = (s, t.eof) ↔ pbackfailOutcomes t s c = [] := by
  simp only [pbackfail]
  cases h : pbackfailOutcomes t s c with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons o os =>
      constructor
      · intro hc
        have ho : o = (s, t.eof) := hc
        have hmem : o ∈ pbackfailOutcomes t s c := by
          rw [h]; exact List.mem_cons_self ..
        have hne := (pbackfailOutcomes_spec t s c _ hmem).1
        rw [ho] at hne
        exact absurd rfl hne
      · intro hc; exact absurd hc (by simp)

/-- [stringbuf.virtuals]/4 (Remarks): if the function can succeed in more than
one of the ways, it is unspecified which way is chosen. -/
def pbackfailChoice (s : StringBuf α ι A) (c : ι) : CppStd.BehaviorClass :=
  if 1 < (pbackfailOutcomes t s c).length then .unspecified else .defined

theorem pbackfailChoice_spec (s : StringBuf α ι A) (c : ι) :
    pbackfailChoice t s c = .unspecified ↔ 1 < (pbackfailOutcomes t s c).length := by
  simp only [pbackfailChoice]
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun hc => BehaviorClass.noConfusion hc, fun hl => absurd hl h⟩

/-! ### overflow -/

/-- Store `c` at offset `p` if `p` is inside the storage. -/
def storeAt (s : StringBuf α ι A) (p : Nat) (c : α) : List α := s.buf.store.set p c

/-- Reallocate (or initially allocate) the storage so that it has capacity
`k` and the get and put area pointers keep their offsets
([stringbuf.virtuals]/5). -/
def growTo [Inhabited α] (s : StringBuf α ι A) (k : Nat) : StringBuf α ι A :=
  { s with buf := ⟨s.buf.store ++ List.replicate (k - s.capacity) default, s.buf.size, s.buf.alloc⟩ }

theorem growTo_capacity [Inhabited α] (s : StringBuf α ι A) (k : Nat) (hk : s.capacity ≤ k) :
    (growTo s k).capacity = k := by
  have hcap : s.capacity = s.buf.store.length := rfl
  simp only [growTo, StringBuf.capacity, List.length_append, List.length_replicate]
  omega

/-- `int_type overflow(int_type c = traits::eof()) override`
([stringbuf.virtuals]/5–9) with the implementation's growth policy: if `c` is
`traits::eof()`, there is no character to append and the function succeeds,
possibly making write positions available; otherwise, if the output sequence
has a write position available or one can be made available (`out` is set in
`mode`), the function calls `sputc(c)` and returns `c`; otherwise it returns
`traits::eof()`. -/
def overflow [Inhabited α] (impl : StringBufImpl α ι A) (s : StringBuf α ι A) (c : ι) :
    StringBuf α ι A × ι :=
  if c = t.eof then
    (growTo s (impl.growth s.capacity), t.notEof t.eof)
  else
    let s' := if hasWritePosition s then s else growTo s (impl.growth s.capacity)
    match s'.pptr, s'.epptr with
    | some p, some e =>
        if p < e then
          let hm := max s.highMark (p + 1)
          let s'' := { s' with
            buf := ⟨storeAt s' p (t.toCharType c), s'.buf.size, s'.buf.alloc⟩
            put := ⟨s'.put.beg, some (p + 1), s'.put.stop⟩
            highMark := hm
            get := if s.mode.rd then ⟨s.get.beg, s.get.next, s'.eback.map (· + hm)⟩ else s.get }
          (s'', c)
        else (s, t.eof)
    | _, _ => (s, t.eof)

/-- [stringbuf.virtuals]/9 (Remarks): the function can make a write position
available only if `ios_base::out` is set in `mode`. -/
theorem overflow_fails_without_out [Inhabited α] (impl : StringBufImpl α ι A) (s : StringBuf α ι A)
    (h : StringBufInv s) (c : ι) (hw : s.mode.wr = false) (hc : c ≠ t.eof) :
    overflow t impl s c = (s, t.eof) := by
  have hnull : s.put = Area.null := StringBufInv.put_null s h hw
  have hn : ¬ hasWritePosition s := by
    simp only [hasWritePosition, StringBuf.pptr, StringBuf.epptr, hnull, Area.null]
    simp
  simp only [overflow, hc, if_false]
  simp only [hn, Bool.false_eq_true, ite_false]
  simp only [StringBuf.pptr, StringBuf.epptr, hnull, Area.null, growTo]

/-- When a write position is available, `overflow(c)` appends `c` at `pptr()`,
advances `pptr()`, raises the high mark and, if `in` is set, moves `egptr()`
just past the new write position ([stringbuf.virtuals]/5, /9). -/
theorem overflow_write [Inhabited α] (impl : StringBufImpl α ι A) (s : StringBuf α ι A)
    (c : ι) (hc : c ≠ t.eof) (hp : hasWritePosition s = true) :
    overflow t impl s c =
      ({ s with
        buf := ⟨storeAt s (s.pptr.getD 0) (t.toCharType c), s.buf.size, s.buf.alloc⟩
        put := ⟨s.put.beg, some (s.pptr.getD 0 + 1), s.put.stop⟩
        highMark := max s.highMark (s.pptr.getD 0 + 1)
        get := if s.mode.rd then ⟨s.get.beg, s.get.next, s.eback.map (· + max s.highMark (s.pptr.getD 0 + 1))⟩ else s.get }, c) := by
  rw [overflow, if_neg hc, if_pos hp]
  cases hpp : s.pptr <;> cases hep : s.epptr
  all_goals simp only [hasWritePosition, hpp, hep] at hp
  · exact absurd hp (by simp)
  · exact absurd hp (by simp)
  · exact absurd hp (by simp)
  · simp only [hpp, hep, Option.getD_some]
    rw [if_pos (by simpa using hp)]

/-- The result is `c` on success and `traits::eof()` on failure. -/
theorem overflow_result [Inhabited α] (impl : StringBufImpl α ι A) (s : StringBuf α ι A) (c : ι) :
    (overflow t impl s c).2 = c ∨ (overflow t impl s c).2 = t.notEof t.eof ∨
      (overflow t impl s c).2 = t.eof := by
  simp only [overflow]
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)

/-! ### seekoff -/

/-- Which sequences Table [stringbuf.seekoff.pos] positions. -/
inductive Target where
  /-- positions the input sequence -/
  | input
  /-- positions the output sequence -/
  | output
  /-- positions both the input and output sequences -/
  | both
  /-- the positioning operation fails -/
  | fail
  deriving Repr, DecidableEq, Inhabited

/-- Table [stringbuf.seekoff.pos] `seekoff` positioning, as a function of
`which` and `way`. -/
def seekoffTarget (which : OpenMode) (way : SeekDir) : Target :=
  if which.rd && which.wr then (match way with | .beg | .end => .both | .cur => .fail)
  else if which.rd then .input
  else if which.wr then .output
  else .fail

/-- The rows of Table [stringbuf.seekoff.pos]. -/
def seekoffPosTable : List (OpenMode × SeekDir × Target) :=
  [ (OpenMode.inMode, .beg, .input), (OpenMode.inMode, .cur, .input), (OpenMode.inMode, .end, .input),
    (OpenMode.outMode, .beg, .output), (OpenMode.outMode, .cur, .output), (OpenMode.outMode, .end, .output),
    (OpenMode.inOut, .beg, .both), (OpenMode.inOut, .end, .both), (OpenMode.inOut, .cur, .fail) ]

/-- The table is reproduced by `seekoffTarget` for the openmodes that are
unions of `in` and `out`. -/
example : seekoffPosTable.all (fun r => seekoffTarget r.1 r.2.1 = r.2.2) := by decide

/-- The beginning and next pointer of the sequence being positioned. -/
def xbeg (s : StringBuf α ι A) (input : Bool) : Option Nat := if input then s.eback else s.pbase
def xnext (s : StringBuf α ι A) (input : Bool) : Option Nat := if input then s.gptr else s.pptr

/-- Table [stringbuf.seekoff.newoff] `newoff` values: `0` for `beg`, the next
pointer minus the beginning pointer for `cur`, the high mark pointer minus
the beginning pointer for `end`. -/
def newoff (s : StringBuf α ι A) (way : SeekDir) (input : Bool) : Option Int :=
  match way with
  | .beg => some 0
  | .cur => match xnext s input, xbeg s input with
            | some n, some b => some (n - b)
            | _, _ => none
  | .end => match xbeg s input with
            | some b => some ((s.highMark : Int) - b)
            | none => none

/-- [stringbuf.virtuals]/7: a positioning operation fails if `newoff + off`
is negative or refers to an uninitialized character, i.e. a position beyond
the high mark ([stringbuf.members]/1); the position one past the last
initialized character is itself a valid (end) position. -/
def seekFails (s : StringBuf α ι A) (xb : Nat) (newoff off : Int) : Bool :=
  newoff + off < 0 ∨ (s.highMark : Int) - xb < newoff + off

/-- Assign `xbeg + newoff + off` to the next pointer of a sequence. -/
def setNext (s : StringBuf α ι A) (input : Bool) (xb : Nat) (p : Int) : StringBuf α ι A :=
  if input then { s with get := ⟨some xb, some (xb + p.toNat), s.get.stop⟩ }
  else { s with put := ⟨some xb, some (xb + p.toNat), s.put.stop⟩ }

/-- Finishing a `seekoff`: the `pos_type` of the resultant offset, or
`pos_type(off_type(-1))` with the state unchanged if a sequence could not be
positioned. -/
def seekoffFinish (P : PosTraits) (s : StringBuf α ι A) (r : StringBuf α ι A × Option Int) :
    StringBuf α ι A × PosType :=
  match r.2 with
  | some p => (r.1, P.posOrFail p)
  | none => (s, posFail)

/-- `pos_type seekoff(off_type off, ios_base::seekdir way, ios_base::openmode which)`
([stringbuf.virtuals]/5–10): positions the sequences selected by Table
[stringbuf.seekoff.pos] as selected by Table [stringbuf.seekoff.newoff] and
`off`; returns the `pos_type` of the resultant offset or `pos_type(off_type(-1))`. -/
def seekoff (P : PosTraits) (s : StringBuf α ι A) (off : Int) (way : SeekDir) (which : OpenMode) :
    StringBuf α ι A × PosType :=
  let input := which.rd
  let target := seekoffTarget which way
  if target = .fail then (s, posFail)
  else
    let sequences : List Bool := match target with | .input => [true] | .output => [false] | .both => [true, false] | .fail => []
    let trySeq (acc : StringBuf α ι A × Option Int) (input : Bool) : StringBuf α ι A × Option Int :=
      let cur := acc.1
      match newoff cur way input, xbeg cur input with
      | some n, some b =>
          if (n : Int) ≠ 0 && xnext cur input = none then (cur, none)
          else if seekFails cur b n off then (cur, none)
          else (setNext cur input b (n + off), some (n + off))
      | _, _ => (cur, none)
    seekoffFinish P s (sequences.foldl trySeq (s, some 0))

/-- [stringbuf.virtuals]/8: `seekoff` fails (returns `pos_type(off_type(-1))`
and leaves the state unchanged) when Table [stringbuf.seekoff.pos] says the
positioning operation fails. -/
theorem seekoff_fail [Inhabited α] (P : PosTraits) (s : StringBuf α ι A) (off : Int) (way : SeekDir)
    (which : OpenMode) (ht : seekoffTarget which way = .fail) : seekoff P s off way which = (s, posFail) := by
  simp [seekoff, ht]

/-- `pos_type seekpos(pos_type sp, ios_base::openmode which)`
([stringbuf.virtuals]/11–12): equivalent to `seekoff(off_type(sp), ios_base::beg,
which)`; returns `sp` to indicate success, or `pos_type(off_type(-1))` to
indicate failure. -/
def seekpos (P : PosTraits) (s : StringBuf α ι A) (sp : PosType) (which : OpenMode) :
    StringBuf α ι A × PosType :=
  let r := seekoff P s sp.off .beg which
  if r.2 = posFail then r else (r.1, sp)

/-- [stringbuf.virtuals]/11–12: `seekpos` positions the sequences exactly as
`seekoff(off_type(sp), ios_base::beg, which)` does, returns `sp` when that
succeeds, and otherwise returns `pos_type(off_type(-1))` with the state that
`seekoff` leaves. -/
theorem seekpos_spec (P : PosTraits) (s : StringBuf α ι A) (sp : PosType) (which : OpenMode) :
    (seekpos P s sp which).1 = (seekoff P s sp.off .beg which).1 ∧
    ((seekoff P s sp.off .beg which).2 ≠ posFail → (seekpos P s sp which).2 = sp) ∧
    ((seekoff P s sp.off .beg which).2 = posFail → seekpos P s sp which = seekoff P s sp.off .beg which) := by
  simp only [seekpos]
  split
  · next h => exact ⟨rfl, fun hc => absurd h hc, fun _ => rfl⟩
  · next h => exact ⟨rfl, fun _ => rfl, fun hc => absurd hc h⟩

/-! ### setbuf -/

/-- `basic_streambuf<charT, traits>* setbuf(charT* s, streamsize n) override`
([stringbuf.virtuals]/13–14): implementation-defined effect except that
`setbuf(0, 0)` has no effect; returns `this`. The result pairs the resulting
state with the returned streambuf (which is the same object). -/
def setbuf (impl : StringBufImpl α ι A) (s : StringBuf α ι A) (ptr : Option (List α)) (n : Int) :
    StringBuf α ι A × StringBuf α ι A :=
  (impl.setbufEffect ptr n s, impl.setbufEffect ptr n s)

/-- `setbuf(0, 0)` has no effect and returns `this` ([stringbuf.virtuals]/13–14). -/
theorem setbuf_zero (impl : StringBufImpl α ι A) (s : StringBuf α ι A) :
    setbuf impl s none 0 = (s, s) := by
  simp only [setbuf, impl.setbuf_zero s]

/-- The result is `this` in both cases ([stringbuf.virtuals]/14). -/
theorem setbuf_returns_this (impl : StringBufImpl α ι A) (s : StringBuf α ι A) (ptr) (n) :
    (setbuf impl s ptr n).2 = (setbuf impl s ptr n).1 := rfl

end

end CppStd.Iostreams.Part06
