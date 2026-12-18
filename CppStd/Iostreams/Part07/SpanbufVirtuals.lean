import CppStd.Iostreams.Part07.Spanbuf

/-!
# [spanbuf.virtuals]: overridden virtual functions of `basic_spanbuf`
-/

namespace CppStd.Iostreams.Part07

namespace SpanBuf

/-! ## [spanbuf.virtuals]/1: note -/

/-- [spanbuf.virtuals]/1 (note): because the underlying buffer is of fixed
size, `overflow`, `underflow` and `pbackfail` cannot provide useful
behaviour; `basic_spanbuf` overrides none of them. -/
def spanbufOverrides : List SpanBufMember := [.seekoff, .seekpos, .setbuf]

#guard spanbufOverrides.length = 3

/-! ## [spanbuf.virtuals]/2–6: `seekoff` -/

/-- `baseoff` ([spanbuf.virtuals]/4): `0` when `way` is `beg`; `pptr() -
pbase()` (output sequence) or `gptr() - eback()` (input sequence) when `way`
is `cur`; when `way` is `end`, `pptr() - pbase()` if `out` is set in `mode`
and `in` is not, `buf.size()` otherwise. The parameter `a` is the sequence
being positioned. -/
def baseoff (st : SpanBuf) (way : SeekDir) (a : Area) : Int :=
  match way with
  | .beg => 0
  | .cur => a.offset
  | .end => if st.mode.out && !st.mode.«in» then st.put.offset else st.buf.size

/-- The offset `newoff` is acceptable ([spanbuf.virtuals]/5): it does not
overflow `off_type`, is not less than zero and is not greater than
`buf.size()`. -/
def inBounds (L : OffLimits) (size : Nat) (newoff : Int) : Bool :=
  decide (L.lo ≤ newoff ∧ newoff ≤ L.hi ∧ 0 ≤ newoff ∧ newoff ≤ size)

theorem inBounds_iff (L : OffLimits) (size : Nat) (newoff : Int) :
    inBounds L size newoff = true ↔
      (L.lo ≤ newoff ∧ newoff ≤ L.hi ∧ 0 ≤ newoff ∧ newoff ≤ size) := by
  simp [inBounds]

theorem inBounds_of_bounds (L : OffLimits) (size : Nat) (newoff : Int)
    (h1 : L.lo ≤ newoff) (h2 : newoff ≤ L.hi) (h3 : 0 ≤ newoff) (h4 : newoff ≤ size) :
    inBounds L size newoff = true := by
  simp [inBounds, h1, h2, h3, h4]

/-- The first failure condition of [spanbuf.virtuals]/4: the next pointer is
null and the new offset is nonzero. -/
def nullNextNonzero (a : Area) (newoff : Int) : Bool := a.next.isNone && !(newoff == 0)

/-- The positioning of one sequence ([spanbuf.virtuals]/4–5): it fails
(`none`) if the next pointer is null and `newoff` is nonzero, or if `newoff`
is out of bounds; otherwise the next pointer becomes `xbeg + newoff`. -/
def reposition (L : OffLimits) (size : Nat) (a : Area) (newoff : Int) : Option Area :=
  match nullNextNonzero a newoff, !inBounds L size newoff with
  | true, _ => none
  | false, true => none
  | false, false => some (a.setNext (a.begin.add newoff.toNat))

theorem reposition_none_iff (L : OffLimits) (size : Nat) (a : Area) (newoff : Int) :
    reposition L size a newoff = none ↔
      nullNextNonzero a newoff = true ∨ !inBounds L size newoff = true := by
  simp only [reposition]
  cases h1 : nullNextNonzero a newoff <;> cases h2 : !inBounds L size newoff <;> simp
  all_goals first | (simpa using h2) | skip

theorem reposition_some_get (L : OffLimits) (size : Nat) (a : Area) (newoff : Int) (a' : Area)
    (h : reposition L size a newoff = some a') :
    a' = a.setNext (a.begin.add newoff.toNat) ∧ inBounds L size newoff = true ∧
      nullNextNonzero a newoff = false := by
  simp only [reposition] at h
  cases h1 : nullNextNonzero a newoff <;> cases h2 : !inBounds L size newoff <;>
    simp only [h1, h2] at h
  all_goals first | (simp at h; done) | skip
  simp only [Option.some.injEq] at h
  exact ⟨h.symm, by simpa using h2, rfl⟩

theorem reposition_some_bounds {size a newoff a'} (h : reposition L size a newoff = some a') :
    0 ≤ newoff ∧ newoff ≤ size := by
  have hb := (reposition_some_get _ _ _ _ _ h).2.1
  have hb' := (inBounds_iff L size newoff).mp hb
  exact ⟨hb'.2.2.1, hb'.2.2.2⟩

theorem reposition_idem {size a newoff a'} (hwf : a.wf)
    (h : reposition L size a newoff = some a') : reposition L size a' newoff = some a' := by
  obtain ⟨ha', hb, h1⟩ := reposition_some_get _ _ _ _ _ h
  subst ha'
  simp only [reposition]
  have hnext : (a.setNext (a.begin.add newoff.toNat)).next = a.begin.add newoff.toNat := rfl
  have hbegin : (a.setNext (a.begin.add newoff.toNat)).begin = a.begin := rfl
  simp only [nullNextNonzero, hnext, hbegin]
  have hcon : ¬((a.begin.add newoff.toNat).isNone && !(newoff == 0)) = true := by
    intro h3
    have hn' : (a.begin.add newoff.toNat).isNone = true := by
      cases hx : (a.begin.add newoff.toNat).isNone <;> cases hy : !(newoff == 0) <;> simp_all
    have hnz : !(newoff == 0) = true := by
      cases hx : (a.begin.add newoff.toNat).isNone <;> cases hy : !(newoff == 0) <;> simp_all
    have hbn : a.begin = none := by
      cases hb : a.begin with
      | none => rfl
      | some v =>
        simp only [hb, Ptr.add_some] at hn'
        simp at hn'
    have hn : a.next = none := by
      cases hnx : a.next with
      | none => rfl
      | some x => exact absurd (hwf (by simp [hnx])) (by simp [hbn])
    simp only [nullNextNonzero, hn, Option.isNone_none, Bool.true_and] at h1
    simp_all
  cases h3 : ((a.begin.add newoff.toNat).isNone && !(newoff == 0)) <;>
    cases h4 : !inBounds L size newoff
  · rfl
  · exact absurd h4 (by simp [hb])
  · exact absurd h3 hcon
  · exact absurd h3 hcon

/-- Putting the two (possibly repositioned) sequences together. -/
def applySeek (st : SpanBuf) (g p : Option Area) (newoff : Int) : Option (Int × SpanBuf) :=
  match g, p with
  | some g', some p' => some (newoff, { st with get := g', put := p' })
  | _, _ => none

theorem applySeek_some {st g p newoff x} (h : applySeek st g p newoff = some x) :
    ∃ g' p', g = some g' ∧ p = some p' ∧ x = (newoff, { st with get := g', put := p' }) := by
  simp only [applySeek] at h
  cases g <;> cases p <;> simp_all

theorem applySeek_some_some (st : SpanBuf) (g' p' : Area) (newoff : Int) :
    applySeek st (some g') (some p') newoff = some (newoff, { st with get := g', put := p' }) := rfl

/-- `pos_type seekoff(off_type off, ios_base::seekdir way, ios_base::openmode
which = ios_base::in | ios_base::out) override` ([spanbuf.virtuals]/2–6).
Returns `some (newoff, state')` on success and `none` when the positioning
operation fails (the function returns `pos_type(off_type(-1))`). When
`which` names no sequence, no sequence is positioned and the output
sequence's `baseoff` determines `newoff`. -/
def seekoff (L : OffLimits) (st : SpanBuf) (off : Int) (way : SeekDir) (which : OpenMode) :
    Option (Int × SpanBuf) :=
  if which.«in» && which.out && way == SeekDir.cur then none
  else
    applySeek st
      (if which.«in» then reposition L st.buf.size st.get (baseoff st way st.get + off)
       else some st.get)
      (if which.out then reposition L st.buf.size st.put (baseoff st way st.put + off)
       else some st.put)
      (baseoff st way (if which.«in» then st.get else st.put) + off)

/-- [spanbuf.virtuals]/3: if both `ios_base::in` and `ios_base::out` are set
in `which` and `way` is `ios_base::cur`, the positioning operation fails. -/
theorem seekoff_cur_both_fails (L : OffLimits) (st : SpanBuf) (off : Int) :
    seekoff L st off .cur OpenMode.inOut = none := by
  simp [seekoff, OpenMode.inOut]

theorem seekoff_in (L : OffLimits) (st : SpanBuf) (off : Int) (way : SeekDir) :
    seekoff L st off way OpenMode.inMode =
      applySeek st (reposition L st.buf.size st.get (baseoff st way st.get + off)) (some st.put)
        (baseoff st way st.get + off) := by
  simp [seekoff, OpenMode.inMode]

/-- The result of a successful positioning is an offset within the buffer,
so it can never be the failure value `pos_type(off_type(-1))`. -/
theorem seekoff_success_bounds_in (L : OffLimits) (st : SpanBuf) (off : Int) (way : SeekDir)
    (n : Int) (st' : SpanBuf)
    (h : seekoff L st off way OpenMode.inMode = some (n, st')) :
    0 ≤ n ∧ n ≤ st.buf.size := by
  rw [seekoff_in] at h
  obtain ⟨g', p', hg, hp, hx⟩ := applySeek_some h
  simp only [Option.some.injEq] at hp
  have hb := reposition_some_bounds hg
  simp only [Prod.mk.injEq] at hx
  rw [hx.1]
  exact hb

/-- A null next pointer with a nonzero new offset makes the positioning
fail ([spanbuf.virtuals]/4). -/
theorem seekoff_null_next_fails (L : OffLimits) (st : SpanBuf) (off : Int) (way : SeekDir)
    (hnull : st.get.next = none) (hnew : baseoff st way st.get + off ≠ 0) :
    seekoff L st off way OpenMode.inMode = none := by
  rw [seekoff_in]
  have hr : reposition L st.buf.size st.get (baseoff st way st.get + off) = none :=
    reposition_none_iff _ _ _ _ |>.mpr (Or.inl (by simp [nullNextNonzero, hnull, hnew]))
  rw [hr]
  rfl

/-- Positioning the input sequence at `beg` with offset `k` moves `gptr()`
to `eback() + k` and returns `k`. -/
theorem seekoff_beg_in (L : OffLimits) (st : SpanBuf) (k : Nat)
    (hk : k ≤ st.buf.size) (hL : L.inRange (↑k : Int) = true)
    (hnext : st.get.next.isNone = false) :
    seekoff L st (↑k : Int) .beg OpenMode.inMode =
      some (↑k, { st with get := st.get.setNext (st.get.begin.add k) }) := by
  rw [seekoff_in]
  simp only [baseoff, Int.zero_add]
  have hL' := of_decide_eq_true hL
  have hb : inBounds L st.buf.size (↑k : Int) = true :=
    inBounds_of_bounds _ _ _ hL'.1 hL'.2 (Int.natCast_nonneg k) (Int.ofNat_le.mpr hk)
  have hr : reposition L st.buf.size st.get (↑k : Int) =
      some (st.get.setNext (st.get.begin.add k)) := by
    simp only [reposition, hb, Bool.not_true, Int.toNat_natCast, nullNextNonzero, hnext,
      Bool.false_and]
  rw [hr]
  exact applySeek_some_some _ _ _ _

/-- After a successful positioning relative to the beginning, repeating it
changes nothing, provided the sequence is well-formed. -/
theorem seekoff_beg_idem_in (L : OffLimits) (st : SpanBuf) (off : Int) (hg : st.get.wf)
    (n : Int) (st' : SpanBuf)
    (h : seekoff L st off .beg OpenMode.inMode = some (n, st')) :
    seekoff L st' off .beg OpenMode.inMode = some (n, st') := by
  rw [seekoff_in] at h ⊢
  obtain ⟨g', p', hgg, hpp, hx⟩ := applySeek_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at hpp hx
  obtain ⟨hx1, hx2⟩ := hx
  subst hpp
  subst hx2
  subst hx1
  simp only [baseoff, Int.zero_add] at hgg ⊢
  have h2 : reposition L { st with get := g', put := st.put }.buf.size
      { st with get := g', put := st.put }.get off = some g' := reposition_idem hg hgg
  rw [h2]
  exact applySeek_some_some _ _ _ _

/-! ## [spanbuf.virtuals]/7: `seekpos` -/

/-- `pos_type seekpos(pos_type sp, ios_base::openmode which = ios_base::in |
ios_base::out) override` ([spanbuf.virtuals]/7): equivalent to
`seekoff(off_type(sp), ios_base::beg, which)`. -/
def seekpos (L : OffLimits) (st : SpanBuf) (sp : Int) (which : OpenMode) :
    Option (Int × SpanBuf) := seekoff L st sp .beg which

theorem seekpos_eq (L : OffLimits) (st : SpanBuf) (sp : Int) (which : OpenMode) :
    seekpos L st sp which = seekoff L st sp .beg which := rfl

/-- `seekpos(sp, in)` positions the input sequence at `sp`. -/
theorem seekpos_in (L : OffLimits) (st : SpanBuf) (k : Nat)
    (hk : k ≤ st.buf.size) (hL : L.inRange (↑k : Int) = true)
    (hnext : st.get.next.isNone = false) :
    seekpos L st k OpenMode.inMode =
      some (↑k, { st with get := st.get.setNext (st.get.begin.add k) }) :=
  seekoff_beg_in L st k hk hL hnext

/-- A successful `seekpos(sp, in)` returns `sp` itself, for any representable
`sp` within the buffer. -/
theorem seekpos_in_returns (L : OffLimits) (st : SpanBuf) (k : Nat)
    (hk : k ≤ st.buf.size) (hL : L.inRange (↑k : Int) = true)
    (hnext : st.get.next.isNone = false) :
    ∃ st', seekpos L st k OpenMode.inMode = some (↑k, st') :=
  ⟨_, seekpos_in L st k hk hL hnext⟩

/-! ## [spanbuf.virtuals]/8: `setbuf` -/

/-- `basic_streambuf<charT, traits>* setbuf(charT* s, streamsize n) override`
([spanbuf.virtuals]/8): equivalent to `this->span(std::span<charT>(s, n));
return this;`. The result is the state of `*this` afterwards; the returned
pointer is `this`. -/
def setbuf (st : SpanBuf) (s : Ptr) (n : Nat) : SpanBuf := st.setSpan (Span.ofPtr s n)

theorem setbuf_eq (st : SpanBuf) (s : Ptr) (n : Nat) :
    setbuf st s n = st.setSpan (Span.ofPtr s n) := rfl

/-- [spanbuf.virtuals]/8: the postcondition of `span()` holds after
`setbuf`. -/
theorem setbuf_ensures (st : SpanBuf) (s : Ptr) (n : Nat) :
    (setbuf st s n).SpanSetEnsures (Span.ofPtr s n) := setSpan_ensures _ _

/-! ## Examples -/

/- Example: an `in | out` buffer over eight characters; positioning the
input sequence at offset 3 then stepping back one yields offset 2, and the
output sequence is unaffected. -/
#guard
  (let st := SpanBuf.construct (Span.ofPtr (some 200) 8) OpenMode.inOut
   let r1 := (SpanBuf.seekoff OffLimits.int64 st 3 .beg OpenMode.inMode).get!
   let r2 := (SpanBuf.seekoff OffLimits.int64 r1.2 (-1) .cur OpenMode.inMode).get!
   (r1.1, r2.1, r2.2.get.next, r2.2.put.next)) = (3, 2, some 202, some 200)

/- Positioning past the end of the buffer fails. -/
#guard (SpanBuf.seekoff OffLimits.int64 (SpanBuf.construct (Span.ofPtr (some 200) 8) OpenMode.inOut)
  9 .beg OpenMode.inMode).isNone = true

/- Positioning both sequences relative to the current position fails. -/
#guard (SpanBuf.seekoff OffLimits.int64 (SpanBuf.construct (Span.ofPtr (some 200) 8) OpenMode.inOut)
  0 .cur OpenMode.inOut).isNone = true

/- An offset that would overflow a 64-bit `off_type` fails. -/
#guard (SpanBuf.seekoff OffLimits.int64 (SpanBuf.construct (Span.ofPtr (some 200) 8) OpenMode.inOut)
  (2 ^ 63) .beg OpenMode.inMode).isNone = true

/- With `way == end` and mode `out` only, the base offset is the number of
characters written: after `span(s)` with `ate` set, `pptr() - pbase()` is
`s.size()`, so seeking `-2` from the end yields offset 6. -/
#guard (SpanBuf.seekoff OffLimits.int64
  (SpanBuf.construct (Span.ofPtr (some 200) 8) { OpenMode.outMode with ate := true }) (-2) .end
  OpenMode.outMode).get!.1 = 6

/- A null next pointer with a nonzero offset fails: a default constructed
buffer has null pointers. -/
#guard (SpanBuf.seekoff OffLimits.int64 SpanBuf.default 1 .beg OpenMode.inMode).isNone = true

end SpanBuf

end CppStd.Iostreams.Part07
