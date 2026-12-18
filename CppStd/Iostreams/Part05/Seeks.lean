import CppStd.Iostreams.Part05.Lifetime

/-!
# [ostream.seeks] Seek members

`tellp()` and the two `seekp()` overloads of `basic_ostream`.

Draft: `source/iostreams.tex`, lines 6269–6305.
-/

namespace CppStd.Iostreams.Part05

open StreambufVirtual

variable {charT Loc SB α : Type}

/-- [ostream.seeks]/1: each seek member function begins execution by
constructing an object of class `sentry` and returns by destroying the
`sentry` object. An exception from the constructor or from the body
propagates (after the destructor has run on the latter path, as with stack
unwinding). Unlike the output functions, the body runs whatever the value
of the sentry. -/
def seekWrapper (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (s : OstreamState charT Loc SB)
    (body : OstreamState charT Loc SB → Outcome (α × OstreamState charT Loc SB)) :
    Outcome (α × OstreamState charT Loc SB) :=
  match sentryCtor impl ops s with
  | .error e => .error e
  | .ok (sen, s₁) =>
    match body s₁ with
    | .error e =>
      match handleCalledException s₁ e with
      | .error _ => .error e
      | .ok _ => .error e
    | .ok (a, s₂) => .ok (a, sentryDtor ops uncaughtExceptions sen s₂)

/-- An exception from the body of a seek member propagates ([ostream.seeks]/1
with the common rule of [ostream.general]/4 applied by the body itself). -/
theorem seekWrapper_error (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB)
    (body : OstreamState charT Loc SB → Outcome (α × OstreamState charT Loc SB))
    (sen : Sentry) (s₁ : OstreamState charT Loc SB) (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hb : body s₁ = .error e) :
    seekWrapper impl ops u s body = .error e := by
  simp only [seekWrapper, hc, hb]
  split
  · rfl
  · simp

theorem seekWrapper_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB)
    (body : OstreamState charT Loc SB → Outcome (α × OstreamState charT Loc SB))
    (sen : Sentry) (s₁ : OstreamState charT Loc SB) (a : α) (s₂ : OstreamState charT Loc SB)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hb : body s₁ = .ok (a, s₂)) :
    seekWrapper impl ops u s body = .ok (a, sentryDtor ops u sen s₂) := by
  simp only [seekWrapper, hc, hb]

/-- The seek functions access the output sequence through `rdbuf()`; a stream
with no buffer has `fail()` set once `init` or `clear` has run
([basic.ios.cons], [iostate.flags]), so this case is reached only from a
state the draft gives no behavior; it is treated as a failure indication. -/
def callRdbuf (s : OstreamState charT Loc SB) (f : SB → Outcome (Int × SB)) :
    Outcome (Int × OstreamState charT Loc SB) :=
  match s.rdbuf with
  | none => .ok (posFailure, s)
  | some sb =>
    match f sb with
    | .error e => .error e
    | .ok (r, sb') => .ok (r, { s with rdbuf := some sb' })

theorem callRdbuf_of_none (s : OstreamState charT Loc SB) (f : SB → Outcome (Int × SB))
    (h : s.rdbuf = none) : callRdbuf s f = .ok (posFailure, s) := by
  simp only [callRdbuf, h]

theorem callRdbuf_of_some (s : OstreamState charT Loc SB) (f : SB → Outcome (Int × SB))
    (sb : SB) (h : s.rdbuf = some sb) (hf : f sb = .ok (r, sb')) :
    callRdbuf s f = .ok (r, { s with rdbuf := some sb' }) := by
  simp only [callRdbuf, h, hf]

/-- If `callRdbuf` returns without throwing and the stream had a buffer, the
stream still has one afterwards. -/
theorem callRdbuf_rdbuf (s : OstreamState charT Loc SB) (f : SB → Outcome (Int × SB))
    {r s'} (h : callRdbuf s f = .ok (r, s')) (hs : s.rdbuf.isSome = true) :
    s'.rdbuf.isSome = true := by
  rcases hr : s.rdbuf with _ | sb
  · rw [hr] at hs; exact absurd hs (by simp)
  · rw [callRdbuf, hr] at h
    simp only at h
    cases hf : f sb with
    | error e => rw [hf] at h; exact absurd h (by simp)
    | ok p =>
      rw [hf] at h
      cases h
      simp

/-- After a seek: a result of `pos_type(-1)` is a failure, in which case
`setstate(failbit)` is called (which may throw `ios_base::failure`);
otherwise nothing happens. -/
def afterSeek (r : Int) (s : OstreamState charT Loc SB) :
    Outcome (Unit × OstreamState charT Loc SB) :=
  match r == posFailure with
  | true =>
    match s.setstate IosState.failbit with
    | .error e => .error e
    | .ok s₃ => .ok ((), s₃)
  | false => .ok ((), s)

theorem afterSeek_of_failure {r : Int} (h : r = posFailure) (s : OstreamState charT Loc SB) :
    afterSeek r s =
      (match s.setstate IosState.failbit with
      | .error e => .error e
      | .ok s₃ => .ok ((), s₃)) := by
  unfold afterSeek
  rw [h, beq_self_eq_true]

theorem afterSeek_of_success {r : Int} (h : r ≠ posFailure) (s : OstreamState charT Loc SB) :
    afterSeek r s = .ok ((), s) := by
  simp only [afterSeek]
  have hb : (r == posFailure) = false := by
    simpa [posFailure] using h
  rw [hb]

/-! ## `pos_type tellp()` -/

/-- [ostream.seeks]/2: if `fail() != false`, returns `pos_type(-1)` to
indicate failure; otherwise returns `rdbuf()->pubseekoff(0, cur, out)`. -/
def tellp (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (s : OstreamState charT Loc SB) :
    Outcome (Int × OstreamState charT Loc SB) :=
  seekWrapper impl ops uncaughtExceptions s fun s₁ =>
    if s₁.fail then
      .ok (posFailure, s₁)
    else
      callRdbuf s₁ (fun sb => ops.pubseekoff sb 0 SeekDir.cur OpenMode.output)

/-- A failed stream reports failure from `tellp()` without consulting the
buffer. -/
theorem tellp_of_fail (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s₁ : OstreamState charT Loc SB) (sen : Sentry)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = true) :
    tellp impl ops u s = .ok (posFailure, sentryDtor ops u sen s₁) := by
  simp only [tellp, seekWrapper, hc, hf, ite_eq_left]

/-- When `tellp()` returns a position other than `pos_type(-1)`, the stream
was not failed and the buffer's `pubseekoff` produced it. -/
theorem tellp_of_pubseekoff (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s₁ : OstreamState charT Loc SB) (sen : Sentry) (sb sb' : SB) (r : Int)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = false)
    (hs : s₁.rdbuf = some sb)
    (hp : ops.pubseekoff sb 0 SeekDir.cur OpenMode.output = .ok (r, sb')) :
    tellp impl ops u s = .ok (r, sentryDtor ops u sen { s₁ with rdbuf := some sb' }) := by
  simp only [tellp, seekWrapper, hc, hf, Bool.false_eq_true, ite_false,
    callRdbuf_of_some s₁ (fun sb => ops.pubseekoff sb 0 SeekDir.cur OpenMode.output) sb hs hp]

/-! ## `basic_ostream& seekp(pos_type)` -/

/-- The body of `seekp(pos)` through the `sentry` wrapper, before the
`*this` projection. -/
def seekpPosBody (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (pos : Int) (s : OstreamState charT Loc SB) :
    Outcome (Unit × OstreamState charT Loc SB) :=
  seekWrapper impl ops uncaughtExceptions s fun s₁ =>
    if s₁.fail then
      .ok ((), s₁)
    else
      match callRdbuf s₁ (fun sb => ops.pubseekpos sb pos OpenMode.output) with
      | .error e => .error e
      | .ok (r, s₂) => afterSeek r s₂

/-- [ostream.seeks]/3–4: if `fail() != true`, executes
`rdbuf()->pubseekpos(pos, ios_base::out)`; in case of failure, calls
`setstate(failbit)` (which may throw `ios_base::failure`). Returns `*this`. -/
def seekpPos (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (pos : Int) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  (seekpPosBody impl ops uncaughtExceptions pos s).map Prod.snd

theorem seekpPos_of_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (pos : Int) (s' : OstreamState charT Loc SB)
    (h : seekpPosBody impl ops u pos s = .ok ((), s')) :
    seekpPos impl ops u pos s = .ok s' := by
  rw [seekpPos, h]; rfl

theorem seekpPos_of_error (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (pos : Int) (e : Exn)
    (h : seekpPosBody impl ops u pos s = .error e) :
    seekpPos impl ops u pos s = .error e := by
  rw [seekpPos, h]; rfl

theorem seekpPos_ok_iff (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (pos : Int) (s' : OstreamState charT Loc SB) :
    seekpPos impl ops u pos s = .ok s' ↔ seekpPosBody impl ops u pos s = .ok ((), s') := by
  rw [seekpPos]
  cases seekpPosBody impl ops u pos s with
  | error e => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | ok p =>
    cases p with
    | mk a s₂ => cases a; simp [Except.map, Prod.snd, Except.ok.injEq, Prod.mk.injEq]

/-- A failed stream is left alone by `seekp(pos)`. -/
theorem seekpPosBody_of_fail (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (pos : Int) (s₁ : OstreamState charT Loc SB) (sen : Sentry)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = true) :
    seekpPosBody impl ops u pos s = .ok ((), sentryDtor ops u sen s₁) := by
  simp only [seekpPosBody, seekWrapper, hc, hf, ite_eq_left]

/-- When `pubseekpos` succeeds, no state bit is set. -/
theorem seekpPosBody_of_success (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (pos : Int) (s₁ : OstreamState charT Loc SB) (sen : Sentry) (sb sb' : SB)
    (r : Int) (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = false)
    (hs : s₁.rdbuf = some sb) (hr : r ≠ posFailure)
    (hp : ops.pubseekpos sb pos OpenMode.output = .ok (r, sb')) :
    seekpPosBody impl ops u pos s = .ok ((), sentryDtor ops u sen { s₁ with rdbuf := some sb' }) := by
  simp only [seekpPosBody, seekWrapper, hc, hf, Bool.false_eq_true, ite_false,
    callRdbuf_of_some s₁ (fun sb => ops.pubseekpos sb pos OpenMode.output) sb hs hp]
  simp only [afterSeek_of_success hr]

/-- When `pubseekpos` reports failure, the function calls
`setstate(failbit)`: the outcome is exactly that call. -/
theorem seekpPosBody_of_failure (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (pos : Int) (s₁ : OstreamState charT Loc SB) (sen : Sentry) (sb sb' : SB)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = false)
    (hs : s₁.rdbuf = some sb)
    (hp : ops.pubseekpos sb pos OpenMode.output = .ok (posFailure, sb')) :
    seekpPosBody impl ops u pos s =
      (match { s₁ with rdbuf := some sb' }.setstate IosState.failbit with
      | .error e => .error e
      | .ok s₃ => .ok ((), sentryDtor ops u sen s₃)) := by
  cases hst : { s₁ with rdbuf := some sb' }.setstate IosState.failbit with
  | error e =>
    have hb : seekpPosBody impl ops u pos s = .error e := by
      rw [seekpPosBody]
      refine seekWrapper_error impl ops u s _ (sen := sen) (s₁ := s₁) (e := e) hc ?_
      rw [ite_eq_right (by rw [hf]; simp),
        callRdbuf_of_some s₁ (fun sb => ops.pubseekpos sb pos OpenMode.output) sb hs hp]
      simp only
      rw [afterSeek_of_failure rfl, hst]
    rw [hb] <;> first | rfl | simp [hst]
  | ok s₃ =>
    have hb : seekpPosBody impl ops u pos s = .ok ((), sentryDtor ops u sen s₃) := by
      rw [seekpPosBody]
      refine seekWrapper_ok impl ops u s _ (sen := sen) (s₁ := s₁) (a := ()) (s₂ := s₃) hc ?_
      rw [ite_eq_right (by rw [hf]; simp),
        callRdbuf_of_some s₁ (fun sb => ops.pubseekpos sb pos OpenMode.output) sb hs hp]
      simp only
      rw [afterSeek_of_failure rfl, hst]
    rw [hb] <;> first | rfl | simp [hst]

/-- If `seekp(pos)` does not throw after a failed `pubseekpos`, the stream has
`failbit` set. -/
theorem seekpPos_failure_sets_failbit (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (pos : Int) (s₁ : OstreamState charT Loc SB) (sen : Sentry) (sb sb' : SB)
    (s' : OstreamState charT Loc SB)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = false)
    (hs : s₁.rdbuf = some sb)
    (hp : ops.pubseekpos sb pos OpenMode.output = .ok (posFailure, sb'))
    (hr : seekpPos impl ops u pos s = .ok s') :
    IosState.has s'.rdstate IosState.failbit = true := by
  rw [seekpPos_ok_iff] at hr
  rw [seekpPosBody_of_failure impl ops u pos s₁ sen sb sb' hc hf hs hp] at hr
  split at hr
  · exact absurd hr (by simp)
  · next s₃ hst =>
    cases hr
    have hst' : ({ s₁ with rdbuf := some sb' } : OstreamState charT Loc SB).clear
        (s₁.rdstate ||| IosState.failbit) = .ok s₃ := hst
    have h₃ := OstreamState.clear_of_no_throw hst'
    have hb : ({ s₁ with rdbuf := some sb' } : OstreamState charT Loc SB).rdbuf.isSome = true :=
      rfl
    rcases sentryDtor_rdstate ops u sen s₃ with h | h <;> rw [h, h₃.1, hb] <;>
      simp [IosState.has_or, IosState.has, Nat.and_or_distrib_right, Nat.and_self,
        Nat.or_eq_zero_iff, IosState.failbit, IosState.goodbit]

/-! ## `basic_ostream& seekp(off_type, ios_base::seekdir)` -/

/-- The body of `seekp(off, dir)` through the `sentry` wrapper, before the
`*this` projection. -/
def seekpOffBody (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (off : Int) (dir : SeekDir) (s : OstreamState charT Loc SB) :
    Outcome (Unit × OstreamState charT Loc SB) :=
  seekWrapper impl ops uncaughtExceptions s fun s₁ =>
    if s₁.fail then
      .ok ((), s₁)
    else
      match callRdbuf s₁ (fun sb => ops.pubseekoff sb off dir OpenMode.output) with
      | .error e => .error e
      | .ok (r, s₂) => afterSeek r s₂

/-- [ostream.seeks]/5–6: if `fail() != true`, executes
`rdbuf()->pubseekoff(off, dir, ios_base::out)`; in case of failure, calls
`setstate(failbit)` (which may throw `ios_base::failure`). Returns `*this`. -/
def seekpOff (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (off : Int) (dir : SeekDir) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  (seekpOffBody impl ops uncaughtExceptions off dir s).map Prod.snd

theorem seekpOff_of_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (off : Int) (dir : SeekDir) (s' : OstreamState charT Loc SB)
    (h : seekpOffBody impl ops u off dir s = .ok ((), s')) :
    seekpOff impl ops u off dir s = .ok s' := by
  rw [seekpOff, h]; rfl

theorem seekpOff_of_error (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (off : Int) (dir : SeekDir) (e : Exn)
    (h : seekpOffBody impl ops u off dir s = .error e) :
    seekpOff impl ops u off dir s = .error e := by
  rw [seekpOff, h]; rfl

theorem seekpOff_ok_iff (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (off : Int) (dir : SeekDir) (s' : OstreamState charT Loc SB) :
    seekpOff impl ops u off dir s = .ok s' ↔ seekpOffBody impl ops u off dir s = .ok ((), s') := by
  rw [seekpOff]
  cases seekpOffBody impl ops u off dir s with
  | error e => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | ok p =>
    cases p with
    | mk a s₂ => cases a; simp [Except.map, Prod.snd, Except.ok.injEq, Prod.mk.injEq]

/-- A failed stream is left alone by `seekp(off, dir)`. -/
theorem seekpOffBody_of_fail (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (off : Int) (dir : SeekDir) (s₁ : OstreamState charT Loc SB) (sen : Sentry)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = true) :
    seekpOffBody impl ops u off dir s = .ok ((), sentryDtor ops u sen s₁) := by
  simp only [seekpOffBody, seekWrapper, hc, hf, ite_eq_left]

/-- When `pubseekoff` succeeds, no state bit is set. -/
theorem seekpOffBody_of_success (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (off : Int) (dir : SeekDir) (s₁ : OstreamState charT Loc SB) (sen : Sentry)
    (sb sb' : SB) (r : Int) (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = false)
    (hs : s₁.rdbuf = some sb) (hr : r ≠ posFailure)
    (hp : ops.pubseekoff sb off dir OpenMode.output = .ok (r, sb')) :
    seekpOffBody impl ops u off dir s = .ok ((), sentryDtor ops u sen { s₁ with rdbuf := some sb' }) := by
  simp only [seekpOffBody, seekWrapper, hc, hf, Bool.false_eq_true, ite_false,
    callRdbuf_of_some s₁ (fun sb => ops.pubseekoff sb off dir OpenMode.output) sb hs hp]
  simp only [afterSeek_of_success hr]

/-- When `pubseekoff` reports failure, the function calls `setstate(failbit)`:
the outcome is exactly that call. -/
theorem seekpOffBody_of_failure (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (off : Int) (dir : SeekDir) (s₁ : OstreamState charT Loc SB) (sen : Sentry)
    (sb sb' : SB) (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = false)
    (hs : s₁.rdbuf = some sb)
    (hp : ops.pubseekoff sb off dir OpenMode.output = .ok (posFailure, sb')) :
    seekpOffBody impl ops u off dir s =
      (match { s₁ with rdbuf := some sb' }.setstate IosState.failbit with
      | .error e => .error e
      | .ok s₃ => .ok ((), sentryDtor ops u sen s₃)) := by
  cases hst : { s₁ with rdbuf := some sb' }.setstate IosState.failbit with
  | error e =>
    have hb : seekpOffBody impl ops u off dir s = .error e := by
      rw [seekpOffBody]
      refine seekWrapper_error impl ops u s _ (sen := sen) (s₁ := s₁) (e := e) hc ?_
      rw [ite_eq_right (by rw [hf]; simp),
        callRdbuf_of_some s₁ (fun sb => ops.pubseekoff sb off dir OpenMode.output) sb hs hp]
      simp only
      rw [afterSeek_of_failure rfl, hst]
    rw [hb] <;> first | rfl | simp [hst]
  | ok s₃ =>
    have hb : seekpOffBody impl ops u off dir s = .ok ((), sentryDtor ops u sen s₃) := by
      rw [seekpOffBody]
      refine seekWrapper_ok impl ops u s _ (sen := sen) (s₁ := s₁) (a := ()) (s₂ := s₃) hc ?_
      rw [ite_eq_right (by rw [hf]; simp),
        callRdbuf_of_some s₁ (fun sb => ops.pubseekoff sb off dir OpenMode.output) sb hs hp]
      simp only
      rw [afterSeek_of_failure rfl, hst]
    rw [hb] <;> first | rfl | simp [hst]

/-- If `seekp(off, dir)` does not throw after a failed `pubseekoff`, the stream
has `failbit` set. -/
theorem seekpOff_failure_sets_failbit (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (off : Int) (dir : SeekDir) (s₁ : OstreamState charT Loc SB) (sen : Sentry)
    (sb sb' : SB) (s' : OstreamState charT Loc SB)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hf : s₁.fail = false)
    (hs : s₁.rdbuf = some sb)
    (hp : ops.pubseekoff sb off dir OpenMode.output = .ok (posFailure, sb'))
    (hr : seekpOff impl ops u off dir s = .ok s') :
    IosState.has s'.rdstate IosState.failbit = true := by
  rw [seekpOff_ok_iff] at hr
  rw [seekpOffBody_of_failure impl ops u off dir s₁ sen sb sb' hc hf hs hp] at hr
  split at hr
  · exact absurd hr (by simp)
  · next s₃ hst =>
    cases hr
    have hst' : ({ s₁ with rdbuf := some sb' } : OstreamState charT Loc SB).clear
        (s₁.rdstate ||| IosState.failbit) = .ok s₃ := hst
    have h₃ := OstreamState.clear_of_no_throw hst'
    have hb : ({ s₁ with rdbuf := some sb' } : OstreamState charT Loc SB).rdbuf.isSome = true :=
      rfl
    rcases sentryDtor_rdstate ops u sen s₃ with h | h <;> rw [h, h₃.1, hb] <;>
      simp [IosState.has_or, IosState.has, Nat.and_or_distrib_right, Nat.and_self,
        Nat.or_eq_zero_iff, IosState.failbit, IosState.goodbit]

end CppStd.Iostreams.Part05
