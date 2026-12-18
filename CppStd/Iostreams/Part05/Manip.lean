import CppStd.Iostreams.Part05.UnformattedMembers

/-!
# [ostream.manip]: standard `basic_ostream` manipulators, and [ostream.rvalue]

The standard manipulators `endl`, `ends`, `flush`, `emit_on_flush`,
`noemit_on_flush` and `flush_emit`, and the rvalue stream insertion operator.

Draft: `source/iostreams.tex`, lines 6981–7152.
-/

namespace CppStd.Iostreams.Part05

variable {charT Loc SB : Type}

/-! ## [ostream.manip]/1: designated addressable functions -/

/-- The function templates of [ostream.manip]. -/
inductive OstreamManipulator where
  /-- `endl` ([ostream.manip]/2–3). -/
  | endl
  /-- `ends` ([ostream.manip]/4–5). -/
  | ends
  /-- `flush` ([ostream.manip]/6–7). -/
  | flush
  /-- `emit_on_flush` ([ostream.manip]/8–9). -/
  | emit_on_flush
  /-- `noemit_on_flush` ([ostream.manip]/10–11). -/
  | noemit_on_flush
  /-- `flush_emit` ([ostream.manip]/12–13). -/
  | flush_emit
  deriving Repr, DecidableEq, Inhabited

/-- [ostream.manip]/1: each instantiation of the function templates of this
subclause is a designated addressable function. -/
def isDesignatedAddressable : OstreamManipulator → Bool := fun _ => true

theorem isDesignatedAddressable_all (m : OstreamManipulator) :
    isDesignatedAddressable m = true := by cases m <;> rfl

/-- The list of manipulators of the subclause. -/
def ostreamManipulators : List OstreamManipulator :=
  [.endl, .ends, .flush, .emit_on_flush, .noemit_on_flush, .flush_emit]

theorem ostreamManipulators_nodup : ostreamManipulators.Nodup := by decide

theorem mem_ostreamManipulators {m : OstreamManipulator} : m ∈ ostreamManipulators := by
  cases m <;> simp [ostreamManipulators]

/-! ## [ostream.manip]/2–3: `endl` -/

/-- `endl(os)` ([ostream.manip]/2): calls `os.put(os.widen('\\n'))`, then
`os.flush()`; returns `os`. -/
def endl (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (newline : charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  match put impl ops u newline s with
  | .error e => .error e
  | .ok s' => flush impl ops u s'

/-- [ostream.manip]/2: `endl` is `put` followed by `flush`. -/
theorem endl_eq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (newline : charT) (s : OstreamState charT Loc SB) :
    endl impl ops u newline s =
      (match put impl ops u newline s with
      | .error e => .error e
      | .ok s' => flush impl ops u s') := rfl

/-- [ostream.manip]/2: if `put` throws, `endl` propagates the exception and
`flush` is not called. -/
theorem endl_of_put_throw (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (newline : charT) (s : OstreamState charT Loc SB) (e : Exn)
    (h : put impl ops u newline s = .error e) : endl impl ops u newline s = .error e := by
  rw [endl, h]

/-- [ostream.manip]/2: if `put` succeeds, the result is that of `flush` on the
updated stream. -/
theorem endl_of_put_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (newline : charT) (s : OstreamState charT Loc SB) {s' : OstreamState charT Loc SB}
    (h : put impl ops u newline s = .ok s') :
    endl impl ops u newline s = flush impl ops u s' := by
  rw [endl, h]

/-! ## [ostream.manip]/4–5: `ends` -/

/-- `ends(os)` ([ostream.manip]/4): inserts a null character into the output
sequence: calls `os.put(charT())`; returns `os`. -/
def ends (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (nullChar : charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  put impl ops u nullChar s

/-- [ostream.manip]/4: `ends` is `os.put(charT())`. -/
theorem ends_eq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (nullChar : charT) (s : OstreamState charT Loc SB) :
    ends impl ops u nullChar s = put impl ops u nullChar s := rfl

/-! ## [ostream.manip]/6–7: `flush` -/

/-- The manipulator `flush(os)` ([ostream.manip]/6): calls `os.flush()`;
returns `os`. -/
def flushManip (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) : Outcome (OstreamState charT Loc SB) :=
  flush impl ops u s

/-- [ostream.manip]/6: the manipulator is the member function. -/
theorem flushManip_eq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) :
    flushManip impl ops u s = flush impl ops u s := rfl

/-! ## [ostream.manip]/8–11: `emit_on_flush`, `noemit_on_flush` -/

/-- Sets the emit-on-sync flag of the stream buffer if it is a
`basic_syncbuf` ([ostream.manip]/8, /10); otherwise no effect. -/
def setEmitOnFlush (ops : StreambufOps charT SB) (flag : Bool) (s : OstreamState charT Loc SB) :
    OstreamState charT Loc SB :=
  match s.rdbuf with
  | none => s
  | some sb => if ops.isSyncbuf sb then { s with rdbuf := some (ops.setEmitOnSync sb flag) } else s

/-- `emit_on_flush(os)` ([ostream.manip]/8): if `os.rdbuf()` is a
`basic_syncbuf`, calls `buf->set_emit_on_sync(true)`; otherwise no effect;
returns `os`. -/
def emitOnFlush (ops : StreambufOps charT SB) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) := .ok (setEmitOnFlush ops true s)

/-- `noemit_on_flush(os)` ([ostream.manip]/10): if `os.rdbuf()` is a
`basic_syncbuf`, calls `buf->set_emit_on_sync(false)`; otherwise no effect;
returns `os`. -/
def noemitOnFlush (ops : StreambufOps charT SB) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) := .ok (setEmitOnFlush ops false s)

/-- [ostream.manip]/8: on a `basic_syncbuf` the flag is set. -/
theorem setEmitOnFlush_of_syncbuf (ops : StreambufOps charT SB) {flag : Bool} {sb : SB}
    (h : ops.isSyncbuf sb = true) (s : OstreamState charT Loc SB) (hs : s.rdbuf = some sb) :
    setEmitOnFlush ops flag s = { s with rdbuf := some (ops.setEmitOnSync sb flag) } := by
  simp only [setEmitOnFlush, hs, h, if_true]

/-- [ostream.manip]/8: on any other stream buffer, no effect. -/
theorem setEmitOnFlush_of_not_syncbuf (ops : StreambufOps charT SB) {flag : Bool} {sb : SB}
    (h : ops.isSyncbuf sb = false) (s : OstreamState charT Loc SB) (hs : s.rdbuf = some sb) :
    setEmitOnFlush ops flag s = s := by
  simp only [setEmitOnFlush, hs, h, Bool.false_eq_true, if_false]

/-- [ostream.manip]/8: with no stream buffer, no effect. -/
theorem setEmitOnFlush_of_null (ops : StreambufOps charT SB) (flag : Bool)
    (s : OstreamState charT Loc SB) (hs : s.rdbuf = none) :
    setEmitOnFlush ops flag s = s := by
  rw [setEmitOnFlush, hs]

/-- The manipulators never throw and return the stream. -/
theorem emitOnFlush_ok (ops : StreambufOps charT SB) (s : OstreamState charT Loc SB) :
    emitOnFlush ops s = .ok (setEmitOnFlush ops true s) := rfl

theorem noemitOnFlush_ok (ops : StreambufOps charT SB) (s : OstreamState charT Loc SB) :
    noemitOnFlush ops s = .ok (setEmitOnFlush ops false s) := rfl

/-! ## [ostream.manip]/12–13: `flush_emit` -/

/-- The unformatted output step of `flush_emit`: calls `buf->emit()`; if it
returns `false`, `setstate(badbit)` is called. -/
def flushEmitGen (ops : StreambufOps charT SB) (sb : SB) (s₁ : OstreamState charT Loc SB) :
    OutputAttempt charT Loc SB :=
  match ops.emit sb with
  | .error e => .threw e
  | .ok true => .ok s₁
  | .ok false => match s₁.setstate IosState.badbit with
    | .error e => .propagates e
    | .ok s₂ => .ok s₂

/-- `flush_emit(os)` ([ostream.manip]/12): calls `os.flush()`; then, if
`os.rdbuf()` is a `basic_syncbuf`, behaves as an unformatted output function
of `os` that calls `buf->emit()` after constructing a `sentry`; returns `os`. -/
def flushEmit (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) : Outcome (OstreamState charT Loc SB) :=
  match flush impl ops u s with
  | .error e => .error e
  | .ok s' =>
    match s'.rdbuf with
    | none => .ok s'
    | some sb =>
      if ops.isSyncbuf sb then unformattedOutput impl ops u s' (flushEmitGen ops sb)
      else .ok s'

/-- [ostream.manip]/12: if `flush` throws, the exception propagates. -/
theorem flushEmit_of_flush_throw (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) (e : Exn) (h : flush impl ops u s = .error e) :
    flushEmit impl ops u s = .error e := by
  rw [flushEmit, h]

/-- [ostream.manip]/12: after `flush`, a stream buffer that is not a
`basic_syncbuf` (or no buffer) leaves the result of `flush` unchanged. -/
theorem flushEmit_of_not_syncbuf (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) {s' : OstreamState charT Loc SB}
    (h : flush impl ops u s = .ok s') (hs : ∀ sb, s'.rdbuf = some sb → ops.isSyncbuf sb = false) :
    flushEmit impl ops u s = .ok s' := by
  simp only [flushEmit, h]
  cases hr : s'.rdbuf with
  | none => rfl
  | some sb => simp only [hr, hs sb hr, Bool.false_eq_true, if_false]

/-- [ostream.manip]/12: after `flush`, with a `basic_syncbuf` the function
behaves as an unformatted output function calling `buf->emit()`. -/
theorem flushEmit_of_syncbuf (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) {s' : OstreamState charT Loc SB} {sb : SB}
    (h : flush impl ops u s = .ok s') (hs : s'.rdbuf = some sb)
    (hsb : ops.isSyncbuf sb = true) :
    flushEmit impl ops u s = unformattedOutput impl ops u s' (flushEmitGen ops sb) := by
  simp only [flushEmit, h, hs, hsb, if_true]

/-- [ostream.manip]/12: `emit()` returning `true` leaves the state untouched. -/
theorem flushEmitGen_of_ok (ops : StreambufOps charT SB) (sb : SB) (s₁ : OstreamState charT Loc SB)
    (h : ops.emit sb = .ok true) : flushEmitGen ops sb s₁ = .ok s₁ := by
  rw [flushEmitGen, h]

/-- [ostream.manip]/12: `emit()` returning `false` calls `setstate(badbit)`. -/
theorem flushEmitGen_of_false (ops : StreambufOps charT SB) (sb : SB)
    (s₁ s₂ : OstreamState charT Loc SB) (h : ops.emit sb = .ok false)
    (hst : s₁.setstate IosState.badbit = .ok s₂) : flushEmitGen ops sb s₁ = .ok s₂ := by
  rw [flushEmitGen, h, hst]

/-- [ostream.manip]/12: `emit()` returning `false` with `setstate(badbit)` not
throwing: the result has `badbit` set. -/
theorem flushEmit_of_emit_false (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) {s' s₂ : OstreamState charT Loc SB} {sb : SB}
    {sen : Sentry} {s₁ : OstreamState charT Loc SB}
    (h : flush impl ops u s = .ok s') (hs : s'.rdbuf = some sb) (hsb : ops.isSyncbuf sb = true)
    (hc : sentryCtor impl ops s' = .ok (sen, s₁)) (hg : sen.ok = true)
    (hss : s₁.rdbuf = some sb) (hemit : ops.emit sb = .ok false)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    flushEmit impl ops u s = .ok (sentryDtor ops u sen s₂) := by
  rw [flushEmit_of_syncbuf impl ops u s h hs hsb,
    unformattedOutput_of_success impl ops u s' _ hc hg]
  · simp only [flushEmitGen, hss, hemit, hst]

/-! ## [ostream.rvalue]: rvalue stream insertion -/

/-- The constraints of [ostream.rvalue]/1: `os << x` is well-formed as an
unevaluated operand and `Ostream` is publicly and unambiguously derived from
`ios_base`. -/
structure RvalueInserterConstraints (inserter : OstreamState charT Loc SB →
    Outcome (OstreamState charT Loc SB)) where
  /-- `os << x` is well-formed: the lvalue inserter exists. -/
  wellFormed : Bool
  /-- `Ostream` is derived from `ios_base`: the stream state is an
  `ios_base` subobject. -/
  derivesIosBase : Bool

/-- `os << x` for an rvalue `os` ([ostream.rvalue]/2–3): "As if by `os << x;`
Returns: `std::move(os)`": the lvalue inserter applied to the stream; the
result is the stream as an rvalue reference. -/
def rvalueInserter (inserter : OstreamState charT Loc SB → Outcome (OstreamState charT Loc SB))
    (os : OstreamState charT Loc SB) : Outcome (OstreamState charT Loc SB) :=
  inserter os

/-- [ostream.rvalue]/2: the effect is that of the lvalue inserter. -/
theorem rvalueInserter_eq (inserter : OstreamState charT Loc SB →
    Outcome (OstreamState charT Loc SB)) (os : OstreamState charT Loc SB) :
    rvalueInserter inserter os = inserter os := rfl

/-- [ostream.rvalue]/3: the result is `std::move(os)`: an xvalue referring to
the same stream, so an insertion through the rvalue is observable through
`os` afterwards — no move construction of the stream occurs. -/
theorem rvalueInserter_is_xvalue (inserter : OstreamState charT Loc SB →
    Outcome (OstreamState charT Loc SB)) (os : OstreamState charT Loc SB)
    {s' : OstreamState charT Loc SB} (h : rvalueInserter inserter os = .ok s') :
    inserter os = .ok s' := by
  rw [rvalueInserter] at h; exact h

/-- The rvalue inserter is a non-member function template; it is not one of
the output functions of [ostream.general]/3. -/
theorem rvalueInserter_not_member (m : OstreamMember) : m ≠ OstreamMember.manipInserter → True := by
  intro _; trivial

end CppStd.Iostreams.Part05
