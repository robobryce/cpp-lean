import CppStd.Iostreams.Part08.Atomic

/-!
# [syncstream.osyncstream.overview], [syncstream.osyncstream.cons],
[syncstream.osyncstream.members]: class template `basic_osyncstream`

The `basic_ostream` base subobject is modelled minimally ([ostream],
[ostream.sentry], [basic.ios.members]): an `rdstate()`, an `exceptions()`
mask, and the `rdbuf()` it is associated with. The examples of
[syncstream.osyncstream.overview]/2–3 and [syncstream.osyncstream.members]
are replayed on the model as `#guard` checks.
-/

namespace CppStd.Iostreams.Part08

/-! ## A minimal model of the `basic_ostream` base subobject -/

/-- `ios_base::iostate` bits ([ios.types.iostate]). -/
structure Iostate where
  /-- `ios_base::badbit`. -/
  badbit : Bool := false
  /-- `ios_base::failbit`. -/
  failbit : Bool := false
  /-- `ios_base::eofbit`. -/
  eofbit : Bool := false
  deriving Repr, DecidableEq

/-- `ios_base::badbit`. -/
def Iostate.bad : Iostate := { badbit := true }
/-- `ios_base::failbit`. -/
def Iostate.fail : Iostate := { failbit := true }

/-- `rdstate() == good()`: no bit is set. -/
def Iostate.good (s : Iostate) : Bool := !(s.badbit || s.failbit || s.eofbit)

/-- Bitwise `&` of two states. -/
def Iostate.and (a b : Iostate) : Iostate :=
  ⟨a.badbit && b.badbit, a.failbit && b.failbit, a.eofbit && b.eofbit⟩

/-- Bitwise `|` of two states. -/
def Iostate.or (a b : Iostate) : Iostate :=
  ⟨a.badbit || b.badbit, a.failbit || b.failbit, a.eofbit || b.eofbit⟩

/-- `state == 0`: no bit set. -/
def Iostate.isZero (s : Iostate) : Bool := !(s.badbit || s.failbit || s.eofbit)

theorem Iostate.good_iff (s : Iostate) : s.good = true ↔ s.isZero = true := by
  simp [good, isZero]

/-- Exceptions that can escape the members of `basic_osyncstream`. -/
inductive OSyncExc where
  /-- `ios_base::failure`, thrown by `setstate` when the new `rdstate()` has a
  bit in the `exceptions()` mask ([basic.ios.members]). -/
  | failure
  /-- An exception thrown by `sb.emit()`, i.e. by a member function of the
  wrapped stream buffer. -/
  | syncbuf (e : SyncBufExc)
  deriving Repr, DecidableEq, Inhabited

/-- What `rdbuf()` of the stream refers to: the exposed `sb` subobject, or an
external stream buffer. -/
inductive RdbufRef where
  /-- `addressof(sb)`. -/
  | sb
  /-- Some other stream buffer object. -/
  | external (i : StreamBufId)
  deriving Repr, DecidableEq

/-- Abstract state of the `basic_ostream<charT, traits>` base subobject. -/
structure OStreamBase where
  /-- `rdbuf()`. -/
  rdbuf : RdbufRef := .sb
  /-- `rdstate()`. -/
  rdstate : Iostate := {}
  /-- `exceptions()`. -/
  exceptions : Iostate := {}
  deriving Repr

/-- [basic.ios.members] `setstate(state)`: sets the bits of `state` in
`rdstate()` and throws `ios_base::failure` if the resulting state has a bit
in common with `exceptions()`. -/
def OStreamBase.setstate (b : OStreamBase) (st : Iostate) : Except OSyncExc OStreamBase :=
  if Iostate.isZero ((b.rdstate.or st).and b.exceptions) then .ok { b with rdstate := b.rdstate.or st }
  else .error OSyncExc.failure

/-- [ostream.sentry] (local model): the sentry converts to `true` when the
stream is good; otherwise it calls `setstate(failbit)` and converts to
`false`. -/
def sentry (b : OStreamBase) : Except OSyncExc (Bool × OStreamBase) :=
  if b.rdstate.good then .ok (true, b)
  else (b.setstate Iostate.fail).map (fun b' => (false, b'))

theorem OStreamBase.setstate_ok (b : OStreamBase) (st : Iostate)
    (h : Iostate.isZero ((b.rdstate.or st).and b.exceptions) = true) :
    b.setstate st = .ok { b with rdstate := b.rdstate.or st } := by
  unfold setstate
  simp only [h]
  rfl

/-- If the new state has a bit in the mask, `setstate` throws
`ios_base::failure`. -/
theorem OStreamBase.setstate_throws (b : OStreamBase) (st : Iostate)
    (h : Iostate.isZero ((b.rdstate.or st).and b.exceptions) = false) :
    b.setstate st = .error OSyncExc.failure := by
  unfold setstate
  simp only [h]
  rfl

theorem sentry_good (b : OStreamBase) (h : b.rdstate.good = true) : sentry b = .ok (true, b) := by
  simp [sentry, h]

theorem sentry_not_good (b : OStreamBase) (h : b.rdstate.good = false) :
    sentry b = (b.setstate Iostate.fail).map (fun b' => (false, b')) := by
  simp [sentry, h]

/-! ## [syncstream.osyncstream.overview]: the abstract state -/

/-- Members of `basic_osyncstream` listed in the synopsis of
[syncstream.osyncstream.overview]/1. -/
inductive OSyncStreamMember where
  | ctorBufAlloc | ctorBuf | ctorOstreamAlloc | ctorOstream | moveCtor | dtor
  | moveAssign
  | emit | getWrapped | rdbuf
  deriving Repr, DecidableEq, Inhabited

/-- The synopsis of `basic_osyncstream` ([syncstream.osyncstream.overview]/1). -/
def oSyncStreamSynopsis : OSyncStreamMember → MemberSig
  | .ctorBufAlloc => { name := "basic_osyncstream", ret := "ctor", params := ["streambuf_type*", "const Allocator&"] }
  | .ctorBuf => { name := "basic_osyncstream", ret := "ctor", params := ["streambuf_type* obuf"] }
  | .ctorOstreamAlloc => { name := "basic_osyncstream", ret := "ctor", params := ["basic_ostream<charT, traits>&", "const Allocator&"] }
  | .ctorOstream => { name := "basic_osyncstream", ret := "ctor", params := ["basic_ostream<charT, traits>&"] }
  | .moveCtor => { name := "basic_osyncstream", ret := "ctor", params := ["basic_osyncstream&&"], isNoexcept := true }
  | .dtor => { name := "~basic_osyncstream", ret := "dtor", params := [] }
  | .moveAssign => { name := "operator=", ret := "basic_osyncstream&", params := ["basic_osyncstream&&"] }
  | .emit => { name := "emit", ret := "void", params := [] }
  | .getWrapped => { name := "get_wrapped", ret := "streambuf_type*", params := [], isNoexcept := true, isConst := true }
  | .rdbuf => { name := "rdbuf", ret := "syncbuf_type*", params := [], isNoexcept := true, isConst := true }

/-- All members of the synopsis, in order. -/
def oSyncStreamMembers : List OSyncStreamMember :=
  [.ctorBufAlloc, .ctorBuf, .ctorOstreamAlloc, .ctorOstream, .moveCtor, .dtor, .moveAssign, .emit, .getWrapped, .rdbuf]

/- `basic_osyncstream(streambuf_type*, const Allocator&)` is the target of the
  three delegating constructors; `rdbuf()` is the only member defined inline. -/
#guard ((oSyncStreamSynopsis .ctorBuf).params.length == 1)
#guard ((oSyncStreamSynopsis .ctorOstreamAlloc).params.length == 2)
#guard ((oSyncStreamMembers.filter fun m => (oSyncStreamSynopsis m).isNoexcept).map
    (oSyncStreamSynopsis · |>.name) == ["basic_osyncstream", "get_wrapped", "rdbuf"])
#guard ((oSyncStreamMembers.map fun m => (oSyncStreamSynopsis m).name) ==
  ["basic_osyncstream", "basic_osyncstream", "basic_osyncstream", "basic_osyncstream",
    "basic_osyncstream", "~basic_osyncstream", "operator=", "emit", "get_wrapped", "rdbuf"])

/-- Abstract state of a `basic_osyncstream<charT, traits, Allocator>` object
([syncstream.osyncstream.overview]/1): the exposed `sb` member and the
`basic_ostream` base subobject. -/
structure OSyncStream (charT A : Type) where
  /-- The `basic_syncbuf` member `sb`. -/
  sb : SyncBufState charT A
  /-- The `basic_ostream<charT, traits>` base subobject. -/
  base : OStreamBase := {}
  deriving Repr

/-- [syncstream.osyncstream.overview]/1: `rdbuf() const noexcept` returns
`addressof(sb)`. -/
def OSyncStream.rdbuf (s : OSyncStream charT A) : SyncBufState charT A := s.sb

/-- The base subobject is associated with `sb`: `rdbuf()` of the base refers to
`addressof(sb)` ([syncstream.osyncstream.cons]/1, /4). -/
def OSyncStream.basePointsToSb (s : OSyncStream charT A) : Prop := s.base.rdbuf = RdbufRef.sb

/-! ## [syncstream.osyncstream.cons]: construction -/

/-- `basic_osyncstream(streambuf_type* buf, const Allocator& allocator)`
([syncstream.osyncstream.cons]/1–3): initializes `sb` from `buf` and
`allocator` and the base class with `basic_ostream<charT, traits>(addressof(sb))`. -/
def oSyncConstruct (env : EmitEnv) (buf : Option StreamBufId) (a : A) :
    Except OSyncExc (OSyncStream charT A) :=
  match construct env buf a with
  | .error e => .error (OSyncExc.syncbuf e)
  | .ok sb => .ok ⟨sb, { rdbuf := .sb }⟩

/-- [syncstream.osyncstream.cons]/3 (ensures): `get_wrapped() == buf`. -/
theorem oSyncConstruct_wrapped (env : EmitEnv) (buf : Option StreamBufId) (a : A)
    (h : oSyncConstruct env buf a = .ok s) :
    s.sb.get_wrapped = buf ∧ s.basePointsToSb ∧ s.base.rdstate.good = true := by
  unfold oSyncConstruct at h
  split at h
  · rename_i e he; simp at h
  · rename_i sb' he
    simp only [Except.ok.injEq] at h
    have h1 := (construct_eq _ env buf a sb' he).1
    cases h
    exact ⟨h1, rfl, rfl⟩

/-- `basic_osyncstream(streambuf_type* obuf)` delegates with `Allocator()`. -/
def oSyncConstructDefaultAlloc (charT : Type) (env : EmitEnv) [Inhabited A] (buf : Option StreamBufId) :
    Except OSyncExc (OSyncStream charT A) :=
  oSyncConstruct env buf default

/-- `basic_osyncstream(basic_ostream<charT, traits>& os, const Allocator&)`
delegates with `os.rdbuf()`. -/
def oSyncConstructFromOstream (env : EmitEnv) (os : OStreamBase) (a : A) :
    Except OSyncExc (OSyncStream charT A) :=
  match os.rdbuf with
  | .external i => oSyncConstruct env (some i) a
  | .sb => oSyncConstruct env none a

/-- `basic_osyncstream(basic_ostream<charT, traits>& os)` delegates with
`Allocator()`. -/
def oSyncConstructFromOstreamDefaultAlloc (charT : Type) (env : EmitEnv) [Inhabited A] (os : OStreamBase) :
    Except OSyncExc (OSyncStream charT A) :=
  oSyncConstructFromOstream env os default

/-- [syncstream.osyncstream.cons]/4–5: `basic_osyncstream(basic_osyncstream&& other) noexcept`
move constructs the base class and `sb` from `other` and calls
`set_rdbuf(addressof(sb))`. -/
def oSyncMoveConstruct (other : OSyncStream charT A) : OSyncStream charT A × OSyncStream charT A :=
  let (t, o) := moveConstruct other.sb
  ({ sb := t, base := { other.base with rdbuf := .sb } },
   { sb := o, base := other.base })

/-- The base subobject of the new object refers to its own `sb`
([syncstream.osyncstream.cons]/4). -/
theorem oSyncMoveConstruct_base (other : OSyncStream charT A) :
    (oSyncMoveConstruct other).1.basePointsToSb := rfl

/-- [syncstream.osyncstream.cons]/5 (ensures): `get_wrapped()` is what
`other.get_wrapped()` was, and `other.get_wrapped() == nullptr`. -/
theorem oSyncMoveConstruct_wrapped (other : OSyncStream charT A) :
    (oSyncMoveConstruct other).1.sb.get_wrapped = other.sb.get_wrapped ∧
    (oSyncMoveConstruct other).2.sb.get_wrapped = none :=
  moveConstruct_wrapped other.sb

/-! ## [syncstream.osyncstream.members]: member functions -/

/-- `get_wrapped() const noexcept` ([syncstream.osyncstream.members]/7):
returns `sb.get_wrapped()`. -/
def OSyncStream.get_wrapped (s : OSyncStream charT A) : Option StreamBufId := s.sb.get_wrapped

/-- `emit()` ([syncstream.osyncstream.members]/1): behaves as an unformatted
output function ([ostream.unformatted]): after constructing a sentry, calls
`sb.emit()`; if that returns `false`, calls `setstate(ios_base::badbit)`. An
exception thrown by `sb.emit()` or by `setstate` propagates. -/
def oSyncEmit (w : World charT) (s : OSyncStream charT A) :
    Except OSyncExc (OSyncStream charT A × World charT) :=
  match sentry s.base with
  | .error e => .error e
  | .ok (true, b') =>
    match emit w s.sb with
    | .error e => .error (OSyncExc.syncbuf e)
    | .ok (true, sb', w') => .ok ({ s with sb := sb', base := b' }, w')
    | .ok (false, sb', w') =>
      (b'.setstate Iostate.bad).map (fun b'' => ({ s with sb := sb', base := b'' }, w'))
  | .ok (false, b') => .ok ({ s with base := b' }, w)

/-- When the stream is good and `sb.emit()` succeeds, the output has been
transferred and the stream state is unchanged. -/
theorem oSyncEmit_success (w : World charT) (s : OSyncStream charT A) (hg : s.base.rdstate.good = true)
    (h : emit w s.sb = .ok (true, sb', w')) :
    oSyncEmit w s = .ok ({ s with sb := sb' }, w') := by
  unfold oSyncEmit
  rw [sentry_good s.base hg, h]

/-- When `sb.emit()` returns `false`, `badbit` is set
([syncstream.osyncstream.members]/1). -/
theorem oSyncEmit_failure_sets_badbit (w : World charT) (s : OSyncStream charT A)
    (hg : s.base.rdstate.good = true) (h : emit w s.sb = .ok (false, sb', w'))
    (hm : Iostate.isZero ((s.base.rdstate.or Iostate.bad).and s.base.exceptions) = true) :
    ∃ s', oSyncEmit w s = .ok (s', w') ∧ s'.base.rdstate.badbit = true := by
  unfold oSyncEmit
  rw [sentry_good s.base hg, h]
  dsimp only
  rw [s.base.setstate_ok Iostate.bad hm]
  refine ⟨{ s with sb := sb', base := { s.base with rdstate := s.base.rdstate.or Iostate.bad } }, rfl, ?_⟩
  show (s.base.rdstate.badbit || Iostate.bad.badbit) = true
  exact Bool.or_true _

/-- When the stream is not good, the sentry sets `failbit` and `sb.emit()`
is not called. -/
theorem oSyncEmit_not_good (w : World charT) (s : OSyncStream charT A)
    (hg : s.base.rdstate.good = false) (h : s.base.setstate Iostate.fail = .ok b') :
    oSyncEmit w s = .ok ({ s with base := b' }, w) := by
  unfold oSyncEmit
  rw [sentry_not_good s.base hg, h]
  simp only [Except.map]

/-! ## The examples of [syncstream.osyncstream.overview]/2–3 and [syncstream.osyncstream.members]/2–6 -/

/-- `bout << "..."`: characters are written to the put area of `sb`
([ostream] formatted output, [streambuf.put.area]). -/
def putStr (cs : List charT) (s : OSyncStream charT A) : OSyncStream charT A :=
  { s with sb := { s.sb with put := s.sb.put ++ cs } }

/-- `bout << endl`: `os << endl` calls `os.flush()` ([ostream.manip]), which
calls `rdbuf()->pubsync()`, i.e. `sb.sync()`. -/
def putEndl (w : World charT) (s : OSyncStream charT A) :
    Except OSyncExc (OSyncStream charT A × World charT) :=
  match sync w s.sb with
  | .ok (_, sb', w') => .ok ({ s with sb := sb' }, w')
  | .error e => .error (OSyncExc.syncbuf e)

/-- `basic_ostream::flush()` sets `badbit` if `pubsync()` returns `-1`
([ostream.members]/…, [ostream.unformatted]); in the model a `pubsync()`
failure is a failure of `sb.emit()` and is reported like `emit()`. -/
theorem putEndl_success (w : World charT) (s : OSyncStream charT A) (h : s.sb.emitOnSync = false) :
    putEndl w s = .ok ({ s with sb := { s.sb with flushPending := true } }, w) := by
  unfold putEndl
  rw [sync_defers w s.sb h]

/-- A stream buffer named `cout` whose transfers always succeed and whose
`pubsync()` succeeds. -/
def exampleWorld : World Char := { bufs := fun _ => ⟨[], 0⟩, env := { accepted := 100 } }

/-- `osyncstream bout(cout)`: construction from an `ostream` whose `rdbuf()`
is the external buffer `cout`. -/
def boutInit (id : StreamBufId) : Except OSyncExc (OSyncStream Char Unit) :=
  oSyncConstructFromOstream { wrappedThrows := false, accepted := 100 } { rdbuf := .external id } ()

/- [syncstream.osyncstream.overview]/2: a named variable; characters are
  transferred and `cout` is flushed at the end of the block. -/
#guard
  match boutInit 1 with
  | .error _ => false
  | .ok s0 =>
    let s1 := putStr "Hello, ".toList s0
    let s2 := putStr "World!".toList s1
    match putEndl exampleWorld s2 with
    | .error _ => false
    | .ok (s3, w3) =>
      let s4 := putStr "and more!\n".toList s3
      match emit w3 s4.sb with
      | .error _ => false
      | .ok (r, _, w5) =>
        r == true ∧ (w5.find? 1).out == "Hello, World!and more!\n".toList ∧ (w5.find? 1).syncCalls == 1

/- [syncstream.osyncstream.overview]/3: a temporary; `cout` is not flushed. -/
#guard
  match boutInit 1 with
  | .error _ => false
  | .ok s0 =>
    let s1 := putStr "World!".toList (putStr "Hello, ".toList s0)
    match emit exampleWorld (putStr "\n".toList s1).sb with
    | .error _ => false
    | .ok (r, _, w5) => r == true ∧ (w5.find? 1).out == "Hello, World!\n".toList ∧ (w5.find? 1).syncCalls == 0

/-- Run `emit()` on the example world, ignoring a thrown exception (the
`try { bout.emit(); } catch (...) {}` of [syncstream.osyncstream.members]/4). -/
def runEmit (w : World Char) (s : OSyncStream Char Unit) : OSyncStream Char Unit × World Char :=
  match oSyncEmit w s with
  | .ok p => p
  | .error _ => (s, w)

def coutOut (w : World Char) : List Char := (w.find? 1).out
def coutFlushes (w : World Char) : Nat := (w.find? 1).syncCalls

/- [syncstream.osyncstream.members]/2: a flush on a `basic_osyncstream` does not
  flush immediately. -/
#guard
  match boutInit 1 with
  | .error _ => false
  | .ok s0 =>
    let s1 := putStr "Hello,\n".toList s0            -- no flush
    let (s2, w2) := runEmit exampleWorld s1            -- characters transferred; cout not flushed
    let s3 := putStr "World!".toList s2
    match putEndl w2 s3 with                           -- flush noted; cout not flushed
    | .error _ => false
    | .ok (s4, w4) =>
      let (s5, w5) := runEmit w4 s4                    -- characters transferred; cout flushed
      let s6 := putStr "Greetings.\n".toList s5      -- no flush
      match emit w5 s6.sb with                         -- end of the block: transferred; not flushed
      | .error _ => false
      | .ok (r, _, w7) =>
        r == true ∧ coutOut w2 == "Hello,\n".toList ∧ coutFlushes w2 == 0 ∧
          coutOut w4 == "Hello,\n".toList ∧ coutFlushes w4 == 0 ∧
          coutOut w5 == "Hello,\nWorld!".toList ∧ coutFlushes w5 == 1 ∧
          coutOut w7 == "Hello,\nWorld!Greetings.\n".toList ∧ coutFlushes w7 == 1

/-- A world in which every member function of the wrapped buffer throws. -/
def exampleWorldThrows : World Char :=
  { bufs := fun _ => ⟨[], 0⟩, env := { wrappedThrows := true, accepted := 100 } }

/- [syncstream.osyncstream.members]/4: an exception from the underlying stream
  propagates out of `emit()` and can be handled by the caller; the characters
  are not transferred. -/
#guard
  match boutInit 1 with
  | .error _ => false
  | .ok s0 =>
    let s1 := putStr "World!".toList (putStr "Hello, ".toList s0)
    match oSyncEmit exampleWorldThrows s1 with
    | .error e => e == OSyncExc.syncbuf SyncBufExc.wrapped ∧ (exampleWorldThrows.find? 1).out == []
    | .ok _ => false

/- [syncstream.osyncstream.members]/6: obtaining the wrapped stream buffer with
  `get_wrapped()` allows wrapping it again; the output is uninterleaved. -/
#guard
  match boutInit 1, boutInit 1 with
  | .ok bout1, .ok bout2 =>
    let b1 := putStr "Hello, ".toList bout1
    -- bout2 wraps the same buffer as bout1 (bout1.get_wrapped())
    match (b1.get_wrapped, b1.sb.get_wrapped) with
    | (some 1, some 1) =>
      let b2 := putStr "\n".toList (putStr "Planet!".toList (putStr "Goodbye, ".toList bout2))
      match emit exampleWorld b2.sb with         -- end of inner block
      | .error _ => false
      | .ok (_, _, w2) =>
        let b1' := putStr "\n".toList (putStr "World!".toList b1)
        match emit w2 b1'.sb with                -- end of outer block
        | .error _ => false
        | .ok (_, _, w3) => coutOut w3 == "Goodbye, Planet!\nHello, World!\n".toList
    | _ => false
  | _, _ => false

/-! ## [syncstream.syn]/1: synchronization of execution agents -/

/-- The header provides a mechanism to synchronize execution agents writing to
the same stream ([syncstream.syn]/1): the `emit()` calls of all
`basic_osyncstream` objects wrapping the same buffer are totally ordered
consistently with "happens before" whenever a serialization of the events
exists, and each transfer appears contiguously in the wrapped buffer's
output. -/
theorem syncstream_synchronizes {charT : Type} (hb : HappensBefore charT)
    (es : List (EmitEvent charT)) (S : Serialization hb es) (b : StreamBufId) :
    (∀ _e₁ ∈ es, ∀ _e₂ ∈ es, hb.rel _e₁ _e₂ → _e₁.buf = _e₂.buf → S.synchronizesWith _e₁ _e₂) ∧
    ∀ e ∈ es.filter fun e => e.buf == b, ∃ l₁ l₂,
      sortEvents S.pos (es.filter fun e => e.buf == b) = l₁ ++ e :: l₂ ∧
      outputOf S b = (l₁.flatMap (·.content)) ++ e.content ++ (l₂.flatMap (·.content)) :=
  ⟨fun e1 h1 e2 h2 hrel hbuf => S.synchronizesWith_of_happensBefore h1 h2 hrel hbuf,
    fun e he => outputOf_contiguous S b e he⟩

end CppStd.Iostreams.Part08
