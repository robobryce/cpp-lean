import CppStd.Core
import CppStd.Iostreams.Part08.Allocator

/-!
# [syncstream.syn], [syncstream.syncbuf.overview], [syncstream.syncbuf.cons]

`basic_syncbuf` is modelled by an abstract state (`SyncBufState`), a world of
wrapped stream buffers (`World`), and executable specifications of each
member. The members of [syncstream.syncbuf.assign], [syncstream.syncbuf.members],
[syncstream.syncbuf.virtuals] and [syncstream.syncbuf.special] are in
`SyncBufOps.lean`; the synchronization paragraph of [syncstream.syncbuf.members]
is in `Atomic.lean`.
-/

namespace CppStd.Iostreams.Part08

/-! ## Header `<syncstream>` synopsis -/

/- Signature of a member as written in a class synopsis. -/
structure MemberSig where
  /-- Name of the member. -/
  name : String
  /-- Return type, as spelled (`"ctor"`/`"dtor"` for special members). -/
  ret : String
  /-- Parameter types, as spelled. -/
  params : List String
  /-- `noexcept`. -/
  isNoexcept : Bool := false
  /-- `const`. -/
  isConst : Bool := false
  /-- Virtual (`virtual` or `override`). -/
  isVirtual : Bool := false
  /-- Protected (`true`) or public (`false`). -/
  isProtected : Bool := false
  deriving Repr, DecidableEq

/-- Members of the class template `basic_syncbuf` listed in the synopsis of
[syncstream.syncbuf.overview]/1. -/
inductive SyncBufMember where
  | defaultCtor | ctorBuf | ctorBufAlloc | moveCtor | dtor
  | moveAssign | swap
  | emit | getWrapped | getAllocator | setEmitOnSync
  | sync
  deriving Repr, DecidableEq, Inhabited

/-- The synopsis of `basic_syncbuf` ([syncstream.syncbuf.overview]/1), one
signature per member. -/
def syncBufSynopsis : SyncBufMember → MemberSig
  | .defaultCtor => { name := "basic_syncbuf", ret := "ctor", params := [] }
  | .ctorBuf => { name := "basic_syncbuf", ret := "ctor", params := ["streambuf_type* obuf"] }
  | .ctorBufAlloc => { name := "basic_syncbuf", ret := "ctor", params := ["streambuf_type*", "const Allocator&"] }
  | .moveCtor => { name := "basic_syncbuf", ret := "ctor", params := ["basic_syncbuf&&"] }
  | .dtor => { name := "~basic_syncbuf", ret := "dtor", params := [] }
  | .moveAssign => { name := "operator=", ret := "basic_syncbuf&", params := ["basic_syncbuf&& rhs"] }
  | .swap => { name := "swap", ret := "void", params := ["basic_syncbuf& other"] }
  | .emit => { name := "emit", ret := "bool", params := [] }
  | .getWrapped => { name := "get_wrapped", ret := "streambuf_type*", params := [], isNoexcept := true, isConst := true }
  | .getAllocator => { name := "get_allocator", ret := "allocator_type", params := [], isNoexcept := true, isConst := true }
  | .setEmitOnSync => { name := "set_emit_on_sync", ret := "void", params := ["bool b"], isNoexcept := true }
  | .sync => { name := "sync", ret := "int", params := [], isVirtual := true, isProtected := true }

/-- All members of the synopsis, in order of appearance. -/
def syncBufMembers : List SyncBufMember :=
  [.defaultCtor, .ctorBuf, .ctorBufAlloc, .moveCtor, .dtor, .moveAssign, .swap, .emit,
    .getWrapped, .getAllocator, .setEmitOnSync, .sync]

#guard (syncBufMembers.map fun m => (syncBufSynopsis m).name) ==
  ["basic_syncbuf", "basic_syncbuf", "basic_syncbuf", "basic_syncbuf", "~basic_syncbuf",
    "operator=", "swap", "emit", "get_wrapped", "get_allocator", "set_emit_on_sync", "sync"]

/- `basic_syncbuf()` is `basic_syncbuf(nullptr)`: the default constructor
delegates with a null wrapped buffer. -/
#guard (syncBufSynopsis SyncBufMember.defaultCtor).params == []

/- `basic_syncbuf(obuf)` is `basic_syncbuf(obuf, Allocator())`: it
  delegates with a default-constructed allocator. -/
#guard ((syncBufSynopsis SyncBufMember.ctorBuf).params.length == 1)
#guard ((syncBufSynopsis SyncBufMember.ctorBufAlloc).params.length == 2)

/- Exactly the three observers and `set_emit_on_sync` are `noexcept`, and
  all are `const` except `set_emit_on_sync`. -/
#guard (syncBufMembers.filter fun m => (syncBufSynopsis m).isNoexcept).map
    (syncBufSynopsis · |>.name) == ["get_wrapped", "get_allocator", "set_emit_on_sync"]
#guard (syncBufMembers.filter fun m => (syncBufSynopsis m).isConst).map
    (syncBufSynopsis · |>.name) == ["get_wrapped", "get_allocator"]
/- The only virtual member is the overriding `sync()`, and it is protected. -/
#guard (syncBufMembers.filter fun m => (syncBufSynopsis m).isVirtual) == [.sync]
#guard (syncBufSynopsis .sync).isProtected == true

/-- Entities declared in namespace `std` by the header `<syncstream>`
([syncstream.syn]). -/
inductive SyncstreamEntity where
  /-- `basic_syncbuf<charT, traits = char_traits<charT>, Allocator = allocator<charT>>`. -/
  | basicSyncbuf
  /-- `swap(basic_syncbuf&, basic_syncbuf&)`. -/
  | swap
  /-- `syncbuf = basic_syncbuf<char>`. -/
  | syncbuf
  /-- `wsyncbuf = basic_syncbuf<wchar_t>`. -/
  | wsyncbuf
  /-- `basic_osyncstream<charT, traits = char_traits<charT>, Allocator = allocator<charT>>`. -/
  | basicOsyncstream
  /-- `osyncstream = basic_osyncstream<char>`. -/
  | osyncstream
  /-- `wosyncstream = basic_osyncstream<wchar_t>`. -/
  | wosyncstream
  deriving Repr, DecidableEq, Inhabited

/-- The header includes `<ostream>`. -/
def syncstreamIncludes : List String := ["<ostream>"]

/-- The character type of the two specialization aliases: `syncbuf`/`osyncstream`
  use `char`, `wsyncbuf`/`wosyncstream` use `wchar_t`. -/
def syncstreamEntityCharType : SyncstreamEntity → Option Fundamental
  | .basicSyncbuf | .basicOsyncstream | .swap => none
  | .syncbuf | .osyncstream => some .char
  | .wsyncbuf | .wosyncstream => some .wcharT

#guard syncstreamEntityCharType .syncbuf == some .char
#guard syncstreamEntityCharType .wosyncstream == some .wcharT
#guard syncstreamEntityCharType .basicOsyncstream == none

/-! ## [syncstream.syncbuf.overview]/2: the abstract state -/

/-- Identity of a stream buffer object. Used to speak of "the same wrapped
stream buffer object" ([syncstream.syncbuf.overview]/2). -/
abbrev StreamBufId := Nat

/-- The part of the state of a wrapped `basic_streambuf<charT, traits>` object
that the specification of `basic_syncbuf` refers to: its output stream and
the calls made to its `pubsync()` ([streambuf]). -/
structure WrappedBuf (charT : Type) where
  /-- Characters transferred to it so far, in order. -/
  out : List charT
  /-- Number of calls to its `pubsync()` so far. -/
  syncCalls : Nat := 0
  deriving Repr

/-- Nondeterministic choices that the draft leaves to the implementation and to
the wrapped stream buffer ([streambuf], [res.on.exception.handling]). -/
structure EmitEnv where
  /-- Whether constructing the mutex associated with `*wrapped` throws. -/
  mutexThrows : Bool := false
  /-- Whether allocating an internal buffer throws. -/
  allocThrows : Bool := false
  /-- Number of leading characters of the associated output that the wrapped
  buffer accepts. -/
  accepted : Nat := 0
  /-- Whether the wrapped buffer's `pubsync()` returns success. -/
  pubsyncOk : Bool := true
  /-- Whether a member function of the wrapped buffer throws during `emit()`. -/
  wrappedThrows : Bool := false
  deriving Repr, DecidableEq

/-- The world of wrapped stream buffers: the state of every stream buffer
object, by identity. -/
structure World (charT : Type) where
  /-- Wrapped stream buffers. -/
  bufs : StreamBufId → WrappedBuf charT
  /-- Environment choices. -/
  env : EmitEnv := {}

namespace World

/-- The state of buffer `i`. -/
def find? (w : World charT) (i : StreamBufId) : WrappedBuf charT := w.bufs i

/-- Replace the state of buffer `i`. -/
def update (w : World charT) (i : StreamBufId) (b : WrappedBuf charT) : World charT :=
  { w with bufs := fun j => if j = i then b else w.bufs j }

@[simp] theorem find_update_self (w : World charT) (i : StreamBufId) (b : WrappedBuf charT) :
    (w.update i b).find? i = b := by
  simp [find?, update]

theorem find_update_other (w : World charT) (i k : StreamBufId) (b : WrappedBuf charT) (h : i ≠ k) :
    (w.update k b).find? i = w.find? i := by
  simp [find?, update, h]

/-- Append `cs` to the output of buffer `i` and record `n` calls to its
`pubsync()`. -/
def appendTo (w : World charT) (i : StreamBufId) (cs : List charT) (n : Nat) : World charT :=
  w.update i ⟨(w.find? i).out ++ cs, (w.find? i).syncCalls + n⟩

theorem find_appendTo (w : World charT) (i : StreamBufId) (cs : List charT) (n : Nat) :
    (w.appendTo i cs n).find? i = ⟨(w.find? i).out ++ cs, (w.find? i).syncCalls + n⟩ :=
  w.find_update_self i _

theorem find_appendTo_other (w : World charT) (i k : StreamBufId) (cs : List charT) (n : Nat)
    (h : i ≠ k) : (w.appendTo k cs n).find? i = w.find? i :=
  w.find_update_other i k _ h

end World

/-- Exceptions that the members of `basic_syncbuf` can throw. -/
inductive SyncBufExc where
  /-- Thrown by the construction of a mutex ([syncstream.syncbuf.cons]/3). -/
  | mutex
  /-- Thrown by memory allocation ([syncstream.syncbuf.cons]/3,
  [res.on.exception.handling]). -/
  | alloc
  /-- Thrown by a member function of the wrapped stream buffer while
  `emit()` transfers the output ([syncstream.syncbuf.members]/5 remarks). -/
  | wrapped
  deriving Repr, DecidableEq, Inhabited

/-- Abstract state of a `basic_syncbuf<charT, traits, Allocator>` object
([syncstream.syncbuf.overview]/1–2). -/
structure SyncBufState (charT A : Type) where
  /-- `*wrapped`; `none` stands for `nullptr`. -/
  wrapped : Option StreamBufId
  /-- `emit-on-sync`, initialized to `false` by the `{}` initializer. -/
  emitOnSync : Bool := false
  /-- Characters in the internal buffers allocated with the allocator, in
  order ([syncstream.syncbuf.overview]/2). -/
  internal : List charT := []
  /-- Characters in the put area `[pbase(), pptr())` of the `basic_streambuf`
  base subobject ([streambuf.put.area]). -/
  put : List charT := []
  /-- Whether `sync()` has been called since the most recent call to
  `emit()`; `sync()` "records that the wrapped stream buffer is to be
  flushed" ([syncstream.syncbuf.virtuals]/1). -/
  flushPending : Bool := false
  /-- The allocator ([syncstream.syncbuf.cons]/4). -/
  alloc : A
  deriving Repr

/-- The *associated output*: the character data written to the buffer and not
yet transferred ([syncstream.syncbuf.overview]/2): the internal buffers
followed by the put area. -/
def SyncBufState.associatedOutput (s : SyncBufState charT A) : List charT :=
  s.internal ++ s.put

/-- [syncstream.syncbuf.overview]/2: `emit()` and the destructor transfer the
associated output to `*wrapped`. -/
def SyncBufState.wraps (s : SyncBufState charT A) (i : StreamBufId) : Prop := s.wrapped = some i

/-! ## [syncstream.syncbuf.members]/6,7,8: observers -/

/-- `get_wrapped()` ([syncstream.syncbuf.members]/6): returns `wrapped`. -/
def SyncBufState.get_wrapped (s : SyncBufState charT A) : Option StreamBufId := s.wrapped

/-- `get_allocator()` ([syncstream.syncbuf.members]/7): returns a copy of the
allocator set in the constructor or assignment operator. -/
def SyncBufState.get_allocator (s : SyncBufState charT A) : A := s.alloc

/-- `set_emit_on_sync(b)` ([syncstream.syncbuf.members]/8): sets
`emit-on-sync = b`. -/
def SyncBufState.set_emit_on_sync (b : Bool) (s : SyncBufState charT A) : SyncBufState charT A :=
  { s with emitOnSync := b }

@[simp] theorem set_emit_on_sync_get (b : Bool) (s : SyncBufState charT A) :
    (s.set_emit_on_sync b).emitOnSync = b := rfl

/-- `set_emit_on_sync` changes nothing but `emit-on-sync`. -/
theorem set_emit_on_sync_other (b : Bool) (s : SyncBufState charT A) :
    (s.set_emit_on_sync b).associatedOutput = s.associatedOutput ∧
    (s.set_emit_on_sync b).wrapped = s.wrapped ∧
    (s.set_emit_on_sync b).flushPending = s.flushPending ∧
    (s.set_emit_on_sync b).alloc = s.alloc := ⟨rfl, rfl, rfl, rfl⟩

/-! ## [syncstream.syncbuf.members]/1–5: `emit()` -/

/-- `emit()` ([syncstream.syncbuf.members]/1–5). Transfers the leading
`accepted` characters of the associated output to `*wrapped` (the wrapped
buffer may accept fewer than all of them, [syncstream.syncbuf.members]/4),
calls `wrapped->pubsync()` iff `sync()` was called since the most recent
`emit()`, and returns `true` iff `wrapped != nullptr`, all characters were
transferred and the `pubsync()` (if any) succeeded. Throws `wrapped` if a
member function of the wrapped buffer throws. -/
def emit (w : World charT) (s : SyncBufState charT A) :
    Except SyncBufExc (Bool × SyncBufState charT A × World charT) :=
  match s.wrapped with
  | none => .ok (false, s, w)
  | some i =>
    if w.env.wrappedThrows then .error SyncBufExc.wrapped
    else
      let out := s.associatedOutput
      let n := min w.env.accepted out.length
      let w' := w.appendTo i (out.take n) (if s.flushPending then 1 else 0)
      let syncOk := !s.flushPending || w.env.pubsyncOk
      .ok (n == out.length && syncOk,
          { s with internal := out.drop n, put := [], flushPending := false }, w')

theorem min_eq_right_iff (a b : Nat) : min a b = b ↔ b ≤ a := by
  constructor
  · intro e
    by_cases h : a ≤ b
    · rw [Nat.min_def, if_pos h] at e
      subst e
      exact h
    · exact Nat.le_of_not_le h
  · exact Nat.min_eq_right

/-- The state of a `basic_syncbuf` after the first `n` characters of its
associated output have been transferred: the remainder is kept in the
internal buffers, the put area is empty and no flush is pending. -/
def SyncBufState.afterEmit (s : SyncBufState charT A) (n : Nat) : SyncBufState charT A :=
  { s with internal := s.associatedOutput.drop n, put := [], flushPending := false }

/-- Unfolding of `emit()` when `wrapped` is not null and nothing is thrown. -/
theorem emit_some (w : World charT) (s : SyncBufState charT A) (i : StreamBufId)
    (h : s.wrapped = some i) (hnot : w.env.wrappedThrows = false) :
    emit w s = .ok (min w.env.accepted s.associatedOutput.length == s.associatedOutput.length &&
        (!s.flushPending || w.env.pubsyncOk),
      s.afterEmit (min w.env.accepted s.associatedOutput.length),
      w.appendTo i (s.associatedOutput.take (min w.env.accepted s.associatedOutput.length))
        (if s.flushPending then 1 else 0)) := by
  unfold emit
  simp only [h, hnot, SyncBufState.afterEmit]
  rfl

/-- With `wrapped == nullptr`, `emit()` returns `false` and changes nothing. -/
theorem emit_nullptr (w : World charT) (s : SyncBufState charT A) (h : s.wrapped = none) :
    emit w s = .ok (false, s, w) := by
  unfold emit; simp [h]

theorem emit_some_throws (w : World charT) (s : SyncBufState charT A) (i : StreamBufId)
    (h : s.wrapped = some i) (ht : w.env.wrappedThrows = true) :
    emit w s = .error SyncBufExc.wrapped := by
  unfold emit
  simp only [h, ht]
  rfl

/-- [syncstream.syncbuf.members]/3 (ensures): on success the associated output
is empty. -/
theorem emit_success_output_empty (w : World charT) (s : SyncBufState charT A)
    (h : emit w s = .ok (true, s', w')) : s'.associatedOutput = [] := by
  cases hw : s.wrapped with
  | none => rw [emit_nullptr w s hw] at h; simp at h
  | some i =>
    cases ht : w.env.wrappedThrows with
    | true => rw [emit_some_throws w s i hw ht] at h; simp at h
    | false =>
      rw [emit_some w s i hw ht] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, hs, _⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨hn, _⟩ := hr
      have hn' : min w.env.accepted s.associatedOutput.length = s.associatedOutput.length := by
        simpa using hn
      have hlen := (min_eq_right_iff _ _).mp hn'
      simp only [SyncBufState.associatedOutput] at hlen
      rw [← hs]
      simp only [SyncBufState.afterEmit, SyncBufState.associatedOutput, List.append_nil, Nat.min_eq_right hlen]
      exact List.drop_eq_nil_of_le (Nat.le_refl _)

/-- [syncstream.syncbuf.members]/1: the transferred characters are appended to
the wrapped buffer's output as one contiguous sequence. -/
theorem emit_contiguous (w : World charT) (s : SyncBufState charT A) (i : StreamBufId)
    (h : s.wrapped = some i) (b : WrappedBuf charT) (hb : w.find? i = b)
    (he : emit w s = .ok (r, s', w')) (b' : WrappedBuf charT) (hb' : w'.find? i = b') :
    b'.out = b.out ++ (s.associatedOutput.take (min w.env.accepted s.associatedOutput.length)) ∧
    b'.syncCalls = b.syncCalls + (if s.flushPending then 1 else 0) := by
  cases ht : w.env.wrappedThrows with
  | true => rw [emit_some_throws w s i h ht] at he; simp at he
  | false =>
    rw [emit_some w s i h ht] at he
    simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨_, _, hw⟩ := he
    rw [← hw] at hb'
    have h2 := w.find_appendTo i (s.associatedOutput.take (min w.env.accepted s.associatedOutput.length))
      (if s.flushPending then 1 else 0)
    rw [hb'] at h2
    simp only [hb] at h2
    cases h2
    exact ⟨rfl, rfl⟩

/-- [syncstream.syncbuf.members]/4: `emit()` returns `true` exactly when
`wrapped != nullptr`, every character was transferred and the `pubsync()`
(if any) succeeded. -/
theorem emit_returns_true_iff (w : World charT) (s : SyncBufState charT A)
    (h : emit w s = .ok (r, s', w')) :
    r = true ↔ (∃ i, s.wrapped = some i) ∧ s.associatedOutput.length ≤ w.env.accepted ∧
      (!s.flushPending ∨ w.env.pubsyncOk) := by
  cases hw : s.wrapped with
  | none =>
    rw [emit_nullptr w s hw] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  | some i =>
    cases ht : w.env.wrappedThrows with
    | true => rw [emit_some_throws w s i hw ht] at h; simp at h
    | false =>
      rw [emit_some w s i hw ht] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, _, _⟩ := h
      rw [← hr]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
      constructor
      · rintro ⟨hn, hsync⟩
        exact ⟨⟨i, rfl⟩, (min_eq_right_iff _ _).mp (by simpa using hn), hsync⟩
      · rintro ⟨⟨j, hj⟩, hlen, hsync⟩
        cases hj
        exact ⟨by simpa using (min_eq_right_iff _ _).mpr hlen, hsync⟩

/-- [syncstream.syncbuf.members]/1: `wrapped->pubsync()` is called iff
`sync()` was called since the most recent `emit()`. -/
theorem emit_pubsync_iff (w : World charT) (s : SyncBufState charT A) (i : StreamBufId)
    (h : s.wrapped = some i) (b : WrappedBuf charT) (hb : w.find? i = b)
    (he : emit w s = .ok (r, s', w')) (b' : WrappedBuf charT) (hb' : w'.find? i = b') :
    b'.syncCalls = b.syncCalls + 1 ↔ s.flushPending = true := by
  have h2 := (emit_contiguous w s i h b hb he b' hb').2
  split at h2
  · simp_all
  · simp_all

/-- `emit()` never throws except (possibly) from a member function of the
wrapped buffer ([syncstream.syncbuf.members]/5 remarks). -/
theorem emit_throws_only_wrapped (w : World charT) (s : SyncBufState charT A)
    (h : emit w s = .error e) : e = SyncBufExc.wrapped := by
  unfold emit at h
  split at h
  · simp at h
  · split at h
    · simp only [Except.error.injEq] at h
      exact h.symm
    · simp at h

/-! ## [syncstream.syncbuf.cons]: construction -/

/-- `basic_syncbuf(streambuf_type* obuf, const Allocator& allocator)`
([syncstream.syncbuf.cons]/1–4): sets `wrapped` to `obuf` and the allocator to
`allocator`, with empty internal buffers. Throws only if the construction of
the mutex or memory allocation throws. -/
def construct (env : EmitEnv) (obuf : Option StreamBufId) (a : A) :
    Except SyncBufExc (SyncBufState charT A) :=
  if env.mutexThrows then .error SyncBufExc.mutex
  else if env.allocThrows then .error SyncBufExc.alloc
  else .ok ⟨obuf, false, [], [], false, a⟩

/-- [syncstream.syncbuf.cons]/1,2 (effects, ensures). -/
theorem construct_eq (charT : Type) (env : EmitEnv) (obuf : Option StreamBufId) (a : A)
    (s : SyncBufState charT A) (h : construct env obuf a = .ok s) :
    s.wrapped = obuf ∧ s.alloc = a ∧ s.associatedOutput = [] ∧ s.flushPending = false := by
  unfold construct at h
  by_cases hm : env.mutexThrows = true
  · simp [hm] at h
  · by_cases ha : env.allocThrows = true
    · simp [hm, ha] at h
    · simp only [hm, ha, Bool.false_eq_true, if_false] at h
      simp only [Except.ok.injEq] at h
      subst h
      simp [SyncBufState.associatedOutput]

/-- [syncstream.syncbuf.cons]/3 (throws): only mutex construction or
allocation can throw. -/
theorem construct_throws (charT A : Type) (env : EmitEnv) (obuf : Option StreamBufId) (a : A)
    (h : construct (charT := charT) env obuf a = .error e) :
    e = SyncBufExc.mutex ∨ e = SyncBufExc.alloc := by
  unfold construct at h
  split at h
  · simp only [Except.error.injEq] at h; exact Or.inl h.symm
  · split at h
    · simp only [Except.error.injEq] at h; exact Or.inr h.symm
    · simp at h

/-- `basic_syncbuf()` is `basic_syncbuf(nullptr)` ([syncstream.syncbuf.overview]/1). -/
def defaultConstruct (charT : Type) (env : EmitEnv) [Inhabited A] :
    Except SyncBufExc (SyncBufState charT A) :=
  construct env none default

/-- `basic_syncbuf(streambuf_type* obuf)` is `basic_syncbuf(obuf, Allocator())`. -/
def constructDefaultAlloc (charT : Type) (env : EmitEnv) [Inhabited A] (obuf : Option StreamBufId) :
    Except SyncBufExc (SyncBufState charT A) :=
  construct env obuf default

/-- Both delegating constructors have the postcondition of the constructor
they delegate to ([syncstream.syncbuf.cons]/2). -/
theorem defaultConstruct_wrapped (charT : Type) (env : EmitEnv) [Inhabited A]
    (s : SyncBufState charT A) (h : defaultConstruct charT env = .ok s) : s.get_wrapped = none := by
  unfold defaultConstruct at h
  have h2 := construct_eq charT env none default s h
  exact h2.1

theorem constructDefaultAlloc_wrapped (charT : Type) (env : EmitEnv) [Inhabited A]
    (obuf : Option StreamBufId) (s : SyncBufState charT A)
    (h : constructDefaultAlloc charT env obuf = .ok s) :
    s.get_wrapped = obuf ∧ s.get_allocator = default := by
  unfold constructDefaultAlloc at h
  have h2 := construct_eq charT env obuf default s h
  exact ⟨h2.1, h2.2.1⟩

/-- `basic_syncbuf(basic_syncbuf&& other)` ([syncstream.syncbuf.cons]/5–6).
Moves the wrapped buffer and the associated output from `other`, leaving
`other` with no wrapped buffer and an empty put area. -/
def moveConstruct (other : SyncBufState charT A) :
    SyncBufState charT A × SyncBufState charT A :=
  (⟨other.wrapped, other.emitOnSync, other.internal, other.put, other.flushPending, other.alloc⟩,
   ⟨none, other.emitOnSync, [], [], false, other.alloc⟩)

/-- [syncstream.syncbuf.cons]/5 (ensures): `this->get_wrapped()` equals the
value `other.get_wrapped()` had before. -/
theorem moveConstruct_wrapped (other : SyncBufState charT A) :
    (moveConstruct other).1.get_wrapped = other.get_wrapped ∧
    (moveConstruct other).2.get_wrapped = none := ⟨rfl, rfl⟩

/-- [syncstream.syncbuf.cons]/5 (ensures): output stored in `other` before is
stored in `*this` afterwards. -/
theorem moveConstruct_output (other : SyncBufState charT A) :
    (moveConstruct other).1.associatedOutput = other.associatedOutput := by
  simp [moveConstruct, SyncBufState.associatedOutput]

/-- [syncstream.syncbuf.cons]/5 (ensures): `other.pbase() == other.pptr()`
(the put area of `other` is empty). -/
theorem moveConstruct_other_put_empty (other : SyncBufState charT A) :
    (moveConstruct other).2.put = [] := rfl

/-- [syncstream.syncbuf.cons]/6 (remarks): `other` is disassociated from its
wrapped stream buffer, so its destruction produces no output: `emit()` on
the moved-from object returns `false` without touching any buffer. -/
theorem moveConstruct_other_no_output (w : World charT) (other : SyncBufState charT A) :
    emit w (moveConstruct other).2 = .ok (false, (moveConstruct other).2, w) :=
  emit_nullptr w _ rfl

end CppStd.Iostreams.Part08
