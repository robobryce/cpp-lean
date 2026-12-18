import CppStd.Iostreams.Part07.Basic

/-!
# [spanbuf]: class template `basic_spanbuf` — general, constructors,
assignment, swap, member functions. The overridden virtual functions are in
`CppStd.Iostreams.Part07.SpanbufVirtuals`.
-/

namespace CppStd.Iostreams.Part07

/-! ## [spanbuf.general] General -/

/-- Availability of the special members in a class synopsis
([class.copy.ctor], [class.copy.assign]): a `= delete` entry makes the
corresponding operation ill-formed. -/
structure SpecialMembers where
  copyCtor : Bool
  copyAssign : Bool
  moveCtor : Bool
  moveAssign : Bool
  deriving DecidableEq, Repr

namespace SpecialMembers

/-- The translation-time status of a copy construction `X x = y;` for a class
with these special members. -/
def copyCtorStatus (m : SpecialMembers) : CppStd.Conformance :=
  if m.copyCtor then .wellFormed else .illFormed

/-- The translation-time status of a copy assignment `x = y;`. -/
def copyAssignStatus (m : SpecialMembers) : CppStd.Conformance :=
  if m.copyAssign then .wellFormed else .illFormed

/-- The translation-time status of a move construction `X x = std::move(y);`. -/
def moveCtorStatus (m : SpecialMembers) : CppStd.Conformance :=
  if m.moveCtor then .wellFormed else .illFormed

/-- The translation-time status of a move assignment. -/
def moveAssignStatus (m : SpecialMembers) : CppStd.Conformance :=
  if m.moveAssign then .wellFormed else .illFormed

end SpecialMembers

/-- The three pointers of one controlled sequence ([streambuf]): for the
input sequence `eback()`, `gptr()`, `egptr()`; for the output sequence
`pbase()`, `pptr()`, `epptr()`. -/
structure Area where
  /-- `eback()` / `pbase()`. -/
  begin : Ptr := none
  /-- `gptr()` / `pptr()`. -/
  next : Ptr := none
  /-- `egptr()` / `epptr()`. -/
  finish : Ptr := none
  deriving DecidableEq, Repr, Inhabited

namespace Area

/-- The null sequence (`basic_streambuf()` leaves all pointers null,
[streambuf.cons]). -/
def null : Area := {}

/-- `true` if the sequence has a buffer (`pbase() != nullptr`). -/
def hasBuffer (a : Area) : Bool := a.begin.isSome

/-- `gptr() - eback()` / `pptr() - pbase()`. -/
def offset (a : Area) : Nat := Ptr.diff a.next a.begin

/-- The sequence over the span `s` with the next pointer `nextOff` elements
past the beginning. -/
def ofSpan (s : Span) (nextOff : Nat) : Area :=
  ⟨s.data, s.data.add nextOff, s.data.add s.size⟩

theorem ofSpan_begin (s : Span) (n : Nat) : (Area.ofSpan s n).begin = s.data := rfl
theorem ofSpan_finish (s : Span) (n : Nat) : (Area.ofSpan s n).finish = s.data.add s.size := rfl

/-- Assigns `xbeg + newoff` to the next pointer ([spanbuf.virtuals]/5). -/
def setNext (a : Area) (p : Ptr) : Area := { a with next := p }

@[simp] theorem setNext_begin (a : Area) (p : Ptr) : (a.setNext p).begin = a.begin := rfl
@[simp] theorem setNext_finish (a : Area) (p : Ptr) : (a.setNext p).finish = a.finish := rfl
@[simp] theorem offset_null : Area.offset Area.null = 0 := rfl
@[simp] theorem hasBuffer_null : Area.hasBuffer Area.null = false := rfl

/-- A sequence is well-formed if a non-null next pointer implies a non-null
begin pointer; the sequences produced by `span(s)` are. -/
def wf (a : Area) : Prop := a.next.isSome = true → a.begin.isSome = true

@[simp] theorem wf_null : Area.null.wf := by simp [wf, Area.null]

theorem wf_ofSpan (s : Span) (n : Nat) : (Area.ofSpan s n).wf := by
  cases s with
  | mk data size => cases data <;> simp [Area.ofSpan, wf]

end Area

/-- The state of `basic_streambuf<charT, traits>` ([streambuf.general]) that
[spanbuf] and [filebuf] observe: the two controlled sequences and the locale
(`getloc()`). -/
structure StreamBufState where
  /-- Input sequence. -/
  get : Area := Area.null
  /-- Output sequence. -/
  put : Area := Area.null
  /-- `getloc()`. -/
  loc : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- `basic_streambuf()` ([streambuf.cons]): null pointers; the locale is the
current locale, modelled as locale `0`. -/
def StreamBufState.init : StreamBufState := {}

namespace StreamBufState

/-- `basic_streambuf::swap(rhs)` ([streambuf.members]): exchanges all member
objects. -/
def swap (a b : StreamBufState) : StreamBufState × StreamBufState := (b, a)

@[simp] theorem swap_swap (a b : StreamBufState) : ((a.swap b).1.swap (a.swap b).2) = (a, b) := by
  simp [swap]

end StreamBufState

/-- The maintained data of `basic_spanbuf<charT, traits>` ([spanbuf.general]/3):
the `basic_streambuf` state, the exposition-only `mode` and the
exposition-only `buf`. The character type plays no role in the pointer
arithmetic, so the state is the same for every `charT`. -/
structure SpanBuf extends StreamBufState where
  /-- `mode`: has `in` set if the input sequence can be read and `out` set
  if the output sequence can be written. -/
  mode : OpenMode := OpenMode.inOut
  /-- `buf`: the view to the underlying character sequence. -/
  buf : Span := Span.empty
  deriving DecidableEq, Repr, Inhabited

/-! ### Synopsis ([spanbuf.general]/1) -/

/-- The special members of `basic_spanbuf` ([spanbuf.general]/1): copy
operations are `= delete`, move operations are declared. -/
def spanbufMembers : SpecialMembers := ⟨false, false, true, true⟩

#guard spanbufMembers.copyCtorStatus = CppStd.Conformance.illFormed
#guard spanbufMembers.copyAssignStatus = CppStd.Conformance.illFormed
#guard spanbufMembers.moveCtorStatus = CppStd.Conformance.wellFormed
#guard spanbufMembers.moveAssignStatus = CppStd.Conformance.wellFormed

/-- The public and protected members of `basic_spanbuf` ([spanbuf.general]/1)
with the subclause specifying each; the functions of this unit give each
member's specification. -/
inductive SpanBufMember where
  /-- `span() const noexcept` ([spanbuf.members]/1). -/
  | span
  /-- `void span(std::span<charT>) noexcept` ([spanbuf.members]/2). -/
  | spanSet
  /-- `void swap(basic_spanbuf&)` ([spanbuf.assign]/2). -/
  | swap
  /-- `setbuf(charT*, streamsize) override` ([spanbuf.virtuals]/8). -/
  | setbuf
  /-- `seekoff(off_type, seekdir, openmode) override` ([spanbuf.virtuals]/2). -/
  | seekoff
  /-- `seekpos(pos_type, openmode) override` ([spanbuf.virtuals]/7). -/
  | seekpos
  deriving DecidableEq, Repr

namespace SpanBuf

/-- An object with `mode` `which`, an empty `buf` and the `basic_streambuf()`
base state, before `span(s)` initializes the sequence pointers. -/
def raw (which : OpenMode) : SpanBuf :=
  { toStreamBufState := StreamBufState.init, mode := which, buf := Span.empty }

/-! ## [spanbuf.members] Member functions -/

/-- `void span(std::span<charT> s) noexcept` ([spanbuf.members]/2–3): `buf =
s` and initializes the input and output sequences according to `mode`. A
sequence whose flag is not in `mode` is left empty (null pointers). -/
def setSpan (st : SpanBuf) (s : Span) : SpanBuf :=
  { st with
    buf := s
    put := if st.mode.out then Area.ofSpan s (if st.mode.ate then s.size else 0) else Area.null
    get := if st.mode.«in» then Area.ofSpan s 0 else Area.null }

/-- The postcondition of `span(s)` ([spanbuf.members]/3): if `out` is set in
`mode`, `pbase() == s.data() && epptr() == pbase() + s.size()`, and `pptr()`
is at the end if `ate` is set, at the beginning otherwise; if `in` is set in
`mode`, `eback() == s.data() && gptr() == eback() && egptr() == eback() +
s.size()`. -/
def SpanSetEnsures (st : SpanBuf) (s : Span) : Prop :=
  st.buf = s ∧
  (st.mode.out = true →
    st.put.begin = s.data ∧ st.put.finish = st.put.begin.add s.size ∧
      (st.mode.ate = true → st.put.next = st.put.begin.add s.size) ∧
      (st.mode.ate = false → st.put.next = st.put.begin)) ∧
  (st.mode.«in» = true →
    st.get.begin = s.data ∧ st.get.next = st.get.begin ∧ st.get.finish = st.get.begin.add s.size)

theorem setSpan_out (st : SpanBuf) (s : Span) (h : st.mode.out = true) :
    (st.setSpan s).put = Area.ofSpan s (if st.mode.ate then s.size else 0) := by
  simp [setSpan, h]

theorem setSpan_in (st : SpanBuf) (s : Span) (h : st.mode.«in» = true) :
    (st.setSpan s).get = Area.ofSpan s 0 := by
  simp [setSpan, h]

@[simp] theorem setSpan_buf (st : SpanBuf) (s : Span) : (st.setSpan s).buf = s := rfl
@[simp] theorem setSpan_mode (st : SpanBuf) (s : Span) : (st.setSpan s).mode = st.mode := rfl

theorem setSpan_ensures (st : SpanBuf) (s : Span) : (st.setSpan s).SpanSetEnsures s := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hout
    have hm : (st.setSpan s).mode = st.mode := rfl
    rw [hm] at hout ⊢
    rw [setSpan_out st s hout]
    refine ⟨rfl, rfl, fun hate => ?_, fun hate => ?_⟩ <;> simp [Area.ofSpan, hate]
  · intro hin
    have hm : (st.setSpan s).mode = st.mode := rfl
    rw [hm] at hin
    rw [setSpan_in st s hin]
    simp [Area.ofSpan]

/-- `std::span<charT> span() const noexcept` ([spanbuf.members]/1): if
`ios_base::out` is set in `mode`, `std::span<charT>(pbase(), pptr())`,
otherwise `buf`. -/
def span (st : SpanBuf) : Span :=
  if st.mode.out then Span.ofRange st.put.begin st.put.next else st.buf

/- Example ([spanbuf.members]/1 note): the underlying sequence never grows
and is not owned; right after construction nothing has been written. -/
#guard ((SpanBuf.raw OpenMode.outMode).setSpan (Span.ofPtr (some 100) 8)).span.size = 0

/-! ## [spanbuf.cons] Constructors -/

/-- The default constructor: `basic_spanbuf() : basic_spanbuf(ios_base::in |
ios_base::out) {}`, i.e. the `which` constructor with an empty span
([spanbuf.general]/1, [spanbuf.cons]). -/
def default : SpanBuf := (raw OpenMode.inOut).setSpan Span.empty

/-- `explicit basic_spanbuf(ios_base::openmode which)`:
`basic_spanbuf(std::span<charT>(), which)`. -/
def constructEmpty (which : OpenMode) : SpanBuf := (raw which).setSpan Span.empty

/-- [spanbuf.cons]/1: the default constructor is the `which` constructor
with `in | out`. -/
theorem constructEmpty_inOut : constructEmpty OpenMode.inOut = SpanBuf.default := rfl

/-- `explicit basic_spanbuf(std::span<charT> s, ios_base::openmode which =
ios_base::in | ios_base::out)` ([spanbuf.cons]/1): initializes the base class
with `basic_streambuf()` and `mode` with `which`; initializes the internal
pointers as if calling `span(s)`. -/
def construct (s : Span) (which : OpenMode) : SpanBuf := (raw which).setSpan s

@[simp] theorem construct_mode (s : Span) (which : OpenMode) : (construct s which).mode = which := rfl
@[simp] theorem construct_buf (s : Span) (which : OpenMode) : (construct s which).buf = s := rfl
@[simp] theorem construct_loc (s : Span) (which : OpenMode) : (construct s which).loc = 0 := rfl

/-- [spanbuf.cons]/1: the postcondition of `span(s)` holds after
construction. -/
theorem construct_ensures (s : Span) (which : OpenMode) : (construct s which).SpanSetEnsures s :=
  setSpan_ensures _ _

/-- `std::span<charT>(pbase(), pptr())` for a sequence laid out over a span
with `n` elements written. -/
theorem Span.ofRange_ofSpan (s : Span) (n : Nat) (h : s.data.isSome = true) :
    Span.ofRange (Area.ofSpan s n).begin (Area.ofSpan s n).next = ⟨s.data, n⟩ := by
  cases s with
  | mk data size => cases data <;> simp_all [Span.ofRange, Area.ofSpan, Ptr.add_some, Ptr.add_diff]

/-- Nothing written: `std::span<charT>(pbase(), pptr())` is empty. -/
theorem Span.ofRange_ofSpan_zero (s : Span) :
    Span.ofRange (Area.ofSpan s 0).begin (Area.ofSpan s 0).next = ⟨s.data, 0⟩ := by
  simp [Span.ofRange, Area.ofSpan]

/-- The getter returns exactly the written part of the buffer. -/
theorem span_of_setSpan_out (st : SpanBuf) (s : Span) (hout : st.mode.out = true)
    (hate : st.mode.ate = false) : (st.setSpan s).span = ⟨s.data, 0⟩ := by
  simp only [span, setSpan_mode, hout, setSpan_out _ _ hout, hate]
  simp [Span.ofRange_ofSpan_zero]

/-- With `ate` set, `span()` returns the whole buffer. -/
theorem span_of_setSpan_out_ate (st : SpanBuf) (s : Span) (hout : st.mode.out = true)
    (hate : st.mode.ate = true) (hdata : s.data.isSome = true) : (st.setSpan s).span = s := by
  simp only [span, setSpan_mode, hout, setSpan_out _ _ hout, hate]
  simp only [Span.ofRange_ofSpan _ _ hdata]
  cases s <;> simp

/-- Without `out` in `mode`, `span()` returns `buf`. -/
theorem span_of_setSpan_noout (st : SpanBuf) (s : Span) (hout : ¬st.mode.out = true) :
    (st.setSpan s).span = s := by
  simp only [span, setSpan_mode, hout, setSpan_buf]
  simp

/-- After construction, the getter returns the written part of the buffer. -/
theorem span_of_construct_out (s : Span) (which : OpenMode) (hout : which.out = true)
    (hate : which.ate = false) : (construct s which).span = ⟨s.data, 0⟩ :=
  span_of_setSpan_out _ _ hout hate

theorem span_of_construct_out_ate (s : Span) (which : OpenMode) (hout : which.out = true)
    (hate : which.ate = true) (hdata : s.data.isSome = true) : (construct s which).span = s :=
  span_of_setSpan_out_ate _ _ hout hate hdata

theorem span_of_construct_noout (s : Span) (which : OpenMode) (hout : ¬which.out = true) :
    (construct s which).span = s :=
  span_of_setSpan_noout _ _ hout

/-! ## [spanbuf.cons]/2–3: the move constructor -/

/-- The postcondition ([spanbuf.cons]/3) of the move constructor: `*this`
has the span, the six sequence pointers and the locale that `rhs` had just
prior to the construction. -/
def MoveCtorEnsures (rhs_p this : SpanBuf) : Prop :=
  this.span.data = rhs_p.span.data ∧ this.span.size = rhs_p.span.size ∧
    this.get.begin = rhs_p.get.begin ∧ this.get.next = rhs_p.get.next ∧
    this.get.finish = rhs_p.get.finish ∧
    this.put.begin = rhs_p.put.begin ∧ this.put.next = rhs_p.put.next ∧
    this.put.finish = rhs_p.put.finish ∧ this.loc = rhs_p.loc

/-- A model of the move constructor ([spanbuf.cons]/2–3). `emptied` is the
implementation-defined choice whether `rhs.buf.empty()` returns `true` after
the move: the new object receives all of `rhs`'s state, the sequence
pointers of `*this` obtain the values `rhs` had, and `rhs` keeps its mode,
pointers and locale, with `buf` emptied or not as chosen. -/
def moveConstructModel (emptied : Bool) (rhs : SpanBuf) : SpanBuf × SpanBuf :=
  (rhs, { rhs with buf := if emptied then Span.empty else rhs.buf })

theorem moveConstructModel_ensures (emptied : Bool) (rhs : SpanBuf) :
    MoveCtorEnsures rhs (moveConstructModel emptied rhs).1 ∧
      ((moveConstructModel emptied rhs).2.buf.isEmpty = true ↔
        (emptied = true ∨ rhs.buf.isEmpty = true)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  cases emptied <;> simp [moveConstructModel, Span.isEmpty, Span.empty]

/-! ## [spanbuf.assign] Assignment and swap -/

/-- [spanbuf.assign]/2: `void swap(basic_spanbuf& rhs)` is equivalent to
`basic_streambuf<charT, traits>::swap(rhs); std::swap(mode, rhs.mode);
std::swap(buf, rhs.buf);`, i.e. exchanges all state. -/
def swap (a b : SpanBuf) : SpanBuf × SpanBuf :=
  let base := a.toStreamBufState.swap b.toStreamBufState
  let a1 := { a with toStreamBufState := base.1 }
  let b1 := { b with toStreamBufState := base.2 }
  let a2 := { a1 with mode := b1.mode }
  let b2 := { b1 with mode := a1.mode }
  ({ a2 with buf := b2.buf }, { b2 with buf := a2.buf })

/-- [spanbuf.assign]/3: `swap(x, y)` is equivalent to `x.swap(y)`. -/
def swapFree (x y : SpanBuf) : SpanBuf × SpanBuf := x.swap y

/-- [spanbuf.assign]/1: `operator=(basic_spanbuf&& rhs)` is equivalent to
`basic_spanbuf tmp{std::move(rhs)}; this->swap(tmp); return *this;`. -/
def moveAssign (emptied : Bool) (st rhs : SpanBuf) : SpanBuf :=
  (SpanBuf.swap st (moveConstructModel emptied rhs).1).1

theorem swap_eq (a b : SpanBuf) : a.swap b = (b, a) := by
  simp only [swap]
  cases a <;> cases b <;> simp [StreamBufState.swap] <;> decide

@[simp] theorem swap_fst (a b : SpanBuf) : (a.swap b).1 = b := by rw [swap_eq]
@[simp] theorem swap_snd (a b : SpanBuf) : (a.swap b).2 = a := by rw [swap_eq]

theorem swap_swap (a b : SpanBuf) : ((a.swap b).1.swap (a.swap b).2) = (a, b) := by
  simp [swap_eq]

theorem swapFree_eq (x y : SpanBuf) : swapFree x y = x.swap y := rfl

/-- The move assignment leaves `*this` with exactly the observable state
`rhs` had (the move constructor's postcondition transfers through the
swap). -/
theorem moveAssign_ensures (emptied : Bool) (st rhs : SpanBuf) :
    MoveCtorEnsures rhs (moveAssign emptied st rhs) := by
  simp only [moveAssign]
  exact (moveConstructModel_ensures emptied rhs).1

/-- The move assignment is the swap of `*this` with a move-constructed
temporary. -/
theorem moveAssign_eq (emptied : Bool) (st rhs : SpanBuf) :
    moveAssign emptied st rhs = (SpanBuf.swap st (moveConstructModel emptied rhs).1).1 := rfl

end SpanBuf

end CppStd.Iostreams.Part07
