import CppStd.Iostreams.Part06.Prelude

/-!
# [stringbuf.general]: class template `basic_stringbuf`

The abstract state of a `basic_stringbuf` is its exposition-only `mode`, its
exposition-only `buf` (a `basic_string`), the `high_mark` of [stringbuf.members]/1,
and the two pointer triples of the base class' get area and put area.
Pointers are modelled as offsets into the object's own character storage
(`buf.data()` is offset 0); a null pointer is `none`.
-/

namespace CppStd.Iostreams.Part06

section
variable {α ι A : Type} [DecidableEq α] [DecidableEq ι]

/-- One of the two pointer triples of a `basic_streambuf`
([streambuf.get.area], [streambuf.put.area]): beginning, next and end
pointers, as offsets into the stringbuf's own storage. `none` is a null
pointer ([stringbuf.cons]/1: whether the pointers are null is implementation-
defined in the default constructor). -/
structure Area where
  /-- `eback()` (get area) or `pbase()` (put area). -/
  beg : Option Nat
  /-- `gptr()` (get area) or `pptr()` (put area). -/
  next : Option Nat
  /-- `egptr()` (get area) or `epptr()` (put area); named `stop` because `end` is a Lean keyword. -/
  stop : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- All three pointers null. -/
def Area.null : Area := ⟨none, none, none⟩

/-- The exposition-only `basic_string<charT, traits, Allocator> buf`
([stringbuf.general]/3). `store` is the character storage the string uses
(`data()`), whose length is the capacity; `size` is `buf.size()`. The
storage may be longer than the size, see the note in [stringbuf.members]. -/
structure Buf (α A : Type) where
  /-- Character storage; `capacity()` is its length. -/
  store : List α
  /-- `buf.size()`. -/
  size : Nat
  /-- `buf.get_allocator()`. -/
  alloc : A
  deriving Repr, DecidableEq

/-- The empty string with allocator `a`. -/
def Buf.empty (a : A) : Buf α A := ⟨[], 0, a⟩

/-- A copy of the string `s` (as a list of characters) with allocator `a`;
a freshly constructed string has capacity equal to its size. -/
def Buf.ofList (s : List α) (a : A) : Buf α A := ⟨s, s.length, a⟩

/-- Abstract state of a `basic_stringbuf<charT, traits, Allocator>` object. -/
structure StringBuf (α ι A : Type) [DecidableEq α] [DecidableEq ι] where
  /-- Exposition-only `ios_base::openmode mode` ([stringbuf.general]/3): `in`
  is set if the input sequence can be read, `out` if the output sequence can
  be written. -/
  mode : OpenMode
  /-- Exposition-only `buf`: the underlying character sequence. -/
  buf : Buf α A
  /-- `high_mark` ([stringbuf.members]/1): the position one past the highest
  initialized character in the buffer. -/
  highMark : Nat
  /-- Input sequence pointers `eback()`, `gptr()`, `egptr()`. -/
  get : Area
  /-- Output sequence pointers `pbase()`, `pptr()`, `epptr()`. -/
  put : Area
  deriving Repr

/-- `eback()`. -/
def StringBuf.eback (s : StringBuf α ι A) : Option Nat := s.get.beg
/-- `gptr()`. -/
def StringBuf.gptr (s : StringBuf α ι A) : Option Nat := s.get.next
/-- `egptr()`. -/
def StringBuf.egptr (s : StringBuf α ι A) : Option Nat := s.get.stop
/-- `pbase()`. -/
def StringBuf.pbase (s : StringBuf α ι A) : Option Nat := s.put.beg
/-- `pptr()`. -/
def StringBuf.pptr (s : StringBuf α ι A) : Option Nat := s.put.next
/-- `epptr()`. -/
def StringBuf.epptr (s : StringBuf α ι A) : Option Nat := s.put.stop
/-- Capacity of `buf`'s storage. -/
def StringBuf.capacity (s : StringBuf α ι A) : Nat := s.buf.store.length

/-! ### Invariants of the pointer triples -/

/-- A pointer triple is either all null, or all non-null and ordered
`beg ≤ next ≤ end` with `end` inside the storage ([streambuf.get.area]/1:
"the next pointer ... is compared against the end pointer"; a pointer past
the storage cannot designate a character of `buf`). -/
def AreaInv (cap : Nat) (a : Area) : Prop :=
  (a.beg = none ∧ a.next = none ∧ a.stop = none) ∨
  ∃ b n e, a.beg = some b ∧ a.next = some n ∧ a.stop = some e ∧ b ≤ n ∧ n ≤ e ∧ e ≤ cap

/-- The consistency invariants of a stringbuf's state that every operation
of this subclause maintains: the string and the high mark fit in the storage,
both pointer triples are consistent, the high mark is at least the string
size, and the read end pointer never exceeds the high mark (so that reading
stops at the initialized characters, [stringbuf.virtuals] underflow). -/
def StringBufInv (s : StringBuf α ι A) : Prop :=
  s.buf.size ≤ s.capacity ∧ s.highMark ≤ s.capacity ∧ s.buf.size ≤ s.highMark ∧
  AreaInv s.capacity s.get ∧ AreaInv s.capacity s.put ∧
  (∀ e b, s.egptr = some e → s.eback = some b → e - b ≤ s.highMark) ∧
  (∀ b, s.eback = some b → b = 0) ∧ (∀ b, s.pbase = some b → b = 0) ∧
  (s.mode.rd = false → s.get = Area.null) ∧ (s.mode.wr = false → s.put = Area.null)

/-- The state of a stringbuf before any `init-buf-ptrs()`: no pointers, empty
high mark. -/
def StringBuf.bare (which : OpenMode) (b : Buf α A) : StringBuf α ι A :=
  ⟨which, b, 0, Area.null, Area.null⟩

theorem bare_inv (w : OpenMode) (b : Buf α A) (h : b.size = 0) :
    StringBufInv (StringBuf.bare w b : StringBuf α ι A) := by
  change b.size ≤ b.store.length ∧ 0 ≤ b.store.length ∧ b.size ≤ 0 ∧
    AreaInv b.store.length Area.null ∧ AreaInv b.store.length Area.null ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨by rw [h]; exact Nat.zero_le _, Nat.zero_le _, by rw [h]; exact Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · intro e b he _; simp only [StringBuf.egptr, StringBuf.eback, Area.null] at he
    contradiction
  · intro b he; simp only [StringBuf.eback, Area.null] at he; contradiction
  · intro b he; simp only [StringBuf.pbase, Area.null] at he; contradiction
  · intro _; rfl
  · intro _; rfl

/-- Named accessors for the conjuncts of `StringBufInv`. -/
theorem StringBufInv.size_le (s : StringBuf α ι A) (h : StringBufInv s) : s.buf.size ≤ s.capacity := h.1
theorem StringBufInv.highMark_le (s : StringBuf α ι A) (h : StringBufInv s) : s.highMark ≤ s.capacity := h.2.1
theorem StringBufInv.size_le_highMark (s : StringBuf α ι A) (h : StringBufInv s) : s.buf.size ≤ s.highMark := h.2.2.1
theorem StringBufInv.getArea (s : StringBuf α ι A) (h : StringBufInv s) : AreaInv s.capacity s.get := h.2.2.2.1
theorem StringBufInv.putArea (s : StringBuf α ι A) (h : StringBufInv s) : AreaInv s.capacity s.put := h.2.2.2.2.1
theorem StringBufInv.egptr_le (s : StringBuf α ι A) (h : StringBufInv s) :
    ∀ e b, s.egptr = some e → s.eback = some b → e - b ≤ s.highMark := h.2.2.2.2.2.1
theorem StringBufInv.eback_zero (s : StringBuf α ι A) (h : StringBufInv s) : ∀ b, s.eback = some b → b = 0 := h.2.2.2.2.2.2.1
theorem StringBufInv.pbase_zero (s : StringBuf α ι A) (h : StringBufInv s) : ∀ b, s.pbase = some b → b = 0 := h.2.2.2.2.2.2.2.1
theorem StringBufInv.get_null (s : StringBuf α ι A) (h : StringBufInv s) (hr : s.mode.rd = false) : s.get = Area.null :=
  h.2.2.2.2.2.2.2.2.1 hr
theorem StringBufInv.put_null (s : StringBuf α ι A) (h : StringBufInv s) (hw : s.mode.wr = false) : s.put = Area.null :=
  h.2.2.2.2.2.2.2.2.2 hw

/-- The end pointer of a consistent area, with the beginning pointer's offset as
the default for a null one (as `view()` uses it), is inside the storage. -/
theorem AreaInv.stop_le_any {cap : Nat} {a : Area} (h : AreaInv cap a) :
    a.stop.getD (a.beg.getD 0) ≤ cap := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨b, n, e, hb, _, he, _, _, hle⟩
  · simp [h1, h3]
  · simp [hb, he]; exact hle

/-- A next pointer that is non-null points inside `[beg, end]`. -/
theorem AreaInv.next_le_end {cap : Nat} {a : Area} (h : AreaInv cap a) (n : Nat)
    (hn : a.next = some n) : ∃ b e, a.beg = some b ∧ a.stop = some e ∧ b ≤ n ∧ n ≤ e := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨b, n', e, hb, hn', he, hbn, hne, _⟩
  · rw [hn] at h2; exact absurd h2 (by simp)
  · have hn' : n' = n := by
      rw [hn'] at hn
      exact Option.some.inj hn
    subst hn'
    exact ⟨b, e, hb, he, hbn, hne⟩

/-! ### [stringbuf.members] `init-buf-ptrs()` -/

/-- Exposition-only `init-buf-ptrs()` ([stringbuf.members]/3–4): initializes
the input and output sequences from `buf` according to `mode`. The high mark
is set to the string size: a string assigned to `buf` re-initializes exactly
its own characters ([stringbuf.members]/1). -/
def initBufPtrs (s : StringBuf α ι A) : StringBuf α ι A :=
  { s with
    highMark := s.buf.size
    put := if s.mode.wr
      then ⟨some 0, some (if s.mode.ate then s.buf.size else 0), some s.capacity⟩
      else Area.null
    get := if s.mode.rd then ⟨some 0, some 0, some s.buf.size⟩ else Area.null }

/-- [stringbuf.members]/4 (ensures) of `init-buf-ptrs()`: the state is
unchanged except for the pointer triples and the high mark; if `out` is set
in `mode`, `pbase()` points to `buf.front()` and `epptr() >= pbase() +
buf.size()`, with `pptr() == pbase() + buf.size()` if `ate` is set and
`pptr() == pbase()` otherwise; if `in` is set, `eback()` points to
`buf.front()` and `gptr() == eback() && egptr() == eback() + buf.size()`. -/
def InitBufPtrsPost (s s' : StringBuf α ι A) : Prop :=
  s'.mode = s.mode ∧ s'.buf = s.buf ∧ s'.highMark = s.buf.size ∧
  (s.mode.wr → ∃ e, s'.pbase = some 0 ∧ s'.epptr = some e ∧ s.buf.size ≤ e ∧
      s'.pptr = some (if s.mode.ate then s.buf.size else 0)) ∧
  (s.mode.rd → ∃ e, s'.eback = some 0 ∧ s'.gptr = s'.eback ∧ s'.egptr = some e ∧
      e = s.buf.size)

theorem initBufPtrs_put (s : StringBuf α ι A) (hw : s.mode.wr = true) :
    (initBufPtrs s).put = ⟨some 0, some (if s.mode.ate then s.buf.size else 0), some s.capacity⟩ := by
  simp [initBufPtrs, hw]

theorem initBufPtrs_get (s : StringBuf α ι A) (hr : s.mode.rd = true) :
    (initBufPtrs s).get = ⟨some 0, some 0, some s.buf.size⟩ := by
  simp [initBufPtrs, hr]

theorem initBufPtrs_post (s : StringBuf α ι A) (h : s.buf.size ≤ s.capacity) :
    InitBufPtrsPost s (initBufPtrs s) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro hw
    simp only [StringBuf.pbase, StringBuf.epptr, StringBuf.pptr]
    rw [initBufPtrs_put s hw]
    refine ⟨s.capacity, rfl, rfl, h, ?_⟩
    by_cases ha : s.mode.ate <;> simp [ha]
  · intro hr
    simp only [StringBuf.eback, StringBuf.gptr, StringBuf.egptr]
    rw [initBufPtrs_get s hr]
    exact ⟨s.buf.size, rfl, rfl, rfl, rfl⟩

theorem initBufPtrs_inv (s : StringBuf α ι A) (h : s.buf.size ≤ s.capacity) :
    StringBufInv (initBufPtrs s) := by
  refine ⟨h, h, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hr : s.mode.rd
    · rw [initBufPtrs_get s hr]
      exact Or.inr ⟨0, 0, s.buf.size, rfl, rfl, rfl, Nat.zero_le _, Nat.zero_le _, h⟩
    · have : (initBufPtrs s).get = Area.null := by simp [initBufPtrs, hr]
      rw [this]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · by_cases hw : s.mode.wr
    · rw [initBufPtrs_put s hw]
      refine Or.inr ⟨0, _, s.capacity, rfl, rfl, rfl, Nat.zero_le _, ?_, Nat.le_refl _⟩
      by_cases ha : s.mode.ate <;> simp [ha] <;> exact h
    · have : (initBufPtrs s).put = Area.null := by simp [initBufPtrs, hw]
      rw [this]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · intro e b he hb
    simp only [StringBuf.egptr, StringBuf.eback] at he hb
    by_cases hr : s.mode.rd
    · rw [initBufPtrs_get s hr] at he hb
      have h1 : s.buf.size = e := by simpa using he
      have h2 : 0 = b := by simpa using hb
      have hm : (initBufPtrs s).highMark = s.buf.size := rfl
      subst h1; subst h2; simp [hm]
    · have : (initBufPtrs s).get = Area.null := by simp [initBufPtrs, hr]
      rw [this] at he
      have h2 : (Option.none : Option Nat) = some e := he
      contradiction
  · intro b hb
    simp only [StringBuf.eback] at hb
    by_cases hr : s.mode.rd
    · rw [initBufPtrs_get s hr] at hb
      have hb' : some 0 = some b := hb
      exact Option.some.inj hb'.symm
    · have : (initBufPtrs s).get = Area.null := by simp [initBufPtrs, hr]
      rw [this] at hb; contradiction
  · intro b hb
    simp only [StringBuf.pbase] at hb
    by_cases hw : s.mode.wr
    · rw [initBufPtrs_put s hw] at hb
      have hb' : some 0 = some b := hb
      exact Option.some.inj hb'.symm
    · have : (initBufPtrs s).put = Area.null := by simp [initBufPtrs, hw]
      rw [this] at hb; contradiction
  · intro hr
    have hr' : s.mode.rd = false := hr
    simp [initBufPtrs, hr']
  · intro hw
    have hw' : s.mode.wr = false := hw
    simp [initBufPtrs, hw']

/-- `init-buf-ptrs()` leaves no non-null pointer triple outside the storage. -/
theorem initBufPtrs_mode (s : StringBuf α ι A) :
    (initBufPtrs s).mode = s.mode ∧ (initBufPtrs s).buf = s.buf := ⟨rfl, rfl⟩

/-- `init-buf-ptrs()` on a buffer whose string fits its storage yields a state
that satisfies the ensures of [stringbuf.members]/4 and the invariants. -/
theorem initBufPtrs_post_inv (s : StringBuf α ι A) (h : s.buf.size ≤ s.capacity) :
    InitBufPtrsPost s (initBufPtrs s) ∧ StringBufInv (initBufPtrs s) :=
  ⟨initBufPtrs_post s h, initBufPtrs_inv s h⟩

/-! ### The synopsis of [stringbuf.general] as signatures -/

/-- Kinds of members declared by `basic_stringbuf` ([stringbuf.general]/1). -/
inductive MemberKind where
  /-- A constructor; the payload names the overload. -/
  | ctor (overload : String)
  /-- `operator=`. -/
  | moveAssign
  /-- `swap`. -/
  | swap
  /-- `get_allocator`. -/
  | getAllocator
  /-- `str()` / `str(sa)` / `str() &&`. -/
  | str (overload : String)
  /-- `view()`. -/
  | view
  /-- `str(s)` setters. -/
  | strSet (overload : String)
  /-- Overridden virtual functions of [stringbuf.virtuals]. -/
  | virtual (name : String)
  /-- Exposition-only data. -/
  | expos (name : String)
  deriving Repr, DecidableEq

/-- The declarations of the class synopsis ([stringbuf.general]/1), in order,
with their signatures. -/
def stringbufSynopsis : List (MemberKind × String) :=
  [ (.ctor "()", "basic_stringbuf() : basic_stringbuf(ios_base::in | ios_base::out) {}"),
    (.ctor "(which)", "explicit basic_stringbuf(ios_base::openmode which);"),
    (.ctor "(const s&, which)", "explicit basic_stringbuf(const basic_string<charT, traits, Allocator>& s, ios_base::openmode which = ios_base::in | ios_base::out);"),
    (.ctor "(a)", "explicit basic_stringbuf(const Allocator& a) : basic_stringbuf(ios_base::in | ios_base::out, a) {}"),
    (.ctor "(which, a)", "basic_stringbuf(ios_base::openmode which, const Allocator& a);"),
    (.ctor "(s&&, which)", "explicit basic_stringbuf(basic_string<charT, traits, Allocator>&& s, ios_base::openmode which = ios_base::in | ios_base::out);"),
    (.ctor "(const s&, a)", "template<class SAlloc> basic_stringbuf(const basic_string<charT, traits, SAlloc>& s, const Allocator& a) : basic_stringbuf(s, ios_base::in | ios_base::out, a) {}"),
    (.ctor "(const s&, which, a)", "template<class SAlloc> basic_stringbuf(const basic_string<charT, traits, SAlloc>& s, ios_base::openmode which, const Allocator& a);"),
    (.ctor "(const s&, which)", "template<class SAlloc> explicit basic_stringbuf(const basic_string<charT, traits, SAlloc>& s, ios_base::openmode which = ios_base::in | ios_base::out);"),
    (.ctor "(const T&, which)", "template<class T> explicit basic_stringbuf(const T& t, ios_base::openmode which = ios_base::in | ios_base::out);"),
    (.ctor "(const T&, a)", "template<class T> basic_stringbuf(const T& t, const Allocator& a);"),
    (.ctor "(const T&, which, a)", "template<class T> basic_stringbuf(const T& t, ios_base::openmode which, const Allocator& a);"),
    (.moveAssign, "basic_stringbuf(const basic_stringbuf&) = delete; basic_stringbuf(basic_stringbuf&& rhs); basic_stringbuf(basic_stringbuf&& rhs, const Allocator& a);"),
    (.moveAssign, "basic_stringbuf& operator=(const basic_stringbuf&) = delete; basic_stringbuf& operator=(basic_stringbuf&& rhs);"),
    (.swap, "void swap(basic_stringbuf& rhs) noexcept(see below);"),
    (.getAllocator, "allocator_type get_allocator() const noexcept;"),
    (.str "const &", "basic_string<charT, traits, Allocator> str() const &;"),
    (.str "(sa)", "template<class SAlloc> basic_string<charT, traits, SAlloc> str(const SAlloc& sa) const;"),
    (.str "&&", "basic_string<charT, traits, Allocator> str() &&;"),
    (.view, "basic_string_view<charT, traits> view() const noexcept;"),
    (.strSet "(const s&)", "void str(const basic_string<charT, traits, Allocator>& s);"),
    (.strSet "(const s&, SAlloc)", "template<class SAlloc> void str(const basic_string<charT, traits, SAlloc>& s);"),
    (.strSet "(s&&)", "void str(basic_string<charT, traits, Allocator>&& s);"),
    (.strSet "(const T&)", "template<class T> void str(const T& t);"),
    (.virtual "underflow", "int_type underflow() override;"),
    (.virtual "pbackfail", "int_type pbackfail(int_type c = traits::eof()) override;"),
    (.virtual "overflow", "int_type overflow(int_type c = traits::eof()) override;"),
    (.virtual "setbuf", "basic_streambuf<charT, traits>* setbuf(charT*, streamsize) override;"),
    (.virtual "seekoff", "pos_type seekoff(off_type off, ios_base::seekdir way, ios_base::openmode which = ios_base::in | ios_base::out) override;"),
    (.virtual "seekpos", "pos_type seekpos(pos_type sp, ios_base::openmode which = ios_base::in | ios_base::out) override;"),
    (.expos "mode", "ios_base::openmode mode;"),
    (.expos "buf", "basic_string<charT, traits, Allocator> buf;"),
    (.expos "init-buf-ptrs", "void init-buf-ptrs();") ]

/-- The six overridden virtual functions of [stringbuf.virtuals] are exactly
the `virtual` entries of the synopsis. -/
example : (stringbufSynopsis.filter (·.1 matches MemberKind.virtual _)).map
    (fun e => match e.1 with | .virtual n => n | _ => "") =
  ["underflow", "pbackfail", "overflow", "setbuf", "seekoff", "seekpos"] := by decide

end

end CppStd.Iostreams.Part06
