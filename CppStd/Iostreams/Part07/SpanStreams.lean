import CppStd.Iostreams.Part07.SpanbufVirtuals

/-!
# [span.streams.overview], [spanstream.syn], [ispanstream], [ospanstream],
# [spanstream]: header `<spanstream>` and the three stream class templates.

`basic_ispanstream`, `basic_ospanstream` and `basic_spanstream` are
specified identically up to their base class, their default open mode and
the open mode they pass to the buffer, so they are modelled together,
parametrized by `StreamKind` ([ispanstream], [ospanstream], [spanstream]).
-/

namespace CppStd.Iostreams.Part07

/-! ## [span.streams.overview] Overview -/

/-- The lifetime of an object, as an interval ([basic.life]). -/
structure Lifetime where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `a` outlives `b`: `a`'s lifetime ends no earlier than `b`'s. -/
def Lifetime.outlives (a b : Lifetime) : Prop := b.stop ≤ a.stop

/-- [span.streams.overview]/1 (note): a user of the classes in
[span.streams] is responsible for ensuring that the character sequence
represented by the given `span` outlives its use by the stream objects. -/
def UserResponsibility (seq use : Lifetime) : Prop := seq.outlives use

/-- The kind of access a thread makes to a sequence ([intro.races]). -/
inductive Access where
  | read | write
  deriving DecidableEq, Repr

/-- [span.streams.overview]/1 (note): using multiple `basic_spanbuf` objects
referring to overlapping underlying sequences from different threads, where
at least one is used for writing, results in a data race, whose behavior is
undefined ([intro.races]). -/
def dataRace (a b : Span × Access) : Bool :=
  Span.overlaps a.1 b.1 && (a.2 == Access.write || b.2 == Access.write)

/-- The behavior of a program with such a data race. -/
def dataRaceBehavior (a b : Span × Access) : CppStd.BehaviorClass :=
  if dataRace a b then .undefined else .defined

#guard dataRace (⟨some 0, 10⟩, Access.read) (⟨some 5, 10⟩, Access.write) = true
#guard dataRace (⟨some 0, 5⟩, Access.read) (⟨some 5, 10⟩, Access.write) = false
#guard dataRace (⟨some 0, 10⟩, Access.read) (⟨some 5, 10⟩, Access.read) = false

/-! ## [spanstream.syn] Header `<spanstream>` synopsis -/

/-- Kinds of declarations in a header synopsis. -/
inductive DeclKind where
  /-- `template<class charT, class traits = char_traits<charT>> class C;` -/
  | classTemplate
  /-- `template<class charT, class traits> void swap(C<charT, traits>&, C<charT, traits>&);` -/
  | swapFunction
  /-- `using name = C<char>;` -/
  | alias
  deriving DecidableEq, Repr

/-- The declarations of header `<spanstream>` ([spanstream.syn]), in
order: four class templates, four `swap` functions and eight aliases. -/
def spanstreamSynopsis : List (DeclKind × String) :=
  [(.classTemplate, "basic_spanbuf"), (.swapFunction, "swap<basic_spanbuf>"),
   (.alias, "spanbuf"), (.alias, "wspanbuf"),
   (.classTemplate, "basic_ispanstream"), (.swapFunction, "swap<basic_ispanstream>"),
   (.alias, "ispanstream"), (.alias, "wispanstream"),
   (.classTemplate, "basic_ospanstream"), (.swapFunction, "swap<basic_ospanstream>"),
   (.alias, "ospanstream"), (.alias, "wospanstream"),
   (.classTemplate, "basic_spanstream"), (.swapFunction, "swap<basic_spanstream>"),
   (.alias, "spanstream"), (.alias, "wspanstream")]

#guard (spanstreamSynopsis.filter fun d => d.1 == DeclKind.classTemplate).length = 4
#guard (spanstreamSynopsis.filter fun d => d.1 == DeclKind.swapFunction).length = 4
#guard (spanstreamSynopsis.filter fun d => d.1 == DeclKind.alias).length = 8
#guard spanstreamSynopsis.map Prod.snd == ["basic_spanbuf", "swap<basic_spanbuf>", "spanbuf", "wspanbuf",
  "basic_ispanstream", "swap<basic_ispanstream>", "ispanstream", "wispanstream",
  "basic_ospanstream", "swap<basic_ospanstream>", "ospanstream", "wospanstream",
  "basic_spanstream", "swap<basic_spanstream>", "spanstream", "wspanstream"]

/-- The target of each alias of the synopsis: `using X = C<char>` or
`using wX = C<wchar_t>`. -/
def spanstreamAliasTarget : String → Option String
  | "spanbuf" => some "basic_spanbuf<char>"
  | "wspanbuf" => some "basic_spanbuf<wchar_t>"
  | "ispanstream" => some "basic_ispanstream<char>"
  | "wispanstream" => some "basic_ispanstream<wchar_t>"
  | "ospanstream" => some "basic_ospanstream<char>"
  | "wospanstream" => some "basic_ospanstream<wchar_t>"
  | "spanstream" => some "basic_spanstream<char>"
  | "wspanstream" => some "basic_spanstream<wchar_t>"
  | _ => none

/-- Every alias of the synopsis names a specialization for `char` or
`wchar_t` of one of the header's class templates, and every class template
has both. -/
theorem spanstreamAliasTarget_spec (name : String) :
    (spanstreamAliasTarget name).isSome ↔ name ∈ ["spanbuf", "wspanbuf", "ispanstream", "wispanstream",
      "ospanstream", "wospanstream", "spanstream", "wspanstream"] := by
  unfold spanstreamAliasTarget
  split <;> simp_all

#guard spanstreamAliasTarget "spanbuf" == some "basic_spanbuf<char>"
#guard spanstreamAliasTarget "wspanstream" == some "basic_spanstream<wchar_t>"

/-! ## [ispanstream.general], [ospanstream.general], [spanstream.general] -/

/-- The three class templates of header `<spanstream>` that wrap a
`basic_spanbuf`: they differ in their base class (`basic_istream`,
`basic_ostream`, `basic_iostream`), their default open mode and the open
mode they pass to the buffer. -/
inductive StreamKind where
  /-- `basic_ispanstream` ([ispanstream]). -/
  | ispan
  /-- `basic_ospanstream` ([ospanstream]). -/
  | ospan
  /-- `basic_spanstream` ([spanstream]). -/
  | span
  deriving DecidableEq, Repr

namespace StreamKind

/-- The base class of the stream, as a `basic_ios` state in this model. -/
def baseClass : StreamKind → String
  | ispan => "basic_istream<charT, traits>"
  | ospan => "basic_ostream<charT, traits>"
  | span => "basic_iostream<charT, traits>"

/-- The default argument `which` of the constructor ([ispanstream.cons]/1,
[ospanstream.cons]/1, [spanstream.cons]/1). -/
def defaultMode : StreamKind → OpenMode
  | ispan => OpenMode.inMode
  | ospan => OpenMode.outMode
  | span => OpenMode.inOut

/-- The open mode passed to `basic_spanbuf<charT, traits>(s, …)`
([ispanstream.cons]/1: `which | ios_base::in`; [ospanstream.cons]/1:
`which | ios_base::out`; [spanstream.cons]/1: `which`). -/
def bufferMode (k : StreamKind) (which : OpenMode) : OpenMode :=
  match k with
  | ispan => OpenMode.or which OpenMode.inMode
  | ospan => OpenMode.or which OpenMode.outMode
  | span => which

@[simp] theorem bufferMode_default (k : StreamKind) :
    k.bufferMode (k.defaultMode) = k.defaultMode := by
  cases k <;> simp [bufferMode, defaultMode, OpenMode.inMode, OpenMode.outMode, OpenMode.inOut, OpenMode.or]

theorem bufferMode_in_of_in (which : OpenMode) :
    StreamKind.bufferMode .ispan which = { which with «in» := true } := by
  simp [bufferMode, OpenMode.inMode, OpenMode.or]

theorem bufferMode_out_of_out (which : OpenMode) :
    StreamKind.bufferMode .ospan which = { which with out := true } := by
  simp [bufferMode, OpenMode.outMode, OpenMode.or]

end StreamKind

/-- The state of `basic_ispanstream`/`basic_ospanstream`/`basic_spanstream`
(`k` selects which): the base class's `basic_ios` state, the exposition-only
`sb` (a `basic_spanbuf<charT, traits>`), and the address of `sb` within the
object, which is what `rdbuf()` points to. -/
structure SpanStream (k : StreamKind) where
  /-- The base class `basic_istream`/`basic_ostream`/`basic_iostream`
  state ([basic.ios]). -/
  ios : IosState := {}
  /-- `sb`, the `basic_spanbuf` object. -/
  sb : SpanBuf := {}
  /-- `addressof(sb)`. -/
  addr : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace SpanStream

/-- The special members of each stream class ([ispanstream.general]/1,
[ospanstream.general]/1, [spanstream.general]/1): copy operations are
`= delete`, move operations are declared. -/
def streamMembers : SpecialMembers := ⟨false, false, true, true⟩

/-- The public members of each stream class, each specified in the
paragraph cited. -/
inductive Member where
  /-- `basic_spanbuf<charT, traits>* rdbuf() const noexcept` ([ispanstream.members]/1). -/
  | rdbuf
  /-- `std::span<…> span() const noexcept` ([ispanstream.members]/2). -/
  | span
  /-- `void span(std::span<charT> s) noexcept` ([ispanstream.members]/3). -/
  | spanSet
  /-- `void swap(basic_…spanstream& rhs)` ([ispanstream.swap]/1). -/
  | swap
  deriving DecidableEq, Repr

/-- Invariant kept by every operation: `rdbuf()` points at the contained
`sb`. -/
def rdbufIsOwn (x : SpanStream k) : Prop := x.ios.rdbuf = some x.addr

/-! ## Constructors ([ispanstream.cons], [ospanstream.cons], [spanstream.cons]) -/

/-- `explicit basic_…spanstream(std::span<charT> s, ios_base::openmode which
= …)` ([ispanstream.cons]/1, [ospanstream.cons]/1, [spanstream.cons]/1):
initializes the base class with `basic_…stream<charT, traits>(addressof(sb))`
and `sb` with `basic_spanbuf<charT, traits>(s, …)`. The address `a` is
`addressof(sb)`. -/
def construct (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode) : SpanStream k :=
  { ios := IosState.init (some a), sb := SpanBuf.construct s (k.bufferMode which), addr := a }

@[simp] theorem construct_rdbuf (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode) :
    (construct k a s which).ios.rdbuf = some a := rfl

@[simp] theorem construct_addr (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode) :
    (construct k a s which).addr = a := rfl

/-- The base class is initialized from `addressof(sb)`: a non-null stream
buffer and `goodbit` ([basic.ios.cons]). -/
theorem construct_ios (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode) :
    (construct k a s which).ios = IosState.init (some a) := rfl

theorem construct_rdstate (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode) :
    (construct k a s which).ios.rdstate = Iostate.goodbit := rfl

/-- `sb` is initialized with the span and the open mode. -/
theorem construct_sb (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode) :
    (construct k a s which).sb = SpanBuf.construct s (k.bufferMode which) := rfl

theorem construct_rdbufIsOwn (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode) :
    (construct k a s which).rdbufIsOwn := rfl

/-- [ispanstream.cons]/1: the buffer's open mode has `in` set. -/
theorem construct_ispan_mode_in (a : Nat) (s : Span) (which : OpenMode) :
    (construct .ispan a s which).sb.mode.«in» = true := by
  simp [construct, StreamKind.bufferMode_in_of_in]

/-- [ospanstream.cons]/1: the buffer's open mode has `out` set. -/
theorem construct_ospan_mode_out (a : Nat) (s : Span) (which : OpenMode) :
    (construct .ospan a s which).sb.mode.out = true := by
  simp [construct, StreamKind.bufferMode_out_of_out]

/-- [spanstream.cons]/1: the buffer receives `which` unchanged. -/
theorem construct_span_mode (a : Nat) (s : Span) (which : OpenMode) :
    (construct .span a s which).sb.mode = which := by
  simp [construct, StreamKind.bufferMode]

/-- The buffer's postcondition holds after construction. -/
theorem construct_sb_ensures (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode) :
    (construct k a s which).sb.SpanSetEnsures s := SpanBuf.construct_ensures _ _

/- [ispanstream.general]/2 (note): constructing an `ispanstream` from a
string-literal includes the terminating character `'\0'` in the underlying
`spanbuf`. -/
#guard (SpanStream.construct .ispan 0 (Span.ofLiteral ['a', 'b'] 10) OpenMode.inMode).sb.buf.size = 3

/-- `basic_…spanstream(basic_…stream&& rhs)` ([ispanstream.cons]/2,
[ospanstream.cons]/2, [spanstream.cons]/2): initializes the base class with
`std::move(rhs)` (`basic_ios::move`: `*this` gets the state of `rhs` except
that `rdbuf()` is null) and `sb` with `std::move(rhs.sb)`; then calls
`set_rdbuf(addressof(sb))`. `a'` is the address of the new object's `sb`;
`emptied` is the implementation-defined choice of the buffer's move
constructor ([spanbuf.cons]/2). Returns `(this, rhs_after)`. -/
def moveConstruct (k : StreamKind) (emptied : Bool) (a' : Nat) (rhs : SpanStream k) :
    SpanStream k × SpanStream k :=
  let mi := IosState.moveFrom rhs.ios
  let ms := SpanBuf.moveConstructModel emptied rhs.sb
  ({ ios := mi.1.setRdbuf a', sb := ms.1, addr := a' },
   { rhs with ios := mi.2, sb := ms.2 })

/-- `*this` has the state `rhs` had, with `rdbuf()` the new `sb`. -/
theorem moveConstruct_this (k : StreamKind) (emptied : Bool) (a' : Nat) (rhs : SpanStream k) :
    (moveConstruct k emptied a' rhs).1.ios = ((IosState.moveFrom rhs.ios).1).setRdbuf a' ∧
      ((moveConstruct k emptied a' rhs).1).rdbufIsOwn ∧
      SpanBuf.MoveCtorEnsures rhs.sb ((moveConstruct k emptied a' rhs).1).sb := by
  refine ⟨rfl, rfl, ?_⟩
  exact (SpanBuf.moveConstructModel_ensures emptied rhs.sb).1

/-- `rhs` afterwards keeps its `rdbuf()` and has `tie()` null
([basic.ios.members] `move`). -/
theorem moveConstruct_source (k : StreamKind) (emptied : Bool) (a' : Nat) (rhs : SpanStream k) :
    (moveConstruct k emptied a' rhs).2.ios.rdbuf = rhs.ios.rdbuf ∧
      (moveConstruct k emptied a' rhs).2.ios.tie = none := by
  simp [moveConstruct, IosState.moveFrom]

/-- The new object's error state and other `basic_ios` state are those of
`rhs`; the moved-from object's `sb` is emptied or not as chosen. -/
theorem moveConstruct_source_sb (k : StreamKind) (emptied : Bool) (a' : Nat) (rhs : SpanStream k) :
    ((moveConstruct k emptied a' rhs).2.sb.buf.isEmpty = true ↔
      (emptied = true ∨ rhs.sb.buf.isEmpty = true)) :=
  (SpanBuf.moveConstructModel_ensures emptied rhs.sb).2

/-! ## Swap ([ispanstream.swap], [ospanstream.swap], [spanstream.swap]) -/

/-- `void swap(basic_…stream& rhs)` ([ispanstream.swap]/1,
[ospanstream.swap]/1, [spanstream.swap]/1): equivalent to
`basic_…stream<charT, traits>::swap(rhs); sb.swap(rhs.sb);`. The base
class's `swap` exchanges the state except that each `rdbuf()` is kept
([basic.ios.members]). -/
def swap (x y : SpanStream k) : SpanStream k × SpanStream k :=
  let bi := x.ios.swap y.ios
  let bs := x.sb.swap y.sb
  ({ x with ios := bi.1, sb := bs.1 }, { y with ios := bi.2, sb := bs.2 })

/-- [ispanstream.swap]/2, [ospanstream.swap]/2, [spanstream.swap]/2:
`swap(x, y)` is equivalent to `x.swap(y)`. -/
def swapFree (x y : SpanStream k) : SpanStream k × SpanStream k := x.swap y

theorem swapFree_eq (x y : SpanStream k) : swapFree x y = x.swap y := rfl

@[simp] theorem swap_fst (x y : SpanStream k) : (x.swap y).1.sb = y.sb := by
  simp [swap, SpanBuf.swap_fst]

@[simp] theorem swap_snd (x y : SpanStream k) : (x.swap y).2.sb = x.sb := by
  simp [swap, SpanBuf.swap_snd]

/-- Each object keeps its own `rdbuf()` and its own address. -/
theorem swap_keeps_rdbuf (x y : SpanStream k) :
    (x.swap y).1.ios.rdbuf = x.ios.rdbuf ∧ (x.swap y).2.ios.rdbuf = y.ios.rdbuf :=
  IosState.swap_keeps_rdbuf _ _

/-- The invariant `rdbuf() == addressof(sb)` is kept by `swap` for
objects that satisfy it. -/
theorem swap_rdbufIsOwn (x y : SpanStream k) (hx : x.rdbufIsOwn) (hy : y.rdbufIsOwn) :
    (x.swap y).1.rdbufIsOwn ∧ (x.swap y).2.rdbufIsOwn :=
  ⟨(IosState.swap_keeps_rdbuf x.ios y.ios).1.trans hx,
    (IosState.swap_keeps_rdbuf x.ios y.ios).2.trans hy⟩

/-- `basic_ios::swap` exchanges the error state along with the rest of the
state (only `rdbuf()` is kept). -/
theorem swap_exchanges_rdstate (x y : SpanStream k) :
    (x.swap y).1.ios.rdstate = y.ios.rdstate ∧ (x.swap y).2.ios.rdstate = x.ios.rdstate := by
  simp [swap, IosState.swap]

/-- `swap` exchanges the locale and tie, like `basic_ios::swap`. -/
theorem swap_exchanges (x y : SpanStream k) :
    (x.swap y).1.ios.loc = y.ios.loc ∧ (x.swap y).2.ios.loc = x.ios.loc := by
  simp [swap, IosState.swap]

theorem swap_swap (x y : SpanStream k) : ((x.swap y).1.swap (x.swap y).2) = (x, y) := by
  simp only [swap]
  cases x <;> cases y <;> simp [IosState.swap, SpanBuf.swap_eq]

/-- The move assignment ([ispanstream.general]/1, [ospanstream.general]/1,
[spanstream.general]/1 declare it; the base classes' move assignments are
equivalent to `swap(rhs)` ([istream]/[ostream] `operator=`)): exchanges the
state of `*this` and `rhs`. -/
def moveAssign (x rhs : SpanStream k) : SpanStream k × SpanStream k := x.swap rhs

theorem moveAssign_eq (x rhs : SpanStream k) : moveAssign x rhs = x.swap rhs := rfl

/-! ## Member functions ([ispanstream.members], [ospanstream.members], [spanstream.members]) -/

/-- `basic_spanbuf<charT, traits>* rdbuf() const noexcept`
([ispanstream.members]/1, [ospanstream.members]/1, [spanstream.members]/1):
`const_cast<basic_spanbuf<charT, traits>*>(addressof(sb))`; modelled as the
buffer together with the address it is known at. -/
def rdbuf (x : SpanStream k) : SpanBuf × Nat := (x.sb, x.addr)

/-- The invariant of `rdbuf()`: it is the buffer `rdbuf()` of the base
class points to. -/
theorem rdbuf_points_to_ios_rdbuf (x : SpanStream k) (h : x.rdbufIsOwn) :
    x.ios.rdbuf = some (x.rdbuf).2 := h

/-- `std::span<…> span() const noexcept` ([ispanstream.members]/2,
[ospanstream.members]/2, [spanstream.members]/2): equivalent to
`return rdbuf()->span();`. -/
def span (x : SpanStream k) : Span := (x.rdbuf).1.span

theorem span_eq (x : SpanStream k) : x.span = x.sb.span := rfl

/-- After construction, `span()` is the buffer's `span()`. -/
theorem span_construct (k : StreamKind) (a : Nat) (s : Span) (which : OpenMode)
    (hk : k ≠ StreamKind.ospan) (hout : ¬which.out = true) :
    (construct k a s which).span = s := by
  have hout' : ¬(k.bufferMode which).out = true := by
    cases k with
    | ispan => simpa [StreamKind.bufferMode] using hout
    | ospan => exact absurd rfl hk
    | span => simpa [StreamKind.bufferMode] using hout
  simp only [span_eq, construct_sb, SpanBuf.span_of_construct_noout _ _ hout']

/-- For `basic_ospanstream`, whose buffer always has `out` set, `span()`
is the written part of the buffer: nothing right after construction. -/
theorem span_construct_ospan (a : Nat) (s : Span) (which : OpenMode) (hate : which.ate = false) :
    (construct .ospan a s which).span = ⟨s.data, 0⟩ := by
  have h1 : (StreamKind.bufferMode .ospan which).out = true := by simp [StreamKind.bufferMode]
  have h2 : (StreamKind.bufferMode .ospan which).ate = false := by
    simp [StreamKind.bufferMode, hate]
  simp only [span_eq, construct_sb, SpanBuf.span_of_construct_out s (StreamKind.bufferMode .ospan which) h1 h2]

/-- `void span(std::span<charT> s) noexcept` ([ispanstream.members]/3,
[ospanstream.members]/3, [spanstream.members]/3): equivalent to
`rdbuf()->span(s)`. -/
def spanSet (x : SpanStream k) (s : Span) : SpanStream k := { x with sb := x.sb.setSpan s }

/-- The postcondition of `basic_spanbuf::span(s)` holds on the buffer
afterwards; the rest of the stream object is unchanged. -/
theorem spanSet_ensures (x : SpanStream k) (s : Span) (hx : x.rdbufIsOwn) :
    (x.spanSet s).sb.SpanSetEnsures s ∧ (x.spanSet s).ios = x.ios ∧ (x.spanSet s).rdbufIsOwn :=
  ⟨SpanBuf.setSpan_ensures _ _, rfl, hx⟩

theorem spanSet_span (x : SpanStream k) (s : Span) (hout : ¬x.sb.mode.out = true) :
    (x.spanSet s).span = s := by
  simp only [span_eq, spanSet, SpanBuf.span_of_setSpan_noout _ _ hout]

end SpanStream

/-! ## [ispanstream.cons]/3–4 and [ispanstream.members]/4–5: the `ROS` overloads -/

/-- The constraints on the parameter `ROS` of the `ROS&&` constructor and
`span(ROS&&)` of `basic_ispanstream` ([ispanstream.cons]/3,
[ispanstream.members]/4): `ROS` models `ranges::borrowed_range`, and
`!convertible_to<ROS, std::span<charT>> && convertible_to<ROS, std::span<const
charT>>` is `true`. -/
structure RosConstraints (ROS : Type) where
  /-- `ROS` models `ranges::borrowed_range` ([range.borrowed.range]). -/
  borrowedRange : Prop
  /-- `!convertible_to<ROS, std::span<charT>>`. -/
  notConvertibleToSpan : Prop
  /-- `convertible_to<ROS, std::span<const charT>>`. -/
  convertibleToConstSpan : Prop

/-- The conjunction the draft requires to be `true`. -/
def RosConstraints.satisfied (c : RosConstraints ROS) : Prop :=
  c.borrowedRange ∧ c.notConvertibleToSpan ∧ c.convertibleToConstSpan

/-- [ispanstream.cons]/4: let `sp` be `std::span<const charT>(std::forward<ROS>(s))`;
the constructor is equivalent to
`basic_ispanstream(std::span<charT>(const_cast<charT*>(sp.data()), sp.size()))`
— with the default argument `ios_base::in`. -/
def ISpanstream.ofRos (a : Nat) (sp : Span) : SpanStream .ispan :=
  SpanStream.construct .ispan a sp OpenMode.inMode

/-- [ispanstream.members]/5: `this->span(std::span<charT>(const_cast<charT*>(sp.data()), sp.size()))`. -/
def ISpanstream.spanOfRos (x : SpanStream .ispan) (sp : Span) : SpanStream .ispan :=
  x.spanSet sp

/-- The `ROS` constructor produces the same object as the `std::span<charT>`
constructor with the default argument. -/
theorem ISpanstream.ofRos_eq (a : Nat) (sp : Span) :
    ISpanstream.ofRos a sp = SpanStream.construct .ispan a sp OpenMode.inMode := rfl

/-- The `ROS` span setter produces the same object as the `std::span<charT>`
setter. -/
theorem ISpanstream.spanOfRos_eq (x : SpanStream .ispan) (sp : Span) :
    ISpanstream.spanOfRos x sp = x.spanSet sp := rfl

end CppStd.Iostreams.Part07
