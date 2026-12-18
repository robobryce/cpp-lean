import CppStd.Iostreams.Part06.StringbufVirtuals

/-!
# [istringstream], [ostringstream], [stringstream]: string streams

Each of the three class templates `basic_istringstream`, `basic_ostringstream`
and `basic_stringstream` is a stream class whose associated stream buffer is a
contained `basic_stringbuf<charT, traits, Allocator>` named `sb`. The base
class subobject (`basic_istream`, `basic_ostream` or `basic_iostream`) is kept
abstract: only the operations this subclause specifies on it are used, and
they are provided by the `StreamBase` interface below.
-/

namespace CppStd.Iostreams.Part06

section
variable {α ι A : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq A]

/-- The three kinds of string streams of [string.streams]. -/
inductive StreamKind where
  /-- `basic_istringstream` -/
  | istring
  /-- `basic_ostringstream` -/
  | ostring
  /-- `basic_stringstream` -/
  | string
  deriving Repr, DecidableEq, Inhabited

/-- The base class of each kind, as named in the Effects of the constructors. -/
def StreamKind.baseClass : StreamKind → String
  | .istring => "basic_istream<charT, traits>"
  | .ostring => "basic_ostream<charT, traits>"
  | .string => "basic_iostream<charT, traits>"

/-- The open mode every constructor of a kind ORs into `which`. -/
def StreamKind.defaultMode : StreamKind → OpenMode
  | .istring => OpenMode.inMode
  | .ostring => OpenMode.outMode
  | .string => OpenMode.inOut

/-- The class template name of a kind. -/
def StreamKind.className : StreamKind → String
  | .istring => "basic_istringstream"
  | .ostring => "basic_ostringstream"
  | .string => "basic_stringstream"

/--
Additional kinds of synopsis declarations of the string stream classes. -/
inductive StreamMemberKind where
  /-- A constructor; the payload names the overload. -/
  | ctor (overload : String)
  /-- A deleted copy constructor or copy assignment operator. -/
  | deleted (which : String)
  /-- A move constructor or move assignment operator. -/
  | move (which : String)
  /-- `swap`. -/
  | swap
  /-- `rdbuf() const`. -/
  | rdbuf
  /-- `str()` / `str(sa)` / `str() &&`. -/
  | str (overload : String)
  /-- `view() const noexcept`. -/
  | view
  /-- `str(s)` setters. -/
  | strSet (overload : String)
  /-- Exposition-only data. -/
  | expos (name : String)
  deriving Repr, DecidableEq

instance : ToString OpenMode where
  toString m := if m = OpenMode.inOut then "ios_base::out | ios_base::in"
    else if m = OpenMode.inMode then "ios_base::in" else "ios_base::out"

/-- The declarations of the class synopsis ([istringstream.general]/1,
[ostringstream.general]/1, [stringstream.general]/1), in order, specialized to
the kind's default mode. -/
def streamSynopsis (k : StreamKind) : List (StreamMemberKind × String) :=
  let d := k.defaultMode
  [ (.ctor "(which)", s!"explicit {k.className}(ios_base::openmode which);"),
    (.ctor "(const s&, which = d)", s!"explicit {k.className}(const basic_string<charT, traits, Allocator>& s, ios_base::openmode which = {d});"),
    (.ctor "(which, a)", s!"{k.className}(ios_base::openmode which, const Allocator& a);"),
    (.ctor "(s&&, which = d)", s!"explicit {k.className}(basic_string<charT, traits, Allocator>&& s, ios_base::openmode which = {d});"),
    (.ctor "(const s&, which, a)", s!"template<class SAlloc> {k.className}(const basic_string<charT, traits, SAlloc>& s, ios_base::openmode which, const Allocator& a);"),
    (.ctor "(const SAlloc s&, which = d)", s!"template<class SAlloc> explicit {k.className}(const basic_string<charT, traits, SAlloc>& s, ios_base::openmode which = {d});"),
    (.ctor "(const T& t, which = d)", s!"template<class T> explicit {k.className}(const T& t, ios_base::openmode which = {d});"),
    (.ctor "(const T& t, a)", s!"template<class T> {k.className}(const T& t, const Allocator& a);"),
    (.ctor "(const T& t, which, a)", s!"template<class T> {k.className}(const T& t, ios_base::openmode which, const Allocator& a);"),
    (.deleted "copy-ctor", s!"{k.className}(const {k.className}&) = delete;"),
    (.move "move-ctor", s!"{k.className}({k.className}&& rhs);"),
    (.deleted "copy-assign", s!"{k.className}& operator=(const {k.className}&) = delete;"),
    (.move "move-assign", s!"{k.className}& operator=({k.className}&& rhs);"),
    (.swap, s!"void swap({k.className}& rhs);"),
    (.rdbuf, "basic_stringbuf<charT, traits, Allocator>* rdbuf() const;"),
    (.str "() const &", "basic_string<charT, traits, Allocator> str() const &;"),
    (.str "(sa)", "template<class SAlloc> basic_string<charT, traits, SAlloc> str(const SAlloc& sa) const;"),
    (.str "() &&", "basic_string<charT, traits, Allocator> str() &&;"),
    (.view, "basic_string_view<charT, traits> view() const noexcept;"),
    (.strSet "(const s&)", "void str(const basic_string<charT, traits, Allocator>& s);"),
    (.strSet "(const SAlloc s&)", "template<class SAlloc> void str(const basic_string<charT, traits, SAlloc>& s);"),
    (.strSet "(s&&)", "void str(basic_string<charT, traits, Allocator>&& s);"),
    (.strSet "(const T& t)", "template<class T> void str(const T& t);"),
    (.expos "sb", "basic_stringbuf<charT, traits, Allocator> sb;") ]

theorem streamSynopsis_length (k : StreamKind) : (streamSynopsis k).length = 24 := by
  cases k <;> decide

/-- The synopsis of every kind has nine constructors, one deleted copy
constructor, one move constructor, one deleted copy assignment, one move
assignment, `swap`, `rdbuf`, three `str` getters, `view`, four `str` setters
and the exposition-only `sb`. -/
theorem streamSynopsis_counts (k : StreamKind) :
    ((streamSynopsis k).filter (fun d => match d.1 with | .ctor _ => true | _ => false)).length = 9 ∧
    ((streamSynopsis k).filter (fun d => match d.1 with | .deleted _ => true | _ => false)).length = 2 ∧
    ((streamSynopsis k).filter (fun d => match d.1 with | .move _ => true | _ => false)).length = 2 ∧
    ((streamSynopsis k).filter (fun d => match d.1 with | .str _ => true | _ => false)).length = 3 ∧
    ((streamSynopsis k).filter (fun d => match d.1 with | .strSet _ => true | _ => false)).length = 4 ∧
    ((streamSynopsis k).filter (fun d => match d.1 with | .rdbuf | .view | .swap => true | _ => false)).length = 3 ∧
    ((streamSynopsis k).filter (fun d => match d.1 with | .expos _ => true | _ => false)).length = 1 := by
  cases k <;> decide

/-- The interface this subclause uses on the base class subobject of a string
stream: the buffer it is tied to (`rdbuf()`), the constructor taking a
streambuf pointer, `set_rdbuf`, and `swap` which exchanges the rest of the
state but never the `rdbuf()` pointers ([basic.ios.swap]). -/
class StreamBase (β : Type) where
  /-- `basic_istream<charT, traits>(sb*)` and the like: a base class subobject
  tied to the streambuf at the given address. -/
  mkBase : Nat → β
  /-- `rdbuf()`: the address of the streambuf the base class is tied to. -/
  tied : β → Nat
  /-- `basic_ios::set_rdbuf(sb*)` -/
  setRdbuf : β → Nat → β
  /-- `basic_istream::swap(rhs)` and the like -/
  swapBase : β → β → β × β
  /-- The base class constructor ties the base to the given buffer. -/
  tied_mkBase (p : Nat) : tied (mkBase p) = p
  /-- `set_rdbuf(p)` ties the base class to `p`. -/
  tied_setRdbuf (b : β) (p : Nat) : tied (setRdbuf b p) = p
  /-- `swap` exchanges the state: applying it twice restores both objects. -/
  swapBase_swap (x y : β) : swapBase (swapBase x y).1 (swapBase x y).2 = (x, y)
  /-- `swap` does not exchange the `rdbuf()` pointers. -/
  tied_swapBase (x y : β) :
    tied (swapBase x y).1 = tied x ∧ tied (swapBase x y).2 = tied y

/-- A string stream: the base class subobject and the contained `sb`. -/
structure StringStream (β α ι A : Type) [DecidableEq α] [DecidableEq ι] [DecidableEq A] where
  /-- the base class subobject -/
  base : β
  /-- `sb`, the `basic_stringbuf<charT, traits, Allocator>` object -/
  sb : StringBuf α ι A

variable {β : Type} [StreamBase β]

/-- The address of the contained `sb` of the stream with identity `id`: the
stream object at address `id` contains `sb` at the same address. -/
def sbAddr (id : Nat) : Nat := id

/-- The arguments of a `basic_stringbuf` constructor of a string stream: the
`which` of the stream constructor OR'd with the kind's default mode
(`which | ios_base::in`, `which | ios_base::out`, `which | ios_base::out |
ios_base::in`). -/
def CtorArgs.orMode (k : StreamKind) : CtorArgs α A → CtorArgs α A
  | .mode w => .mode (w + k.defaultMode)
  | .str m sa s w => .str m sa s (some (w.getD OpenMode.inOut + k.defaultMode))
  | .modeAlloc ws s w a => .modeAlloc ws s (w + k.defaultMode) a
  | .tView t w a c => .tView t (some (w.getD OpenMode.inOut + k.defaultMode)) a c

theorem CtorArgs.orMode_which (k : StreamKind) (args : CtorArgs α A) :
    (args.orMode k).which = args.which + k.defaultMode := by
  cases args with
  | mode w => simp only [CtorArgs.orMode, CtorArgs.which]
  | str m sa s w => cases w <;> simp only [CtorArgs.orMode, CtorArgs.which, Option.getD, Option.orElse]
  | modeAlloc ws s w a => simp only [CtorArgs.orMode, CtorArgs.which]
  | tView t w a c => cases w <;> simp only [CtorArgs.orMode, CtorArgs.which, Option.getD, Option.orElse]

/-- [istringstream.cons]/1–7, [ostringstream.cons]/1–7, [stringstream.cons]/1–7
(Effects): the base class is initialized with `addressof(sb)` and `sb` with
`basic_stringbuf<charT, traits, Allocator>(args, which | default)`, where
`default` is `in`, `out` or `in | out` according to the kind. -/
def constructStream (impl : StringBufImpl α ι A) (k : StreamKind) (args : CtorArgs α A)
    (id : Nat) : StringStream β α ι A :=
  ⟨StreamBase.mkBase (sbAddr id), construct impl (args.orMode k)⟩

/-- [sstream.syn] class templates: every synopsis entry names a class template
with parameters `charT, traits, Allocator`. -/
theorem constructStream_tied (impl : StringBufImpl α ι A) (k : StreamKind) (args : CtorArgs α A)
    (id : Nat) : StreamBase.tied (constructStream (β := β) impl k args id).base = sbAddr id :=
  StreamBase.tied_mkBase (sbAddr id)

/-- The `stringbuf` is constructed with `which | default` where `default` is
the mode of the kind: `ios_base::in` for `basic_istringstream`,
`ios_base::out` for `basic_ostringstream` and `ios_base::out | ios_base::in`
for `basic_stringstream`. -/
theorem constructStream_mode (impl : StringBufImpl α ι A) (k : StreamKind) (args : CtorArgs α A)
    (id : Nat) :
    (constructStream (β := β) impl k args id).sb = construct impl (args.orMode k) ∧
    (constructStream (β := β) impl k args id).sb.mode = args.which + k.defaultMode :=
  ⟨rfl, by simp only [constructStream]; rw [construct_mode, CtorArgs.orMode_which]⟩

theorem constructStream_inv (impl : StringBufImpl α ι A) (k : StreamKind) (args : CtorArgs α A)
    (id : Nat) : StringBufInv (constructStream (β := β) impl k args id).sb :=
  construct_inv impl _

/-- The mode of the contained `stringbuf` always includes the kind's mode. -/
theorem constructStream_mode_includes (impl : StringBufImpl α ι A) (k : StreamKind) (args : CtorArgs α A)
    (id : Nat) :
    (constructStream (β := β) impl k args id).sb.mode = args.which + k.defaultMode :=
  (constructStream_mode impl k args id).2

/-- [istringstream.cons]/7, [ostringstream.cons]/7, [stringstream.cons]/7
(Constraints): the `const T&` constructors participate in overload resolution
only if `is_convertible_v<const T&, basic_string_view<charT, traits>>` is
`true`; the `SAlloc` constructors only if `is_same_v<SAlloc, Allocator>` is
`false`. -/
def StreamCtorParticipates (k : StreamKind) (args : CtorArgs α A) : Prop :=
  (args.orMode k).participates

/-- [istringstream.cons]/8, [ostringstream.cons]/8, [stringstream.cons]/8
(Effects): move constructs from the rvalue `rhs` by move constructing the base
class and the contained `basic_stringbuf`, then calls
`basic_istream<charT, traits>::set_rdbuf(addressof(sb))` to install the
contained `basic_stringbuf`. -/
def moveConstructStream (impl : StringBufImpl α ι A) (id : Nat) (rhs : StringStream β α ι A) :
    StringStream β α ι A :=
  ⟨StreamBase.setRdbuf rhs.base (sbAddr id), (moveConstruct impl none rhs.sb).1⟩

/-- After the move construction the new stream is tied to its own `sb`, whose
state is the state the move constructor of `basic_stringbuf` produces. -/
theorem moveConstructStream_spec (impl : StringBufImpl α ι A) (id : Nat) (rhs : StringStream β α ι A)
    (h : StringBufInv rhs.sb) :
    StreamBase.tied (moveConstructStream impl id rhs).base = sbAddr id ∧
    (moveConstructStream impl id rhs).sb = (moveConstruct impl none rhs.sb).1 ∧
    (moveConstructStream impl id rhs).sb.mode = rhs.sb.mode ∧
    view (moveConstructStream impl id rhs).sb = view rhs.sb := by
  refine ⟨StreamBase.tied_setRdbuf _ _, rfl, ?_, ?_⟩
  · exact (moveConstruct_post impl none h).1
  · exact (moveConstruct_post impl none h).2.1

/-- Operations of a string stream a program can name. -/
inductive StreamOp where
  | ctor | copyCtor | moveCtor | copyAssign | moveAssign | swap | rdbuf | str | strSet
  deriving Repr, DecidableEq

/-- A program uses the copy operations of a string stream if it names the
copy constructor or the copy assignment operator. -/
def UsesCopy (ops : List StreamOp) : Prop :=
  ops.any (fun o => o = StreamOp.copyCtor || o = StreamOp.copyAssign) = true

/-- Copy construction and copy assignment of every string stream are deleted
([istringstream] synopsis: `basic_istringstream(const basic_istringstream&) =
delete; basic_istringstream& operator=(const basic_istringstream&) = delete;`
and likewise for the other two kinds): a program that uses them is ill-formed. -/
def StreamCopyDeleted (k : StreamKind) (ops : List StreamOp) : CppStd.Requirement :=
  ⟨¬ UsesCopy ops, .illFormed⟩

/-- A program naming a copy operation violates the requirement and is
ill-formed. -/
theorem streamCopy_illFormed (k : StreamKind) (ops : List StreamOp) (h : UsesCopy ops) :
    ¬ (StreamCopyDeleted k ops).holds := fun hc => hc h

/-- Move assignment `operator=(basic_istringstream&& rhs)`
([istringstream] synopsis): after it, `*this` has the observable state it
would have had if move constructed from `rhs`. -/
def moveAssignStream (impl : StringBufImpl α ι A) (id : Nat) (this rhs : StringStream β α ι A) :
    StringStream β α ι A := moveConstructStream impl id rhs

theorem moveAssignStream_spec (impl : StringBufImpl α ι A) (id : Nat) (this rhs : StringStream β α ι A) :
    moveAssignStream impl id this rhs = moveConstructStream impl id rhs := rfl

/-! ## [istringstream.swap], [ostringstream.swap], [stringstream.swap] -/

/-- `void swap(basic_istringstream& rhs)` ([istringstream.swap]/1): equivalent to
`basic_istream<charT, traits>::swap(rhs); sb.swap(rhs.sb);`. Returns the
states of `*this` and `rhs` afterwards. -/
def swapStreams (x y : StringStream β α ι A) : StringStream β α ι A × StringStream β α ι A :=
  let b := StreamBase.swapBase x.base y.base
  let s := swapState x.sb y.sb
  (⟨b.1, s.1⟩, ⟨b.2, s.2⟩)

/-- Swapping is an involution. -/
theorem swapStreams_swap (x y : StringStream β α ι A) :
    swapStreams (swapStreams x y).1 (swapStreams x y).2 = (x, y) := by
  simp only [swapStreams, StreamBase.swapBase_swap, swapState_swap]

/-- The `stringbuf`s are exchanged and each stream keeps its own `rdbuf()`
pointer, as `basic_istream::swap` does not exchange them. -/
theorem swapStreams_spec (x y : StringStream β α ι A) :
    (swapStreams x y).1.sb = y.sb ∧ (swapStreams x y).2.sb = x.sb ∧
    StreamBase.tied (swapStreams x y).1.base = StreamBase.tied x.base ∧
    StreamBase.tied (swapStreams x y).2.base = StreamBase.tied y.base := by
  simp only [swapStreams, swapState_fst, swapState_snd]
  exact ⟨trivial, trivial, (StreamBase.tied_swapBase x.base y.base).1, (StreamBase.tied_swapBase x.base y.base).2⟩

/-- The precondition of `sb.swap(rhs.sb)` ([stringbuf.assign]/3) is carried
over to the stream: the allocator traits propagate on container swap, or the
two stringbufs have equal allocators. -/
def StreamSwapPre (al : AllocTraits A) (x y : StringStream β α ι A) : Prop := SwapPre al x.sb y.sb

theorem StreamSwapPre_of_noexcept (al : AllocTraits A) (h : swapNoexcept al = true)
    (x y : StringStream β α ι A) : StreamSwapPre al x y := SwapPre_of_noexcept al h x.sb y.sb

/-- The non-member `swap(x, y)` ([istringstream.swap]/2, [ostringstream.swap]/2,
[stringstream.swap]/2): equivalent to `x.swap(y)`. -/
def swapFree (x y : StringStream β α ι A) : StringStream β α ι A × StringStream β α ι A :=
  swapStreams x y

theorem swapFree_eq (x y : StringStream β α ι A) : swapFree x y = swapStreams x y := rfl

/-! ## [istringstream.members], [ostringstream.members], [stringstream.members] -/

/-- `basic_stringbuf<charT, traits, Allocator>* rdbuf() const`: returns
`const_cast<basic_stringbuf<charT, traits, Allocator>*>(addressof(sb))`, i.e.
the contained `sb` itself ([istringstream.members]/1 and the like). -/
def rdbuf (s : StringStream β α ι A) : StringBuf α ι A := s.sb

theorem rdbuf_eq (s : StringStream β α ι A) : rdbuf s = s.sb := rfl

/-- `str() const &` ([istringstream.members]/2): equivalent to
`return rdbuf()->str();` -/
def strLvalue (s : StringStream β α ι A) : Buf α A := strConst (rdbuf s)

theorem strLvalue_eq (s : StringStream β α ι A) : strLvalue s = strConst s.sb := rfl

/-- `template<class SAlloc> basic_string<charT, traits, SAlloc> str(const SAlloc& sa) const`
([istringstream.members]/3): equivalent to `return rdbuf()->str(sa);`. -/
def strWithAllocator {B : Type} [DecidableEq B] (s : StringStream β α ι A) (h : IsAllocator B) (sa : B) :
    List α × B := strWith (rdbuf s) h sa

/-- `str() &&` ([istringstream.members]/4): equivalent to
`return std::move(*rdbuf()).str();` — the stream is left with an empty
buffer ([stringbuf.members]/8). -/
def strRvalueStream (s : StringStream β α ι A) : List α × StringStream β α ι A :=
  let r := strRvalue (rdbuf s)
  (r.1, { s with sb := r.2 })

theorem strRvalueStream_eq (s : StringStream β α ι A) :
    (strRvalueStream s).1 = (strRvalue s.sb).1 ∧ (strRvalueStream s).2.sb = (strRvalue s.sb).2 :=
  ⟨rfl, rfl⟩

/-- `basic_string_view<charT, traits> view() const noexcept`
([istringstream.members]/5): equivalent to `return rdbuf()->view();`. -/
def viewStream (s : StringStream β α ι A) : List α := view (rdbuf s)

theorem viewStream_eq (s : StringStream β α ι A) : viewStream s = view s.sb := rfl

/-- `str(const basic_string<charT, traits, Allocator>& s)`, its `SAlloc` and
`const T&` forms and `str(basic_string<charT, traits, Allocator>&& s)`
([istringstream.members]/6–10): equivalent to `rdbuf()->str(s)` with the
characters of `s`; the `const T&` form requires
`is_convertible_v<const T&, basic_string_view<charT, traits>>`. -/
def strSetStream (s : StringStream β α ι A) (chars : List α) : StringStream β α ι A :=
  { s with sb := strSet (rdbuf s) chars }

theorem strSetStream_eq (s : StringStream β α ι A) (chars : List α) :
    (strSetStream s chars).sb = strSet s.sb chars ∧
    (strSetStream s chars).base = s.base := ⟨rfl, rfl⟩

/-- After `str(s)`, exactly the characters of `s` are initialized and the base
class subobject is untouched ([stringbuf.members]/1). -/
theorem strSetStream_post (s : StringStream β α ι A) (chars : List α) :
    (strSetStream s chars).sb.highMark = chars.length ∧ (strSetStream s chars).base = s.base :=
  ⟨(strSet_post s.sb chars).1, rfl⟩

/-- The constraint on the `const T&` overloads of the constructors and of
`str`: `is_convertible_v<const T&, basic_string_view<charT, traits>>` is
`true`; a property of `T` taken as a parameter. -/
def ConvertibleToView (T : Type) : Prop := Nonempty (T → List α)

end

end CppStd.Iostreams.Part06
