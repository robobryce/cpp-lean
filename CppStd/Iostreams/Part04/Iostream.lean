import CppStd.Iostreams.Part04.Manip

/-!
# [input.streams.general], [istream.rvalue] and [iostreamclass]

The header `<istream>`, the extractor for stream rvalues, and the class
`basic_iostream`, which inherits `basic_istream` and `basic_ostream`.
-/

namespace CppStd.Iostreams.Part04

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-! ### [istream.rvalue] Extraction from stream rvalues -/

/-- [istream.rvalue]/2: `template<class Istream, class T> Istream&& operator>>(Istream&& is, T&& x)`
is equivalent to `is >> std::forward<T>(x); return std::move(is);`: the extraction
is performed on `is` and the stream afterwards is returned (as an rvalue
reference to the same object, so no state is changed by the return). -/
def extractRvalue (ext : Istream C T E B → α → Istream C T E B × Option (Exn E) × β)
    (is : Istream C T E B) (x : α) : Istream C T E B × Option (Exn E) × β := ext is x

/-- [istream.rvalue]/2: the stream returned is `is` after the extraction: every
member of the returned stream is the corresponding member of the post-extraction
stream (`std::move(is)` denotes the same object). -/
theorem extractRvalue_state (ext : Istream C T E B → α → Istream C T E B × Option (Exn E) × β)
    (is : Istream C T E B) (x : α) :
    (extractRvalue ext is x).1.rdbuf = (ext is x).1.rdbuf ∧
      (extractRvalue ext is x).1.rdstate = (ext is x).1.rdstate ∧
      (extractRvalue ext is x).1.gcount = (ext is x).1.gcount ∧
      (extractRvalue ext is x).1.exceptions = (ext is x).1.exceptions :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- [istream.rvalue]/1: when `is >> std::forward<T>(x)` is well-formed for every
`x` (modelled: `ext` is a formatted input function, the common protocol of
[istream.formatted.reqmts]) on any stream derived from `ios_base` (modelled: any
`Istream`, whose members `rdstate` and `exceptions` are the `ios_base` state), the
rvalue extractor is a formatted input function as well. -/
theorem extractRvalue_formatted (impl : Impl)
    (ext : Istream C T E B → α → Istream C T E B × Option (Exn E) × Unit)
    (hext : ∀ x, FormattedInputFunction impl (fun is => ext is x)) (x : α) :
    FormattedInputFunction impl (fun is => extractRvalue ext is x) := hext x

/-- The part of `basic_ostream<charT, traits>` that `basic_iostream` adds to
`basic_istream`: control of output to a stream buffer. ([ostream] is outside
this unit; only the buffer is modelled.) -/
structure Ostream (C : Type) (T : Traits C) (E : Type) (B : Streambuf C T E) where
  /-- `rdbuf()` of the `basic_ostream` base class subobject. -/
  rdbuf : Option B.S

/-- [iostreamclass], [iostreamclass.general]/1: `basic_iostream<charT, traits>`
inherits `basic_istream<charT, traits>` (all the input members of this unit
apply to its `toIstream` projection) and `basic_ostream<charT, traits>`, so it
can read input from and write output to sequences controlled by a stream buffer. -/
structure basic_iostream (C : Type) (T : Traits C) (E : Type) (B : Streambuf C T E) extends Istream C T E B where
  /-- The `basic_ostream` base class subobject. -/
  ostream : Ostream C T E B

/-! ### [input.streams.general] The header `<istream>` -/

/-- The declarations of the header `<istream>`: two class templates, a function
template that controls input from a stream buffer, a function template that
extracts from stream rvalues, and the manipulator `ws`. ([input.streams.general]/1). -/
inductive IstreamHeaderDecl (C : Type) (T : Traits C) (E : Type) (B : Streambuf C T E) where
  /-- the class template `basic_istream<charT, traits>` ([istream]) -/
  | basicIstream : IstreamHeaderDecl C T E B
  /-- the class template `basic_iostream<charT, traits>` ([iostreamclass]) -/
  | basicIostream : IstreamHeaderDecl C T E B
  /-- the function template `operator>>(basic_streambuf<char_type, traits>*)`, which
  controls input from a stream buffer ([istream.extractors]/14) -/
  | streambufExtractor : IstreamHeaderDecl C T E B
  /-- the function template `operator>>(Istream&&, T&&)`, which extracts from
  stream rvalues ([istream.rvalue]) -/
  | rvalueExtractor : IstreamHeaderDecl C T E B
  /-- the manipulator `ws` ([istream.manip]) -/
  | ws : IstreamHeaderDecl C T E B
  deriving DecidableEq

/-- [input.streams.general]/1: the header `<istream>` defines exactly these
templates. -/
def istreamHeaderDecls (C : Type) (T : Traits C) (E : Type) (B : Streambuf C T E) :
    List (IstreamHeaderDecl C T E B) :=
  [.basicIstream, .basicIostream, .streambufExtractor, .rvalueExtractor, .ws]

/-- Whether a declaration of `<istream>` is a class template. ([input.streams.general]/1). -/
def IstreamHeaderDecl.isClassTemplate : IstreamHeaderDecl C T E B → Bool
  | .basicIstream | .basicIostream => true
  | _ => false

/-- Whether a declaration of `<istream>` is a function template. ([input.streams.general]/1). -/
def IstreamHeaderDecl.isFunctionTemplate : IstreamHeaderDecl C T E B → Bool
  | .streambufExtractor | .rvalueExtractor | .ws => true
  | _ => false

/-- [input.streams.general]/1: `<istream>` defines two class templates. -/
theorem istreamHeaderDecls_classTemplates :
    (istreamHeaderDecls C T E B).filter IstreamHeaderDecl.isClassTemplate =
      [.basicIstream, .basicIostream] := rfl

/-- [input.streams.general]/1: `<istream>` defines a function template that
controls input from a stream buffer, and one that extracts from stream rvalues. -/
theorem istreamHeaderDecls_functionTemplates :
    (istreamHeaderDecls C T E B).filter IstreamHeaderDecl.isFunctionTemplate =
      [.streambufExtractor, .rvalueExtractor, .ws] := rfl

/-- [input.streams.general]/1: every declaration of the header is realized by a
Lean definition of this unit: the class templates as the types modelling their
state, the function templates as functions (the stream-buffer extractor and the
rvalue extractor with the unit value type). -/
def istreamHeaderRealize (impl : Impl) : IstreamHeaderDecl C T E B → Type
  | .basicIstream => Istream C T E B
  | .basicIostream => basic_iostream C T E B
  | .streambufExtractor =>
      Option B.S → Istream C T E B → Istream C T E B × Option (Exn E) × Option B.S
  | .rvalueExtractor =>
      (Istream C T E B → Unit → Istream C T E B × Option (Exn E) × Unit) →
        Istream C T E B → Unit → Istream C T E B × Option (Exn E) × Unit
  | .ws => Istream C T E B → Istream C T E B × Option (Exn E) × Unit

/-- [input.streams.general]/1: the stream-buffer extractor declared by the header
is realized as `operator>>(basic_streambuf*)` of [istream.extractors]/14. -/
def istreamHeader_streambufExtractor (impl : Impl) :
    istreamHeaderRealize (C := C) (T := T) (E := E) (B := B) impl .streambufExtractor :=
  @extractToStreambuf C T E B impl B

/-- [input.streams.general]/1: the rvalue extractor declared by the header is
realized as the function template of [istream.rvalue]. -/
def istreamHeader_rvalueExtractor (impl : Impl) :
    istreamHeaderRealize (C := C) (T := T) (E := E) (B := B) impl .rvalueExtractor :=
  fun ext => extractRvalue ext

/-- [input.streams.general]/1: the manipulator declared by the header is realized as `ws`. -/
def istreamHeader_ws (impl : Impl) :
    istreamHeaderRealize (C := C) (T := T) (E := E) (B := B) impl .ws := ws impl

/-- [input.streams.general]/1: the class templates declared by the header are
modelled by `Istream` and `basic_iostream`. -/
theorem istreamHeaderRealize_classes (impl : Impl) :
    istreamHeaderRealize (C := C) (T := T) (E := E) (B := B) impl .basicIstream = Istream C T E B ∧
      istreamHeaderRealize (C := C) (T := T) (E := E) (B := B) impl .basicIostream = basic_iostream C T E B :=
  ⟨rfl, rfl⟩

/-! ### [iostreamclass] `basic_iostream` -/

/-- [iostreamclass.general]/1: the input functions inherited from
`basic_istream` operate on the `basic_istream` subobject: every input function
obtaining its input through the buffer does so on the iostream. -/
theorem basic_iostream_inherits_input (f : Istream C T E B → Istream C T E B × Option (Exn E) × α)
    (hf : ObtainsInputViaBuffer f) (io : basic_iostream C T E B) :
    B.Reach io.toIstream.rdbuf (f io.toIstream).1.rdbuf := hf _

/-! ### [iostream.cons] Constructors -/

/-- [iostream.cons]/1-2: `explicit basic_iostream(basic_streambuf<charT, traits>* sb)`
initializes the `basic_istream` subobject with `basic_istream(sb)` and the
`basic_ostream` subobject with `basic_ostream(sb)`. -/
def basic_iostream_ctor (sb : Option B.S) (l : Locale C) : basic_iostream C T E B :=
  ⟨basic_istream sb l, ⟨sb⟩⟩

/-- [iostream.cons]/2: `rdbuf()` is `sb`. -/
theorem basic_iostream_ctor_rdbuf (sb : Option B.S) (l : Locale C) :
    (basic_iostream_ctor sb l).toIstream.rdbuf = sb ∧ (basic_iostream_ctor sb l).ostream.rdbuf = sb :=
  ⟨basic_istream_rdbuf sb l, rfl⟩

/-- [iostream.cons]/2: `gcount()` is 0. -/
theorem basic_iostream_ctor_gcount (sb : Option B.S) (l : Locale C) :
    (basic_iostream_ctor sb l).toIstream.gcount = 0 := basic_istream_gcount sb l

/-- [iostream.cons]/3: `basic_iostream(basic_iostream&& rhs)` move constructs from
`rhs` by constructing the `basic_istream` base class with `std::move(rhs)`. -/
def basic_iostream_move (rhs : basic_iostream C T E B) : basic_iostream C T E B :=
  ⟨(moveCtor rhs.toIstream).1, rhs.ostream⟩

/-- [iostream.cons]/3: the `basic_istream` subobject of the moved-to object is the
one produced by the move constructor of `basic_istream`. -/
theorem basic_iostream_move_toIstream (rhs : basic_iostream C T E B) :
    (basic_iostream_move rhs).toIstream = (moveCtor rhs.toIstream).1 := rfl

/-- [iostream.cons]/3: the state of the moved-to iostream is that of `rhs`
(`gcount()` copied, error state and exception mask copied). -/
theorem basic_iostream_move_state (rhs : basic_iostream C T E B) :
    (basic_iostream_move rhs).toIstream.gcount = rhs.toIstream.gcount ∧
      (basic_iostream_move rhs).toIstream.rdstate = rhs.toIstream.rdstate ∧
      (basic_iostream_move rhs).toIstream.exceptions = rhs.toIstream.exceptions :=
  ⟨moveCtor_gcount rhs.toIstream, (moveCtor_state rhs.toIstream).1, (moveCtor_state rhs.toIstream).2.1⟩

/-! ### [iostream.dest] Destructor -/

/-- [iostream.dest]/1: `virtual ~basic_iostream()` performs no operations on
`rdbuf()`: it is a constant function and leaves every stream as it is. -/
def basic_iostream_dtor (io : basic_iostream C T E B) : PUnit := PUnit.unit

/-- [iostream.dest]/1: the destructor does not perform any operations on the
stream buffers of either subobject. -/
theorem basic_iostream_dtor_rdbuf (io : basic_iostream C T E B) (sb : Option B.S) :
    basic_iostream_dtor io = basic_iostream_dtor { io with toIstream := { io.toIstream with rdbuf := sb } } := rfl

/-! ### [iostream.assign] Assignment and swap -/

/-- [iostream.assign]/2: `void swap(basic_iostream& rhs)` calls
`basic_istream<charT, traits>::swap(rhs)`; the `basic_ostream` subobject's buffer
is exchanged accordingly. -/
def swapIo (rhs io : basic_iostream C T E B) : basic_iostream C T E B × basic_iostream C T E B :=
  let r := swap rhs.toIstream io.toIstream
  (⟨r.1, ⟨rhs.ostream.rdbuf⟩⟩, ⟨r.2, ⟨io.ostream.rdbuf⟩⟩)

/-- [iostream.assign]/2: the `basic_istream` subobjects are exchanged by
`basic_istream::swap`. -/
theorem swapIo_toIstream (rhs io : basic_iostream C T E B) :
    (swapIo rhs io).1.toIstream = (swap rhs.toIstream io.toIstream).1 ∧
      (swapIo rhs io).2.toIstream = (swap rhs.toIstream io.toIstream).2 := ⟨rfl, rfl⟩

/-- [iostream.assign]/2: `gcount()` values are exchanged (inherited from
`basic_istream::swap`). -/
theorem swapIo_gcount (rhs io : basic_iostream C T E B) :
    (swapIo rhs io).1.toIstream.gcount = rhs.toIstream.gcount ∧
      (swapIo rhs io).2.toIstream.gcount = io.toIstream.gcount :=
  ⟨(swap_gcount rhs.toIstream io.toIstream).1, (swap_gcount rhs.toIstream io.toIstream).2⟩

/-- [iostream.assign]/1-2: `basic_iostream& operator=(basic_iostream&& rhs)` is
equivalent to `swap(rhs)` and returns `*this`. -/
def moveAssignIo (rhs io : basic_iostream C T E B) : basic_iostream C T E B := (swapIo rhs io).1

/-- [iostream.assign]/1: move assignment is `swap(rhs)`. -/
theorem moveAssignIo_eq_swap (rhs io : basic_iostream C T E B) :
    moveAssignIo rhs io = (swapIo rhs io).1 := rfl

/-- [iostream.assign]/1: after the move assignment, `*this` has the `basic_istream`
subobject produced by `basic_istream::swap(rhs)`. -/
theorem moveAssignIo_toIstream (rhs io : basic_iostream C T E B) :
    (moveAssignIo rhs io).toIstream = (swap rhs.toIstream io.toIstream).1 := rfl

end CppStd.Iostreams.Part04
