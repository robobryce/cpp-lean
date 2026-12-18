import CppStd.Core
import CppStd.Iostreams.Part02.Types
import CppStd.Iostreams.Part02.IosTypes
import CppStd.Iostreams.Part02.IosBase
import CppStd.Iostreams.Part02.Manipulators
import CppStd.Iostreams.Part02.Fpos
import CppStd.Iostreams.Part02.BasicIos

/-!
# Synopses: [iostreams.base], [ios.syn], [ios.base.general], [ios.types], [ios.overview]

The synopsis code blocks and the clause summary are turned into index tables: each
declared entity is a row naming the subclause that specifies it and the Lean
declaration that formalizes it.  Where the synopsis enumerates entities that are
also enumerated by a normative table (the manipulators), the two lists are
proved to agree.
-/

namespace CppStd.Iostreams.Part02

/-- One entry of a synopsis or summary table: the declared name, the subclause
that owns its specification, and the Lean declaration(s) formalizing it. -/
structure SynopsisEntry where
  /-- The declared entity, as spelled in the synopsis. -/
  name : String
  /-- The owning subclause label. -/
  owner : String
  /-- The fully qualified Lean names that formalize the entity. -/
  decls : List String
  deriving Repr, DecidableEq

/-! ## [iostreams.base]: clause summary -/

/-- [iostreams.base] summary: the subclauses of "Iostreams base classes" in this
unit, with their paragraph counts. -/
def baseClauseSummary : List SynopsisEntry :=
  [ { name := "Header <ios> synopsis", owner := "ios.syn", decls := ["CppStd.Iostreams.Part02.iosSynopsis"] },
    { name := "Class ios_base", owner := "ios.base", decls := ["CppStd.Iostreams.Part02.IosBase.IosBase"] },
    { name := "General", owner := "ios.base.general",
      decls := ["CppStd.Iostreams.Part02.iosBaseSynopsis"] },
    { name := "Types", owner := "ios.types", decls := ["CppStd.Iostreams.Part02.iosBaseTypes"] },
    { name := "Class ios_base::failure", owner := "ios.failure", decls := ["CppStd.Iostreams.Part02.Failure"] },
    { name := "Type ios_base::fmtflags", owner := "ios.fmtflags", decls := ["CppStd.Iostreams.Part02.FmtFlags"] },
    { name := "Type ios_base::iostate", owner := "ios.iostate", decls := ["CppStd.Iostreams.Part02.Iostate"] },
    { name := "Type ios_base::openmode", owner := "ios.openmode", decls := ["CppStd.Iostreams.Part02.Openmode"] },
    { name := "Type ios_base::seekdir", owner := "ios.seekdir", decls := ["CppStd.Iostreams.Part02.SeekDir"] },
    { name := "Class ios_base::Init", owner := "ios.init", decls := ["CppStd.Iostreams.Part02.IosBase.initCtor"] },
    { name := "State functions", owner := "fmtflags.state", decls := ["CppStd.Iostreams.Part02.IosBase.setf"] },
    { name := "Functions", owner := "ios.base.locales", decls := ["CppStd.Iostreams.Part02.IosBase.imbue"] },
    { name := "Static members", owner := "ios.members.static",
      decls := ["CppStd.Iostreams.Part02.IosBase.syncWithStdio"] },
    { name := "Storage functions", owner := "ios.base.storage", decls := ["CppStd.Iostreams.Part02.IosBase.xalloc"] },
    { name := "Callbacks", owner := "ios.base.callback", decls := ["CppStd.Iostreams.Part02.IosBase.Event"] },
    { name := "Constructors and destructor", owner := "ios.base.cons", decls := ["CppStd.Iostreams.Part02.IosBase.ctor"] },
    { name := "Class template fpos", owner := "fpos", decls := ["CppStd.Iostreams.Part02.Fpos"] },
    { name := "Class template basic_ios", owner := "ios", decls := ["CppStd.Iostreams.Part02.BasicIos.BasicIos"] },
    { name := "ios_base manipulators", owner := "std.ios.manip", decls := ["CppStd.Iostreams.Part02.Manipulator"] },
    { name := "Error reporting", owner := "error.reporting", decls := ["CppStd.Iostreams.Part02.IoErrc"] } ]

#guard baseClauseSummary.length == 20
#guard baseClauseSummary.map (fun e => e.owner) ==
  ["ios.syn", "ios.base", "ios.base.general", "ios.types", "ios.failure", "ios.fmtflags", "ios.iostate",
   "ios.openmode", "ios.seekdir", "ios.init", "fmtflags.state", "ios.base.locales", "ios.members.static",
   "ios.base.storage", "ios.base.callback", "ios.base.cons", "fpos", "ios", "std.ios.manip", "error.reporting"]

/-! ## [ios.syn]: Header `<ios>` synopsis -/

/-- Kinds of synopsis entries. -/
inductive SynopsisKind where
  /-- A type alias or class template. -/
  | type
  /-- A manipulator function. -/
  | manipulator
  /-- An enumeration or function of the error-reporting machinery. -/
  | errorReporting
  deriving Repr, DecidableEq

/-- One entry of the `<ios>` synopsis. -/
structure IosSynopsisEntry where
  /-- The name. -/
  name : String
  /-- Its kind. -/
  kind : SynopsisKind
  /-- The subclause that specifies it. -/
  owner : String
  deriving Repr, DecidableEq

/-- [ios.syn]: the contents of `namespace std { ... }` in the synopsis, in order. -/
def iosSynopsis : List IosSynopsisEntry :=
  [ ⟨"streamoff", .type, "stream.types"⟩, ⟨"streamsize", .type, "stream.types"⟩,
    ⟨"fpos", .type, "fpos"⟩, ⟨"ios_base", .type, "ios.base"⟩, ⟨"basic_ios", .type, "ios"⟩ ] ++
    (FmtManip.fmtflagsManipulators.map (fun r => ⟨r.1, .manipulator, "fmtflags.manip"⟩) ++
     AdjustManip.adjustfieldManipulators (L := Nat).map (fun r : String × Manipulator Nat =>
       ⟨r.1, .manipulator, "adjustfield.manip"⟩) ++
     BaseManip.basefieldManipulators (L := Nat).map (fun r : String × Manipulator Nat =>
       ⟨r.1, .manipulator, "basefield.manip"⟩) ++
     FloatManip.floatfieldManipulators (L := Nat).map (fun r : String × Manipulator Nat =>
       ⟨r.1, .manipulator, "floatfield.manip"⟩)) ++
    [ ⟨"io_errc", .errorReporting, "error.reporting"⟩,
      ⟨"is_error_code_enum<io_errc>", .errorReporting, "error.reporting"⟩,
      ⟨"make_error_code(io_errc)", .errorReporting, "error.reporting"⟩,
      ⟨"make_error_condition(io_errc)", .errorReporting, "error.reporting"⟩,
      ⟨"iostream_category()", .errorReporting, "error.reporting"⟩ ]

#guard iosSynopsis.length == 5 + 14 + 3 + 3 + 4 + 5

/-- The synopsis declares exactly the 24 manipulators of [std.ios.manip], in
the order of the synopsis. -/
theorem iosSynopsis_manipulators :
    (iosSynopsis.filter (fun e => e.kind == .manipulator)).map (fun e => e.name) ==
  [ "boolalpha", "noboolalpha", "showbase", "noshowbase", "showpoint", "noshowpoint", "showpos", "noshowpos",
    "skipws", "noskipws", "uppercase", "nouppercase", "unitbuf", "nounitbuf", "internal", "left", "right",
    "dec", "hex", "oct", "fixed", "scientific", "hexfloat", "defaultfloat" ] := by decide

/-- Every manipulator in the synopsis is one of the formalized manipulators:
its name resolves to a function `IosBase L → IosBase L` given by the
corresponding table. -/
def manipulatorOfName (L : Type) (n : String) : Option (IosBase L → IosBase L) :=
  (FmtManip.fmtflagsManipulators.map (fun r => (r.1, if r.2.2 then Manipulator.setfManip (L := L) r.2.1
      else Manipulator.unsetfManip (L := L) r.2.1)) ++
   AdjustManip.adjustfieldManipulators (L := L) ++ BaseManip.basefieldManipulators (L := L) ++
   FloatManip.floatfieldManipulators (L := L)).lookup n

#guard (manipulatorOfName Nat "cout").isNone
#guard (manipulatorOfName Nat "left").isSome
#guard (manipulatorOfName Nat "noskipws").isSome
#guard (manipulatorOfName Nat "hexfloat").isSome
#guard (manipulatorOfName Nat "defaultfloat").isSome

theorem manipulatorOfName_left (s : IosBase Nat) :
    (manipulatorOfName Nat "left").getD id s = Manipulator.setfMaskManip FmtFlags.left FmtFlags.adjustfield s := by
  simp only [manipulatorOfName, List.lookup, Option.getD]; rfl
theorem manipulatorOfName_noskipws (s : IosBase Nat) :
    (manipulatorOfName Nat "noskipws").getD id s = Manipulator.unsetfManip FmtFlags.skipws s := by
  simp only [manipulatorOfName, List.lookup, Option.getD]; rfl
theorem manipulatorOfName_hexfloat (s : IosBase Nat) :
    (manipulatorOfName Nat "hexfloat").getD id s = FloatManip.hexfloat s := by
  simp only [manipulatorOfName, List.lookup, Option.getD]; rfl
theorem manipulatorOfName_dec (s : IosBase Nat) :
    (manipulatorOfName Nat "dec").getD id s = Manipulator.setfMaskManip FmtFlags.dec FmtFlags.basefield s := by
  simp only [manipulatorOfName, List.lookup, Option.getD]; rfl

/-! ## [ios.base.general]: class `ios_base` synopsis -/

/-- A member of `ios_base` in the synopsis of [ios.base.general], with the
subclause that gives its specification. -/
structure IosBaseMember where
  /-- The member as declared. -/
  decl : String
  /-- The owning subclause. -/
  owner : String
  deriving Repr, DecidableEq

/-- [ios.base.general] synopsis: nested types, `fmtflags` constants, `iostate`,
`openmode` and `seekdir` constants, the state functions, `getloc`/`imbue`,
`xalloc`/`iword`/`pword`, `register_callback`, the constructor/destructor and
`sync_with_stdio`. -/
def iosBaseSynopsis : List IosBaseMember :=
  [ ⟨"class failure;", "ios.failure"⟩, ⟨"using fmtflags = T1;", "ios.fmtflags"⟩,
    ⟨"static constexpr fmtflags boolalpha, dec, fixed, hex, internal, left, oct, right, scientific, showbase, showpoint, showpos, skipws, unitbuf, uppercase;", "ios.fmtflags"⟩,
    ⟨"static constexpr fmtflags adjustfield, basefield, floatfield;", "ios.fmtflags"⟩,
    ⟨"using iostate = T2;", "ios.iostate"⟩, ⟨"static constexpr iostate badbit, eofbit, failbit;", "ios.iostate"⟩,
    ⟨"static constexpr iostate goodbit;", "ios.iostate"⟩, ⟨"using openmode = T3;", "ios.openmode"⟩,
    ⟨"static constexpr openmode app, ate, binary, in, noreplace, out, trunc;", "ios.openmode"⟩,
    ⟨"using seekdir = T4;", "ios.seekdir"⟩, ⟨"static constexpr seekdir beg, cur, end;", "ios.seekdir"⟩,
    ⟨"fmtflags flags() const;", "fmtflags.state"⟩, ⟨"fmtflags flags(fmtflags fmtfl);", "fmtflags.state"⟩,
    ⟨"fmtflags setf(fmtflags fmtfl);", "fmtflags.state"⟩,
    ⟨"fmtflags setf(fmtflags fmtfl, fmtflags mask);", "fmtflags.state"⟩,
    ⟨"void unsetf(fmtflags mask);", "fmtflags.state"⟩, ⟨"streamsize precision() const;", "fmtflags.state"⟩,
    ⟨"streamsize precision(streamsize prec);", "fmtflags.state"⟩, ⟨"streamsize width() const;", "fmtflags.state"⟩,
    ⟨"streamsize width(streamsize wide);", "fmtflags.state"⟩, ⟨"locale getloc() const;", "ios.base.locales"⟩,
    ⟨"locale imbue(const locale& loc);", "ios.base.locales"⟩,
    ⟨"static int xalloc();", "ios.base.storage"⟩, ⟨"long& iword(int index);", "ios.base.storage"⟩,
    ⟨"void*& pword(int index);", "ios.base.storage"⟩,
    ⟨"using event_callback = void (*)(event, ios_base&, int index);", "ios.base.callback"⟩,
    ⟨"enum event { erase_event, imbue_event, copyfmt_event };", "ios.base.callback"⟩,
    ⟨"void register_callback(event_callback fn, int index);", "ios.base.callback"⟩,
    ⟨"ios_base();", "ios.base.cons"⟩, ⟨"virtual ~ios_base();", "ios.base.cons"⟩,
    ⟨"static bool sync_with_stdio(bool sync = true);", "ios.members.static"⟩ ]

#guard iosBaseSynopsis.length == 31

/-! ## [ios.types]: nested types of `ios_base` -/

/-- [ios.base.general]/1, [ios.types]: the member types defined by `ios_base`
(`failure`, `Init`, the three bitmask types `fmtflags`, `iostate`, `openmode` and
the enumerated type `seekdir`), each with the subclause specifying it and the
Lean declaration modeling it. -/
def iosBaseTypes : List SynopsisEntry :=
  [ { name := "ios_base::failure", owner := "ios.failure", decls := ["CppStd.Iostreams.Part02.Failure"] },
    { name := "ios_base::fmtflags", owner := "ios.fmtflags", decls := ["CppStd.Iostreams.Part02.FmtFlags"] },
    { name := "ios_base::iostate", owner := "ios.iostate", decls := ["CppStd.Iostreams.Part02.Iostate"] },
    { name := "ios_base::openmode", owner := "ios.openmode", decls := ["CppStd.Iostreams.Part02.Openmode"] },
    { name := "ios_base::seekdir", owner := "ios.seekdir", decls := ["CppStd.Iostreams.Part02.SeekDir"] },
    { name := "ios_base::Init", owner := "ios.init", decls := ["CppStd.Iostreams.Part02.IosBase.initCtor"] } ]

#guard iosBaseTypes.map (fun e => e.name) ==
  ["ios_base::failure", "ios_base::fmtflags", "ios_base::iostate", "ios_base::openmode", "ios_base::seekdir",
   "ios_base::Init"]

/-! ## [ios.overview]: class template `basic_ios` synopsis -/

/-- A member of `basic_ios` in the synopsis of [ios.overview]. -/
structure BasicIosMember where
  /-- The member as declared. -/
  decl : String
  /-- The owning subclause. -/
  owner : String
  deriving Repr, DecidableEq

/-- [ios.overview] synopsis. -/
def basicIosSynopsis : List BasicIosMember :=
  [ ⟨"using char_type = charT;", "ios.overview"⟩, ⟨"using int_type = traits::int_type;", "ios.overview"⟩,
    ⟨"using pos_type = traits::pos_type;", "ios.overview"⟩,
    ⟨"using off_type = traits::off_type;", "ios.overview"⟩,
    ⟨"using traits_type = traits;", "ios.overview"⟩,
    ⟨"explicit operator bool() const;", "iostate.flags"⟩, ⟨"bool operator!() const;", "iostate.flags"⟩,
    ⟨"iostate rdstate() const;", "iostate.flags"⟩, ⟨"void clear(iostate state = goodbit);", "iostate.flags"⟩,
    ⟨"void setstate(iostate state);", "iostate.flags"⟩, ⟨"bool good() const;", "iostate.flags"⟩,
    ⟨"bool eof() const;", "iostate.flags"⟩, ⟨"bool fail() const;", "iostate.flags"⟩,
    ⟨"bool bad() const;", "iostate.flags"⟩, ⟨"iostate exceptions() const;", "iostate.flags"⟩,
    ⟨"void exceptions(iostate except);", "iostate.flags"⟩,
    ⟨"explicit basic_ios(basic_streambuf<charT, traits>* sb);", "basic.ios.cons"⟩,
    ⟨"virtual ~basic_ios();", "basic.ios.cons"⟩,
    ⟨"basic_ostream<charT, traits>* tie() const;", "basic.ios.members"⟩,
    ⟨"basic_ostream<charT, traits>* tie(basic_ostream<charT, traits>* tiestr);", "basic.ios.members"⟩,
    ⟨"basic_streambuf<charT, traits>* rdbuf() const;", "basic.ios.members"⟩,
    ⟨"basic_streambuf<charT, traits>* rdbuf(basic_streambuf<charT, traits>* sb);", "basic.ios.members"⟩,
    ⟨"basic_ios& copyfmt(const basic_ios& rhs);", "basic.ios.members"⟩,
    ⟨"char_type fill() const;", "basic.ios.members"⟩, ⟨"char_type fill(char_type ch);", "basic.ios.members"⟩,
    ⟨"locale imbue(const locale& loc);", "basic.ios.members"⟩,
    ⟨"char narrow(char_type c, char dfault) const;", "basic.ios.members"⟩,
    ⟨"char_type widen(char c) const;", "basic.ios.members"⟩,
    ⟨"basic_ios(const basic_ios&) = delete;", "basic.ios.cons"⟩,
    ⟨"basic_ios& operator=(const basic_ios&) = delete;", "basic.ios.cons"⟩,
    ⟨"basic_ios();", "basic.ios.cons"⟩, ⟨"void init(basic_streambuf<charT, traits>* sb);", "basic.ios.cons"⟩,
    ⟨"void move(basic_ios& rhs);", "basic.ios.members"⟩,
    ⟨"void move(basic_ios&& rhs);", "basic.ios.members"⟩,
    ⟨"void swap(basic_ios& rhs) noexcept;", "basic.ios.members"⟩,
    ⟨"void set_rdbuf(basic_streambuf<charT, traits>* sb);", "basic.ios.members"⟩ ]

#guard basicIosSynopsis.length == 36

/-- The members owned by each subclause of `basic_ios`. -/
def basicIosSynopsisOwners : List String := ["ios.overview", "iostate.flags", "basic.ios.cons", "basic.ios.members"]

#guard basicIosSynopsis.all (fun m => basicIosSynopsisOwners.contains m.owner)

/-- Every owner listed in the synopsis has at least one member. -/
theorem basicIosSynopsis_owner_nonempty (o : String) (h : o ∈ basicIosSynopsisOwners) :
    ∃ m, m ∈ basicIosSynopsis ∧ m.owner = o := by
  simp only [basicIosSynopsisOwners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨⟨"using char_type = charT;", "ios.overview"⟩, by decide⟩
  · exact ⟨⟨"explicit operator bool() const;", "iostate.flags"⟩, by decide⟩
  · exact ⟨⟨"basic_ios();", "basic.ios.cons"⟩, by decide⟩
  · exact ⟨⟨"void move(basic_ios& rhs);", "basic.ios.members"⟩, by decide⟩

end CppStd.Iostreams.Part02
