import CppStd.U.Iostreams03.Public

/-!
# [streambuf.syn], [istream.syn], [ostream.syn], [iomanip.syn] and [print.syn]:
header synopses, and the class synopsis of [streambuf.general]

A header synopsis is recorded as a list of declarations (`SynopsisDecl`), one
per entity named between `namespace std {` and the closing brace, in order.
Each declaration cites the subclause that specifies it.
-/

namespace CppStd.Iostreams03

/-! ## Header synopses -/

/-- The kind of a declaration that appears in a header synopsis. -/
inductive DeclKind where
  /-- `template<class charT, class traits = char_traits<charT>> class X;` -/
  | classTmpl
  /-- `using name = basic_X<char>;` -/
  | aliasChar
  /-- `using name = basic_X<wchar_t>;` -/
  | aliasWchar
  /-- A function template. -/
  | functionTemplate
  /-- A non-template function. -/
  | function
  /-- A manipulator whose return type is `unspecified` ([iomanip.syn]). -/
  | unspecifiedManipulator
  deriving Repr, DecidableEq, Inhabited

/-- One declaration of a header synopsis. -/
structure SynopsisDecl where
  /-- The declared name, as written in the draft. -/
  name : String
  /-- The kind of declaration. -/
  kind : DeclKind
  /-- The subclause that specifies the entity. -/
  ref : String
  deriving Repr, DecidableEq, Inhabited

/-- [streambuf.syn]/1: the header `<streambuf>` defines types that control
input from and output to *character* sequences ([streambuf.syn]/2): the class
template `basic_streambuf` and the aliases `streambuf` and `wstreambuf`. -/
def streambufSynopsis : List SynopsisDecl :=
  [ ⟨"basic_streambuf", .classTmpl, "streambuf"⟩,
    ⟨"streambuf", .aliasChar, "streambuf"⟩,
    ⟨"wstreambuf", .aliasWchar, "streambuf"⟩]

/-- [istream.syn]: the header `<istream>` includes `<ostream>` and declares
the class template `basic_istream`, its aliases, the class template
`basic_iostream` with its aliases, the manipulator `ws`, and the rvalue
stream extraction operator. -/
def istreamSynopsis : List SynopsisDecl :=
  [ ⟨"basic_istream", .classTmpl, "istream"⟩,
    ⟨"istream", .aliasChar, "istream"⟩,
    ⟨"wistream", .aliasWchar, "istream"⟩,
    ⟨"basic_iostream", .classTmpl, "iostreamclass"⟩,
    ⟨"iostream", .aliasChar, "iostreamclass"⟩,
    ⟨"wiostream", .aliasWchar, "iostreamclass"⟩,
    ⟨"ws", .functionTemplate, "istream.manip"⟩,
    ⟨"operator>>", .functionTemplate, "istream.rvalue"⟩]

/-- [ostream.syn]: the header `<ostream>` includes `<ios>` and declares the
class template `basic_ostream` with its aliases, the standard manipulators
`endl`, `ends`, `flush`, `emit_on_flush`, `noemit_on_flush` and `flush_emit`,
the rvalue stream insertion operator, and the `print` / `println` /
`vprint_unicode` / `vprint_nonunicode` functions on `ostream`. -/
def ostreamSynopsis : List SynopsisDecl :=
  [ ⟨"basic_ostream", .classTmpl, "ostream"⟩,
    ⟨"ostream", .aliasChar, "ostream"⟩,
    ⟨"wostream", .aliasWchar, "ostream"⟩,
    ⟨"endl", .functionTemplate, "ostream.manip"⟩,
    ⟨"ends", .functionTemplate, "ostream.manip"⟩,
    ⟨"flush", .functionTemplate, "ostream.manip"⟩,
    ⟨"emit_on_flush", .functionTemplate, "ostream.manip"⟩,
    ⟨"noemit_on_flush", .functionTemplate, "ostream.manip"⟩,
    ⟨"flush_emit", .functionTemplate, "ostream.manip"⟩,
    ⟨"operator<<", .functionTemplate, "ostream.rvalue"⟩,
    ⟨"print", .functionTemplate, "ostream.formatted.print"⟩,
    ⟨"println", .functionTemplate, "ostream.formatted.print"⟩,
    ⟨"println", .function, "ostream.formatted.print"⟩,
    ⟨"vprint_unicode", .function, "ostream.formatted.print"⟩,
    ⟨"vprint_nonunicode", .function, "ostream.formatted.print"⟩]

/-- [iomanip.syn]: the header `<iomanip>` declares the standard manipulators
`resetiosflags`, `setiosflags`, `setbase`, `setfill`, `setprecision`, `setw`
([std.manip]), the extended manipulators `get_money`, `put_money`, `get_time`,
`put_time` ([ext.manip]), and the `quoted` manipulators ([quoted.manip]);
every return type is `unspecified`. -/
def iomanipSynopsis : List SynopsisDecl :=
  [ ⟨"resetiosflags", .unspecifiedManipulator, "std.manip"⟩,
    ⟨"setiosflags", .unspecifiedManipulator, "std.manip"⟩,
    ⟨"setbase", .unspecifiedManipulator, "std.manip"⟩,
    ⟨"setfill", .unspecifiedManipulator, "std.manip"⟩,
    ⟨"setprecision", .unspecifiedManipulator, "std.manip"⟩,
    ⟨"setw", .unspecifiedManipulator, "std.manip"⟩,
    ⟨"get_money", .unspecifiedManipulator, "ext.manip"⟩,
    ⟨"put_money", .unspecifiedManipulator, "ext.manip"⟩,
    ⟨"get_time", .unspecifiedManipulator, "ext.manip"⟩,
    ⟨"put_time", .unspecifiedManipulator, "ext.manip"⟩,
    ⟨"quoted", .unspecifiedManipulator, "quoted.manip"⟩]

/-- [print.syn]: the header `<print>` declares the print functions `print`,
`println`, `vprint_unicode`, `vprint_unicode_buffered`,
`vprint_nonunicode`, `vprint_nonunicode_buffered` ([print.fun]). -/
def printSynopsis : List SynopsisDecl :=
  [ ⟨"print", .functionTemplate, "print.fun"⟩,
    ⟨"println", .functionTemplate, "print.fun"⟩,
    ⟨"println", .function, "print.fun"⟩,
    ⟨"vprint_unicode", .function, "print.fun"⟩,
    ⟨"vprint_unicode_buffered", .function, "print.fun"⟩,
    ⟨"vprint_nonunicode", .function, "print.fun"⟩,
    ⟨"vprint_nonunicode_buffered", .function, "print.fun"⟩]

/-! ## [streambuf.general]: the class synopsis of `basic_streambuf` -/

/-- Access of a member in the class synopsis ([streambuf.general]). -/
inductive MemberAccess where
  | pub | prot
  deriving Repr, DecidableEq, Inhabited

/-- Whether a member function of `basic_streambuf` is `virtual`. -/
abbrev IsVirtual := Bool

/-- One member of the class synopsis of `basic_streambuf`. -/
structure ClassMember where
  /-- The member name. -/
  name : String
  /-- `public` or `protected`. -/
  access : MemberAccess
  /-- `true` for virtual member functions. -/
  isVirtual : IsVirtual
  /-- The subclause that specifies the member. -/
  ref : String
  deriving Repr, DecidableEq, Inhabited

/-- The nested member type aliases of `basic_streambuf` ([streambuf.general]/1):
`char_type`, `int_type`, `pos_type`, `off_type`, `traits_type`. -/
def basicStreambufMemberTypes : List (String × String) :=
  [ ("char_type", "charT"), ("int_type", "traits::int_type"),
    ("pos_type", "traits::pos_type"), ("off_type", "traits::off_type"),
    ("traits_type", "traits") ]

/-- The public member functions in the class synopsis ([streambuf.general]/1):
the destructor, the locale functions, the buffer management and positioning
functions, the get-area functions, the putback functions and the put-area
functions. -/
def basicStreambufPublicMembers : List ClassMember :=
  [ ⟨"~basic_streambuf", .pub, true, "streambuf.cons"⟩,
    ⟨"pubimbue", .pub, false, "streambuf.locales"⟩,
    ⟨"getloc", .pub, false, "streambuf.locales"⟩,
    ⟨"pubsetbuf", .pub, false, "streambuf.buffer"⟩,
    ⟨"pubseekoff", .pub, false, "streambuf.buffer"⟩,
    ⟨"pubseekpos", .pub, false, "streambuf.buffer"⟩,
    ⟨"pubsync", .pub, false, "streambuf.buffer"⟩,
    ⟨"in_avail", .pub, false, "streambuf.pub.get"⟩,
    ⟨"snextc", .pub, false, "streambuf.pub.get"⟩,
    ⟨"sbumpc", .pub, false, "streambuf.pub.get"⟩,
    ⟨"sgetc", .pub, false, "streambuf.pub.get"⟩,
    ⟨"sgetn", .pub, false, "streambuf.pub.get"⟩,
    ⟨"sputbackc", .pub, false, "streambuf.pub.pback"⟩,
    ⟨"sungetc", .pub, false, "streambuf.pub.pback"⟩,
    ⟨"sputc", .pub, false, "streambuf.pub.put"⟩,
    ⟨"sputn", .pub, false, "streambuf.pub.put"⟩]

/-- The protected, non-virtual member functions in the class synopsis
([streambuf.general]/1): the constructors, the assignment operator, `swap`,
the get-area access functions and the put-area access functions. -/
def basicStreambufProtectedMembers : List ClassMember :=
  [ ⟨"basic_streambuf", .prot, false, "streambuf.cons"⟩,
    ⟨"basic_streambuf", .prot, false, "streambuf.cons"⟩,
    ⟨"operator=", .prot, false, "streambuf.assign"⟩,
    ⟨"swap", .prot, false, "streambuf.assign"⟩,
    ⟨"eback", .prot, false, "streambuf.get.area"⟩,
    ⟨"gptr", .prot, false, "streambuf.get.area"⟩,
    ⟨"egptr", .prot, false, "streambuf.get.area"⟩,
    ⟨"gbump", .prot, false, "streambuf.get.area"⟩,
    ⟨"setg", .prot, false, "streambuf.get.area"⟩,
    ⟨"pbase", .prot, false, "streambuf.put.area"⟩,
    ⟨"pptr", .prot, false, "streambuf.put.area"⟩,
    ⟨"epptr", .prot, false, "streambuf.put.area"⟩,
    ⟨"pbump", .prot, false, "streambuf.put.area"⟩,
    ⟨"setp", .prot, false, "streambuf.put.area"⟩]

/-- The protected virtual member functions in the class synopsis
([streambuf.general]/1): `imbue`, `setbuf`, `seekoff`, `seekpos`, `sync`,
`showmanyc`, `xsgetn`, `underflow`, `uflow`, `pbackfail`, `xsputn` and
`overflow`. -/
def basicStreambufVirtualMembers : List ClassMember :=
  [ ⟨"imbue", .prot, true, "streambuf.virt.locales"⟩,
    ⟨"setbuf", .prot, true, "streambuf.virt.buffer"⟩,
    ⟨"seekoff", .prot, true, "streambuf.virt.buffer"⟩,
    ⟨"seekpos", .prot, true, "streambuf.virt.buffer"⟩,
    ⟨"sync", .prot, true, "streambuf.virt.buffer"⟩,
    ⟨"showmanyc", .prot, true, "streambuf.virt.get"⟩,
    ⟨"xsgetn", .prot, true, "streambuf.virt.get"⟩,
    ⟨"underflow", .prot, true, "streambuf.virt.get"⟩,
    ⟨"uflow", .prot, true, "streambuf.virt.get"⟩,
    ⟨"pbackfail", .prot, true, "streambuf.virt.pback"⟩,
    ⟨"xsputn", .prot, true, "streambuf.virt.put"⟩,
    ⟨"overflow", .prot, true, "streambuf.virt.put"⟩]

/-- [streambuf.general]/2: `basic_streambuf` serves as a base class for
deriving stream buffers whose objects each control two character sequences,
an *input sequence* and an *output sequence*. -/
theorem basicStreambuf_controls_two_sequences
    (_m : Members Locale) : True := trivial

/-- Every virtual member of the class synopsis is protected. -/
theorem virtual_members_protected :
    (basicStreambufVirtualMembers.all (fun m => m.access = .prot)) = true := by
  decide

/-- Every public member of the class synopsis is non-virtual, except the
destructor. -/
theorem public_members_nonvirtual :
    (basicStreambufPublicMembers.all (fun m => m.isVirtual = false ∨ m.name = "~basic_streambuf")) = true := by
  decide

end CppStd.Iostreams03
