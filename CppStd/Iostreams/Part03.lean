import CppStd.Iostreams.Part03.Prelude
import CppStd.Iostreams.Part03.Sequence
import CppStd.Iostreams.Part03.Streambuf
import CppStd.Iostreams.Part03.Virtuals
import CppStd.Iostreams.Part03.Public
import CppStd.Iostreams.Part03.Synopses

/-!
# [stream.buffers] Stream buffers, and the header synopses of [iostream.format]

This unit covers lines 2870–4287 of the C++ working draft (`iostreams.tex`):
the subclauses [streambuf.syn], [streambuf.reqts], [streambuf.general],
[streambuf.cons], [streambuf.locales], [streambuf.buffer], [streambuf.pub.get],
[streambuf.pub.pback], [streambuf.pub.put], [streambuf.assign],
[streambuf.get.area], [streambuf.put.area], [streambuf.virt.locales],
[streambuf.virt.buffer], [streambuf.virt.get], [streambuf.virt.pback],
[streambuf.virt.put], and the header synopses [istream.syn], [ostream.syn],
[iomanip.syn] and [print.syn].

The formalization is spread over helper modules, each of which cites the
paragraphs it covers in its docstrings:

* `CppStd.Iostreams.Part03.Prelude`: the entities that other subclauses define
  and this clause uses — `CharTraits` ([char.traits]), `Streamsize`
  ([stream.types]), `SeekDir` ([ios.seekdir]), `OpenMode` ([ios.openmode]),
  and the `Outcome` monad used to model calls that may exit via an exception.
* `CppStd.Iostreams.Part03.Sequence`: pointers into array objects, the `Store`
  of array contents, the input/output *sequences* characterized by three
  pointers, and the constraints of [streambuf.reqts].
* `CppStd.Iostreams.Part03.Streambuf`: the members of `basic_streambuf` itself
  ([streambuf.general], [streambuf.cons], [streambuf.assign],
  [streambuf.get.area], [streambuf.put.area]).
* `CppStd.Iostreams.Part03.Virtuals`: the virtual functions of
  `basic_streambuf` ([streambuf.virt.locales], [streambuf.virt.buffer],
  [streambuf.virt.get], [streambuf.virt.pback], [streambuf.virt.put]) with
  the default behaviors the draft specifies.
* `CppStd.Iostreams.Part03.Public`: the public member functions
  ([streambuf.locales], [streambuf.buffer], [streambuf.pub.get],
  [streambuf.pub.pback], [streambuf.pub.put]).
* `CppStd.Iostreams.Part03.Synopses`: [streambuf.syn] and the four header
  synopses at the end of the range.
-/

namespace CppStd.Iostreams.Part03

open Ptr Outcome

/-! ## Conformance overview -/

/-- [streambuf.reqts]/1–3: every `basic_streambuf` keeps two sequences whose
pointers satisfy the constraints "at all times"; the requirement is stated
on the sequences of the object's members. -/
def membersRequirement (m : Members Locale) : CppStd.Requirement :=
  ⟨m.InputValid ∧ m.OutputValid, .illFormedNDR⟩

/-- The default-constructed members satisfy [streambuf.reqts]/3. -/
theorem defaultMembers_requirement_holds (gl : Locale) :
    (membersRequirement (Locale := Locale) (Members.defaultMembers gl)).holds :=
  Members.defaultMembers_valid gl

/-- [streambuf.cons]/2: after copy construction (and hence after the
copy-and-swap idiom of [streambuf.assign]) the sequences of `*this` equal
those of `rhs`. -/
theorem copyMembers_requirement_of_valid {rhs : Members Locale}
    (h : rhs.InputValid ∧ rhs.OutputValid) :
    (membersRequirement (Locale := Locale) (Members.copyMembers rhs)).holds := h

end CppStd.Iostreams.Part03
