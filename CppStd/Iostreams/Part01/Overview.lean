import CppStd.Iostreams.Part01.Iosfwd

/-!
# [iostream.forward.overview] Overview

Draft: `source/iostreams.tex`, lines 349–439: the base-class relationships among
the class templates of `<iosfwd>`.
-/

namespace CppStd.Iostreams.Part01

/-- One base-clause of the hierarchy described in [iostream.forward.overview]:
`derived` has direct base class `base` (a virtual base if `virtual`). -/
structure BaseEdge where
  /-- The derived class template. -/
  derived : ClassTemplate
  /-- The direct base class template. -/
  base : ClassTemplate
  /-- Whether the base is a virtual base. -/
  virtual : Bool
  deriving Repr, DecidableEq

/-- [iostream.forward.overview]/1–5: the direct base classes of the class
templates of the synopsis. -/
def edges : List BaseEdge :=
  [-- /1: basic_ios is a virtual base class for basic_istream, basic_ostream, …
   ⟨.basicIstream, .basicIos, true⟩, ⟨.basicOstream, .basicIos, true⟩,
   -- /1: … and basic_iostream is derived from both basic_istream and basic_ostream.
   ⟨.basicIostream, .basicIstream, false⟩, ⟨.basicIostream, .basicOstream, false⟩,
   -- /2
   ⟨.basicStringbuf, .basicStreambuf, false⟩, ⟨.basicFilebuf, .basicStreambuf, false⟩,
   ⟨.basicSyncbuf, .basicStreambuf, false⟩, ⟨.basicSpanbuf, .basicStreambuf, false⟩,
   -- /3
   ⟨.basicIstringstream, .basicIstream, false⟩, ⟨.basicIfstream, .basicIstream, false⟩,
   ⟨.basicIspanstream, .basicIstream, false⟩,
   -- /4
   ⟨.basicOstringstream, .basicOstream, false⟩, ⟨.basicOfstream, .basicOstream, false⟩,
   ⟨.basicOsyncstream, .basicOstream, false⟩, ⟨.basicOspanstream, .basicOstream, false⟩,
   -- /5
   ⟨.basicStringstream, .basicIostream, false⟩, ⟨.basicFstream, .basicIostream, false⟩,
   ⟨.basicSpanstream, .basicIostream, false⟩]

/-- The direct base classes of a class template. -/
def directBases (d : ClassTemplate) : List ClassTemplate :=
  (edges.filter (·.derived == d)).map (·.base)

/-- The class templates having `b` as a direct base class. -/
def directDerivedOf (b : ClassTemplate) : List ClassTemplate :=
  (edges.filter (·.base == b)).map (·.derived)

/-- `Derives n d b`: `b` is a base of `d` through a chain of at most `n`
direct base clauses. -/
def Derives : Nat → ClassTemplate → ClassTemplate → Bool
  | 0, _, _ => false
  | n + 1, d, b => (directBases d).any (· == b) || (directBases d).any (Derives n · b)

/-- More fuel never loses a derivation. -/
theorem Derives_mono {n : Nat} {d b : ClassTemplate} (h : Derives n d b = true) :
    Derives (n + 1) d b = true := by
  cases n with
  | zero => exact absurd h (by simp [Derives])
  | succ n =>
    simp only [Derives, Bool.or_eq_true, List.any_eq_true] at h
    show ((directBases d).any (· == b) || (directBases d).any (Derives (n + 1) · b)) = true
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
    rcases h with ⟨e, he, hb⟩ | ⟨e, he, hb⟩
    · exact Or.inl ⟨e, he, hb⟩
    · exact Or.inr ⟨e, he, Derives_mono hb⟩

/-- `b` is a (possibly indirect) base class of `d`: derivation with fuel 4,
which exceeds the length of every chain in `edges`. -/
def IsBaseOf (b d : ClassTemplate) : Bool := Derives 4 d b

/-- Fuel 4 suffices: with more fuel no further derivations appear. -/
theorem IsBaseOf_stable : ∀ d ∈ synopsisTemplates, ∀ b ∈ synopsisTemplates,
    Derives 4 d b = Derives 6 d b := by decide

/-- The descendants of a class template: the templates of which it is a base. -/
def descendantsOf (b : ClassTemplate) : List ClassTemplate :=
  synopsisTemplates.filter (IsBaseOf b)

-- [iostream.forward.overview]/1: `basic_ios` serves as a virtual base class for
-- `basic_istream`, `basic_ostream` and the class templates derived from them.
#guard descendantsOf .basicIos == [.basicIstream, .basicOstream, .basicIostream,
  .basicIstringstream, .basicOstringstream, .basicStringstream, .basicIspanstream, .basicOspanstream,
  .basicSpanstream, .basicIfstream, .basicOfstream, .basicFstream, .basicOsyncstream]

/-- `b` is a virtual base of `d`: some chain from `d` ends in a virtual
base clause for `b`. -/
def DerivesVirt : Nat → ClassTemplate → ClassTemplate → Bool
  | 0, _, _ => false
  | n + 1, d, b =>
    (edges.any fun e => e.derived == d && e.base == b && e.virtual) ||
    (directBases d).any (DerivesVirt n · b)

/-- `b` is a virtual base class of `d`. -/
def IsVirtualBaseOf (b d : ClassTemplate) : Bool := DerivesVirt 4 d b

-- Every descendant of `basic_ios` has it as a virtual base.
#guard (descendantsOf .basicIos).all (IsVirtualBaseOf .basicIos)

-- [iostream.forward.overview]/1: `basic_iostream` is derived from both
-- `basic_istream` and `basic_ostream`.
#guard directBases .basicIostream == [.basicIstream, .basicOstream]
#guard IsBaseOf .basicIstream .basicIostream && IsBaseOf .basicOstream .basicIostream

-- [iostream.forward.overview]/2: `basic_streambuf` is a base class for
-- `basic_stringbuf`, `basic_filebuf`, `basic_syncbuf` and `basic_spanbuf`.
#guard directDerivedOf .basicStreambuf == [.basicStringbuf, .basicFilebuf, .basicSyncbuf,
  .basicSpanbuf]
#guard descendantsOf .basicStreambuf == [.basicStringbuf, .basicSpanbuf, .basicFilebuf,
  .basicSyncbuf]

-- [iostream.forward.overview]/3: `basic_istream` is a base class for
-- `basic_istringstream`, `basic_ifstream` and `basic_ispanstream`.
#guard directDerivedOf .basicIstream == [.basicIostream, .basicIstringstream, .basicIfstream,
  .basicIspanstream]
#guard descendantsOf .basicIstream == [.basicIostream, .basicIstringstream, .basicStringstream,
  .basicIspanstream, .basicSpanstream, .basicIfstream, .basicFstream]

-- [iostream.forward.overview]/4: `basic_ostream` is a base class for
-- `basic_ostringstream`, `basic_ofstream`, `basic_osyncstream` and
-- `basic_ospanstream`.
#guard directDerivedOf .basicOstream == [.basicIostream, .basicOstringstream, .basicOfstream,
  .basicOsyncstream, .basicOspanstream]
#guard descendantsOf .basicOstream == [.basicIostream, .basicOstringstream, .basicStringstream,
  .basicOspanstream, .basicSpanstream, .basicOfstream, .basicFstream, .basicOsyncstream]

-- [iostream.forward.overview]/5: `basic_iostream` is a base class for
-- `basic_stringstream`, `basic_fstream` and `basic_spanstream`.
#guard directDerivedOf .basicIostream == [.basicStringstream, .basicFstream, .basicSpanstream]
#guard descendantsOf .basicIostream == [.basicStringstream, .basicSpanstream, .basicFstream]

/-- The derived classes named in /3 and /4 that are not themselves base classes
of others (the leaves under `b`). -/
def leavesOf (b : ClassTemplate) : List ClassTemplate :=
  (directDerivedOf b).filter fun d => directDerivedOf d == []

#guard leavesOf .basicIstream == [.basicIstringstream, .basicIfstream, .basicIspanstream]
#guard leavesOf .basicOstream == [.basicOstringstream, .basicOfstream, .basicOsyncstream,
  .basicOspanstream]

/-- The class templates outside the hierarchy: neither derived nor a base. -/
def outsideHierarchy : List ClassTemplate :=
  synopsisTemplates.filter fun d => directBases d == [] && directDerivedOf d == []

-- `char_traits`, `allocator`, the two stream buffer iterators and `fpos`
-- stand alone.
#guard outsideHierarchy == [.charTraits, .allocator, .istreambufIterator, .ostreambufIterator, .fpos]

/-- Every class template of the synopsis is either outside the hierarchy or
a descendant of `basic_ios` or of `basic_streambuf`, or one of these two roots. -/
theorem roots_cover : ∀ d ∈ synopsisTemplates, d ∈ outsideHierarchy ∨
    IsBaseOf .basicIos d = true ∨ IsBaseOf .basicStreambuf d = true ∨
    d = .basicIos ∨ d = .basicStreambuf := by decide

-- No stream class is a stream buffer class: two disjoint trees.
#guard (descendantsOf .basicIos).all fun d => !IsBaseOf .basicStreambuf d

-- The hierarchy is acyclic.
#guard synopsisTemplates.all fun d => !IsBaseOf d d

/-! ### [iostream.forward.overview]/6–9 -/

/-- An instantiation of one of the class templates above ([iostream.forward.overview]/6). -/
structure ClassInstantiation where
  /-- The class template. -/
  cls : ClassTemplate
  /-- The `charT` template argument. -/
  charT : Fundamental
  /-- The `traits` template argument. -/
  traits : Traits

/-- [iostream.forward.overview]/6 (note): the program is ill-formed if
`traits::char_type` is not the same type as `charT` ([char.traits]). -/
def ClassInstantiation.wellFormed (i : ClassInstantiation) : Prop :=
  CharTypeMatchesCharT i.traits i.charT

/-- The conformance of a program making the instantiation, given whether
`traits::char_type` matches `charT`. -/
def ClassInstantiation.conformance (isMatch : Bool) : Conformance := CharTypeRule isMatch

/-- A matching `traits::char_type` keeps the program well-formed. -/
theorem ClassInstantiation.wellFormed_of_match (i : ClassInstantiation)
    (_h : CharTypeMatchesCharT i.traits i.charT) :
    ClassInstantiation.conformance true = Conformance.wellFormed := CharTypeRule_matching

/-- A mismatching `traits::char_type` makes the program ill-formed (a
diagnostic is required). -/
theorem ClassInstantiation.illFormed_of_mismatch (i : ClassInstantiation)
    (_h : ¬ CharTypeMatchesCharT i.traits i.charT) :
    ClassInstantiation.conformance false = Conformance.illFormed := CharTypeRule_mismatch

/-- Instantiating any class template of the hierarchy with a `char_traits`
specialization is well-formed. -/
theorem ClassInstantiation.wellFormed_charTraits {I : Implementation} {X : IostreamsImpl I}
    (E : TraitsEnv I X) (d : ClassTemplate) (ch : Fundamental) :
    ({ cls := d, charT := ch, traits := E.charTraits ch } : ClassInstantiation).wellFormed :=
  E.charTraits_char_type ch

/-- [iostream.forward.overview]/7: the other `typedef-name`s designate class
template specializations for `char` or `wchar_t` types (`aliases_charT`), and
each designates a class template of the hierarchy. -/
theorem aliases_in_hierarchy : ∀ a ∈ aliases,
    a.template = .basicIos ∨ a.template = .basicStreambuf ∨
      a.template ∈ descendantsOf .basicIos ++ descendantsOf .basicStreambuf := by decide

/-- [iostream.forward.overview]/8: specializations of `fpos` are used for
specifying file position information; `streampos` and `wstreampos` position
streams specialized on `char` and `wchar_t` respectively. -/
theorem posAliases_streampos_char : ("streampos", Fundamental.char) ∈ posAliases ∧
    ("wstreampos", Fundamental.wcharT) ∈ posAliases := ⟨by decide, by decide⟩

/-- [iostream.forward.overview]/9 (note): the apparent circularity between
`streampos` and `char_traits<char>` is avoided by substituting the equivalent
type `fpos<mbstate_t>`. -/
theorem fpos_no_circularity {I : Implementation} {X : IostreamsImpl I} (E : TraitsEnv I X) :
    posAliasType E .char = E.streampos := posAliasType_streampos E

end CppStd.Iostreams.Part01
