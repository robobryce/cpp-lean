import CppStd.Core
import CppStd.Text.Part01.Locale.Syn
import CppStd.Text.Part01.Locale.Locale

/-!
# [locale.general]/3, the footnote of [locale.facet]/1, [locale.id]

- The example of [locale.general]/3: an iostream `operator<<` for a `Date`
  type that formats through `use_facet<time_put<charT, ostreambuf_iterator>>(s.getloc())`.
- The footnote of [locale.facet]/1 (the requirements on a facet class are a
  complete list) and the deleted copy operations of `locale::facet` and
  `locale::id`.
- The note of [locale.id]/2 (an initialization strategy for facet ids).
-/

namespace CppStd.Text.Part01

/-! ## [locale.general]/3: the stream model used by the example -/

/-- [ios.base.iostate]: the `iostate` of a stream as the set of its bits. -/
structure Rdstate where
  /-- `eofbit` -/
  eof : Bool := false
  /-- `failbit` -/
  fail : Bool := false
  /-- `badbit` -/
  bad : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `goodbit`: no bit set. -/
def Rdstate.good : Rdstate := {}

/-- `badbit` on its own. -/
def Rdstate.badbit : Rdstate := { bad := true }

/-- [ios.base.iostate]: `rdstate() | state`. -/
def Rdstate.or : Rdstate → Rdstate → Rdstate
  | ⟨e₁, f₁, b₁⟩, ⟨e₂, f₂, b₂⟩ => ⟨e₁ || e₂, f₁ || f₂, b₁ || b₂⟩

/-- [ios.base.state]/5: `rdstate() & exceptions()` is nonzero. -/
def Rdstate.overlaps : Rdstate → Rdstate → Bool
  | ⟨e₁, f₁, b₁⟩, ⟨e₂, f₂, b₂⟩ => (e₁ && e₂) || (f₁ && f₂) || (b₁ && b₂)

/-- `goodbit | r` is `r`. -/
theorem Rdstate.or_good_left (r : Rdstate) : Rdstate.or Rdstate.good r = r := by
  cases r with | mk e f b => simp [Rdstate.or, Rdstate.good]

/-- A state is `good()` iff no bit is set. -/
theorem Rdstate.or_self (r : Rdstate) : Rdstate.or r r = r := by
  cases r with | mk e f b => simp [Rdstate.or]

/-- The view of a `basic_ostream<charT, traits>` that the example uses:
`good()`, `fill()`, `getloc()`, `rdstate()`, `exceptions()` and its
stream buffer. -/
structure Stream (ω : Type) where
  /-- `rdstate()` -/
  rdstate : Rdstate
  /-- `fill()` -/
  fill : Char
  /-- `getloc()`: the locale imbued in the stream. -/
  getloc : Locale ω
  /-- `exceptions()`: the states whose setting throws `ios_base::failure`. -/
  exceptions : Rdstate
  /-- The stream buffer written to (`rdbuf()`). -/
  buffer : List Char
  deriving Inhabited

/-- [ios.base.state]/3: `good()` is `rdstate() == goodbit`. -/
def Stream.good (s : Stream ω) : Bool := s.rdstate = Rdstate.good

/-- [ostream.sentry]: the `sentry`'s `operator bool` is `good()` of the
stream at construction. -/
def Stream.sentryOK (s : Stream ω) : Bool := s.good

/-- [ios.base.state]/4: `setstate(state)` calls `rdstate(rdstate() | state)`. -/
def Stream.setstate (s : Stream ω) (st : Rdstate) : Stream ω :=
  { s with rdstate := s.rdstate.or st }

/-- [ios.base.state]/5: setting `st` throws `ios_base::failure` iff
`rdstate() | st` overlaps `exceptions()`. -/
def Stream.throwsFailure (s : Stream ω) (st : Rdstate) : Bool :=
  (s.rdstate.or st).overlaps s.exceptions

/-- [ios.base.state]/5: `setstate(badbit)` ("can throw") returns the stream
with `badbit` set and whether it throws. -/
def Stream.setBadBit (s : Stream ω) : Stream ω × Bool :=
  (s.setstate Rdstate.badbit, s.throwsFailure Rdstate.badbit)

/-- `badbit` is set afterwards. -/
theorem Stream.bad_setBadBit (s : Stream ω) : (s.setBadBit).1.rdstate.bad = true := by
  simp only [setBadBit, setstate, Rdstate.badbit, Rdstate.or, Bool.or_true]

/-- Adding `badbit` leaves the other bits unchanged. -/
theorem Rdstate.or_badbit_keeps (r : Rdstate) :
    (r.or Rdstate.badbit).eof = r.eof ∧ (r.or Rdstate.badbit).fail = r.fail := by
  obtain ⟨e, f, b⟩ := r
  constructor <;> simp only [Rdstate.or, Bool.or_false, Rdstate.badbit]

/-- [ios.base.state]/5: adding `badbit` to a state overlaps a mask iff the
mask contains `badbit`. -/
theorem Rdstate.overlaps_or_badbit (r ex : Rdstate) :
    (r.or Rdstate.badbit).overlaps ex = (r.overlaps ex || ex.bad) := by
  obtain ⟨e, f, b⟩ := r
  obtain ⟨e', f', b'⟩ := ex
  cases b <;> simp [Rdstate.or, Rdstate.overlaps, Rdstate.badbit]

/-- Overlap with a state with no bits is false. -/
theorem Rdstate.overlaps_good_left (r : Rdstate) : (Rdstate.good.overlaps r) = false := by
  obtain ⟨e, f, b⟩ := r
  rfl

/-- `setstate(badbit)` throws `ios_base::failure` iff the previous state or
`badbit` overlaps `exceptions()`. -/
theorem Stream.setBadBit_throws_eq (s : Stream ω) :
    (s.setBadBit).2 = (s.rdstate.overlaps s.exceptions || s.exceptions.bad) :=
  Rdstate.overlaps_or_badbit _ _

/-- For a stream with no state bits set, `setstate(badbit)` throws
`ios_base::failure` iff `badbit` is in `exceptions()`. -/
theorem Stream.setBadBit_throws_iff (s : Stream ω) (h : s.rdstate = Rdstate.good) :
    (s.setBadBit).2 = s.exceptions.bad := by
  rw [Stream.setBadBit_throws_eq, h, Rdstate.overlaps_good_left, Bool.false_or]

/-- The other bits are unchanged by `setstate(badbit)`. -/
theorem Stream.setBadBit_keeps (s : Stream ω) :
    (s.setBadBit).1.rdstate.eof = s.rdstate.eof ∧ (s.setBadBit).1.rdstate.fail = s.rdstate.fail := by
  simp only [setBadBit, setstate]
  exact Rdstate.or_badbit_keeps _

/-- [ostreambuf.iterator]: `ostreambuf_iterator<charT, traits>`, an output
iterator writing to a stream buffer; `failed()` is true when the buffer
has no put position. -/
structure OstreamBufIterator where
  /-- Characters written through the iterator. -/
  buffer : List Char
  /-- `failed()`: no put position (`sgetc()` returned eof). -/
  atEnd : Bool
  deriving DecidableEq, Repr, Inhabited

/-- [ostreambuf.iterator]: `failed()`. -/
def OstreamBufIterator.failed (i : OstreamBufIterator) : Bool := i.atEnd

/-- [locale.general]/3 (footnote): the stream is implicitly converted to an
`ostreambuf_iterator<charT, traits>` over its own buffer. -/
def Stream.toIter (s : Stream ω) : OstreamBufIterator := ⟨s.buffer, false⟩

/-- The iterator obtained from the stream writes to the stream's buffer
(footnote of [locale.general]/3). -/
theorem Stream.toIter_buffer (s : Stream ω) : s.toIter.buffer = s.buffer := rfl

/-- The stream itself has a put position, so the converted iterator is not
`failed()`. -/
theorem Stream.toIter_not_failed (s : Stream ω) : s.toIter.failed = false := rfl

/-! ## [locale.general]/3: `time_put` and the example's `operator<<` -/

/-- The `ostreamtype& s` argument of `time_put::put`: what the facet can
observe of the stream ([time.put.members]): its fill character and the name
of its locale. -/
structure StreamArg where
  /-- `s.fill()` -/
  fill : Char
  /-- `s.getloc()` (identified by its name). -/
  getloc : Option String
  deriving DecidableEq, Repr, Inhabited

/-- The `Date` class of the example of [locale.general]/3: a `Date` can
extract itself into a `tm` structure. -/
structure Date where
  /-- The `charT` of the stream the date is inserted into. -/
  charKind : CharKind
  /-- The fields `extract` writes into the `tm`. -/
  tm : Tm
  deriving DecidableEq, Repr, Inhabited

/-- `d.extract(tmbuf)`: writes the date's fields into `tmbuf`; the result
does not depend on the previous contents. -/
def Date.extract (d : Date) (_tmbuf : Tm) : Tm := d.tm

/-- [time.put.members]: the `time_put<charT, OutputIterator>::put` member:
`put(ostreamtype& s, OutIter out, charT fill, const tm* tmb, charT fmt,
charT mod = 0)` returns an output iterator. -/
structure TimePutFacet where
  /-- `put(s, out, fill, tmb, fmt, mod)`: writes the formatted date through
  `out` and returns the resulting iterator. -/
  put : StreamArg → OstreamBufIterator → Char → Tm → Char → Char → OstreamBufIterator
  deriving Inhabited

/-- The `time_put<charT>` facet of a locale: a `time_put` payload, if the
facet has that kind ([locale.general]/1: a facet is an index into the
locale's set of facets). -/
def Locale.timePut? (l : Locale (TimePutFacet)) (c : CharKind) : Option (TimePutFacet) :=
  match l.facet? (.timePut c) with
  | some (.other _ o) => some o
  | _ => none

/-- `timePut?` finds a facet exactly when `facet?` returns a `time_put`
payload. -/
theorem Locale.timePut?_eq_some {l : Locale TimePutFacet} {c : CharKind} {tp : TimePutFacet} :
    l.timePut? c = some tp ↔ ∃ t, l.facet? (.timePut c) = some (.other t tp) := by
  simp only [timePut?, Locale.facet?]
  cases lookupFacet l.facets (.timePut c) with
  | none => simp
  | some p =>
      cases p with
      | ctype t ct => simp
      | codecvt t cv => simp
      | collate t cmp => simp
      | other t o => simp

/-- [locale.general]/1, /3: in a well-formed locale a facet of type
`time_put<charT>` has a `time_put` payload. -/
theorem Locale.facet?_timePut_eq {l : Locale ω} (hw : l.WellFormed) {c : CharKind} {p : FacetPayload ω}
    (h : l.facet? (.timePut c) = some p) : ∃ o, p = .other (.timePut c) o := by
  have hm := mem_of_facet?_eq_some h
  have hi := hw.2 _ _ hm
  cases p with
  | other t' o =>
      obtain ⟨n, hn⟩ := hi.2
      have ht : t' = FacetType.timePut c := hi.1
      exact ⟨o, by rw [ht]⟩
  | ctype t' ct =>
      obtain ⟨c', hn⟩ := hi.2
      have ht : t' = FacetType.timePut c := hi.1
      rw [ht] at hn
      exact absurd hn (by simp)
  | codecvt t' cv =>
      obtain ⟨i, e, hn⟩ := hi.2
      have ht : t' = FacetType.timePut c := hi.1
      rw [ht] at hn
      exact absurd hn (by simp)
  | collate t' cmp =>
      obtain ⟨c', hn⟩ := hi.2
      have ht : t' = FacetType.timePut c := hi.1
      rw [ht] at hn
      exact absurd hn (by simp)

/-- A `time_put` facet is found by `timePut?` exactly when `has_facet` is
true for a well-formed locale. -/
theorem Locale.timePut?_eq_of_hasFacet {l : Locale (TimePutFacet)} (hw : l.WellFormed) {c : CharKind}
    (h : l.hasFacet (.timePut c) = true) : ∃ tp, l.timePut? c = some tp := by
  simp only [hasFacet, facet?] at h
  cases hl : lookupFacet l.facets (.timePut c) with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some p =>
      rw [hl] at h
      have hp := Locale.facet?_timePut_eq hw hl
      obtain ⟨o, ho⟩ := hp
      subst ho
      exact ⟨o, by simp only [timePut?, facet?, hl]⟩

/-- [locale.general]/3: the example's `operator<<`, for a stream whose
locale's facets carry `time_put` payloads: construct the `sentry`; if it is
`true`, extract the date into a `tm` and call
`use_facet<time_put<charT, ostreambuf_iterator<charT, traits>>>(s.getloc()).put(s, s, s.fill(), &tmbuf, 'x')`;
if that iterator is `failed()`, call `s.setstate(s.badbit)` (which can
throw). A missing `time_put` facet makes `use_facet` throw `bad_cast`. -/
def insertDate (s : Stream (TimePutFacet)) (d : Date) :
    Except Locale.LocaleError (Stream TimePutFacet × OstreamBufIterator) :=
  match s.sentryOK with
  | false => .ok (s, s.toIter)
  | true =>
      match s.getloc.useFacet (.timePut d.charKind) with
      | .error e => .error e
      | .ok p =>
          match p with
          | .other _ tp =>
              let r := tp.put ⟨s.fill, s.getloc.name⟩ s.toIter s.fill (d.extract default) 'x' default
              .ok (if r.failed then (s.setBadBit).1 else s, r)
          | _ => .error Locale.LocaleError.badCast

/-- [locale.general]/3: when the `sentry` is `false` nothing is formatted
and the stream is unchanged. -/
theorem insertDate_noSentry (s : Stream (TimePutFacet)) (d : Date) (h : s.sentryOK = false) :
    insertDate s d = .ok (s, s.toIter) := by
  simp only [insertDate, h]

/-- [locale.general]/3: when the locale has a `time_put` facet the example
succeeds. -/
theorem insertDate_ok_of_hasFacet {s : Stream TimePutFacet} (hw : s.getloc.WellFormed)
    {d : Date} (h : s.getloc.hasFacet (.timePut d.charKind) = true) (hs : s.sentryOK = true) :
    ∃ s' i, insertDate s d = .ok (s', i) := by
  obtain ⟨tp, htp⟩ := Locale.timePut?_eq_of_hasFacet hw h
  obtain ⟨t, hl⟩ := (Locale.timePut?_eq_some).1 htp
  simp only [insertDate, hs]
  simp only [Locale.useFacet, hl]
  exact ⟨_, _, rfl⟩

/-- [locale.general]/3 (footnote): the output iterator passed to `put` is
the stream converted to an `ostreambuf_iterator` over its buffer, and the
`fill` and `getloc` arguments are the stream's. -/
theorem insertDate_put_args {s : Stream (TimePutFacet)} {d : Date} {tp : TimePutFacet}
    (h : s.getloc.facet? (.timePut d.charKind) = some (.other (.timePut d.charKind) tp)) (hs : s.sentryOK = true)
    (hok : ∀ a i f t fm md, (tp.put a i f t fm md).failed = false) :
    ∃ i, insertDate s d = .ok (s, i) ∧
      i = tp.put ⟨s.fill, s.getloc.name⟩ s.toIter s.fill d.tm 'x' default := by
  have hu : s.getloc.useFacet (.timePut d.charKind) = .ok (.other (.timePut d.charKind) tp) := by
    simp only [Locale.useFacet, h]
  simp only [insertDate, hs, hu, Date.extract]
  simp only [hok _ _ _ _ _ _]
  exact ⟨_, rfl, rfl⟩

/-- [locale.general]/3: if `put` returns a `failed()` iterator, the stream
ends with `badbit` set. -/
theorem insertDate_failed {s : Stream (TimePutFacet)} {d : Date} {tp : TimePutFacet}
    (h : s.getloc.facet? (.timePut d.charKind) = some (.other (.timePut d.charKind) tp)) (hs : s.sentryOK = true)
    (hfail : (tp.put ⟨s.fill, s.getloc.name⟩ s.toIter s.fill d.tm 'x' default).failed = true) :
    ∃ i, insertDate s d = .ok ((s.setBadBit).1, i) ∧ (s.setBadBit).1.rdstate.bad = true := by
  have hu : s.getloc.useFacet (.timePut d.charKind) = .ok (.other (.timePut d.charKind) tp) := by
    simp only [Locale.useFacet, h]
  simp only [insertDate, hs, hu, Date.extract]
  simp only [hfail]
  exact ⟨_, rfl, Stream.bad_setBadBit s⟩

/-- [locale.general]/3: when the stream's locale has no `time_put<charT>`
facet, `use_facet` throws `bad_cast` out of `operator<<`. -/
theorem insertDate_missingFacet {s : Stream (TimePutFacet)} (d : Date)
    (h : s.getloc.hasFacet (.timePut d.charKind) = false) (hs : s.sentryOK = true) :
    insertDate s d = .error .badCast := by
  simp only [insertDate, hs]
  rw [(Locale.useFacet_throws_iff _ _).2 h]

/-- [locale.general]/3: the call `s.setstate(s.badbit)` throws
`ios_base::failure` exactly when `badbit` is in `exceptions()`. -/
theorem insertDate_failed_throws_iff {s : Stream (TimePutFacet)} {d : Date} {tp : TimePutFacet}
    (h : s.getloc.facet? (.timePut d.charKind) = some (.other (.timePut d.charKind) tp)) (hs : s.sentryOK = true)
    (hfail : (tp.put ⟨s.fill, s.getloc.name⟩ s.toIter s.fill d.tm 'x' default).failed = true) :
    (s.setBadBit).2 = s.exceptions.bad :=
  have := insertDate_failed h hs hfail
  Stream.setBadBit_throws_iff s (by exact of_decide_eq_true hs)

/-- The example with a `time_put` facet that writes the date's first field
name through the iterator: the characters reach the stream's buffer. -/
def toyTimePut : TimePutFacet where
  put _ i _ _ _ _ := { i with buffer := i.buffer ++ "Jan".toList }

/-- A date and a stream with a `time_put<char>` facet whose payload is the
toy facet. -/
def toyDate : Date := ⟨.char, ⟨["Jan"]⟩⟩

/-- [locale.general]/3: with a `time_put<char>` facet present the example
writes through the converted iterator and leaves the stream unchanged. -/
example : (insertDate ⟨Rdstate.good, ' ', ⟨[(.timePut .char, .other (.timePut .char) toyTimePut)], none⟩,
      Rdstate.good, []⟩ toyDate).map (·.2.buffer) = .ok "Jan".toList := by
  simp [insertDate, Stream.sentryOK, Stream.good, Stream.toIter, Locale.useFacet, Locale.facet?,
    Locale.lookupFacet, toyTimePut, toyDate, OstreamBufIterator.failed, Except.map]


/-! ## The footnote of [locale.facet]/1 and the deleted copy operations -/

/-- [dcl.fct.def.default], [dcl.fct.def.delete]: the status of a special
member function of a class. -/
inductive MemberStatus where
  /-- Declared by the class. -/
  | declared
  /-- `= default`. -/
  | defaulted
  /-- `= delete`. -/
  | deleted
  /-- Not declared (implicitly declared, if the rules say so). -/
  | absent
  deriving DecidableEq, Repr, Inhabited

/-- The special members named in the footnote of [locale.facet]/1. -/
structure SpecialMembers where
  /-- The default constructor. -/
  defaultCtor : MemberStatus
  /-- The copy constructor. -/
  copyCtor : MemberStatus
  /-- The copy assignment operator. -/
  copyAssign : MemberStatus
  /-- The destructor. -/
  dtor : MemberStatus
  deriving DecidableEq, Repr, Inhabited

/-- How a class is related to `locale::facet` ([locale.facet]/1). -/
inductive FacetBase where
  /-- Not derived from a facet. -/
  | unrelated
  /-- Publicly derived from another facet. -/
  | otherFacet
  /-- Derived from `locale::facet` itself. -/
  | localeFacet
  deriving DecidableEq, Repr, Inhabited

/-- [locale.facet]/1: the declarations of a class that matter for being a
facet. -/
structure FacetClassDescription where
  /-- Its base. -/
  base : FacetBase
  /-- It contains a publicly accessible declaration `static ::std::locale::id id;`. -/
  publicId : Bool
  /-- Its special members. -/
  members : SpecialMembers
  deriving DecidableEq, Repr, Inhabited

/-- [locale.facet]/1: a class is a facet if it is publicly derived from
another facet, or if it is derived from `locale::facet` and contains a
publicly accessible declaration `static ::std::locale::id id;`. -/
def isFacet (d : FacetClassDescription) : Bool :=
  match d.base with
  | .unrelated => false
  | .otherFacet => true
  | .localeFacet => d.publicId

/-- A class that is not derived from a facet is not a facet, whatever else
it declares. -/
theorem isFacet_unrelated (d : FacetClassDescription) (h : d.base = .unrelated) : isFacet d = false := by
  simp only [isFacet, h]

/-- A class publicly derived from another facet is a facet without
declaring `id` itself. -/
theorem isFacet_otherFacet (d : FacetClassDescription) (h : d.base = .otherFacet) : isFacet d = true := by
  simp only [isFacet, h]

/-- [locale.facet]/1 (footnote): the requirements listed are a complete
list. Two classes that agree on the listed requirements (base and public
`id`) are equally facets; their copy constructor, assignment, default
constructor and destructor play no role. -/
theorem isFacet_congr (d e : FacetClassDescription) (hb : d.base = e.base)
    (hi : d.publicId = e.publicId) : isFacet d = isFacet e := by
  cases d.base <;> simp only [isFacet, hb, hi]

/-- A facet class need not have any of the special members. -/
def noSpecialMembers : SpecialMembers where
  defaultCtor := .absent
  copyCtor := .absent
  copyAssign := .absent
  dtor := .absent

/-- [locale.facet]/1 (footnote): a class derived from `locale::facet` with a
public `id` and no copy constructor, assignment, default constructor or
destructor is a facet. -/
theorem isFacet_minimal : isFacet ⟨.localeFacet, true, noSpecialMembers⟩ = true := rfl

/-- A facet class may declare all special members and remains a facet
(there are no other requirements). -/
def allSpecialMembers : SpecialMembers where
  defaultCtor := .declared
  copyCtor := .declared
  copyAssign := .declared
  dtor := .declared

/-- [locale.facet]/1 (footnote): declaring extra members does not change
facet-hood. -/
theorem isFacet_allMembers : isFacet ⟨.localeFacet, true, allSpecialMembers⟩ = true := rfl

/-- [dcl.fct.def.delete]: a program that uses a deleted function is
ill-formed. -/
def useConformance (m : MemberStatus) : CppStd.Conformance :=
  if m = .deleted then .illFormed else .wellFormed

/-- Using a deleted member is ill-formed. -/
theorem useConformance_deleted : useConformance .deleted = .illFormed := by
  simp [useConformance]

/-- Using a member that is not deleted is well-formed. -/
theorem useConformance_of_ne {m : MemberStatus} (h : m ≠ .deleted) : useConformance m = .wellFormed := by
  simp only [useConformance, ite_eq_right (by simpa using h)]

/-- [locale.id] (synopsis): the special members of `locale::id`: a declared
default constructor, a deleted copy constructor and copy assignment. -/
def LocaleIdMembers : SpecialMembers where
  defaultCtor := .declared
  copyCtor := .deleted
  copyAssign := .deleted
  dtor := .absent

/-- [locale.facet] (synopsis): the special members of `locale::facet`: a
declared (protected) constructor and (virtual) destructor, and a deleted
copy constructor and copy assignment. -/
def LocaleFacetMembers : SpecialMembers where
  defaultCtor := .declared
  copyCtor := .deleted
  copyAssign := .deleted
  dtor := .declared

/-- [locale.id]: copy-constructing a `locale::id` is ill-formed. -/
theorem id_copy_illFormed : useConformance LocaleIdMembers.copyCtor = .illFormed := by
  simp only [LocaleIdMembers, useConformance_deleted]

/-- [locale.id]: assigning to a `locale::id` is ill-formed. -/
theorem id_assign_illFormed : useConformance LocaleIdMembers.copyAssign = .illFormed := by
  simp only [LocaleIdMembers, useConformance_deleted]

/-- [locale.id]: a `locale::id` can be default-constructed. -/
theorem id_default_wellFormed : useConformance LocaleIdMembers.defaultCtor = .wellFormed :=
  useConformance_of_ne (by decide)

/-- [locale.facet]: copy-constructing a `locale::facet` is ill-formed. -/
theorem facet_copy_illFormed : useConformance LocaleFacetMembers.copyCtor = .illFormed := by
  simp only [LocaleFacetMembers, useConformance_deleted]

/-- [locale.facet]: assigning to a `locale::facet` is ill-formed. -/
theorem facet_assign_illFormed : useConformance LocaleFacetMembers.copyAssign = .illFormed := by
  simp only [LocaleFacetMembers, useConformance_deleted]

/-- [dcl.fct.def.delete]: the copy operations are deleted, not merely
absent (an absent copy constructor would be implicitly declared, and the
copy would be well-formed). -/
theorem id_copy_deleted_not_absent : LocaleIdMembers.copyCtor = .deleted ∧
    LocaleIdMembers.copyCtor ≠ .absent := ⟨rfl, by decide⟩

/-! ## [locale.id]/2 (note): an initialization strategy for facet ids -/

/-- [locale.id]/2: a facet's `id` member in static storage ([basic.start.static]). -/
structure IdCell where
  /-- The value of the `id` once it has been initialized. -/
  value : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- [basic.start.static]: static storage is zero before constructors run:
an uninitialized `id` reads as zero. -/
def IdCell.zero : IdCell := ⟨none⟩

/-- The state the strategy keeps: the next id to assign. -/
structure IdRegistry where
  /-- The next id. -/
  next : Nat
  deriving DecidableEq, Repr, Inhabited

/-- [basic.start.static]: the registry starts at zero. -/
def IdRegistry.zero : IdRegistry := ⟨0⟩

/-- [locale.id]/2: the strategy: the `id` member of a facet class is
initialized the first time an instance of the facet is installed into a
locale; an already initialized `id` is left alone. -/
def initializeId (r : IdRegistry) (c : IdCell) : IdRegistry × IdCell :=
  match c.value with
  | some _ => (r, c)
  | none => (⟨r.next + 1⟩, ⟨some r.next⟩)

/-- The first installation assigns the next fresh id. -/
theorem initializeId_zero (r : IdRegistry) :
    initializeId r IdCell.zero = (⟨r.next + 1⟩, ⟨some r.next⟩) := rfl

/-- An id that has been initialized is never changed: ids remain stable
lookup indices. -/
theorem initializeId_stable (r : IdRegistry) {c : IdCell} {i : Nat} (h : c.value = some i) :
    initializeId r c = (r, c) := by
  simp only [initializeId, h]

/-- Two distinct facet classes installed for the first time get distinct ids. -/
theorem initializeId_distinct (r : IdRegistry) (c₁ c₂ : IdCell) (h₁ : c₁.value = none)
    (h₂ : c₂.value = none) :
    ((initializeId r c₁).2.value).isSome = true ∧
      ((initializeId (initializeId r c₁).1 c₂).2.value = some (r.next + 1) ∧
        (initializeId r c₁).2.value = some r.next) := by
  obtain ⟨v₁⟩ := c₁; obtain ⟨v₂⟩ := c₂
  subst h₁; subst h₂
  simp [initializeId]

/-- The strategy needs no programmed static initialization: from zeroed
storage, the ids `0`, `1`, `2` are assigned in order of first installation. -/
example : (initializeId IdRegistry.zero IdCell.zero).2 = ⟨some 0⟩ ∧
    (initializeId (initializeId IdRegistry.zero IdCell.zero).1 IdCell.zero).2 = ⟨some 1⟩ ∧
    (initializeId (initializeId (initializeId IdRegistry.zero IdCell.zero).1 IdCell.zero).1 IdCell.zero).2
      = ⟨some 2⟩ := by decide

/-- [locale.id]/2: installing an instance of a facet into a locale
initializes the facet's `id` on first installation and installs the facet. -/
def Locale.installId (l : Locale ω) (r : IdRegistry) (c : IdCell) (t : FacetType)
    (p : FacetPayload ω) : Locale ω × IdRegistry × IdCell :=
  let rc := initializeId r c
  (l.withFacet t (some p), rc.1, rc.2)

/-- [locale.id]/1, /2: after installation the facet is found through its
type, which the id identifies. -/
theorem Locale.installId_facet? (l : Locale ω) (r : IdRegistry) (c : IdCell) (t : FacetType)
    (p : FacetPayload ω) : ((l.installId r c t p).1).facet? t = some p :=
  l.withFacet_facet? t p

/-- [locale.id]/2: installing a facet whose id is not yet initialized
initializes it and advances the registry. -/
theorem Locale.installId_first (l : Locale ω) (r : IdRegistry) (t : FacetType) (p : FacetPayload ω) :
    l.installId r IdCell.zero t p = (l.withFacet t (some p), ⟨r.next + 1⟩, ⟨some r.next⟩) := by
  simp only [installId, initializeId_zero]

/-- [locale.id]/2: a facet class whose id was initialized by an earlier
installation keeps that id when another instance is installed into
another locale: the id is shared by all instances of the facet class. -/
theorem Locale.installId_again {l l' : Locale ω} {r r' : IdRegistry} {c : IdCell} {i : Nat}
    {t : FacetType} {p p' : FacetPayload ω} (h : c.value = some i) :
    (l.installId r c t p).2.2 = c ∧ (l'.installId r' c t p').2.2 = c :=
  ⟨by simp only [installId, initializeId_stable r h], by simp only [installId, initializeId_stable r' h]⟩

/-- [locale.id]/2: installing the same facet class into a second locale
with the state left by the first installation yields the same id. -/
theorem Locale.installId_sameId (l l' : Locale ω) (t : FacetType) (p p' : FacetPayload ω) :
    (l'.installId (l.installId IdRegistry.zero IdCell.zero t p).2.1
      (l.installId IdRegistry.zero IdCell.zero t p).2.2 t p').2.2.value = some 0 := by
  have h : ((l.installId IdRegistry.zero IdCell.zero t p).2.2).value = some 0 := rfl
  rw [installId, initializeId_stable _ h]
  exact h

/-- [locale.id]/2: two different facet classes installed in order from
zeroed storage get different ids. -/
theorem Locale.installId_distinct (l l' : Locale ω) (t u : FacetType) (p q : FacetPayload ω) :
    ((l.installId IdRegistry.zero IdCell.zero t p).2.2).value = some 0 ∧
      ((l'.installId (l.installId IdRegistry.zero IdCell.zero t p).2.1 IdCell.zero u q).2.2).value
        = some 1 := by
  rw [installId_first]
  simp [installId, initializeId, IdRegistry.zero, IdCell.zero]

end CppStd.Text.Part01
