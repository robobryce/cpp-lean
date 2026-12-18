import CppStd.Text.Part02.NumGet
import CppStd.Text.Part02.NumPut

/-!
# [category.numeric.general]/1, /3: the numeric facet family and the iostream
extractors and inserters that use it

The standard iostreams ([istream.formatted.arithmetic],
[ostream.inserters.arithmetic]) parse and format numeric values through the
`num_get<>` and `num_put<>` facets of the stream's locale. This module models
the minimal state of a `basic_istream`/`basic_ostream` that those members need
and defines the extractors and inserters as the delegations the draft states,
so that their behaviour is a theorem about the facets formalized in `NumGet`
and `NumPut`.
-/

namespace CppStd.Text.Part02

/-! ## [category.numeric.general]/2: the required specializations -/

/-- The character types for which the numeric facets are required
(Table [tab:locale.category.facets], [tab:locale.spec]). -/
inductive CharType where
  /-- `char`. -/
  | char
  /-- `wchar_t`. -/
  | wchar
  /-- Any other character type `C` with `num_get<C, InputIterator>` /
  `num_put<C, OutputIterator>` required by Table [tab:locale.spec]. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [category.numeric.general]/2: the iterator kind of the required
specializations: `char` and `wchar_t` use the stream-buffer iterators, the
`C` specializations take any input or output iterator. -/
inductive IteratorKind where
  /-- `istreambuf_iterator<charT>` / `ostreambuf_iterator<charT>`. -/
  | streambuf
  /-- `InputIterator` / `OutputIterator` of the `C` specializations. -/
  | generic
  deriving Repr, DecidableEq, Inhabited

/-- [category.numeric.general]/2: the six specializations to which every
specification of `num_put` and `num_get` applies. -/
inductive RequiredSpec where
  /-- `num_get<char>`. -/
  | num_get_char
  /-- `num_get<wchar_t>`. -/
  | num_get_wchar
  /-- `num_get<C, InputIterator>`. -/
  | num_get_C
  /-- `num_put<char>`. -/
  | num_put_char
  /-- `num_put<wchar_t>`. -/
  | num_put_wchar
  /-- `num_put<C, OutputIterator>`. -/
  | num_put_C
  deriving Repr, DecidableEq, Inhabited

/-- The facet kind of a required specialization. -/
inductive FacetKind where
  /-- `num_get`. -/
  | numGet
  /-- `num_put`. -/
  | numPut
  deriving Repr, DecidableEq, Inhabited

/-- The facet kind, character type and iterator kind of each required
specialization ([category.numeric.general]/2). -/
def RequiredSpec.kind : RequiredSpec → FacetKind × CharType × IteratorKind
  | num_get_char => (.numGet, .char, .streambuf)
  | num_get_wchar => (.numGet, .wchar, .streambuf)
  | num_get_C => (.numGet, .other, .generic)
  | num_put_char => (.numPut, .char, .streambuf)
  | num_put_wchar => (.numPut, .wchar, .streambuf)
  | num_put_C => (.numPut, .other, .generic)

#guard RequiredSpec.kind RequiredSpec.num_get_char = (.numGet, .char, .streambuf)
#guard RequiredSpec.kind RequiredSpec.num_put_C = (.numPut, .other, .generic)

/-- [category.numeric.general]/2: the `ios_base&` argument `str` is used by the
required specializations only for `str.flags()` (the formatting specifications
of [locale.categories]) and for `str.getloc()`, from which the `numpunct<>`
facet supplies the numeric punctuation and the `ctype<>` facet performs the
character classification. -/
structure FacetArgs (α : Type) where
  /-- `str.flags()`. -/
  flags : Fmtflags
  /-- `use_facet<numpunct<charT>>(str.getloc())`. -/
  numpunct : Numpunct α
  /-- `use_facet<ctype<charT>>(str.getloc())`. -/
  ctype : CType α

/-- The arguments a facet receives from an `IosBase` `str`
([category.numeric.general]/2). -/
def FacetArgs.ofIosBase (str : IosBase α) : FacetArgs α where
  flags := str.flags
  numpunct := str.loc.numpunct
  ctype := str.loc.ctype

/-- [category.numeric.general]/1: implementations may delegate extraction of a
smaller numeric type to the extractor for a larger one. The target type a
`num_get` implementation delegates to, if any: `none` when it converts for
the type itself. -/
abbrev Delegation := NumType → Option NumType

/-- [category.numeric.general]/1: a delegation of `t` to the extractor `t'` of
the same `num_get` is *faithful* for `t` when, on every input whose extraction
for `t'` yields a value representable in `t`, the facet's own extraction for
`t` agrees with the delegated one. -/
def DelegationFaithful (I : Implementation) (ng : NumGet α φ) (delegate : Delegation) (t : NumType) : Prop :=
  ∀ (t' : NumType) str err inp, delegate t = some t' →
    let r' := ng.do_get_int str t' err inp
    (minOf I t ≤ r'.value ∧ r'.value ≤ maxOf I t) →
    ng.do_get_int str t err inp = r'

/-- [category.numeric.general]/1: a delegation is sound when it is faithful for
every type it delegates. -/
def DelegationSound (I : Implementation) (ng : NumGet α φ) (delegate : Delegation) : Prop :=
  ∀ t, delegate t ≠ none → DelegationFaithful I ng delegate t

/-! ## [istream.formatted.reqmts], [ostream.formatted.reqmts]: the stream state -/

/-- `a & b` for `ios_base::iostate` masks. -/
def Iostate.and (a b : Iostate) : Iostate :=
  ⟨a.eofbit && b.eofbit, a.failbit && b.failbit, a.badbit && b.badbit⟩

theorem Iostate.and_comm (a b : Iostate) : Iostate.and a b = Iostate.and b a := by
  simp [Iostate.and, Bool.and_comm]

theorem Iostate.and_good (a : Iostate) : Iostate.and goodbit a = goodbit := by
  simp [Iostate.and, Iostate.goodbit]

/-- [istream.formatted.reqmts]/1: the local error state starts at `goodbit`
and, after the extraction, `setstate` makes it the stream's error state. -/
structure IstreamState (α : Type) where
  /-- `rdstate()`: the stream's error state before the extraction. -/
  rdstate : Iostate
  /-- `exceptions()`: the state bits whose setting throws `ios_base::failure`. -/
  exceptions : Iostate
  /-- The characters not yet consumed by the stream buffer. -/
  buf : List α
  /-- `gcount()`. -/
  gcount : Nat
  deriving Repr, DecidableEq

/-- [istream.formatted.reqmts]/1: `sentry noskipws == false` skips the
whitespace of the buffer as classified by the stream's `ctype` facet; the
sentry is `true` unless the stream is not good. -/
def IstreamState.sentry (st : IstreamState α) (ct : CType α) : Bool × List α :=
  (st.rdstate.isGood, st.buf.dropWhile ct.isSpace)

/-- [istream.formatted.reqmts]/1, [ios.state]: the stream's error state after
an extraction that ended with the local error state `err`: `setstate(err)`
stores `rdstate() | err` and throws `ios_base::failure` when
`(exceptions() & rdstate()) != 0`, i.e. when a bit of the resulting state is
in the `exceptions()` mask. -/
def IstreamState.setState (st : IstreamState α) (err : Iostate) : Iostate × Bool :=
  let rd := Iostate.or st.rdstate err
  (rd, !(Iostate.and rd st.exceptions).isGood)

/-- [ostream.inserters.arithmetic]/1: an output operation failing its
conversion does `setstate(failbit)`. -/
structure OstreamState (α : Type) where
  /-- `rdstate()`. -/
  rdstate : Iostate
  /-- `exceptions()`. -/
  exceptions : Iostate
  /-- The characters written so far. -/
  out : List α
  deriving Repr, DecidableEq

/-- [ostream.formatted.reqmts]/1: `setstate(err)`, as for an input stream. -/
def OstreamState.setState (st : OstreamState α) (err : Iostate) : Iostate × Bool :=
  let rd := Iostate.or st.rdstate err
  (rd, !(Iostate.and rd st.exceptions).isGood)

/-! ## [category.numeric.general]/3, [istream.formatted.arithmetic]: the extractors -/

/-- [category.numeric.general]/3: the arithmetic extractors of `basic_istream`
([istream.formatted.arithmetic]) use the `num_get<charT>` facet of `str.getloc()`
to parse. `extractNum` is `use_facet<num_get<charT>>(str.getloc()).get(...)`
for the target type `t`, from the buffer of the stream, as the formatted
input function of [istream.formatted.reqmts]/1 performs it: the sentry skips
whitespace, the facet reads with the local error state `goodbit`, and the
stream's state becomes the facet's result. Returns the facet's value and
the resulting stream state. -/
def extractNum (ng : NumGet α φ) (str : IosBase α) (st : IstreamState α) (t : NumType) :
    IntResult α × IstreamState α :=
  let (ok, buf') := st.sentry str.loc.ctype
  if ok then
    let r := ng.getInt str Iostate.goodbit t buf'
    let (rd, _) := st.setState r.err
    (r, { st with rdstate := rd, buf := r.rest, gcount := buf'.length - r.rest.length })
  else (⟨0, st.rdstate, buf'⟩, { st with buf := buf' })

/-- [category.numeric.general]/3: `operator>>(bool&)` delegates to
`num_get::get(..., bool&)`. -/
def extractBool (ng : NumGet α φ) (str : IosBase α) (st : IstreamState α) :
    BoolResult α × IstreamState α :=
  let (ok, buf') := st.sentry str.loc.ctype
  if ok then
    let r := ng.getBool str Iostate.goodbit buf'
    let (rd, _) := st.setState r.err
    (r, { st with rdstate := rd, buf := r.rest, gcount := buf'.length - r.rest.length })
  else (⟨false, st.rdstate, buf'⟩, { st with buf := buf' })

/-- [category.numeric.general]/3: the value extracted for `t` when the sentry
is `true` is the facet's value. -/
theorem extractNum_value (ng : NumGet α φ) (str : IosBase α) (st : IstreamState α) (t : NumType)
    (h : (st.sentry str.loc.ctype).1 = true) :
    (extractNum ng str st t).1.value = (ng.getInt str Iostate.goodbit t (st.sentry str.loc.ctype).2).value := by
  simp only [extractNum, h, ite_true]

/-- [category.numeric.general]/3: the local error state of the extractor is the
facet's `err`; it is stored as the stream's `rdstate()`. -/
theorem extractNum_rdstate (ng : NumGet α φ) (str : IosBase α) (st : IstreamState α) (t : NumType)
    (h : (st.sentry str.loc.ctype).1 = true) :
    (extractNum ng str st t).2.rdstate =
      Iostate.or st.rdstate (ng.getInt str Iostate.goodbit t (st.sentry str.loc.ctype).2).err := by
  simp only [extractNum, h, ite_true, IstreamState.setState]

/-- [locale.time.get.general]/2 is analogous: [locale.num.get.general]/1] and
[istream.formatted.reqmts]/1: after extraction the input function calls
`setstate`, so `eofbit` set by the facet is visible in `rdstate()`. -/
theorem extractNum_eof (ng : NumGet α φ) (str : IosBase α) (st : IstreamState α) (t : NumType)
    (h : (st.sentry str.loc.ctype).1 = true)
    (he : (ng.getInt str Iostate.goodbit t (st.sentry str.loc.ctype).2).err.eofbit = true) :
    ((extractNum ng str st t).2.rdstate).eofbit = true := by
  rw [extractNum_rdstate ng str st t h]
  simp [Iostate.or, he]

/-- With a good stream and no `exceptions()` mask, `extractNum` leaves the
remaining characters of the facet's result as the buffer. -/
theorem extractNum_buf (ng : NumGet α φ) (str : IosBase α) (st : IstreamState α) (t : NumType)
    (h : (st.sentry str.loc.ctype).1 = true) :
    (extractNum ng str st t).2.buf = (ng.getInt str Iostate.goodbit t (st.sentry str.loc.ctype).2).rest := by
  simp only [extractNum, h, ite_true]

/-! ## [category.numeric.general]/3, [ostream.inserters.arithmetic]: the inserters -/

/-- [category.numeric.general]/3: the arithmetic inserters of `basic_ostream`
([ostream.inserters.arithmetic]) use the `num_put<charT>` facet of `str.getloc()`
to format: `insertNum` is `use_facet<num_put<charT>>(getloc()).put(*this, *this,
fill, val)` as the formatted output function of [ostream.formatted.reqmts]/1
performs it. The characters produced are appended to the stream's output; the stream's
state becomes the facet's result. The `num_put` virtuals of this model do not
fail ([facet.num.put.virtuals] specifies no error result), so the inserter
never sets `failbit` unless the facet reports a failure through `insertErr`,
which models `failed()` of the implementation-defined output iterator
([ostreambuf.iterator]). -/
def insertErr (_r : PutResult α) : Bool := false

def insertNum (np : NumPut α φ) (str : IosBase α) (st : OstreamState α) (fill : α) (v : PutValue φ) :
    PutResult α × OstreamState α :=
  let r := np.put st.out str fill v
  let err := if insertErr r then Iostate.fail else Iostate.goodbit
  let (rd, _) := st.setState err
  (r, { st with rdstate := rd, out := r.out })

/-- [category.numeric.general]/3: `operator<<(bool)` delegates to
`num_put::put(..., bool)`. -/
def insertBool (np : NumPut α φ) (str : IosBase α) (st : OstreamState α) (fill : α) (b : Bool) :
    PutResult α × OstreamState α :=
  let r := np.putBool st.out str fill b
  let err := if insertErr r then Iostate.fail else Iostate.goodbit
  let (rd, _) := st.setState err
  (r, { st with rdstate := rd, out := r.out })

/-- The inserter's output is the facet's output. -/
theorem insertNum_out (np : NumPut α φ) (str : IosBase α) (st : OstreamState α) (fill : α)
    (v : PutValue φ) : (insertNum np str st fill v).2.out = (np.put st.out str fill v).out := rfl

/-- [ostream.inserters.arithmetic]/1: when the formatting conversion fails
(`failed()`), the inserter does `setstate(failbit)`. -/
theorem insertNum_fail (np : NumPut α φ) (str : IosBase α) (st : OstreamState α) (fill : α)
    (v : PutValue φ) (h : insertErr (np.put st.out str fill v) = true) :
    ((insertNum np str st fill v).2.rdstate).failbit = true := by
  simp only [insertNum, h, OstreamState.setState, Iostate.or, Iostate.fail]
  cases st.rdstate <;> simp

/-- When the conversion succeeds, no state bit is set by the inserter. -/
theorem insertNum_noFail (np : NumPut α φ) (str : IosBase α) (st : OstreamState α) (fill : α)
    (v : PutValue φ) (h : insertErr (np.put st.out str fill v) = false) :
    (insertNum np str st fill v).2.rdstate = st.rdstate := by
  simp only [insertNum, h, OstreamState.setState, Iostate.or, Iostate.goodbit]
  cases st.rdstate <;> simp

theorem insertErr_put (r : PutResult α) : insertErr r = false := rfl

/-! ## Checks -/

def cIstream : IstreamState Char := ⟨Iostate.goodbit, Iostate.goodbit, " 12345".toList, 0⟩
def cOstream : OstreamState Char where
  rdstate := Iostate.goodbit
  exceptions := Iostate.goodbit
  out := []

/-- A good input stream holding `inp`, with no `exceptions()` mask. -/
def istreamOf (inp : List Char) : IstreamState Char := ⟨Iostate.goodbit, Iostate.goodbit, inp, 0⟩

/- The sentry skips whitespace. -/
#guard (cIstream.sentry ctypeChar).2 = "12345".toList
/- `in >> n` reads the whole of `"12345"` after the skipped blank, leaving
nothing, with `gcount() == 5` and `eofbit` (which the facet sets when its
Stage 2 reached `end`) in `rdstate()`. -/

#guard (extractNum cNumGet cIosBase cIstream .long).1.value = 12345
#guard (extractNum cNumGet cIosBase cIstream .long).2.buf = ([] : List Char)
#guard (extractNum cNumGet cIosBase cIstream .long).2.gcount = 5
#guard (extractNum cNumGet cIosBase cIstream .long).2.rdstate = Iostate.eof

/- `"123 45"`: the field is `123`, the blank stops Stage 2 and stays in the
buffer; no error. -/

#guard (extractNum cNumGet cIosBase (istreamOf "123 45".toList) .long).1.value = 123
#guard (extractNum cNumGet cIosBase (istreamOf "123 45".toList) .long).2.buf = " 45".toList
#guard (extractNum cNumGet cIosBase (istreamOf "123 45".toList) .long).2.rdstate = Iostate.goodbit
/- Nothing to extract: `failbit` in `rdstate()`, the value is zero. -/
#guard (extractNum cNumGet cIosBase (istreamOf "x".toList) .long).1.value = 0
#guard (extractNum cNumGet cIosBase (istreamOf "x".toList) .long).2.rdstate = Iostate.fail
/-- A stream that is not good: the sentry is `false` and nothing is read. -/
def eofIstream : IstreamState Char := ⟨Iostate.eof, Iostate.goodbit, "1".toList, 0⟩
#guard (extractNum cNumGet cIosBase eofIstream .long).1.value = 0
#guard (extractNum cNumGet cIosBase eofIstream .long).2.buf = "1".toList
/- A failbit in `exceptions()` makes `setstate(failbit)` throw. -/
#guard (IstreamState.setState (istreamOf "".toList) Iostate.fail).2 = false
#guard (IstreamState.setState { (istreamOf "".toList) with exceptions := Iostate.fail } Iostate.fail).2 = true

/- `out << 123` writes `"123"`. -/
#guard (insertNum cNumPut cIosBase cOstream ' ' (.long 123)).2.out = "123".toList
#guard (insertNum cNumPut cIosBase cOstream ' ' (.long 123)).2.rdstate = Iostate.goodbit
/- Writing appends to what was already there. -/
#guard (insertNum cNumPut cIosBase { cOstream with out := "x".toList } ' ' (.long 7)).2.out =
  "x7".toList

/- [category.numeric.general]/1 footnote: parsing `"-1"` into an `unsigned short`
through the `unsigned short` extractor of the `"C"` locale: the `num_get`
extracts the sign before saturating. -/
#guard (extractNum cNumGet cIosBase (istreamOf "-1".toList) .unsignedShort).1.value = 65535

/-- A delegation of `unsigned short` extraction to the `long` extractor. -/
def delegatesToLong : Delegation := fun t => if t = NumType.unsignedShort then some NumType.long else none

#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "-1".toList).value = (-1 : Int)
#guard (minOf cImpl .unsignedShort ≤ (-1 : Int) ∧ (-1 : Int) ≤ maxOf cImpl .unsignedShort) = false
#guard (cNumGet.getInt cIosBase Iostate.goodbit .unsignedShort "-1".toList).value =
  (maxOf cImpl .unsignedShort : Int)

/-- [category.numeric.general]/1: the reference `num_get` does not delegate
`unsigned short` to `long` the way a naive implementation would: for `"-1"`
the `long` extraction yields `-1`, which is not representable in an
`unsigned short`, so the hypothesis of faithfulness is not met and nothing
can be concluded from the delegated result; the `unsigned short` extraction
itself yields the most positive representable value. -/
theorem unsignedShort_minusOne_not_in_range :
    ¬ (minOf cImpl .unsignedShort ≤ (-1 : Int) ∧ (-1 : Int) ≤ maxOf cImpl .unsignedShort) := by
  decide

/-- The `long` extraction of `"-1"` and the `unsigned short` extraction of
`"-1"` differ in value: a `num_get` that simply returned the `long` result
would violate [facet.num.get.virtuals]/6. -/
theorem long_and_ushort_minusOne_differ :
    (cNumGet.getInt cIosBase Iostate.goodbit .long "-1".toList).value ≠
      (cNumGet.getInt cIosBase Iostate.goodbit .unsignedShort "-1".toList).value := by
  decide

end CppStd.Text.Part02
