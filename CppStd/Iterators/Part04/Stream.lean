import CppStd.Iterators.Part04.Counted

/-!
# [stream.iterators] Stream iterators

Streams and stream buffers ([input.streams], [output.streams],
[streambuf]) are owned by other subclauses; here they are objects living in an
abstract program state `W`, designated by addresses, and their operations
(`operator>>`, `operator<<`, `sgetc`, `sbumpc`, `sputc`, `rdbuf`) are
parameters.
-/

namespace CppStd.Iterators.Part04

/-- [stream.iterators]: the address of a stream or stream buffer object
(what a non-null `basic_istream*`, `basic_ostream*` or `basic_streambuf*`
holds). A null pointer is `none : Option Addr`. -/
abbrev Addr := Nat

/-- [istream.iterator.general], [ostream.iterator.general],
[istreambuf.iterator.general], [ostreambuf.iterator.general] synopses: the
member types shared by the four stream iterator templates. -/
structure StreamMemberTypes where
  iteratorCategory : CategoryType
  valueType : CppType
  differenceType : CppType
  pointer : CppType
  reference : CppType
  charType : CppType
  traitsType : CppType

/-! ## [istream.iterator] -/

/-- [istream.iterator.general] synopsis: the template arguments of
`istream_iterator<T, charT, traits, Distance>`. The defaults
(`char`, `char_traits<charT>`, `ptrdiff_t`) are supplied by `withDefaults`. -/
structure IstreamIteratorArgs where
  T : CppType
  charT : CppType
  traits : CppType
  distance : CppType

/-- [istream.iterator.general] synopsis: the default template arguments:
`charT = char`, `traits = char_traits<charT>`, `Distance = ptrdiff_t`.
`charTraits` is the `char_traits` template ([char.traits]) and `ptrdiffT`
the implementation's `ptrdiff_t` ([support.types.layout]). -/
def IstreamIteratorArgs.withDefaults (charTraits : CppType → CppType) (ptrdiffT : CppType)
    (T : CppType) (charT : Option CppType := none) (traits : Option CppType := none)
    (distance : Option CppType := none) : IstreamIteratorArgs :=
  let c := charT.getD (.fundamental .char)
  { T, charT := c, traits := traits.getD (charTraits c), distance := distance.getD ptrdiffT }

/-- [istream.iterator.general] synopsis: the member types of
`istream_iterator` (`istream_type` is `basic_istream<charT, traits>`,
represented by the stream objects of the model). -/
def IstreamIteratorArgs.memberTypes (a : IstreamIteratorArgs) : StreamMemberTypes where
  iteratorCategory := .std .input
  valueType := a.T
  differenceType := a.distance
  pointer := constPtr a.T
  reference := constLRef a.T
  charType := a.charT
  traitsType := a.traits

/-- [istream.iterator.general]/2: the requirements on `T`, and the facts
about `T` used by *Remarks* in [istream.iterator.cons]. -/
structure ValueTypeProps where
  /-- *Cpp17DefaultConstructible* ([utility.arg.requirements]). -/
  defaultConstructible : Bool
  /-- *Cpp17CopyConstructible*. -/
  copyConstructible : Bool
  /-- *Cpp17CopyAssignable*. -/
  copyAssignable : Bool
  /-- [expr.const.init]: `T()` in `auto x = T();` is a constant initializer. -/
  valueInitIsConstant : Bool
  /-- [defns.const.subexpr]: initializing `value` from `x.value` is a
  constant subexpression. -/
  copyIsConstantSubexpr : Bool
  /-- `is_nothrow_copy_constructible_v<T>`. -/
  nothrowCopyConstructible : Bool
  /-- `is_trivially_destructible_v<T>`. -/
  triviallyDestructible : Bool
  deriving Repr, DecidableEq

/-- [istream.iterator.general]/2: `T` shall meet the
*Cpp17DefaultConstructible*, *Cpp17CopyConstructible* and
*Cpp17CopyAssignable* requirements. -/
def ValueTypeProps.meetsRequirements (p : ValueTypeProps) : Bool :=
  p.defaultConstructible && p.copyConstructible && p.copyAssignable

/-- [istream.iterator.general]/2 with [res.on.functions]/2.3: instantiating
the template with a `T` that does not meet the requirements is undefined
behavior. -/
def ValueTypeProps.behavior (p : ValueTypeProps) : BehaviorClass :=
  if p.meetsRequirements then .defined else .undefined

/-- [istream.iterator.cons]/3: the default and `default_sentinel_t`
constructors are `constexpr` constructors iff `T()` is a constant
initializer. -/
def ValueTypeProps.endCtorIsConstexpr (p : ValueTypeProps) : Bool := p.valueInitIsConstant

/-- [istream.iterator.cons]/6: the copy constructor may be used in a core
constant expression iff the initialization of `value` is a constant
subexpression. -/
def ValueTypeProps.copyCtorUsableInConstantExpr (p : ValueTypeProps) : Bool :=
  p.copyIsConstantSubexpr

/-- [istream.iterator.cons]/6: the exception specification of the copy
constructor is equivalent to `is_nothrow_copy_constructible_v<T>`. -/
def ValueTypeProps.copyCtorNoexcept (p : ValueTypeProps) : Bool := p.nothrowCopyConstructible

/-- [istream.iterator.cons]/7: the destructor is trivial if
`is_trivially_destructible_v<T>` is `true`; `none`: the draft does not say. -/
def ValueTypeProps.dtorTrivial (p : ValueTypeProps) : Option Bool :=
  if p.triviallyDestructible then some true else none

/-- [istream.iterator.general] synopsis: `istream_iterator`, with the
exposition-only members `in_stream` (null: `none`) and `value`. -/
structure IstreamIterator (T : Type) where
  inStream : Option Addr
  value : T
  deriving Repr, DecidableEq

/-- [istream.formatted]: the formatted extraction `*in_stream >> value` for
the stream at an address: the new program state, the new `value`, and the
result of converting the stream to `bool` afterwards (`!fail()`,
[iostate.flags]). -/
abbrev Extract (W T : Type) := Addr → W → T → W × T × Bool

namespace IstreamIterator

variable {W T : Type}

/-- [istream.iterator.cons]/1–2: `istream_iterator()` and
`istream_iterator(default_sentinel_t)`: the end-of-stream iterator, with
`value` value-initialized (`valueInit` is `T()`). *Postconditions*:
`in_stream == nullptr`. -/
def endOfStream (valueInit : T) : IstreamIterator T := ⟨none, valueInit⟩

/-- [istream.iterator.cons]/1: the `default_sentinel_t` overload. -/
def ofDefaultSentinel (valueInit : T) (_ : DefaultSentinel) : IstreamIterator T :=
  endOfStream valueInit

/-- [istream.iterator.cons]/2: the postcondition of the end-of-stream
constructors. -/
theorem endOfStream_post (valueInit : T) (s : DefaultSentinel) :
    (endOfStream valueInit).inStream = none ∧ (ofDefaultSentinel valueInit s).inStream = none :=
  ⟨rfl, rfl⟩

/-- [istream.iterator.ops]/5–7: `operator++()`. *Preconditions*:
`in_stream != nullptr`. *Effects*:
`if (!(*in_stream >> value)) in_stream = nullptr;`. *Returns*: `*this`. -/
def preInc (ext : Extract W T) (it : IstreamIterator T) (w : W) :
    Outcome (IstreamIterator T × W) :=
  match it.inStream with
  | none => .undefined
  | some a =>
    let (w', v, good) := ext a w it.value
    .ok (⟨if good then some a else none, v⟩, w')

/-- [istream.iterator.cons]/4: `istream_iterator(istream_type& s)`:
initializes `in_stream` with `addressof(s)`, value-initializes `value`, and
then calls `operator++()`. -/
def ofStream (ext : Extract W T) (valueInit : T) (s : Addr) (w : W) : IstreamIterator T × W :=
  let (w', v, good) := ext s w valueInit
  (⟨if good then some s else none, v⟩, w')

/-- [istream.iterator.cons]/4: the stream constructor is `operator++()`
applied to the freshly initialized members. -/
theorem ofStream_eq_preInc (ext : Extract W T) (valueInit : T) (s : Addr) (w : W) :
    preInc ext ⟨some s, valueInit⟩ w = .ok (ofStream ext valueInit s w) := rfl

/-- [istream.iterator.cons]/5: the copy constructor: initializes
`in_stream` with `x.in_stream` and `value` with `x.value` (`copy` is `T`'s
copy constructor). -/
def copyCtor (copy : T → T) (x : IstreamIterator T) : IstreamIterator T :=
  ⟨x.inStream, copy x.value⟩

/-- [istream.iterator.ops]/1–2: `operator*() const`. *Preconditions*:
`in_stream != nullptr`. *Returns*: `value`. -/
def deref (it : IstreamIterator T) : Outcome T :=
  Outcome.expects (it.inStream ≠ none) it.value

/-- [istream.iterator.ops]/3–4: `operator->() const`. *Preconditions*:
`in_stream != nullptr`. *Returns*: `addressof(value)`; `addrOf` gives the
address of the `value` member of the iterator object. -/
def arrow {P : Type} (addrOf : IstreamIterator T → P) (it : IstreamIterator T) : Outcome P :=
  Outcome.expects (it.inStream ≠ none) (addrOf it)

/-- [istream.iterator.general] synopsis: `operator++(int) = default`
(with [input.iterators]: `{ auto tmp = *this; ++*this; return tmp; }`): the
copy of the old value, the new iterator and state. -/
def postInc (ext : Extract W T) (it : IstreamIterator T) (w : W) :
    Outcome (IstreamIterator T × IstreamIterator T × W) :=
  (preInc ext it w).map fun (it', w') => (it, it', w')

/-- [istream.iterator.ops]/8: `operator==(x, y)`: returns
`x.in_stream == y.in_stream`. -/
def eq (x y : IstreamIterator T) : Bool := x.inStream == y.inStream

/-- [istream.iterator.ops]/9: `operator==(i, default_sentinel_t)`: returns
`!i.in_stream`. -/
def eqDefault (i : IstreamIterator T) (_ : DefaultSentinel) : Bool := i.inStream.isNone

/-- [istream.iterator.ops]/8: equality is an equivalence relation that
ignores `value`. -/
theorem eq_equiv (x y z : IstreamIterator T) :
    eq x x = true ∧ (eq x y = eq y x) ∧ (eq x y = true → eq y z = true → eq x z = true) := by
  refine ⟨by simp [eq], ?_, ?_⟩
  · simp only [eq]; exact BEq.comm
  · simp only [eq, beq_iff_eq]; intro h1 h2; exact h1.trans h2

/-- [istream.iterator.ops]/8–9: comparing with `default_sentinel` is
comparing with the end-of-stream iterator. -/
theorem eqDefault_iff (i : IstreamIterator T) (s : DefaultSentinel) (v : T) :
    eqDefault i s = eq i (endOfStream v) := by
  cases i with | mk a _ => cases a <;> simp [eqDefault, eq, endOfStream]

/-- [istream.iterator.ops]/1,3,5,9: dereference, `->` and increment are
undefined exactly on iterators equal to the end-of-stream iterator. -/
theorem undefined_iff_end {P : Type} (ext : Extract W T) (addrOf : IstreamIterator T → P)
    (it : IstreamIterator T) (w : W) (s : DefaultSentinel) :
    (it.deref = .undefined ↔ eqDefault it s = true) ∧
    (it.arrow addrOf = .undefined ↔ eqDefault it s = true) ∧
    (preInc ext it w = .undefined ↔ eqDefault it s = true) := by
  cases it with | mk a v => cases a <;> simp [deref, arrow, preInc, eqDefault, Outcome.expects]

/-- [istream.iterator.ops]/6: after `++`, the iterator is the end-of-stream
iterator iff the extraction failed, and otherwise still refers to the same
stream. -/
theorem preInc_spec (ext : Extract W T) (it it' : IstreamIterator T) (w w' : W) (a : Addr)
    (ha : it.inStream = some a) (h : preInc ext it w = .ok (it', w')) :
    w' = (ext a w it.value).1 ∧ it'.value = (ext a w it.value).2.1 ∧
    it'.inStream = (if (ext a w it.value).2.2 then some a else none) := by
  unfold preInc at h
  rw [ha] at h
  simp only at h
  injection h with h
  injection h with h1 h2
  subst h1; subst h2
  exact ⟨rfl, rfl, rfl⟩

end IstreamIterator

/-! ## [ostream.iterator] -/

/-- [ostream.iterator.general] synopsis: the member types of
`ostream_iterator<T, charT, traits>`; `ptrdiffT` is `ptrdiff_t`. -/
def ostreamIteratorMemberTypes (ptrdiffT charT traits : CppType) : StreamMemberTypes where
  iteratorCategory := .std .output
  valueType := voidT
  differenceType := ptrdiffT
  pointer := voidT
  reference := voidT
  charType := charT
  traitsType := traits

/-- [ostream.iterator.general] synopsis: `ostream_iterator`, with the
exposition-only members `out_stream` and `delim`. `D` is the type of
non-null `const charT*` values; [ostream.iterator.general]/1: when the
iterator was constructed with a `charT*`, that *delimiter string* is `delim`. -/
structure OstreamIterator (D : Type) where
  outStream : Addr
  delim : Option D
  deriving Repr, DecidableEq

/-- [ostream.formatted]: the inserters used by `ostream_iterator`:
`*out_stream << value` and `*out_stream << delim`, as effects on the program
state. -/
structure Inserters (W T D : Type) where
  insertValue : Addr → T → W → W
  insertDelim : Addr → D → W → W

namespace OstreamIterator

variable {W T D : Type}

/-- [ostream.iterator.cons.des]/1: `ostream_iterator(ostream_type& s)`:
initializes `out_stream` with `addressof(s)` and `delim` with `nullptr`. -/
def ofStream (s : Addr) : OstreamIterator D := ⟨s, none⟩

/-- [ostream.iterator.cons.des]/2: `ostream_iterator(ostream_type& s,
const charT* delimiter)`: initializes `out_stream` with `addressof(s)` and
`delim` with `delimiter` (which may be null). -/
def ofStreamDelim (s : Addr) (delimiter : Option D) : OstreamIterator D := ⟨s, delimiter⟩

/-- [ostream.iterator.ops]/1: `operator=(const T& value)`: as if by
`*out_stream << value; if (delim) *out_stream << delim; return *this;`. -/
def assign (ins : Inserters W T D) (it : OstreamIterator D) (value : T) (w : W) :
    OstreamIterator D × W :=
  let w₁ := ins.insertValue it.outStream value w
  (it, match it.delim with
       | some d => ins.insertDelim it.outStream d w₁
       | none => w₁)

/-- [ostream.iterator.ops]/2: `operator*()` returns `*this`. -/
def deref (it : OstreamIterator D) : OstreamIterator D := it

/-- [ostream.iterator.ops]/3: `operator++()` returns `*this`. -/
def preInc (it : OstreamIterator D) : OstreamIterator D := it

/-- [ostream.iterator.ops]/3: `operator++(int)` returns `*this`. -/
def postInc (it : OstreamIterator D) : OstreamIterator D := it

/-- [ostream.iterator.general]/1: the output-iterator idiom `*it++ = v`
writes `v`, and then the delimiter string if there is one; the iterator
itself never changes. -/
theorem write_spec (ins : Inserters W T D) (it : OstreamIterator D) (v : T) (w : W) :
    (assign ins it.postInc.deref v w).1 = it ∧
    (assign ins (ofStream it.outStream) v w).2 = ins.insertValue it.outStream v w ∧
    ∀ d, (assign ins (ofStreamDelim it.outStream (some d)) v w).2 =
      ins.insertDelim it.outStream d (ins.insertValue it.outStream v w) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- [ostream.iterator.general]/1: writing successive elements: the effect
of `*it++ = v` for each `v` of a list, in order. -/
def writeAll (ins : Inserters W T D) (it : OstreamIterator D) : List T → W → W
  | [], w => w
  | v :: vs, w => writeAll ins it vs (assign ins it v w).2

end OstreamIterator

/-! ## [istreambuf.iterator] -/

/-- [char.traits.require], [streambuf.pub.get]: what `istreambuf_iterator`
and `ostreambuf_iterator` use of `traits` and of `basic_streambuf<charT,
traits>` objects living in the program state `W`: `C` is `charT`, `N` is
`traits::int_type`. -/
structure StreambufOps (W C N : Type) where
  /-- `traits::eof()`. -/
  eof : N
  /-- `traits::to_char_type`. -/
  toChar : N → C
  /-- `sb->sgetc()`: the result and the state afterwards (it may call
  `underflow()`). -/
  sgetc : Addr → W → N × W
  /-- `sb->sbumpc()`. -/
  sbumpc : Addr → W → N × W
  /-- `sb->sputc(c)`. -/
  sputc : Addr → C → W → N × W
  /-- `s.rdbuf()` for the stream at an address ([basic.ios.members]); `none`
  is a null pointer. -/
  rdbuf : Addr → W → Option Addr

/-- [istreambuf.iterator.general] synopsis: the member types of
`istreambuf_iterator<charT, traits>`. `pointer` is unspecified, hence a
parameter; `offType`/`intType` are `traits::off_type`/`traits::int_type`. -/
structure IstreambufMemberTypes extends StreamMemberTypes where
  intType : CppType

/-- [istreambuf.iterator.general] synopsis: the member types. -/
def istreambufIteratorMemberTypes (charT traits offType intType unspecPointer : CppType) :
    IstreambufMemberTypes where
  iteratorCategory := .std .input
  valueType := charT
  differenceType := offType
  pointer := unspecPointer
  reference := charT
  charType := charT
  traitsType := traits
  intType := intType

/-- [istreambuf.iterator.general]/1: properties an implementation's
specializations of `istreambuf_iterator` shall have. -/
structure IstreambufSpecialization where
  trivialCopyCtor : Bool
  constexprDefaultCtor : Bool
  trivialDtor : Bool
  deriving Repr, DecidableEq

/-- [istreambuf.iterator.general]/1: all specializations shall have a
trivial copy constructor, a `constexpr` default constructor and a trivial
destructor. -/
def IstreambufSpecialization.conforming (s : IstreambufSpecialization) : Bool :=
  s.trivialCopyCtor && s.constexprDefaultCtor && s.trivialDtor

/-- [istreambuf.iterator.general] synopsis: `istreambuf_iterator`, with the
exposition-only member `sbuf_` (null: `none`). -/
structure IstreambufIterator where
  sbuf : Option Addr
  deriving Repr, DecidableEq

/-- [istreambuf.iterator.proxy]/1: the exposition-only class *proxy*, the
return value of the post-increment operator: it keeps the character pointed
to by the previous value of the iterator (`keep_`) and the stream buffer
(`sbuf_`). -/
structure IstreambufProxy (C : Type) where
  keep : C
  sbuf : Option Addr
  deriving Repr, DecidableEq

/-- [istreambuf.iterator.proxy] synopsis: `charT operator*() { return
keep_; }`. -/
def IstreambufProxy.deref {C : Type} (p : IstreambufProxy C) : C := p.keep

namespace IstreambufIterator

variable {W C N : Type}

/-- [istreambuf.iterator.cons]/2: `istreambuf_iterator() noexcept` and
`istreambuf_iterator(default_sentinel_t) noexcept`: initializes `sbuf_` with
`nullptr`. -/
def endOfStream : IstreambufIterator := ⟨none⟩

/-- [istreambuf.iterator.cons]/2: the `default_sentinel_t` overload. -/
def ofDefaultSentinel (_ : DefaultSentinel) : IstreambufIterator := endOfStream

/-- [istreambuf.iterator.cons]/3: `istreambuf_iterator(istream_type& s)
noexcept`: initializes `sbuf_` with `s.rdbuf()`. -/
def ofStream (ops : StreambufOps W C N) (s : Addr) (w : W) : IstreambufIterator :=
  ⟨ops.rdbuf s w⟩

/-- [istreambuf.iterator.cons]/4: `istreambuf_iterator(streambuf_type* s)
noexcept`: initializes `sbuf_` with `s`; [istreambuf.iterator.general]/1:
`istreambuf_iterator(nullptr)` is `ofStreambuf none`. -/
def ofStreambuf (s : Option Addr) : IstreambufIterator := ⟨s⟩

/-- [istreambuf.iterator.cons]/5: `istreambuf_iterator(const proxy& p)
noexcept`: initializes `sbuf_` with `p.sbuf_`. -/
def ofProxy (p : IstreambufProxy C) : IstreambufIterator := ⟨p.sbuf⟩

/-- [istreambuf.iterator.cons]/1: a constructor constructs an
end-of-stream iterator iff `sbuf_` is initialized with a null pointer value. -/
def constructedAtEnd (it : IstreambufIterator) : Bool := it.sbuf.isNone

/-- [istreambuf.iterator.cons]/1, [istreambuf.iterator.general]/1: the
default constructor, the sentinel constructor and
`istreambuf_iterator(nullptr)` construct end-of-stream iterators; the
pointer and proxy constructors do so iff their argument's pointer is null. -/
theorem constructedAtEnd_spec (s : Option Addr) (p : IstreambufProxy C) (d : DefaultSentinel) :
    constructedAtEnd endOfStream = true ∧ constructedAtEnd (ofDefaultSentinel d) = true ∧
    constructedAtEnd (ofStreambuf none) = true ∧
    (constructedAtEnd (ofStreambuf s) = true ↔ s = none) ∧
    (constructedAtEnd (ofProxy p) = true ↔ p.sbuf = none) := by
  simp [constructedAtEnd, endOfStream, ofDefaultSentinel, ofStreambuf, ofProxy]

/-- [istreambuf.iterator.general]/1: whether the iterator is at
end-of-stream in state `w`: it was constructed as an end-of-stream iterator,
or the end of stream is reached, i.e. `sgetc()` returns `traits::eof()`. -/
def atEnd [DecidableEq N] (ops : StreambufOps W C N) (it : IstreambufIterator) (w : W) : Bool :=
  match it.sbuf with
  | none => true
  | some a => (ops.sgetc a w).1 == ops.eof

/-- [istreambuf.iterator.ops]/1, [istreambuf.iterator.general]/2:
`operator*() const`: the character obtained via `sbuf_->sgetc()`; the result
on an end-of-stream iterator is undefined, for any other iterator value a
`char_type` value is returned. Also yields the state after `sgetc()`. -/
def deref [DecidableEq N] (ops : StreambufOps W C N) (it : IstreambufIterator) (w : W) :
    Outcome (C × W) :=
  match it.sbuf with
  | none => .undefined
  | some a =>
    let (n, w') := ops.sgetc a w
    if n = ops.eof then .undefined else .ok (ops.toChar n, w')

/-- [istreambuf.iterator.ops]/2–3: `operator++()`: as if by
`sbuf_->sbumpc()`; returns `*this`. Calling a member through a null `sbuf_`
is undefined ([expr.ref]). -/
def preInc (ops : StreambufOps W C N) (it : IstreambufIterator) (w : W) :
    Outcome (IstreambufIterator × W) :=
  match it.sbuf with
  | none => .undefined
  | some a => .ok (it, (ops.sbumpc a w).2)

/-- [istreambuf.iterator.ops]/4: `operator++(int)`: returns
`proxy(sbuf_->sbumpc(), sbuf_)`. -/
def postInc (ops : StreambufOps W C N) (it : IstreambufIterator) (w : W) :
    Outcome (IstreambufProxy C × W) :=
  match it.sbuf with
  | none => .undefined
  | some a =>
    let (n, w') := ops.sbumpc a w
    .ok (⟨ops.toChar n, it.sbuf⟩, w')

/-- [istreambuf.iterator.ops]/5: `equal(b)`: `true` iff both iterators are
at end-of-stream or neither is, regardless of what `streambuf` object they
use. -/
def equal [DecidableEq N] (ops : StreambufOps W C N) (a b : IstreambufIterator) (w : W) : Bool :=
  atEnd ops a w == atEnd ops b w

/-- [istreambuf.iterator.ops]/6: `operator==(a, b)`: returns `a.equal(b)`. -/
def eq [DecidableEq N] (ops : StreambufOps W C N) (a b : IstreambufIterator) (w : W) : Bool :=
  equal ops a b w

/-- [istreambuf.iterator.ops]/7: `operator==(i, default_sentinel_t s)`:
returns `i.equal(s)`, where `s` converts to an iterator by the
`default_sentinel_t` constructor. -/
def eqDefault [DecidableEq N] (ops : StreambufOps W C N) (i : IstreambufIterator)
    (s : DefaultSentinel) (w : W) : Bool := equal ops i (ofDefaultSentinel s) w

/-- [istreambuf.iterator.ops]/7: an iterator equals `default_sentinel` iff
it is at end-of-stream. -/
theorem eqDefault_iff [DecidableEq N] (ops : StreambufOps W C N) (i : IstreambufIterator)
    (s : DefaultSentinel) (w : W) : eqDefault ops i s w = atEnd ops i w := by
  simp [eqDefault, equal, ofDefaultSentinel, endOfStream, atEnd]

/-- [istreambuf.iterator.ops]/5: `equal` is an equivalence relation in each
state. -/
theorem equal_equiv [DecidableEq N] (ops : StreambufOps W C N) (a b c : IstreambufIterator)
    (w : W) : equal ops a a w = true ∧ (equal ops a b w = equal ops b a w) ∧
      (equal ops a b w = true → equal ops b c w = true → equal ops a c w = true) := by
  refine ⟨by simp [equal], ?_, ?_⟩
  · simp only [equal]; exact BEq.comm
  · simp only [equal, beq_iff_eq]; intro h1 h2; exact h1.trans h2

/-- [istreambuf.iterator.ops]/5: iterators on different stream buffers
compare equal when neither is at end-of-stream. -/
theorem equal_regardless [DecidableEq N] (ops : StreambufOps W C N) (a b : IstreambufIterator)
    (w : W) (ha : atEnd ops a w = false) (hb : atEnd ops b w = false) :
    equal ops a b w = true := by simp [equal, ha, hb]

/-- [istreambuf.iterator.general]/2: `operator*` is undefined exactly on
iterators at end-of-stream. -/
theorem deref_undefined_iff [DecidableEq N] (ops : StreambufOps W C N) (it : IstreambufIterator)
    (w : W) : deref ops it w = .undefined ↔ atEnd ops it w = true := by
  cases it with
  | mk s =>
    cases s with
    | none => simp [deref, atEnd]
    | some a =>
      simp only [deref, atEnd]
      by_cases h : (ops.sgetc a w).1 = ops.eof <;> simp [h]

/-- [istreambuf.iterator.proxy]/1, [istreambuf.iterator.ops]/4: the proxy
returned by `it++` keeps the character consumed by `sbumpc()` and refers to
the same stream buffer, so converting it back gives the iterator. -/
theorem postInc_proxy (ops : StreambufOps W C N) (it : IstreambufIterator) (w w' : W)
    (p : IstreambufProxy C) (h : postInc ops it w = .ok (p, w')) :
    ofProxy p = it ∧ ∃ a, it.sbuf = some a ∧ p.deref = ops.toChar (ops.sbumpc a w).1 ∧
      w' = (ops.sbumpc a w).2 := by
  cases it with
  | mk s =>
    cases s with
    | none => simp [postInc] at h
    | some a =>
      simp only [postInc] at h
      injection h with h
      injection h with h1 h2
      subst h1; subst h2
      exact ⟨rfl, a, rfl, rfl, rfl⟩

end IstreambufIterator

/-! ## [ostreambuf.iterator] -/

/-- [ostreambuf.iterator.general] synopsis: the member types of
`ostreambuf_iterator<charT, traits>`. -/
def ostreambufIteratorMemberTypes (ptrdiffT charT traits : CppType) : StreamMemberTypes :=
  ostreamIteratorMemberTypes ptrdiffT charT traits

/-- [ostreambuf.iterator.general] synopsis: `ostreambuf_iterator`, with the
exposition-only member `sbuf_` (never null, by the constructors'
preconditions). [ostreambuf.iter.ops]/5 makes the history of `operator=`
calls observable through `failed()`; `failedFlag` is that history. -/
structure OstreambufIterator where
  sbuf : Addr
  failedFlag : Bool
  deriving Repr, DecidableEq

namespace OstreambufIterator

variable {W C N : Type}

/-- [ostreambuf.iter.cons]/3–4: `ostreambuf_iterator(streambuf_type* s)
noexcept`. *Preconditions*: `s` is not a null pointer. *Effects*:
initializes `sbuf_` with `s`. -/
def ofStreambuf : Option Addr → Outcome OstreambufIterator
  | none => .undefined
  | some a => .ok ⟨a, false⟩

/-- [ostreambuf.iter.cons]/1–2: `ostreambuf_iterator(ostream_type& s)
noexcept`. *Preconditions*: `s.rdbuf()` is not a null pointer. *Effects*:
initializes `sbuf_` with `s.rdbuf()`. -/
def ofStream (ops : StreambufOps W C N) (s : Addr) (w : W) : Outcome OstreambufIterator :=
  ofStreambuf (ops.rdbuf s w)

/-- [ostreambuf.iter.ops]/5: `failed() const noexcept`: `true` iff in any
prior use of `operator=` the call to `sbuf_->sputc()` returned
`traits::eof()`. -/
def failed (it : OstreambufIterator) : Bool := it.failedFlag

/-- [ostreambuf.iter.ops]/1–2: `operator=(charT c)`: if `failed()` yields
`false`, calls `sbuf_->sputc(c)`; otherwise has no effect. Returns `*this`. -/
def assign [DecidableEq N] (ops : StreambufOps W C N) (it : OstreambufIterator) (c : C) (w : W) :
    OstreambufIterator × W :=
  if it.failed then (it, w)
  else
    let (n, w') := ops.sputc it.sbuf c w
    (⟨it.sbuf, n == ops.eof⟩, w')

/-- [ostreambuf.iter.ops]/3: `operator*()` returns `*this`. -/
def deref (it : OstreambufIterator) : OstreambufIterator := it

/-- [ostreambuf.iter.ops]/4: `operator++()` returns `*this`. -/
def preInc (it : OstreambufIterator) : OstreambufIterator := it

/-- [ostreambuf.iter.ops]/4: `operator++(int)` returns `*this`. -/
def postInc (it : OstreambufIterator) : OstreambufIterator := it

/-- [ostreambuf.iterator.general]/1: writing successive characters: the
iterator and state after `*it++ = c` for each character in order. -/
def writeAll [DecidableEq N] (ops : StreambufOps W C N) :
    OstreambufIterator → List C → W → OstreambufIterator × W
  | it, [], w => (it, w)
  | it, c :: cs, w =>
    let (it', w') := assign ops it.postInc.deref c w
    writeAll ops it' cs w'

/-- [ostreambuf.iter.cons]/2,4, [ostreambuf.iter.ops]/5: a freshly
constructed iterator has not failed. -/
theorem ofStreambuf_not_failed (s : Option Addr) (it : OstreambufIterator)
    (h : ofStreambuf s = .ok it) : it.failed = false ∧ s = some it.sbuf := by
  cases s with
  | none => cases h
  | some a => injection h with h; subst h; exact ⟨rfl, rfl⟩

/-- [ostreambuf.iter.ops]/1: once failed, assignment has no effect. -/
theorem assign_failed [DecidableEq N] (ops : StreambufOps W C N) (it : OstreambufIterator)
    (c : C) (w : W) (h : it.failed = true) : assign ops it c w = (it, w) := by
  simp [assign, h]

/-- [ostreambuf.iter.ops]/1,5: for an iterator that has not failed,
assignment calls `sputc(c)` and `failed()` afterwards reports whether that
call returned `eof`. -/
theorem assign_ok [DecidableEq N] (ops : StreambufOps W C N) (it : OstreambufIterator)
    (c : C) (w : W) (h : it.failed = false) :
    (assign ops it c w).2 = (ops.sputc it.sbuf c w).2 ∧
    ((assign ops it c w).1.failed = true ↔ (ops.sputc it.sbuf c w).1 = ops.eof) ∧
    (assign ops it c w).1.sbuf = it.sbuf := by
  have h' : it.failedFlag = false := h
  simp [assign, failed, h']

/-- [ostreambuf.iter.ops]/1,5: failure is sticky: once `failed()` is
`true`, writing any further characters changes neither the iterator nor the
state. -/
theorem writeAll_failed [DecidableEq N] (ops : StreambufOps W C N) (it : OstreambufIterator)
    (cs : List C) (w : W) (h : it.failed = true) : writeAll ops it cs w = (it, w) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have : assign ops it c w = (it, w) := assign_failed ops it c w h
    simp [writeAll, postInc, deref, this, ih]

end OstreambufIterator

/-! ## Examples -/

/-- A toy program state: the tokens still to be read from an input stream
(`none` is a token that fails to parse) and the strings written to an output
stream. -/
structure ToyIO where
  input : List (Option Nat)
  output : List String
  deriving Repr, DecidableEq

/-- `operator>>` for the toy input stream: fails at end of input or on a
malformed token, leaving the value unchanged. -/
def toyExtract : Extract ToyIO Nat := fun _ w v =>
  match w.input with
  | some n :: rest => ({ w with input := rest }, n, true)
  | _ :: rest => ({ w with input := rest }, v, false)
  | [] => (w, v, false)

/-- `operator<<` for the toy output stream. -/
def toyInserters : Inserters ToyIO Nat String where
  insertValue := fun _ v w => { w with output := w.output ++ [toString v] }
  insertDelim := fun _ d w => { w with output := w.output ++ [d] }

/-- [partial.sum] `partial_sum(first, last, result)` over
`istream_iterator`s and an `ostream_iterator`, as used in the example of
[stream.iterators.general]/1; `fuel` bounds the number of loop iterations. -/
def toyPartialSum (out : OstreamIterator String) :
    Nat → Nat → IstreamIterator Nat → IstreamIterator Nat → ToyIO → ToyIO
  | 0, _, _, _, w => w
  | fuel + 1, acc, first, last, w =>
    if IstreamIterator.eq first last then w
    else
      match first.deref with
      | .ok v =>
        let acc' := acc + v
        let w₁ := (OstreamIterator.assign toyInserters out.postInc.deref acc' w).2
        match IstreamIterator.preInc toyExtract first w₁ with
        | .ok (first', w₂) => toyPartialSum out fuel acc' first' last w₂
        | _ => w₁
      | _ => w

-- [stream.iterators.general]/1 (example): reads numbers from `cin` and
-- prints the partial sums onto `cout`, each followed by "\n".
#guard
  let w₀ : ToyIO := ⟨[some 1, some 2, some 3, some 4], []⟩
  let (first, w₁) := IstreamIterator.ofStream toyExtract 0 0 w₀
  (toyPartialSum (OstreamIterator.ofStreamDelim 1 (some "\n")) 100 0 first
    (IstreamIterator.endOfStream 0) w₁).output == ["1", "\n", "3", "\n", "6", "\n", "10", "\n"]

-- [istream.iterator.cons]/4, [istream.iterator.ops]/6: constructing from
-- an empty or malformed stream gives the end-of-stream iterator.
#guard (IstreamIterator.ofStream toyExtract 0 0 ⟨[], []⟩).1.eqDefault .defaultSentinel
#guard (IstreamIterator.ofStream toyExtract 0 0 ⟨[none, some 1], []⟩).1.eqDefault .defaultSentinel
#guard !(IstreamIterator.ofStream toyExtract 0 0 ⟨[some 7], []⟩).1.eqDefault .defaultSentinel
#guard (IstreamIterator.ofStream toyExtract 0 0 ⟨[some 7], []⟩).1.deref == .ok 7
#guard (IstreamIterator.endOfStream 0).deref == (.undefined : Outcome Nat)

/-- A toy stream buffer state: the get area still to be read and a put area
of bounded capacity. `int_type` is `Option Char` with `eof = none`. -/
structure ToyBuf where
  get : List Char
  put : List Char
  capacity : Nat
  deriving Repr, DecidableEq

/-- The `basic_streambuf` operations for `ToyBuf` (a single buffer, at
every address). -/
def toyBufOps : StreambufOps ToyBuf Char (Option Char) where
  eof := none
  toChar := fun n => n.getD '\x00'
  sgetc := fun _ w => (w.get.head?, w)
  sbumpc := fun _ w => (w.get.head?, { w with get := w.get.tail })
  sputc := fun _ c w =>
    if w.put.length < w.capacity then (some c, { w with put := w.put ++ [c] }) else (none, w)
  rdbuf := fun a _ => some a

/-- Copy from `[first, default_sentinel)` to an `ostreambuf_iterator`
([alg.copy]); `fuel` bounds the number of loop iterations. -/
def toyCopy : Nat → IstreambufIterator → OstreambufIterator → ToyBuf → OstreambufIterator × ToyBuf
  | 0, _, out, w => (out, w)
  | fuel + 1, first, out, w =>
    if first.eqDefault toyBufOps .defaultSentinel w then (out, w)
    else
      match first.deref toyBufOps w with
      | .ok (c, w₁) =>
        let (out', w₂) := out.postInc.deref.assign toyBufOps c w₁
        match first.preInc toyBufOps w₂ with
        | .ok (first', w₃) => toyCopy fuel first' out' w₃
        | _ => (out', w₂)
      | _ => (out, w)

-- [istreambuf.iterator.general]/1, [ostreambuf.iterator.general]/1:
-- copying characters from one buffer to another.
#guard (toyCopy 100 (.ofStreambuf (some 0)) ⟨1, false⟩ ⟨"abc".toList, [], 10⟩)
  == (⟨1, false⟩, ⟨[], "abc".toList, 10⟩)
-- [ostreambuf.iter.ops]/1,5: when `sputc` returns eof, `failed()` becomes
-- true and later assignments have no effect.
#guard (OstreambufIterator.writeAll toyBufOps ⟨1, false⟩ "abcd".toList ⟨[], [], 2⟩)
  == (⟨1, true⟩, ⟨[], "ab".toList, 2⟩)
-- [istreambuf.iterator.ops]/5: iterators at end-of-stream compare equal.
#guard IstreambufIterator.eq toyBufOps (.ofStreambuf (some 0)) .endOfStream ⟨[], [], 0⟩
#guard !IstreambufIterator.eq toyBufOps (.ofStreambuf (some 0)) .endOfStream ⟨['x'], [], 0⟩
-- [istreambuf.iterator.ops]/4: `*it++` yields the character before the
-- increment.
#guard ((IstreambufIterator.postInc toyBufOps (.ofStreambuf (some 0))
  ⟨"xy".toList, [], 0⟩).map fun (p, w) => (p.deref, w.get)) == .ok ('x', ['y'])

end CppStd.Iterators.Part04
