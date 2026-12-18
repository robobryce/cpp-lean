import CppStd.Time.Part02.TimePoint

/-!
# Parsing and formatting (shared by the `from_stream` and `operator<<`
specifications of this unit)

Every `from_stream` overload in [time.clock] and [time.cal] ([time.clock.system.nonmembers]/3,
[time.clock.utc.nonmembers]/2, [time.clock.tai.nonmembers]/2, [time.clock.gps.nonmembers]/2,
[time.clock.file.nonmembers]/2, [time.clock.local]/2, [time.cal.day.nonmembers]/2,
[time.cal.month.nonmembers]/2) has the same *Effects* paragraph; every streaming
`operator<<` has the form `os << format(os.getloc(), "{:L%F %T}", tp)`. The
parsing algorithm is specified in [time.parse] and the formatting in [format],
[time.format]; both are parameters of the specifications below.
-/

namespace CppStd.Time.Part02

/-! ## Streams -/

/-- The part of a `basic_istream`'s state these overloads observe: whether
`failbit` is set ([ios] `ios_base::iostate`). -/
structure IStream where
  /-- `is.fail()` — `ios_base::failbit` is set. -/
  failbit : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace IStream

/-- `is.setstate(ios_base::failbit)`. -/
def setFail (is : IStream) : IStream := { is with failbit := true }

theorem setFail_fail (is : IStream) : (is.setFail).failbit = true := rfl

theorem setFail_idem (is : IStream) : is.setFail.setFail = is.setFail := by
  cases is <;> rfl

end IStream

/-- The part of a `basic_ostream`'s state these overloads observe: the stream
itself (returned) and the locale `os.getloc()`. -/
structure OStream where
  /-- The locale returned by `os.getloc()`. -/
  getloc : Nat := 0
  /-- What has been inserted. -/
  output : String := ""
  deriving Repr, DecidableEq, Inhabited

/-! ## `from_stream` -/

/-- What a parse of a date or time produces before the offset is applied: the
decoded value, the `%Z` abbreviation if `%Z` was parsed and the `%z` offset in
minutes if `%z` (or a modified variant) was parsed. -/
structure Parsed (α : Type) where
  /-- The decoded value. -/
  value : α
  /-- The abbreviation parsed for `%Z`, if any. -/
  zone : Option String := none
  /-- The offset parsed for `%z` (or a modified variant), in `minutes`. -/
  offset : Option Int := none
  deriving Repr, DecidableEq

/-- The parser of [time.parse]: `run is fmt` is `none` when the parse fails to
decode a valid value. The stream contents are implicit in the parser. -/
structure Parser (α : Type) where
  /-- Parse `fmt` from the stream; `none` is failure. -/
  run : IStream → String → Option (Parsed α)

/-- The outcome of a `from_stream` call on the objects `tp`, `abbrev`,
`offset` and the stream. -/
structure FromStreamResult (α : Type) where
  /-- The stream afterwards (the return value). -/
  is : IStream
  /-- `tp` afterwards. -/
  tp : α
  /-- `*abbrev` afterwards, if `abbrev` was non-null. -/
  zone : Option String
  /-- `*offset` afterwards, if `offset` was non-null. -/
  offset : Option Int
  deriving Repr, DecidableEq

/-- The `abbrev` / `offset` pointer arguments: `none` models a null pointer. -/
abbrev OutArg (β : Type) := Option β

namespace OutArg

/-- Assign to `*p` if `p` is non-null; the value is unchanged otherwise. -/
def assign (p current : OutArg β) (v : β) : OutArg β :=
  if p.isNone then current else some v

theorem assign_none (current : OutArg β) (v : β) :
    OutArg.assign none current v = current := by
  simp only [OutArg.assign, Option.isNone_none, if_pos]

theorem assign_some {p : Option β} (current : OutArg β) (v : β) (h : p.isSome = true) :
    OutArg.assign p current v = some v := by
  cases p with
  | none => simp at h
  | some _ => rfl

end OutArg

/-- [time.clock.*.nonmembers], *Effects* and *Returns*: `from_stream(is, fmt,
tp, abbrev, offset)` parses with `fmt`; on failure it calls
`is.setstate(ios_base::failbit)` and leaves `tp` untouched; on success a parsed
`%Z` is assigned to `*abbrev` (if non-null), a parsed `%z` to `*offset` (if
non-null), and `tp` becomes the parsed timestamp. The stream is returned. -/
def fromStream (p : Parser α) (combine : α → Int → α) (is : IStream) (fmt : String)
    (tp : α) (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult α :=
  match p.run is fmt with
  | none => ⟨is.setFail, tp, abbrevArg, offset⟩
  | some r =>
    ⟨is, combine r.value (r.offset.getD 0),
      OutArg.assign abbrevArg abbrevArg (r.zone.getD ""),
      OutArg.assign offset offset (r.offset.getD 0)⟩

/-- The pointer arguments after a successful parse: the parsed `%Z` goes to
`*abbrev` when both `%Z` was parsed and `abbrev` is non-null; likewise `%z`
and `offset`. -/
theorem fromStream_success_abbrev (p : Parser α) (combine : α → Int → α) (is : IStream) (fmt : String)
    (r : Parsed α) (tp : α) (abbrevArg : OutArg String) (offset : OutArg Int)
    (h : p.run is fmt = some r) :
    (fromStream p combine is fmt tp abbrevArg offset).zone =
      if abbrevArg.isNone then abbrevArg else some (r.zone.getD "") := by
  simp only [fromStream, h, OutArg.assign]

theorem fromStream_returns_is (p : Parser α) (combine : α → Int → α) (is : IStream) (fmt : String)
    (tp : α) (abbrevArg : OutArg String) (offset : OutArg Int) :
    (fromStream p combine is fmt tp abbrevArg offset).is = is ∨
      (fromStream p combine is fmt tp abbrevArg offset).is = is.setFail := by
  simp only [fromStream]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- If the parse fails to decode a valid value, `failbit` is set and `tp` is
not modified. -/
theorem fromStream_fail (p : Parser α) (combine : α → Int → α) (is : IStream) (fmt : String)
    (tp : α) (abbrevArg : OutArg String) (offset : OutArg Int) (h : p.run is fmt = none) :
    fromStream p combine is fmt tp abbrevArg offset = ⟨is.setFail, tp, abbrevArg, offset⟩ := by
  simp only [fromStream, h]

/-- If the parse succeeds, `failbit` is not set and `tp` is the parsed
timestamp with the parsed offset subtracted (`combine value offset`; the
offset is `0` when `%z` was not parsed). -/
theorem fromStream_success (p : Parser α) (combine : α → Int → α) (is : IStream) (fmt : String)
    (r : Parsed α) (tp : α) (abbrevArg : OutArg String) (offset : OutArg Int)
    (h : p.run is fmt = some r) :
    (fromStream p combine is fmt tp abbrevArg offset).tp = combine r.value (r.offset.getD 0) ∧
      (fromStream p combine is fmt tp abbrevArg offset).is = is := by
  simp only [fromStream, h]
  exact ⟨trivial, trivial⟩

/-- A failed parse after which the stream already has `failbit` leaves the
objects alone and sets `failbit` (idempotent). -/
theorem fromStream_fail_twice (p : Parser α) (combine : α → Int → α) (is : IStream) (fmt : String)
    (tp : α) (abbrevArg : OutArg String) (offset : OutArg Int) (h : p.run is fmt = none) :
    (fromStream p combine is fmt tp abbrevArg offset).is.failbit = true := by
  rw [fromStream_fail p combine is fmt tp abbrevArg offset h]
  rfl

/-! ## `operator<<` -/

/-- The `format(os.getloc(), fmt, args)` function of [format], as a parameter:
given the format string and the arguments it produces the output. -/
structure Formatter (α : Type) where
  /-- Produce the output of `format(loc, fmt, args)`. -/
  format : Nat → String → α → String

/-- [time.clock.*.nonmembers], *Effects*: `os << tp` is
`os << format(os.getloc(), "{:L%F %T}", tp)`: the formatted text is appended to
the stream and `os` is returned. -/
def streamOut (f : Formatter α) (os : OStream) (tp : α) : OStream :=
  { os with output := os.output ++ f.format os.getloc "{:L%F %T}" tp }

theorem streamOut_output (f : Formatter α) (os : OStream) (tp : α) :
    (streamOut f os tp).output = os.output ++ f.format os.getloc "{:L%F %T}" tp := rfl

theorem streamOut_getloc (f : Formatter α) (os : OStream) (tp : α) :
    (streamOut f os tp).getloc = os.getloc := rfl

/-- The calendar types use `"{:%d}"` / `"{:L%b}"` with an "is not a valid"
alternative ([time.cal.day.nonmembers]/2, [time.cal.month.nonmembers]/2). -/
def streamOutCal (f : Formatter α) (ok : α → Bool) (os : OStream) (d : α)
    (valid invalid : String) : OStream :=
  { os with output := os.output ++
    (if ok d then f.format os.getloc valid d else f.format os.getloc invalid d) }

end CppStd.Time.Part02
