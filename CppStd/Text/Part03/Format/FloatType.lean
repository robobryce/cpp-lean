import CppStd.Text.Part03.Format.Formatter

/-!
# [format.string.std]/24: Table [format.type.float], and the field width of /2

The mapping of each floating-point presentation type to a `to_chars` call
([charconv.to.chars], given here as a minimal local definition), the
"same as `x` except upper-case" rows, the representation of infinity and
NaN, and the properties of the *field width* that hold independently of
the East Asian width parameter (UAX #44) and of the extended grapheme
cluster parameter.
-/

namespace CppStd.Text.Part03

/-! ## [charconv.to.chars]: `chars_format` and the `to_chars` overloads -/

/-- [charconv.to.chars]: `enum class chars_format { scientific, fixed, hex,
general }`: exactly these four enumerators. -/
inductive CharsFormat where
  /-- `chars_format::scientific`. -/
  | scientific
  /-- `chars_format::fixed`. -/
  | fixed
  /-- `chars_format::hex`. -/
  | hex
  /-- `chars_format::general`. -/
  | general
  deriving Repr, DecidableEq, Inhabited

/-- [charconv.to.chars]: one of the `to_chars(first, last, value, ...)`
overloads: `none` denotes `to_chars(first, last, value)` (no `chars_format`
argument, hence no precision); `some f` denotes `to_chars(first, last,
value, chars_format::f)` with the precision argument passed only when
`precision` is `some`. `upper` is whether the output uses upper-case
letters. -/
structure ToCharsCall where
  /-- The `chars_format` argument, if any. -/
  format : Option CharsFormat
  /-- The `precision` argument, if any. -/
  precision : Option Nat
  /-- Whether letters in the output are upper-case. -/
  upper : Bool
  deriving Repr, DecidableEq

/-- The precision argument passed to `to_chars`: a specified formatting
precision, or `none` if the `precision` option is absent (a value taken
from an argument is already resolved to its literal value). -/
def sizeOptToPrec : Option SizeOpt → Option Nat
  | none => none
  | some (.literal n) => some n
  | some (.argId _) => some 0

/-- Table [format.type.float], "Meaning of `type` options for floating-point
types": the `to_chars` call that each presentation (row) is equivalent to,
given the specified formatting precision (`none` if `precision` is not
specified) and the case of the `type` option. -/
def floatPresentationCall : FloatPresentation → Option Nat → Bool → ToCharsCall
  | .hex, p, u => ⟨some .hex, p, u⟩
  | .scientific _, p, u => ⟨some .scientific, (p <|> some 6), u⟩
  | .fixed, p, u => ⟨some .fixed, (p <|> some 6), u⟩
  | .general d _, p, u => ⟨if d.isNone && p.isNone then none else some .general, (p <|> d), u⟩

/-- The rows `a`, `A`: `to_chars(first, last, value, chars_format::hex,
precision)` if `precision` is specified, `to_chars(first, last, value,
chars_format::hex)` otherwise. -/
theorem floatPresentationCall_hex (p : Option Nat) (u : Bool) :
    floatPresentationCall .hex p u = ⟨some .hex, p, u⟩ := rfl

/-- The rows `e`, `E` and `f`, `F`: precision specified or `6`. -/
theorem floatPresentationCall_scientific_fixed (b : Bool) (p : Option Nat) (u : Bool) :
    (floatPresentationCall (.scientific b) p u).precision = (p <|> some 6)
      ∧ (floatPresentationCall .fixed p u).precision = (p <|> some 6) := ⟨rfl, rfl⟩

/-- The rows `g`, `G`: precision specified or `6`; the row none: precision
specified, or no precision argument at all. -/
theorem floatPresentationCall_general (d : Option Nat) (b u : Bool) (p : Option Nat) :
    (floatPresentationCall (.general d b) p u).precision = (p <|> d) := rfl

/-- The row none: `chars_format::general` only if `precision` is specified,
otherwise `to_chars(first, last, value)` with no `chars_format` argument. -/
theorem floatPresentationCall_general_format (d : Option Nat) (b u : Bool) (p : Option Nat) :
    (floatPresentationCall (.general d b) p u).format
      = if d.isNone && p.isNone then none else some .general := rfl

/-- [format.string.std]/24: the upper-case twin of a lower-case presentation
type (`A` of `a`, `E` of `e`, `F` of `f`, `G` of `g`). -/
def floatUpperTwin : Char → Char
  | 'a' => 'A'
  | 'e' => 'E'
  | 'f' => 'F'
  | 'g' => 'G'
  | c => c

/-- The lower-case presentation types of Table [format.type.float]. -/
def floatLowerTypes : List Char := ['a', 'e', 'f', 'g']

/-- The upper-case presentation types of Table [format.type.float]. -/
def floatUpperTypes : List Char := ['A', 'E', 'F', 'G']

/-- Whether a `type` option is an upper-case floating-point presentation
type, for which infinity and NaN are formatted `INF` and `NAN`. -/
def floatTypeUpper (type : Option Char) : Bool :=
  match type with
  | some c => floatUpperTypes.contains c
  | none => false

/-- The upper-case types are exactly the upper-case twins of the lower-case
types. -/
theorem floatUpperTypes_eq : floatUpperTypes = floatLowerTypes.map floatUpperTwin := rfl

/-- Each upper-case twin is distinct from its lower-case original, so the
table's rows are indexed by distinct `type` options. -/
theorem floatUpperTwin_ne (c : Char) (hc : c ∈ floatLowerTypes) : floatUpperTwin c ≠ c := by
  simp only [floatLowerTypes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- Table [format.type.float] as a function of the `type` option: the
presentation of each row (`none` for an option that is not a row). -/
def floatTypeOf : Char → Option FloatPresentation
  | 'a' | 'A' => some .hex
  | 'e' => some (.scientific false)
  | 'E' => some (.scientific true)
  | 'f' | 'F' => some .fixed
  | 'g' => some (.general (some 6) false)
  | 'G' => some (.general (some 6) true)
  | _ => none

/-- `floatTypeOf` agrees with the `type` column of Table [format.type.float]
on every row. -/
theorem floatTypeOf_rows :
    floatTypeOf 'a' = floatTypeTable.lookup ['a'] ∧ floatTypeOf 'A' = floatTypeTable.lookup ['A']
      ∧ floatTypeOf 'e' = floatTypeTable.lookup ['e'] ∧ floatTypeOf 'E' = floatTypeTable.lookup ['E']
      ∧ floatTypeOf 'f' = floatTypeTable.lookup ['f'] ∧ floatTypeOf 'F' = floatTypeTable.lookup ['F']
      ∧ floatTypeOf 'g' = floatTypeTable.lookup ['g'] ∧ floatTypeOf 'G' = floatTypeTable.lookup ['G'] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `type` option is a row of Table [format.type.float] only if it is one
of the eight options `a A e E f F g G` (or none). -/
theorem floatTypeTable_lookup_mem (c : Char) (h : (floatTypeTable.lookup [c]).isSome = true) :
    c ∈ ['a', 'A', 'e', 'E', 'f', 'F', 'g', 'G'] := by
  simp only [floatTypeTable, List.lookup] at h
  repeat' split at h
  all_goals first | simp_all | skip

/-- Conversely, each of the eight options is a row of the table. -/
theorem floatTypeTable_lookup_mem' (c : Char) (h : c ∈ ['a', 'A', 'e', 'E', 'f', 'F', 'g', 'G']) :
    (floatTypeTable.lookup [c]).isSome = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [floatTypeTable, List.lookup]

/-- The `to_chars` call of a `type` option per Table [format.type.float]:
`none` if the option is not a floating-point presentation type. -/
def floatTypeCall (type : Option Char) (prec : Option Nat) : Option ToCharsCall :=
  match type with
  | none => (floatTypeTable.lookup []).map (fun p => floatPresentationCall p prec false)
  | some c => (floatTypeOf c).map (fun p => floatPresentationCall p prec (floatUpperTypes.contains c))

/-- The row `a`: `to_chars(first, last, value, chars_format::hex, precision)`
if `precision` is specified. -/
theorem floatTypeCall_a (p : Nat) : floatTypeCall (some 'a') (some p) = some ⟨some .hex, some p, false⟩ := rfl

/-- The row `a`: `to_chars(first, last, value, chars_format::hex)` if
`precision` is not specified. -/
theorem floatTypeCall_a' : floatTypeCall (some 'a') none = some ⟨some .hex, none, false⟩ := rfl

/-- The row `A`: the same as `a`, with upper-case letters. -/
theorem floatTypeCall_A (p : Nat) : floatTypeCall (some 'A') (some p) = some ⟨some .hex, some p, true⟩ := rfl

/-- The row `e`: `scientific` with the precision, or `6`. -/
theorem floatTypeCall_e (p : Nat) : floatTypeCall (some 'e') (some p) = some ⟨some .scientific, some p, false⟩ := rfl
theorem floatTypeCall_e' : floatTypeCall (some 'e') none = some ⟨some .scientific, some 6, false⟩ := rfl

/-- The row `E`: the same as `e`, with upper-case letters. -/
theorem floatTypeCall_E : floatTypeCall (some 'E') none = some ⟨some .scientific, some 6, true⟩ := rfl

/-- The rows `f`, `F`: `fixed` with the precision, or `6`. -/
theorem floatTypeCall_f : floatTypeCall (some 'f') none = some ⟨some .fixed, some 6, false⟩ := rfl
theorem floatTypeCall_F : floatTypeCall (some 'F') none = some ⟨some .fixed, some 6, true⟩ := rfl

/-- The rows `g`, `G`: `general` with the precision, or `6`. -/
theorem floatTypeCall_g : floatTypeCall (some 'g') none = some ⟨some .general, some 6, false⟩ := rfl
theorem floatTypeCall_G : floatTypeCall (some 'G') none = some ⟨some .general, some 6, true⟩ := rfl

/-- The row none: with `precision` specified, `general` with that
precision; otherwise `to_chars(first, last, value)`. -/
theorem floatTypeCall_none (p : Nat) : floatTypeCall none (some p) = some ⟨some .general, some p, false⟩ := by
  simp [floatTypeCall, floatTypeTable, List.lookup, floatPresentationCall]
theorem floatTypeCall_none' : floatTypeCall none none = some ⟨none, none, false⟩ := by
  simp [floatTypeCall, floatTypeTable, List.lookup, floatPresentationCall]

/-- A `type` option that is not a floating-point presentation type has no
`to_chars` call. -/
theorem floatTypeCall_invalid : floatTypeCall (some 'p') none = none := rfl

/-- The "same as `x` except upper-case" rows: for each lower-case
presentation type `c`, the `to_chars` call of `floatUpperTwin c` is that
of `c` with the upper-case flag set; the format and precision arguments
are the same. -/
theorem floatUpperTwin_call (c : Char) (hc : c ∈ floatLowerTypes) (p : Option Nat) :
    (floatTypeCall (some (floatUpperTwin c)) p).map (fun k => ⟨k.format, k.precision, false⟩)
      = floatTypeCall (some c) p
    ∧ floatTypeUpper (some (floatUpperTwin c)) = true := by
  simp only [floatLowerTypes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp [floatUpperTwin, floatTypeUpper, floatUpperTypes, floatTypeCall, floatTypeOf, floatPresentationCall]

/-- The lower-case types are not upper-case types. -/
theorem floatTypeUpper_lower (c : Char) (hc : c ∈ floatLowerTypes) :
    floatTypeUpper (some c) = false := by
  simp only [floatLowerTypes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [floatTypeUpper, floatUpperTypes]

/-- The rows of Table [format.type.float] with a lower-case presentation
type, and the row none, are exactly the non-upper-case types. -/
theorem floatTypeUpper_rows : ∀ r ∈ floatTypeTable, floatTypeUpper r.1.head? = false ↔
    r.1.head? = some 'a' ∨ r.1.head? = some 'e' ∨ r.1.head? = some 'f' ∨ r.1.head? = some 'g'
      ∨ r.1.head? = none := by
  intro r hr
  simp only [floatTypeTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, _⟩
  all_goals simp [floatTypeUpper, floatUpperTypes]

/-! ## [format.string.std]/24: infinity and NaN -/

/-- [format.string.std]/24: for lower-case presentation types, infinity and
NaN are formatted as `inf` and `nan`; for upper-case presentation types, as
`INF` and `NAN`. -/
def infNanRep (upper : Bool) (nan : Bool) : List Char :=
  if upper then (if nan then "NAN".toList else "INF".toList)
  else (if nan then "nan".toList else "inf".toList)

/-- [format.string.std]/24: for each row of Table [format.type.float], a
value that is infinity or NaN is formatted as `inf`/`nan` or `INF`/`NAN`
according to the case of the row's `type`, with a sign if indicated by the
`sign` option. -/
theorem formatFloat_infNan_row (I : FormatImpl) (s : StdFormatSpec) (v : Float)
    {r : List Char × FloatPresentation} (hr : r ∈ floatTypeTable) (ht : s.type = r.1.head?)
    (hinf : I.floatIsInfNaN v = true) :
    formatFloat I s v = .ok (signPrefix s.sign ((I.floatNegative v) = false) (I.floatNegZero v)
      ++ infNanRep (floatTypeUpper s.type) v.isNaN) := by
  simp only [floatTypeTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, _⟩
  all_goals
    simp only [formatFloat, ht, hinf]
    simp [floatTypeTable, List.lookup, presentationOf, lookupType, floatTypeUpper, floatUpperTypes,
      List.contains_cons, List.contains_nil, infNanRep]

/-- [format.string.std]/24: with a valid floating-point `type` option, a
value that is infinity or NaN is formatted as `inf`/`nan` or `INF`/`NAN`,
with a sign if indicated by the `sign` option. -/
theorem formatFloat_infNan (I : FormatImpl) (s : StdFormatSpec) (v : Float)
    {p : FloatPresentation} (hp : presentationOf floatTypeTable s.type = some p)
    (hinf : I.floatIsInfNaN v = true) :
    formatFloat I s v = .ok (signPrefix s.sign ((I.floatNegative v) = false) (I.floatNegZero v)
      ++ infNanRep (floatTypeUpper s.type) v.isNaN) := by
  have hr : ((s.type.map (fun c => [c]) |>.getD []), p) ∈ floatTypeTable := by
    cases hs : s.type with
    | none =>
        rw [hs] at hp
        simp only [presentationOf, lookupType, Option.some.injEq] at hp
        have hpeq : p = FloatPresentation.general none false := Option.some.inj hp.symm
        rw [hpeq]
        decide
    | some c =>
        rw [hs] at hp
        have hc := floatTypeTable_lookup_mem c (by simp only [presentationOf, lookupType] at hp; exact hp ▸ rfl)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp [floatTypeTable, List.lookup, presentationOf] at hp
          first
            | (have h : p = _ := Option.some.inj hp.symm; rw [h])
            | rw [hp.symm]
          decide
  have ht : s.type = ((s.type.map (fun c => [c]) |>.getD []), p).1.head? := by
    cases hs : s.type with
    | none => rfl
    | some c => rfl
  exact formatFloat_infNan_row I s v hr ht hinf

/-- The upper-case rows format infinity and NaN as `INF` and `NAN`, the
lower-case rows and the row none as `inf` and `nan`. -/
theorem infNanRep_rows : ∀ r ∈ floatTypeTable,
    infNanRep (floatTypeUpper r.1.head?) false = (if floatTypeUpper r.1.head? then "INF" else "inf").toList
      ∧ infNanRep (floatTypeUpper r.1.head?) true = (if floatTypeUpper r.1.head? then "NAN" else "nan").toList := by
  intro r hr
  simp only [floatTypeTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, _⟩
  all_goals simp [floatTypeUpper, floatUpperTypes, infNanRep]

/-! ## The implementation's `to_chars` for floating point -/

/-- The constraints the rows `E` and `G` of Table [format.type.float] put on
the `to_chars` implementation `FormatImpl.floatToChars`: "the same as `e`
(`g`), except that it uses `E` to indicate exponent", i.e. the output of
the upper-case presentation is that of the lower-case one with the
exponent indicator upper-cased. (The rows `A` and `F` cannot be stated
on `floatToChars`: its `hex` and `fixed` presentations carry no case
parameter.) -/
structure FloatToCharsContract (I : FormatImpl) : Prop where
  /-- Row `E`: same as `e`, with `E` as the exponent indicator. -/
  scientific : ∀ p a v, I.floatToChars (.scientific true) p a v
      = List.map Char.toUpper (I.floatToChars (.scientific false) p a v)
  /-- Row `G`: same as `g`, with `E` as the exponent indicator. -/
  general : ∀ d p a v, I.floatToChars (.general d true) p a v
      = List.map Char.toUpper (I.floatToChars (.general d false) p a v)

/-- [format.string.std]/24: under the `to_chars` contract, the upper-case
presentation types `E` and `G` format a value other than infinity and NaN
exactly as their lower-case twins `e` and `g`, with letters upper-cased. -/
theorem formatFloat_upperTwin (I : FormatImpl) (C : FloatToCharsContract I) (s : StdFormatSpec)
    (c : Char) (hc : c ∈ ['e', 'g']) (v : Float) (hfin : I.floatIsInfNaN v = false) :
    formatFloat I { s with type := some (floatUpperTwin c) } v
      = (formatFloat I { s with type := some c } v).map (fun o => o.map Char.toUpper) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  all_goals
    simp only [formatFloat, floatUpperTwin, hfin]
    simp [floatTypeTable, List.lookup, presentationOf, lookupType]
    first
      | rw [C.scientific]
      | rw [C.general]
    cases hs : s.sign with
    | none => cases hb : I.floatNegative v <;> cases hbz : I.floatNegZero v <;>
        simp [signPrefix, Except.map]
    | some sg =>
        cases sg <;> cases hb : I.floatNegative v <;> cases hbz : I.floatNegZero v <;>
          simp [signPrefix, List.map_append, Except.map]

/-! ## [format.string.std]/24: finite values and the `to_chars` call -/

/-- The default precision of a presentation where the table states "or `6`
if `precision` is not specified"; `none` for `hex` and for the "none"
row. -/
def floatDefaultPrec : FloatPresentation → Option Nat
  | .hex => none
  | .scientific _ => some 6
  | .fixed => some 6
  | .general d _ => d

/-- The precision argument that Table [format.type.float] specifies for a
presentation equals the specified precision, or the row's default if
none is specified. -/
theorem floatPresentationCall_precision (p : FloatPresentation) (prec : Option Nat) (u : Bool) :
    (floatPresentationCall p prec u).precision = (prec <|> floatDefaultPrec p) := by
  cases p <;> simp [floatPresentationCall, floatDefaultPrec]

/-- The `chars_format` argument of a presentation depends only on the
presentation and on whether a precision is specified (row none). -/
theorem floatPresentationCall_format (p : FloatPresentation) (prec : Option Nat) (u u' : Bool) :
    (floatPresentationCall p prec u).format = (floatPresentationCall p prec u').format := by
  cases p <;> simp [floatPresentationCall]

/-- The `to_chars` call of a valid floating-point `type` option, as used by
`formatFloat`: the row's presentation with the specified precision. -/
theorem floatTypeCall_eq (s : StdFormatSpec) {p : FloatPresentation}
    (hp : presentationOf floatTypeTable s.type = some p) :
    floatTypeCall s.type (sizeOptToPrec s.precision)
      = some ⟨(floatPresentationCall p (sizeOptToPrec s.precision) true).format,
          (floatPresentationCall p (sizeOptToPrec s.precision) true).precision,
          floatTypeUpper s.type⟩ := by
  cases hs : s.type with
  | none =>
      rw [hs] at hp
      simp only [presentationOf, lookupType] at hp
      have hp' : p = FloatPresentation.general none false := Option.some.inj hp.symm
      rw [hp']
      simp [floatTypeCall, floatTypeUpper, floatPresentationCall, floatDefaultPrec,
        floatUpperTypes, List.contains_nil, floatTypeTable, List.lookup]
  | some c =>
      rw [hs] at hp
      have hc := floatTypeTable_lookup_mem c (by simp only [presentationOf, lookupType] at hp; exact hp ▸ rfl)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [floatTypeTable, List.lookup, presentationOf] at hp <;>
        (first | (rw [Option.some.injEq] at hp) | skip) <;>
        subst hp <;>
        simp [floatTypeCall, floatTypeOf, floatTypeUpper, floatUpperTypes] <;> rfl

/-- [format.string.std]/24: for values other than infinity and NaN, the
formatted sequence is the sign prefix (if any) followed by the output of
the `to_chars` call of the row for the `type` option, with the `#`
option. -/
theorem formatFloat_finite (I : FormatImpl) (s : StdFormatSpec) (v : Float)
    {p : FloatPresentation} (hp : presentationOf floatTypeTable s.type = some p)
    (hfin : I.floatIsInfNaN v = false) :
    formatFloat I s v = .ok (signPrefix s.sign ((I.floatNegative v) = false) (I.floatNegZero v)
      ++ I.floatToChars p ((floatPresentationCall p (sizeOptToPrec s.precision) true).precision) s.alt v) := by
  simp only [formatFloat, hp, hfin, sizeOptToPrec]
  cases hs : s.precision with
  | none =>
      cases p <;> simp [floatPresentationCall, floatDefaultPrec]
  | some q =>
      cases q with
      | literal n => cases p <;> simp [floatPresentationCall, floatDefaultPrec]
      | argId n => cases p <;> simp [floatPresentationCall, floatDefaultPrec]

/-- [format.string.std]/24: for a value other than infinity and NaN, the
precision argument of the `to_chars` call is the specified formatting
precision or the row's default (`6` for `e E f F g G`, none for `a A` and
the row none), per Table [format.type.float]. -/
theorem formatFloat_finite_call (I : FormatImpl) (s : StdFormatSpec) (v : Float)
    {p : FloatPresentation} (hp : presentationOf floatTypeTable s.type = some p)
    (hfin : I.floatIsInfNaN v = false) {k : ToCharsCall}
    (hk : floatTypeCall s.type (sizeOptToPrec s.precision) = some k) :
    formatFloat I s v = .ok (signPrefix s.sign ((I.floatNegative v) = false) (I.floatNegZero v)
      ++ I.floatToChars p k.precision s.alt v) := by
  rw [formatFloat_finite I s v hp hfin]
  rw [floatTypeCall_eq s hp] at hk
  cases hk
  rfl

/-! ## [format.string.std]/2: field width of a sequence -/

/-- The field width of a code point is 1 or 2, whatever the East Asian width
parameter says. -/
theorem codePointWidth_le_two (eastAsianWide : Char → Bool) (c : Char) :
    codePointWidth eastAsianWide c = 1 ∨ codePointWidth eastAsianWide c = 2 := by
  simp only [codePointWidth]
  split <;> · simp

/-- The code points of the three fixed ranges (U+4DC0–U+4DFF, U+1F300–U+1F5FF,
U+1F900–U+1F9FF) have field width 2 regardless of the East Asian width
parameter. -/
theorem codePointWidth_fixedRanges (eastAsianWide eastAsianWide' : Char → Bool)
    (c : Char) (h : (0x4dc0 ≤ c.toNat && c.toNat ≤ 0x4dff)
      || (0x1f300 ≤ c.toNat && c.toNat ≤ 0x1f5ff) || (0x1f900 ≤ c.toNat && c.toNat ≤ 0x1f9ff)) :
    codePointWidth eastAsianWide c = codePointWidth eastAsianWide' c := by
  simp only [codePointWidth]
  have h1 : ∀ w : Char → Bool, (w c || (0x4dc0 ≤ c.toNat && c.toNat ≤ 0x4dff)
      || (0x1f300 ≤ c.toNat && c.toNat ≤ 0x1f5ff) || (0x1f900 ≤ c.toNat && c.toNat ≤ 0x1f9ff)) = true := by
    intro w
    cases hw : w c with
    | true => rfl
    | false => simp [h]
  rw [h1 eastAsianWide, h1 eastAsianWide']

/-- Field width is additive over concatenation: the number of column
positions of a sequence is the sum over its parts. -/
theorem fieldWidth_append (eastAsianWide : Char → Bool) (s t : List Char) :
    fieldWidth eastAsianWide (s ++ t) = fieldWidth eastAsianWide s + fieldWidth eastAsianWide t := by
  simp only [fieldWidth, List.map_append, List.sum_append]

/-- The field width of a single code point. -/
theorem fieldWidth_singleton (eastAsianWide : Char → Bool) (c : Char) :
    fieldWidth eastAsianWide [c] = codePointWidth eastAsianWide c := by
  simp [fieldWidth]

/-- The empty sequence needs no column positions. -/
theorem fieldWidth_nil (eastAsianWide : Char → Bool) : fieldWidth eastAsianWide [] = 0 := rfl

/-- The field width of a sequence with one more code point is the field
width of the code point plus the field width of the rest. -/
theorem fieldWidth_cons (eastAsianWide : Char → Bool) (c : Char) (s : List Char) :
    fieldWidth eastAsianWide (c :: s) = codePointWidth eastAsianWide c + fieldWidth eastAsianWide s := by
  simp [fieldWidth]

/-- The field width of a sequence is at least the number of its code points. -/
theorem fieldWidth_ge_length (eastAsianWide : Char → Bool) (s : List Char) :
    s.length ≤ fieldWidth eastAsianWide s := by
  induction s with
  | nil => simp [fieldWidth]
  | cons c s ih =>
      rw [fieldWidth_cons, List.length_cons]
      have hc : codePointWidth eastAsianWide c = 1 ∨ codePointWidth eastAsianWide c = 2 :=
        codePointWidth_le_two eastAsianWide c
      rcases hc with h | h <;> rw [h] <;> omega

/-- The field width of a sequence is at most twice the number of its code
points. -/
theorem fieldWidth_le_two_mul_length (eastAsianWide : Char → Bool) (s : List Char) :
    fieldWidth eastAsianWide s ≤ 2 * s.length := by
  induction s with
  | nil => simp [fieldWidth]
  | cons c s ih =>
      rw [fieldWidth_cons, List.length_cons]
      have hc : codePointWidth eastAsianWide c = 1 ∨ codePointWidth eastAsianWide c = 2 :=
        codePointWidth_le_two eastAsianWide c
      rcases hc with h | h <;> rw [h] <;> omega

/-- [format.string.std]/2: the *extended grapheme cluster* parameter of the
field width of a sequence: a function selecting, for a sequence of code
points, the first code point of each extended grapheme cluster, in order
(a subsequence of the sequence). -/
structure GraphemeClusters where
  /-- The first code point of each extended grapheme cluster of a sequence,
  in order. -/
  heads : List Char → List Char
  /-- The selected code points are a subsequence of the sequence: each is a
  code point of the sequence, in order, at most one per code point. -/
  heads_sublist : ∀ s, List.Sublist (heads s) s

/-- Every selected code point is a code point of the sequence. -/
theorem GraphemeClusters.heads_mem (G : GraphemeClusters) (s : List Char) {c : Char}
    (h : c ∈ G.heads s) : c ∈ s := (G.heads_sublist s).mem h

/-- At most one code point is selected per code point of the sequence. -/
theorem GraphemeClusters.heads_length_le (G : GraphemeClusters) (s : List Char) :
    (G.heads s).length ≤ s.length := (G.heads_sublist s).length_le

/-- [format.string.std]/2: the recommended field width of a sequence of code
points in UTF-8, UTF-16 or UTF-32: the sum of the field widths of the first
code point of each extended grapheme cluster. -/
def sequenceFieldWidth (eastAsianWide : Char → Bool) (G : GraphemeClusters) (s : List Char) : Nat :=
  fieldWidth eastAsianWide (G.heads s)

/-- With the trivial clustering (each code point is its own cluster), the
field width of a sequence is the sum of the field widths of its code points. -/
def trivialClusters : GraphemeClusters where
  heads := id
  heads_sublist := fun s => List.Sublist.refl s

/-- The trivial clustering gives the per-code-point field width. -/
theorem sequenceFieldWidth_trivial (eastAsianWide : Char → Bool) (s : List Char) :
    sequenceFieldWidth eastAsianWide trivialClusters s = fieldWidth eastAsianWide s := rfl

/-- The empty sequence is a subsequence of every sequence. -/
theorem List.Sublist.nil (s : List Char) : List.Sublist [] s := by
  cases s with
  | nil => exact List.Sublist.slnil
  | cons a s => exact List.Sublist.cons a (List.Sublist.nil s)

/-- With the single-cluster clustering, the field width is that of the first
code point of the sequence. -/
def singleCluster : GraphemeClusters where
  heads := fun s => (s.head?.map (fun c => [c])).getD []
  heads_sublist := fun s => by
    cases s with
    | nil => exact List.Sublist.slnil
    | cons a s => exact List.Sublist.cons_cons a (List.Sublist.nil s)

/-- The single-cluster clustering gives the field width of the first code
point (0 for the empty sequence). -/
theorem sequenceFieldWidth_single (eastAsianWide : Char → Bool) (s : List Char) :
    sequenceFieldWidth eastAsianWide singleCluster s
      = (s.head?.map (codePointWidth eastAsianWide)).getD 0 := by
  cases s with
  | nil => rfl
  | cons c s => simp [sequenceFieldWidth, singleCluster, fieldWidth_singleton]

/-- Adding a code point to a sequence does not decrease its field width. -/
theorem fieldWidth_cons_le (eastAsianWide : Char → Bool) (a : Char) (l : List Char) :
    fieldWidth eastAsianWide l ≤ fieldWidth eastAsianWide (a :: l) := by
  rw [fieldWidth_cons]
  omega

/-- The field width is monotone under subsequence. -/
theorem fieldWidth_sublist_le (eastAsianWide : Char → Bool) {l l' : List Char}
    (h : List.Sublist l l') : fieldWidth eastAsianWide l ≤ fieldWidth eastAsianWide l' := by
  induction h with
  | slnil => simp [fieldWidth]
  | cons a h ih => rw [fieldWidth_cons]; omega
  | cons_cons a h ih => rw [fieldWidth_cons, fieldWidth_cons]; omega

/-- The field width under any clustering is at most the per-code-point
field width, since `heads` selects a subsequence. -/
theorem sequenceFieldWidth_le (eastAsianWide : Char → Bool) (G : GraphemeClusters) (s : List Char) :
    sequenceFieldWidth eastAsianWide G s ≤ fieldWidth eastAsianWide s :=
  fieldWidth_sublist_le eastAsianWide (G.heads_sublist s)

end CppStd.Text.Part03
