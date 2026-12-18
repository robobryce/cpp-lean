import CppStd.Numerics.Part01.Complex

/-!
# [complex.ops]/9–15: stream extraction and insertion of `complex<T>`

Streams are modelled by the characters still to be read (input) and by the
formatting state that the as-if code of paragraph 14 mentions (output). The
formatted input and output of the scalar type `T` belong to
[istream.formatted] and [ostream.formatted] and are parameters.
-/

namespace CppStd.Numerics.Part01

/-- The part of an output stream's formatting state that [complex.ops]/14
refers to: `flags()` (here: the adjustment), `precision()`, plus the field
width and fill character used by the final `o << s.str()`
([ostream.formatted.reqmts], [fmtflags.state]). The locale is part of
`ScalarIO.write`. -/
structure OFormat where
  width : Nat := 0
  fill : Char := ' '
  /-- `ios_base::left` is set in `flags()`. -/
  left : Bool := false
  precision : Nat := 6
  /-- `ios_base::showpoint` is set in `flags()` ([complex.ops]/15 note). -/
  showpoint : Bool := false
  deriving Repr, DecidableEq

/-- Formatted input and output of the scalar type `T` ([istream.formatted],
[ostream.formatted]), a parameter of [complex.ops]/9–14. -/
structure ScalarIO (T : Type) where
  /-- `os << t` under a formatting state. -/
  write : OFormat → T → List Char
  /-- `is >> t` once leading whitespace has been skipped: the value and the
  remaining input, or `none` on bad input. -/
  read : List Char → Option (T × List Char)

/-- [complex.ops]/13: whitespace skipping, performed by each of the simpler
extractions ([istream.formatted.reqmts]). -/
def skipWs (cs : List Char) : List Char := cs.dropWhile Char.isWhitespace

/-- [complex.ops]/10–13: `is >> x`. *Effects*: extracts a complex number of
the form `u`, `(u)` or `(u,v)`, where `u` is the real part and `v` the
imaginary part. The extraction is a series of simpler extractions (of the
characters `(`, `,`, `)` and of values of type `T`), each of which skips
whitespace (/13). Returns the value and the remaining input; `none` means bad
input was encountered, in which case `is.setstate(ios_base::failbit)` is
called (/11). The stream itself is returned in either case (/12). -/
def extract {T : Type} [OfNat T 0] (io : ScalarIO T) (input : List Char) :
    Option (Complex T × List Char) :=
  match skipWs input with
  | '(' :: r =>
    match io.read (skipWs r) with
    | none => none
    | some (u, r) =>
      match skipWs r with
      | ')' :: r => some (⟨u, 0⟩, r)
      | ',' :: r =>
        match io.read (skipWs r) with
        | none => none
        | some (v, r) =>
          match skipWs r with
          | ')' :: r => some (⟨u, v⟩, r)
          | _ => none
      | _ => none
  | r => (io.read r).map fun (u, r) => (⟨u, 0⟩, r)

/-- The three input forms of [complex.ops]/10. -/
inductive InputForm where
  /-- `u` -/
  | bare
  /-- `(u)` -/
  | parenthesized
  /-- `(u,v)` -/
  | pair
  deriving Repr, DecidableEq

/-- [complex.ops]/11: what `is >> x` does to the stream state: on bad input
`failbit` is set, "which may throw `ios_base::failure`" — it throws exactly
when `failbit` is in the stream's exception mask ([iostate.flags]). -/
structure ExtractOutcome where
  failbit : Bool
  throwsFailure : Bool
  deriving Repr, DecidableEq

/-- [complex.ops]/11. -/
def extractOutcome {T : Type} [OfNat T 0] (io : ScalarIO T) (failInExceptionMask : Bool)
    (input : List Char) : ExtractOutcome :=
  match extract io input with
  | some _ => ⟨false, false⟩
  | none => ⟨true, failInExceptionMask⟩

/-- [complex.ops]/9: *Preconditions*: "The input values are convertible to
`T`": the scalar extractions used by `extract` deliver values of type `T`.
In the model `ScalarIO.read` already yields a `T`; this predicate states the
precondition for an input: every scalar that the grammar of /10 expects can be
read. -/
def extractPrecondition {T : Type} [OfNat T 0] (io : ScalarIO T) (input : List Char) : Prop :=
  (extract io input).isSome

/-- [ostream.formatted.reqmts]: padding of a character sequence to the field
width, as performed by the string inserter `o << s.str()`. -/
def padField (f : OFormat) (cs : List Char) : List Char :=
  let pad := List.replicate (f.width - cs.length) f.fill
  if f.left then cs ++ pad else pad ++ cs

/-- [complex.ops]/14: `o << x`. *Effects*: as if by
```
basic_ostringstream<charT, traits> s;
s.flags(o.flags()); s.imbue(o.getloc()); s.precision(o.precision());
s << '(' << x.real() << ',' << x.imag() << ')';
return o << s.str();
```
The temporary stream `s` has `o`'s flags, locale and precision but a field
width of zero, so the width of `o` applies once, to the whole text. -/
def insert {T : Type} (io : ScalarIO T) (o : OFormat) (x : Complex T) : List Char :=
  let s : OFormat := { o with width := 0 }
  padField o (['('] ++ io.write s x.re ++ [','] ++ io.write s x.im ++ [')'])

/-- [complex.ops]/14: the formatting state of `o` after `o << x`: the final
string insertion resets the field width ([ostream.formatted.reqmts]). -/
def formatAfterInsert (o : OFormat) : OFormat := { o with width := 0 }

/-- [complex.ops]/14: with no field width the output is exactly
`(` real `,` imag `)`. -/
theorem insert_width_zero {T : Type} (io : ScalarIO T) (o : OFormat) (h : o.width = 0)
    (x : Complex T) :
    insert io o x = '(' :: (io.write o x.re ++ ',' :: (io.write o x.im ++ [')'])) := by
  have : ({ o with width := 0 } : OFormat) = o := by cases o; simp_all
  simp [insert, padField, this, h]

/-- [complex.ops]/14: the inserted text is at least as wide as the field. -/
theorem length_insert_ge {T : Type} (io : ScalarIO T) (o : OFormat) (x : Complex T) :
    o.width ≤ (insert io o x).length := by
  simp only [insert, padField]
  split <;> simp <;> omega

/-- [complex.ops]/10,14,15: a complex number that was inserted is extracted
again unchanged, provided the scalar format round-trips when followed by the
separators `,` and `)` and does not begin with whitespace. (The note in /15
is about a locale in which this proviso fails: with comma as decimal point
the scalar extraction can consume the separator.) -/
theorem extract_insert {T : Type} [OfNat T 0] (io : ScalarIO T) (o : OFormat)
    (h : o.width = 0)
    (hread : ∀ (t : T) (rest : List Char), io.read (io.write o t ++ rest) = some (t, rest))
    (hws : ∀ (t : T) (rest : List Char), skipWs (io.write o t ++ rest) = io.write o t ++ rest)
    (x : Complex T) (rest : List Char) :
    extract io (insert io o x ++ rest) = some (x, rest) := by
  rw [insert_width_zero io o h]
  have h1 : skipWs ('(' :: (io.write o x.re ++ ',' :: (io.write o x.im ++ [')'])) ++ rest) =
      '(' :: (io.write o x.re ++ ',' :: (io.write o x.im ++ ')' :: rest)) := by
    simp [skipWs]
  have h2 : ∀ r, skipWs (',' :: r) = ',' :: r := by intro r; simp [skipWs, List.dropWhile]
  have h3 : ∀ r, skipWs (')' :: r) = ')' :: r := by intro r; simp [skipWs, List.dropWhile]
  unfold extract
  rw [h1]
  simp only [hws, hread, h2, h3]

/-! ### Checks with a concrete scalar format: decimal integers -/

/-- Decimal digits of a number, for the example scalar format. -/
private def readNat (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs => if c.isDigit then readNat (acc * 10 + (c.toNat - '0'.toNat)) cs else (acc, c :: cs)

/-- An example `ScalarIO`: integers written in decimal, padded to the field
width; read as an optional sign followed by at least one digit. -/
def intIO : ScalarIO Int where
  write := fun f n => padField f (toString n).toList
  read := fun cs =>
    let (negative, ds) := match cs with
      | '-' :: r => (true, r)
      | '+' :: r => (false, r)
      | r => (false, r)
    match ds with
    | d :: _ =>
      if d.isDigit then
        let (n, rest) := readNat 0 ds
        some (if negative then -(n : Int) else n, rest)
      else none
    | [] => none

/-- [complex.ops]/10: `is >> x` on a string, for the checks. -/
private def ex (s : String) : Option (Complex Int × String) :=
  (extract intIO s.toList).map fun (z, r) => (z, String.ofList r)

-- [complex.ops]/10: the three forms.
#guard ex "7" == some (⟨7, 0⟩, "")
#guard ex "(7)" == some (⟨7, 0⟩, "")
#guard ex "(7,-3)" == some (⟨7, -3⟩, "")
-- [complex.ops]/13: whitespace is skipped before each simpler extraction.
#guard ex "  ( 7 , -3 ) tail" == some (⟨7, -3⟩, " tail")
-- [complex.ops]/11: bad input.
#guard ex "(7,-3" == none && ex "(7;3)" == none && ex "x" == none && ex "(,3)" == none
#guard extractOutcome intIO true "(7".toList == ⟨true, true⟩
#guard extractOutcome intIO false "(7".toList == ⟨true, false⟩
#guard extractOutcome intIO true "(7)".toList == ⟨false, false⟩
-- [complex.ops]/14: insertion, with the width applied to the whole text.
#guard String.ofList (insert intIO {} ⟨7, -3⟩) == "(7,-3)"
#guard String.ofList (insert intIO { width := 10 } ⟨7, -3⟩) == "    (7,-3)"
#guard String.ofList (insert intIO { width := 10, left := true, fill := '*' } ⟨7, -3⟩) ==
  "(7,-3)****"
#guard ex (String.ofList (insert intIO { width := 12 } ⟨12, 34⟩)) == some (⟨12, 34⟩, "")

end CppStd.Numerics.Part01
