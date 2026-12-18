import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Integer
import CppStd.Lex.Token
import CppStd.Grammar

/-!
# [lex.fcon] Floating-point literals
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.fcon]/1: `floating-suffix`. -/
inductive FloatSuffix where
  | none | f | F | l | L | f16 | F16 | bf16 | BF16 | f32 | F32 | f64 | F64 | f128 | F128
  deriving Repr, DecidableEq, Inhabited

/-- [lex.fcon]/1: a floating-point literal, parsed into its parts. -/
structure FloatLiteral where
  /-- `true` for a hexadecimal literal (`0x` / `0X`). -/
  hexadecimal : Bool
  /-- The digit sequence before the point (empty only if a point is
  present; `fractional-constant` allows it, `hexadecimal-fractional-constant`
  requires a nonempty part on at least one side). -/
  intPart : List Nat
  /-- The digit sequence after the point. -/
  fracPart : List Nat
  /-- The exponent (with its sign); required for hexadecimal literals. -/
  exponent : Option Int
  /-- The suffix. -/
  suffix : FloatSuffix
  deriving Repr, DecidableEq

/-- The base of the significand: 10 or 16. -/
def FloatLiteral.base (l : FloatLiteral) : Nat := if l.hexadecimal then 16 else 10

/-- The exponent marker: `p`/`P` or `e`/`E`. -/
def isExponentMarker (hex : Bool) (c : TChar) : Bool :=
  if hex then c == 'p' || c == 'P' else c == 'e' || c == 'E'

/-- Value of a digit sequence in the given base, ignoring separators. -/
def placeValue (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * base ^ ds.length + placeValue base ds

/-- The scaled value `M × 10^E` or `M × 2^E`, as a fraction `num / den`
with `den > 0`: `M` is the significand with the fractional part scaled. -/
def FloatLiteral.scaled (l : FloatLiteral) : Nat × Nat :=
  let base := l.base
  let expBase := if l.hexadecimal then 2 else 10
  let m := placeValue base l.intPart * base ^ l.fracPart.length + placeValue base l.fracPart
  let e := l.exponent.getD 0
  if 0 ≤ e then (m * expBase ^ Int.toNat e, base ^ l.fracPart.length)
  else (m, base ^ l.fracPart.length * expBase ^ Int.toNat (-e))

/-- Two fractions are equal as rationals. -/
def FracEq (a b : Nat × Nat) : Prop := a.1 * b.2 = b.1 * a.2

theorem FracEq.refl (a : Nat × Nat) : FracEq a a := rfl

theorem FracEq.comm {a b} (h : FracEq a b) : FracEq b a := by unfold FracEq at *; omega

instance (a b : Nat × Nat) : Decidable (FracEq a b) := by unfold FracEq; exact Nat.decEq _ _

/-- [lex.fcon]/2: `49.625` and `0xC.68p+2` denote the same value. -/
example : FracEq (⟨false, [4, 9], [6, 2, 5], none, .none⟩ : FloatLiteral).scaled
    (⟨true, [0xC], [6, 8], some 2, .none⟩ : FloatLiteral).scaled := by
  decide

/-- [lex.fcon]/2: `1.602'176'565e-19`, `1.602176565e-19`, `1.602176565E-19`
and `1.602176565e+19` (the last denotes a different value). -/
theorem e19_variants :
    FracEq (⟨false, [1], [6,0,2,1,7,6,5,6,5], some (-19 : Int), .none⟩ : FloatLiteral).scaled
      (⟨false, [1], [6,0,2,1,7,6,5,6,5], some (-19 : Int), .f64⟩ : FloatLiteral).scaled := by
  decide

/-- Parse a digit sequence with `'` separators in the given base. -/
def scanDigits (base : Nat) : List TChar → List Nat × List TChar
  | c :: cs =>
    if c == '\'' then scanDigits base cs
    else match digitValue c with
      | some d => if d < base then let (ds, r) := scanDigits base cs; (d :: ds, r) else ([], c :: cs)
      | none => ([], c :: cs)
  | [] => ([], [])

/-- Scan an optionally signed exponent. -/
def scanExponent : List TChar → Option (Int × List TChar)
  | c :: cs =>
    if isDigit c then let (ds, r) := scanDigits 10 (c :: cs); some (Int.ofNat (placeValue 10 ds), r)
    else if c == '+' || c == '-' then
      match scanDigits 10 cs with
      | ([], _) => none
      | (ds, r) => some ((if c == '-' then -1 else 1) * Int.ofNat (placeValue 10 ds), r)
    else none
  | [] => none

/-- Parse a floating-point suffix. -/
def scanFloatSuffix : List TChar → FloatSuffix × List TChar
  | 'f' :: '1' :: '6' :: cs => (.f16, cs)
  | 'F' :: '1' :: '6' :: cs => (.F16, cs)
  | 'b' :: 'f' :: '1' :: '6' :: cs => (.bf16, cs)
  | 'B' :: 'F' :: '1' :: '6' :: cs => (.BF16, cs)
  | 'f' :: '3' :: '2' :: cs => (.f32, cs)
  | 'F' :: '3' :: '2' :: cs => (.F32, cs)
  | 'f' :: '6' :: '4' :: cs => (.f64, cs)
  | 'F' :: '6' :: '4' :: cs => (.F64, cs)
  | 'f' :: '1' :: '2' :: '8' :: cs => (.f128, cs)
  | 'F' :: '1' :: '2' :: '8' :: cs => (.F128, cs)
  | 'f' :: cs => (.f, cs)
  | 'F' :: cs => (.F, cs)
  | 'l' :: cs => (.l, cs)
  | 'L' :: cs => (.L, cs)
  | cs => (.none, cs)

/-- Parse a `floating-point-literal`. -/
def parseFloatLiteral : List TChar → Option (FloatLiteral × List TChar)
  | '0' :: x :: cs =>
    if x == 'x' || x == 'X' then
      let (ip, r) := scanDigits 16 cs
      match r with
      | '.' :: r' => let (fp, r2) := scanDigits 16 r'; finish true ip fp r2
      | _ => finish true ip [] r
    else parseDecimal ('0' :: x :: cs)
  | cs => parseDecimal cs
where
  /-- Finish a hexadecimal literal: a `p`-exponent and suffix are required. -/
  finish (hex : Bool) (ip fp : List Nat) : List TChar → Option (FloatLiteral × List TChar)
    | m :: cs =>
      if isExponentMarker hex m then
        match scanExponent cs with
        | some (e, r) =>
          let (s, r') := scanFloatSuffix r
          if ip.length + fp.length > 0 then some (⟨hex, ip, fp, some e, s⟩, r') else none
        | none => none
      else if hex then none
      else let (s, r) := scanFloatSuffix (m :: cs); some (⟨hex, ip, fp, none, s⟩, r)
    | [] => if hex then none else some (⟨false, ip, fp, none, .none⟩, [])
  /-- Parse a decimal literal. -/
  parseDecimal : List TChar → Option (FloatLiteral × List TChar)
    | '.' :: cs =>
      let (fp, r) := scanDigits 10 cs
      if fp.isEmpty then none else finish false [] fp r
    | c :: cs =>
      let (ip, r) := scanDigits 10 (c :: cs)
      match r with
      | '.' :: r' => let (fp, r2) := scanDigits 10 r'; finish false ip fp r2
      | _ => if ip.isEmpty then none else finish false ip [] r
    | [] => none

#guard parseFloatLiteral "49.625".toList = some (⟨false, [4, 9], [6, 2, 5], none, .none⟩, [])
#guard parseFloatLiteral "0xC.68p+2".toList = some (⟨true, [12], [6, 8], some 2, .none⟩, [])
#guard parseFloatLiteral "1.602'176'565e-19".toList = some (⟨false, [1], [6,0,2,1,7,6,5,6,5], some (-19), .none⟩, [])
#guard parseFloatLiteral "1e-19f".toList = some (⟨false, [1], [], some (-19), .f⟩, [])
#guard parseFloatLiteral ".5E+3".toList = some (⟨false, [], [5], some 3, .none⟩, [])
#guard parseFloatLiteral "0x1p3".toList = some (⟨true, [1], [], some 3, .none⟩, [])
#guard parseFloatLiteral "0x1.8p3f128".toList = some (⟨true, [1], [8], some 3, .f128⟩, [])
#guard parseFloatLiteral "1.f16".toList = some (⟨false, [1], [], none, .f16⟩, [])
#guard parseFloatLiteral "0x1".toList = none
#guard parseFloatLiteral "0xp3".toList = none
#guard parseFloatLiteral ".".toList = none

/-- The extended floating-point types of Table [lex.fcon.type], indexed
by their width in bits (`std::bfloat16_t` by `8`). -/
abbrev float16T : Fundamental := .extFloat 16
abbrev bfloat16T : Fundamental := .extFloat 8
abbrev float32T : Fundamental := .extFloat 32
abbrev float64T : Fundamental := .extFloat 64
abbrev float128T : Fundamental := .extFloat 128

/-- [lex.fcon]/1, Table [lex.fcon.type]: the type of a floating-point literal. -/
def FloatLiteral.type (l : FloatLiteral) : Fundamental :=
  match l.suffix with
  | .none => .double
  | .f | .F => .float
  | .l | .L => .longDouble
  | .f16 | .F16 => float16T
  | .bf16 | .BF16 => bfloat16T
  | .f32 | .F32 => float32T
  | .f64 | .F64 => float64T
  | .f128 | .F128 => float128T

#guard (parseFloatLiteral "1f".toList).map (fun (l, _) => l.type) = some .float
#guard (parseFloatLiteral "1".toList).map (fun (l, _) => l.type) = some .double

/-- The set of values representable in a floating-point type is
implementation-defined ([lex.fcon]/1 "either the nearest value or the next
larger or smaller value representable in the type"). We model a type's
format by a predicate on rationals (fractions). -/
structure FpFormat where
  /-- The representable values, as fractions. -/
  representable : Nat × Nat → Bool
  /-- Next larger representable value. -/
  nextLarger : Nat × Nat → Option (Nat × Nat)
  /-- Next smaller representable value. -/
  nextSmaller : Nat × Nat → Option (Nat × Nat)

/-- The rounding outcome of a floating literal. -/
inductive Rounded where
  /-- The scaled value is representable; the value is the scaled value. -/
  | exact
  /-- One of the two adjacent representable values (implementation's choice). -/
  | adjacent
  /-- Either adjacent value may be used, if it exists; `some` for the
  larger one. -/
  | illFormed
  deriving Repr, DecidableEq

/-- [lex.fcon]/1: if the scaled value is representable, the value is that;
otherwise it is an implementation-defined choice between the adjacent
representable values. -/
def FloatLiteral.round (F : FpFormat) (l : FloatLiteral) : Rounded :=
  if F.representable l.scaled then .exact
  else if (F.nextLarger l.scaled).isSome || (F.nextSmaller l.scaled).isSome then .adjacent
  else .illFormed

def FloatLiteral.conformance (F : FpFormat) (l : FloatLiteral) : Conformance :=
  match l.round F with
  | .illFormed => .illFormed
  | _ => .wellFormed

/-- [lex.fcon]/1: a literal whose scaled value is representable has that
value, whatever the type. -/
theorem round_exact_of_representable (F : FpFormat) (l : FloatLiteral) (h : F.representable l.scaled = true) :
    l.round F = .exact := by simp [FloatLiteral.round, h]

end CppStd.Lex.Part01
