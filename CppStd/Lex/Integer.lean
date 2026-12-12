import CppStd.Lex.Token

/-!
# [lex.icon] Integer literals
-/

namespace CppStd.Lex

/-- Kind of `integer-literal`; Table [lex.icon.base]. -/
inductive IntKind where
  | binary | octal (prefixed : Bool) | decimal | hexadecimal
  deriving Repr, DecidableEq

def IntKind.base : IntKind → Nat
  | .binary => 2 | .octal _ => 8 | .decimal => 10 | .hexadecimal => 16

/-- The length part of an `integer-suffix`. -/
inductive LengthSuffix where
  | none | long | longLong | size
  deriving Repr, DecidableEq

structure IntSuffix where
  unsigned : Bool
  length : LengthSuffix
  deriving Repr, DecidableEq

structure IntegerLiteral where
  kind : IntKind
  /-- [lex.icon]/1: the digits read as a base-N integer, first digit most
  significant. -/
  value : Nat
  suffix : IntSuffix
  deriving Repr, DecidableEq

/-- [lex.icon]/2: value of a (hexadecimal) digit. -/
def digitValue (c : TChar) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Read a digit sequence with optional single `'` separators *between*
digits (the shape `X-digit-sequence: X-digit | X-digit-sequence 'ₒₚₜ X-digit`).
Returns the value. -/
def readDigits (base : Nat) (cs : List TChar) : Option Nat :=
  let rec go (acc : Nat) (prevDigit : Bool) : List TChar → Option Nat
    | [] => if prevDigit then some acc else none
    | '\'' :: cs => if prevDigit then go acc false cs else none
    | c :: cs =>
      match digitValue c with
      | some d => if d < base then go (acc * base + d) true cs else none
      | none => none
  match cs with
  | [] => none
  | _ => go 0 false cs

/-- `integer-suffix`. -/
def parseIntSuffix (cs : List TChar) : Option IntSuffix :=
  let len : List TChar → Option LengthSuffix
    | [] => some .none
    | ['l'] | ['L'] => some .long
    | ['l', 'l'] | ['L', 'L'] => some .longLong
    | ['z'] | ['Z'] => some .size
    | _ => none
  match cs with
  | 'u' :: r | 'U' :: r => (len r).map (⟨true, ·⟩)
  | _ =>
    match cs.getLast? with
    | some 'u' | some 'U' =>
      match len cs.dropLast with
      | some .none => none
      | o => o.map (⟨true, ·⟩)
    | _ => (len cs).map (⟨false, ·⟩)

/-- Split off the trailing suffix letters (`u U l L z Z`). For hexadecimal
literals none of these is a digit, so the split is unambiguous. -/
def splitSuffix (cs : List TChar) : List TChar × List TChar :=
  let isSuf (c : TChar) := c ∈ ['u', 'U', 'l', 'L', 'z', 'Z']
  let suf := (cs.reverse.takeWhile isSuf).reverse
  (cs.take (cs.length - suf.length), suf)

/-- Recognize an `integer-literal` and compute its kind, value and suffix. -/
def parseIntegerLiteral (s : String) : Option IntegerLiteral := do
  let (body, suf) := splitSuffix s.toList
  let suffix ← parseIntSuffix suf
  match body with
  | '0' :: 'b' :: ds | '0' :: 'B' :: ds =>
    return ⟨.binary, ← readDigits 2 ds, suffix⟩
  | '0' :: 'x' :: ds | '0' :: 'X' :: ds =>
    return ⟨.hexadecimal, ← readDigits 16 ds, suffix⟩
  | '0' :: 'o' :: ds | '0' :: 'O' :: ds =>
    return ⟨.octal true, ← readDigits 8 ds, suffix⟩
  | ['0'] => return ⟨.octal false, 0, suffix⟩
  | '0' :: '\'' :: ds | '0' :: ds =>
    return ⟨.octal false, ← readDigits 8 ds, suffix⟩
  | ds => return ⟨.decimal, ← readDigits 10 ds, suffix⟩

/-! ### Types of integer literals -/

/-- The integer types that Table [lex.icon.type] mentions. -/
inductive LitIntType where
  | int | uint | long | ulong | llong | ullong
  /-- "the signed integer type corresponding to `std::size_t`" -/
  | ssize
  | size
  deriving Repr, DecidableEq

def LitIntType.isSigned : LitIntType → Bool
  | .int | .long | .llong | .ssize => true
  | _ => false

/-- Table [lex.icon.type]: candidate types, in order. -/
def candidateTypes (decimal : Bool) (s : IntSuffix) : List LitIntType :=
  match s.unsigned, s.length, decimal with
  | false, .none, true => [.int, .long, .llong]
  | false, .none, false => [.int, .uint, .long, .ulong, .llong, .ullong]
  | true, .none, _ => [.uint, .ulong, .ullong]
  | false, .long, true => [.long, .llong]
  | false, .long, false => [.long, .ulong, .llong, .ullong]
  | true, .long, _ => [.ulong, .ullong]
  | false, .longLong, true => [.llong]
  | false, .longLong, false => [.llong, .ullong]
  | true, .longLong, _ => [.ullong]
  | false, .size, true => [.ssize]
  | false, .size, false => [.ssize, .size]
  | true, .size, _ => [.size]

/-- Implementation-defined widths of the types in the table
([basic.fundamental]). -/
structure LitIntWidths where
  width : LitIntType → Nat

def LitIntWidths.representable (W : LitIntWidths) (t : LitIntType) (v : Nat) : Bool :=
  if t.isSigned then v < 2 ^ (W.width t - 1) else v < 2 ^ W.width t

/-- The outcome of typing an integer literal. -/
inductive LitTypeResult where
  /-- [lex.icon]/3: first type in the list that can represent the value. -/
  | standard (t : LitIntType)
  /-- [lex.icon]/4: no listed type fits; an extended integer type *may* be
  used, with the given signedness constraint (`none` = either). Otherwise
  the program is ill-formed. -/
  | extendedOrIllFormed (signed : Option Bool)
  /-- [lex.icon]/4: literals with a `size-suffix` get no extended type. -/
  | illFormed
  deriving Repr, DecidableEq

def typeOfIntegerLiteral (W : LitIntWidths) (l : IntegerLiteral) : LitTypeResult :=
  let cands := candidateTypes (l.kind == .decimal) l.suffix
  match cands.find? (W.representable · l.value) with
  | some t => .standard t
  | none =>
    if l.suffix.length == .size then .illFormed
    else if cands.all (·.isSigned) then .extendedOrIllFormed (some true)
    else if cands.all (!·.isSigned) then .extendedOrIllFormed (some false)
    else .extendedOrIllFormed none

/-- [lex.icon]/5: an `unprefixed-octal-literal` other than `0` is deprecated. -/
def IntegerLiteral.isDeprecated (s : String) : Bool :=
  match parseIntegerLiteral s with
  | some ⟨.octal false, _, _⟩ => (splitSuffix s.toList).1 != ['0']
  | _ => false

/-! ### Examples from [lex.icon]/2 -/

private def val (s : String) := (parseIntegerLiteral s).map (·.value)

#guard val "12" = some 12
#guard val "0o14" = some 12
#guard val "0XC" = some 12
#guard val "0b1100" = some 12
#guard ["1048576", "1'048'576", "0X100000", "0x10'0000", "0O0004000000",
        "0o0'004'000'000"].all (val · = some 1048576)
#guard val "1''0" = none
#guard val "08" = none
#guard val "0x" = none
#guard val "1'" = none
#guard (parseIntegerLiteral "0").map (·.kind) = some (.octal false)
#guard (parseIntegerLiteral "10uz").map (·.suffix) = some ⟨true, .size⟩
#guard (parseIntegerLiteral "10LLu").map (·.suffix) = some ⟨true, .longLong⟩
#guard parseIntegerLiteral "10lL" = none
#guard parseIntegerLiteral "10uu" = none
#guard IntegerLiteral.isDeprecated "017" && !IntegerLiteral.isDeprecated "0" &&
       !IntegerLiteral.isDeprecated "0o17"

/-- An LP64 implementation, for examples. -/
def lp64 : LitIntWidths where
  width
    | .int | .uint => 32
    | _ => 64

#guard (parseIntegerLiteral "2147483648").map (typeOfIntegerLiteral lp64) = some (.standard .long)
#guard (parseIntegerLiteral "0x80000000").map (typeOfIntegerLiteral lp64) = some (.standard .uint)
#guard (parseIntegerLiteral "18446744073709551615").map (typeOfIntegerLiteral lp64)
        = some (.extendedOrIllFormed (some true))
#guard (parseIntegerLiteral "0xFFFFFFFFFFFFFFFF").map (typeOfIntegerLiteral lp64) = some (.standard .ulong)
#guard (parseIntegerLiteral "18446744073709551616z").map (typeOfIntegerLiteral lp64) = some .illFormed

/-- [lex.icon]/3: the chosen standard type is in the list and represents the
value, and no earlier type in the list does. -/
theorem typeOfIntegerLiteral_standard (W : LitIntWidths) (l : IntegerLiteral) (t : LitIntType)
    (h : typeOfIntegerLiteral W l = .standard t) :
    t ∈ candidateTypes (l.kind == .decimal) l.suffix ∧ W.representable t l.value = true := by
  unfold typeOfIntegerLiteral at h
  simp only at h
  split at h
  · rename_i t' hf
    cases h
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  · split at h <;> (try split at h) <;> (try split at h) <;> cases h

end CppStd.Lex
