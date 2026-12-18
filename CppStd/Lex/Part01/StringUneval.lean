import CppStd.Core
import CppStd.Lex.Token
import CppStd.Lex.Part01.String
import CppStd.Lex.Part01.UniversalChar
import CppStd.Lex.Part01.Ppnumber

/-!
# [lex.string.uneval] Unevaluated strings
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.string.uneval]/1: an `unevaluated-string` shall have no encoding
prefix. -/
def StringLiteral.isUnevaluatedOk (l : StringLiteral) : Bool :=
  l.encPrefix == .none && l.udSuffix.isNone

/-- [lex.string.uneval]/2: each universal-character-name and simple escape
sequence is replaced by the member of the translation character set it
denotes; a numeric or conditional escape sequence makes it ill-formed. -/
inductive UnevalStringResult where
  /-- The denoted character sequence. -/
  | chars (cs : List TChar)
  /-- Ill-formed: contains a numeric or conditional escape sequence. -/
  | illFormed
  deriving Repr, DecidableEq

/-- Classify a `\\` escape in an unevaluated string. -/
def unevalEscape : List TChar → Option (TChar × List TChar)
  | c :: cs =>
    if c == 'x' || (isDigit c && c < '8') then none
    else match simpleEscapeDesignated c with
      | some d => some (d, cs)
      | none => some (c, cs)
  | [] => none

/-- Interpret an unevaluated string's characters. -/
def StringLiteral.unevaluated (U : UnicodeData) (l : StringLiteral) : UnevalStringResult :=
  if !l.isUnevaluatedOk then .illFormed
  else
    let rec go : Nat → List TChar → Option (List TChar)
      | _, [] => some []
      | 0, _ => none
      | fuel + 1, '\\' :: m :: cs =>
          if m == 'u' || m == 'U' || m == 'N' then
            (parseUCN ('\\' :: m :: cs)).bind fun (u, r) =>
              (u.designate U).bind fun c => (go fuel r).map (c :: ·)
          else match unevalEscape (m :: cs) with
            | some (d, r) => (go fuel r).map (d :: ·)
            | none => none
      | fuel + 1, c :: cs => (go fuel cs).map (c :: ·)
    match go l.chars.length l.chars with
    | some cs => .chars cs
    | none => .illFormed

#guard (parseStringLiteral "\"a\\nb\"".toList).map (fun (l, _) => l.unevaluated asciiUnicode)
  = some (.chars "a\nb".toList)
#guard (parseStringLiteral "\"\\x41\"".toList).map (fun (l, _) => l.unevaluated asciiUnicode)
  = some .illFormed
#guard (parseStringLiteral "u\"a\"".toList).map (fun (l, _) => l.unevaluated asciiUnicode)
  = some .illFormed

/-- [lex.string.uneval]/3: an unevaluated string is never evaluated; its
interpretation depends on the context. -/
def UnevalStringResult.conformance : UnevalStringResult → Conformance
  | .chars _ => .wellFormed
  | .illFormed => .illFormed

end CppStd.Lex.Part01
