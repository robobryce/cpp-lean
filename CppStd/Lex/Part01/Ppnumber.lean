import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Integer
import CppStd.Lex.Token

/-!
# [lex.ppnumber] Preprocessing numbers
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- A minimal Unicode data instance for examples: no extended identifier
characters, every sequence normalized, no named characters, C0 and DEL
controls. -/
def asciiUnicode : UnicodeData where
  idStart := fun _ => false
  idContinue := fun _ => false
  isNFC := fun _ => true
  named := fun _ => none
  isControl := fun c => c.toNat < 0x20 || c.toNat == 0x7f

variable (U : UnicodeData)

/-- Whether a character can follow a pp-number's final `e`, `E`, `p` or
`P`: a `sign`. -/
def isSign (c : TChar) : Bool := c == '+' || c == '-'

/-- [lex.ppnumber] grammar: the longest prefix that is a `pp-number`.
Returns the pp-number's spelling and the remainder. -/
def scanPpNumber : List TChar → Option (List TChar × List TChar)
  | '.' :: c :: cs => if isDigit c then some (go ('.' :: [c]) cs) else none
  | c :: cs => if isDigit c then some (go [c] cs) else none
  | [] => none
where
  /-- Continue a pp-number `n`: `n identifier-continue`, `n ' digit`,
  `n ' nondigit`, `n e sign`, `n E sign`, `n p sign`, `n P sign`, `n .`. -/
  go (acc : List TChar) : List TChar → List TChar × List TChar
    | c :: s :: cs' =>
      if (c == 'e' || c == 'E' || c == 'p' || c == 'P') && isSign s then
        go (acc ++ [c, s]) cs'
      else if c == '.' || isIdentifierContinue U c then go (acc ++ [c]) (s :: cs')
      else if c == '\'' && (isDigit s || isNondigit s) then go (acc ++ [c, s]) cs'
      else (acc, c :: s :: cs')
    | [c] => if c == '.' || isIdentifierContinue U c then go (acc ++ [c]) [] else (acc, [c])
    | [] => (acc, [])
  termination_by cs => cs.length

/-- [lex.ppnumber]/2: a preprocessing number does not have a type or a value
until it is successfully converted. -/
structure PpNumber (U : UnicodeData) where
  /-- The spelling. -/
  spelling : List TChar
  /-- It scans as a pp-number consuming the entire spelling. -/
  scans : scanPpNumber U spelling = some (spelling, [])
  deriving Repr

/-- The spelling of a pp-number as a string. -/
def PpNumber.string (U : UnicodeData) (n : PpNumber U) : String := String.mk n.spelling

#guard scanPpNumber asciiUnicode "12".toList = some ("12".toList, [])
#guard scanPpNumber asciiUnicode ".5e+3".toList = some (".5e+3".toList, [])
#guard scanPpNumber asciiUnicode "0xe+foo".toList = some ("0xe+foo".toList, [])
#guard scanPpNumber asciiUnicode "1E1".toList = some ("1E1".toList, [])
#guard scanPpNumber asciiUnicode "1'000".toList = some ("1'000".toList, [])
#guard scanPpNumber asciiUnicode "1'".toList = some ("1".toList, "'".toList)
#guard scanPpNumber asciiUnicode "1e".toList = some ("1e".toList, ([] : List TChar))
#guard scanPpNumber asciiUnicode "1e+foo".toList = some ("1e+foo".toList, ([] : List TChar))
#guard scanPpNumber asciiUnicode "3.14f".toList = some ("3.14f".toList, [])
#guard scanPpNumber asciiUnicode "x".toList = none
#guard scanPpNumber asciiUnicode ".e".toList = none

-- [lex.ppnumber]/1: integer literals and floating-point literals are
-- lexically pp-numbers (checked on the draft's examples).
#guard ["12", "0o14", "0XC", "0b1100", "1'048'576", "10LLu"].all
  (fun s => scanPpNumber asciiUnicode s.toList == some (s.toList, []))
#guard ["49.625", "0xC.68p+2", "1.602'176'565e-19", "1e-19f"].all
  (fun s => scanPpNumber asciiUnicode s.toList == some (s.toList, []))

end CppStd.Lex.Part01
