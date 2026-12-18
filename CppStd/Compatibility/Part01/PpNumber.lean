import CppStd.Compatibility.Part01.Core

/-!
# Preprocessing numbers and macro arguments ([lex.ppnumber], [cpp.replace])

Executable models shared by the [diff.cpp14.lex] and [diff.cpp11.lex] entries.
-/

namespace CppStd.Compatibility.Part01

/-- Whether `c` continues a `pp-number` whose last consumed character is
`prev` ([lex.ppnumber]): digits, nondigits and `.` always; a sign after
`e`/`E` always; a sign after `p`/`P` since C++ 2017 ([diff.cpp14.lex]) and
a `'` separating digits since C++ 2014 ([diff.cpp11.lex]). -/
def ppContinue (r : Revision) (prev c : Char) : Bool :=
  CppStd.Lex.isDigit c || CppStd.Lex.isNondigit c || c == '.' ||
    ((c == '+' || c == '-') &&
      (prev == 'e' || prev == 'E' || (.cpp14 < r && (prev == 'p' || prev == 'P')))) ||
    (.cpp11 < r && c == '\'' && prev.isDigit)

/-- The characters of a `pp-number` after its first digit. -/
def ppNumberChars (r : Revision) (prev : Char) : List Char → List Char
  | [] => []
  | c :: rest => if ppContinue r prev c then c :: ppNumberChars r c rest else []

/-- Read a `pp-number` at the start of `cs` (which begins with a digit). -/
def readPpNumber (r : Revision) (cs : List Char) : Option (String × List Char) :=
  match cs with
  | d :: rest =>
    let body := ppNumberChars r d rest
    some (String.ofList (d :: body), rest.drop body.length)
  | [] => none

/-- A character literal: from `'` up to and including the next `'`. -/
def readCharLiteral (cs : List Char) : Option (String × List Char) :=
  match cs with
  | '\'' :: rest =>
    let (body, rest') := rest.span (· != '\'')
    match rest' with
    | '\'' :: rest'' => some (String.ofList ('\'' :: body ++ ['\'']), rest'')
    | _ => none
  | _ => none

/-- Lex a character sequence into preprocessing tokens for the macro
examples, with `fuel` tokens at most (enough when at least the number of
characters): whitespace-separated pp-numbers (per revision), character
literals, identifiers and single-character operators. -/
def lexFuel (r : Revision) : Nat → List Char → List String
  | 0, _ => []
  | _fuel + 1, [] => []
  | fuel + 1, c :: rest =>
    if CppStd.Lex.isWhitespace c then lexFuel r fuel rest
    else if CppStd.Lex.isDigit c then
      match readPpNumber r (c :: rest) with
      | some (t, rest') => t :: lexFuel r fuel rest'
      | none => []
    else if c == '\'' then
      match readCharLiteral (c :: rest) with
      | some (t, rest') => t :: lexFuel r fuel rest'
      | none => []
    else if CppStd.Lex.isNondigit c then
      let (w, rest') := rest.span fun d => CppStd.Lex.isNondigit d || CppStd.Lex.isDigit d
      String.ofList (c :: w) :: lexFuel r fuel rest'
    else String.ofList [c] :: lexFuel r fuel rest

/-- Lexing with fuel equal to the number of characters; each token consumes at
least one character, so the fuel is sufficient. -/
def lexPp (r : Revision) (cs : List Char) : List String := lexFuel r cs.length cs

/-- Split a macro argument list at top-level commas (parentheses and
brackets nest; a comma inside them does not separate arguments). -/
def splitMacroArgs : List String → List (List String)
  | [] => []
  | toks =>
    let rec go (depth : Nat) (acc : List String) : List String → List (List String)
      | [] => [acc.reverse]
      | "(" :: rest | "[" :: rest | "{" :: rest => go (depth + 1) (acc) rest -- nested
      | ")" :: rest | "]" :: rest | "}" :: rest => go (depth - 1) acc rest
      | "," :: rest => if depth == 0 then acc.reverse :: go 0 [] rest else go depth ("," :: acc) rest
      | t :: rest => go depth (t :: acc) rest
    go 0 [] toks

/-- Token paste ([cpp.concat]): pasting `l` with the first token of `r`;
the result shall be a single token, otherwise ill-formed (`none`). -/
def paste (r : Revision) (l : String) (rr : List String) : Option (List String) :=
  match rr with
  | [] => none
  | t :: rest =>
    match lexPp r (l ++ t).toList with
    | [single] => some (single :: rest)
    | _ => none

end CppStd.Compatibility.Part01
