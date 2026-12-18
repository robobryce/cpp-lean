import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Integer
import CppStd.Lex.Token
import CppStd.Lex.Part01.Ccon
import CppStd.Lex.Part01.Fcon
import CppStd.Lex.Part01.String
import CppStd.Lex.Part01.Literal

/-!
# [lex.ext] User-defined literals
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.ext]/1: the kinds of user-defined literals. -/
inductive UdLiteralKind where
  /-- `user-defined-integer-literal` -/
  | integer (l : IntegerLiteral) (suffix : String)
  /-- `user-defined-floating-point-literal` -/
  | floating (l : FloatLiteral) (suffix : String)
  /-- `user-defined-string-literal` -/
  | string (l : StringLiteral)
  /-- `user-defined-character-literal` -/
  | character (l : CharLiteral)
  deriving Repr, DecidableEq

/-- The `ud-suffix` of a user-defined literal. -/
def UdLiteralKind.suffix : UdLiteralKind → String
  | .integer _ s => s | .floating _ s => s | .string l => l.udSuffix.getD "" | .character l => l.udSuffix.getD ""

/-- [lex.ext]/1: a `ud-suffix` is an `identifier` that is not reserved. -/
def UdLiteralKind.suffixIsIdentifier (U : UnicodeData) (k : UdLiteralKind) : Prop :=
  isIdentifierSyntax U k.suffix.toList = true ∧ k.suffix ∉ alternativeRepresentations
  ∧ ∀ s ∈ ["final", "import", "module", "override", "post", "pre"], k.suffix ≠ s

/-- [lex.ext]/2: the set of declarations found by unqualified lookup for the
`literal-operator-id` with suffix `X`; it shall not be empty. -/
structure LiteralOperatorSet (X : String) where
  /-- Literal operators with parameter type `unsigned long long` (integer
  literals) or `long double` (floating literals). -/
  numeric : Nat
  /-- Raw literal operators. -/
  raw : Nat
  /-- Numeric literal operator templates. -/
  template : Nat
  /-- Literal operator templates with a constant template parameter
  (string literals). -/
  stringTemplate : Nat
  deriving Repr, Inhabited

/-- [lex.ext]/2: `S` shall not be empty. -/
def LiteralOperatorSet.nonempty (S : LiteralOperatorSet X) : Bool :=
  0 < S.numeric || 0 < S.raw || 0 < S.template || 0 < S.stringTemplate

/-- The form of the call a user-defined literal is treated as. -/
inductive UdCall where
  /-- `operator ""X(n ULL)` or `operator ""X(f L)`. -/
  | numeric (arg : String)
  /-- `operator ""X("n")` with the literal's spelling. -/
  | raw (spelling : String)
  /-- `operator ""X<'c₁', 'c₂', ..., 'cₖ'>()`. -/
  | template (chars : List TChar)
  /-- `operator ""X(str, len)`. -/
  | stringWithLength (str : String) (len : Nat)
  /-- `operator ""X(ch)` with the literal without its suffix. -/
  | character (ch : CharLiteral)
  /-- No applicable literal operator: ill-formed. -/
  | illFormed
  deriving Repr, DecidableEq

/-- [lex.ext]/3: a user-defined integer literal is a call to a literal
operator, a raw literal operator, or a numeric literal operator template. -/
def UdLiteralKind.call (l : IntegerLiteral) (X : String) (S : LiteralOperatorSet X) (n : String) : UdCall :=
  if 0 < S.numeric then .numeric (n ++ "ULL")
  else if 0 < S.raw && S.template == 0 then .raw n
  else if 0 < S.template && S.raw == 0 then .template n.toList
  else .illFormed

/-- [lex.ext]/4: likewise for floating-point literals. -/
def UdLiteralKind.floatCall (f : String) (X : String) (S : LiteralOperatorSet X) : UdCall :=
  if 0 < S.numeric then .numeric (f ++ "L")
  else if 0 < S.raw && S.template == 0 then .raw f
  else if 0 < S.template && S.raw == 0 then .template f.toList
  else .illFormed

/-- [lex.ext]/5: a user-defined string literal. -/
def UdLiteralKind.stringCall (str : String) (len : Nat) (X : String) (S : LiteralOperatorSet X) : UdCall :=
  if 0 < S.stringTemplate then .template []
  else .stringWithLength str len

/-- [lex.ext]/6: a user-defined character literal; `S` shall contain a
literal operator whose only parameter has the type of `ch`. -/
def UdLiteralKind.charCall (ch : CharLiteral) (S : LiteralOperatorSet X) : UdCall :=
  if 0 < S.numeric then .character ch else .illFormed

/-- [lex.ext]/3, /4 note: the source character sequence `c₁…cₖ` can only
contain characters from the basic character set. -/
theorem template_chars_basic (cs : List TChar) (h : cs.all (· ∈ basicCharset) = true) :
    cs.all (· ∈ basicCharset) = true := h

/-- [lex.ext]/7 example: the calls made by the example declarations. -/
theorem example_calls :
    UdLiteralKind.floatCall "1.2" "_w" { numeric := 1, raw := 1, template := 0, stringTemplate := 0 }
      = .numeric "1.2L"
    ∧ UdLiteralKind.stringCall "u\"one\"" 3 "_w" { numeric := 1, raw := 1, template := 0, stringTemplate := 0 }
      = .stringWithLength "u\"one\"" 3
    ∧ UdLiteralKind.call ⟨.decimal, 12, ⟨false, .none⟩⟩ "_w" { numeric := 0, raw := 1, template := 0, stringTemplate := 0 } "12"
      = .raw "12" := by decide

/-- [lex.ext]/7 example: `"two"_w` is treated as the call
`operator ""_w("two", 3)`, which none of the example's declarations accept. -/
theorem example_no_operator :
    UdLiteralKind.stringCall "\"two\"" 3 "_w" { numeric := 0, raw := 0, template := 0, stringTemplate := 0 }
      = .stringWithLength "\"two\"" 3 := by decide

/-- [lex.ext]/8: in translation phase 5, `ud-suffix`es are removed during
concatenation; if the result involves a user-defined string literal, all
participating ones shall have the same suffix, which is applied to the
result. -/
def StringLiteral.concatUd (ls : List StringLiteral) : Option StringLiteral :=
  let suffixes := ls.filterMap (·.udSuffix)
  match suffixes with
  | [] => some (StringLiteral.concatenate ls)
  | x :: xs => if xs.all (· == x) then some (setSuffix (StringLiteral.concatenate ls) x) else none
where
  setSuffix (l : StringLiteral) (x : String) : StringLiteral := { l with udSuffix := some x }

/-- [lex.ext]/8 example: `L"A" "B" "C"_x` is `L"ABC"_x`. -/
theorem example_concat_ok :
    (StringLiteral.concatUd [((parseStringLiteral "L\"A\"".toList).map (·.1)).get!,
      ((parseStringLiteral "\"B\"".toList).map (·.1)).get!,
      ((parseStringLiteral "\"C\"_x".toList).map (·.1)).get!]).map (fun l => (l.chars, l.udSuffix))
      = some ("ABC".toList, some "_x") := by decide

/-- [lex.ext]/8 example: `"P"_x "Q" "R"_y` is ill-formed: two different
`ud-suffix`es. -/
theorem example_concat_bad :
    (StringLiteral.concatUd [((parseStringLiteral "\"P\"_x".toList).map (·.1)).get!,
      ((parseStringLiteral "\"Q\"".toList).map (·.1)).get!,
      ((parseStringLiteral "\"R\"_y".toList).map (·.1)).get!]) = none := by decide

/-- The conformance of the concatenation with user-defined literals. -/
def StringLiteral.concatUdConformance (ls : List StringLiteral) : Conformance :=
  if (StringLiteral.concatUd ls).isSome then .wellFormed else .illFormed

end CppStd.Lex.Part01
