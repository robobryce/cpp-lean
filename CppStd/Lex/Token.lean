import CppStd.Lex.Charset

/-!
# [lex.name], [lex.key], [lex.digraph], [lex.operators], [lex.token]
-/

namespace CppStd.Lex

/-! ## [lex.name] Identifiers -/

/-- `nondigit`. -/
def isNondigit (c : TChar) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- `digit`. -/
def isDigit (c : TChar) : Bool := '0' ≤ c && c ≤ '9'

/-- The Unicode data that [lex.name] and [lex.universal.char] defer to the
Unicode Standard for. -/
structure UnicodeData where
  /-- `XID_Start` or `ID_Compat_Math_Start`. -/
  idStart : TChar → Bool
  /-- `XID_Continue` or `ID_Compat_Math_Continue`. -/
  idContinue : TChar → Bool
  /-- Normalization Form C conformance of a character sequence. -/
  isNFC : List TChar → Bool
  /-- Character names and name aliases (Unicode Standard 4.8). -/
  named : String → Option TChar
  /-- General category Cc etc.: "control character". -/
  isControl : TChar → Bool

variable (U : UnicodeData)

/-- `identifier-start`. -/
def isIdentifierStart (c : TChar) : Bool := isNondigit c || U.idStart c

/-- `identifier-continue`. -/
def isIdentifierContinue (c : TChar) : Bool :=
  isDigit c || isNondigit c || U.idContinue c

/-- `identifier`: an identifier-start followed by identifier-continues. -/
def isIdentifierSyntax : List TChar → Bool
  | [] => false
  | c :: cs => isIdentifierStart U c && cs.all (isIdentifierContinue U)

/-- [lex.name]/1: ill-formed if an identifier is not in NFC. -/
def WellFormedIdentifier (cs : List TChar) : Prop :=
  isIdentifierSyntax U cs = true ∧ U.isNFC cs = true

/-- Table [lex.name.special]: identifiers with special meaning. -/
def specialIdentifiers : List String :=
  ["final", "import", "module", "override", "post", "pre"]

/-- [lex.name]/3, first bullet: contains `__` or begins with underscore
followed by an uppercase letter — reserved for any use. -/
def isReservedAnyUse (s : String) : Bool :=
  let cs := s.toList
  let rec hasUnun : List Char → Bool
    | '_' :: '_' :: _ => true
    | _ :: cs => hasUnun cs
    | [] => false
  hasUnun cs ||
    match cs with
    | '_' :: c :: _ => 'A' ≤ c && c ≤ 'Z'
    | _ => false

/-- [lex.name]/3, second bullet: begins with an underscore — reserved as a
name in the global namespace. -/
def isReservedGlobal (s : String) : Bool := s.toList.head? == some '_'

/-! ## [lex.key] Keywords -/

/-- Table [lex.key]. -/
def keywords : List String :=
  ["alignas", "alignof", "asm", "auto", "bool", "break", "case", "catch",
   "char", "char8_t", "char16_t", "char32_t", "class", "concept", "const",
   "consteval", "constexpr", "constinit", "const_cast", "continue",
   "contract_assert", "co_await", "co_return", "co_yield", "decltype",
   "default", "delete", "do", "double", "dynamic_cast", "else", "enum",
   "explicit", "export", "extern", "false", "float", "for", "friend", "goto",
   "if", "inline", "int", "long", "mutable", "namespace", "new", "noexcept",
   "nullptr", "operator", "private", "protected", "public", "register",
   "reinterpret_cast", "requires", "return", "short", "signed", "sizeof",
   "static", "static_assert", "static_cast", "struct", "switch", "template",
   "this", "thread_local", "throw", "true", "try", "typedef", "typeid",
   "typename", "union", "unsigned", "using", "virtual", "void", "volatile",
   "wchar_t", "while"]

/-- Table [lex.key.digraph]: alternative representations, reserved. -/
def alternativeRepresentations : List String :=
  ["and", "and_eq", "bitand", "bitor", "compl", "not", "not_eq", "or",
   "or_eq", "xor", "xor_eq"]

theorem keywords_nodup : keywords.Nodup := by decide
theorem keywords_disjoint_alternatives :
    ∀ k ∈ keywords, k ∉ alternativeRepresentations := by decide

/-! ## [lex.digraph] Alternative tokens -/

/-- Table [lex.digraph]: (alternative, primary). -/
def alternativeTokens : List (String × String) :=
  [("<%", "{"), ("%>", "}"), ("<:", "["), (":>", "]"), ("%:", "#"),
   ("%:%:", "##"), ("and", "&&"), ("bitor", "|"), ("or", "||"), ("xor", "^"),
   ("compl", "~"), ("bitand", "&"), ("and_eq", "&="), ("or_eq", "|="),
   ("xor_eq", "^="), ("not", "!"), ("not_eq", "!=")]

/-- [lex.digraph]/2: "each alternative token behaves the same as its primary
token, except for its spelling": the primary spelling of a token spelling. -/
def primarySpelling (s : String) : String :=
  (alternativeTokens.lookup s).getD s

theorem primarySpelling_idem (s : String) (h : s ∈ alternativeTokens.map (·.1)) :
    primarySpelling (primarySpelling s) = primarySpelling s := by
  revert s; decide

/-- Every word-like alternative token is exactly a reserved alternative
representation of [lex.key]/2. -/
theorem alternativeRepresentations_eq :
    ∀ s, s ∈ alternativeRepresentations ↔
      (s ∈ alternativeTokens.map (·.1) ∧ s.toList.all isNondigit) := by
  intro s
  constructor
  · intro h; revert s; decide
  · rintro ⟨h, h2⟩; revert s; decide

/-! ## [lex.operators] -/

/-- `preprocessing-operator`. -/
def preprocessingOperators : List String := ["#", "##", "%:", "%:%:"]

/-- `operator-or-punctuator`. -/
def operatorsAndPunctuators : List String :=
  ["{", "}", "[", "]", "(", ")", "[:", ":]",
   "<%", "%>", "<:", ":>", ";", ":", "...",
   "?", "::", ".", ".*", "->", "->*", "^^", "~",
   "!", "+", "-", "*", "/", "%", "^", "&", "|",
   "=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=",
   "==", "!=", "<", ">", "<=", ">=", "<=>", "&&", "||",
   "<<", ">>", "<<=", ">>=", "++", "--", ",",
   "and", "or", "xor", "not", "bitand", "bitor", "compl",
   "and_eq", "or_eq", "xor_eq", "not_eq"]

theorem operatorsAndPunctuators_nodup : operatorsAndPunctuators.Nodup := by decide

end CppStd.Lex
