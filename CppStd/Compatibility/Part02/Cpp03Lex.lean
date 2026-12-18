import CppStd.Compatibility.Part02.Diff
import CppStd.Grammar
import CppStd.Lex.Token
import CppStd.Lex.Integer

/-!
# [diff.cpp03.lex] and [diff.cpp03.expr]: differences from ISO C++03 in
lexical conventions and expressions
-/

namespace CppStd.Compatibility.Part02

/-! ## [diff.cpp03.lex]/1: new kinds of string literals -/

/-- The encoding prefixes of [lex.string] that may immediately precede a `"`
or `'`. The draft lists them as the macro names that are no longer expanded
when adjacent to a string-literal. -/
def encodingPrefixes : List String := ["R", "u8", "u8R", "u", "uR", "U", "UR", "LR"]

/-- Kinds of token used by the examples of this annex. -/
inductive TokenKind where
  /-- identifier or keyword. -/
  | id (name : String)
  /-- string-literal with encoding prefix (empty for none), the characters
  between the delimiters and, for a user-defined literal, its suffix. -/
  | string (enc : String) (contents : String) (udSuffix : Option String)
  /-- operator or punctuator. -/
  | punct (spelling : String)
  deriving Repr, DecidableEq, Inhabited

/-- A preprocessing token, as far as the examples of this annex need it.
`wsBefore` records whether whitespace separated it from the previous token
([lex.pptoken]/2: adjacency is the absence of whitespace). -/
structure Token where
  /-- `true` if whitespace precedes the token (or it starts the file). -/
  wsBefore : Bool
  kind : TokenKind
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp03.lex]/1, this revision: an identifier naming an encoding
prefix and immediately followed (no whitespace) by a string-literal is part
of the literal: the two tokens form one string-literal with that prefix. -/
def mergePrefixes : List Token → List Token
  | [] => []
  | ⟨w, .id n⟩ :: ⟨w', .string "" s suf⟩ :: ts =>
    if n ∈ encodingPrefixes && !w' then
      ⟨w, .string n s suf⟩ :: mergePrefixes ts
    else ⟨w, .id n⟩ :: mergePrefixes (⟨w', .string "" s suf⟩ :: ts)
  | t :: ts => t :: mergePrefixes ts

/-- [diff.cpp03.lex]/2, this revision: a string-literal immediately followed
(no whitespace) by an identifier is one user-defined string-literal token
whose suffix is the identifier. -/
def mergeUserDefined : List Token → List Token
  | [] => []
  | ⟨w, .string p s none⟩ :: ⟨w', .id n⟩ :: ts =>
    if !w' then ⟨w, .string p s (some n)⟩ :: mergeUserDefined ts
    else ⟨w, .string p s none⟩ :: mergeUserDefined (⟨w', .id n⟩ :: ts)
  | t :: ts => t :: mergeUserDefined ts

/-- Token grouping of [lex.pptoken] under the given rules: both mergers apply
in this revision, neither in ISO C++03. -/
def regroup (lang : Lang) (ts : List Token) : List Token :=
  match lang with
  | .cpp => mergeUserDefined (mergePrefixes ts)
  | _ => ts

/-- Replacement of an identifier by an object-like macro whose
replacement-list is a string-literal ([cpp.replace]); the whitespace flag of
the replaced token is kept, so adjacency survives expansion. -/
def expandStringMacros (macros : List (String × String)) : List Token → List Token
  | [] => []
  | ⟨w, .id n⟩ :: ts =>
    match macros.lookup n with
    | some body => ⟨w, .string "" body none⟩ :: expandStringMacros macros ts
    | none => ⟨w, .id n⟩ :: expandStringMacros macros ts
  | t :: ts => t :: expandStringMacros macros ts

/-- Translation phase 5 ([lex.phases]/5): adjacent string-literals with a
common encoding prefix are concatenated. -/
def concatAdjacent : List Token → List Token
  | [] => []
  | ⟨w, .string p s none⟩ :: ⟨w', .string p' s' none⟩ :: ts =>
    if !w' && p == p' then ⟨w, .string p (s ++ s') none⟩ :: concatAdjacent ts
    else ⟨w, .string p s none⟩ :: concatAdjacent (⟨w', .string p' s' none⟩ :: ts)
  | t :: ts => t :: concatAdjacent ts

/-- The characters of all string-literal tokens of a token sequence. -/
def stringContents (ts : List Token) : String :=
  (ts.filterMap fun t => match t.kind with
    | .string _ s _ => some s
    | _ => none).foldl (· ++ ·) ""

/-- The preprocessing tokens of `u8"def"` as ISO C++03 produces them: the
identifier `u8` immediately followed by a string-literal. -/
def tokensU8Def : List Token := [⟨true, .id "u8"⟩, ⟨false, .string "" "def" none⟩]

/- [diff.cpp03.lex]/1: `#define u8 "abc"` followed by `u8"def"`. ISO C++03
expands the macro and concatenates; this revision lexes `u8"def"` as one
UTF-8 string-literal. -/
#guard stringContents (concatAdjacent (expandStringMacros [("u8", "abc")]
        (regroup .cpp03 tokensU8Def))) == "abcdef"
#guard stringContents (concatAdjacent (expandStringMacros [("u8", "abc")]
        (regroup .cpp tokensU8Def))) == "def"

/-- The single token this revision produces for `u8"def"`. -/
theorem regroup_cpp_u8 :
    regroup .cpp tokensU8Def = [⟨true, .string "u8" "def" none⟩] := by decide

/-- In ISO C++03 the identifier is an ordinary macro name and gets expanded. -/
theorem regroup_cpp03_u8 : regroup .cpp03 tokensU8Def = tokensU8Def := rfl

/-- The preprocessing tokens of `"hello"_x`. -/
def tokensHelloX : List Token := [⟨true, .string "" "hello" none⟩, ⟨false, .id "_x"⟩]

/- [diff.cpp03.lex]/2: `"hello"_x` with `#define _x "there"`: two tokens in
ISO C++03 (the macro is expanded), one user-defined string-literal here. -/
#guard stringContents (concatAdjacent (expandStringMacros [("_x", "there")]
        (regroup .cpp03 tokensHelloX))) == "hellothere"
#guard regroup .cpp tokensHelloX = [⟨true, .string "" "hello" (some "_x")⟩]
#guard stringContents (concatAdjacent (expandStringMacros [("_x", "there")]
        (regroup .cpp tokensHelloX))) == "hello"

/-- Entry [diff.cpp03.lex]/1. Rationale: required for new features. -/
def cpp03LexNewStrings : DiffEntry :=
  { label := "diff.cpp03.lex", affected := ["lex.pptoken"], effect := .mayFailToCompileOrDiffer }

/-- Entry [diff.cpp03.lex]/2. Rationale: required for new features. -/
def cpp03LexUserDefined : DiffEntry :=
  { label := "diff.cpp03.lex", affected := ["lex.pptoken"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.lex]/3: new keywords -/

/-- The identifiers that became keywords in this revision and were not
keywords in ISO C++03. -/
def cpp03NewKeywords : List String :=
  ["alignas", "alignof", "char16_t", "char32_t", "constexpr", "decltype", "noexcept",
   "nullptr", "static_assert", "thread_local"]

/-- Every keyword added since ISO C++03 is a keyword of this revision ([lex.key]). -/
theorem cpp03NewKeywords_mem_keywords : ∀ k ∈ cpp03NewKeywords, k ∈ CppStd.Lex.keywords := by
  decide

/-- Unicode data that contributes nothing: with it, `isIdentifierSyntax`
accepts exactly the ASCII identifiers, which is all the new keywords are
made of. -/
def asciiOnly : CppStd.Lex.UnicodeData where
  idStart := fun _ => false
  idContinue := fun _ => false
  isNFC := fun _ => true
  named := fun _ => none
  isControl := fun _ => false

/-- The same spellings are also identifiers lexically ([lex.name]), so a program
using them as identifiers is valid ISO C++03 code that fails to compile here. -/
theorem cpp03NewKeywords_identifierSyntax :
    ∀ k ∈ cpp03NewKeywords, CppStd.Lex.isIdentifierSyntax asciiOnly k.toList = true := by
  decide

/-- [diff.cpp03.lex]/3: a declaration using one of the names as an
identifier is well-formed under ISO C++03 and ill-formed here. -/
def identifierConformance (lang : Lang) (name : String) : Conformance :=
  if name ∈ CppStd.Lex.keywords then
    if lang == .cpp03 && name ∈ cpp03NewKeywords then .wellFormed else .illFormed
  else .wellFormed

#guard identifierConformance .cpp03 "nullptr" == Conformance.wellFormed
#guard identifierConformance .cpp "nullptr" == Conformance.illFormed
#guard identifierConformance .cpp "int" == Conformance.illFormed
#guard identifierConformance .cpp "x" == Conformance.wellFormed

/-- Entry [diff.cpp03.lex]/3. Rationale: required for new features. -/
def cpp03LexKeywords : DiffEntry :=
  { label := "diff.cpp03.lex", affected := ["lex.key"], effect := .becomesIllFormed }

/-! ## [diff.cpp03.lex]/4: type of integer literals -/

/-- Table [lex.icon.type] as it read in ISO C++03: the candidate types of an
unsuffixed integer literal. -/
def candidateTypesCpp03 (decimal : Bool) : List CppStd.Lex.LitIntType :=
  if decimal then [.int, .long, .ulong] else [.int, .uint, .long, .ulong]

/-- [lex.icon]/2 under ISO C++03: the first candidate type that can
represent the value. -/
def typeOfIntegerLiteralCpp03 (W : CppStd.Lex.LitIntWidths) (l : CppStd.Lex.IntegerLiteral) :
    CppStd.Lex.LitTypeResult :=
  match (candidateTypesCpp03 (l.kind == .decimal)).find? (W.representable · l.value) with
  | some t => .standard t
  | none => .extendedOrIllFormed none

/-- The widths of a typical ISO C++03 implementation (ILP32 with a 64-bit
`long long`). -/
def cpp03Widths : CppStd.Lex.LitIntWidths where
  width
    | .int | .uint | .long | .ulong => 32
    | _ => 64

/- [diff.cpp03.lex]/4: `2147483648` has type `unsigned long` in ISO C++03
and `signed long long` here. -/
#guard (CppStd.Lex.parseIntegerLiteral "2147483648").map (typeOfIntegerLiteralCpp03 cpp03Widths)
        = some (.standard .ulong)
#guard (CppStd.Lex.parseIntegerLiteral "2147483648").map (CppStd.Lex.typeOfIntegerLiteral cpp03Widths)
        = some (.standard .llong)

/- Both standards agree for values that fit in `int`. -/
#guard (CppStd.Lex.parseIntegerLiteral "12").map (typeOfIntegerLiteralCpp03 cpp03Widths)
        = some (.standard .int)

/-- Entry [diff.cpp03.lex]/4. Rationale: C99 compatibility. -/
def cpp03LexIcon : DiffEntry :=
  { label := "diff.cpp03.lex", affected := ["lex.icon"], effect := .semanticsChanged }

/-- All entries of [diff.cpp03.lex]. -/
def cpp03LexEntries : List DiffEntry :=
  [cpp03LexNewStrings, cpp03LexUserDefined, cpp03LexKeywords, cpp03LexIcon]

end CppStd.Compatibility.Part02
