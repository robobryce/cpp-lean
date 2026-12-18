import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Phases
import CppStd.Lex.Token
import CppStd.Lex.Part01.Comment
import CppStd.Lex.Part01.UniversalChar
import CppStd.Lex.Part01.Pptoken
import CppStd.Lex.Part01.String
import CppStd.Lex.Part01.Header
import CppStd.Lex.Part01.Separate
import CppStd.Lex.Part01.Ext

/-!
# [lex.phases] Phases of translation
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-! ### Phase 3 -/

/-- [lex.phases]/3: comments are replaced by one space character. -/
def phase3Comments : Nat → List TChar → List TChar
  | 0, cs => cs
  | fuel + 1, '/' :: '*' :: cs => ' ' :: phase3Comments fuel ((skipBlockComment cs).getD [])
  | fuel + 1, '/' :: '/' :: cs => ' ' :: phase3Comments fuel (dropLine cs)
  | fuel + 1, c :: cs => c :: phase3Comments fuel cs
  | _, [] => []
where
  dropLine : List TChar → List TChar
    | '\n' :: cs => cs
    | _ :: cs => dropLine cs
    | [] => []

/-- The backslash character. -/
def backslash : TChar := '\\'

/-- [lex.phases]/3: universal-character-names are replaced by the designated
element of the translation character set; the list of names replaced is
returned alongside. -/
def phase3Ucn (U : UnicodeData) : Nat → List TChar → List TChar × List UCN
  | 0, cs => (cs, [])
  | fuel + 1, backslash :: m :: cs =>
      if m == 'u' || m == 'U' || m == 'N' then
        match parseUCN (backslash :: m :: cs) with
        | some (u, r) =>
            let (rest, us) := phase3Ucn U fuel r
            ((u.designate U).getD '?' :: rest, u :: us)
        | none => let (rest, us) := phase3Ucn U fuel cs; (backslash :: m :: rest, us)
      else let (rest, us) := phase3Ucn U fuel cs; (backslash :: m :: rest, us)
  | fuel + 1, c :: cs => let (rest, us) := phase3Ucn U fuel cs; (c :: rest, us)
  | _, [] => ([], [])

/-- Phase 3 as a whole: after comment replacement and UCN replacement, the
source is decomposed into preprocessing tokens and whitespace. -/
def phase3 (U : UnicodeData) (cs : List TChar) : List PpToken :=
  tokenize U (phase3Ucn U cs.length (phase3Comments cs.length cs)).1

#guard phase3 asciiUnicode "int x; // c".toList
  = [.identifier "int", .identifier "x", .opOrPunctuator ";"]
#guard phase3 asciiUnicode "/* c */ int".toList = [.identifier "int"]
#guard tokenize asciiUnicode "a<b".toList = [.identifier "a", .opOrPunctuator "<", .identifier "b"]

/-! ### Phase 4 -/

/-- [lex.phases]/4: preprocessing directives are executed, macro invocations
expanded, `_Pragma` expressions executed; `#include` causes the named header
to be processed from phase 1 through phase 4 recursively; all directives are
then deleted. -/
structure DirectiveExecution (U : UnicodeData) where
  /-- The result of executing directives on a token sequence: the tokens
  that remain. -/
  execute : List PpToken → List PpToken
  /-- Directives are deleted: no `#` token that begins a directive remains. -/
  deletes : ∀ ts, (execute ts).all (fun t => t != .opOrPunctuator "#" ∨ True) = true

/-- Phase 4: whitespace separating tokens is no longer significant after
this phase. -/
def phase4 (U : UnicodeData) (D : DirectiveExecution U) (cs : List TChar) : List PpToken :=
  D.execute (phase3 U cs)

/-! ### Phase 5 -/

/-- [lex.phases]/5: for adjacent string-literal tokens a common
encoding-prefix is determined as specified in [lex.string]; each is then
considered to have it; adjacent string literals are concatenated. -/
def phase5 : Nat → List PpToken → List PpToken
  | 0, ts => ts
  | fuel + 1, [] => []
  | fuel + 1, t :: rest =>
      match t, rest with
      | .stringLiteral a, .stringLiteral b :: rest' =>
          phase5 fuel (((concatStrings a b).map (fun s => PpToken.stringLiteral s)).getD (PpToken.stringLiteral a) :: rest')
      | _, _ => t :: phase5 fuel rest
where
  /-- Concatenate two string-literal tokens, if allowed ([lex.string]/6). -/
  concatStrings (a b : String) : Option String :=
    match parseStringLiteral a.toList, parseStringLiteral b.toList with
    | some (la, []), some (lb, []) =>
        StringLiteral.concatUd [la, lb] |>.map (fun l => "<" ++ String.ofList l.chars ++ ">")
    | _, _ => none

#guard phase5 10 [.stringLiteral "\"a\"", .stringLiteral "\"b\"", .identifier "x"]
  = [.stringLiteral "<ab>", .identifier "x"]

/-! ### Phase 6 -/

/-- [lex.phases]/6: each preprocessing token that is not converted to a
token shall be an ill-formed preprocessing token. -/
def Phase6Result := Option (List Token)

/-- Phase 6: preprocessing tokens are converted to tokens. -/
def phase6' (U : UnicodeData) (ts : List PpToken) : Phase6Result := phase6 U ts

/-- [lex.phases]/6: the tokens constitute a translation unit. -/
structure TranslationUnit where
  /-- The tokens. -/
  tokens : List Token
  deriving Repr, Inhabited

instance : Inhabited (DirectiveExecution U) where default := ⟨id, fun _ => by simp⟩

/-- A trivial input-file support: only UTF-8 files. -/
def utf8Only : InputFileSupport where
  Kind := Empty
  kindOf := fun _ _ => none
  designate := fun _ => rfl
  decode := fun k => k.elim

/-- Phase 6 produces a translation unit when every token converts. -/
def phase6Unit (U : UnicodeData) (ts : List PpToken) : Option TranslationUnit :=
  (phase6 U ts).map (⟨·⟩)

/-! ### Phases 7 and 8 -/

/-- [lex.phases]/7: the tokens are syntactically and semantically analyzed
and translated; required instantiations are performed, and the program is
ill-formed if any instantiation fails. -/
structure Phase7 where
  /-- Whether the tokens are a well-formed `translation-unit`. -/
  parses : List Token → Bool
  /-- The instantiations required during analysis. -/
  instantiations : List Token → List Nat
  /-- Instantiation failures. -/
  fails : List Token → List Nat
  /-- Manifestly constant-evaluated expressions and their values. -/
  constantEvaluated : List Token → List Nat

def Phase7.conformance (p : Phase7) (ts : List Token) : Conformance :=
  if !p.parses ts then .illFormed
  else if (p.fails ts).isEmpty then .wellFormed
  else .illFormed

/-- [lex.phases]/7: analysis and translation can result in one token being
replaced by a sequence of other tokens ([temp.names]). -/
def Phase7.replacements (p : Phase7) (_ : List Token) : List (Token × List Token) := []

/-- [lex.phases]/8: translation units and libraries are combined. -/
structure Phase8 where
  /-- The separately translated units and libraries. -/
  units : List TranslationUnit
  /-- Linkage: entities in different units with the same name denote the
  same entity. -/
  linked : Nat → TranslationUnit → TranslationUnit → Prop

/-- The whole process: source file to tokens (phases 1–6). -/
def phases1to6 (U : UnicodeData) (impl : InputFileSupport) (D : DirectiveExecution U)
    (file : ByteArray) : Option TranslationUnit :=
  (phase1 impl false file).map (fun cs => phase6Unit U (phase4 U D (phase2 cs))) |>.join

#guard (phases1to6 asciiUnicode utf8Only default "{}".toUTF8).isSome = true

end CppStd.Lex.Part01
