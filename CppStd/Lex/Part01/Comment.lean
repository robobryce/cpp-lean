import CppStd.Core
import CppStd.Lex.Charset

/-!
# [lex.comment] Comments
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.comment]/1: the two forms of comment. -/
inductive CommentKind where
  /-- `/* ... */`: does not nest. -/
  | block
  /-- `// ...`: ends immediately before the next new-line. -/
  | line
  deriving Repr, DecidableEq, Inhabited

/-- Whether the characters starting at the head of the sequence begin a
comment, and of which kind. -/
def commentStart : List TChar → Option CommentKind
  | '/' :: '*' :: _ => some .block
  | '/' :: '/' :: _ => some .line
  | _ => none

/-- [lex.comment]/1: a `/*` comment terminates with `*/`. The result is the
remainder after `*/`; `none` if the comment is never terminated (an incomplete
comment). The characters `//` and `/*` have no special meaning inside. -/
def skipBlockComment : List TChar → Option (List TChar)
  | '*' :: '/' :: r => some r
  | _ :: r => skipBlockComment r
  | [] => none

/-- [lex.comment]/1: a `//` comment terminates immediately before the next
new-line character; the new-line is retained. -/
def skipLineComment : List TChar → List TChar
  | '\n' :: r => '\n' :: r
  | _ :: r => skipLineComment r
  | [] => []

-- Block comments do not nest: the first asterisk-slash ends the comment.
#guard skipBlockComment " /* */ x".toList = some " x".toList
#guard skipBlockComment "/* /* */ x".toList = some " x".toList
#guard skipBlockComment "/* // */ y".toList = some " y".toList
#guard skipBlockComment "/* unterminated".toList = none
#guard skipBlockComment "*/".toList = some ([] : List TChar)

-- The comment characters have no special meaning within a `//` comment.
#guard skipLineComment " /* // x\ny".toList = "\ny".toList
#guard skipLineComment "// a".toList = ([] : List TChar)

theorem skipLineComment_retains_newline (cs : List TChar) :
    skipLineComment cs = [] ∨ (skipLineComment cs).head? = some '\n' := by
  induction cs with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    by_cases h : c = '\n'
    · simp only [skipLineComment, h]
      exact Or.inr rfl
    · simp only [skipLineComment, ite_eq_right h]
      exact ih

/-- A `//` comment consumes exactly the characters before the next new-line. -/
theorem skipLineComment_len_le (cs : List TChar) : (skipLineComment cs).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    by_cases h : c = '\n'
    · simp only [skipLineComment, h, List.length_cons]; omega
    · simp only [skipLineComment, ite_eq_right h, List.length_cons]
      omega

/-- [lex.pptoken]/2 and [lex.phases]/3: whitespace between preprocessing
tokens consists of comments or whitespace characters or both. -/
inductive Whitespace where
  /-- A run of whitespace characters. -/
  | chars (cs : List TChar)
  /-- A comment; replaced by one space character in phase 3. -/
  | comment (kind : CommentKind)
  deriving Repr, DecidableEq, Inhabited

end CppStd.Lex.Part01
