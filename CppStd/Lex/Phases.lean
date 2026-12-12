import CppStd.Lex.Charset

/-!
# [lex.phases] Phases of translation — phases 1 and 2

Phases 1 and 2 are total functions on character sequences and are defined
here executably. Later phases are defined next to the clauses they refer to.
-/

namespace CppStd.Lex

/-! ## Phase 1 -/

/-- Replace each CR LF pair, and each CR not followed by LF, by one new-line
([lex.phases]/1.1). -/
def normalizeNewlines : List TChar → List TChar
  | '\r' :: '\n' :: cs => '\n' :: normalizeNewlines cs
  | '\r' :: cs => '\n' :: normalizeNewlines cs
  | c :: cs => c :: normalizeNewlines cs
  | [] => []

/-- Phase 1 for a UTF-8 file: the file shall be a well-formed UTF-8 code unit
sequence (`none` = ill-formed); it is decoded to scalar values, mapped to
translation characters, and line endings are normalized. -/
def phase1Utf8 (file : ByteArray) : Option (List TChar) :=
  (String.fromUTF8? file).map fun s => normalizeNewlines s.toList

/-- The implementation-defined part of phase 1: other kinds of input file and
how the kind of a file is determined. -/
structure InputFileSupport where
  /-- Kinds of input file other than UTF-8. -/
  Kind : Type
  /-- Determination of the kind; `none` means UTF-8. The draft requires a
  means of designating a file as UTF-8 independent of its content, so the
  determination takes a designation as well as the content. -/
  kindOf : (designatedUtf8 : Bool) → ByteArray → Option Kind
  designate : ∀ f, kindOf true f = none
  /-- Mapping of other kinds of file to translation characters. -/
  decode : Kind → ByteArray → Option (List TChar)

def phase1 (impl : InputFileSupport) (designatedUtf8 : Bool) (file : ByteArray) :
    Option (List TChar) :=
  match impl.kindOf designatedUtf8 file with
  | none => phase1Utf8 file
  | some k => impl.decode k file

theorem normalizeNewlines_no_cr (cs : List TChar) : '\r' ∉ normalizeNewlines cs := by
  fun_induction normalizeNewlines cs <;> simp_all
  rename_i h _; exact fun e => h e.symm

/-! ## Phase 2 -/

/-- Delete a leading U+FEFF byte order mark. -/
def dropBom : List TChar → List TChar
  | '\uFEFF' :: cs => cs
  | cs => cs

theorem length_dropWhile_le' {α} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.dropWhile]; split <;> simp <;> omega

/-- Delete each backslash immediately followed by zero or more whitespace
characters other than new-line followed by a new-line. -/
def splice : List TChar → List TChar
  | [] => []
  | c :: cs =>
    if c = '\\' then
      match _h : cs.dropWhile isHSpace with
      | '\n' :: rest => splice rest
      | _ => c :: splice cs
    else c :: splice cs
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  have := length_dropWhile_le' isHSpace cs
  rw [_h] at this
  simp at this
  omega

/-- A nonempty file not ending in new-line gets one appended. -/
def ensureFinalNewline (cs : List TChar) : List TChar :=
  if cs = [] ∨ cs.getLast? = some '\n' then cs else cs ++ ['\n']

/-- Translation phase 2. -/
def phase2 (cs : List TChar) : List TChar :=
  ensureFinalNewline (splice (dropBom cs))

theorem phase2_ends_in_newline (cs : List TChar) :
    phase2 cs = [] ∨ (phase2 cs).getLast? = some '\n' := by
  unfold phase2 ensureFinalNewline
  split
  · assumption
  · right; simp

/-! ### Examples -/

#guard phase2 "a\\\nb".toList = "ab\n".toList
#guard phase2 "a\\ \t\nb\n".toList = "ab\n".toList
-- only the last backslash on a physical line is eligible
#guard phase2 "a\\\\\nb\n".toList = "a\\b\n".toList
-- [lex.phases] note: splicing can form a universal-character-name
#guard phase2 "\\u00\\\ne9\n".toList = "\\u00e9\n".toList
#guard phase2 [] = []
#guard phase2 "\uFEFFint x;".toList = "int x;\n".toList
#guard normalizeNewlines "a\r\nb\rc\n".toList = "a\nb\nc\n".toList
#guard phase1Utf8 ⟨#[0xff]⟩ = none

end CppStd.Lex
