import CppStd.Core
import CppStd.Lex.Charset

/-!
# [lex.header] Header names
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- `header-name`. -/
inductive HeaderName where
  /-- `<` h-char-sequence `>` -/
  | angle (chars : List TChar)
  /-- `"` q-char-sequence `"` -/
  | quote (chars : List TChar)
  deriving Repr, DecidableEq

/-- `h-char`: any member of the translation character set except new-line
and `>`. -/
def isHChar (c : TChar) : Bool := c ≠ '\n' && c != '>'

/-- `q-char`: any member of the translation character set except new-line
and `"`. -/
def isQChar (c : TChar) : Bool := c ≠ '\n' && c != '"'

/-- The characters a `header-name` may contain: `isAngle` selects h-chars,
otherwise q-chars. -/
def HeaderName.charOk (isAngle : Bool) (c : TChar) : Bool :=
  if isAngle then isHChar c else isQChar c

/-- Parse a `header-name` at the head of a sequence; `none` if it is not
terminated (an incomplete header-name, [lex.phases]/3). -/
def parseHeaderName : List TChar → Option (HeaderName × List TChar)
  | '<' :: cs => parseAux true cs
  | '"' :: cs => parseAux false cs
  | _ => none
where
  parseAux (isAngle : Bool) : List TChar → Option (HeaderName × List TChar)
    | [] => none
    | c :: cs =>
      if isAngle && c == '>' then some (.angle [], cs)
      else if !isAngle && c == '"' then some (.quote [], cs)
      else if HeaderName.charOk isAngle c then
        (parseAux isAngle cs).map fun (h, r) =>
          (match h with | .angle cs' => .angle (c :: cs') | .quote cs' => .quote (c :: cs'), r)
      else none

#guard parseHeaderName "<iostream>".toList = some (.angle "iostream".toList, [])
#guard parseHeaderName "\"a/b.h\" x".toList = some (.quote "a/b.h".toList, " x".toList)
#guard parseHeaderName "<a>b".toList = some (.angle "a".toList, "b".toList)
#guard parseHeaderName "<a\nb>".toList = none
#guard parseHeaderName "\"a".toList = none
#guard parseHeaderName "x".toList = none

/-- [lex.header]/2: the characters whose appearance in an `h-char-sequence`
or `q-char-sequence` is conditionally-supported with implementation-defined
semantics: `'`, `\`, `/*`, `//`, and (in an `h-char-sequence` only) `"`. -/
inductive HeaderSpecial where
  | apostrophe | backslash | slashSlash | slashStar | quotationMark
  deriving Repr, DecidableEq, Inhabited

/-- Whether the special character may appear in the given kind of sequence. -/
def HeaderSpecial.allowedIn (isAngle : Bool) : HeaderSpecial → Bool
  | .quotationMark => isAngle
  | _ => true

/-- [lex.header]/2: the implementation-defined meaning of a special character
in a header-name. -/
structure HeaderCharBehavior where
  /-- The meaning assigned; `none` means the appearance is not supported
  (the program is ill-formed). -/
  meaning : HeaderSpecial → Option (List TChar)
  deriving Inhabited

/-- [lex.header]/1: the implementation-defined mapping of the character
sequences in header names to headers or external source file names. -/
structure HeaderMap where
  /-- Headers and external source files. -/
  Header : Type
  /-- The mapping. -/
  lookup : HeaderName → Option Header

instance : Inhabited HeaderMap where default := ⟨Unit, fun _ => none⟩

instance : Inhabited HeaderCharBehavior where default := ⟨fun _ => none⟩

/-- The text of a header name, as a list of characters. -/
def HeaderName.chars : HeaderName → List TChar
  | .angle cs => cs
  | .quote cs => cs

/-- Whether a header-name contains any conditionally-supported character. -/
def HeaderName.specials (h : HeaderName) : List HeaderSpecial :=
  let isAngle := match h with | .angle _ => true | _ => false
  let cs := h.chars
  let hasSq := cs.zip cs.tail |>.any fun (a, b) => a == '/' && b == '/'
  let hasSl := cs.zip cs.tail |>.any fun (a, b) => a == '/' && b == '*'
  (if cs.contains '\'' then [HeaderSpecial.apostrophe] else []) ++
  (if cs.contains '\\' then [HeaderSpecial.backslash] else []) ++
  (if hasSl then [HeaderSpecial.slashStar] else []) ++
  (if hasSq then [HeaderSpecial.slashSlash] else []) ++
  (if isAngle && cs.contains '"' then [HeaderSpecial.quotationMark] else [])

/-- [lex.header]/2: the header name is supported under the behavior if every
special character in it has a meaning. -/
def HeaderName.supported (B : HeaderCharBehavior) (h : HeaderName) : Bool :=
  h.specials.all fun s => (B.meaning s).isSome

#guard (HeaderName.angle "a'b".toList).specials = [HeaderSpecial.apostrophe]
#guard (HeaderName.quote "a\"b".toList).specials = []
#guard (HeaderName.angle "a\"b//c".toList).specials = [HeaderSpecial.slashSlash, HeaderSpecial.quotationMark]

end CppStd.Lex.Part01
