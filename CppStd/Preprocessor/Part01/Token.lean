import CppStd.Lex.Token
import CppStd.Lex.Integer

/-!
# Preprocessing tokens ([lex.pptoken]) as used by [cpp]

A minimal executable lexer for preprocessing tokens, so that the directives of
[cpp] can be parsed from source text and the draft's examples can be checked.
Only what [cpp] needs is modelled: raw string literals are lexed as an
identifier followed by an ordinary string-literal.
-/

namespace CppStd.Preprocessor.Part01

/-- Whitespace immediately preceding a preprocessing token. -/
inductive Ws where
  /-- No whitespace. -/
  | none
  /-- Space, character tabulation, or a comment that phase 3 replaced by one
  space ([lex.pptoken]/2). -/
  | blank
  /-- Whitespace containing a new-line character. -/
  | newline
  /-- Another whitespace character (form feed, vertical tabulation). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A preprocessing token ([lex.pptoken]), plus the placemarker token of
[cpp.concat]/2 that exists only in translation phase 4. -/
inductive PToken where
  /-- `identifier` ([lex.name]). -/
  | identifier (name : String)
  /-- `pp-number` ([lex.ppnumber]), by spelling. -/
  | ppNumber (spelling : String)
  /-- `character-literal`, by spelling including the delimiters. -/
  | characterLiteral (spelling : String)
  /-- `string-literal`, by spelling including prefix and delimiters. -/
  | stringLiteral (spelling : String)
  /-- `header-name` ([lex.header]): `true` for `<h-char-sequence>`. -/
  | headerName (angle : Bool) (chars : String)
  /-- `operator-or-punctuator` or `preprocessing-op-or-punc`, by spelling. -/
  | operator (spelling : String)
  /-- "each non-whitespace character that cannot be one of the above". -/
  | other (c : Char)
  /-- Placemarker preprocessing token ([cpp.concat]/2). -/
  | placemarker
  deriving Repr, DecidableEq, Inhabited

namespace PToken

/-- The spelling of a token. A placemarker has none. -/
def spelling : PToken → String
  | identifier n => n
  | ppNumber s => s
  | characterLiteral s => s
  | stringLiteral s => s
  | headerName true c => "<" ++ c ++ ">"
  | headerName false c => "\"" ++ c ++ "\""
  | operator s => s
  | other c => String.singleton c
  | placemarker => ""

def isIdentifier : PToken → Bool
  | identifier _ => true
  | _ => false

/-- True for the identifier with the given name. -/
def isIdent (s : String) : PToken → Bool
  | identifier n => n == s
  | _ => false

def isOperator : PToken → Bool
  | operator _ => true
  | _ => false

/-- True for the operator or punctuator with the given spelling. -/
def isOp (s : String) : PToken → Bool
  | operator t => t == s
  | _ => false

def isPlacemarker : PToken → Bool
  | placemarker => true
  | _ => false

/-- The sequence of characters a `header-name` denotes, and whether it uses
the `< >` form. -/
def headerChars : PToken → Option (Bool × String)
  | headerName a c => some (a, c)
  | _ => none

/-- [cpp.cond]/10 note, [cpp.replace.general]/9 note: an alternative token is
an operator-or-punctuator, not an identifier. -/
def isLiteralOrOperator : PToken → Bool
  | identifier _ | ppNumber _ | placemarker => false
  | _ => true

end PToken

/-- A preprocessing token with the whitespace that precedes it and, for macro
replacement ([cpp.rescan]/2), the set of macro names that are no longer
available for replacement of this token. -/
structure Tok where
  /-- Whitespace immediately before the token. -/
  ws : Ws := .none
  /-- The token. -/
  tok : PToken
  /-- Hide set ([cpp.rescan]/2): macro names not replaced here. -/
  hide : List String := []
  deriving Repr, DecidableEq, Inhabited

namespace Tok

def spelling (t : Tok) : String := t.tok.spelling
def isIdent (s : String) (t : Tok) : Bool := t.tok.isIdent s
def isOp (s : String) (t : Tok) : Bool := t.tok.isOp s
def isPlacemarker (t : Tok) : Bool := t.tok.isPlacemarker
def isIdentifier (t : Tok) : Bool := t.tok.isIdentifier
/-- Add a macro name to the hide set. -/
def hide' (t : Tok) (n : String) : Tok := { t with hide := n :: t.hide }
/-- Set the hide set. -/
def withHide (hs : List String) (t : Tok) : Tok := { t with hide := hs }
/-- Whitespace and hide set are not part of a token sequence's identity. -/
def bare (t : Tok) : Tok := { t with ws := .none, hide := [] }

/-- The spellings of a token sequence. -/
def spellings (ts : List Tok) : List String := ts.map (·.spelling)

/-- [cpp.replace.general]/1: two token sequences have the same number,
ordering and spelling. -/
def sameTokens (a b : List Tok) : Bool := (a.map (·.tok)) == (b.map (·.tok))

/-- [cpp.replace.general]/1: "all whitespace separations are considered
identical": token `i` of `a` is separated from token `i-1` by whitespace iff
so is token `i` of `b`. -/
def sameSeparation (a b : List Tok) : Bool :=
  (a.tail.map (fun t => t.ws != .none)) == (b.tail.map (fun t => t.ws != .none))

/-- [cpp.replace.general]/1: identical token sequences. -/
def identical (a b : List Tok) : Bool := sameTokens a b && sameSeparation a b

theorem identical_refl (a : List Tok) : identical a a := by
  simp [identical, sameTokens, sameSeparation]

theorem identical_symm {a b : List Tok} (h : identical a b) : identical b a := by
  unfold identical sameTokens sameSeparation at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem identical_trans {a b c : List Tok} (h1 : identical a b) (h2 : identical b c) :
    identical a c := by
  unfold identical sameTokens sameSeparation at h1 h2 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

end Tok

/-! ## Classification of spellings -/

/-- [lex.name]: identifier syntax over the basic character set. -/
def isIdentifierSpelling (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    CppStd.Lex.isNondigit c && cs.all (fun c => CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c)

/-- True if `cs` starts with `prefix ++ [q]` for one of the prefixes (first
match in list order); returns the prefix and the rest after the quote. -/
def startsLit (prefixes : List String) (q : Char) (cs : List Char) : Option (String × List Char) :=
  match prefixes.find? (fun p => cs.take p.length == p.toList && cs[p.length]? == some q) with
  | some p => some (p, cs.drop (p.length + 1))
  | none => none

/-! ### List lemmas used below -/

theorem length_drop_le' {α} (l : List α) (n : Nat) : (l.drop n).length ≤ l.length := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n => simp only [List.drop_succ_cons, List.length_cons]; have := ih n; omega

theorem length_dropWhile_le' {α} (p : α → Bool) (l : List α) : (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.dropWhile_cons]; split <;> simp only [List.length_cons] <;> omega

theorem length_dropWhile_cons_lt {α} {p : α → Bool} {c : α} {rest : List α} (h : p c = true) :
    ((c :: rest).dropWhile p).length < (c :: rest).length := by
  rw [List.dropWhile_cons, if_pos h]
  have := length_dropWhile_le' p rest
  simp only [List.length_cons]; omega

/-- If `cs.take n = l`, `l.length = n` and `cs[n]? = some q`, then `cs` is
`l` followed by `q` and the rest. -/
theorem take_drop_cons {α} (q : α) :
    ∀ (n : Nat) (cs : List α) (l : List α), cs.take n = l → l.length = n → cs[n]? = some q →
      cs = l ++ q :: cs.drop (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro cs l ht hl hn
    match l with
    | [] =>
      match cs with
      | [] => simp at hn
      | c :: cs' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
        obtain ⟨rfl⟩ := hn
        simp
    | a :: l' => simp only [List.length_cons] at hl; omega
  | succ n ih =>
    intro cs l ht hl hn
    match cs with
    | [] => simp at hn
    | c :: cs' =>
      simp only [List.take_succ_cons, List.getElem?_cons_succ, List.drop_succ_cons] at ht hn ⊢
      match l with
      | [] => simp at hl
      | a :: l' =>
        simp only [List.length_cons] at hl
        simp only [List.cons.injEq] at ht
        obtain ⟨rfl, ht⟩ := ht
        have hl' : l'.length = n := by omega
        have ih' := ih cs' l' ht hl' hn
        rw [List.cons_append]
        exact congrArg (List.cons c) ih' 

theorem startsLit_spec {prefixes q cs p rest} (h : startsLit prefixes q cs = some (p, rest)) :
    cs = p.toList ++ [q] ++ rest := by
  unfold startsLit at h
  split at h
  · rename_i p' hp
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hpred := List.find?_some hp
    simp only [Bool.and_eq_true] at hpred
    have ht : cs.take p'.length = p'.toList := by simpa using hpred.1
    have hl : p'.toList.length = p'.length := rfl
    simpa using take_drop_cons q p'.length cs p'.toList ht hl (by simpa using hpred.2)
  · simp at h

/-- If `cs` is `body ++ [q] ++ rest` with no unescaped `q` in `body`, return
`body` and `rest`. -/
def closesLiteral (q : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c = q then some ([], rest)
    else if c = '\\' then
      (closesLiteral q rest.tail).map (fun (b, r) => ('\\' :: rest.head?.getD q :: b, r))
    else (closesLiteral q rest).map (fun (b, r) => (c :: b, r))
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf <;> (try simp only [List.length_cons, List.length_tail]) <;> omega

theorem map_some_eq {α β} {f : α → β} {x : Option α} {b : β} (h : x.map f = some b) :
    ∃ a, x = some a ∧ f a = b := by
  cases x with
  | none => simp at h
  | some a =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

theorem closesLiteral_spec (q : Char) :
    ∀ (n : Nat) (cs b r : List Char), cs.length ≤ n → closesLiteral q cs = some (b, r) →
      cs = b ++ [q] ++ r := by
  intro n
  induction n with
  | zero =>
    intro cs b r hlen h
    match cs with
    | [] => simp [closesLiteral] at h
    | c :: cs' => simp only [List.length_cons] at hlen; omega
  | succ n ih =>
    intro cs b r hlen h
    match cs with
    | [] => simp [closesLiteral] at h
    | c :: rest =>
      rw [closesLiteral] at h
      simp only [List.length_cons] at hlen
      by_cases hq : c = q
      · subst hq
        rw [if_pos rfl] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp
      · rw [if_neg hq] at h
        by_cases hb : c = '\\'
        · subst hb
          match rest with
          | [] => simp [closesLiteral] at h
          | d :: rest' =>
            rw [if_pos rfl, List.tail_cons, List.head?_cons, Option.getD_some] at h
            obtain ⟨⟨b', r'⟩, hcl, hfm⟩ := map_some_eq h
            simp only [Prod.mk.injEq] at hfm
            obtain ⟨rfl, rfl⟩ := hfm
            have hlen' : rest'.length ≤ n := by
              have h2 : rest'.length + 2 ≤ n + 1 := by simpa using hlen
              omega
            exact congrArg (fun x => '\\' :: d :: x) (ih rest' b' r' hlen' hcl)
        · rw [if_neg hb] at h
          obtain ⟨⟨b', r'⟩, hcl, hfm⟩ := map_some_eq h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfm
          have hlen' : rest.length ≤ n := by omega
          exact congrArg (List.cons c) (ih rest b' r' hlen' hcl)

/-- Split a literal spelling (no raw strings) into its prefix, the
characters between the delimiters, and the remaining characters. -/
def splitLiteral (q : Char) (s : String) : Option (String × List Char × List Char) :=
  match startsLit ["u8", "u", "U", "L", ""] q s.toList with
  | some (p, rest) => (closesLiteral q rest).map (fun (b, r) => (p, b, r))
  | none => none

theorem splitLiteral_rest_lt {q cs p b r} (h : splitLiteral q (String.ofList cs) = some (p, b, r)) :
    r.length < cs.length := by
  unfold splitLiteral at h
  split at h
  · rename_i p' rest' h1
    rw [String.toList_ofList] at h1
    have h3 : cs = p'.toList ++ [q] ++ rest' := startsLit_spec (q := q) h1
    obtain ⟨⟨b', r'⟩, hcl, hfm⟩ := map_some_eq h
    have h4 := closesLiteral_spec q rest'.length rest' b' r' (Nat.le_refl _) hcl
    simp only [Prod.mk.injEq] at hfm
    have hr : r' = r := hfm.2.2
    rw [← hr, h3, h4]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp at h

/-- The encoding prefix of a string-literal spelling. -/
def stringLiteralPrefix (s : String) : Option String := (splitLiteral '"' s).map (·.1)

/-- The characters between the delimiters of a string-literal spelling. -/
def stringLiteralChars (s : String) : Option String :=
  (splitLiteral '"' s).map (fun (_, b, _) => String.ofList b)

/-- [cpp.line]/1: a `string-literal` with no prefix. -/
def PToken.isCharacterStringLiteral : PToken → Bool
  | stringLiteral s => stringLiteralPrefix s == some ""
  | _ => false

/-- The spelling of a string-literal (no raw strings). -/
def isStringLiteralSpelling (s : String) : Bool := (splitLiteral '"' s).isSome

/-- The spelling of a character-literal. -/
def isCharacterLiteralSpelling (s : String) : Bool := (splitLiteral '\'' s).isSome

/-- [lex.ppnumber]: syntax of a pp-number (simplified: any digit, nondigit,
`.`, `'` and `e`/`E`/`p`/`P` followed by a sign). -/
def isPPNumberSpelling (s : String) : Bool :=
  let starts (cs : List Char) : Bool :=
    match cs with
    | c :: _ => CppStd.Lex.isDigit c
    | _ => false
  let rec ok (cs : List Char) : Bool :=
    match cs with
    | [] => true
    | [c] => true
    | c :: s :: rest' =>
      (if (c == 'e' || c == 'E' || c == 'p' || c == 'P') && (s == '+' || s == '-') then ok rest'
       else (CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c || c == '.' || c == '\'') && ok (s :: rest'))
  match s.toList with
  | '.' :: c :: _ => CppStd.Lex.isDigit c && ok (c :: s.toList.tail.tail)
  | c :: _ => starts (c :: s.toList.tail) && ok s.toList
  | [] => false

/-- Operator and punctuator spellings, longest first (for maximal munch). -/
def operatorSpellings : List String :=
  ["%:%:", ">>=", "<<=", "<=>", "->*", "...", "##", "::", ".*", "->", "++", "--",
   "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+=", "-=", "*=", "/=", "%=",
   "^=", "&=", "|=", "<:", ":>", "<%", "%>", "%:", "#",
   "{", "}", "[", "]", "(", ")", ";", ":", ",", "?", ".", "~", "!",
   "+", "-", "*", "/", "%", "^", "&", "|", "=", "<", ">"]

theorem operatorSpellings_nonempty (s : String) (h : s ∈ operatorSpellings) : s ≠ "" := by
  intro hs; subst hs; exact absurd h (by decide)

/-- Classify a spelling: the preprocessing token it spells, `none` if it
spells none. The empty spelling is the placemarker. -/
def classify (s : String) : Option PToken :=
  if s == "" then some .placemarker
  else if isIdentifierSpelling s then some (.identifier s)
  else if isPPNumberSpelling s then some (.ppNumber s)
  else if isStringLiteralSpelling s then some (.stringLiteral s)
  else if isCharacterLiteralSpelling s then some (.characterLiteral s)
  else if operatorSpellings.contains s then some (.operator s)
  else if s.length == 1 && !(CppStd.Lex.isWhitespace s.toList.head!) then
    some (.other s.toList.head!)
  else none

theorem classify_respell (s : String) (h : classify s ≠ none) :
    (classify s).map PToken.spelling = some s := by
  unfold classify at h ⊢
  repeat' split
  all_goals first
    | rfl
    | (rename_i h; simp only [beq_iff_eq] at h; subst h; rfl)
    | (rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
       obtain ⟨h1, _⟩ := h
       rw [← String.length_toList, List.length_eq_one_iff] at h1
       obtain ⟨c, hc⟩ := h1
       rw [show s = String.ofList s.toList from (String.ofList_toList (s := s)).symm, hc, String.toList_ofList]; rfl)
    | simp_all

/-! ## Lexer -/

/-- Skip to just after the next new-line (`//` comment). -/
private def skipLineComment : List Char → List Char
  | [] => []
  | c :: rest => if c = '\n' then rest else skipLineComment rest

theorem skipLineComment_length (cs : List Char) : (skipLineComment cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [skipLineComment]
  | cons c cs ih =>
    rw [skipLineComment]
    split
    · simp only [List.length_cons]
      omega
    · exact Nat.le_trans ih (Nat.le_succ cs.length)

/-- Skip a block comment body; `none` if unterminated. Returns the rest of
the input after `*⁠/`. -/
private def skipBlockComment : List Char → Option (List Char)
  | [] => none
  | c :: rest =>
    if c = '*' && rest.head? = some '/' then some rest.tail else skipBlockComment rest

theorem skipBlockComment_length {cs r} (h : skipBlockComment cs = some r) : r.length ≤ cs.length := by
  induction cs with
  | nil => simp [skipBlockComment] at h
  | cons c cs ih =>
    rw [skipBlockComment] at h
    by_cases hc : c = '*' && cs.head? = some '/'
    · rw [if_pos hc, Option.some.injEq] at h
      subst h
      simp only [List.length_tail, List.length_cons]
      omega
    · rw [if_neg hc] at h
      have ih' := ih h
      simp only [List.length_cons]
      omega

/-- Whitespace kind after a comment: a comment is one space. -/
private def commentWs (ws : Ws) : Ws := if ws == .newline then .newline else .blank

/-- The longest operator spelling that starts `cs`. -/
private def matchOperator (cs : List Char) : Option (String × List Char) :=
  match operatorSpellings.find? (fun s => cs.take s.length == s.toList) with
  | some s => some (s, cs.drop s.length)
  | none => none

theorem matchOperator_lt (cs : List Char) (s rest) (h : matchOperator cs = some (s, rest)) :
    rest.length < cs.length := by
  unfold matchOperator at h
  split at h
  · rename_i s' hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hmem := List.mem_of_find?_eq_some hs
    have hne := operatorSpellings_nonempty s' hmem
    have hp : 0 < s'.length := by
      rcases Nat.eq_zero_or_pos s'.length with h0 | h0
      · exact absurd (String.length_eq_zero_iff.mp h0) hne
      · exact h0
    have ht : cs.take s'.length = s'.toList := by
      have := List.find?_some hs
      have ht := List.find?_some hs
      exact beq_iff_eq.mp ht
    have hle : s'.length ≤ cs.length := by
      rw [← String.length_toList, ← ht, List.length_take]
      exact Nat.min_le_right _ _
    have hsplit : (cs.take s'.length).length + (cs.drop s'.length).length = cs.length := by
      rw [← List.length_append, List.take_append_drop]
    rw [List.length_take_of_le hle] at hsplit
    omega
  · cases h

/-- True if `c` is `e`, `E`, `p` or `P`: may start an exponent or
hexadecimal `p` exponent with a sign in a pp-number. -/
private def isExponentChar (c : Char) : Bool := c == 'e' || c == 'E' || c == 'p' || c == 'P'

/-- True if `c` is `+` or `-`. -/
private def isSign (c : Option Char) : Bool := c == some '+' || c == some '-'

/-- True if `c` may continue a pp-number. -/
private def isPPNumberChar (c : Char) : Bool :=
  CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c || c == '.' || c == '\'' || isExponentChar c

/-- Skip the remainder of a pp-number starting at `cs` (after its first
characters); returns the rest of the input. -/
private def ppNumberRest : List Char → List Char
  | [] => []
  | [c] => if isPPNumberChar c then [] else [c]
  | c :: s :: rest' =>
    if isExponentChar c && isSign (some s) then ppNumberRest rest'
    else if isPPNumberChar c then ppNumberRest (s :: rest')
    else c :: s :: rest'

theorem ppNumberRest_le :
    ∀ (n : Nat) (cs : List Char), cs.length ≤ n → (ppNumberRest cs).length ≤ cs.length := by
  intro n
  induction n with
  | zero =>
    intro cs h
    match cs with
    | [] => exact Nat.le_refl _
    | c :: cs' => simp only [List.length_cons] at h; omega
  | succ n ih =>
    intro cs h
    match cs with
    | [] => exact Nat.le_refl _
    | [c] =>
      rw [ppNumberRest]
      split
      · simp only [List.length_cons]
        omega
      · exact Nat.le_refl _
    | c :: s :: rest' =>
      simp only [List.length_cons] at h
      rw [ppNumberRest]
      split
      · have h1' : rest'.length + 2 ≤ n + 1 := by simpa using h
        have h1 : rest'.length ≤ n := by omega
        have h2 := ih rest' h1
        simp only [List.length_cons]
        omega
      · split
        · have h1' : (s :: rest').length + 1 ≤ n + 1 := by simpa using h
          have h1 : (s :: rest').length ≤ n := by omega
          have h2 := ih (s :: rest') h1
          simp only [List.length_cons] at h2 ⊢
          omega
        · exact Nat.le_refl _

/-- True if `cs` starts with a digit, or with `.` followed by a digit. -/
private def startsPPNumber (cs : List Char) : Bool :=
  match cs with
  | c :: rest => CppStd.Lex.isDigit c || (c == '.' && (rest.head?).map CppStd.Lex.isDigit == some true)
  | [] => false

set_option maxHeartbeats 2000000 in
/-- Lex a character sequence. `ws` is the whitespace seen just before the
next token. `none` if a comment or literal is unterminated. -/
def lex (cs : List Char) : Option (List Tok) := go cs .none
where
  /-- `go cs ws` lexes `cs`, the next token being preceded by `ws`. -/
  go (cs : List Char) (ws : Ws) : Option (List Tok) :=
    match cs with
    | [] => some []
    | ' ' :: rest | '\t' :: rest => go rest (if ws == .none then .blank else ws)
    | '\x0b' :: rest | '\x0c' :: rest => go rest .other
    | '\n' :: rest => go rest .newline
    | '/' :: '/' :: rest => go (skipLineComment rest) (if rest.contains '\n' then .newline else commentWs ws)
    | '/' :: '*' :: rest =>
      match hb : skipBlockComment rest with
      | some r => go r (commentWs ws)
      | none => none
    | c :: rest =>
      match hq : splitLiteral '"' (String.ofList (c :: rest)), hc : splitLiteral '\'' (String.ofList (c :: rest)) with
      | some (_, _, r), _ =>
        (go r .none).map ({ ws, tok := .stringLiteral (String.ofList ((c :: rest).take ((c :: rest).length - r.length))) } :: ·)
      | none, some (_, _, r) =>
        (go r .none).map ({ ws, tok := .characterLiteral (String.ofList ((c :: rest).take ((c :: rest).length - r.length))) } :: ·)
      | none, none =>
      if (startsLit ["u8", "u", "U", "L", ""] '"' (c :: rest)).isSome
          || (startsLit ["u8", "u", "U", "L", ""] '\'' (c :: rest)).isSome then none
      else if hn : CppStd.Lex.isNondigit c = true then
        let id := (c :: rest).takeWhile (fun c => CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c)
        let rest := (c :: rest).dropWhile (fun c => CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c)
        (go rest .none).map ({ ws, tok := .identifier (String.ofList id) } :: ·)
      else if startsPPNumber (c :: rest) then
        let r := ppNumberRest rest
        (go r .none).map ({ ws, tok := .ppNumber (String.ofList (c :: (rest.take (rest.length - r.length)))) } :: ·)
      else
        match hm : matchOperator (c :: rest) with
        | some (s, rest) => (go rest .none).map ({ ws, tok := .operator s } :: ·)
        | none =>
          if CppStd.Lex.isWhitespace c then none
          else (go rest .none).map ({ ws, tok := .other c } :: ·)
  termination_by cs.length
  decreasing_by
    all_goals simp_wf
    all_goals first
      | omega
      | (simp only [List.length_cons, List.length_tail]; omega)
      | (have := skipLineComment_length (by assumption); omega)
      | (have h1 := splitLiteral_rest_lt (q := '"') (by assumption)
        ; (try simp only [List.length_cons] at ⊢) ; simp only [List.length_cons] at h1 <;> omega)
      | (have h1 := splitLiteral_rest_lt (q := '\'') (by assumption)
        ; (try simp only [List.length_cons] at ⊢) ; simp only [List.length_cons] at h1 <;> omega)
      | (rw [List.dropWhile_cons]
         <;> rw [if_pos (show (fun c => CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c) c = true by simp [hn])]
         <;> exact Nat.lt_succ_of_le (length_dropWhile_le' _ _))
      | (have h1 := ppNumberRest_le rest.length rest (Nat.le_refl _); omega)
      | (have h1 := matchOperator_lt _ _ _ (by assumption)
        ; (try simp only [List.length_cons] at ⊢) ; simp only [List.length_cons] at h1 <;> omega)
      | (try (have := skipBlockComment_length (by assumption)); omega)

/-- Lex source text into preprocessing tokens. -/
def lexText (s : String) : Option (List Tok) := lex s.toList

/-- A sequence of preprocessing tokens given by their spellings, for
examples. An empty spelling denotes the placemarker. -/
def tokList (spellings : List String) : List Tok :=
  spellings.map (fun s => { ws := .none, tok := (classify s).getD (.other '?') })

/-- A header-name token. -/
def hdr (angle : Bool) (chars : String) : Tok := { ws := .none, tok := .headerName angle chars }

/-! ### Checks -/

#guard (lexText "f(y+1) + f(f(z))").map Tok.spellings
       = some ["f", "(", "y", "+", "1", ")", "+", "f", "(", "f", "(", "z", ")", ")"]
#guard (lexText "# define OBJ_LIKE (1-1)").map Tok.spellings
       = some ["#", "define", "OBJ_LIKE", "(", "1", "-", "1", ")"]
#guard (lexText "a \"x\\\"y\" 'c' 1.5e+3 u8\"s\"").map Tok.spellings
       = some ["a", "\"x\\\"y\"", "'c'", "1.5e+3", "u8\"s\""]
#guard (lexText "x /* c */ y // c\n z").map (·.map (·.ws)) = some [.none, .blank, .newline]
#guard (lexText "/* unterminated") = none
#guard (lexText "\"abc").map Tok.spellings = none
#guard (tokList ["a", "##", "1", "\"s\"", "<", "x", "h", ">", "", "é"]).map (·.tok)
       = [.identifier "a", .operator "##", .ppNumber "1", .stringLiteral "\"s\"",
          .operator "<", .identifier "x", .identifier "h", .operator ">",
          .placemarker, .other 'é']
#guard classify "0x1F" = some (.ppNumber "0x1F")
#guard classify "u8'x'" = some (.characterLiteral "u8'x'")
#guard classify "::" = some (.operator "::")
#guard classify "$" = some (.other '$')
#guard classify "" = some .placemarker
#guard classify " " = none
#guard (stringLiteralChars "\"a\\\"b\"").isSome
#guard Tok.identical (tokList ["(", "1", "-", "1"]) (tokList ["(", "1", "-", "1"])
#guard !(Tok.identical (tokList ["(", "1", "-", "1"]) (tokList ["(", "1", " ", "-", "1"]))

end CppStd.Preprocessor.Part01
