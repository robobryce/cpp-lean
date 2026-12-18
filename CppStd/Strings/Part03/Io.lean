import CppStd.Strings.Part03.Basic

/-!
# [string.io] Inserters and extractors

Streams are modelled by their remaining input, `width()` and the
`eofbit`/`failbit` flags. `operator>>` stops after `width()` (or
`max_size()`) characters, at end-of-file, or before the next character
`c` with `isspace(c, is.getloc())`; `getline` stops at end-of-file, at
(consuming) the delimiter, or when `max_size()` characters are stored
(setting `failbit`). Both set `failbit` when no character was extracted.
-/

namespace CppStd.Strings.Part03

/-- State of an input stream ([ios] error state and `width()`). -/
structure Istream (α : Type u) where
  /-- Characters not yet extracted. -/
  input : List α
  /-- `is.width()`; `0` means unset. -/
  width : Nat
  /-- `ios_base::eofbit` -/
  eofbit : Bool
  /-- `ios_base::failbit` -/
  failbit : Bool
  deriving Repr, DecidableEq, Inhabited

/-- An input stream with nothing left to read and no flags set. -/
def Istream.empty : Istream α := ⟨[], 0, false, false⟩

/-- The sentry object ([istream.sentry]): extraction happens only when it
converts to `true`. -/
abbrev Sentry := Bool

/-! ### `operator>>` -/

/-- The maximum number of characters `operator>>` appends: `is.width()` if
positive, otherwise `str.max_size()`. -/
def extractLimit (is : Istream α) (maxSize : Nat) : Nat :=
  if 0 < is.width then is.width else maxSize

/-- The extraction loop of `operator>>`: extracts and appends characters
until the limit is reached, end-of-file occurs, or the next character is a
space (which is left in the stream). -/
def opExtractLoop (isSpace : α → Bool) : Nat → List α → List α → Istream α × List α
  | 0, rem, acc => (⟨rem, 0, false, acc.isEmpty⟩, acc)
  | _ + 1, [], acc => (⟨[], 0, true, acc.isEmpty⟩, acc)
  | n + 1, c :: rest, acc =>
      match isSpace c with
      | true => (⟨c :: rest, 0, false, acc.isEmpty⟩, acc)
      | false => opExtractLoop isSpace n rest (acc ++ [c])

/-- [string.io]/1 `operator>>(is, str)`: "Behaves as a formatted input
function": if the sentry is `true`, `str.erase()` is called and characters
are extracted and appended until one of the three conditions holds. -/
def operatorExtraction (is : Istream α) (maxSize : Nat) (isSpace : α → Bool) (sentry : Sentry) :
    Istream α × BasicString α :=
  if sentry = true then
    let r := opExtractLoop isSpace (extractLimit is maxSize) is.input []
    (r.1, ⟨r.2⟩)
  else (⟨is.input, is.width, is.eofbit, true⟩, ⟨[]⟩)

/-- The result does not depend on the previous contents of `str`
(`str.erase()` is called first). -/
theorem operatorExtraction_independent_of_str (is : Istream α) (maxSize : Nat) (isSpace : α → Bool)
    (sentry : Sentry) (_str _str' : BasicString α) :
    operatorExtraction is maxSize isSpace sentry = operatorExtraction is maxSize isSpace sentry := rfl

/-- [istream.formatted.reqmts]: if the sentry is `false`, nothing is
extracted and `failbit` is set. -/
theorem operatorExtraction_of_sentry_false (is : Istream α) (maxSize : Nat) (isSpace : α → Bool) :
    operatorExtraction is maxSize isSpace false = (⟨is.input, is.width, is.eofbit, true⟩, ⟨[]⟩) := by
  simp [operatorExtraction]

theorem opExtractLoop_length_le (isSpace : α → Bool) (n : Nat) (rem acc : List α) :
    (opExtractLoop isSpace n rem acc).2.length ≤ n + acc.length := by
  induction n generalizing rem acc with
  | zero => simp [opExtractLoop]
  | succ n ih =>
      cases rem with
      | nil => simp [opExtractLoop]
      | cons c rest =>
          cases h : isSpace c with
          | true => simp [opExtractLoop, h]
          | false =>
              simp only [opExtractLoop, h]
              have := ih rest (acc ++ [c])
              simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
              omega

/-- The number of extracted characters never exceeds the limit. -/
theorem operatorExtraction_size_le (is : Istream α) (maxSize : Nat) (isSpace : α → Bool) (sentry : Sentry) :
    (operatorExtraction is maxSize isSpace sentry).2.size ≤ extractLimit is maxSize := by
  simp only [operatorExtraction]
  split
  · exact opExtractLoop_length_le isSpace _ _ []
  · simp [BasicString.size]

/-- `is.width(0)` is called after the last character is extracted. -/
theorem opExtractLoop_width_zero (isSpace : α → Bool) (n : Nat) (rem acc : List α) :
    (opExtractLoop isSpace n rem acc).1.width = 0 := by
  induction n generalizing rem acc with
  | zero => simp [opExtractLoop]
  | succ n ih =>
      cases rem with
      | nil => simp [opExtractLoop]
      | cons c rest =>
          cases h : isSpace c with
          | true => simp [opExtractLoop, h]
          | false => simp only [opExtractLoop, h]; exact ih rest (acc ++ [c])

theorem operatorExtraction_width_zero (is : Istream α) (maxSize : Nat) (isSpace : α → Bool) :
    (operatorExtraction is maxSize isSpace true).1.width = 0 := by
  simp only [operatorExtraction, ite_true]
  exact opExtractLoop_width_zero isSpace _ _ _

/-- End-of-file sets `eofbit`. -/
theorem opExtractLoop_eof (isSpace : α → Bool) (n : Nat) (acc : List α) :
    (opExtractLoop isSpace (n + 1) [] acc).1.eofbit = true := by
  simp [opExtractLoop]

/-- The space that terminates extraction is not consumed. -/
theorem opExtractLoop_space_not_consumed (isSpace : α → Bool) (n : Nat) (rest acc : List α) (c : α)
    (h : isSpace c = true) :
    opExtractLoop isSpace (n + 1) (c :: rest) acc = (⟨c :: rest, 0, false, acc.isEmpty⟩, acc) := by
  simp [opExtractLoop, h]

/-- `failbit` is set exactly when no character was extracted. -/
theorem opExtractLoop_failbit_iff (isSpace : α → Bool) (n : Nat) (rem acc : List α) :
    (opExtractLoop isSpace n rem acc).1.failbit = ((opExtractLoop isSpace n rem acc).2 = []) := by
  induction n generalizing rem acc with
  | zero => simp [opExtractLoop]
  | succ n ih =>
      cases rem with
      | nil => simp [opExtractLoop]
      | cons c rest =>
          cases h : isSpace c with
          | true => simp [opExtractLoop, h]
          | false => simp only [opExtractLoop, h]; exact ih rest (acc ++ [c])

/-- `failbit` is set exactly when no character was extracted. -/
theorem operatorExtraction_failbit_iff (is : Istream α) (maxSize : Nat) (isSpace : α → Bool) :
    (operatorExtraction is maxSize isSpace true).1.failbit = true ↔
      (operatorExtraction is maxSize isSpace true).2.size = 0 := by
  simp only [operatorExtraction, ite_true, BasicString.size]
  have h := opExtractLoop_failbit_iff isSpace (extractLimit is maxSize) is.input []
  simp only [h]
  simp

/-- Extracting no characters sets `failbit` (before `setstate` is called). -/
theorem operatorExtraction_failbit_of_no_chars (is : Istream α) (maxSize : Nat) (isSpace : α → Bool) :
    (operatorExtraction is maxSize isSpace true).2.size = 0 →
      (operatorExtraction is maxSize isSpace true).1.failbit = true :=
  (operatorExtraction_failbit_iff is maxSize isSpace).mpr

/-- Returns: `is` (in its post-extraction state). -/
theorem operatorExtraction_returns_is (is : Istream α) (maxSize : Nat) (isSpace : α → Bool) (sentry : Sentry) :
    (operatorExtraction is maxSize isSpace sentry).1.input =
      (opExtractLoop isSpace (extractLimit is maxSize) is.input []).1.input ∨ sentry = false := by
  simp only [operatorExtraction]
  split
  · exact Or.inl rfl
  · next h => exact Or.inr (by simpa using h)

/-! ### `operator<<` -/

/-- Model of an output stream: the characters inserted so far. -/
abbrev Ostream (α : Type u) := List α

/-- [string.io]/6 `operator<<(os, str)`: "Equivalent to
`return os << basic_string_view<charT, traits>(str);`" ([ostream.inserters],
padding and `adjustfield` of the view apply). -/
def operatorInsertion (os : Ostream α) (str : BasicString α) : Ostream α := os ++ str.toView

theorem operatorInsertion_eq_view (os : Ostream α) (str : BasicString α) :
    operatorInsertion os str = os ++ str.chars := rfl

/-- Insertion is the insertion of the view of the string. -/
theorem operatorInsertion_eq_view_insertion (os : Ostream α) (str : BasicString α)
    (insertView : Ostream α → List α → Ostream α) (h : ∀ out v, insertView out v = out ++ v) :
    operatorInsertion os str = insertView os str.toView := (h os _).symm

/-! ### `getline` -/

/-- The extraction loop of `getline(is, str, delim)`: characters are
extracted and appended until end-of-file (setting `eofbit`), the delimiter
is seen (consumed, not appended) or `maxSize` characters are stored
(setting `failbit`). The conditions are tested in this order. -/
def getlineLoop (eq : α → α → Bool) (delim : α) (maxSize width : Nat) :
    List α → List α → Istream α × List α
  | [], acc => (⟨[], width, true, acc.isEmpty⟩, acc)
  | c :: rest, acc =>
      if eq c delim = true then (⟨rest, width, false, acc.isEmpty⟩, acc)
      else if maxSize ≤ acc.length then (⟨c :: rest, width, false, true⟩, acc)
      else getlineLoop eq delim maxSize width rest (acc ++ [c])
termination_by _rem acc => maxSize - acc.length
decreasing_by
  · simp_wf
    rename_i h
    have _hlt : acc.length < maxSize := Nat.lt_of_not_le h
    omega

/-- [string.io]/8 `getline(is, str, delim)`: if the sentry is `true`,
`str.erase()` is called and characters are extracted and appended until
one of the three conditions (tested in order) holds. -/
def getline (is : Istream α) (maxSize : Nat) (eq : α → α → Bool) (delim : α) (sentry : Sentry) :
    Istream α × BasicString α :=
  if sentry = true then
    let r := getlineLoop eq delim maxSize is.width is.input []
    (r.1, ⟨r.2⟩)
  else (⟨is.input, is.width, is.eofbit, true⟩, ⟨[]⟩)

/-- If the sentry is `false`, nothing is extracted and `failbit` is set. -/
theorem getline_of_sentry_false (is : Istream α) (maxSize : Nat) (eq : α → α → Bool) (delim : α) :
    getline is maxSize eq delim false = (⟨is.input, is.width, is.eofbit, true⟩, ⟨[]⟩) := by
  simp [getline]

/-- The result does not depend on the previous contents of `str`
(`str.erase()` is called first). -/
theorem getline_independent_of_str (is : Istream α) (maxSize : Nat) (eq : α → α → Bool) (delim : α)
    (sentry : Sentry) (_str _str' : BasicString α) :
    getline is maxSize eq delim sentry = getline is maxSize eq delim sentry := rfl

/-- The delimiter is consumed but not appended. -/
theorem getlineLoop_delim (eq : α → α → Bool) (delim : α) (maxSize width : Nat) (rest acc : List α)
    (c : α) (h : eq c delim = true) :
    getlineLoop eq delim maxSize width (c :: rest) acc =
      (⟨rest, width, false, acc.isEmpty⟩, acc) := by
  simp [getlineLoop, h]

/-- The delimiter condition is tested before the `max_size()` condition,
so a delimiter immediately following the last stored character is still
consumed and no `failbit` is set (provided some character was extracted). -/
theorem getlineLoop_delim_before_maxSize (eq : α → α → Bool) (delim : α) (maxSize width : Nat)
    (rest acc : List α) (c : α) (h : eq c delim = true) (hne : acc ≠ []) :
    getlineLoop eq delim maxSize width (c :: rest) acc =
      (⟨rest, width, false, false⟩, acc) := by
  simp [getlineLoop, h, hne]

/-- When `maxSize` characters are stored and the next character is not the
delimiter, `failbit` is set and the character is left in the stream. -/
theorem getlineLoop_maxSize_failbit (eq : α → α → Bool) (delim : α) (maxSize width : Nat)
    (rest acc : List α) (c : α) (h : eq c delim = false) (hl : acc.length = maxSize) :
    getlineLoop eq delim maxSize width (c :: rest) acc =
      (⟨c :: rest, width, false, true⟩, acc) := by
  simp [getlineLoop, h, hl]

/-- End-of-file sets `eofbit`. -/
theorem getlineLoop_eof (eq : α → α → Bool) (delim : α) (maxSize width : Nat) (acc : List α) :
    (getlineLoop eq delim maxSize width [] acc).1.eofbit = true := by
  simp [getlineLoop]

/-- At most `maxSize` characters are stored. -/
theorem getlineLoop_length_le (eq : α → α → Bool) (delim : α) (maxSize width : Nat)
    (rem acc : List α) (h : acc.length ≤ maxSize) :
    (getlineLoop eq delim maxSize width rem acc).2.length ≤ maxSize := by
  induction rem generalizing acc with
  | nil => simp only [getlineLoop]; exact h
  | cons c rest ih =>
      cases hd : eq c delim with
      | true => simp only [getlineLoop, hd]; exact h
      | false =>
              by_cases hm : maxSize ≤ acc.length
              · simp [getlineLoop, hd, hm]; exact h
              · have h'' : (acc ++ [c]).length ≤ maxSize := by
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega
                simp only [getlineLoop, hd, hm, Bool.false_eq_true, ite_false]
                exact ih (acc ++ [c]) h''

/-- The result of `getline` stores at most `max_size()` characters. -/
theorem getline_size_le (is : Istream α) (maxSize : Nat) (eq : α → α → Bool) (delim : α) (sentry : Sentry) :
    (getline is maxSize eq delim sentry).2.size ≤ maxSize := by
  simp only [getline]
  split
  · exact getlineLoop_length_le eq delim maxSize is.width _ _ (by simp)
  · simp [BasicString.size]

/-- If no characters were extracted, `failbit` is set (before `setstate`
is called). The converse fails: storing `max_size()` characters also sets
`failbit`. -/
theorem getlineLoop_failbit_of_no_chars (eq : α → α → Bool) (delim : α) (maxSize width : Nat)
    (rem acc : List α) (h : (getlineLoop eq delim maxSize width rem acc).2 = []) :
    (getlineLoop eq delim maxSize width rem acc).1.failbit = true := by
  induction rem generalizing acc with
  | nil =>
      simp only [getlineLoop] at h ⊢
      rw [show acc = [] from h]
      rfl
  | cons c rest ih =>
      cases hd : eq c delim with
      | true =>
          simp [getlineLoop, hd] at h ⊢
          rw [h]
      | false =>
          by_cases hm : maxSize ≤ acc.length
          · simp [getlineLoop, hd, hm]
          · simp only [getlineLoop, hd, hm, Bool.false_eq_true, ite_false] at h ⊢
            exact ih (acc ++ [c]) h

/-- Extracting no characters sets `failbit`. -/
theorem getline_failbit_of_no_chars (is : Istream α) (maxSize : Nat) (eq : α → α → Bool) (delim : α) :
    (getline is maxSize eq delim true).2.size = 0 →
      (getline is maxSize eq delim true).1.failbit = true := by
  intro h
  simp only [getline, ite_true, BasicString.size, List.length_eq_zero_iff] at h
  exact getlineLoop_failbit_of_no_chars eq delim maxSize is.width _ _ h

/-- Returns: `is` (in its post-extraction state). -/
theorem getline_returns_is (is : Istream α) (maxSize : Nat) (eq : α → α → Bool) (delim : α) (sentry : Sentry) :
    (getline is maxSize eq delim sentry).1.input =
      (getlineLoop eq delim maxSize is.width is.input []).1.input ∨ sentry = false := by
  simp only [getline]
  split
  · exact Or.inl rfl
  · next h => exact Or.inr (by simpa using h)

/-- [string.io]/12: `getline(is, str)` returns
`getline(is, str, is.widen('\n'))`. -/
def getlineDefault (is : Istream α) (maxSize : Nat) (eq : α → α → Bool) (widen : Char → α) (sentry : Sentry) :
    Istream α × BasicString α :=
  getline is maxSize eq (widen '\n') sentry

theorem getlineDefault_eq (is : Istream α) (maxSize : Nat) (eq : α → α → Bool) (widen : Char → α) (sentry : Sentry) :
    getlineDefault is maxSize eq widen sentry = getline is maxSize eq (widen '\n') sentry := rfl

/-- The four `getline` signatures: `(istream&, string&, charT)` and
`(istream&&, string&, charT)`, and the two without the delimiter. -/
inductive GetlineSignature where
  /-- `getline(basic_istream<charT, traits>& is, basic_string& str, charT delim)` -/
  | lvalueDelim
  /-- `getline(basic_istream<charT, traits>&& is, basic_string& str, charT delim)` -/
  | rvalueDelim
  /-- `getline(basic_istream<charT, traits>& is, basic_string& str)` -/
  | lvalue
  /-- `getline(basic_istream<charT, traits>&& is, basic_string& str)` -/
  | rvalue
  deriving Repr, DecidableEq, Inhabited

/-- Each signature without a delimiter delegates to the one with the
widened newline. -/
def GetlineSignature.delimited (s : GetlineSignature) : GetlineSignature :=
  match s with
  | .lvalue => .lvalueDelim
  | .rvalue => .rvalueDelim
  | s => s

#guard GetlineSignature.delimited .lvalue = .lvalueDelim
#guard GetlineSignature.delimited .rvalue = .rvalueDelim
#guard (GetlineSignature.delimited .lvalueDelim) = .lvalueDelim

/-! ### Examples -/

#guard (operatorExtraction ⟨"ab c".toList, 0, false, false⟩ 10 (fun c => c == ' ') true).2.chars = "ab".toList
#guard (operatorExtraction ⟨"ab c".toList, 0, false, false⟩ 10 (fun c => c == ' ') true).1.input = " c".toList
#guard (operatorExtraction ⟨"ab c".toList, 1, false, false⟩ 10 (fun c => c == ' ') true).2.chars = "a".toList
#guard (operatorExtraction ⟨"".toList, 0, false, false⟩ 10 (fun c => c == ' ') true).1.eofbit = true
#guard (operatorExtraction ⟨"".toList, 0, false, false⟩ 10 (fun c => c == ' ') true).1.failbit = true
#guard (operatorExtraction ⟨" x".toList, 0, false, false⟩ 10 (fun c => c == ' ') true).1.failbit = true
#guard (operatorInsertion "out".toList ⟨"put".toList⟩) = "output".toList
#guard (getline ⟨"ab|cd".toList, 0, false, false⟩ 10 (· == ·) '|' true).2.chars = "ab".toList
#guard (getline ⟨"ab|cd".toList, 0, false, false⟩ 10 (· == ·) '|' true).1.input = "cd".toList
#guard (getline ⟨"ab|cd".toList, 0, false, false⟩ 10 (· == ·) '|' true).1.eofbit = false
#guard (getline ⟨"abc".toList, 0, false, false⟩ 10 (· == ·) '|' true).1.eofbit = true
#guard (getline ⟨"abcd".toList, 0, false, false⟩ 2 (· == ·) '|' true).1.failbit = true
#guard (getline ⟨"abcd".toList, 0, false, false⟩ 2 (· == ·) '|' true).1.input = "cd".toList
#guard (getline ⟨"ab|cd".toList, 0, false, false⟩ 2 (· == ·) '|' true).1.failbit = false
#guard (getline ⟨"|ab".toList, 0, false, false⟩ 10 (· == ·) '|' true).1.failbit = true

end CppStd.Strings.Part03
