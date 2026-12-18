import CppStd.Future.Part01.Atomics

/-!
# [depr.istream.extractors], [depr.ostream.inserters]
-/

namespace CppStd.Future.Part01

/- A `basic_istream<char, traits>` / `basic_ostream<char, traits>`, as far
as the deprecated extractors and inserters are concerned. -/
structure CharStream where
  /-- The remaining input sequence (for an istream) / the output produced so
  far (for an ostream). -/
  buffer : List Char
  /-- `width()` (istream only). -/
  width : Nat
  /-- `ios_base::failbit` inp the stream's error state. -/
  failbit : Bool
  /-- `ios_base::eofbit`. -/
  eofbit : Bool

/-- The default-constructed `charT()` null byte. -/
def nullChar : Char := Char.ofNat 0
#guard nullChar.toNat = 0

/-- `ct.is(ct.space, c)` for `use_facet<ctype<char>>(inp.getloc())`. -/
def isSpace (c : Char) : Bool := c.isWhitespace

/-- [depr.istream.extractors]/1: the header `<istream>` additions
(single `unsigned char`/`signed char`). -/
def istreamSingleCharSignatures : List String :=
  ["basic_istream<char, traits>& operator>>(basic_istream<char, traits>& in, unsigned char& c)",
   "basic_istream<char, traits>& operator>>(basic_istream<char, traits>& in, signed char& c)"]
#guard istreamSingleCharSignatures.length = 2

/-- The header `<istream>` additions (arrays). -/
def istreamArraySignatures : List String :=
  ["basic_istream<char, traits>& operator>>(basic_istream<char, traits>& in, unsigned char (&s)[N])",
   "basic_istream<char, traits>& operator>>(basic_istream<char, traits>& in, signed char (&s)[N])"]
#guard istreamArraySignatures.length = 2

/-- The complete synopsis. -/
def istreamSynopsis : List String := istreamSingleCharSignatures ++ istreamArraySignatures
#guard istreamSynopsis.length = 4

/-- [depr.istream.extractors]/2 Effects (single character): a character is
extracted, if one is available, and stored in `c`; otherwise `failbit` is
set in the input function's local error state before `setstate` is called. -/
def extractChar (inp : CharStream) : CharStream × Option Char :=
  match inp.buffer with
  | c :: rest => ({ inp with buffer := rest }, some c)
  | [] => ({ inp with failbit := true }, none)

/-- [depr.istream.extractors]/3 Returns: `inp`. -/
def istreamExtractReturns (inp' : CharStream) : CharStream := inp'

/-- If a character is available it is extracted and `failbit` is unchanged. -/
theorem extractChar_available (inp : CharStream) (c : Char) (rest : List Char) :
    extractChar { inp with buffer := c :: rest } =
      ({ inp with buffer := rest }, some c) := by
  simp [extractChar]

/-- If none is available, `failbit` is set and nothing is stored. -/
theorem extractChar_eof (inp : CharStream) (h : inp.buffer = []) :
    extractChar inp = ({ inp with failbit := true }, none) := by
  simp [extractChar, h]

/-- A formatted input member constructs a sentry first; with `sentry`
construction succeeding, `failbit` is not set by it. -/
theorem extractChar_failbit_of_available (inp : CharStream) (c : Char) (rest : List Char) :
    (extractChar { inp with buffer := c :: rest }).1.failbit = inp.failbit := by
  simp [extractChar]

/-- [depr.istream.extractors]/5 Effects (arrays): after a sentry object is
constructed, `n` is `min(size_t(width()), N)` if `width()` is greater than
zero, otherwise `n` is `N`; `n` is the maximum number of characters stored. -/
def arrayExtractCount (inp : CharStream) (n : Nat) : Nat :=
  if 0 < inp.width then min inp.width n else n

/-- `n` never exceeds `N`. -/
theorem arrayExtractCount_le (inp : CharStream) (n : Nat) : arrayExtractCount inp n ≤ n := by
  unfold arrayExtractCount
  split
  · exact Nat.min_le_right _ _
  · exact Nat.le_refl _

/-- If `width()` is zero, `n` is `N`. -/
theorem arrayExtractCount_width0 (inp : CharStream) (n : Nat) (h : inp.width = 0) :
    arrayExtractCount inp n = n := by
  simp [arrayExtractCount, h]

/-- If `width()` is positive, `n` is `min(width(), N)`. -/
theorem arrayExtractCount_widthPos (inp : CharStream) (n : Nat) (h : 0 < inp.width) :
    arrayExtractCount inp n = min inp.width n := by
  simp [arrayExtractCount, h]

/-- [depr.istream.extractors]/6: characters are extracted and stored until
`n - 1` characters are stored, end of file occurs, or the next character is
a space. -/
def extractUpTo (inp : CharStream) (k : Nat) : CharStream × List Char :=
  let taken := (inp.buffer.takeWhile fun c => !isSpace c).take k
  ({ inp with buffer := inp.buffer.drop taken.length }, taken)

/-- At most `k` characters are stored. -/
theorem extractUpTo_length_le (inp : CharStream) (k : Nat) :
    (extractUpTo inp k).2.length ≤ k := by
  simp only [extractUpTo, List.length_take_le]

/-- The error state is untouched by the extraction itself. -/
theorem extractUpTo_fst_failbit (inp : CharStream) (k : Nat) :
    (extractUpTo inp k).1.failbit = inp.failbit := rfl

/-- On an empty input sequence nothing is stored. -/
theorem extractUpTo_empty (inp : CharStream) (k : Nat) (h : inp.buffer = []) :
    extractUpTo inp k = (inp, []) := by
  cases inp with
  | mk b w f e =>
      simp only at h
      subst h
      simp only [extractUpTo, List.takeWhile_nil, List.take_nil, List.length_nil, List.drop_nil]

/-- Members of a `takeWhile p` prefix satisfy `p`. -/
theorem mem_takeWhile_of_mem {p : Char → Bool} {l : List Char} {a : Char}
    (h : a ∈ l.takeWhile p) : p a = true := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      rw [List.takeWhile_cons] at h
      split at h
      · rcases List.mem_cons.1 h with hc | h
        · subst hc; exact of_decide_eq_true ‹_›
        · exact ih h
      · cases h

/-- The stored characters are a prefix of the input and none is a space:
extraction stops at `k` characters, at end of file, or at a space. -/
theorem extractUpTo_spec (inp : CharStream) (k : Nat) :
    (extractUpTo inp k).2 <+: inp.buffer ∧ ∀ c ∈ (extractUpTo inp k).2, isSpace c = false := by
  simp only [extractUpTo]
  constructor
  · exact (List.take_prefix _ _).trans (List.takeWhile_prefix _)
  · intro c hc
    have h1 : c ∈ List.take k (List.takeWhile (fun c => !isSpace c) inp.buffer) := hc
    have h2 := List.mem_of_mem_take h1
    have h3 : c ∈ List.takeWhile (fun c => !isSpace c) inp.buffer := h2
    simpa using mem_takeWhile_of_mem h3

/-- [depr.istream.extractors]/7: a null byte is stored in the next position,
then `width(0)` is called. [depr.istream.extractors]/8: if no characters were
extracted, `failbit` is set. -/
def extractArray (inp : CharStream) (N : Nat) : CharStream × List Char :=
  let n := arrayExtractCount inp N
  let (inp', stored) := extractUpTo inp (n - 1)
  let stored' := stored ++ [nullChar]
  let inp'' := { inp' with width := 0, failbit := inp'.failbit || stored.isEmpty }
  (inp'', stored')

/-- At most `n` characters are stored when `n ≥ 1` (the null byte included). -/
theorem extractArray_stored_length (inp : CharStream) (N : Nat) :
    (extractArray inp N).2.length ≤ arrayExtractCount inp N + 1 := by
  simp only [extractArray]
  have h := extractUpTo_length_le inp (arrayExtractCount inp N - 1)
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- When at least one character may be stored, at most `n` are. -/
theorem extractArray_stored_length' (inp : CharStream) (N : Nat) (h : 0 < arrayExtractCount inp N) :
    (extractArray inp N).2.length ≤ arrayExtractCount inp N := by
  simp only [extractArray]
  have h' := extractUpTo_length_le inp (arrayExtractCount inp N - 1)
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- [depr.istream.extractors]/7: `width(0)` is called. -/
theorem extractArray_width (inp : CharStream) (N : Nat) : (extractArray inp N).1.width = 0 := by
  simp [extractArray]

/-- The stored sequence ends with the null byte. -/
theorem extractArray_endsWithNull (inp : CharStream) (N : Nat) :
    ∃ p, (extractArray inp N).2 = p ++ [nullChar] := by
  simp only [extractArray]
  exact ⟨_, rfl⟩

/-- [depr.istream.extractors]/8: `failbit` is set iff no characters were
extracted (or was already set). -/
theorem extractArray_failbit (inp : CharStream) (N : Nat) :
    (extractArray inp N).1.failbit = (inp.failbit || (extractUpTo inp (arrayExtractCount inp N - 1)).2.isEmpty) := by
  simp only [extractArray]
  rw [extractUpTo_fst_failbit]

/-- With an empty input sequence, `failbit` is set and the stored sequence
is just the null byte (which is in the first position). -/
theorem extractArray_empty (inp : CharStream) (N : Nat) (h : inp.buffer = []) :
    (extractArray inp N).2 = [nullChar] ∧ (extractArray inp N).1.failbit = true := by
  simp only [extractArray, extractUpTo_empty inp _ h]
  cases inp.failbit <;> simp

/-- The stored characters are the leading non-space characters of the
input, followed by the null byte. -/
theorem extractArray_spec (inp : CharStream) (N : Nat) :
    ∃ p, (extractArray inp N).2 = p ++ [nullChar] ∧ p <+: inp.buffer ∧ ∀ c ∈ p, isSpace c = false := by
  obtain ⟨h1, h2⟩ := extractUpTo_spec inp (arrayExtractCount inp N - 1)
  exact ⟨_, rfl, h1, h2⟩

/-- [depr.istream.extractors]/9 Returns: `inp`. -/
def istreamArrayReturns (inp' : CharStream) : CharStream := inp'

/-! Example: extracting from `"ab cd"` with `N = 4`, `width() = 0` stores
`"ab"` and the null byte. -/
example : (extractArray (CharStream.mk ['a', 'b', ' ', 'c', 'd'] 0 false false) 4).2 = ['a', 'b', nullChar] := rfl
example : (extractArray (CharStream.mk ['a', 'b', ' ', 'c', 'd'] 0 false false) 4).1.buffer = [' ', 'c', 'd'] := rfl
example : (extractArray (CharStream.mk ['a', 'b', ' ', 'c', 'd'] 0 false false) 4).1.failbit = false := rfl

/-! With `width() = 1`, `n` is 1 and only the null byte is stored. -/
example : (extractArray (CharStream.mk ['a', 'b'] 1 false false) 4).2 = [nullChar] := rfl

/-! With `width() = 3` and `N = 5`, at most two characters are stored. -/
example : (extractArray (CharStream.mk ['a', 'b', 'c'] 3 false false) 5).2 = ['a', 'b', nullChar] := rfl

/-! At end of file with no characters, `failbit` is set. -/
#guard (extractArray (CharStream.mk [] 0 false false) 8).1.failbit = true
example : (extractArray (CharStream.mk [] 0 false false) 8).2 = [nullChar] := rfl

/-! ## [depr.ostream.inserters] Deprecated `signed char` and `unsigned char` insertion -/

/- [depr.ostream.inserters]/1: the header `<ostream>` additions. -/
def ostreamSignatures : List String :=
  ["basic_ostream<char, traits>& operator<<(basic_ostream<char, traits>& out, signed char c)",
   "basic_ostream<char, traits>& operator<<(basic_ostream<char, traits>& out, unsigned char c)"]
#guard ostreamSignatures.length = 2

/-- [depr.ostream.inserters]/4: the array forms. -/
def ostreamArraySignatures : List String :=
  ["operator<<(basic_ostream<char, traits>& out, const signed char* s)",
   "operator<<(basic_ostream<char, traits>& out, const unsigned char* s)"]
#guard ostreamArraySignatures.length = 2

/-- Insertion of a `char`. -/
def insertChar (out : CharStream) (c : Char) : CharStream := { out with buffer := out.buffer ++ [c] }

/-- `static_cast<char>(c)`: the value converted to `char` (modulo 2^8). -/
def toChar (c : Int) : Char := Char.ofNat (c.toNat % 256)

/-- [depr.ostream.inserters]/3 Effects: Equivalent to
`return out << static_cast<char>(c)`. -/
def insertSignedChar (out : CharStream) (c : Int) : CharStream :=
  insertChar out (toChar c)

/-- The effect is that of inserting the converted `char`. -/
theorem insertSignedChar_eq (out : CharStream) (c : Int) :
    insertSignedChar out c = insertChar out (toChar c) := rfl

/-- Inserting an ordinary (single-byte) character inserts itself. -/
theorem insertSignedChar_char (out : CharStream) (c : Char) (h : c.toNat < 256) :
    insertSignedChar out c.toNat = insertChar out c := by
  simp only [insertSignedChar, toChar, Int.toNat_natCast, Nat.mod_eq_of_lt h, Char.ofNat_toNat]

/-- Insertion of a null-terminated character string. -/
def insertCString (out : CharStream) (s : List Char) : CharStream := { out with buffer := out.buffer ++ s }

/-- [depr.ostream.inserters]/5 Effects: Equivalent to
`return out << reinterpret_cast<const char*>(s)`. -/
def insertSignedCString (out : CharStream) (s : List Int) : CharStream :=
  insertCString out (s.map toChar)

/-- The effect is that of inserting the reinterpreted string. -/
theorem insertSignedCString_eq (out : CharStream) (s : List Int) :
    insertSignedCString out s = insertCString out (s.map toChar) := rfl

/-- For characters, the reinterpretation is the identity on single-byte
characters. -/
theorem insertSignedCString_chars (out : CharStream) (s : List Char) (h : ∀ c ∈ s, c.toNat < 256) :
    insertSignedCString out (s.map fun c => (c.toNat : Int)) = insertCString out s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
      have ih' : List.map toChar (List.map (fun c : Char => (c.toNat : Int)) s) = s := by
        have := ih (fun c hc => h c (List.mem_cons.2 (Or.inr hc)))
        have h2 := congrArg CharStream.buffer this
        simp only [insertSignedCString, insertCString] at h2
        exact List.append_cancel_left h2
      simp only [List.map_cons, insertSignedCString, insertCString, toChar, Int.toNat_natCast,
        Nat.mod_eq_of_lt (h a (List.mem_cons.2 (Or.inl rfl))), Char.ofNat_toNat, ih']

/-! Example: inserting `'A'` (65) appends `'A'`. -/
example : (insertSignedChar (CharStream.mk [] 0 false false) 65).buffer = ['A'] := rfl
example : (insertSignedCString (CharStream.mk [] 0 false false) [72, 105]).buffer = ['H', 'i'] := rfl

end CppStd.Future.Part01
