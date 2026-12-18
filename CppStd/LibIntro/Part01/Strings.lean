import CppStd.Core
import CppStd.Lex.Charset

open CppStd.Lex

/-!
# [character.seq.general], [byte.strings], [multibyte.strings]: character sequences

Draft: `source/lib-intro.tex`, subclause [character.seq].
-/

namespace CppStd.LibIntro.Part01

/-! ## [character.seq.general]/1: uniform conventions -/

/-- [character.seq.general]/1, first bullet: a property specified as
*locale-specific* may change during program execution by a call to
`setlocale(int, const char*)` ([clocale.syn]) or by a change to a `locale`
object ([locales], [input.output]). -/
inductive LocaleChange where
  /-- A call to `setlocale`. -/
  | setlocale : LocaleChange
  /-- A change to a `locale` object. -/
  | localeObject : LocaleChange
  deriving Repr, DecidableEq, Inhabited

/-- The class of locale-specific properties ([defns.locale.specific]). -/
def localeSpecific : BehaviorClass := .localeSpecific

/-- An execution character set ([character.seq.general]/1, second bullet):
a superset of the basic literal character set ([lex.charset]); the encoding
and the set of additional elements are locale-specific. -/
structure ExecutionCharSet where
  /-- The elements of the set. -/
  elements : List TChar
  /-- It is a superset of the basic literal character set. -/
  superset : ∀ c ∈ CppStd.Lex.basicLiteralCharset, c ∈ elements
  /-- The (locale-specific) encoding of each element as code units. -/
  encode : TChar → Option (List CodeUnit)
  /-- Every element is encodable. -/
  elements_encodable : ∀ c ∈ elements, (encode c).isSome = true

/-- The basic literal character set with a trivial encoding is an execution
character set. -/
instance : Inhabited ExecutionCharSet :=
  ⟨CppStd.Lex.basicLiteralCharset, fun _ h => h, fun _ => some [], fun _ _ => rfl⟩

/-- Every basic literal character is encodable in an execution character set. -/
theorem ExecutionCharSet.encode_basic (E : ExecutionCharSet) (c : TChar)
    (h : c ∈ CppStd.Lex.basicLiteralCharset) : ∃ us, E.encode c = some us :=
  Option.isSome_iff_exists.mp (E.elements_encodable c (E.superset c h))

/-- The execution wide-character set: each element is encoded as a single
code unit representable by a value of type `wchar_t`. -/
structure ExecutionWideCharSet extends ExecutionCharSet where
  /-- `wchar_t`'s fundamental type. -/
  wchar : Fundamental
  wchar_isWide : wchar = .wcharT
  /-- Each element is a single code unit. -/
  single : ∀ c ∈ elements, ∃ u, encode c = some [u]

/-- [character.seq.general]/1, third bullet: a *letter* is any of the 26
lowercase or 26 uppercase letters in the basic character set. -/
def letters : List TChar :=
  "abcdefghijklmnopqrstuvwxyz".toList ++ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

/-- Is `c` a letter? -/
def isLetter (c : TChar) : Bool := letters.contains c

/-- There are 26 lowercase and 26 uppercase letters. -/
theorem letters_length : letters.length = 52 := by decide

/-- Letters are basic characters. -/
theorem letters_mem_basic : ∀ c ∈ letters, c ∈ CppStd.Lex.basicCharset := by decide

#guard isLetter 'q'
#guard !isLetter '1'

/-- [character.seq.general]/1, fourth bullet: the *decimal-point character*
is the locale-specific single-byte character used when converting between a
character sequence and a floating-point value. -/
structure DecimalPoint where
  /-- Its value in the current locale. -/
  value : TChar
  /-- Its value in the `"C"` locale: `'.'`. -/
  inCLocale : TChar := '.'
  deriving Repr, DecidableEq, Inhabited

/-- In the library clauses the decimal-point character is represented by a
period, which is also its value in the `"C"` locale. -/
def decimalPointInLibrary : TChar := '.'

#guard decimalPointInLibrary = (default : DecimalPoint).inCLocale

/-- [character.seq.general]/1, fifth bullet: the element type `T` of a
character sequence. -/
inductive CharSeqElemType where
  /-- `char`. -/
  | char : CharSeqElemType
  /-- `unsigned char`. -/
  | unsignedChar : CharSeqElemType
  /-- `signed char`. -/
  | signedChar : CharSeqElemType
  deriving Repr, DecidableEq, Inhabited

/-- The element type as a C++ type, optionally qualified by any combination
of `const` or `volatile`. -/
def CharSeqElemType.toQualType (t : CharSeqElemType) (cv : CV) : QualType :=
  .mk cv (.fundamental (match t with
    | .char => .char | .unsignedChar => .unsignedChar | .signedChar => .signedChar))

/-- [character.seq.general]/1, fifth bullet: a *character sequence* is an
array object `T A[N]` declared as `T A[N]` where `T` is `char`,
`unsigned char` or `signed char`, optionally cv-qualified. The initial
elements have defined contents up to and including an element determined by
some predicate. -/
structure CharacterSequence where
  /-- The element type `T`. -/
  elemType : CharSeqElemType
  /-- Optional cv-qualification. -/
  cv : CV := {}
  /-- The elements of the array. -/
  elements : List CodeUnit
  /-- The number of initial elements with defined contents; `A[definedUpTo - 1]`
  is the element determined by the predicate. -/
  definedUpTo : Nat
  /-- Only elements of the array have defined contents. -/
  definedUpTo_le : definedUpTo ≤ elements.length

instance : Inhabited CharacterSequence := ⟨.char, {}, [], 0, by simp⟩

/-- The declared type `T A[N]` of a character sequence. -/
def CharacterSequence.arrayType (s : CharacterSequence) : QualType :=
  .unqual (.array (s.elemType.toQualType s.cv) (some s.elements.length))

/-- A character sequence is designated by a pointer value `S` that points to
its first element: the type of `S` is `T*`. -/
def CharacterSequence.designatorType (s : CharacterSequence) : QualType :=
  .unqual (.pointer (s.elemType.toQualType s.cv))

/-- The initial elements with defined contents. -/
def CharacterSequence.defined (s : CharacterSequence) : List CodeUnit :=
  s.elements.take s.definedUpTo

/-- The contents of the defined part are a prefix of the elements. -/
theorem CharacterSequence.defined_length (s : CharacterSequence) : s.defined.length = s.definedUpTo :=
  List.length_take_of_le s.definedUpTo_le

/-- [character.seq.general]/1, last bullet: `STATICALLY-WIDEN<charT>("...")`
is `"..."` if `charT` is `char` and `L"..."` if `charT` is `wchar_t`. -/
inductive StringLiteralKind where
  /-- `"..."`. -/
  | narrow : StringLiteralKind
  /-- `L"..."`. -/
  | wide : StringLiteralKind
  deriving Repr, DecidableEq, Inhabited

/-- `STATICALLY-WIDEN<charT>(lit)`: the literal of the same characters with
the encoding appropriate to `charT`; `none` for any other `charT`. -/
def STATICALLY_WIDEN (charT : Fundamental) (lit : List TChar) : Option (StringLiteralKind × List TChar) :=
  match charT with
  | .char => some (.narrow, lit)
  | .wcharT => some (.wide, lit)
  | _ => none

#guard STATICALLY_WIDEN .char "abc".toList = some (.narrow, "abc".toList)
#guard STATICALLY_WIDEN .wcharT "abc".toList = some (.wide, "abc".toList)
#guard (STATICALLY_WIDEN .char8T "abc".toList).isNone

theorem STATICALLY_WIDEN_preserves (charT : Fundamental) (lit : List TChar) :
    ∀ r, STATICALLY_WIDEN charT lit = some r → r.2 = lit := by
  cases charT <;> intro r h <;> simp [STATICALLY_WIDEN] at h <;> exact h.symm ▸ rfl

/-! ## [byte.strings]: null-terminated byte strings -/

/-- [byte.strings]/1: a *null-terminated byte string* (NTBS) is a character
sequence whose highest-addressed element with defined content has the value
zero (the *terminating null character*); no other element in the sequence
has the value zero. -/
def CharacterSequence.isNTBS (s : CharacterSequence) : Bool :=
  0 < s.definedUpTo &&
    (s.defined.getLast?.map (· == 0) == some true) &&
    !(s.defined.dropLast).contains 0

/-- The character sequence holding the characters of a string followed by a
terminating null: the contents of a *string-literal* `s`. -/
def CharacterSequence.ofString (s : String) : CharacterSequence :=
  { elemType := .char, cv := {},
    elements := s.toList.map (fun c => (Char.toNat c : CodeUnit)) ++ [0],
    definedUpTo := (s.toList.map (fun c => (Char.toNat c : CodeUnit))).length + 1,
    definedUpTo_le := by simp }

/-- Every string literal not containing the null character is an NTBS. -/
theorem CharacterSequence.isNTBS_ofString (s : String) (h0 : ∀ c ∈ s.toList, c ≠ '\x00') :
    (CharacterSequence.ofString s).isNTBS = true := by
  have nozero : ∀ x ∈ s.toList.map Char.toNat, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact fun h => h0 c hc (Char.toNat_inj.mp h)
  simp only [CharacterSequence.isNTBS, CharacterSequence.ofString, CharacterSequence.defined]
  rw [List.take_of_length_le (by simp), List.getLast?_concat]
  simp only [Option.map_some, beq_self_eq_true, Option.some.injEq, true_and,
    List.dropLast_concat, List.contains_eq_mem, Bool.not_eq_true']
  simpa using nozero

/-- [byte.strings]/2: the *length of an NTBS* is the number of elements that
precede the terminating null character. -/
def CharacterSequence.ntbsLength (s : CharacterSequence) : Nat := s.definedUpTo - 1

/-- The length of an NTBS holding a string literal is the length of the string. -/
theorem CharacterSequence.ntbsLength_ofString (s : String) :
    (CharacterSequence.ofString s).ntbsLength = s.length := by
  simp only [CharacterSequence.ntbsLength, CharacterSequence.ofString, List.length_map,
    String.length_toList, Nat.add_sub_cancel]

/-- An *empty NTBS* has a length of zero. -/
theorem CharacterSequence.ntbsLength_eq_zero_iff (s : CharacterSequence) (h : 0 < s.definedUpTo) :
    s.ntbsLength = 0 ↔ s.definedUpTo = 1 := by
  simp only [CharacterSequence.ntbsLength]
  cases hz : s.definedUpTo with
  | zero => rw [hz] at h; exact absurd h (by simp)
  | succ k => simp

/-- [byte.strings]/3: the *value of an NTBS* is the sequence of values of the
elements up to and including the terminating null character. -/
def CharacterSequence.ntbsValue (s : CharacterSequence) : List CodeUnit := s.defined

/-- [byte.strings]/4: a *static NTBS* is an NTBS with static storage
duration. -/
structure StaticNTBS extends CharacterSequence where
  /-- Static storage duration. -/
  duration : StorageDuration := .static
  /-- It is an NTBS. -/
  is_ntbs : toCharacterSequence.isNTBS = true

/-- [byte.strings]/4, footnote: a *string-literal* such as `"abc"` is a
static NTBS. -/
def staticNTBSOfString (s : String) (h0 : ∀ c ∈ s.toList, c ≠ '\x00') : StaticNTBS where
  toCharacterSequence := CharacterSequence.ofString s
  duration := .static
  is_ntbs := CharacterSequence.isNTBS_ofString s h0

#guard (CharacterSequence.ofString "abc").ntbsLength = 3
#guard (CharacterSequence.ofString "abc").ntbsValue =
  ['a', 'b', 'c'].map (fun c => (Char.toNat c : CodeUnit)) ++ [0]
#guard (CharacterSequence.ofString "").ntbsLength = 0
#guard (staticNTBSOfString "abc" (by decide)).duration = .static
#guard ((staticNTBSOfString "abc" (by decide)).ntbsValue.getLast? == some 0) = true

/-- The length of an NTBS is one less than the length of its value, the
terminating null included in the value. -/
theorem CharacterSequence.ntbsLength_add_one (s : CharacterSequence) :
    s.ntbsLength + 1 = s.ntbsValue.length ↔ 0 < s.definedUpTo := by
  rw [CharacterSequence.ntbsValue, CharacterSequence.defined_length, CharacterSequence.ntbsLength]
  omega

/-- [byte.strings]/1: in an NTBS no element before the terminator is zero. -/
theorem CharacterSequence.no_zero_before_terminator {s : CharacterSequence}
    (h : s.isNTBS = true) : ∀ u ∈ s.defined.dropLast, u ≠ 0 := by
  rw [CharacterSequence.isNTBS, Bool.and_eq_true] at h
  have hd : s.defined.dropLast.contains 0 = false := by simpa using h.2
  rw [List.contains_eq_mem] at hd
  simp only [decide_eq_false_iff_not] at hd
  intro u hu huz
  rw [huz] at hu
  exact hd hu

/-- [byte.strings]/1: the last defined element of an NTBS is the terminating
null. -/
theorem CharacterSequence.getLast?_of_ntbs {s : CharacterSequence} (h : s.isNTBS = true) :
    ∃ d, s.defined.getLast? = some d ∧ d == 0 := by
  rw [CharacterSequence.isNTBS, Bool.and_eq_true] at h
  have h1 : s.defined.getLast? = some 0 := by
    have h' := h.1
    simp at h'
    exact h'.2
  cases hd : s.defined.getLast? with
  | none => rw [hd] at h1; simp at h1
  | some d =>
    rw [hd] at h1
    simp only [Option.some.injEq] at h1
    exact ⟨d, rfl, by simp [h1]⟩

/-! ## [multibyte.strings]: multibyte strings -/

/-- [multibyte.strings]/1: a *multibyte character* is a sequence of one or
more bytes representing the code unit sequence for an encoded character of
the execution character set. -/
structure MultibyteCharacter where
  /-- The bytes. -/
  bytes : List CodeUnit
  /-- At least one byte. -/
  nonempty : 0 < bytes.length

instance : Inhabited MultibyteCharacter := ⟨⟨[0], by simp⟩⟩

/-- The shift state of a multibyte encoding ([multibyte.strings]/2). -/
inductive ShiftState where
  /-- The initial shift state. -/
  | initial : ShiftState
  /-- Some other (implementation-defined) shift state. -/
  | other (n : Nat) : ShiftState
  deriving Repr, DecidableEq, Inhabited

/-- A multibyte decoder: from a shift state and a byte sequence it decodes
one multibyte character, yielding the new state and the number of bytes
consumed (at least one). -/
structure MbDecoder where
  /-- One decoding step. -/
  step : ShiftState → List CodeUnit → Option (ShiftState × Nat)
  /-- A successful step consumes at least one byte. -/
  step_nonempty : ∀ st bs r, step st bs = some r → 0 < r.2
  /-- A successful step consumes at most the available bytes. -/
  step_le : ∀ st bs r, step st bs = some r → r.2 ≤ bs.length

/-- Parses a byte sequence starting in state `st` with `fuel` steps,
returning the final state if the whole sequence is a sequence of valid
multibyte characters. The empty sequence always ends in the initial state. -/
def MbDecoder.parse (D : MbDecoder) : Nat → ShiftState → List CodeUnit → Option ShiftState
  | _, _, [] => some .initial
  | 0, _, _ => none
  | fuel + 1, st, bs =>
    match D.step st bs with
    | some (st', n) => if n = 0 then none else parse D fuel st' (bs.drop n)
    | none => none

/-- One step of parsing: on a non-empty byte sequence whose first decoding
step succeeds consuming `n ≠ 0` bytes, one unit of fuel is spent. -/
theorem MbDecoder.parse_step (D : MbDecoder) (fuel : Nat) (st : ShiftState) (a : CodeUnit)
    (l : List CodeUnit) (hstep : D.step st (a :: l) = some (st', n)) (hn : n ≠ 0) :
    D.parse (fuel + 1) st (a :: l) = D.parse fuel st' ((a :: l).drop n) := by
  simp only [MbDecoder.parse, hstep, hn, reduceIte]

/-- [multibyte.strings]/2: a *null-terminated multibyte string* (NTMBS) is an
NTBS that constitutes a sequence of valid multibyte characters, beginning
and ending in the initial shift state. -/
def CharacterSequence.isNTMBS (D : MbDecoder) (s : CharacterSequence) : Bool :=
  s.isNTBS &&
    (match D.parse s.definedUpTo .initial s.defined with
     | some .initial => true
     | _ => false)

/-- A single-byte decoder (every byte is one character in the initial shift
state): the encoding in which every character of the basic literal character
set is a single byte. -/
def singleByteDecoder : MbDecoder where
  step := fun _ bs => match bs with
    | [] => none
    | _ :: _ => some (.initial, 1)
  step_nonempty := by
    intro st bs r h
    cases bs with
    | nil => simp at h
    | cons a l =>
      cases r with
      | mk s n =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        exact Nat.zero_lt_succ 0
  step_le := by
    intro st bs r h
    cases bs with
    | nil => simp at h
    | cons a l =>
      cases r with
      | mk s n =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        show n ≤ (a :: l).length
        rw [← h.2]
        exact Nat.succ_le_succ (Nat.zero_le l.length)

/-- Under a single-byte decoder, every byte sequence parses from and to the
initial state: each multibyte character is a single byte. -/
theorem MbDecoder.parse_singleByte : ∀ bs : List CodeUnit,
    singleByteDecoder.parse bs.length .initial bs = some .initial := by
  intro bs
  induction bs with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons]
    simp only [MbDecoder.parse, singleByteDecoder, List.drop_cons, Nat.sub_self,
      List.drop_zero]
    exact ih

/-- [multibyte.strings]/2, footnote: an NTBS that contains characters only
from the basic literal character set is an NTMBS (each multibyte character
consists of a single byte). -/
theorem CharacterSequence.isNTMBS_of_isNTBS_singleByte {s : CharacterSequence}
    (h : s.isNTBS = true) : s.isNTMBS singleByteDecoder = true := by
  simp only [CharacterSequence.isNTMBS, h, Bool.and_true]
  rw [← CharacterSequence.defined_length s, MbDecoder.parse_singleByte]
  rfl

/-- [multibyte.strings]/3: a *static NTMBS* is an NTMBS with static storage
duration. -/
structure StaticNTMBS extends CharacterSequence where
  /-- The decoder of the execution character set. -/
  decoder : MbDecoder
  /-- Static storage duration. -/
  duration : StorageDuration := .static
  /-- It is an NTMBS. -/
  is_ntmbs : toCharacterSequence.isNTMBS decoder = true

/-- Every static NTBS over the basic literal character set (with a
single-byte encoding) is a static NTMBS. -/
def StaticNTBS.toStaticNTMBS (s : StaticNTBS) : StaticNTMBS where
  toCharacterSequence := s.toCharacterSequence
  decoder := singleByteDecoder
  duration := .static
  is_ntmbs := CharacterSequence.isNTMBS_of_isNTBS_singleByte s.is_ntbs

#guard (staticNTBSOfString "abc" (by decide)).toStaticNTMBS.duration = .static

/-- The string literal `"abc"` is a static NTMBS. -/
example : ((staticNTBSOfString "abc" (by decide)).toStaticNTMBS.toCharacterSequence).isNTMBS
    singleByteDecoder = true := rfl

end CppStd.LibIntro.Part01
