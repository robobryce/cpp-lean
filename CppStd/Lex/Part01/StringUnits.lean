import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Token
import CppStd.Lex.Part01.Charset
import CppStd.Lex.Part01.Ccon
import CppStd.Lex.Part01.UniversalChar
import CppStd.Lex.Part01.String
import CppStd.Lex.Part01.Ppnumber

/-!
# [lex.string]/9: code unit sequence of a string literal

Decodes the `s-char-sequence` / `r-char-sequence` of a string literal, groups
it into the runs of [lex.string]/9, and encodes each run with the literal's
associated character encoding, which may be stateful.
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-! ## Decoding the character sequence -/

/-- [lex.string] grammar, `s-char-sequence`: `basic-s-char`,
`escape-sequence` or `universal-character-name`. `none` if the sequence is
not well-formed (a `\` that starts neither an escape sequence nor a
universal-character-name) or the fuel runs out. -/
def parseSChars : Nat → List TChar → Option (List CChar)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, c :: cs =>
      if c == '\n' then none
      else if c == '\\' then
        match cs with
        | m :: _ =>
          if m == 'u' || m == 'U' || m == 'N' then
            match parseUCN (c :: cs) with
            | some (u, rest) => (parseSChars fuel rest).map (.ucn u :: ·)
            | none => none
          else
            match parseEscape (c :: cs) with
            | some (e, rest) => (parseSChars fuel rest).map (.escape e :: ·)
            | none => none
        | [] => none
      else (parseSChars fuel cs).map (.basic c :: ·)

#guard parseSChars 4 "a\\nb".toList = some [.basic 'a', .escape (.simple '\n'), .basic 'b']
#guard parseSChars 4 "\\x41".toList = some [.escape (.hex 0x41)]
#guard parseSChars 4 "\\u0041".toList = some [.ucn (.u 0x41)]
#guard parseSChars 4 "\\q".toList = some [.escape (.conditional 'q')]
#guard parseSChars 4 "\\u12".toList = none
#guard parseSChars 4 "\\".toList = none
#guard parseSChars 1 "a\nb".toList = none

/-- [lex.string]/1: the `s-char`s of a literal. In a raw string literal every
`r-char` is a plain character; `none` if the `s-char-sequence` is
ill-formed. -/
def StringLiteral.schars (l : StringLiteral) : Option (List CChar) :=
  if l.raw then some (l.chars.map .basic)
  else parseSChars l.chars.length l.chars

#guard (parseStringLiteral "\"a\\nb\"".toList).map (fun (l, _) => l.schars)
  = some (some [.basic 'a', .escape (.simple '\n'), .basic 'b'])
#guard (parseStringLiteral "\"\"".toList).map (fun (l, _) => l.schars) = some (some [])
#guard (parseStringLiteral "R\"(a\\nb)\"".toList).map (fun (l, _) => l.schars)
  = some (some [.basic 'a', .basic '\\', .basic 'n', .basic 'b'])

/-- [lex.string]/9: an element of the literal's character sequence after
grouping contiguous character-denoting `s-char`s. -/
inductive StringRun where
  /-- A contiguous sequence of `basic-s-char`s, `r-char`s,
  `simple-escape-sequence`s and `universal-character-name`s, as the
  characters they denote; encoded with the associated character encoding. -/
  | chars (cs : List TChar)
  /-- A `numeric-escape-sequence` with value `v`: contributes one code unit. -/
  | numeric (v : Nat)
  /-- A `conditional-escape-sequence`: contributes an
  implementation-defined code unit sequence. -/
  | conditional (c : TChar)
  deriving Repr, DecidableEq

/-- The member of the translation character set denoted by a
character-denoting `s-char`; `some none` for a numeric or conditional
escape sequence; `none` if a universal-character-name does not designate a
character. -/
def CChar.denotedChar (U : UnicodeData) : CChar → Option (Option TChar)
  | .basic c => some (some c)
  | .escape (.simple d) => some (some d)
  | .escape (.octal _) | .escape (.hex _) | .escape (.conditional _) => some none
  | .ucn u => (u.designate U).map some

/-- [lex.string]/9: group a `s-char-sequence` into the runs it is encoded
in; `none` if a universal-character-name designates no character. -/
def groupRuns (U : UnicodeData) : List CChar → Option (List StringRun)
  | [] => some []
  | .escape (.octal v) :: rest => (groupRuns U rest).map (.numeric v :: ·)
  | .escape (.hex v) :: rest => (groupRuns U rest).map (.numeric v :: ·)
  | .escape (.conditional c) :: rest => (groupRuns U rest).map (.conditional c :: ·)
  | c :: rest =>
      (c.denotedChar U).bind fun d =>
        (groupRuns U rest).bind fun rs =>
          match d with
          | some d => some (match rs with
              | .chars cs :: rs' => .chars (d :: cs) :: rs'
              | rs' => .chars [d] :: rs')
          | none => none

/-- [lex.string]/9: the runs of a string literal's character sequence. -/
def StringLiteral.runs (U : UnicodeData) (l : StringLiteral) : Option (List StringRun) :=
  l.schars |>.bind (groupRuns U)

#guard (parseStringLiteral "\"a\\nb\"".toList).map (fun (l, _) => l.runs asciiUnicode)
  = some (some [.chars ['a', '\n', 'b']])
#guard (parseStringLiteral "\"\\x41\"".toList).map (fun (l, _) => l.runs asciiUnicode)
  = some (some [.numeric 0x41])
#guard (parseStringLiteral "\"a\\x41 b\"".toList).map (fun (l, _) => l.runs asciiUnicode)
  = some (some [.chars ['a'], .numeric 0x41, .chars [' ', 'b']])
#guard (parseStringLiteral "\"\\x41b\"".toList).map (fun (l, _) => l.runs asciiUnicode)
  = some (some [.numeric 0x41B])
#guard (parseStringLiteral "\"\\u0041\"".toList).map (fun (l, _) => l.runs asciiUnicode)
  = some (some [.chars ['A']])
#guard (parseStringLiteral "\"\\N{LATIN SMALL LETTER A}\"".toList).map (fun (l, _) => l.runs asciiUnicode)
  = some none
#guard (parseStringLiteral "\"\\q\\n\"".toList).map (fun (l, _) => l.runs asciiUnicode)
  = some (some [.conditional 'q', .chars ['\n']])

/-! ## Stateful character encodings -/

/-- [lex.string]/9: the implementation's encoder for the literal encoding
`E` of a string literal: a (possibly stateful) encoding of a contiguous
sequence of characters. The draft recommends that the first sequence be
encoded beginning with the initial encoding state, that later sequences
begin with the final state of the prior one, and that numeric escape
sequences leave the state alone; this is how `encodeRuns` evaluates a
literal, with the state effects of numeric and conditional escapes as
parameters. -/
structure StringEncoding (E : LiteralEncoding) where
  /-- The encoding state. -/
  State : Type
  /-- The initial encoding state. -/
  initial : State
  /-- Encode a contiguous sequence of characters beginning in the given
  state; `none` if a character lacks representation in the encoding. -/
  encodeRun : State → List TChar → Option (List CodeUnit × State)
  /-- A single character encoded from the initial state yields what the
  literal encoding of [lex.charset] yields. -/
  enc_single : ∀ c us st', encodeRun initial [c] = some (us, st') → E.encode c = some us
  enc_single_intro : ∀ c us, E.encode c = some us → ∃ st', encodeRun initial [c] = some (us, st')
  /-- A run fails to encode only because one of its characters lacks
  representation. -/
  enc_fail : ∀ st cs, encodeRun st cs = none → ∃ c ∈ cs, E.encode c = none
  /-- The implementation-defined code unit sequence contributed by a
  `conditional-escape-sequence`. -/
  conditionalUnits : TChar → List CodeUnit
  /-- The implementation-defined effect of a `conditional-escape-sequence`
  on the encoding state. -/
  conditionalEffect : TChar → State → State
  /-- The effect a `numeric-escape-sequence` has on the encoding state; the
  draft recommends that it have none (`followsNumericRecommendation`). -/
  numericEffect : State → State

/-- The implementation follows the recommendation that numeric escape
sequences have no effect on encoding state. -/
def StringEncoding.followsNumericRecommendation (E : StringEncoding Enc) : Prop :=
  E.numericEffect = fun st => st

/-- Encode a run character by character with a stateless literal encoding. -/
def statelessRun (E : LiteralEncoding) : Unit → List TChar → Option (List CodeUnit × Unit)
  | _, [] => some ([], ())
  | st, c :: cs => (E.encode c).bind fun us => (statelessRun E st cs).map fun (vs, s) => (us ++ vs, s)

/-- A stateless encoding: the encoding state is trivial and each character is
encoded independently. -/
def LiteralEncoding.stateless (E : LiteralEncoding) : StringEncoding E where
  State := Unit
  initial := ()
  encodeRun := statelessRun E
  enc_single := by
    intro c us st' h
    simp only [statelessRun] at h
    cases hc : E.encode c with
    | some u => simp only [hc, Option.bind_some] at h; cases h; simp
    | none => rw [hc] at h; simp at h
  enc_single_intro := by
    intro c us h
    refine ⟨(), ?_⟩
    simp [statelessRun, h]
  enc_fail := by
    intro st cs h
    revert st
    induction cs with
    | nil => intro st h; simp [statelessRun] at h
    | cons c cs ih =>
        intro st h
        simp only [statelessRun] at h
        cases hc : E.encode c with
        | some u =>
            rw [hc] at h
            simp only [Option.bind_some] at h
            cases hx : statelessRun E st cs with
            | none => obtain ⟨c', hc', hc''⟩ := ih st hx; exact ⟨c', List.mem_cons.mpr (Or.inr hc'), hc''⟩
            | some x => rw [hx] at h; simp at h
        | none => exact ⟨c, List.mem_cons_self, hc⟩
  conditionalUnits _ := []
  conditionalEffect _ st := st
  numericEffect st := st

/-- [lex.string]/9 note: for a stateless encoding, the code unit sequence of
a run is the sequence obtained by encoding each character independently. -/
theorem LiteralEncoding.stateless_encodeRun (E : LiteralEncoding) (st : Unit) (cs : List TChar)
    (h : ∀ c ∈ cs, ∃ us, E.encode c = some us) :
    (LiteralEncoding.stateless E).encodeRun st cs = some (cs.flatMap fun c => (E.encode c).getD [], st) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc : ∃ us, E.encode c = some us := h c (List.mem_cons_self)
      obtain ⟨us, hc⟩ := hc
      have hih := ih (fun c' hc' => h c' (List.mem_cons.mpr (Or.inr hc')))
      rw [show (LiteralEncoding.stateless E).encodeRun = statelessRun E from rfl]
      rw [show (LiteralEncoding.stateless E).encodeRun st cs = statelessRun E st cs from rfl] at hih
      simp only [statelessRun, hc, Option.bind_some, List.flatMap_cons] at hih ⊢
      rw [hih]
      rfl

/-- [basic.fundamental]: the corresponding unsigned type for the underlying
type of a string literal's array element type. For `char` it is
`unsigned char` ([basic.fundamental]); for `wchar_t` it is an
implementation-chosen unsigned integer type of the same width. -/
structure ElementTypes (I : Implementation) where
  /-- The unsigned integer type whose width equals `wchar_t`'s. -/
  wcharUnsigned : Fundamental
  wcharUnsigned_width : I.width wcharUnsigned = I.width .wcharT
  wcharUnsigned_isUnsigned : I.isSigned wcharUnsigned = false

/-- The corresponding unsigned type for the underlying type of the array
element type of a string literal. -/
def elementUnsignedType (T : ElementTypes I) : Fundamental → Fundamental
  | .char => .unsignedChar
  | .wcharT => T.wcharUnsigned
  | t => Fundamental.toUnsigned t

/-- [lex.string]/9: the value of a numeric escape sequence: `v` if
representable in the array element type; otherwise, for ordinary and wide
literals, the unique value of the element type congruent to `v` modulo `2^N`
if `v` fits the corresponding unsigned type of the underlying type;
otherwise ill-formed. (This refines `numericEscapeValue`, which uses
`Fundamental.toUnsigned` and so cannot express the underlying type of a
signed `char` or `wchar_t`.) -/
def numericEscapeValue' (I : Implementation) (T : ElementTypes I) (p : EncodingPrefix) (v : Nat) : Option Nat :=
  if I.representable p.charType (Int.ofNat v) then some v
  else if (p == .none || p == .L) = true then
    if I.representable (elementUnsignedType T p.charType) (Int.ofNat v) then some (v % 2 ^ I.width p.charType) else none
  else none

/-- [lex.string]/9: the sequence of code unit values of the literal's runs:
character runs are encoded starting from the given state, each numeric
escape contributes its single code unit (and has the given effect on the
state), each conditional escape its implementation-defined sequence. `none`
if a character lacks representation or a numeric escape has no value. -/
def StringEncoding.encodeRuns (I : Implementation) (T : ElementTypes I) (E : StringEncoding Enc)
    (p : EncodingPrefix) : E.State → List StringRun → Option (List CodeUnit × E.State)
  | st, [] => some ([], st)
  | st, .chars cs :: rs =>
      (E.encodeRun st cs).bind fun (us, st') =>
        (E.encodeRuns I T p st' rs).map fun (vs, st'') => (us ++ vs, st'')
  | st, .numeric v :: rs =>
      match numericEscapeValue' I T p v with
      | some w => (E.encodeRuns I T p (E.numericEffect st) rs).map fun (vs, st'') => ((w : CodeUnit) :: vs, st'')
      | none => none
  | st, .conditional c :: rs =>
      (E.encodeRuns I T p (E.conditionalEffect c st) rs).map fun (vs, st'') =>
        (E.conditionalUnits c ++ vs, st'')

/-- [lex.string]/9: the sequence of code unit values the string literal
object is initialized with: the runs' code units, then the terminating null
character. The encoder `E` is for the implementation's encoding associated
with the literal's prefix. -/
def StringLiteral.objectUnits (I : Implementation) (T : ElementTypes I) (U : UnicodeData) (C : CharsetImpl)
    (l : StringLiteral) (E : StringEncoding (C.encodeWith l.encPrefix)) : Option (List CodeUnit) :=
  l.runs U |>.bind fun rs => (E.encodeRuns I T l.encPrefix E.initial rs).map (·.1 ++ [0])

/-- [lex.string]/1, /9: `n`, the number of encoded code units of the string
literal including the terminating null character; the size of the array. -/
def StringLiteral.unitCount (I : Implementation) (T : ElementTypes I) (U : UnicodeData) (C : CharsetImpl)
    (l : StringLiteral) (E : StringEncoding (C.encodeWith l.encPrefix)) : Option Nat :=
  (StringLiteral.objectUnits I T U C l E).map (·.length)

/-- [lex.string]/1: the type of a string literal, `array of n const T`, with
`n` computed from the literal ([lex.string]/9). -/
def StringLiteral.evaluatedType (I : Implementation) (T : ElementTypes I) (U : UnicodeData)
    (C : CharsetImpl) (l : StringLiteral) (E : StringEncoding (C.encodeWith l.encPrefix)) : Option CppType :=
  (l.unitCount I T U C E).map (l.typeOf ·)

/-- [lex.string]/9: the conformance of a string literal's evaluation: every
run of characters must be encodable in the associated character encoding
(the program is ill-formed otherwise) and every numeric escape sequence must
have a value. -/
def StringLiteral.conformance9 (I : Implementation) (T : ElementTypes I) (U : UnicodeData)
    (C : CharsetImpl) (l : StringLiteral) (E : StringEncoding (C.encodeWith l.encPrefix)) : Conformance :=
  match l.runs U with
  | none => .illFormed
  | some rs =>
      if (E.encodeRuns I T l.encPrefix E.initial rs).isSome then .wellFormed else .illFormed

theorem StringLiteral.conformance9_iff (I : Implementation) (U : UnicodeData) (C : CharsetImpl)
    (T : ElementTypes I) (l : StringLiteral) (E : StringEncoding (C.encodeWith l.encPrefix)) (rs : List StringRun)
    (h : l.runs U = some rs) :
    l.conformance9 I T U C E = .wellFormed ↔ (E.encodeRuns I T l.encPrefix E.initial rs).isSome = true := by
  simp only [conformance9, h]
  cases hr : E.encodeRuns I T l.encPrefix E.initial rs with
  | none => simp
  | some us => simp

/-! ## Numeric escape sequences in strings -/

theorem ordinaryPrefix_cond (p : EncodingPrefix) (h : p = .none ∨ p = .L) : (p == .none || p == .L) = true := by
  cases h with
  | inl h => subst h; rfl
  | inr h => subst h; rfl

theorem nonOrdinaryPrefix_cond (p : EncodingPrefix) (h : p ≠ .none ∧ p ≠ .L) :
    (p == .none || p == .L) = false := by
  simp [h.1, h.2]

/-- [lex.string]/9: if `v` is not representable in the array element type
`T` but is representable in `T`'s corresponding unsigned type, and the
prefix is absent or `L`, the code unit is the unique value below `2^N`
congruent to `v` modulo `2^N`, where `N` is the width of `T`. -/
theorem numericEscapeValue_congruent (I : Implementation) (p : EncodingPrefix) (v : Nat)
    (h₁ : ¬ I.representable p.charType (Int.ofNat v))
    (h₂ : I.representable (Fundamental.toUnsigned p.charType) (Int.ofNat v))
    (h₃ : p = .none ∨ p = .L) :
    numericEscapeValue I p v = some (v % 2 ^ I.width p.charType) := by
  simp only [numericEscapeValue]
  rw [if_neg h₁, if_pos h₂, if_pos (ordinaryPrefix_cond p h₃)]

/-- [lex.string]/9: the value contributed by a numeric escape sequence that
wraps around is less than `2^N` and congruent to `v` modulo `2^N`, where `N`
is the width of the array element type. -/
theorem numericEscapeValue_mod_two_pow (I : Implementation) (p : EncodingPrefix) (v w : Nat)
    (h₁ : ¬ I.representable p.charType (Int.ofNat v))
    (h₂ : I.representable (Fundamental.toUnsigned p.charType) (Int.ofNat v))
    (h₃ : p = .none ∨ p = .L) :
    numericEscapeValue I p v = some w →
      w % 2 ^ I.width p.charType = v % 2 ^ I.width p.charType ∧ w < 2 ^ I.width p.charType := by
  intro h
  rw [numericEscapeValue_congruent I p v h₁ h₂ h₃] at h
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨Nat.mod_mod _ _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- [lex.string]/9: a numeric escape sequence whose value is not representable
in the element type, whose prefix is not absent or `L`, and which is not
representable in the unsigned counterpart either, makes the program
ill-formed: it contributes no code unit. -/
theorem numericEscapeValue_none (I : Implementation) (p : EncodingPrefix) (v : Nat)
    (h₁ : ¬ I.representable p.charType (Int.ofNat v))
    (h₂ : ¬ I.representable (Fundamental.toUnsigned p.charType) (Int.ofNat v))
    (h₃ : p ≠ .none ∧ p ≠ .L) : numericEscapeValue I p v = none := by
  have hc : ¬ ((p == .none || p == .L) = true) := by simp [nonOrdinaryPrefix_cond p h₃]
  simp only [numericEscapeValue]
  split
  · next h => exact absurd h h₁
  · first
    | rfl
    | (split; · next h => exact absurd h hc; · exact if_neg h₂)

/-- [lex.string]/9: if every run is encoded, a numeric escape sequence
contributes exactly one code unit with its value. -/
theorem encodeRuns_numeric (I : Implementation) (E : StringEncoding Enc) (p : EncodingPrefix)
    (T : ElementTypes I) (st : E.State) (v : Nat) (rs : List StringRun) (w : Nat)
    (hv : numericEscapeValue' I T p v = some w) (vs : List CodeUnit) (st' : E.State)
    (h : E.encodeRuns I T p (E.numericEffect st) rs = some (vs, st')) :
    E.encodeRuns I T p st (.numeric v :: rs) = some ((w : CodeUnit) :: vs, st') := by
  simp only [StringEncoding.encodeRuns, hv, h]
  rfl

theorem unicode_total_letter (C : CharsetImpl) (p : EncodingPrefix) (c : TChar) :
    (p = .u8 ∨ p = .u ∨ p = .U) → ((C.encodeWith p).encode c).isSome = true := by
  intro hp
  match hp with
  | Or.inl h => subst h; rw [CharsetImpl.encodeWith, C.utf8_standard c]; rfl
  | Or.inr (Or.inl h) => subst h; rw [CharsetImpl.encodeWith, C.utf16_standard c]; rfl
  | Or.inr (Or.inr h) => subst h; rw [CharsetImpl.encodeWith, C.utf32_standard c]; rfl

/-- [lex.string]/9 note: no character lacks representation in a Unicode
encoding form, so every run of characters is encoded. -/
theorem unicode_encodeRun_isSome (C : CharsetImpl) (p : EncodingPrefix) (hp : p = .u8 ∨ p = .u ∨ p = .U)
    (E : StringEncoding (C.encodeWith p)) (st : E.State) (cs : List TChar) :
    (E.encodeRun st cs).isSome = true := by
  cases hr : E.encodeRun st cs with
  | none =>
      obtain ⟨c, _, hc⟩ := E.enc_fail st cs hr
      have hb := unicode_total_letter C p c hp
      rw [hc] at hb
      exact absurd hb (by simp)
  | some _ => rfl

theorem isSome_map_of_isSome {α β : Type} (f : α → β) (o : Option α) (h : o.isSome = true) :
    (o.map f).isSome = true := by
  cases o with
  | none => simp at h
  | some x => rfl

/-- [lex.string]/9 note: for the Unicode encodings every character has a
representation, so a run of characters always encodes. -/
theorem encodeRuns_chars_unicode (I : Implementation) (T : ElementTypes I) (C : CharsetImpl)
    (p : EncodingPrefix) (hp : p = .u8 ∨ p = .u ∨ p = .U) (E : StringEncoding (C.encodeWith p))
    (st : E.State) (cs : List TChar) (rs : List StringRun)
    (ih : ∀ st, (E.encodeRuns I T p st rs).isSome = true) :
    (E.encodeRuns I T p st (.chars cs :: rs)).isSome = true := by
  cases hx : E.encodeRun st cs with
  | none =>
      have hb := unicode_encodeRun_isSome C p hp E st cs
      rw [hx] at hb
      simp at hb
  | some x =>
      obtain ⟨us, st'⟩ := x
      simp only [StringEncoding.encodeRuns, hx, Option.bind_some]
      exact isSome_map_of_isSome _ _ (ih st')

theorem encodeRuns_numeric_unicode (I : Implementation) (T : ElementTypes I) (E : StringEncoding Enc)
    (p : EncodingPrefix) (st : E.State) (v : Nat) (rs : List StringRun)
    (hv : (numericEscapeValue' I T p v).isSome = true)
    (ih : ∀ st, (E.encodeRuns I T p st rs).isSome = true) :
    (E.encodeRuns I T p st (.numeric v :: rs)).isSome = true := by
  cases hx : numericEscapeValue' I T p v with
  | none => rw [hx] at hv; simp at hv
  | some w =>
      simp only [StringEncoding.encodeRuns, hx]
      exact isSome_map_of_isSome _ _ (ih (E.numericEffect st))

/-- [lex.string]/9 note: for the Unicode encodings every character has a
representation, so the runs of a literal are all encoded as long as each
numeric escape sequence has a value. -/
theorem encodeRuns_unicode (I : Implementation) (T : ElementTypes I) (C : CharsetImpl) (p : EncodingPrefix)
    (hp : p = .u8 ∨ p = .u ∨ p = .U) (E : StringEncoding (C.encodeWith p)) (rs : List StringRun)
    (hnum : ∀ r ∈ rs, ∀ v, r = StringRun.numeric v → (numericEscapeValue' I T p v).isSome = true) :
    ∀ st : E.State, (E.encodeRuns I T p st rs).isSome = true := by
  induction rs with
  | nil => intro st; rfl
  | cons r rs ih =>
      intro st
      have hnum' := fun r' hr' => hnum r' (List.mem_cons.mpr (Or.inr hr'))
      cases r with
      | chars cs => exact encodeRuns_chars_unicode I T C p hp E st cs rs (fun st => ih (fun r' hr' => hnum' r' hr') st)
      | numeric v =>
          exact encodeRuns_numeric_unicode I T E p st v rs (hnum (.numeric v) (List.mem_cons_self) v rfl)
            (fun st => ih (fun r' hr' => hnum' r' hr') st)
      | conditional c =>
          simp only [StringEncoding.encodeRuns]
          exact isSome_map_of_isSome _ _ (ih (fun r' hr' => hnum' r' hr') (E.conditionalEffect c st))

/-- [lex.string]/9 note: a `u8`, `u` or `U` literal with a well-formed
character sequence is ill-formed at evaluation only because of a numeric
escape sequence that has no value (for `char8_t`, `char16_t` and `char32_t`
there is no wraparound: the value must fit the element type). -/
theorem unicode_conformance (C : CharsetImpl) (l : StringLiteral)
    (hl : l.encPrefix = .u8 ∨ l.encPrefix = .u ∨ l.encPrefix = .U)
    (E : StringEncoding (C.encodeWith l.encPrefix)) (rs : List StringRun) (h : l.runs asciiUnicode = some rs)
    (hnum : ∀ r ∈ rs, ∀ v, r = StringRun.numeric v →
      (numericEscapeValue' latin1Impl latin1ElementTypes l.encPrefix v).isSome = true) :
    StringLiteral.conformance9 latin1Impl latin1ElementTypes asciiUnicode C l E = .wellFormed := by
  simp only [StringLiteral.conformance9, h]
  rw [if_pos (encodeRuns_unicode latin1Impl latin1ElementTypes C l.encPrefix hl E rs hnum E.initial)]

/-! ## Examples -/

/-- The first string literal of `s`, for use in the checks below. -/
def lit (s : String) : StringLiteral :=
  match parseStringLiteral s.toList with
  | some (l, _) => l
  | none => default

/-- A Latin-1 implementation: `char` is 8 bits and unsigned, `wchar_t` 32 bits
and unsigned, widths as in LP64. -/
def latin1Impl : Implementation where
  charBit := 8
  charBit_ge := by decide
  width := fun t => match t with
    | .bool => 1 | .char => 8 | .signedChar => 8 | .unsignedChar => 8 | .char8T => 8
    | .char16T => 16 | .char32T => 32 | .wcharT => 32
    | .short => 16 | .unsignedShort => 16 | .int => 32 | .unsignedInt => 32
    | .long => 64 | .unsignedLong => 64 | .longLong => 64 | .unsignedLongLong => 64
    | .float => 32 | .double => 64 | .longDouble => 128
    | .extSigned _ => 64 | .extUnsigned _ => 64 | .extFloat _ => 64
    | .void => 0 | .nullptrT => 32 | .metaInfo => 64
  charIsSigned := false
  wcharIsSigned := false
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by intro t; cases t <;> rfl

/-- A variant of `latin1Impl` whose `wchar_t` is a signed 32-bit type. -/
def latin1SignedImpl : Implementation := { latin1Impl with wcharIsSigned := true }

/-- The underlying types of `latin1Impl`: `wchar_t`'s underlying type has the
width of `unsigned int`. -/
def latin1ElementTypes : ElementTypes latin1Impl := ⟨.unsignedInt, rfl, rfl⟩

/-- The underlying types of `latin1SignedImpl`. -/
def latin1SignedElementTypes : ElementTypes latin1SignedImpl := ⟨.unsignedInt, rfl, rfl⟩

/-- An implementation whose ordinary and wide literal encodings map each
character to its code unit value (so every character is representable),
with the standard Unicode encoding forms for `u8`, `u` and `U`. -/
def codepointCharset : CharsetImpl where
  ordinary := utf32LiteralEncoding
  wide := utf32LiteralEncoding
  stdcMbMightNeqWc := true
  agree := by intro h; simp at h
  execution := default
  utf8 := utf8LiteralEncoding
  utf16 := utf16LiteralEncoding
  utf32 := utf32LiteralEncoding
  utf8_standard := fun _ => rfl
  utf16_standard := fun _ => rfl
  utf32_standard := fun _ => rfl

/-- The code units of a run under `shiftEncoding`: `true` is the shifted
state, in which each character is encoded as its code point plus one. -/
def shiftRun : Bool → List TChar → List CodeUnit × Bool
  | _, [] => ([], true)
  | false, c :: cs => let (us, s) := shiftRun true cs; ((c.toNat : CodeUnit) :: us, s)
  | true, c :: cs => let (us, s) := shiftRun true cs; ((c.toNat + 1 : CodeUnit) :: us, s)

/-- A stateful encoding: the state records whether the encoding has already
emitted a character ("shifted"); once shifted, each subsequent character of
the literal's sequence is encoded as its code point plus one. -/
def shiftEncoding : StringEncoding utf32LiteralEncoding where
  State := Bool
  initial := false
  encodeRun st cs := some (shiftRun st cs)
  enc_single := by
    intro c us st' h
    have hr : shiftRun false [c] = (([c.toNat] : List CodeUnit), true) := rfl
    change shiftRun false [c] = some (us, st') at h
    rw [hr] at h
    cases h
    rfl
  enc_single_intro := by
    intro c us h
    change utf32Encode c = some us at h
    simp only [utf32Encode, Option.some.injEq] at h
    subst h
    exact ⟨true, rfl⟩
  enc_fail st cs h := absurd h (Option.some_ne_none _)
  conditionalUnits _ := [0x1B, 0]
  conditionalEffect _ _ := true
  numericEffect st := st

/-- The stateless encoder for the ordinary (and wide) literal encoding of
`codepointCharset`. -/
def cpStateless : StringEncoding (codepointCharset.encodeWith .none) :=
  LiteralEncoding.stateless utf32LiteralEncoding

/-- The shift-state encoder for the ordinary literal encoding of
`codepointCharset`. -/
def cpShift : StringEncoding (codepointCharset.encodeWith .none) := shiftEncoding

/-- [lex.string]/7: the character sequence of a sequence of adjacent string
literals after concatenation in translation phase 5: the lexical structure and
grouping of the contents of the individual literals is retained. -/
def StringLiterals.runsOf (U : UnicodeData) : List StringLiteral → Option (List StringRun)
  | [] => some []
  | l :: ls => (l.runs U).bind fun rs => (StringLiterals.runsOf U ls).map (rs ++ ·)

/-- [lex.string]/7, /9: the code unit sequence of the string literal object
resulting from a sequence of adjacent string literals with common
encoding-prefix `p`, encoded with `E`. -/
def StringLiterals.objectUnits (I : Implementation) (U : UnicodeData) (C : CharsetImpl)
    (T : ElementTypes I) (p : EncodingPrefix) (E : StringEncoding (C.encodeWith p)) (ls : List StringLiteral) :
    Option (List CodeUnit) :=
  (StringLiterals.runsOf U ls).bind fun rs => (E.encodeRuns I T p E.initial rs).map (·.1 ++ [0])

theorem StringLiterals.objectUnits_single (I : Implementation) (T : ElementTypes I) (U : UnicodeData) (C : CharsetImpl)
    (l : StringLiteral) (E : StringEncoding (C.encodeWith l.encPrefix)) :
    StringLiterals.objectUnits I U C T l.encPrefix E [l] = StringLiteral.objectUnits I T U C l E := by
  simp [StringLiterals.objectUnits, StringLiterals.runsOf, StringLiteral.objectUnits]

/-- [lex.string]/9 note: when encoding a stateful character encoding, the
encoded code unit sequence can differ from the sequence obtained by encoding
each character independently (`"aa"` encodes to `[97, 98]`, not `[97, 97]`). -/
theorem stateful_differs_from_independent :
    shiftEncoding.encodeRun false "aa".toList = some ([97, 98], true)
    ∧ ("aa".toList.flatMap fun c => (utf32LiteralEncoding.encode c).getD []) = [97, 97] := by
  refine ⟨rfl, rfl⟩

/-- [lex.string]/9: with a stateful encoding, the first character sequence
begins in the initial encoding state and a later sequence begins in the
final state of the prior one. -/
theorem stateful_runs_in_sequence :
    shiftEncoding.encodeRuns latin1Impl latin1ElementTypes .none shiftEncoding.initial [.chars ['a'], .chars ['a']]
      = some ([97, 98], true) := rfl

/-- [lex.string]/9: with a stateful encoding, the first character sequence
begins in the initial encoding state and a later sequence begins in the
final state of the prior one: `"a\nb"` is one run whose second and third
characters are encoded in the shifted state, as `[97, 11, 99]`. -/
theorem stateful_runs_in_sequence_literal :
    (lit "\"a\\nb\"").objectUnits latin1Impl latin1ElementTypes asciiUnicode
        codepointCharset cpShift = some [97, 11, 99, 0] := by
  decide

/-- [lex.string]/9: a numeric escape sequence has no effect on the encoding
state in an implementation that follows the recommendation: in `"a\x41a"`
the last `a` is encoded in the state left by the first `a`. -/
theorem numeric_no_state_effect :
    shiftEncoding.encodeRuns latin1Impl latin1ElementTypes .none shiftEncoding.initial
        [.chars ['a'], .numeric 0x41, .chars ['a']] = some ([97, 0x41, 98], true) := by
  rfl

/-- [lex.string]/9: an implementation that does not follow the recommendation
may let a numeric escape sequence reset the encoding state. -/
def resettingEncoding : StringEncoding utf32LiteralEncoding where
  State := Bool
  initial := false
  encodeRun st cs := some (shiftRun st cs)
  enc_single := shiftEncoding.enc_single
  enc_single_intro := shiftEncoding.enc_single_intro
  enc_fail := shiftEncoding.enc_fail
  conditionalUnits _ := []
  conditionalEffect _ _ := true
  numericEffect _ := false

theorem not_follows_recommendation : ¬ resettingEncoding.followsNumericRecommendation := by
  intro h
  have h1 := congrFun h true
  have h2 : resettingEncoding.numericEffect true = false := rfl
  rw [h2] at h1
  simp at h1

theorem numeric_resets_state :
    resettingEncoding.encodeRuns latin1Impl latin1ElementTypes .none resettingEncoding.initial
        [.chars ['a'], .numeric 0x41, .chars ['a']] = some ([97, 0x41, 97], true) := by
  rfl

/-- [lex.string]/9: a `conditional-escape-sequence` contributes the
implementation-defined code unit sequence and has the
implementation-defined effect on the encoding state. -/
theorem conditional_units :
    shiftEncoding.encodeRuns latin1Impl latin1ElementTypes .none shiftEncoding.initial [.conditional 'q', .chars ['a']]
      = some ([0x1B, 0, 98], true) := by
  rfl

/-- [lex.string]/7 example: `"\xA" "B"` represents the code unit `\xA` and
the character `B` after concatenation, not the single code unit `\xAB`
that the single literal `"\xAB"` represents. -/
theorem concat_escape_units :
    ((StringLiteral.concatenate [
        lit "\"\\xA\"",
        lit "\"B\""]).runs asciiUnicode).getD []
      = [.numeric 0xAB]
    ∧ StringLiterals.objectUnits latin1Impl asciiUnicode codepointCharset latin1ElementTypes .none cpStateless
        [lit "\"\\xA\"",
         lit "\"B\""]
      = some [0xA, 66, 0]
    ∧ (lit "\"\\xAB\"").objectUnits
        latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless
      = some [0xAB, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- [lex.string]/7 example: `R"(\u00)" "41"` represents six characters,
starting with a backslash and ending with the digit `1`, not the character
designated by `\u0041`. -/
theorem concat_raw_units :
    ((StringLiteral.concatenate [
        lit "R\"(\\u00)\"",
        lit "\"41\""]).runs asciiUnicode).getD []
      = [.chars ['A']]
    ∧ StringLiterals.objectUnits latin1Impl asciiUnicode codepointCharset latin1ElementTypes .none cpStateless
        [lit "R\"(\\u00)\"",
         lit "\"41\""]
      = some [92, 117, 48, 48, 52, 49, 0] := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

/-- [lex.string]/7, Table [lex.string.concat]: `u"a" u"b"`, `u"a" "b"` and
`"a" u"b"` all have the common prefix `u` and the same code units as
`u"ab"`. -/
theorem concat_table_units :
    [[("u\"a\"", "u\"b\""), ("u\"a\"", "\"b\""), ("\"a\"", "u\"b\"")]].all
      (fun row => row.all fun (a, b) =>
        StringLiterals.objectUnits latin1Impl asciiUnicode codepointCharset latin1ElementTypes .u (LiteralEncoding.stateless utf16LiteralEncoding)
            [((parseStringLiteral a.toList).map (·.1)).get!,
             ((parseStringLiteral b.toList).map (·.1)).get!]
          = some [97, 98, 0]) = true := by
  decide

/-- [lex.string]/9: `"\u0041b"` is initialized with the code units of the
designated character `A` followed by `b`. -/
theorem ucn_units :
    (lit "\"\\u0041b\"").objectUnits
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless
    = some [65, 98, 0] := by
  decide

/-- [lex.string]/9: a numeric escape sequence whose value is not
representable in the element type of a `u"..."` literal makes the program
ill-formed (there is no wraparound for `char16_t`). -/
theorem numeric_escape_out_of_range :
    (lit "u\"\\x1F600\"").objectUnits
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset
        (LiteralEncoding.stateless utf16LiteralEncoding) = none
    ∧ (lit "u\"\\x1F600\"").conformance9
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset (LiteralEncoding.stateless utf16LiteralEncoding)
      = .illFormed := by
  decide

/-- [lex.string]/9: in a wide literal with signed 32-bit `wchar_t`,
`\x80000000` is not representable in `wchar_t` but is in its corresponding
unsigned type, so it takes the value congruent to it modulo `2^32`, namely
`2^31` itself. -/
theorem numeric_escape_wraps :
    numericEscapeValue' latin1SignedImpl latin1SignedElementTypes .L 0x80000000 = some 0x80000000
    ∧ (lit "L\"\\x80000000\"").objectUnits
      latin1SignedImpl latin1SignedElementTypes asciiUnicode codepointCharset cpStateless = some [0x80000000, 0] := by
  decide

/-- [lex.string]/9: `\x100` fits neither `char` nor `unsigned char`, so an
ordinary literal containing it makes the program ill-formed. -/
theorem numeric_escape_too_large :
    numericEscapeValue' latin1Impl latin1ElementTypes .none 0x100 = none
    ∧ (lit "\"\\x100\"").objectUnits
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless = none
    ∧ (lit "\"\\x100\"").conformance9
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless = .illFormed := by
  decide

/-- [lex.string]/9: an ordinary literal of `"\q"` contributes the
implementation-defined sequence of the conditional escape sequence. -/
theorem conditional_in_literal :
    (lit "\"\\q\"").objectUnits
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpShift = some [0x1B, 0, 0] := by
  decide

/-- [lex.string]/4 note, /5 example: raw strings and plain literals with the
same characters have different code units; `R"(\n)"` is the two characters
`\` and `n`, `"\n"` the single character new-line. -/
theorem raw_vs_plain_units :
    (lit "R\"(\\n)\"").objectUnits
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless = some [92, 110, 0]
    ∧ (lit "\"\\n\"").objectUnits
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless = some [10, 0]
    ∧ (lit "\"\"").objectUnits
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless = some [0]
    := by
  decide

/-- [lex.string]/1: the type of `""` is `array of 1 const char`: only the
terminating null. -/
theorem empty_literal_type :
    (lit "\"\"").evaluatedType latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless
      = some (.array (.mk CV.c (.fundamental .char)) (some 1)) := rfl

/-- [lex.string]/1: the number of code units `n` of `"a\u0041"` is 3: two
characters and the terminating null. -/
theorem unitCount_example :
    (lit "\"a\\u0041\"").unitCount
      latin1Impl latin1ElementTypes asciiUnicode codepointCharset cpStateless = some 3 := by
  decide

end CppStd.Lex.Part01
