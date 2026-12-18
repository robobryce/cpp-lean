import CppStd.Text.Part04.Common

/-!
# [format.string.escaped] Formatting escaped characters and strings

A string `S` of `charT` is a sequence of code units (values of `charT`)
interpreted in the associated character encoding `CE` of `charT`
([lex.string.literal]). `E` is built by appending characters (a list of
`Char`); the Unicode properties the draft delegates to the Unicode
Standard (UAX #44) and the treatment of shift sequences are parameters.
-/

namespace CppStd.Text.Part04

/-- A code unit: the value of an object of type `charT`. -/
abbrev CodeUnit := Nat

/-- A character: the value a code unit sequence encodes (a Unicode scalar
value for UTF encodings). -/
abbrev CodePoint := Nat

/-- [format.string.escaped]/2: every code unit sequence `X` in `S` either
encodes a single character, is a shift sequence, or is a sequence of
ill-formed code units. -/
inductive Decoded where
  /-- `X` encodes the single character `c` in `units` code units. -/
  | char (c : CodePoint) (units : Nat)
  /-- `X` is a shift sequence of `units` code units. -/
  | shift (units : Nat)
  /-- `X` is a sequence of ill-formed code units. -/
  | illFormed (units : List CodeUnit)
  deriving DecidableEq, Repr

/-- Number of code units of `S` consumed by a decoded sequence. -/
def Decoded.consumed : Decoded → Nat
  | .char _ n => n
  | .shift n => n
  | .illFormed us => us.length

/-- The associated character encoding `CE` of `charT` as used by
[format.string.escaped]/2: it interprets `S` and constructs `E`. -/
structure Codec where
  /-- Decodes the leading code unit sequence `X` of `S`; `none` at the end
  of `S`. -/
  decode : List CodeUnit → Option Decoded
  /-- End of `S`. -/
  decode_nil : decode [] = none
  /-- A decoded sequence consumes at least one code unit. -/
  decode_progress : ∀ s x, decode s = some x → 0 < x.consumed
  /-- A decoded sequence consumes at most the rest of `S`. -/
  decode_le : ∀ s x, decode s = some x → x.consumed ≤ s.length
  /-- Whether `CE` is UTF-8, UTF-16 or UTF-32. -/
  isUTF : Bool
  /-- For an encoding that is none of these: the implementation-defined
  set of separator or non-printable characters. -/
  nonPrintable : CodePoint → Bool
  /-- The effect of a shift sequence on `E` and on further decoding of `S`
  is unspecified ([format.string.escaped]/2); an implementation chooses the
  characters appended to `E` and the number of code units consumed. -/
  shiftEffect : List CodeUnit → Option (Chars × Nat)
  /-- A shift sequence consumes at least one and at most the remaining code
  units. -/
  shiftEffect_range : ∀ s t n, shiftEffect s = some (t, n) → 0 < n ∧ n ≤ s.length

/-- The Unicode Standard data that [format.string.escaped]/2 defers to
UAX #44: the `General_Category` groups and `Grapheme_Extend`. -/
structure UnicodeProps where
  /-- `General_Category` has a value in the groups `Separator` (`Z`) or
  `Other` (`C`). -/
  separatorOrOther : CodePoint → Bool
  /-- `Grapheme_Extend = Yes`. -/
  graphemeExtend : CodePoint → Bool

/-! ## Table [format.escape.sequences] -/

/-- Table [format.escape.sequences]: mapping of characters to escape
sequences. -/
def escapeTable : List (CodePoint × Chars) :=
  [(0x09, lit "\\t"), (0x0a, lit "\\n"), (0x0d, lit "\\r"), (0x22, lit "\\\""), (0x5c, lit "\\\\")]

/-- The escape sequence shown for `c` in Table [format.escape.sequences]. -/
def escapeTableLookup (c : CodePoint) : Option Chars :=
  (escapeTable.filter fun p => p.1 = c).head?.map Prod.snd

theorem escapeTable_tab : escapeTableLookup 0x09 = some (lit "\\t") := by decide
theorem escapeTable_quotation : escapeTableLookup 0x22 = some (lit "\\\"") := by decide
theorem escapeTable_reverse_solidus : escapeTableLookup 0x5c = some (lit "\\\\") := by decide
theorem escapeTable_apostrophe : escapeTableLookup 0x27 = none := by decide

/-! ## `hex-digit-sequence`: shortest lower-case hexadecimal representation -/

/-- Numeric value of a hexadecimal digit sequence (most significant digit
first). -/
def digitsValue (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 16 + d) 0

theorem digitsValue_nil : digitsValue [] = 0 := by simp [digitsValue]

theorem digitsValue_singleton (d : Nat) : digitsValue [d] = d := by simp [digitsValue]

/-- Appending digits: fold the appended digits onto the value of the prefix. -/
theorem digitsValue_foldl (a b : List Nat) :
    digitsValue (a ++ b) = List.foldl (fun acc d => acc * 16 + d) (digitsValue a) b := by
  simp [digitsValue, List.foldl_append]

/-- Folding digits onto a value scales it by `16^length`. -/
theorem foldl_digits (b : List Nat) (v : Nat) :
    List.foldl (fun acc d => acc * 16 + d) v b = v * 16 ^ b.length + digitsValue b := by
  induction b generalizing v with
  | nil => simp [digitsValue]
  | cons d b ih =>
    rw [List.foldl_cons, ih, List.length_cons, Nat.pow_succ]
    have h2 : digitsValue (d :: b) = d * 16 ^ b.length + digitsValue b := by
      rw [digitsValue, List.foldl_cons, ih]
      simp only [Nat.zero_mul, Nat.zero_add]
    rw [h2, Nat.add_mul, Nat.mul_assoc v 16 (16 ^ b.length), Nat.mul_comm (16 ^ b.length) 16,
      Nat.add_assoc]

/-- The value of a concatenation of digit sequences. -/
theorem digitsValue_append (a b : List Nat) :
    digitsValue (a ++ b) = digitsValue a * 16 ^ b.length + digitsValue b := by
  rw [digitsValue_foldl, foldl_digits]

/-- The value of a digit sequence with leading digit `d`. -/
theorem digitsValue_cons (d : Nat) (ds : List Nat) :
    digitsValue (d :: ds) = d * 16 ^ ds.length + digitsValue ds := by
  rw [show d :: ds = [d] ++ ds from rfl, digitsValue_append, digitsValue_singleton]

/-- A sequence of digits below 16 represents a number below `16^length`. -/
theorem digitsValue_lt (ds : List Nat) (h : ∀ d ∈ ds, d < 16) :
    digitsValue ds < 16 ^ ds.length := by
  induction ds with
  | nil => simp [digitsValue]
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hrest : ∀ x, x ∈ ds → x < 16 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hlt := ih hrest
    rw [digitsValue_cons, List.length_cons, Nat.pow_succ]
    calc d * 16 ^ ds.length + digitsValue ds
        < d * 16 ^ ds.length + 16 ^ ds.length := Nat.add_lt_add_left hlt _
      _ = (d + 1) * 16 ^ ds.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 16 * 16 ^ ds.length := Nat.mul_le_mul_right (16 ^ ds.length) (by omega : d + 1 ≤ 16)
      _ = 16 ^ ds.length * 16 := Nat.mul_comm _ _

/-- Auxiliary for `hexDigitsOf`: `hexDigitsOfAux fuel n` recurses while
`fuel` lasts; `fuel = n` always suffices since `(n+1) / 16 ≤ n`. -/
def hexDigitsOfAux : Nat → Nat → List Nat
  | 0, _ => [0]
  | _ + 1, 0 => [0]
  | k + 1, n + 1 =>
    if n + 1 < 16 then [n + 1]
    else hexDigitsOfAux k ((n + 1) / 16) ++ [(n + 1) % 16]

/-- One more unit of fuel does not change the result when the fuel already
suffices. -/
theorem hexDigitsOfAux_step : ∀ k n, n ≤ k → hexDigitsOfAux k n = hexDigitsOfAux (k + 1) n := by
  intro k
  induction k with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => omega
  | succ k ih =>
    intro n h
    match n with
    | 0 => rfl
    | n + 1 =>
      rw [hexDigitsOfAux, hexDigitsOfAux]
      by_cases hlt : n + 1 < 16
      · simp only [hlt, ite_true]
      · simp only [hlt, ite_false]
        have h1 : (n + 1) / 16 ≤ k := by
          have := Nat.div_lt_self (Nat.succ_pos n) (by decide : 1 < 16)
          omega
        rw [ih _ h1]

/-- The result does not depend on the fuel as long as the fuel suffices. -/
theorem hexDigitsOfAux_fuel : ∀ k n, n ≤ k → hexDigitsOfAux k n = hexDigitsOfAux n n := by
  intro k
  induction k with
  | zero => intro n h; cases n with | zero => rfl | succ n => omega
  | succ k ih =>
    intro n h
    rcases Nat.lt_or_ge n (k + 1) with hlt | heq
    · rw [← hexDigitsOfAux_step k n (by omega), ih n (by omega)]
    · have : n = k + 1 := Nat.le_antisymm h heq
      subst this
      rfl

/-- The `hex-digit-sequence` of `n`: digits of the shortest hexadecimal
representation of `n`, most significant digit first. -/
def hexDigitsOf (n : Nat) : List Nat := hexDigitsOfAux n n

theorem hexDigitsOf_succ (n : Nat) : hexDigitsOf (n + 1) =
    if n + 1 < 16 then [n + 1] else hexDigitsOf ((n + 1) / 16) ++ [(n + 1) % 16] := by
  show hexDigitsOfAux (n + 1) (n + 1) = _
  rw [hexDigitsOfAux]
  by_cases hlt : n + 1 < 16
  · simp only [hlt, ite_true]
  · simp only [hlt, ite_false]
    congr 1
    show hexDigitsOfAux n ((n + 1) / 16) = hexDigitsOf ((n + 1) / 16)
    rw [hexDigitsOf]
    exact hexDigitsOfAux_fuel n _ (by
      have := Nat.div_lt_self (Nat.succ_pos n) (by decide : 1 < 16); omega)

/-- Every digit of `hexDigitsOf n` is below 16. -/
theorem hexDigitsOf_digits_lt : ∀ n d, d ∈ hexDigitsOf n → d < 16 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hd
    match n with
    | 0 => simp [hexDigitsOf, hexDigitsOfAux] at hd; omega
    | n + 1 =>
      rw [hexDigitsOf_succ] at hd
      by_cases h : n + 1 < 16
      · simp only [h, ite_true, List.mem_singleton] at hd; omega
      · simp only [h, ite_false, List.mem_append, List.mem_singleton] at hd
        rcases hd with h1 | h2
        · exact ih ((n + 1) / 16) (Nat.div_lt_self (Nat.succ_pos n) (by decide : 1 < 16)) d h1
        · rw [h2]; exact Nat.mod_lt (n + 1) (by decide : 0 < 16)

/-- The representation is never empty. -/
theorem hexDigitsOf_nonempty : ∀ n, hexDigitsOf n ≠ [] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [hexDigitsOf, hexDigitsOfAux]
    | n + 1 =>
      rw [hexDigitsOf_succ]
      by_cases h : n + 1 < 16
      · simp [h]
      · simp [h, ih ((n + 1) / 16) (Nat.div_lt_self (Nat.succ_pos n) (by decide : 1 < 16))]

/-- `hexDigitsOf n` is a representation of `n`. -/
theorem hexDigitsOf_value : ∀ n, digitsValue (hexDigitsOf n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [hexDigitsOf, hexDigitsOfAux, digitsValue]
    | n + 1 =>
      rw [hexDigitsOf_succ]
      by_cases h : n + 1 < 16
      · simp only [h, ite_true, digitsValue_singleton]
      · simp only [h, ite_false, digitsValue_append, digitsValue_singleton, List.length_singleton,
          Nat.pow_one]
        rw [ih ((n + 1) / 16) (Nat.div_lt_self (Nat.succ_pos n) (by decide : 1 < 16))]
        have hm := Nat.mod_lt (n + 1) (by decide : 0 < 16)
        have hdm := Nat.div_add_mod (n + 1) 16
        omega

/-- `n` is below `16 ^ (hexDigitsOf n).length`: the representation is
long enough. -/
theorem hexDigitsOf_lt : ∀ n, n < 16 ^ (hexDigitsOf n).length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp only [hexDigitsOf, hexDigitsOfAux, List.length_singleton, Nat.pow_one]; decide
    | n + 1 =>
      rw [hexDigitsOf_succ]
      by_cases h : n + 1 < 16
      · simp only [h, ite_true, List.length_singleton, Nat.pow_one] <;> omega
      · simp only [h, ite_false, List.length_append, List.length_singleton]
        rw [Nat.pow_succ]
        have hlt := ih ((n + 1) / 16) (Nat.div_lt_self (Nat.succ_pos n) (by decide : 1 < 16))
        have hm := Nat.mod_lt (n + 1) (by decide : 0 < 16)
        have hdm := Nat.div_add_mod (n + 1) 16
        have hL : 1 ≤ (hexDigitsOf ((n + 1) / 16)).length :=
          List.length_pos_iff.mpr (hexDigitsOf_nonempty ((n + 1) / 16))
        have hX : 16 ≤ 16 ^ (hexDigitsOf ((n + 1) / 16)).length :=
          (Nat.pow_le_pow_right (by omega : 0 < 16) hL : 16 ^ 1 ≤ _)
        generalize hexp : hexDigitsOf ((n + 1) / 16) = L at hlt hL hX ⊢
        calc n + 1 = 16 * ((n + 1) / 16) + (n + 1) % 16 := hdm.symm
          _ ≤ 16 * (16 ^ L.length - 1) + 15 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hlt))
              (Nat.le_sub_one_of_lt hm)
          _ = 16 * 16 ^ L.length - 1 := by rw [Nat.mul_sub, Nat.mul_one]; omega
          _ < 16 ^ L.length * 16 := by rw [Nat.mul_comm]; omega

/-- The representation is as short as any: if `0 < n < 16^k` then
`hexDigitsOf n` has at most `k` digits. -/
theorem hexDigitsOf_shortest : ∀ k n, 0 < n → n < 16 ^ k → (hexDigitsOf n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n hn h; omega
  | succ k ih =>
    intro n hn h
    match n with
    | 0 => omega
    | n + 1 =>
      rw [hexDigitsOf_succ]
      by_cases hlt : n + 1 < 16
      · simp only [hlt, ite_true, List.length_singleton] <;> omega
      · simp only [hlt, ite_false, List.length_append, List.length_singleton]
        rw [Nat.pow_succ] at h
        have hdm := Nat.div_add_mod (n + 1) 16
        have hlt' : (n + 1) / 16 < 16 ^ k := by omega
        have hpos : 0 < (n + 1) / 16 :=
          Nat.one_le_div_iff (by decide : 0 < 16) |>.mpr (by omega)
        have := ih ((n + 1) / 16) hpos hlt'
        omega

/-- The `hex-digit-sequence` is the shortest hexadecimal representation:
any nonempty digit sequence of digits below 16 that represents `n` is at
least as long. -/
theorem hexDigitsOf_minimal (ds : List Nat) (hds : ds ≠ []) (hlt : ∀ d ∈ ds, d < 16)
    (hv : digitsValue ds = n) : (hexDigitsOf n).length ≤ ds.length := by
  have h1 : n < 16 ^ ds.length := hv ▸ digitsValue_lt ds hlt
  cases n with
  | zero =>
    simp only [hexDigitsOf, hexDigitsOfAux, List.length_singleton]
    exact List.length_pos_iff.mpr hds
  | succ n => exact hexDigitsOf_shortest ds.length (n + 1) (Nat.succ_pos n) h1

/-- The lower-case hexadecimal digit for a value below 16. -/
def hexDigit : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e'
  | _ => 'f'

/-- The `hex-digit-sequence` as text: the shortest hexadecimal
representation of `n` using lower-case hexadecimal digits. -/
def toHex (n : Nat) : Chars := (hexDigitsOf n).map hexDigit

theorem toHex_zero : toHex 0 = lit "0" := by decide

/-- `toHex n` consists of lower-case hexadecimal digits. -/
theorem toHex_digits : ∀ d ∈ toHex n, d ∈ ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9',
    'a', 'b', 'c', 'd', 'e', 'f'] := by
  intro d hd
  simp only [toHex, List.mem_map] at hd
  obtain ⟨k, hk, hdk⟩ := hd
  have hlt := hexDigitsOf_digits_lt n k hk
  subst hdk
  simp only [hexDigit]
  split <;> simp_all <;> omega

/-- [format.string.escaped]/2: the sequence `\u{hex-digit-sequence}`. -/
def unicodeEscape (c : CodePoint) : Chars := lit "\\u{" ++ toHex c ++ lit "}"

/-- [format.string.escaped]/2: the sequence `\x{hex-digit-sequence}`. -/
def unitEscape (u : CodeUnit) : Chars := lit "\\x{" ++ toHex u ++ lit "}"

#guard unicodeEscape 0 = lit "\\u{0}"
#guard unicodeEscape 0x301 = lit "\\u{301}"
#guard unicodeEscape 0x200d = lit "\\u{200d}"
#guard unitEscape 0xc3 = lit "\\x{c3}"
#guard unitEscape 0x1b = lit "\\x{1b}"

/-! ## The escaped string representation of a character -/

/-- The quotation mark enclosing the representation: `"` for a string
([format.string.escaped]/2) or `'` for a character (/3). -/
def Quote.enclosing (isString : Bool) : CodePoint :=
  if isString then 0x22 else 0x27

/-- The quotation mark not enclosing the representation: for a character,
the `"` entry of Table [format.escape.sequences] does not apply, since
`"` is appended unchanged ([format.string.escaped]/3). -/
def Quote.other (isString : Bool) : CodePoint :=
  if isString then 0x27 else 0x22

/-- Whether `C` is one of the characters in Table [format.escape.sequences]
that is translated for the enclosing quote. -/
def escapeLookup (isString : Bool) (c : CodePoint) : Option Chars :=
  if c = Quote.other isString then none else escapeTableLookup c

/-- [format.string.escaped]/2, third bullet: whether a character `C` (not in
the table, not the space) is appended as the sequence `\u{...}`. -/
def needsUnicodeEscape (codec : Codec) (props : UnicodeProps) (prevPlain : Bool)
    (c : CodePoint) : Bool :=
  c ≠ 0x20 &&
    ((codec.isUTF && (props.separatorOrOther c || (props.graphemeExtend c && !prevPlain))) ||
      (!codec.isUTF && codec.nonPrintable c))

/-- [format.string.escaped]/2: the characters appended to `E` for a
character `C` encoded by `X`, and whether `C` was appended to `E` without
translation to an escape sequence. -/
def escapeChar (codec : Codec) (props : UnicodeProps) (isString : Bool)
    (prevPlain : Bool) (c : CodePoint) : Chars × Bool :=
  if c = Quote.enclosing isString then
    (lit "\\" ++ [Char.ofNat c], false)
  else
    match escapeLookup isString c with
    | some s => (s, false)
    | none =>
      if needsUnicodeEscape codec props prevPlain c then (unicodeEscape c, false)
      else ([Char.ofNat c], true)

/-- The enclosing quotation mark is always escaped. -/
theorem escapeChar_quote (codec : Codec) (props : UnicodeProps) (isString : Bool) (prevPlain : Bool) :
    escapeChar codec props isString prevPlain (Quote.enclosing isString) =
      (lit "\\" ++ [Char.ofNat (Quote.enclosing isString)], false) := by
  simp [escapeChar]

/-- A character in Table [format.escape.sequences] (other than the
non-enclosing quote) is appended as its escape sequence. -/
theorem escapeChar_table (codec : Codec) (props : UnicodeProps) (isString : Bool) (prevPlain : Bool)
    {c : CodePoint} {s : Chars} (h : escapeTableLookup c = some s)
    (hne : c ≠ Quote.other isString) (hq : c ≠ Quote.enclosing isString) :
    escapeChar codec props isString prevPlain c = (s, false) := by
  simp only [escapeChar, escapeLookup, hne, ite_false, h, hq, ite_false]

/-! ## The escaped string representation of a string -/

/-- Auxiliary for `escapeBody` with an explicit fuel: one unit of fuel per
remaining code unit. -/
def escapeBodyAux (codec : Codec) (props : UnicodeProps) (isString : Bool) :
    Nat → List CodeUnit → Bool → Chars
  | 0, _, _ => []
  | k + 1, s, prevPlain =>
    match s with
    | [] => []
    | _ :: _ =>
      match codec.decode s with
      | none => []
      | some x =>
        match x with
        | .char c _ =>
          let r := escapeChar codec props isString prevPlain c
          r.1 ++ escapeBodyAux codec props isString k (s.drop x.consumed) r.2
        | .shift _ =>
          match codec.shiftEffect s with
          | some (t, n) => t ++ escapeBodyAux codec props isString k (s.drop n) false
          | none => []
        | .illFormed us =>
          us.flatMap unitEscape ++ escapeBodyAux codec props isString k (s.drop us.length) false

/-- The defining equation of `escapeBodyAux` for positive fuel. -/
theorem escapeBodyAux_succ (codec : Codec) (props : UnicodeProps) (isString : Bool) (k : Nat)
    (s : List CodeUnit) (p : Bool) :
    escapeBodyAux codec props isString (k + 1) s p =
      match s with
      | [] => []
      | _ :: _ =>
        match codec.decode s with
        | none => []
        | some x =>
          match x with
          | .char c _ =>
            let r := escapeChar codec props isString p c
            r.1 ++ escapeBodyAux codec props isString k (s.drop x.consumed) r.2
          | .shift _ =>
            match codec.shiftEffect s with
            | some (t, n) => t ++ escapeBodyAux codec props isString k (s.drop n) false
            | none => []
          | .illFormed us =>
            us.flatMap unitEscape ++ escapeBodyAux codec props isString k (s.drop us.length) false := rfl

/-- Any two fuels that suffice give the same result. -/
theorem escapeBodyAux_fuel_irrel (codec : Codec) (props : UnicodeProps) (isString : Bool) :
    ∀ k k' s p, s.length ≤ k → k ≤ k' →
      escapeBodyAux codec props isString k' s p = escapeBodyAux codec props isString k s p := by
  intro k
  induction k with
  | zero =>
    intro k' s p h _
    simp at h
    subst s
    cases k' <;> rfl
  | succ k ih =>
    intro k' s p h hk
    cases s with
    | nil => cases k' <;> rfl
    | cons a t =>
      simp only [List.length_cons] at h
      cases k' with
      | zero => omega
      | succ j =>
        have hkj : k ≤ j := Nat.le_of_succ_le_succ hk
        rw [escapeBodyAux_succ, escapeBodyAux_succ]
        cases hd : codec.decode (a :: t) with
        | none => rfl
        | some x =>
          dsimp only
          have hprog := codec.decode_progress (a :: t) x hd
          have hlen := codec.decode_le (a :: t) x hd
          match x with
          | .char c n =>
            have hprog' : 0 < n := hprog
            have hlen' : n ≤ t.length + 1 := hlen
            show (escapeChar codec props isString p c).fst ++
                escapeBodyAux codec props isString j (List.drop n (a :: t))
                  (escapeChar codec props isString p c).snd =
              (escapeChar codec props isString p c).fst ++
                escapeBodyAux codec props isString k (List.drop n (a :: t))
                  (escapeChar codec props isString p c).snd
            have hle : (List.drop n (a :: t)).length ≤ k := by
              simp only [List.length_drop, List.length_cons]; omega
            rw [ih j (List.drop n (a :: t)) _ hle hkj]
          | .shift m =>
            cases hm : codec.shiftEffect (a :: t) with
            | none => rfl
            | some tm =>
              obtain ⟨t', m'⟩ := tm
              obtain ⟨h1, h2⟩ := codec.shiftEffect_range (a :: t) t' m' hm
              dsimp only
              show t' ++ escapeBodyAux codec props isString j (List.drop m' (a :: t)) false =
                t' ++ escapeBodyAux codec props isString k (List.drop m' (a :: t)) false
              have hle : (List.drop m' (a :: t)).length ≤ k := by
                simp only [List.length_drop, List.length_cons]; omega
              rw [ih j (List.drop m' (a :: t)) _ hle hkj]
          | .illFormed us =>
            have hprog' : 0 < us.length := hprog
            have hne : us ≠ [] := by
              intro h0; subst us; exact absurd hprog' (by decide)
            have hlen' : us.length ≤ t.length + 1 := hlen
            dsimp only
            show us.flatMap unitEscape ++
                escapeBodyAux codec props isString j (List.drop us.length (a :: t)) false =
              us.flatMap unitEscape ++
                escapeBodyAux codec props isString k (List.drop us.length (a :: t)) false
            have hle : (List.drop us.length (a :: t)).length ≤ k := by
              simp only [List.length_drop, List.length_cons]; omega
            rw [ih j (List.drop us.length (a :: t)) _ hle hkj]

/-- The result does not depend on the fuel as long as the fuel suffices. -/
theorem escapeBodyAux_fuel (codec : Codec) (props : UnicodeProps) (isString : Bool) :
    ∀ k s p, s.length ≤ k → escapeBodyAux codec props isString k s p =
      escapeBodyAux codec props isString s.length s p :=
  fun k s p h => escapeBodyAux_fuel_irrel codec props isString s.length k s p (Nat.le_refl _) h

/-- [format.string.escaped]/2: the body of `E` for the remaining code units
of `S`, with `prevPlain` recording whether the preceding character was
appended to `E` without translation. -/
def escapeBody (codec : Codec) (props : UnicodeProps) (isString : Bool)
    (s : List CodeUnit) (prevPlain : Bool) : Chars :=
  escapeBodyAux codec props isString s.length s prevPlain

/-- The defining equation of `escapeBody`. -/
theorem escapeBody_eq (codec : Codec) (props : UnicodeProps) (isString : Bool) :
    ∀ s prevPlain, escapeBody codec props isString s prevPlain =
      match s with
      | [] => []
      | _ :: _ =>
        match codec.decode s with
        | none => []
        | some x =>
          match x with
          | .char c _ =>
            let r := escapeChar codec props isString prevPlain c
            r.1 ++ escapeBody codec props isString (s.drop x.consumed) r.2
          | .shift _ =>
            match codec.shiftEffect s with
            | some (t, n) => t ++ escapeBody codec props isString (s.drop n) false
            | none => []
          | .illFormed us =>
            us.flatMap unitEscape ++ escapeBody codec props isString (s.drop us.length) false := by
  intro s prevPlain
  cases s with
  | nil => rfl
  | cons a t =>
    show escapeBodyAux codec props isString (t.length + 1) (a :: t) prevPlain = _
    rw [escapeBodyAux_succ]
    cases hd : codec.decode (a :: t) with
    | none => rfl
    | some x =>
      dsimp only
      have hprog := codec.decode_progress (a :: t) x hd
      have hlen := codec.decode_le (a :: t) x hd
      match x with
      | .char c n =>
        have hprog' : 0 < n := hprog
        have hlen' : n ≤ (a :: t).length := hlen
        dsimp only
        show (escapeChar codec props isString prevPlain c).fst ++
            escapeBodyAux codec props isString t.length (List.drop n (a :: t))
              (escapeChar codec props isString prevPlain c).snd = _
        have hle : (List.drop n (a :: t)).length ≤ t.length := by
          simp only [List.length_drop, List.length_cons]; omega
        unfold escapeBody
        rw [escapeBodyAux_fuel codec props isString t.length (List.drop n (a :: t))
          (escapeChar codec props isString prevPlain c).2 hle]
        try rfl
      | .shift m =>
        cases hm : codec.shiftEffect (a :: t) with
        | none => rfl
        | some tm =>
          obtain ⟨t', m'⟩ := tm
          obtain ⟨h1, h2⟩ := codec.shiftEffect_range (a :: t) t' m' hm
          dsimp only
          show t' ++ escapeBodyAux codec props isString t.length (List.drop m' (a :: t)) false = _
          have hle : (List.drop m' (a :: t)).length ≤ t.length := by
            simp only [List.length_drop, List.length_cons]; omega
          unfold escapeBody
          rw [escapeBodyAux_fuel codec props isString t.length (List.drop m' (a :: t)) false hle]
          try rfl
      | .illFormed us =>
        have hprog' : 0 < us.length := hprog
        have hne : us ≠ [] := by
          intro h0; subst us; exact absurd hprog' (by decide)
        have hlen' : us.length ≤ t.length + 1 := hlen
        dsimp only
        show us.flatMap unitEscape ++
            escapeBodyAux codec props isString t.length (List.drop us.length (a :: t)) false = _
        have hle : (List.drop us.length (a :: t)).length ≤ t.length := by
          simp only [List.length_drop, List.length_cons]; omega
        unfold escapeBody
        rw [escapeBodyAux_fuel codec props isString t.length (List.drop us.length (a :: t)) false hle]
        try rfl

/-- [format.string.escaped]/2: the escaped string representation `E` of a
string `S`: `"` , the encoded characters, `"`. -/
def escapedString (codec : Codec) (props : UnicodeProps) (S : List CodeUnit) : Chars :=
  [Char.ofNat 0x22] ++ escapeBody codec props true S false ++ [Char.ofNat 0x22]

/-- [format.string.escaped]/3: the escaped string representation of a
character `C`: that of the string of `C`, but starting and ending with
`'`; `'` becomes `\'` and `"` is appended unchanged. -/
def escapedChar (codec : Codec) (props : UnicodeProps) (c : CodePoint) : Chars :=
  [Char.ofNat 0x27] ++ (escapeChar codec props false false c).1 ++ [Char.ofNat 0x27]

/-- [format.string.escaped]/3: `'` is appended as `\'`. -/
theorem escapedChar_apostrophe (codec : Codec) (props : UnicodeProps) :
    escapedChar codec props 0x27 = lit "'\\''" := by
  simp [escapedChar, escapeChar, Quote.enclosing]
  decide

/-- [format.string.escaped]/3: `"` is appended unchanged (when it is neither
`Other` nor `Grapheme_Extend` in the Unicode tables). -/
theorem escapedChar_quotation (codec : Codec) (props : UnicodeProps)
    (hsep : ¬ props.separatorOrOther 0x22) (hext : ¬ props.graphemeExtend 0x22)
    (hnp : ¬ codec.nonPrintable 0x22) : escapedChar codec props 0x22 = lit "'\"'" := by
  simp [escapedChar, escapeChar, Quote.enclosing, Quote.other, escapeLookup, needsUnicodeEscape,
    hsep, hext, hnp]
  decide

/-! ## UTF-8 -/

/-- Consumes `k` continuation bytes accumulating the code point. -/
def utf8Conts : Nat → Nat → List CodeUnit → Option Nat
  | 0, v, _ => some v
  | k + 1, v, c :: cs =>
    if 0x80 ≤ c && c < 0xC0 then utf8Conts k (v * 64 + (c - 0x80)) cs else none
  | _ + 1, _, [] => none

/-- `utf8Conts k v s = some w` implies `k ≤ s.length`. -/
theorem utf8Conts_le (k v : Nat) (s : List CodeUnit) {w}
    (h : utf8Conts k v s = some w) : k ≤ s.length := by
  induction k generalizing v s with
  | zero => omega
  | succ k ih =>
    cases s with
    | nil => rw [utf8Conts] at h; simp at h
    | cons c cs =>
      rw [utf8Conts] at h
      by_cases hcond : (0x80 ≤ c && c < 0xC0) = true
      · simp only [hcond, ite_true] at h
        exact Nat.succ_le_succ (ih _ cs h)
      · simp [hcond] at h

/-- The decoded sequence for a multi-byte lead byte: the character when the
continuation bytes are present and the sequence is not overlong or a
surrogate, otherwise an ill-formed code unit. -/
def utf8Result (b : Nat) (k : Nat) (low high : Nat) (v : Option Nat) : Decoded :=
  match v with
  | none => .illFormed [b]
  | some v => if low ≤ v ∧ v ≤ high then .char v (k + 1) else .illFormed [b]

/-- Decoding of a non-empty UTF-8 sequence ([lex.string.literal], Unicode
3.9): a lead byte followed by its continuation bytes encodes a character,
unless the sequence is overlong or encodes a surrogate; any other leading
unit is an ill-formed code unit. -/
def utf8Decode1 (b : Nat) (rest : List CodeUnit) : Decoded :=
  if b < 0x80 then .char b 1
  else if b < 0xC2 || b ≥ 0xF5 then .illFormed [b]
  else if b < 0xE0 then utf8Result b 1 (0x80) (0x7FF) (utf8Conts 1 (b - 0xC0) rest)
  else if b < 0xF0 then utf8Result b 2 (0x800) (0xFFFF) (utf8Conts 2 (b - 0xE0) rest)
  else utf8Result b 3 (0x10000) (0x10FFFF) (utf8Conts 3 (b - 0xF0) rest)

/-- Well-formed UTF-8 decoding. -/
def utf8Decode : List CodeUnit → Option Decoded
  | [] => none
  | b :: rest => some (utf8Decode1 b rest)

/-- `utf8Result` consumes between one and all of the remaining code units. -/
theorem utf8Result_range_none (b k low high : Nat) (rest : List CodeUnit) :
    0 < (utf8Result b k low high none).consumed ∧
      (utf8Result b k low high none).consumed ≤ (b :: rest).length := by
  simp only [utf8Result, Decoded.consumed, List.length_singleton]
  exact ⟨by decide, by simp⟩

/-- `utf8Result` consumes between one and all of the remaining code units. -/
theorem utf8Result_range_some (b k init low high : Nat) (rest : List CodeUnit) (w : Nat)
    (hv : utf8Conts k init rest = some w) :
    0 < (utf8Result b k low high (some w)).consumed ∧
      (utf8Result b k low high (some w)).consumed ≤ (b :: rest).length := by
  simp only [utf8Result]
  by_cases h : low ≤ w ∧ w ≤ high
  · rw [ite_eq_left h]
    have hle := utf8Conts_le k init rest hv
    simp only [Decoded.consumed, List.length_cons]
    omega
  · rw [ite_eq_right h]
    simp only [Decoded.consumed, List.length_singleton]
    exact ⟨by decide, by simp⟩

/-- A decoded UTF-8 sequence consumes between one and all of the remaining
code units. -/
theorem utf8Decode1_range (b : Nat) (rest : List CodeUnit) :
    0 < (utf8Decode1 b rest).consumed ∧ (utf8Decode1 b rest).consumed ≤ (b :: rest).length := by
  unfold utf8Decode1
  split
  · show 0 < 1 ∧ 1 ≤ rest.length + 1
    exact ⟨by decide, by simp⟩
  · split
    · show 0 < 1 ∧ 1 ≤ rest.length + 1
      exact ⟨by decide, by simp⟩
    · split
      · cases hv : utf8Conts 1 (b - 0xC0) rest with
        | none => exact utf8Result_range_none b 1 0x80 0x7FF rest
        | some w => exact utf8Result_range_some b 1 (b - 0xC0) 0x80 0x7FF rest w hv
      · split
        · cases hv : utf8Conts 2 (b - 0xE0) rest with
          | none => exact utf8Result_range_none b 2 0x800 0xFFFF rest
          | some w => exact utf8Result_range_some b 2 (b - 0xE0) 0x800 0xFFFF rest w hv
        · cases hv : utf8Conts 3 (b - 0xF0) rest with
          | none => exact utf8Result_range_none b 3 0x10000 0x10FFFF rest
          | some w => exact utf8Result_range_some b 3 (b - 0xF0) 0x10000 0x10FFFF rest w hv

/-- Common shape of the `decode_progress` and `decode_le` proofs: a decoded
sequence consumes between 1 and the remaining code units. -/
theorem utf8Decode_range (s : List CodeUnit) (x : Decoded) (h : utf8Decode s = some x) :
    0 < x.consumed ∧ x.consumed ≤ s.length := by
  match s with
  | [] => rw [utf8Decode] at h; exact absurd h (by simp)
  | b :: rest =>
    rw [utf8Decode, Option.some.injEq] at h
    subst h
    exact utf8Decode1_range b rest

/-- UTF-8 as a `Codec`: the shift-sequence case never arises. -/
def utf8 : Codec where
  decode := utf8Decode
  decode_nil := by decide
  decode_progress := fun s x h => (utf8Decode_range s x h).1
  decode_le := fun s x h => (utf8Decode_range s x h).2
  isUTF := true
  nonPrintable := fun _ => false
  shiftEffect := fun _ => none
  shiftEffect_range := by intro s t n h; exact absurd h (by simp)

/-- The code units of a `String` in UTF-8. -/
def utf8Units (s : String) : List CodeUnit := s.toUTF8.toList.map (·.toNat)

/-- Unicode properties sufficient for the examples: the control
characters, `U+200D` and the skin-tone modifiers as `Other`, the combining
marks as `Grapheme_Extend`. -/
def exampleProps : UnicodeProps where
  separatorOrOther := fun c => c < 0x20 || c == 0x200d
  graphemeExtend := fun c => (0x300 ≤ c && c ≤ 0x36f) || c == 0x200d || (0x1f3fb ≤ c && c ≤ 0x1f3ff)

/-! ## Examples of [format.string.escaped]/3 -/

/- `s1 = format("[{:?}]", "h\tllo")` has value `["h\tllo"]`. -/
#guard escapedString utf8 exampleProps (utf8Units "h\tllo") = lit "\"h\\tllo\""

/- `s2 = format("[{:?}]", "Спасибо, Виктор ♥!")`: every character is
appended unchanged. -/
#guard escapedString utf8 exampleProps (utf8Units "Спасибо, Виктор ♥!") =
  lit "\"" ++ lit "Спасибо, Виктор ♥!" ++ lit "\""

/- `s3 = format("[{:?}, {:?}]", '\'', '"')` has value `['\'', '"']`. -/
#guard escapedChar utf8 exampleProps 0x27 ++ lit ", " ++ escapedChar utf8 exampleProps 0x22 =
  lit "'\\'', '\"'"

/- `s4 = format("[{:?}]", string("\0 \n \t \x02 \x1b", 9))` has value
`["\u{0} \n \t \u{2} \u{1b}"]`. -/
#guard escapedString utf8 exampleProps [0, 0x20, 0x0a, 0x20, 0x09, 0x20, 2, 0x20, 0x1b] =
  lit "\"\\u{0} \\n \\t \\u{2} \\u{1b}\""

/- `s5 = format("[{:?}]", "\xc3\x28")`: invalid UTF-8, value `["\x{c3}("]`. -/
#guard escapedString utf8 exampleProps [0xc3, 0x28] = lit "\"\\x{c3}(\""

/- `s6 = format("[{:?}]", "🤷🏻‍♂")` has value `["🤷🏻\u{200d}♂"]`: `U+200D`
has `General_Category = Cf` (Other), the skin-tone modifier follows a
character appended without translation. -/
#guard escapedString utf8 exampleProps (utf8Units "🤷🏻‍♂") = lit "\"🤷🏻\\u{200d}♂\""

/- `s7 = format("[{:?}]", "\u0301")` has value `["\u{301}"]`. -/
#guard escapedString utf8 exampleProps (utf8Units "\u0301") = lit "\"\\u{301}\""

/- `s8 = format("[{:?}]", "\\\u0301")` has value `["\\\u{301}"]`: the
combining mark follows a character appended without translation. -/
#guard escapedString utf8 exampleProps (utf8Units "\\\u0301") = lit "\"\\\\\\u{301}\""

/- `s9 = format("[{:?}]", "e\u0301\u0323")` has value `["ẹ́"]`. -/
#guard escapedString utf8 exampleProps (utf8Units "e\u0301\u0323") = lit "\"e\u0301\u0323\""

/- The Unicode property tables classify the code points as the examples
assume. -/
#guard exampleProps.separatorOrOther 0x200d = true
#guard exampleProps.graphemeExtend 0x301 = true
#guard exampleProps.graphemeExtend 0x323 = true
#guard exampleProps.graphemeExtend 0x1f3fb = true
#guard !exampleProps.separatorOrOther 0x65

end CppStd.Text.Part04
