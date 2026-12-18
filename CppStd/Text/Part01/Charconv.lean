import CppStd.Core

/-!
# [charconv] Primitive numeric conversions: synopsis and integer conversions

Draft: `source/text.tex`, subclauses [charconv], [charconv.syn], [charconv.to.chars]
and [charconv.from.chars] (integer overloads). The floating-point overloads are in
`CppStd.Text.Part01.CharconvFloat`.

Pointers are modelled by offsets: a call with a range `[first, last)` becomes a
capacity `last - first` (output) or a list of `char` values (input), and a returned
pointer becomes its offset from `first`. An outcome carries `written = none` when
the draft leaves the contents of the range unspecified.
-/

namespace CppStd.Text.Part01

/-! ## [charconv.syn]/1: type placeholders -/

/-- [charconv.syn]/1: the overloads provided in lieu of the placeholder
`integer-type` are for `char` and all signed and unsigned integer types. -/
def isIntegerTypePlaceholder (f : Fundamental) : Bool :=
  f == .char || f.isSignedInteger || f.isUnsignedInteger

/-- [charconv.syn]/1: the overloads provided in lieu of the placeholder
`floating-point-type` are for all cv-unqualified floating-point types. -/
def isFloatingPointPlaceholder (q : QualType) : Bool :=
  q.cv = CV.none && q.ty.isFloatingPoint

@[simp] theorem isIntegerTypePlaceholder_bool : ¬ isIntegerTypePlaceholder .bool := by decide

@[simp] theorem isIntegerTypePlaceholder_char : isIntegerTypePlaceholder .char := by decide

/-- Extended integer types are covered by the placeholder as well. -/
@[simp] theorem isIntegerTypePlaceholder_extSigned (i : Nat) :
    isIntegerTypePlaceholder (.extSigned i) := rfl

@[simp] theorem isIntegerTypePlaceholder_extUnsigned (i : Nat) :
    isIntegerTypePlaceholder (.extUnsigned i) := rfl

/-- A cv-qualified floating-point type is not covered: the placeholder stands
for cv-unqualified floating-point types only. -/
theorem isFloatingPointPlaceholder_cv {f : Fundamental} {c : CV} (h : c ≠ CV.none) :
    ¬ isFloatingPointPlaceholder (QualType.mk c (CppType.fundamental f)) := by
  simp [isFloatingPointPlaceholder, QualType.ty, QualType.cv, h]

/-- Unqualified floating-point types are covered. -/
@[simp] theorem isFloatingPointPlaceholder_float {f : Fundamental} (h : f.isFloatingPoint = true) :
    isFloatingPointPlaceholder (.mk CV.none (CppType.fundamental f)) := by
  simp [isFloatingPointPlaceholder, QualType.ty, QualType.cv, CppType.isFloatingPoint, h]

/-- Non-floating-point types are not covered. -/
@[simp] theorem isFloatingPointPlaceholder_int : ¬ isFloatingPointPlaceholder (CppType.fundamental .int) := by
  decide

/-- The overload `to_chars(char*, char*, bool, int base = 10) = delete`
([charconv.syn]): using it is ill-formed. -/
def toCharsBoolOverload : CppStd.Conformance := .illFormed

/-- `bool` is not an `integer-type` placeholder, so the deleted overload is the
only candidate for a `bool` argument. -/
theorem bool_not_integer_type_placeholder : isIntegerTypePlaceholder .bool = false := by decide

/-! ## [charconv.syn]/2: `chars_format` -/

/-- [charconv.syn]/2: `chars_format` is a bitmask type ([bitmask.types]) with
elements `scientific`, `fixed` and `hex`; any subset of the elements may be set. -/
structure CharsFormat where
  /-- Element `chars_format::scientific` is set. -/
  sci : Bool := false
  /-- Element `chars_format::fixed` is set. -/
  fix : Bool := false
  /-- Element `chars_format::hex` is set. -/
  hexBit : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace CharsFormat

/-- Bitwise OR (`operator|`). -/
def bor (a b : CharsFormat) : CharsFormat := ⟨a.sci || b.sci, a.fix || b.fix, a.hexBit || b.hexBit⟩

/-- Bitwise AND (`operator&`). -/
def band (a b : CharsFormat) : CharsFormat := ⟨a.sci && b.sci, a.fix && b.fix, a.hexBit && b.hexBit⟩

/-- Bitwise XOR (`operator^`). -/
def bxor (a b : CharsFormat) : CharsFormat :=
  ⟨a.sci ^^ b.sci, a.fix ^^ b.fix, a.hexBit ^^ b.hexBit⟩

/-- Bitwise complement (`operator~`). -/
def complement (a : CharsFormat) : CharsFormat := ⟨!a.sci, !a.fix, !a.hexBit⟩

/-- A mask value is zero when no element is set. -/
def nonzero (a : CharsFormat) : Bool := a.sci || a.fix || a.hexBit

/-- `chars_format::scientific`. -/
def scientific : CharsFormat := ⟨true, false, false⟩

/-- `chars_format::fixed`. -/
def fixed : CharsFormat := ⟨false, true, false⟩

/-- `chars_format::hex`. -/
def hex : CharsFormat := ⟨false, false, true⟩

/-- `chars_format::general = fixed | scientific`. -/
def general : CharsFormat := CharsFormat.fixed.bor CharsFormat.scientific

/-- `fmt` has element `x` set: `(fmt & x) != 0`. -/
def has (fmt x : CharsFormat) : Bool := (fmt.band x).nonzero

/-- [charconv.to.chars]/7, [charconv.to.chars]/10, [charconv.from.chars]/5:
`fmt` has the value of one of the enumerators of `chars_format`. -/
def isEnumerator (fmt : CharsFormat) : Bool :=
  fmt = scientific || fmt = fixed || fmt = hex || fmt = general

theorem general_eq : general = ⟨true, true, false⟩ := rfl

theorem has_scientific (fmt : CharsFormat) : fmt.has scientific = fmt.sci := by
  simp [has, band, nonzero, scientific]

theorem has_fixed (fmt : CharsFormat) : fmt.has fixed = fmt.fix := by
  simp [has, band, nonzero, fixed]

theorem has_hex (fmt : CharsFormat) : fmt.has CharsFormat.hex = fmt.hexBit := by
  simp [has, band, nonzero, CharsFormat.hex]

/-- The four enumerators are pairwise distinct values. -/
theorem enumerators_distinct :
    CharsFormat.scientific ≠ CharsFormat.fixed ∧ CharsFormat.scientific ≠ CharsFormat.hex ∧
    CharsFormat.scientific ≠ general ∧ CharsFormat.fixed ≠ CharsFormat.hex ∧
    CharsFormat.fixed ≠ general ∧ CharsFormat.hex ≠ general := by decide

/-- `general` has exactly `scientific` and `fixed` set: for it, "scientific
set but not fixed" and "fixed set but not scientific" ([charconv.from.chars]/5)
both fail. -/
theorem general_has : general.sci = true ∧ general.fix = true ∧ general.hexBit = false := ⟨rfl, rfl, rfl⟩

theorem general_band_scientific : general.band CharsFormat.scientific = CharsFormat.scientific := by
  decide

theorem general_band_fixed : general.band CharsFormat.fixed = CharsFormat.fixed := by decide

theorem general_band_hex : general.band CharsFormat.hex = ⟨false, false, false⟩ := by decide

/-- `general` is an enumerator; so are the three elements. -/
theorem isEnumerator_general : isEnumerator general := by decide
theorem isEnumerator_scientific : isEnumerator CharsFormat.scientific := by decide
theorem isEnumerator_fixed : isEnumerator CharsFormat.fixed := by decide
theorem isEnumerator_hex : isEnumerator CharsFormat.hex := by decide

/-- A value with two or more elements set is not one of the enumerators. -/
theorem isEnumerator_two_elements : ¬ isEnumerator (CharsFormat.scientific.bor CharsFormat.hex) := by
  decide

/-- The bitmask operations satisfy the laws [bitmask.types] requires of bitwise
operators (idempotence, commutativity, distributivity, De Morgan). -/
theorem bor_self (a : CharsFormat) : a.bor a = a := by
  simp [bor]
theorem band_self (a : CharsFormat) : a.band a = a := by
  simp [band]
theorem bor_comm (a b : CharsFormat) : a.bor b = b.bor a := by
  simp [bor, Bool.or_comm]
theorem band_comm (a b : CharsFormat) : a.band b = b.band a := by
  simp [band, Bool.and_comm]
theorem band_bor_distrib (a b c : CharsFormat) :
    a.band (b.bor c) = (a.band b).bor (a.band c) := by
  simp [band, bor, Bool.and_or_distrib_left]

theorem complement_band (a b : CharsFormat) :
    (a.band b).complement = a.complement.bor b.complement := by
  simp [band, bor, complement]

/-- A mask is zero iff its complement is zero and vice versa, and AND with the
zero mask is zero (`0` is the identity of `|` and annihilator of `&`). -/
theorem band_zero (a : CharsFormat) : a.band ⟨false, false, false⟩ = ⟨false, false, false⟩ := by
  simp [band]

theorem bor_zero (a : CharsFormat) : a.bor ⟨false, false, false⟩ = a := by
  simp [bor]

end CharsFormat

/-! ## Error conditions and result types -/

/-- The values of `std::errc` ([system.error.errc], owned by `<system_error>`)
that [charconv] refers to: the value-initialized value `errc{}` and the three
enumerators named in [charconv.to.chars]/1 and [charconv.from.chars]/1. -/
inductive Errc where
  /-- The value of a value-initialized `errc`. -/
  | ok
  /-- `errc::value_too_large`. -/
  | valueTooLarge
  /-- `errc::invalid_argument`. -/
  | invalidArgument
  /-- `errc::result_out_of_range`. -/
  | resultOutOfRange
  deriving Repr, DecidableEq, Inhabited

/-- [charconv.syn]/3: the result of an output conversion. `ptr` is the offset
of the member `ptr` from `first`. -/
structure ToCharsResult where
  /-- Offset of the member `ptr` from `first`. -/
  ptr : Nat
  /-- The member `ec`. -/
  ec : Errc
  deriving Repr, DecidableEq, Inhabited

/-- `constexpr explicit operator bool() const noexcept`: `ec == errc{}`. -/
def ToCharsResult.toBool (r : ToCharsResult) : Bool := r.ec == .ok

/-- The defaulted `operator==` compares the members ([class.compare.default]). -/
theorem ToCharsResult.eq_iff (a b : ToCharsResult) : a = b ↔ a.ptr = b.ptr ∧ a.ec = b.ec := by
  cases a <;> cases b <;> simp

/-- [charconv.to.chars]/1: the complete outcome of a `to_chars` call: the
result object and the contents of the range `[first, last)` afterwards.
`written = none` states that the contents are unspecified. -/
structure ToCharsOutcome where
  /-- The returned `to_chars_result`. -/
  result : ToCharsResult
  /-- The characters in `[first, ptr)` on success; `none` when the contents of
  the range are unspecified. -/
  written : Option (List Char)
  deriving Repr

/-- [charconv.syn]/3, [charconv.from.chars]/1: the result of an input
conversion. `value = none` means the reference argument was not modified. -/
structure FromCharsResult (α : Type) where
  /-- Offset of the member `ptr` from `first`. -/
  ptr : Nat
  /-- The member `ec`. -/
  ec : Errc
  /-- `some v` if `value` was assigned `v`; `none` if `value` is unmodified. -/
  value : Option α
  deriving Repr

instance (α : Type) [Inhabited α] : Inhabited (FromCharsResult α) := ⟨⟨0, default, none⟩⟩

instance (α : Type) [DecidableEq α] : DecidableEq (FromCharsResult α) :=
  fun a b => if h : a.ptr = b.ptr then
    (if h2 : a.ec = b.ec then
      (if h3 : a.value = b.value then isTrue (by
        cases a <;> cases b <;>
          simp only [FromCharsResult.mk.injEq] at h h2 h3 <;>
          rw [h, h2, h3] <;> rfl)
      else isFalse (fun e => h3 (e ▸ rfl)))
    else isFalse (fun e => h2 (e ▸ rfl)))
  else isFalse (fun e => h (e ▸ rfl))

/-- `constexpr explicit operator bool() const noexcept`. -/
def FromCharsResult.toBool {α : Type} (r : FromCharsResult α) : Bool := r.ec == .ok

/-- The defaulted `operator==` compares the members. -/
theorem FromCharsResult.eq_iff {α : Type} (a b : FromCharsResult α) :
    a = b ↔ a.ptr = b.ptr ∧ a.ec = b.ec ∧ a.value = b.value := by
  cases a <;> cases b <;> simp

/-- [charconv.to.chars]/1: what every function named `to_chars` guarantees, for
the character string `s` that is the representation of `value` and a range of
`cap = last - first` elements. -/
def ToCharsAgreement (o : ToCharsOutcome) (cap : Nat) (s : List Char) : Prop :=
  (o.result.ec = .ok ↔ s.length ≤ cap) ∧
  (o.result.ec = .ok → o.result.ptr = s.length ∧ o.written = some s) ∧
  (o.result.ec ≠ .ok → o.result.ec = .valueTooLarge ∧ o.result.ptr = s.length ∧ o.written = none)

/-- [charconv.from.chars]/1: what every function named `from_chars` guarantees
for a match of `n` characters representing the value `v` in the type of `value`
(`none` if no characters match the pattern): the pattern-match rule, the value
of `ptr`, the out-of-range rule and the success rule. `represents` decides
whether `v` is in the range representable by the type of `value`. -/
def FromCharsAgreement {α : Type} (r : FromCharsResult α)
    (match? : Option (Nat × α)) (represents : α → Bool) : Prop :=
  (match? = none → r.ptr = 0 ∧ r.ec = .invalidArgument ∧ r.value = none) ∧
  (∀ n v, match? = some (n, v) → r.ptr = n ∧
    ((represents v = false ∧ r.ec = .resultOutOfRange ∧ r.value = none) ∨
      (represents v = true ∧ r.ec = .ok ∧ r.value = some v)))

/-! ## [charconv.to.chars]/5–7: integer output -/

/-- Digit symbol for the value `d`: `0`..`9`, then lowercase `a`..`z`. -/
def digitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))

/-- Value of a digit character: decimal digits, then lowercase and uppercase
letters (`strtol` accepts either case). -/
def digitOf (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat + 10)
  else none

theorem digitOf_digitChar : ∀ d : Nat, d < 36 → digitOf (digitChar d) = some d := by decide

theorem digitChar_eq_zero_iff {d : Nat} (h : d < 36) : digitChar d = '0' ↔ d = 0 := by
  have : ∀ d : Nat, d < 36 → (digitChar d = '0' ↔ d = 0) := by decide
  exact this d h

/-- Digits in the range 10..35 are lowercase characters `a`..`z`
([charconv.to.chars]/6). -/
theorem digitChar_lower {d : Nat} (h1 : 10 ≤ d) (h2 : d < 36) :
    'a' ≤ digitChar d ∧ digitChar d ≤ 'z' := by
  have : ∀ k : Nat, k < 26 → ('a' ≤ digitChar (k + 10) ∧ digitChar (k + 10) ≤ 'z') := by decide
  rw [← Nat.sub_add_cancel h1]
  exact this _ (by omega)

/-- Digits below 10 are characters `0`..`9`. -/
theorem digitChar_decimal {d : Nat} (h : d < 10) : '0' ≤ digitChar d ∧ digitChar d ≤ '9' := by
  have : ∀ d : Nat, d < 10 → ('0' ≤ digitChar d ∧ digitChar d ≤ '9') := by decide
  exact this d h

theorem digitOf_lt_36 {c : Char} {d : Nat} (h : digitOf c = some d) : d < 36 := by
  unfold digitOf at h
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hz : 'z'.toNat = 122 := rfl
  have hZ : 'Z'.toNat = 90 := rfl
  by_cases h1 : '0' ≤ c ∧ c ≤ '9'
  · rw [ite_eq_left h1] at h
    injection h with h'
    subst h'
    have hc : c.toNat ≤ '9'.toNat := h1.2
    omega
  · rw [ite_eq_right h1] at h
    by_cases h2 : 'a' ≤ c ∧ c ≤ 'z'
    · rw [ite_eq_left h2] at h
      injection h with h'
      subst h'
      have hc : c.toNat ≤ 'z'.toNat := h2.2
      omega
    · rw [ite_eq_right h2] at h
      by_cases h3 : 'A' ≤ c ∧ c ≤ 'Z'
      · rw [ite_eq_left h3] at h
        injection h with h'
        subst h'
        have hc : c.toNat ≤ 'Z'.toNat := h3.2
        omega
      · rw [ite_eq_right h3] at h
        exact absurd h (by simp)

/-- Reading a digit sequence, most significant first, starting from the
accumulator `a`. -/
def readFrom (base : Nat) (a : Nat) : List Char → Option Nat
  | [] => some a
  | c :: cs =>
    match digitOf c with
    | some d => if d < base then readFrom base (a * base + d) cs else none
    | none => none

theorem readFrom_append (base : Nat) (a : Nat) (l1 l2 : List Char) :
    readFrom base a (l1 ++ l2) = (readFrom base a l1).bind (readFrom base · l2) := by
  induction l1 generalizing a with
  | nil => rfl
  | cons c l1 ih =>
    simp only [List.cons_append, readFrom]
    cases h : digitOf c with
    | none => simp
    | some d =>
      by_cases hb : d < base
      · simp [hb, ih]
      · simp [hb]

/-- The digits of `v` in `base`, most significant first, with `fuel ≥ v` an
upper bound on the recursion depth. -/
def toDigitsAux (base : Nat) : Nat → Nat → List Char
  | 0, v => [digitChar v]
  | fuel + 1, v =>
    if v < base then [digitChar v]
    else toDigitsAux base fuel (v / base) ++ [digitChar (v % base)]

/-- The character string for the magnitude `v` in `base`, with no redundant
leading zeroes ([charconv.to.chars]/6). -/
def toDigits (base v : Nat) : List Char := toDigitsAux base v v

theorem toDigitsAux_pos (base fuel v : Nat) (h : v < base) : toDigitsAux base fuel v = [digitChar v] := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [toDigitsAux, h]

theorem readFrom_toDigitsAux (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) :
    ∀ (fuel v : Nat), v ≤ fuel → readFrom base 0 (toDigitsAux base fuel v) = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    have hlt : v < base := by omega
    rw [toDigitsAux_pos base 0 v hlt, readFrom, digitOf_digitChar v (by omega)]
    simp only [hlt, ite_true, readFrom, Nat.zero_mul, Nat.zero_add]
  | succ fuel ih =>
    intro v hv
    rw [toDigitsAux]
    by_cases h : v < base
    · rw [ite_eq_left h, readFrom, digitOf_digitChar v (Nat.lt_of_lt_of_le h hbase)]
      simp only [h, ite_true, readFrom, Nat.zero_mul, Nat.zero_add]
    · rw [ite_eq_right h, readFrom_append]
      have hpos : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e] at h; omega)
      have hlt : v / base < v := Nat.div_lt_self hpos (by omega)
      rw [ih (v / base) (by omega), Option.bind_some]
      have hm : v % base < base := Nat.mod_lt v (by omega)
      rw [readFrom, digitOf_digitChar (v % base) (Nat.lt_of_lt_of_le hm hbase)]
      simp only [hm, ite_true, Nat.mul_comm, Nat.div_add_mod v base, readFrom, Nat.zero_mul, Nat.zero_add]

theorem readFrom_toDigits (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) (v : Nat) :
    readFrom base 0 (toDigits base v) = some v :=
  readFrom_toDigitsAux base hb hbase v v (Nat.le_refl v)

/-- Every character of the output is a digit with value below `base`. -/
theorem mem_toDigitsAux (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) :
    ∀ (fuel v : Nat), v ≤ fuel → ∀ c ∈ toDigitsAux base fuel v,
      ∃ d, digitOf c = some d ∧ d < base := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv c hc
    rw [toDigitsAux_pos base 0 v (by omega)] at hc
    rcases List.mem_singleton.1 hc with rfl
    exact ⟨v, digitOf_digitChar v (by omega), by omega⟩
  | succ fuel ih =>
    intro v hv c hc
    rw [toDigitsAux] at hc
    by_cases h : v < base
    · rw [ite_eq_left h] at hc
      rcases List.mem_singleton.1 hc with rfl
      exact ⟨v, digitOf_digitChar v (Nat.lt_of_lt_of_le h hbase), h⟩
    · rw [ite_eq_right h] at hc
      have hpos : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e] at h; omega)
      have hlt : v / base < v := Nat.div_lt_self hpos (by omega)
      rcases List.mem_append.1 hc with hc | hc
      · exact ih (v / base) (by omega) c hc
      · rcases List.mem_singleton.1 hc with rfl
        have hm : v % base < base := Nat.mod_lt v (by omega)
        exact ⟨v % base, digitOf_digitChar (v % base) (Nat.lt_of_lt_of_le hm hbase), hm⟩

theorem mem_toDigits (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) (v : Nat) {c : Char}
    (h : c ∈ toDigits base v) : ∃ d, digitOf c = some d ∧ d < base :=
  mem_toDigitsAux base hb hbase v v (Nat.le_refl v) c h

/-- The string is non-empty and, for a nonzero magnitude, starts with a
non-zero digit: no redundant leading zeroes ([charconv.to.chars]/6). -/
theorem toDigits_head_ne_zero (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) :
    ∀ (fuel v : Nat), v ≤ fuel → v ≠ 0 → ∃ c cs, toDigitsAux base fuel v = c :: cs ∧ c ≠ '0' := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv hv0
    have hlt : v < base := by omega
    rw [toDigitsAux_pos base 0 v hlt]
    exact ⟨digitChar v, [], rfl, fun e => hv0 ((digitChar_eq_zero_iff (by omega)).1 e)⟩
  | succ fuel ih =>
    intro v hv hv0
    rw [toDigitsAux]
    by_cases h : v < base
    · rw [ite_eq_left h]
      exact ⟨digitChar v, [], rfl, fun e => hv0 ((digitChar_eq_zero_iff (Nat.lt_of_lt_of_le h hbase)).1 e)⟩
    · rw [ite_eq_right h]
      have hpos : 0 < v := Nat.pos_of_ne_zero hv0
      have hlt : v / base < v := Nat.div_lt_self hpos (by omega)
      have hbv : base ≤ v := by omega
      have hbp : 0 < base := by omega
      have hq : v / base ≠ 0 := fun e => absurd (e ▸ Nat.div_pos hbv hbp) (Nat.lt_irrefl 0)
      rcases ih (v / base) (by omega) hq with ⟨c, cs, hc, hne⟩
      rw [hc, List.cons_append]
      exact ⟨c, cs ++ [digitChar (v % base)], rfl, hne⟩

theorem toDigits_ne_zero (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) {v : Nat} (h : v ≠ 0) :
    toDigits base v ≠ [] := by
  intro e
  rcases toDigits_head_ne_zero base hb hbase v v (Nat.le_refl v) h with ⟨c, cs, hc, _⟩
  rw [show toDigits base v = toDigitsAux base v v from rfl, hc] at e
  exact absurd e (List.cons_ne_nil c cs)

/-- The string for zero is the single character `0`. -/
@[simp] theorem toDigits_zero (base : Nat) (hb : 2 ≤ base) : toDigits base 0 = ['0'] :=
  toDigitsAux_pos base 0 0 (by omega)

/-- [charconv.to.chars]/6: the string representation of an integer: digits in
the given base, with a leading `'-'` for negative values. -/
def intDigits (base : Nat) (v : Int) : List Char :=
  (if v < 0 then ['-'] else []) ++ toDigits base v.natAbs

/-- Offset of the first digit in the string: after the sign, if any. -/
def intSignLen (v : Int) : Nat := if v < 0 then 1 else 0

theorem intDigits_eq (base : Nat) (v : Int) :
    intDigits base v = if v < 0 then '-' :: toDigits base v.natAbs else toDigits base v.natAbs := by
  simp only [intDigits]
  by_cases h : v < 0 <;> simp [h]

/-- Reading the digit part of the string recovers the magnitude: the sign rule
of [charconv.to.chars]/6 and the digit rule of [charconv.from.chars]/4 are
inverse to each other. -/
theorem readIntDigits (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) (v : Int) :
    readFrom base 0 ((intDigits base v).drop (intSignLen v)) = some v.natAbs := by
  simp only [intDigits, intSignLen]
  by_cases h : v < 0
  · rw [ite_eq_left h, ite_eq_left h, List.cons_append, List.drop_succ_cons, List.drop_zero]
    exact readFrom_toDigits base hb hbase v.natAbs
  · rw [ite_eq_right h, ite_eq_right h, List.nil_append, List.drop_zero]
    exact readFrom_toDigits base hb hbase v.natAbs

theorem intDigits_length (base : Nat) (v : Int) :
    (intDigits base v).length = intSignLen v + (toDigits base v.natAbs).length := by
  simp only [intDigits, intSignLen]
  by_cases h : v < 0 <;> simp [h, Nat.add_comm]

/-- [charconv.to.chars]/5–7: `to_chars(first, last, value, base)` for an
integer `value` and a range of `cap` characters. The precondition `2 ≤ base ≤
36` is stated separately (`toCharsIntExpects`); the function is total so that
the specification can mention its value for any `base`. -/
def toCharsInt (cap : Nat) (v : Int) (base : Nat) : ToCharsOutcome :=
  if (intDigits base v).length ≤ cap then
    ⟨⟨(intDigits base v).length, .ok⟩, some (intDigits base v)⟩
  else
    ⟨⟨(intDigits base v).length, .valueTooLarge⟩, none⟩

/-- [charconv.to.chars]/5: `base` has a value between 2 and 36 (inclusive). -/
def toCharsIntExpects (base : Nat) : Prop := 2 ≤ base ∧ base ≤ 36

/-- [charconv.to.chars]/1, /6: the integer overload satisfies the common
`to_chars` guarantee with respect to its digit string. -/
theorem toCharsInt_agreement (cap : Nat) (v : Int) (base : Nat) :
    ToCharsAgreement (toCharsInt cap v base) cap (intDigits base v) := by
  unfold ToCharsAgreement toCharsInt
  split
  · rename_i h
    simp only [ToCharsResult.ec]
    exact ⟨⟨fun _ => h, fun _ => trivial⟩, fun _ => ⟨trivial, trivial⟩, fun e => absurd e (by simp)⟩
  · rename_i h
    simp only [ToCharsResult.ec]
    exact ⟨⟨fun e => absurd e (by simp), fun hle => absurd hle h⟩,
      fun e => absurd e (by simp), fun _ => ⟨trivial, trivial, trivial⟩⟩

theorem toCharsInt_ok_iff (cap : Nat) (v : Int) (base : Nat) :
    (toCharsInt cap v base).result.ec = .ok ↔ (intDigits base v).length ≤ cap := by
  unfold toCharsInt
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-- On success, `ptr` is one past the last character written, and the range
holds exactly the digit string. -/
theorem toCharsInt_ok_written (cap : Nat) (v : Int) (base : Nat) (h : (intDigits base v).length ≤ cap) :
    toCharsInt cap v base = ⟨⟨(intDigits base v).length, .ok⟩, some (intDigits base v)⟩ := by
  unfold toCharsInt; rw [ite_eq_left h]

/-- On failure, `ec` is `errc::value_too_large`, `ptr.last - ptr.first` is the
length that would have been needed ([charconv.to.chars]/4) and the contents of
the range are unspecified. -/
theorem toCharsInt_fail (cap : Nat) (v : Int) (base : Nat) (h : ¬ (intDigits base v).length ≤ cap) :
    toCharsInt cap v base = ⟨⟨(intDigits base v).length, .valueTooLarge⟩, none⟩ := by
  unfold toCharsInt; rw [ite_eq_right h]

/-- The string has no leading `'-'` for non-negative values and one for
negative values. -/
theorem intDigits_nonneg (base : Nat) {v : Int} (h : 0 ≤ v) : intDigits base v = toDigits base v.natAbs := by
  simp [intDigits, Int.not_lt_of_ge h]

theorem intDigits_neg_head (base : Nat) {v : Int} (h : v < 0) :
    ∃ cs, intDigits base v = '-' :: cs := by
  simp only [intDigits, ite_eq_left h, List.cons_append]
  exact ⟨_, rfl⟩

/-- Every character of the string is `'-'` or a digit below `base`; combined
with `toDigits_head_ne_zero` and `digitChar_lower` this is the whole of
[charconv.to.chars]/6. -/
theorem intDigits_mem (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) (v : Int) {c : Char}
    (h : c ∈ intDigits base v) : c = '-' ∨ (∃ d, digitOf c = some d ∧ d < base) := by
  unfold intDigits at h
  rcases List.mem_append.1 h with h | h
  · by_cases hn : v < 0
    · rw [ite_eq_left hn] at h
      exact Or.inl (List.mem_singleton.1 h)
    · rw [ite_eq_right hn] at h; cases h
  · exact Or.inr (mem_toDigits base hb hbase v.natAbs h)

/-! ## [charconv.from.chars]/3–5: integer input -/

/-- `cs` starts with the prefix `0x`/`0X` (`hex`) or `0b`/`0B` (`bin`). -/
def hasPrefix (hex bin : Bool) (cs : List Char) : Bool :=
  (cs.head? == some '0') &&
    ((hex && (cs.tail.head? == some 'x' || cs.tail.head? == some 'X'))
      || (bin && (cs.tail.head? == some 'b' || cs.tail.head? == some 'B')))

theorem hasPrefix_nil (hex bin : Bool) : hasPrefix hex bin [] = false := by simp [hasPrefix]

theorem hasPrefix_single (hex bin : Bool) (c : Char) : hasPrefix hex bin [c] = false := by
  simp [hasPrefix]

theorem hasPrefix_ne_zero {hex bin : Bool} {c : Char} (cs : List Char) (h : c ≠ '0') :
    hasPrefix hex bin (c :: cs) = false := by
  simp [hasPrefix, h]

theorem hasPrefix_cons_iff {hex bin : Bool} {c c' : Char} {cs : List Char} :
    hasPrefix hex bin (c :: c' :: cs) = true ↔
      c = '0' ∧ ((hex ∧ (c' = 'x' ∨ c' = 'X')) ∨ (bin ∧ (c' = 'b' ∨ c' = 'B'))) := by
  simp only [hasPrefix, List.head?_cons, List.tail_cons, Option.some.injEq, beq_iff_eq,
    Bool.and_eq_true, Bool.or_eq_true, eq_self_iff_true, true_and]

/-- Length of the longest prefix of `cs` that is of the form required by
[charconv.from.chars]/4: a sequence of digits with values below `base`, except
that no `0b`/`0B` prefix is consumed when `base` is 2 and no `0x`/`0X` prefix
when `base` is 16 (so `0x1A` matches only the digit `0` in base 16). -/
def digitsLen (base : Nat) : List Char → Nat
  | [] => 0
  | c :: cs =>
    if hasPrefix (base = 16) (base = 2) (c :: cs) then 1
    else
      match digitOf c with
      | some d => if d < base then 1 + digitsLen base cs else 0
      | none => 0

theorem digitsLen_cons (base : Nat) (c : Char) (cs : List Char) :
    digitsLen base (c :: cs) =
      (if hasPrefix (base = 16) (base = 2) (c :: cs) then 1
      else
        match digitOf c with
        | some d => if d < base then 1 + digitsLen base cs else 0
        | none => 0) := rfl

theorem digitsLen_nil (base : Nat) : digitsLen base [] = 0 := rfl

theorem digitOf_dash : digitOf '-' = none := by decide
theorem digitOf_plus : digitOf '+' = none := by decide
theorem digitOf_x : digitOf 'x' = some 33 := by decide
theorem digitOf_X : digitOf 'X' = some 33 := by decide
theorem digitOf_b : digitOf 'b' = some 11 := by decide
theorem digitOf_B : digitOf 'B' = some 11 := by decide

theorem digitsLen_plus (base : Nat) (cs : List Char) : digitsLen base ('+' :: cs) = 0 := by
  simp [digitsLen_cons, digitOf_plus, hasPrefix_ne_zero (c := '+') (cs := cs) (h := by decide)]

/-- The characters `x`, `X`, `b` and `B` are not digits below 16, 16, 2 and 2
respectively, so a forbidden prefix cannot start a digit sequence. -/
theorem digitsLen_prefix_contradiction {base : Nat} {ch : Char}
    (hd : ∃ d, digitOf ch = some d ∧ d < base) :
    ¬ ((base = 16 ∧ (ch = 'x' ∨ ch = 'X')) ∨ (base = 2 ∧ (ch = 'b' ∨ ch = 'B'))) := by
  intro h
  obtain ⟨d, hd1, hd2⟩ := hd
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h with rfl | rfl
  · rw [digitOf_x] at hd1; injection hd1 with e; subst e; omega
  · rw [digitOf_X] at hd1; injection hd1 with e; subst e; omega
  · rw [digitOf_b] at hd1; injection hd1 with e; subst e; omega
  · rw [digitOf_B] at hd1; injection hd1 with e; subst e; omega

/-- A list of digits with values below `base` is entirely consumed unless it
starts with a forbidden prefix; the prefix cannot occur here, since `x`, `X`,
`b` and `B` are then not digits below `base`. -/
theorem digitsLen_all_of_digits (base : Nat) (cs : List Char)
    (hd : ∀ c ∈ cs, ∃ d, digitOf c = some d ∧ d < base) :
    digitsLen base cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      rcases hd c (List.mem_cons_self ..) with ⟨d, hd1, hd2⟩
      simp only [digitsLen_cons, hasPrefix_single, ite_false, hd1, hd2, ite_true, digitsLen_nil]
      simp
    | cons c' cs =>
      rw [digitsLen_cons]
      by_cases hp : hasPrefix (base = 16) (base = 2) (c :: c' :: cs) = true
      · exfalso
        obtain ⟨-, hp⟩ := hasPrefix_cons_iff.1 hp
        simp only [decide_eq_true_eq] at hp
        exact absurd hp (digitsLen_prefix_contradiction (hd c' (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      · rw [ite_eq_right hp, ih (fun c'' hc => hd c'' (List.mem_cons_of_mem _ hc))]
        rcases hd c (List.mem_cons_self ..) with ⟨d, hd1, hd2⟩
        simp only [hd1, hd2, ite_true, List.length_cons, Nat.add_one, Nat.one_add]

/-- Digits of a `to_chars` output all match the pattern (the prefix rule never
applies to it). -/
theorem digitsLen_toDigits (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) (v : Nat) :
    digitsLen base (toDigits base v) = (toDigits base v).length :=
  digitsLen_all_of_digits base (toDigits base v) (fun c hc => mem_toDigits base hb hbase v hc)

/-- The remainder of the pattern after the optional sign: at least one digit;
a sign is accepted only for a signed type. -/
def scanIntRest (base : Nat) (signed neg : Bool) (rest : List Char) : Option (Bool × List Char) :=
  if neg ∧ ¬signed then none
  else if digitsLen base rest = 0 then none else some (neg, rest.take (digitsLen base rest))

/-- [charconv.from.chars]/1 (note), /4: the pattern for an integer in the
given base: an optional `-`, present only if `value` has a signed type,
followed by at least one digit. `+` is not a sign here. Returns the sign flag
and the matched digits, or `none` if no characters match. -/
def scanInt (base : Nat) (signed : Bool) (cs : List Char) : Option (Bool × List Char) :=
  if cs.head? = some '-' then scanIntRest base signed true cs.tail
  else scanIntRest base signed false cs

/-- The value of a match: negated if the sign was present. -/
def matchValue (base : Nat) (m : Bool × List Char) : Int :=
  (readFrom base 0 m.2).map (fun k : Nat => if m.1 then (-(k : Int) : Int) else (k : Int)) |>.getD 0

/-- [charconv.from.chars]/3–5: `from_chars(first, last, value, base)` for an
integer `value` of fundamental type `t` under implementation `I`. -/
def fromCharsInt (I : Implementation) (t : Fundamental) (cs : List Char) (base : Nat) :
    FromCharsResult Int :=
  match scanInt base (I.isSigned t) cs with
  | none => ⟨0, .invalidArgument, none⟩
  | some m =>
    if I.representable t (matchValue base m) then
      ⟨(if m.1 then 1 else 0) + m.2.length, .ok, some (matchValue base m)⟩
    else
      ⟨(if m.1 then 1 else 0) + m.2.length, .resultOutOfRange, none⟩

/-- [charconv.from.chars]/4: `base` has a value between 2 and 36 (inclusive). -/
def fromCharsIntExpects (base : Nat) : Prop := 2 ≤ base ∧ base ≤ 36

/-- The match of [charconv.from.chars]/1 for the integer overload: the length
of the match and the parsed value, or `none` if no characters match. -/
def fromCharsIntMatch (I : Implementation) (t : Fundamental) (cs : List Char) (base : Nat) :
    Option (Nat × Int) :=
  match scanInt base (I.isSigned t) cs with
  | none => none
  | some m => some ((if m.1 then 1 else 0) + m.2.length, matchValue base m)

/-- No characters match the pattern: `value` is unmodified, `ptr` is `first`
and `ec` is `errc::invalid_argument`. -/
theorem fromCharsInt_no_match (I : Implementation) (t : Fundamental) (cs : List Char) (base : Nat)
    (h : scanInt base (I.isSigned t) cs = none) :
    fromCharsInt I t cs base = ⟨0, .invalidArgument, none⟩ := by
  unfold fromCharsInt; rw [h]

/-- `invalid_argument` is returned exactly when no characters match. -/
theorem fromCharsInt_invalid_iff (I : Implementation) (t : Fundamental) (cs : List Char) (base : Nat) :
    (fromCharsInt I t cs base).ec = .invalidArgument ↔ scanInt base (I.isSigned t) cs = none := by
  unfold fromCharsInt
  split
  · rename_i heq
    exact ⟨fun _ => heq, fun _ => rfl⟩
  · rename_i _ heq
    split
    · exact ⟨fun e => absurd e (by simp), fun e => absurd e (by rw [heq] at e; simp at e)⟩
    · exact ⟨fun e => absurd e (by simp), fun e => absurd e (by rw [heq] at e; simp at e)⟩

/-- The parsed value is representable iff the result is `ok`. -/
theorem fromCharsInt_ok_iff (I : Implementation) (t : Fundamental) (cs : List Char) (base : Nat)
    (m : Bool × List Char) (h : scanInt base (I.isSigned t) cs = some m) :
    (fromCharsInt I t cs base).ec = .ok ↔ I.representable t (matchValue base m) := by
  unfold fromCharsInt
  simp only [h]
  split
  · rename_i hrep
    exact ⟨fun _ => hrep, fun _ => rfl⟩
  · rename_i hrep
    exact ⟨fun e => absurd e (by simp), fun h => absurd h hrep⟩

/-- On success the value is assigned; `ptr` is one past the last matched
character. -/
theorem fromCharsInt_some (I : Implementation) (t : Fundamental) (cs : List Char) (base : Nat)
    (m : Bool × List Char) (h : scanInt base (I.isSigned t) cs = some m)
    (hrep : I.representable t (matchValue base m)) :
    fromCharsInt I t cs base = ⟨(if m.1 then 1 else 0) + m.2.length, .ok, some (matchValue base m)⟩ := by
  unfold fromCharsInt
  simp only [h]
  split
  · rfl
  · rename_i hrep'
    exact (hrep' hrep).elim

/-- Out of range: `value` is unmodified and `ec` is `errc::result_out_of_range`. -/
theorem fromCharsInt_out_of_range (I : Implementation) (t : Fundamental) (cs : List Char) (base : Nat)
    (m : Bool × List Char) (h : scanInt base (I.isSigned t) cs = some m)
    (hrep : ¬ I.representable t (matchValue base m)) :
    fromCharsInt I t cs base = ⟨(if m.1 then 1 else 0) + m.2.length, .resultOutOfRange, none⟩ := by
  unfold fromCharsInt
  simp only [h]
  split
  · rename_i hrep'
    exact (hrep hrep').elim
  · rfl

/-- The integer overload satisfies the common `from_chars` guarantee of
[charconv.from.chars]/1, with the match computed by `scanInt` and the parsed
value read from the matched digits. -/
theorem fromCharsInt_agreement (I : Implementation) (t : Fundamental) (cs : List Char) (base : Nat) :
    FromCharsAgreement (fromCharsInt I t cs base) (fromCharsIntMatch I t cs base)
      (fun v => decide (I.representable t v)) := by
  unfold FromCharsAgreement fromCharsIntMatch
  split
  · rename_i heq
    rw [fromCharsInt_no_match I t cs base heq]
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun n v hn => nomatch hn⟩
  · rename_i m heq
    by_cases hrep : I.representable t (matchValue base m)
    · rw [fromCharsInt_some I t cs base m heq hrep]
      refine ⟨fun e => absurd e (Option.some_ne_none _), fun n v hn => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      refine ⟨rfl, Or.inr ⟨?_, rfl, rfl⟩⟩
      simp only [decide_eq_true_eq]
      exact hrep
    · rw [fromCharsInt_out_of_range I t cs base m heq hrep]
      refine ⟨fun e => absurd e (Option.some_ne_none _), fun n v hn => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      refine ⟨rfl, Or.inl ⟨?_, rfl, rfl⟩⟩
      exact decide_eq_false hrep

theorem scanInt_cons_ne_dash (base : Nat) (signed : Bool) {c : Char} (cs : List Char) (h : c ≠ '-') :
    scanInt base signed (c :: cs) = scanIntRest base signed false (c :: cs) := by
  simp [scanInt, h]

theorem scanInt_cons_dash (base : Nat) (signed : Bool) (cs : List Char) :
    scanInt base signed ('-' :: cs) = scanIntRest base signed true cs := by
  simp [scanInt]

/-- An empty range matches nothing. -/
theorem scanInt_nil (base : Nat) (signed : Bool) : scanInt base signed [] = none := by
  simp [scanInt, scanIntRest, digitsLen]

/-- [charconv.from.chars]/1 (note): a sign with no digit after it matches
nothing. -/
theorem scanInt_sign_only (base : Nat) (signed : Bool) :
    scanInt base signed ['-'] = none ∧ scanInt base signed ['-', '+'] = none := by
  constructor
  · rw [scanInt_cons_dash (base := base)]; simp [scanIntRest, digitsLen]
  · rw [scanInt_cons_dash (base := base)]; simp [scanIntRest, digitsLen_plus]

/-- `'+'` is not a sign for `from_chars`, even for signed types: a leading
`+` is kept as part of the digit sequence, so nothing matches. -/
theorem scanInt_plus_invalid (base : Nat) (signed : Bool) (cs : List Char) :
    scanInt base signed ('+' :: cs) = none := by
  rw [scanInt_cons_ne_dash (base := base) (signed := signed) (h := fun e => absurd e (by decide))]
  simp only [scanIntRest, Bool.false_eq_true, and_false]
  rw [digitsLen_plus]
  simp

/-- The pattern of a signed type accepts a leading `-` (when digits follow);
that of an unsigned type does not. -/
theorem scanInt_neg_signed (base : Nat) {cs : List Char} (h : digitsLen base cs ≠ 0) :
    scanInt base true ('-' :: cs) = some (true, cs.take (digitsLen base cs)) := by
  rw [scanInt_cons_dash (base := base)]
  simp only [scanIntRest, h, ite_false, Bool.true_and, Bool.not_true, Bool.and_false]
  rfl

theorem scanInt_neg_unsigned (base : Nat) (cs : List Char) :
    scanInt base false ('-' :: cs) = none := by
  rw [scanInt_cons_dash (base := base)]
  simp [scanIntRest]

/-- A non-empty list of digits with values below `base` is matched entirely,
with no sign. -/
theorem scanInt_all (base : Nat) (signed : Bool) {l : List Char} (hne : l ≠ [])
    (hd : ∀ c ∈ l, ∃ d, digitOf c = some d ∧ d < base) :
    scanInt base signed l = some (false, l) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons c cs =>
    have hch : c ≠ '-' := by
      intro e; subst e
      rcases hd '-' (List.mem_cons_self ..) with ⟨d, hd1, _⟩
      rw [digitOf_dash] at hd1; simp at hd1
    rw [scanInt_cons_ne_dash (base := base) (signed := signed) (h := hch)]
    simp only [scanIntRest, Bool.false_eq_true, and_false]
    rw [digitsLen_all_of_digits base (c :: cs) hd]
    have hl' : (c :: cs).length ≠ 0 := by simp
    simp [hl']

/-- Every digit of the `to_chars` output matches, so the whole string is the
match: the output of `to_chars` is a valid input for `from_chars`. -/
theorem scanInt_intDigits (base : Nat) (hb : 2 ≤ base) (hbase : base ≤ 36) (signed : Bool) (v : Int)
    (hs : 0 ≤ v ∨ signed = true) :
    scanInt base signed (intDigits base v) = some (decide (v < 0), toDigits base v.natAbs) := by
  have hd : ∀ c ∈ toDigits base v.natAbs, ∃ d, digitOf c = some d ∧ d < base :=
    fun c hc => mem_toDigits base hb hbase v.natAbs hc
  have hlen : digitsLen base (toDigits base v.natAbs) ≠ 0 := by
    rw [digitsLen_all_of_digits base _ hd]
    by_cases hz : v.natAbs = 0
    · rw [hz, toDigits_zero base hb]; simp
    · exact fun e => absurd (List.length_eq_zero_iff.1 e) (toDigits_ne_zero base hb hbase hz)
  by_cases h : v < 0
  · cases hs with
    | inl h0 => exact absurd h (Int.not_lt.2 h0)
    | inr hs =>
      subst hs
      rw [intDigits_eq, ite_eq_left h, scanInt_neg_signed base hlen, decide_eq_true h,
        digitsLen_all_of_digits base _ hd, List.take_length]
  · rw [intDigits_eq, ite_eq_right h]
    rw [decide_eq_false h]
    exact scanInt_all base signed (by
      by_cases hz : v = 0
      · rw [hz, Int.natAbs_zero, toDigits_zero base hb]; simp
      · exact toDigits_ne_zero base hb hbase (Int.natAbs_ne_zero.2 hz)) hd

/-- Round trip: for a representable value, converting it with `to_chars` in a
valid base and parsing the result with `from_chars` for the same type recovers
the value, with `ptr` at the end of the string and `ec` equal to `errc{}`. -/
theorem fromCharsInt_toCharsInt (I : Implementation) (t : Fundamental) (v : Int) (base : Nat)
    (hb : 2 ≤ base) (hbase : base ≤ 36) (hrep : I.representable t v) :
    fromCharsInt I t (intDigits base v) base = ⟨(intDigits base v).length, .ok, some v⟩ := by
  have hsign : v < 0 → I.isSigned t = true := by
    intro hv
    cases hb : I.isSigned t with
    | true => rfl
    | false =>
      have hbool : ¬ t = Fundamental.bool := by
        intro e; subst e; have := hrep; simp [Implementation.representable] at this; omega
      have hrep' : (0 : Int) ≤ v ∧ v < 2 ^ I.width t := by
        have := hrep
        rw [Implementation.representable, ite_eq_right hbool, hb] at this
        exact this
      have := hrep'.1
      omega
  have hscan := scanInt_intDigits base hb hbase (I.isSigned t) v (by
    by_cases hv : 0 ≤ v
    · exact Or.inl hv
    · exact Or.inr (hsign (Int.not_le.1 hv)))
  have hval : matchValue base (decide (v < 0), toDigits base v.natAbs) = v := by
    simp only [matchValue, readFrom_toDigits base hb hbase, Option.map_some, Option.getD_some]
    by_cases h : v < 0
    · rw [decide_eq_true h, ite_eq_left rfl]
      exact (Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt h)).symm
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]
      rcases Int.natAbs_eq v with e | e
      · exact e.symm
      · have hn : (0 : Int) ≤ v := Int.not_lt.1 h
        have := Int.natCast_nonneg v.natAbs
        omega
  rw [fromCharsInt_some I t _ base _ hscan (by rw [hval]; exact hrep), hval, intDigits_length]
  by_cases h : v < 0
  · rw [decide_eq_true h, ite_eq_left rfl, intSignLen, ite_eq_left h]
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, intSignLen, ite_eq_right h]

/-! ### Checks -/

/-- An LP64 implementation, for checks ([basic.fundamental] minimum widths
exceeded for `long`). -/
def lp64 : Implementation where
  charBit := 8
  charBit_ge := by decide
  width := fun t => match t with
    | .signedChar | .unsignedChar | .char => 8
    | .short | .unsignedShort => 16
    | .int | .unsignedInt => 32
    | _ => 64
  charIsSigned := true
  wcharIsSigned := false
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by intro t; cases t <;> rfl

#guard intDigits 10 0 == ['0']
#guard intDigits 10 (-42) == ['-', '4', '2']
#guard intDigits 16 255 == ['f', 'f']
#guard intDigits 36 35 == ['z']
#guard intDigits 2 6 == ['1', '1', '0']
#guard (toCharsInt 3 1234 10).result == ⟨4, .valueTooLarge⟩
#guard (toCharsInt 4 1234 10).result == ⟨4, .ok⟩
#guard (toCharsInt 4 (-1234) 10).result == ⟨5, .valueTooLarge⟩
#guard (toCharsInt 5 (-1234) 10).written == some ['-', '1', '2', '3', '4']
#guard fromCharsInt lp64 .int ['1', '2', '3'] 10 == ⟨3, .ok, some 123⟩
#guard fromCharsInt lp64 .int ['-', '4', '2', 'x'] 10 == ⟨3, .ok, some (-42)⟩
#guard fromCharsInt lp64 .unsignedInt ['-', '4', '2'] 10 == ⟨0, .invalidArgument, none⟩
#guard fromCharsInt lp64 .int ['+', '4', '2'] 10 == ⟨0, .invalidArgument, none⟩
#guard fromCharsInt lp64 .int ['-'] 10 == ⟨0, .invalidArgument, none⟩
#guard fromCharsInt lp64 .int [] 10 == ⟨0, .invalidArgument, none⟩
#guard fromCharsInt lp64 .int ['0', 'x', '1', 'A'] 16 == ⟨1, .ok, some 0⟩
#guard fromCharsInt lp64 .int ['0', 'b', '1', '0', '1'] 2 == ⟨1, .ok, some 0⟩
#guard fromCharsInt lp64 .int ['1', 'a', 'F'] 16 == ⟨3, .ok, some 431⟩
#guard fromCharsInt lp64 .int ['0', '0', '7'] 8 == ⟨3, .ok, some 7⟩
#guard fromCharsInt lp64 .int ['2', '1', '4', '7', '4', '8', '3', '6', '4', '8'] 10
       == ⟨10, .resultOutOfRange, none⟩
#guard fromCharsInt lp64 .unsignedInt ['-', '1'] 10 == ⟨0, .invalidArgument, none⟩
#guard fromCharsInt lp64 .longLong ['9', '2', '2', '3', '3', '7', '2', '0', '3', '6', '8', '5', '4', '7', '7', '5', '8', '0', '7'] 10
       == ⟨19, .ok, some 9223372036854775807⟩

end CppStd.Text.Part01
