import CppStd.Strings.Part01.Traits

/-!
# [char.traits.specializations] — `char_traits` specializations

Draft: `source/strings.tex`, lines 228–504.
-/

namespace CppStd.Strings.Part01

/-! ## A generic specialization over code units -/

/-- The `int_type` side of a specialization of `char_traits` for a character
type whose values are the code units `0 .. n-1`: a type with decidable
equality, an injective `to_int_type`, and an `eof` that is not the image of
any code unit, so that `int_type` can represent all valid characters as well
as `eof()` ([char.traits.typedefs]/1). The further typedefs and `length`
are parameters supplied by the implementation. -/
structure IntTypeModel (n : Nat) where
  /-- The character type has at least one value (`charT()`). -/
  n_pos : 0 < n
  /-- `X::int_type`. -/
  int_type : Type
  /-- Decidable equality on `int_type` (it is an integral type). -/
  dec : DecidableEq int_type
  /-- `X::to_int_type`. -/
  toInt : Fin n → int_type
  /-- Distinct characters have distinct `int_type` values. -/
  injective : ∀ c d, toInt c = toInt d → c = d
  /-- `X::eof()`. -/
  eof : int_type
  /-- `eof()` is not the converted value of any character. -/
  eof_not_char : ∀ c, toInt c ≠ eof
  /-- `X::off_type` ([iostreams.limits.pos], [iostream.forward]). -/
  off_type : Type
  /-- `X::pos_type` ([iostreams.limits.pos], [iostream.forward]). -/
  pos_type : Type
  /-- `X::state_type`: `mbstate_t` ([char.traits.specializations.char]/1). -/
  state_type : Type
  /-- `X::length`: the implementation's choice. -/
  length : Mem (Fin n) → Addr → Option Nat
  /-- Table [char.traits.req], row `X::length(p)`: the smallest `i` with
  `p[i] == charT()` (`charT()` is `0` for code units). -/
  length_ok : ∀ m p i,
      ((m (p + i)).val = 0 ∧ ∀ j < i, (m (p + j)).val ≠ 0) ↔ length m p = some i

/-- Boolean equality on `int_type`, from its decidable equality. -/
def IntTypeModel.eqb {n : Nat} (M : IntTypeModel n) (e f : M.int_type) : Bool :=
  (M.dec e f).decide

theorem IntTypeModel.eqb_true {n : Nat} (M : IntTypeModel n) {e f : M.int_type} (h : M.eqb e f = true) :
    e = f := @of_decide_eq_true (e = f) (M.dec e f) h

theorem IntTypeModel.eqb_false {n : Nat} (M : IntTypeModel n) {e f : M.int_type} (h : e ≠ f) :
    M.eqb e f = false := @decide_eq_false_iff_not (e = f) (M.dec e f) |>.mpr h

theorem IntTypeModel.eqb_refl {n : Nat} (M : IntTypeModel n) (e : M.int_type) : M.eqb e e = true :=
  @decide_eq_true_iff (e = e) (M.dec e e) |>.mpr rfl

/-- Equality of code units: the built-in `==` (as on `unsigned char`). -/
def codeUnitEq {n : Nat} (a b : Fin n) : Bool := decide (a = b)

/-- Ordering of code units: the built-in `<` (as on `unsigned char`). -/
def codeUnitLt {n : Nat} (a b : Fin n) : Bool := decide (a.val < b.val)

theorem codeUnitLt_iff {n : Nat} (a b : Fin n) : codeUnitLt a b = true ↔ a.val < b.val := by
  simp [codeUnitLt]

theorem codeUnitEq_true {n : Nat} (a b : Fin n) : codeUnitEq a b = true → a = b := by
  simp [codeUnitEq]

/-- Code-unit `==` and `<` are consistent ([char.traits.specializations.char]/2
and its siblings: they are the built-in operators). -/
theorem codeUnitEqLtExclusive (n : Nat) : EqLtExclusive (codeUnitEq (n := n)) (codeUnitLt (n := n)) := by
  intro a b h
  have hab : a = b := codeUnitEq_true a b h
  subst hab
  simp [codeUnitLt]

/-- Search for the first code unit (by value) satisfying `p`. -/
def findFinAux {n : Nat} (p : Fin n → Bool) : Nat → Option (Fin n)
  | 0 => none
  | k + 1 =>
    match findFinAux p k with
    | some c => some c
    | none => if h : k < n then (if p ⟨k, h⟩ then some ⟨k, h⟩ else none) else none

/-- A code unit found by `findFinAux p k` has value below `k`. -/
theorem findFinAux_lt {n : Nat} (p : Fin n → Bool) (k : Nat) (c : Fin n)
    (h : findFinAux p k = some c) : c.val < k := by
  induction k generalizing c with
  | zero => simp only [findFinAux] at h; cases h
  | succ k ih =>
    rw [findFinAux] at h
    cases hk : findFinAux p k with
    | some c' =>
      rw [hk] at h
      simp only [Option.some.injEq] at h
      subst h
      exact Nat.lt_succ_of_lt (ih _ hk)
    | none =>
      rw [hk] at h
      simp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact Nat.lt_succ_self _
        · simp at h
      · simp at h

theorem findFinAux_some {n : Nat} (p : Fin n → Bool) (k : Nat) (c : Fin n)
    (h : findFinAux p k = some c) : p c = true := by
  induction k generalizing c with
  | zero => simp [findFinAux] at h
  | succ k ih =>
    rw [findFinAux] at h
    cases hk : findFinAux p k with
    | some c' =>
      rw [hk] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ih _ hk
    | none =>
      rw [hk] at h
      simp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp_all
        · cases h
      · cases h

/-- If some code unit with value below `k` satisfies `p`, `findFinAux p k`
returns one whose value is smallest. -/
theorem findFinAux_le {n : Nat} (p : Fin n → Bool) (k : Nat) (c : Fin n) (hp : p c = true)
    (hc : c.val < k) : ∃ c', findFinAux p k = some c' ∧ p c' = true ∧ c'.val ≤ c.val := by
  induction k generalizing c with
  | zero => simp at hc
  | succ k ih =>
    cases hk : findFinAux p k with
    | some c' =>
      have hgoal : findFinAux p (k + 1) = some c' := by rw [findFinAux, hk]
      cases Nat.lt_or_ge c.val k with
      | inl hlt =>
        obtain ⟨c'', hc'', hp'', hle⟩ := ih c hp hlt
        have hcc : c' = c'' := Option.some.inj (hk.symm.trans hc'')
        exact ⟨c', hgoal, findFinAux_some p k c' hk, hcc ▸ hle⟩
      | inr hge =>
        have hck : c.val = k := Nat.eq_of_le_of_lt_succ hge hc
        rw [hck]
        exact ⟨c', hgoal, findFinAux_some p k c' hk, Nat.le_of_lt (findFinAux_lt p k c' hk)⟩
    | none =>
      rw [findFinAux, hk]
      simp only
      split
      · split
        · rename_i hkn hp'
          have hge : ¬ c.val < k := fun hlt => by
            obtain ⟨c', hc', _, _⟩ := ih c hp hlt
            rw [hc'] at hk
            cases hk
          refine ⟨⟨k, hkn⟩, rfl, hp', ?_⟩
          show (⟨k, hkn⟩ : Fin n).val ≤ c.val
          exact Nat.not_lt.mp hge
        · rename_i hkn hp'
          exfalso
          have hge : ¬ c.val < k := fun hlt => by
            obtain ⟨c', hc', _, _⟩ := ih c hp hlt
            rw [hc'] at hk
            cases hk
          have hck : c.val = k := Nat.le_antisymm (Nat.le_of_lt_succ hc) (Nat.not_lt.mp hge)
          have hcf : c = ⟨k, hkn⟩ := Fin.ext hck
          rw [hcf] at hp
          exact absurd hp hp'
      · rename_i hkn
        exfalso
        obtain ⟨c', hc', _, _⟩ := ih c hp (Nat.lt_of_lt_of_le (Fin.isLt c) (Nat.le_of_not_lt hkn))
        rw [hc'] at hk
        cases hk

/-- The first code unit whose `toInt` is `e`, if any; `to_char_type` of the
specializations returns it and `charT()` (an unspecified value) otherwise. -/
def toCharTypeFrom {n : Nat} (M : IntTypeModel n) (e : M.int_type) : Fin n :=
  (findFinAux (fun c => M.eqb e (M.toInt c)) n).getD ⟨0, M.n_pos⟩

theorem toCharTypeFrom_eq {n : Nat} (M : IntTypeModel n) (e : M.int_type) (c : Fin n)
    (h : M.eqb e (M.toInt c) = true) : toCharTypeFrom M e = c := by
  have heq : e = M.toInt c := M.eqb_true h
  obtain ⟨c', hc', hp', _⟩ :=
    findFinAux_le (fun c => M.eqb e (M.toInt c)) n c (by rw [← heq]; exact M.eqb_refl _) (Fin.isLt c)
  have hp'' : e = M.toInt c' := M.eqb_true hp'
  have hcc : c' = c := M.injective c' c (by rw [← hp'', ← heq])
  simp [toCharTypeFrom, hc', hcc]

/-- `not_eof` for the code-unit specializations: `e` unless it is `eof`, in
which case the `int_type` of `charT()` (`0`). -/
def notEofFrom {n : Nat} (M : IntTypeModel n) (e : M.int_type) : M.int_type :=
  if M.eqb e M.eof then M.toInt ⟨0, M.n_pos⟩ else e

theorem notEofFrom_eq {n : Nat} (M : IntTypeModel n) (e : M.int_type) (h : ¬ M.eqb e M.eof = true) :
    notEofFrom M e = e := by
  simp only [notEofFrom, ite_eq_right (fun hh => h hh)]

theorem notEofFrom_ne {n : Nat} (M : IntTypeModel n) (e : M.int_type) :
    ¬ M.eqb (notEofFrom M e) M.eof = true := by
  simp only [notEofFrom]
  split
  · rename_i h
    intro hcon
    exact M.eof_not_char ⟨0, M.n_pos⟩ (M.eqb_true hcon)
  · rename_i h; exact h

/-- The specialization of `char_traits` for a code-unit character type with
`int_type` model `M`: members as in the synopses of
[char.traits.specializations.char] and its siblings; `assign`, `eq`, `lt` are
the built-in `=`, `==`, `<` for the unsigned code-unit type. -/
def codeUnitTraits {n : Nat} (M : IntTypeModel n) : Traits where
  char_type := Fin n
  int_type := M.int_type
  off_type := M.off_type
  pos_type := M.pos_type
  state_type := M.state_type
  charDefault := ⟨0, M.n_pos⟩
  eq := codeUnitEq
  lt := codeUnitLt
  compare := fun m p q n => compareFrom codeUnitEq codeUnitLt m p q n
  length := M.length
  find := fun m p n c => findFrom codeUnitEq m p n c
  move := fun m s p n => moveFrom m s p n
  copy := fun m s p n => moveFrom m s p n
  assign := fun _ d => d
  assignN := fun m s n c => assignNFrom m s n c
  not_eof := notEofFrom M
  to_char_type := toCharTypeFrom M
  to_int_type := M.toInt
  eq_int_type := M.eqb
  eof := M.eof

theorem codeUnitEq_int_type {n : Nat} (M : IntTypeModel n) (a b : Fin n) :
    (codeUnitEq a b : Bool) = M.eqb (M.toInt a) (M.toInt b) := by
  cases hb : codeUnitEq a b with
  | true =>
    have hab : a = b := codeUnitEq_true a b hb
    subst hab
    exact (M.eqb_refl _).symm
  | false =>
    have hab : a ≠ b := by
      intro h; rw [h] at hb; simp [codeUnitEq] at hb
    have hne : M.toInt a ≠ M.toInt b := by
      intro h; exact hab (M.injective a b h)
    exact (M.eqb_false hne).symm

/-- The code-unit specializations meet the Character traits requirements
(Table [char.traits.req]), given that no expression exits via an exception. -/
theorem codeUnitTraits_char_type {n : Nat} (M : IntTypeModel n) : (codeUnitTraits M).char_type = Fin n := rfl

/-- A code unit equals `charT()` iff its value is `0`. -/
theorem codeUnitEq_zero {n : Nat} (M : IntTypeModel n) (c : Fin n) :
    codeUnitEq c ⟨0, M.n_pos⟩ = true ↔ c.val = 0 := by
  simp [codeUnitEq, Fin.ext_iff]

theorem codeUnitTraits_eq {n : Nat} (M : IntTypeModel n) : (codeUnitTraits M).eq = codeUnitEq := rfl

theorem codeUnitTraits_compare {n : Nat} (M : IntTypeModel n) :
    (codeUnitTraits M).compare = fun m p q n => compareFrom codeUnitEq codeUnitLt m p q n := rfl

theorem codeUnitTraits_req {n : Nat} (M : IntTypeModel n)
    (exits : TraitsExpr (codeUnitTraits M) → Prop) (hno : ∀ e, ¬ exits e) :
    TraitsReq (codeUnitTraits M) exits where
  noException := hno
  compare_zero m p q k := by
    simp only [codeUnitTraits]
    exact compareFrom_eq_zero_iff codeUnitEq codeUnitLt m p q k
  compare_neg m p q k := by
    simp only [codeUnitTraits]
    exact compareFrom_neg_iff codeUnitEq codeUnitLt (codeUnitEqLtExclusive n) m p q k
  compare_pos m p q k := by
    simp only [codeUnitTraits]
    have hz := compareFrom_eq_zero_iff codeUnitEq codeUnitLt m p q k
    have hn := compareFrom_neg_iff codeUnitEq codeUnitLt (codeUnitEqLtExclusive n) m p q k
    constructor
    · intro hpos
      refine ⟨fun h0 => ?_, fun hlt => ?_⟩
      · rw [h0] at hpos; omega
      · have := Int.lt_trans hlt hpos; omega
    · rintro ⟨h0, hneg⟩
      have hne : compareFrom codeUnitEq codeUnitLt m p q k ≠ 0 := h0
      have hge : 0 ≤ compareFrom codeUnitEq codeUnitLt m p q k := Int.not_lt.mp hneg
      omega
  length_some m p i := by
    have h := M.length_ok m p i
    constructor
    · rintro ⟨h1, h2⟩
      refine h.mp ⟨?_, fun j hj => ?_⟩
      · exact (codeUnitEq_zero M _).mp h1
      · intro hc
        exact h2 j hj ((codeUnitEq_zero M _).mpr hc)
    · intro hl
      have hk := h.mpr hl
      exact ⟨(codeUnitEq_zero M _).mpr hk.1, fun j hj hc => hk.2 j hj ((codeUnitEq_zero M _).mp hc)⟩
  find_some m p k c q := by
    simp only [codeUnitTraits]
    exact findFrom_some_iff codeUnitEq m p k c q
  move_spec _ _ _ _ := rfl
  copy_spec _ _ _ _ := rfl
  assign_spec _ _ := rfl
  assignN_spec _ _ _ _ := rfl
  not_eof_spec e h := notEofFrom_eq M e h
  not_eof_ne e := notEofFrom_ne M e
  to_char_type_spec e c h := by
    simp only [codeUnitTraits] at h ⊢
    exact toCharTypeFrom_eq M e c h
  eq_int_type_chars c d := codeUnitEq_int_type M c d
  eq_int_type_eof_eof := M.eqb_refl _
  eq_int_type_one_eof e f hne := by
    simp only [codeUnitTraits] at hne ⊢
    have hne' : e ≠ f := fun h => by rw [h] at hne; simp at hne
    exact M.eqb_false hne'
  eof_spec c := by
    simp only [codeUnitTraits]
    exact M.eqb_false (Ne.symm (M.eof_not_char c))

/-- [char.traits.typedefs]/1 for the code-unit specializations: `int_type`
represents all characters and `eof()`. -/
theorem codeUnitTraits_represents {n : Nat} (M : IntTypeModel n) :
    TraitsReq.IntTypeRepresents (codeUnitTraits M) :=
  ⟨M.injective, M.eof_not_char⟩

/-! ## [char.traits.specializations.char] `struct char_traits<char>` -/

/-- [char.traits.specializations.char]/1: `mbstate_t` is defined in `<cwchar>`
and can represent any of the conversion states that can occur in an
implementation-defined set of supported multibyte character encoding rules. -/
structure MbstateT where
  /-- The conversion states that can occur under the implementation-defined
  supported multibyte character encoding rules. -/
  ConversionState : Type
  /-- The type `mbstate_t`. -/
  type : Type
  /-- Every such conversion state is represented by a value of `mbstate_t`. -/
  repr : ConversionState → type

/-- `EOF` ([cstdio.syn]): expands to a negative `int` expression. -/
structure EOF where
  /-- The value of `EOF`. -/
  val : Int
  /-- `EOF` is negative. -/
  neg : val < 0

/-- `char_traits<char>`: `char_type = char`, `int_type = int`, `eof() = EOF`,
`state_type = mbstate_t`. The values of `char` are its `2^CHAR_BIT` code units
(as an `unsigned char`), per [basic.fundamental] and [intro.memory]. -/
structure CharTraitsChar (I : CppStd.Implementation) where
  /-- `mbstate_t`. -/
  mbstate : MbstateT
  /-- `EOF`. -/
  eof : EOF
  /-- `streamoff` ([iostreams.limits.pos]). -/
  streamoff : Type
  /-- `streampos` ([iostreams.limits.pos]). -/
  streampos : Type
  /-- `X::length` as provided by the implementation. -/
  length : Mem (Fin (2 ^ I.charBit)) → Addr → Option Nat
  /-- Row `X::length(p)` of Table [char.traits.req]. -/
  length_ok : ∀ m p i,
      ((m (p + i)).val = 0 ∧ ∀ j < i, (m (p + j)).val ≠ 0) ↔ length m p = some i

/-- [char.traits.typedefs]/1 for `char_traits<char>`: `int` represents all `char`
values and `EOF`; `EOF` is negative so it is not any character's value. -/
def CharTraitsChar.intTypeModel (I : CppStd.Implementation) (X : CharTraitsChar I) :
    IntTypeModel (2 ^ I.charBit) where
  n_pos := Nat.two_pow_pos I.charBit
  int_type := Int
  dec := Int.decEq
  toInt := fun c => (c.val : Int)
  injective c d h := Fin.ext (Int.ofNat_inj.mp h)
  eof := X.eof.val
  eof_not_char c h := by
    have hneg := X.eof.neg
    omega
  off_type := X.streamoff
  pos_type := X.streampos
  state_type := X.mbstate.type
  length := X.length
  length_ok := X.length_ok

/-- `char_traits<char>`. -/
def charTraits (I : CppStd.Implementation) (X : CharTraitsChar I) : Traits :=
  codeUnitTraits X.intTypeModel

/-- [char.traits.specializations.char]/2: the two-argument `assign` is the
built-in `=`, and `eq`, `lt` are the built-in `==`, `<` for `unsigned char`. -/
theorem charTraits_char_assign (I : CppStd.Implementation) (X : CharTraitsChar I)
    (r d : Fin (2 ^ I.charBit)) : (charTraits I X).assign r d = d := rfl

theorem charTraits_char_eq (I : CppStd.Implementation) (X : CharTraitsChar I) (a b : Fin (2 ^ I.charBit)) :
    ((charTraits I X).eq a b = true) ↔ a = b := by
  simp [charTraits, codeUnitTraits, codeUnitEq]

theorem charTraits_char_lt (I : CppStd.Implementation) (X : CharTraitsChar I) (a b : Fin (2 ^ I.charBit)) :
    ((charTraits I X).lt a b = true) ↔ a.val < b.val := by
  simp [charTraits, codeUnitTraits, codeUnitLt]

/-- [char.traits.specializations.char]/3: `eof()` returns `EOF`. -/
theorem charTraits_char_eof (I : CppStd.Implementation) (X : CharTraitsChar I) :
    (charTraits I X).eof = X.eof.val := rfl

/-- [char.traits.general]/1: `char_traits<char>` meets the requirements. -/
theorem charTraits_char_req (I : CppStd.Implementation) (X : CharTraitsChar I)
    (exits : TraitsExpr (charTraits I X) → Prop) (hno : ∀ e, ¬ exits e) :
    TraitsReq (charTraits I X) exits :=
  codeUnitTraits_req _ exits hno

/-! ## [char.traits.specializations.char8.t] `struct char_traits<char8_t>` -/

/-- The UTF-8 code units ([lex.charset]): the 256 values of an 8-bit code
unit of the UTF-8 encoding form. -/
def Utf8CodeUnits : List Nat := List.range 256

/-- The UTF-16 code units ([lex.charset]): the 65536 values of a 16-bit code
unit of the UTF-16 encoding form. -/
def Utf16CodeUnits : List Nat := List.range 65536

/-- A Unicode code point is a value in `0 .. 10FFFF` ([lex.charset],
Unicode Standard). -/
def UnicodeCodePoint (v : Nat) : Prop := v ≤ 0x10FFFF

/-- Not a UTF-8 code unit: `256 ≤ eof`. -/
theorem not_utf8_iff {eof : Nat} : eof ∉ Utf8CodeUnits ↔ 256 ≤ eof := by
  simp only [Utf8CodeUnits, List.mem_range]
  exact ⟨fun h => Nat.not_lt.mp h, fun h hlt => absurd hlt (Nat.not_lt.mpr h)⟩

/-- Not a UTF-16 code unit: `65536 ≤ eof`. -/
theorem not_utf16_iff {eof : Nat} : eof ∉ Utf16CodeUnits ↔ 65536 ≤ eof := by
  simp only [Utf16CodeUnits, List.mem_range]
  exact ⟨fun h => Nat.not_lt.mp h, fun h hlt => absurd hlt (Nat.not_lt.mpr h)⟩

/-- `char_traits<char8_t>`: `int_type = unsigned int`, `pos_type = u8streampos`,
`state_type = mbstate_t`; `eof()` is an implementation-defined constant that
cannot appear as a valid UTF-8 code unit ([char.traits.specializations.char8.t]/2). -/
structure CharTraitsChar8 (I : CppStd.Implementation) where
  /-- `mbstate_t`. -/
  mbstate : MbstateT
  /-- `streamoff` ([iostreams.limits.pos]). -/
  streamoff : Type
  /-- `u8streampos` ([iostream.forward]). -/
  u8streampos : Type
  /-- The implementation-defined `eof()` constant. -/
  eof : Nat
  /-- [char.traits.specializations.char8.t]/2: it cannot appear as a valid
  UTF-8 code unit. -/
  eof_not_utf8 : eof ∉ Utf8CodeUnits
  /-- `eof()` is not the `to_int_type` of any `char8_t` value (Table
  [char.traits.req], row `X::eof()`). -/
  eof_not_char : ∀ c : Fin (2 ^ I.charBit), c.val ≠ eof
  /-- `X::length` as provided by the implementation. -/
  length : Mem (Fin (2 ^ I.charBit)) → Addr → Option Nat
  /-- Row `X::length(p)` of Table [char.traits.req]. -/
  length_ok : ∀ m p i,
      ((m (p + i)).val = 0 ∧ ∀ j < i, (m (p + j)).val ≠ 0) ↔ length m p = some i

/-- [char.traits.specializations.char8.t]/2: `256 ≤ eof()`. -/
theorem CharTraitsChar8.eof_ge (X : CharTraitsChar8 I) : 256 ≤ X.eof := not_utf8_iff.mp X.eof_not_utf8

/-- [char.traits.typedefs]/1 for `char_traits<char8_t>`. -/
def CharTraitsChar8.intTypeModel (I : CppStd.Implementation) (X : CharTraitsChar8 I) :
    IntTypeModel (2 ^ I.charBit) where
  n_pos := Nat.two_pow_pos I.charBit
  int_type := Nat
  dec := Nat.decEq
  toInt := fun c => c.val
  injective _ _ h := Fin.ext h
  eof := X.eof
  eof_not_char := X.eof_not_char
  off_type := X.streamoff
  pos_type := X.u8streampos
  state_type := X.mbstate.type
  length := X.length
  length_ok := X.length_ok

/-- `char_traits<char8_t>`. -/
def charTraits8 (I : CppStd.Implementation) (X : CharTraitsChar8 I) : Traits :=
  codeUnitTraits X.intTypeModel

/-- [char.traits.specializations.char8.t]/1: `assign`, `eq`, `lt` are the
built-in `=`, `==`, `<`. -/
theorem charTraits8_assign (I : CppStd.Implementation) (X : CharTraitsChar8 I) (r d : Fin (2 ^ I.charBit)) :
    (charTraits8 I X).assign r d = d := rfl

theorem charTraits8_eq (I : CppStd.Implementation) (X : CharTraitsChar8 I) (a b : Fin (2 ^ I.charBit)) :
    ((charTraits8 I X).eq a b = true) ↔ a = b := by
  simp [charTraits8, codeUnitTraits, codeUnitEq]

theorem charTraits8_lt (I : CppStd.Implementation) (X : CharTraitsChar8 I) (a b : Fin (2 ^ I.charBit)) :
    ((charTraits8 I X).lt a b = true) ↔ a.val < b.val := by
  simp [charTraits8, codeUnitTraits, codeUnitLt]

/-- [char.traits.specializations.char8.t]/2: `eof()` is an implementation-defined
constant that cannot appear as a valid UTF-8 code unit. -/
theorem charTraits8_eof (I : CppStd.Implementation) (X : CharTraitsChar8 I) :
    (charTraits8 I X).eof = X.eof ∧ X.eof ∉ Utf8CodeUnits := ⟨rfl, X.eof_not_utf8⟩

/-- [char.traits.general]/1: `char_traits<char8_t>` meets the requirements. -/
theorem charTraits8_req (I : CppStd.Implementation) (X : CharTraitsChar8 I)
    (exits : TraitsExpr (charTraits8 I X) → Prop) (hno : ∀ e, ¬ exits e) :
    TraitsReq (charTraits8 I X) exits :=
  codeUnitTraits_req _ exits hno

/-! ## [char.traits.specializations.char16.t] `struct char_traits<char16_t>` -/

/-- `char_traits<char16_t>`: `char_type` has `2^16` code units, `int_type = uint_least16_t`,
`pos_type = u16streampos`, `state_type = mbstate_t`; `eof()` is an implementation-defined
constant that cannot appear as a valid UTF-16 code unit ([char.traits.specializations.char16.t]/2). -/
structure CharTraitsChar16 where
  /-- `mbstate_t`. -/
  mbstate : MbstateT
  /-- `streamoff` ([iostreams.limits.pos]). -/
  streamoff : Type
  /-- `u16streampos` ([iostream.forward]). -/
  u16streampos : Type
  /-- The implementation-defined `eof()` constant. -/
  eof : Nat
  /-- [char.traits.specializations.char16.t]/2: it cannot appear as a valid
  UTF-16 code unit. -/
  eof_not_utf16 : eof ∉ Utf16CodeUnits
  /-- `X::length` as provided by the implementation. -/
  length : Mem (Fin (2 ^ 16)) → Addr → Option Nat
  /-- Row `X::length(p)` of Table [char.traits.req]. -/
  length_ok : ∀ m p i,
      ((m (p + i)).val = 0 ∧ ∀ j < i, (m (p + j)).val ≠ 0) ↔ length m p = some i

/-- [char.traits.specializations.char16.t]/2: `65536 ≤ eof()`; since
`uint_least16_t` is at least 16 bits wide, this also gives the `eof()` row of
Table [char.traits.req]: `eof()` is no `char16_t` value. -/
theorem CharTraitsChar16.eof_not_char (X : CharTraitsChar16) (c : Fin (2 ^ 16)) : c.val ≠ X.eof := by
  have h := not_utf16_iff.mp X.eof_not_utf16
  omega

/-- [char.traits.typedefs]/1 for `char_traits<char16_t>`. -/
def CharTraitsChar16.intTypeModel (X : CharTraitsChar16) : IntTypeModel (2 ^ 16) where
  n_pos := Nat.two_pow_pos 16
  int_type := Nat
  dec := Nat.decEq
  toInt := fun c => c.val
  injective _ _ h := Fin.ext h
  eof := X.eof
  eof_not_char := X.eof_not_char
  off_type := X.streamoff
  pos_type := X.u16streampos
  state_type := X.mbstate.type
  length := X.length
  length_ok := X.length_ok

/-- `char_traits<char16_t>`. -/
def charTraits16 (X : CharTraitsChar16) : Traits :=
  codeUnitTraits X.intTypeModel

/-- [char.traits.specializations.char16.t]/1: `assign`, `eq`, `lt` are the
built-in `=`, `==`, `<`. -/
theorem charTraits16_assign (X : CharTraitsChar16) (r d : Fin (2 ^ 16)) :
    (charTraits16 X).assign r d = d := rfl

theorem charTraits16_eq (X : CharTraitsChar16) (a b : Fin (2 ^ 16)) :
    ((charTraits16 X).eq a b = true) ↔ a = b := by
  simp [charTraits16, codeUnitTraits, codeUnitEq]

theorem charTraits16_lt (X : CharTraitsChar16) (a b : Fin (2 ^ 16)) :
    ((charTraits16 X).lt a b = true) ↔ a.val < b.val := by
  simp [charTraits16, codeUnitTraits, codeUnitLt]

/-- [char.traits.specializations.char16.t]/2: `eof()` cannot appear as a valid
UTF-16 code unit. -/
theorem charTraits16_eof (X : CharTraitsChar16) :
    (charTraits16 X).eof = X.eof ∧ X.eof ∉ Utf16CodeUnits := ⟨rfl, X.eof_not_utf16⟩

/-- [char.traits.general]/1: `char_traits<char16_t>` meets the requirements. -/
theorem charTraits16_req (X : CharTraitsChar16)
    (exits : TraitsExpr (charTraits16 X) → Prop) (hno : ∀ e, ¬ exits e) :
    TraitsReq (charTraits16 X) exits :=
  codeUnitTraits_req _ exits hno

/-! ## [char.traits.specializations.char32.t] `struct char_traits<char32_t>` -/

/-- `char_traits<char32_t>`: `char_type` has `2^32` code units, `int_type = uint_least32_t`,
`pos_type = u32streampos`, `state_type = mbstate_t`; `eof()` is an implementation-defined
constant that cannot appear as a Unicode code point ([char.traits.specializations.char32.t]/2). -/
structure CharTraitsChar32 where
  /-- `mbstate_t`. -/
  mbstate : MbstateT
  /-- `streamoff` ([iostreams.limits.pos]). -/
  streamoff : Type
  /-- `u32streampos` ([iostream.forward]). -/
  u32streampos : Type
  /-- The implementation-defined `eof()` constant. -/
  eof : Nat
  /-- [char.traits.specializations.char32.t]/2: it cannot appear as a Unicode
  code point. -/
  eof_not_codepoint : ¬ UnicodeCodePoint eof
  /-- `eof()` is not the `to_int_type` of any `char32_t` value (Table
  [char.traits.req], row `X::eof()`). -/
  eof_not_char : ∀ c : Fin (2 ^ 32), c.val ≠ eof
  /-- `X::length` as provided by the implementation. -/
  length : Mem (Fin (2 ^ 32)) → Addr → Option Nat
  /-- Row `X::length(p)` of Table [char.traits.req]. -/
  length_ok : ∀ m p i,
      ((m (p + i)).val = 0 ∧ ∀ j < i, (m (p + j)).val ≠ 0) ↔ length m p = some i

/-- [char.traits.specializations.char32.t]/2: `10FFFF < eof()`. -/
theorem CharTraitsChar32.eof_gt (X : CharTraitsChar32) : 0x10FFFF < X.eof := by
  have h := X.eof_not_codepoint
  simp only [UnicodeCodePoint] at h
  exact Nat.lt_of_not_le h

/-- [char.traits.typedefs]/1 for `char_traits<char32_t>`. -/
def CharTraitsChar32.intTypeModel (X : CharTraitsChar32) : IntTypeModel (2 ^ 32) where
  n_pos := Nat.two_pow_pos 32
  int_type := Nat
  dec := Nat.decEq
  toInt := fun c => c.val
  injective _ _ h := Fin.ext h
  eof := X.eof
  eof_not_char := X.eof_not_char
  off_type := X.streamoff
  pos_type := X.u32streampos
  state_type := X.mbstate.type
  length := X.length
  length_ok := X.length_ok

/-- `char_traits<char32_t>`. -/
def charTraits32 (X : CharTraitsChar32) : Traits :=
  codeUnitTraits X.intTypeModel

/-- [char.traits.specializations.char32.t]/1: `assign`, `eq`, `lt` are the
built-in `=`, `==`, `<`. -/
theorem charTraits32_assign (X : CharTraitsChar32) (r d : Fin (2 ^ 32)) :
    (charTraits32 X).assign r d = d := rfl

theorem charTraits32_eq (X : CharTraitsChar32) (a b : Fin (2 ^ 32)) :
    ((charTraits32 X).eq a b = true) ↔ a = b := by
  simp [charTraits32, codeUnitTraits, codeUnitEq]

theorem charTraits32_lt (X : CharTraitsChar32) (a b : Fin (2 ^ 32)) :
    ((charTraits32 X).lt a b = true) ↔ a.val < b.val := by
  simp [charTraits32, codeUnitTraits, codeUnitLt]

/-- [char.traits.specializations.char32.t]/2: `eof()` cannot appear as a
Unicode code point. -/
theorem charTraits32_eof (X : CharTraitsChar32) :
    (charTraits32 X).eof = X.eof ∧ ¬ UnicodeCodePoint X.eof := ⟨rfl, X.eof_not_codepoint⟩

/-- [char.traits.general]/1: `char_traits<char32_t>` meets the requirements. -/
theorem charTraits32_req (X : CharTraitsChar32)
    (exits : TraitsExpr (charTraits32 X) → Prop) (hno : ∀ e, ¬ exits e) :
    TraitsReq (charTraits32 X) exits :=
  codeUnitTraits_req _ exits hno

/-! ## [char.traits.specializations.wchar.t] `struct char_traits<wchar_t>` -/

/-- `char_traits<wchar_t>`: `char_type` has `2^width(wchar_t)` code units,
`int_type = wint_t`, `pos_type = wstreampos`, `state_type = mbstate_t`;
`eof()` returns `WEOF` ([char.traits.specializations.wchar.t]/2). -/
structure CharTraitsWchar (I : CppStd.Implementation) where
  /-- `mbstate_t`. -/
  mbstate : MbstateT
  /-- `streamoff` ([iostreams.limits.pos]). -/
  streamoff : Type
  /-- `wstreampos` ([iostream.forward]). -/
  wstreampos : Type
  /-- `wint_t` ([cwchar]): the type of `WEOF`. -/
  wint_t : Type
  /-- `WEOF` ([cwchar]). -/
  WEOF : wint_t
  /-- Decidable equality on `wint_t`. -/
  dec : DecidableEq wint_t
  /-- `to_int_type`: the value of a `wchar_t` as a `wint_t`. -/
  toInt : Fin (2 ^ I.width .wcharT) → wint_t
  /-- Distinct `wchar_t` values have distinct `wint_t` values (`wint_t` can
  hold all `wchar_t` values, [cwchar]). -/
  injective : ∀ c d, toInt c = toInt d → c = d
  /-- `WEOF` is not the value of any `wchar_t`. -/
  WEOF_not_char : ∀ c, toInt c ≠ WEOF
  /-- `wchar_t` has at least one value. -/
  wcharWidth_pos : 0 < I.width .wcharT
  /-- `X::length` as provided by the implementation. -/
  length : Mem (Fin (2 ^ I.width .wcharT)) → Addr → Option Nat
  /-- Row `X::length(p)` of Table [char.traits.req]. -/
  length_ok : ∀ m p i,
      ((m (p + i)).val = 0 ∧ ∀ j < i, (m (p + j)).val ≠ 0) ↔ length m p = some i

/-- [char.traits.typedefs]/1 for `char_traits<wchar_t>`. -/
def CharTraitsWchar.intTypeModel (I : CppStd.Implementation) (X : CharTraitsWchar I) :
    IntTypeModel (2 ^ I.width .wcharT) where
  n_pos := Nat.two_pow_pos _
  int_type := X.wint_t
  dec := X.dec
  toInt := X.toInt
  injective := X.injective
  eof := X.WEOF
  eof_not_char := X.WEOF_not_char
  off_type := X.streamoff
  pos_type := X.wstreampos
  state_type := X.mbstate.type
  length := X.length
  length_ok := X.length_ok

/-- `char_traits<wchar_t>`. -/
def wcharTraits (I : CppStd.Implementation) (X : CharTraitsWchar I) : Traits :=
  codeUnitTraits X.intTypeModel

/-- [char.traits.specializations.wchar.t]/1: `assign`, `eq`, `lt` are the
built-in `=`, `==`, `<`. -/
theorem wcharTraits_assign (I : CppStd.Implementation) (X : CharTraitsWchar I)
    (r d : Fin (2 ^ I.width .wcharT)) : (wcharTraits I X).assign r d = d := rfl

theorem wcharTraits_eq (I : CppStd.Implementation) (X : CharTraitsWchar I) (a b : Fin (2 ^ I.width .wcharT)) :
    ((wcharTraits I X).eq a b = true) ↔ a = b := by
  simp [wcharTraits, codeUnitTraits, codeUnitEq]

theorem wcharTraits_lt (I : CppStd.Implementation) (X : CharTraitsWchar I) (a b : Fin (2 ^ I.width .wcharT)) :
    ((wcharTraits I X).lt a b = true) ↔ a.val < b.val := by
  simp [wcharTraits, codeUnitTraits, codeUnitLt]

/-- [char.traits.specializations.wchar.t]/2: `eof()` returns `WEOF`. -/
theorem wcharTraits_eof (I : CppStd.Implementation) (X : CharTraitsWchar I) :
    (wcharTraits I X).eof = X.WEOF := rfl

/-- [char.traits.general]/1: `char_traits<wchar_t>` meets the requirements. -/
theorem wcharTraits_req (I : CppStd.Implementation) (X : CharTraitsWchar I)
    (exits : TraitsExpr (wcharTraits I X) → Prop) (hno : ∀ e, ¬ exits e) :
    TraitsReq (wcharTraits I X) exits :=
  codeUnitTraits_req _ exits hno

/-! ## [char.traits.specializations.general] -/

/-- The `comparison_category` of every specialization ([cmp.categories]). -/
inductive ComparisonCategory where
  /-- `std::strong_ordering` -/
  | strongOrdering
  /-- `std::weak_ordering` -/
  | weakOrdering
  deriving Repr, DecidableEq, Inhabited

/-- Every specialization has `comparison_category = strong_ordering`. -/
def allComparisonCategories : CharTraitsSpecialization → ComparisonCategory :=
  fun _ => .strongOrdering

/-- [char.traits.specializations.general]/1: the header `<string>` defines five
specializations of `char_traits`: `char`, `char8_t`, `char16_t`, `char32_t`
and `wchar_t`, each with `comparison_category = strong_ordering`. -/
theorem specializations_count :
    CharTraitsSpecialization.all.length = 5 ∧
      CharTraitsSpecialization.all.map allComparisonCategories =
        List.replicate 5 ComparisonCategory.strongOrdering := by
  decide

/-! ## [char.traits.general]/1: the specializations and the requirements -/

/-- The five specializations of `char_traits` together. -/
structure SpecializationSet (I : CppStd.Implementation) where
  /-- `char_traits<char>`. -/
  char : CharTraitsChar I
  /-- `char_traits<char8_t>`. -/
  char8 : CharTraitsChar8 I
  /-- `char_traits<char16_t>`. -/
  char16 : CharTraitsChar16
  /-- `char_traits<char32_t>`. -/
  char32 : CharTraitsChar32
  /-- `char_traits<wchar_t>`. -/
  wchar : CharTraitsWchar I

/-- The `traits` object of each specialization. -/
def SpecializationSet.traits (I : CppStd.Implementation) (S : SpecializationSet I) :
    CharTraitsSpecialization → Traits
  | .char => charTraits I S.char
  | .char8T => charTraits8 I S.char8
  | .char16T => charTraits16 S.char16
  | .char32T => charTraits32 S.char32
  | .wcharT => wcharTraits I S.wchar

/-- [char.traits.general]/1: `char_traits<charT>` is a class template and the
five specializations meet the character traits requirements. -/
theorem specializations_meet_requirements (I : CppStd.Implementation) (S : SpecializationSet I)
    (exits : ∀ T : Traits, TraitsExpr T → Prop) (hno : ∀ T e, ¬ exits T e)
    (sp : CharTraitsSpecialization) : TraitsReq (S.traits I sp) (exits _) := by
  cases sp with
  | char => exact charTraits_char_req I S.char _ (hno _)
  | char8T => exact charTraits8_req I S.char8 _ (hno _)
  | char16T => exact charTraits16_req S.char16 _ (hno _)
  | char32T => exact charTraits32_req S.char32 _ (hno _)
  | wcharT => exact wcharTraits_req I S.wchar _ (hno _)

end CppStd.Strings.Part01
