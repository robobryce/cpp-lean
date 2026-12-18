import CppStd.Utilities.Part06.Bitset

/-!
# [bitset.syn], [bitset.hash], [bitset.operators]

The synopsis of `<bitset>`, hash support, and the non-member operators,
including stream extraction and insertion.
-/

namespace CppStd.Utilities.Part06

/-! ## [bitset.syn] and the class synopsis of [template.bitset.general] -/

/-- [bitset.syn]: A declaration of a synopsis: its declarator as written in the draft and
the properties the synopsis states for it. -/
structure SynopsisDecl where
  name : String
  /-- declared `constexpr` -/
  isConstexpr : Bool
  /-- declared `noexcept` -/
  isNoexcept : Bool
  /-- `const`-qualified member function -/
  isConst : Bool := false
  deriving Repr, DecidableEq

/-- [bitset.syn]/1: the header `<bitset>` defines a class template and several
related functions; these are the related (non-member) functions of the
synopsis. -/
def bitsetHeaderFunctions : List SynopsisDecl := [
  { name := "operator&(const bitset<N>&, const bitset<N>&)", isConstexpr := true, isNoexcept := true },
  { name := "operator|(const bitset<N>&, const bitset<N>&)", isConstexpr := true, isNoexcept := true },
  { name := "operator^(const bitset<N>&, const bitset<N>&)", isConstexpr := true, isNoexcept := true },
  { name := "operator>>(basic_istream<charT, traits>&, bitset<N>&)", isConstexpr := false, isNoexcept := false },
  { name := "operator<<(basic_ostream<charT, traits>&, const bitset<N>&)", isConstexpr := false, isNoexcept := false }]

/-- [template.bitset.general], class synopsis: the member functions of
`bitset<N>` with their `constexpr`, `noexcept` and `const` properties. The
members that are not `noexcept` are exactly those with a *Throws* element or a
hardened precondition, and the string constructors and `to_string`. -/
def bitsetMembers : List SynopsisDecl := [
  { name := "bitset()", isConstexpr := true, isNoexcept := true },
  { name := "bitset(unsigned long long)", isConstexpr := true, isNoexcept := true },
  { name := "bitset(const basic_string&, pos, n, zero, one)", isConstexpr := true, isNoexcept := false },
  { name := "bitset(basic_string_view, pos, n, zero, one)", isConstexpr := true, isNoexcept := false },
  { name := "bitset(const charT*, n, zero, one)", isConstexpr := true, isNoexcept := false },
  { name := "operator&=(const bitset&)", isConstexpr := true, isNoexcept := true },
  { name := "operator|=(const bitset&)", isConstexpr := true, isNoexcept := true },
  { name := "operator^=(const bitset&)", isConstexpr := true, isNoexcept := true },
  { name := "operator<<=(size_t)", isConstexpr := true, isNoexcept := true },
  { name := "operator>>=(size_t)", isConstexpr := true, isNoexcept := true },
  { name := "operator<<(size_t)", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "operator>>(size_t)", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "set()", isConstexpr := true, isNoexcept := true },
  { name := "set(size_t, bool)", isConstexpr := true, isNoexcept := false },
  { name := "reset()", isConstexpr := true, isNoexcept := true },
  { name := "reset(size_t)", isConstexpr := true, isNoexcept := false },
  { name := "operator~()", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "flip()", isConstexpr := true, isNoexcept := true },
  { name := "flip(size_t)", isConstexpr := true, isNoexcept := false },
  { name := "operator[](size_t) const", isConstexpr := true, isNoexcept := false, isConst := true },
  { name := "operator[](size_t)", isConstexpr := true, isNoexcept := false },
  { name := "to_ulong()", isConstexpr := true, isNoexcept := false, isConst := true },
  { name := "to_ullong()", isConstexpr := true, isNoexcept := false, isConst := true },
  { name := "to_string(zero, one)", isConstexpr := true, isNoexcept := false, isConst := true },
  { name := "count()", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "size()", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "operator==(const bitset&)", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "test(size_t)", isConstexpr := true, isNoexcept := false, isConst := true },
  { name := "all()", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "any()", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "none()", isConstexpr := true, isNoexcept := true, isConst := true }]

/-- [template.bitset.general], class synopsis: the members of
`bitset::reference` and its friend `swap` overloads. -/
def bitsetReferenceMembers : List SynopsisDecl := [
  { name := "reference(const reference&)", isConstexpr := true, isNoexcept := true },
  { name := "~reference()", isConstexpr := true, isNoexcept := false },
  { name := "operator=(bool)", isConstexpr := true, isNoexcept := true },
  { name := "operator=(const reference&)", isConstexpr := true, isNoexcept := true },
  { name := "operator=(bool) const", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "operator bool()", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "operator~()", isConstexpr := true, isNoexcept := true, isConst := true },
  { name := "flip()", isConstexpr := true, isNoexcept := true },
  { name := "swap(reference, reference)", isConstexpr := true, isNoexcept := true },
  { name := "swap(reference, bool&)", isConstexpr := true, isNoexcept := true },
  { name := "swap(bool&, reference)", isConstexpr := true, isNoexcept := true }]

-- every member of `bitset` and of `bitset::reference` is constexpr
#guard bitsetMembers.all (·.isConstexpr) && bitsetReferenceMembers.all (·.isConstexpr)
#guard bitsetMembers.length = 31
#guard (bitsetMembers.filter (!·.isNoexcept)).length = 12

namespace Bitset

variable {N : Nat}

/-! ## [bitset.hash] -/

/-- [bitset.hash]/1 with [unord.hash]: an *enabled* specialization of `hash`
for a key type with equality `eq`: a function object whose call returns a
`size_t` (`sizeBits` value bits), does not throw (it is a total function), and
whose value depends only on its argument, so that keys that compare equal have
equal hash values ([hash.requirements]). -/
structure EnabledHash (Key : Type) (eq : Key → Key → Bool) (sizeBits : Nat) where
  hash : Key → Nat
  hash_lt : ∀ k, hash k < 2 ^ sizeBits
  hash_eq : ∀ a b, eq a b = true → hash a = hash b

/-- [bitset.hash]/1: the specialization `hash<bitset<N>>` is enabled. Which
function it computes is left to the implementation: any value of this type. -/
abbrev BitsetHash (N sizeBits : Nat) := EnabledHash (Bitset N) Bitset.eq sizeBits

/-- [bitset.hash]/1: an enabled `hash<bitset<N>>` exists for every `N` and
every width of `size_t`. -/
def BitsetHash.witness (N sizeBits : Nat) : BitsetHash N sizeBits where
  hash b := b.toNat % 2 ^ sizeBits
  hash_lt _ := Nat.mod_lt _ (Nat.pow_pos (by omega))
  hash_eq a b h := by rw [(eq_iff a b).mp h]

/-! ## [bitset.operators] -/

/-- [bitset.operators]/1: `operator&(lhs, rhs)` returns
`bitset<N>(lhs) &= rhs`: the copy of `lhs` has the value of `lhs`. -/
def opAnd (lhs rhs : Bitset N) : Bitset N := lhs.and rhs

/-- [bitset.operators]/2: `operator|(lhs, rhs)` returns
`bitset<N>(lhs) |= rhs`. -/
def opOr (lhs rhs : Bitset N) : Bitset N := lhs.or rhs

/-- [bitset.operators]/3: `operator^(lhs, rhs)` returns
`bitset<N>(lhs) ^= rhs`. -/
def opXor (lhs rhs : Bitset N) : Bitset N := lhs.xor rhs

/-- [bitset.operators]/1: `&` is commutative. -/
theorem opAnd_comm (a b : Bitset N) : opAnd a b = opAnd b a := by
  apply ext; intro i _; simp [opAnd, get_and, Bool.and_comm]

/-- [bitset.operators]/2: `|` is commutative. -/
theorem opOr_comm (a b : Bitset N) : opOr a b = opOr b a := by
  apply ext; intro i _; simp [opOr, get_or, Bool.or_comm]

/-- [bitset.operators]/3: `^` is commutative. -/
theorem opXor_comm (a b : Bitset N) : opXor a b = opXor b a := by
  apply ext; intro i _; simp [opXor, get_xor, Bool.xor_comm]

/-- [bitset.operators]/3: `x ^ x` has no bit set. -/
theorem opXor_self (a : Bitset N) : opXor a a = zero := by
  apply ext; intro i _; simp [opXor, get_xor, get_zero]

/-- [bitset.operators]/1–2 with [bitset.members]/23: De Morgan's law
`~(a & b) == ~a | ~b`. -/
theorem not_opAnd (a b : Bitset N) : (opAnd a b).not = opOr a.not b.not := by
  apply ext; intro i hi
  have hn : ∀ c : Bitset N, c.not = c.flipAll := fun _ => rfl
  simp only [hn, opAnd, opOr, get_flipAll _ hi, get_and, get_or]
  cases a.get i <;> cases b.get i <;> rfl

/-- [bitset.operators]/5: characters are extracted and stored until `N`
characters have been extracted and stored, end-of-file occurs on the input
sequence, or the next input character is neither `is.widen('0')` nor
`is.widen('1')` (in which case it is not extracted). Returns the stored
characters and the remaining input sequence. -/
def extractChars {C : Type} (isBit : C → Bool) : Nat → List C → List C × List C
  | 0, cs => ([], cs)
  | _ + 1, [] => ([], [])
  | n + 1, c :: cs =>
    if isBit c then
      let r := extractChars isBit n cs
      (c :: r.1, r.2)
    else ([], c :: cs)

/-- [bitset.operators]/5: extraction only splits the input sequence. -/
theorem extractChars_append {C : Type} (isBit : C → Bool) (n : Nat) (cs : List C) :
    (extractChars isBit n cs).1 ++ (extractChars isBit n cs).2 = cs := by
  induction n generalizing cs with
  | zero => simp [extractChars]
  | succ n ih =>
    cases cs with
    | nil => simp [extractChars]
    | cons c cs =>
      simp only [extractChars]
      split
      · simp [ih]
      · simp

/-- [bitset.operators]/5: at most `N` characters are extracted. -/
theorem extractChars_length_le {C : Type} (isBit : C → Bool) (n : Nat) (cs : List C) :
    (extractChars isBit n cs).1.length ≤ n := by
  induction n generalizing cs with
  | zero => simp [extractChars]
  | succ n ih =>
    cases cs with
    | nil => simp [extractChars]
    | cons c cs =>
      simp only [extractChars]
      split
      · have := ih cs; simp; omega
      · simp

/-- [bitset.operators]/5: every stored character is `is.widen('0')` or
`is.widen('1')`. -/
theorem extractChars_all {C : Type} (isBit : C → Bool) (n : Nat) (cs : List C) :
    (extractChars isBit n cs).1.all isBit = true := by
  induction n generalizing cs with
  | zero => simp [extractChars]
  | succ n ih =>
    cases cs with
    | nil => simp [extractChars]
    | cons c cs =>
      simp only [extractChars]
      split
      · rename_i h; simp only [List.all_cons, h, ih cs, Bool.and_self]
      · simp

/-- [bitset.operators]: The observable result of `operator>>(is, x)`. -/
structure ExtractResult (N : Nat) (C : Type) where
  /-- the remaining input sequence -/
  rest : List C
  /-- the temporary `str` -/
  str : List C
  /-- `ios_base::failbit` is set in the local error state -/
  failbit : Bool
  /-- `ios_base::eofbit` is set in the local error state -/
  eofbit : Bool
  /-- the outcome of `x = bitset<N>(str)`: the new value of `x`, or the
  exception thrown by the constructor; `none` if the expression is not
  evaluated because the sentry failed -/
  assigned : Option (Result (Bitset N))

/-- [bitset.operators]/4–7: `operator>>(is, x)`.

* /4: it is a formatted input function ([istream.formatted]): it first
  constructs a sentry; `sentry input` is the input sequence after the sentry
  (whitespace skipped according to the stream's flags), or `none` if the
  sentry fails, in which case nothing is extracted and `failbit` is set.
* /5: up to `N` characters are extracted (see `extractChars`), comparing with
  `widen0 = is.widen('0')` and `widen1 = is.widen('1')`, stored in `str`, and
  `x = bitset<N>(str)` is evaluated — the constructor's default arguments are
  `lit0 = charT('0')` and `lit1 = charT('1')`.
* /6: if `N > 0` and no characters are stored, `failbit` is set.
* End-of-file on the input sequence before `N` characters were stored sets
  `eofbit` ([istream.formatted]).
* /7: the function returns `is`; the stream is represented by the remaining
  input and the error state. -/
def extract {C : Type} (N : Nat) (eq : C → C → Bool) (sentry : List C → Option (List C))
    (widen0 widen1 lit0 lit1 : C) (input : List C) : ExtractResult N C :=
  match sentry input with
  | Option.none =>
    { rest := input, str := [], failbit := true, eofbit := false, assigned := Option.none }
  | some input' =>
    let r := extractChars (fun c => eq c widen0 || eq c widen1) N input'
    { rest := r.2
      str := r.1
      failbit := decide (N > 0) && r.1.isEmpty
      eofbit := decide (r.1.length < N) && r.2.isEmpty
      assigned := some (ofString eq r.1 0 Option.none lit0 lit1) }

/-- [bitset.operators]/5: when `is.widen('0')` and `is.widen('1')` are
`charT('0')` and `charT('1')`, the constructor call `bitset<N>(str)` does not
throw. -/
theorem extract_assigned_ok {C : Type} (N : Nat) (eq : C → C → Bool)
    (sentry : List C → Option (List C)) (w0 w1 : C) (input input' : List C)
    (hs : sentry input = some input') :
    ∃ b, (extract N eq sentry w0 w1 w0 w1 input).assigned = some (.ok b) := by
  simp only [extract, hs]
  have hall := extractChars_all (fun c => eq c w0 || eq c w1) N input'
  simp only [ofString, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.drop_zero]
  rw [List.take_of_length_le (Nat.le_refl _), hall]
  exact ⟨_, rfl⟩

/-- [bitset.operators]/8: `operator<<(os, x)` returns
`os << x.to_string(widen('0'), widen('1'))`, where `widen` is that of the
`ctype<charT>` facet of `os.getloc()`. `insertString` is the string inserter
of [string.io] / [ostream.formatted] acting on the stream state `S`. -/
def insert {S C : Type} (insertString : S → List C → S) (widen : Char → C) (os : S)
    (x : Bitset N) : S :=
  insertString os (x.toString (widen '0') (widen '1'))

/-! ### Examples -/

/-- [bitset.operators]: A sentry that always succeeds and skips nothing. -/
def noSkip {C : Type} : List C → Option (List C) := some

/-- [bitset.operators]: A sentry skipping leading blanks (`skipws`). -/
def skipBlanks : List Char → Option (List Char) := fun cs => some (cs.dropWhile (· == ' '))

#guard (extract 4 (· == ·) noSkip '0' '1' '0' '1' "10112".toList).str = "1011".toList
#guard (extract 4 (· == ·) noSkip '0' '1' '0' '1' "10112".toList).rest = "2".toList
#guard (extract 4 (· == ·) noSkip '0' '1' '0' '1' "10112".toList).assigned
  = some (.ok (ofULLong 64 0b1011))
#guard (extract 8 (· == ·) noSkip '0' '1' '0' '1' "101".toList).eofbit
#guard !(extract 8 (· == ·) noSkip '0' '1' '0' '1' "101".toList).failbit
#guard (extract 8 (· == ·) noSkip '0' '1' '0' '1' "101".toList).assigned
  = some (.ok (ofULLong 64 0b101))
#guard (extract 8 (· == ·) noSkip '0' '1' '0' '1' "x101".toList).failbit
#guard (extract 8 (· == ·) noSkip '0' '1' '0' '1' "x101".toList).rest = "x101".toList
#guard !(extract 0 (· == ·) noSkip '0' '1' '0' '1' "x101".toList).failbit
#guard (extract 8 (· == ·) skipBlanks '0' '1' '0' '1' "  11 0".toList).assigned
  = some (.ok (ofULLong 64 0b11))
-- a locale whose widen('0') differs from charT('0'): the constructor throws
#guard (extract 4 (· == ·) noSkip 'o' 'i' '0' '1' "oioi".toList).assigned
  = some (.throws .invalidArgument)
#guard insert (fun (os : List Char) s => os ++ s) id "x=".toList (ofULLong 64 0b0110 : Bitset 4)
  = "x=0110".toList
#guard (opAnd (ofULLong 64 0b1100 : Bitset 4) (ofULLong 64 0b1010)).toNat = 0b1000
#guard (opOr (ofULLong 64 0b1100 : Bitset 4) (ofULLong 64 0b1010)).toNat = 0b1110
#guard (opXor (ofULLong 64 0b1100 : Bitset 4) (ofULLong 64 0b1010)).toNat = 0b0110

end Bitset

end CppStd.Utilities.Part06
