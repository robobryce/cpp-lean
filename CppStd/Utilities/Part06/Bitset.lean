import CppStd.Core

/-!
# [bitset] Bitsets — abstract state, constructors and members

`bitset<N>` is modelled as a sequence of exactly `N` bits. Every member of
[template.bitset] is given as a function on that state; members that the
draft specifies to throw return a `Result`.
-/

namespace CppStd.Utilities.Part06

/-! ## [template.bitset.general] -/

/-- [template.bitset.general]/13: the three kinds of errors that the functions
of [template.bitset] can report. -/
inductive BitsetError where
  /-- an *invalid-argument* error -/
  | invalidArgument
  /-- an *out-of-range* error -/
  | outOfRange
  /-- an *overflow* error -/
  | overflow
  deriving Repr, DecidableEq, Inhabited

/-- The exception classes of [std.exceptions] that [template.bitset.general]/13
refers to ([invalid.argument], [out.of.range], [overflow.error]). -/
inductive StdException where
  | invalid_argument
  | out_of_range
  | overflow_error
  deriving Repr, DecidableEq, Inhabited

/-- [template.bitset.general]/13: each kind of error is associated with a
distinct exception type. -/
def BitsetError.exception : BitsetError → StdException
  | .invalidArgument => .invalid_argument
  | .outOfRange => .out_of_range
  | .overflow => .overflow_error

/-- [template.bitset.general]/13: the association of errors with exception
types is one-to-one ("each associated with a distinct exception"). -/
theorem BitsetError.exception_injective {a b : BitsetError}
    (h : a.exception = b.exception) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Outcome of a [template.bitset] function that may report one of the errors
of [template.bitset.general]/13 by throwing. -/
inductive Result (α : Type) where
  | ok (value : α)
  | throws (e : BitsetError)
  deriving Repr, DecidableEq

/-- [template.bitset.general]/1: an object of type `bitset<N>` stores a
sequence consisting of a fixed number of bits, `N`. Bit position `pos` is
element `pos` of `bits`; `true` is the value one (set), `false` the value zero
(reset) ([template.bitset.general]/2). -/
structure Bitset (N : Nat) where
  bits : Vector Bool N
  deriving DecidableEq, Repr

namespace Bitset

variable {N : Nat}

/-- [template.bitset.general]/2: the value of the bit at the non-negative
position `pos`. Positions `≥ N` do not denote a bit and read as zero. -/
def get (b : Bitset N) (pos : Nat) : Bool :=
  if h : pos < N then b.bits[pos] else false

/-- [template.bitset.general]: The bitset whose bit at each valid position `pos` is `f pos`. -/
def ofFn (f : Nat → Bool) : Bitset N := ⟨Vector.ofFn fun i : Fin N => f i⟩

/-- [template.bitset.general]: Characterization of `ofFn` at valid positions. -/
@[simp] theorem get_ofFn (f : Nat → Bool) {i : Nat} (h : i < N) :
    (ofFn f : Bitset N).get i = f i := by
  simp [get, ofFn, h]

/-- [template.bitset.general]/1: there are no bits at positions `≥ N`. -/
theorem get_of_ge (b : Bitset N) {i : Nat} (h : N ≤ i) : b.get i = false := by
  simp [get, Nat.not_lt.mpr h]

/-- [template.bitset.general]/1: a `bitset<N>` is determined by its `N` bits. -/
theorem ext {a b : Bitset N} (h : ∀ i, i < N → a.get i = b.get i) : a = b := by
  cases a with | mk va => cases b with | mk vb =>
  congr 1
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [get, hi] using this

/-- [template.bitset.general]/2: to *toggle* a bit is to change the value zero
to one, or the value one to zero. -/
def toggle (bit : Bool) : Bool := !bit

/-- [template.bitset.general]/2: toggling twice restores the bit. -/
theorem toggle_toggle (bit : Bool) : toggle (toggle bit) = bit := by
  cases bit <;> rfl

/-- [template.bitset.general]/2: bit position `pos` corresponds to the *bit
value* `1 << pos`. -/
def bitValue (pos : Nat) : Nat := 1 <<< pos

/-- [template.bitset.general]/2: `1 << pos` is `2^pos`. -/
theorem bitValue_eq (pos : Nat) : bitValue pos = 2 ^ pos := by
  simp [bitValue, Nat.shiftLeft_eq]

/-- [template.bitset.general]/2: the sum of the bit values of the set bits
among positions `0 .. n-1` of `f`. -/
def bitSum (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitSum f n + (if f n then bitValue n else 0)

/-- [template.bitset.general]/2: the integral value corresponding to the bits
of a bitset is the sum of their bit values. -/
def toNat (b : Bitset N) : Nat := bitSum b.get N

/-- [template.bitset.general]: The sum of the bit values of `n` bits is below `2^n`. -/
theorem bitSum_lt (f : Nat → Bool) (n : Nat) : bitSum f n < 2 ^ n := by
  induction n with
  | zero => simp [bitSum]
  | succ n ih =>
    simp only [bitSum, bitValue_eq, Nat.pow_succ]
    split <;> omega

/-- [template.bitset.general]/2: binary digit `i` of the integral value is
bit `i`. -/
theorem testBit_bitSum (f : Nat → Bool) (n i : Nat) :
    (bitSum f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bitSum]
  | succ n ih =>
    simp only [bitSum, bitValue_eq]
    have hlt := bitSum_lt f n
    rcases Nat.lt_trichotomy i n with h | h | h
    · by_cases hf : f n
      · simp only [hf, ite_true]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, ih]
        simp [h, Nat.lt_succ_of_lt h]
      · simp only [hf, Bool.false_eq_true, ite_false, Nat.add_zero, ih]
        simp [h, Nat.lt_succ_of_lt h]
    · subst h
      by_cases hf : f i
      · simp only [hf, ite_true]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp
      · simp only [hf, Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [Nat.testBit_lt_two_pow hlt]
        simp
    · have hpow : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
      have hs : bitSum f n + (if f n then 2 ^ n else 0) < 2 ^ i := by
        have : bitSum f n + (if f n then 2 ^ n else 0) < 2 ^ (n + 1) := by
          rw [Nat.pow_succ]; split <;> omega
        omega
      rw [Nat.testBit_lt_two_pow hs]
      have : ¬ i < n + 1 := by omega
      simp [this]

/-- [template.bitset.general]/2: the integral value of a `bitset<N>` is below
`2^N`. -/
theorem toNat_lt (b : Bitset N) : b.toNat < 2 ^ N := bitSum_lt _ _

/-- [template.bitset.general]/2: binary digit `i` of the integral value of a
bitset is its bit `i`. -/
theorem testBit_toNat (b : Bitset N) (i : Nat) : b.toNat.testBit i = b.get i := by
  rw [toNat, testBit_bitSum]
  by_cases h : i < N
  · simp [h]
  · simp [h, get_of_ge b (Nat.not_lt.mp h)]

/-- [template.bitset.general]/2: the conversion from a bitset to its integral
value is injective. -/
theorem toNat_injective {a b : Bitset N} (h : a.toNat = b.toNat) : a = b := by
  apply ext
  intro i _
  rw [← testBit_toNat, ← testBit_toNat, h]

/-! ### `bitset::reference` -/

/-- [template.bitset.general]/3: `reference` simulates a reference to a single
bit in the sequence: it designates a `bitset<N>` object (`obj`) and a valid
position in it. -/
structure Reference (N : Nat) where
  /-- identity of the bitset object referred into -/
  obj : Nat
  pos : Fin N
  deriving DecidableEq, Repr

/-- [template.bitset.general]: The `bitset<N>` objects of a program, by identity; `reference` members act
on this state. -/
abbrev Store (N : Nat) := Nat → Bitset N

/-- [bitset.members]: Replace bit `pos` (a valid position) by `val`. -/
def setBit (b : Bitset N) (pos : Nat) (val : Bool) : Bitset N :=
  ofFn fun i => if i = pos then val else b.get i

/-- [bitset.members]: Characterization of `setBit`. -/
theorem get_setBit (b : Bitset N) (pos : Nat) (val : Bool) {i : Nat} (h : i < N) :
    (b.setBit pos val).get i = if i = pos then val else b.get i := by
  simp [setBit, h]

namespace Reference

/-- [template.bitset.general]/4: `reference(const reference& x)` initializes
`*this` to refer to the same bit as `x`. -/
def copy (x : Reference N) : Reference N := x

/-- [template.bitset.general]/8: `operator bool()` returns `true` if the value
of the bit referred to by `*this` is one, `false` otherwise. -/
def read (s : Store N) (r : Reference N) : Bool := (s r.obj).get r.pos

/-- [template.bitset.general]/4: a copy refers to the same bit, so it reads
the same value in every state. -/
theorem read_copy (s : Store N) (x : Reference N) : read s x.copy = read s x := rfl

/-- [template.bitset.general]/5: `~reference()` has no effects. -/
def destroy (s : Store N) (_r : Reference N) : Store N := s

/-- [template.bitset.general]/6–7: `operator=(bool x)` sets the bit referred to
by `*this` if `x` is `true` and clears it otherwise; it returns `*this`, so the
only observable result is the new state. -/
def assign (s : Store N) (r : Reference N) (x : Bool) : Store N :=
  fun o => if o = r.obj then (s o).setBit r.pos x else s o

/-- [template.bitset.general]/6–7: `operator=(const reference& x)` sets or
clears the bit according to `bool(x)`. -/
def assignRef (s : Store N) (r x : Reference N) : Store N := assign s r (read s x)

/-- [template.bitset.general]/9: `operator~()` returns `!bool(*this)`. -/
def not (s : Store N) (r : Reference N) : Bool := !read s r

/-- [template.bitset.general]/11–12: `flip()` is equivalent to
`*this = !*this`. -/
def flip (s : Store N) (r : Reference N) : Store N := assign s r (!read s r)

/-- [template.bitset.general]/10: `swap(reference x, reference y)`, as if by
`bool b = x; x = y; y = b;`. -/
def swap (s : Store N) (x y : Reference N) : Store N :=
  let b := read s x
  let s₁ := assignRef s x y
  assign s₁ y b

/-- [template.bitset.general]/10: `swap(reference x, bool& y)`, as if by
`bool b = x; x = y; y = b;`. Returns the new state and the new value of `y`. -/
def swapBool (s : Store N) (x : Reference N) (y : Bool) : Store N × Bool :=
  let b := read s x
  (assign s x y, b)

/-- [template.bitset.general]/10: `swap(bool& x, reference y)`, as if by
`bool b = x; x = y; y = b;`. Returns the new value of `x` and the new state. -/
def boolSwap (s : Store N) (x : Bool) (y : Reference N) : Bool × Store N :=
  let b := x
  (read s y, assign s y b)

/-- [template.bitset.general]/6: reading any reference after an assignment
through `r`: the bit referred to by `r` has the assigned value, all other bits
are unchanged. -/
theorem read_assign (s : Store N) (r r' : Reference N) (x : Bool) :
    read (assign s r x) r' = if r' = r then x else read s r' := by
  cases r with | mk ro rp => cases r' with | mk o p =>
  simp only [read, assign, Reference.mk.injEq]
  by_cases ho : o = ro
  · subst ho
    simp only [ite_true, true_and]
    rw [get_setBit _ _ _ p.isLt]
    by_cases hp : p = rp
    · simp [hp]
    · have : (p : Nat) ≠ rp := fun h => hp (Fin.ext h)
      simp [hp, this]
  · simp [ho]

/-- [template.bitset.general]/10: `swap` exchanges the values denoted by `x`
and `y`: afterwards `x` denotes the old value of `y`. -/
theorem read_swap_left (s : Store N) (x y : Reference N) :
    read (swap s x y) x = read s y := by
  simp only [swap, assignRef, read_assign]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-- [template.bitset.general]/10: `swap` exchanges the values denoted by `x`
and `y`: afterwards `y` denotes the old value of `x`. -/
theorem read_swap_right (s : Store N) (x y : Reference N) :
    read (swap s x y) y = read s x := by
  simp [swap, read_assign]

/-- [template.bitset.general]/10: `swap` leaves every other bit unchanged. -/
theorem read_swap_other (s : Store N) (x y r : Reference N) (hx : r ≠ x) (hy : r ≠ y) :
    read (swap s x y) r = read s r := by
  simp [swap, assignRef, read_assign, hx, hy]

/-- [template.bitset.general]/11: after `flip()` the bit has the toggled
value. -/
theorem read_flip (s : Store N) (r : Reference N) :
    read (flip s r) r = toggle (read s r) := by
  simp [flip, read_assign, toggle]

end Reference

/-! ## [bitset.cons] -/

/-- [bitset.cons]/1: `bitset()` initializes all bits to zero. -/
def zero : Bitset N := ofFn fun _ => false

/-- [bitset.cons]/1: every bit of a default-constructed bitset is zero. -/
theorem get_zero (i : Nat) : (zero : Bitset N).get i = false := by
  by_cases h : i < N
  · simp [zero, h]
  · exact get_of_ge _ (Nat.not_lt.mp h)

/-- [bitset.cons]/2: `bitset(unsigned long long val)` initializes the first
`M` bit positions to the corresponding bit values in `val`, where `M` is the
smaller of `N` and the number of bits in the value representation of
`unsigned long long` (`ullBits`); if `M < N` the remaining positions are
zero. -/
def ofULLong (ullBits : Nat) (val : Nat) : Bitset N :=
  ofFn fun i => decide (i < min N ullBits) && val.testBit i

/-- [bitset.cons]/2 with the number of value bits of `unsigned long long`
taken from the implementation ([basic.fundamental]). -/
def ofULLongImpl (I : Implementation) (val : Nat) : Bitset N :=
  ofULLong (I.width .unsignedLongLong) val

/-- [bitset.cons]/2: when `val` is a value of `unsigned long long`, the
constructed bitset has integral value `val mod 2^N`. -/
theorem toNat_ofULLong (ullBits val : Nat) (hval : val < 2 ^ ullBits) :
    (ofULLong ullBits val : Bitset N).toNat = val % 2 ^ N := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_toNat, Nat.testBit_mod_two_pow]
  by_cases h : i < N
  · rw [ofULLong, get_ofFn _ h]
    by_cases hu : i < ullBits
    · have : i < min N ullBits := by omega
      simp [h, this]
    · have : val < 2 ^ i :=
        Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hu))
      simp [Nat.testBit_lt_two_pow this]
  · simp [h, get_of_ge _ (Nat.not_lt.mp h)]

/-- [bitset.cons]/2 and [template.bitset.general]/2: constructing from the
integral value of a bitset that fits `unsigned long long` gives the bitset
back. -/
theorem ofULLong_toNat (ullBits : Nat) (b : Bitset N) (h : N ≤ ullBits) :
    ofULLong ullBits b.toNat = b := by
  apply ext
  intro i hi
  rw [ofULLong, get_ofFn _ hi, testBit_toNat]
  have : i < min N ullBits := by omega
  simp [this]

/-- [bitset.cons]/3–7: the constructors from `basic_string` and
`basic_string_view`. `eq` is `traits::eq` (/6); `n = none` is `npos`.

* /7: throws `out_of_range` if `pos > str.size()`;
* /3: `rlen` is the smaller of `n` and `str.size() - pos`;
* /7: throws `invalid_argument` if any of the `rlen` characters beginning at
  `pos` is other than `zero` or `one`;
* /3–5: `M` is the smaller of `N` and `rlen`; character position
  `pos + M - 1 - i` gives bit `i` for `i < M` (zero iff the character is
  `zero`); the remaining bits are zero. -/
def ofString {C : Type} (eq : C → C → Bool) (str : List C) (pos : Nat) (n : Option Nat)
    (zero one : C) : Result (Bitset N) :=
  if str.length < pos then .throws .outOfRange
  else
    let rlen := match n with
      | none => str.length - pos
      | some n => min n (str.length - pos)
    let sub := (str.drop pos).take rlen
    if sub.all (fun c => eq c zero || eq c one) then
      let M := min N rlen
      .ok (ofFn fun i =>
        decide (i < M) && match sub[M - 1 - i]? with
          | some c => !eq c zero
          | none => false)
    else .throws .invalidArgument

/-- [bitset.cons]/8: the constraints of the constructor from `const charT*`,
as the values of the type traits of `charT` ([meta.unary.cat],
[meta.unary.prop]). -/
structure CharTypeTraits where
  isArray : Bool
  isTriviallyCopyable : Bool
  isStandardLayout : Bool
  isTriviallyDefaultConstructible : Bool
  deriving Repr, DecidableEq

/-- [bitset.cons]/8: the constructor from `const charT*` participates in
overload resolution only if `is_array_v<charT>` is `false` and `charT` is
trivially copyable, standard-layout and trivially default constructible. -/
def CharTypeTraits.ptrCtorConstraints (t : CharTypeTraits) : Bool :=
  !t.isArray && t.isTriviallyCopyable && t.isStandardLayout && t.isTriviallyDefaultConstructible

/-- [bitset.cons]/9: `bitset(const charT* str, n, zero, one)`, as if by
`bitset(n == npos ? basic_string_view<charT>(str) : basic_string_view<charT>(str, n), 0, n, zero, one)`.
`buf` is the array `str` points into and `isNul` recognizes `charT()`:
`basic_string_view<charT>(str)` is the characters before the first null
([string.view.cons]), `basic_string_view<charT>(str, n)` the first `n`. -/
def ofCStr {C : Type} (eq : C → C → Bool) (isNul : C → Bool) (buf : List C) (n : Option Nat)
    (zero one : C) : Result (Bitset N) :=
  let sv := match n with
    | none => buf.takeWhile (fun c => !isNul c)
    | some n => buf.take n
  ofString eq sv 0 n zero one

/-! ## [bitset.members] -/

/-- [bitset.members]/1–2: `operator&=` clears each bit for which the
corresponding bit in `rhs` is clear and leaves all other bits unchanged. The
returned `*this` is the new state. -/
def and (b rhs : Bitset N) : Bitset N := ofFn fun i => if rhs.get i then b.get i else false

/-- [bitset.members]/3–4: `operator|=` sets each bit for which the
corresponding bit in `rhs` is set and leaves all other bits unchanged. -/
def or (b rhs : Bitset N) : Bitset N := ofFn fun i => if rhs.get i then true else b.get i

/-- [bitset.members]/5–6: `operator^=` toggles each bit for which the
corresponding bit in `rhs` is set and leaves all other bits unchanged. -/
def xor (b rhs : Bitset N) : Bitset N :=
  ofFn fun i => if rhs.get i then toggle (b.get i) else b.get i

/-- [bitset.members]/7–8: `operator<<=` replaces each bit at position `I`: if
`I < pos` the new value is zero; if `I >= pos` it is the previous value of the
bit at position `I - pos`. -/
def shiftLeft (b : Bitset N) (pos : Nat) : Bitset N :=
  ofFn fun i => if i < pos then false else b.get (i - pos)

/-- [bitset.members]/9–10: `operator>>=` replaces each bit at position `I`: if
`pos >= N - I` the new value is zero; if `pos < N - I` it is the previous
value of the bit at position `I + pos`. -/
def shiftRight (b : Bitset N) (pos : Nat) : Bitset N :=
  ofFn fun i => if pos ≥ N - i then false else b.get (i + pos)

/-- [bitset.members]/11: `operator<<` returns `bitset(*this) <<= pos`. -/
def shl (b : Bitset N) (pos : Nat) : Bitset N := (Bitset.mk b.bits).shiftLeft pos

/-- [bitset.members]/12: `operator>>` returns `bitset(*this) >>= pos`. -/
def shr (b : Bitset N) (pos : Nat) : Bitset N := (Bitset.mk b.bits).shiftRight pos

/-- [bitset.members]/13–14: `set()` sets all bits. -/
def setAll (_b : Bitset N) : Bitset N := ofFn fun _ => true

/-- [bitset.members]/15–17: `set(pos, val)` stores one (if `val`) or zero in
the bit at position `pos`; throws `out_of_range` if `pos` does not correspond
to a valid bit position. -/
def set (b : Bitset N) (pos : Nat) (val : Bool := true) : Result (Bitset N) :=
  if pos < N then .ok (b.setBit pos val) else .throws .outOfRange

/-- [bitset.members]/18–19: `reset()` resets all bits. -/
def resetAll (_b : Bitset N) : Bitset N := ofFn fun _ => false

/-- [bitset.members]/20–22: `reset(pos)` resets the bit at position `pos`;
throws `out_of_range` if `pos` is not a valid bit position. -/
def reset (b : Bitset N) (pos : Nat) : Result (Bitset N) :=
  if pos < N then .ok (b.setBit pos false) else .throws .outOfRange

/-- [bitset.members]/25–26: `flip()` toggles all bits. -/
def flipAll (b : Bitset N) : Bitset N := ofFn fun i => toggle (b.get i)

/-- [bitset.members]/23–24: `operator~` constructs a copy `x` of `*this` and
returns `x.flip()`. -/
def not (b : Bitset N) : Bitset N := (Bitset.mk b.bits).flipAll

/-- [bitset.members]/27–29: `flip(pos)` toggles the bit at position `pos`;
throws `out_of_range` if `pos` is not a valid bit position. -/
def flip (b : Bitset N) (pos : Nat) : Result (Bitset N) :=
  if pos < N then .ok (b.setBit pos (toggle (b.get pos))) else .throws .outOfRange

/-- [bitset.members]/44: `size()` returns `N`. -/
def size (_b : Bitset N) : Nat := N

/-- What follows when a precondition is violated ([structure.specifications]):
for a hardened precondition in a hardened implementation, a contract
violation; otherwise undefined behavior. -/
inductive PreconditionViolation where
  | contractViolation
  | undefinedBehavior
  deriving Repr, DecidableEq

/-- [bitset.members]/30 and /33: the hardened precondition of both
`operator[]` overloads, `pos < size()`. -/
def subscriptPrecondition (b : Bitset N) (pos : Nat) : Prop := pos < b.size

/-- [bitset.members]: the hardened precondition of `operator[]` is decidable. -/
instance (b : Bitset N) (pos : Nat) : Decidable (subscriptPrecondition b pos) :=
  inferInstanceAs (Decidable (pos < b.size))

/-- [bitset.members]/30, /33: consequence of calling `operator[]` with
`pos >= size()`, depending on whether the implementation is hardened. -/
def subscriptViolation (hardenedImplementation : Bool) : PreconditionViolation :=
  if hardenedImplementation then .contractViolation else .undefinedBehavior

/-- [bitset.members]/30–32: `operator[](pos) const` returns `true` if the bit
at position `pos` has the value one, otherwise `false`; it throws nothing (the
result is a plain value), and requires `pos < size()`. -/
def subscript (b : Bitset N) (pos : Nat) (_h : subscriptPrecondition b pos) : Bool := b.get pos

/-- [bitset.members]/46–47: `test(pos)` returns `true` if the bit at position
`pos` has the value one; throws `out_of_range` if `pos` is not a valid bit
position. -/
def test (b : Bitset N) (pos : Nat) : Result Bool :=
  if pos < N then .ok (b.get pos) else .throws .outOfRange

/-- [bitset.members]/33–35: the non-const `operator[](pos)` applied to the
bitset object `obj` returns a `bitset::reference` to bit `pos`; it throws
nothing and requires `pos < size()`. -/
def subscriptRef (obj : Nat) (pos : Nat) (h : pos < N) : Reference N := ⟨obj, ⟨pos, h⟩⟩

/-- [bitset.members]/34: the returned reference satisfies
`(*this)[pos] == this->test(pos)`. -/
theorem read_subscriptRef (s : Store N) (obj pos : Nat) (h : pos < N) :
    Result.ok (Reference.read s (subscriptRef obj pos h)) = (s obj).test pos := by
  simp [Reference.read, subscriptRef, test, h]

/-- [bitset.members]/34: `(*this)[pos] = val` is equivalent to
`this->set(pos, val)`. -/
theorem assign_subscriptRef (s : Store N) (obj pos : Nat) (h : pos < N) (val : Bool) :
    Result.ok (Reference.assign s (subscriptRef obj pos h) val obj) = (s obj).set pos val := by
  simp [Reference.assign, subscriptRef, set, h]

/-- [bitset.members]/34: assigning through the reference leaves every other
bitset object unchanged. -/
theorem assign_subscriptRef_other (s : Store N) (obj pos : Nat) (h : pos < N) (val : Bool)
    (o : Nat) (ho : o ≠ obj) : Reference.assign s (subscriptRef obj pos h) val o = s o := by
  simp [Reference.assign, subscriptRef, ho]

/-- Kinds of access for determining data races ([intro.multithread]). -/
inductive AccessKind where
  | read
  | modify
  deriving Repr, DecidableEq

/-- [template.bitset.general]: A memory location inside a bitset object: object identity and bit
position. -/
structure BitLocation (N : Nat) where
  obj : Nat
  pos : Fin N
  deriving DecidableEq, Repr

/-- [bitset.members]/36: for the purpose of determining the presence of a data
race, any access or update through the reference potentially accesses or
modifies, respectively, the entire underlying bitset: the footprint of an
access through `r` is every bit location of the object `r` refers into. -/
def Reference.footprint (r : Reference N) (loc : BitLocation N) : Prop := loc.obj = r.obj

/-- [template.bitset.general]: membership in a reference's footprint is decidable. -/
instance (r : Reference N) (loc : BitLocation N) : Decidable (r.footprint loc) :=
  inferInstanceAs (Decidable (loc.obj = r.obj))

/-- [bitset.members]/36 with [intro.races]: two accesses through references
conflict when their footprints share a location and at least one of them
modifies. -/
def Reference.conflict (r₁ : Reference N) (k₁ : AccessKind) (r₂ : Reference N)
    (k₂ : AccessKind) : Prop :=
  (∃ loc, r₁.footprint loc ∧ r₂.footprint loc) ∧ (k₁ = .modify ∨ k₂ = .modify)

/-- [bitset.members]/36: an update through a reference to one bit conflicts
with any access through a reference to any bit — even a different one — of
the same bitset. -/
theorem Reference.conflict_same_object (obj : Nat) (p q : Fin N) (k : AccessKind) :
    Reference.conflict ⟨obj, p⟩ .modify ⟨obj, q⟩ k :=
  ⟨⟨⟨obj, p⟩, rfl, rfl⟩, Or.inl rfl⟩

/-- [bitset.members]/36: accesses through references into different bitset
objects do not conflict. -/
theorem Reference.not_conflict_of_ne (r₁ r₂ : Reference N) (k₁ k₂ : AccessKind)
    (h : r₁.obj ≠ r₂.obj) : ¬ Reference.conflict r₁ k₁ r₂ k₂ := by
  rintro ⟨⟨loc, h₁, h₂⟩, _⟩
  exact h (h₁.symm.trans h₂)

/-- [bitset.members]/37–40: `to_ulong()` / `to_ullong()` for an unsigned type
with `width` value bits: returns the integral value `x` corresponding to the
bits; throws `overflow_error` if `x` cannot be represented in that type. -/
def toUnsigned (width : Nat) (b : Bitset N) : Result Nat :=
  if b.toNat < 2 ^ width then .ok b.toNat else .throws .overflow

/-- [bitset.members]/37–38: `to_ulong()`. -/
def toULong (I : Implementation) (b : Bitset N) : Result Nat :=
  toUnsigned (I.width .unsignedLong) b

/-- [bitset.members]/39–40: `to_ullong()`. -/
def toULLong (I : Implementation) (b : Bitset N) : Result Nat :=
  toUnsigned (I.width .unsignedLongLong) b

/-- [bitset.members]/37–40: no overflow error is possible when the bitset has
no more bits than the target type. -/
theorem toUnsigned_of_le (width : Nat) (b : Bitset N) (h : N ≤ width) :
    toUnsigned width b = .ok b.toNat := by
  have : b.toNat < 2 ^ width :=
    Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) h)
  simp [toUnsigned, this]

/-- [bitset.members]/37–40: the overflow error is reported exactly when a bit
at a position not below the width of the target type is set. -/
theorem toUnsigned_throws_iff (width : Nat) (b : Bitset N) :
    toUnsigned width b = .throws .overflow ↔ ∃ i, width ≤ i ∧ b.get i = true := by
  unfold toUnsigned
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hlt
      have hge : 2 ^ width ≤ b.toNat := Nat.not_lt.mp hlt
      rcases Nat.exists_ge_and_testBit_of_ge_two_pow hge with ⟨i, hi, hb⟩
      exact ⟨i, hi, by rw [← testBit_toNat]; exact hb⟩
  · rintro ⟨i, hi, hb⟩
    have : ¬ b.toNat < 2 ^ width := by
      intro hlt
      have : b.toNat < 2 ^ i := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hi)
      have := Nat.testBit_lt_two_pow this
      rw [testBit_toNat] at this
      rw [this] at hb
      cases hb
    simp [this]

/-- [bitset.members]/41–42: `to_string(zero, one)` returns a string of length
`N`; character position `N - 1` corresponds to bit position zero and
decreasing character positions to increasing bit positions; bit value zero
becomes `zero` and one becomes `one`. -/
def toString {C : Type} (b : Bitset N) (zero one : C) : List C :=
  (List.range N).map fun k => if b.get (N - 1 - k) then one else zero

/-- [bitset.members]/41: the string has length `N`. -/
theorem length_toString {C : Type} (b : Bitset N) (zero one : C) :
    (b.toString zero one).length = N := by
  simp [toString]

/-- [bitset.members]/41: character position `N - 1 - i` is determined by bit
position `i`. -/
theorem getElem?_toString {C : Type} (b : Bitset N) (zero one : C) {i : Nat} (h : i < N) :
    (b.toString zero one)[N - 1 - i]? = some (if b.get i then one else zero) := by
  have h1 : N - 1 - i < N := by omega
  have h2 : N - 1 - (N - 1 - i) = i := by omega
  simp [toString, h1, h2]

/-- [bitset.members]/43: `count()` returns the number of bits set. -/
def count (b : Bitset N) : Nat := (List.range N).countP b.get

/-- [bitset.members]/45: `operator==` returns `true` if the value of each bit
in `*this` equals the value of the corresponding bit in `rhs`. -/
def eq (b rhs : Bitset N) : Bool := (List.range N).all fun i => b.get i == rhs.get i

/-- [bitset.members]/45: `operator==` holds exactly for equal bit
sequences. -/
theorem eq_iff (b rhs : Bitset N) : b.eq rhs = true ↔ b = rhs := by
  simp only [eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨ext, fun h _ _ => by rw [h]⟩

/-- [bitset.members]/48: `all()` returns `count() == size()`. -/
def all (b : Bitset N) : Bool := b.count == b.size

/-- [bitset.members]/49: `any()` returns `count() != 0`. -/
def any (b : Bitset N) : Bool := b.count != 0

/-- [bitset.members]/50: `none()` returns `count() == 0`. -/
def none (b : Bitset N) : Bool := b.count == 0

/-- [bitset.members]/43: at most `N` bits are set. -/
theorem count_le (b : Bitset N) : b.count ≤ N := by
  have := List.countP_le_length (p := b.get) (l := List.range N)
  simpa [count] using this

/-- [bitset.members]/48: `all()` holds exactly when every bit is set. -/
theorem all_iff (b : Bitset N) : b.all = true ↔ ∀ i, i < N → b.get i = true := by
  simp only [all, count, size, beq_iff_eq]
  have h := List.countP_eq_length (p := b.get) (l := List.range N)
  simp only [List.length_range, List.mem_range] at h
  exact h

/-- [bitset.members]/50: `none()` holds exactly when no bit is set. -/
theorem none_iff (b : Bitset N) : b.none = true ↔ ∀ i, i < N → b.get i = false := by
  simp only [none, count, beq_iff_eq]
  have h := List.countP_eq_zero (p := b.get) (l := List.range N)
  simp only [List.mem_range, Bool.not_eq_true] at h
  exact h

/-- [bitset.members]/49–50: `any()` is the negation of `none()`. -/
theorem any_eq_not_none (b : Bitset N) : b.any = !b.none := by
  simp [any, none, bne]

/-- [bitset.members]/49: `any()` holds exactly when some bit is set. -/
theorem any_iff (b : Bitset N) : b.any = true ↔ ∃ i, i < N ∧ b.get i = true := by
  rw [any_eq_not_none]
  have h := none_iff b
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hex
    have : b.none = true := h.mpr fun i hi => by
      cases hb : b.get i
      · rfl
      · exact absurd ⟨i, hi, hb⟩ hex
    simp [this] at hn
  · rintro ⟨i, hi, hb⟩
    cases hnone : b.none
    · rfl
    · have := h.mp hnone i hi
      rw [this] at hb
      cases hb

/-! ### Characterizations of the members -/

/-- [bitset.members]/1: bit `i` after `&=`. -/
theorem get_and (b rhs : Bitset N) (i : Nat) : (b.and rhs).get i = (b.get i && rhs.get i) := by
  by_cases h : i < N
  · rw [Bitset.and, get_ofFn _ h]; cases rhs.get i <;> simp
  · simp [get_of_ge _ (Nat.not_lt.mp h)]

/-- [bitset.members]/3: bit `i` after `|=`. -/
theorem get_or (b rhs : Bitset N) (i : Nat) : (b.or rhs).get i = (b.get i || rhs.get i) := by
  by_cases h : i < N
  · rw [Bitset.or, get_ofFn _ h]; cases rhs.get i <;> simp
  · simp [get_of_ge _ (Nat.not_lt.mp h)]

/-- [bitset.members]/5: bit `i` after `^=`. -/
theorem get_xor (b rhs : Bitset N) (i : Nat) : (b.xor rhs).get i = (b.get i ^^ rhs.get i) := by
  by_cases h : i < N
  · rw [Bitset.xor, get_ofFn _ h]; cases rhs.get i <;> cases b.get i <;> simp [toggle]
  · simp [get_of_ge _ (Nat.not_lt.mp h)]

/-- [bitset.members]/25: bit `i` after `flip()`. -/
theorem get_flipAll (b : Bitset N) {i : Nat} (h : i < N) : b.flipAll.get i = !b.get i := by
  simp [flipAll, h, toggle]

/-- [bitset.members]/23–26: `~~b == b`. -/
theorem not_not (b : Bitset N) : b.not.not = b := by
  apply ext
  intro i hi
  simp [Bitset.not, get_flipAll _ hi]

/-- [bitset.members]/7 with [template.bitset.general]/2: `<<=` multiplies the
integral value by `2^pos`, modulo `2^N`. -/
theorem toNat_shiftLeft (b : Bitset N) (pos : Nat) :
    (b.shiftLeft pos).toNat = (b.toNat <<< pos) % 2 ^ N := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_toNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, testBit_toNat]
  by_cases h : i < N
  · rw [shiftLeft, get_ofFn _ h]
    by_cases hp : i < pos
    · have : ¬ i ≥ pos := by omega
      simp [hp, this]
    · have : i ≥ pos := by omega
      simp [hp, h, this]
  · simp [h, get_of_ge _ (Nat.not_lt.mp h)]

/-- [bitset.members]/9 with [template.bitset.general]/2: `>>=` divides the
integral value by `2^pos`. -/
theorem toNat_shiftRight (b : Bitset N) (pos : Nat) :
    (b.shiftRight pos).toNat = b.toNat >>> pos := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_toNat, Nat.testBit_shiftRight, testBit_toNat]
  by_cases h : i < N
  · rw [shiftRight, get_ofFn _ h]
    by_cases hp : pos ≥ N - i
    · have : N ≤ pos + i := by omega
      simp [hp, get_of_ge _ this]
    · simp [hp, Nat.add_comm]
  · have : N ≤ pos + i := by omega
    simp [get_of_ge _ (Nat.not_lt.mp h), get_of_ge _ this]

/-- [bitset.members]/13 and /48: after `set()` all bits are set. -/
theorem all_setAll (b : Bitset N) : b.setAll.all = true := by
  rw [all_iff]; intro i hi; simp [setAll, hi]

/-- [bitset.members]/18 and /50: after `reset()` no bit is set. -/
theorem none_resetAll (b : Bitset N) : b.resetAll.none = true := by
  rw [none_iff]; intro i hi; simp [resetAll, hi]

/-- [bitset.members]/15–17, /46: after a successful `set(pos, val)`, `test`
reports `val` at `pos` and the old value elsewhere. -/
theorem test_set (b : Bitset N) (pos : Nat) (val : Bool) (h : pos < N) {i : Nat} (hi : i < N) :
    ∃ b', b.set pos val = .ok b' ∧ b'.test i = .ok (if i = pos then val else b.get i) := by
  refine ⟨b.setBit pos val, by simp [set, h], ?_⟩
  simp [test, hi, get_setBit _ _ _ hi]

/-- [bitset.members]/17, /22, /29, /47: `set`, `reset`, `flip` and `test`
throw `out_of_range` exactly when `pos` is not a valid bit position. -/
theorem throws_iff_invalid_pos (b : Bitset N) (pos : Nat) (val : Bool) :
    (b.set pos val = .throws .outOfRange ↔ ¬ pos < N) ∧
    (b.reset pos = .throws .outOfRange ↔ ¬ pos < N) ∧
    (b.flip pos = .throws .outOfRange ↔ ¬ pos < N) ∧
    (b.test pos = .throws .outOfRange ↔ ¬ pos < N) := by
  by_cases h : pos < N <;> simp [set, reset, flip, test, h]

/-- [bitset.members]/41–42 with [bitset.cons]/3–7: constructing a bitset from
the result of `to_string` (with the same `zero` and `one`, distinguished by
`traits::eq`) gives the original bitset. -/
theorem ofString_toString {C : Type} (eq : C → C → Bool) (zero one : C)
    (hz : eq zero zero = true) (ho : eq one one = true) (hoz : eq one zero = false)
    (b : Bitset N) :
    ofString eq (b.toString zero one) 0 Option.none zero one = .ok b := by
  have hlen := length_toString b zero one
  have hall : ((b.toString zero one).all fun c => eq c zero || eq c one) = true := by
    simp only [toString, List.all_map, List.all_eq_true, List.mem_range, Function.comp]
    intro k _
    split <;> simp [hz, ho]
  simp only [ofString, hlen, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.drop_zero,
    Nat.min_self]
  have htake : (b.toString zero one).take N = b.toString zero one := by
    exact List.take_of_length_le (by omega)
  rw [htake, hall]
  simp only [ite_true]
  congr 1
  apply ext
  intro i hi
  rw [get_ofFn _ hi, getElem?_toString b zero one hi]
  cases hb : b.get i <;> simp [hi, hz, hoz]

/-! ### Examples -/

/-- [bitset.cons]: `bitset<8>` from a string literal of `char`s. -/
def ofChars (N : Nat) (s : String) (pos : Nat := 0) (n : Option Nat := Option.none) :
    Result (Bitset N) :=
  ofString (· == ·) s.toList pos n '0' '1'

#guard (ofULLong 64 0b1011 : Bitset 8).toString '0' '1' = "00001011".toList
#guard (ofULLong 64 0xFFFF : Bitset 4).toNat = 15
#guard (ofULLong 64 5 : Bitset 100).toNat = 5
#guard ofChars 8 "1011" = .ok (ofULLong 64 0b1011)
#guard ofChars 4 "110011" = .ok (ofULLong 64 0b1100)            -- only the first M = 4 characters
#guard ofChars 8 "xx1011xx" 2 (some 4) = .ok (ofULLong 64 0b1011)
#guard ofChars 8 "1011" 5 = .throws .outOfRange
#guard ofChars 8 "1021" = .throws .invalidArgument
#guard ofChars 2 "1021" = .throws .invalidArgument               -- all rlen characters are checked
#guard ofChars 8 "1011" 4 = .ok zero
#guard (ofCStr (· == ·) (· == '\x00') "101\x00junk".toList Option.none '0' '1' : Result (Bitset 8))
  = .ok (ofULLong 64 0b101)
#guard (ofCStr (· == ·) (· == '\x00') "1011".toList (some 2) '0' '1' : Result (Bitset 8))
  = .ok (ofULLong 64 0b10)
#guard ((ofULLong 64 0b1100 : Bitset 4).and (ofULLong 64 0b1010)).toNat = 0b1000
#guard ((ofULLong 64 0b1100 : Bitset 4).or (ofULLong 64 0b1010)).toNat = 0b1110
#guard ((ofULLong 64 0b1100 : Bitset 4).xor (ofULLong 64 0b1010)).toNat = 0b0110
#guard ((ofULLong 64 0b0111 : Bitset 4).shl 2).toNat = 0b1100
#guard ((ofULLong 64 0b0111 : Bitset 4).shr 2).toNat = 0b0001
#guard ((ofULLong 64 0b0111 : Bitset 4).shl 9).toNat = 0
#guard (ofULLong 64 0b0101 : Bitset 4).not.toNat = 0b1010
#guard (ofULLong 64 0b0101 : Bitset 4).count = 2
#guard (ofULLong 64 0b0101 : Bitset 4).set 1 = .ok (ofULLong 64 0b0111)
#guard (ofULLong 64 0b0101 : Bitset 4).reset 0 = .ok (ofULLong 64 0b0100)
#guard (ofULLong 64 0b0101 : Bitset 4).flip 3 = .ok (ofULLong 64 0b1101)
#guard (ofULLong 64 0b0101 : Bitset 4).set 4 = .throws .outOfRange
#guard (ofULLong 64 0b0101 : Bitset 4).test 2 = .ok true
#guard (ofULLong 64 0b0101 : Bitset 4).test 4 = .throws .outOfRange
#guard (zero : Bitset 4).none && !(zero : Bitset 4).any && (zero : Bitset 4).setAll.all
#guard (zero : Bitset 70).setAll.toUnsigned 64 = .throws .overflow
#guard (ofULLong 64 12345 : Bitset 70).toUnsigned 64 = .ok 12345
#guard (ofULLong 64 (2^40) : Bitset 70).toUnsigned 32 = .throws .overflow
#guard (ofULLong 64 0b0101 : Bitset 4).eq (ofULLong 64 0b10101)

end Bitset

end CppStd.Utilities.Part06
