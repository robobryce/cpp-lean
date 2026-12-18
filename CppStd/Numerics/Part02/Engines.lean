import CppStd.Numerics.Part02.Basic

/-!
# [rand.eng.lcong], [rand.eng.mers], [rand.eng.sub]
-/

namespace CppStd.Numerics.Part02

/-- Helper: an element read with a default of `0` from a list of values all
below a positive bound is below that bound. -/
theorem getD_lt {X : List Nat} {B : Nat} (hX : ∀ x ∈ X, x < B) (hB : 0 < B) (j : Nat) :
    X.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h : X[j]? with
  | none => simpa using hB
  | some x => simpa using hX x (List.mem_of_getElem? h)

/-- Split an array `a` into `cnt` consecutive groups of `k` 32-bit words and
reduce each packed group modulo `M`:
element `i` is `(∑_{j=0}^{k-1} a_{k·i+j} · 2^{32j}) mod M`
([rand.eng.mers]/8, [rand.eng.sub]/7,/9, [rand.eng.philox]/10). -/
def chunkWords (k cnt M : Nat) (a : List Nat) : List Nat :=
  (List.range cnt).map fun i => pack32 ((a.drop (k * i)).take k) % M

/-- `chunkWords` produces `cnt` values. -/
@[simp] theorem chunkWords_length (k cnt M : Nat) (a : List Nat) :
    (chunkWords k cnt M a).length = cnt := by simp [chunkWords]

/-- Each value produced by `chunkWords` is reduced modulo `M`. -/
theorem chunkWords_lt (k cnt M : Nat) (a : List Nat) (hM : 0 < M) :
    ∀ x ∈ chunkWords k cnt M a, x < M := by
  intro x hx
  simp only [chunkWords, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact Nat.mod_lt _ hM

/-! ## [rand.eng.lcong] Class template `linear_congruential_engine` -/

/-- [rand.eng.lcong] synopsis: the template arguments of
`linear_congruential_engine<UIntType, a, c, m>`; `digits` is
`numeric_limits<UIntType>::digits`. -/
structure LcgParams where
  /-- `numeric_limits<UIntType>::digits`. -/
  digits : Nat
  /-- `multiplier`. -/
  a : Nat
  /-- `increment`. -/
  c : Nat
  /-- `modulus` (the template parameter, possibly `0`). -/
  m : Nat
  deriving Repr, DecidableEq

namespace LcgParams

/-- The template arguments are values of `UIntType`. -/
def WellTyped (P : LcgParams) : Prop :=
  P.a < 2 ^ P.digits ∧ P.c < 2 ^ P.digits ∧ P.m < 2 ^ P.digits

instance (P : LcgParams) : Decidable P.WellTyped := inferInstanceAs (Decidable (_ ∧ _))

/-- [rand.eng.lcong]/2: "If the template parameter `m` is 0, the modulus `m`
used throughout [rand.eng.lcong] is `numeric_limits<result_type>::max()`
plus 1." -/
def modulus (P : LcgParams) : Nat := if P.m = 0 then 2 ^ P.digits else P.m

/-- [rand.eng.lcong]/3: "If the template parameter `m` is not 0, the
following relations shall hold: `a < m` and `c < m`." -/
def Relations (P : LcgParams) : Prop := P.m ≠ 0 → P.a < P.m ∧ P.c < P.m

instance (P : LcgParams) : Decidable P.Relations := inferInstanceAs (Decidable (_ → _))

/-- [rand.eng.general]/6 applied to [rand.eng.lcong]/3. -/
def conformance (P : LcgParams) : Conformance := instantiation P.Relations

/-- [rand.eng.lcong]/2: the modulus is positive. -/
theorem modulus_pos (P : LcgParams) : 0 < P.modulus := by
  unfold modulus; split
  · exact Nat.two_pow_pos _
  · omega

/-- [rand.eng.lcong]/1: the state `xᵢ` "is of size 1 and consists of a single
integer". -/
abbrev State (_ : LcgParams) : Type := Nat

/-- [rand.eng.lcong]/1: the size of the state. -/
def stateSize (_ : LcgParams) : Nat := 1

/-- [rand.eng.lcong]/1: the transition algorithm
`TA(xᵢ) = (a · xᵢ + c) mod m`. -/
def transition (P : LcgParams) (x : Nat) : Nat := (P.a * x + P.c) % P.modulus

/-- [rand.eng.lcong]/1: the generation algorithm `GA(xᵢ) = xᵢ₊₁`; this is
`operator()`. -/
def call (P : LcgParams) (x : P.State) : Nat × P.State :=
  let x' := P.transition x
  (x', x')

/-- [rand.eng.lcong] synopsis: `min() { return c == 0u ? 1u : 0u; }`. -/
def min (P : LcgParams) : Nat := if P.c = 0 then 1 else 0

/-- [rand.eng.lcong] synopsis: `max() { return m - 1u; }`, computed in
`UIntType` (i.e. modulo `2^digits`) on the template parameter `m`. -/
def max (P : LcgParams) : Nat := (P.m + 2 ^ P.digits - 1) % 2 ^ P.digits

/-- [rand.eng.lcong] synopsis: `default_seed = 1u`. -/
def defaultSeed : Nat := 1

/-- [rand.eng.lcong]/5: `explicit linear_congruential_engine(result_type s)`:
"If `c mod m` is 0 and `s mod m` is 0, sets the engine's state to 1,
otherwise sets the engine's state to `s mod m`." -/
def ofValue (P : LcgParams) (s : Nat) : P.State :=
  if P.c % P.modulus = 0 ∧ s % P.modulus = 0 then 1 else s % P.modulus

/-- [rand.eng.lcong] synopsis: the default constructor delegates to
`linear_congruential_engine(default_seed)`. -/
def default (P : LcgParams) : P.State := P.ofValue defaultSeed

/-- [rand.eng.lcong]/6: `k = ⌈log₂ m / 32⌉`. -/
def seqK (P : LcgParams) : Nat := ceilDiv (ceilLog2 P.modulus) 32

/-- [rand.eng.lcong]/6: the state computed from the array `a` of length
`k + 3` filled by `q.generate`:
`S = (∑_{j=0}^{k-1} a_{j+3} · 2^{32j}) mod m`; "If `c mod m` is 0 and `S` is
0, sets the engine's state to 1, else sets the engine's state to `S`." -/
def ofArray (P : LcgParams) (a : List Nat) : P.State :=
  let S := pack32 ((a.drop 3).take P.seqK) % P.modulus
  if P.c % P.modulus = 0 ∧ S = 0 then 1 else S

/-- [rand.eng.lcong]/6: `template<class Sseq> explicit
linear_congruential_engine(Sseq& q)`: invokes `q.generate(a + 0, a + k + 3)`
and then computes the state. -/
def ofSeq (P : LcgParams) {ε : Type} (q : Sseq ε) : Except ε P.State :=
  seedWith q (P.seqK + 3) P.ofArray

/-- [rand.eng.lcong]/4: "The textual representation consists of the value of
`xᵢ`." -/
def text (P : LcgParams) (x : P.State) : List Nat := [x]

/-- [rand.eng.lcong]/4: reading a textual representation back. -/
def ofText (P : LcgParams) : List Nat → Option P.State
  | [x] => some x
  | _ => none

/-- [rand.eng.lcong]: the engine as an `EngineModel`; `seed(s)`, `seed(q)`
have the effects of the corresponding constructors ([rand.req.eng]). -/
def engine (P : LcgParams) : EngineModel where
  State := P.State
  min := P.min
  max := P.max
  call := P.call
  default := P.default
  ofValue := P.ofValue
  ofSeq := P.ofSeq
  text := P.text

/-- [rand.eng.lcong]/4: the textual representation determines the state. -/
theorem ofText_text (P : LcgParams) (x : P.State) : P.ofText (P.text x) = some x := rfl

/-- [rand.eng.lcong]/2 and the synopsis: `max()` (`m - 1u` in `UIntType`) is
the mathematical modulus minus 1, also when the template parameter is 0. -/
theorem max_eq (P : LcgParams) (h : P.WellTyped) : P.max = P.modulus - 1 := by
  obtain ⟨_, _, hm⟩ := h
  unfold max modulus
  have hp := Nat.two_pow_pos P.digits
  split
  · next h0 => rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · next h0 =>
    have : P.m + 2 ^ P.digits - 1 = (P.m - 1) + 2 ^ P.digits := by omega
    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

/-- [rand.eng.lcong]/1: every generated value is below the modulus, hence at
most `max()`. -/
theorem call_le_max (P : LcgParams) (h : P.WellTyped) (x : P.State) : (P.call x).1 ≤ P.max := by
  rw [max_eq P h]
  have := Nat.mod_lt (P.a * x + P.c) P.modulus_pos
  simp only [call, transition]; omega

/-- [rand.eng.lcong]/1: when `c ≠ 0`, `min()` is 0 and every generated value
is at least `min()`. -/
theorem min_le_call (P : LcgParams) (hc : P.c ≠ 0) (x : P.State) : P.min ≤ (P.call x).1 := by
  simp [min, hc]

/-- [rand.eng.lcong]/5: the state set by the constructor is a residue modulo
`m` (for `m > 1`). -/
theorem ofValue_lt (P : LcgParams) (hm : 1 < P.modulus) (s : Nat) : P.ofValue s < P.modulus := by
  unfold ofValue; split
  · exact hm
  · exact Nat.mod_lt _ P.modulus_pos

/-- [rand.eng.lcong]/5: when `c mod m = 0` the constructor never produces the
state 0 (which would be a fixed point of the transition). -/
theorem ofValue_ne_zero (P : LcgParams) (hc : P.c % P.modulus = 0) (s : Nat) :
    P.ofValue s ≠ 0 := by
  unfold ofValue; split
  · exact Nat.one_ne_zero
  · next h => intro h0; exact h ⟨hc, h0⟩

/-- [rand.eng.lcong]/6: `k` is the least number of 32-bit words covering the
modulus: `m ≤ 2^{32k}`. -/
theorem modulus_le_pow_seqK (P : LcgParams) : P.modulus ≤ 2 ^ (32 * P.seqK) := by
  have h1 := (ceilLog2_spec P.modulus P.modulus_pos).1
  have h2 := (ceilDiv_spec (ceilLog2 P.modulus) 32 (by decide)).1
  have : ceilLog2 P.modulus ≤ 32 * P.seqK := by unfold seqK; omega
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) this)

/-- [rand.eng.general]/2: no complexity other than constant is stated in
[rand.eng.lcong] (seeding and `discard` are governed by [rand.req.eng]). -/
def complexity : EngineOp → Complexity := complexityOf fun
  | .discard | .insert | .extract | .equal | .notEqual => some .perRequirements
  | _ => none

end LcgParams

-- [rand.eng.lcong]/1: `minstd_rand0`-style parameters, first values from seed 1.
#guard (LcgParams.mk 32 16807 0 2147483647).call 1 = (16807, 16807)
#guard (LcgParams.mk 32 16807 0 2147483647).call 16807 = (282475249, 282475249)
-- [rand.eng.lcong]/2: template parameter `m = 0` means modulus `2^digits`.
#guard (LcgParams.mk 32 1664525 1013904223 0).modulus = 4294967296
#guard (LcgParams.mk 32 1664525 1013904223 0).max = 4294967295
#guard (LcgParams.mk 32 1664525 1013904223 0).min = 0
#guard (LcgParams.mk 32 16807 0 2147483647).min = 1
-- [rand.eng.lcong]/3 with [rand.eng.general]/6.
#guard (LcgParams.mk 32 16807 0 2147483647).conformance = .wellFormed
#guard (LcgParams.mk 32 16807 7 5).conformance = .illFormed
-- [rand.eng.lcong]/5: `c mod m = 0` and `s mod m = 0` gives state 1.
#guard (LcgParams.mk 32 16807 0 2147483647).ofValue 0 = 1
#guard (LcgParams.mk 32 16807 0 2147483647).ofValue 2147483647 = 1
#guard (LcgParams.mk 32 16807 1 2147483647).ofValue 0 = 0
-- [rand.eng.lcong]/6: `k = ⌈log₂ m / 32⌉`.
#guard (LcgParams.mk 32 16807 0 2147483647).seqK = 1
#guard (LcgParams.mk 64 6364136223846793005 1442695040888963407 0).seqK = 2
#guard (LcgParams.mk 32 16807 0 2147483647).ofArray [9, 9, 9, 2147483647] = 1
#guard (LcgParams.mk 32 16807 0 2147483647).ofArray [9, 9, 9, 2147483650, 5] = 3

/-! ## [rand.eng.mers] Class template `mersenne_twister_engine` -/

/-- [rand.eng.mers] synopsis: the template arguments of
`mersenne_twister_engine<UIntType, w, n, m, r, a, u, d, s, b, t, c, l, f>`;
`digits` is `numeric_limits<UIntType>::digits`. -/
structure MtParams where
  /-- `numeric_limits<UIntType>::digits`. -/
  digits : Nat
  /-- `word_size`. -/
  w : Nat
  /-- `state_size`. -/
  n : Nat
  /-- `shift_size`. -/
  m : Nat
  /-- `mask_bits`. -/
  r : Nat
  /-- `xor_mask`. -/
  a : Nat
  /-- `tempering_u`. -/
  u : Nat
  /-- `tempering_d`. -/
  d : Nat
  /-- `tempering_s`. -/
  s : Nat
  /-- `tempering_b`. -/
  b : Nat
  /-- `tempering_t`. -/
  t : Nat
  /-- `tempering_c`. -/
  c : Nat
  /-- `tempering_l`. -/
  l : Nat
  /-- `initialization_multiplier`. -/
  f : Nat
  deriving Repr, DecidableEq

namespace MtParams

/-- [rand.eng.mers]/4: "The following relations shall hold: `0 < m`,
`m <= n`, `2u < w`, `r <= w`, `u <= w`, `s <= w`, `t <= w`, `l <= w`,
`w <= numeric_limits<UIntType>::digits`, `a <= (1u << w) - 1u`,
`b <= (1u << w) - 1u`, `c <= (1u << w) - 1u`, `d <= (1u << w) - 1u`, and
`f <= (1u << w) - 1u`." -/
structure Relations (P : MtParams) : Prop where
  m_pos : 0 < P.m
  m_le_n : P.m ≤ P.n
  w_gt : 2 < P.w
  r_le : P.r ≤ P.w
  u_le : P.u ≤ P.w
  s_le : P.s ≤ P.w
  t_le : P.t ≤ P.w
  l_le : P.l ≤ P.w
  w_le : P.w ≤ P.digits
  a_le : P.a ≤ 2 ^ P.w - 1
  b_le : P.b ≤ 2 ^ P.w - 1
  c_le : P.c ≤ 2 ^ P.w - 1
  d_le : P.d ≤ 2 ^ P.w - 1
  f_le : P.f ≤ 2 ^ P.w - 1

/-- [rand.eng.mers]/4 as a decidable check. -/
def relationsB (P : MtParams) : Bool :=
  decide (0 < P.m) && decide (P.m ≤ P.n) && decide (2 < P.w) && decide (P.r ≤ P.w) &&
  decide (P.u ≤ P.w) && decide (P.s ≤ P.w) && decide (P.t ≤ P.w) && decide (P.l ≤ P.w) &&
  decide (P.w ≤ P.digits) && decide (P.a ≤ 2 ^ P.w - 1) && decide (P.b ≤ 2 ^ P.w - 1) &&
  decide (P.c ≤ 2 ^ P.w - 1) && decide (P.d ≤ 2 ^ P.w - 1) && decide (P.f ≤ 2 ^ P.w - 1)

/-- The Boolean check agrees with the relations of [rand.eng.mers]/4. -/
theorem relationsB_iff (P : MtParams) : P.relationsB = true ↔ P.Relations := by
  constructor
  · intro h
    simp only [relationsB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · intro h
    simp [relationsB, h.m_pos, h.m_le_n, h.w_gt, h.r_le, h.u_le, h.s_le, h.t_le, h.l_le,
      h.w_le, h.a_le, h.b_le, h.c_le, h.d_le, h.f_le]

instance (P : MtParams) : Decidable P.Relations := decidable_of_iff _ P.relationsB_iff

/-- [rand.eng.general]/6 applied to [rand.eng.mers]/4. -/
def conformance (P : MtParams) : Conformance := instantiation P.Relations

/-- [rand.eng.mers]/1: the state `xᵢ` "is of size `n` and consists of a
sequence `X` of `n` values of the type delivered by `x`". The list holds
`X_{i-n}, …, X_{i-1}` in that order, so that subscript `i - n + j` (taken
modulo `n`) is list position `j mod n`. -/
abbrev State (_ : MtParams) : Type := List Nat

/-- [rand.eng.mers]/1: the size of the state. -/
def stateSize (P : MtParams) : Nat := P.n

/-- [rand.eng.mers]/1: the invariant of a state: `n` values in the closed
interval `[0, 2^w - 1]`. -/
def Valid (P : MtParams) (X : P.State) : Prop := X.length = P.n ∧ ∀ x ∈ X, x < 2 ^ P.w

/-- [rand.eng.mers]/2, first bullet: "Concatenate the upper `w - r` bits of
`X_{i-n}` with the lower `r` bits of `X_{i+1-n}` to obtain an unsigned integer
value `Y`." -/
def concatY (P : MtParams) (X : P.State) : Nat :=
  (X.getD 0 0 / 2 ^ P.r) * 2 ^ P.r + X.getD (1 % P.n) 0 % 2 ^ P.r

/-- [rand.eng.mers]/2, second bullet: "With `α = a · (Y bitand 1)`, set `Xᵢ`
to `X_{i+m-n} xor (Y rshift 1) xor α`": the new value `Xᵢ`. -/
def nextWord (P : MtParams) (X : P.State) : Nat :=
  let Y := P.concatY X
  let α := P.a * (Y &&& 1)
  X.getD (P.m % P.n) 0 ^^^ (Y >>> 1) ^^^ α

/-- [rand.eng.mers]/2: the state transition: the sequence now ends in the new
`Xᵢ`. -/
def transition (P : MtParams) (X : P.State) : P.State := X.drop 1 ++ [P.nextWord X]

/-- [rand.eng.mers]/3: the tempering of `Xᵢ`:
`z₁ = Xᵢ xor ((Xᵢ rshift u) bitand d)`,
`z₂ = z₁ xor ((z₁ lshift_w s) bitand b)`,
`z₃ = z₂ xor ((z₂ lshift_w t) bitand c)`,
`z₄ = z₃ xor (z₃ rshift ℓ)`; delivers `z₄`. -/
def temper (P : MtParams) (x : Nat) : Nat :=
  let z₁ := x ^^^ ((x >>> P.u) &&& P.d)
  let z₂ := z₁ ^^^ (((z₁ <<< P.s) % 2 ^ P.w) &&& P.b)
  let z₃ := z₂ ^^^ (((z₂ <<< P.t) % 2 ^ P.w) &&& P.c)
  z₃ ^^^ (z₃ >>> P.l)

/-- [rand.eng.mers]/2,/3: `operator()`: transition, then the generation
algorithm applied to the new `Xᵢ`. -/
def call (P : MtParams) (X : P.State) : Nat × P.State :=
  (P.temper (P.nextWord X), P.transition X)

/-- [rand.eng.mers] synopsis: `min() { return 0; }`. -/
def min (_ : MtParams) : Nat := 0

/-- [rand.eng.mers] synopsis: `max() { return 2^w - 1; }`. -/
def max (P : MtParams) : Nat := 2 ^ P.w - 1

/-- [rand.eng.mers] synopsis: `default_seed = 5489u`. -/
def defaultSeed : Nat := 5489

/-- [rand.eng.mers]/6: the values `X_{j-n}` for `j = idx, idx+1, …` (`cnt` of
them) given the preceding value `prev = X_{j-1-n}`:
`X_i = [f · (X_{i-1} xor (X_{i-1} rshift (w-2))) + i mod n] mod 2^w`,
where for `i = j - n` (`1 ≤ j < n`), `i mod n = j`. -/
def initTail (P : MtParams) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | cnt + 1, j, prev =>
    let x := (P.f * (prev ^^^ (prev >>> (P.w - 2))) + j % P.n) % 2 ^ P.w
    x :: initTail P cnt (j + 1) x

/-- [rand.eng.mers]/6: `explicit mersenne_twister_engine(result_type value)`:
"Sets `X_{-n}` to `value mod 2^w`. Then, iteratively for `i = 1-n, …, -1`,
sets `X_i` to …". -/
def ofValue (P : MtParams) (value : Nat) : P.State :=
  let x0 := value % 2 ^ P.w
  x0 :: P.initTail (P.n - 1) 1 x0

/-- [rand.eng.mers] synopsis: the default constructor delegates to
`mersenne_twister_engine(default_seed)`. -/
def default (P : MtParams) : P.State := P.ofValue defaultSeed

/-- [rand.eng.mers]/8: `k = ⌈w / 32⌉`. -/
def seqK (P : MtParams) : Nat := ceilDiv P.w 32

/-- [rand.eng.mers]/8: the state computed from the array `a` of length
`n · k`: `X_i = (∑_{j=0}^{k-1} a_{k(i+n)+j} · 2^{32j}) mod 2^w` for
`i = -n, …, -1`. "Finally, if the most significant `w - r` bits of `X_{-n}`
are zero, and if each of the other resulting `X_i` is 0, changes `X_{-n}` to
`2^{w-1}`." -/
def ofArray (P : MtParams) (a : List Nat) : P.State :=
  let X := chunkWords P.seqK P.n (2 ^ P.w) a
  match X with
  | [] => []
  | x0 :: rest =>
    if x0 / 2 ^ P.r = 0 ∧ rest.all (· == 0) then 2 ^ (P.w - 1) :: rest else X

/-- [rand.eng.mers]/8: `template<class Sseq> explicit
mersenne_twister_engine(Sseq& q)`: invokes `q.generate(a + 0, a + n · k)`. -/
def ofSeq (P : MtParams) {ε : Type} (q : Sseq ε) : Except ε P.State :=
  seedWith q (P.n * P.seqK) P.ofArray

/-- [rand.eng.mers]/5: "The textual representation of `xᵢ` consists of the
values of `X_{i-n}, …, X_{i-1}`, in that order." -/
def text (_ : MtParams) (X : List Nat) : List Nat := X

/-- [rand.eng.mers]/5: reading a textual representation back. -/
def ofText (P : MtParams) (l : List Nat) : Option P.State :=
  if l.length = P.n then some l else none

/-- [rand.eng.mers]: the engine as an `EngineModel`. -/
def engine (P : MtParams) : EngineModel where
  State := P.State
  min := P.min
  max := P.max
  call := P.call
  default := P.default
  ofValue := P.ofValue
  ofSeq := P.ofSeq
  text := P.text

/-- [rand.eng.mers]/7 and [rand.eng.general]/2: the complexity of
`mersenne_twister_engine(result_type)` is 𝒪(`n`); nothing else is stated
here. -/
def complexity (P : MtParams) : EngineOp → Complexity := complexityOf fun
  | .valueCtor => some (.linear P.n)
  | .discard | .insert | .extract | .equal | .notEqual | .seqCtor | .seedSeq | .seedValue
  | .seedDefault | .defaultCtor => some .perRequirements
  | _ => none

/-- [rand.eng.mers]/5: the textual representation of a valid state
determines it. -/
theorem ofText_text (P : MtParams) (X : P.State) (h : P.Valid X) :
    P.ofText (P.text X) = some X := by simp [ofText, text, h.1]

/-- `initTail` produces `cnt` values. -/
theorem initTail_length (P : MtParams) (cnt j prev : Nat) :
    (P.initTail cnt j prev).length = cnt := by
  induction cnt generalizing j prev with
  | zero => rfl
  | succ cnt ih => simp [initTail, ih]

/-- Every value of `initTail` is reduced modulo `2^w`. -/
theorem initTail_lt (P : MtParams) (cnt j prev : Nat) :
    ∀ x ∈ P.initTail cnt j prev, x < 2 ^ P.w := by
  induction cnt generalizing j prev with
  | zero => intro x hx; simp [initTail] at hx
  | succ cnt ih =>
    intro x hx
    simp only [initTail, List.mem_cons] at hx
    cases hx with
    | inl h => rw [h]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    | inr h => exact ih _ _ x h

/-- [rand.eng.mers]/6,/7: the value constructor establishes a valid state of
exactly `n` words (it performs `n - 1` iterations: complexity 𝒪(`n`)). -/
theorem ofValue_valid (P : MtParams) (hn : 0 < P.n) (value : Nat) : P.Valid (P.ofValue value) := by
  refine ⟨?_, ?_⟩
  · simp [ofValue, initTail_length]; omega
  · intro x hx
    simp only [ofValue, List.mem_cons] at hx
    cases hx with
    | inl h => rw [h]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    | inr h => exact P.initTail_lt _ _ _ x h

/-- [rand.eng.mers]/8: the seed-sequence constructor establishes a valid
state. -/
theorem ofArray_valid (P : MtParams) (hw : 0 < P.w) (a : List Nat) : P.Valid (P.ofArray a) := by
  have hlen := chunkWords_length P.seqK P.n (2 ^ P.w) a
  have hlt := chunkWords_lt P.seqK P.n (2 ^ P.w) a (Nat.two_pow_pos _)
  unfold ofArray
  generalize chunkWords P.seqK P.n (2 ^ P.w) a = X at hlen hlt
  cases X with
  | nil => exact ⟨hlen, by simp⟩
  | cons x0 rest =>
    simp only
    split
    · refine ⟨by simpa using hlen, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      cases hx with
      | inl h => rw [h]; exact Nat.pow_lt_pow_right (by decide) (by omega)
      | inr h => exact hlt x (by simp [h])
    · exact ⟨hlen, hlt⟩

/-- [rand.eng.mers]/2: `Y` is a `w`-bit value. -/
theorem concatY_lt (P : MtParams) (hr : P.r ≤ P.w) (X : P.State) (hX : ∀ x ∈ X, x < 2 ^ P.w) :
    P.concatY X < 2 ^ P.w := by
  have hp := Nat.two_pow_pos P.r
  have h0 := getD_lt hX (Nat.two_pow_pos _) 0
  have h1 : X.getD 0 0 / 2 ^ P.r < 2 ^ (P.w - P.r) := by
    rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add, Nat.sub_add_cancel hr]; exact h0
  have h2 : (X.getD 0 0 / 2 ^ P.r + 1) * 2 ^ P.r ≤ 2 ^ (P.w - P.r) * 2 ^ P.r :=
    Nat.mul_le_mul_right _ h1
  rw [← Nat.pow_add, Nat.sub_add_cancel hr, Nat.succ_mul] at h2
  have := Nat.mod_lt (X.getD (1 % P.n) 0) hp
  unfold concatY; omega

/-- [rand.eng.mers]/2: the new `Xᵢ` is a `w`-bit value. -/
theorem nextWord_lt (P : MtParams) (h : P.Relations) (X : P.State)
    (hX : ∀ x ∈ X, x < 2 ^ P.w) : P.nextWord X < 2 ^ P.w := by
  have hY := P.concatY_lt h.r_le X hX
  have hp := Nat.two_pow_pos P.w
  unfold nextWord
  simp only
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (getD_lt hX hp _) ?_) ?_
  · exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hY
  · rw [Nat.and_one_is_mod]
    have ha := h.a_le
    rcases Nat.mod_two_eq_zero_or_one (P.concatY X) with h0 | h0 <;> rw [h0] <;> omega

/-- [rand.eng.mers]/2: the transition preserves validity of the state. -/
theorem transition_valid (P : MtParams) (h : P.Relations) (X : P.State) (hX : P.Valid X) :
    P.Valid (P.transition X) := by
  have hn : 0 < P.n := Nat.lt_of_lt_of_le h.m_pos h.m_le_n
  refine ⟨?_, ?_⟩
  · simp [transition, hX.1]; omega
  · intro x hx
    simp only [transition, List.mem_append, List.mem_singleton] at hx
    cases hx with
    | inl h1 => exact hX.2 x (List.mem_of_mem_drop h1)
    | inr h1 => rw [h1]; exact P.nextWord_lt h X hX.2

/-- [rand.eng.mers]/3: tempering maps `w`-bit values to `w`-bit values. -/
theorem temper_lt (P : MtParams) (h : P.Relations) (x : Nat) (hx : x < 2 ^ P.w) :
    P.temper x < 2 ^ P.w := by
  have hp := Nat.two_pow_pos P.w
  have hd : P.d < 2 ^ P.w := by have := h.d_le; omega
  have hb : P.b < 2 ^ P.w := by have := h.b_le; omega
  have hc : P.c < 2 ^ P.w := by have := h.c_le; omega
  unfold temper
  simp only
  have h1 : x ^^^ ((x >>> P.u) &&& P.d) < 2 ^ P.w :=
    Nat.xor_lt_two_pow hx (Nat.and_lt_two_pow _ hd)
  generalize x ^^^ ((x >>> P.u) &&& P.d) = z₁ at h1 ⊢
  have h2 : z₁ ^^^ (((z₁ <<< P.s) % 2 ^ P.w) &&& P.b) < 2 ^ P.w :=
    Nat.xor_lt_two_pow h1 (Nat.and_lt_two_pow _ hb)
  generalize z₁ ^^^ (((z₁ <<< P.s) % 2 ^ P.w) &&& P.b) = z₂ at h2 ⊢
  have h3 : z₂ ^^^ (((z₂ <<< P.t) % 2 ^ P.w) &&& P.c) < 2 ^ P.w :=
    Nat.xor_lt_two_pow h2 (Nat.and_lt_two_pow _ hc)
  generalize z₂ ^^^ (((z₂ <<< P.t) % 2 ^ P.w) &&& P.c) = z₃ at h3 ⊢
  exact Nat.xor_lt_two_pow h3 (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h3)

/-- [rand.eng.mers]/1: the engine "produces unsigned integer random numbers
in the closed interval `[0, 2^w - 1]`". -/
theorem call_le_max (P : MtParams) (h : P.Relations) (X : P.State) (hX : P.Valid X) :
    P.min ≤ (P.call X).1 ∧ (P.call X).1 ≤ P.max := by
  have := P.temper_lt h _ (P.nextWord_lt h X hX.2)
  simp only [call, min, max]; omega

end MtParams

/-! ## [rand.eng.sub] Class template `subtract_with_carry_engine` -/

/-- [rand.eng.sub]/1 and synopsis: "A `subtract_with_carry_engine` random
number engine produces unsigned integer random numbers" (modelled as `Nat`;
see `SwcParams.call_lt` for the range): the template arguments of
`subtract_with_carry_engine<UIntType, w, s, r>`. -/
structure SwcParams where
  /-- `numeric_limits<UIntType>::digits`. -/
  digits : Nat
  /-- `word_size`. -/
  w : Nat
  /-- `short_lag`. -/
  s : Nat
  /-- `long_lag`. -/
  r : Nat
  deriving Repr, DecidableEq

/-- [rand.eng.sub]/2: the state: "a sequence `X` of `r` integer values
`0 ≤ Xᵢ < m = 2^w`" (held as `X_{i-r}, …, X_{i-1}`) and "an integer `c`
(known as the carry) whose value is either 0 or 1". -/
structure SwcState where
  /-- `X_{i-r}, …, X_{i-1}`. -/
  X : List Nat
  /-- The carry. -/
  c : Nat
  deriving Repr, DecidableEq

namespace SwcParams

/-- [rand.eng.sub]/5: "The following relations shall hold: `0u < s`,
`s < r`, `0 < w`, and `w <= numeric_limits<UIntType>::digits`." -/
def Relations (P : SwcParams) : Prop := 0 < P.s ∧ P.s < P.r ∧ 0 < P.w ∧ P.w ≤ P.digits

instance (P : SwcParams) : Decidable P.Relations := inferInstanceAs (Decidable (_ ∧ _))

/-- [rand.eng.general]/6 applied to [rand.eng.sub]/5. -/
def conformance (P : SwcParams) : Conformance := instantiation P.Relations

/-- [rand.eng.sub]/2: `m = 2^w`. -/
def m (P : SwcParams) : Nat := 2 ^ P.w

/-- [rand.eng.sub]/2: the state is of size 𝒪(`r`): `r` values and a
carry. -/
def stateSize (P : SwcParams) : Nat := P.r + 1

/-- [rand.eng.sub]/2: the invariant of a state. -/
def Valid (P : SwcParams) (st : SwcState) : Prop :=
  st.X.length = P.r ∧ (∀ x ∈ st.X, x < P.m) ∧ (st.c = 0 ∨ st.c = 1)

/-- [rand.eng.sub]/3: "Let `Y = X_{i-s} - X_{i-r} - c`." -/
def Y (P : SwcParams) (st : SwcState) : Int :=
  (st.X.getD (P.r - P.s) 0 : Int) - (st.X.getD 0 0 : Int) - (st.c : Int)

/-- [rand.eng.sub]/3,/4: `operator()`: "Set `Xᵢ` to `y = Y mod m`. Set `c`
to 1 if `Y < 0`, otherwise set `c` to 0"; `GA(xᵢ) = y`. -/
def call (P : SwcParams) (st : SwcState) : Nat × SwcState :=
  let Y := P.Y st
  let y := (Y % (P.m : Int)).toNat
  (y, { X := st.X.drop 1 ++ [y], c := if Y < 0 then 1 else 0 })

/-- [rand.eng.sub] synopsis: `min() { return 0; }`. -/
def min (_ : SwcParams) : Nat := 0

/-- [rand.eng.sub] synopsis: `max() { return m - 1; }`. -/
def max (P : SwcParams) : Nat := P.m - 1

/-- [rand.eng.sub] synopsis: `static constexpr uint_least32_t default_seed =
19780503u`. -/
def defaultSeed : Nat := 19780503

/-- [rand.eng.sub]/7: the auxiliary engine type
`linear_congruential_engine<uint_least32_t, 40014u, 0u, 2147483563u>`
(only the low 32 bits of `uint_least32_t` matter since `m ≠ 0`). -/
def seedLcg : LcgParams := { digits := 32, a := 40014, c := 0, m := 2147483563 }

/-- [rand.eng.sub]/7: the object `e` constructed as if by
`e(value == 0u ? default_seed : static_cast<uint_least32_t>(value % 2147483563u))`. -/
def seedEngine (value : Nat) : seedLcg.State :=
  seedLcg.ofValue (if value = 0 then defaultSeed else value % 2147483563)

/-- [rand.eng.sub]/7: `n = ⌈w / 32⌉`, the number of invocations of `e` per
value `X_k`. -/
def wordsPer (P : SwcParams) : Nat := ceilDiv P.w 32

/-- [rand.eng.sub]/7: all the values `z` obtained from `e`, in order: `n`
successive invocations for each of the `r` values `X_{-r}, …, X_{-1}`. -/
def seedDraws (P : SwcParams) (value : Nat) : List Nat :=
  (draw seedLcg.call (P.wordsPer * P.r) (seedEngine value)).1

/-- [rand.eng.sub]/7: the carry after seeding: "If `X_{-1}` is then 0, sets
`c` to 1; otherwise sets `c` to 0." -/
def initialCarry (X : List Nat) : Nat := if X.getLast?.getD 0 = 0 then 1 else 0

/-- [rand.eng.sub]/7: `explicit subtract_with_carry_engine(result_type
value)`: "Set `X_k` to `(∑_{j=0}^{n-1} z_j · 2^{32j}) mod m`", then the
carry. -/
def ofValue (P : SwcParams) (value : Nat) : SwcState :=
  let X := chunkWords P.wordsPer P.r P.m (P.seedDraws value)
  { X := X, c := initialCarry X }

/-- [rand.eng.sub] synopsis: the default constructor delegates to
`subtract_with_carry_engine(0u)` (and `seed(result_type value = 0u)`). -/
def default (P : SwcParams) : SwcState := P.ofValue 0

/-- [rand.eng.sub]/9: the state computed from the array `a` of length
`r · k`, `k = ⌈w / 32⌉`:
`X_i = (∑_{j=0}^{k-1} a_{k(i+r)+j} · 2^{32j}) mod m` for `i = -r, …, -1`;
"If `X_{-1}` is then 0, sets `c` to 1; otherwise sets `c` to 0." -/
def ofArray (P : SwcParams) (a : List Nat) : SwcState :=
  let X := chunkWords P.wordsPer P.r P.m a
  { X := X, c := initialCarry X }

/-- [rand.eng.sub]/9: `template<class Sseq> explicit
subtract_with_carry_engine(Sseq& q)`: invokes `q.generate(a + 0, a + r · k)`. -/
def ofSeq (P : SwcParams) {ε : Type} (q : Sseq ε) : Except ε SwcState :=
  seedWith q (P.r * P.wordsPer) P.ofArray

/-- [rand.eng.sub]/6: "The textual representation consists of the values of
`X_{i-r}, …, X_{i-1}`, in that order, followed by `c`." -/
def text (_ : SwcParams) (st : SwcState) : List Nat := st.X ++ [st.c]

/-- [rand.eng.sub]/6: reading a textual representation back. -/
def ofText (P : SwcParams) (l : List Nat) : Option SwcState :=
  if l.length = P.r + 1 then some { X := l.take P.r, c := l.getD P.r 0 } else none

/-- [rand.eng.sub]: the engine as an `EngineModel`. -/
def engine (P : SwcParams) : EngineModel where
  State := SwcState
  min := P.min
  max := P.max
  call := P.call
  default := P.default
  ofValue := P.ofValue
  ofSeq := P.ofSeq
  text := P.text

/-- [rand.eng.sub]/8 and [rand.eng.general]/2: the complexity of
`subtract_with_carry_engine(result_type)` is "Exactly `n · r` invocations of
`e`". -/
def complexity (P : SwcParams) : EngineOp → Complexity := complexityOf fun
  | .valueCtor => some (.exactInvocations (P.wordsPer * P.r))
  | .discard | .insert | .extract | .equal | .notEqual | .seqCtor | .seedSeq | .seedValue
  | .seedDefault | .defaultCtor => some .perRequirements
  | _ => none

/-- [rand.eng.sub]/8: the value constructor performs exactly `n · r`
invocations of `e`. -/
theorem seedDraws_length (P : SwcParams) (value : Nat) :
    (P.seedDraws value).length = P.wordsPer * P.r := draw_length _ _ _

/-- The carry set by seeding is 0 or 1. -/
theorem initialCarry_bit (X : List Nat) : initialCarry X = 0 ∨ initialCarry X = 1 := by
  unfold initialCarry; split <;> simp

/-- [rand.eng.sub]/7: the value constructor establishes a valid state. -/
theorem ofValue_valid (P : SwcParams) (value : Nat) : P.Valid (P.ofValue value) :=
  ⟨chunkWords_length _ _ _ _, chunkWords_lt _ _ _ _ (Nat.two_pow_pos _), initialCarry_bit _⟩

/-- [rand.eng.sub]/9: the seed-sequence constructor establishes a valid
state. -/
theorem ofArray_valid (P : SwcParams) (a : List Nat) : P.Valid (P.ofArray a) :=
  ⟨chunkWords_length _ _ _ _, chunkWords_lt _ _ _ _ (Nat.two_pow_pos _), initialCarry_bit _⟩

/-- [rand.eng.sub]/3: the generated value satisfies `0 ≤ y < m`, i.e. lies in
`[min(), max()]`. -/
theorem call_lt (P : SwcParams) (st : SwcState) : (P.call st).1 < P.m := by
  have hm : (0 : Int) < (P.m : Int) := by
    have := Nat.two_pow_pos P.w; unfold m; omega
  have h1 := Int.emod_lt_of_pos (P.Y st) hm
  have h2 := Int.emod_nonneg (P.Y st) (Int.ne_of_gt hm)
  simp only [call]; omega

/-- [rand.eng.sub]/3: the transition preserves validity of the state (given
`0 < r`, which [rand.eng.sub]/5 implies). -/
theorem call_valid (P : SwcParams) (hr : 0 < P.r) (st : SwcState) (h : P.Valid st) :
    P.Valid (P.call st).2 := by
  obtain ⟨hl, hx, _⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp [call, hl]; omega
  · intro x hx'
    simp only [call, List.mem_append, List.mem_singleton] at hx'
    cases hx' with
    | inl h1 => exact hx x (List.mem_of_mem_drop h1)
    | inr h1 => rw [h1]; exact P.call_lt st
  · simp only [call]; split <;> simp

/-- [rand.eng.sub]/6: the textual representation of a valid state determines
it. -/
theorem ofText_text (P : SwcParams) (st : SwcState) (h : P.Valid st) :
    P.ofText (P.text st) = some st := by
  obtain ⟨hl, _, _⟩ := h
  cases st with
  | mk X c =>
    simp only at hl
    simp [ofText, text, hl, List.getD_eq_getElem?_getD]

end SwcParams

-- [rand.eng.sub]/3: a borrow sets the carry and wraps modulo `m = 2^w`.
#guard (SwcParams.mk 32 4 1 2).call ⟨[5, 3], 0⟩ = (14, ⟨[3, 14], 1⟩)
#guard (SwcParams.mk 32 4 1 2).call ⟨[3, 14], 1⟩ = (10, ⟨[14, 10], 0⟩)
-- [rand.eng.sub]/5 with [rand.eng.general]/6.
#guard (SwcParams.mk 32 24 10 24).conformance = .wellFormed
#guard (SwcParams.mk 32 24 24 24).conformance = .illFormed
-- [rand.eng.sub]/7: `value == 0u ? default_seed : value % 2147483563u`.
#guard SwcParams.seedEngine 0 = 19780503
#guard SwcParams.seedEngine 2147483563 = 1
-- [rand.eng.sub]/8: `n · r` invocations.
#guard (SwcParams.mk 64 48 5 12).complexity .valueCtor = .exactInvocations 24
-- [rand.eng.mers]/4 with [rand.eng.general]/6.
#guard (MtParams.mk 32 32 624 397 31 0x9908b0df 11 0xffffffff 7 0x9d2c5680 15 0xefc60000 18
  1812433253).conformance = .wellFormed
#guard (MtParams.mk 32 33 624 397 31 0x9908b0df 11 0xffffffff 7 0x9d2c5680 15 0xefc60000 18
  1812433253).conformance = .illFormed

end CppStd.Numerics.Part02
