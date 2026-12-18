import CppStd.Numerics.Part02.Engines

/-!
# [rand.adapt.disc], [rand.adapt.ibits], [rand.adapt.shuf]

[rand.adapt.general]/1–6 have the same wording as [rand.eng.general]/1–6 and
are captured by the same declarations of `Basic` (`complexityOf`, `throwsOf`,
`seedWith_throws`, `instantiation`), instantiated below for each adaptor.
-/

namespace CppStd.Numerics.Part02

/-! ## [rand.adapt.disc] Class template `discard_block_engine` -/

/-- [rand.adapt.disc]/1: the state of a `discard_block_engine` object:
"the state `eᵢ` of its base engine `e` and an additional integer `n`" (the
exposition-only members `e` and `n`). -/
structure DiscardBlockState (E : EngineModel) where
  /-- The base engine. -/
  e : E.State
  /-- Number of values delivered from the current block. -/
  n : Nat

/-- [rand.adapt.disc] synopsis: `discard_block_engine<Engine, p, r>`. -/
structure DiscardBlockParams where
  /-- The base engine type `Engine`. -/
  E : EngineModel
  /-- `block_size`. -/
  p : Nat
  /-- `used_block`. -/
  r : Nat

namespace DiscardBlockParams

/-- [rand.adapt.disc]/4: "The following relations shall hold: `0 < r` and
`r <= p`." -/
def Relations (P : DiscardBlockParams) : Prop := 0 < P.r ∧ P.r ≤ P.p

instance (P : DiscardBlockParams) : Decidable P.Relations := inferInstanceAs (Decidable (_ ∧ _))

/-- [rand.adapt.general]/6 applied to [rand.adapt.disc]/4. -/
def conformance (P : DiscardBlockParams) : Conformance := instantiation P.Relations

/-- [rand.adapt.disc]/2: the state transition: "If `n ≥ r`, advance the
state of `e` from `eᵢ` to `e_{i+p-r}` and set `n` to 0. In any case, then
increment `n` and advance `e`'s then-current state `e_j` to `e_{j+1}`";
[rand.adapt.disc]/3: the generation algorithm "yields the value returned by
the last invocation of `e()`". -/
def call (P : DiscardBlockParams) (st : DiscardBlockState P.E) : Nat × DiscardBlockState P.E :=
  let st₁ : DiscardBlockState P.E :=
    if st.n ≥ P.r then { e := P.E.discard (P.p - P.r) st.e, n := 0 } else st
  let (v, e') := P.E.call st₁.e
  (v, { e := e', n := st₁.n + 1 })

/-- [rand.adapt.disc] synopsis: `min() { return Engine::min(); }`. -/
def min (P : DiscardBlockParams) : Nat := P.E.min

/-- [rand.adapt.disc] synopsis: `max() { return Engine::max(); }`. -/
def max (P : DiscardBlockParams) : Nat := P.E.max

/-- [rand.adapt.disc]/6: "each constructor that is not a copy constructor
sets `n` to 0"; `explicit discard_block_engine(const Engine& e)` /
`(Engine&& e)` initialize the base engine from `e` ([rand.req.adapt]). -/
def ofBase (P : DiscardBlockParams) (e : P.E.State) : DiscardBlockState P.E := { e := e, n := 0 }

/-- [rand.adapt.disc]/6 with [rand.req.adapt]: `discard_block_engine()`
default-constructs the base engine. -/
def default (P : DiscardBlockParams) : DiscardBlockState P.E := P.ofBase P.E.default

/-- [rand.adapt.disc]/6 with [rand.req.adapt]:
`explicit discard_block_engine(result_type s)` constructs the base engine
from `s`. -/
def ofValue (P : DiscardBlockParams) (s : Nat) : DiscardBlockState P.E := P.ofBase (P.E.ofValue s)

/-- [rand.adapt.disc]/6 with [rand.req.adapt]:
`template<class Sseq> explicit discard_block_engine(Sseq& q)` constructs the
base engine from `q`. -/
def ofSeq (P : DiscardBlockParams) {ε : Type} (q : Sseq ε) : Except ε (DiscardBlockState P.E) :=
  (P.E.ofSeq q).map P.ofBase

/-- [rand.adapt.disc] synopsis: `const Engine& base() const noexcept
{ return e; }`. -/
def base (P : DiscardBlockParams) (st : DiscardBlockState P.E) : P.E.State := st.e

/-- [rand.adapt.disc]/5: "The textual representation consists of the textual
representation of `e` followed by the value of `n`." -/
def text (P : DiscardBlockParams) (st : DiscardBlockState P.E) : List Nat := P.E.text st.e ++ [st.n]

/-- [rand.adapt.disc]/1: "The size of the state is the size of `e`'s state
plus 1." -/
def stateSize (baseSize : Nat) : Nat := baseSize + 1

/-- [rand.adapt.disc]: the adaptor as an `EngineModel` (so that adaptors
compose). -/
def engine (P : DiscardBlockParams) : EngineModel where
  State := DiscardBlockState P.E
  min := P.min
  max := P.max
  call := P.call
  default := P.default
  ofValue := P.ofValue
  ofSeq := P.ofSeq
  text := P.text

/-- [rand.adapt.general]/2: no complexity other than constant is stated in
[rand.adapt.disc] beyond [rand.req.adapt]. -/
def complexity : EngineOp → Complexity := complexityOf fun
  | .min | .max | .base => none
  | _ => some .perRequirements

/-- [rand.adapt.general]/4: the `Sseq&` constructor throws what and when the
base engine's does, i.e. what `q.generate` throws. -/
theorem ofSeq_throws (P : DiscardBlockParams) {ε : Type} (q : Sseq ε) (x : ε) :
    P.ofSeq q = .error x ↔ P.E.ofSeq q = .error x := by
  unfold ofSeq; cases P.E.ofSeq q <;> simp [Except.map]

/-- [rand.adapt.disc]/2: while fewer than `r` values of the current block
have been delivered, a call is exactly one call of the base engine. -/
theorem call_within_block (P : DiscardBlockParams) (st : DiscardBlockState P.E) (h : st.n < P.r) :
    P.call st = ((P.E.call st.e).1, { e := (P.E.call st.e).2, n := st.n + 1 }) := by
  have : ¬ st.n ≥ P.r := by omega
  simp [call, this]

/-- [rand.adapt.disc]/2: once `r` values have been delivered, the remaining
`p - r` values of the block are discarded before the next call, and `n`
restarts at 1. -/
theorem call_block_end (P : DiscardBlockParams) (st : DiscardBlockState P.E) (h : st.n ≥ P.r) :
    P.call st =
      ((P.E.call (P.E.discard (P.p - P.r) st.e)).1,
       { e := (P.E.call (P.E.discard (P.p - P.r) st.e)).2, n := 1 }) := by
  simp [call, h]

/-- [rand.adapt.disc]/2: after any call, `1 ≤ n ≤ r` (given `0 < r`), in
particular `n ≤ r` is an invariant established by every non-copy
constructor ([rand.adapt.disc]/6). -/
theorem call_n_le (P : DiscardBlockParams) (hr : 0 < P.r) (st : DiscardBlockState P.E)
    (h : st.n ≤ P.r) : 1 ≤ (P.call st).2.n ∧ (P.call st).2.n ≤ P.r := by
  by_cases hn : st.n ≥ P.r
  · rw [call_block_end P st hn]; simp; omega
  · rw [call_within_block P st (by omega)]; simp; omega

/-- [rand.adapt.disc]/3: the values delivered are values of the base engine,
so bounds on the base engine's results carry over. -/
theorem call_bound (P : DiscardBlockParams) (Q : Nat → Prop) (hQ : ∀ s, Q (P.E.call s).1)
    (st : DiscardBlockState P.E) : Q (P.call st).1 := by
  by_cases hn : st.n ≥ P.r
  · rw [call_block_end P st hn]; exact hQ _
  · rw [call_within_block P st (by omega)]; exact hQ _

end DiscardBlockParams

/-! ## [rand.adapt.ibits] Class template `independent_bits_engine` -/

/-- [rand.adapt.ibits] synopsis:
`independent_bits_engine<Engine, w, UIntType>`. -/
structure IndependentBitsParams where
  /-- The base engine type `Engine`. -/
  E : EngineModel
  /-- The number of bits `w`. -/
  w : Nat
  /-- `numeric_limits<UIntType>::digits` for `result_type = UIntType`. -/
  digits : Nat

namespace IndependentBitsParams

/-- [rand.adapt.ibits]/5: "The following relations shall hold: `0 < w` and
`w <= numeric_limits<result_type>::digits`." -/
def Relations (P : IndependentBitsParams) : Prop := 0 < P.w ∧ P.w ≤ P.digits

instance (P : IndependentBitsParams) : Decidable P.Relations :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- [rand.adapt.general]/6 applied to [rand.adapt.ibits]/5. -/
def conformance (P : IndependentBitsParams) : Conformance := instantiation P.Relations

/-- [rand.adapt.ibits]/1: the state "consists of the state `eᵢ` of its base
engine `e`; the size of the state is the size of `e`'s state". -/
abbrev State (P : IndependentBitsParams) : Type := P.E.State

/-- [rand.adapt.ibits]/2: `R = e.max() - e.min() + 1`. -/
def R (P : IndependentBitsParams) : Nat := P.E.max - P.E.min + 1

/-- [rand.adapt.ibits]/2: `m = ⌊log₂ R⌋`. -/
def m (P : IndependentBitsParams) : Nat := P.R.log2

/-- [rand.adapt.ibits]/2: `w₀ = ⌊w / n⌋` for a given `n`. -/
def w0For (P : IndependentBitsParams) (n : Nat) : Nat := P.w / n

/-- [rand.adapt.ibits]/2: `n₀ = n - w mod n` for a given `n`. -/
def n0For (P : IndependentBitsParams) (n : Nat) : Nat := n - P.w % n

/-- [rand.adapt.ibits]/2: `y₀ = 2^{w₀} ⌊R / 2^{w₀}⌋` for a given `n`. -/
def y0For (P : IndependentBitsParams) (n : Nat) : Nat :=
  2 ^ P.w0For n * (P.R / 2 ^ P.w0For n)

/-- [rand.adapt.ibits]/2: `y₁ = 2^{w₀+1} ⌊R / 2^{w₀+1}⌋` for a given `n`. -/
def y1For (P : IndependentBitsParams) (n : Nat) : Nat :=
  2 ^ (P.w0For n + 1) * (P.R / 2 ^ (P.w0For n + 1))

/-- [rand.adapt.ibits]/2: "Let `n = ⌈w / m⌉` if and only if the relation
`R - y₀ ≤ ⌊y₀ / n⌋` holds as a result. Otherwise let `n = 1 + ⌈w / m⌉`." -/
def n (P : IndependentBitsParams) : Nat :=
  let n := ceilDiv P.w P.m
  if P.R - P.y0For n ≤ P.y0For n / n then n else 1 + n

/-- [rand.adapt.ibits]/2: `w₀`. -/
def w0 (P : IndependentBitsParams) : Nat := P.w0For P.n
/-- [rand.adapt.ibits]/2: `n₀`. -/
def n0 (P : IndependentBitsParams) : Nat := P.n0For P.n
/-- [rand.adapt.ibits]/2: `y₀`. -/
def y0 (P : IndependentBitsParams) : Nat := P.y0For P.n
/-- [rand.adapt.ibits]/2: `y₁`. -/
def y1 (P : IndependentBitsParams) : Nat := P.y1For P.n

/-- [rand.adapt.ibits]/2, note: "The relation
`w = n₀ w₀ + (n - n₀)(w₀ + 1)` always holds" (for any positive `n`). -/
theorem w_eq_for (P : IndependentBitsParams) (n : Nat) (hn : 0 < n) :
    P.w = P.n0For n * P.w0For n + (n - P.n0For n) * (P.w0For n + 1) := by
  unfold n0For w0For
  have hlt := Nat.mod_lt P.w hn
  have hsub : n - (n - P.w % n) = P.w % n := by omega
  rw [hsub]
  have h := Nat.div_add_mod P.w n
  have h2 : (n - P.w % n) * (P.w / n) + P.w % n * (P.w / n) = n * (P.w / n) := by
    rw [← Nat.add_mul]; congr 1; omega
  rw [Nat.mul_succ]; omega

/-- [rand.adapt.ibits]/2, note, for the `n` selected by the draft
(`n` is positive whenever `⌈w / m⌉` is, e.g. when `0 < w` and `0 < m`). -/
theorem w_eq (P : IndependentBitsParams) (hn : 0 < P.n) :
    P.w = P.n0 * P.w0 + (P.n - P.n0) * (P.w0 + 1) := P.w_eq_for P.n hn

/-- [rand.adapt.ibits]/4: `u = e() - e.min()`. -/
def raw (P : IndependentBitsParams) (s : P.State) : Nat × P.State :=
  let (v, s') := P.E.call s
  (v - P.E.min, s')

/-- [rand.adapt.ibits]/3,/4: one of the two `for` loops: `k` iterations of
```
do u = e() - e.min(); while (u ≥ y);
S = 2^b · S + u mod 2^b;
```
relating the initial `S` and base state to the final ones. -/
inductive Loop (P : IndependentBitsParams) (b y : Nat) :
    Nat → Nat → P.State → Nat → P.State → Prop where
  | zero {S s} : Loop P b y 0 S s S s
  | succ {k S s u s₁ S' s'} :
      Until P.raw (fun u => decide (u < y)) s u s₁ →
      Loop P b y k (2 ^ b * S + u % 2 ^ b) s₁ S' s' →
      Loop P b y (k + 1) S s S' s'

/-- [rand.adapt.ibits]/3,/4: `operator()` as a relation: from base state
`s`, the engine yields the quantity `S` and leaves the base engine in state
`s'`: the first loop runs `n₀` times with `w₀` bits and bound `y₀`, the
second `n - n₀` times with `w₀ + 1` bits and bound `y₁`. (The loops are
rejection loops, so the draft's algorithm need not terminate for an arbitrary
base engine; hence a relation.) -/
def Call (P : IndependentBitsParams) (s : P.State) (S : Nat) (s' : P.State) : Prop :=
  ∃ S₁ s₁, Loop P P.w0 P.y0 P.n0 0 s S₁ s₁ ∧ Loop P (P.w0 + 1) P.y1 (P.n - P.n0) S₁ s₁ S s'

/-- Executable version of one loop, giving up after `fuel` invocations of the
base engine per value. -/
def loopFuel (P : IndependentBitsParams) (fuel b y : Nat) :
    Nat → Nat → P.State → Option (Nat × P.State)
  | 0, S, s => some (S, s)
  | k + 1, S, s =>
    match untilFuel P.raw (fun u => decide (u < y)) fuel s with
    | none => none
    | some (u, s₁) => loopFuel P fuel b y k (2 ^ b * S + u % 2 ^ b) s₁

/-- Executable `operator()` with a bound on the number of rejections. -/
def callFuel (P : IndependentBitsParams) (fuel : Nat) (s : P.State) : Option (Nat × P.State) :=
  match P.loopFuel fuel P.w0 P.y0 P.n0 0 s with
  | none => none
  | some (S₁, s₁) => P.loopFuel fuel (P.w0 + 1) P.y1 (P.n - P.n0) S₁ s₁

/-- The executable loop computes a result of the specified loop. -/
theorem loopFuel_sound (P : IndependentBitsParams) (fuel b y k S : Nat) (s : P.State)
    (S' : Nat) (s' : P.State) (h : P.loopFuel fuel b y k S s = some (S', s')) :
    Loop P b y k S s S' s' := by
  induction k generalizing S s with
  | zero => simp [loopFuel] at h; obtain ⟨rfl, rfl⟩ := h; exact .zero
  | succ k ih =>
    simp only [loopFuel] at h
    cases hu : untilFuel P.raw (fun u => decide (u < y)) fuel s with
    | none => rw [hu] at h; cases h
    | some r =>
      obtain ⟨u, s₁⟩ := r
      rw [hu] at h
      exact .succ (untilFuel_sound _ _ _ _ _ _ hu) (ih _ _ h)

/-- The executable `operator()` computes a result allowed by
[rand.adapt.ibits]/3,/4. -/
theorem callFuel_sound (P : IndependentBitsParams) (fuel : Nat) (s : P.State) (S : Nat)
    (s' : P.State) (h : P.callFuel fuel s = some (S, s')) : P.Call s S s' := by
  unfold callFuel at h
  cases h1 : P.loopFuel fuel P.w0 P.y0 P.n0 0 s with
  | none => rw [h1] at h; cases h
  | some r =>
    obtain ⟨S₁, s₁⟩ := r
    rw [h1] at h
    exact ⟨S₁, s₁, loopFuel_sound P _ _ _ _ _ _ _ _ h1, loopFuel_sound P _ _ _ _ _ _ _ _ h⟩

/-- The specified loop is deterministic. -/
theorem Loop.unique {P : IndependentBitsParams} {b y k S : Nat} {s : P.State} {S₁ S₂ : Nat}
    {s₁ s₂ : P.State} (h₁ : Loop P b y k S s S₁ s₁) (h₂ : Loop P b y k S s S₂ s₂) :
    S₁ = S₂ ∧ s₁ = s₂ := by
  induction h₁ with
  | zero => cases h₂; exact ⟨rfl, rfl⟩
  | succ hu _ ih =>
    cases h₂ with
    | succ hu' hl' =>
      obtain ⟨rfl, rfl⟩ := hu.unique hu'
      exact ih hl'

/-- [rand.adapt.ibits]/4: the result of `operator()` is uniquely determined
(by the base engine's sequence). -/
theorem Call.unique {P : IndependentBitsParams} {s : P.State} {S S' : Nat} {s₁ s₂ : P.State}
    (h₁ : P.Call s S s₁) (h₂ : P.Call s S' s₂) : S = S' ∧ s₁ = s₂ := by
  obtain ⟨A, a, ha, ha'⟩ := h₁
  obtain ⟨B, b, hb, hb'⟩ := h₂
  obtain ⟨rfl, rfl⟩ := ha.unique hb
  exact ha'.unique hb'

/-- Each loop iteration appends `b` bits: if `S < 2^a` before `k`
iterations, then `S < 2^{a + k·b}` afterwards. -/
theorem Loop.bound {P : IndependentBitsParams} {b y k S : Nat} {s : P.State} {S' : Nat}
    {s' : P.State} (h : Loop P b y k S s S' s') (a : Nat) (hS : S < 2 ^ a) :
    S' < 2 ^ (a + k * b) := by
  induction h generalizing a with
  | zero => simpa using hS
  | @succ k S s u s₁ S' s' _ _ ih =>
    have hb := Nat.two_pow_pos b
    have h1 : 2 ^ b * S + u % 2 ^ b < 2 ^ (a + b) := by
      have hm := Nat.mod_lt u hb
      have : 2 ^ b * (S + 1) ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_left _ hS
      rw [Nat.pow_add, Nat.mul_comm (2 ^ a)]
      rw [Nat.mul_succ] at this
      omega
    have := ih (a + b) h1
    have e : a + b + k * b = a + (k + 1) * b := by rw [Nat.succ_mul]; omega
    rw [e] at this; exact this

/-- [rand.adapt.ibits]/2,/4 and the synopsis (`max() { return 2^w - 1; }`):
the quantity `S` consists of exactly `w` bits, so it lies in
`[min(), max()]`. -/
theorem Call.lt_two_pow {P : IndependentBitsParams} (hn : 0 < P.n) {s : P.State} {S : Nat}
    {s' : P.State} (h : P.Call s S s') : S < 2 ^ P.w := by
  obtain ⟨S₁, s₁, h1, h2⟩ := h
  have b1 := h1.bound 0 (by simp)
  have b2 := h2.bound _ b1
  have e := P.w_eq hn
  have : 0 + P.n0 * P.w0 + (P.n - P.n0) * (P.w0 + 1) = P.w := by omega
  rw [this] at b2; exact b2

/-- [rand.adapt.ibits] synopsis: `min() { return 0; }`. -/
def min (_ : IndependentBitsParams) : Nat := 0

/-- [rand.adapt.ibits] synopsis: `max() { return 2^w - 1; }`. -/
def max (P : IndependentBitsParams) : Nat := 2 ^ P.w - 1

/-- [rand.adapt.ibits] synopsis with [rand.req.adapt]:
`independent_bits_engine()`. -/
def default (P : IndependentBitsParams) : P.State := P.E.default

/-- [rand.adapt.ibits] synopsis with [rand.req.adapt]:
`explicit independent_bits_engine(const Engine& e)` / `(Engine&& e)`. -/
def ofBase (P : IndependentBitsParams) (e : P.E.State) : P.State := e

/-- [rand.adapt.ibits] synopsis with [rand.req.adapt]:
`explicit independent_bits_engine(result_type s)`. -/
def ofValue (P : IndependentBitsParams) (s : Nat) : P.State := P.E.ofValue s

/-- [rand.adapt.ibits] synopsis with [rand.req.adapt]:
`template<class Sseq> explicit independent_bits_engine(Sseq& q)`. -/
def ofSeq (P : IndependentBitsParams) {ε : Type} (q : Sseq ε) : Except ε P.State := P.E.ofSeq q

/-- [rand.adapt.ibits] synopsis: `base()`. -/
def base (P : IndependentBitsParams) (st : P.State) : P.E.State := st

/-- [rand.adapt.ibits]/6: "The textual representation consists of the
textual representation of `e`." -/
def text (P : IndependentBitsParams) (st : P.State) : List Nat := P.E.text st

/-- [rand.adapt.ibits]/1: "the size of the state is the size of `e`'s
state". -/
def stateSize (baseSize : Nat) : Nat := baseSize

/-- [rand.adapt.general]/2: no complexity other than constant is stated in
[rand.adapt.ibits] beyond [rand.req.adapt]. -/
def complexity : EngineOp → Complexity := complexityOf fun
  | .min | .max | .base => none
  | _ => some .perRequirements

end IndependentBitsParams

/-! ## [rand.adapt.shuf] Class template `shuffle_order_engine` -/

/-- [rand.adapt.shuf]/1: the state of a `shuffle_order_engine` object: "the
state `eᵢ` of its base engine `e`, an additional value `Y` of the type
delivered by `e`, and an additional sequence `V` of `k` values also of the
type delivered by `e`". -/
structure ShuffleOrderState (E : EngineModel) where
  /-- The base engine. -/
  e : E.State
  /-- The table `V[k]`. -/
  V : List Nat
  /-- The value `Y`. -/
  Y : Nat

/-- [rand.adapt.shuf] synopsis: `shuffle_order_engine<Engine, k>`. -/
structure ShuffleOrderParams where
  /-- The base engine type `Engine`. -/
  E : EngineModel
  /-- `table_size`. -/
  k : Nat

namespace ShuffleOrderParams

/-- [rand.adapt.shuf]/4: "The following relation shall hold: `0 < k`." -/
def Relations (P : ShuffleOrderParams) : Prop := 0 < P.k

instance (P : ShuffleOrderParams) : Decidable P.Relations := inferInstanceAs (Decidable (_ < _))

/-- [rand.adapt.general]/6 applied to [rand.adapt.shuf]/4. -/
def conformance (P : ShuffleOrderParams) : Conformance := instantiation P.Relations

/-- [rand.adapt.shuf]/2, first bullet:
`j = ⌊k · (Y - e_min) / (e_max - e_min + 1)⌋`. -/
def index (P : ShuffleOrderParams) (Y : Nat) : Nat :=
  P.k * (Y - P.E.min) / (P.E.max - P.E.min + 1)

/-- [rand.adapt.shuf]/2,/3: `operator()`: "Set `Y` to `V_j` and then set
`V_j` to `e()`"; the generation algorithm "yields the last value of `Y`
produced while advancing `e`'s state". -/
def call (P : ShuffleOrderParams) (st : ShuffleOrderState P.E) : Nat × ShuffleOrderState P.E :=
  let j := P.index st.Y
  let Y := st.V.getD j 0
  let (v, e') := P.E.call st.e
  (Y, { e := e', V := st.V.set j v, Y := Y })

/-- [rand.adapt.shuf] synopsis: `min() { return Engine::min(); }`. -/
def min (P : ShuffleOrderParams) : Nat := P.E.min

/-- [rand.adapt.shuf] synopsis: `max() { return Engine::max(); }`. -/
def max (P : ShuffleOrderParams) : Nat := P.E.max

/-- [rand.adapt.shuf]/6: "each constructor that is not a copy constructor
initializes `V[0], …, V[k - 1]` and `Y`, in that order, with values returned
by successive invocations of `e()`"; here for
`explicit shuffle_order_engine(const Engine& e)` / `(Engine&& e)`. -/
def ofBase (P : ShuffleOrderParams) (e : P.E.State) : ShuffleOrderState P.E :=
  let (V, e₁) := draw P.E.call P.k e
  let (Y, e₂) := P.E.call e₁
  { e := e₂, V := V, Y := Y }

/-- [rand.adapt.shuf]/6 with [rand.req.adapt]: `shuffle_order_engine()`. -/
def default (P : ShuffleOrderParams) : ShuffleOrderState P.E := P.ofBase P.E.default

/-- [rand.adapt.shuf]/6 with [rand.req.adapt]:
`explicit shuffle_order_engine(result_type s)`. -/
def ofValue (P : ShuffleOrderParams) (s : Nat) : ShuffleOrderState P.E := P.ofBase (P.E.ofValue s)

/-- [rand.adapt.shuf]/6 with [rand.req.adapt]:
`template<class Sseq> explicit shuffle_order_engine(Sseq& q)`. -/
def ofSeq (P : ShuffleOrderParams) {ε : Type} (q : Sseq ε) : Except ε (ShuffleOrderState P.E) :=
  (P.E.ofSeq q).map P.ofBase

/-- [rand.adapt.shuf] synopsis: `base()`. -/
def base (P : ShuffleOrderParams) (st : ShuffleOrderState P.E) : P.E.State := st.e

/-- [rand.adapt.shuf]/5: "The textual representation consists of the textual
representation of `e`, followed by the `k` values of `V`, followed by the
value of `Y`." -/
def text (P : ShuffleOrderParams) (st : ShuffleOrderState P.E) : List Nat :=
  P.E.text st.e ++ st.V ++ [st.Y]

/-- [rand.adapt.shuf]/1: "The size of the state is the size of `e`'s state
plus `k + 1`." -/
def stateSize (P : ShuffleOrderParams) (baseSize : Nat) : Nat := baseSize + P.k + 1

/-- [rand.adapt.shuf]: the adaptor as an `EngineModel`. -/
def engine (P : ShuffleOrderParams) : EngineModel where
  State := ShuffleOrderState P.E
  min := P.min
  max := P.max
  call := P.call
  default := P.default
  ofValue := P.ofValue
  ofSeq := P.ofSeq
  text := P.text

/-- [rand.adapt.general]/2: no complexity other than constant is stated in
[rand.adapt.shuf] beyond [rand.req.adapt]. -/
def complexity : EngineOp → Complexity := complexityOf fun
  | .min | .max | .base => none
  | _ => some .perRequirements

/-- [rand.adapt.general]/4: the `Sseq&` constructor throws what and when the
base engine's does. -/
theorem ofSeq_throws (P : ShuffleOrderParams) {ε : Type} (q : Sseq ε) (x : ε) :
    P.ofSeq q = .error x ↔ P.E.ofSeq q = .error x := by
  unfold ofSeq; cases P.E.ofSeq q <;> simp [Except.map]

/-- [rand.adapt.shuf]/2: for `Y` in the base engine's range, `j` is a valid
index into `V`: `j < k`. -/
theorem index_lt (P : ShuffleOrderParams) (Y : Nat) (h : Y ≤ P.E.max) (hk : 0 < P.k) :
    P.index Y < P.k := by
  unfold index
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hk

/-- [rand.adapt.shuf]/6: construction fills exactly `k` table entries. -/
theorem ofBase_V_length (P : ShuffleOrderParams) (e : P.E.State) : (P.ofBase e).V.length = P.k := by
  have := draw_length P.E.call P.k e
  simp only [ofBase]; exact this

/-- [rand.adapt.shuf]/2: the transition keeps the table size. -/
theorem call_V_length (P : ShuffleOrderParams) (st : ShuffleOrderState P.E) :
    (P.call st).2.V.length = st.V.length := by simp [call]

/-- [rand.adapt.shuf]/6: construction invokes `e()` exactly `k + 1` times. -/
theorem ofBase_e (P : ShuffleOrderParams) (e : P.E.State) :
    (P.ofBase e).e = P.E.discard (P.k + 1) e := by
  show _ = iter P.E.advance (P.k + 1) e
  rw [iter_add]; simp only [ofBase]; rw [draw_state]; rfl

/-- [rand.adapt.shuf]/2: each call invokes `e()` exactly once. -/
theorem call_e (P : ShuffleOrderParams) (st : ShuffleOrderState P.E) :
    (P.call st).2.e = P.E.advance st.e := rfl

end ShuffleOrderParams

/-- A toy base engine for checks: a counter delivering `0, 1, 2, …, 9, 0, …`. -/
@[reducible] def counterEngine : EngineModel where
  State := Nat
  min := 0
  max := 9
  call := fun s => (s % 10, s + 1)
  default := 0
  ofValue := fun s => s
  ofSeq := fun q => seedWith q 1 (fun a => a.getD 0 0)
  text := fun s => [s]

-- [rand.adapt.disc]/2: with `p = 5`, `r = 2`: deliver 2 values, skip 3.
#guard (draw (DiscardBlockParams.mk counterEngine 5 2).call 6
  (DiscardBlockParams.mk counterEngine 5 2).default).1 = [0, 1, 5, 6, 0, 1]
#guard (DiscardBlockParams.mk counterEngine 5 2).conformance = .wellFormed
#guard (DiscardBlockParams.mk counterEngine 2 5).conformance = .illFormed
-- [rand.adapt.disc]/5: textual representation.
#guard (DiscardBlockParams.mk counterEngine 5 2).text ⟨(7 : Nat), 1⟩ = [7, 1]
-- [rand.adapt.shuf]/2,/6: `k = 2` over the counter: V = [0, 1], Y = 2.
#guard (ShuffleOrderParams.mk counterEngine 2).default.V = [0, 1]
#guard (ShuffleOrderParams.mk counterEngine 2).default.Y = 2
#guard (draw (ShuffleOrderParams.mk counterEngine 2).call 5
  (ShuffleOrderParams.mk counterEngine 2).default).1 = [0, 3, 4, 5, 1]
-- [rand.adapt.ibits]/2: base range `R = 10`, `w = 5`: `m = 3`, `n = 2`.
#guard (IndependentBitsParams.mk counterEngine 5 8).R = 10
#guard (IndependentBitsParams.mk counterEngine 5 8).m = 3
#guard (IndependentBitsParams.mk counterEngine 5 8).n = 2
#guard (IndependentBitsParams.mk counterEngine 5 8).w0 = 2
#guard (IndependentBitsParams.mk counterEngine 5 8).n0 = 1
#guard (IndependentBitsParams.mk counterEngine 5 8).y0 = 8
#guard (IndependentBitsParams.mk counterEngine 5 8).y1 = 8
-- [rand.adapt.ibits]/4: from the counter at 7: u = 7 (2 bits: 3); then 8, 9
-- are rejected (≥ y₁ = 8), u = 0 (3 bits: 0): S = 3·8 + 0 = 24.
#guard ((IndependentBitsParams.mk counterEngine 5 8).callFuel 10 (7 : Nat)).map
  (fun r => (r.1, (r.2 : Nat))) = some (24, 11)
#guard ((IndependentBitsParams.mk counterEngine 5 8).callFuel 2 (7 : Nat)).isNone

end CppStd.Numerics.Part02
