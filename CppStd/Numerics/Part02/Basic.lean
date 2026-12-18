import CppStd.Core

/-!
# [rand.eng.general], [rand.adapt.general]: shared vocabulary for random number engines

The engines and engine adaptors of [rand.eng] and [rand.adapt] are modelled
over mathematical integers (`Nat`): a value of the unsigned integer type
`UIntType` with `numeric_limits<UIntType>::digits = D` is a natural number
below `2 ^ D`.  The requirements tables of [rand.req.seedseq], [rand.req.urbg],
[rand.req.eng] and [rand.req.adapt] are owned by another unit; the minimal
part of them this unit needs is restated locally here.
-/

namespace CppStd.Numerics.Part02

/-! ## Iteration and little-endian packing helpers -/

/-- Apply a state transition `k` times (used for "advance the state `k`
times", [rand.req.eng] `discard`, [rand.adapt.disc]/2). -/
def iter {σ : Type} (f : σ → σ) : Nat → σ → σ
  | 0, s => s
  | k + 1, s => iter f k (f s)

/-- [rand.eng.general]: `iter` composes additively. -/
theorem iter_add {σ : Type} (f : σ → σ) (a b : Nat) (s : σ) :
    iter f (a + b) s = iter f b (iter f a s) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_add]; simp [iter, ih]

/-- Invoke a generating function `k` times, collecting the delivered values in
order together with the final state ("`k` successive invocations of `e`",
[rand.eng.sub]/7, [rand.adapt.shuf]/6, [rand.util.canonical]/1). -/
def draw {σ : Type} (f : σ → Nat × σ) : Nat → σ → List Nat × σ
  | 0, s => ([], s)
  | k + 1, s =>
    let (v, s₁) := f s
    let (vs, s₂) := draw f k s₁
    (v :: vs, s₂)

/-- `draw f k` delivers exactly `k` values, i.e. performs exactly `k`
invocations ([rand.eng.sub]/8, [rand.util.canonical]/5). -/
theorem draw_length {σ : Type} (f : σ → Nat × σ) (k : Nat) (s : σ) :
    (draw f k s).1.length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [draw, ih]

/-- The state after `draw f k` is the state after `k` invocations. -/
theorem draw_state {σ : Type} (f : σ → Nat × σ) (k : Nat) (s : σ) :
    (draw f k s).2 = iter (fun s => (f s).2) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [draw, iter, ih]

/-- Every value delivered by `draw` satisfies a property that every
invocation guarantees. -/
theorem draw_all {σ : Type} (f : σ → Nat × σ) (P : Nat → Prop)
    (h : ∀ s, P (f s).1) (k : Nat) (s : σ) : ∀ v ∈ (draw f k s).1, P v := by
  induction k generalizing s with
  | zero => intro v hv; simp [draw] at hv
  | succ k ih =>
    intro v hv
    simp only [draw, List.mem_cons] at hv
    cases hv with
    | inl h1 => rw [h1]; exact h s
    | inr h1 => exact ih _ v h1

/-- The value delivered by the `k`-th consecutive invocation (`k ≥ 1`) of a
generating function, starting from state `s` ([rand.predef] "the 10000th
consecutive invocation"); `0` for `k = 0`. Tail recursive. -/
def nthCall {σ : Type} (f : σ → Nat × σ) (k : Nat) (s : σ) : Nat :=
  go k 0 s
where
  /-- Loop of `nthCall`. -/
  go : Nat → Nat → σ → Nat
    | 0, last, _ => last
    | k + 1, _, s => let (v, s') := f s; go k v s'

/-- The sum `∑_{j} a_j · B^j` of a digit sequence, least significant first
(the sums `∑ a_{…+j} · 2^{32j}` of [rand.eng.lcong]/6, [rand.eng.mers]/8,
[rand.eng.sub]/7,/9, [rand.eng.philox]/10 with `B = 2^32`; the counter `Z` of
[rand.eng.philox]/1 with `B = 2^w`; formula [rand.gencanonical] with `B = R`). -/
def packBase (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + B * packBase B as

/-- `∑_{j} a_j · 2^{32j}`. -/
def pack32 (as : List Nat) : Nat := packBase (2 ^ 32) as

/-- A sequence of `k` base-`B` digits denotes a value below `B^k`. -/
theorem packBase_lt (B : Nat) (as : List Nat) (h : ∀ a ∈ as, a < B) :
    packBase B as < B ^ as.length := by
  induction as with
  | nil => simp [packBase]
  | cons a as ih =>
    have ha : a < B := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [packBase, List.length_cons, Nat.pow_succ]
    have : B * packBase B as + B ≤ B * B ^ as.length := by
      have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ih')
      simpa [Nat.mul_succ] using this
    rw [Nat.mul_comm (B ^ as.length) B]
    omega

/-- The `k` base-`B` digits of `v`, least significant first (inverse of
`packBase` modulo `B^k`). -/
def unpackBase (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => v % B :: unpackBase B k (v / B)

/-- `unpackBase` yields exactly `k` digits. -/
theorem unpackBase_length (B k v : Nat) : (unpackBase B k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [unpackBase, ih]

/-- Each digit produced by `unpackBase` is below the base. -/
theorem unpackBase_lt (B k v : Nat) (hB : 0 < B) : ∀ a ∈ unpackBase B k v, a < B := by
  induction k generalizing v with
  | zero => intro a ha; simp [unpackBase] at ha
  | succ k ih =>
    intro a ha
    simp only [unpackBase, List.mem_cons] at ha
    cases ha with
    | inl h => rw [h]; exact Nat.mod_lt _ hB
    | inr h => exact ih _ a h

/-- Round trip: packing the `k` digits of `v` gives `v mod B^k`. -/
theorem packBase_unpackBase (B k v : Nat) :
    packBase B (unpackBase B k v) = v % B ^ k := by
  induction k generalizing v with
  | zero => simp [unpackBase, packBase, Nat.mod_one]
  | succ k ih =>
    simp only [unpackBase, packBase, ih]
    rw [Nat.pow_succ, Nat.mul_comm (B ^ k) B, Nat.mod_mul]

/-- `⌈a / b⌉` for natural numbers (`⌈w / 32⌉` in [rand.eng.mers]/8,
[rand.eng.sub]/7,/9, [rand.eng.philox]/10; `⌈w / m⌉` in [rand.adapt.ibits]/2). -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- `ceilDiv a b` is the least `k` with `a ≤ k * b`. -/
theorem ceilDiv_spec (a b : Nat) (hb : 0 < b) :
    a ≤ ceilDiv a b * b ∧ ∀ k, a ≤ k * b → ceilDiv a b ≤ k := by
  unfold ceilDiv
  constructor
  · have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm]; omega
  · intro k hk
    have : (a + b - 1) / b < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]; omega
    omega

/-- `⌈log₂ m⌉` for `m ≥ 1`: the least `e` with `m ≤ 2^e`. -/
def ceilLog2 (m : Nat) : Nat := if m ≤ 1 then 0 else (m - 1).log2 + 1

/-- `ceilLog2 m` is the least exponent `e` with `m ≤ 2^e`. -/
theorem ceilLog2_spec (m : Nat) (_hm : 0 < m) :
    m ≤ 2 ^ ceilLog2 m ∧ ∀ e, m ≤ 2 ^ e → ceilLog2 m ≤ e := by
  unfold ceilLog2
  split
  · exact ⟨by simp; omega, fun _ _ => Nat.zero_le _⟩
  · next h =>
    constructor
    · have := @Nat.lt_log2_self (m - 1); omega
    · intro e he
      have h0 : m - 1 ≠ 0 := by omega
      have : (m - 1).log2 < e := (Nat.log2_lt h0).2 (by omega)
      omega

/-! ## Seed sequences ([rand.req.seedseq], restated minimally) -/

/-- [rand.req.seedseq] (owned by that subclause): the part of a seed sequence
`q` of type `Sseq` used by the engines: `q.generate(a + 0, a + len)` fills an
array of `len` 32-bit quantities, or exits via an exception of type `ε`. -/
structure Sseq (ε : Type) where
  /-- `q.generate(rb, re)` for a range of the given length. -/
  generate : Nat → Except ε (List Nat)

/-- [rand.req.seedseq]: `generate` fills the whole range with 32-bit
quantities. -/
def Sseq.Lawful {ε : Type} (q : Sseq ε) : Prop :=
  ∀ len as, q.generate len = .ok as → as.length = len ∧ ∀ a ∈ as, a < 2 ^ 32

/-- The common shape of every `template<class Sseq> explicit X(Sseq& q)`
constructor and `seed(Sseq& q)` in [rand.eng] and [rand.adapt]: invoke
`q.generate` on an array of `len` elements, then compute the state from the
array. -/
def seedWith {ε σ : Type} (q : Sseq ε) (len : Nat) (f : List Nat → σ) : Except ε σ :=
  (q.generate len).map f

/-- [rand.eng.general]/4, [rand.adapt.general]/4: a function with a parameter
`q` of type `Sseq&` throws what and when the invocation of `q.generate`
throws. -/
theorem seedWith_throws {ε σ : Type} (q : Sseq ε) (len : Nat) (f : List Nat → σ) (e : ε) :
    seedWith q len f = .error e ↔ q.generate len = .error e := by
  unfold seedWith
  cases q.generate len <;> simp [Except.map]

/-- [rand.eng.general]/3,/4: if `q.generate` does not throw, neither does the
function, and the state is the specified function of the generated array. -/
theorem seedWith_ok {ε σ : Type} (q : Sseq ε) (len : Nat) (f : List Nat → σ) (as : List Nat)
    (h : q.generate len = .ok as) : seedWith q len f = .ok (f as) := by
  simp [seedWith, h, Except.map]

/-! ## Random number engines ([rand.req.eng], restated minimally) -/

/-- [rand.req.eng], [rand.req.adapt] (owned by those subclauses), as far as
this unit needs: the abstract model of a random number engine type `E`.
Values of `result_type` are natural numbers. -/
structure EngineModel where
  /-- The state `eᵢ` of an object. -/
  State : Type
  /-- `E::min()`. -/
  min : Nat
  /-- `E::max()`. -/
  max : Nat
  /-- `e()`: advances the state by the transition algorithm TA and returns
  the value of the generation algorithm GA. -/
  call : State → Nat × State
  /-- `E()`: the default-constructed state. -/
  default : State
  /-- `E(s)` / `e.seed(s)` for a value `s` of `result_type`. -/
  ofValue : Nat → State
  /-- `E(q)` / `e.seed(q)` for a seed sequence `q`. -/
  ofSeq : {ε : Type} → Sseq ε → Except ε State
  /-- The textual representation written by `operator<<`: a sequence of
  integers. -/
  text : State → List Nat

namespace EngineModel

/-- [rand.req.eng]: the transition algorithm alone. -/
def advance (E : EngineModel) (s : E.State) : E.State := (E.call s).2

/-- [rand.req.eng]: `e.discard(z)` advances the state as if by `z`
consecutive calls `e()`. -/
def discard (E : EngineModel) (z : Nat) (s : E.State) : E.State := iter E.advance z s

/-- [rand.req.eng]: `x == y` — modelled as equality of textual
representations (the representation from which the state is restored). -/
def eq (E : EngineModel) (x y : E.State) : Bool := E.text x == E.text y

/-- The value produced by the `k`-th consecutive invocation of a
default-constructed object ([rand.predef]). -/
def nthOfDefault (E : EngineModel) (k : Nat) : Nat := nthCall E.call k E.default

/-- [rand.req.eng]: `discard(a + b)` is `discard(a)` followed by
`discard(b)`. -/
theorem discard_add (E : EngineModel) (a b : Nat) (s : E.State) :
    E.discard (a + b) s = E.discard b (E.discard a s) := iter_add _ a b s

/-- `operator==` is reflexive. -/
theorem eq_refl (E : EngineModel) (x : E.State) : E.eq x x = true := by simp [eq]

/-- `operator==` is symmetric. -/
theorem eq_symm (E : EngineModel) (x y : E.State) : E.eq x y = E.eq y x := by
  simp [eq, Bool.beq_comm]

end EngineModel

/-! ## [rand.eng.general]/2,/3, [rand.adapt.general]/2,/3: complexity and exceptions -/

/-- The operations of a random number engine or engine adaptor type: those
shown in the synopses of [rand.eng] and [rand.adapt], and those which
[rand.eng.general]/5 and [rand.adapt.general]/5 say are described in
[rand.req.eng] / [rand.req.adapt] only. -/
inductive EngineOp where
  | min | max
  | defaultCtor | valueCtor | seqCtor
  /-- Adaptors only: construction from a base engine (copy or move). -/
  | baseCtor
  | seedDefault | seedValue | seedSeq
  /-- `philox_engine::set_counter`. -/
  | setCounter
  | equal | notEqual
  | call | discard
  /-- Adaptors only: `base()`. -/
  | base
  | insert | extract
  | copyCtor | copyAssign
  deriving Repr, DecidableEq

/-- A complexity statement. -/
inductive Complexity where
  /-- Constant. -/
  | constant
  /-- 𝒪(`n`) for the given quantity. -/
  | linear (n : Nat)
  /-- Exactly the given number of invocations of an underlying generator. -/
  | exactInvocations (count : Nat)
  /-- Specified by [rand.req.eng] / [rand.req.adapt] (outside this unit). -/
  | perRequirements
  deriving Repr, DecidableEq

/-- What a function may throw. -/
inductive Throws where
  /-- Throws nothing. -/
  | nothing
  /-- Throws what and when the invocation of `q.generate` throws. -/
  | whatSseqGenerateThrows
  deriving Repr, DecidableEq

/-- [rand.eng.general]/2, [rand.adapt.general]/2: "Except where specified
otherwise, the complexity of each function specified in [rand.eng] is
constant": the complexity of an operation given the explicit statements
(`specified`) of the engine's own subclause. -/
def complexityOf (specified : EngineOp → Option Complexity) (op : EngineOp) : Complexity :=
  (specified op).getD .constant

/-- [rand.eng.general]/3,/4, [rand.adapt.general]/3,/4: "Except where
specified otherwise, no function described in [rand.eng] throws an
exception"; the functions with a parameter `q` of type `Sseq&` (for `Sseq`
other than `seed_seq`) throw what and when `q.generate` throws. -/
def throwsOf : EngineOp → Throws
  | .seqCtor | .seedSeq => .whatSseqGenerateThrows
  | _ => .nothing

/-- [rand.eng.general]/3: exactly the two `Sseq&` functions can throw. -/
theorem throwsOf_nothing_iff (op : EngineOp) :
    throwsOf op = .nothing ↔ op ≠ .seqCtor ∧ op ≠ .seedSeq := by
  cases op <;> simp [throwsOf]

/-! ## [rand.eng.general]/6, [rand.adapt.general]/6: required relationships -/

/-- [rand.eng.general]/6, [rand.adapt.general]/6: "A program instantiating
any of these templates is ill-formed if any such required relationship fails
to hold." `relations` is the conjunction of the relations the template's
subclause requires of its constant template parameters. -/
def instantiation (relations : Prop) [Decidable relations] : Conformance :=
  if relations then .wellFormed else .illFormed

/-- [rand.eng.general]/6: an instantiation is well-formed exactly when the
required relationships hold. -/
theorem instantiation_wellFormed_iff (relations : Prop) [Decidable relations] :
    instantiation relations = .wellFormed ↔ relations := by
  unfold instantiation; split <;> simp [*]

/-! ## [rand.eng.general]/7: which types qualify as seed sequences -/

/-- [rand.eng.general]/7: the implementation's (unspecified) determination of
whether a type `Sseq` qualifies as a seed sequence, for an engine or adaptor
type `X`. `Ty` is the universe of types the program may pass. -/
structure SeedSeqQualification (Ty : Type) where
  /-- [conv] (owned elsewhere): `Sseq` is implicitly convertible to
  `X::result_type`. -/
  convertibleToResultType : Ty → Prop
  /-- "The extent to which an implementation determines that a type cannot be
  a seed sequence is unspecified". -/
  qualifies : Ty → Bool
  /-- "as a minimum a type shall not qualify as a seed sequence if it is
  implicitly convertible to `X::result_type`". -/
  minimum : ∀ t, convertibleToResultType t → qualifies t = false

/-- The classification of the choice left open by [rand.eng.general]/7. -/
def SeedSeqQualification.behaviorClass : BehaviorClass := .unspecified

/-- [rand.eng.general]/7: `template<class Sseq> explicit X(Sseq& q)` and
`template<class Sseq> void seed(Sseq& q)` participate in overload resolution
for an argument type `t` only if `t` qualifies as a seed sequence. The
function takes the operation so that only the two templates are affected. -/
def SeedSeqQualification.participates {Ty : Type} (Q : SeedSeqQualification Ty)
    (op : EngineOp) (t : Ty) : Bool :=
  match op with
  | .seqCtor | .seedSeq => Q.qualifies t
  | _ => true

/-- [rand.eng.general]/7: for a type implicitly convertible to
`X::result_type`, neither template participates in overload resolution (so
`X(s)` with an integer `s` selects `X(result_type)`). -/
theorem SeedSeqQualification.not_participates {Ty : Type} (Q : SeedSeqQualification Ty)
    (t : Ty) (h : Q.convertibleToResultType t) :
    Q.participates .seqCtor t = false ∧ Q.participates .seedSeq t = false := by
  simp [participates, Q.minimum t h]

/-! ## Rejection loops -/

/-- `do a = f(); while (!ok(a));` as a relation: starting in state `s`,
`f` is invoked until it delivers a value satisfying `ok`; that value is `a`
and the final state is `s'` ([rand.adapt.ibits]/4, [rand.util.canonical]/2). -/
inductive Until {σ α : Type} (f : σ → α × σ) (ok : α → Bool) : σ → α → σ → Prop where
  | done {s a s'} : f s = (a, s') → ok a = true → Until f ok s a s'
  | retry {s a s₁ b s'} : f s = (a, s₁) → ok a = false → Until f ok s₁ b s' →
      Until f ok s b s'

/-- Executable rejection loop with a bound on the number of invocations;
`none` if no acceptable value was delivered within `fuel` invocations. -/
def untilFuel {σ α : Type} (f : σ → α × σ) (ok : α → Bool) : Nat → σ → Option (α × σ)
  | 0, _ => none
  | fuel + 1, s =>
    let (a, s') := f s
    if ok a then some (a, s') else untilFuel f ok fuel s'

/-- A result of the bounded loop is a result of the specified loop. -/
theorem untilFuel_sound {σ α : Type} (f : σ → α × σ) (ok : α → Bool) (fuel : Nat) (s : σ)
    (a : α) (s' : σ) (h : untilFuel f ok fuel s = some (a, s')) : Until f ok s a s' := by
  induction fuel generalizing s with
  | zero => simp [untilFuel] at h
  | succ fuel ih =>
    simp only [untilFuel] at h
    cases hf : f s with
    | mk b s₁ =>
      rw [hf] at h
      by_cases hb : ok b = true
      · simp [hb] at h
        exact .done (by rw [hf, h.1, h.2]) (h.1 ▸ hb)
      · simp [hb] at h
        exact .retry hf (by simpa using hb) (ih s₁ h)

/-- The rejection loop is deterministic: its result is unique. -/
theorem Until.unique {σ α : Type} {f : σ → α × σ} {ok : α → Bool} {s : σ} {a b : α}
    {s₁ s₂ : σ} (h₁ : Until f ok s a s₁) (h₂ : Until f ok s b s₂) : a = b ∧ s₁ = s₂ := by
  induction h₁ with
  | done hf hok =>
    cases h₂ with
    | done hf' _ => rw [hf] at hf'; cases hf'; exact ⟨rfl, rfl⟩
    | retry hf' hno _ => rw [hf] at hf'; cases hf'; rw [hok] at hno; cases hno
  | retry hf hno _ ih =>
    cases h₂ with
    | done hf' hok => rw [hf] at hf'; cases hf'; rw [hok] at hno; cases hno
    | retry hf' _ h' => rw [hf] at hf'; cases hf'; exact ih h'

/-- The value delivered by the rejection loop is acceptable. -/
theorem Until.ok_result {σ α : Type} {f : σ → α × σ} {ok : α → Bool} {s : σ} {a : α}
    {s' : σ} (h : Until f ok s a s') : ok a = true := by
  induction h with
  | done _ hok => exact hok
  | retry _ _ _ ih => exact ih

end CppStd.Numerics.Part02
