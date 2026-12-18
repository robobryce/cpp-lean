import CppStd.Numerics.Part02.Engines

/-!
# [rand.eng.philox] Class template `philox_engine`
-/

namespace CppStd.Numerics.Part02

/-- [rand.eng.philox] synopsis: the template arguments of
`philox_engine<UIntType, w, n, r, consts...>`. -/
structure PhiloxParams where
  /-- `numeric_limits<UIntType>::digits`. -/
  digits : Nat
  /-- `word_size`. -/
  w : Nat
  /-- `word_count`. -/
  n : Nat
  /-- `round_count`. -/
  r : Nat
  /-- The template parameter pack `consts`. -/
  consts : List Nat
  deriving Repr, DecidableEq

/-- [rand.eng.philox]/1: the state of a `philox_engine` object: "a sequence
`X` of `n` unsigned integer values of width `w`, a sequence `K` of `n/2`
values of `result_type`, a sequence `Y` of `n` values of `result_type`, and a
scalar `i`". -/
structure PhiloxState where
  /-- The counter words `X₀, …, X_{n-1}`. -/
  X : List Nat
  /-- The keys `K₀, …, K_{n/2-1}`. -/
  K : List Nat
  /-- The batch of output values. -/
  Y : List Nat
  /-- Index of an element of `Y`. -/
  i : Nat
  deriving Repr, DecidableEq

/-- Table [rand.eng.philox.f] "Values for the word permutation `f_n(j)`":
one row per `n`, giving `f_n(0), f_n(1), …`. -/
def philoxPermTable : List (Nat × List Nat) :=
  [(2, [0, 1]),
   (4, [2, 1, 0, 3])]

/-- Table [rand.eng.philox.f]: `f_n(j)`. -/
def philoxPerm (n j : Nat) : Nat :=
  match philoxPermTable.lookup n with
  | some row => row.getD j j
  | none => j

/-- Table [rand.eng.philox.f], note: "For `n = 2` the sequence is not
permuted." -/
theorem philoxPerm_two (j : Nat) (hj : j < 2) : philoxPerm 2 j = j := by
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl

/-- Table [rand.eng.philox.f]: for `n = 4`, `f₄` is an involution on
`{0, 1, 2, 3}` (so it is a permutation). -/
theorem philoxPerm_four_involutive (j : Nat) (hj : j < 4) :
    philoxPerm 4 j < 4 ∧ philoxPerm 4 (philoxPerm 4 j) = j := by
  match j, hj with
  | 0, _ => exact ⟨by decide, rfl⟩
  | 1, _ => exact ⟨by decide, rfl⟩
  | 2, _ => exact ⟨by decide, rfl⟩
  | 3, _ => exact ⟨by decide, rfl⟩

/-- [rand.eng.philox]/4: `mullo(a, b, w)` "is the low half of the modular
multiplication of `a` and `b`: `(a · b) mod 2^w`". -/
def mullo (a b w : Nat) : Nat := (a * b) % 2 ^ w

/-- [rand.eng.philox]/4: `mulhi(a, b, w)` "is the high half of the modular
multiplication of `a` and `b`: `⌊(a · b) / 2^w⌋`". -/
def mulhi (a b w : Nat) : Nat := (a * b) / 2 ^ w

/-- [rand.eng.philox]/4: the two halves recompose the full product. -/
theorem mulhi_mullo (a b w : Nat) : mulhi a b w * 2 ^ w + mullo a b w = a * b := by
  unfold mulhi mullo; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _

/-- [rand.eng.philox]/4: the high half of a product of `w`-bit values is a
`w`-bit value. -/
theorem mulhi_lt (a b w : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) : mulhi a b w < 2 ^ w := by
  unfold mulhi
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
  exact Nat.mul_lt_mul'' ha hb

namespace PhiloxParams

/-- [rand.eng.philox] synopsis: the exposition-only `array-size = n / 2`. -/
def arraySize (P : PhiloxParams) : Nat := P.n / 2

/-- [rand.eng.philox]/6: *Mandates*: `sizeof...(consts) == n`,
`n == 2 || n == 4`, `0 < r`, and
`0 < w && w <= numeric_limits<UIntType>::digits`. -/
def Mandates (P : PhiloxParams) : Prop :=
  P.consts.length = P.n ∧ (P.n = 2 ∨ P.n = 4) ∧ 0 < P.r ∧ (0 < P.w ∧ P.w ≤ P.digits)

instance (P : PhiloxParams) : Decidable P.Mandates := inferInstanceAs (Decidable (_ ∧ _))

/-- [rand.eng.philox]/6 (*Mandates*; cf. [rand.eng.general]/6): the program is
ill-formed if the conditions do not hold. -/
def conformance (P : PhiloxParams) : Conformance := instantiation P.Mandates

/-- [rand.eng.philox]/7: `consts` "represents the `M_k` and `C_k` constants
which are grouped as follows: `[M₀, C₀, M₁, C₁, …]`": the member
`multipliers`. -/
def multipliers (P : PhiloxParams) : List Nat :=
  (List.range P.arraySize).map fun k => P.consts.getD (2 * k) 0

/-- [rand.eng.philox]/7: the member `round_consts`. -/
def roundConsts (P : PhiloxParams) : List Nat :=
  (List.range P.arraySize).map fun k => P.consts.getD (2 * k + 1) 0

/-- [rand.eng.philox]/4: `M_k` is `multipliers[k]`. -/
def M (P : PhiloxParams) (k : Nat) : Nat := P.multipliers.getD k 0

/-- [rand.eng.philox]/4: `C_k` is `round_consts[k]`. -/
def C (P : PhiloxParams) (k : Nat) : Nat := P.roundConsts.getD k 0

/-- [rand.eng.philox]/1: `m = 2^w`. -/
def m (P : PhiloxParams) : Nat := 2 ^ P.w

/-- [rand.eng.philox]/1: the counter value
`Z = ∑_{j=0}^{n-1} X_j · 2^{wj}` of `n · w` bits. -/
def counter (P : PhiloxParams) (X : List Nat) : Nat := packBase (2 ^ P.w) X

/-- [rand.eng.philox]/1: the sequence `X` interpreting a counter value `Z`
(of `n · w` bits; larger values wrap). -/
def ofCounter (P : PhiloxParams) (Z : Nat) : List Nat := unpackBase (2 ^ P.w) P.n Z

/-- [rand.eng.philox]/4: the `k`-th round key for round `q`:
`key^q_k = (K_k + q · C_k) mod 2^w`. -/
def roundKey (P : PhiloxParams) (K : List Nat) (q k : Nat) : Nat :=
  (K.getD k 0 + q * P.C k) % 2 ^ P.w

/-- [rand.eng.philox]/4, first bullet: the intermediate state
`V_j = X'_{f_n(j)}`, `j = 0, …, n - 1`. -/
def permute (P : PhiloxParams) (X' : List Nat) : List Nat :=
  (List.range P.n).map fun j => X'.getD (philoxPerm P.n j) 0

/-- [rand.eng.philox]/4, second bullet: a single round `q`:
`X_{2k} = mulhi(V_{2k}, M_k, w) xor key^q_k xor V_{2k+1}`,
`X_{2k+1} = mullo(V_{2k}, M_k, w)`, for `k = 0, …, n/2 - 1`. -/
def round (P : PhiloxParams) (K : List Nat) (q : Nat) (X' : List Nat) : List Nat :=
  let V := P.permute X'
  (List.range P.arraySize).flatMap fun k =>
    [mulhi (V.getD (2 * k) 0) (P.M k) P.w ^^^ P.roundKey K q k ^^^ V.getD (2 * k + 1) 0,
     mullo (V.getD (2 * k) 0) (P.M k) P.w]

/-- Apply rounds `q, q+1, …` (`cnt` of them). -/
def rounds (P : PhiloxParams) (K : List Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, X => X
  | cnt + 1, q, X => rounds P K cnt (q + 1) (P.round K q X)

/-- [rand.eng.philox]/4,/5: the `Philox` function: "maps the length-`n/2`
sequence `K` and the length-`n` sequence `X` into a length-`n` output
sequence `Y`"; "After `r` applications of the single-round function, `Philox`
returns the sequence `Y = X'`" (rounds `q = 0, …, r - 1`). -/
def philox (P : PhiloxParams) (K X : List Nat) : List Nat := P.rounds K P.r 0 X

/-- [rand.eng.philox]/3: the state transition:
```
i = i + 1
if (i == n) { Y = Philox(K, X); Z = Z + 1; i = 0 }
```
-/
def transition (P : PhiloxParams) (st : PhiloxState) : PhiloxState :=
  let i := st.i + 1
  if i = P.n then
    { st with Y := P.philox st.K st.X, X := P.ofCounter (P.counter st.X + 1), i := 0 }
  else { st with i := i }

/-- [rand.eng.philox]/2: `operator()`: "The generation algorithm returns
`Y_i`, the value stored in the `i`-th element of `Y` after applying the
transition algorithm." -/
def call (P : PhiloxParams) (st : PhiloxState) : Nat × PhiloxState :=
  let st' := P.transition st
  (st'.Y.getD st'.i 0, st')

/-- [rand.eng.philox] synopsis: `min() { return 0; }`. -/
def min (_ : PhiloxParams) : Nat := 0

/-- [rand.eng.philox] synopsis: `max() { return m - 1; }`. -/
def max (P : PhiloxParams) : Nat := P.m - 1

/-- [rand.eng.philox] synopsis: `default_seed = 20111115u`. -/
def defaultSeed : Nat := 20111115

/-- The (not yet meaningful) content of `Y` right after seeding; the draft
does not specify it, and it is never observed because `i = n - 1` forces a
recomputation on the next transition. -/
def blankY (P : PhiloxParams) : List Nat := List.replicate P.n 0

/-- [rand.eng.philox]/9: `explicit philox_engine(result_type value)`: "Sets
the `K₀` element of sequence `K` to `value mod 2^w`. All elements of
sequences `X` and `K` (except `K₀`) are set to 0. The value of `i` is set to
`n - 1`." -/
def ofValue (P : PhiloxParams) (value : Nat) : PhiloxState :=
  { X := List.replicate P.n 0
    K := (List.range P.arraySize).map fun k => if k = 0 then value % 2 ^ P.w else 0
    Y := P.blankY
    i := P.n - 1 }

/-- [rand.eng.philox] synopsis: the default constructor delegates to
`philox_engine(default_seed)`. -/
def default (P : PhiloxParams) : PhiloxState := P.ofValue defaultSeed

/-- [rand.eng.philox]/10: `p = ⌈w / 32⌉`. -/
def seqP (P : PhiloxParams) : Nat := ceilDiv P.w 32

/-- [rand.eng.philox]/10: the state computed from the array `a` of length
`(n/2) · p`: "for `k = 0, …, n/2 - 1`, sets `K_k` to
`(∑_{j=0}^{p-1} a_{kp+j} · 2^{32j}) mod 2^w`. All elements of sequence `X`
are set to 0. The value of `i` is set to `n - 1`." -/
def ofArray (P : PhiloxParams) (a : List Nat) : PhiloxState :=
  { X := List.replicate P.n 0
    K := chunkWords P.seqP P.arraySize (2 ^ P.w) a
    Y := P.blankY
    i := P.n - 1 }

/-- [rand.eng.philox]/10: `template<class Sseq> explicit philox_engine(Sseq&
q)`: invokes `q.generate(a + 0, a + n / 2 * p)`. -/
def ofSeq (P : PhiloxParams) {ε : Type} (q : Sseq ε) : Except ε PhiloxState :=
  seedWith q (P.arraySize * P.seqP) P.ofArray

/-- [rand.eng.philox]/11: `void set_counter(const array<result_type, n>&
c)`: "For `j = 0, …, n - 1` sets `X_j` to `C_{n-1-j} mod 2^w`. The value of
`i` is set to `n - 1`." -/
def setCounter (P : PhiloxParams) (c : List Nat) (st : PhiloxState) : PhiloxState :=
  { st with
    X := (List.range P.n).map fun j => c.getD (P.n - 1 - j) 0 % 2 ^ P.w
    i := P.n - 1 }

/-- [rand.eng.philox]/8: "The textual representation consists of the values
of `K₀, …, K_{n/2-1}, X₀, …, X_{n-1}, i`, in that order." -/
def text (_ : PhiloxParams) (st : PhiloxState) : List Nat := st.K ++ st.X ++ [st.i]

/-- [rand.eng.philox]/8 and its note ("The stream extraction operator can
reconstruct `Y` from `K` and `X`, as needed"): reading a textual
representation back. When `i < n - 1` the batch `Y` in use was computed from
the counter value preceding the stored one. -/
def ofText (P : PhiloxParams) (l : List Nat) : Option PhiloxState :=
  if l.length = P.arraySize + P.n + 1 then
    let K := l.take P.arraySize
    let X := (l.drop P.arraySize).take P.n
    let i := l.getD (P.arraySize + P.n) 0
    some { K := K, X := X, i := i
           Y := if i + 1 < P.n then
                  P.philox K (P.ofCounter (P.counter X + 2 ^ (P.w * P.n) - 1))
                else P.blankY }
  else none

/-- [rand.eng.philox]: the engine as an `EngineModel`. -/
def engine (P : PhiloxParams) : EngineModel where
  State := PhiloxState
  min := P.min
  max := P.max
  call := P.call
  default := P.default
  ofValue := P.ofValue
  ofSeq := P.ofSeq
  text := P.text

/-- [rand.eng.general]/2: no complexity other than constant is stated in
[rand.eng.philox] (in particular for `set_counter`). -/
def complexity : EngineOp → Complexity := complexityOf fun
  | .discard | .insert | .extract | .equal | .notEqual | .seqCtor | .seedSeq | .seedValue
  | .seedDefault | .defaultCtor | .valueCtor => some .perRequirements
  | _ => none

/-- [rand.eng.philox]/1: the invariant of a state: lengths `n`, `n/2`, `n`,
all words below `2^w`, and `i < n`. -/
def Valid (P : PhiloxParams) (st : PhiloxState) : Prop :=
  st.X.length = P.n ∧ st.K.length = P.arraySize ∧ st.Y.length = P.n ∧ st.i < P.n ∧
  (∀ x ∈ st.X, x < 2 ^ P.w)

/-- Helper: concatenating pairs doubles the length. -/
theorem flatMap_pair_length (l : List Nat) (f g : Nat → Nat) :
    (l.flatMap fun k => [f k, g k]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
      List.length_nil]; omega

/-- [rand.eng.philox]/4: a round yields `n` words when `n` is even. -/
theorem round_length (P : PhiloxParams) (hn : P.n % 2 = 0) (K : List Nat) (q : Nat)
    (X : List Nat) : (P.round K q X).length = P.n := by
  simp only [round]
  rw [flatMap_pair_length]
  simp [arraySize]; omega

/-- [rand.eng.philox]/5: `Philox` returns a length-`n` sequence. -/
theorem philox_length (P : PhiloxParams) (hn : P.n % 2 = 0) (hr : 0 < P.r) (K X : List Nat) :
    (P.philox K X).length = P.n := by
  unfold philox
  have key : ∀ cnt q X, 0 < cnt → (P.rounds K cnt q X).length = P.n := by
    intro cnt
    induction cnt with
    | zero => intro _ _ h; omega
    | succ cnt ih =>
      intro q X _
      cases cnt with
      | zero => simp [rounds, round_length P hn]
      | succ cnt => simp only [rounds]; exact ih _ _ (by omega)
  exact key _ _ _ hr

/-- [rand.eng.philox]/3: the transition preserves validity of the state. -/
theorem transition_valid (P : PhiloxParams) (h : P.Mandates) (st : PhiloxState)
    (hv : P.Valid st) : P.Valid (P.transition st) := by
  obtain ⟨hX, hK, hY, hi, hlt⟩ := hv
  obtain ⟨_, hn, hr, _, _⟩ := h
  have hn2 : P.n % 2 = 0 := by rcases hn with h | h <;> rw [h]
  have hnpos : 0 < P.n := by rcases hn with h | h <;> omega
  unfold transition
  simp only
  split
  · refine ⟨?_, hK, ?_, hnpos, ?_⟩
    · simp [ofCounter, unpackBase_length]
    · exact P.philox_length hn2 hr _ _
    · exact unpackBase_lt _ _ _ (Nat.two_pow_pos _)
  · exact ⟨hX, hK, hY, by simp only; omega, hlt⟩

/-- [rand.eng.philox]/9: the value constructor establishes a valid state
(given the *Mandates*). -/
theorem ofValue_valid (P : PhiloxParams) (h : P.Mandates) (value : Nat) :
    P.Valid (P.ofValue value) := by
  obtain ⟨_, hn, _, _, _⟩ := h
  have hnpos : 0 < P.n := by rcases hn with h | h <;> omega
  refine ⟨by simp [ofValue], by simp [ofValue], by simp [ofValue, blankY], ?_, ?_⟩
  · simp only [ofValue]; omega
  · intro x hx
    simp only [ofValue, List.mem_replicate] at hx
    rw [hx.2]; exact Nat.two_pow_pos _

/-- [rand.eng.philox]/11: `set_counter` followed by reading the counter: `Z`
is the value whose most significant word is `c[0]`. -/
theorem setCounter_X_length (P : PhiloxParams) (c : List Nat) (st : PhiloxState) :
    (P.setCounter c st).X.length = P.n ∧ (P.setCounter c st).i = P.n - 1 ∧
    (P.setCounter c st).K = st.K := by
  simp [setCounter]

/-- [rand.eng.philox]/3: `Z = Z + 1` — the stored words denote the
incremented counter modulo `2^{n·w}`. -/
theorem counter_transition (P : PhiloxParams) (st : PhiloxState) (hi : st.i + 1 = P.n) :
    P.counter (P.transition st).X = (P.counter st.X + 1) % (2 ^ P.w) ^ P.n := by
  simp [transition, hi, counter, ofCounter, packBase_unpackBase]

/-- [rand.eng.philox]/3: when the batch is not exhausted, only `i`
changes. -/
theorem transition_within_batch (P : PhiloxParams) (st : PhiloxState) (hi : st.i + 1 ≠ P.n) :
    P.transition st = { st with i := st.i + 1 } := by
  simp [transition, hi]

end PhiloxParams

-- Table [rand.eng.philox.f].
#guard (List.range 2).map (philoxPerm 2) = [0, 1]
#guard (List.range 4).map (philoxPerm 4) = [2, 1, 0, 3]
-- [rand.eng.philox]/4: `mulhi` / `mullo`.
#guard mulhi 0xFFFFFFFF 0xFFFFFFFF 32 = 0xFFFFFFFE
#guard mullo 0xFFFFFFFF 0xFFFFFFFF 32 = 1

/-- The parameters of `philox4x32` ([rand.predef]), used here to check
[rand.eng.philox]. -/
def philox4x32Example : PhiloxParams :=
  { digits := 32, w := 32, n := 4, r := 10
    consts := [0xCD9E8D57, 0x9E3779B9, 0xD2511F53, 0xBB67AE85] }

-- [rand.eng.philox]/6,/7.
#guard philox4x32Example.conformance = .wellFormed
#guard ({ philox4x32Example with n := 3 } : PhiloxParams).conformance = .illFormed
#guard philox4x32Example.multipliers = [0xCD9E8D57, 0xD2511F53]
#guard philox4x32Example.roundConsts = [0x9E3779B9, 0xBB67AE85]
-- [rand.eng.philox]/5: known-answer test of Philox4x32-10 (Random123: zero key
-- and counter).
#guard philox4x32Example.philox [0, 0] [0, 0, 0, 0] =
  [0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8]
-- [rand.eng.philox]/11: `set_counter` stores the array most significant word first.
#guard (philox4x32Example.setCounter [1, 2, 3, 4] (philox4x32Example.ofValue 7)).X = [4, 3, 2, 1]
-- [rand.eng.philox]/3: the counter carries across words.
#guard (philox4x32Example.transition ⟨[0xFFFFFFFF, 0xFFFFFFFF, 0, 0], [0, 0], [0, 0, 0, 0], 3⟩).X
  = [0, 0, 1, 0]
-- [rand.eng.philox]/8: the textual representation restores the state, including `Y`.
#guard
  let P := philox4x32Example
  let st := iter (fun s => (P.call s).2) 6 (P.ofValue 42)
  P.ofText (P.text st) = some st
#guard
  let P := philox4x32Example
  let st := iter (fun s => (P.call s).2) 8 (P.ofValue 42)
  (P.ofText (P.text st)).map (fun s => (P.call s).1) = some (P.call st).1

end CppStd.Numerics.Part02
