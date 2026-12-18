import CppStd.Numerics.Part02.Predef

/-!
# [rand.device], [rand.util.seedseq], [rand.util.canonical]

[rand.util] itself has no paragraphs; it only groups the two utilities.
-/

namespace CppStd.Numerics.Part02

/-! ## [rand.device] Class `random_device` -/

/-- [rand.device] synopsis: the special member functions of `random_device`
and `seed_seq` named in the synopses. -/
inductive SpecialMember where
  | defaultCtor | copyCtor | copyAssign
  deriving Repr, DecidableEq

/-- [rand.device] synopsis, [rand.util.seedseq] synopsis ("no copy
functions"): `X(const X&) = delete; void operator=(const X&) = delete;` —
whether a special member is usable. -/
def noCopy : SpecialMember → Bool
  | .defaultCtor => true
  | .copyCtor | .copyAssign => false

/-- [rand.device]: everything the draft leaves implementation-defined about
`random_device`, with the constraints the draft imposes as fields.

The generating function is a *relation* `Outcome`: [rand.device]/1 says the
generator "produces nondeterministic random numbers", so the result of
`operator()` is not a function of the abstract state. -/
structure RandomDeviceImpl where
  /-- `numeric_limits<unsigned int>::digits` (`result_type` is
  `unsigned int`). -/
  digits : Nat
  /-- [rand.device]/3,/7: the implementation-defined exception types
  "derived from `exception`" thrown by the constructor and by
  `operator()`. -/
  Exn : Type
  /-- The abstract state of a constructed device. -/
  Source : Type
  /-- [rand.device]/4: "the token value used by the default constructor"
  is implementation-defined. -/
  defaultToken : String
  /-- [rand.device]/3,/4: `explicit random_device(const string& token)`:
  the implementation-defined semantics of `token`; an error is thrown "if
  the `random_device` cannot be initialized". -/
  init : String → Except Exn Source
  /-- [rand.device]/2: whether "implementation limitations prevent
  generating nondeterministic random numbers" so that "the implementation
  [employs] a random number engine". -/
  employsEngine : Bool
  /-- [rand.device]/6,/7: the possible outcomes of `operator()`: a value and
  successor state, or an exception "if a random number cannot be
  obtained". "It is implementation-defined how these values are
  generated." -/
  Outcome : Source → Except Exn (Nat × Source) → Prop
  /-- `operator()` always has some outcome. -/
  outcome_total : ∀ s, ∃ r, Outcome s r
  /-- [rand.device]/6: the value lies "between `min()` and `max()`
  (inclusive)". -/
  outcome_range : ∀ s v s', Outcome s (.ok (v, s')) → v ≤ 2 ^ digits - 1
  /-- [rand.device]/2: a random number engine is deterministic
  ([rand.req.eng]): if one is employed, the outcome is a function of the
  state, and (by [rand.eng.general]/3) it does not throw. -/
  engine_deterministic : employsEngine = true →
    ∀ s, ∃ v s', ∀ r, Outcome s r → r = .ok (v, s')
  /-- [rand.device]/5: `entropy()` as an exact rational
  `entropyNum / entropyDen` (the draft's `double`). -/
  entropyNum : Source → Nat
  /-- Denominator of `entropy()`. -/
  entropyDen : Source → Nat
  /-- The denominator is positive. -/
  entropyDen_pos : ∀ s, 0 < entropyDen s
  /-- [rand.device]/5: "If the implementation employs a random number
  engine, returns 0.0." -/
  entropy_engine : employsEngine = true → ∀ s, entropyNum s = 0
  /-- [rand.device]/5: otherwise an estimate "in the range `min()` to
  `log₂(max() + 1)`", i.e. `0 ≤ entropy ≤ digits`. -/
  entropy_range : ∀ s, entropyNum s ≤ digits * entropyDen s

namespace RandomDeviceImpl

/-- [rand.device] synopsis: `static constexpr result_type min()
{ return numeric_limits<result_type>::min(); }`. -/
def min (_ : RandomDeviceImpl) : Nat := 0

/-- [rand.device] synopsis: `static constexpr result_type max()
{ return numeric_limits<result_type>::max(); }`. -/
def max (I : RandomDeviceImpl) : Nat := 2 ^ I.digits - 1

/-- [rand.device] synopsis: `random_device() :
random_device(implementation-defined) {}`. -/
def default (I : RandomDeviceImpl) : Except I.Exn I.Source := I.init I.defaultToken

/-- [rand.device]/3,/4,/6: which aspects are implementation-defined. -/
inductive Aspect where
  /-- /3: the exception type thrown when the constructor fails. -/
  | ctorExceptionType
  /-- /4: the semantics of `token` and the default token value. -/
  | tokenSemantics
  /-- /6: how `operator()` generates values. -/
  | generation
  /-- /7: the exception type thrown when `operator()` fails. -/
  | callExceptionType
  deriving Repr, DecidableEq

/-- [rand.device]/3,/4,/6,/7: each of these aspects is
implementation-defined. -/
def Aspect.behaviorClass : Aspect → BehaviorClass := fun _ => .implementationDefined

/-- [rand.device]/5, footnote: the device entropy
`S = -Σ Pᵢ · log Pᵢ` for a device with `n` equiprobable states is
`log₂ n` bits; for all `2^digits` values of `result_type` equiprobable this
is the upper end `log₂(max() + 1)` of the range of `entropy()`. -/
theorem log2_max_succ (I : RandomDeviceImpl) : (I.max + 1).log2 = I.digits := by
  have : I.max + 1 = 2 ^ I.digits := by
    have := Nat.two_pow_pos I.digits; unfold max; omega
  rw [this, Nat.log2_two_pow]

/-- [rand.device]/6 and the synopsis: every delivered value is in
`[min(), max()]`. -/
theorem outcome_in_range (I : RandomDeviceImpl) (s : I.Source) (v : Nat) (s' : I.Source)
    (h : I.Outcome s (.ok (v, s'))) : I.min ≤ v ∧ v ≤ I.max :=
  ⟨Nat.zero_le _, I.outcome_range s v s' h⟩

/-- [rand.device]/2,/7: a device employing an engine never throws from
`operator()`. -/
theorem engine_no_throw (I : RandomDeviceImpl) (h : I.employsEngine = true) (s : I.Source)
    (e : I.Exn) : ¬ I.Outcome s (.error e) := by
  intro ho
  obtain ⟨v, s', hu⟩ := I.engine_deterministic h s
  cases hu _ ho

/-- [rand.device]/2: an implementation that employs a random number engine
(here: any `EngineModel` whose values fit `unsigned int`), with
`entropy() == 0.0`. -/
def ofEngine (E : EngineModel) (digits : Nat) (hE : ∀ s, (E.call s).1 ≤ 2 ^ digits - 1)
    (token : String → Nat) : RandomDeviceImpl where
  digits := digits
  Exn := Empty
  Source := E.State
  defaultToken := "default"
  init := fun t => .ok (E.ofValue (token t))
  employsEngine := true
  Outcome := fun s r => r = .ok (E.call s)
  outcome_total := fun s => ⟨_, rfl⟩
  outcome_range := by
    intro s v s' h
    have := hE s
    injection h with h
    rw [← h] at this; exact this
  engine_deterministic := fun _ s => ⟨(E.call s).1, (E.call s).2, fun r h => h⟩
  entropyNum := fun _ => 0
  entropyDen := fun _ => 1
  entropyDen_pos := fun _ => Nat.one_pos
  entropy_engine := fun _ _ => rfl
  entropy_range := fun _ => Nat.zero_le _

end RandomDeviceImpl

/-! ## [rand.util.seedseq] Class `seed_seq` -/

/-- [rand.util.seedseq] synopsis: the exposition-only member
`vector<result_type> v;`. -/
structure SeedSeq where
  /-- The prepared 32-bit units. -/
  v : List Nat
  deriving Repr, DecidableEq

namespace SeedSeq

/-- [rand.util.seedseq]/1: `seed_seq() noexcept`. -/
def empty : SeedSeq := { v := [] }

/-- [rand.util.seedseq]/1: "Postconditions: `v.empty()` is `true`." -/
theorem empty_v : empty.v.isEmpty = true := rfl

/-- [rand.util.seedseq]/6: `seed_seq(InputIterator begin, InputIterator
end)`: "`for (s = begin; s != end; ++s) v.push_back((*s) mod 2^32);`". The
elements are mathematical integers (the value type may be signed). -/
def ofRange (xs : List Int) : SeedSeq := { v := xs.map fun x => (x % 2 ^ 32).toNat }

/-- [rand.util.seedseq]/3: `seed_seq(initializer_list<T> il)`: "Same as
`seed_seq(il.begin(), il.end())`." -/
def ofInitList (il : List Int) : SeedSeq := ofRange il

/-- [rand.util.seedseq]/2: "Constraints: `T` is an integer type" — the
initializer-list constructor participates in overload resolution only
then. -/
def initListCtorParticipates (T : Fundamental) : Bool :=
  T.isSignedInteger || T.isUnsignedInteger

/-- [rand.util.seedseq]/4: "Mandates:
`iterator_traits<InputIterator>::value_type` is an integer type." -/
def rangeCtorConformance (valueType : Fundamental) : Conformance :=
  if valueType.isSignedInteger || valueType.isUnsignedInteger then .wellFormed else .illFormed

/-- [iterator.cpp17] (owned by [input.iterators], [output.iterators],
[random.access.iterators]): the Cpp17 iterator requirement sets, ordered by
strength, with mutability. -/
structure IteratorCategory where
  /-- 0 = output only, 1 = input, 2 = forward, 3 = bidirectional,
  4 = random access. -/
  strength : Nat
  /-- Whether the iterator is a mutable iterator
  ([iterator.requirements.general]). -/
  isMutable : Bool
  deriving Repr, DecidableEq

/-- [rand.util.seedseq]/5: "Preconditions: `InputIterator` meets the
Cpp17InputIterator requirements." -/
def RangeCtorPre (c : IteratorCategory) : Prop := 1 ≤ c.strength

/-- [rand.util.seedseq]/8: "Preconditions: `RandomAccessIterator` meets the
Cpp17RandomAccessIterator requirements and the requirements of a mutable
iterator." -/
def GeneratePre (c : IteratorCategory) : Prop := c.strength = 4 ∧ c.isMutable = true

/-- [rand.util.seedseq]/14: "Preconditions: `OutputIterator` meets the
Cpp17OutputIterator requirements" (an output-only iterator or a mutable
stronger one). -/
def ParamPre (c : IteratorCategory) : Prop := c.strength = 0 ∨ c.isMutable = true

/-- [res.on.required] via [rand.util.seedseq]/5,/8,/14: violating a
*Preconditions:* element is undefined behavior. -/
def preBehavior (pre : Prop) [Decidable pre] : BehaviorClass :=
  if pre then .defined else .undefined

/-- [rand.util.seedseq]/7: "Mandates:
`iterator_traits<RandomAccessIterator>::value_type` is an unsigned integer
type capable of accommodating 32-bit quantities"; `digits` is the width of
that type. -/
def generateConformance (valueType : Fundamental) (digits : Nat) : Conformance :=
  if valueType.isUnsignedInteger && decide (32 ≤ digits) then .wellFormed else .illFormed

/-- [rand.util.seedseq]/13: "Mandates: Values of type `result_type` are
writable to `dest`." -/
def paramConformance (resultTypeWritable : Bool) : Conformance :=
  if resultTypeWritable then .wellFormed else .illFormed

/-- [rand.util.seedseq]/9: `T(x) = x xor (x rshift 27)`. -/
def T (x : Nat) : Nat := x ^^^ (x >>> 27)

/-- [rand.util.seedseq]/9:
`t = (n ≥ 623) ? 11 : (n ≥ 68) ? 7 : (n ≥ 39) ? 5 : (n ≥ 7) ? 3 : (n - 1)/2`. -/
def tOf (n : Nat) : Nat :=
  if n ≥ 623 then 11 else if n ≥ 68 then 7 else if n ≥ 39 then 5 else if n ≥ 7 then 3
  else (n - 1) / 2

/-- [rand.util.seedseq]/9: `p = (n - t) / 2`. -/
def pOf (n : Nat) : Nat := (n - tOf n) / 2

/-- [rand.util.seedseq]/9: `q = p + t`. -/
def qOf (n : Nat) : Nat := pOf n + tOf n

/-- [rand.util.seedseq]/9: "`m` as the larger of `s + 1` and `n`". -/
def mOf (s n : Nat) : Nat := Nat.max (s + 1) n

/-- [rand.util.seedseq]/9: the addend of `r₂`: `s` if `k = 0`;
`k mod n + v[k-1]` if `0 < k ≤ s`; `k mod n` if `s < k`. -/
def addend (v : List Nat) (n k : Nat) : Nat :=
  if k = 0 then v.length else if k ≤ v.length then k % n + v.getD (k - 1) 0 else k % n

/-- [rand.util.seedseq]/9, second bullet: one iteration `k` of the first
transformation. "Each operation is to be carried out modulo 2^32, each
indexing operator applied to `begin` is to be taken modulo `n`." -/
def step1 (v : List Nat) (n : Nat) (b : List Nat) (k : Nat) : List Nat :=
  let p := pOf n
  let q := qOf n
  let at' (b : List Nat) (i : Nat) := b.getD (i % n) 0
  let r₁ := 1664525 * T (at' b k ^^^ at' b (k + p) ^^^ at' b (k + n - 1)) % 2 ^ 32
  let r₂ := (r₁ + addend v n k) % 2 ^ 32
  let b := b.set ((k + p) % n) ((at' b (k + p) + r₁) % 2 ^ 32)
  let b := b.set ((k + q) % n) ((at' b (k + q) + r₂) % 2 ^ 32)
  b.set (k % n) r₂

/-- [rand.util.seedseq]/9, third bullet: one iteration `k` of the second
transformation. -/
def step2 (n : Nat) (b : List Nat) (k : Nat) : List Nat :=
  let p := pOf n
  let q := qOf n
  let at' (b : List Nat) (i : Nat) := b.getD (i % n) 0
  let r₃ := 1566083941 * T ((at' b k + at' b (k + p) + at' b (k + n - 1)) % 2 ^ 32) % 2 ^ 32
  let r₄ := (r₃ + 2 ^ 32 - k % n) % 2 ^ 32
  let b := b.set ((k + p) % n) (at' b (k + p) ^^^ r₃)
  let b := b.set ((k + q) % n) (at' b (k + q) ^^^ r₄)
  b.set (k % n) r₄

/-- [rand.util.seedseq]/9: `generate(begin, end)` with `n = end - begin`:
the final contents of the range. "Does nothing if `begin == end`";
otherwise initialize every element to `0x8b8b8b8b`, run the first
transformation for `k = 0, …, m - 1` and the second for
`k = m, …, m + n - 1`. -/
def generate (q : SeedSeq) (n : Nat) : List Nat :=
  if n = 0 then []
  else
    let m := mOf q.v.length n
    let b := List.replicate n 0x8b8b8b8b
    let b := (List.range m).foldl (step1 q.v n) b
    (List.range n).foldl (fun b i => step2 n b (m + i)) b

/-- [rand.util.seedseq]/9,/10: the same algorithm expressed over the
iterator operations `begin[i]` (read) and `begin[i] = x` (write) in an
arbitrary monad `M`. With `M` an exception monad this states
[rand.util.seedseq]/10 — "Throws: What and when `RandomAccessIterator`
operations of `begin` and `end` throw" — since the only effects are those of
`rd` and `wr`, in the order the draft prescribes. -/
def generateM {M : Type → Type} [Monad M] (q : SeedSeq) (n : Nat) (rd : Nat → M Nat)
    (wr : Nat → Nat → M Unit) : M Unit :=
  if n = 0 then pure ()
  else do
    let m := mOf q.v.length n
    let p := pOf n
    let qq := qOf n
    for i in List.range n do
      wr i 0x8b8b8b8b
    for k in List.range m do
      let x ← rd (k % n)
      let y ← rd ((k + p) % n)
      let z ← rd ((k + n - 1) % n)
      let r₁ := 1664525 * T (x ^^^ y ^^^ z) % 2 ^ 32
      let r₂ := (r₁ + addend q.v n k) % 2 ^ 32
      wr ((k + p) % n) ((y + r₁) % 2 ^ 32)
      let u ← rd ((k + qq) % n)
      wr ((k + qq) % n) ((u + r₂) % 2 ^ 32)
      wr (k % n) r₂
    for i in List.range n do
      let k := m + i
      let x ← rd (k % n)
      let y ← rd ((k + p) % n)
      let z ← rd ((k + n - 1) % n)
      let r₃ := 1566083941 * T ((x + y + z) % 2 ^ 32) % 2 ^ 32
      let r₄ := (r₃ + 2 ^ 32 - k % n) % 2 ^ 32
      wr ((k + p) % n) (y ^^^ r₃)
      let u ← rd ((k + qq) % n)
      wr ((k + qq) % n) (u ^^^ r₄)
      wr (k % n) r₄

/-- `generateM` run against an in-memory range (a non-throwing iterator),
starting from arbitrary contents `init`. -/
def generateInPlace (q : SeedSeq) (init : List Nat) : List Nat :=
  ((generateM (M := StateM (List Nat)) q init.length
      (fun i => do return (← get).getD i 0)
      (fun i x => modify fun b => b.set i x)).run init).2

/-- `generateM` run against a range whose iterator throws on the
`failAt`-th operation (counting reads and writes from 0). -/
def generateFailing (q : SeedSeq) (n failAt : Nat) : Except Nat Unit :=
  let tick : StateT (Nat × List Nat) (Except Nat) Unit := do
    let (c, b) ← get
    if c = failAt then throw c else set (c + 1, b)
  ((generateM (M := StateT (Nat × List Nat) (Except Nat)) q n
      (fun i => do tick; return (← get).2.getD i 0)
      (fun i x => do tick; modify fun (c, b) => (c, b.set i x))).run
    (0, List.replicate n 0)).map fun _ => ()

/-- [rand.util.seedseq]/11: `size()`: "The number of 32-bit units that
would be returned by a call to `param()`." -/
def size (q : SeedSeq) : Nat := q.v.length

/-- [rand.util.seedseq]/12: "Complexity: Constant time." -/
def sizeComplexity : Complexity := .constant

/-- [rand.util.seedseq]/15: `param(dest)`: "Copies the sequence of prepared
32-bit units to the given destination, as if by
`copy(v.begin(), v.end(), dest);`" — the sequence written through `dest`. -/
def param (q : SeedSeq) : List Nat := q.v

/-- [rand.util.seedseq]/15,/16: `param(dest)` over an output iterator whose
write operation `put` lives in a monad `M`: the writes happen in order, and
(for an exception monad) `param` throws "what and when `OutputIterator`
operations of `dest` throw". -/
def paramM {M : Type → Type} [Monad M] (q : SeedSeq) (put : Nat → M Unit) : M Unit :=
  q.v.forM put

/-- [rand.util.seedseq]/11: `size()` is the number of units `param()`
writes. -/
theorem size_eq_param_length (q : SeedSeq) : q.size = q.param.length := rfl

/-- [rand.util.seedseq]/6: the range constructor stores one unit per
element. -/
theorem ofRange_size (xs : List Int) : (ofRange xs).size = xs.length := by
  simp [ofRange, size]

/-- [rand.util.seedseq]/6: every stored unit is a 32-bit quantity. -/
theorem ofRange_lt (xs : List Int) : ∀ a ∈ (ofRange xs).v, a < 2 ^ 32 := by
  intro a ha
  simp only [ofRange, List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  have h1 : (0 : Int) ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h2 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- The invariant of the range during `generate`: `n` elements, each a
32-bit quantity. -/
def RangeInv (n : Nat) (b : List Nat) : Prop := b.length = n ∧ ∀ x ∈ b, x < 2 ^ 32

/-- Storing a 32-bit quantity keeps the invariant. -/
theorem RangeInv.set {n : Nat} {b : List Nat} (h : RangeInv n b) (i x : Nat) (hx : x < 2 ^ 32) :
    RangeInv n (b.set i x) := by
  refine ⟨by simp [h.1], fun y hy => ?_⟩
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact h.2 y hy
  · exact hx

/-- An element read from the range is a 32-bit quantity. -/
theorem RangeInv.getD_lt {n : Nat} {b : List Nat} (h : RangeInv n b) (i : Nat) :
    b.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : b[i]? with
  | none => simp
  | some x => exact h.2 x (List.mem_of_getElem? hi)

/-- [rand.util.seedseq]/9: the first transformation keeps the range a range
of `n` 32-bit quantities. -/
theorem step1_inv (v : List Nat) (n : Nat) (b : List Nat) (k : Nat) (h : RangeInv n b) :
    RangeInv n (step1 v n b k) := by
  unfold step1
  have hp := Nat.two_pow_pos 32
  exact ((h.set _ _ (Nat.mod_lt _ hp)).set _ _ (Nat.mod_lt _ hp)).set _ _ (Nat.mod_lt _ hp)

/-- [rand.util.seedseq]/9: the second transformation keeps the range a
range of `n` 32-bit quantities. -/
theorem step2_inv (n : Nat) (b : List Nat) (k : Nat) (h : RangeInv n b) :
    RangeInv n (step2 n b k) := by
  unfold step2
  have hp := Nat.two_pow_pos 32
  have h4 : (1566083941 * T ((b.getD (k % n) 0 + b.getD ((k + pOf n) % n) 0 +
      b.getD ((k + n - 1) % n) 0) % 2 ^ 32) % 2 ^ 32 + 2 ^ 32 - k % n) % 2 ^ 32 < 2 ^ 32 :=
    Nat.mod_lt _ hp
  have h3 : 1566083941 * T ((b.getD (k % n) 0 + b.getD ((k + pOf n) % n) 0 +
      b.getD ((k + n - 1) % n) 0) % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ hp
  have i1 := h.set ((k + pOf n) % n) _ (Nat.xor_lt_two_pow (h.getD_lt ((k + pOf n) % n)) h3)
  have i2 := i1.set ((k + qOf n) % n) _ (Nat.xor_lt_two_pow (i1.getD_lt ((k + qOf n) % n)) h4)
  exact i2.set _ _ h4

/-- A left fold of invariant-preserving steps preserves the invariant. -/
theorem foldl_inv {α : Type} (Inv : List Nat → Prop) (f : List Nat → α → List Nat)
    (hf : ∀ b a, Inv b → Inv (f b a)) (l : List α) (b : List Nat) (hb : Inv b) :
    Inv (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih => exact ih _ (hf b a hb)

/-- [rand.util.seedseq]/9 with [rand.req.seedseq]: `generate` fills exactly
the supplied range `[begin, end)`, with 32-bit quantities. -/
theorem generate_inv (q : SeedSeq) (n : Nat) : RangeInv n (q.generate n) := by
  unfold generate
  split
  · next h => subst h; exact ⟨rfl, fun x hx => by cases hx⟩
  · apply foldl_inv (RangeInv n) _ (fun b i hb => step2_inv n b _ hb)
    apply foldl_inv (RangeInv n) _ (fun b k hb => step1_inv q.v n b k hb)
    refine ⟨by simp, fun x hx => ?_⟩
    rw [List.eq_of_mem_replicate hx]; decide

/-- [rand.util.seedseq]/9: "Does nothing if `begin == end`." -/
theorem generate_zero (q : SeedSeq) : q.generate 0 = [] := rfl

/-- [rand.req.seedseq]: `seed_seq` as the seed sequence consumed by the
engines of [rand.eng]; its `generate` never throws for a non-throwing
iterator, so the exception type is `Empty`. -/
def toSseq (q : SeedSeq) : Sseq Empty := { generate := fun n => .ok (q.generate n) }

/-- [rand.req.seedseq]: `seed_seq` meets the seed sequence requirement used
by the engines. -/
theorem toSseq_lawful (q : SeedSeq) : q.toSseq.Lawful := by
  intro len as h
  simp only [toSseq] at h
  injection h with h
  subst h
  exact generate_inv q len

/-- [rand.util.seedseq] synopsis: `using result_type = uint_least32_t;` —
the width of `result_type` is implementation-defined but at least 32
([cstdint.syn]), so every stored unit is representable. -/
theorem ofRange_representable (xs : List Int) (digits : Nat) (h : 32 ≤ digits) :
    ∀ a ∈ (ofRange xs).v, a < 2 ^ digits := fun a ha =>
  Nat.lt_of_lt_of_le (ofRange_lt xs a ha) (Nat.pow_le_pow_right (by decide) h)

end SeedSeq

/-- The exception with which a computation exits, if any (for checks of the
*Throws:* elements). -/
def thrown? {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

-- [rand.util.seedseq]/6: values are reduced modulo 2^32.
#guard (SeedSeq.ofRange [1, 2, 3]).v = [1, 2, 3]
#guard (SeedSeq.ofRange [-1, 2 ^ 32 + 5]).v = [4294967295, 5]
#guard (SeedSeq.ofInitList [1, 2, 3]).size = 3
#guard (SeedSeq.ofInitList [1, 2, 3]).param = [1, 2, 3]
-- [rand.util.seedseq]/9: the values of `t`.
#guard [1, 2, 6, 7, 38, 39, 67, 68, 622, 623, 624].map SeedSeq.tOf = [0, 0, 2, 3, 3, 5, 5, 7, 7, 11, 11]
#guard SeedSeq.pOf 624 = 306 ∧ SeedSeq.qOf 624 = 317
-- [rand.util.seedseq]/9: results (as produced by an existing implementation).
#guard (SeedSeq.ofInitList [1, 2, 3]).generate 5 =
  [3537778344, 1928993989, 724881043, 17581673, 2067159162]
#guard SeedSeq.empty.generate 8 =
  [3071959997, 669715714, 1197567577, 671623915, 1173633267, 2920800313, 1209690436, 2235109613]
#guard (SeedSeq.ofInitList [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).generate 3 =
  [325382314, 2626349346, 2447711971]
#guard (SeedSeq.ofInitList [0xffffffff, 5]).generate 1 = [4120157427]
-- The iterator formulation agrees with the list formulation and ignores the
-- prior contents of the range.
#guard (SeedSeq.ofInitList [1, 2, 3]).generateInPlace [9, 9, 9, 9, 9] =
  (SeedSeq.ofInitList [1, 2, 3]).generate 5
#guard (SeedSeq.ofInitList [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).generateInPlace [0, 0, 0] =
  (SeedSeq.ofInitList [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).generate 3
-- [rand.util.seedseq]/10: an iterator operation that throws ends `generate`
-- with that exception; with no failing operation it completes.
#guard (SeedSeq.ofInitList [1, 2, 3]).generateFailing 5 7 |> thrown? |> (· = some 7)
#guard (SeedSeq.ofInitList [1, 2, 3]).generateFailing 5 100000 |> thrown? |> (· = none)
#guard (SeedSeq.ofInitList [1, 2, 3]).generateFailing 0 0 |> thrown? |> (· = none)
-- [rand.util.seedseq]/16: `param` over a throwing output iterator.
#guard thrown? ((SeedSeq.ofInitList [1, 2, 3]).paramM (M := Except Nat)
  (fun x => if x = 2 then throw x else pure ())) = some 2
-- [rand.util.seedseq]/2,/4,/7: constraints and mandates.
#guard SeedSeq.initListCtorParticipates .int ∧ !SeedSeq.initListCtorParticipates .double
#guard SeedSeq.rangeCtorConformance .unsignedLong = .wellFormed
#guard SeedSeq.rangeCtorConformance .float = .illFormed
#guard SeedSeq.generateConformance .unsignedInt 32 = .wellFormed
#guard SeedSeq.generateConformance .unsignedShort 16 = .illFormed
#guard SeedSeq.generateConformance .int 32 = .illFormed
-- Engines seeded from a `seed_seq` ([rand.eng.mers]/8, [rand.eng.lcong]/6,
-- [rand.eng.sub]/9), first values as produced by an existing implementation.
#guard ((mt19937).ofSeq (SeedSeq.ofInitList [1, 2, 3]).toSseq).toOption.map
  (fun s => ((mt19937).call s).1) = some 1710881851
#guard ((minstd_rand0).ofSeq (SeedSeq.ofInitList [1, 2, 3]).toSseq).toOption.map
  (fun s => ((minstd_rand0).call s).1) = some 811880761
#guard ((ranlux24_base).ofSeq (SeedSeq.ofInitList [1, 2, 3]).toSseq).toOption.map
  (fun s => ((ranlux24_base).call s).1) = some 8501084

/-! ## [rand.util.canonical] Function template `generate_canonical` -/

/-- [rand.req.urng] (owned by that subclause): a uniform random bit
generator `g` of type `URBG`, whose invocation may throw an exception of
type `ε`. -/
structure Urbg (ε : Type) where
  /-- The state of `g`. -/
  State : Type
  /-- `g.min()`. -/
  min : Nat
  /-- `g.max()`. -/
  max : Nat
  /-- `g()`. -/
  call : State → Except ε (Nat × State)

/-- `k` consecutive invocations of `g()`, stopping at the first exception. -/
def Urbg.draw {ε : Type} (g : Urbg ε) : Nat → g.State → Except ε (List Nat × g.State)
  | 0, s => .ok ([], s)
  | k + 1, s =>
    match g.call s with
    | .error e => .error e
    | .ok (v, s₁) =>
      match Urbg.draw g k s₁ with
      | .error e => .error e
      | .ok (vs, s₂) => .ok (v :: vs, s₂)

/-- [rand.util.canonical]/5: a completed sequence of `k` invocations
delivers exactly `k` values. -/
theorem Urbg.draw_length {ε : Type} (g : Urbg ε) (k : Nat) (s : g.State) (vs : List Nat)
    (s' : g.State) (h : g.draw k s = .ok (vs, s')) : vs.length = k := by
  induction k generalizing s vs with
  | zero => simp [Urbg.draw] at h; simp [← h.1]
  | succ k ih =>
    simp only [Urbg.draw] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next heq =>
        injection h with h; injection h with h1 h2
        subst h1 h2; simp [ih _ _ heq]

/-- [rand.util.canonical]/1: search for the smallest `k ≥ k₀` with
`R^k ≥ t`, trying at most `fuel` further candidates. -/
def leastPowFrom (R t : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if t ≤ R ^ k then k else leastPowFrom R t fuel (k + 1)

/-- [rand.util.canonical]/1: "the smallest integer [`k`] such that
`R^k ≥ t`" (for `R ≥ 2`, `k ≤ t`). -/
def leastPow (R t : Nat) : Nat := leastPowFrom R t t 0

/-- [rand.util.canonical]/1: if some candidate within the search bound
satisfies `R^j ≥ t`, the search result does. -/
theorem leastPowFrom_ge (R t fuel k₀ : Nat) (h : ∃ j, k₀ ≤ j ∧ j ≤ k₀ + fuel ∧ t ≤ R ^ j) :
    t ≤ R ^ leastPowFrom R t fuel k₀ := by
  induction fuel generalizing k₀ with
  | zero =>
    obtain ⟨j, h1, h2, h3⟩ := h
    have : j = k₀ := by omega
    subst this; exact h3
  | succ fuel ih =>
    unfold leastPowFrom
    split
    · assumption
    · next hn =>
      obtain ⟨j, h1, h2, h3⟩ := h
      have : j ≠ k₀ := fun e => hn (e ▸ h3)
      exact ih (k₀ + 1) ⟨j, by omega, by omega, h3⟩

/-- [rand.util.canonical]/1: no candidate before the search result
satisfies `R^j ≥ t`. -/
theorem leastPowFrom_min (R t fuel k₀ j : Nat) (h1 : k₀ ≤ j) (h2 : j < leastPowFrom R t fuel k₀) :
    R ^ j < t := by
  induction fuel generalizing k₀ with
  | zero => simp [leastPowFrom] at h2; omega
  | succ fuel ih =>
    unfold leastPowFrom at h2
    split at h2
    · omega
    · next hn =>
      by_cases e : j = k₀
      · subst e; omega
      · exact ih (k₀ + 1) (by omega) h2

/-- [rand.util.canonical]/1: for `R ≥ 2`, `leastPow R t` is the smallest
integer `k` with `R^k ≥ t`. -/
theorem leastPow_spec (R t : Nat) (hR : 2 ≤ R) :
    t ≤ R ^ leastPow R t ∧ ∀ j, j < leastPow R t → R ^ j < t := by
  refine ⟨leastPowFrom_ge R t t 0 ⟨t, Nat.zero_le _, by omega, ?_⟩,
    fun j hj => leastPowFrom_min R t t 0 j (Nat.zero_le _) hj⟩
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hR t)

/-- [rand.util.canonical]: the quantities fixed by the template arguments of
`generate_canonical<RealType, digits, URBG>` and by `g`. -/
structure CanonicalParams where
  /-- `r = numeric_limits<RealType>::radix`. -/
  r : Nat
  /-- `numeric_limits<RealType>::digits`. -/
  realDigits : Nat
  /-- The template argument `digits`. -/
  digits : Nat
  /-- `g.min()`. -/
  gmin : Nat
  /-- `g.max()`. -/
  gmax : Nat
  deriving Repr, DecidableEq

namespace CanonicalParams

/-- [rand.util.canonical]/1: `R = g.max() - g.min() + 1`. -/
def R (P : CanonicalParams) : Nat := P.gmax - P.gmin + 1

/-- [rand.util.canonical]/1: `d`, "the smaller of `digits` and
`numeric_limits<RealType>::digits`". -/
def d (P : CanonicalParams) : Nat := Nat.min P.digits P.realDigits

/-- [rand.util.canonical]/1: `k`, "the smallest integer such that
`R^k ≥ r^d`". -/
def k (P : CanonicalParams) : Nat := leastPow P.R (P.r ^ P.d)

/-- [rand.util.canonical]/1: `x = ⌊R^k / r^d⌋`. -/
def x (P : CanonicalParams) : Nat := P.R ^ P.k / P.r ^ P.d

/-- [rand.util.canonical]/1, equation (rand.gencanonical):
`S = Σ_{i=0}^{k-1} (gᵢ - g.min()) · R^i`. -/
def S (P : CanonicalParams) (gs : List Nat) : Nat := packBase P.R (gs.map (· - P.gmin))

/-- [rand.util.canonical]/2: the acceptance test `S < x · r^d`. -/
def Accept (P : CanonicalParams) (S : Nat) : Prop := S < P.x * P.r ^ P.d

instance (P : CanonicalParams) (S : Nat) : Decidable (P.Accept S) :=
  inferInstanceAs (Decidable (_ < _))

/-- [rand.util.canonical]/3: the returned value `⌊S / x⌋ / r^d`, as the
exact fraction (numerator, denominator). -/
def result (P : CanonicalParams) (S : Nat) : Nat × Nat := (S / P.x, P.r ^ P.d)

/-- The assumptions under which the quantities of [rand.util.canonical]/1
exist: a floating-point radix `r ≥ 2` ([numeric.limits.members]) and
`g.min() < g.max()` ([rand.req.urng]). -/
structure Valid (P : CanonicalParams) : Prop where
  radix : 2 ≤ P.r
  range : P.gmin < P.gmax

/-- [rand.util.canonical]/1 with [rand.req.urng]: `R ≥ 2`. -/
theorem Valid.two_le_R {P : CanonicalParams} (h : P.Valid) : 2 ≤ P.R := by
  have := h.range; unfold R; omega

/-- [rand.util.canonical]/1: `k` is the smallest integer with
`R^k ≥ r^d`. -/
theorem k_spec (P : CanonicalParams) (h : P.Valid) :
    P.r ^ P.d ≤ P.R ^ P.k ∧ ∀ j, j < P.k → P.R ^ j < P.r ^ P.d :=
  leastPow_spec P.R _ h.two_le_R

/-- [rand.util.canonical]/1: `x ≥ 1`, so the division of /3 is defined. -/
theorem x_pos (P : CanonicalParams) (h : P.Valid) : 0 < P.x :=
  Nat.div_pos (P.k_spec h).1 (Nat.pow_pos (by have := h.radix; omega))

/-- [rand.util.canonical]/3, note: "The return value `c` satisfies
`0 ≤ c < 1`": for an accepted `S` the numerator is less than the
denominator `r^d` (and so is exactly representable with `d` radix-`r`
digits). -/
theorem result_lt_one (P : CanonicalParams) (S : Nat) (hS : P.Accept S) :
    (P.result S).1 < (P.result S).2 :=
  Nat.div_lt_of_lt_mul hS

/-- [rand.util.canonical]/1: for values `gᵢ ≤ g.max()`, `S < R^k`. -/
theorem S_lt (P : CanonicalParams) (gs : List Nat) (hgs : ∀ v ∈ gs, v ≤ P.gmax) :
    P.S gs < P.R ^ gs.length := by
  have := packBase_lt P.R (gs.map (· - P.gmin)) (by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    have := hgs v hv
    unfold R; omega)
  simpa [S] using this

/-- [rand.util.canonical]/2, note: "When `R` is a power of `r`, precisely
one attempt is made": then `r^d` divides `R^k`, … -/
theorem dvd_of_pow (P : CanonicalParams) (h : P.Valid) (j : Nat) (hR : P.R = P.r ^ j) :
    P.r ^ P.d ∣ P.R ^ P.k := by
  have hk := (P.k_spec h).1
  rw [hR, ← Nat.pow_mul] at hk ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by have := h.radix; omega)).1 hk)

/-- … and every attempt (with values in `g`'s range) is accepted. -/
theorem accept_of_pow (P : CanonicalParams) (h : P.Valid) (j : Nat) (hR : P.R = P.r ^ j)
    (gs : List Nat) (hlen : gs.length = P.k) (hgs : ∀ v ∈ gs, v ≤ P.gmax) : P.Accept (P.S gs) := by
  unfold Accept x
  rw [Nat.div_mul_cancel (P.dvd_of_pow h j hR), ← hlen]
  exact P.S_lt gs hgs

end CanonicalParams

/-- The `CanonicalParams` of a call `generate_canonical<RealType, digits,
URBG>(g)`. -/
def Urbg.canonicalParams {ε : Type} (g : Urbg ε) (r realDigits digits : Nat) : CanonicalParams :=
  { r := r, realDigits := realDigits, digits := digits, gmin := g.min, gmax := g.max }

/-- [rand.util.canonical]/1–5: `generate_canonical(g)` as a relation between
the initial state of `g`, the number of attempts made, and the outcome:

* /1: an *attempt* is `k` invocations of `g()` and the calculation of `S`;
* /2: "Attempts are made until `S < x r^d`";
* /3: the result is `⌊S / x⌋ / r^d`;
* /4: "Throws: What and when `g` throws";
* /5: "Exactly `k` invocations of `g` per attempt" (`Urbg.draw g P.k`). -/
inductive GenerateCanonical {ε : Type} (g : Urbg ε) (P : CanonicalParams) :
    g.State → Nat → Except ε ((Nat × Nat) × g.State) → Prop where
  | throws {s e} : g.draw P.k s = .error e → GenerateCanonical g P s 1 (.error e)
  | accept {s gs s'} : g.draw P.k s = .ok (gs, s') → P.Accept (P.S gs) →
      GenerateCanonical g P s 1 (.ok (P.result (P.S gs), s'))
  | retry {s gs s₁ a res} : g.draw P.k s = .ok (gs, s₁) → ¬ P.Accept (P.S gs) →
      GenerateCanonical g P s₁ a res → GenerateCanonical g P s (a + 1) res

/-- [rand.util.canonical]: executable `generate_canonical`, giving up
(`none`) after `fuel` attempts. Returns the outcome and the number of
attempts made. -/
def generateCanonicalFuel {ε : Type} (g : Urbg ε) (P : CanonicalParams) :
    Nat → g.State → Option (Except ε ((Nat × Nat) × g.State) × Nat)
  | 0, _ => none
  | fuel + 1, s =>
    match g.draw P.k s with
    | .error e => some (.error e, 1)
    | .ok (gs, s₁) =>
      if P.Accept (P.S gs) then some (.ok (P.result (P.S gs), s₁), 1)
      else (generateCanonicalFuel g P fuel s₁).map fun (res, a) => (res, a + 1)

/-- The executable version computes an outcome allowed by the
specification. -/
theorem generateCanonicalFuel_sound {ε : Type} (g : Urbg ε) (P : CanonicalParams) (fuel : Nat)
    (s : g.State) (res : Except ε ((Nat × Nat) × g.State)) (a : Nat)
    (h : generateCanonicalFuel g P fuel s = some (res, a)) : GenerateCanonical g P s a res := by
  induction fuel generalizing s a with
  | zero => simp [generateCanonicalFuel] at h
  | succ fuel ih =>
    simp only [generateCanonicalFuel] at h
    split at h
    · next e he => injection h with h; injection h with h1 h2; subst h1 h2; exact .throws he
    · next gs s₁ hd =>
      split at h
      · next hacc => injection h with h; injection h with h1 h2; subst h1 h2; exact .accept hd hacc
      · next hacc =>
        cases hr : generateCanonicalFuel g P fuel s₁ with
        | none => rw [hr] at h; cases h
        | some r =>
          obtain ⟨res', a'⟩ := r
          rw [hr] at h
          simp only [Option.map] at h
          injection h with h; injection h with h1 h2; subst h1 h2
          exact .retry hd hacc (ih _ _ hr)

/-- [rand.util.canonical]/2–4: the outcome (and the number of attempts) is
determined by `g`. -/
theorem GenerateCanonical.unique {ε : Type} {g : Urbg ε} {P : CanonicalParams} {s : g.State}
    {a b : Nat} {r₁ r₂ : Except ε ((Nat × Nat) × g.State)}
    (h₁ : GenerateCanonical g P s a r₁) (h₂ : GenerateCanonical g P s b r₂) :
    a = b ∧ r₁ = r₂ := by
  induction h₁ generalizing b r₂ with
  | throws he =>
    cases h₂ with
    | throws he' => rw [he] at he'; cases he'; exact ⟨rfl, rfl⟩
    | accept hd _ => rw [he] at hd; cases hd
    | retry hd _ _ => rw [he] at hd; cases hd
  | accept hd hacc =>
    cases h₂ with
    | throws he' => rw [hd] at he'; cases he'
    | accept hd' _ => rw [hd] at hd'; cases hd'; exact ⟨rfl, rfl⟩
    | retry hd' hn _ => rw [hd] at hd'; cases hd'; exact absurd hacc hn
  | retry hd hn _ ih =>
    cases h₂ with
    | throws he' => rw [hd] at he'; cases he'
    | accept hd' hacc => rw [hd] at hd'; cases hd'; exact absurd hacc hn
    | retry hd' _ h' =>
      rw [hd] at hd'; cases hd'
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

/-- [rand.util.canonical]/3, note: a returned value `c` satisfies
`0 ≤ c < 1`. -/
theorem GenerateCanonical.lt_one {ε : Type} {g : Urbg ε} {P : CanonicalParams} {s : g.State}
    {a : Nat} {c : Nat × Nat} {s' : g.State} (h : GenerateCanonical g P s a (.ok (c, s'))) :
    c.1 < c.2 := by
  generalize hres : (Except.ok (c, s') : Except ε _) = res at h
  induction h with
  | throws _ => cases hres
  | accept _ hacc => injection hres with hres; injection hres with h1 _; subst h1
                     exact P.result_lt_one _ hacc
  | retry _ _ _ ih => exact ih hres

/-- [rand.util.canonical]/5: the complexity: "Exactly `k` invocations of `g`
per attempt" — for a call that returns after `attempts` attempts. -/
def canonicalComplexity (P : CanonicalParams) (attempts : Nat) : Complexity :=
  .exactInvocations (P.k * attempts)

/-- [rand.util.canonical]/2, note: "When `R` is a power of `r`, precisely
one attempt is made" (for a generator whose values are within
`[g.min(), g.max()]`, [rand.req.urng]). -/
theorem GenerateCanonical.one_attempt {ε : Type} {g : Urbg ε} {P : CanonicalParams}
    (hV : P.Valid) (j : Nat) (hR : P.R = P.r ^ j)
    (hg : ∀ s v s', g.call s = .ok (v, s') → v ≤ P.gmax)
    {s : g.State} {a : Nat} {res : Except ε ((Nat × Nat) × g.State)}
    (h : GenerateCanonical g P s a res) : a = 1 := by
  have hall : ∀ k s gs s', g.draw k s = .ok (gs, s') → ∀ v ∈ gs, v ≤ P.gmax := by
    intro k
    induction k with
    | zero => intro s gs s' h v hv; simp [Urbg.draw] at h; rw [h.1] at hv; cases hv
    | succ k ih =>
      intro s gs s' h v hv
      simp only [Urbg.draw] at h
      split at h
      · cases h
      · next hc =>
        split at h
        · cases h
        · next hd =>
          injection h with h; injection h with h1 _
          subst h1
          rcases List.mem_cons.1 hv with rfl | hv
          · exact hg _ _ _ hc
          · exact ih _ _ _ hd v hv
  cases h with
  | throws _ => rfl
  | accept _ _ => rfl
  | retry hd hn _ =>
    exact absurd (P.accept_of_pow hV j hR _ (Urbg.draw_length g _ _ _ _ hd) (hall _ _ _ _ hd)) hn

/-- An engine of [rand.eng] as a (non-throwing) uniform random bit
generator. -/
def EngineModel.toUrbg (E : EngineModel) : Urbg Empty :=
  { State := E.State, min := E.min, max := E.max, call := fun s => .ok (E.call s) }

/-- A generator for checks: delivers the values of a fixed list (each in
`[lo, hi]`), then throws. -/
def listUrbg (lo hi : Nat) : Urbg String :=
  { State := List Nat, min := lo, max := hi,
    call := fun | [] => .error "exhausted" | v :: vs => .ok (v, vs) }

-- [rand.util.canonical]/1: binary `double` (r = 2, 53 digits) over a 32-bit
-- generator: R = 2^32, d = 53, k = 2, x = 2^11.
#guard (CanonicalParams.mk 2 53 53 0 (2 ^ 32 - 1)).k = 2
#guard (CanonicalParams.mk 2 53 53 0 (2 ^ 32 - 1)).x = 2 ^ 11
-- `digits` larger than the type's digits is clamped; smaller is honoured.
#guard (CanonicalParams.mk 2 24 100 0 (2 ^ 32 - 1)).d = 24
#guard (CanonicalParams.mk 2 53 10 0 (2 ^ 32 - 1)).k = 1
-- minstd_rand0: R = 2^31 - 2 is not a power of 2: k = 2.
#guard (CanonicalParams.mk 2 53 53 1 2147483646).k = 2
-- A small case: R = 10 (values 1..10), r = 2, d = 3: r^d = 8, k = 1, x = 1.
-- The values 9 and 10 (S = 8, 9) are rejected, 6 (S = 5) gives 5/8.
#guard (generateCanonicalFuel (listUrbg 1 10) (CanonicalParams.mk 2 3 3 1 10) 10 [9, 10, 6, 2]).map
  (fun (r, a) => (r.toOption, a)) = some (some ((5, 8), [2]), 3)
-- [rand.util.canonical]/4: an exception from `g` propagates.
#guard (generateCanonicalFuel (listUrbg 1 10) (CanonicalParams.mk 2 3 3 1 10) 10 [9, 10]).map
  (fun (r, a) => (r.toOption.isNone, a)) = some (true, 3)
-- R = 4 (values 0..3), r = 2, d = 3: k = 2, x = 2; one attempt of two calls:
-- S = 3 + 2·4 = 11, result ⌊11/2⌋/8 = 5/8.
#guard (generateCanonicalFuel (listUrbg 0 3) (CanonicalParams.mk 2 3 3 0 3) 10 [3, 2, 1]).map
  (fun (r, a) => (r.toOption, a)) = some (some ((5, 8), [1]), 1)

end CppStd.Numerics.Part02
