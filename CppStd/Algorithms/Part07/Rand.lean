import CppStd.Algorithms.Part07.Memory

/-!
# [alg.rand], [alg.rand.generate] `ranges::generate_random`

The generator (and distribution) is modelled as a state machine producing
values; the output range as a sequence of elements that get assigned.
-/

namespace CppStd.Algorithms.Part07

/-- A source of values with state `σ`.

* For `generate_random(r, g)` ([alg.rand.generate]/1) the state is that of
  the generator `g`, `next` is `g()`, `memberRange` is
  `g.generate_random(std::forward<R>(r))` and `memberSpan` is
  `g.generate_random(s)` for `s` of type `span<invoke_result_t<G&>, N>`.
* For `generate_random(r, g, d)` ([alg.rand.generate]/5) the state is that
  of `d` and `g` together, `next` is `invoke(d, g)`, `memberRange` is
  `d.generate_random(std::forward<R>(r), g)` and `memberSpan` is
  `d.generate_random(s, g)`.

A member is `none` when the corresponding expression is not well-formed.
A present member takes the number of elements to fill and returns the
values written, in order, and the new state. -/
structure Source (σ ν : Type) where
  next : σ → ν × σ
  memberRange : Option (Nat → σ → List ν × σ) := none
  memberSpan : Option (Nat → σ → List ν × σ) := none

namespace Source
variable {σ ν : Type} (S : Source σ ν)

/-- `ranges::generate(r, ref(g))` ([alg.generate], owning subclause) on a
range of `n` elements: assigns the results of `n` successive invocations,
in order. This is the reference behavior of [alg.rand.generate]/3 and /7,
and the third bullet of /1 and /5. -/
def generate : Nat → σ → List ν × σ
  | 0, s => ([], s)
  | n + 1, s =>
    let (v, s1) := S.next s
    let (vs, s2) := generate n s1
    (v :: vs, s2)

/-- One step of the second bullet of [alg.rand.generate]/1 and /5: a single
invocation `g()` (resp. `invoke(d, g)`), or an invocation of
`generate_random(s)` on a span of `N` elements. -/
inductive Chunk where
  | single
  | span (N : Nat)
  deriving Repr, DecidableEq

/-- Number of elements a step fills. -/
def Chunk.size : Chunk → Nat
  | .single => 1
  | .span N => N

/-- Total number of elements a sequence of steps fills. -/
def planSize : List Chunk → Nat
  | [] => 0
  | c :: cs => c.size + planSize cs

/-- Run a sequence of steps. `none` if a `span` step is used although
`generate_random(s)` is not well-formed: such a plan is not available to
the implementation. -/
def runPlan : List Chunk → σ → Option (List ν × σ)
  | [], s => some ([], s)
  | .single :: cs, s =>
    let (v, s1) := S.next s
    (runPlan cs s1).map fun (vs, s2) => (v :: vs, s2)
  | .span N :: cs, s =>
    match S.memberSpan with
    | none => none
    | some f =>
      let (vs1, s1) := f N s
      (runPlan cs s1).map fun (vs2, s2) => (vs1 ++ vs2, s2)

/-- [alg.rand.generate]/1 and /5 (*Effects*), as the values assigned to the
`len` elements of `r` and the resulting state.

* If the member taking the whole range is well-formed, it is called.
* Otherwise, if `R` models `sized_range`, `r` is filled with
  `ranges::size(r)` values "by performing an unspecified number of
  invocations" of the two forms: the choice is the parameter `plan`, which
  must fill exactly `len` elements (`N` can differ between steps).
* Otherwise, `ranges::generate` is called.

`none` means `plan` is not a choice the implementation may make. -/
def generateRandom (sized : Bool) (plan : List Chunk) (len : Nat) (s : σ) :
    Option (List ν × σ) :=
  match S.memberRange with
  | some f => some (f len s)
  | none =>
    if sized then
      if planSize plan = len then S.runPlan plan s else none
    else some (S.generate len s)

/-- The requirement that [alg.rand.generate]/3 and /7 (*Remarks*) place on
the members: a `generate_random` member fills its argument with the same
values, and leaves the same state, as successive invocations would
(note in /3). -/
structure Consistent : Prop where
  range : ∀ f, S.memberRange = some f → ∀ n s, f n s = S.generate n s
  span : ∀ f, S.memberSpan = some f → ∀ n s, f n s = S.generate n s

/-- [alg.rand.generate]/3 and /7 (*Remarks*): "the effects of
`generate_random(r, g)` shall be equivalent to
`ranges::generate(std::forward<R>(r), ref(g))`", for every choice the
implementation may make. -/
def RemarksHold : Prop :=
  ∀ (sized : Bool) (plan : List Chunk) (len : Nat) (s : σ) (r : List ν × σ),
    S.generateRandom sized plan len s = some r → r = S.generate len s

/-- `ranges::generate` over a range split in two is the two generations in
sequence. -/
theorem generate_add (a b : Nat) (s : σ) :
    S.generate (a + b) s =
      ((S.generate a s).1 ++ (S.generate b (S.generate a s).2).1,
        (S.generate b (S.generate a s).2).2) := by
  induction a generalizing s with
  | zero => simp [generate]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [generate, ih]
    rfl

/-- `ranges::generate` assigns exactly `n` values. -/
theorem generate_length (n : Nat) (s : σ) : (S.generate n s).1.length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [generate, ih]

/-- With consistent members, any available plan produces the values of
`ranges::generate`. -/
theorem runPlan_eq_generate (h : S.Consistent) (plan : List Chunk) (s : σ) (r : List ν × σ)
    (hr : S.runPlan plan s = some r) : r = S.generate (planSize plan) s := by
  induction plan generalizing s r with
  | nil => simp [runPlan] at hr; simp [planSize, generate, hr]
  | cons c cs ih =>
    cases c with
    | single =>
      simp only [runPlan] at hr
      cases hrec : S.runPlan cs (S.next s).2 with
      | none => rw [hrec] at hr; cases hr
      | some r' =>
        rw [hrec] at hr
        have := ih _ _ hrec
        simp only [Option.map] at hr
        cases hr
        simp only [planSize, Chunk.size, generate_add, generate, this]
        simp
    | span N =>
      simp only [runPlan] at hr
      cases hm : S.memberSpan with
      | none => rw [hm] at hr; cases hr
      | some f =>
        rw [hm] at hr
        simp only at hr
        cases hrec : S.runPlan cs (f N s).2 with
        | none => rw [hrec] at hr; cases hr
        | some r' =>
          rw [hrec] at hr
          have := ih _ _ hrec
          simp only [Option.map] at hr
          cases hr
          rw [h.span f hm] at this
          simp only [planSize, Chunk.size, generate_add, this, h.span f hm]

/-- [alg.rand.generate]/3 and /7: the *Remarks* hold exactly when the
members are consistent with invocation — the content of the notes "this
implies that `g.generate_random(a)` fills `a` with the same values as
produced by invocation of `g()`". -/
theorem remarksHold_of_consistent (h : S.Consistent) : S.RemarksHold := by
  intro sized plan len s r hr
  unfold generateRandom at hr
  cases hm : S.memberRange with
  | some f =>
    rw [hm] at hr
    simp only [Option.some.injEq] at hr
    rw [← hr]; exact h.range f hm len s
  | none =>
    rw [hm] at hr
    cases sized with
    | false => simpa using hr.symm
    | true =>
      simp only [↓reduceIte] at hr
      split at hr
      · rename_i hp
        rw [← hp]; exact S.runPlan_eq_generate h plan s r hr
      · cases hr

/-- Converse for the range member: if the *Remarks* hold, the member taking
the whole range agrees with invocation. -/
theorem consistent_range_of_remarksHold (h : S.RemarksHold) (f : Nat → σ → List ν × σ)
    (hf : S.memberRange = some f) (n : Nat) (s : σ) : f n s = S.generate n s :=
  h false [] n s (f n s) (by simp [generateRandom, hf])

/-- [alg.rand.generate]/2, /6 with /3, /7: under the *Remarks*, every
element of the range is assigned: `len` values are produced, so the
returned iterator `ranges::end(r)` is the position after the last element
written. -/
theorem generateRandom_length (h : S.RemarksHold) (sized : Bool) (plan : List Chunk)
    (len : Nat) (s : σ) (r : List ν × σ) (hr : S.generateRandom sized plan len s = some r) :
    r.1.length = len := by
  rw [h sized plan len s r hr]; exact S.generate_length len s

end Source

/-- The source for `generate_random(r, g, d)` ([alg.rand.generate]/5):
`invoke(d, g)` on the combined state of distribution `δ` and generator
`γ`, with the members of `d` if they are well-formed. -/
def distributionSource {δ γ ν : Type} (invoke : δ → γ → ν × δ × γ)
    (memberRange memberSpan : Option (Nat → δ × γ → List ν × δ × γ) := none) :
    Source (δ × γ) ν :=
  { next := fun s => invoke s.1 s.2, memberRange := memberRange, memberSpan := memberSpan }

/-- The template constraints of `generate_random` ([alg.rand.generate],
*requires-clause*s of the four declarations). The standard concepts are
owned by [range.refinements], [iterator.concept.output],
[rand.req.urng] and [concept.invocable]; they are parameters. -/
structure GenerateRandomConstraints where
  /-- `output_range<R, T>` (range overloads) or `output_iterator<O, T>`
  and `sentinel_for<S, O>` (iterator overloads), `T` the result type. -/
  outputOk : Prop
  /-- `uniform_random_bit_generator<remove_cvref_t<G>>`. -/
  urbg : Prop
  /-- For the overloads with a distribution: `invocable<D&, G&>`; `none`
  for the overloads without `D`. -/
  invocableD : Option Prop
  /-- `invoke_result_t<G&>`, or `invoke_result_t<D&, G&>` with a
  distribution. -/
  resultType : CppType

/-- [alg.rand.generate]: the constraints of the overloads. Without a
distribution: `output_range<R, invoke_result_t<G&>> &&
uniform_random_bit_generator<remove_cvref_t<G>>`. With a distribution,
additionally `invocable<D&, G&>` and
`is_arithmetic_v<invoke_result_t<D&, G&>>`. -/
def GenerateRandomConstraints.satisfied (c : GenerateRandomConstraints) : Prop :=
  c.outputOk ∧ c.urbg ∧
    match c.invocableD with
    | none => True
    | some inv => inv ∧ c.resultType.isArithmetic = true

/-- Overwrite the elements of `xs` from position `first` on with `vals`
(assignment through an output range). -/
def assignFrom : List ν → Nat → List ν → List ν
  | xs, _, [] => xs
  | xs, p, v :: vs => assignFrom (xs.set p v) (p + 1) vs

theorem assignFrom_length (xs : List ν) (p : Nat) (vals : List ν) :
    (assignFrom xs p vals).length = xs.length := by
  induction vals generalizing xs p with
  | nil => rfl
  | cons v vs ih => simp [assignFrom, ih]

/-- Result of a `generate_random` call: the container after assignment,
the returned iterator, and the new generator (and distribution) state. -/
structure GenerateRandomResult (σ ν : Type) where
  elems : List ν
  ret : BorrowedIter
  state : σ

/-- [alg.rand.generate]/1–2 and /5–6: the range overloads
`ranges::generate_random(R&& r, G&& g)` and `(R&& r, G&& g, D&& d)` applied
to the elements `[r.first, r.last)` of `xs`. *Returns*: `ranges::end(r)`
(as `borrowed_iterator_t<R>`). `sized` is whether `R` models
`sized_range`; `plan` is the implementation's unspecified choice. -/
def generateRandomR (S : Source σ ν) (sized : Bool) (plan : List Source.Chunk) (xs : List ν)
    (r : Range) (s : σ) : Option (GenerateRandomResult σ ν) :=
  (S.generateRandom sized plan (r.last - r.first) s).map fun (vals, s') =>
    { elems := assignFrom xs r.first vals, ret := borrowedIter r.borrowed r.last, state := s' }

/-- [alg.rand.generate]/4 and /8: the iterator overloads
`ranges::generate_random(O first, S last, G&& g)` and
`(O first, S last, G&& g, D&& d)`, equivalent to
`return generate_random(subrange<O, S>(std::move(first), last), g /*, d*/);`.
`subrange<O, S>` is a borrowed range, and models `sized_range` exactly when
`sized_sentinel_for<S, O>` holds ([range.subrange], owning subclause). -/
def generateRandomIter (S : Source σ ν) (sizedSentinel : Bool) (plan : List Source.Chunk)
    (xs : List ν) (first last : Nat) (s : σ) : Option (GenerateRandomResult σ ν) :=
  generateRandomR S sizedSentinel plan xs ⟨first, last, true⟩ s

/-- [alg.rand.generate]/4, /8 with /2, /6: the iterator overloads return
`last`. -/
theorem generateRandomIter_ret (S : Source σ ν) (b : Bool) (plan : List Source.Chunk)
    (xs : List ν) (first last : Nat) (s : σ) (res : GenerateRandomResult σ ν)
    (h : generateRandomIter S b plan xs first last s = some res) : res.ret = .iter last := by
  unfold generateRandomIter generateRandomR at h
  cases hg : S.generateRandom b plan (last - first) s with
  | none => rw [hg] at h; cases h
  | some v => rw [hg] at h; simp [Option.map, borrowedIter] at h; rw [← h]

/-! ### Examples -/

/-- A counter generator: `g()` returns the state and increments it. No
`generate_random` members. -/
def counter : Source Nat Nat := { next := fun s => (s, s + 1) }

/-- A counter with a (conforming) vectorized `generate_random(span)`. -/
def counterBulk : Source Nat Nat :=
  { counter with memberSpan := some fun n s => ((List.range' s n), s + n) }

/-- A counter whose bulk member produces different values: it violates
[alg.rand.generate]/3. -/
def counterBad : Source Nat Nat :=
  { counter with memberRange := some fun n s => (List.replicate n 0, s) }

#guard counter.generate 3 5 = ([5, 6, 7], 8)
-- Unsized range: third bullet, `ranges::generate`.
#guard counter.generateRandom false [] 3 5 = some ([5, 6, 7], 8)
-- Sized range: any mix of single invocations and span calls.
#guard counterBulk.generateRandom true [.span 2, .single, .span 1] 4 5 = some ([5, 6, 7, 8], 9)
#guard counterBulk.generateRandom true [.span 4] 4 5 = counter.generateRandom true
  [.single, .single, .single, .single] 4 5
-- A plan that fills the wrong number of elements, or uses a missing
-- member, is not available.
#guard counterBulk.generateRandom true [.span 3] 4 5 = none
#guard counter.generateRandom true [.span 4] 4 5 = none
-- The non-conforming member is observably different from `ranges::generate`.
#guard counterBad.generateRandom true [] 2 5 ≠ some (counterBad.generate 2 5)
-- Range overload: assigns into `[1, 3)` and returns `ranges::end(r)`.
#guard ((generateRandomR counter false [] [0, 0, 0, 0] ⟨1, 3, true⟩ 7).map
  fun r => (r.elems, r.ret, r.state)) = some ([0, 7, 8, 0], .iter 3, 9)
#guard ((generateRandomIter counter true [.single, .single] [0, 0, 0, 0] 2 4 7).map
  fun r => (r.elems, r.ret, r.state)) = some ([0, 0, 7, 8], .iter 4, 9)
-- Distribution overload: `invoke(d, g)` scales the generator's output.
#guard (distributionSource (fun (d g : Nat) => (d * g, d, g + 1))).generate 3 (10, 1)
  = ([10, 20, 30], (10, 4))

/-- The counter with a conforming span member satisfies the *Remarks*. -/
theorem counterBulk_remarksHold : counterBulk.RemarksHold := by
  apply Source.remarksHold_of_consistent
  have key : ∀ n s, (List.range' s n, s + n) = counterBulk.generate n s := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      have := ih (s + 1)
      simp only [Source.generate, counterBulk, counter] at this ⊢
      rw [← this]
      simp [List.range', Nat.add_assoc, Nat.add_comm 1 n]
  constructor
  · intro f hf; cases hf
  · intro f hf n s
    simp only [counterBulk, Option.some.injEq] at hf
    rw [← hf]; exact key n s

/-- The non-conforming member violates the *Remarks* of
[alg.rand.generate]/3. -/
theorem counterBad_not_remarksHold : ¬ counterBad.RemarksHold := by
  intro h
  have := h true [] 2 5 ([0, 0], 5) (by decide)
  revert this
  decide

end CppStd.Algorithms.Part07
