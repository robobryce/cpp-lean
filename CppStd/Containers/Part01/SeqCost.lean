import CppStd.Containers.Part01.SeqOperands

/-!
# [sequence.reqmts]/3 (sequence-dependent complexities), /13 and /64
# (reallocation recommendations) and /70 (amortized constant time)
-/

namespace CppStd.Containers.Part01

variable {T A : Type}

/-! ## [sequence.reqmts]/3: the complexities are sequence dependent -/

/-- [sequence.reqmts]/3: the statements and expressions of /5–68 whose
complexities are sequence dependent. -/
inductive SeqOp where
  /-- `X u(n, t)` (/5–7). -/
  | fillCtor
  /-- `X u(i, j)` (/8–10). -/
  | rangeCtor
  /-- `X(from_range, rg)` (/11–14). -/
  | fromRangeCtor
  /-- `X(il)` (/15). -/
  | ilCtor
  /-- `a = il` (/16–19). -/
  | ilAssign
  /-- `a.emplace(p, args)` (/20–23). -/
  | emplace
  /-- `a.insert(p, t)`, `a.insert(p, rv)` (/24–31). -/
  | insertValue
  /-- `a.insert(p, n, t)` (/32–35). -/
  | insertFill
  /-- `a.insert(p, i, j)` (/36–39). -/
  | insertIter
  /-- `a.insert_range(p, rg)` (/40–43). -/
  | insertRange
  /-- `a.insert(p, il)` (/44). -/
  | insertIl
  /-- `a.erase(q)` (/45–48). -/
  | erase
  /-- `a.erase(q1, q2)` (/49–52). -/
  | eraseRange
  /-- `a.clear()` (/53–56). -/
  | clear
  /-- `a.assign(i, j)` (/57–59). -/
  | assignIter
  /-- `a.assign_range(rg)` (/60–64). -/
  | assignRange
  /-- `a.assign(il)` (/65). -/
  | assignIl
  /-- `a.assign(n, t)` (/66–68). -/
  | assignFill
  deriving Repr, DecidableEq

/-- [sequence.reqmts]/56: the only complexity this subclause states among
the expressions of /5–68 is that of `a.clear()`: linear. -/
def SeqOp.statedComplexity : SeqOp → Option Complexity
  | .clear => some .linear
  | _ => none

/-- [sequence.reqmts]/3: the complexity of each expression is sequence
dependent: a function of the sequence container `X`. -/
def SequenceComplexity : Type := StdContainer → SeqOp → Option Complexity

/-- [sequence.reqmts]/3: a sequence-dependent complexity assignment is
consistent with this subclause if it agrees with `a.clear()` being linear
for every sequence container. -/
def SequenceComplexity.Extends (C : SequenceComplexity) : Prop :=
  ∀ k op c, SeqOp.statedComplexity op = some c → C k op = some c

/-- The specifications of /5–68 state exactly `SeqOp.statedComplexity`: no
complexity for every operation but `clear()`. -/
theorem seqSpecs_statedComplexity (E : Env T A) (R : RangeType) (copyArg : T → E.Args)
    (assignableFromDeref : Prop) :
    (fillCtorSpec E).complexity = (fun _ => SeqOp.statedComplexity .fillCtor) ∧
    (rangeCtorSpec E).complexity = (fun _ => SeqOp.statedComplexity .rangeCtor) ∧
    (fromRangeCtorSpec E R).complexity = (fun _ => SeqOp.statedComplexity .fromRangeCtor) ∧
    (ilCtorSpec E copyArg).complexity = (fun _ => SeqOp.statedComplexity .ilCtor) ∧
    (ilAssignSpec E).complexity = (fun _ => SeqOp.statedComplexity .ilAssign) ∧
    (emplaceSpec E).complexity = (fun _ => SeqOp.statedComplexity .emplace) ∧
    (insertSpec E).complexity = (fun _ => SeqOp.statedComplexity .insertValue) ∧
    (insertFillSpec E).complexity = (fun _ => SeqOp.statedComplexity .insertFill) ∧
    (insertIterSpec E).complexity = (fun _ => SeqOp.statedComplexity .insertIter) ∧
    (insertRangeSpec E R).complexity = (fun _ => SeqOp.statedComplexity .insertRange) ∧
    (insertIlSpec E copyArg).complexity = (fun _ => SeqOp.statedComplexity .insertIl) ∧
    (eraseSpec E).complexity = (fun _ => SeqOp.statedComplexity .erase) ∧
    (eraseRangeSpec E).complexity = (fun _ => SeqOp.statedComplexity .eraseRange) ∧
    (clearSpec (T := T) (A := A)).complexity = (fun _ => SeqOp.statedComplexity .clear) ∧
    (assignIterSpec E assignableFromDeref).complexity = (fun _ => SeqOp.statedComplexity .assignIter) ∧
    (assignRangeSpec E R True default default).complexity = (fun _ => SeqOp.statedComplexity .assignRange) ∧
    (assignIlSpec E copyArg assignableFromDeref).complexity = (fun _ => SeqOp.statedComplexity .assignIl) ∧
    (assignFillSpec E).complexity = (fun _ => SeqOp.statedComplexity .assignFill) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- [sequence.reqmts]/3: where the subclause states no complexity, meeting
the specification imposes no bound on the number of element operations;
the cost is left to the sequence container. -/
theorem Spec.Meets.of_sound {In Out : Type} (S : Spec In Out) (h : ∀ i, S.complexity i = none)
    (b : Behavior In Out)
    (hs : ∀ i o n, S.Expects i → S.HardExpects i → b i o n → S.ensures i o) : S.Meets b :=
  ⟨hs, 0, fun i o n _ _ _ k hk => by
    have hnone := h i
    rw [hk] at hnone
    cases hnone⟩

/-- [sequence.reqmts]/56: meeting the specification of `a.clear()` bounds the
cost linearly: some constant `c` with cost at most `c * size() + c`. -/
theorem clearSpec_cost {T A : Type} (b : Behavior (CState T A) (CState T A))
    (h : (clearSpec (T := T) (A := A)).Meets b) :
    ∃ c, ∀ a a' n, b a a' n → n ≤ c * a.size + c := by
  obtain ⟨c, hc⟩ := h.cost
  refine ⟨c, fun a a' n hb => ?_⟩
  exact hc a a' n (by simp [Spec.Expects, Spec.Holds, clearSpec]) (by simp [Spec.HardExpects, Spec.Holds, clearSpec]) hb .linear
    rfl

/-- [sequence.reqmts]/3: an instance of a sequence-dependent complexity
assignment: erasing one element of a `list` or `forward_list` takes constant
time, while for a `vector`, `inplace_vector`, or `deque` the elements after
the erased one are moved, taking linear time ([list], [vector]). -/
def exampleSequenceComplexity : SequenceComplexity :=
  fun k op =>
    if op == .erase then
      if k ∈ [StdContainer.list, .forwardList] then some .constant
      else if k ∈ [StdContainer.vector, .inplaceVector, .deque] then some .linear
      else none
    else SeqOp.statedComplexity op

/-- The example extends the stated complexity. -/
theorem exampleSequenceComplexity_extends : exampleSequenceComplexity.Extends := by
  intro k op c h
  cases op with
  | erase => cases h
  | _ => simp [exampleSequenceComplexity]; exact h

-- [sequence.reqmts]/3: the complexity of `a.erase(q)` differs by sequence container.
#guard exampleSequenceComplexity .list .erase == some .constant
#guard exampleSequenceComplexity .vector .erase == some .linear
#guard exampleSequenceComplexity .list .clear == some .linear

/-! ## [sequence.reqmts]/13, /64: reallocation counts -/

/-- [sequence.reqmts]/13, /64: how an implementation that has reserved `c`
slots of capacity grows it to hold `n` elements: by doubling whenever the
size would exceed the capacity. The number of reallocations is the number
of doublings performed after the initial reservation; `fuel` bounds the
computation. -/
def doublingsToReach : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, c, n => if n ≤ c then 0 else 1 + doublingsToReach fuel (2 * max 1 c) n

/-- [sequence.reqmts]/13, /64: an implementation that reserves `reserve`
capacity for a range of `distance` elements before inserting them performs
`reserveThenInsert reserve distance` reallocations. -/
def reserveThenInsert (reserve distance : Nat) : Nat := doublingsToReach (distance + 1) reserve distance

/-- [sequence.reqmts]/13, /64: an implementation that reserves at least the
distance of the range performs no reallocation at all. -/
theorem reserveThenInsert_of_le (reserve distance : Nat) (h : distance ≤ reserve) :
    reserveThenInsert reserve distance = 0 := by
  simp [reserveThenInsert, doublingsToReach, h]

/-- [sequence.reqmts]/13: *Recommended practice* is achievable: an
implementation that reserves `ranges::reserve_hint(rg)` performs at most a
single reallocation when `ranges::distance(rg) <= ranges::reserve_hint(rg)`. -/
theorem reservePolicy_fromRangeCtorRecommended (R : RangeType) (distance reserveHint : Nat)
    (h : distance ≤ reserveHint) :
    FromRangeCtorRecommended R distance reserveHint (reserveThenInsert reserveHint distance) := by
  intro _ _
  rw [reserveThenInsert_of_le _ _ h]
  omega

/-- [sequence.reqmts]/64: *Recommended practice* is achievable: the
same reservation performs no reallocation when assigning. -/
theorem reservePolicy_assignRangeRecommended (R : RangeType) (distance reserveHint : Nat)
    (h : distance ≤ reserveHint) :
    AssignRangeRecommended R distance reserveHint (reserveThenInsert reserveHint distance) := by
  intro _ _
  rw [reserveThenInsert_of_le _ _ h]
  omega

/-- [sequence.reqmts]/13, /64: an implementation that reserves less than the
distance must reallocate: inserting `reserve + 1` elements into `reserve`
slots of capacity reallocates at least once. -/
theorem reserveThenInsert_lt (reserve : Nat) (distance : Nat) (h : distance > reserve)
    (_hfuel : distance ≥ 1) : reserveThenInsert reserve distance ≥ 1 := by
  rw [reserveThenInsert, doublingsToReach, if_neg (by omega)]
  omega

/-- [sequence.reqmts]/64: an implementation that starts from no capacity
and grows by doubling performs reallocations for a nonempty range, so it
does not follow the recommendation for `assign_range`. -/
theorem noReserve_not_assignRangeRecommended (R : RangeType)
    (hR : R.approximatelySizedRange = true) (distance reserveHint : Nat)
    (h : distance ≤ reserveHint) (hd : distance ≥ 1) :
    ¬ AssignRangeRecommended R distance reserveHint (reserveThenInsert 0 distance) := by
  intro hrec
  have := hrec hR h
  have h1 := reserveThenInsert_lt 0 distance (by omega) hd
  omega

/-- [sequence.reqmts]/13: a construction from a range of 5 elements starting
from no capacity performs 3 reallocations (capacities 2, 4, 8), more than the
single reallocation recommended when the hint covers the distance. -/
theorem noReserve_not_fromRangeCtorRecommended (R : RangeType)
    (hR : R.approximatelySizedRange = true) :
    ¬ FromRangeCtorRecommended R 5 5 (reserveThenInsert 0 5) := by
  intro hrec
  have := hrec hR (by decide)
  have : reserveThenInsert 0 5 = 3 := by decide
  omega

-- [sequence.reqmts]/13: the three doublings 0 → 2 → 4 → 8.
#guard doublingsToReach 5 0 5 = 3
#guard doublingsToReach 5 5 5 = 0
#guard doublingsToReach 6 4 6 = 1

/-! ## [sequence.reqmts]/70: amortized constant time -/

/-- [sequence.reqmts]/70: the abstract cost relation of an operation, made
concrete: a step `s → s'` of cost `n` is an evaluation of the operation,
taking the container from state `s` to state `s'` and performing `n`
operations on the contained elements ([container.requirements.pre]/2).
`pre` and `post` read the container state out of the input and the outcome. -/
def inducedStep {In Out : Type} (pre : In → CState T A) (post : Out → CState T A)
    (b : Behavior In Out) : CState T A → CState T A → Nat → Prop :=
  fun s s' n => ∃ i o, b i o n ∧ pre i = s ∧ post o = s'

/-- [sequence.reqmts]/70 with /101–108: the cost relation of `push_back`
induced by a behavior meeting `push_back` consists of appends: every step
appends one copy of the operand. -/
theorem inducedStep_pushBack (E : Env T A) (v : ValueOperand T)
    (b : Behavior (CState T A × ValueOperand T) (CState T A))
    (h : (pushBackSpec E).Meets b) (hv : pushExpects E v) :
    ∀ s s' n, inducedStep id id (fun s s' n => b (s, v) s' n) s s' n →
      Appends s [v.construct E s.alloc] s' := by
  rintro s s' n ⟨i, o, hb, hi, ho⟩
  have := h.sound (i, v) o n (by simp [Spec.Expects, Spec.Holds, pushBackSpec, hv]) (by simp [Spec.HardExpects, Spec.Holds, pushBackSpec]) hb
  simp only [id_eq] at hi ho
  rw [hi, ho] at this
  exact this

/-- [sequence.reqmts]/70: amortized constant time over an arbitrary state
space `S` of the implementation, for runs of evaluations starting in a state
satisfying `start`. -/
def AmortizedOn {S : Type} (step : S → S → Nat → Prop) (start : S → Prop) : Prop :=
  ∀ s₀ : S, start s₀ → AmortizedConstant (Run step s₀)

/-- [sequence.reqmts]/70: the requirement on an optional operation is
amortized constant time over runs starting from an empty container. -/
theorem TakesAmortizedConstantTime_eq (step : CState T A → CState T A → Nat → Prop) :
    TakesAmortizedConstantTime step = AmortizedOn step (fun s => s.elems = []) := rfl

/-- [sequence.reqmts]/70: a vector-like implementation keeps a capacity
alongside the elements; its state is the container state paired with the
capacity. -/
abbrev GrowthState (T A : Type) := CState T A × Nat

/-- [sequence.reqmts]/101–108: a `push_back` evaluation for a vector-like
implementation with capacity doubling. If there is spare capacity, the
element is constructed in place (one element operation) and nothing is
invalidated. Otherwise the elements are moved to a buffer of twice the
capacity (`size` moves and one construction) and the past-the-end iterator
is invalidated. -/
def doublingPushStep (E : Env T A) (x : ValueOperand T) : GrowthState T A → GrowthState T A → Nat → Prop
  | (s, c), (s', c'), n =>
      let fresh := s.ids.foldr max 0 + 1
      s'.elems = s.elems ++ [⟨fresh, x.construct E s.alloc⟩] ∧ s'.alloc = s.alloc ∧
      (if s.size < c then c' = c ∧ n = 1 ∧ s'.endTag = s.endTag
       else c' = 2 * max 1 c ∧ n = s.size + 1 ∧ s'.endTag = s.endTag + 1)

/-- The potential function of the doubling implementation: twice the size
minus the capacity. -/
def growthPotential (g : GrowthState T A) : Int := 2 * g.1.size - g.2

/-- [sequence.reqmts]/70: each evaluation has amortized cost at most `3`:
the real cost plus the change in potential is at most `3`, in every state
whose size fits its capacity. -/
theorem doublingPushStep_potential (E : Env T A) (x : ValueOperand T) {s s' : CState T A}
    {c c' n : Nat} (h : doublingPushStep E x (s, c) (s', c') n) (hinv : s.size ≤ c) :
    (n : Int) + growthPotential (s', c') ≤ 3 + growthPotential (s, c) := by
  have hs' : s'.size = s.size + 1 := by simp [CState.size, h.1]
  simp only [growthPotential, hs']
  by_cases hlt : s.size < c
  · have hc := h.2.2
    simp only [hlt, ite_true] at hc
    obtain ⟨hc, hn, _⟩ := hc
    rw [hc, hn]
    omega
  · have hc := h.2.2
    simp only [hlt, ite_false] at hc
    obtain ⟨hc, hn, _⟩ := hc
    have hsc : s.size = c := by omega
    rw [hc, hn]
    by_cases h1 : 1 ≤ c
    · rw [Nat.max_eq_right h1]; omega
    · have hc0 : c = 0 := by omega
      rw [show max 1 c = 1 by omega]
      omega

/-- A run of evaluations together with its final state. -/
inductive RunTo {S : Type} (step : S → S → Nat → Prop) : S → List Nat → S → Prop where
  | nil (s : S) : RunTo step s [] s
  | cons {s s' s'' : S} {n : Nat} {l : List Nat} : step s s' n → RunTo step s' l s'' →
      RunTo step s (n :: l) s''

/-- Every run has a final state. -/
theorem Run.exists_RunTo {S : Type} {step : S → S → Nat → Prop} :
    ∀ {s : S} {l : List Nat}, Run step s l → ∃ s', RunTo step s l s' := by
  intro s l hl
  induction hl with
  | nil s => exact ⟨s, .nil s⟩
  | cons hs _ ih => obtain ⟨s'', h⟩ := ih; exact ⟨s'', .cons hs h⟩

/-- [sequence.reqmts]/70: facts about one evaluation with spare capacity or
with a reallocation: the size still fits the capacity, the real cost plus
the change of potential is at most `3` (the amortized cost), and the
potential either grows by `2`, or is reset to `2` by a reallocation (to `0`
for the very first allocation of an empty container of capacity `0`). -/
theorem doublingPushStep_cases (E : Env T A) (x : ValueOperand T) {g g' : GrowthState T A}
    {n : Nat} (h : doublingPushStep E x g g' n) (hinv : g.1.size ≤ g.2) :
    g'.1.size ≤ g'.2 ∧
      ((n : Int) + growthPotential g' ≤ 3 + growthPotential g) ∧
      (growthPotential g' = growthPotential g + 2 ∨ growthPotential g' = 2 ∨
        (growthPotential g = 0 ∧ growthPotential g' = 0)) := by
  have hsz : g'.1.size = g.1.size + 1 := by simp [CState.size, h.1]
  by_cases hlt : g.1.size < g.2
  · have hc := h.2.2
    simp only [hlt, ite_true] at hc
    obtain ⟨hc, hn, _⟩ := hc
    simp only [growthPotential, hsz, hc, hn]
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  · have hc := h.2.2
    simp only [hlt, ite_false] at hc
    obtain ⟨hc, hn, _⟩ := hc
    by_cases h1 : 1 ≤ g.2
    · rw [Nat.max_eq_right h1] at hc
      simp only [growthPotential, hsz, hc, hn]
      have hsc : g.1.size = g.2 := by omega
      exact ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩
    · have hc0 : g.2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h1)
      rw [Nat.max_eq_left (by omega)] at hc
      simp only [growthPotential, hsz, hc, hn]
      have hsc : g.1.size = g.2 := by omega
      exact ⟨by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

/-- [sequence.reqmts]/70: a run of `push_back` evaluations starting in a
state whose size fits its capacity costs, in total, `3` element operations
per evaluation plus the change of potential: the telescoping inequality behind
amortized constant time. -/
theorem doublingPushStep_telescope (E : Env T A) (x : ValueOperand T) :
    ∀ {g g'' : GrowthState T A} {l : List Nat}, RunTo (doublingPushStep E x) g l g'' →
      g.1.size ≤ g.2 →
      ((l.sum : Int) + growthPotential g'' ≤ 3 * (l.length : Int) + growthPotential g) := by
  intro g g'' l hl
  induction hl with
  | nil g => intro _; simp [growthPotential]
  | @cons g g' g'' n l hs _ ih =>
    intro hinv
    obtain ⟨hs', hp, _⟩ := doublingPushStep_cases E x hs hinv
    have ihl := ih hs'
    simp only [List.sum_cons, List.length_cons, growthPotential] at *
    omega

/-- [sequence.reqmts]/70: along a run, the potential never drops below
its initial value or `2`: once it has reached `2` it stays at least `2`. -/
theorem doublingPushStep_potentialBound (E : Env T A) (x : ValueOperand T) :
    ∀ {g g'' : GrowthState T A} {l : List Nat}, RunTo (doublingPushStep E x) g l g'' →
      g.1.size ≤ g.2 →
      growthPotential g ≤ growthPotential g'' ∨ 2 ≤ growthPotential g'' := by
  intro g g'' l hl
  induction hl with
  | nil g => intro _; exact Or.inl (by simp [growthPotential])
  | @cons g g' g'' n l hs _ ih =>
    intro hinv
    obtain ⟨hs', _, hchg⟩ := doublingPushStep_cases E x hs hinv
    rcases ih hs' with h | h
    · rcases hchg with h' | h' | ⟨h0, h0'⟩
      · rw [h'] at h
        exact Or.inl (by omega)
      · rw [h'] at h
        exact Or.inr h
      · rw [h0]
        rw [h0'] at h
        exact Or.inl h
    · exact Or.inr h

/-- [sequence.reqmts]/70: from a state of non-positive potential, every
run ends in a state of at least that potential. -/
theorem doublingPushStep_potentialMono (E : Env T A) (x : ValueOperand T) :
    ∀ {g g'' : GrowthState T A} {l : List Nat}, RunTo (doublingPushStep E x) g l g'' →
      g.1.size ≤ g.2 → growthPotential g ≤ 0 → growthPotential g ≤ growthPotential g'' := by
  intro g g'' l hl hinv h0
  rcases doublingPushStep_potentialBound E x hl hinv with h | h
  · exact h
  · omega

/-- [sequence.reqmts]/70: the capacity-doubling `push_back` takes amortized
constant time: a run of evaluations starting from an empty container (with
any capacity) costs at most `3` element operations per evaluation. -/
theorem doublingPushStep_amortized (E : Env T A) (x : ValueOperand T)
    (c₀ : Nat) (s₀ : CState T A) (h0 : s₀.elems = []) :
    AmortizedConstant (Run (doublingPushStep E x) (s₀, c₀)) := by
  refine ⟨3, fun l hl => ?_⟩
  have hΦ0 : growthPotential (s₀, c₀) ≤ 0 := by simp [growthPotential, CState.size, h0]
  have hinv : (s₀, c₀).1.size ≤ (s₀, c₀).2 := by simp [CState.size, h0]
  obtain ⟨g'', hrun⟩ := hl.exists_RunTo
  have htel := doublingPushStep_telescope E x hrun hinv
  have hmono := doublingPushStep_potentialMono E x hrun hinv hΦ0
  have key : (l.sum : Int) ≤ ((3 * l.length : Nat) : Int) := by
    have h1 : ((3 * l.length : Nat) : Int) = 3 * (l.length : Int) := by simp
    omega
  exact Int.ofNat_le.mp key

/-- [sequence.reqmts]/70 with /101–108: the capacity-doubling step is a
`push_back` as far as the container state is concerned: it appends one copy
of the operand. -/
theorem doublingPushStep_appends (E : Env T A) (x : ValueOperand T) {g g' : GrowthState T A}
    {n : Nat} (h : doublingPushStep E x g g' n) : Appends g.1 [x.construct E g.1.alloc] g'.1 := by
  refine ⟨?_, h.2.1⟩
  simp [CState.vals, h.1]

end CppStd.Containers.Part01
