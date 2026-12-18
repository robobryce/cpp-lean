import CppStd.Numerics.Part03.Field

/-!
# [rand.dist] Random number distribution class templates, and [rand.dist.general]

[rand.dist.general]/1 says that every distribution of [rand.dist] meets the
requirements of a random number distribution ([rand.req.dist]); /2 restricts the
operations that [rand.dist] describes on its own; /3 makes the production
algorithms implementation-defined; /4 fixes the value of every probability
function outside its domain.

[rand.req.dist] is outside this unit, so its table is restated here as a
structure of operations (`DistributionReq`) together with the predicate
`MeetsDistributionReq` expressing the table's pre/post-conditions. Each class
of the unit supplies a `ClassSpec` (result type, parameter type, associated
probability function, bounds, default parameters) and an implementation-defined
`Algorithm`; [rand.dist]/1 is then the statement that the resulting
`DistributionReq` meets the requirements.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

section General
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]

/-! ### [rand.dist.general]/2: which operations [rand.dist] describes -/

/-- Members of a distribution class synopsis of [rand.dist]. -/
inductive Member where
  /-- `using result_type = T;` -/
  | result_type
  /-- `using param_type = P;` -/
  | param_type
  /-- `D()` -/
  | defaultCtor
  /-- `explicit D(parms...)` -/
  | ctor
  /-- `explicit D(const param_type&)` -/
  | ctorParam
  /-- `void reset()` -/
  | reset
  /-- `bool operator==(const D&, const D&)` -/
  | eq
  /-- `bool operator!=(const D&, const D&)` -/
  | ne
  /-- copy constructor -/
  | copyCtor
  /-- copy assignment -/
  | copyAssign
  /-- `T operator()(URBG&)` -/
  | call
  /-- `T operator()(URBG&, const param_type&)` -/
  | callWith
  /-- a parameter accessor such as `a()` -/
  | accessor (name : String)
  /-- `param_type param() const` -/
  | param
  /-- `void param(const param_type&)` -/
  | setParam
  /-- `T min() const` -/
  | min
  /-- `T max() const` -/
  | max
  /-- `operator<<` -/
  | insert
  /-- `operator>>` -/
  | extract
  deriving Repr, DecidableEq, Inhabited

/-- The operations whose descriptions [rand.dist.general]/2 says are *not*
provided in [rand.dist] because [rand.req.dist] already describes them: copy
constructors, copy assignment, streaming operators, equality and inequality. -/
def describedElsewhere : List Member :=
  [.copyCtor, .copyAssign, .insert, .extract, .eq, .ne]

/-- The shape common to every synopsis of [rand.dist]: the members every class
shows, up to the parameter accessors and the number of parameters. -/
def commonSynopsis : List Member :=
  [.result_type, .param_type, .defaultCtor, .ctor, .ctorParam, .reset, .eq, .call, .callWith,
    .param, .setParam, .min, .max, .insert, .extract]

/-- [rand.dist.general]/2: descriptions in [rand.dist] are given only for
operations not described in [rand.req.dist], or for which there is additional
semantic information; in particular the copy constructor, copy assignment,
streaming operators and the equality operators get no description here. -/
def DescriptionsOnlyFor (synopsis described : List Member) : Prop :=
  (∀ m ∈ described, m ∈ synopsis) ∧
  (∀ m ∈ described, m ∉ describedElsewhere) ∧
  (∀ m ∈ commonSynopsis, m ∈ synopsis) ∧
  (∀ m ∈ synopsis, m ∈ described ∨ m ∈ commonSynopsis)

/-- An accessor's description consists of its preconditions/returns; the
descriptions given in [rand.dist] are exactly the constructors and the
parameter accessors. -/
def descriptionsOf (accessors : List String) : List Member :=
  .ctor :: accessors.map .accessor

/-- The synopses of [rand.dist] are the common synopsis plus the parameter
accessors; together with `descriptionsOf` this satisfies /2. -/
theorem descriptions_only_for_common (accessors : List String) :
    DescriptionsOnlyFor (commonSynopsis ++ accessors.map .accessor) (descriptionsOf accessors) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with h | h
    · subst h
      simp [commonSynopsis]
    · exact List.mem_append_right _ h
  · intro m hm
    rcases List.mem_cons.mp hm with h | h
    · subst h
      decide
    · rcases List.mem_map.mp h with ⟨n, _, rfl⟩
      simp [describedElsewhere]
  · intro m hm
    exact List.mem_append_left _ hm
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_cons_of_mem _ h)

/-! ### [rand.req.dist]: operations of a random number distribution -/

variable {T P H G : Type} [DecidableEq P] [DecidableEq H] [LE T]

-- A uniform random bit generator ([rand.req.urng], outside this unit) is an
-- abstract type `G` here; `d(g)` receives it by reference and may advance it.

/-- The operations of a random number distribution as in Table [rand.req.dist],
for result type `T`, parameter type `P`, additional internal state `H` and
engine type `G`. A distribution object is its parameter set together with its
additional internal state (`P × H`). -/
structure DistributionReq (R : Type) (T P H G : Type) [DecidableEq P] [DecidableEq H] where
  /-- `D::result_type`: `T` is an arithmetic type ([basic.fundamental]). -/
  resultType : CppType
  result_arithmetic : resultType.isArithmetic = true
  /-- The associated probability function `p(z | {p})` or `P(z_i | {p})`
  ([rand.req.dist]/1–2) of a parameter value. -/
  prob : P → T → R
  /-- The greatest lower bound `glb` on the values potentially returned by
  `d(g)`, as determined by the parameters ([rand.req.dist]/3). -/
  glb : P → T
  /-- The least upper bound `lub` on the values potentially returned. -/
  lub : P → T
  /-- The parameter set of a default-constructed distribution (`D()`). -/
  defaultParam : P
  /-- The implementation-defined production algorithm ([rand.dist.general]/3):
  one invocation of `d(g)` for parameters `p` and internal state `h` yields a
  variate, the updated internal state, and the advanced engine. -/
  step : P → H → G → T × H × G
  /-- The internal state of a newly constructed distribution with the given
  parameters (`D(p)`, `d.param(p)`) and after `reset()`. -/
  init : P → H

/-- A distribution object: parameters and additional internal state. -/
abbrev DistributionObj (P H : Type) := P × H

namespace DistributionReq

variable (D : DistributionReq R T P H G)

/-- The object constructed from a parameter set: `D(p)`. -/
def fromParam (D : DistributionReq R T P H G) (p : P) : DistributionObj P H := (p, D.init p)

/-- `D()`. -/
def default (D : DistributionReq R T P H G) : DistributionObj P H := D.fromParam D.defaultParam

/-- `x.param()`. -/
def param (D : DistributionReq R T P H G) (x : DistributionObj P H) : P := x.1

/-- `d.param(p)`. -/
def setParam (D : DistributionReq R T P H G) (x : DistributionObj P H) (p : P) :
    DistributionObj P H := D.fromParam p

/-- `d.reset()`: subsequent uses do not depend on values produced by any engine
prior to the reset; the additional internal state is that of a newly
constructed distribution. -/
def reset (D : DistributionReq R T P H G) (x : DistributionObj P H) : DistributionObj P H :=
  D.fromParam x.1

/-- `d(g)`. -/
def call (D : DistributionReq R T P H G) (x : DistributionObj P H) (g : G) :
    T × DistributionObj P H × G :=
  match D.step x.1 x.2 g with
  | (v, h, g') => (v, (x.1, h), g')

/-- `d(g, p)`: uses the parameters `p` and leaves `d` unchanged; the internal
state used is that of a newly constructed distribution with parameters `p`. -/
def callWith (D : DistributionReq R T P H G) (x : DistributionObj P H) (g : G) (p : P) : T × G :=
  match D.step p (D.init p) g with
  | (v, _, g') => (v, g')

/-- `x.min()`. -/
def min (D : DistributionReq R T P H G) (x : DistributionObj P H) : T := D.glb x.1

/-- `x.max()`. -/
def max (D : DistributionReq R T P H G) (x : DistributionObj P H) : T := D.lub x.1

/-- `x == y`: true when parameters and additional internal state agree. -/
def eq (D : DistributionReq R T P H G) (x y : DistributionObj P H) : Bool :=
  x.1 == y.1 && x.2 == y.2

/-- `x != y`. -/
def ne (D : DistributionReq R T P H G) (x y : DistributionObj P H) : Bool := !D.eq x y

/-- The infinite sequence `S` of the `operator==` row of [rand.req.dist],
truncated to its first `n` values: the values returned by repeated future
calls to `x(g)`. -/
def sequence (D : DistributionReq R T P H G) (x : DistributionObj P H) (g : G) : Nat → List T
  | 0 => []
  | n + 1 =>
    match D.call x g with
    | (v, x', g') => v :: D.sequence x' g' n

/-- The sequence returned by repeated invocations of `d(g, p)` with the same
`g` and `p`. -/
def sequenceWith (D : DistributionReq R T P H G) (p : P) (g : G) : Nat → List T
  | 0 => []
  | n + 1 =>
    match D.callWith D.default g p with
    | (v, g') => v :: D.sequenceWith p g' n

/-- A variate is *in the support* of a probability function when the function
is non-zero there: a value where `p(z | {p})` or `P(z_i | {p})` vanishes is
never returned ([rand.req.dist]/1, with [rand.dist.general]/4). -/
def InSupport (D : DistributionReq R T P H G) (p : P) (v : T) : Prop := D.prob p v ≠ 0

end DistributionReq

/-- [rand.req.dist]/1: the values returned by a distribution are "randomly
distributed according to" its associated probability function. The draft does
not define randomness; `Distributed p l` says that the finite sequence `l` of
variates has the distribution `p : T → R`. It is a parameter of the
requirements below, constrained only by the consequence that a distributed
sequence stays in the support. -/
structure Randomness (T : Type) (R : Type) [Zero R] where
  /-- A finite sequence of variates distributed according to `p`. -/
  Distributed : (T → R) → List T → Prop
  /-- A sequence distributed according to `p` contains only values in the
  support of `p`. -/
  distributed_support : ∀ {p l}, Distributed p l → ∀ v ∈ l, p v ≠ 0

/-- [rand.req.dist]/3: a `DistributionReq` *meets the requirements of a random
number distribution* when the expressions of Table [rand.req.dist] have the
indicated semantics. -/
structure MeetsDistributionReq (D : DistributionReq R T P H G) (rnd : Randomness T R) : Prop where
  /-- `D()`: creates a distribution whose behavior is indistinguishable from
  that of any other newly default-constructed distribution: every such object
  is `fromParam defaultParam`, so the sequences agree. -/
  default_indist : ∀ g n, DistributionReq.sequence D (DistributionReq.default D) g n = DistributionReq.sequence D (DistributionReq.fromParam D D.defaultParam) g n
  /-- `D(p)`: behavior indistinguishable from a distribution newly constructed
  directly from the values used to construct `p`; in particular
  `D(p).param() == p`. -/
  fromParam_param : ∀ (p : P), DistributionReq.param D (DistributionReq.fromParam D p) = p
  /-- `d.reset()`: subsequent uses of `d` do not depend on values produced by
  any engine prior to invoking `reset`. -/
  reset_independent : ∀ (x : DistributionObj P H) (g : G) (n : Nat), DistributionReq.sequence D (DistributionReq.reset D x) g n = DistributionReq.sequence D (DistributionReq.fromParam D x.1) g n
  /-- `x.param()`: returns a value `p` such that `D(p).param() == p`. -/
  param_roundtrip : ∀ (x : DistributionObj P H), DistributionReq.param D (DistributionReq.fromParam D (DistributionReq.param D x)) = DistributionReq.param D x
  /-- `d.param(p)`: ensures `d.param() == p`. -/
  setParam_ensures : ∀ (x : DistributionObj P H) (p : P), DistributionReq.param D (DistributionReq.setParam D x p) = p
  /-- `d(g)`: the sequence of numbers returned by successive invocations with
  the same object `g` is randomly distributed according to `p(z | {p})` with
  `p = d.param()`. -/
  call_random : ∀ (x : DistributionObj P H) (g : G) (n : Nat), rnd.Distributed (D.prob x.1) (DistributionReq.sequence D x g n)
  /-- `d(g, p)`: likewise for the same `g` and `p`. -/
  callWith_random : ∀ (x : DistributionObj P H) (g : G) (p : P) (n : Nat), rnd.Distributed (D.prob p) (DistributionReq.sequenceWith D p g n)
  /-- `d(g)` only returns values within `glb` and `lub` of the parameters. -/
  call_within : ∀ (x : DistributionObj P H) (g : G), D.glb x.1 ≤ (DistributionReq.call D x g).1 ∧ (DistributionReq.call D x g).1 ≤ D.lub x.1
  /-- `d(g, p)` only returns values within `glb` and `lub` of `p`. -/
  callWith_within : ∀ (x : DistributionObj P H) (g : G) (p : P), D.glb p ≤ (DistributionReq.callWith D x g p).1 ∧ (DistributionReq.callWith D x g p).1 ≤ D.lub p
  /-- `x == y` is reflexive. -/
  eq_refl : ∀ (x : DistributionObj P H), DistributionReq.eq D x x = true
  /-- `x == y` is symmetric. -/
  eq_symm : ∀ (x y : DistributionObj P H), DistributionReq.eq D x y = DistributionReq.eq D y x
  /-- `x == y` is transitive. -/
  eq_trans : ∀ (x y z : DistributionObj P H), DistributionReq.eq D x y = true → DistributionReq.eq D y z = true → DistributionReq.eq D x z = true
  /-- `x == y` returns `true` iff `x.param() == y.param()` and `S₁ = S₂`, where
  `S₁`, `S₂` are the infinite sequences of values that would be generated by
  repeated future calls to `x(g₁)` and `y(g₂)` whenever `g₁ == g₂`. -/
  eq_iff : ∀ (x y : DistributionObj P H), DistributionReq.eq D x y = true ↔
    x.1 = y.1 ∧ ∀ g₁ g₂, g₁ = g₂ → ∀ n, DistributionReq.sequence D x g₁ n = DistributionReq.sequence D y g₂ n
  /-- `x != y` is `!(x == y)`. -/
  ne_eq : ∀ (x y : DistributionObj P H), DistributionReq.ne D x y = !DistributionReq.eq D x y

/-! ### Generic facts about the operations -/

theorem DistributionReq.eq_refl (D : DistributionReq R T P H G) (x : DistributionObj P H) :
    D.eq x x = true := by simp [DistributionReq.eq]

theorem DistributionReq.eq_symm (D : DistributionReq R T P H G) (x y : DistributionObj P H) :
    D.eq x y = D.eq y x := by
  show ((x.1 == y.1) && (x.2 == y.2)) = ((y.1 == x.1) && (y.2 == x.2))
  have e1 : (x.1 == y.1) = (y.1 == x.1) := by
    show decide (x.1 = y.1) = decide (y.1 = x.1)
    exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩
  have e2 : (x.2 == y.2) = (y.2 == x.2) := by
    show decide (x.2 = y.2) = decide (y.2 = x.2)
    exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩
  rw [e1, e2]

theorem DistributionReq.eq_trans (D : DistributionReq R T P H G) (x y z : DistributionObj P H)
    (hxy : D.eq x y = true) (hyz : D.eq y z = true) : D.eq x z = true := by
  simp [DistributionReq.eq] at hxy hyz ⊢
  exact ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

theorem DistributionReq.eq_true_iff (D : DistributionReq R T P H G) (x y : DistributionObj P H) :
    D.eq x y = true ↔ x.1 = y.1 ∧ x.2 = y.2 := by simp [DistributionReq.eq]

/-- Equality of objects implies equality of the sequences generated from equal
  engines: the sequences depend only on the object and the engine. -/
theorem DistributionReq.sequence_eq_of_eq (D : DistributionReq R T P H G)
    (x y : DistributionObj P H) (h : D.eq x y = true) (g₁ g₂ : G) (hg : g₁ = g₂) (n : Nat) :
    D.sequence x g₁ n = D.sequence y g₂ n := by
  subst hg
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp [DistributionReq.eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The forward direction of the `operator==` row holds for every
implementation. -/
theorem DistributionReq.eq_iff_forward (D : DistributionReq R T P H G) (x y : DistributionObj P H)
    (h : D.eq x y = true) :
    x.1 = y.1 ∧ ∀ g₁ g₂, g₁ = g₂ → ∀ n, D.sequence x g₁ n = D.sequence y g₂ n :=
  ⟨(DistributionReq.eq_true_iff D x y).mp h |>.1, DistributionReq.sequence_eq_of_eq D x y h⟩

/-- A distribution with no additional internal state (`H = Unit`) satisfies
the full `operator==` row: equal parameters give equal sequences, so the
converse of `eq_iff_forward` holds. -/
theorem DistributionReq.eq_iff_of_unit (D : DistributionReq R T P Unit G)
    (x y : DistributionObj P Unit) : D.eq x y = true ↔
    x.1 = y.1 ∧ ∀ g₁ g₂, g₁ = g₂ → ∀ n, D.sequence x g₁ n = D.sequence y g₂ n := by
  constructor
  · exact DistributionReq.eq_iff_forward D x y
  · intro h
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    simp [DistributionReq.eq]
    exact h.1

/-- The parameter round trips of the table rows `x.param()`, `d.param(p)` and
`D(p)` hold for every implementation. -/
theorem DistributionReq.fromParam_param (D : DistributionReq R T P H G) (p : P) :
    D.param (D.fromParam p) = p := rfl

theorem DistributionReq.param_roundtrip (D : DistributionReq R T P H G) (x : DistributionObj P H) :
    D.param (D.fromParam (D.param x)) = D.param x := rfl

theorem DistributionReq.setParam_ensures (D : DistributionReq R T P H G) (x : DistributionObj P H)
    (p : P) : D.param (D.setParam x p) = p := rfl

theorem DistributionReq.reset_independent (D : DistributionReq R T P H G) (x : DistributionObj P H)
    (g : G) (n : Nat) : D.sequence (D.reset x) g n = D.sequence (D.fromParam x.1) g n := rfl

theorem DistributionReq.default_indist (D : DistributionReq R T P H G) (g : G) (n : Nat) :
    D.sequence D.default g n = D.sequence (D.fromParam D.defaultParam) g n := rfl

theorem DistributionReq.ne_eq (D : DistributionReq R T P H G) (x y : DistributionObj P H) :
    D.ne x y = !D.eq x y := rfl

/-- The sequence produced by successive calls is built from the first variate
and the sequence produced by the updated object and engine. -/
theorem DistributionReq.sequence_succ (D : DistributionReq R T P H G) (x : DistributionObj P H)
    (g : G) (n : Nat) :
    D.sequence x g (n + 1) = (D.call x g).1 :: D.sequence (D.call x g).2.1 (D.call x g).2.2 n := by
  simp only [DistributionReq.sequence]

/-- Every value in a sequence produced by `d(g)` is within the bounds, provided
each single call is. -/
theorem DistributionReq.sequence_within (D : DistributionReq R T P H G) (x : DistributionObj P H)
    (g : G) (h : ∀ x g, D.glb x.1 ≤ (D.call x g).1 ∧ (D.call x g).1 ≤ D.lub x.1) (n : Nat) :
    ∀ v ∈ D.sequence x g n, D.glb x.1 ≤ v ∧ v ≤ D.lub x.1 := by
  induction n generalizing x g with
  | zero => simp [DistributionReq.sequence]
  | succ n ih =>
    rw [DistributionReq.sequence_succ]
    intro v hv
    rcases List.mem_cons.mp hv with h1 | h2
    · subst h1
      exact h x g
    · exact ih (D.call x g).2.1 (D.call x g).2.2 v h2

/-- [rand.dist.general]/4: the value of a probability function or density is
`0` everywhere outside its stated domain. -/
noncomputable def outside (dom : R → Prop) (f : R → R) : R → R :=
  fun x => @ite R (dom x) (Classical.propDecidable (dom x)) (f x) 0

theorem outside_eq_zero {dom : R → Prop} {f : R → R} {x : R} (h : ¬ dom x) :
    outside dom f x = 0 := by simp [outside, h, Classical.propDecidable]

theorem outside_eq_self {dom : R → Prop} {f : R → R} {x : R} (h : dom x) :
    outside dom f x = f x := by simp [outside, h, Classical.propDecidable]

/-- [rand.dist.general]/4 for a discrete probability function over a countable
domain `T`: `0` outside the domain. -/
def outsideT {T : Type} (dom : T → Prop) [DecidablePred dom] (f : T → R) : T → R :=
  fun x => if dom x then f x else 0

theorem outsideT_eq_zero {T : Type} {dom : T → Prop} [DecidablePred dom] {f : T → R} {x : T}
    (h : ¬ dom x) : outsideT dom f x = 0 := by simp [outsideT, h]

theorem outsideT_eq_self {T : Type} {dom : T → Prop} [DecidablePred dom] {f : T → R} {x : T}
    (h : dom x) : outsideT dom f x = f x := by simp [outsideT, h]

/-! ### Sufficient conditions for meeting [rand.req.dist] -/

/-- A distribution with no additional internal state (`H = Unit`) whose
production algorithm only ever returns values within the bounds of the
parameters used, and whose generated sequences are randomly distributed
according to the probability function, meets the requirements of a random
number distribution. This is the form of [rand.dist]/1 used by each class of
this unit. -/
theorem meetsDistributionReq_of_unit (D : DistributionReq R T P Unit G) (rnd : Randomness T R)
    (step_within : ∀ p g, D.glb p ≤ (D.step p () g).1 ∧ (D.step p () g).1 ≤ D.lub p)
    (seq_random : ∀ (x : DistributionObj P Unit) (g : G) (n : Nat),
      rnd.Distributed (D.prob x.1) (D.sequence x g n))
    (seqWith_random : ∀ (p : P) (g : G) (n : Nat),
      rnd.Distributed (D.prob p) (D.sequenceWith p g n)) :
    MeetsDistributionReq D rnd where
  default_indist := DistributionReq.default_indist D
  fromParam_param := DistributionReq.fromParam_param D
  reset_independent := DistributionReq.reset_independent D
  param_roundtrip := DistributionReq.param_roundtrip D
  setParam_ensures := DistributionReq.setParam_ensures D
  call_random := seq_random
  callWith_random _ g p n := seqWith_random p g n
  call_within x g := step_within x.1 g
  callWith_within _ g p := step_within p g
  eq_refl := DistributionReq.eq_refl D
  eq_symm := DistributionReq.eq_symm D
  eq_trans := DistributionReq.eq_trans D
  eq_iff := DistributionReq.eq_iff_of_unit D
  ne_eq := DistributionReq.ne_eq D

/-- The values of a sequence produced from equal engines by equal objects are
equal: `x == y` implies the sequences agree, which is the forward direction of
the `operator==` row of [rand.req.dist]. -/
theorem sequence_congr (D : DistributionReq R T P H G) {x y : DistributionObj P H}
    (h : D.eq x y = true) {g₁ g₂ : G} (hg : g₁ = g₂) (n : Nat) :
    D.sequence x g₁ n = D.sequence y g₂ n :=
  DistributionReq.sequence_eq_of_eq D x y h g₁ g₂ hg n

end General

end CppStd.Numerics.Part03
