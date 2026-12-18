import CppStd.Numerics.Part03.General

/-!
# Class templates of [rand.dist]: the shape shared by every distribution

[rand.dist]/1: each type instantiated from a class template of [rand.dist]
meets the requirements of a random number distribution ([rand.req.dist]). The
class templates of this unit are all of one shape: an arithmetic `result_type`
([rand.req.dist]/3), a `param_type` holding the parameters of the probability
function, no additional internal state beyond the parameters, and an
implementation-defined production algorithm ([rand.dist.general]/3). This file
provides the common structure (`MeetsClassReq`) and the way a class of that
shape is shown to meet [rand.dist]/1.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

section Classes

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]
variable {T P H G : Type} [DecidableEq P] [DecidableEq H] [LE T]

/-- [rand.req.dist] restricted to the valid parameter sets of a class: the
table's semantics constrain `d(g)`, `d(g, p)`, the bounds and the random
distribution only for parameter sets that satisfy the constructor
preconditions; the parameter round trips and the equality laws are
unconditional. -/
structure MeetsDistributionReqOn (D : DistributionReq R T P H G) (rnd : Randomness T R)
    (valid : P → Prop) : Prop where
  /-- The default parameters are valid. -/
  default_valid : valid D.defaultParam
  /-- `D()`: behavior indistinguishable from any other newly default-constructed
  distribution. -/
  default_indist : ∀ g n, D.sequence D.default g n = D.sequence (D.fromParam D.defaultParam) g n
  /-- `D(p)`: `D(p).param() == p`. -/
  fromParam_param : ∀ p, D.param (D.fromParam p) = p
  /-- `d.reset()`: subsequent uses do not depend on values produced by any
  engine prior to the reset. -/
  reset_independent : ∀ (x : DistributionObj P H) (g : G) (n : Nat),
    D.sequence (D.reset x) g n = D.sequence (D.fromParam x.1) g n
  /-- `x.param()` round trips. -/
  param_roundtrip : ∀ (x : DistributionObj P H), D.param (D.fromParam (D.param x)) = D.param x
  /-- `d.param(p)`: ensures `d.param() == p`. -/
  setParam_ensures : ∀ (x : DistributionObj P H) (p : P), D.param (D.setParam x p) = p
  /-- `d(g)`: the sequence of numbers returned by successive invocations with
  the same object `g` is randomly distributed according to `p(z | {p})` with
  `p = d.param()`. -/
  call_random : ∀ (x : DistributionObj P H) (g : G) (n : Nat), valid x.1 →
    rnd.Distributed (D.prob x.1) (D.sequence x g n)
  /-- `d(g, p)`: likewise for the same `g` and `p`. -/
  callWith_random : ∀ (x : DistributionObj P H) (g : G) (p : P) (n : Nat), valid p →
    rnd.Distributed (D.prob p) (D.sequenceWith p g n)
  /-- `d(g)` only returns values within `glb` and `lub` of the parameters. -/
  call_within : ∀ (x : DistributionObj P H) (g : G), valid x.1 →
    D.glb x.1 ≤ (D.call x g).1 ∧ (D.call x g).1 ≤ D.lub x.1
  /-- `d(g, p)` only returns values within `glb` and `lub` of `p`. -/
  callWith_within : ∀ (x : DistributionObj P H) (g : G) (p : P), valid p →
    D.glb p ≤ (D.callWith x g p).1 ∧ (D.callWith x g p).1 ≤ D.lub p
  /-- `x == y` is reflexive. -/
  eq_refl : ∀ (x : DistributionObj P H), D.eq x x = true
  /-- `x == y` is symmetric. -/
  eq_symm : ∀ (x y : DistributionObj P H), D.eq x y = D.eq y x
  /-- `x == y` is transitive. -/
  eq_trans : ∀ (x y z : DistributionObj P H), D.eq x y = true → D.eq y z = true → D.eq x z = true
  /-- `x == y` returns `true` iff `x.param() == y.param()` and the future
  sequences agree for equal engines. -/
  eq_iff : ∀ (x y : DistributionObj P H), D.eq x y = true ↔
    x.1 = y.1 ∧ ∀ g₁ g₂, g₁ = g₂ → ∀ n, D.sequence x g₁ n = D.sequence y g₂ n
  /-- `x != y` is `!(x == y)`. -/
  ne_eq : ∀ (x y : DistributionObj P H), D.ne x y = !D.eq x y

/-- A class of the common shape with valid parameter sets `valid`: the
algorithms obligations restricted to valid parameter sets give
[rand.dist]/1. -/
def meetsDistributionReqOn_of_unit (D : DistributionReq R T P Unit G) (rnd : Randomness T R)
    (valid : P → Prop) (default_valid : valid D.defaultParam)
    (step_within : ∀ p g, valid p → D.glb p ≤ (D.step p () g).1 ∧ (D.step p () g).1 ≤ D.lub p)
    (seq_random : ∀ (p : P) (g : G) (n : Nat), valid p →
      rnd.Distributed (D.prob p) (D.sequence (p, ()) g n))
    (seqWith_random : ∀ (p : P) (g : G) (n : Nat), valid p →
      rnd.Distributed (D.prob p) (D.sequenceWith p g n)) :
    MeetsDistributionReqOn D rnd valid where
  default_valid := default_valid
  default_indist := DistributionReq.default_indist D
  fromParam_param := DistributionReq.fromParam_param D
  reset_independent := DistributionReq.reset_independent D
  param_roundtrip := DistributionReq.param_roundtrip D
  setParam_ensures := DistributionReq.setParam_ensures D
  call_random x g n hv := seq_random x.1 g n hv
  callWith_random _ g p n hv := seqWith_random p g n hv
  call_within x g hv := step_within x.1 g hv
  callWith_within _ g p hv := step_within p g hv
  eq_refl := DistributionReq.eq_refl D
  eq_symm := DistributionReq.eq_symm D
  eq_trans := DistributionReq.eq_trans D
  eq_iff := DistributionReq.eq_iff_of_unit D
  ne_eq := DistributionReq.ne_eq D

/-- The requirements on an instantiation of a class template of [rand.dist]
([rand.dist]/1 with [rand.dist.general], paragraphs 1 and 2): its `result_type` is an
arithmetic type, its operations form a random number distribution whose
synopsis consists of the common synopsis plus the parameter accessors and whose
descriptions are only the constructors and the accessors, and the distribution
meets the requirements of [rand.req.dist]. -/
structure MeetsClassReq (rnd : Randomness T R) where
  /-- `result_type`. -/
  resultType : CppType
  /-- [rand.req.dist]/3: the `result_type` is an arithmetic type. -/
  result_arithmetic : resultType.isArithmetic = true
  /-- The parameter sets satisfying the constructor preconditions of the class;
  [rand.req.dist] constrains the operations only for such parameter sets (a
  violated precondition is undefined behavior). -/
  valid : P → Prop
  /-- The operations of the class, as a random number distribution. -/
  D : DistributionReq R T P H G
  /-- [rand.dist]/1: the class meets the requirements of a random number
  distribution (for valid parameter sets). -/
  meets : MeetsDistributionReqOn D rnd valid
  /-- The parameter accessors of the synopsis (such as `a`, `b`). -/
  accessors : List String
  /-- The synopsis is the common synopsis of [rand.dist] plus the accessors. -/
  synopsis : List Member := commonSynopsis ++ accessors.map .accessor
  /-- [rand.dist.general]/2: descriptions are given only for the constructors
  and the accessors. -/
  descriptions_only_for :
    DescriptionsOnlyFor (commonSynopsis ++ accessors.map .accessor) (descriptionsOf accessors) :=
  descriptions_only_for_common accessors

/-- The default value of `descriptions_only_for` holds, so a class without
accessors beyond those listed needs no further proof for /2. -/
theorem MeetsClassReq.descriptions_default (accessors : List String) :
    DescriptionsOnlyFor (commonSynopsis ++ accessors.map .accessor) (descriptionsOf accessors) :=
  descriptions_only_for_common accessors

/-- The distribution operations of a class of the common shape: parameters `P`,
no additional internal state (`Unit`), production algorithm `step`. -/
def distOf (resultType : CppType) (result_arithmetic : resultType.isArithmetic = true)
    (prob : P → T → R) (glb lub : P → T) (defaultParam : P)
    (step : P → G → T × G) : DistributionReq R T P Unit G where
  resultType := resultType
  result_arithmetic := result_arithmetic
  prob := prob
  glb := glb
  lub := lub
  defaultParam := defaultParam
  step p _ g := let (v, g') := step p g; (v, (), g')
  init _ := ()

/-- A class of the common shape meets [rand.dist]/1 when the algorithm stays
within the bounds of its valid parameters and the sequences it produces are
randomly distributed. -/
def meetsClassReq_of_unit (resultType : CppType) (result_arithmetic : resultType.isArithmetic = true)
    (prob : P → T → R) (glb lub : P → T) (defaultParam : P) (step : P → G → T × G)
    (rnd : Randomness T R) (valid : P → Prop) (default_valid : valid defaultParam)
    (step_within : ∀ p g, valid p → glb p ≤ (step p g).1 ∧ (step p g).1 ≤ lub p)
    (seq_random : ∀ (p : P) (g : G) (n : Nat), valid p →
      rnd.Distributed (prob p)
        (DistributionReq.sequence (distOf resultType result_arithmetic prob glb lub defaultParam step) (p, ()) g n))
    (seqWith_random : ∀ (p : P) (g : G) (n : Nat), valid p →
      rnd.Distributed (prob p)
        (DistributionReq.sequenceWith (distOf resultType result_arithmetic prob glb lub defaultParam step) p g n))
    (accessors : List String) : MeetsClassReq (T := T) (P := P) (H := Unit) (G := G) rnd where
  resultType := resultType
  result_arithmetic := result_arithmetic
  valid := valid
  D := distOf resultType result_arithmetic prob glb lub defaultParam step
  meets :=
    meetsDistributionReqOn_of_unit _ rnd valid default_valid
      (fun p g hv => step_within p g hv) (fun p g n hv => seq_random p g n hv)
      (fun p g n hv => seqWith_random p g n hv)
  accessors := accessors

/-- `min()` and `max()` return the bounds of the parameters. -/
theorem distOf_min_max (resultType : CppType) (result_arithmetic : resultType.isArithmetic = true)
    (prob : P → T → R) (glb lub : P → T) (defaultParam : P) (step : P → G → T × G)
    (p : P) :
    DistributionReq.min (distOf resultType result_arithmetic prob glb lub defaultParam step) (p, ()) = glb p
      ∧ DistributionReq.max (distOf resultType result_arithmetic prob glb lub defaultParam step) (p, ()) = lub p :=
  ⟨rfl, rfl⟩

/-- The accessors `a()`, `b()`, ... return the components of the parameter set
the object was constructed from. -/
theorem distOf_param_eq (resultType : CppType) (result_arithmetic : resultType.isArithmetic = true)
    (prob : P → T → R) (glb lub : P → T) (defaultParam : P) (step : P → G → T × G)
    (p : P) :
    DistributionReq.param (distOf resultType result_arithmetic prob glb lub defaultParam step)
      (DistributionReq.fromParam (distOf resultType result_arithmetic prob glb lub defaultParam step) p) = p :=
  rfl

/-- The sequence generated by `distOf` from a parameter set: the iterates of
the algorithm. -/
theorem distOf_sequence_succ (resultType : CppType) (result_arithmetic : resultType.isArithmetic = true)
    (prob : P → T → R) (glb lub : P → T)
    (defaultParam : P) (step : P → G → T × G) (p : P) (g : G) (n : Nat) :
    DistributionReq.sequence (distOf resultType result_arithmetic prob glb lub defaultParam step) (p, ()) g (n + 1)
      = (step p g).1 :: DistributionReq.sequence (distOf resultType result_arithmetic prob glb lub defaultParam step)
          (p, ()) (step p g).2 n := by
  simp only [DistributionReq.sequence, DistributionReq.call, distOf]

/-- The internal state is `Unit`, so an object is determined by its parameter
set. -/
theorem distOf_call (resultType : CppType) (result_arithmetic : resultType.isArithmetic = true)
    (prob : P → T → R) (glb lub : P → T)
    (defaultParam : P) (step : P → G → T × G) (p : P) (g : G) :
    DistributionReq.call (distOf resultType result_arithmetic prob glb lub defaultParam step) (p, ()) g
      = ((step p g).1, (p, ()), (step p g).2) := by
  simp only [DistributionReq.call, distOf]

/-- [rand.req.dist]: a variate `d(g)` is in the support of the parameters when
the algorithm never produces a value of probability `0`. -/
theorem inSupport_of_step (resultType : CppType) (result_arithmetic : resultType.isArithmetic = true)
    (prob : P → T → R) (glb lub : P → T)
    (defaultParam : P) (step : P → G → T × G)
    (h : ∀ p g, prob p (step p g).1 ≠ 0) (p : P) (g : G) :
    DistributionReq.InSupport (distOf resultType result_arithmetic prob glb lub defaultParam step) p
      (DistributionReq.call (distOf resultType result_arithmetic prob glb lub defaultParam step) (p, ()) g).1 := by
  rw [distOf_call]
  exact h p g

end Classes


/-! ### Real-valued distributions of the common shape -/

/-- The data of a real-valued distribution class of [rand.dist] whose support
is an interval: the density, the bounds `min()`/`max()`, the default parameter
set with its validity, and the implementation-defined algorithm. -/
structure RealDistSpec (R : Type) (P : Type) (G : Type) where
  /-- The probability density function. -/
  prob : P → R → R
  /-- `min()`. -/
  glb : P → R
  /-- `max()`. -/
  lub : P → R
  /-- The default parameter set. -/
  defaultParam : P
  /-- The valid parameter sets (constructor preconditions). -/
  valid : P → Prop
  /-- The default parameter set is valid. -/
  default_valid : valid defaultParam
  /-- The implementation-defined production algorithm ([rand.dist.general]/3). -/
  step : P → G → R × G

/-- The operations of a real-valued distribution: `result_type` is the
floating type. -/
noncomputable def realDist (S : RealDistSpec R P G) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [DecidableEq P] : DistributionReq R R P Unit G :=
  distOf (.fundamental .double) rfl S.prob S.glb S.lub S.defaultParam S.step

/-- `min()` and `max()` return the bounds; the accessors return the parameter
set the object was constructed from. -/
theorem realDist_min_max (S : RealDistSpec R P G) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [DecidableEq P] (p : P) :
    DistributionReq.param (realDist (R := R) S) (DistributionReq.fromParam (realDist (R := R) S) p) = p
      ∧ DistributionReq.min (realDist (R := R) S) (p, ()) = S.glb p
      ∧ DistributionReq.max (realDist (R := R) S) (p, ()) = S.lub p := by
  simp only [realDist, distOf, DistributionReq.param, DistributionReq.fromParam, DistributionReq.min,
    DistributionReq.max]
  exact ⟨trivial, trivial, trivial⟩

/-- [rand.dist]/1 for a real-valued distribution of the common shape: if the
algorithm stays within the bounds of its valid parameters and produces
sequences randomly distributed according to the density, the class meets the
requirements of a random number distribution. -/
noncomputable def realClassReq (S : RealDistSpec R P G) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [DecidableEq P]
    (step_within : ∀ p g, S.valid p → S.glb p ≤ (S.step p g).1 ∧ (S.step p g).1 ≤ S.lub p)
    (rnd : Randomness R R)
    (seq_random : ∀ (p : P) (g : G) (n : Nat), S.valid p →
      rnd.Distributed (S.prob p) (DistributionReq.sequence (realDist (R := R) S) (p, ()) g n))
    (seqWith_random : ∀ (p : P) (g : G) (n : Nat), S.valid p →
      rnd.Distributed (S.prob p) (DistributionReq.sequenceWith (realDist (R := R) S) p g n))
    (accessors : List String) : MeetsClassReq (T := R) (P := P) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit _ rfl S.prob S.glb S.lub S.defaultParam S.step rnd S.valid S.default_valid
    step_within seq_random seqWith_random accessors

/-- Every variate produced from valid parameters lies within `min()` and
`max()` (the `d(g)` row of [rand.req.dist]). -/
theorem realDist_call_within (S : RealDistSpec R P G) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [DecidableEq P]
    (step_within : ∀ p g, S.valid p → S.glb p ≤ (S.step p g).1 ∧ (S.step p g).1 ≤ S.lub p)
    (p : P) (g : G) (h : S.valid p) :
    S.glb p ≤ (DistributionReq.call (realDist (R := R) S) (p, ()) g).1
      ∧ (DistributionReq.call (realDist (R := R) S) (p, ()) g).1 ≤ S.lub p := by
  simp only [realDist, distOf, DistributionReq.call]
  exact step_within p g h

/-- The value produced by `d(g)` is in the support of the density when the
density is positive on the produced values ([rand.req.dist]/1). -/
theorem realDist_inSupport_of_pos (S : RealDistSpec R P G) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [DecidableEq P]
    (h : ∀ p g, S.valid p → 0 < S.prob p (S.step p g).1) (p : P) (g : G) (hv : S.valid p) :
    DistributionReq.InSupport (realDist (R := R) S) p
      (DistributionReq.call (realDist (R := R) S) (p, ()) g).1 := by
  simp only [realDist, distOf, DistributionReq.call, DistributionReq.InSupport]
  exact Preorder.ne_of_gt (h p g hv)

/-! ### Casts between the integer parameter types and `R` -/

section Casts

-- `R` is explicit in this section so that each lemma fixes the target type
-- of the casts.
variable (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]

/-- A non-negative integer casts to `R` as the cast of its `Nat` value. -/
theorem intR_toNat {k : Int} (h : 0 ≤ k) : intR (R := R) k = natR (R := R) k.toNat := by
  cases k with
  | ofNat n =>
    show intR (R := R) (OfNat.ofNat n) = natR (R := R) n
    rw [intR, natR, Ring.intCast_ofNat, Semiring.ofNat_eq_natCast]
  | negSucc n => simp at h

theorem natR_eq_intR (n : Nat) : natR (R := R) n = intR (R := R) (OfNat.ofNat n) := by
  rw [intR, natR, Ring.intCast_ofNat, Semiring.ofNat_eq_natCast]

/-- Cast of a sum of natural numbers. -/
theorem natR_add (a b : Nat) : natR (R := R) (a + b) = natR (R := R) a + natR (R := R) b := Semiring.natCast_add a b

/-- Cast of a product of natural numbers. -/
theorem natR_mul (a b : Nat) : natR (R := R) (a * b) = natR (R := R) a * natR (R := R) b := Semiring.natCast_mul a b

/-- `↑(a - b) = ↑a - ↑b` for integers, as `R`-valued casts. -/
theorem intR_sub (a b : Int) : intR (R := R) (a - b) = intR (R := R) a - intR (R := R) b := Ring.intCast_sub a b

/-- `↑(a + b) = ↑a + ↑b` for integers, as `R`-valued casts. -/
theorem intR_add (a b : Int) : intR (R := R) (a + b) = intR (R := R) a + intR (R := R) b := Ring.intCast_add a b

/-- One over a positive element is positive. -/
theorem one_div_pos' {a : R} (h : 0 < a) : 0 < 1 / a := one_div_pos h

/-- `1 / a ≠ 0` for positive `a`. -/
theorem one_div_ne_zero {a : R} (h : 0 < a) : (1 / a : R) ≠ 0 :=
  Preorder.ne_of_gt (one_div_pos h)

/-- `(1 / a) * a = 1` for `a ≠ 0`. -/
theorem one_div_mul_cancel {a : R} (h : a ≠ 0) : (1 : R) / a * a = 1 := by
  rw [Field.div_eq_mul_inv, Semiring.one_mul, Field.inv_mul_cancel h]

/-- A non-negative element that is not zero is positive. -/
theorem pos_of_ne_zero {a : R} (h0 : 0 ≤ a) (h : a ≠ 0) : 0 < a := by
  rcases LinearOrder.trichotomy a 0 with h1 | h1 | h1
  · exact (Preorder.lt_irrefl 0 (Preorder.lt_of_le_of_lt h0 h1)).elim
  · exact (h h1).elim
  · exact h1

/-- A positive element is not zero. -/
theorem ne_zero_of_pos {a : R} (h : 0 < a) : a ≠ 0 := Preorder.ne_of_gt h

/-- `x / a ≠ 0` when `x ≠ 0` and `a ≠ 0`. -/
theorem div_ne_zero {x a : R} (hx : x ≠ 0) (ha : a ≠ 0) : x / a ≠ 0 := by
  intro h
  rw [Field.div_eq_mul_inv] at h
  have hia : a⁻¹ * a = 1 := Field.inv_mul_cancel ha
  have hxa : x * a⁻¹ * a = x := by
    rw [Semiring.mul_assoc, hia, Semiring.mul_one]
  have h0 : x = 0 := by rw [← hxa, h, Semiring.zero_mul]
  exact hx h0

end Casts

end CppStd.Numerics.Part03
