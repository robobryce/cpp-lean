import CppStd.Numerics.Part01.RandEngine

/-!
# [rand.req.dist]
-/

namespace CppStd.Numerics.Part01

/-- [rand.req.dist]/1: the two kinds of probability function a distribution
is associated with: a *probability density function* `p(z)` or a *discrete
probability function* `P(zᵢ)`. -/
inductive ProbabilityFunctionKind where
  | density | discrete
  deriving Repr, DecidableEq

/-- [rand.req.dist]/1–2: "A distribution's specification identifies its
associated probability function", "typically expressed using certain
externally-supplied quantities known as the *parameters of the distribution*":
`p(z | {p})` or `P(zᵢ | {p})`, as a function of the parameters `p` taken as a
whole and the point `z`, with values in a type `R` standing for the real
numbers ([rand.general]/4). -/
structure ProbabilityFunction (P T R : Type) where
  kind : ProbabilityFunctionKind
  value : P → T → R

/-- The uniform random bit generator argument `g` of `d(g)`, as the infinite
sequence of values that its future invocations return. Two generators with
`g1 == g2` are the same sequence ([rand.req.eng], row `x == y`). -/
abbrev Bits := Nat → Nat

/-- The generator after `k` invocations. -/
def Bits.drop (g : Bits) (k : Nat) : Bits := fun i => g (i + k)

/-- [rand.req.eng]: the `Bits` of an engine in a given state. -/
def Engine.bits {E : Type} (N : Engine E) (e : E) : Bits := N.stream e

/-- [rand.req.dist]/1–3: a *random number distribution* `d` of type `D`: "a
function object returning values that are distributed according to an
associated mathematical probability density function `p(z)` or according to an
associated discrete probability function `P(zᵢ)`". `D` is the abstract state,
`P` is `D::param_type`, `T` is `D::result_type`, `Text` the textual
representation written by `os << x`. The operation fields are the expressions
of Table [tab:rand.req.dist]; the remaining fields their semantics. -/
structure Distribution (D P T Text : Type) where
  /-- `D()`: "indistinguishable from that of any other newly
  default-constructed distribution of type `D`" — a constant. -/
  default : D
  /-- `D(p)`. -/
  ofParam : P → D
  /-- `d.reset()`: the new state. -/
  reset : D → D
  /-- `x.param()`. -/
  param : D → P
  /-- `d.param(p)`: the new state. -/
  setParam : D → P → D
  /-- `d(g,p)`: the value returned, the new state of `d`, and the number of
  invocations of `g`. -/
  sampleWith : D → P → Bits → T × D × Nat
  /-- `x.min()`: returns `glb`. -/
  min : D → T
  /-- `x.max()`: returns `lub`. -/
  max : D → T
  /-- The order of `T`, to state that `glb`/`lub` are bounds. -/
  le : T → T → Bool
  /-- `x == y`. -/
  eq : D → D → Bool
  /-- /12: `os << x`: "a textual representation for the parameters and the
  additional internal data of `x`". -/
  write : D → Text
  /-- /17: `is >> d`: the restored state; `none` on bad input. -/
  read : Text → Option D
  /-- Row `x.param()`: "Returns a value `p` such that `D(p).param() == p`." -/
  param_ofParam : ∀ p, param (ofParam p) = p
  /-- Row `d.param(p)`: *Postconditions*: `d.param() == p`. -/
  param_setParam : ∀ d p, param (setParam d p) = p
  /-- Invoking `d` does not change its parameters (they are changed only by
  `d.param(p)`; /3: `glb` and `lub` are "determined by the current values of
  `d`'s parameters"). -/
  param_sampleWith : ∀ d p g, param (sampleWith d p g).2.1 = param d
  /-- `d.reset()` does not change the parameters. -/
  param_reset : ∀ d, param (reset d) = param d
  /-- /3: `glb` is a lower bound "on the values potentially returned by `d`'s
  `operator()`, as determined by the current values of `d`'s parameters". -/
  min_le : ∀ d g, le (min d) (sampleWith d (param d) g).1 = true
  /-- /3: `lub` is an upper bound on those values. -/
  le_max : ∀ d g, le (sampleWith d (param d) g).1 (max d) = true
  /-- /3: `glb` and `lub` are determined by the parameters. -/
  bounds_of_param : ∀ x y, param x = param y → min x = min y ∧ max x = max y

namespace Distribution

variable {D P T Text : Type} (Δ : Distribution D P T Text)

/-- Row `d(g)`: "With `p = d.param()`" the same as `d(g,p)`. -/
def sample (d : D) (g : Bits) : T × D × Nat := Δ.sampleWith d (Δ.param d) g

/-- Rows `d(g)`, `x == y`: the first `n` values of "the sequence of numbers
returned by successive invocations with the same object `g`". -/
def run (d : D) (g : Bits) : Nat → List T
  | 0 => []
  | n + 1 => (Δ.sample d g).1 :: run (Δ.sample d g).2.1 (g.drop (Δ.sample d g).2.2) n

/-- Row `d(g,p)`: the sequence "returned by successive invocations with the
same objects `g` and `p`". -/
def runWith (p : P) (d : D) (g : Bits) : Nat → List T
  | 0 => []
  | n + 1 => (Δ.sampleWith d p g).1 ::
      runWith p (Δ.sampleWith d p g).2.1 (g.drop (Δ.sampleWith d p g).2.2) n

/-- The number of invocations of `g` made by `n` successive invocations
`d(g)`. -/
def invocations (d : D) (g : Bits) : Nat → Nat
  | 0 => 0
  | n + 1 => (Δ.sample d g).2.2 +
      invocations (Δ.sample d g).2.1 (g.drop (Δ.sample d g).2.2) n

/-- Rows `d(g)`, `d(g,p)`, Complexity: "amortized constant number of
invocations of `g`". -/
def AmortizedConstantInvocations : Prop :=
  ∃ c, ∀ d g n, Δ.invocations d g n ≤ c * n + c

/-- Two distribution objects whose behavior is *indistinguishable* (rows
`D()`, `D(p)`): same parameters and, for equal generators, the same sequence
of values. -/
def Indistinguishable (x y : D) : Prop :=
  Δ.param x = Δ.param y ∧ ∀ g n, Δ.run x g n = Δ.run y g n

/-- [rand.req.dist]/3–6: the semantic requirements that relate several
operations. -/
structure Lawful : Prop where
  /-- Row `d.reset()`: "Subsequent uses of `d` do not depend on values
  produced by any engine prior to invoking `reset`": after `reset`, the values
  depend only on the parameters and the generator. -/
  reset_independent : ∀ x y, Δ.param x = Δ.param y →
    ∀ g n, Δ.run (Δ.reset x) g n = Δ.run (Δ.reset y) g n
  /-- Row `x == y`: "Returns `true` if `x.param() == y.param()` and
  `S₁ = S₂`, where `S₁` and `S₂` are the infinite sequences of values that
  would be generated, respectively, by repeated future calls to `x(g1)` and
  `y(g2)` whenever `g1 == g2`. Otherwise returns `false`." -/
  eq_iff : ∀ x y, Δ.eq x y = true ↔ Δ.Indistinguishable x y
  /-- /6: "If a textual representation is written using `os << x` and that
  representation is restored into the same or a different object `y` of the
  same type using `is >> y`, repeated invocations of `y(g)` shall produce the
  same sequence of numbers as would repeated invocations of `x(g)`"; and /17:
  the parameters are restored. -/
  read_write : ∀ x, ∃ y, Δ.read (Δ.write x) = some y ∧ Δ.Indistinguishable y x

/-- Row `x != y`: `!(x == y)`. -/
def ne (x y : D) : Bool := !Δ.eq x y

/-- Indistinguishability is reflexive. -/
theorem Indistinguishable.refl (x : D) : Δ.Indistinguishable x x := ⟨rfl, fun _ _ => rfl⟩

/-- Indistinguishability is symmetric. -/
theorem Indistinguishable.symm {x y : D} (h : Δ.Indistinguishable x y) :
    Δ.Indistinguishable y x := ⟨h.1.symm, fun g n => (h.2 g n).symm⟩

/-- Indistinguishability is transitive. -/
theorem Indistinguishable.trans {x y z : D} (h₁ : Δ.Indistinguishable x y)
    (h₂ : Δ.Indistinguishable y z) : Δ.Indistinguishable x z :=
  ⟨h₁.1.trans h₂.1, fun g n => (h₁.2 g n).trans (h₂.2 g n)⟩

variable (L : Δ.Lawful)
include L

/-- Row `x == y`: "This operator is an equivalence relation": reflexive. -/
theorem eq_refl (x : D) : Δ.eq x x = true := (L.eq_iff x x).2 (Indistinguishable.refl Δ x)

/-- Row `x == y`: symmetric. -/
theorem eq_symm {x y : D} (h : Δ.eq x y = true) : Δ.eq y x = true :=
  (L.eq_iff y x).2 (Indistinguishable.symm Δ ((L.eq_iff x y).1 h))

/-- Row `x == y`: transitive. -/
theorem eq_trans {x y z : D} (h₁ : Δ.eq x y = true) (h₂ : Δ.eq y z = true) : Δ.eq x z = true :=
  (L.eq_iff x z).2 (Indistinguishable.trans Δ ((L.eq_iff x y).1 h₁) ((L.eq_iff y z).1 h₂))

/-- Row `x == y`: equal distributions have equal parameters and bounds. -/
theorem eq_bounds {x y : D} (h : Δ.eq x y = true) :
    Δ.param x = Δ.param y ∧ Δ.min x = Δ.min y ∧ Δ.max x = Δ.max y :=
  have hp := ((L.eq_iff x y).1 h).1
  ⟨hp, Δ.bounds_of_param x y hp⟩

/-- Row `D()`: any two newly default-constructed distributions compare
equal. -/
theorem default_eq : Δ.eq Δ.default Δ.default = true := eq_refl Δ L _

/-- /6 with row `x == y`: the object restored from what `os << x` wrote
compares equal to `x`. -/
theorem read_write_eq (x : D) : ∃ y, Δ.read (Δ.write x) = some y ∧ Δ.eq y x = true := by
  obtain ⟨y, hy, hi⟩ := L.read_write x
  exact ⟨y, hy, (L.eq_iff y x).2 hi⟩

omit L

/-- Rows `x.min()`, `x.max()`: every value of the generated sequence lies
between `glb` and `lub`. -/
theorem run_bounds (d : D) (g : Bits) (n : Nat) :
    ∀ v ∈ Δ.run d g n, Δ.le (Δ.min d) v = true ∧ Δ.le v (Δ.max d) = true := by
  induction n generalizing d g with
  | zero => simp [run]
  | succ n ih =>
    intro v hv
    simp only [run, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨Δ.min_le d g, Δ.le_max d g⟩
    · have hb := Δ.bounds_of_param _ d (Δ.param_sampleWith d (Δ.param d) g)
      have := ih _ _ v hv
      simp only [sample] at this
      rwa [hb.1, hb.2] at this

/-- [rand.req.dist]/5: "The sequence of numbers produced by repeated
invocations of `d(g)` shall be independent of any invocation of `os << d` or
of any const member function of `D` between any of the invocations of
`d(g)`." The const operations — `param()`, `min()`, `max()`, `==` and
`os << d` — have no new-state component; `interleaved` performs them all
before each invocation of `d(g)` and collects what they returned. -/
def runInterleaved (d : D) (g : Bits) : Nat → List (T × (P × T × T × Bool × Text))
  | 0 => []
  | n + 1 =>
    let observed := (Δ.param d, Δ.min d, Δ.max d, Δ.eq d d, Δ.write d)
    ((Δ.sample d g).1, observed) ::
      runInterleaved (Δ.sample d g).2.1 (g.drop (Δ.sample d g).2.2) n

/-- [rand.req.dist]/5: the sequence is the same with and without the
interleaved const operations. -/
theorem runInterleaved_fst (d : D) (g : Bits) (n : Nat) :
    (Δ.runInterleaved d g n).map (·.1) = Δ.run d g n := by
  induction n generalizing d g with
  | zero => rfl
  | succ n ih => simp [runInterleaved, run, ih]

/-- [rand.req.dist]/3, Complexity column: `D()` and `d.reset()`, `x.min()`,
`x.max()`, `x == y` are constant; `x.param()` and `d.param(p)` are "no worse
than the complexity of `D(p)`". -/
structure Complexity (resetCost minCost maxCost : D → Nat) (eqCost : D × D → Nat)
    (ofParamCost : P → Nat) (paramCost : D → Nat) (setParamCost : D × P → Nat) : Prop where
  reset : ConstantCost resetCost
  min : ConstantCost minCost
  max : ConstantCost maxCost
  eq : ConstantCost eqCost
  param : ∀ d, paramCost d ≤ ofParamCost (Δ.param d)
  setParam : ∀ d p, setParamCost (d, p) ≤ ofParamCost p

/-- [rand.req.dist]/9: "For each of the constructors of `D` taking arguments
corresponding to parameters of the distribution, `P` shall have a
corresponding constructor subject to the same requirements and taking
arguments identical in number, type, and default values." `Args` is the
argument list (with defaults filled in), `pre` the shared requirements. With
row `D(p)`: `D(p)` is "indistinguishable from … a distribution newly
constructed directly from the values used to construct `p`". -/
structure ParamCtor (Args : Type) where
  pre : Args → Prop
  mkD : Args → D
  mkP : Args → P
  corresponds : ∀ a, pre a → Δ.Indistinguishable (Δ.ofParam (mkP a)) (mkD a)

/-- [rand.req.dist]/9: "for each of the member functions of `D` that return
values corresponding to parameters of the distribution, `P` shall have a
corresponding member function with the identical name, type, and
semantics." -/
structure ParamAccessor (R : Type) where
  name : String
  ofD : D → R
  ofP : P → R
  same : ∀ d, ofD d = ofP (Δ.param d)

/-- [rand.req.dist]/9 with row `D(p)`: a distribution constructed from
arguments has the parameters `P` constructs from them. -/
theorem ParamCtor.param_mkD {Args : Type} (C : Δ.ParamCtor Args) (a : Args) (h : C.pre a) :
    Δ.param (C.mkD a) = C.mkP a := by
  rw [← (C.corresponds a h).1, Δ.param_ofParam]

/-- [rand.req.dist]/12–15: `os << x` writes the
textual representation and returns `os` (/15) with `fmtflags` and fill
character unchanged (/13). -/
def insert (os : IosState) (x : D) : Text × IosState := (Δ.write x, os)

/-- [rand.req.dist]/13: *Postconditions*: "The `os.fmtflags` and fill
character are unchanged." -/
theorem insert_post (os : IosState) (x : D) :
    (Δ.insert os x).2.flags = os.flags ∧ (Δ.insert os x).2.fill = os.fill := ⟨rfl, rfl⟩

/-- [rand.req.dist]/16: *Preconditions* of `is >> d`: "`is` provides a
textual representation that was previously written using an `os` whose imbued
locale and whose type's template specialization arguments `charT` and `traits`
were the same as those of `is`." -/
def extractPre {Loc Ch Tr : Type} (writer reader : Loc × Ch × Tr) (text : Text) : Prop :=
  writer = reader ∧ ∃ x, text = Δ.write x

/-- [rand.req.dist]/17–20: `is >> d`: "Restores from `is` the parameters and
additional internal data of the lvalue `d`. If bad input is encountered,
ensures that `d` is unchanged by the operation and calls
`is.setstate(ios_base::failbit)`." Returns the new `d` and `is` (/20). -/
def extract (is : IosState) (text : Text) (d : D) : D × IosState :=
  match Δ.read text with
  | some d' => (d', is)
  | none => (d, { is with failbit := true })

/-- [rand.req.dist]/18: *Postconditions*: "The `is.fmtflags` are
unchanged." -/
theorem extract_post (is : IosState) (text : Text) (d : D) :
    (Δ.extract is text d).2.flags = is.flags := by
  unfold extract; split <;> rfl

/-- [rand.req.dist]/17: on bad input `d` is unchanged and `failbit` is set. -/
theorem extract_bad (is : IosState) (text : Text) (d : D) (h : Δ.read text = none) :
    (Δ.extract is text d).1 = d ∧ (Δ.extract is text d).2.failbit = true := by
  simp [extract, h]

/-- [rand.req.dist]/17: `setstate(failbit)` "may throw `ios_base::failure`"
([iostate.flags]): when `failbit` is in the exception mask. -/
def extractThrows (is : IosState) (text : Text) (d : D) (exceptionsHasFailbit : Bool) : Bool :=
  (Δ.extract is text d).2.failbit && !is.failbit && exceptionsHasFailbit

/-- [rand.req.dist]/6,16–17: under the precondition, extraction succeeds and
the restored object is indistinguishable from the one written. -/
theorem extract_insert (L : Δ.Lawful) (os is : IosState) (x d : D) :
    Δ.Indistinguishable (Δ.extract is (Δ.insert os x).1 d).1 x ∧
    (Δ.extract is (Δ.insert os x).1 d).2 = is := by
  obtain ⟨y, hy, hi⟩ := L.read_write x
  simp [extract, insert, hy, hi]

end Distribution

/-- Table [tab:rand.req.dist], "Random number distribution requirements". -/
def distributionTable : List ReqRow := [
  ⟨"D::result_type", "T", ""⟩,
  ⟨"D::param_type", "P", ""⟩,
  ⟨"D()", "", "constant"⟩,
  ⟨"D(p)", "", "same as p's construction"⟩,
  ⟨"d.reset()", "void", "constant"⟩,
  ⟨"x.param()", "P", "no worse than the complexity of D(p)"⟩,
  ⟨"d.param(p)", "void", "no worse than the complexity of D(p)"⟩,
  ⟨"d(g)", "T", "amortized constant number of invocations of g"⟩,
  ⟨"d(g,p)", "T", "amortized constant number of invocations of g"⟩,
  ⟨"x.min()", "T", "constant"⟩,
  ⟨"x.max()", "T", "constant"⟩,
  ⟨"x == y", "bool", "constant"⟩,
  ⟨"x != y", "bool", "same as x == y."⟩]

#guard distributionTable.length == 13

/-- Table [tab:rand.req.dist], row `D::result_type`: "`T` is an arithmetic
type". -/
def distResultTypeOk (T : Fundamental) : Bool := T.isArithmetic

/-- [rand.req.dist]/4: "`D` shall meet the *Cpp17CopyConstructible* and
*Cpp17CopyAssignable* requirements." -/
def distributionCpp17Reqs : List RandCpp17Req := [.copyConstructible, .copyAssignable]

/-- [rand.req.dist]/8: "`P` shall meet the *Cpp17CopyConstructible*,
*Cpp17CopyAssignable*, and *Cpp17EqualityComparable* requirements." -/
def paramTypeCpp17Reqs : List RandCpp17Req :=
  [.copyConstructible, .copyAssignable, .equalityComparable]

/-- [rand.req.dist]/7: how `D::param_type` is declared. -/
inductive ParamTypeDeclForm where
  | nestedClass | typedef
  deriving Repr, DecidableEq

/-- [rand.req.dist]/7: "It is unspecified whether `D::param_type` is declared
as a (nested) class or via a typedef." -/
def paramTypeDeclFormClass : BehaviorClass := .unspecified

/-- [rand.req.dist]/3,4,8,10: the syntactic side of the requirements on `D`
and `P`, given what is known about the two types: `distribution_type` is the
type that `P`'s member `using distribution_type = D;` (/10) names, if `P`
has one. -/
structure DistTypeFacts where
  d : String
  resultType : Fundamental
  exprValid : ReqRow → Bool
  dMeets : RandCpp17Req → Bool
  pMeets : RandCpp17Req → Bool
  distributionType : Option String

/-- [rand.req.dist]/3,4,8,10: a class `D` meets the syntactic requirements of
a random number distribution. /10: "`P` shall have a declaration of the form
`using distribution_type = D;`". -/
def meetsDistributionTypeRequirements (F : DistTypeFacts) : Bool :=
  distResultTypeOk F.resultType && distributionTable.all F.exprValid &&
  distributionCpp17Reqs.all F.dMeets && paramTypeCpp17Reqs.all F.pMeets &&
  F.distributionType == some F.d

/-- [rand.req.dist]/10: without the `distribution_type` declaration the
requirements are not met. -/
theorem not_distribution_without_alias (F : DistTypeFacts) (h : F.distributionType = none) :
    meetsDistributionTypeRequirements F = false := by
  simp [meetsDistributionTypeRequirements, h]

/-! ### An example distribution -/

/-- The example distribution: integers `lo, …, lo + span`, taking one value of
the generator per result (the reduction is not exactly uniform; the example
illustrates the interface requirements, not a probability law). Its state is
its parameters `(lo, span)`. -/
def exDist : Distribution (Nat × Nat) (Nat × Nat) Nat (List Nat) where
  default := (0, 9)
  ofParam := id
  reset := id
  param := id
  setParam := fun _ p => p
  sampleWith := fun d p g => (p.1 + g 0 % (p.2 + 1), d, 1)
  min := fun d => d.1
  max := fun d => d.1 + d.2
  le := fun a b => a ≤ b
  eq := fun x y => x == y
  write := fun d => [d.1, d.2]
  read := fun
    | [a, b] => some (a, b)
    | _ => none
  param_ofParam := fun _ => rfl
  param_setParam := fun _ _ => rfl
  param_sampleWith := fun _ _ _ => rfl
  param_reset := fun _ => rfl
  min_le := by intro d g; simp
  le_max := by
    intro d g
    have := Nat.mod_lt (g 0) (show d.2 + 1 > 0 by omega)
    simp only [id, decide_eq_true_eq]
    omega
  bounds_of_param := by intro x y h; cases h; exact ⟨rfl, rfl⟩

/-- [rand.req.dist]: the example meets the semantic requirements. -/
theorem exDist_lawful : exDist.Lawful where
  reset_independent := by intro x y h g n; cases h; rfl
  eq_iff := by
    intro x y
    constructor
    · intro h
      have : x = y := by simpa [exDist] using h
      subst this
      exact Distribution.Indistinguishable.refl _ _
    · intro h
      have : x = y := h.1
      simp [exDist, this]
  read_write := fun x => ⟨x, rfl, Distribution.Indistinguishable.refl _ _⟩

/-- [rand.req.dist]/2: the example makes exactly one invocation of `g` per
value. -/
theorem exDist_invocations (d : Nat × Nat) (g : Bits) (n : Nat) : exDist.invocations d g n = n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    show 1 + exDist.invocations d (g.drop 1) n = n + 1
    rw [ih]; omega

/-- Rows `d(g)`, `d(g,p)`: the example's complexity. -/
theorem exDist_amortized : exDist.AmortizedConstantInvocations :=
  ⟨1, fun d g n => by rw [exDist_invocations]; omega⟩

/-- [rand.req.dist]/9: the constructor `D(lo, hi)` and the corresponding
`P(lo, hi)`, both requiring `lo ≤ hi`. -/
def exDistCtor : exDist.ParamCtor (Nat × Nat) where
  pre := fun a => a.1 ≤ a.2
  mkD := fun a => (a.1, a.2 - a.1)
  mkP := fun a => (a.1, a.2 - a.1)
  corresponds := fun _ _ => Distribution.Indistinguishable.refl _ _

/-- [rand.req.dist]/9: the accessor `a()` of `D` and of `P`. -/
def exDistLo : exDist.ParamAccessor Nat := ⟨"a", fun d => d.1, fun p => p.1, fun _ => rfl⟩

-- d(g) with the engine `minstd_rand0` as generator.
#guard exDist.run (exDistCtor.mkD (1, 6)) (exMinstd0.bits exMinstd0.default) 5 == [2, 2, 6, 3, 5]
#guard exDist.runWith (10, 0) exDist.default (fun i => i) 3 == [10, 10, 10]
#guard exDist.min (5, 3) == 5 && exDist.max (5, 3) == 8
#guard exDist.eq (exDist.setParam exDist.default (1, 2)) (exDist.ofParam (1, 2))
#guard exDist.ne exDist.default (exDist.ofParam (1, 2))
#guard exDist.extract ⟨[], ' ', false⟩ (exDist.insert ⟨[], ' ', false⟩ (3, 4)).1 (0, 0)
  == ((3, 4), ⟨[], ' ', false⟩)
#guard exDist.extract ⟨[], ' ', false⟩ [1] (7, 7) == ((7, 7), ⟨[], ' ', true⟩)
#guard (exDist.runInterleaved (0, 1) (fun i => i) 2).map (·.1) == exDist.run (0, 1) (fun i => i) 2

end CppStd.Numerics.Part01
