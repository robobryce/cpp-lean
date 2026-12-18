import CppStd.Numerics.Part05.Special

/-!
# [numbers] Numbers: `<numbers>` synopsis and [math.constants]
-/

namespace CppStd.Numerics.Part05

/-- [numbers.syn] synopsis, [math.constants]/1: the thirteen mathematical
constants, in synopsis order. -/
inductive MathConstant where
  | e | log2e | log10e | pi | invPi | invSqrtPi | ln2 | ln10 | sqrt2 | sqrt3 | invSqrt3
  | egamma | phi
  deriving Repr, DecidableEq

/-- [numbers.syn] synopsis: all constants, in synopsis order. -/
def MathConstant.all : List MathConstant :=
  [.e, .log2e, .log10e, .pi, .invPi, .invSqrtPi, .ln2, .ln10, .sqrt2, .sqrt3, .invSqrt3,
   .egamma, .phi]

/-- [numbers.syn] synopsis: the list is complete. -/
theorem MathConstant.mem_all (c : MathConstant) : c ∈ MathConstant.all := by
  cases c <;> decide

/-- [numbers.syn] synopsis: the name of the `inline constexpr double`
variable. -/
def MathConstant.name : MathConstant → String
  | .e => "e" | .log2e => "log2e" | .log10e => "log10e" | .pi => "pi" | .invPi => "inv_pi"
  | .invSqrtPi => "inv_sqrtpi" | .ln2 => "ln2" | .ln10 => "ln10" | .sqrt2 => "sqrt2"
  | .sqrt3 => "sqrt3" | .invSqrt3 => "inv_sqrt3" | .egamma => "egamma" | .phi => "phi"

/-- [numbers.syn] synopsis: the name of the variable template (`e_v`, ...). -/
def MathConstant.templateName (c : MathConstant) : String := c.name ++ "_v"

/-- [numbers.syn] synopsis: the three kinds of declaration given for each
constant. -/
inductive NumbersDeclKind where
  /-- `template<class T> constexpr T NAME_v = unspecified;` -/
  | primaryTemplate
  /-- `template<floating_point T> constexpr T NAME_v<T> = see below;` -/
  | floatingPointSpecialization
  /-- `inline constexpr double NAME = NAME_v<double>;` -/
  | doubleVariable
  deriving Repr, DecidableEq

/-- [numbers.syn] synopsis: one declaration of namespace `std::numbers`. -/
structure NumbersDecl where
  kind : NumbersDeclKind
  const : MathConstant
  deriving Repr, DecidableEq

/-- [numbers.syn] synopsis: the declared name. -/
def NumbersDecl.declName (d : NumbersDecl) : String :=
  match d.kind with
  | .doubleVariable => d.const.name
  | _ => d.const.templateName

/-- [numbers.syn] synopsis: the 39 declarations in synopsis order: the 13
primary variable templates, then the 13 partial specializations constrained by
`floating_point`, then the 13 `double` variables. -/
def numbersSynopsis : List NumbersDecl :=
  [NumbersDeclKind.primaryTemplate, .floatingPointSpecialization, .doubleVariable].flatMap
    fun k => MathConstant.all.map fun c => ⟨k, c⟩

#guard numbersSynopsis.length = 39
#guard (numbersSynopsis.map (·.declName)).eraseDups.length = 26
#guard (numbersSynopsis.take 3).map (·.declName) = ["e_v", "log2e_v", "log10e_v"]
#guard (numbersSynopsis.drop 26).map (·.declName) =
  ["e", "log2e", "log10e", "pi", "inv_pi", "inv_sqrtpi", "ln2", "ln10", "sqrt2", "sqrt3",
   "inv_sqrt3", "egamma", "phi"]

section values
variable {R : Type} [RealAnalysis R]

/-- [math.constants]/1: the exact mathematical value of each constant:
`e`, `log₂ e`, `log₁₀ e`, `π`, `1/π`, `1/√π`, `ln 2`, `ln 10`, `√2`, `√3`,
`1/√3`, the Euler-Mascheroni constant `γ` (expressed as `-Γ'(1)`), and the
golden ratio `(1+√5)/2`. -/
def MathConstant.exact : MathConstant → R
  | .e => RealAnalysis.exp (rc 1)
  | .log2e => rc 1 / RealAnalysis.log (rc 2)
  | .log10e => rc 1 / RealAnalysis.log (rc 10)
  | .pi => RealAnalysis.pi
  | .invPi => rc 1 / RealAnalysis.pi
  | .invSqrtPi => rc 1 / RealAnalysis.sqrt RealAnalysis.pi
  | .ln2 => RealAnalysis.log (rc 2)
  | .ln10 => RealAnalysis.log (rc 10)
  | .sqrt2 => RealAnalysis.sqrt (rc 2)
  | .sqrt3 => RealAnalysis.sqrt (rc 3)
  | .invSqrt3 => rc 1 / RealAnalysis.sqrt (rc 3)
  | .egamma => -RealAnalysis.deriv RealAnalysis.gamma (rc 1)
  | .phi => (rc 1 + RealAnalysis.sqrt (rc 5)) / rc 2

/-- [math.constants]/1: `f` is a "nearest representable value" of the real
`x` in the floating-point type: finite, and no finite value is closer. -/
def FpFormat.IsNearest (fmt : FpFormat R) (x : R) (f : fmt.F) : Prop :=
  fmt.isfinite f = true ∧
  ∀ g, fmt.isfinite g = true →
    RealAnalysis.abs (fmt.toReal f - x) ≤ RealAnalysis.abs (fmt.toReal g - x)

/-- [math.constants]/1, [numbers.syn] synopsis ("see below"): the
library-defined partial specializations `NAME_v<T>` for one floating-point
type `T`: each "is initialized with the nearest representable value" of its
constant. -/
structure NumbersSpecializations (fmt : FpFormat R) where
  /-- The value of `NAME_v<T>`. -/
  value : MathConstant → fmt.F
  /-- It is a nearest representable value. -/
  nearest : ∀ c, fmt.IsNearest (c.exact : R) (value c)

/-- [numbers.syn] synopsis: `inline constexpr double NAME = NAME_v<double>;`:
the variable has the value of the specialization for `double`. -/
def NumbersSpecializations.doubleVariable {dbl : FpFormat R} (S : NumbersSpecializations dbl)
    (c : MathConstant) : dbl.F := S.value c

/-- [math.constants]/1: every library-provided constant is finite. -/
theorem NumbersSpecializations.finite {fmt : FpFormat R} (S : NumbersSpecializations fmt)
    (c : MathConstant) : fmt.isfinite (S.value c) = true := (S.nearest c).1

end values

/-! ## [math.constants]/2-3: specialization and instantiation -/

/-- [math.constants]/2-3: a template argument `T` for a mathematical constant
variable template: a fundamental type, a program-defined type
([defns.prog.def.type]), or another type. -/
inductive ConstantArg where
  | fundamental (t : Fundamental)
  | programDefined (id : Nat)
  | other (id : Nat)
  deriving Repr, DecidableEq

/-- [concepts.arithmetic] (owned there): `floating_point<T>`, i.e.
`is_floating_point_v<T>`. -/
def ConstantArg.isFloatingPoint : ConstantArg → Bool
  | .fundamental t => t.isFloatingPoint
  | _ => false

/-- [math.constants]/2: a partial or explicit specialization of a mathematical
constant variable template declared by the program: which arguments it
matches, and whether it depends on a program-defined type. -/
structure ProgramSpecialization where
  const : MathConstant
  matchesArg : ConstantArg → Bool
  dependsOnProgramDefinedType : Bool

/-- [math.constants]/2: "Pursuant to [namespace.std], a program may partially
or explicitly specialize a mathematical constant variable template provided
that the specialization depends on a program-defined type"; otherwise
[namespace.std] makes the behavior undefined. -/
def ProgramSpecialization.behavior (s : ProgramSpecialization) : BehaviorClass :=
  if s.dependsOnProgramDefinedType then .defined else .undefined

/-- [math.constants]/3, [numbers.syn]: what `NAME_v<T>` refers to. -/
inductive ConstantTemplateUse where
  /-- A program-provided specialization. -/
  | programSpecialization
  /-- The library's `floating_point` partial specialization. -/
  | librarySpecialization
  /-- The primary template. -/
  | primaryTemplate
  deriving Repr, DecidableEq

/-- [numbers.syn], [math.constants]/2-3: which declaration a use
`NAME_v<T>` selects, given the program's specializations. -/
def selectConstantTemplate (specs : List ProgramSpecialization) (c : MathConstant)
    (T : ConstantArg) : ConstantTemplateUse :=
  if specs.any (fun s => s.const == c && s.matchesArg T) then .programSpecialization
  else if T.isFloatingPoint then .librarySpecialization
  else .primaryTemplate

/-- [math.constants]/3: "A program that instantiates a primary template of a
mathematical constant variable template is ill-formed." -/
def constantInstantiation (specs : List ProgramSpecialization) (c : MathConstant)
    (T : ConstantArg) : Conformance :=
  match selectConstantTemplate specs c T with
  | .primaryTemplate => .illFormed
  | _ => .wellFormed

/-- [math.constants]/3: with no program specializations, `NAME_v<T>` is
well-formed exactly for floating-point `T`. -/
theorem constantInstantiation_nil (c : MathConstant) (T : ConstantArg) :
    constantInstantiation [] c T = .wellFormed ↔ T.isFloatingPoint = true := by
  unfold constantInstantiation selectConstantTemplate
  cases h : T.isFloatingPoint <;> simp

/-- [math.constants]/2-3: a use matched by a program specialization is
well-formed. -/
theorem constantInstantiation_spec (specs : List ProgramSpecialization) (c : MathConstant)
    (T : ConstantArg) (s : ProgramSpecialization) (hs : s ∈ specs) (hc : s.const = c)
    (hm : s.matchesArg T = true) : constantInstantiation specs c T = .wellFormed := by
  have : specs.any (fun s => s.const == c && s.matchesArg T) = true :=
    List.any_eq_true.mpr ⟨s, hs, by simp [hc, hm]⟩
  simp [constantInstantiation, selectConstantTemplate, this]

-- `pi_v<int>` is ill-formed; `pi_v<float>`, `pi_v<long double>` are fine
#guard constantInstantiation [] .pi (.fundamental .int) = .illFormed
#guard constantInstantiation [] .pi (.fundamental .float) = .wellFormed
#guard constantInstantiation [] .pi (.fundamental .longDouble) = .wellFormed
-- a program-defined type needs a program specialization
#guard constantInstantiation [] .e (.programDefined 0) = .illFormed
#guard constantInstantiation [⟨.e, (· == .programDefined 0), true⟩] .e (.programDefined 0) =
  .wellFormed
#guard (ProgramSpecialization.mk .e (· == .fundamental .int) false).behavior = .undefined

end CppStd.Numerics.Part05
