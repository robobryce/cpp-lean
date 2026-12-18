import CppStd.Numerics.Part03.Field
import CppStd.Numerics.Part03.General
import CppStd.Numerics.Part03.Classes
import CppStd.Numerics.Part03.Uniform
import CppStd.Numerics.Part03.Bernoulli
import CppStd.Numerics.Part03.Poisson
import CppStd.Numerics.Part03.Normal
import CppStd.Numerics.Part03.Sampling
import CppStd.Numerics.Part03.SamplingLinear
import CppStd.Numerics.Part03.SamplingIter
import CppStd.Numerics.Part03.MathRand

/-!
# Unit numerics-03: [rand.dist] through [c.math.rand]

Random number distribution class templates of `<random>`
([rand.dist.general], [rand.dist.uni], [rand.dist.bern], [rand.dist.pois],
[rand.dist.norm], [rand.dist.samp]) and the low-quality generators `rand`
and `srand` of `<cstdlib>` ([c.math.rand]).

The module is split by subclause group:

* `CppStd.Numerics.Part03.Field`: ordered-field infrastructure (powers,
  inverses, factorials, finite sums, binomial coefficients and the binomial
  theorem, the transcendental functions `RealFuncs`, `RealResult`).
* `CppStd.Numerics.Part03.General`: [rand.req.dist] — `DistributionReq`,
  `Randomness`, `MeetsDistributionReq` and [rand.dist.general]/1 to /6.
* `CppStd.Numerics.Part03.Classes`: the class-level requirement `MeetsClassReq`
  and the `distOf` / `RealDistSpec` builders.
* `CppStd.Numerics.Part03.Uniform`, `.Bernoulli`, `.Poisson`, `.Normal`,
  `.Sampling`: the discrete and piecewise-constant sampling distributions.
  `.SamplingLinear`: `piecewise_linear_distribution` ([rand.dist.samp.plinear]).
  `.SamplingIter`: the Mandates paragraphs (`is_convertible_v`,
  `is_invocable_r_v`) and the `InputIterator` requirements of the constructors of
  [rand.dist.samp.discrete], [rand.dist.samp.pconst] and
  [rand.dist.samp.plinear], the invocation counts of the `UnaryOperation`
  constructors, and the normalization of the two piecewise densities.
* `CppStd.Numerics.Part03.MathRand`: [c.math.rand].
-/
