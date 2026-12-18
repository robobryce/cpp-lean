import CppStd.Numerics.Part05.Functions

/-!
# [sf.cmath] Mathematical special functions

The polynomial families (Hermite, Laguerre, Legendre and the associated
Laguerre polynomials) are computed exactly from the draft's Rodrigues-type
formulas in a polynomial ring over `Rat`; the transcendental functions are the
draft's formulas over the abstract `RealAnalysis`. [sf.cmath.general] gives
the NaN / domain-error contract every function satisfies.
-/

namespace CppStd.Numerics.Part05

/-! ## Polynomials over the rationals -/

/-- [sf.cmath]: a polynomial with rational coefficients, lowest degree
first. -/
abbrev Poly := List Rat

/-- [sf.cmath]: polynomial addition. -/
def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- [sf.cmath]: multiplication by a constant. -/
def polyScale (c : Rat) (p : Poly) : Poly := p.map (c * ·)

/-- [sf.cmath]: polynomial multiplication. -/
def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

/-- [sf.cmath]: `p^n`. -/
def polyPow (p : Poly) : Nat → Poly
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

/-- [sf.cmath]: helper of `polyDeriv`: derivative of `x^k * p`'s tail. -/
def polyDerivAux (k : Nat) : Poly → Poly
  | [] => []
  | a :: p => ((k : Rat) * a) :: polyDerivAux (k + 1) p

/-- [sf.cmath]: the derivative `d/dx` of a polynomial. -/
def polyDeriv : Poly → Poly
  | [] => []
  | _ :: p => polyDerivAux 1 p

/-- [sf.cmath]: drop trailing zero coefficients (normal form). -/
def polyNorm (p : Poly) : Poly := (p.reverse.dropWhile (· == 0)).reverse

/-- [sf.cmath]: value of a polynomial at a rational (Horner). -/
def polyEval (p : Poly) (x : Rat) : Rat := p.foldr (fun a acc => a + x * acc) 0

/-- [sf.cmath]: value of a polynomial at a real. -/
def polyEvalR {R : Type} [RealAnalysis R] (p : Poly) (x : R) : R :=
  p.foldr (fun a acc => rc a + x * acc) (rc 0)

/-- [sf.cmath]: apply `f` `n` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iter f n (f a)

/-- [sf.cmath]: `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

#guard polyDeriv [1, 2, 3] == [2, 6]
#guard polyMul [1, 1] [-1, 1] == [-1, 0, 1]
#guard polyEval [1, 2, 3] 2 == 17
#guard fact 5 = 120

/-! ## [sf.cmath.hermite], [sf.cmath.laguerre], [sf.cmath.legendre] -/

/-- [sf.cmath.hermite]/2, formula (sf.cmath.hermite):
`H_n(x) = (-1)^n e^{x^2} d^n/dx^n e^{-x^2}`. Since
`d/dx (p(x) e^{-x^2}) = (p'(x) - 2x p(x)) e^{-x^2}`, the `n`-th derivative of
`e^{-x^2}` is `p_n(x) e^{-x^2}` with `p_0 = 1`, `p_{k+1} = p_k' - 2x p_k`, and
`H_n = (-1)^n p_n`. -/
def hermitePoly (n : Nat) : Poly :=
  polyNorm <| polyScale (if n % 2 = 0 then 1 else -1) <|
    iter (fun p => polyAdd (polyDeriv p) (polyMul [0, -2] p)) n [1]

/-- [sf.cmath.laguerre]/2, formula (sf.cmath.laguerre):
`L_n(x) = e^x/n! d^n/dx^n (x^n e^{-x})`. Since
`d/dx (p(x) e^{-x}) = (p'(x) - p(x)) e^{-x}`, the `n`-th derivative of
`x^n e^{-x}` is `q_n(x) e^{-x}` with `q_0 = x^n`, `q_{k+1} = q_k' - q_k`, and
`L_n = q_n / n!`. -/
def laguerrePoly (n : Nat) : Poly :=
  polyNorm <| polyScale (1 / (fact n : Rat)) <|
    iter (fun p => polyAdd (polyDeriv p) (polyScale (-1) p)) n (polyPow [0, 1] n)

/-- [sf.cmath.legendre]/2, formula (sf.cmath.legendre):
`P_l(x) = 1/(2^l l!) d^l/dx^l (x^2 - 1)^l`. -/
def legendrePoly (l : Nat) : Poly :=
  polyNorm <| polyScale (1 / ((2 ^ l * fact l : Nat) : Rat)) <|
    iter polyDeriv l (polyPow [-1, 0, 1] l)

/-- [sf.cmath.assoc.laguerre]/2, formula (sf.cmath.assoc.laguerre):
`L_n^m(x) = (-1)^m d^m/dx^m L_{n+m}(x)`. -/
def assocLaguerrePoly (n m : Nat) : Poly :=
  polyNorm <| polyScale (if m % 2 = 0 then 1 else -1) <| iter polyDeriv m (laguerrePoly (n + m))

/-- [sf.cmath.assoc.legendre]/2, formula (sf.cmath.assoc.legendre): the
polynomial factor `d^m/dx^m P_l(x)` of
`P_l^m(x) = (1 - x^2)^{m/2} d^m/dx^m P_l(x)`. -/
def assocLegendrePoly (l m : Nat) : Poly := polyNorm <| iter polyDeriv m (legendrePoly l)

-- H_0..H_4
#guard hermitePoly 0 == [1]
#guard hermitePoly 1 == [0, 2]
#guard hermitePoly 2 == [-2, 0, 4]
#guard hermitePoly 3 == [0, -12, 0, 8]
#guard hermitePoly 4 == [12, 0, -48, 0, 16]
-- L_0..L_3
#guard laguerrePoly 0 == [1]
#guard laguerrePoly 1 == [1, -1]
#guard laguerrePoly 2 == [1, -2, 1/2]
#guard laguerrePoly 3 == [1, -3, 3/2, -1/6]
-- P_0..P_4
#guard legendrePoly 0 == [1]
#guard legendrePoly 1 == [0, 1]
#guard legendrePoly 2 == [-1/2, 0, 3/2]
#guard legendrePoly 3 == [0, -3/2, 0, 5/2]
#guard legendrePoly 4 == [3/8, 0, -30/8, 0, 35/8]
-- L_n^0 = L_n; L_1^1 = 2 - x; L_2^1 = 3 - 3x + x²/2
#guard (List.range 6).all fun n => assocLaguerrePoly n 0 == laguerrePoly n
#guard assocLaguerrePoly 1 1 == [2, -1]
#guard assocLaguerrePoly 2 1 == [3, -3, 1/2]
-- d/dx P_2 = 3x; d²/dx² P_2 = 3; the factor vanishes for m > l
#guard assocLegendrePoly 2 1 == [0, 3]
#guard assocLegendrePoly 2 2 == [3]
#guard assocLegendrePoly 2 3 == []
-- P_l(1) = 1, P_l(-1) = (-1)^l, L_n(0) = 1 (classical consequences)
#guard (List.range 8).all fun l => polyEval (legendrePoly l) 1 == 1
#guard (List.range 8).all fun l => polyEval (legendrePoly l) (-1) == (if l % 2 = 0 then 1 else -1)
#guard (List.range 8).all fun n => polyEval (laguerrePoly n) 0 == 1
-- three-term recurrences implied by the formulas
#guard (List.range 7).all fun n =>
  hermitePoly (n + 2) ==
    polyNorm (polyAdd (polyMul [0, 2] (hermitePoly (n + 1)))
      (polyScale (-2 * ((n : Rat) + 1)) (hermitePoly n)))
#guard (List.range 7).all fun l =>
  polyNorm (polyScale ((l : Rat) + 2) (legendrePoly (l + 2))) ==
    polyNorm (polyAdd (polyMul [0, 2 * (l : Rat) + 3] (legendrePoly (l + 1)))
      (polyScale (-((l : Rat) + 1)) (legendrePoly l)))

/-! ## The functions of [sf.cmath] as real functions -/

section real
variable {R : Type} [RealAnalysis R]

open RealAnalysis in
/-- [sf.cmath.hermite]/2: `H_n(x)`. -/
def hermiteFn (n : Nat) (x : R) : R := polyEvalR (hermitePoly n) x

/-- [sf.cmath.laguerre]/2: `L_n(x)`, for `x ≥ 0`. -/
def laguerreFn (n : Nat) (x : R) : R := polyEvalR (laguerrePoly n) x

/-- [sf.cmath.legendre]/2: `P_l(x)`, for `|x| ≤ 1`. -/
def legendreFn (l : Nat) (x : R) : R := polyEvalR (legendrePoly l) x

/-- [sf.cmath.assoc.laguerre]/2: `L_n^m(x)`, for `x ≥ 0`. -/
def assocLaguerreFn (n m : Nat) (x : R) : R := polyEvalR (assocLaguerrePoly n m) x

/-- [sf.cmath.assoc.legendre]/2:
`P_l^m(x) = (1 - x^2)^{m/2} d^m/dx^m P_l(x)`, for `|x| ≤ 1`. -/
def assocLegendreFn (l m : Nat) (x : R) : R :=
  RealAnalysis.rpow (rc 1 - x * x) (rc ((m : Rat) / 2)) * polyEvalR (assocLegendrePoly l m) x

/-- [sf.cmath.beta]/2, formula (sf.cmath.beta):
`B(x, y) = Γ(x) Γ(y) / Γ(x + y)`, for `x > 0`, `y > 0`. -/
def betaFn (x y : R) : R :=
  RealAnalysis.gamma x * RealAnalysis.gamma y / RealAnalysis.gamma (x + y)

/-- [sf.cmath.ellint.1]/2, formula (sf.cmath.ellint.1):
`F(k, φ) = ∫_0^φ dθ / sqrt(1 - k² sin² θ)`, for `|k| ≤ 1`. -/
def ellint1Fn (k phi : R) : R :=
  RealAnalysis.integral
    (fun θ => rc 1 / RealAnalysis.sqrt (rc 1 - k * k * (RealAnalysis.sin θ * RealAnalysis.sin θ)))
    (rc 0) phi

/-- [sf.cmath.ellint.2]/2, formula (sf.cmath.ellint.2):
`E(k, φ) = ∫_0^φ sqrt(1 - k² sin² θ) dθ`, for `|k| ≤ 1`. -/
def ellint2Fn (k phi : R) : R :=
  RealAnalysis.integral
    (fun θ => RealAnalysis.sqrt (rc 1 - k * k * (RealAnalysis.sin θ * RealAnalysis.sin θ)))
    (rc 0) phi

/-- [sf.cmath.ellint.3]/2, formula (sf.cmath.ellint.3):
`Π(ν, k, φ) = ∫_0^φ dθ / ((1 - ν sin² θ) sqrt(1 - k² sin² θ))`, for `|k| ≤ 1`. -/
def ellint3Fn (nu k phi : R) : R :=
  RealAnalysis.integral
    (fun θ => rc 1 /
      ((rc 1 - nu * (RealAnalysis.sin θ * RealAnalysis.sin θ)) *
        RealAnalysis.sqrt (rc 1 - k * k * (RealAnalysis.sin θ * RealAnalysis.sin θ))))
    (rc 0) phi

/-- [sf.cmath.comp.ellint.1]/2: `π/2`, the upper limit of the complete
integrals. -/
def halfPi : R := RealAnalysis.pi / rc 2

/-- [sf.cmath.comp.ellint.1]/2, formula (sf.cmath.comp.ellint.1):
`K(k) = F(k, π/2)`, for `|k| ≤ 1`. -/
def compEllint1Fn (k : R) : R := ellint1Fn k halfPi

/-- [sf.cmath.comp.ellint.2]/2, formula (sf.cmath.comp.ellint.2):
`E(k) = E(k, π/2)`, for `|k| ≤ 1`. -/
def compEllint2Fn (k : R) : R := ellint2Fn k halfPi

/-- [sf.cmath.comp.ellint.3]/2, formula (sf.cmath.comp.ellint.3):
`Π(ν, k) = Π(ν, k, π/2)`, for `|k| ≤ 1`. -/
def compEllint3Fn (nu k : R) : R := ellint3Fn nu k halfPi

/-- [sf.cmath.cyl.bessel.j]/2, formula (sf.cmath.cyl.bessel.j):
`J_ν(x) = Σ_{k=0}^∞ (-1)^k (x/2)^{ν+2k} / (k! Γ(ν+k+1))`, for `x ≥ 0`. -/
def cylBesselJFn (nu x : R) : R :=
  RealAnalysis.tsum fun k =>
    rc (if k % 2 = 0 then 1 else -1) * RealAnalysis.rpow (x / rc 2) (nu + rc (2 * k : Nat)) /
      (rc (fact k : Nat) * RealAnalysis.gamma (nu + rc (k + 1 : Nat)))

/-- [sf.cmath.cyl.bessel.i]/2, formula (sf.cmath.cyl.bessel.i):
`I_ν(x) = i^{-ν} J_ν(ix) = Σ_{k=0}^∞ (x/2)^{ν+2k} / (k! Γ(ν+k+1))`, for `x ≥ 0`
(the series form, which stays within the reals). -/
def cylBesselIFn (nu x : R) : R :=
  RealAnalysis.tsum fun k =>
    RealAnalysis.rpow (x / rc 2) (nu + rc (2 * k : Nat)) /
      (rc (fact k : Nat) * RealAnalysis.gamma (nu + rc (k + 1 : Nat)))

/-- [sf.cmath.cyl.neumann]/2: the quotient
`(J_μ(x) cos μπ - J_{-μ}(x)) / sin μπ` of formula (sf.cmath.cyl.neumann). -/
def cylNeumannQuot (x mu : R) : R :=
  (cylBesselJFn mu x * RealAnalysis.cos (mu * RealAnalysis.pi) - cylBesselJFn (-mu) x) /
    RealAnalysis.sin (mu * RealAnalysis.pi)

/-- [sf.cmath.cyl.neumann]/2, formula (sf.cmath.cyl.neumann): `N_ν(x)` is the
quotient at `ν` for non-integral `ν`, and its limit `μ → ν` for integral `ν`;
for `x ≥ 0`. -/
def cylNeumannFn (nu x : R) : R :=
  if RealAnalysis.isInteger nu then RealAnalysis.lim (cylNeumannQuot x) nu
  else cylNeumannQuot x nu

/-- [sf.cmath.cyl.bessel.k]/2: the quotient
`(I_{-μ}(x) - I_μ(x)) / sin μπ` of formula (sf.cmath.cyl.bessel.k). -/
def cylBesselKQuot (x mu : R) : R :=
  (cylBesselIFn (-mu) x - cylBesselIFn mu x) / RealAnalysis.sin (mu * RealAnalysis.pi)

/-- [sf.cmath.cyl.bessel.k]/2, formula (sf.cmath.cyl.bessel.k):
`K_ν(x) = (π/2) i^{ν+1} (J_ν(ix) + i N_ν(ix))`, given in real terms as `π/2`
times the quotient at `ν` for non-integral `ν` and `π/2` times its limit
`μ → ν` for integral `ν`; for `x ≥ 0`. -/
def cylBesselKFn (nu x : R) : R :=
  halfPi * (if RealAnalysis.isInteger nu then RealAnalysis.lim (cylBesselKQuot x) nu
    else cylBesselKQuot x nu)

/-- [sf.cmath.expint]/2, formula (sf.cmath.expint):
`Ei(x) = -∫_{-x}^∞ e^{-t}/t dt`. -/
def expintFn (x : R) : R :=
  -RealAnalysis.integralToInf (fun t => RealAnalysis.exp (-t) / t) (-x)

/-- [sf.cmath.riemann.zeta]/2, first case of formula (sf.cmath.riemann.zeta):
`Σ_{k=1}^∞ k^{-x}`, for `x > 1`. -/
def zetaSeries (x : R) : R :=
  RealAnalysis.tsum fun k => RealAnalysis.rpow (rc (k + 1 : Nat)) (-x)

/-- [sf.cmath.riemann.zeta]/2, second case:
`1/(1 - 2^{1-x}) Σ_{k=1}^∞ (-1)^{k-1} k^{-x}`, for `0 ≤ x ≤ 1`. -/
def zetaAlternating (x : R) : R :=
  rc 1 / (rc 1 - RealAnalysis.rpow (rc 2) (rc 1 - x)) *
    RealAnalysis.tsum fun k =>
      rc (if k % 2 = 0 then 1 else -1) * RealAnalysis.rpow (rc (k + 1 : Nat)) (-x)

/-- [sf.cmath.riemann.zeta]/2, formula (sf.cmath.riemann.zeta): `ζ(x)`, with
the third case `2^x π^{x-1} sin(πx/2) Γ(1-x) ζ(1-x)` for `x < 0` (where
`1 - x > 1`, so the inner `ζ` is the series). -/
def riemannZetaFn (x : R) : R :=
  if rc 1 < x then zetaSeries x
  else if rc 0 ≤ x then zetaAlternating x
  else RealAnalysis.rpow (rc 2) x * RealAnalysis.rpow RealAnalysis.pi (x - rc 1) *
    RealAnalysis.sin (RealAnalysis.pi * x / rc 2) * RealAnalysis.gamma (rc 1 - x) *
    zetaSeries (rc 1 - x)

/-- [sf.cmath.sph.bessel]/2, formula (sf.cmath.sph.bessel):
`j_n(x) = (π/2x)^{1/2} J_{n+1/2}(x)`, for `x ≥ 0`. -/
def sphBesselFn (n : Nat) (x : R) : R :=
  RealAnalysis.sqrt (RealAnalysis.pi / (rc 2 * x)) * cylBesselJFn (rc ((n : Rat) + 1 / 2)) x

/-- [sf.cmath.sph.neumann]/2, formula (sf.cmath.sph.neumann):
`n_n(x) = (π/2x)^{1/2} N_{n+1/2}(x)`, for `x ≥ 0`. -/
def sphNeumannFn (n : Nat) (x : R) : R :=
  RealAnalysis.sqrt (RealAnalysis.pi / (rc 2 * x)) * cylNeumannFn (rc ((n : Rat) + 1 / 2)) x

/-- [sf.cmath.sph.legendre]/2, formula (sf.cmath.sph.legendre) at `φ = 0`:
`Y_l^m(θ, 0) = (-1)^m [ (2l+1)/(4π) (l-m)!/(l+m)! ]^{1/2} P_l^m(cos θ)`, for
`|m| ≤ l` (the factor `e^{imφ}` is `1` at `φ = 0`). -/
def sphLegendreFn (l m : Nat) (theta : R) : R :=
  rc (if m % 2 = 0 then 1 else -1) *
    RealAnalysis.sqrt (rc (2 * (l : Rat) + 1) / (rc 4 * RealAnalysis.pi) *
      rc ((fact (l - m) : Rat) / (fact (l + m) : Rat))) *
    assocLegendreFn l m (RealAnalysis.cos theta)

/-- [sf.cmath.comp.ellint.1]/3, [sf.cmath.comp.ellint.2]/3,
[sf.cmath.comp.ellint.3]/3 ("See also"): the complete integrals are the
incomplete ones at `φ = π/2`. -/
theorem compEllint_eq (k nu : R) :
    compEllint1Fn k = ellint1Fn k halfPi ∧ compEllint2Fn k = ellint2Fn k halfPi ∧
    compEllint3Fn nu k = ellint3Fn nu k halfPi := ⟨rfl, rfl, rfl⟩

end real

/-! ## The table of special functions -/

/-- [sf.cmath]: the twenty-one mathematical special functions, in the order of
their subclauses. -/
inductive SfId where
  | assocLaguerre | assocLegendre | beta | compEllint1 | compEllint2 | compEllint3
  | cylBesselI | cylBesselJ | cylBesselK | cylNeumann | ellint1 | ellint2 | ellint3
  | expint | hermite | laguerre | legendre | riemannZeta | sphBessel | sphLegendre
  | sphNeumann
  deriving Repr, DecidableEq

/-- [sf.cmath]: all special functions. -/
def SfId.all : List SfId := [
  .assocLaguerre, .assocLegendre, .beta, .compEllint1, .compEllint2, .compEllint3,
  .cylBesselI, .cylBesselJ, .cylBesselK, .cylNeumann, .ellint1, .ellint2, .ellint3,
  .expint, .hermite, .laguerre, .legendre, .riemannZeta, .sphBessel, .sphLegendre,
  .sphNeumann]

/-- [sf.cmath]: the list is complete. -/
theorem SfId.mem_all (i : SfId) : i ∈ SfId.all := by cases i <;> decide

/-- [sf.cmath.*] itemdecl: the name of the generic function; the `float` and
`long double` variants append `f` and `l`. -/
def SfId.name : SfId → String
  | .assocLaguerre => "assoc_laguerre" | .assocLegendre => "assoc_legendre"
  | .beta => "beta" | .compEllint1 => "comp_ellint_1" | .compEllint2 => "comp_ellint_2"
  | .compEllint3 => "comp_ellint_3" | .cylBesselI => "cyl_bessel_i"
  | .cylBesselJ => "cyl_bessel_j" | .cylBesselK => "cyl_bessel_k"
  | .cylNeumann => "cyl_neumann" | .ellint1 => "ellint_1" | .ellint2 => "ellint_2"
  | .ellint3 => "ellint_3" | .expint => "expint" | .hermite => "hermite"
  | .laguerre => "laguerre" | .legendre => "legendre" | .riemannZeta => "riemann_zeta"
  | .sphBessel => "sph_bessel" | .sphLegendre => "sph_legendre" | .sphNeumann => "sph_neumann"

/-- [sf.cmath.*]: the subclause that specifies the function. -/
def SfId.label : SfId → String
  | .assocLaguerre => "sf.cmath.assoc.laguerre" | .assocLegendre => "sf.cmath.assoc.legendre"
  | .beta => "sf.cmath.beta" | .compEllint1 => "sf.cmath.comp.ellint.1"
  | .compEllint2 => "sf.cmath.comp.ellint.2" | .compEllint3 => "sf.cmath.comp.ellint.3"
  | .cylBesselI => "sf.cmath.cyl.bessel.i" | .cylBesselJ => "sf.cmath.cyl.bessel.j"
  | .cylBesselK => "sf.cmath.cyl.bessel.k" | .cylNeumann => "sf.cmath.cyl.neumann"
  | .ellint1 => "sf.cmath.ellint.1" | .ellint2 => "sf.cmath.ellint.2"
  | .ellint3 => "sf.cmath.ellint.3" | .expint => "sf.cmath.expint"
  | .hermite => "sf.cmath.hermite" | .laguerre => "sf.cmath.laguerre"
  | .legendre => "sf.cmath.legendre" | .riemannZeta => "sf.cmath.riemann.zeta"
  | .sphBessel => "sf.cmath.sph.bessel" | .sphLegendre => "sf.cmath.sph.legendre"
  | .sphNeumann => "sf.cmath.sph.neumann"

/-- [sf.cmath.*] itemdecl: number of leading `unsigned` parameters. -/
def SfId.unsignedParams : SfId → Nat
  | .assocLaguerre | .assocLegendre | .sphLegendre => 2
  | .hermite | .laguerre | .legendre | .sphBessel | .sphNeumann => 1
  | _ => 0

/-- [sf.cmath.*] itemdecl: number of trailing floating-point parameters. -/
def SfId.fpParams : SfId → Nat
  | .ellint3 => 3
  | .beta | .compEllint3 | .cylBesselI | .cylBesselJ | .cylBesselK | .cylNeumann
  | .ellint1 | .ellint2 => 2
  | _ => 1

/-- [sf.cmath.*] itemdecl: the three declarations of each function: the
placeholder form, the `f` form on `float`, and the `l` form on `long double`. -/
def SfId.decls (i : SfId) : List Decl :=
  let g : Decl := ⟨i.name, List.replicate i.unsignedParams (.fixed .unsignedInt) ++
    List.replicate i.fpParams .fp, .fp, false, false, .unmarked, i.label⟩
  [g, { g.instantiate .float with name := i.name ++ "f" },
   { g.instantiate .longDouble with name := i.name ++ "l" }]

-- the itemdecls of [sf.cmath.*] are exactly the special-function declarations
-- of the [cmath.syn] synopsis, in order
#guard SfId.all.flatMap SfId.decls == synopsis.filter (·.ref.startsWith "sf.cmath")
#guard SfId.all.length = 21

/-- [sf.cmath.general]/2: an argument value: a finite real, negative infinity
or positive infinity ("each function is defined for all finite values, for
negative infinity, and for positive infinity"). -/
inductive ExtReal (R : Type) where
  | negInf
  | fin (r : R)
  | posInf

section spec
variable {R : Type} [RealAnalysis R]

/-- [sf.cmath.*]/2: the domain condition `x ≥ c` on an argument. -/
def ExtReal.geC (c : Rat) : ExtReal R → Bool
  | .negInf => false
  | .fin r => decide ((rc c : R) ≤ r)
  | .posInf => true

/-- [sf.cmath.*]/2: the domain condition `x > c` on an argument. -/
def ExtReal.gtC (c : Rat) : ExtReal R → Bool
  | .negInf => false
  | .fin r => decide ((rc c : R) < r)
  | .posInf => true

/-- [sf.cmath.*]/2: the domain condition `|x| ≤ c` on an argument. -/
def ExtReal.absLeC (c : Rat) : ExtReal R → Bool
  | .fin r => decide (RealAnalysis.abs r ≤ (rc c : R))
  | _ => false

/-- [sf.cmath.*]/2: the domain that the *Returns* element "explicitly
specifies" (the "for …" clause of each formula), on the unsigned arguments
`ns` and the floating-point arguments `xs`; `true` where no domain is
specified ([sf.cmath.expint], [sf.cmath.hermite], [sf.cmath.riemann.zeta]) or
the argument count is wrong. -/
def SfId.inDomain : SfId → List Nat → List (ExtReal R) → Bool
  | .assocLaguerre, _, [x] => x.geC 0
  | .assocLegendre, _, [x] => x.absLeC 1
  | .beta, _, [x, y] => x.gtC 0 && y.gtC 0
  | .compEllint1, _, [k] => k.absLeC 1
  | .compEllint2, _, [k] => k.absLeC 1
  | .compEllint3, _, [k, _] => k.absLeC 1
  | .cylBesselI, _, [_, x] => x.geC 0
  | .cylBesselJ, _, [_, x] => x.geC 0
  | .cylBesselK, _, [_, x] => x.geC 0
  | .cylNeumann, _, [_, x] => x.geC 0
  | .ellint1, _, [k, _] => k.absLeC 1
  | .ellint2, _, [k, _] => k.absLeC 1
  | .ellint3, _, [k, _, _] => k.absLeC 1
  | .laguerre, _, [x] => x.geC 0
  | .legendre, _, [x] => x.absLeC 1
  | .sphBessel, _, [x] => x.geC 0
  | .sphLegendre, [l, m], _ => decide (m ≤ l)
  | .sphNeumann, _, [x] => x.geC 0
  | _, _, _ => true

/-- [sf.cmath.*]/3 (*Remarks*): the condition under which "the effect of
calling each of these functions is implementation-defined": `n >= 128` or
`m >= 128` for the associated Laguerre polynomials; `l >= 128`, `n >= 128` or
`nu >= 128` for the others that have such a remark. -/
def SfId.implDefinedArgs : SfId → List Nat → List (ExtReal R) → Bool
  | .assocLaguerre, [n, m], _ => decide (128 ≤ n) || decide (128 ≤ m)
  | .assocLegendre, [l, _], _ => decide (128 ≤ l)
  | .cylBesselI, _, [nu, _] => nu.geC 128
  | .cylBesselJ, _, [nu, _] => nu.geC 128
  | .cylBesselK, _, [nu, _] => nu.geC 128
  | .cylNeumann, _, [nu, _] => nu.geC 128
  | .hermite, [n], _ => decide (128 ≤ n)
  | .laguerre, [n], _ => decide (128 ≤ n)
  | .legendre, [l], _ => decide (128 ≤ l)
  | .sphBessel, [n], _ => decide (128 ≤ n)
  | .sphLegendre, [l, _], _ => decide (128 ≤ l)
  | .sphNeumann, [n], _ => decide (128 ≤ n)
  | _, _, _ => false

/-- [sf.cmath.*]/3: which functions carry an implementation-defined-effect
remark at all. -/
def SfId.hasImplDefinedRemark : SfId → Bool
  | .beta | .compEllint1 | .compEllint2 | .compEllint3 | .ellint1 | .ellint2 | .ellint3
  | .expint | .riemannZeta => false
  | _ => true

/-- [sf.cmath.*]/3: the behavior class of a call. -/
def SfId.behavior (i : SfId) (ns : List Nat) (xs : List (ExtReal R)) : BehaviorClass :=
  if i.implDefinedArgs ns xs then .implementationDefined else .defined

/-- [sf.cmath.*]/3: a function without the remark is never
implementation-defined. -/
theorem SfId.behavior_defined (i : SfId) (h : i.hasImplDefinedRemark = false)
    (ns : List Nat) (xs : List (ExtReal R)) : i.behavior ns xs = .defined := by
  cases i <;> simp_all [SfId.hasImplDefinedRemark, SfId.behavior, SfId.implDefinedArgs]

/-- [sf.cmath.*]/2 (*Returns*): the mathematical value at finite arguments:
the function of the subclause applied to the arguments in declaration order
(note `comp_ellint_3(k, nu)` returns `Π(ν, k)` and `ellint_3(k, nu, phi)`
returns `Π(ν, k, φ)`). `0` on a wrong argument count. -/
def SfId.value : SfId → List Nat → List R → R
  | .assocLaguerre, [n, m], [x] => assocLaguerreFn n m x
  | .assocLegendre, [l, m], [x] => assocLegendreFn l m x
  | .beta, [], [x, y] => betaFn x y
  | .compEllint1, [], [k] => compEllint1Fn k
  | .compEllint2, [], [k] => compEllint2Fn k
  | .compEllint3, [], [k, nu] => compEllint3Fn nu k
  | .cylBesselI, [], [nu, x] => cylBesselIFn nu x
  | .cylBesselJ, [], [nu, x] => cylBesselJFn nu x
  | .cylBesselK, [], [nu, x] => cylBesselKFn nu x
  | .cylNeumann, [], [nu, x] => cylNeumannFn nu x
  | .ellint1, [], [k, phi] => ellint1Fn k phi
  | .ellint2, [], [k, phi] => ellint2Fn k phi
  | .ellint3, [], [k, nu, phi] => ellint3Fn nu k phi
  | .expint, [], [x] => expintFn x
  | .hermite, [n], [x] => hermiteFn n x
  | .laguerre, [n], [x] => laguerreFn n x
  | .legendre, [l], [x] => legendreFn l x
  | .riemannZeta, [], [x] => riemannZetaFn x
  | .sphBessel, [n], [x] => sphBesselFn n x
  | .sphLegendre, [l, m], [theta] => sphLegendreFn l m theta
  | .sphNeumann, [n], [x] => sphNeumannFn n x
  | _, _, _ => rc 0

/-- [sf.cmath.*]/4 ("See also"): the cross-references between subclauses. -/
def SfId.seeAlso : SfId → List SfId
  | .compEllint1 => [.ellint1]
  | .compEllint2 => [.ellint2]
  | .compEllint3 => [.ellint3]
  | .cylBesselI => [.cylBesselJ]
  | .cylBesselK => [.cylBesselI, .cylBesselJ, .cylNeumann]
  | .cylNeumann => [.cylBesselJ]
  | .sphBessel => [.cylBesselJ]
  | .sphLegendre => [.assocLegendre]
  | .sphNeumann => [.cylNeumann]
  | _ => []

/-- [sf.cmath.*]/4: every "See also" names a function whose formula the
referring formula is written in terms of; in particular no function refers to
itself. -/
theorem SfId.seeAlso_irrefl (i : SfId) : i ∉ i.seeAlso := by cases i <;> decide

/-! ## [sf.cmath.general] -/

/-- [sf.cmath.general]/1: the facts about "the corresponding mathematical
function" that the paragraph appeals to and that lie outside the formulas:
where its value has a nonzero imaginary component, where it is not
mathematically defined, and its value on extended-real arguments. -/
structure SfMathFacts (R : Type) [RealAnalysis R] where
  /-- "the corresponding mathematical function value has a nonzero imaginary
  component". -/
  nonReal : SfId → List Nat → List (ExtReal R) → Prop
  /-- "the corresponding mathematical function is not mathematically
  defined". -/
  notDefined : SfId → List Nat → List (ExtReal R) → Prop
  /-- The function value, including at infinite arguments (footnote: "its
  limiting value exists and does not depend on the direction of approach"). -/
  extValue : SfId → List Nat → List (ExtReal R) → ExtReal R
  /-- Footnote (a): at finite arguments where the function is explicitly
  defined, real, and in its specified domain, the value is that of the
  *Returns* formula. -/
  extValue_finite : ∀ i ns (xs : List R),
    ns.length = i.unsignedParams → xs.length = i.fpParams →
    i.inDomain ns (xs.map .fin) = true →
    ¬ nonReal i ns (xs.map .fin) → ¬ notDefined i ns (xs.map .fin) →
    extValue i ns (xs.map .fin) = .fin (i.value ns xs)

/-- [sf.cmath.general]/1: "the function shall report a domain error for just
those argument values for which" the *Returns* element's explicit domain is
violated, or the mathematical value has a nonzero imaginary component, or the
mathematical function is not mathematically defined. -/
def SfMathFacts.mustReportDomainError (M : SfMathFacts R) (i : SfId) (ns : List Nat)
    (xs : List (ExtReal R)) : Prop :=
  i.inDomain ns xs = false ∨ M.nonReal i ns xs ∨ M.notDefined i ns xs

variable (fmt : FpFormat R)

/-- [sf.cmath.general]/2: the argument value denoted by a non-NaN
floating-point value. -/
def FpFormat.ext (x : fmt.F) : ExtReal R :=
  match fmt.classify x with
  | .infinite => if fmt.signbit x then .negInf else .posInf
  | _ => .fin (fmt.toReal x)

/-- [sf.cmath.general]/1: observable result of a call: the returned value and
whether a domain error was reported (C 7.12.2). -/
structure SfOutcome where
  /-- The value returned. -/
  value : fmt.F
  /-- Whether a domain error is reported. -/
  domainError : Bool

/-- [sf.cmath.general]/1: a returned value is an acceptable result for an
extended-real mathematical value. -/
def FpFormat.approxExt (v : ExtReal R) (r : fmt.F) : Prop :=
  match v with
  | .fin q => fmt.approx q r
  | .posInf => fmt.classify r = .infinite ∧ fmt.signbit r = false
  | .negInf => fmt.classify r = .infinite ∧ fmt.signbit r = true

/-- [sf.cmath.general]/1-2 with [sf.cmath.*]/1-3: conformance of an
implementation `impl` of special function `i` for the floating-point type
`fmt` (the placeholder overload for that type, or the `f`/`l` variant):
* /1 if any argument is a NaN, a NaN is returned and no domain error is
  reported;
* [sf.cmath.*]/3: otherwise, if the effect is implementation-defined for
  these arguments, nothing is required;
* /1 otherwise a domain error is reported for just the listed argument
  values;
* /2, *Effects*/*Returns*: otherwise — for all finite and infinite
  arguments — the function computes the mathematical value. -/
def SfConforms (M : SfMathFacts R) (i : SfId)
    (impl : List Nat → List fmt.F → SfOutcome fmt) : Prop :=
  ∀ (ns : List Nat) (xs : List fmt.F),
    ns.length = i.unsignedParams → xs.length = i.fpParams →
    ((xs.any fmt.isnan = true →
        fmt.isnan (impl ns xs).value = true ∧ (impl ns xs).domainError = false) ∧
     (xs.any fmt.isnan = false → i.implDefinedArgs ns (xs.map fmt.ext) = false →
        (((impl ns xs).domainError = true ↔
            M.mustReportDomainError i ns (xs.map fmt.ext)) ∧
         (¬ M.mustReportDomainError i ns (xs.map fmt.ext) →
            fmt.approxExt (M.extValue i ns (xs.map fmt.ext)) (impl ns xs).value))))

/-- [sf.cmath.general]/1: a conforming implementation never reports a domain
error for a NaN argument. -/
theorem SfConforms.nan_no_domain_error {M : SfMathFacts R} {i : SfId}
    {impl : List Nat → List fmt.F → SfOutcome fmt} (h : SfConforms fmt M i impl)
    (ns : List Nat) (xs : List fmt.F) (hn : ns.length = i.unsignedParams)
    (hx : xs.length = i.fpParams) (x : fmt.F) (hmem : x ∈ xs) (hnan : fmt.isnan x = true) :
    (impl ns xs).domainError = false :=
  ((h ns xs hn hx).1 (List.any_eq_true.mpr ⟨x, hmem, hnan⟩)).2

/-- [sf.cmath.general]/1: outside the implementation-defined range, a
conforming implementation reports a domain error whenever a non-NaN argument
tuple is outside the domain the *Returns* element specifies. -/
theorem SfConforms.domain_error_of_outside {M : SfMathFacts R} {i : SfId}
    {impl : List Nat → List fmt.F → SfOutcome fmt} (h : SfConforms fmt M i impl)
    (ns : List Nat) (xs : List fmt.F) (hn : ns.length = i.unsignedParams)
    (hx : xs.length = i.fpParams) (hnan : xs.any fmt.isnan = false)
    (hid : i.implDefinedArgs ns (xs.map fmt.ext) = false)
    (hd : i.inDomain ns (xs.map fmt.ext) = false) :
    (impl ns xs).domainError = true :=
  (((h ns xs hn hx).2 hnan hid).1).mpr (Or.inl hd)

end spec

end CppStd.Numerics.Part05
