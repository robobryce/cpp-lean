import CppStd.Core
import CppStd.Meta.Part04.Common

/-!
# [ratio] Compile-time rational arithmetic
-/

namespace CppStd.Meta.Part04

/-! ## [ratio.general] General -/

/-- [ratio.general]/1: the `ratio` class template exactly represents any
finite rational number with a numerator and denominator representable by
compile-time constants of type `intmax_t`; we take `intmax_t` to be the
64-bit signed integers. -/
def intmax : Int := 2 ^ 63 - 1

/-- Representability by `intmax_t` ([ratio.ratio]/1: the absolute value is
representable; this excludes the most negative value). -/
def Representable (n : Int) : Prop := n.natAbs ≤ intmax

/-- [ratio.general]/2: a template parameter named `R1` or `R2` denotes a
specialization `ratio<N, D>` of the `ratio` class template. -/
structure Ratio where
  /-- The numerator `N`. -/
  N : Int
  /-- The denominator `D`. -/
  D : Int
  deriving Repr, DecidableEq

/-- The gcd of the absolute values of `N` and `D` ([ratio.ratio]/2). -/
def Ratio.gcd (r : Ratio) : Nat := Int.gcd r.N r.D

/-- [ratio.ratio]/1: the program is ill-formed if `D` is zero or the absolute
value of either `N` or `D` is not representable by `intmax_t`. -/
def Ratio.WellFormed (r : Ratio) : Prop := r.D ≠ 0 ∧ Representable r.N ∧ Representable r.D

/-- `ratio<N, D>::num`: `sgn(N) * sgn(D) * abs(N) / gcd`. -/
def Ratio.num (r : Ratio) : Int :=
  (if r.N < 0 then -1 else 1) * (if r.D < 0 then -1 else 1) * ((r.N.natAbs / r.gcd : Nat) : Int)

/-- `ratio<N, D>::den`: `abs(D) / gcd`. -/
def Ratio.den (r : Ratio) : Int := ((r.D.natAbs / r.gcd : Nat) : Int)

/-- `ratio<N, D>::type` is `ratio<num, den>`. -/
def Ratio.type (r : Ratio) : Ratio := ⟨r.num, r.den⟩

theorem Ratio.gcd_pos (r : Ratio) (h : r.WellFormed) : 0 < r.gcd :=
  Int.gcd_pos_of_ne_zero_right r.N h.1

/-- [ratio.ratio]/2: `den` is positive for a well-formed `ratio`. -/
theorem Ratio.den_pos (r : Ratio) (h : r.WellFormed) : 0 < r.den := by
  exact Int.natCast_pos.mpr (Int.natAbs_div_gcd_pos_of_ne_zero_right r.N h.1)

/-- The absolute value of the numerator is `abs(N) / gcd`. -/
theorem Ratio.num_natAbs (r : Ratio) : r.num.natAbs = r.N.natAbs / r.gcd := by
  simp only [Ratio.num, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_ediv, Int.natAbs_ediv,
    Int.natCast_nonneg, true_or, ite_true]
  have hs : ∀ z : Int, (if z < 0 then -1 else 1).natAbs = 1 := by intro z; split <;> simp
  rw [hs, hs]; simp

/-- [ratio.ratio]/2: `num` and `den` are reduced: the gcd of their absolute
values is `1`. -/
theorem Ratio.num_den_coprime (r : Ratio) (h : r.WellFormed) :
    (r.num.natAbs).gcd (r.den.natAbs) = 1 := by
  have hn : r.num.natAbs = ((r.N.natAbs : Int) / r.gcd).natAbs := by
    rw [r.num_natAbs, ← Int.natCast_ediv, Int.natAbs_natCast]
  have hd : r.den.natAbs = ((r.D.natAbs : Int) / r.gcd).natAbs := by
    rw [Ratio.den, Int.natCast_ediv]
  have hg : Int.gcd (r.N.natAbs : Int) (r.D.natAbs : Int) = r.gcd := by
    simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Ratio.gcd]
  have hpos : 0 < Int.gcd (r.N.natAbs : Int) (r.D.natAbs : Int) := by
    rw [hg]; exact Ratio.gcd_pos r h
  rw [hn, hd, ← Int.gcd_eq_natAbs_gcd_natAbs, ← hg]
  exact Int.gcd_ediv_gcd_ediv_gcd hpos

/-- `ratio_equal<R1, R2>` ([ratio.comparison]/1). -/
def ratioEqual (r₁ r₂ : Ratio) : Bool := r₁.num == r₂.num && r₁.den == r₂.den

/-- `ratio_not_equal<R1, R2>` ([ratio.comparison]/2). -/
def ratioNotEqual (r₁ r₂ : Ratio) : Bool := !ratioEqual r₁ r₂

/-- `ratio_less<R1, R2>` ([ratio.comparison]/3): `R1::num * R2::den < R2::num * R1::den`. -/
def ratioLess (r₁ r₂ : Ratio) : Bool := decide (r₁.num * r₂.den < r₂.num * r₁.den)

/-- `ratio_less_equal<R1, R2>` ([ratio.comparison]/4). -/
def ratioLessEqual (r₁ r₂ : Ratio) : Bool := !ratioLess r₂ r₁

/-- `ratio_greater<R1, R2>` ([ratio.comparison]/5). -/
def ratioGreater (r₁ r₂ : Ratio) : Bool := ratioLess r₂ r₁

/-- `ratio_greater_equal<R1, R2>` ([ratio.comparison]/6). -/
def ratioGreaterEqual (r₁ r₂ : Ratio) : Bool := !ratioLess r₁ r₂

/-- The `_v` variable templates of [ratio.syn]. -/
def ratioEqualV (r₁ r₂ : Ratio) : Bool := ratioEqual r₁ r₂
def ratioNotEqualV (r₁ r₂ : Ratio) : Bool := ratioNotEqual r₁ r₂
def ratioLessV (r₁ r₂ : Ratio) : Bool := ratioLess r₁ r₂
def ratioLessEqualV (r₁ r₂ : Ratio) : Bool := ratioLessEqual r₁ r₂
def ratioGreaterV (r₁ r₂ : Ratio) : Bool := ratioGreater r₁ r₂
def ratioGreaterEqualV (r₁ r₂ : Ratio) : Bool := ratioGreaterEqual r₁ r₂

/-! ## [ratio.arithmetic] Arithmetic on `ratio`s -/

/-- The four arithmetic alias templates of [ratio.syn]. -/
inductive RatioArith where
  /-- `ratio_add`. -/
  | add
  /-- `ratio_subtract`. -/
  | subtract
  /-- `ratio_multiply`. -/
  | multiply
  /-- `ratio_divide`. -/
  | divide
  deriving Repr, DecidableEq

/-- [ratio.arithmetic] Table: `X` and `Y` (computed in the absence of arithmetic
overflow) for each alias template. -/
def ratioArithXY (op : RatioArith) (r₁ r₂ : Ratio) : Ratio :=
  match op with
  | .add => ⟨r₁.num * r₂.den + r₂.num * r₁.den, r₁.den * r₂.den⟩
  | .subtract => ⟨r₁.num * r₂.den - r₂.num * r₁.den, r₁.den * r₂.den⟩
  | .multiply => ⟨r₁.num * r₂.num, r₁.den * r₂.den⟩
  | .divide => ⟨r₁.num * r₂.den, r₁.den * r₂.num⟩

/-- `ratio_add<R1, R2>`: `ratio<U, V>` with `U = ratio<X, Y>::num`, `V = ratio<X, Y>::den`. -/
def ratioAdd (r₁ r₂ : Ratio) : Ratio := (ratioArithXY .add r₁ r₂).type

/-- `ratio_subtract<R1, R2>`. -/
def ratioSubtract (r₁ r₂ : Ratio) : Ratio := (ratioArithXY .subtract r₁ r₂).type

/-- `ratio_multiply<R1, R2>`. -/
def ratioMultiply (r₁ r₂ : Ratio) : Ratio := (ratioArithXY .multiply r₁ r₂).type

/-- `ratio_divide<R1, R2>`. -/
def ratioDivide (r₁ r₂ : Ratio) : Ratio := (ratioArithXY .divide r₁ r₂).type

/-- [ratio.arithmetic]/2: `U` and `V` must be representable by `intmax_t`,
otherwise the program is ill-formed. -/
def RatioArithWellFormed (op : RatioArith) (r₁ r₂ : Ratio) : Prop :=
  Representable (ratioArithXY op r₁ r₂).num ∧ Representable (ratioArithXY op r₁ r₂).den

/-- [ratio.arithmetic]/3: the static assertions of the example, checked by the
kernel: `1/3 + 1/6 == 1/2` and `1/3 * 3/2 == 1/2`. -/
example : (ratioAdd ⟨1, 3⟩ ⟨1, 6⟩).num = 1 := by decide
example : (ratioAdd ⟨1, 3⟩ ⟨1, 6⟩).den = 2 := by decide
example : (ratioMultiply ⟨1, 3⟩ ⟨3, 2⟩).num = 1 := by decide
example : (ratioMultiply ⟨1, 3⟩ ⟨3, 2⟩).den = 2 := by decide

/-! ## [ratio.si] SI types for `ratio` -/

/-- The SI `typedef-name`s of [ratio.syn]: each is `ratio<1, 10^k>` or
`ratio<10^k, 1>`. -/
def siRatio (name : String) : Option Ratio :=
  some <| if name = "quecto" then ⟨1, 10 ^ 30⟩
  else if name = "ronto" then ⟨1, 10 ^ 27⟩
  else if name = "yocto" then ⟨1, 10 ^ 24⟩
  else if name = "zepto" then ⟨1, 10 ^ 21⟩
  else if name = "atto" then ⟨1, 10 ^ 18⟩
  else if name = "femto" then ⟨1, 10 ^ 15⟩
  else if name = "pico" then ⟨1, 10 ^ 12⟩
  else if name = "nano" then ⟨1, 10 ^ 9⟩
  else if name = "micro" then ⟨1, 10 ^ 6⟩
  else if name = "milli" then ⟨1, 10 ^ 3⟩
  else if name = "centi" then ⟨1, 10 ^ 2⟩
  else if name = "deci" then ⟨1, 10⟩
  else if name = "deca" then ⟨10, 1⟩
  else if name = "hecto" then ⟨10 ^ 2, 1⟩
  else if name = "kilo" then ⟨10 ^ 3, 1⟩
  else if name = "mega" then ⟨10 ^ 6, 1⟩
  else if name = "giga" then ⟨10 ^ 9, 1⟩
  else if name = "tera" then ⟨10 ^ 12, 1⟩
  else if name = "peta" then ⟨10 ^ 15, 1⟩
  else if name = "exa" then ⟨10 ^ 18, 1⟩
  else if name = "zetta" then ⟨10 ^ 21, 1⟩
  else if name = "yotta" then ⟨10 ^ 24, 1⟩
  else if name = "ronna" then ⟨10 ^ 27, 1⟩
  else ⟨10 ^ 30, 1⟩

/-- [ratio.si]/1: a `typedef-name` is declared if both constants used in its
specification are representable by `intmax_t`. -/
def siDeclared (name : String) : Bool :=
  match siRatio name with
  | some r => r.N.natAbs ≤ intmax && r.D.natAbs ≤ intmax
  | none => false

/-- `nano` is `ratio<1, 1'000'000'000>`. -/
example : siRatio "nano" = some ⟨1, 10 ^ 9⟩ := by simp [siRatio]

/-- `exa` is `ratio<1'000'000'000'000'000'000, 1>`, the largest SI type whose
constant is representable in a 64-bit `intmax_t`; `zetta` is not declared. -/
example : siDeclared "exa" = true := by decide
example : siDeclared "zetta" = false := by decide

end CppStd.Meta.Part04
