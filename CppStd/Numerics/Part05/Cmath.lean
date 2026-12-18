import CppStd.Core

/-!
# [c.math] Mathematical functions for floating-point types: `<cmath>` synopsis

[cmath.syn]: the macros, the two typedefs and every function declaration of the
synopsis as data; the overload-generation rules of [cmath.syn]/2-4; and the
integer overloads of `abs` ([c.math.abs]/1-3).
-/

namespace CppStd.Numerics.Part05

/-! ## [cmath.syn] synopsis: macros and typedefs -/

/-- [cmath.syn] synopsis: what each `#define NAME see below` macro of `<cmath>`
stands for. The meaning of each is delegated to ISO C 7.12 ([cmath.syn]/1). -/
inductive MacroKind where
  /-- `HUGE_VAL`, `HUGE_VALF`, `HUGE_VALL`: a positive expression of the given
  type. -/
  | hugeVal (t : Fundamental)
  /-- `INFINITY`: a `float` constant expression. -/
  | infinity
  /-- `NAN`: a `float` quiet NaN. -/
  | nan
  /-- `FP_INFINITE`, `FP_NAN`, `FP_NORMAL`, `FP_SUBNORMAL`, `FP_ZERO`: the
  number classification macros. -/
  | classification
  /-- `FP_FAST_FMA`, `FP_FAST_FMAF`, `FP_FAST_FMAL`: optionally defined. -/
  | fastFma (t : Fundamental)
  /-- `FP_ILOGB0`, `FP_ILOGBNAN`: values returned by `ilogb`. -/
  | ilogb
  /-- `MATH_ERRNO`, `MATH_ERREXCEPT`. -/
  | errorMode
  /-- `math_errhandling`. -/
  | errHandling
  deriving Repr, DecidableEq

/-- [cmath.syn] synopsis: the eighteen macros, in synopsis order. -/
def macros : List (String × MacroKind) := [
  ("HUGE_VAL", .hugeVal .double), ("HUGE_VALF", .hugeVal .float),
  ("HUGE_VALL", .hugeVal .longDouble), ("INFINITY", .infinity), ("NAN", .nan),
  ("FP_INFINITE", .classification), ("FP_NAN", .classification),
  ("FP_NORMAL", .classification), ("FP_SUBNORMAL", .classification),
  ("FP_ZERO", .classification),
  ("FP_FAST_FMA", .fastFma .double), ("FP_FAST_FMAF", .fastFma .float),
  ("FP_FAST_FMAL", .fastFma .longDouble),
  ("FP_ILOGB0", .ilogb), ("FP_ILOGBNAN", .ilogb),
  ("MATH_ERRNO", .errorMode), ("MATH_ERREXCEPT", .errorMode),
  ("math_errhandling", .errHandling)]

#guard macros.length = 18
#guard (macros.map (·.1)).eraseDups.length = 18

/-- [c.math.fpclass]/1, [cmath.syn] synopsis: the five floating-point
categories named by the number classification macros. -/
inductive FpClass where
  | infinite | nan | normal | subnormal | zero
  deriving Repr, DecidableEq, Inhabited

/-- [cmath.syn] synopsis: the name of the classification macro of a category. -/
def FpClass.macroName : FpClass → String
  | .infinite => "FP_INFINITE" | .nan => "FP_NAN" | .normal => "FP_NORMAL"
  | .subnormal => "FP_SUBNORMAL" | .zero => "FP_ZERO"

/-- [cmath.syn] synopsis: all categories, in the order of their macros. -/
def FpClass.all : List FpClass := [.infinite, .nan, .normal, .subnormal, .zero]

#guard FpClass.all.all fun c => (macros.lookup c.macroName) == some .classification
#guard (macros.filter (·.2 == .classification)).map (·.1) == FpClass.all.map (·.macroName)

/-- [cmath.syn]/1: the entities the synopsis marks "see below" get their
meaning from ISO C `<math.h>` (C 7.12); what C leaves to the implementation is
this parameter structure, with the constraints C imposes as fields. -/
structure CMathImpl (I : Implementation) where
  /-- Value of each number classification macro. -/
  fpClassValue : FpClass → Int
  /-- C 7.12: the classification macros have distinct values. -/
  fpClassValue_inj : ∀ a b, fpClassValue a = fpClassValue b → a = b
  /-- C 7.12: they are `int` constant expressions. -/
  fpClassValue_int : ∀ c, I.representable .int (fpClassValue c)
  /-- `float_t`: a floating-point type at least as wide as `float`. -/
  floatT : Fundamental
  /-- `double_t`: a floating-point type at least as wide as `double`. -/
  doubleT : Fundamental
  floatT_fp : floatT.isFloatingPoint = true
  doubleT_fp : doubleT.isFloatingPoint = true
  /-- `FLT_EVAL_METHOD` (C 5.2.5.3.3), which determines the two typedefs. -/
  fltEvalMethod : Int
  /-- C 7.12: `FLT_EVAL_METHOD == 0` gives `float` and `double`. -/
  evalMethod0 : fltEvalMethod = 0 → floatT = .float ∧ doubleT = .double
  /-- C 7.12: `FLT_EVAL_METHOD == 1` gives `double` and `double`. -/
  evalMethod1 : fltEvalMethod = 1 → floatT = .double ∧ doubleT = .double
  /-- C 7.12: `FLT_EVAL_METHOD == 2` gives `long double` twice. -/
  evalMethod2 : fltEvalMethod = 2 → floatT = .longDouble ∧ doubleT = .longDouble
  /-- Whether each `FP_FAST_FMA*` macro is defined. -/
  fastFmaDefined : Fundamental → Bool
  /-- `FP_ILOGB0`. -/
  fpIlogb0 : Int
  /-- `FP_ILOGBNAN`. -/
  fpIlogbNaN : Int
  /-- C 7.12: `FP_ILOGB0` is `INT_MIN` or `-INT_MAX`. -/
  fpIlogb0_spec : fpIlogb0 = -(2 ^ (I.width .int - 1) : Int) ∨
    fpIlogb0 = -((2 ^ (I.width .int - 1) : Int) - 1)
  /-- C 7.12: `FP_ILOGBNAN` is `INT_MAX` or `INT_MIN`. -/
  fpIlogbNaN_spec : fpIlogbNaN = (2 ^ (I.width .int - 1) : Int) - 1 ∨
    fpIlogbNaN = -(2 ^ (I.width .int - 1) : Int)
  /-- `math_errhandling`. -/
  mathErrhandling : Int
  /-- C 7.12: `math_errhandling` is `MATH_ERRNO`, `MATH_ERREXCEPT`, or the
  bitwise OR of both. -/
  mathErrhandling_spec : mathErrhandling = 1 ∨ mathErrhandling = 2 ∨ mathErrhandling = 3

/-- [cmath.syn] synopsis, C 7.12: `MATH_ERRNO` expands to 1. -/
def mathErrno : Int := 1
/-- [cmath.syn] synopsis, C 7.12: `MATH_ERREXCEPT` expands to 2. -/
def mathErrexcept : Int := 2

/-- [cmath.syn] synopsis, C 7.12: whether an implementation reports math
errors through `errno`, i.e. `math_errhandling & MATH_ERRNO` is nonzero. -/
def CMathImpl.reportsViaErrno {I} (C : CMathImpl I) : Bool :=
  C.mathErrhandling % 2 == 1

/-- [cmath.syn] synopsis, C 7.12: whether math errors raise floating-point
exceptions, i.e. `math_errhandling & MATH_ERREXCEPT` is nonzero. -/
def CMathImpl.reportsViaExcept {I} (C : CMathImpl I) : Bool :=
  C.mathErrhandling / 2 % 2 == 1

/-- [cmath.syn] synopsis, C 7.12: at least one of the two reporting mechanisms
is in effect. -/
theorem CMathImpl.reports_some {I} (C : CMathImpl I) :
    C.reportsViaErrno = true ∨ C.reportsViaExcept = true := by
  unfold reportsViaErrno reportsViaExcept
  rcases C.mathErrhandling_spec with h | h | h <;> rw [h] <;> decide

/-! ## [cmath.syn] synopsis: function declarations -/

/-- [cmath.syn] synopsis: the types that occur in the function declarations.
`fp` is the placeholder *floating-point-type*. -/
inductive ParamTy where
  /-- The placeholder *floating-point-type* ([cmath.syn]/2). -/
  | fp
  /-- A fixed fundamental type. -/
  | fixed (t : Fundamental)
  /-- Pointer to a type (`int*`, *floating-point-type*`*`). -/
  | ptr (p : ParamTy)
  /-- `const char*`. -/
  | cstr
  deriving Repr, DecidableEq, Inhabited

/-- [cmath.syn] synopsis: the `// freestanding` and `// freestanding-deleted`
comments ([freestanding.item]). -/
inductive Freestanding where
  | unmarked | freestanding | freestandingDeleted
  deriving Repr, DecidableEq, Inhabited

/-- [cmath.syn] synopsis: one function declaration: name, parameter types,
return type, whether it is `constexpr`, whether it is `noexcept`, its
freestanding mark, and the subclause the synopsis comment points to
(`"cmath.syn"` when there is none). -/
structure Decl where
  name : String
  params : List ParamTy
  ret : ParamTy
  isConstexpr : Bool
  isNoexcept : Bool
  freestanding : Freestanding
  ref : String
  deriving Repr, DecidableEq, Inhabited

/-- [cmath.syn] synopsis, part 1 of 7 (declarations in synopsis order). -/
def synopsisPart1 : List Decl := [
  ⟨"acos", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"acosf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"acosl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"asin", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"asinf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"asinl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atan", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atanf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atanl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atan2", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atan2f", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atan2l", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"cos", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"cosf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"cosl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sin", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sinf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sinl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tan", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tanf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tanl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"acosh", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"acoshf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"acoshl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"asinh", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"asinhf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"asinhl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atanh", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atanhf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"atanhl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"cosh", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"coshf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"coshl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sinh", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sinhf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sinhl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tanh", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tanhf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tanhl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"exp", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩]

/-- [cmath.syn] synopsis, part 2 of 7 (declarations in synopsis order). -/
def synopsisPart2 : List Decl := [
  ⟨"expf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"expl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"exp2", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"exp2f", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"exp2l", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"expm1", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"expm1f", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"expm1l", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"frexp", [.fp, .ptr (.fixed .int)], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"frexpf", [.fixed .float, .ptr (.fixed .int)], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"frexpl", [.fixed .longDouble, .ptr (.fixed .int)], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ilogb", [.fp], .fixed .int, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ilogbf", [.fixed .float], .fixed .int, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ilogbl", [.fixed .longDouble], .fixed .int, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ldexp", [.fp, .fixed .int], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ldexpf", [.fixed .float, .fixed .int], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ldexpl", [.fixed .longDouble, .fixed .int], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"logf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"logl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log10", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log10f", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log10l", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log1p", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log1pf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log1pl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log2", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log2f", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"log2l", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"logb", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"logbf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"logbl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"modf", [.fp, .ptr .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"modff", [.fixed .float, .ptr (.fixed .float)], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"modfl", [.fixed .longDouble, .ptr (.fixed .longDouble)], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"scalbn", [.fp, .fixed .int], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"scalbnf", [.fixed .float, .fixed .int], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"scalbnl", [.fixed .longDouble, .fixed .int], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"scalbln", [.fp, .fixed .long], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"scalblnf", [.fixed .float, .fixed .long], .fixed .float, true, false, .unmarked, "cmath.syn"⟩]

/-- [cmath.syn] synopsis, part 3 of 7 (declarations in synopsis order). -/
def synopsisPart3 : List Decl := [
  ⟨"scalblnl", [.fixed .longDouble, .fixed .long], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"cbrt", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"cbrtf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"cbrtl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"abs", [.fixed .int], .fixed .int, true, false, .freestanding, "c.math.abs"⟩,
  ⟨"abs", [.fixed .long], .fixed .long, true, false, .freestanding, "c.math.abs"⟩,
  ⟨"abs", [.fixed .longLong], .fixed .longLong, true, false, .freestanding, "c.math.abs"⟩,
  ⟨"abs", [.fp], .fp, true, false, .freestandingDeleted, "c.math.abs"⟩,
  ⟨"fabs", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fabsf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fabsl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"hypot", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"hypotf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"hypotl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"hypot", [.fp, .fp, .fp], .fp, true, false, .unmarked, "c.math.hypot3"⟩,
  ⟨"pow", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"powf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"powl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sqrt", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sqrtf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"sqrtl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"erf", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"erff", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"erfl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"erfc", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"erfcf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"erfcl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"lgamma", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"lgammaf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"lgammal", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tgamma", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tgammaf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"tgammal", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ceil", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ceilf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"ceill", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"floor", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"floorf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"floorl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nearbyint", [.fp], .fp, false, false, .unmarked, "cmath.syn"⟩]

/-- [cmath.syn] synopsis, part 4 of 7 (declarations in synopsis order). -/
def synopsisPart4 : List Decl := [
  ⟨"nearbyintf", [.fixed .float], .fixed .float, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"nearbyintl", [.fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"rint", [.fp], .fp, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"rintf", [.fixed .float], .fixed .float, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"rintl", [.fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"lrint", [.fp], .fixed .long, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"lrintf", [.fixed .float], .fixed .long, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"lrintl", [.fixed .longDouble], .fixed .long, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"llrint", [.fp], .fixed .longLong, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"llrintf", [.fixed .float], .fixed .longLong, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"llrintl", [.fixed .longDouble], .fixed .longLong, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"round", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"roundf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"roundl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"lround", [.fp], .fixed .long, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"lroundf", [.fixed .float], .fixed .long, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"lroundl", [.fixed .longDouble], .fixed .long, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"llround", [.fp], .fixed .longLong, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"llroundf", [.fixed .float], .fixed .longLong, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"llroundl", [.fixed .longDouble], .fixed .longLong, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"trunc", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"truncf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"truncl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmod", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmodf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmodl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"remainder", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"remainderf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"remainderl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"remquo", [.fp, .fp, .ptr (.fixed .int)], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"remquof", [.fixed .float, .fixed .float, .ptr (.fixed .int)], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"remquol", [.fixed .longDouble, .fixed .longDouble, .ptr (.fixed .int)], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"copysign", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"copysignf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"copysignl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nan", [.cstr], .fixed .double, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"nanf", [.cstr], .fixed .float, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"nanl", [.cstr], .fixed .longDouble, false, false, .unmarked, "cmath.syn"⟩,
  ⟨"nextafter", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nextafterf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩]

/-- [cmath.syn] synopsis, part 5 of 7 (declarations in synopsis order). -/
def synopsisPart5 : List Decl := [
  ⟨"nextafterl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nexttoward", [.fp, .fixed .longDouble], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nexttowardf", [.fixed .float, .fixed .longDouble], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nexttowardl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nextup", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nextupf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nextupl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nextdown", [.fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nextdownf", [.fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"nextdownl", [.fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fdim", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fdimf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fdiml", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmax", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmaxf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmaxl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmin", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fminf", [.fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fminl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmaximum", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmaximum_num", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fminimum", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fminimum_num", [.fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fma", [.fp, .fp, .fp], .fp, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmaf", [.fixed .float, .fixed .float, .fixed .float], .fixed .float, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"fmal", [.fixed .longDouble, .fixed .longDouble, .fixed .longDouble], .fixed .longDouble, true, false, .unmarked, "cmath.syn"⟩,
  ⟨"lerp", [.fp, .fp, .fp], .fp, true, true, .unmarked, "c.math.lerp"⟩,
  ⟨"fpclassify", [.fp], .fixed .int, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"isfinite", [.fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"isinf", [.fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"isnan", [.fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"isnormal", [.fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"signbit", [.fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"isgreater", [.fp, .fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"isgreaterequal", [.fp, .fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"isless", [.fp, .fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"islessequal", [.fp, .fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"islessgreater", [.fp, .fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"isunordered", [.fp, .fp], .fixed .bool, true, false, .unmarked, "c.math.fpclass"⟩,
  ⟨"assoc_laguerre", [.fixed .unsignedInt, .fixed .unsignedInt, .fp], .fp, false, false, .unmarked, "sf.cmath.assoc.laguerre"⟩]

/-- [cmath.syn] synopsis, part 6 of 7 (declarations in synopsis order). -/
def synopsisPart6 : List Decl := [
  ⟨"assoc_laguerref", [.fixed .unsignedInt, .fixed .unsignedInt, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.assoc.laguerre"⟩,
  ⟨"assoc_laguerrel", [.fixed .unsignedInt, .fixed .unsignedInt, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.assoc.laguerre"⟩,
  ⟨"assoc_legendre", [.fixed .unsignedInt, .fixed .unsignedInt, .fp], .fp, false, false, .unmarked, "sf.cmath.assoc.legendre"⟩,
  ⟨"assoc_legendref", [.fixed .unsignedInt, .fixed .unsignedInt, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.assoc.legendre"⟩,
  ⟨"assoc_legendrel", [.fixed .unsignedInt, .fixed .unsignedInt, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.assoc.legendre"⟩,
  ⟨"beta", [.fp, .fp], .fp, false, false, .unmarked, "sf.cmath.beta"⟩,
  ⟨"betaf", [.fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.beta"⟩,
  ⟨"betal", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.beta"⟩,
  ⟨"comp_ellint_1", [.fp], .fp, false, false, .unmarked, "sf.cmath.comp.ellint.1"⟩,
  ⟨"comp_ellint_1f", [.fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.comp.ellint.1"⟩,
  ⟨"comp_ellint_1l", [.fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.comp.ellint.1"⟩,
  ⟨"comp_ellint_2", [.fp], .fp, false, false, .unmarked, "sf.cmath.comp.ellint.2"⟩,
  ⟨"comp_ellint_2f", [.fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.comp.ellint.2"⟩,
  ⟨"comp_ellint_2l", [.fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.comp.ellint.2"⟩,
  ⟨"comp_ellint_3", [.fp, .fp], .fp, false, false, .unmarked, "sf.cmath.comp.ellint.3"⟩,
  ⟨"comp_ellint_3f", [.fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.comp.ellint.3"⟩,
  ⟨"comp_ellint_3l", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.comp.ellint.3"⟩,
  ⟨"cyl_bessel_i", [.fp, .fp], .fp, false, false, .unmarked, "sf.cmath.cyl.bessel.i"⟩,
  ⟨"cyl_bessel_if", [.fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.cyl.bessel.i"⟩,
  ⟨"cyl_bessel_il", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.cyl.bessel.i"⟩,
  ⟨"cyl_bessel_j", [.fp, .fp], .fp, false, false, .unmarked, "sf.cmath.cyl.bessel.j"⟩,
  ⟨"cyl_bessel_jf", [.fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.cyl.bessel.j"⟩,
  ⟨"cyl_bessel_jl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.cyl.bessel.j"⟩,
  ⟨"cyl_bessel_k", [.fp, .fp], .fp, false, false, .unmarked, "sf.cmath.cyl.bessel.k"⟩,
  ⟨"cyl_bessel_kf", [.fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.cyl.bessel.k"⟩,
  ⟨"cyl_bessel_kl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.cyl.bessel.k"⟩,
  ⟨"cyl_neumann", [.fp, .fp], .fp, false, false, .unmarked, "sf.cmath.cyl.neumann"⟩,
  ⟨"cyl_neumannf", [.fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.cyl.neumann"⟩,
  ⟨"cyl_neumannl", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.cyl.neumann"⟩,
  ⟨"ellint_1", [.fp, .fp], .fp, false, false, .unmarked, "sf.cmath.ellint.1"⟩,
  ⟨"ellint_1f", [.fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.ellint.1"⟩,
  ⟨"ellint_1l", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.ellint.1"⟩,
  ⟨"ellint_2", [.fp, .fp], .fp, false, false, .unmarked, "sf.cmath.ellint.2"⟩,
  ⟨"ellint_2f", [.fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.ellint.2"⟩,
  ⟨"ellint_2l", [.fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.ellint.2"⟩,
  ⟨"ellint_3", [.fp, .fp, .fp], .fp, false, false, .unmarked, "sf.cmath.ellint.3"⟩,
  ⟨"ellint_3f", [.fixed .float, .fixed .float, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.ellint.3"⟩,
  ⟨"ellint_3l", [.fixed .longDouble, .fixed .longDouble, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.ellint.3"⟩,
  ⟨"expint", [.fp], .fp, false, false, .unmarked, "sf.cmath.expint"⟩,
  ⟨"expintf", [.fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.expint"⟩]

/-- [cmath.syn] synopsis, part 7 of 7 (declarations in synopsis order). -/
def synopsisPart7 : List Decl := [
  ⟨"expintl", [.fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.expint"⟩,
  ⟨"hermite", [.fixed .unsignedInt, .fp], .fp, false, false, .unmarked, "sf.cmath.hermite"⟩,
  ⟨"hermitef", [.fixed .unsignedInt, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.hermite"⟩,
  ⟨"hermitel", [.fixed .unsignedInt, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.hermite"⟩,
  ⟨"laguerre", [.fixed .unsignedInt, .fp], .fp, false, false, .unmarked, "sf.cmath.laguerre"⟩,
  ⟨"laguerref", [.fixed .unsignedInt, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.laguerre"⟩,
  ⟨"laguerrel", [.fixed .unsignedInt, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.laguerre"⟩,
  ⟨"legendre", [.fixed .unsignedInt, .fp], .fp, false, false, .unmarked, "sf.cmath.legendre"⟩,
  ⟨"legendref", [.fixed .unsignedInt, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.legendre"⟩,
  ⟨"legendrel", [.fixed .unsignedInt, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.legendre"⟩,
  ⟨"riemann_zeta", [.fp], .fp, false, false, .unmarked, "sf.cmath.riemann.zeta"⟩,
  ⟨"riemann_zetaf", [.fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.riemann.zeta"⟩,
  ⟨"riemann_zetal", [.fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.riemann.zeta"⟩,
  ⟨"sph_bessel", [.fixed .unsignedInt, .fp], .fp, false, false, .unmarked, "sf.cmath.sph.bessel"⟩,
  ⟨"sph_besself", [.fixed .unsignedInt, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.sph.bessel"⟩,
  ⟨"sph_bessell", [.fixed .unsignedInt, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.sph.bessel"⟩,
  ⟨"sph_legendre", [.fixed .unsignedInt, .fixed .unsignedInt, .fp], .fp, false, false, .unmarked, "sf.cmath.sph.legendre"⟩,
  ⟨"sph_legendref", [.fixed .unsignedInt, .fixed .unsignedInt, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.sph.legendre"⟩,
  ⟨"sph_legendrel", [.fixed .unsignedInt, .fixed .unsignedInt, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.sph.legendre"⟩,
  ⟨"sph_neumann", [.fixed .unsignedInt, .fp], .fp, false, false, .unmarked, "sf.cmath.sph.neumann"⟩,
  ⟨"sph_neumannf", [.fixed .unsignedInt, .fixed .float], .fixed .float, false, false, .unmarked, "sf.cmath.sph.neumann"⟩,
  ⟨"sph_neumannl", [.fixed .unsignedInt, .fixed .longDouble], .fixed .longDouble, false, false, .unmarked, "sf.cmath.sph.neumann"⟩]

/-- [cmath.syn] every function declaration of the `<cmath>` synopsis, in order. -/
def synopsis : List Decl :=
  synopsisPart1 ++ synopsisPart2 ++ synopsisPart3 ++ synopsisPart4 ++ synopsisPart5 ++ synopsisPart6 ++ synopsisPart7

#guard synopsis.length = 262

/-- [cmath.syn] synopsis: the two typedef names. -/
def typedefNames : List String := ["float_t", "double_t"]

/-- [cmath.syn]/1: the declarations that are *additions* to the subset of C's
`<math.h>`: the three-dimensional hypotenuse ([c.math.hypot3]), linear
interpolation ([c.math.lerp]) and the mathematical special functions
([sf.cmath]). -/
def Decl.isCppAddition (d : Decl) : Bool :=
  d.ref == "c.math.hypot3" || d.ref == "c.math.lerp" || d.ref.startsWith "sf.cmath"

/-- [cmath.syn]/1: the declarations whose contents and meaning are those of
the C standard library header `<math.h>`. -/
def fromC : List Decl := synopsis.filter (!·.isCppAddition)

/-- [cmath.syn]/1: the additions. -/
def cppAdditions : List Decl := synopsis.filter (·.isCppAddition)

#guard cppAdditions.length = 1 + 1 + 21 * 3
#guard fromC.length + cppAdditions.length = synopsis.length
#guard (cppAdditions.filter (·.ref == "c.math.hypot3")).map (·.params.length) = [3]

/-- [cmath.syn]/1: "only the declarations shown in the synopsis above are
present": a set of declarations provided by an implementation's `<cmath>`
(before the overload generation of paragraphs 2-3) conforms when it is exactly
the synopsis. -/
def PresentDeclarations (provided : Decl → Prop) : Prop :=
  ∀ d, provided d ↔ d ∈ synopsis

/-! ## [cmath.syn]/2: one overload per floating-point type -/

/-- [cmath.syn]/2: whether a type mentions the placeholder. -/
def ParamTy.mentionsFp : ParamTy → Bool
  | .fp => true
  | .ptr p => p.mentionsFp
  | _ => false

/-- [cmath.syn]/2, /3: "a function with at least one parameter of type
*floating-point-type*". (A pointer to the placeholder, as in `modf`, is not a
parameter *of* that type.) -/
def Decl.hasFpParam (d : Decl) : Bool := d.params.any (· == .fp)

/-- [cmath.syn]/2: replace every use of the placeholder by `T`. -/
def ParamTy.subst (T : Fundamental) : ParamTy → ParamTy
  | .fp => .fixed T
  | .ptr p => .ptr (p.subst T)
  | t => t

/-- [cmath.syn]/2: the overload of `d` for the cv-unqualified floating-point
type `T`: "all uses of *floating-point-type* in the function signature are
replaced with that floating-point type". -/
def Decl.instantiate (d : Decl) (T : Fundamental) : Decl :=
  { d with params := d.params.map (·.subst T), ret := d.ret.subst T }

/-- [cmath.syn]/2: the overloads the implementation provides for `d`, given
the list of all cv-unqualified floating-point types ([basic.fundamental]) of
the implementation: one per type when `d` has a placeholder parameter,
otherwise just `d`. -/
def Decl.overloads (fpTypes : List Fundamental) (d : Decl) : List Decl :=
  if d.hasFpParam then fpTypes.map d.instantiate else [d]

/-- [cmath.syn]/2: the whole overload set generated from the synopsis. -/
def overloadSet (fpTypes : List Fundamental) : List Decl :=
  synopsis.flatMap (Decl.overloads fpTypes)

/-- [cmath.syn]/2: substitution leaves no placeholder behind. -/
theorem ParamTy.subst_mentionsFp (T : Fundamental) (p : ParamTy) :
    (p.subst T).mentionsFp = false := by
  induction p with
  | fp => rfl
  | fixed t => rfl
  | ptr p ih => simpa [ParamTy.subst, ParamTy.mentionsFp] using ih
  | cstr => rfl

/-- [cmath.syn]/2: an instantiated overload has no placeholder in its
parameters or return type. -/
theorem Decl.instantiate_concrete (d : Decl) (T : Fundamental) :
    (d.instantiate T).ret.mentionsFp = false ∧
    ∀ p ∈ (d.instantiate T).params, p.mentionsFp = false := by
  refine ⟨ParamTy.subst_mentionsFp T d.ret, ?_⟩
  intro p hp
  simp only [Decl.instantiate, List.mem_map] at hp
  obtain ⟨q, _, rfl⟩ := hp
  exact ParamTy.subst_mentionsFp T q

/-- [cmath.syn]/2: there are exactly as many overloads as floating-point
types. -/
theorem Decl.overloads_length (fpTypes : List Fundamental) (d : Decl)
    (h : d.hasFpParam = true) : (d.overloads fpTypes).length = fpTypes.length := by
  simp [Decl.overloads, h]

/-- [cmath.syn] synopsis: the standard floating-point types
([basic.fundamental]/12). -/
def standardFpTypes : List Fundamental := [.float, .double, .longDouble]

-- The `f`- and `l`-suffixed C functions of the synopsis have the signature of
-- the `float` and `long double` instantiations of the generic declaration.
#guard synopsis.all fun d =>
  !(d.hasFpParam && d.ref != "c.math.fpclass" && d.name != "abs" && d.name != "lerp" &&
    !(d.name == "hypot" && d.params.length == 3) &&
    !["fmaximum", "fmaximum_num", "fminimum", "fminimum_num"].contains d.name) ||
  (synopsis.contains { d.instantiate .float with name := d.name ++ "f" } &&
   synopsis.contains { d.instantiate .longDouble with name := d.name ++ "l" })

#guard (overloadSet standardFpTypes).length = 262 + 2 * (synopsis.filter (·.hasFpParam)).length
-- every special function is not constexpr; `lerp` is the only `noexcept` one
#guard synopsis.all fun d => !d.ref.startsWith "sf.cmath" || !d.isConstexpr
#guard (synopsis.filter (·.isNoexcept)).map (·.name) = ["lerp"]
#guard ((synopsis.filter (!·.isConstexpr)).map (·.name)).take 15 =
  ["nearbyint", "nearbyintf", "nearbyintl", "rint", "rintf", "rintl", "lrint", "lrintf",
   "lrintl", "llrint", "llrintf", "llrintl", "nan", "nanf", "nanl"]

/-! ## [cmath.syn]/3: additional overloads for arithmetic arguments -/

/-- [conv.rank]/2 (owned by [conv.rank]): the floating-point conversion rank
relation and subrank of the implementation's floating-point types. The rank
order is a preorder that need not be total: two types whose value sets are
unordered have unordered ranks. -/
structure FpRank where
  /-- `rankLe a b`: the rank of `a` is less than or equal to the rank of `b`. -/
  rankLe : Fundamental → Fundamental → Bool
  /-- [conv.rank]/2: subrank among types of equal rank. -/
  subrank : Fundamental → Nat
  rankLe_refl : ∀ a, rankLe a a = true
  rankLe_trans : ∀ a b c, rankLe a b = true → rankLe b c = true → rankLe a c = true
  /-- [conv.rank]/2: `long double` ≥ `double` ≥ `float`. -/
  float_le_double : rankLe .float .double = true
  double_le_longDouble : rankLe .double .longDouble = true

/-- [cmath.syn]/3: "arguments of integer type are considered to have the same
floating-point conversion rank as `double`"; the type whose rank an argument
type contributes. -/
def rankType (t : Fundamental) : Fundamental :=
  if t.isFloatingPoint then t else .double

/-- [cmath.syn]/3: `T` has rank and subrank at least those of `U`: its rank is
strictly greater, or the ranks are equal and its subrank is not smaller. -/
def FpRank.dominates (R : FpRank) (T U : Fundamental) : Bool :=
  R.rankLe U T && (!R.rankLe T U || R.subrank U ≤ R.subrank T)

/-- [cmath.syn]/3: the floating-point type "with the greatest floating-point
conversion rank and greatest floating-point conversion subrank among the types
of all such arguments", if one exists. Integer arguments contribute `double`
(they are cast to `double` when nothing outranks it). -/
def FpRank.greatest (R : FpRank) (argTypes : List Fundamental) : Option Fundamental :=
  let cands := argTypes.map rankType
  cands.find? fun T => cands.all fun U => R.dominates T U

/-- [cmath.syn]/3: a result of `greatest` dominates the type of every
argument. -/
theorem FpRank.greatest_dominates (R : FpRank) (args : List Fundamental) (T : Fundamental)
    (h : R.greatest args = some T) : ∀ U ∈ args, R.dominates T (rankType U) = true := by
  intro U hU
  have h' := List.find?_some h
  simp only [List.all_eq_true, List.mem_map] at h'
  exact h' _ ⟨U, hU, rfl⟩

/-- [cmath.syn]/3: a result of `greatest` is the (rank) type of one of the
arguments. -/
theorem FpRank.greatest_mem (R : FpRank) (args : List Fundamental) (T : Fundamental)
    (h : R.greatest args = some T) : ∃ U ∈ args, rankType U = T := by
  have h' := List.mem_of_find?_eq_some h
  simpa [List.mem_map] using h'

/-- [cmath.syn]/3: the greatest type is unique up to rank and subrank: two
types that each dominate the other have equal rank and equal subrank. -/
theorem FpRank.dominates_antisymm (R : FpRank) (T U : Fundamental)
    (h₁ : R.dominates T U = true) (h₂ : R.dominates U T = true) :
    R.rankLe T U = true ∧ R.rankLe U T = true ∧ R.subrank T = R.subrank U := by
  simp only [FpRank.dominates, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h₁ h₂
  obtain ⟨a, b⟩ := h₁
  obtain ⟨c, d⟩ := h₂
  refine ⟨c, a, ?_⟩
  rcases b with b | b
  · rw [b] at c; cases c
  · rcases d with d | d
    · rw [d] at a; cases a
    · omega

/-- [cmath.syn]/3: outcome of overload resolution among the overloads the
implementation provides for one synopsis declaration. -/
inductive CallResolution where
  /-- The selected overload; every argument corresponding to a placeholder
  parameter is effectively cast to the placeholder's replacement. -/
  | selected (overload : Decl) (castTo : Fundamental)
  /-- "overload resolution does not result in a usable candidate
  ([over.match.general]) from the overloads provided by the implementation". -/
  | noUsableCandidate
  /-- The paragraph does not apply: the function is `abs`, has no placeholder
  parameter, or some argument for a placeholder parameter is not of arithmetic
  type. -/
  | notApplicable
  deriving Repr, DecidableEq

/-- [cmath.syn]/3: the arguments corresponding to placeholder parameters. -/
def Decl.fpArgs (d : Decl) (argTypes : List Fundamental) : List Fundamental :=
  (d.params.zip argTypes).filterMap fun (p, a) => if p == .fp then some a else none

/-- [cmath.syn]/3: for a function other than `abs` with a placeholder
parameter, called with arithmetic arguments in every placeholder position:
the overload for the greatest-ranked type is chosen and the arguments are
cast to it; if no greatest type exists there is no usable candidate. -/
def Decl.resolve (R : FpRank) (d : Decl) (argTypes : List Fundamental) : CallResolution :=
  if !d.hasFpParam || d.name == "abs" || argTypes.length != d.params.length ||
      !(d.fpArgs argTypes).all Fundamental.isArithmetic then .notApplicable
  else match R.greatest (d.fpArgs argTypes) with
    | some T => .selected (d.instantiate T) T
    | none => .noUsableCandidate

/-- [cmath.syn]/3: a selected overload is the paragraph-2 overload for a
floating-point type, provided the placeholder arguments are arithmetic. -/
theorem Decl.resolve_selected (R : FpRank) (d : Decl) (args : List Fundamental)
    (o : Decl) (T : Fundamental) (h : d.resolve R args = .selected o T) :
    o = d.instantiate T ∧ T.isFloatingPoint = true := by
  unfold Decl.resolve at h
  split at h
  · cases h
  · split at h
    · rename_i T' hg
      cases h
      refine ⟨rfl, ?_⟩
      obtain ⟨U, _, rfl⟩ := R.greatest_mem _ _ hg
      unfold rankType
      split <;> first | assumption | rfl
    · cases h

/-- [conv.rank]/2: position of the standard floating-point types in the
example rank order. -/
def stdRankIdx : Fundamental → Option Nat
  | .float => some 0 | .double => some 1 | .longDouble => some 2 | _ => none

/-- [conv.rank]/2: an example rank structure: the three standard types in
increasing rank, each other type comparable only to itself (as for an extended
floating-point type whose value set is unordered with the standard ones). -/
def exampleRank : FpRank where
  rankLe a b :=
    match stdRankIdx a, stdRankIdx b with
    | some x, some y => x ≤ y
    | none, none => a == b
    | _, _ => false
  subrank _ := 0
  rankLe_refl a := by
    cases h : stdRankIdx a <;> simp
  rankLe_trans a b c := by
    cases ha : stdRankIdx a <;> cases hb : stdRankIdx b <;> cases hc : stdRankIdx c <;>
      simp
    · intro h₁ h₂; rw [h₁, h₂]
    · intro h₁ h₂; omega
  float_le_double := by decide
  double_le_longDouble := by decide

/-- [cmath.syn] synopsis: look a declaration up by name and arity. -/
def findDecl (name : String) (arity : Nat) : Option Decl :=
  synopsis.find? fun d => d.name == name && d.params.length == arity

-- `pow(int, float)` casts both to `double`; `pow(float, long double)` to
-- `long double`; `pow(float, float)` stays `float`.
#guard (findDecl "pow" 2).map (·.resolve exampleRank [.int, .float]) =
  (findDecl "pow" 2).map fun d => .selected (d.instantiate .double) .double
#guard (findDecl "pow" 2).map (·.resolve exampleRank [.float, .longDouble]) =
  (findDecl "pow" 2).map fun d => .selected (d.instantiate .longDouble) .longDouble
#guard (findDecl "pow" 2).map (·.resolve exampleRank [.float, .float]) =
  (findDecl "pow" 2).map fun d => .selected (d.instantiate .float) .float
-- unordered ranks: no usable candidate
#guard (findDecl "pow" 2).map (·.resolve exampleRank [.extFloat 0, .longDouble]) =
  some .noUsableCandidate
-- `abs` is excluded
#guard (findDecl "abs" 1).map (·.resolve exampleRank [.int]) = some .notApplicable
-- only the placeholder positions take part: `ldexp(float, int)` stays `float`
#guard (findDecl "ldexp" 2).map (·.resolve exampleRank [.float, .long]) =
  (findDecl "ldexp" 2).map fun d => .selected (d.instantiate .float) .float

/-! ## [cmath.syn]/4: `nexttoward` -/

/-- [basic.extended.fp] (owned there): extended floating-point types. -/
def isExtendedFp : Fundamental → Bool
  | .extFloat _ => true
  | _ => false

/-- [cmath.syn]/4: "An invocation of `nexttoward` is ill-formed if the
argument corresponding to the *floating-point-type* parameter has extended
floating-point type." -/
def nexttowardInvocation (firstArg : Fundamental) : Conformance :=
  if isExtendedFp firstArg then .illFormed else .wellFormed

#guard nexttowardInvocation (.extFloat 3) = .illFormed
#guard nexttowardInvocation .double = .wellFormed
#guard nexttowardInvocation .int = .wellFormed
-- the placeholder parameter of `nexttoward` is its first parameter
#guard (findDecl "nexttoward" 2).map (·.params) = some [.fp, .fixed .longDouble]

/-! ## [c.math.abs]: integer overloads -/

/-- [c.math.abs]/1 (note): the headers that declare the functions of
[c.math.abs]. -/
def absHeaders : List String := ["cstdlib", "cmath"]

/-- [c.math.abs] synopsis: the three integer overloads of `abs`, with the C
function each has the semantics of ([c.math.abs]/2). -/
def absIntOverloads : List (Fundamental × String) :=
  [(.int, "abs"), (.long, "labs"), (.longLong, "llabs")]

#guard absIntOverloads.all fun (t, _) =>
  synopsis.contains ⟨"abs", [.fixed t], .fixed t, true, false, .freestanding, "c.math.abs"⟩

/-- [c.math.abs]/2: result of evaluating an integer `abs`. -/
inductive AbsResult where
  /-- The absolute value. -/
  | value (v : Int)
  /-- C 7.24.7.1: "If the result cannot be represented, the behavior is
  undefined." -/
  | undefinedBehavior
  deriving Repr, DecidableEq

/-- [c.math.abs]/2: `abs`, `labs`, `llabs` semantics from C 7.24.7.1 for the
overload on type `t`: the absolute value of `j`, undefined behavior if that
value is not representable in `t`. -/
def absInt (I : Implementation) (t : Fundamental) (j : Int) : AbsResult :=
  if I.representable t (Int.natAbs j : Int) then .value (Int.natAbs j) else .undefinedBehavior

/-- [c.math.abs]/2: the behavior class of a call. -/
def AbsResult.behavior : AbsResult → BehaviorClass
  | .value _ => .defined
  | .undefinedBehavior => .undefined

/-- [c.math.abs]/2: a defined result is non-negative, has magnitude `|j|` and
is idempotent under `abs`. -/
theorem absInt_value (I : Implementation) (t : Fundamental) (j v : Int)
    (h : absInt I t j = .value v) : 0 ≤ v ∧ (v = j ∨ v = -j) ∧ absInt I t v = .value v := by
  unfold absInt at h
  split at h
  · rename_i hr
    cases h
    refine ⟨by omega, by omega, ?_⟩
    unfold absInt
    have : ((Int.natAbs (Int.natAbs j : Int) : Nat) : Int) = (Int.natAbs j : Int) := by omega
    simp only [this]; simp [hr]
  · cases h

/-- [c.math.abs]/2: for a signed type of width `N`, the only argument in range
with undefined behavior is the most negative value `-2^(N-1)`. -/
theorem absInt_undefined_iff (I : Implementation) (t : Fundamental)
    (ht : t = .int ∨ t = .long ∨ t = .longLong) (j : Int) (hj : I.representable t j) :
    absInt I t j = .undefinedBehavior ↔ j = -(2 ^ (I.width t - 1) : Int) := by
  have hs : I.isSigned t = true := by rcases ht with h | h | h <;> subst h <;> rfl
  have hb : t ≠ .bool := by rcases ht with h | h | h <;> subst h <;> decide
  unfold absInt
  simp only [Implementation.representable, hb, hs, ite_false, ite_true] at hj ⊢
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hn
      omega
  · intro h
    have : ¬ ((-(2 ^ (I.width t - 1) : Int) ≤ ((Int.natAbs j : Nat) : Int)) ∧
        ((Int.natAbs j : Nat) : Int) < 2 ^ (I.width t - 1)) := by omega
    simp [this]

/-- [conv.prom]/1 (owned by [conv.prom]): an integer type other than `bool`,
`char8_t`, `char16_t`, `char32_t`, `wchar_t` whose integer conversion rank is
less than the rank of `int`. -/
def rankLessThanInt : Fundamental → Bool
  | .char | .signedChar | .unsignedChar | .short | .unsignedShort => true
  | _ => false

/-- [conv.prom] (owned there): whether a prvalue of type `X` can be converted
to `int` by integral promotion: `bool`; a type of rank below `int` all of whose
values `int` can represent; or a `char8_t`/`char16_t`/`char32_t`/`wchar_t`
whose underlying type's values all fit in `int`. -/
def promotesToInt (I : Implementation) (X : Fundamental) : Bool :=
  X == .bool ||
  ((rankLessThanInt X || X == .char8T || X == .char16T || X == .char32T || X == .wcharT) &&
    (if I.isSigned X then I.width X ≤ I.width .int else I.width X < I.width .int))

/-- [meta.unary.comp] `is_unsigned_v<X>` (owned there) for the arithmetic
types: `X(0) < X(-1)`; `bool` is unsigned, floating-point types are not. -/
def isUnsignedV (I : Implementation) (X : Fundamental) : Bool :=
  X.isIntegral && !I.isSigned X

/-- [c.math.abs]/3: "If `abs` is called with an argument of type `X` for which
`is_unsigned_v<X>` is `true` and if `X` cannot be converted to `int` by
integral promotion, the program is ill-formed." -/
def absCallConformance (I : Implementation) (X : Fundamental) : Conformance :=
  if isUnsignedV I X && !promotesToInt I X then .illFormed else .wellFormed

/-- [c.math.abs]/3: `unsigned int`, `unsigned long` and `unsigned long long`
arguments are always ill-formed. -/
theorem abs_unsigned_illFormed (I : Implementation) (X : Fundamental)
    (h : X = .unsignedInt ∨ X = .unsignedLong ∨ X = .unsignedLongLong) :
    absCallConformance I X = .illFormed := by
  rcases h with h | h | h <;> subst h <;> rfl

/-- [c.math.abs]/3: signed and floating-point arguments are never ill-formed
by this rule. -/
theorem abs_signed_wellFormed (I : Implementation) (X : Fundamental)
    (h : isUnsignedV I X = false) : absCallConformance I X = .wellFormed := by
  simp [absCallConformance, h]

/-- [c.math.abs]/3 (note: "Allowing arguments that can be promoted to `int`
provides compatibility with C"): `unsigned char` and `unsigned short` are
accepted exactly when they are narrower than `int`. -/
theorem abs_unsigned_small (I : Implementation) (X : Fundamental)
    (h : X = .unsignedChar ∨ X = .unsignedShort) :
    absCallConformance I X = .wellFormed ↔ I.width X < I.width .int := by
  rcases h with h | h <;> subst h <;>
    simp [absCallConformance, isUnsignedV, promotesToInt, rankLessThanInt,
      Implementation.isSigned, Fundamental.isIntegral, Fundamental.isCharacter,
      Fundamental.isSignedInteger, Fundamental.isUnsignedInteger,
      Fundamental.isStandardSigned, Fundamental.isStandardUnsigned]

end CppStd.Numerics.Part05
