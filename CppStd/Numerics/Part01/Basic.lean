import CppStd.Core

/-!
# [numerics.general], [numeric.requirements], [cfenv]

Numerics library: summary table, numeric type requirements and the
floating-point environment header `<cfenv>`.
-/

namespace CppStd.Numerics.Part01

/-! ## [numerics.general] -/

/-- [numerics.general]/2: one row of Table [tab:numerics.summary]: a subclause
of the Numerics clause, its title and the headers it describes. -/
structure SummaryRow where
  subclause : String
  title : String
  headers : List String
  deriving Repr, DecidableEq

/-- [numerics.general]/2: Table [tab:numerics.summary], "Numerics library
summary". -/
def numericsSummary : List SummaryRow := [
  ⟨"numeric.requirements", "Requirements", []⟩,
  ⟨"cfenv", "Floating-point environment", ["cfenv"]⟩,
  ⟨"complex.numbers", "Complex numbers", ["complex"]⟩,
  ⟨"rand", "Random number generation", ["random"]⟩,
  ⟨"numarray", "Numeric arrays", ["valarray"]⟩,
  ⟨"c.math", "Mathematical functions for floating-point types", ["cmath", "cstdlib"]⟩,
  ⟨"numbers", "Numbers", ["numbers"]⟩,
  ⟨"linalg", "Linear algebra", ["linalg"]⟩,
  ⟨"simd", "Data-parallel types", ["simd"]⟩]

/-- [numerics.general]/2: the headers summarized by the table. -/
def numericsHeaders : List String := numericsSummary.flatMap (·.headers)

/-- [numerics.general]/2: the subclause that describes a header of the
Numerics library, if any. -/
def subclauseOfHeader (h : String) : Option String :=
  (numericsSummary.find? (·.headers.contains h)).map (·.subclause)

#guard numericsSummary.length == 9
#guard numericsHeaders ==
  ["cfenv", "complex", "random", "valarray", "cmath", "cstdlib", "numbers", "linalg", "simd"]
#guard subclauseOfHeader "cstdlib" == some "c.math"
#guard subclauseOfHeader "complex" == some "complex.numbers"
#guard subclauseOfHeader "vector" == none

/-- [numerics.general]/2: every subclause is listed once, and every header is
described by exactly one subclause. -/
theorem numericsSummary_nodup :
    (numericsSummary.map (·.subclause)).Nodup ∧ numericsHeaders.Nodup := by decide

/-! ## [numeric.requirements] -/

/-- The *Cpp17* requirements named by [numeric.requirements]/1; they are
defined in [utility.arg.requirements]. -/
inductive Cpp17Req where
  | defaultConstructible | copyConstructible | copyAssignable | destructible
  deriving Repr, DecidableEq

/-- Operations on a type whose availability [numeric.requirements]/3–4 talk
about (the "additional requirements specified for each such member"). -/
inductive ValueOp where
  | less | greater | equal | plus | minus | times | divide | negate
  deriving Repr, DecidableEq

/-- What the rest of the draft knows about types, as far as
[numeric.requirements] needs it: which *Cpp17* requirements a type meets
([utility.arg.requirements]) and which operators can be applied to it
([over.match.oper]). -/
structure TypeEnv where
  meets : CppType → Cpp17Req → Bool
  supports : CppType → ValueOp → Bool

/-- [numeric.requirements]/1: the four requirements a numeric type meets. -/
def numericTypeReqs : List Cpp17Req :=
  [.defaultConstructible, .copyConstructible, .copyAssignable, .destructible]

/-- [numeric.requirements]/1: a *numeric type* is a cv-unqualified object type
`T` that meets the *Cpp17DefaultConstructible*, *Cpp17CopyConstructible*,
*Cpp17CopyAssignable* and *Cpp17Destructible* requirements. -/
def isNumericType (env : TypeEnv) (t : QualType) : Bool :=
  t.cv == CV.none && t.ty.isObjectType && numericTypeReqs.all (env.meets t.ty)

/-- [numeric.requirements]/1: the components parameterized by the type of
information they contain and manipulate. -/
inductive NumericComponent where
  | complex | valarray
  deriving Repr, DecidableEq

/-- [numeric.requirements]/1: "A C++ program shall instantiate these
components only with a numeric type." The rule is a requirement on the
program that is not a diagnosable rule of the language, so a violation is
undefined behavior ([structure.requirements]). -/
def instantiationBehavior (env : TypeEnv) (_c : NumericComponent) (t : QualType) :
    BehaviorClass :=
  if isNumericType env t then .defined else .undefined

/-- [numeric.requirements]/1: a cv-qualified type is never a numeric type. -/
theorem not_numeric_of_const (env : TypeEnv) (t : CppType) :
    isNumericType env (.mk CV.c t) = false := by
  simp [isNumericType, QualType.cv, CV.c, CV.none]

/-- [numeric.requirements]/1: reference and function types and `void` are not
numeric types. -/
theorem not_numeric_of_not_object (env : TypeEnv) (t : QualType)
    (h : t.ty.isObjectType = false) : isNumericType env t = false := by
  simp [isNumericType, h]

/-- How an operation on a value of type `T` completes. -/
inductive OpOutcome (α : Type) where
  | value (a : α)
  | throws
  deriving Repr, DecidableEq

/-- [numeric.requirements]/2: "If any operation on `T` throws an exception the
effects are undefined." -/
def OpOutcome.behavior {α : Type} : OpOutcome α → BehaviorClass
  | .value _ => .defined
  | .throws => .undefined

/-- [numeric.requirements]/2: a computation made of several operations on `T`
is defined only if none of them throws. -/
def operationsBehavior {α : Type} (ops : List (OpOutcome α)) : BehaviorClass :=
  if ops.all (fun o => o.behavior == .defined) then .defined else .undefined

/-- [numeric.requirements]/2: one throwing operation makes the whole
computation undefined. -/
theorem operationsBehavior_throws {α : Type} (pre post : List (OpOutcome α)) :
    operationsBehavior (pre ++ .throws :: post) = .undefined := by
  simp [operationsBehavior, OpOutcome.behavior]

/-- [numeric.requirements]/3: a member or related function of `valarray<T>`
together with the additional requirements on `T` specified for it, given as the
operations on `T` it needs. -/
structure ValarrayMember where
  name : String
  needs : List ValueOp
  deriving Repr, DecidableEq

/-- [numeric.requirements]/3: a member or related function of `valarray<T>`
can be successfully instantiated and exhibits well-defined behavior if and
only if `T` (a numeric type, /1) meets the additional requirements specified
for that member. -/
def ValarrayMember.wellDefined (env : TypeEnv) (m : ValarrayMember) (t : QualType) : Bool :=
  isNumericType env t && m.needs.all (env.supports t.ty)

/-- [numeric.requirements]/3: a member with no additional requirements is
well-defined for exactly the numeric types. -/
theorem ValarrayMember.wellDefined_of_no_needs (env : TypeEnv) (n : String) (t : QualType) :
    (ValarrayMember.mk n []).wellDefined env t = isNumericType env t := by
  simp [ValarrayMember.wellDefined]

/-! ### [numeric.requirements]/4 example -/

/-- [numeric.requirements]/4 (example): the class type `complex` (some
specialization), as an entity id. -/
def exComplex : CppType := .class_ ⟨0⟩

/-- [numeric.requirements]/4 (example): an environment in which `complex` is a
value type with arithmetic and equality but "does not have any ordering
operators". -/
def exEnv : TypeEnv where
  meets := fun _ _ => true
  supports := fun t op =>
    match t, op with
    | .class_ ⟨0⟩, .less => false
    | .class_ ⟨0⟩, .greater => false
    | _, _ => true

/-- [numeric.requirements]/4 (example): `valarray`'s `operator>`. -/
def exValarrayGreater : ValarrayMember := ⟨"operator>", [.greater]⟩

/-- [numeric.requirements]/4 (example): it is valid to instantiate
`valarray<complex>`, … -/
example : instantiationBehavior exEnv .valarray (.unqual exComplex) = .defined := by decide

/-- [numeric.requirements]/4 (example): … but `operator>()` will not be
successfully instantiated for `valarray<complex>` operands. -/
example : exValarrayGreater.wellDefined exEnv (.unqual exComplex) = false := by decide

example : (ValarrayMember.mk "operator+" [.plus]).wellDefined exEnv (.unqual exComplex) = true := by
  decide

/-! ## [cfenv.syn] -/

/-- [cfenv.syn]: the kinds of macro the header defines. -/
inductive FeMacroKind where
  /-- `FE_ALL_EXCEPT` -/
  | allExcept
  /-- a floating-point exception macro -/
  | exception
  /-- a rounding direction macro -/
  | rounding
  /-- `FE_DFL_ENV` -/
  | defaultEnv
  deriving Repr, DecidableEq

/-- [cfenv.syn]: a macro of the synopsis; `optional` records the
"`// optional`" comment. -/
structure FeMacro where
  name : String
  kind : FeMacroKind
  optional : Bool
  deriving Repr, DecidableEq

/-- [cfenv.syn]: the macros of the `<cfenv>` synopsis, in order. -/
def cfenvMacros : List FeMacro := [
  ⟨"FE_ALL_EXCEPT", .allExcept, false⟩,
  ⟨"FE_DIVBYZERO", .exception, true⟩,
  ⟨"FE_INEXACT", .exception, true⟩,
  ⟨"FE_INVALID", .exception, true⟩,
  ⟨"FE_OVERFLOW", .exception, true⟩,
  ⟨"FE_UNDERFLOW", .exception, true⟩,
  ⟨"FE_DOWNWARD", .rounding, true⟩,
  ⟨"FE_TONEAREST", .rounding, true⟩,
  ⟨"FE_TOWARDZERO", .rounding, true⟩,
  ⟨"FE_UPWARD", .rounding, true⟩,
  ⟨"FE_DFL_ENV", .defaultEnv, false⟩]

/-- [cfenv.syn]: the types used in the signatures of the `<cfenv>` functions.
`fenv_t` and `fexcept_t` are the two type aliases of the synopsis. -/
inductive FeType where
  | int
  | fenvPtr (const : Bool)
  | fexceptPtr (const : Bool)
  deriving Repr, DecidableEq

/-- [cfenv.syn]: a function declaration of the synopsis; every function
returns `int`. -/
structure FeFunction where
  name : String
  params : List FeType
  deriving Repr, DecidableEq

/-- [cfenv.syn]: the functions of the `<cfenv>` synopsis, in order. -/
def cfenvFunctions : List FeFunction := [
  ⟨"feclearexcept", [.int]⟩,
  ⟨"fegetexceptflag", [.fexceptPtr false, .int]⟩,
  ⟨"feraiseexcept", [.int]⟩,
  ⟨"fesetexceptflag", [.fexceptPtr true, .int]⟩,
  ⟨"fetestexcept", [.int]⟩,
  ⟨"fegetround", []⟩,
  ⟨"fesetround", [.int]⟩,
  ⟨"fegetenv", [.fenvPtr false]⟩,
  ⟨"feholdexcept", [.fenvPtr false]⟩,
  ⟨"fesetenv", [.fenvPtr true]⟩,
  ⟨"feupdateenv", [.fenvPtr true]⟩]

/-- [cfenv.syn]: the type aliases of the synopsis. -/
def cfenvTypes : List String := ["fenv_t", "fexcept_t"]

/-- [cfenv.syn]/1: "only the declarations shown in the synopsis above are
present": the names `<cfenv>` may declare. -/
def cfenvDeclares (name : String) : Bool :=
  (cfenvMacros.map (·.name) ++ cfenvTypes ++ cfenvFunctions.map (·.name)).contains name

#guard cfenvMacros.length == 11 && cfenvFunctions.length == 11
#guard cfenvDeclares "fesetround" && cfenvDeclares "FE_DFL_ENV" && cfenvDeclares "fenv_t"
-- Declarations of C's <fenv.h> that are not in the synopsis are not present.
#guard !cfenvDeclares "fegetmode" && !cfenvDeclares "femode_t" && !cfenvDeclares "fesetexcept"
#guard !cfenvDeclares "FE_DEC_DOWNWARD" && !cfenvDeclares "fe_dec_getround"
#guard (cfenvMacros.filter (!·.optional)).map (·.name) == ["FE_ALL_EXCEPT", "FE_DFL_ENV"]

/-- [cfenv.syn]: the C++ type of a parameter of a `<cfenv>` function, given
the implementation's `fenv_t` and `fexcept_t`. -/
def FeType.toQualType (fenvT fexceptT : CppType) : FeType → QualType
  | .int => .unqual (.fundamental .int)
  | .fenvPtr c => .unqual (.pointer (.mk ⟨c, false⟩ fenvT))
  | .fexceptPtr c => .unqual (.pointer (.mk ⟨c, false⟩ fexceptT))

/-- [cfenv.syn]: the function type of a `<cfenv>` function. -/
def FeFunction.type (fenvT fexceptT : CppType) (f : FeFunction) : CppType :=
  .function (.unqual (.fundamental .int)) (f.params.map (FeType.toQualType fenvT fexceptT))
    false {} none false

/-- [cfenv.syn] and /1: the choices the draft leaves to the implementation
(and to ISO C 7.6, of which the header is a subset). -/
structure CfenvImpl where
  /-- `using fenv_t = object type;` -/
  fenvT : CppType
  fenvT_object : fenvT.isObjectType = true
  /-- `using fexcept_t = object type;` -/
  fexceptT : CppType
  fexceptT_object : fexceptT.isObjectType = true
  /-- Which of the macros are defined, and the value of the integer ones
  ("see below": ISO C 7.6). -/
  macroValue : String → Option Int
  /-- The macros not marked optional are defined. -/
  required_defined : ∀ m ∈ cfenvMacros, m.optional = false ∨ m.kind = .allExcept →
    m.kind ≠ .defaultEnv → (macroValue m.name).isSome
  /-- Only macros of the synopsis are defined by this header. -/
  only_synopsis : ∀ n, (macroValue n).isSome → cfenvDeclares n = true
  /-- ISO C 7.6: the supported exception macros have values that are
  nonnegative and bitwise disjoint (their bitwise ORs are distinct). -/
  exceptions_disjoint : ∀ m₁ ∈ cfenvMacros, ∀ m₂ ∈ cfenvMacros,
    m₁.kind = .exception → m₂.kind = .exception → m₁ ≠ m₂ →
    ∀ v₁ v₂, macroValue m₁.name = some v₁ → macroValue m₂.name = some v₂ →
      0 ≤ v₁ ∧ 0 ≤ v₂ ∧ v₁.toNat &&& v₂.toNat = 0
  /-- ISO C 7.6: `FE_ALL_EXCEPT` is the bitwise OR of all supported exception
  macros. -/
  allExcept_eq : macroValue "FE_ALL_EXCEPT" = some
    (((cfenvMacros.filter (·.kind == .exception)).filterMap (macroValue ·.name)).foldl
      (fun acc v => acc ||| v.toNat) 0 : Nat)
  /-- ISO C 7.6: the supported rounding direction macros have distinct
  nonnegative values. -/
  rounding_distinct : ∀ m₁ ∈ cfenvMacros, ∀ m₂ ∈ cfenvMacros,
    m₁.kind = .rounding → m₂.kind = .rounding → m₁ ≠ m₂ →
    ∀ v₁ v₂, macroValue m₁.name = some v₁ → macroValue m₂.name = some v₂ →
      0 ≤ v₁ ∧ v₁ ≠ v₂
  /-- [cfenv.syn]/1 (note): whether the `FENV_ACCESS` pragma is supported is
  implementation-defined ([cpp.pragma]). -/
  fenvAccessSupported : Bool

/-- [cfenv.syn]/1 (note): whether the `<cfenv>` functions can be used to test
status flags, set control modes or run under non-default modes is
implementation-defined; it follows support for the `FENV_ACCESS` pragma. -/
def CfenvImpl.canManageEnvironment (I : CfenvImpl) : Bool := I.fenvAccessSupported

/-- [cfenv.syn]/1 (note): the behavior class of the question "is `FENV_ACCESS`
supported". -/
def fenvAccessSupportClass : BehaviorClass := .implementationDefined

/-- [cfenv.syn]/1: "The contents and meaning of the header are a subset of the
C standard library header `<fenv.h>`": the meaning of the functions is that of
ISO C 7.6, taken as a parameter. `Env` is the abstract floating-point
environment (status flags and control modes); the fields mirror the synopsis,
with pointer arguments modelled as values passed in and out. The constraints
are those of ISO C 7.6.4–7.6.6 that relate the functions to each other. -/
structure CfenvSemantics (Env Fenv Fexcept : Type) where
  feclearexcept : Int → Env → Int × Env
  fegetexceptflag : Int → Env → Int × Fexcept
  feraiseexcept : Int → Env → Int × Env
  fesetexceptflag : Fexcept → Int → Env → Int × Env
  fetestexcept : Int → Env → Int
  fegetround : Env → Int
  fesetround : Int → Env → Int × Env
  fegetenv : Env → Int × Fenv
  feholdexcept : Env → Int × Fenv × Env
  fesetenv : Fenv → Env → Int × Env
  feupdateenv : Fenv → Env → Int × Env
  /-- `FE_DFL_ENV`: the default environment object. -/
  dflEnv : Fenv
  /-- ISO C 7.6.4.1/7.6.4.5: after a successful `feclearexcept(e)`,
  `fetestexcept(e)` is zero. -/
  clear_then_test : ∀ e env, (feclearexcept e env).1 = 0 →
    fetestexcept e (feclearexcept e env).2 = 0
  /-- ISO C 7.6.4.5: `fetestexcept` returns a subset of the queried flags. -/
  test_subset : ∀ e env, 0 ≤ e → 0 ≤ fetestexcept e env ∧
    (fetestexcept e env).toNat &&& e.toNat = (fetestexcept e env).toNat
  /-- ISO C 7.6.5.3: after a successful `fesetround(m)`, `fegetround()`
  returns `m`. -/
  setround_then_get : ∀ m env, (fesetround m env).1 = 0 →
    fegetround (fesetround m env).2 = m
  /-- ISO C 7.6.5.3: an unsuccessful `fesetround` leaves the rounding
  direction unchanged. -/
  setround_fail : ∀ m env, (fesetround m env).1 ≠ 0 →
    fegetround (fesetround m env).2 = fegetround env
  /-- ISO C 7.6.6.1/7.6.6.3: an environment saved by a successful `fegetenv`
  and then established by a successful `fesetenv` restores the observable
  state. -/
  getenv_setenv : ∀ env env', (fegetenv env).1 = 0 →
    (fesetenv (fegetenv env).2 env').1 = 0 →
    let r := (fesetenv (fegetenv env).2 env').2
    fegetround r = fegetround env ∧ ∀ e, fetestexcept e r = fetestexcept e env
  /-- ISO C 7.6.6.2: a successful `feholdexcept` clears the status flags. -/
  hold_clears : ∀ env, (feholdexcept env).1 = 0 →
    ∀ e, fetestexcept e (feholdexcept env).2.2 = 0

/-! ## [cfenv.thread] -/

/-- [cfenv.thread]/1: "The floating-point environment has thread storage
duration" ([basic.stc.thread]). -/
def fenvStorageDuration : StorageDuration := .thread

/-- Identity of a thread of execution ([thread.thread.class],
[thread.jthread.class]). -/
abbrev ThreadId := Nat

/-- [cfenv.thread]/2: "A separate floating-point environment is maintained for
each thread": the environments of the threads of a program, `none` for a
thread that does not exist. -/
structure ThreadEnvs (Env : Type) where
  envOf : ThreadId → Option Env

namespace ThreadEnvs
variable {Env : Type}

/-- [cfenv.thread]/1: thread `parent` constructs the `thread` or `jthread`
object for the new thread `child`: the initial state of the child's
environment is the state of the parent's environment at that time. -/
def spawn (ts : ThreadEnvs Env) (parent child : ThreadId) : ThreadEnvs Env :=
  ⟨fun t => if t = child then ts.envOf parent else ts.envOf t⟩

/-- [cfenv.thread]/2: "Each function accesses the environment corresponding to
its calling thread": run a `<cfenv>` function `f` (a state transformer on one
environment) on thread `t`. Returns `none` if `t` does not exist. -/
def call {α : Type} (ts : ThreadEnvs Env) (t : ThreadId) (f : Env → α × Env) :
    Option (α × ThreadEnvs Env) :=
  (ts.envOf t).map fun env =>
    ((f env).1, ⟨fun u => if u = t then some (f env).2 else ts.envOf u⟩)

/-- [cfenv.thread]/1: the child thread gets the floating-point state of the
parent thread at the time of the child's creation. -/
theorem spawn_child (ts : ThreadEnvs Env) (p c : ThreadId) :
    (ts.spawn p c).envOf c = ts.envOf p := by simp [spawn]

/-- [cfenv.thread]/1: creating a thread does not change any other thread's
environment. -/
theorem spawn_other (ts : ThreadEnvs Env) (p c t : ThreadId) (h : t ≠ c) :
    (ts.spawn p c).envOf t = ts.envOf t := by simp [spawn, h]

/-- [cfenv.thread]/1: "at the time it constructed the object": later changes
made by the parent are not seen by the child. -/
theorem spawn_then_parent_call {α : Type} (ts : ThreadEnvs Env) (p c : ThreadId) (h : p ≠ c)
    (f : Env → α × Env) (r : α × ThreadEnvs Env) (hr : (ts.spawn p c).call p f = some r) :
    r.2.envOf c = ts.envOf p := by
  simp only [call, Option.map_eq_some_iff] at hr
  obtain ⟨env, _, rfl⟩ := hr
  simp [spawn, Ne.symm h]

/-- [cfenv.thread]/2: a function accesses its calling thread's environment:
its result is computed from, and its effect applied to, that environment. -/
theorem call_self {α : Type} (ts : ThreadEnvs Env) (t : ThreadId) (f : Env → α × Env)
    (env : Env) (h : ts.envOf t = some env) :
    ∃ ts', ts.call t f = some ((f env).1, ts') ∧ ts'.envOf t = some (f env).2 := by
  simp [call, h]

/-- [cfenv.thread]/2: the environments are separate: a call on thread `t`
leaves the environment of every other thread unchanged. -/
theorem call_other {α : Type} (ts : ThreadEnvs Env) (t u : ThreadId) (f : Env → α × Env)
    (r : α × ThreadEnvs Env) (hr : ts.call t f = some r) (h : u ≠ t) :
    r.2.envOf u = ts.envOf u := by
  simp only [call, Option.map_eq_some_iff] at hr
  obtain ⟨env, _, rfl⟩ := hr
  simp [h]

end ThreadEnvs

end CppStd.Numerics.Part01
