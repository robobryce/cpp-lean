import CppStd.Core

/-!
# [rand], [rand.general], [rand.synopsis], [rand.req.genl], [rand.req.seedseq], [rand.req.urng]
-/

namespace CppStd.Numerics.Part01

/-! ## [rand.general] -/

/-- [rand.general]/2: the four categories of entities described in [rand]
(in addition to a few utilities). -/
inductive RandCategory where
  | uniformRandomBitGenerator | randomNumberEngine | randomNumberEngineAdaptor
  | randomNumberDistribution
  deriving Repr, DecidableEq

/-- [rand.general]/2: "These categorizations are applicable to types that meet
the corresponding requirements, to objects instantiated from such types, and
to templates producing such types when instantiated." -/
inductive RandCategorized where
  | type | object | template
  deriving Repr, DecidableEq

/-- [rand.general]/3: characterization of an entity by its `result_type`. -/
inductive ResultCharacter where
  /-- *boolean*, equivalently *boolean-valued*. -/
  | boolean
  /-- *integral*, equivalently *integer-valued*. -/
  | integral
  /-- *floating-point*, equivalently *real-valued*. -/
  | floatingPoint
  deriving Repr, DecidableEq

/-- [rand.general]/3: each entity has an associated arithmetic type
`result_type`; with `T` that type the entity is boolean if `T` is `bool`,
otherwise integral if `numeric_limits<T>::is_integer` is `true` (which
[numeric.limits.members] makes true exactly for the integer types), otherwise
floating-point. `none` when `T` is not an arithmetic type. -/
def resultCharacter (T : Fundamental) : Option ResultCharacter :=
  if !T.isArithmetic then none
  else if T = .bool then some .boolean
  else if T.isIntegral then some .integral
  else some .floatingPoint

/-- [rand.general]/3: "If integer-valued, an entity may optionally be further
characterized as *signed* or *unsigned*, according to
`numeric_limits<T>::is_signed`." -/
inductive Signedness where
  | signed | unsigned
  deriving Repr, DecidableEq

/-- [rand.general]/3: the further characterization of an integer-valued
entity. -/
def resultSignedness (I : Implementation) (T : Fundamental) : Option Signedness :=
  if resultCharacter T = some .integral then
    some (if I.isSigned T then .signed else .unsigned)
  else none

#guard resultCharacter .bool == some .boolean
#guard resultCharacter .unsignedInt == some .integral
#guard resultCharacter .char32T == some .integral
#guard resultCharacter .double == some .floatingPoint
#guard resultCharacter .void == none

/-- [rand.general]/3: the characterization is total on arithmetic types. -/
theorem resultCharacter_isSome (T : Fundamental) (h : T.isArithmetic = true) :
    (resultCharacter T).isSome = true := by
  unfold resultCharacter
  simp only [h]
  by_cases hb : T = .bool <;> by_cases hi : T.isIntegral = true <;> simp [hb, hi]

/-- [rand.general]/5: `&` denotes the conventional bitwise operation.
Per [rand.general]/4 calculations are on mathematical numbers, here `Nat`. -/
def bitand (a b : Nat) : Nat := a &&& b

/-- [rand.general]/5: `|` denotes the conventional bitwise operation. -/
def bitor (a b : Nat) : Nat := a ||| b

/-- [rand.general]/5: `xor` denotes the conventional bitwise operation. -/
def bitxor (a b : Nat) : Nat := a ^^^ b

/-- [rand.general]/5: `rshift` "denotes a bitwise right shift with zero-valued
bits appearing in the high bits of the result". -/
def rshift (a n : Nat) : Nat := a >>> n

/-- [rand.general]/5: `lshift_w` "denotes a bitwise left shift with
zero-valued bits appearing in the low bits of the result, and whose result is
always taken modulo 2^w". -/
def lshift (w a n : Nat) : Nat := (a <<< n) % 2 ^ w

/-- [rand.general]/5: the result of `lshift_w` is a `w`-bit quantity. -/
theorem lshift_lt (w a n : Nat) : lshift w a n < 2 ^ w :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- [rand.general]/5: the right shift is division by a power of two (the high
bits are zero). -/
theorem rshift_eq (a n : Nat) : rshift a n = a / 2 ^ n := Nat.shiftRight_eq_div_pow a n

/-- [rand.general]/5: the left shift is multiplication by a power of two (the
low bits are zero), reduced modulo `2^w`. -/
theorem lshift_eq (w a n : Nat) : lshift w a n = a * 2 ^ n % 2 ^ w := by
  simp [lshift, Nat.shiftLeft_eq]

#guard bitand 0b1100 0b1010 == 0b1000 && bitor 0b1100 0b1010 == 0b1110
#guard bitxor 0b1100 0b1010 == 0b0110
#guard rshift 0b1101 2 == 0b11
#guard lshift 4 0b1101 2 == 0b0100 && lshift 32 0xFFFFFFFF 4 == 0xFFFFFFF0

/-! ## [rand.synopsis] -/

/-- [rand.synopsis]: the kinds of declarations in `<random>`. -/
inductive RandDeclKind where
  | concept_ | classTemplate | class_ | typeAlias | functionTemplate
  deriving Repr, DecidableEq

/-- [rand.synopsis]: the freestanding comment on a declaration. -/
inductive Freestanding where
  | no | yes | partially
  deriving Repr, DecidableEq

/-- [rand.synopsis]: one declaration of the header `<random>`: name, kind,
the names of its template type parameters that [rand.req.genl]/1 gives a
meaning to (with a default argument, if any), the subclause that specifies it
and its freestanding status. -/
structure RandDecl where
  name : String
  kind : RandDeclKind
  typeParams : List (String × Option Fundamental) := []
  owner : String
  freestanding : Freestanding := .no
  deriving Repr, DecidableEq

/-- [rand.synopsis]: the declarations of `<random>` in namespace `std` (the
four `ranges::generate_random` overloads are one entry). -/
def randSynopsis : List RandDecl := [
  ⟨"uniform_random_bit_generator", .concept_, [], "rand.req.urng", .yes⟩,
  ⟨"linear_congruential_engine", .classTemplate, [("UIntType", none)], "rand.eng.lcong", .partially⟩,
  ⟨"mersenne_twister_engine", .classTemplate, [("UIntType", none)], "rand.eng.mers", .no⟩,
  ⟨"subtract_with_carry_engine", .classTemplate, [("UIntType", none)], "rand.eng.sub", .partially⟩,
  ⟨"discard_block_engine", .classTemplate, [("Engine", none)], "rand.adapt.disc", .partially⟩,
  ⟨"independent_bits_engine", .classTemplate, [("Engine", none), ("UIntType", none)],
    "rand.adapt.ibits", .partially⟩,
  ⟨"shuffle_order_engine", .classTemplate, [("Engine", none)], "rand.adapt.shuf", .no⟩,
  ⟨"philox_engine", .classTemplate, [("UIntType", none)], "rand.eng.philox", .partially⟩,
  ⟨"minstd_rand0", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"minstd_rand", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"mt19937", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"mt19937_64", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"ranlux24_base", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"ranlux48_base", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"ranlux24", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"ranlux48", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"knuth_b", .typeAlias, [], "rand.predef", .no⟩,
  ⟨"philox4x32", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"philox4x64", .typeAlias, [], "rand.predef", .yes⟩,
  ⟨"default_random_engine", .typeAlias, [], "rand.predef", .no⟩,
  ⟨"random_device", .class_, [], "rand.device", .no⟩,
  ⟨"seed_seq", .class_, [], "rand.util.seedseq", .no⟩,
  ⟨"generate_canonical", .functionTemplate, [("RealType", none), ("URBG", none)],
    "rand.util.canonical", .no⟩,
  ⟨"ranges::generate_random", .functionTemplate, [], "alg.rand.generate", .no⟩,
  ⟨"uniform_int_distribution", .classTemplate, [("IntType", some .int)], "rand.dist.uni.int",
    .partially⟩,
  ⟨"uniform_real_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.uni.real", .no⟩,
  ⟨"bernoulli_distribution", .class_, [], "rand.dist.bern.bernoulli", .no⟩,
  ⟨"binomial_distribution", .classTemplate, [("IntType", some .int)], "rand.dist.bern.bin", .no⟩,
  ⟨"geometric_distribution", .classTemplate, [("IntType", some .int)], "rand.dist.bern.geo", .no⟩,
  ⟨"negative_binomial_distribution", .classTemplate, [("IntType", some .int)],
    "rand.dist.bern.negbin", .no⟩,
  ⟨"poisson_distribution", .classTemplate, [("IntType", some .int)], "rand.dist.pois.poisson", .no⟩,
  ⟨"exponential_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.pois.exp", .no⟩,
  ⟨"gamma_distribution", .classTemplate, [("RealType", some .double)], "rand.dist.pois.gamma", .no⟩,
  ⟨"weibull_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.pois.weibull", .no⟩,
  ⟨"extreme_value_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.pois.extreme", .no⟩,
  ⟨"normal_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.norm.normal", .no⟩,
  ⟨"lognormal_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.norm.lognormal", .no⟩,
  ⟨"chi_squared_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.norm.chisq", .no⟩,
  ⟨"cauchy_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.norm.cauchy", .no⟩,
  ⟨"fisher_f_distribution", .classTemplate, [("RealType", some .double)], "rand.dist.norm.f", .no⟩,
  ⟨"student_t_distribution", .classTemplate, [("RealType", some .double)], "rand.dist.norm.t", .no⟩,
  ⟨"discrete_distribution", .classTemplate, [("IntType", some .int)],
    "rand.dist.samp.discrete", .no⟩,
  ⟨"piecewise_constant_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.samp.pconst", .no⟩,
  ⟨"piecewise_linear_distribution", .classTemplate, [("RealType", some .double)],
    "rand.dist.samp.plinear", .no⟩]

/-- [rand.synopsis]: the header includes `<initializer_list>`. -/
def randSynopsisIncludes : List String := ["initializer_list"]

#guard randSynopsis.length == 44
#guard (randSynopsis.filter (·.kind == .typeAlias)).length == 12
#guard (randSynopsis.filter (fun d => d.owner.startsWith "rand.dist")).length == 20
#guard (randSynopsis.map (·.name)).eraseDups.length == randSynopsis.length
-- Every distribution template defaults IntType to int and RealType to double.
#guard randSynopsis.all fun d => !d.owner.startsWith "rand.dist" || d.typeParams.all fun (n, dflt) =>
  (n == "IntType" → dflt == some .int) && (n == "RealType" → dflt == some .double)

/-! ## [rand.req.genl] -/

/-- [rand.req.genl]/1: the template parameter names that express type
requirements. -/
inductive RandParamName where
  | Sseq | URBG | Engine | RealType | IntType | UIntType
  deriving Repr, DecidableEq

/-- [rand.req.genl]/1: spelling, as used in `RandDecl.typeParams`. -/
def RandParamName.ofString? : String → Option RandParamName
  | "Sseq" => some .Sseq | "URBG" => some .URBG | "Engine" => some .Engine
  | "RealType" => some .RealType | "IntType" => some .IntType | "UIntType" => some .UIntType
  | _ => none

/-- [rand.req.genl]/1: the implementation-defined subsets of types usable as
`RealType`, `IntType` and `UIntType` template arguments, with the constraint
on what kind of type each subset contains. -/
structure RandTypeImpl where
  realTypeExt : Fundamental → Bool
  intTypeExt : Fundamental → Bool
  uintTypeExt : Fundamental → Bool
  /-- "subset of extended floating-point types". -/
  real_ext : ∀ t, realTypeExt t = true → ∃ n, t = .extFloat n
  /-- "subset of integer types". -/
  int_ext : ∀ t, intTypeExt t = true → t.isIntegral = true
  /-- "subset of unsigned integer types". -/
  uint_ext : ∀ t, uintTypeExt t = true → t.isUnsignedInteger = true

/-- A standard floating-point type ([basic.fundamental]). -/
def isStandardFloatingPoint : Fundamental → Bool
  | .float | .double | .longDouble => true
  | _ => false

/-- An extended integer type ([basic.fundamental]). -/
def isExtendedInteger : Fundamental → Bool
  | .extSigned _ | .extUnsigned _ => true
  | _ => false

/-- [rand.req.genl]/1: a permitted `RealType` argument: a standard
floating-point type or a member of the implementation-defined subset. -/
def realTypeOk (R : RandTypeImpl) (t : Fundamental) : Bool :=
  isStandardFloatingPoint t || R.realTypeExt t

/-- [rand.req.genl]/1: a permitted `IntType` argument: a standard signed or
standard unsigned integer type, an extended integer type whose width is at
least that of `char` and at most that of `long long`, or a member of the
implementation-defined subset. -/
def intTypeOk (I : Implementation) (R : RandTypeImpl) (t : Fundamental) : Bool :=
  t.isStandardSigned || t.isStandardUnsigned ||
  (isExtendedInteger t && I.width .char ≤ I.width t && I.width t ≤ I.width .longLong) ||
  R.intTypeExt t

/-- [rand.req.genl]/1: a permitted `UIntType` argument: a standard or
extended unsigned integer type whose width is at least that of `short` and at
most that of `long long`, or a member of the implementation-defined subset. -/
def uintTypeOk (I : Implementation) (R : RandTypeImpl) (t : Fundamental) : Bool :=
  (t.isUnsignedInteger && I.width .short ≤ I.width t && I.width t ≤ I.width .longLong) ||
  R.uintTypeExt t

/-- [rand.req.genl]/1: which types meet the requirements of seed sequence
([rand.req.seedseq]), uniform random bit generator ([rand.req.urng]) and
random number engine ([rand.req.eng]). The semantic content of these is
`SeedSeq`, `URBG` and `Engine`; this records, for the types of a program,
whether they do. -/
structure RandTypeFacts where
  isSeedSeq : CppType → Bool
  isURBG : CppType → Bool
  isEngine : CppType → Bool

/-- [rand.req.genl]/1: the result of checking one template argument: whether
the program is ill-formed, and whether a "shall meet the requirements"
obligation on the program is violated (which is undefined behavior,
[res.on.functions]). -/
def templateArgBehavior (I : Implementation) (R : RandTypeImpl) (F : RandTypeFacts)
    (param : RandParamName) (arg : QualType) : Conformance × BehaviorClass :=
  if arg.cv != CV.none then (.illFormed, .defined)
  else
    let fund : Option Fundamental := match arg.ty with | .fundamental t => some t | _ => none
    let wf (b : Bool) : Conformance × BehaviorClass := (if b then .wellFormed else .illFormed, .defined)
    let req (b : Bool) : Conformance × BehaviorClass := (.wellFormed, if b then .defined else .undefined)
    match param with
    | .Sseq => req (F.isSeedSeq arg.ty)
    | .URBG => req (F.isURBG arg.ty)
    | .Engine => req (F.isEngine arg.ty)
    | .RealType => wf ((fund.map (realTypeOk R)).getD false)
    | .IntType => wf ((fund.map (intTypeOk I R)).getD false)
    | .UIntType => wf ((fund.map (uintTypeOk I R)).getD false)

/-- [rand.req.genl]/1: "the program is ill-formed if the corresponding
template argument is cv-qualified", for every one of the six names. -/
theorem templateArg_cv_illFormed (I : Implementation) (R : RandTypeImpl) (F : RandTypeFacts)
    (param : RandParamName) (arg : QualType) (h : arg.cv ≠ CV.none) :
    (templateArgBehavior I R F param arg).1 = .illFormed := by
  simp [templateArgBehavior, h]

/-- [rand.req.genl]/1: the standard floating-point types are always permitted
`RealType` arguments. -/
theorem realTypeOk_standard (R : RandTypeImpl) :
    realTypeOk R .float = true ∧ realTypeOk R .double = true ∧ realTypeOk R .longDouble = true := by
  simp [realTypeOk, isStandardFloatingPoint]

/-- An implementation that adds nothing to the mandatory sets. -/
def RandTypeImpl.minimal : RandTypeImpl where
  realTypeExt := fun _ => false
  intTypeExt := fun _ => false
  uintTypeExt := fun _ => false
  real_ext := by simp
  int_ext := by simp
  uint_ext := by simp

#guard realTypeOk .minimal .double && !realTypeOk .minimal (.extFloat 16) && !realTypeOk .minimal .int
#guard !isStandardFloatingPoint .bool

/-- [rand.req.genl]/2: "`x` is an iterator of a specific kind" is "equivalent
to the more formal requirement that `x` is a value of a type meeting the
requirements of the specified iterator type". The iterator kinds
([iterator.requirements]) used in [rand]. -/
inductive IteratorKind where
  | input | output | forward | bidirectional | randomAccess | mutableRandomAccess
  deriving Repr, DecidableEq

/-- [rand.req.genl]/2: the interpretation of the phrase: given which types
meet which iterator requirements and the type of `x`. -/
def isIteratorOfKind (typeMeets : CppType → IteratorKind → Bool) (typeOfX : CppType)
    (k : IteratorKind) : Bool := typeMeets typeOfX k

/-- [rand.req.genl]/3: a constructor declaration, as far as the rule needs:
the number of parameters, how many of them have default arguments, whether it
meets a requirement specified in [rand.req], and whether it is declared
`explicit`. -/
structure CtorDecl where
  params : Nat
  defaulted : Nat
  meetsRandReq : Bool
  isExplicit : Bool
  deriving Repr, DecidableEq

/-- [rand.req.genl]/3: "can be called with a single argument". -/
def CtorDecl.callableWithOneArg (c : CtorDecl) : Bool :=
  1 ≤ c.params && c.params - c.defaulted ≤ 1

/-- [rand.req.genl]/3: "any constructor that can be called with a single
argument and that meets a requirement specified in this subclause shall be
declared `explicit`." -/
def CtorDecl.satisfiesExplicitRule (c : CtorDecl) : Bool :=
  !(c.callableWithOneArg && c.meetsRandReq) || c.isExplicit

-- `explicit E(result_type s)`; `E()`; a two-parameter constructor with one default.
#guard CtorDecl.satisfiesExplicitRule ⟨1, 0, true, true⟩
#guard !CtorDecl.satisfiesExplicitRule ⟨1, 0, true, false⟩
#guard CtorDecl.satisfiesExplicitRule ⟨0, 0, true, false⟩
#guard !CtorDecl.satisfiesExplicitRule ⟨2, 1, true, false⟩
#guard CtorDecl.satisfiesExplicitRule ⟨2, 0, true, false⟩

/-! ## Complexity vocabulary -/

/-- "𝒪(size)" for the complexity columns of the requirement tables: `cost` is
bounded by a constant multiple of `size` (plus a constant). -/
def BigO {α : Type} (cost size : α → Nat) : Prop := ∃ c, ∀ a, cost a ≤ c * size a + c

/-- "constant" complexity in the requirement tables. -/
def ConstantCost {α : Type} (cost : α → Nat) : Prop := ∃ c, ∀ a, cost a ≤ c

/-- Constant cost is 𝒪 of anything. -/
theorem ConstantCost.bigO {α : Type} {cost : α → Nat} (h : ConstantCost cost) (size : α → Nat) :
    BigO cost size := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a => Nat.le_trans (hc a) (Nat.le_add_left _ _)⟩

/-! ## [rand.req.seedseq] -/

/-- [rand.req.seedseq]/1: the values a seed sequence produces: unsigned
integer values `i`, `0 ≤ i < 2³²`. -/
def seedBound : Nat := 2 ^ 32

/-- [rand.req.seedseq]/2, Table [tab:rand.req.seedseq]: a row of the table as
data: expression, return type, complexity. -/
structure ReqRow where
  expression : String
  returnType : String
  complexity : String
  deriving Repr, DecidableEq

/-- Table [tab:rand.req.seedseq], "Seed sequence requirements". -/
def seedSeqTable : List ReqRow := [
  ⟨"S::result_type", "T", ""⟩,
  ⟨"S()", "", "constant"⟩,
  ⟨"S(ib,ie)", "", "O(ie - ib)"⟩,
  ⟨"S(il)", "", "same as S(il.begin(), il.end())"⟩,
  ⟨"q.generate(rb,re)", "void", "O(re - rb)"⟩,
  ⟨"r.size()", "size_t", "constant"⟩,
  ⟨"r.param(ob)", "void", "O(r.size())"⟩]

/-- [rand.req.seedseq]/2: the requirement on the types of the table's
variables: `S::result_type` is an unsigned integer type of at least 32 bits;
`ib`, `ie`, `rb`, `re` have an unsigned integer `value_type` of at least 32
bits. -/
def unsignedAtLeast32 (I : Implementation) (t : Fundamental) : Bool :=
  t.isUnsignedInteger && 32 ≤ I.width t

/-- [rand.req.seedseq]/1–2: a *seed sequence* "consumes a sequence of
integer-valued data and produces a requested number of unsigned integer values
`i`, `0 ≤ i < 2³²`, based on the consumed data". `S` is the abstract state of
the class. Iterator ranges are the lists they denote: `S(ib,ie)` takes the
elements of `[ib,ie)`, `generate(rb,re)` returns the `re - rb` values it
stores into `[rb,re)` and the new state of `q`, `param(ob)` returns the values
it writes to `ob`. -/
structure SeedSeq (S : Type) where
  /-- `S()`. -/
  default : S
  /-- `S(ib,ie)`: the internal state depends on (some or all of the bits of)
  the supplied sequence — it is a function of it. `S(il)` is the same
  function applied to the elements of `il`. -/
  ofSeq : List Nat → S
  /-- `q.generate(rb,re)` with `n = re - rb`. The result depends on the state
  (hence on the sequence supplied to the constructor) and, through the
  returned state, possibly on the history of previous invocations. -/
  generate : S → Nat → List Nat × S
  /-- `r.size()` (`r` may be const: no new state). -/
  size : S → Nat
  /-- `r.param(ob)`. -/
  param : S → List Nat
  /-- "fills the supplied sequence `[rb,re)`": exactly `re - rb` values. -/
  generate_length : ∀ q n, (generate q n).1.length = n
  /-- "with 32-bit quantities". -/
  generate_bound : ∀ q n, ∀ v ∈ (generate q n).1, v < seedBound
  /-- "Does nothing if `rb == re`." -/
  generate_zero : ∀ q, (generate q 0).2 = q
  /-- `r.size()`: "The number of 32-bit units that would be copied by a call
  to `r.param`." -/
  size_eq : ∀ r, size r = (param r).length
  /-- `param` copies "a sequence of 32-bit units". -/
  param_bound : ∀ r, ∀ v ∈ param r, v < seedBound

namespace SeedSeq

variable {S : Type} (Q : SeedSeq S)

/-- [rand.req.seedseq]/2: `S(il)`: "Same as `S(il.begin(), il.end())`". -/
def ofInitList (il : List Nat) : S := Q.ofSeq il

/-- [rand.req.seedseq]/2: what can be observed of a seed sequence: the values
produced by a series of `generate` calls of the given lengths. -/
def observe (q : S) : List Nat → List (List Nat)
  | [] => []
  | n :: ns => (Q.generate q n).1 :: observe (Q.generate q n).2 ns

/-- [rand.req.seedseq]/2: two states are *indistinguishable* when every
series of `generate` calls produces the same values (and they report the
same `param`). -/
def Indistinguishable (a b : S) : Prop :=
  Q.param a = Q.param b ∧ ∀ ns, Q.observe a ns = Q.observe b ns

/-- [rand.req.seedseq]/2, row `r.param(ob)`: the copied sequence "can be
provided to the constructor of a second object of type `S`, and … would
reproduce in that second object a state indistinguishable from the state of
the first object". This is a requirement relating `param` to construction
from a sequence; it applies to states that were themselves constructed
(`default` or `ofSeq`) and to which `generate` was possibly applied — hence it
is stated for the states reachable by construction. -/
def ParamReproduces : Prop :=
  ∀ l, Q.Indistinguishable (Q.ofSeq (Q.param (Q.ofSeq l))) (Q.ofSeq l)

/-- [rand.req.seedseq]/2, row `S()`: "Creates a seed sequence with the same
initial state as all other default-constructed seed sequences of type `S`":
default construction is a constant, so any two are indistinguishable. -/
theorem default_indistinguishable : Q.Indistinguishable Q.default Q.default := ⟨rfl, fun _ => rfl⟩

/-- Indistinguishability is reflexive. -/
theorem Indistinguishable.refl (a : S) : Q.Indistinguishable a a := ⟨rfl, fun _ => rfl⟩

/-- Indistinguishability is symmetric. -/
theorem Indistinguishable.symm {a b : S} (h : Q.Indistinguishable a b) :
    Q.Indistinguishable b a := ⟨h.1.symm, fun ns => (h.2 ns).symm⟩

/-- Indistinguishability is transitive. -/
theorem Indistinguishable.trans {a b c : S} (h₁ : Q.Indistinguishable a b)
    (h₂ : Q.Indistinguishable b c) : Q.Indistinguishable a c :=
  ⟨h₁.1.trans h₂.1, fun ns => (h₁.2 ns).trans (h₂.2 ns)⟩

/-- [rand.req.seedseq]/2: `q.generate(rb,re)` with `rb == re` produces
nothing and leaves `q` as it was. -/
theorem generate_zero_nil (q : S) : Q.generate q 0 = ([], q) := by
  have h := Q.generate_length q 0
  have h2 := Q.generate_zero q
  cases hg : Q.generate q 0 with
  | mk l s => rw [hg] at h h2; simp at h; simp_all

/-- [rand.req.seedseq]/2, Complexity column: cost functions for the
operations and the bounds the table states: `S()` constant; `S(ib,ie)`
𝒪(`ie - ib`); `generate` 𝒪(`re - rb`); `size` constant; `param`
𝒪(`r.size()`). -/
structure Complexity (defaultCost : Nat) (ofSeqCost : List Nat → Nat)
    (generateCost : S × Nat → Nat) (sizeCost paramCost : S → Nat) : Prop where
  ofSeq : BigO ofSeqCost List.length
  generate : BigO generateCost (·.2)
  size : ConstantCost sizeCost
  param : BigO paramCost Q.size

end SeedSeq

/-- The state of the example seed sequence: stored 32-bit units. -/
structure StoreSeq where
  vals : List Nat
  bound : ∀ v ∈ vals, v < seedBound

/-- `generate` of the example: cycles through the stored units, adding the
position (reduced to 32 bits). -/
def StoreSeq.gen (s : StoreSeq) (n : Nat) : List Nat :=
  (List.range n).map fun i => (s.vals.getD (i % s.vals.length) 0 + i) % seedBound

/-- An example seed sequence meeting [rand.req.seedseq]: it stores the
supplied values reduced modulo 2³². -/
def storeSeq : SeedSeq StoreSeq where
  default := ⟨[], by simp⟩
  ofSeq := fun l => ⟨l.map (· % seedBound), by
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact Nat.mod_lt _ (by decide)⟩
  generate := fun s n => (s.gen n, s)
  size := fun s => s.vals.length
  param := fun s => s.vals
  generate_length := by simp [StoreSeq.gen]
  generate_bound := by
    intro q n v hv
    simp only [StoreSeq.gen, List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact Nat.mod_lt _ (by decide)
  generate_zero := fun _ => rfl
  size_eq := fun _ => rfl
  param_bound := fun r => r.bound

/-- Reducing values that are already below 2³² changes nothing. -/
theorem map_mod_seedBound (l : List Nat) (h : ∀ v ∈ l, v < seedBound) :
    l.map (· % seedBound) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons]
    rw [Nat.mod_eq_of_lt (h a (by simp)), ih (fun v hv => h v (by simp [hv]))]

/-- [rand.req.seedseq]/2: the example reproduces its state from `param`. -/
theorem storeSeq_paramReproduces : storeSeq.ParamReproduces := by
  intro l
  have : storeSeq.ofSeq (storeSeq.param (storeSeq.ofSeq l)) = storeSeq.ofSeq l := by
    show StoreSeq.mk _ _ = StoreSeq.mk _ _
    congr 1
    exact map_mod_seedBound _ (storeSeq.ofSeq l).bound
  rw [this]
  exact SeedSeq.Indistinguishable.refl _ _

#guard seedSeqTable.length == 7
#guard (storeSeq.generate (storeSeq.ofSeq [1, 2, 3]) 5).1 == [1, 3, 5, 4, 6]
#guard (storeSeq.generate (storeSeq.ofSeq [2 ^ 32 + 7]) 2).1 == [7, 8]
#guard storeSeq.size (storeSeq.ofInitList [5, 6]) == 2
#guard storeSeq.param (storeSeq.ofSeq [2 ^ 32 + 7, 3]) == [7, 3]
#guard storeSeq.observe (storeSeq.ofSeq [1]) [2, 0, 1] == [[1, 2], [], [1]]

/-! ## [rand.req.urng] -/

/-- [rand.req.urng]: the compile-time facts about a type `G` that the concept
`uniform_random_bit_generator` inspects: whether `G&` is invocable with no
arguments, `invoke_result_t<G&>`, the types of `G::min()` and `G::max()`
(`none` if the expression is invalid) and their constant values. -/
structure UrbgTypeFacts where
  invocable : Bool
  resultType : Fundamental
  minType : Option Fundamental
  maxType : Option Fundamental
  minValue : Nat
  maxValue : Nat
  /-- The nested *typedef-name* `result_type`, if provided ([rand.req.urng]/3). -/
  nestedResultType : Option Fundamental
  deriving Repr, DecidableEq

/-- `unsigned_integral<T>` ([concepts.arithmetic]): `integral<T>` and not
`signed_integral<T>`. -/
def unsignedIntegralConcept (I : Implementation) (t : Fundamental) : Bool :=
  t.isIntegral && !I.isSigned t

/-- [rand.req.urng]: the concept `uniform_random_bit_generator<G>`:
`invocable<G&> && unsigned_integral<invoke_result_t<G&>>`, `G::min()` and
`G::max()` have exactly the type `invoke_result_t<G&>`, and
`G::min() < G::max()` as a constant expression. -/
def satisfiesUrbgConcept (I : Implementation) (G : UrbgTypeFacts) : Bool :=
  G.invocable && unsignedIntegralConcept I G.resultType &&
  G.minType == some G.resultType && G.maxType == some G.resultType &&
  decide (G.minValue < G.maxValue)

/-- [rand.req.urng]/1–2: a *uniform random bit generator* `g` of type `G`: "a
function object returning unsigned integer values such that each value in the
range of possible results has (ideally) equal probability of being returned".
`G` is the abstract state; `call` is `g()`, returning the value and the new
state. The fields are the semantic requirements of paragraph 2. -/
structure URBG (G : Type) where
  /-- `G::min()`. -/
  min : Nat
  /-- `G::max()`. -/
  max : Nat
  /-- `g()`. -/
  call : G → Nat × G
  /-- The concept's `requires bool_constant<(G::min() < G::max())>::value`. -/
  min_lt_max : min < max
  /-- `G::min() <= g()`. -/
  min_le : ∀ g, min ≤ (call g).1
  /-- `g() <= G::max()`. -/
  le_max : ∀ g, (call g).1 ≤ max

namespace URBG

variable {G : Type} (U : URBG G)

/-- [rand.req.urng]: `n` successive invocations `g()`: the values returned
and the final state. -/
def run (g : G) : Nat → List Nat × G
  | 0 => ([], g)
  | n + 1 => ((U.call g).1 :: (run (U.call g).2 n).1, (run (U.call g).2 n).2)

/-- [rand.req.urng]/2: every value produced is in `[G::min(), G::max()]`. -/
theorem run_bounds (g : G) (n : Nat) : ∀ v ∈ (U.run g n).1, U.min ≤ v ∧ v ≤ U.max := by
  induction n generalizing g with
  | zero => simp [run]
  | succ n ih =>
    intro v hv
    simp only [run, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨U.min_le g, U.le_max g⟩
    · exact ih _ v hv

/-- [rand.req.urng]: `run` produces exactly `n` values. -/
theorem run_length (g : G) (n : Nat) : (U.run g n).1.length = n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp [run, ih]

/-- [rand.req.urng]: "the range of possible results" has at least two
values. -/
theorem range_nontrivial : 2 ≤ U.max - U.min + 1 := by have := U.min_lt_max; omega

/-- The total cost of `n` successive invocations, given the cost of one
invocation in each state. -/
def totalCost (cost : G → Nat) (g : G) : Nat → Nat
  | 0 => 0
  | n + 1 => cost g + totalCost cost (U.call g).2 n

/-- [rand.req.urng]/2: "`g()` has amortized constant complexity": the total
cost of any `n` successive invocations is bounded by a constant multiple of
`n` (plus a constant). -/
def AmortizedConstant (cost : G → Nat) : Prop :=
  ∃ c, ∀ g n, U.totalCost cost g n ≤ c * n + c

/-- [rand.req.urng]/2: a constant worst-case cost is in particular amortized constant. -/
theorem amortized_of_constant (cost : G → Nat) (h : ConstantCost cost) :
    U.AmortizedConstant cost := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun g n => ?_⟩
  induction n generalizing g with
  | zero => simp [totalCost]
  | succ n ih =>
    have h1 := hc g
    have h2 := ih (U.call g).2
    simp only [totalCost, Nat.mul_succ]
    omega

end URBG

/-- [rand.req.urng]/3: "A class `G` meets the *uniform random bit generator*
requirements if `G` models `uniform_random_bit_generator`,
`invoke_result_t<G&>` is an unsigned integer type, and `G` provides a nested
*typedef-name* `result_type` that denotes the same type as
`invoke_result_t<G&>`." The semantic half of "models" is a `URBG` whose bounds
are those of the type. -/
def MeetsUrbgRequirements (I : Implementation) (F : UrbgTypeFacts) {G : Type} (U : URBG G)
    (cost : G → Nat) : Prop :=
  satisfiesUrbgConcept I F = true ∧ U.min = F.minValue ∧ U.max = F.maxValue ∧
  U.AmortizedConstant cost ∧
  F.resultType.isUnsignedInteger = true ∧ F.nestedResultType = some F.resultType

/-- [rand.req.urng]/3: the syntactic part of the requirements. -/
def meetsUrbgTypeRequirements (I : Implementation) (F : UrbgTypeFacts) : Bool :=
  satisfiesUrbgConcept I F && F.resultType.isUnsignedInteger &&
  F.nestedResultType == some F.resultType

/-- [rand.req.urng]: the concept rejects `min() >= max()`. -/
theorem not_urbg_of_min_ge_max (I : Implementation) (F : UrbgTypeFacts)
    (h : F.maxValue ≤ F.minValue) : satisfiesUrbgConcept I F = false := by
  have : ¬ F.minValue < F.maxValue := by omega
  simp [satisfiesUrbgConcept, this]

/-- [rand.req.urng]: the concept rejects `min()`/`max()` of another type
(`same_as`, not merely convertible). -/
theorem not_urbg_of_min_type (I : Implementation) (F : UrbgTypeFacts)
    (h : F.minType ≠ some F.resultType) : satisfiesUrbgConcept I F = false := by
  simp [satisfiesUrbgConcept, h]

/-- An example generator: a 4-bit counter. -/
def counterURBG : URBG Nat where
  min := 0
  max := 15
  call := fun g => (g % 16, g + 1)
  min_lt_max := by decide
  min_le := fun _ => Nat.zero_le _
  le_max := fun g => by have := Nat.mod_lt g (show 16 > 0 by decide); simp only; omega

#guard (counterURBG.run 14 4).1 == [14, 15, 0, 1]
#guard counterURBG.totalCost (fun _ => 1) 0 10 == 10

end CppStd.Numerics.Part01
