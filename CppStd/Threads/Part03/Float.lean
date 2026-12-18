import CppStd.Threads.Part03.Int

/-!
# [atomics.types.float] Specializations for floating-point types

Floating-point values are modeled abstractly ([basic.fundamental], [expr.pre]):
a NaN with a payload, a signed zero, a finite nonzero number or an infinity.
The arithmetic of the type (addition and subtraction, representability) is a
parameter `FloatArith`; the maximum/minimum computations follow the bullets of
[atomics.types.float].
-/

namespace CppStd.Threads.Part03

/-- Abstract floating-point values ([basic.fundamental]/12, [expr.pre]). -/
inductive FP where
  /-- A NaN with the given payload. -/
  | nan (payload : Nat)
  /-- A signed zero. -/
  | zero (neg : Bool)
  /-- A finite nonzero number: sign and nonzero magnitude. -/
  | num (neg : Bool) (mag : Nat)
  /-- A signed infinity. -/
  | inf (neg : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [atomics.types.float]/1: the types for which the floating-point
specializations are provided: all cv-unqualified floating-point types. -/
def Fundamental.hasFloatSpecialization (t : Fundamental) : Bool := t.isFloatingPoint

/-- [atomics.types.float]/1: "The atomic floating-point specializations are
standard-layout structs. They each have a trivial destructor." -/
def atomicFloatProps : ClassProps := ClassProps.standardLayoutStruct

/-! ## Keys -/

/-- The `key` of `fetch_key` / `store_key` for floating-point types
([atomics.types.float]). -/
inductive FloatKey where
  /-- `add`, operator `+` (Table [atomic.types.int.comp]). -/
  | add
  /-- `sub`, operator `-` (Table [atomic.types.int.comp]). -/
  | sub
  /-- `max`: as if by `fmaximum_num`, with the exceptions listed below. -/
  | max
  /-- `min`: as if by `fminimum_num`, with the exceptions listed below. -/
  | min
  /-- `fmaximum`: as if by `fmaximum`. -/
  | fmaximum
  /-- `fminimum`: as if by `fminimum`. -/
  | fminimum
  /-- `fmaximum_num`: as if by `fmaximum_num`. -/
  | fmaximumNum
  /-- `fminimum_num`: as if by `fminimum_num`. -/
  | fminimumNum
  deriving Repr, DecidableEq, Inhabited

/-- Spelling of the key in member names. -/
def FloatKey.name : FloatKey → String
  | .add => "add" | .sub => "sub" | .max => "max" | .min => "min"
  | .fmaximum => "fmaximum" | .fminimum => "fminimum"
  | .fmaximumNum => "fmaximum_num" | .fminimumNum => "fminimum_num"

/-- The keys of the floating-point specializations. -/
def FloatKey.all : List FloatKey :=
  [.add, .sub, .max, .min, .fmaximum, .fminimum, .fmaximumNum, .fminimumNum]

/-- [atomics.types.float]/3: "The correspondence among key, operator, and
computation is specified in Table [atomic.types.int.comp], except for the keys
`max`, `min`, `fmaximum`, `fminimum`, `fmaximum_num`, and `fminimum_num`, which
are specified below." -/
def FloatKey.toArithKey : FloatKey → Option ArithKey
  | .add => some .add
  | .sub => some .sub
  | _ => none

theorem FloatKey.toArithKey_none_iff (k : FloatKey) :
    k.toArithKey = none ↔ k ∈ FloatKey.all ∧ k ≠ .add ∧ k ≠ .sub := by
  cases k <;> decide

/-- The keys that have an operator and hence an `operator op=`: `+=` and `-=`. -/
def FloatKey.compoundKeys : List FloatKey := [.add, .sub]

theorem FloatKey.mem_compoundKeys_iff (k : FloatKey) : k ∈ FloatKey.compoundKeys ↔ k = .add ∨ k = .sub := by
  cases k <;> decide

/-! ## Synopsis -/

/-- The operations of the floating-point specializations listed in
[atomics.types.float]. -/
def floatOperations : List Member :=
  [Member.isLockFree, .store, .assign, .load, .conv, .exchange, .casWeak, .casStrong, .wait,
    .notifyOne, .notifyAll] ++
  (FloatKey.all.map (Member.fetch ·.name) ++
   FloatKey.all.map (Member.storeKey ·.name) ++
   FloatKey.compoundKeys.map (Member.opAssign ·.name))

/-- The synopsis of [atomics.types.float]: like the primary template with the
arithmetic members; every operation has a `volatile` and a `constexpr`
overload, both constructors are `constexpr noexcept`, and the copy operations
are deleted. -/
def floatSynopsis : List (Member × List Overload) :=
  [(.ctorDefault, Overload.ctor true), (.ctorValue, Overload.ctor true),
   (.copyCtor, [⟨false, false, false, true⟩]),
   (.copyAssign, [⟨false, false, false, true⟩, ⟨true, false, false, true⟩])] ++
  floatOperations.map (fun m => (m, Overload.pair))

theorem floatSynopsis_lookup :
    floatOperations.all (fun m => floatSynopsis.lookup m == some (Overload.pair false)) := by
  rw [show Overload.pair false = Overload.pair from rfl]
  decide

/-- Every overload in the synopsis of the floating-point specializations is
`noexcept` unless it is a deleted copy operation. -/
theorem floatSynopsis_noexcept :
    ∀ m ∈ floatSynopsis, ∀ o ∈ m.2, o.deleted = true ∨ o.noexcept = true := by
  intro m hm o ho
  rcases List.mem_append.1 hm with hm | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rcases List.mem_singleton.1 ho with rfl; exact Or.inr rfl
    · rcases List.mem_singleton.1 ho with rfl; exact Or.inr rfl
    · rcases List.mem_singleton.1 ho with rfl; exact Or.inl rfl
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact Or.inl rfl
      · rcases List.mem_cons.1 ho with rfl | ho
        · exact Or.inl rfl
        · exact absurd ho (by simp)
  · obtain ⟨m', _, rfl⟩ := List.mem_map.1 hm
    rcases List.mem_cons.1 ho with rfl | ho
    · exact Or.inr rfl
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact Or.inr rfl
      · exact absurd ho (by simp)

theorem floatSynopsis_constexpr_iff_not_volatile (m : Member) (o : Overload)
    (hm : m ∈ floatOperations) (ho : o ∈ ((floatSynopsis.lookup m).getD [])) :
    o.constexpr = !o.volatile := by
  have h := List.all_eq_true.1 floatSynopsis_lookup m hm
  rw [beq_iff_eq] at h
  rw [h] at ho
  exact Overload.mem_pair ho

/-! ## Ordering of floating-point values -/

/-- Whether a value is a NaN. -/
def FP.isNaN : FP → Bool
  | .nan _ => true
  | _ => false

/-- Whether a value is a (signed) zero. -/
def FP.isZero : FP → Bool
  | .zero _ => true
  | _ => false

/-- Sign of a value: `true` if negative. -/
def FP.neg : FP → Bool
  | .nan _ => false
  | .zero n | .num n _ | .inf n => n

/-- Order key of a non-NaN value: `(sign, magnitude)` with zeros at sign 0 and
infinities beyond all finite magnitudes. -/
def FP.key : FP → Int × Nat
  | .nan _ => (0, 0)
  | .zero _ => (0, 0)
  | .num neg m => (if neg then -1 else 1, m)
  | .inf neg => (if neg then -2 else 2, 0)

/-- Key comparison (lexicographic; magnitudes are reversed for negative signs). -/
def keyLt (p q : Int × Nat) : Bool :=
  if p.1 < q.1 then true
  else if p.1 = q.1 then (if p.1 < 0 then q.2 < p.2 else p.2 < q.2)
  else false

/-- `x < y` for floating-point values: false if either is a NaN ([expr.rel]). -/
def FP.lt (x y : FP) : Bool :=
  if x.isNaN || y.isNaN then false else keyLt x.key y.key

/-- `x == y` for floating-point values: false if either is a NaN; `+0 == -0`. -/
def FP.eq (x y : FP) : Bool :=
  !(x.isNaN || y.isNaN) && x.key = y.key

theorem FP.eq_refl (x : FP) (h : x.isNaN = false) : x.eq x = true := by
  simp [FP.eq, h]

theorem FP.lt_irrefl (x : FP) (h : x.isNaN = false) : x.lt x = false := by
  simp [FP.lt, h, keyLt]

theorem FP.not_lt_of_eq (x y : FP) (h : x.eq y = true) : x.lt y = false ∧ y.lt x = false := by
  have h3 : x.key = y.key := by
    simp only [FP.eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h
    exact h.2
  have hn' : (y.isNaN || x.isNaN) = (x.isNaN || y.isNaN) := by simp [Bool.or_comm]
  by_cases hn : (x.isNaN || y.isNaN) = true
  · simp only [FP.lt, if_pos hn, if_pos (hn' ▸ hn), and_true]
  · simp only [FP.lt, if_neg hn, if_neg (hn' ▸ hn)]
    simp [keyLt, h3]

theorem FP.not_lt_of_eq' (x y : FP) (h : x.eq y = true) : y.lt x = false :=
  (FP.not_lt_of_eq x y h).2

theorem FP.eq_symm (x y : FP) : x.eq y = y.eq x := by
  simp [FP.eq, Bool.and_comm, eq_comm]

/-! ## The computations -/

/-- The arithmetic of a floating-point type: addition, subtraction and
representability are parameters ([expr.add], [expr.pre], [basic.fundamental]). -/
structure FloatArith where
  /-- Whether a value is a representable value of the floating-point type. -/
  representable : FP → Bool
  /-- Addition of the floating-point type (`x + y`), before any consideration
  of representability. -/
  add : FP → FP → FP
  /-- Subtraction of the floating-point type (`x - y`). -/
  sub : FP → FP → FP

/-- [c.math] `fmaximum(x, y)`: the larger value; if one argument is a NaN, the
other; if both are NaN, a NaN; `fmaximum(+0, -0) = +0`. -/
def fpMaximum (x y : FP) : FP :=
  if x.isNaN then y
  else if y.isNaN then x
  else if x.lt y then y
  else if y.lt x then x
  else if x.isZero && x.neg != y.neg then .zero false
  else x

/-- [c.math] `fminimum(x, y)`: the smaller value; if one argument is a NaN, the
other; if both are NaN, a NaN; `fminimum(+0, -0) = -0`. -/
def fpMinimum (x y : FP) : FP :=
  if x.isNaN then y
  else if y.isNaN then x
  else if y.lt x then y
  else if x.lt y then x
  else if x.isZero && x.neg != y.neg then .zero true
  else x

/-- The possible results of a maximum/minimum computation ([atomics.types.float]). -/
inductive MaxMinOutcome where
  /-- A single determined value. -/
  | value (r : FP)
  /-- Either of two values (unspecified which). -/
  | either (a b : FP)
  /-- An unspecified NaN value. -/
  | anyNaN
  deriving Repr, DecidableEq

/-- The values a `MaxMinOutcome` allows. -/
def MaxMinOutcomeAllows (o : MaxMinOutcome) (r : FP) : Prop :=
  match o with
  | .value v => r = v
  | .either a b => r = a ∨ r = b
  | .anyNaN => r.isNaN = true

/-- [c.math] `fmaximum_num(x, y)`: the larger value, NaNs treated as missing
data; if both are NaN, a NaN; if the values compare equal (differently signed
zeros), either. -/
def fpMaximumNum (x y : FP) : MaxMinOutcome :=
  if x.isNaN then (if y.isNaN then .anyNaN else .value y)
  else if y.isNaN then .value x
  else if x.lt y then .value y
  else if y.lt x then .value x
  else if x.isZero && x.neg != y.neg then .either x y
  else .value x

/-- [c.math] `fminimum_num(x, y)`: the smaller value, NaNs treated as missing
data. -/
def fpMinimumNum (x y : FP) : MaxMinOutcome :=
  if x.isNaN then (if y.isNaN then .anyNaN else .value y)
  else if y.isNaN then .value x
  else if y.lt x then .value y
  else if x.lt y then .value x
  else if x.isZero && x.neg != y.neg then .either x y
  else .value x


/-- [atomics.types.float]/6, third bullet: `fetch_max` is "performed as if by
`fmaximum_num` ... except that: if both arguments are NaN, an unspecified NaN
value replaces the value pointed to by `this`; if exactly one argument is a
NaN, either the other argument or an unspecified NaN value replaces the value
pointed to by `this`; if the arguments are differently signed zeros, which of
these values replaces the value pointed to by this is unspecified." -/
def fetchMax (this arg : FP) : MaxMinOutcome :=
  if this.isNaN && arg.isNaN then .anyNaN
  else if this.isNaN || arg.isNaN then
    .either (if this.isNaN then arg else this) (.nan 0)
  else fpMaximumNum this arg

/-- The same for `fetch_min`. -/
def fetchMin (this arg : FP) : MaxMinOutcome :=
  if this.isNaN && arg.isNaN then .anyNaN
  else if this.isNaN || arg.isNaN then
    .either (if this.isNaN then arg else this) (.nan 0)
  else fpMinimumNum this arg

/-- For arguments that are not NaN, `fetch_max` is exactly `fmaximum_num`. -/
theorem fetchMax_nonNaN {x y : FP} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    fetchMax x y = fpMaximumNum x y := by
  simp [fetchMax, hx, hy]

/-- For arguments that are not NaN and not differently signed zeros,
`fetch_max` agrees with `fmaximum`. -/
theorem fetchMax_eq_fmaximum {x y : FP} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : (x.isZero && x.neg != y.neg) = false) :
    MaxMinOutcomeAllows (fetchMax x y) r ↔ r = fpMaximum x y := by
  rw [fetchMax_nonNaN hx hy]
  unfold fpMaximumNum fpMaximum
  simp only [hx, hy, Bool.false_eq_true, reduceIte]
  by_cases h1 : x.lt y = true
  · simp only [if_pos h1]; simp [MaxMinOutcomeAllows]
  · simp only [if_neg h1]
    by_cases h2 : y.lt x = true
    · simp only [if_pos h2]; simp [MaxMinOutcomeAllows]
    · simp only [if_neg h2, hz, Bool.false_eq_true, reduceIte]
      simp [MaxMinOutcomeAllows]

def FloatKey.maxMin : FloatKey → Option (FP → FP → MaxMinOutcome)
  | .max => some fetchMax
  | .min => some fetchMin
  | .fmaximum => some (fun x y => .value (fpMaximum x y))
  | .fminimum => some (fun x y => .value (fpMinimum x y))
  | .fmaximumNum => some fpMaximumNum
  | .fminimumNum => some fpMinimumNum
  | .add | .sub => none

/-- The keys that have a maximum/minimum computation. -/
theorem FloatKey.maxMin_isSome_iff (k : FloatKey) : k.maxMin.isSome = true ↔ k ∈ FloatKey.all ∧ k ≠ .add ∧ k ≠ .sub := by
  cases k <;> decide

/-! ## Members -/

/-- [atomics.types.float], Remarks: "If the result is not a representable value
for its type the result is unspecified, but the operations otherwise have no
undefined behavior." Outcome of an arithmetic operation. -/
inductive ArithOutcome (V : Type) where
  /-- The determined, representable value. -/
  | value (r : V)
  /-- The result is not representable: unspecified. -/
  | unspecified
  deriving Repr, DecidableEq

/-- Values allowed by an arithmetic outcome: the value, or anything. -/
def ArithOutcomeAllows (o : ArithOutcome V) (r : V) : Prop :=
  match o with
  | .value v => r = v
  | .unspecified => True

/-- Behavior class of an arithmetic operation: defined unless the result is
not representable, in which case it is unspecified. -/
def ArithOutcome.behavior (o : ArithOutcome V) : BehaviorClass :=
  match o with
  | .value _ => .defined
  | .unspecified => .unspecified

/-- Behavior class of a maximum/minimum operation: unspecified if it allows an
unspecified NaN or a choice. -/
def MaxMinOutcome.behavior (o : MaxMinOutcome) : BehaviorClass :=
  match o with
  | .value _ => .defined
  | .either _ _ | .anyNaN => .unspecified

/-- The floating-point specialization `atomic<T>` with arithmetic `A`: the
primary operations plus the arithmetic and modify-write members of
[atomics.types.float]. -/
structure FloatAtomicOps (A : FloatArith) extends AtomicOps FP (ValueReprEq.ofDecidableEq FP) where
  /-- `fetch_key(operand, order)`: the returned value and the post-state. -/
  fetch : MemoryOrder → FloatKey → FP → FP → FP × FP
  /-- Returns: "Atomically, the value pointed to by `this` immediately before
  the effects". -/
  fetch_returns : ∀ o k operand v, (fetch o k operand v).1 = v
  /-- Effects: the post-state is a result of the computation: the arithmetic
  result when it is representable, otherwise an unspecified value; a result
  allowed by the maximum/minimum computation for the other keys. -/
  fetch_effect : ∀ o k operand v, match k with
    | FloatKey.add => ArithOutcomeAllows (if A.representable (A.add v operand) then ArithOutcome.value (A.add v operand) else ArithOutcome.unspecified) (fetch o k operand v).2
    | FloatKey.sub => ArithOutcomeAllows (if A.representable (A.sub v operand) then ArithOutcome.value (A.sub v operand) else ArithOutcome.unspecified) (fetch o k operand v).2
    | _ => MaxMinOutcomeAllows ((k.maxMin.getD (fun _ _ => .anyNaN)) v operand) (fetch o k operand v).2
  /-- `store_key(operand, order)`: the post-state. -/
  storeKey : MemoryOrder → FloatKey → FP → FP → FP
  /-- Effects of the atomic modify-write operations, as for `fetch_key`. -/
  storeKey_effect : ∀ o k operand v, match k with
    | FloatKey.add => ArithOutcomeAllows (if A.representable (A.add v operand) then ArithOutcome.value (A.add v operand) else ArithOutcome.unspecified) (storeKey o k operand v)
    | FloatKey.sub => ArithOutcomeAllows (if A.representable (A.sub v operand) then ArithOutcome.value (A.sub v operand) else ArithOutcome.unspecified) (storeKey o k operand v)
    | _ => MaxMinOutcomeAllows ((k.maxMin.getD (fun _ _ => .anyNaN)) v operand) (storeKey o k operand v)
  /-- `operator op=(operand)`: "Equivalent to: `return fetch_key(operand) op
  operand;`" with the operator of Table [atomic.types.int.comp] (`+=`, `-=`). -/
  opAssign : MemoryOrder → FloatKey → FP → FP → FP × FP
  opAssign_spec : ∀ o k operand v, k ∈ FloatKey.compoundKeys →
    opAssign o k operand v =
      ((if k = .add then A.add else A.sub) (fetch o k operand v).2 operand, (fetch o k operand v).2)

/-- [atomics.types.float]/5 and /7: the arithmetic (`fetch_add`, `fetch_sub`,
`store_add`, `store_sub`, `operator+=`, `operator-=`) has defined behavior when
its result is representable and unspecified behavior otherwise, but never
undefined behavior. -/
theorem FloatArith.add_behavior (A : FloatArith) (x y : FP) :
    (ArithOutcome.behavior (if A.representable (A.add x y) then ArithOutcome.value (A.add x y) else .unspecified) ≠ BehaviorClass.undefined) := by
  cases h : A.representable (A.add x y) <;> simp [ArithOutcome.behavior, h]

/-- [atomics.types.float]/5, bullets: for non-NaN arguments `fetch_fmaximum`
computes `fmaximum`, and `fetch_fmaximum_num` computes `fmaximum_num`. -/
theorem fmaximumNum_nonNaN {x y : FP} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : (x.isZero && x.neg != y.neg) = false) : fpMaximumNum x y = .value (fpMaximum x y) := by
  unfold fpMaximumNum fpMaximum
  rw [hx, hy]
  simp only [Bool.false_eq_true, if_false, hz, if_false]
  by_cases h1 : x.lt y = true
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : y.lt x = true
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

/-- [atomics.types.float]/7 (Recommended): "The implementation of `fetch_max`
and `fetch_min` should treat negative zero as smaller than positive zero." -/
def RecommendedMaxMin (fetchMax fetchMin : FP → FP → MaxMinOutcome) : Prop :=
  ∀ x y r, x.isZero = true → y.isZero = true → x.neg != y.neg →
    (MaxMinOutcomeAllows (fetchMax x y) r → r = FP.zero false) ∧
    (MaxMinOutcomeAllows (fetchMin x y) r → r = FP.zero true)

theorem FP.isZero_eq_true_iff (x : FP) : x.isZero = true ↔ x = FP.zero true ∨ x = FP.zero false := by
  cases x <;> simp [FP.isZero]

/-- The recommended practice is consistent with the specification: replacing
differently signed zeros by the larger (resp. smaller) zero is one of the
results the specification allows. -/
theorem recommendedMaxMin_allowed {x y : FP} (hx : x.isZero = true) (hy : y.isZero = true)
    (hz : x.neg != y.neg) :
    MaxMinOutcomeAllows (fetchMax x y) (FP.zero false) ∧
      MaxMinOutcomeAllows (fetchMin x y) (FP.zero true) := by
  obtain rfl | rfl := (FP.isZero_eq_true_iff x).1 hx
  · obtain rfl | rfl := (FP.isZero_eq_true_iff y).1 hy
    · simp at hz
    · simp [fetchMax, fetchMin, fpMaximumNum, fpMinimumNum, MaxMinOutcomeAllows, FP.isNaN, FP.lt, keyLt, FP.key, FP.neg, FP.isZero] <;> decide
  · obtain rfl | rfl := (FP.isZero_eq_true_iff y).1 hy
    · simp [fetchMax, fetchMin, fpMaximumNum, fpMinimumNum, MaxMinOutcomeAllows, FP.isNaN, FP.lt, keyLt, FP.key, FP.neg, FP.isZero] <;> decide
    · simp at hz

/-- A `fetch_max`/`fetch_min` pair following the recommended practice. -/
def recommendedFetchMax (x y : FP) : MaxMinOutcome :=
  if x.isZero && y.isZero && x.neg != y.neg then .value (FP.zero false) else fetchMax x y

def recommendedFetchMin (x y : FP) : MaxMinOutcome :=
  if x.isZero && y.isZero && x.neg != y.neg then .value (FP.zero true) else fetchMin x y

/-- The recommended pair treats negative zero as smaller than positive zero,
and otherwise behaves as specified. -/
theorem recommendedFetchMaxMin_spec :
    RecommendedMaxMin recommendedFetchMax recommendedFetchMin := by
  intro x y r hx hy hz
  simp only [recommendedFetchMax, recommendedFetchMin, hx, hy, hz, Bool.and_eq_true, ite_cond_eq_true,
    MaxMinOutcomeAllows]
  exact ⟨fun h => h, fun h => h⟩

/-! ## Checks -/

example : fpMaximum (FP.num false 3) (FP.nan 7) = FP.num false 3 := by decide
example : fpMaximum (FP.zero false) (FP.zero true) = FP.zero false := by decide
example : fpMinimum (FP.zero false) (FP.zero true) = FP.zero true := by decide
example : fpMaximumNum (FP.zero false) (FP.zero true) = .either (FP.zero false) (FP.zero true) := by decide
example : fetchMax (FP.nan 1) (FP.nan 2) = .anyNaN := by decide
example : fetchMax (FP.nan 1) (FP.num false 1) = .either (FP.num false 1) (FP.nan 0) := by decide
example : fpMaximum (FP.num true 5) (FP.num true 2) = FP.num true 2 := by decide
example : fpMaximum (FP.zero true) (FP.zero true) = FP.zero true := by decide
example : fpMinimum (FP.num true 5) (FP.num true 2) = FP.num true 5 := by decide
example : fpMaximum (FP.inf false) (FP.num false 100) = FP.inf false := by decide

end CppStd.Threads.Part03
