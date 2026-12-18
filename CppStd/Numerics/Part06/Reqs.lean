import CppStd.Numerics.Part06.Helpers

/-!
# [linalg.reqs] Requirements

* [linalg.reqs.val]: linear algebra value types model `exposconcept{scalar}` and
  their value-initialized object is an additive identity (unique).
* [linalg.reqs.alg]: the common requirements of all algorithms and classes: the
  operator whitelist for triangular solve algorithms and for the other
  algorithms, expressions over these operators and their evaluation in a
  semiring with noncommutative multiplication (a division ring for the
  triangular solves), the well-formedness precondition, the convertibility of
  addends to the output `value_type`, and the freedom to reorder addends and
  intermediate sums (`GENERALIZED_SUM`).
-/

namespace CppStd.Numerics.Part06

/-! ### [linalg.reqs.val] Linear algebra value types -/

/-- Where a linear algebra value type comes from ([linalg.reqs.val]/1). -/
inductive ValueTypeRole where
  /-- The `value_type` of an input or output `mdspan` parameter of a function
  in [linalg]. -/
  | mdspanValue
  /-- The `Scalar` template parameter of a function or class in [linalg]. -/
  | scalarTemplate
  deriving Repr, DecidableEq, Inhabited

/-- A linear algebra value type ([linalg.reqs.val]/1–3): a type playing one of
the roles of /1, with its addition, that models `exposconcept{scalar}` and
whose value-initialized object acts as the additive identity. -/
structure LAValueType (α : Type) where
  /-- The role that makes `α` a linear algebra value type ([linalg.reqs.val]/1). -/
  role : ValueTypeRole
  /-- A value-initialized object of type `α` ([dcl.init]). -/
  zero : α
  /-- Binary `operator+`. -/
  add : α → α → α
  /-- `α` models `semiregular`. -/
  semiregular : Bool
  /-- `is-mdspan<α>` ([linalg.helpers.concepts]). -/
  isMdspan : Bool
  /-- `is_execution_policy_v<α>`. -/
  isExecutionPolicy : Bool
  /-- [linalg.reqs.val]/2: `α` models `exposconcept{scalar}`. -/
  modelsScalar : TypeDesc.scalar ⟨isMdspan, 0, false, false, false, isExecutionPolicy, semiregular⟩ = true
  /-- [linalg.reqs.val]/3: the value-initialized object acts as the additive
  identity. -/
  additiveIdentity : ∀ x : α, add zero x = x ∧ add x zero = x

namespace LAValueType

/-- [linalg.reqs.val]/2: a linear algebra value type is not an `mdspan` and not
an execution policy, and is semiregular. -/
theorem not_mdspan {α : Type} (V : LAValueType α) : ¬ V.isMdspan := by
  have h := V.modelsScalar
  simp only [TypeDesc.scalar, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm; rw [h.1.2] at hm; exact Bool.noConfusion hm

/-- A linear algebra value type is not an execution policy. -/
theorem not_execution_policy {α : Type} (V : LAValueType α) : ¬ V.isExecutionPolicy := by
  have h := V.modelsScalar
  simp only [TypeDesc.scalar, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm; rw [h.2] at hm; exact Bool.noConfusion hm

theorem semiregular_eq_true {α : Type} (V : LAValueType α) : V.semiregular = true := by
  have h := V.modelsScalar
  simp only [TypeDesc.scalar, Bool.and_eq_true] at h
  exact h.1.1

/-- [linalg.reqs.val]/3: the additive identity is unique. If `e` also acts as
an identity on the left, then `e = zero`. -/
theorem additiveIdentity_unique {α : Type} (V : LAValueType α) (e : α)
    (h : ∀ x : α, V.add e x = x) : e = V.zero := by
  have h1 := h V.zero
  have h2 := (V.additiveIdentity e).2
  rw [← h2]
  exact h1

/-- Addition of a value-initialized object on the right is the identity. -/
theorem add_zero {α : Type} (V : LAValueType α) (x : α) : V.add x V.zero = x :=
  (V.additiveIdentity x).2

/-- Addition of a value-initialized object on the left is the identity. -/
theorem zero_add {α : Type} (V : LAValueType α) (x : α) : V.add V.zero x = x :=
  (V.additiveIdentity x).1

/-- The integers with addition, as a linear algebra value type whose value-initialized object is `0`. -/
def int : LAValueType Int where
  role := .scalarTemplate
  zero := 0
  add := fun x y => x + y
  semiregular := true
  isMdspan := false
  isExecutionPolicy := false
  modelsScalar := by decide
  additiveIdentity := fun x => ⟨Int.zero_add x, Int.add_zero x⟩

/-- `std::complex<T>` with addition, as a linear algebra value type. -/
def complexInt : LAValueType (Complex Int) where
  role := .scalarTemplate
  zero := ⟨0, 0⟩
  add := fun x y => x + y
  semiregular := true
  isMdspan := false
  isExecutionPolicy := false
  modelsScalar := by decide
  additiveIdentity := fun x => by
    cases x
    simp only [HAdd.hAdd, Add.add]
    constructor <;> simp

#guard LAValueType.int.role = .scalarTemplate
#guard complexInt.add complexInt.zero (Complex.mk 3 4) = Complex.mk 3 4
#guard LAValueType.complexInt.add (Complex.mk 1 2) (Complex.mk 3 (-2)) = Complex.mk 4 0

end LAValueType

/-! ### [linalg.reqs.alg] Operators and expressions -/

/-- The operators that [linalg.reqs.alg]/2 lets algorithms use. -/
inductive Op where
  /-- Binary `operator*`. -/
  | mul
  /-- `operator*=`. -/
  | mulAssign
  /-- The `divide(a, b)` function object of the triangular solve algorithms:
  interpreted as `a` times the multiplicative inverse of `b`. -/
  | divide
  /-- Unary `operator+`. -/
  | uplus
  /-- Binary `operator+`. -/
  | plus
  /-- `operator+=`. -/
  | addAssign
  /-- Unary `operator-`. -/
  | uminus
  /-- Binary `operator-`. -/
  | minus
  /-- `operator-=`. -/
  | subAssign
  /-- Assignment `operator=`. -/
  | assign
  deriving Repr, DecidableEq, Inhabited

/-- [linalg.reqs.alg]/2: the operators a triangular solve algorithm
([linalg.algs.blas2.trsv], [linalg.algs.blas3.trmm], [linalg.algs.blas3.trsm],
[linalg.algs.blas3.inplacetrsm]) uses. -/
def triangularSolveOps : List Op :=
  [.mul, .mulAssign, .divide, .uplus, .plus, .addAssign, .uminus, .minus, .subAssign, .assign]

/-- [linalg.reqs.alg]/2: the operators every other function in [linalg.algs.blas1],
[linalg.algs.blas2] and [linalg.algs.blas3] uses. -/
def blasOps : List Op := [.mul, .mulAssign, .plus, .addAssign, .assign]

/-- `blasOps` is a subset of `triangularSolveOps`. -/
theorem blasOps_subset : ∀ op ∈ blasOps, op ∈ triangularSolveOps := by
  decide

/-- The operators an algorithm may use: `triangularSolveOps` for a triangular
solve algorithm, `blasOps` otherwise. -/
def allowedOps (triangularSolve : Bool) : List Op :=
  if triangularSolve then triangularSolveOps else blasOps

/-- An expression over the operators of [linalg.reqs.alg]/2, with input values
as variables and value-initialized constants. -/
inductive Expr where
  /-- An input element (or value-initialized constant when the environment maps
  it so). -/
  | var (i : Nat)
  /-- A unary operation (`uplus`, `uminus`, `assign`). -/
  | unary (op : Op) (e : Expr)
  /-- A binary operation. -/
  | binary (op : Op) (e₁ e₂ : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- [linalg.reqs.alg]/2: the expression uses only operators in `allowed`. -/
def Expr.usesOnly (allowed : List Op) : Expr → Bool
  | .var _ => true
  | .unary op e => allowed.contains op && e.usesOnly allowed
  | .binary op e₁ e₂ => allowed.contains op && e₁.usesOnly allowed && e₂.usesOnly allowed

/-- The subexpressions of an expression that are operations (not variables). -/
def Expr.operations : Expr → List Expr
  | .var _ => []
  | .unary op e => .unary op e :: e.operations
  | .binary op e₁ e₂ => .binary op e₁ e₂ :: e₁.operations ++ e₂.operations

/-- The operator of an operation subexpression, if any. -/
def Expr.op? : Expr → Option Op
  | .var _ => none
  | .unary op _ => some op
  | .binary op _ _ => some op

/-- An expression using only operators in `allowed`, stated through its
operation subexpressions. -/
theorem Expr.usesOnly_of_forall {allowed : List Op} {e : Expr}
    (h : ∀ o ∈ e.operations, ∀ op, o.op? = some op → op ∈ allowed) :
    e.usesOnly allowed = true := by
  induction e with
  | var _ => rfl
  | unary op e ih =>
    simp only [Expr.usesOnly, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨h _ List.mem_cons_self op rfl, ih fun o ho => h o (List.mem_cons_of_mem _ ho)⟩
  | binary op e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.usesOnly, Bool.and_eq_true, List.contains_iff_mem]
    refine ⟨⟨h _ List.mem_cons_self op rfl, ih₁ fun o ho => ?_⟩, ih₂ fun o ho => ?_⟩
    · exact h o (List.mem_cons_of_mem _ (List.mem_append_left _ ho))
    · exact h o (List.mem_cons_of_mem _ (List.mem_append_right _ ho))

/-! ### Semirings with noncommutative multiplication -/

/-- A semiring with noncommutative multiplication, extended with a negation
and an inverse: the "semiring" of [linalg.reqs.alg]/2 for the BLAS algorithms
and the "field with noncommutative multiplication" for the triangular solves
(see `DivisionAlgebra`). -/
structure Algebra (α : Type) where
  add : α → α → α
  mul : α → α → α
  zero : α
  one : α
  neg : α → α
  inv : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a

/-- A division algebra (`exposconcept{divide}`): the inverse is a two-sided
inverse away from zero. -/
structure DivisionAlgebra (α : Type) extends Algebra α where
  mul_inv_cancel : ∀ b, b ≠ zero → mul (inv b) b = one
  inv_mul_cancel : ∀ b, b ≠ zero → mul b (inv b) = one

theorem Algebra.zero_add' (A : Algebra α) (a : α) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

/-- The integers: a semiring (the inverse is a formal operation here). -/
def algebraInt : Algebra Int where
  add := fun a b => a + b
  mul := fun a b => a * b
  zero := 0
  one := 1
  neg := fun a => -a
  inv := fun _ => 0
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  mul_assoc := Int.mul_assoc
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  mul_one := Int.mul_one
  one_mul := Int.one_mul

/-- [linalg.reqs.alg]/2: triangular solve algorithms interpret `divide(a, b)`
as `a` times the multiplicative inverse of `b`. -/
def Algebra.divide (A : Algebra α) (a b : α) : α := A.mul a (A.inv b)

/-- [linalg.reqs.alg]/2: the value of an expression in a semiring with
noncommutative multiplication; unary `+` is the identity, unary `-` is
negation, `-` is `a + -b`, `=` evaluates to its right-hand side. -/
def Expr.eval (A : Algebra α) (env : Nat → α) : Expr → α
  | .var i => env i
  | .unary op e =>
      match op with
      | .uplus => e.eval A env
      | .assign => e.eval A env
      | .uminus => A.neg (e.eval A env)
      | .mul => e.eval A env
      | .mulAssign => e.eval A env
      | .divide => e.eval A env
      | .plus => e.eval A env
      | .addAssign => e.eval A env
      | .minus => e.eval A env
      | .subAssign => e.eval A env
  | .binary op e₁ e₂ =>
      match op with
      | .mul => A.mul (e₁.eval A env) (e₂.eval A env)
      | .mulAssign => A.mul (e₁.eval A env) (e₂.eval A env)
      | .plus => A.add (e₁.eval A env) (e₂.eval A env)
      | .addAssign => A.add (e₁.eval A env) (e₂.eval A env)
      | .minus => A.add (e₁.eval A env) (A.neg (e₂.eval A env))
      | .subAssign => A.add (e₁.eval A env) (A.neg (e₂.eval A env))
      | .divide => A.divide (e₁.eval A env) (e₂.eval A env)
      | .assign => e₂.eval A env
      | .uplus => e₂.eval A env
      | .uminus => e₂.eval A env

/- Example: `(x + y) - z` evaluates to `x + y + (-z)` in the integers. -/
#guard Expr.eval algebraInt (fun i => if i = 0 then 10 else if i = 1 then 20 else 5) (Expr.binary .minus (Expr.binary .plus (Expr.var 0) (Expr.var 1)) (Expr.var 2)) = 25

/-- In a division algebra, `divide(a, b) * b = a` for nonzero `b`: `divide` is
multiplication by the inverse ([linalg.reqs.alg]/2). -/
theorem DivisionAlgebra.mul_divide_mul (D : DivisionAlgebra α) {b : α} (hb : b ≠ D.zero) (a : α) :
    D.mul (D.divide a b) b = a := by
  rw [Algebra.divide, D.mul_assoc, D.mul_inv_cancel b hb, D.mul_one]

/-- In a division algebra, `divide(a * b, b) = a` for nonzero `b`. -/
theorem DivisionAlgebra.divide_mul_self (D : DivisionAlgebra α) {b : α} (hb : b ≠ D.zero) (a : α) :
    D.divide (D.mul a b) b = a := by
  rw [Algebra.divide, D.mul_assoc, D.inv_mul_cancel b hb, D.mul_one]

/-! ### [linalg.reqs.alg]/2: algorithm specifications -/

/-- [linalg.reqs.alg]/2: an algorithm's output is produced by a sequence of
evaluations of the permitted operators, modelled as one expression over the
input elements. Whether the algorithm is a triangular solve algorithm selects
the permitted operators. -/
structure AlgorithmSpec where
  /-- Whether the algorithm is one of the triangular solve algorithms. -/
  triangularSolve : Bool
  /-- The expression producing an output element from the input elements. -/
  body : Expr
  /-- The expression uses only the permitted operators. -/
  usesAllowed : body.usesOnly (allowedOps triangularSolve) = true

/-- A non-triangular algorithm's body uses only `blasOps`. -/
theorem AlgorithmSpec.uses_blasOps {s : AlgorithmSpec} (h : s.triangularSolve = false) :
    s.body.usesOnly blasOps = true := by
  have h' := s.usesAllowed
  rw [show allowedOps s.triangularSolve = blasOps from by simp [allowedOps, h]] at h'
  exact h'

/-- If an expression uses only operators from `allowed`, it uses only operators
from any superset. -/
theorem Expr.usesOnly_mono {allowed allowed' : List Op} (h : ∀ op ∈ allowed, op ∈ allowed')
    {e : Expr} (he : e.usesOnly allowed = true) : e.usesOnly allowed' = true := by
  induction e with
  | var _ => rfl
  | unary op e ih =>
    simp only [Expr.usesOnly, Bool.and_eq_true, List.contains_iff_mem] at he ⊢
    exact ⟨h op he.1, ih he.2⟩
  | binary op e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.usesOnly, Bool.and_eq_true, List.contains_iff_mem] at he ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    exact ⟨⟨h op h1, ih₁ h2⟩, ih₂ h3⟩

/-- Every non-triangular algorithm body is also a valid triangular solve body,
since `blasOps` is a subset of `triangularSolveOps`. -/
theorem AlgorithmSpec.body_also_triangular {s : AlgorithmSpec} (h : s.triangularSolve = false) :
    s.body.usesOnly triangularSolveOps = true :=
  Expr.usesOnly_mono blasOps_subset (s.uses_blasOps h)

/-- The evaluation of an algorithm body is independent of the evaluation
algebra's inverse operation as long as no `divide` occurs (a non-triangular
body never uses `divide`). -/
theorem Expr.eval_congr {A A' : Algebra α} (env : Nat → α)
    (hadd : A.add = A'.add) (hmul : A.mul = A'.mul) (hneg : A.neg = A'.neg) (hinv : A.inv = A'.inv)
    {e : Expr} (he : e.usesOnly blasOps = true) : e.eval A env = e.eval A' env := by
  induction e with
  | var _ => rfl
  | unary op e ih =>
    simp only [Expr.usesOnly, Bool.and_eq_true, List.contains_iff_mem] at he
    simp only [Expr.eval]
    split
    all_goals simp only [ih he.2]
    all_goals try simp only [hneg]
    all_goals rfl
  | binary op e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.usesOnly, Bool.and_eq_true, List.contains_iff_mem] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    simp only [Expr.eval]
    split
    all_goals simp only [ih₁ h2, ih₂ h3]
    all_goals try simp only [hmul]
    all_goals try simp only [hadd]
    all_goals try simp only [hneg]
    all_goals try simp only [Algebra.divide, hmul, hinv]
    all_goals rfl

/-! ### Well-formedness precondition and output convertibility -/

/-- [linalg.reqs.alg]/2: it is a precondition of the algorithm that any addend,
subtrahend, intermediate sum, factor, intermediate product, numerator, denominator and
assignment is a well-formed expression. `wf op` says that the operation is
well-formed on the value types involved. -/
def Expr.WellFormed (wf : Op → Prop) (e : Expr) : Prop :=
  ∀ o ∈ e.operations, ∀ op, o.op? = some op → wf op

/-- If every permitted operator is well-formed, every expression using only
permitted operators is well-formed. -/
theorem Expr.wellFormed_of_usesOnly {allowed : List Op} {wf : Op → Prop}
    (h : ∀ op ∈ allowed, wf op) {e : Expr} (he : e.usesOnly allowed = true) :
    e.WellFormed wf := by
  induction e with
  | var _ => intro o ho; cases ho
  | unary op e ih =>
    simp only [Expr.usesOnly, Bool.and_eq_true, List.contains_iff_mem] at he
    intro o ho op' hop'
    cases ho with
    | head => simp only [Expr.op?] at hop'; cases hop'; exact h _ he.1
    | tail _ ho => exact ih he.2 o ho op' hop'
  | binary op e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.usesOnly, Bool.and_eq_true, List.contains_iff_mem] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    intro o ho op' hop'
    cases ho with
    | head => simp only [Expr.op?] at hop'; cases hop'; exact h _ h1
    | tail _ ho =>
      rcases List.mem_append.1 ho with ho | ho
      · exact ih₁ h2 o ho op' hop'
      · exact ih₂ h3 o ho op' hop'

/-- The intermediate terms of an expression whose values must be assignable and
convertible to the output `value_type` ([linalg.reqs.alg]/2): the operands of
additions and subtractions, and the results of `divide`. -/
def Expr.intermediates : Expr → List Expr
  | .var _ => []
  | .unary _ e => e.intermediates
  | .binary .plus e₁ e₂ => e₁ :: e₂ :: e₁.intermediates ++ e₂.intermediates
  | .binary .addAssign e₁ e₂ => e₁ :: e₂ :: e₁.intermediates ++ e₂.intermediates
  | .binary .minus e₁ e₂ => e₁ :: e₂ :: e₁.intermediates ++ e₂.intermediates
  | .binary .subAssign e₁ e₂ => e₁ :: e₂ :: e₁.intermediates ++ e₂.intermediates
  | .binary .divide e₁ e₂ =>
      Expr.binary .divide e₁ e₂ :: e₁.intermediates ++ e₂.intermediates
  | .binary _ e₁ e₂ => e₁.intermediates ++ e₂.intermediates

/-- [linalg.reqs.alg]/2: if the function has an output `mdspan`, all addends,
subtrahends (for triangular solve algorithms) and results of the `divide`
parameter on intermediate terms are assignable and convertible to the output
`mdspan`'s `value_type`. `ty` gives the C++ type of an expression, `out` is the
output `value_type`. -/
def OutputConvertible (ty : Expr → VT) (assignable convertible : VT → VT → Bool)
    (e : Expr) (out : VT) : Prop :=
  ∀ o ∈ e.intermediates, convertible (ty o) out = true ∧
    (o.op? = some Op.divide → assignable (ty o) out = true)

/-- Every expression whose intermediates all have the output type is output
convertible when convertibility and assignability are reflexive at `out`. -/
theorem outputConvertible_of_ty {ty : Expr → VT} {assignable convertible : VT → VT → Bool}
    {e : Expr} {out : VT} (hty : ∀ o ∈ e.intermediates, ty o = out)
    (hr : convertible out out = true) (ha : assignable out out = true) :
    OutputConvertible ty assignable convertible e out := by
  intro o ho
  rw [hty o ho]
  exact ⟨hr, fun _ => ha⟩

/-- An output-convertible expression stays so if every intermediate type
convertible to `out` is convertible to `out'`. -/
theorem OutputConvertible.mono {ty : Expr → VT} {assignable convertible : VT → VT → Bool}
    {e : Expr} {out out' : VT}
    (h : ∀ t, convertible t out = true → convertible t out' = true)
    (ha : ∀ t, assignable t out = true → assignable t out' = true)
    (hc : OutputConvertible ty assignable convertible e out) :
    OutputConvertible ty assignable convertible e out' := by
  intro o ho
  obtain ⟨h1, h2⟩ := hc o ho
  exact ⟨h _ h1, fun hd => ha _ (h2 hd)⟩

/-! ### `GENERALIZED_SUM` and the freedom to reorder addends -/

/-- `GENERALIZED_NONCOMMUTATIVE_SUM(op, e₁, …, e_N)` ([algorithms.par.defns])
with the addends reordered and regrouped arbitrarily, as [linalg.reqs.alg]/2
permits for sums. Only `List α` is needed; factors of products are never
permuted (the multiplication need not commute). -/
inductive GNC (op : α → α → α) : List α → α → Prop
  /-- A single addend. -/
  | single (e : α) : GNC op [e] e
  /-- Two nonempty groups of addends, combined in their order. -/
  | append {l₁ l₂ : List α} (v₁ v₂ : α) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
      GNC op l₁ v₁ → GNC op l₂ v₂ → GNC op (l₁ ++ l₂) (op v₁ v₂)
  /-- [linalg.reqs.alg]/2: the function may reorder addends and intermediate sums
  arbitrarily. -/
  | perm {l l' : List α} (v : α) (h : l.Perm l') : GNC op l v → GNC op l' v

/-- `GENERALIZED_SUM(op, init, e₁, …, e_N)` ([algorithms.par.defns]): `init` is
an addend like the others. -/
def GSum (op : α → α → α) (init : α) (l : List α) (v : α) : Prop := GNC op (init :: l) v

/-- The left fold of the addends after the first one: the reference value of a
sum. -/
def sumNe (op : α → α → α) (e : α) (l : List α) : α := l.foldl op e

theorem foldl_op_assoc {op : α → α → α} (h : ∀ a b c, op (op a b) c = op a (op b c)) :
    ∀ (l : List α) (a b : α), l.foldl op (op a b) = op a (l.foldl op b) := by
  intro l
  induction l with
  | nil => intro a b; rfl
  | cons x l ih =>
    intro a b
    simp only [List.foldl_cons, ih]
    rw [← h]

/-- The sum of a concatenation of nonempty lists is the sum of their sums. -/
theorem sumNe_append {op : α → α → α} (h : ∀ a b c, op (op a b) c = op a (op b c))
    {x y : α} {l₁ l₂ : List α} :
    sumNe op x (l₁ ++ y :: l₂) = op (sumNe op x l₁) (sumNe op y l₂) := by
  simp only [sumNe, List.foldl_append, List.foldl_cons]
  rw [foldl_op_assoc h]

/-- [linalg.reqs.alg]/2: reordering and regrouping addends does not change a
left fold when the operation is associative and commutative. -/
theorem foldl_perm {op : α → α → α} (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a) {l l' : List α} (h : l.Perm l') (a : α) :
    l.foldl op a = l'.foldl op a := by
  induction h generalizing a with
  | nil => rfl
  | cons x h ih => simp only [List.foldl_cons, ih]
  | swap x y l =>
    simp only [List.foldl_cons]
    rw [hassoc, hcomm y x, ← hassoc]
  | trans h₁ h₂ ih₁ ih₂ => rw [ih₁, ih₂]

/-- [linalg.reqs.alg]/2: in a semiring with noncommutative multiplication, the
function may reorder and regroup addends and intermediate sums arbitrarily: every
generalized noncommutative sum of a list `e :: l` of addends equals the left
fold `sumNe op e l`, so the result is independent of the order. -/
theorem GNC_eq_sumNe (A : Algebra α) {l : List α} {v : α} (h : GNC A.add l v) :
    ∀ e l₀, l = e :: l₀ → v = sumNe A.add e l₀ := by
  induction h with
  | single e => intro e' l₀ h; cases h; rfl
  | @append l₁ l₂ v₁ v₂ h₁ h₂ g₁ g₂ ih₁ ih₂ =>
    intro e l₀ h
    obtain ⟨x, l₁, rfl⟩ := List.exists_cons_of_length_pos (l := l₁)
      (by cases l₁ with | nil => exact absurd rfl h₁ | cons => simp)
    obtain ⟨y, l₂, rfl⟩ := List.exists_cons_of_length_pos (l := l₂)
      (by cases l₂ with | nil => exact absurd rfl h₂ | cons => simp)
    simp only [List.cons_append] at h
    injection h with hx hl
    subst hl
    rw [← hx, sumNe_append A.add_assoc, ih₁ x l₁ rfl, ih₂ y l₂ rfl]
  | @perm l l' v hp g ih =>
    intro e l₀ hl
    subst hl
    match l, hp with
    | [], hp => exact absurd hp (List.not_perm_nil_cons e l₀)
    | e' :: l', hp =>
      have hp' := foldl_perm A.add_assoc A.add_comm hp A.zero
      rw [List.foldl_cons, List.foldl_cons, foldl_op_assoc A.add_assoc,
        foldl_op_assoc A.add_assoc, A.zero_add, A.zero_add] at hp'
      exact (ih e' l' rfl).trans hp' 

/-- Every two generalized sums of the same nonempty list agree. -/
theorem GNC_inj (A : Algebra α) {e : α} {l : List α} {v v' : α}
    (h : GNC A.add (e :: l) v) (h' : GNC A.add (e :: l) v') : v = v' := by
  rw [GNC_eq_sumNe A h e l rfl, GNC_eq_sumNe A h' e l rfl]

/-- `GENERALIZED_SUM(op, init, e₁, …, e_N)` equals the left fold of the terms
starting from `init`, whatever the order chosen by the function. -/
theorem GSum_eq_sumNe (A : Algebra α) {init : α} {l : List α} {v : α}
    (h : GSum A.add init l v) : v = sumNe A.add init l :=
  GNC_eq_sumNe A h init l rfl

/-- The left fold itself is a generalized sum, so the freedom to reorder is
complete: every order the function may choose is realized. -/
theorem sumNe_GNC {op : α → α → α} (h : ∀ a b c, op (op a b) c = op a (op b c))
    (e : α) (l : List α) : GNC op (e :: l) (sumNe op e l) := by
  match l with
  | [] => exact GNC.single e
  | f :: l =>
    have := GNC.append _ _ (by simp) (by simp) (GNC.single e) (sumNe_GNC h f l)
    simp only [sumNe, List.singleton_append, ← foldl_op_assoc h] at this
    exact this

/- Example: `GENERALIZED_SUM(plus, 0, 1, 2, 3)` is `6`, the left fold. -/
#guard sumNe (· + ·) 0 [1, 2, 3] = 6
#guard sumNe (· + ·) 0 (List.range 5) = 10
#guard sumNe (· * ·) 1 [2, 3, 4] = 24

/-- Example: in the integers, any generalized sum of `0, 1, 2, 3` is `6`. -/
example : GNC (fun a b : Int => a + b) [0, 1, 2, 3] 6 := by
  have h : GNC (fun a b : Int => a + b) [0, 1, 2, 3]
      (sumNe (fun a b : Int => a + b) 0 [1, 2, 3]) :=
    sumNe_GNC Int.add_assoc 0 [1, 2, 3]
  have h6 : sumNe (fun a b : Int => a + b) 0 [1, 2, 3] = 6 := by decide
  rw [← h6]
  exact h
end CppStd.Numerics.Part06
