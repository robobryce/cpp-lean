import CppStd.Templates.Part05.PartialOrder

/-!
# Deducing template arguments from a type: composition of `P`

[temp.deduct.type]/3 (the types, templates and constant template argument
values that compose a type `P`) and /4 (they participate in deduction unless
they are in a non-deduced context), with the array bound example of /17.
-/

namespace CppStd.Templates.Part05

/-! ## Composition of a type [temp.deduct.type]/3 -/

/-- [temp.deduct.type]/3: the types that compose a given type `P`: the
parameter types and the return type of a function type, the class and member
types of a pointer-to-member type, the template arguments of a class template
specialization, the element type of an array, and the operand of a
qualifier, pointer, reference, pack expansion or initializer list. A
non-deduced context contributes nothing. -/
def Ty.components : Ty → List Ty
  | fund _ | nonded _ | tmArg _ | valArg _ _ => []
  | tparam i => [tparam i]
  | cv _ t | ptr t | ref _ t | initList t | pack t => [t]
  | arr t _ => [t]
  | fn r ps _ _ => r :: ps
  | memptr c m => [c, m]
  | spec _ args => args

/-- [temp.deduct.type]/3: the constant expressions that compose a given type
`P`: the array bound and the (potentially value-dependent) exception
specification. -/
def Ty.exprComponents : Ty → List Expr
  | arr _ n => [n]
  | fn _ _ _ nx => [nx]
  | _ => []

/-- The template parameters of a type are those of its components. -/
theorem Ty.params_eq_components (t : Ty) :
    t.params = (t.components.flatMap Ty.params) ++ (t.exprComponents.flatMap Expr.params) := by
  cases t with
  | fn r ps _ nx => simp [Ty.params, Ty.components, Ty.exprComponents]
  | arr t n => simp [Ty.params, Ty.components, Ty.exprComponents]
  | cv _ t | ptr t | ref _ t | initList t | pack t =>
    simp [Ty.params, Ty.components, Ty.exprComponents]
  | memptr c m => simp [Ty.params, Ty.components, Ty.exprComponents]
  | spec _ args => simp [Ty.params, Ty.components, Ty.exprComponents]
  | fund _ | nonded _ | tmArg _ | valArg _ _ =>
    simp [Ty.params, Ty.components, Ty.exprComponents]
  | tparam i => simp [Ty.params, Ty.components, Ty.exprComponents]

/-- [temp.deduct.type]/4: whether the template parameter `i` occurs in a
component of `P` that participates in template argument deduction. -/
def Ty.participates (i : Nat) (P : Ty) : Bool :=
  (P.components.flatMap Ty.params).contains i || (P.exprComponents.flatMap Expr.params).contains i

/-- [temp.deduct.type]/4: every template parameter of `P` participates in
deduction through exactly one of its components. -/
theorem Ty.participates_iff {i : Nat} {P : Ty} :
    P.participates i = true ↔ i ∈ P.params := by
  simp only [Ty.participates, Bool.or_eq_true, List.contains_iff_mem, Ty.params_eq_components]
  rw [List.mem_append]

/-- A type in a non-deduced context is composed of nothing and deduces nothing:
it is compared with the corresponding non-deduced context of `A` only. -/
theorem Ty.components_nonded (k : Nat) : (Ty.nonded k).components = [] ∧ (Ty.nonded k).exprComponents = [] := by
  simp [Ty.components, Ty.exprComponents]

/-- [temp.deduct.type]/4: matching a type in a non-deduced context yields no
bindings, so a template parameter used only there is never deduced. -/
theorem matchTy_nonded (ctx : DedCtx) (opts : MatchOpts) (k l : Nat) :
    matchTy ctx opts (Ty.nonded k) (Ty.nonded l) = if k == l then pure [] else .error (Fail.formMismatch (Ty.nonded k) (Ty.nonded l)) := by
  simp only [matchTy]

/-- A template parameter used only in non-deduced contexts does not
participate in deduction. -/
theorem participates_of_mem_components {i : Nat} {P : Ty} (h : i ∈ P.components.flatMap Ty.params ∨ i ∈ P.exprComponents.flatMap Expr.params) :
    P.participates i = true := by
  simp only [Ty.participates, Bool.or_eq_true, List.contains_iff_mem]
  cases h with
  | inl h' => exact Or.inl h'
  | inr h' => exact Or.inr h'

namespace DeductTypeExamples

open MatchExamples Ty

/-- `A<i+1>` with the non-deduced `i+1`: the template argument is composed of
an expression that does not participate. -/
def Ai : Ty := spec (.named 0) [valArg (Expr.other 1) int]

/-- A function type `void(T*, int)` is composed of its parameter types and
return type, and its noexcept expression. -/
def fT : Ty := fn (fund .void) [ptr (tparam 0), fund .int] true (Expr.cparam 1)
#guard fT.components = [fund .void, ptr (tparam 0), fund .int]
#guard fT.exprComponents = [Expr.cparam 1]
#guard fT.params = [0, 1]
#guard fT.participates 0 && fT.participates 1 && !fT.participates 2

/-- A pointer-to-member `int C::*` with class `T`. -/
def pm : Ty := memptr (tparam 0) (fund .int)
#guard pm.components = [tparam 0, fund .int]
#guard pm.participates 0

/-- The array type `int[5]` is composed of its element type and bound. -/
def a5 : Ty := arr (fund .int) (Expr.lit 5)
#guard a5.components = [fund .int]
#guard a5.exprComponents = [Expr.lit 5]
#guard a5.params = []

/-- The array type `T[N]` deduces `T` from the element type and `N` from the
bound ([temp.deduct.type]/17, last sentence of /2). -/
def aN : Ty := arr (tparam 0) (Expr.cparam 1)
#guard aN.participates 0 && aN.participates 1
/- The bound is deduced as a constant of the type of a bound (`size_t`). -/
#guard result (matchTy exCtx dflt aN (arr int (Expr.lit 5)))
  == some [(0, [int]), (1, [valArg (Expr.lit 5) (fund .unsignedLongLong)])]

/- A type in a non-deduced context does not participate. -/
#guard !(Ty.nonded 1).participates 0
#guard (Ty.nonded 1).params = []

end DeductTypeExamples

end CppStd.Templates.Part05
