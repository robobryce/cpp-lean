import CppStd.Concepts.Part01.LangConcepts
import CppStd.Concepts.Part01.Toy

/-!
# [concept.swappable]: `ranges::swap`, `swappable`, `swappable_with`
-/

namespace CppStd.Concepts.Part01
open CppStd

/-! ## [concept.swappable]/1: exchanging values -/

/-- [concept.swappable]/1: the values of the four objects denoted by `t1`,
`u1` (operated on) and `t2`, `u2` (distinct objects equal to `t1`, `u1`
respectively). -/
structure SwapState (T U : Type) where
  t1 : T
  u1 : U
  t2 : T
  u2 : U

/-- [concept.swappable]/1, second bullet (general form): an operation
*exchanges the values* denoted by `t1` and `u1` if and only if it modifies
neither `t2` nor `u2` and the result of the operation is that `C(t1)` equals
`C(u2)` and `C(u1)` equals `C(t2)`, where `C` is
`common_reference_t<decltype((t1)), decltype((u1))>` and `cT`, `cU` are the
conversions to it (`common_reference_with` being modeled). The operation is
a relation between the state before (in which `t1 ≈ t2`, `u1 ≈ u2`) and
after. -/
def ExchangesValues {T U C : Type} [Setoid T] [Setoid U] [Setoid C] (cT : T → C) (cU : U → C)
    (op : SwapState T U → SwapState T U → Prop) : Prop :=
  ∀ s s', s.t1 ≈ s.t2 → s.u1 ≈ s.u2 → op s s' →
    (s'.t2 ≈ s.t2 ∧ s'.u2 ≈ s.u2) ∧ cT s'.t1 ≈ cU s'.u2 ∧ cU s'.u1 ≈ cT s'.t2

/-- [concept.swappable]/1, first bullet: if `T` and `U` are the same type, the
operation exchanges the values if it modifies neither `t2` nor `u2` and
afterwards `t1` equals `u2` and `u1` equals `t2`. -/
def ExchangesValuesSame {T : Type} [Setoid T] (op : SwapState T T → SwapState T T → Prop) : Prop :=
  ∀ s s', s.t1 ≈ s.t2 → s.u1 ≈ s.u2 → op s s' →
    (s'.t2 ≈ s.t2 ∧ s'.u2 ≈ s.u2) ∧ s'.t1 ≈ s'.u2 ∧ s'.u1 ≈ s'.t2

/-- [concept.swappable]/1: the same-type case is the general case with the
identity conversions. -/
theorem exchangesValuesSame_iff {T : Type} [Setoid T] (op : SwapState T T → SwapState T T → Prop) :
    ExchangesValuesSame op ↔ ExchangesValues id id op := Iff.rfl

/-- [concept.swappable]/1: the operation that stores the old value of `u1` in `t1` and vice versa,
leaving `t2`, `u2` alone (what `T t(std::move(a)); a = std::move(b);
b = std::move(t);` does for a well-behaved `T`). -/
def swapOp {T : Type} (s s' : SwapState T T) : Prop :=
  s'.t1 = s.u1 ∧ s'.u1 = s.t1 ∧ s'.t2 = s.t2 ∧ s'.u2 = s.u2

/-- [concept.swappable]/1: `swapOp` exchanges the values. -/
theorem swapOp_exchanges {T : Type} [Setoid T] : ExchangesValuesSame (swapOp (T := T)) := by
  intro s s' h₁ h₂ ⟨a, b, c, d⟩
  rw [a, b, c, d]
  exact ⟨⟨Setoid.refl _, Setoid.refl _⟩, h₂, h₁⟩

/-- [concept.swappable]/1: an operation that does nothing does not exchange
the values of unequal objects. -/
example : ¬ @ExchangesValuesSame Nat (eqSetoid Nat) (fun s s' => s' = s) := by
  intro h
  have := (h ⟨1, 2, 1, 2⟩ ⟨1, 2, 1, 2⟩ rfl rfl rfl).2.1
  exact absurd (show (1 : Nat) = 2 from this) (by decide)

/-! ## [concept.swappable]/2: the customization point object `ranges::swap` -/

/-- [concept.swappable]/2: which of the bullets determines the expression `S`
that `ranges::swap(E1, E2)` is expression-equivalent to. -/
inductive SwapForm where
  /-- (2.1) `(void)swap(E1, E2)` with the specified overload resolution. -/
  | adl
  /-- (2.2) `(void)ranges::swap_ranges(E1, E2)`. -/
  | swapRanges
  /-- (2.3) an expression that exchanges the denoted values; `isConstant`:
  whether `S` is a constant expression. -/
  | exchange (isConstant : Bool)
  deriving Repr, DecidableEq

/-- [concept.swappable]/2: the expression `S`: its form and the value of
`noexcept(S)`. -/
structure SwapExpr where
  form : SwapForm
  isNoexcept : Bool
  deriving Repr, DecidableEq

/-- [concept.swappable]/2: one application of the bullets to subexpressions
`E1`, `E2` with the given types and value categories. `elem` is the result
of determining `ranges::swap(*E1, *E2)` when `E1` and `E2` are lvalues of
array types with equal extent (and `none` if they are not, or if that
expression is not valid).

* (2.1) `S` is `(void)swap(E1, E2)` if `E1` or `E2` has class or enumeration
  type and that expression is valid (in the overload-resolution context
  described by `Lang.adlSwap`);
* (2.2) otherwise, if `E1`, `E2` are lvalues of array types with equal extent
  and `ranges::swap(*E1, *E2)` is valid, `S` is
  `(void)ranges::swap_ranges(E1, E2)` except that `noexcept(S)` equals
  `noexcept(ranges::swap(*E1, *E2))`;
* (2.3) otherwise, if `E1` and `E2` are lvalues of the same type `T` that
  models `move_constructible<T>` and `assignable_from<T&, T>`, `S` is an
  expression that exchanges the denoted values; it is a constant expression
  if `T` is a literal type and the move assignments and move initializations
  are constant subexpressions; `noexcept(S)` is
  `is_nothrow_move_constructible_v<T> && is_nothrow_move_assignable_v<T>`;
* (2.4) otherwise `ranges::swap(E1, E2)` is ill-formed (`none`). -/
def swapStep (L : Lang) (e₁ e₂ : ExprTy) (elem : Option SwapExpr) : Option SwapExpr :=
  let classOrEnum (e : ExprTy) : Bool := e.ty.ty.isClass || e.ty.ty.isEnum
  match (if classOrEnum e₁ || classOrEnum e₂ then L.adlSwap e₁ e₂ else none) with
  | some ne => some ⟨.adl, ne⟩
  | none =>
    match elem with
    | some s => some ⟨.swapRanges, s.isNoexcept⟩
    | none =>
      if e₁.cat = .lvalue ∧ e₂.cat = .lvalue ∧ e₁.ty = e₂.ty ∧
          moveConstructible L e₁.ty = true ∧
          (match lrefTo e₁.ty with
           | some r => assignableFrom L r e₁.ty
           | none => false) = true then
        some ⟨.exchange (L.isLiteral e₁.ty && L.moveAssignsConstant e₁ e₂ &&
                L.moveInitsConstant e₁ e₂),
              L.isNothrowMoveConstructible e₁.ty && L.isNothrowMoveAssignable e₁.ty⟩
      else none

mutual
/-- [concept.swappable]/2: `ranges::swap(E1, E2)` for lvalues `E1`, `E2` of
the given types (recursion through array element types for bullet 2.2). -/
def swapLvaluesQ (L : Lang) : QualType → QualType → Option SwapExpr
  | .mk cv₁ t₁, q₂ => swapLvalues L cv₁ t₁ q₂
/-- [concept.swappable]/2: as `swapLvaluesQ`, with the first type split into
its cv-qualification and unqualified type. -/
def swapLvalues (L : Lang) (cv₁ : CV) : CppType → QualType → Option SwapExpr
  | .array el₁ n₁, q₂ =>
    swapStep L ⟨.mk cv₁ (.array el₁ n₁), .lvalue⟩ ⟨q₂, .lvalue⟩
      (match q₂ with
       | .mk _ (.array el₂ n₂) =>
         if n₁.isSome ∧ n₁ = n₂ then swapLvaluesQ L el₁ el₂ else none
       | _ => none)
  | t₁, q₂ => swapStep L ⟨.mk cv₁ t₁, .lvalue⟩ ⟨q₂, .lvalue⟩ none
end

/-- [concept.swappable]/2: the expression `S` that `ranges::swap(E1, E2)` is
expression-equivalent to, or `none` if `ranges::swap(E1, E2)` is ill-formed
(which, per the note, can result in substitution failure in the immediate
context of a template instantiation). -/
def rangesSwap (L : Lang) (e₁ e₂ : ExprTy) : Option SwapExpr :=
  if e₁.cat = .lvalue ∧ e₂.cat = .lvalue then swapLvaluesQ L e₁.ty e₂.ty
  else swapStep L e₁ e₂ none

/-- [concept.swappable]/2: translation-time status of a use of
`ranges::swap(E1, E2)`: ill-formed if no bullet applies (2.4); if bullet 2.1
applies and the function selected by overload resolution does not exchange
the values denoted by `E1` and `E2` (`selectedExchanges = false`), the
program is ill-formed, no diagnostic required. -/
def rangesSwapConformance (s : Option SwapExpr) (selectedExchanges : Bool) : Conformance :=
  match s with
  | none => .illFormed
  | some ⟨.adl, _⟩ => if selectedExchanges then .wellFormed else .illFormedNDR
  | some _ => .wellFormed

/-- [concept.swappable]/2–3: the semantic contract of a valid
`ranges::swap(E1, E2)` on operands of the same type: for bullet 2.3 the
draft specifies that `S` exchanges the denoted values, and for bullet 2.1 a
well-formed program's selected function does (note /3: "whenever
`ranges::swap(E1, E2)` is a valid expression, it exchanges the values denoted
by `E1` and `E2` and has type `void`"). `op` is the meaning of `S`. -/
def RangesSwapSpec {T : Type} [Setoid T] (s : Option SwapExpr)
    (op : SwapState T T → SwapState T T → Prop) : Prop :=
  s.isSome = true → ExchangesValuesSame op

/-- [concept.swappable]/3 (note): `ranges::swap(E1, E2)` has type `void`
(each form of `S` is a `(void)` cast or a `void` expression). -/
def SwapExpr.resultType (_ : SwapExpr) : QualType := .unqual (.fundamental .void)

/-! ## [concept.swappable]: the concepts -/

/-- [concept.swappable]: `swappable<T> = requires(T& a, T& b) { ranges::swap(a, b); }`. -/
def swappable (L : Lang) (T : QualType) : Bool :=
  match lrefTo T with
  | some r => (rangesSwap L (ExprTy.idExpr r) (ExprTy.idExpr r)).isSome
  | none => false

/-- [concept.swappable]: `swappable_with<T, U> = common_reference_with<T, U> &&
requires(T&& t, U&& u) { ranges::swap(std::forward<T>(t), std::forward<T>(t));
ranges::swap(std::forward<U>(u), std::forward<U>(u));
ranges::swap(std::forward<T>(t), std::forward<U>(u));
ranges::swap(std::forward<U>(u), std::forward<T>(t)); }`. -/
def swappableWith (L : Lang) (T U : QualType) : Bool :=
  commonReferenceWith L T U &&
  (match rrefTo T, rrefTo U with
   | some _, some _ =>
     let t := ExprTy.declval T
     let u := ExprTy.declval U
     (rangesSwap L t t).isSome && (rangesSwap L u u).isSome &&
     (rangesSwap L t u).isSome && (rangesSwap L u t).isSome
   | _, _ => false)

/-- [concept.swappable]/4 (note): the semantics of `swappable` and
`swappable_with` are fully defined by `ranges::swap`: `swappable<T>` holds
exactly when `ranges::swap` is valid for two lvalues of type `T` (for a
referenceable non-reference `T`). -/
theorem swappable_iff (L : Lang) (T : QualType) (hr : isReferenceable T = true)
    (hn : T.ty.isReference = false) :
    swappable L T = (rangesSwap L ⟨T, .lvalue⟩ ⟨T, .lvalue⟩).isSome := by
  unfold swappable lrefTo
  simp only [hr, ↓reduceIte]
  have : ExprTy.idExpr (addLvalueReference T) = ⟨T, .lvalue⟩ := by
    unfold ExprTy.idExpr addLvalueReference
    simp only [hr, ↓reduceIte]
    obtain ⟨cv, t⟩ := T
    cases t <;> first | rfl | (simp [QualType.ty, CppType.isReference] at hn)
  rw [this]

/-! ## Checks on the toy program, including the example of [concept.swappable]/5 -/

section Checks
open Toy

/-- [concept.swappable] test data: an lvalue of type `q`. -/
private def lv (q : QualType) : ExprTy := ⟨q, .lvalue⟩

-- (2.3) two `int` lvalues: an exchanging expression, constant, `noexcept`.
#guard rangesSwap toyLang (lv int) (lv int) = some ⟨.exchange true, true⟩
-- (2.4) rvalues of scalar type: ill-formed.
#guard rangesSwap toyLang ⟨int, .xvalue⟩ ⟨int, .xvalue⟩ = none
-- (2.4) lvalues of different scalar types: ill-formed.
#guard rangesSwap toyLang (lv int) (lv long) = none
-- (2.4) `const int` lvalues are not assignable.
#guard rangesSwap toyLang (lv (const int)) (lv (const int)) = none
-- (2.1) class type with an ADL `swap`.
#guard rangesSwap toyLang (lv S) (lv S) = some ⟨.adl, true⟩
-- (2.2) arrays of equal extent, element-wise; `noexcept` from the elements.
#guard rangesSwap toyLang (lv (arr int 3)) (lv (arr int 3)) = some ⟨.swapRanges, true⟩
#guard rangesSwap toyLang (lv (arr (arr S 2) 3)) (lv (arr (arr S 2) 3)) = some ⟨.swapRanges, true⟩
-- (2.2) does not apply to different extents; (2.3) then fails as well.
#guard rangesSwap toyLang (lv (arr int 3)) (lv (arr int 4)) = none
-- (2.2) arrays of different but mutually swappable element types (`A`, `Proxy`).
#guard rangesSwap toyLang (lv (arr A 2)) (lv (arr Proxy 2)) = some ⟨.swapRanges, false⟩

#guard swappable toyLang int
#guard swappable toyLang S
#guard swappable toyLang (arr int 3)
#guard !swappable toyLang (const int)
#guard !swappable toyLang void
#guard swappableWith toyLang (lref int) (lref int)
#guard !swappableWith toyLang int int

/-- [concept.swappable]/5 (example): `lv_swap(i, j)` requires `swappable<int>`
and calls `ranges::swap(t1, t2)` on two `int` lvalues, which is the
exchanging expression of bullet 2.3 ... -/
example : swappable toyLang int = true ∧
    (rangesSwap toyLang (lv int) (lv int)).map (·.form) = some (.exchange true) := by decide

/-- ... so that after `int i = 1, j = 2; lv_swap(i, j);` we have
`i == 2 && j == 1`: any operation meeting `swapOp` on the state
`(i, j) = (1, 2)` yields `(2, 1)`. -/
example (s' : SwapState Int Int) (h : swapOp ⟨1, 2, 1, 2⟩ s') : s'.t1 = 2 ∧ s'.u1 = 1 :=
  ⟨h.1, h.2.1⟩

/-- [concept.swappable]/5 (example): `value_swap(a1, proxy(a2))` with
`T = N::A&`, `U = N::Proxy`: `ranges::swap(std::forward<T>(t), std::forward<U>(u))`
has an lvalue `A` and an rvalue `Proxy` operand, so bullet 2.1 applies and
selects `N::swap(Proxy, Proxy)` (found by ADL; the deleted `swap(T&, T&)` is
not viable). -/
example : rangesSwap toyLang (ExprTy.declval (lref A)) (ExprTy.declval Proxy)
    = some ⟨.adl, false⟩ := by decide

/-- [concept.swappable]/5 (example): inside `swap(Proxy x, Proxy y)`,
`ranges::swap(*x.a, *y.a)` swaps two lvalues of type `A`; the ADL candidate
loses to the deleted template, so bullet 2.3 applies and the `A` values are
exchanged (hence `a1.m == -5 && a2.m == 5`). -/
example : rangesSwap toyLang (lv A) (lv A) = some ⟨.exchange true, true⟩ := by decide

example (s' : SwapState Int Int) (h : swapOp ⟨5, -5, 5, -5⟩ s') : s'.t1 = -5 ∧ s'.u1 = 5 :=
  ⟨h.1, h.2.1⟩

/-- [concept.swappable]/2.1: a program whose ADL-selected `swap` does not
exchange the values is ill-formed, no diagnostic required; if no bullet
applies the call is ill-formed. -/
example : rangesSwapConformance (rangesSwap toyLang (lv S) (lv S)) false = .illFormedNDR ∧
    rangesSwapConformance (rangesSwap toyLang (lv S) (lv S)) true = .wellFormed ∧
    rangesSwapConformance (rangesSwap toyLang (lv int) (lv long)) true = .illFormed := by decide

end Checks

end CppStd.Concepts.Part01
