import CppStd.Iterators.Part02.Semantics

/-!
# [iterator.cust.swap]: `ranges::iter_swap` ([iterator.cust.move] is in `Concepts.lean`)
-/

namespace CppStd.Iterators.Part02

open CppStd

/-! ## [iterator.cust.swap]: `ranges::iter_swap` -/

/-- [iterator.cust.swap]/1: the name `ranges::iter_swap` denotes a
customization point object that exchanges the values denoted by its
arguments; it is a `Call` in the requires-expression language. -/
def iterSwapCall (a b : Expr) : Expr := .call .rangesIterSwap [a, b]

/-- [iterator.cust.swap]/2: the exposition-only `iter-exchange-move<X, Y>(X&& x, Y&& y)`
on a model: `iter_value_t<X> old_value(iter_move(x)); *x = iter_move(y);
return old_value;` yields the old value of `x` and the new state of `x`. -/
def iterExchangeMoveModel {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) (x y : α) : Option (β × α) :=
  (m.read x).bind fun old => (m.read y).bind fun vy => (m.write x vy).map (fun x' => (old, x'))

/-- [iterator.cust.swap]/2 effects: the returned value is the value previously
denoted by `x`, and `x` afterwards denotes the value previously denoted by `y`. -/
theorem iterExchangeMove_effects {α β : Type} (m : CppStd.Iterators.Part02.IterModel α β) (h : IterModel.WritableSem m) (x y : α) (vx vy : β)
    (hx : m.read x = some vx) (hy : m.read y = some vy) {x' : α} (hw : m.write x vy = some x')
    (hd : m.derefable x' = true) : iterExchangeMoveModel m x y = some (vx, x') ∧ m.read x' = some vy := by
  simp only [iterExchangeMoveModel, hx, hy, hw, Option.bind_some, Option.map_some]
  exact ⟨trivial, h x x' vy hw hd⟩

/-- [iterator.cust.swap]/3, first bullet: `(void)iter_swap(E1, E2)` with
`iter_swap` found by overload resolution in a context that includes the
deleted unconstrained overload and excludes `ranges::iter_swap`; this
precludes calling unconstrained `std::iter_swap`. -/
def iterSwapAdlOk (L : Lang) (ctx : Ctx) (E1 E2 : Expr) : Bool :=
  (L.isClassOrEnum ((L.typeOf ctx E1).getD voidType) || L.isClassOrEnum ((L.typeOf ctx E2).getD voidType)) &&
    L.wf ctx (.call .adlIterSwap [E1, E2])

/-- [iterator.cust.swap]/3: the deleted unconstrained overload is viable for every
argument pair but is never selected when a program-defined overload is more
specialized; `wf` for the ADL call excludes deleted candidates (overload
resolution is an oracle). -/
theorem iterSwapAdlOk_requires_class_or_enum {L : Lang} {ctx : Ctx} {E1 E2 : Expr}
    (h : L.isClassOrEnum ((L.typeOf ctx E1).getD voidType) = false) (h2 : L.isClassOrEnum ((L.typeOf ctx E2).getD voidType) = false) :
    iterSwapAdlOk L ctx E1 E2 = false := by
  unfold iterSwapAdlOk
  rw [h, h2]
  simp

/-- [iterator.cust.swap]/3: if the function selected by overload resolution does
not exchange the values denoted by `E1` and `E2`, the program is ill-formed,
no diagnostic required. -/
def iterSwapAdlExchanges (L : Lang) (ctx : Ctx) (exchanges : Expr → Expr → Prop) (E1 E2 : Expr) :
    CppStd.Requirement :=
  { holds := iterSwapAdlOk L ctx E1 E2 = true → exchanges E1 E2
  , onViolation := .illFormedNDR }

/-- The requirement is violated exactly when the ADL overload is selected and
does not exchange the denoted values. -/
theorem iterSwapAdlExchanges_violated {L : Lang} {ctx : Ctx} {exchanges : Expr → Expr → Prop} {E1 E2 : Expr}
    (h : ¬ exchanges E1 E2) (hok : iterSwapAdlOk L ctx E1 E2 = true) : ¬ (iterSwapAdlExchanges L ctx exchanges E1 E2).holds :=
  fun hh => h (hh hok)

/-- [iterator.cust.swap]/3, second bullet: otherwise, if the types of `E1` and
`E2` model `indirectly_readable` and their reference types model
`swappable_with`, `ranges::iter_swap(E1, E2)` is `ranges::swap(*E1, *E2)`. -/
def iterSwapSwapBullet (L : Lang) (ctx : Ctx) (E1 E2 : Expr) : Bool :=
  indirectlyReadable L ((L.typeOf ctx E1).getD voidType) && indirectlyReadable L ((L.typeOf ctx E2).getD voidType) &&
    L.swappableWith ((L.exprType ctx (.un .deref E1)).map (·.1) |>.getD voidType)
      ((L.exprType ctx (.un .deref E2)).map (·.1) |>.getD voidType) &&
    L.swappableWith ((L.exprType ctx (.un .deref E2)).map (·.1) |>.getD voidType)
      ((L.exprType ctx (.un .deref E1)).map (·.1) |>.getD voidType)

/-- [iterator.cust.swap]/3, third and last bullets: if `T1`, `T2` model
`indirectly_movable_storable<T1, T2>` and `<T2, T1>` (the `moveBullet`
parameter, see `iterSwapMoveBullet` in `AlgReq.lean`), the expression is
`(void)(*E1 = iter-exchange-move(E2, E1))` with `E1` evaluated once;
otherwise `ranges::iter_swap(E1, E2)` is ill-formed. -/
def iterSwapExpand (L : Lang) (moveBullet : QualType → QualType → Bool) (ctx : Ctx) (E1 E2 : Expr) : Option Expr :=
  if iterSwapAdlOk L ctx E1 E2 then some (.call .adlIterSwap [E1, E2])
  else if iterSwapSwapBullet L ctx E1 E2 then some (.call .rangesSwap [.un .deref E1, .un .deref E2])
  else if moveBullet ((L.typeOf ctx E1).getD voidType) ((L.typeOf ctx E2).getD voidType) then
    some (.bin .assign (.un .deref E1) (.call .rangesIterMove [E2]))
  else none

/-- The expansion never mentions `ranges::iter_swap` itself: it is an ADL
call, `ranges::swap(*E1, *E2)` or the assignment. -/
theorem iterSwapExpand_not_recursive {L : Lang} {moveBullet : QualType → QualType → Bool} {ctx : Ctx} {E1 E2 : Expr} {e : Expr}
    (h : iterSwapExpand L moveBullet ctx E1 E2 = some e) : e ≠ .call .rangesIterSwap [E1, E2] := by
  unfold iterSwapExpand at h
  split at h
  · cases h; simp
  · split at h
    · cases h; simp
    · split at h
      · cases h; simp
      · exact absurd h (by simp)

/-- [iterator.cust.swap]/4 note and [customization.point.object]: as a
customization point object, `ranges::iter_swap` is `constexpr`, so every
expression it is expression-equivalent to is a constant expression for the
arguments in question (`constexprOp` is the implementation's account of
constant-expression-ness, as in `constexprIterator`). -/
def iterSwapConstexpr (L : Lang) (moveBullet : QualType → QualType → Bool) (ctx : Ctx)
    (constexprOp : Ctx → Expr → Bool) (E1 E2 : Expr) : Bool :=
  (iterSwapExpand L moveBullet ctx E1 E2).all (fun e => constexprOp ctx e)

/-- `ranges::iter_swap(E1, E2)` is constexpr whenever the ADL overload is
constexpr (the first bullet). -/
theorem iterSwapConstexpr_of_adl {L : Lang} {moveBullet : QualType → QualType → Bool} {ctx : Ctx}
    {constexprOp : Ctx → Expr → Bool} {E1 E2 : Expr}
    (h : constexprOp ctx (.call .adlIterSwap [E1, E2]) = true)
    (hok : iterSwapAdlOk L ctx E1 E2 = true) :
    iterSwapConstexpr L moveBullet ctx constexprOp E1 E2 = true := by
  unfold iterSwapConstexpr iterSwapExpand
  rw [hok]
  simp [h]

/-! ### [iterator.cust.move]/2: the ill-formed, no-diagnostic-required case -/

/-- [iterator.cust.move]/2: if `E` is `indirectly_readable` and
`iter_move(E)` is not equality-preserving, the program is ill-formed with no
diagnostic required. -/
def iterMoveResultRequirement (L : Lang) (E : QualType) : CppStd.Requirement :=
  { holds := ∀ e', iterMoveExpand L [xval "i" E] (.var "i") = some e' →
      (L.typeOf [xval "i" E] e').getD voidType = (L.iterReferenceT E).getD E
  , onViolation := .illFormedNDR }

/-- If `iter_move(e)` expands to `std::move(*e)` then `iter_rvalue_reference_t<E>`
is the rvalue reference type of `*e`. -/
theorem iterRvalueReferenceT_stdMove (L : Lang) (E : QualType)
    (hc : (L.isClassOrEnum ((L.typeOf [xval "i" E] (.var "i")).getD voidType) && L.wf [xval "i" E] (.call .adlIterMove [.var "i"])) = false)
    (hw : L.wf [xval "i" E] (.deref (.var "i")) = true)
    (hl : L.categoryOf [xval "i" E] (.deref (.var "i")) = some .lvalue) :
    iterRvalueReferenceT L E = L.typeOf [xval "i" E] (.call .stdMove [(Expr.var "i").deref]) := by
  unfold iterRvalueReferenceT iterMoveExpand
  simp [hc, hw, hl]

/-- [iterator.cust.move]/1, first bullet: when the type of `E` is a class or
enumeration type and `iter_move(E)` is well-formed with `iter_move` found only
by ADL, `iter_move(E)` is that call. -/
theorem iterMoveExpand_adl {L : Lang} {ctx : Ctx} {E : Expr}
    (hc : L.isClassOrEnum ((L.typeOf ctx E).getD voidType) = true)
    (hw : L.wf ctx (.call .adlIterMove [E]) = true) :
    iterMoveExpand L ctx E = some (.call .adlIterMove [E]) := by
  unfold iterMoveExpand
  simp [hc, hw]

/-- [iterator.cust.move]/1, second bullet: otherwise, if `*E` is well-formed,
`iter_move(E)` is `std::move(*E)` when `*E` is an lvalue and `*E` otherwise. -/
theorem iterMoveExpand_deref {L : Lang} {ctx : Ctx} {E : Expr}
    (hc : (L.isClassOrEnum ((L.typeOf ctx E).getD voidType) && L.wf ctx (.call .adlIterMove [E])) = false)
    (hw : L.wf ctx E.deref = true) (hl : L.categoryOf ctx E.deref = some .lvalue) :
    iterMoveExpand L ctx E = some (.call .stdMove [E.deref]) := by
  unfold iterMoveExpand
  simp [hc, hw, hl]

theorem iterMoveExpand_deref_prvalue {L : Lang} {ctx : Ctx} {E : Expr}
    (hc : (L.isClassOrEnum ((L.typeOf ctx E).getD voidType) && L.wf ctx (.call .adlIterMove [E])) = false)
    (hw : L.wf ctx E.deref = true) (hl : L.categoryOf ctx E.deref ≠ some .lvalue) :
    iterMoveExpand L ctx E = some E.deref := by
  unfold iterMoveExpand
  simp [hc, hw, hl]

/-- [iterator.cust.move]/1, last bullet: if neither applies, `iter_move(E)`
is ill-formed. -/
theorem iterMoveExpand_none {L : Lang} {ctx : Ctx} {E : Expr}
    (hc : (L.isClassOrEnum ((L.typeOf ctx E).getD voidType) && L.wf ctx (.call .adlIterMove [E])) = false)
    (hw : ¬ L.wf ctx E.deref = true) : iterMoveExpand L ctx E = none := by
  unfold iterMoveExpand
  simp [hc, hw]

end CppStd.Iterators.Part02
