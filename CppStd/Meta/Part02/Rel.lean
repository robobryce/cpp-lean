import CppStd.Meta.Part02.Query

/-!
# Relationships between types ([meta.rel])
-/

namespace CppStd.Meta.Part02

/-! ## [meta.rel]/1-2: binary type traits -/

/-- [meta.rel]/2: every template of [meta.rel] is a `BinaryTypeTrait` whose
base characteristic is `true_type` if the condition holds, else `false_type`. -/
theorem BinaryTrait.base_spec (X : BinaryTrait) (T U : QualType) :
    (X.base T U = trueType) ↔ X.value T U = true := by
  simp [BinaryTrait.base, trueType, boolConstant]

section
variable (L : Lang)

/-- [meta.rel] `is_same<T, U>`: `T` and `U` name the same type with the same
cv-qualifications. -/
@[simp] def isSame : BinaryTrait :=
  { value := fun T U => decide (T = U) }

/-- [meta.rel] `is_base_of<Base, Derived>`: `Base` is a (possibly indirect)
base class of `Derived` without regard to cv-qualifiers; the search is bounded
by the environment's `depth`. -/
def isBaseOfUpTo (E : TypeEnv) : Nat → EntityId → EntityId → Bool
  | 0, _, _ => false
  | d + 1, b, d' =>
    let bases := (E.cls d').bases
    bases.any (fun x => x.cls == b) || bases.any (fun x => isBaseOfUpTo E d b x.cls)

/-- [meta.rel] `is_base_of<Base, Derived>`: `Base` is a base class of `Derived`
without regard to cv-qualifiers, or `Base` and `Derived` are not unions and
name the same class type. -/
@[simp] def isBaseOf : BinaryTrait :=
  { value := fun B D =>
      match B.ty, D.ty with
      | .class_ b, .class_ d =>
        (!(L.E.cls b).isUnion && b == d) || isBaseOfUpTo L.E L.E.depth b d
      | _, _ => false
    pre := fun B D => B.ty.isClass = true → D.ty.isClass = true → removeCV B ≠ removeCV D →
      L.E.complete D = true }

/-- [meta.rel] `is_virtual_base_of<Base, Derived>`: `Base` is a virtual base
class of `Derived` without regard to cv-qualifiers. A class is never a virtual
base class of itself. -/
@[simp] def isVirtualBaseOf : BinaryTrait :=
  { value := fun B D =>
      match B.ty, D.ty with
      | .class_ b, .class_ d => isVirtualBaseOfUpTo L.E L.E.depth b d
      | _, _ => false
    pre := fun B D => B.ty.isClass && D.ty.isClass → L.E.complete D }
where
  isVirtualBaseOfUpTo (E : TypeEnv) : Nat → EntityId → EntityId → Bool
    | 0, _, _ => false
    | d + 1, b, d' =>
      let bases := (E.cls d').bases
      bases.any (fun x => x.virtual && x.cls == b) ||
        bases.any (fun x => isVirtualBaseOfUpTo E d b x.cls)

/-- [meta.rel]/6 `is_convertible<From, To>`: the expression `To test() { return
declval<From>(); }` is well-formed, with the operand of `return` treated as an
unevaluated operand and only its immediate context considered. -/
@[simp] def isConvertible : BinaryTrait :=
  { value := fun F T => L.wf (.fnReturn T (declvalE F))
    pre := fun F T => CompleteOrVoidOrUnbounded L.E F ∧ CompleteOrVoidOrUnbounded L.E T }

/-- [meta.rel] `is_nothrow_convertible<From, To>`. -/
@[simp] def isNothrowConvertible : BinaryTrait :=
  { value := fun F T => (isConvertible L).value F T && L.noThrow (.fnReturn T (declvalE F))
    pre := fun F T => CompleteOrVoidOrUnbounded L.E F ∧ CompleteOrVoidOrUnbounded L.E T }

/-- [meta.rel] `is_layout_compatible<T, U>` ([term.layout.compatible.type]). -/
@[simp] def isLayoutCompatible : BinaryTrait :=
  { value := L.layoutCompatible
    pre := fun T U => CompleteOrVoidOrUnbounded L.E T ∧ CompleteOrVoidOrUnbounded L.E U }

/-- [meta.rel] `is_pointer_interconvertible_base_of<Base, Derived>`. -/
@[simp] def isPointerInterconvertibleBaseOf : BinaryTrait :=
  { value := fun B D =>
      match B.ty, D.ty with
      | .class_ b, .class_ d =>
        (!(L.E.cls b).isUnion && b == d) || L.ptrInterconvertibleBase b d
      | _, _ => false
    pre := fun B D => B.ty.isClass = true → D.ty.isClass = true → removeCV B ≠ removeCV D →
      L.E.complete D = true }

/-- [meta.rel] `is_invocable<Fn, ArgTypes...>`: `INVOKE(declval<Fn>(), declval<ArgTypes>()...)`
is well-formed as an unevaluated operand. -/
@[simp] def isInvocable : VariadicTrait :=
  { value := fun Fn Args => L.wfExpr (invokeE Fn Args)
    pre := fun Fn Args => CompleteOrVoidOrUnbounded L.E Fn ∧ AllCompleteOrVoidOrUnbounded L.E Args }

/-- [meta.rel] `is_invocable_r<R, Fn, ArgTypes...>`: `INVOKE<R>(...)`. -/
def isInvocableR (R : QualType) : VariadicTrait :=
  { value := fun Fn Args => L.wfExpr (invokeRE R Fn Args)
    pre := fun Fn Args => CompleteOrVoidOrUnbounded L.E Fn ∧ CompleteOrVoidOrUnbounded L.E R ∧
      AllCompleteOrVoidOrUnbounded L.E Args }

/-- [meta.rel] `is_nothrow_invocable<Fn, ArgTypes...>`. -/
@[simp] def isNothrowInvocable : VariadicTrait :=
  { value := fun Fn Args => (isInvocable L).value Fn Args && L.noThrowExpr (invokeE Fn Args)
    pre := fun Fn Args => CompleteOrVoidOrUnbounded L.E Fn ∧ AllCompleteOrVoidOrUnbounded L.E Args }

/-- [meta.rel] `is_nothrow_invocable_r<R, Fn, ArgTypes...>`. -/
def isNothrowInvocableR (R : QualType) : VariadicTrait :=
  { value := fun Fn Args => (isInvocableR L R).value Fn Args && L.noThrowExpr (invokeRE R Fn Args)
    pre := fun Fn Args => CompleteOrVoidOrUnbounded L.E Fn ∧ CompleteOrVoidOrUnbounded L.E R ∧
      AllCompleteOrVoidOrUnbounded L.E Args }

/-- [meta.rel]/3 `ELEMS-OF(T)`: the pack `get<N>(declval<T>())` for the
`tuple_size_v<remove_reference_t<T>>` indices. -/
def elemsOfSpec (T : QualType) : List Expr :=
  elemsOf (fun U => L.tupleSize (removeReference U)) T

/-- [meta.rel] `is_applicable<Fn, Tuple>`: `tuple-like<Tuple>` and
`INVOKE(declval<Fn>(), ELEMS-OF(Tuple)...)` is well-formed. -/
@[simp] def isApplicable : BinaryTrait :=
  { value := fun Fn T => L.tupleLike (removeReference T) && L.wfExpr (.invoke (declvalE Fn) (ExprList.ofList (elemsOfSpec L T)))
    pre := fun Fn T => CompleteOrVoidOrUnbounded L.E Fn ∧ CompleteOrVoidOrUnbounded L.E T }

/-- [meta.rel] `is_nothrow_applicable<Fn, Tuple>`. -/
@[simp] def isNothrowApplicable : BinaryTrait :=
  { value := fun Fn T => (isApplicable L).value Fn T &&
      L.noThrowExpr (.invoke (declvalE Fn) (ExprList.ofList (elemsOfSpec L T)))
    pre := fun Fn T => CompleteOrVoidOrUnbounded L.E Fn ∧ CompleteOrVoidOrUnbounded L.E T }

/-! ## [meta.rel]/4-6: conventions -/

/- Replace every `declval<T>()` with a trivial function call. -/
mutual
  def Expr.triv : Expr → Expr
    | .declval T => .call (.declval T) .nil
    | .call f args => .call f.triv args.triv
    | .assign a b => .assign a.triv b.triv
    | .swap a b => .swap a.triv b.triv
    | .invoke f args => .invoke f.triv args.triv
    | .invokeR r f args => .invokeR r f.triv args.triv
    | .cond c a b => .cond c.triv a.triv b.triv
    | .staticCast T e => .staticCast T e.triv
    | .pseudoDtor U e => .pseudoDtor U e.triv
    | e => e
  def ExprList.triv : ExprList → ExprList
    | .nil => .nil
    | .cons e es => .cons e.triv es.triv
end

/-- [meta.rel]/4: for defining these templates, `declval<T>()` is considered a
trivial function call that is not an odr-use, so it never makes an expression
non-trivial or potentially throwing by itself. -/
structure DeclvalConvention (L : Lang) : Prop where
  noThrow_declval : ∀ T, L.noThrowExpr (.declval T) = true
  /-- Nothrow-ness of a statement is preserved when `declval<T>()` is replaced by a trivial non-odr-use call. -/
  noThrow_stable : ∀ S : Stmt, L.noThrow S = L.noThrow (match S with
    | .init T args => .init T args.triv
    | .initCopy T e => .initCopy T e.triv
    | .fnReturn T e => .fnReturn T e.triv
    | .expr e => .expr e.triv)

/-- [meta.rel]/6: only the validity of the immediate context of the `return`
operand is considered; instantiations triggered by the initialization are not
in the immediate context and may render the program ill-formed. -/
def ImmediateContextOnly (L : Lang) : Prop :=
  ∀ F T, (isConvertible L).value F T = L.wf (.fnReturn T (declvalE F))

theorem isConvertible_immediateContext : ImmediateContextOnly L := fun _ _ => rfl

end

section Examples
open CppStd

/-- [meta.rel]/5 example: `struct B {}; struct B1 : B {}; struct B2 : B {};
struct D : private B1, private B2 {};` with entities `B = 0`, `B1 = 1`, `B2 = 2`, `D = 3`. -/
def baseEnv : TypeEnv where
  depth := 4
  cls := fun c =>
    let info : ClassInfo := { (default : ClassInfo) with complete := true, bases := [] }
    if c.id = 0 then { info with bases := [] }
    else if c.id = 1 then { info with bases := [{ access := .priv, virtual := false, cls := ⟨0⟩ }] }
    else if c.id = 2 then { info with bases := [{ access := .priv, virtual := false, cls := ⟨0⟩ }] }
    else if c.id = 3 then { info with bases := [{ access := .priv, virtual := false, cls := ⟨1⟩ }, { access := .priv, virtual := false, cls := ⟨2⟩ }] }
    else { info with isUnion := true }
  enm := fun _ => { complete := true, isScoped := false, underlying := fund .int }

def baseLang : Lang where
  env := baseEnv
  wf := fun _ => true
  noThrow := fun _ => true
  trivial := fun _ => false
  bindsTemporary := fun _ => false
  typeOf := fun _ => none
  wfExpr := fun _ => true
  noThrowExpr := fun _ => true
  tupleLike := fun _ => false
  tupleSize := fun _ => none
  ptrInterconvertibleBase := fun _ _ => false
  layoutCompatible := fun _ _ => false
  uniqueRepr := fun _ => true
  alignOf := fun _ => 1
  ptrInterconvertibleMember := fun _ _ => false
  correspondingMembers := fun _ _ _ _ => false
  withinLifetime := fun _ => false
  constantSubexpression := fun _ => false
  usableInConstantExpressions := fun _ => false
  lifetimeBeganWithin := fun _ _ => false

private def cls (n : Nat) : QualType := QualType.mk {} (.class_ ⟨n⟩)

-- is_base_of_v<B, D> is true: `B` is an indirect base of `D` through `B1`.
#guard (isBaseOf baseLang).value (cls 0) (cls 3) = true
-- is_base_of_v<const B, D> is true.
#guard (isBaseOf baseLang).value (QualType.mk CV.c (.class_ ⟨0⟩)) (cls 3) = true
-- is_base_of_v<B, const D> is true.
#guard (isBaseOf baseLang).value (cls 0) (QualType.mk CV.c (.class_ ⟨3⟩)) = true
-- is_base_of_v<B, const B> is true.
#guard (isBaseOf baseLang).value (cls 0) (QualType.mk CV.c (.class_ ⟨0⟩)) = true
-- is_base_of_v<D, B> is false.
#guard (isBaseOf baseLang).value (cls 3) (cls 0) = false
-- is_base_of_v<B&, D&> is false.
#guard (isBaseOf baseLang).value (QualType.mk {} (.reference .lvalue (cls 0))) (QualType.mk {} (.reference .lvalue (cls 3))) = false
-- is_base_of_v<B[3], D[3]> is false.
#guard (isBaseOf baseLang).value (QualType.mk {} (.array (cls 0) (some 3))) (QualType.mk {} (.array (cls 3) (some 3))) = false
-- is_base_of_v<int, int> is false.
#guard (isBaseOf baseLang).value (fund .int) (fund .int) = false
-- A union is not a base of itself.
#guard (isBaseOf baseLang).value (cls 4) (cls 4) = false

/-- `is_same` is decided by type equality. -/
theorem isSame_eq (T U : QualType) : (isSame).value T U = decide (T = U) := rfl

/-- `is_same<T, T>` holds. -/
theorem isSame_refl (T : QualType) : (isSame).value T T = true := by simp [isSame]

/-- `is_same` is symmetric. -/
theorem isSame_symm (T U : QualType) : (isSame).value T U = (isSame).value U T := by
  by_cases h : T = U <;> simp [isSame, h] <;> exact fun h' => h h'.symm

/-- `is_invocable_r_v<R, Fn, Args...>` implies `is_invocable_v<Fn, Args...>`
only in one direction in general; but `is_nothrow_invocable` implies
`is_invocable`. -/
theorem nothrowInvocable_invocable (Fn : QualType) (Args : List QualType) :
    (isNothrowInvocable L).value Fn Args = true → (isInvocable L).value Fn Args = true := by
  simp only [isNothrowInvocable, Bool.and_eq_true]; exact fun h => h.1

theorem nothrowConvertible_convertible (F T : QualType) :
    (isNothrowConvertible L).value F T = true → (isConvertible L).value F T = true := by
  simp only [isNothrowConvertible, Bool.and_eq_true]; exact fun h => h.1

end Examples

end CppStd.Meta.Part02
