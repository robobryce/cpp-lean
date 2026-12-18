import CppStd.Memory.Part02.Create

/-!
# [unique.ptr.special] Specialized algorithms and [unique.ptr.io] I/O
-/

namespace CppStd.Memory.Part02
namespace Special

variable {W P Dl : Type}

/-! ## `swap` -/

/-- [unique.ptr.special]/1:
`template<class T, class D> constexpr void swap(unique_ptr<T, D>& x, unique_ptr<T, D>& y) noexcept;`
*Constraints:* `is_swappable_v<D>` is `true`. -/
def swapSpec (env : TypeEnv) (R : ReqEnv) (i : Inst) : FnSpec :=
  { Single.swapMember R i with constraints := env.isSwappable i.D }

/-- [unique.ptr.special]/2: *Effects:* Calls `x.swap(y)`. -/
def swap (M : Sem W P Dl) (x y : Addr) (s : State W P Dl) : Result (State W P Dl) Unit :=
  Single.swap M x y s

/-! ## Comparison of two unique pointers -/

/-- [unique.ptr.special]/3: `operator==(x, y)`. *Returns:*
`x.get() == y.get()`, where `eq` is the meaning of `==` on the two pointer
types ([expr.eq]). -/
def opEq {P₁ P₂ D₁ D₂ : Type} (eq : P₁ → P₂ → Bool) (x : UniquePtr P₁ D₁)
    (y : UniquePtr P₂ D₂) : Bool :=
  eq x.p y.p

/-- [unique.ptr.special]/4: "Let `CT` denote
`common_type_t<unique_ptr<T1, D1>::pointer, unique_ptr<T2, D2>::pointer>`"
([meta.trans.other]); `none` if there is no common type. -/
def commonPointerType (env : TypeEnv) (i₁ i₂ : Inst) : Option QualType :=
  env.commonType (i₁.pointer env) (i₂.pointer env)

/-- [alg.sorting]/4: a comparison `comp` induces a strict weak ordering:
it is irreflexive and transitive, and the induced equivalence
`equiv(a, b) = !comp(a, b) && !comp(b, a)` is transitive. Required of
`less<CT>` by [unique.ptr.special]/6 and /14. -/
structure StrictWeakOrder {C : Type} (comp : C → C → Bool) : Prop where
  irrefl : ∀ a, comp a a = false
  trans : ∀ a b c, comp a b = true → comp b c = true → comp a c = true
  equiv_trans : ∀ a b c, comp a b = false → comp b a = false → comp b c = false →
    comp c b = false → comp a c = false ∧ comp c a = false

/-- [unique.ptr.special]/5, /6: specification of
`operator<(const unique_ptr<T1, D1>&, const unique_ptr<T2, D2>&)`.
*Mandates:* both `pointer` types are implicitly convertible to `CT`.
*Preconditions:* `less<CT>` is a function object type that induces a
strict weak ordering on the pointer values (the ordering part is
`StrictWeakOrder`, on the run-time model). -/
def ltSpec (env : TypeEnv) (lessCT : QualType → QualType) (i₁ i₂ : Inst) : FnSpec where
  constraints := true
  mandates :=
    match commonPointerType env i₁ i₂ with
    | some ct => env.implicitlyConvertible (i₁.pointer env) ct &&
        env.implicitlyConvertible (i₂.pointer env) ct
    | none => false
  expects := ∃ ct, commonPointerType env i₁ i₂ = some ct ∧
    env.isFunctionObjectType (lessCT ct) = true
  isNoexcept := false
  isExplicit := false
  deleted := false

/-- The run-time vocabulary of the relational operators of
[unique.ptr.special]/4–/10: the values of `CT`, the implicit conversions of
the two pointer types to it (/5), and `less<CT>()` (/6, /7). -/
structure Cmp (P₁ P₂ C : Type) where
  conv₁ : P₁ → C
  conv₂ : P₂ → C
  less : C → C → Bool

variable {P₁ P₂ D₁ D₂ C : Type}

/-- `CT` is symmetric in the two pointer types ([meta.trans.other]), so
`y < x` uses the same `less<CT>` with the conversions exchanged
([unique.ptr.special]/8, /9). -/
def Cmp.flip (c : Cmp P₁ P₂ C) : Cmp P₂ P₁ C := ⟨c.conv₂, c.conv₁, c.less⟩

/-- [unique.ptr.special]/7: `operator<`. *Returns:*
`less<CT>()(x.get(), y.get())`. -/
def opLt (c : Cmp P₁ P₂ C) (x : UniquePtr P₁ D₁) (y : UniquePtr P₂ D₂) : Bool :=
  c.less (c.conv₁ x.p) (c.conv₂ y.p)

/-- [unique.ptr.special]/8: `operator>`. *Returns:* `y < x`. -/
def opGt (c : Cmp P₁ P₂ C) (x : UniquePtr P₁ D₁) (y : UniquePtr P₂ D₂) : Bool :=
  opLt c.flip y x

/-- [unique.ptr.special]/9: `operator<=`. *Returns:* `!(y < x)`. -/
def opLe (c : Cmp P₁ P₂ C) (x : UniquePtr P₁ D₁) (y : UniquePtr P₂ D₂) : Bool :=
  !opLt c.flip y x

/-- [unique.ptr.special]/10: `operator>=`. *Returns:* `!(x < y)`. -/
def opGe (c : Cmp P₁ P₂ C) (x : UniquePtr P₁ D₁) (y : UniquePtr P₂ D₂) : Bool :=
  !opLt c x y

/-- [unique.ptr.special]/11: `operator<=>`. The *requires-clause*
`three_way_comparable_with<pointer₁, pointer₂>` is the constraint. -/
def threeWaySpec (env : TypeEnv) (i₁ i₂ : Inst) : FnSpec where
  constraints := env.threeWayComparableWith (i₁.pointer env) (i₂.pointer env)
  mandates := true
  expects := True
  isNoexcept := false
  isExplicit := false
  deleted := false

/-- [unique.ptr.special]/11: the return type
`compare_three_way_result_t<pointer₁, pointer₂>` ([cmp.result]). -/
def threeWayResultType (env : TypeEnv) (i₁ i₂ : Inst) : Option QualType :=
  env.compareThreeWayResult (i₁.pointer env) (i₂.pointer env)

/-- [unique.ptr.special]/11: *Returns:*
`compare_three_way()(x.get(), y.get())`, where `cmp` is the meaning of
`compare_three_way` on the two pointer types ([comparisons.three.way]) and
`K` its comparison category type. -/
def opThreeWay {K : Type} (cmp : P₁ → P₂ → K) (x : UniquePtr P₁ D₁) (y : UniquePtr P₂ D₂) : K :=
  cmp x.p y.p

/-- [unique.ptr.special]/8–/10: `>`, `<=`, `>=` in terms of `<`. -/
theorem relational_defs (c : Cmp P₁ P₂ C) (x : UniquePtr P₁ D₁) (y : UniquePtr P₂ D₂) :
    opGt c x y = c.less (c.conv₂ y.p) (c.conv₁ x.p) ∧
    opLe c x y = !opGt c x y ∧ opGe c x y = !opLt c x y := ⟨rfl, rfl, rfl⟩

/-- [unique.ptr.special]/6: under the precondition that `less<CT>` induces
a strict weak ordering, `<` and `>` exclude each other, so `x < y` implies
`x <= y`, and at least one of `x <= y`, `x >= y` holds. -/
theorem lt_asymm (c : Cmp P₁ P₂ C) (h : StrictWeakOrder c.less) (x : UniquePtr P₁ D₁)
    (y : UniquePtr P₂ D₂) :
    (opLt c x y = true → opGt c x y = false ∧ opLe c x y = true) ∧
    (opLe c x y = true ∨ opGe c x y = true) := by
  have asym : ∀ a b, c.less a b = true → c.less b a = false := by
    intro a b hab
    cases hba : c.less b a with
    | false => rfl
    | true => have := h.trans a b a hab hba; rw [h.irrefl] at this; cases this
  constructor
  · intro hlt
    have := asym _ _ hlt
    simp [opGt, opLe, opLt, Cmp.flip, this]
  · simp only [opLe, opGe, opLt, Cmp.flip]
    cases hxy : c.less (c.conv₁ x.p) (c.conv₂ y.p) with
    | false => right; rfl
    | true => left; simp [asym _ _ hxy]

/-- [unique.ptr.special]/6, /7: for unique pointers of one type, `<` is a
strict weak ordering on unique pointers (it inherits the properties of
`less<CT>` through `get()`). -/
theorem opLt_strictWeakOrder (c : Cmp P₁ P₁ C) (hc : c.conv₁ = c.conv₂)
    (h : StrictWeakOrder c.less) :
    StrictWeakOrder (fun (x y : UniquePtr P₁ D₁) => opLt c x y) := by
  simp only [opLt, ← hc]
  exact ⟨fun a => h.irrefl _, fun a b d => h.trans _ _ _, fun a b d => h.equiv_trans _ _ _⟩

/-! ## Comparison with `nullptr` -/

section Null
variable [DecidableEq P]

/-- [unique.ptr.special]/12: `operator==(x, nullptr)` (`noexcept`).
*Returns:* `!x`. -/
def opEqNull (M : Sem W P Dl) (x : UniquePtr P Dl) : Bool := !Single.opBool M x

/-- [unique.ptr.special]/12 with [unique.ptr.single.observers]/10:
`x == nullptr` exactly when `x.get() == nullptr`, i.e. when `x` owns
nothing. -/
theorem opEqNull_iff (M : Sem W P Dl) (x : UniquePtr P Dl) :
    opEqNull M x = true ↔ x.p = M.null := by
  simp [opEqNull, Single.opBool]

/-- [unique.ptr.special]/13: *Preconditions* of the comparisons with
`nullptr`: `less<unique_ptr<T, D>::pointer>` is a function object type
(the strict weak ordering is `StrictWeakOrder` on the run-time model). -/
def ltNullSpec (env : TypeEnv) (lessOf : QualType → QualType) (i : Inst) : FnSpec where
  constraints := true
  mandates := true
  expects := env.isFunctionObjectType (lessOf (i.pointer env)) = true
  isNoexcept := false
  isExplicit := false
  deleted := false

/-- [unique.ptr.special]/14, first function template: `x < nullptr`.
*Returns:* `less<pointer>()(x.get(), nullptr)`. -/
def opLtNull (M : Sem W P Dl) (less : P → P → Bool) (x : UniquePtr P Dl) : Bool :=
  less x.p M.null

/-- [unique.ptr.special]/14, second function template: `nullptr < x`.
*Returns:* `less<pointer>()(nullptr, x.get())`. -/
def opNullLt (M : Sem W P Dl) (less : P → P → Bool) (x : UniquePtr P Dl) : Bool :=
  less M.null x.p

/-- [unique.ptr.special]/15: `x > nullptr`. *Returns:* `nullptr < x`. -/
def opGtNull (M : Sem W P Dl) (less : P → P → Bool) (x : UniquePtr P Dl) : Bool :=
  opNullLt M less x

/-- [unique.ptr.special]/15: `nullptr > x`. *Returns:* `x < nullptr`. -/
def opNullGt (M : Sem W P Dl) (less : P → P → Bool) (x : UniquePtr P Dl) : Bool :=
  opLtNull M less x

/-- [unique.ptr.special]/16: `x <= nullptr`. *Returns:* `!(nullptr < x)`. -/
def opLeNull (M : Sem W P Dl) (less : P → P → Bool) (x : UniquePtr P Dl) : Bool :=
  !opNullLt M less x

/-- [unique.ptr.special]/16: `nullptr <= x`. *Returns:* `!(x < nullptr)`. -/
def opNullLe (M : Sem W P Dl) (less : P → P → Bool) (x : UniquePtr P Dl) : Bool :=
  !opLtNull M less x

/-- [unique.ptr.special]/17: `x >= nullptr`. *Returns:* `!(x < nullptr)`. -/
def opGeNull (M : Sem W P Dl) (less : P → P → Bool) (x : UniquePtr P Dl) : Bool :=
  !opLtNull M less x

/-- [unique.ptr.special]/17: `nullptr >= x`. *Returns:* `!(nullptr < x)`. -/
def opNullGe (M : Sem W P Dl) (less : P → P → Bool) (x : UniquePtr P Dl) : Bool :=
  !opNullLt M less x

/-- [unique.ptr.special]/18: `operator<=>(x, nullptr)`; the
*requires-clause* is `three_way_comparable<pointer>` ([cmp.concept]). -/
def threeWayNullSpec (env : TypeEnv) (i : Inst) : FnSpec where
  constraints := env.threeWayComparableWith (i.pointer env) (i.pointer env)
  mandates := true
  expects := True
  isNoexcept := false
  isExplicit := false
  deleted := false

/-- [unique.ptr.special]/18: *Returns:*
`compare_three_way()(x.get(), static_cast<pointer>(nullptr))`. -/
def opThreeWayNull {K : Type} (M : Sem W P Dl) (cmp : P → P → K) (x : UniquePtr P Dl) : K :=
  cmp x.p M.null

omit [DecidableEq P] in
/-- [unique.ptr.special]/13–/17: under the precondition that `less`
induces a strict weak ordering, a unique pointer that owns nothing is
neither less nor greater than `nullptr`, and is both `<=` and `>=` it; and
the mirrored operators agree (`x <= nullptr` is `nullptr >= x`, …). -/
theorem null_relational (M : Sem W P Dl) (less : P → P → Bool) (h : StrictWeakOrder less)
    (x : UniquePtr P Dl) :
    (x.p = M.null → opLtNull M less x = false ∧ opGtNull M less x = false ∧
      opLeNull M less x = true ∧ opGeNull M less x = true) ∧
    opLeNull M less x = opNullGe M less x ∧ opGeNull M less x = opNullLe M less x ∧
    opGtNull M less x = opNullLt M less x ∧ opNullGt M less x = opLtNull M less x := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro hn
  simp [opLtNull, opGtNull, opLeNull, opGeNull, opNullLt, hn, h.irrefl]

end Null

/-- [unique.ptr.special]/3, /12 example on `Nat`-valued pointers with null
`0` and the default deleter model: equality compares stored pointers
only, never deleters. -/
example : opEq (fun (a b : Nat) => a == b) (⟨3, "d1"⟩ : UniquePtr Nat String)
    (⟨3, false⟩ : UniquePtr Nat Bool) = true := by decide

/-- [unique.ptr.special]/7–/10 example with `less` = `<` on `Nat`. -/
example :
    let c : Cmp Nat Nat Nat := ⟨id, id, fun a b => decide (a < b)⟩
    let x : UniquePtr Nat Unit := ⟨1, ()⟩
    let y : UniquePtr Nat Unit := ⟨2, ()⟩
    opLt c x y = true ∧ opGt c x y = false ∧ opLe c x y = true ∧ opGe c x y = false ∧
      opLe c x x = true ∧ opGe c x x = true := by decide

end Special

/-! ## [unique.ptr.io] -/

namespace IO

/-- [unique.ptr.io]/1:
`template<class E, class T, class Y, class D> basic_ostream<E, T>& operator<<(basic_ostream<E, T>& os, const unique_ptr<Y, D>& p);`
*Constraints:* `os << p.get()` is a valid expression (`charT`, `traits`
are the stream's template arguments `E`, `T`). -/
def insertSpec (env : TypeEnv) (charT traits : QualType) (i : Inst) : FnSpec where
  constraints := env.streamInsertValid charT traits (i.pointer env)
  mandates := true
  expects := True
  isNoexcept := false
  isExplicit := false
  deleted := false

/-- [unique.ptr.io]/2, /3: *Effects:* equivalent to `os << p.get();`
*Returns:* `os`. `Os` is the state of the stream object, `ins` the meaning
of `os << v` for a value of type `pointer` ([ostream.formatted]), which may
exit via an exception (`none`); `os` is identified by its address `ref`,
which is what the function returns. -/
def insert {Os P Dl Ref : Type} (ins : Os → P → Option Os) (ref : Ref) (os : Os)
    (p : UniquePtr P Dl) : Option (Ref × Os) :=
  (ins os p.p).map fun os' => (ref, os')

/-- [unique.ptr.io]/2, /3: the stream ends in the state `os << p.get()`
leaves it in, the returned reference is `os`, and the output does not
depend on the deleter. -/
theorem insert_spec {Os P Dl Ref : Type} (ins : Os → P → Option Os) (ref : Ref) (os os' : Os)
    (p : UniquePtr P Dl) (r : Ref) :
    insert ins ref os p = some (r, os') ↔ r = ref ∧ ins os (Single.get p) = some os' := by
  unfold insert Single.get
  cases ins os p.p <;> simp [eq_comm]

/-- [unique.ptr.io]/2 example: a stream modelled as the list of values
written to it. -/
example : insert (fun (os : List Nat) v => some (os ++ [v])) () [1]
    (⟨7, "deleter"⟩ : UniquePtr Nat String) = some ((), [1, 7]) := by decide

end IO
end CppStd.Memory.Part02
