import CppStd.Concepts.Part01.Swap

/-!
# [concepts.compare]: comparison concepts
-/

namespace CppStd.Concepts.Part01
open CppStd

/-! ## [concepts.compare.general] -/

/-- [concepts.compare.general]/2: the two forms of
`CONVERT_TO_LVALUE<C>(E)`. -/
inductive ConvertToLvalueForm where
  /-- `static_cast<const C&>(as_const(E))`. -/
  | asConst
  /-- `static_cast<const C&>(std::move(E))`. -/
  | move
  deriving Repr, DecidableEq

/-- [concepts.compare.general]/2: `CONVERT_TO_LVALUE<C>(E)` is
`static_cast<const C&>(as_const(E))` if that is a valid expression, and
`static_cast<const C&>(std::move(E))` otherwise. Returns the form chosen and
whether the resulting expression is valid. -/
def convertToLvalue (L : Lang) (C : QualType) (e : ExprTy) : ConvertToLvalueForm × Bool :=
  let target := addLvalueReference (addConst C)
  match e.asConst with
  | some a =>
    if L.staticCastValid target a then (.asConst, true)
    else (.move, L.staticCastValid target e.move)
  | none => (.move, L.staticCastValid target e.move)

/-- [concepts.compare.general]/2: the first form is chosen exactly when it is
valid. -/
theorem convertToLvalue_asConst_iff (L : Lang) (C : QualType) (e : ExprTy) :
    (convertToLvalue L C e).1 = .asConst ↔
      ∃ a, e.asConst = some a ∧
        L.staticCastValid (addLvalueReference (addConst C)) a = true := by
  unfold convertToLvalue
  cases h : e.asConst with
  | none => simp
  | some a =>
    cases h' : L.staticCastValid (addLvalueReference (addConst C)) a <;> simp [h']

/-! ## [concept.booleantestable] -/

/-- [concept.booleantestable]/1: exposition-only
`boolean-testable-impl<T> = convertible_to<T, bool>`. -/
def booleanTestableImpl (L : Lang) (T : QualType) : Bool :=
  convertibleTo L T (.unqual (.fundamental .bool))

/-- [concept.booleantestable]/3–4: a function parameter of a declaration of
`operator&&` or `operator||`, described relative to the expression `e`
(with `decltype((e))` being `T`). -/
structure OpParam where
  /-- The declared type `P` is dependent on a template parameter ([temp.dep.type]). -/
  dependent : Bool
  /-- There exists an implicit conversion sequence from `e` to `P` ([over.best.ics]). -/
  hasConversionSequence : Bool
  /-- `P` contains a template parameter that participates in template argument
  deduction ([temp.deduct.type]). -/
  hasDeducibleParam : Bool
  /-- Template argument deduction for a function call ([temp.deduct.call])
  with `e` as the argument succeeds. -/
  deductionSucceeds : Bool
  /-- If `P` is cv `X` or a reference thereto where `X` names a specialization
  of a class template: the innermost enclosing non-inline namespace of that
  class template. -/
  classTemplateSpecNamespace : Option String
  deriving Repr, DecidableEq

/-- [concept.booleantestable]/3: a *disqualifying parameter* is a function
parameter whose declared type `P` is not dependent on a template parameter
and there exists an implicit conversion sequence from `e` to `P`; or is
dependent on one or more template parameters and either `P` contains no
template parameter that participates in template argument deduction, or
template argument deduction with `e` as the argument succeeds. -/
def OpParam.disqualifying (p : OpParam) : Bool :=
  if p.dependent then !p.hasDeducibleParam || p.deductionSucceeds
  else p.hasConversionSequence

/-- [concept.booleantestable]/4–5: a declaration of `operator&&` or
`operator||`. -/
structure OpDecl where
  /-- Whether this is a function template declaration. -/
  isTemplate : Bool
  /-- The innermost enclosing non-inline namespace of the declaration. -/
  enclosingNamespace : String
  /-- [dcl.meaning]: whether a name is bound to the declared function
  template (not so for e.g. a friend declared only in a class). -/
  nameBound : Bool
  params : List OpParam
  deriving Repr, DecidableEq

/-- [concept.booleantestable]/4: a *key parameter* of a function template `D`
is a function parameter of type cv `X` or reference thereto, where `X` names
a specialization of a class template that has the same innermost enclosing
non-inline namespace as `D`, and `X` contains at least one template parameter
that participates in template argument deduction. -/
def OpDecl.isKeyParam (d : OpDecl) (p : OpParam) : Bool :=
  d.isTemplate && p.classTemplateSpecNamespace == some d.enclosingNamespace &&
    p.hasDeducibleParam

/-- [concept.booleantestable]/4: the key parameters of a declaration. -/
def OpDecl.keyParams (d : OpDecl) : List OpParam := d.params.filter d.isKeyParam

/-- [concept.booleantestable]/5: a *disqualifying declaration* is a
(non-template) function declaration that contains at least one disqualifying
parameter; or a function template declaration that contains at least one
disqualifying parameter, where at least one disqualifying parameter is a key
parameter, or the declaration contains no key parameters, or the declaration
declares a function template to which no name is bound. -/
def OpDecl.disqualifying (d : OpDecl) : Bool :=
  d.params.any (·.disqualifying) &&
  (!d.isTemplate ||
    (d.params.any (fun p => p.disqualifying && d.isKeyParam p) ||
     d.keyParams.isEmpty || !d.nameBound))

/-- [concept.booleantestable]/4 (example): in
`namespace Z { template<class> struct C {}; template<class T> void
operator&&(C<T> x, T y); template<class T> void
operator||(C<type_identity_t<T>> x, T y); }` (relative to an `e` that is not
a `C` specialization) ... -/
def exampleZAnd : OpDecl :=
  { isTemplate := true, enclosingNamespace := "Z", nameBound := true,
    params := [⟨true, false, true, false, some "Z"⟩, ⟨true, false, true, true, none⟩] }

/-- [concept.booleantestable]/4 (example): `Z::operator||`. -/
def exampleZOr : OpDecl :=
  { isTemplate := true, enclosingNamespace := "Z", nameBound := true,
    params := [⟨true, false, false, false, some "Z"⟩, ⟨true, false, true, true, none⟩] }

/-- [concept.booleantestable]/4 (example): the declaration of `Z::operator&&`
contains one key parameter, `C<T> x`, and the declaration of `Z::operator||`
contains no key parameters. -/
example : exampleZAnd.keyParams.length = 1 ∧ exampleZAnd.keyParams = exampleZAnd.params.take 1 ∧
    exampleZOr.keyParams = [] := by decide

/-- [concept.booleantestable]/5: consequently `Z::operator||` is a
disqualifying declaration for every `e` (it has a disqualifying parameter
and no key parameter), whereas `Z::operator&&` is not disqualifying for an
`e` that is not a `C<T>`: its only disqualifying parameter is `T y`, which
is not key. -/
example : exampleZOr.disqualifying = true ∧ exampleZAnd.disqualifying = false := by decide

/-- [concept.booleantestable]/2: the results of the two name lookups for
`operator&&` and `operator||` relevant to a type `T`. -/
structure LogicalOpLookup where
  /-- `remove_cvref_t<T>` is a class type. -/
  isClass : Bool
  /-- Declarations found by a search for the names `operator&&` and
  `operator||` in the scope of `remove_cvref_t<T>` ([class.member.lookup]). -/
  classScope : List OpDecl
  /-- Declarations found by argument-dependent lookup ([basic.lookup.argdep])
  for those names with `T` as the only argument type. -/
  adl : List OpDecl
  deriving Repr, DecidableEq

/-- [concept.booleantestable]/2: `T` models `boolean-testable-impl` only if
either `remove_cvref_t<T>` is not a class type, or a search for the names
`operator&&` and `operator||` in the scope of `remove_cvref_t<T>` finds
nothing; and argument-dependent lookup for those names with `T` as the only
argument type finds no disqualifying declaration. -/
def LogicalOpLookup.models (l : LogicalOpLookup) : Bool :=
  (!l.isClass || l.classScope.isEmpty) && l.adl.all (!·.disqualifying)

/-- [concept.booleantestable]/2: a non-class type with no associated
`operator&&`/`operator||` (e.g. `bool`, `int*`) meets the requirement; a
class with a member `operator&&` does not. -/
example : (LogicalOpLookup.mk false [] []).models = true ∧
    (LogicalOpLookup.mk true [⟨false, "", true, []⟩] []).models = false ∧
    (LogicalOpLookup.mk true [] [exampleZOr]).models = false ∧
    (LogicalOpLookup.mk true [] [exampleZAnd]).models = true := by decide

/-- [concept.booleantestable]/6 (note): the intention is that for `T1`, `T2`
each modeling `boolean-testable-impl`, `&&` and `||` in
`declval<T1>() && declval<T2>()` resolve to the built-in operators. In this
model: a (non-template) candidate found by ADL is viable only if every
parameter has an implicit conversion sequence, hence has a disqualifying
parameter (when it has any parameter), hence is excluded by /2. -/
theorem no_viable_nontemplate_candidate (l : LogicalOpLookup) (h : l.models = true)
    (d : OpDecl) (hd : d ∈ l.adl) (hnt : d.isTemplate = false) (hne : d.params ≠ [])
    (hnd : ∀ p ∈ d.params, p.dependent = false) :
    ¬ ∀ p ∈ d.params, p.hasConversionSequence = true := by
  intro hv
  unfold LogicalOpLookup.models at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hdq := h.2 d hd
  have : d.disqualifying = true := by
    unfold OpDecl.disqualifying
    rw [hnt]
    simp only [Bool.not_false, Bool.true_or, Bool.and_true, List.any_eq_true]
    cases hp : d.params with
    | nil => exact absurd hp hne
    | cons p ps =>
      refine ⟨p, List.mem_cons_self, ?_⟩
      have hm : p ∈ d.params := by rw [hp]; exact List.mem_cons_self
      unfold OpParam.disqualifying
      rw [hnd p hm, hv p hm]; rfl
  rw [this] at hdq
  cases hdq

/-- [concept.booleantestable]: exposition-only `boolean-testable<T> =
boolean-testable-impl<T> && requires(T&& t) { { !std::forward<T>(t) } ->
boolean-testable-impl; }`. -/
def booleanTestable (L : Lang) (T : QualType) : Bool :=
  booleanTestableImpl L T &&
  (match rrefTo T with
   | some _ => compoundReq (L.lnot (ExprTy.declval T)) (booleanTestableImpl L)
   | none => false)

/-- [concept.booleantestable]/7: with `e` an expression such that
`decltype((e))` is `T` and values of type `V`, `toBool v` being `bool(e)` and
`notToBool v` being `bool(!e)`: `T` models `boolean-testable` only if
`bool(e) == !bool(!e)` (together with /2 for `T` and for the type of `!e`). -/
def BooleanTestableModels {V : Type} (lookupT lookupNotT : LogicalOpLookup)
    (toBool notToBool : V → Bool) : Prop :=
  lookupT.models = true ∧ lookupNotT.models = true ∧ ∀ v, toBool v = !notToBool v

/-- [concept.booleantestable]/8 (example): `bool` models `boolean-testable`
(`!e` is the built-in negation), and so does a pointer type such as `int*`
(values modeled as addresses, null being `0`; `!p` is `p == nullptr`). -/
example : BooleanTestableModels ⟨false, [], []⟩ ⟨false, [], []⟩ (fun b : Bool => b) (fun b => !b) :=
  ⟨rfl, rfl, fun v => by cases v <;> rfl⟩

example : BooleanTestableModels ⟨false, [], []⟩ ⟨false, [], []⟩
    (fun p : Nat => p != 0) (fun p => p == 0) :=
  ⟨rfl, rfl, fun v => by simp [bne]⟩

#guard booleanTestable toyLang Toy.bool
#guard booleanTestable toyLang Toy.int
#guard !booleanTestable toyLang Toy.S
#guard !booleanTestable toyLang Toy.void

/-! ## [concept.comparisoncommontype] -/

/-- [concept.comparisoncommontype]: exposition-only
`comparison-common-type-with-impl<T, U, C = common_reference_t<const T&, const U&>>`:
`same_as<common_reference_t<const T&, const U&>, common_reference_t<const U&, const T&>>`
and `convertible_to<const T&, const C&> || convertible_to<T, const C&>` and
`convertible_to<const U&, const C&> || convertible_to<U, const C&>`. -/
def comparisonCommonTypeWithImpl (L : Lang) (T U : QualType) : Bool :=
  let ct := addLvalueReference (addConst T)
  let cu := addLvalueReference (addConst U)
  match L.commonReference ct cu, L.commonReference cu ct with
  | some C, some C' =>
    let cc := addLvalueReference (addConst C)
    sameAs C C' &&
    (convertibleTo L ct cc || convertibleTo L T cc) &&
    (convertibleTo L cu cc || convertibleTo L U cc)
  | _, _ => false

/-- [concept.comparisoncommontype]: exposition-only
`comparison-common-type-with<T, U> =
comparison-common-type-with-impl<remove_cvref_t<T>, remove_cvref_t<U>>`. -/
def comparisonCommonTypeWith (L : Lang) (T U : QualType) : Bool :=
  comparisonCommonTypeWithImpl L (removeCVRef T) (removeCVRef U)

/-- [concept.comparisoncommontype]/1: with `cT`, `cU` the meanings of
`CONVERT_TO_LVALUE<C>(t)` and `CONVERT_TO_LVALUE<C>(u)` on lvalues of type
`remove_cvref_t<T>`, `remove_cvref_t<U>`: `T` and `U` model
`comparison-common-type-with<T, U>` only if `CONVERT_TO_LVALUE<C>(t1)` equals
`CONVERT_TO_LVALUE<C>(t2)` if and only if `t1` equals `t2`, and likewise for
`u1`, `u2`. -/
def ComparisonCommonTypeWithModels {VT VU VC : Type} [Setoid VT] [Setoid VU] [Setoid VC]
    (cT : VT → VC) (cU : VU → VC) : Prop := ConversionsReflectEquality cT cU

/-- [concept.comparisoncommontype]: the concept ignores cv-qualifiers and
references on its arguments. -/
theorem comparisonCommonTypeWith_removeCVRef (L : Lang) (T U : QualType)
    (hT : removeCVRef (removeCVRef T) = removeCVRef T)
    (hU : removeCVRef (removeCVRef U) = removeCVRef U) :
    comparisonCommonTypeWith L (removeCVRef T) (removeCVRef U) = comparisonCommonTypeWith L T U := by
  unfold comparisonCommonTypeWith; rw [hT, hU]

#guard comparisonCommonTypeWith toyLang Toy.int (Toy.lref (Toy.const Toy.int))
#guard !comparisonCommonTypeWith toyLang Toy.int Toy.S

/-! ## [concept.equalitycomparable] -/

/-- [concept.equalitycomparable], [cmp.concept]: the requirement `{ a op b } -> boolean-testable` for all four orders of
operands used in [concept.equalitycomparable] and [cmp.concept]: `t op u`
and `u op t` for lvalues `t`, `u` of types `const remove_reference_t<T>`,
`const remove_reference_t<U>`. -/
def binopBothWays (L : Lang) (ops : List BinOp) (T U : QualType) : Bool :=
  match constLRefOfRemoveRef T, constLRefOfRemoveRef U with
  | some t, some u =>
    let et := ExprTy.idExpr t
    let eu := ExprTy.idExpr u
    ops.all fun op =>
      compoundReq (L.binop op et eu) (booleanTestable L) &&
      compoundReq (L.binop op eu et) (booleanTestable L)
  | _, _ => false

/-- [concept.equalitycomparable]: exposition-only
`weakly-equality-comparable-with<T, U>`: `t == u`, `t != u`, `u == t`,
`u != t` are valid with `boolean-testable` results. -/
def weaklyEqualityComparableWith (L : Lang) (T U : QualType) : Bool :=
  binopBothWays L [.eq, .ne] T U

/-- [concept.equalitycomparable]/1: meanings of the four comparison
expressions on values `t : VT`, `u : VU`; `none` means the operands are
outside the domain of the expression ([concepts.equality]/2), `some b` gives
the value of `bool(...)`. -/
structure EqOps (VT VU : Type) where
  /-- `t == u` -/
  eqTU : VT → VU → Option Bool
  /-- `t != u` -/
  neTU : VT → VU → Option Bool
  /-- `u == t` -/
  eqUT : VU → VT → Option Bool
  /-- `u != t` -/
  neUT : VU → VT → Option Bool

/-- [concept.equalitycomparable]/1: `T` and `U` model
`weakly-equality-comparable-with<T, U>` only if `t == u`, `u == t`,
`t != u`, `u != t` have the same domain; `bool(u == t) == bool(t == u)`;
`bool(t != u) == !bool(t == u)`; `bool(u != t) == bool(t != u)`. -/
structure WeaklyEqualityComparableWithModels {VT VU : Type} (O : EqOps VT VU) : Prop where
  sameDomain : ∀ t u, (O.eqUT u t).isSome = (O.eqTU t u).isSome ∧
    (O.neTU t u).isSome = (O.eqTU t u).isSome ∧ (O.neUT u t).isSome = (O.eqTU t u).isSome
  eq_symm : ∀ t u, O.eqUT u t = O.eqTU t u
  ne_eq : ∀ t u, O.neTU t u = (O.eqTU t u).map (!·)
  ne_symm : ∀ t u, O.neUT u t = O.neTU t u

/-- [concept.equalitycomparable]: `equality_comparable<T> =
weakly-equality-comparable-with<T, T>`. -/
def equalityComparable (L : Lang) (T : QualType) : Bool := weaklyEqualityComparableWith L T T

/-- [concept.equalitycomparable]/2: the `EqOps` of a single type with operators `==` and `!=`. -/
def EqOps.ofSame {V : Type} (eq ne : V → V → Option Bool) : EqOps V V := ⟨eq, ne, eq, ne⟩

/-- [concept.equalitycomparable]/2: `T` models `equality_comparable` only if
(the requirements of /1 hold and) `bool(a == b)` is `true` when `a` is equal
to `b` ([concepts.equality]), and `false` otherwise. -/
structure EqualityComparableModels {V : Type} [Setoid V] (eq ne : V → V → Option Bool) : Prop where
  weakly : WeaklyEqualityComparableWithModels (EqOps.ofSame eq ne)
  eq_iff : ∀ a b r, eq a b = some r → (r = true ↔ a ≈ b)

/-- [concept.equalitycomparable]/3 (note): `==` is symmetric and transitive
(on its domain). -/
theorem EqualityComparableModels.symm_trans {V : Type} [Setoid V] {eq ne : V → V → Option Bool}
    (h : EqualityComparableModels eq ne) :
    (∀ a b, eq a b = some true → eq b a = some true) ∧
    (∀ a b c r, eq a b = some true → eq b c = some true → eq a c = some r → r = true) := by
  refine ⟨fun a b hab => ?_, fun a b c r hab hbc hac => ?_⟩
  · have hs : eq b a = eq a b := h.weakly.eq_symm a b
    exact hs.trans hab
  · exact (h.eq_iff a c r hac).2
      (Setoid.trans ((h.eq_iff a b true hab).1 rfl) ((h.eq_iff b c true hbc).1 rfl))

/-- [concept.equalitycomparable]/2: `int`-like values with the built-in `==`
and `!=` model `equality_comparable`. -/
theorem intEqualityComparable :
    @EqualityComparableModels Int (eqSetoid Int)
      (fun a b => some (a == b)) (fun a b => some (a != b)) := by
  refine @EqualityComparableModels.mk Int (eqSetoid Int) _ _
    ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun t u => ?_, fun _ _ => rfl, fun t u => ?_⟩ ?_
  · show some (u == t) = some (t == u)
    rw [Bool.beq_comm]
  · show some (u != t) = some (t != u)
    simp only [bne, Bool.beq_comm]
  · intro a b r h
    cases h
    show (a == b) = true ↔ a = b
    exact beq_iff_eq

/-- [concept.equalitycomparable]/2: an `==` that compares only part of the
value (here: parity) does not model `equality_comparable` when "equal" is
identity. -/
example : ¬ @EqualityComparableModels Nat (eqSetoid Nat)
    (fun a b => some (a % 2 == b % 2)) (fun a b => some (a % 2 != b % 2)) := by
  intro h
  have h02 : (0 : Nat) = 2 := (@EqualityComparableModels.eq_iff Nat (eqSetoid Nat) _ _ h 0 2 true rfl).1 rfl
  exact absurd h02 (by decide)

/-- [concept.equalitycomparable]: `equality_comparable_with<T, U> =
equality_comparable<T> && equality_comparable<U> &&
comparison-common-type-with<T, U> &&
equality_comparable<common_reference_t<const remove_reference_t<T>&,
const remove_reference_t<U>&>> && weakly-equality-comparable-with<T, U>`. -/
def equalityComparableWith (L : Lang) (T U : QualType) : Bool :=
  equalityComparable L T && equalityComparable L U &&
  comparisonCommonTypeWith L T U &&
  (match constLRefOfRemoveRef T, constLRefOfRemoveRef U with
   | some t, some u =>
     match L.commonReference t u with
     | some c => equalityComparable L c
     | none => false
   | _, _ => false) &&
  weaklyEqualityComparableWith L T U

/-- [concept.equalitycomparable]/4: with `cT`, `cU` the meanings of
`CONVERT_TO_LVALUE<C>(t2)`, `CONVERT_TO_LVALUE<C>(u2)` (where `t2`, `u2`
denote distinct objects equal to `t`, `u`, hence are represented by the same
abstract values) and `eqC` the `==` of `C`: `T` and `U` model
`equality_comparable_with<T, U>` only if
`bool(t == u) == bool(CONVERT_TO_LVALUE<C>(t2) == CONVERT_TO_LVALUE<C>(u2))`. -/
def EqualityComparableWithModels {VT VU VC : Type} (O : EqOps VT VU)
    (cT : VT → VC) (cU : VU → VC) (eqC : VC → VC → Option Bool) : Prop :=
  ∀ t u r, O.eqTU t u = some r → eqC (cT t) (cU u) = some r

/-- [concept.equalitycomparable]/4: e.g. `int` and `long` compared through
their common type (mathematical integers, identity conversions). -/
example : EqualityComparableWithModels
    (⟨fun a b => some (a == b), fun a b => some (a != b),
      fun a b => some (a == b), fun a b => some (a != b)⟩ : EqOps Int Int)
    id id (fun a b => some (a == b)) := fun _ _ _ h => h

/-! ## [concept.totallyordered] -/

/-- [cmp.concept]: exposition-only `partially-ordered-with<T, U>` (defined in
[cmp.concept], used by `totally_ordered`): `t < u`, `t > u`, `t <= u`,
`t >= u`, `u < t`, `u > t`, `u <= t`, `u >= t` are valid with
`boolean-testable` results. -/
def partiallyOrderedWith (L : Lang) (T U : QualType) : Bool :=
  binopBothWays L [.lt, .gt, .le, .ge] T U

/-- [concept.totallyordered]: `totally_ordered<T> = equality_comparable<T> &&
partially-ordered-with<T, T>`. -/
def totallyOrdered (L : Lang) (T : QualType) : Bool :=
  equalityComparable L T && partiallyOrderedWith L T T

/-- [concept.totallyordered]: the values of `bool(a < b)`, `bool(a > b)`,
`bool(a <= b)`, `bool(a >= b)` for a left operand in `A` and right operand
in `B` (values in the domain of the operators). -/
structure OrderOps (A B : Type) where
  lt : A → B → Bool
  gt : A → B → Bool
  le : A → B → Bool
  ge : A → B → Bool

/-- [concept.totallyordered]/1: `T` models `totally_ordered` only if, for
lvalues `a`, `b`, `c` of type `const remove_reference_t<T>`: exactly one of
`bool(a < b)`, `bool(a > b)`, `bool(a == b)` is `true`; if `bool(a < b)` and
`bool(b < c)` then `bool(a < c)`; `bool(a <= b) == !bool(b < a)`;
`bool(a >= b) == !bool(a < b)`. -/
structure TotallyOrderedModels {V : Type} (eq : V → V → Bool) (O : OrderOps V V) : Prop where
  exactlyOne : ∀ a b,
    (O.lt a b = true ∧ O.gt a b = false ∧ eq a b = false) ∨
    (O.lt a b = false ∧ O.gt a b = true ∧ eq a b = false) ∨
    (O.lt a b = false ∧ O.gt a b = false ∧ eq a b = true)
  lt_trans : ∀ a b c, O.lt a b = true → O.lt b c = true → O.lt a c = true
  le_iff : ∀ a b, O.le a b = !O.lt b a
  ge_iff : ∀ a b, O.ge a b = !O.lt a b

/-- [concept.totallyordered]/1 with [concept.equalitycomparable]/2: `<` is
irreflexive and asymmetric, `>` contains the converse of `<`, and `<=` is
total. -/
theorem TotallyOrderedModels.consequences {V : Type} {eq : V → V → Bool} {O : OrderOps V V}
    (h : TotallyOrderedModels eq O) (hrefl : ∀ a, eq a a = true) :
    (∀ a, O.lt a a = false) ∧
    (∀ a b, O.lt a b = true → O.lt b a = false) ∧
    (∀ a b, eq a b = eq b a → O.lt b a = true → O.gt a b = true) ∧
    (∀ a b, O.le a b = true ∨ O.le b a = true) := by
  have irr : ∀ a, O.lt a a = false := by
    intro a
    rcases h.exactlyOne a a with ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · rw [hrefl] at h3; cases h3
    · exact h1
    · exact h1
  have asym : ∀ a b, O.lt a b = true → O.lt b a = false := by
    intro a b hab
    cases hba : O.lt b a
    · rfl
    · have := h.lt_trans a b a hab hba
      rw [irr] at this; cases this
  refine ⟨irr, asym, ?_, ?_⟩
  · intro a b hsym hba
    have hab := asym b a hba
    rcases h.exactlyOne a b with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · rw [hab] at h1; cases h1
    · exact h2
    · rcases h.exactlyOne b a with ⟨_, _, e⟩ | ⟨l, _, _⟩ | ⟨l, _, _⟩
      · rw [hsym, e] at h3; cases h3
      · rw [hba] at l; cases l
      · rw [hba] at l; cases l
  · intro a b
    rw [h.le_iff, h.le_iff]
    cases hab : O.lt a b
    · exact Or.inr rfl
    · exact Or.inl (by rw [asym a b hab]; rfl)

/-- [concept.totallyordered]/1: the built-in relational operators on (mathematical) integers. -/
def intOrderOps : OrderOps Int Int :=
  ⟨fun a b => decide (a < b), fun a b => decide (a > b),
   fun a b => decide (a ≤ b), fun a b => decide (a ≥ b)⟩

/-- [concept.totallyordered]/1: integers with the built-in operators model
`totally_ordered`. -/
theorem intTotallyOrdered : TotallyOrderedModels (fun a b : Int => a == b) intOrderOps := by
  refine ⟨fun a b => ?_, fun a b c => ?_, fun a b => ?_, fun a b => ?_⟩
  · simp only [intOrderOps, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq,
      beq_eq_false_iff_ne]
    omega
  · simp only [intOrderOps, decide_eq_true_eq]; omega
  · simp only [intOrderOps]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · simp only [intOrderOps]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- [concept.totallyordered]/1: a partial order with incomparable elements
(here divisibility-like: pairs ordered componentwise) violates "exactly
one". -/
example : ¬ TotallyOrderedModels (fun a b : Nat × Nat => a == b)
    ⟨fun a b => a.1 ≤ b.1 && a.2 ≤ b.2 && a != b, fun a b => b.1 ≤ a.1 && b.2 ≤ a.2 && a != b,
     fun a b => a.1 ≤ b.1 && a.2 ≤ b.2, fun a b => b.1 ≤ a.1 && b.2 ≤ a.2⟩ := by
  intro h
  have := h.exactlyOne (0, 1) (1, 0)
  revert this
  decide

/-- [concept.totallyordered]: `totally_ordered_with<T, U> = totally_ordered<T> &&
totally_ordered<U> && equality_comparable_with<T, U> &&
totally_ordered<common_reference_t<const remove_reference_t<T>&,
const remove_reference_t<U>&>> && partially-ordered-with<T, U>`. -/
def totallyOrderedWith (L : Lang) (T U : QualType) : Bool :=
  totallyOrdered L T && totallyOrdered L U &&
  equalityComparableWith L T U &&
  (match constLRefOfRemoveRef T, constLRefOfRemoveRef U with
   | some t, some u =>
     match L.commonReference t u with
     | some c => totallyOrdered L c
     | none => false
   | _, _ => false) &&
  partiallyOrderedWith L T U

/-- [concept.totallyordered]/2: with `cT`, `cU` the meanings of
`CONVERT_TO_LVALUE<C>(t2)`, `CONVERT_TO_LVALUE<C>(u2)` and `OC` the operators
of `C`: `T` and `U` model `totally_ordered_with<T, U>` only if each of
`t < u`, `t > u`, `t <= u`, `t >= u`, `u < t`, `u > t`, `u <= t`, `u >= t`
has the same `bool` value as the corresponding comparison of the converted
operands. -/
structure TotallyOrderedWithModels {VT VU VC : Type} (OTU : OrderOps VT VU) (OUT : OrderOps VU VT)
    (cT : VT → VC) (cU : VU → VC) (OC : OrderOps VC VC) : Prop where
  lt_tu : ∀ t u, OTU.lt t u = OC.lt (cT t) (cU u)
  gt_tu : ∀ t u, OTU.gt t u = OC.gt (cT t) (cU u)
  le_tu : ∀ t u, OTU.le t u = OC.le (cT t) (cU u)
  ge_tu : ∀ t u, OTU.ge t u = OC.ge (cT t) (cU u)
  lt_ut : ∀ t u, OUT.lt u t = OC.lt (cU u) (cT t)
  gt_ut : ∀ t u, OUT.gt u t = OC.gt (cU u) (cT t)
  le_ut : ∀ t u, OUT.le u t = OC.le (cU u) (cT t)
  ge_ut : ∀ t u, OUT.ge u t = OC.ge (cU u) (cT t)

/-- [concept.totallyordered]/2: mixed comparisons of naturals (`unsigned`-like)
with integers through the common type of mathematical integers. -/
example : TotallyOrderedWithModels
    (⟨fun n i => decide ((n : Int) < i), fun n i => decide ((n : Int) > i),
      fun n i => decide ((n : Int) ≤ i), fun n i => decide ((n : Int) ≥ i)⟩ : OrderOps Nat Int)
    (⟨fun i n => decide (i < (n : Int)), fun i n => decide (i > (n : Int)),
      fun i n => decide (i ≤ (n : Int)), fun i n => decide (i ≥ (n : Int))⟩ : OrderOps Int Nat)
    (fun n => (n : Int)) id intOrderOps := by
  constructor <;> intros <;> rfl

/-- [concept.totallyordered]: `totally_ordered` subsumes `equality_comparable`,
and `totally_ordered_with` subsumes `equality_comparable_with`. -/
theorem totallyOrdered_subsumes {L : Lang} {T U : QualType} :
    (totallyOrdered L T = true → equalityComparable L T = true) ∧
    (totallyOrderedWith L T U = true → equalityComparableWith L T U = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold totallyOrdered at h
    rw [Bool.and_eq_true] at h; exact h.1
  · unfold totallyOrderedWith at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.2

#guard equalityComparable toyLang Toy.int
#guard totallyOrdered toyLang Toy.double
#guard equalityComparableWith toyLang Toy.int (Toy.lref (Toy.const Toy.int))
#guard totallyOrderedWith toyLang Toy.int Toy.int
#guard !equalityComparable toyLang Toy.S
#guard !totallyOrderedWith toyLang Toy.int Toy.S

end CppStd.Concepts.Part01
