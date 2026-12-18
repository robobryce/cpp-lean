import CppStd.Iterators.Part01.Tags

/-!
# [iterator.synopsis] — meaning of the entities the synopsis defines

Several entities are defined completely by the synopsis rather than deferred
to *see below*: `with-reference`, `can-reference`, `dereferenceable`,
`iter_reference_t`, `iter_rvalue_reference_t`, `iter_common_reference_t`,
`indirect_result_t`, `projected_value_t`, the primary `disable_sized_sentinel_for`
and its two partial specializations, the `common_type` partial specializations
for `basic_const_iterator`, `make_const_iterator` and `make_const_sentinel`.
This module gives their meaning on the type model of `CppStd.Core`; what they
use from other subclauses is a parameter.
-/

namespace CppStd.Iterators.Part01

/-! ## `with-reference`, `can-reference` -/

/-- [defns.referenceable] A referenceable type: an object type, a function
type that does not have cv-qualifiers or a *ref-qualifier*, or a reference
type. -/
def referenceable : QualType → Bool
  | .mk _ (.function _ _ _ cv ref _) => cv == CV.none && ref.isNone
  | .mk _ (.reference ..) => true
  | .mk _ ty => ty.isObjectType

/-- [iterator.synopsis] `with-reference<T>`, i.e. `T&`: defined exactly for
referenceable `T`.  By reference collapsing ([dcl.ref]/6) `T&` for a
reference type `T` is the lvalue reference to the type `T` refers to;
otherwise it is "lvalue reference to `T`". -/
def withReference : QualType → Option QualType
  | .mk _ (.reference _ r) => some (.mk {} (.reference .lvalue r))
  | t => if referenceable t then some (.mk {} (.reference .lvalue t)) else none

/-- [iterator.synopsis] `can-reference<T>`: `requires { typename
with-reference<T>; }`, i.e. `T&` is a valid type. -/
def canReference (t : QualType) : Bool := (withReference t).isSome

/-- [iterator.synopsis] `can-reference<T>` holds exactly for the
referenceable types ([defns.referenceable]). -/
theorem canReference_eq_referenceable (t : QualType) : canReference t = referenceable t := by
  unfold canReference withReference
  split
  · simp [referenceable]
  · split <;> simp_all

/-- [iterator.synopsis] `with-reference<T>` is always an lvalue reference
type. -/
theorem withReference_isLvalueRef {t r : QualType} (h : withReference t = some r) :
    ∃ q, r = .mk {} (.reference .lvalue q) := by
  unfold withReference at h
  split at h
  · exact ⟨_, (Option.some.inj h).symm⟩
  · split at h
    · exact ⟨_, (Option.some.inj h).symm⟩
    · cases h

/-- [iterator.synopsis] with [dcl.ref]/6: `with-reference` is idempotent,
`with-reference<with-reference<T>>` is `with-reference<T>`. -/
theorem withReference_idem {t r : QualType} (h : withReference t = some r) :
    withReference r = some r := by
  obtain ⟨q, rfl⟩ := withReference_isLvalueRef h
  rfl

/-- [iterator.synopsis] every `with-reference<T>` itself satisfies
`can-reference`. -/
theorem canReference_withReference {t r : QualType} (h : withReference t = some r) :
    canReference r = true := by
  simp [canReference, withReference_idem h]

/-- *cv* `void` does not satisfy `can-reference` ([dcl.ref]/5: there are no
references to `void`). -/
theorem not_canReference_void (cv : CV) : canReference (.mk cv (.fundamental .void)) = false :=
  rfl

/-! ## Type fixtures for examples -/

/-- `int`. -/
def intT : QualType := .mk {} (.fundamental .int)
/-- `const int`. -/
def constIntT : QualType := .mk CV.c (.fundamental .int)
/-- `void`. -/
def voidT : QualType := .mk {} (.fundamental .void)
/-- Pointer to `q`. -/
def ptrTo (q : QualType) : QualType := .mk {} (.pointer q)
/-- Lvalue reference to `q`. -/
def lrefTo (q : QualType) : QualType := .mk {} (.reference .lvalue q)
/-- Rvalue reference to `q`. -/
def rrefTo (q : QualType) : QualType := .mk {} (.reference .rvalue q)
/-- A function type `int()` with the given *cv-qualifier-seq* and
*ref-qualifier*. -/
def fnT (cv : CV) (ref : RefQualifier) : QualType :=
  .mk {} (.function intT [] false cv ref false)

example : withReference intT = some (lrefTo intT) := rfl
example : withReference constIntT = some (lrefTo constIntT) := rfl
example : withReference (lrefTo intT) = some (lrefTo intT) := rfl
example : withReference (rrefTo intT) = some (lrefTo intT) := rfl
example : withReference voidT = none := rfl
example : canReference (ptrTo voidT) = true := rfl
example : canReference (fnT {} none) = true := rfl
example : canReference (fnT CV.c none) = false := rfl
example : canReference (fnT {} (some .lvalue)) = false := rfl

/-! ## `dereferenceable`, `iter_reference_t`, `iter_rvalue_reference_t` -/

/-- The facts about expressions on which `dereferenceable`,
`iter_reference_t` and `iter_rvalue_reference_t` depend and which other
subclauses own. -/
structure DerefEnv where
  /-- `decltype(*t)` for an lvalue `t` of type `T` (i.e. for
  `declval<T&>()`), or `none` if `*t` is ill-formed ([expr.unary.op],
  [over.match.oper]). -/
  derefType : QualType → Option QualType
  /-- [expr.unary.op]/1: for a pointer to an object or function type `P`,
  `*t` is an lvalue of type `P`, so `decltype(*t)` is `P&`. -/
  deref_pointer : ∀ cv p, (p.ty.isObjectType || p.ty.isFunction) = true →
    derefType (.mk cv (.pointer p)) = some (.mk {} (.reference .lvalue p))
  /-- [expr.type]/1: an lvalue `t` declared with reference type `R&`/`R&&`
  is an lvalue of type `R`. -/
  deref_reference : ∀ cv k r, r.ty.isReference = false →
    derefType (.mk cv (.reference k r)) = derefType r
  /-- [expr.unary.op]/1, [over.built]: unary `*` is ill-formed for operands
  of fundamental type. -/
  deref_fundamental : ∀ cv f, derefType (.mk cv (.fundamental f)) = none
  /-- `decltype(ranges::iter_move(t))` for an lvalue `t` of type `T`, or
  `none` if the expression is ill-formed ([iterator.cust.move]). -/
  iterMoveType : QualType → Option QualType

/-- [iterator.synopsis] `dereferenceable<T>`: `requires(T& t) { { *t } ->
can-reference; }`.  The parameter declaration `T& t` requires `T&` to be
valid ([expr.prim.req.general]/5), `*t` must be well-formed, and its type
`decltype((*t))` must satisfy `can-reference`.  (`decltype((*t))` and
`decltype(*t)` satisfy `can-reference` alike: they differ at most by a
reference, and `can-reference` holds for every reference type and is
insensitive to adding one to a referenceable type.) -/
def dereferenceable (E : DerefEnv) (t : QualType) : Bool :=
  canReference t && match E.derefType t with
    | some r => canReference r
    | none => false

/-- [iterator.synopsis] `iter_reference_t<T>` for `dereferenceable T`:
`decltype(*declval<T&>())`.  `none` when the constraint is not satisfied. -/
def iterReferenceT (E : DerefEnv) (t : QualType) : Option QualType :=
  if dereferenceable E t then E.derefType t else none

/-- [iterator.synopsis] `iter_rvalue_reference_t<T>`:
`decltype(ranges::iter_move(declval<T&>()))` for `dereferenceable T` such
that `requires(T& t) { { ranges::iter_move(t) } -> can-reference; }`. -/
def iterRvalueReferenceT (E : DerefEnv) (t : QualType) : Option QualType :=
  if dereferenceable E t then
    match E.iterMoveType t with
    | some r => if canReference r then some r else none
    | none => none
  else none

/-- [iterator.synopsis] `iter_reference_t<T>` is defined exactly when
`dereferenceable<T>` holds. -/
theorem iterReferenceT_isSome (E : DerefEnv) (t : QualType) :
    (iterReferenceT E t).isSome = dereferenceable E t := by
  unfold iterReferenceT
  split
  · rename_i h
    rw [h]
    unfold dereferenceable at h
    cases hd : E.derefType t <;> simp_all
  · simp_all

/-- [iterator.synopsis] `iter_reference_t<T>` always satisfies
`can-reference` (the *return-type-requirement* of `dereferenceable`). -/
theorem iterReferenceT_canReference {E : DerefEnv} {t r : QualType}
    (h : iterReferenceT E t = some r) : canReference r = true := by
  unfold iterReferenceT at h
  split at h
  · rename_i hd
    unfold dereferenceable at hd
    simp [h] at hd
    exact hd.2
  · cases h

/-- [iterator.synopsis] `iter_rvalue_reference_t<T>` is defined only for
`dereferenceable` `T`, and always satisfies `can-reference`. -/
theorem iterRvalueReferenceT_spec {E : DerefEnv} {t r : QualType}
    (h : iterRvalueReferenceT E t = some r) :
    dereferenceable E t = true ∧ E.iterMoveType t = some r ∧ canReference r = true := by
  unfold iterRvalueReferenceT at h
  split at h
  · rename_i hd
    split at h
    · rename_i r' hm
      split at h
      · cases h; exact ⟨hd, hm, by assumption⟩
      · cases h
    · cases h
  · cases h

/-- [iterator.synopsis] No fundamental type is `dereferenceable`. -/
theorem not_dereferenceable_fundamental (E : DerefEnv) (cv : CV) (f : Fundamental) :
    dereferenceable E (.mk cv (.fundamental f)) = false := by
  simp [dereferenceable, E.deref_fundamental]

/-- [iterator.synopsis] Every pointer to an object or function type `P` is
`dereferenceable`, and `iter_reference_t<P*>` is `P&`. -/
theorem iterReferenceT_pointer (E : DerefEnv) (cv : CV) (p : QualType)
    (hp : (p.ty.isObjectType || p.ty.isFunction) = true) :
    iterReferenceT E (.mk cv (.pointer p)) = some (.mk {} (.reference .lvalue p)) := by
  have hd := E.deref_pointer cv p hp
  have : dereferenceable E (.mk cv (.pointer p)) = true := by
    simp [dereferenceable, hd, canReference, withReference, referenceable,
      CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid]
  simp [iterReferenceT, this, hd]

/-- [expr.unary.op]/1 Built-in unary `*` on an lvalue of the given declared
type: defined for pointers to object and function types (after looking
through a reference), ill-formed otherwise. -/
def builtinDeref (t : QualType) : Option QualType :=
  let t' : QualType := match t with
    | .mk _ (.reference _ r) => r
    | t => t
  match t' with
  | .mk _ (.pointer p) =>
    if p.ty.isObjectType || p.ty.isFunction then some (.mk {} (.reference .lvalue p)) else none
  | _ => none

/-- [iterator.cust.move]/1 (for types without an `iter_move` found by
argument-dependent lookup): `ranges::iter_move(E)` is `std::move(*E)` if `*E`
is an lvalue — so its `decltype` turns `X&` into `X&&` — and `*E` otherwise. -/
def defaultIterMove (deref : Option QualType) : Option QualType :=
  deref.map fun
    | .mk _ (.reference .lvalue r) => .mk {} (.reference .rvalue r)
    | t => t

/-- The environment of a program in which only the built-in unary `*` exists
(no class types with `operator*`, no user `iter_move`). -/
def DerefEnv.builtin : DerefEnv where
  derefType := builtinDeref
  deref_pointer := by intro cv p hp; simp [builtinDeref, hp]
  deref_reference := by
    intro cv k r hr
    obtain ⟨c, ty⟩ := r
    cases ty <;> simp_all [builtinDeref, QualType.ty, CppType.isReference]
  deref_fundamental := by intro cv f; simp [builtinDeref]
  iterMoveType := fun t => defaultIterMove (builtinDeref t)

example : dereferenceable .builtin (ptrTo intT) = true := rfl
example : dereferenceable .builtin intT = false := rfl
example : dereferenceable .builtin (ptrTo voidT) = false := rfl
example : dereferenceable .builtin voidT = false := rfl
example : iterReferenceT .builtin (ptrTo intT) = some (lrefTo intT) := rfl
example : iterReferenceT .builtin (ptrTo constIntT) = some (lrefTo constIntT) := rfl
example : iterReferenceT .builtin (lrefTo (ptrTo intT)) = some (lrefTo intT) := rfl
example : iterReferenceT .builtin (ptrTo (ptrTo intT)) = some (lrefTo (ptrTo intT)) := rfl
example : iterReferenceT .builtin intT = none := rfl
example : iterRvalueReferenceT .builtin (ptrTo intT) = some (rrefTo intT) := rfl
example : iterRvalueReferenceT .builtin (ptrTo constIntT) = some (rrefTo constIntT) := rfl
example : iterRvalueReferenceT .builtin intT = none := rfl

/-! ## `iter_common_reference_t`, `indirect_result_t`, `projected_value_t` -/

/-- [meta.trans.ref] `remove_reference_t`. -/
def removeReference : QualType → QualType
  | .mk _ (.reference _ r) => r
  | t => t

/-- [meta.trans.other] `remove_cvref_t<T>`: `remove_cv_t<remove_reference_t<T>>`. -/
def removeCvref (t : QualType) : QualType := (removeReference t).removeCV

/-- [meta.trans.other] `remove_cvref_t` yields a cv-unqualified type. -/
theorem removeCvref_cv (t : QualType) : (removeCvref t).cv = {} := rfl

/-- [meta.trans.other] `remove_cvref_t` yields a non-reference type (for
well-formed types, in which a reference never refers to a reference). -/
theorem removeCvref_not_reference (t : QualType)
    (h : (removeReference t).ty.isReference = false) :
    (removeCvref t).ty.isReference = false := h

/-- [meta.trans.other] `remove_cvref_t` is idempotent. -/
theorem removeCvref_idem (t : QualType) (h : (removeReference t).ty.isReference = false) :
    removeCvref (removeCvref t) = removeCvref t := by
  unfold removeCvref
  generalize removeReference t = q at h
  obtain ⟨c, ty⟩ := q
  cases ty <;> simp_all [removeReference, QualType.removeCV, QualType.ty, CppType.isReference]

example : removeCvref (lrefTo constIntT) = intT := rfl
example : removeCvref (rrefTo intT) = intT := rfl
example : removeCvref constIntT = intT := rfl

/-- The traits and concepts of other subclauses that the alias templates
defined in the synopsis are written in terms of. -/
structure TraitEnv extends DerefEnv where
  /-- `indirectly_readable<T>` ([iterator.concept.readable]). -/
  indirectlyReadable : QualType → Bool
  /-- `indirect-value-t<T>` ([indirectcallable.traits]). -/
  indirectValueT : QualType → Option QualType
  /-- `iter_value_t<T>` ([readable.traits]). -/
  iterValueT : QualType → Option QualType
  /-- `common_reference_t<T, U>`; `none` when `common_reference<T, U>` has no
  member `type` ([meta.trans.other]). -/
  commonReference : QualType → QualType → Option QualType
  /-- `invoke_result_t<F, Args...>`; `none` when `invoke_result` has no member
  `type`, i.e. when `INVOKE(declval<F>(), declval<Args>()...)` is ill-formed
  ([meta.trans.other], [func.require]).  By [concept.invocable],
  `invocable<F, Args...>` holds exactly when it is `some`. -/
  invokeResult : QualType → List QualType → Option QualType
  /-- `indirectly_regular_unary_invocable<F, I>`
  ([indirectcallable.indirectinvocable]). -/
  indirectlyRegularUnaryInvocable : QualType → QualType → Bool
  /-- [iterator.concept.readable]: `indirectly_readable<T>` requires
  `iter_reference_t<T>` to be valid, hence `T` to be `dereferenceable`
  (stated here for cv-unqualified non-reference `T`). -/
  readable_dereferenceable : ∀ t, removeCvref t = t → indirectlyReadable t = true →
    dereferenceable toDerefEnv t = true

/-- [concept.invocable] `invocable<F, Args...>`. -/
def TraitEnv.invocable (E : TraitEnv) (f : QualType) (args : List QualType) : Bool :=
  (E.invokeResult f args).isSome

/-- [iterator.synopsis] `iter_common_reference_t<T>` for `indirectly_readable
T`: `common_reference_t<iter_reference_t<T>, indirect-value-t<T>>`. -/
def iterCommonReferenceT (E : TraitEnv) (t : QualType) : Option QualType :=
  if E.indirectlyReadable t then do
    let r ← iterReferenceT E.toDerefEnv t
    let v ← E.indirectValueT t
    E.commonReference r v
  else none

/-- The pack expansion `iter_reference_t<Is>...`: defined when every element
is. -/
def iterReferenceTs (E : TraitEnv) (is : List QualType) : Option (List QualType) :=
  is.mapM (iterReferenceT E.toDerefEnv)

/-- [iterator.synopsis] The *requires-clause* of `indirect_result_t<F, Is...>`:
`(indirectly_readable<Is> && ...) && invocable<F, iter_reference_t<Is>...>`.
The second conjunct is only evaluated (and its types formed) when the first
holds ([temp.constr.op]/2). -/
def indirectResultConstraint (E : TraitEnv) (f : QualType) (is : List QualType) : Bool :=
  is.all E.indirectlyReadable &&
    match iterReferenceTs E is with
    | some rs => E.invocable f rs
    | none => false

/-- [iterator.synopsis] `indirect_result_t<F, Is...>`:
`invoke_result_t<F, iter_reference_t<Is>...>` when the constraint is
satisfied. -/
def indirectResultT (E : TraitEnv) (f : QualType) (is : List QualType) : Option QualType :=
  if indirectResultConstraint E f is then
    (iterReferenceTs E is).bind (E.invokeResult f)
  else none

/-- [iterator.synopsis] `indirect_result_t<F, Is...>` denotes a type exactly
when its constraint is satisfied: the constraint `invocable` guarantees that
`invoke_result_t` exists. -/
theorem indirectResultT_isSome (E : TraitEnv) (f : QualType) (is : List QualType) :
    (indirectResultT E f is).isSome = indirectResultConstraint E f is := by
  unfold indirectResultT
  split
  · rename_i h
    rw [h]
    unfold indirectResultConstraint at h
    cases hr : iterReferenceTs E is with
    | none => simp [hr] at h
    | some rs =>
      simp [hr, TraitEnv.invocable] at h
      simp [h.2]
  · simp_all

/-- [iterator.synopsis] With an empty pack `Is`, `indirect_result_t<F>` is
`invoke_result_t<F>`. -/
theorem indirectResultT_nil (E : TraitEnv) (f : QualType) :
    indirectResultT E f [] = E.invokeResult f [] := by
  cases h : E.invokeResult f [] <;>
    simp [indirectResultT, indirectResultConstraint, iterReferenceTs, TraitEnv.invocable, h]

/-- [iterator.synopsis] `projected_value_t<I, Proj>` for `indirectly_readable
I` and `indirectly_regular_unary_invocable<I> Proj`:
`remove_cvref_t<invoke_result_t<Proj&, iter_value_t<I>&>>`. -/
def projectedValueT (E : TraitEnv) (i proj : QualType) : Option QualType :=
  if E.indirectlyReadable i && E.indirectlyRegularUnaryInvocable proj i then
    match E.iterValueT i with
    | none => none
    | some v =>
      match withReference proj, withReference v with
      | some projRef, some vRef => (E.invokeResult projRef [vRef]).map removeCvref
      | _, _ => none
  else none

/-- [iterator.synopsis] `projected_value_t` is always cv-unqualified. -/
theorem projectedValueT_cv {E : TraitEnv} {i proj r : QualType}
    (h : projectedValueT E i proj = some r) : r.cv = {} := by
  unfold projectedValueT at h
  split at h
  · split at h
    · cases h
    · split at h
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨a, _, rfl⟩ := h
        rfl
      · cases h
  · cases h

/-! ## `disable_sized_sentinel_for` -/

/-- The specializations of library class templates that the synopsis forms
partial specializations for, over arbitrary argument types. -/
inductive LibType where
  /-- Any other type. -/
  | other (t : QualType)
  /-- `reverse_iterator<I>` ([reverse.iterators]). -/
  | reverseIterator (i : LibType)
  /-- `move_iterator<I>` ([move.iterators]). -/
  | moveIterator (i : LibType)
  /-- `basic_const_iterator<I>` ([const.iterators.iterator]). -/
  | basicConstIterator (i : LibType)

/-- [iterator.synopsis] `disable_sized_sentinel_for<S, I>` as declared by the
synopsis: the primary variable template is `false`; the partial
specializations for `reverse_iterator<Iterator1>, reverse_iterator<Iterator2>`
and `move_iterator<Iterator1>, move_iterator<Iterator2>` are `true` and are
constrained by `!sized_sentinel_for<Iterator1, Iterator2>`.  `sized` is
`sized_sentinel_for` ([iterator.concept.sizedsentinel]).  (Program-defined
specializations permitted by [iterator.concept.sizedsentinel] are not part of
the synopsis.) -/
def disableSizedSentinelFor (sized : LibType → LibType → Bool) : LibType → LibType → Bool
  | .reverseIterator i1, .reverseIterator i2 => !sized i1 i2
  | .moveIterator i1, .moveIterator i2 => !sized i1 i2
  | _, _ => false

/-- [iterator.synopsis] For two `reverse_iterator` specializations,
`disable_sized_sentinel_for` is the negation of `sized_sentinel_for` on the
underlying iterators. -/
theorem disableSizedSentinelFor_reverse (sized : LibType → LibType → Bool) (i1 i2 : LibType) :
    disableSizedSentinelFor sized (.reverseIterator i1) (.reverseIterator i2) = !sized i1 i2 :=
  rfl

/-- [iterator.synopsis] Likewise for two `move_iterator` specializations. -/
theorem disableSizedSentinelFor_move (sized : LibType → LibType → Bool) (i1 i2 : LibType) :
    disableSizedSentinelFor sized (.moveIterator i1) (.moveIterator i2) = !sized i1 i2 := rfl

/-- [iterator.synopsis] The primary template: for types that are not
specializations of library templates, and for mixed pairs of adaptors, the
value is `false`. -/
theorem disableSizedSentinelFor_primary (sized : LibType → LibType → Bool) (s : QualType)
    (i : LibType) :
    disableSizedSentinelFor sized (.other s) i = false ∧
    disableSizedSentinelFor sized i (.other s) = false ∧
    disableSizedSentinelFor sized (.reverseIterator i) (.moveIterator i) = false ∧
    disableSizedSentinelFor sized (.moveIterator i) (.reverseIterator i) = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  cases i <;> rfl

/-- [iterator.synopsis] If the underlying iterators model
`sized_sentinel_for`, the adaptors do not opt out. -/
theorem disableSizedSentinelFor_of_sized (sized : LibType → LibType → Bool) (i1 i2 : LibType)
    (h : sized i1 i2 = true) :
    disableSizedSentinelFor sized (.reverseIterator i1) (.reverseIterator i2) = false ∧
    disableSizedSentinelFor sized (.moveIterator i1) (.moveIterator i2) = false := by
  simp [disableSizedSentinelFor, h]

/-! ## `common_type` for `basic_const_iterator` -/

/-- The traits and concepts used by the `common_type` partial specializations
of the synopsis. -/
structure CommonEnv where
  /-- `common_type_t<T, U>`, `none` if `common_type<T, U>` has no member
  `type` ([meta.trans.other]). -/
  commonType : LibType → LibType → Option LibType
  /-- `common_with<U, T>` ([concept.common]). -/
  commonWith : LibType → LibType → Bool
  /-- `input_iterator<T>` ([iterator.concept.input]). -/
  inputIterator : LibType → Bool

/-- [iterator.synopsis] The three partial specializations of `common_type`
declared in the synopsis, named by which template arguments are
`basic_const_iterator` specializations. -/
inductive BciSpec where
  /-- `common_type<basic_const_iterator<T>, U>`. -/
  | left
  /-- `common_type<U, basic_const_iterator<T>>`. -/
  | right
  /-- `common_type<basic_const_iterator<T>, basic_const_iterator<U>>`. -/
  | both
  deriving Repr, DecidableEq

/-- [temp.spec.partial.match]/2: match the template arguments `A, B` of
`common_type<A, B>` against a partial specialization, deducing `(T, U)`. -/
def BciSpec.deduce : BciSpec → LibType → LibType → Option (LibType × LibType)
  | .left, .basicConstIterator t, u => some (t, u)
  | .right, u, .basicConstIterator t => some (t, u)
  | .both, .basicConstIterator t, .basicConstIterator u => some (t, u)
  | _, _, _ => none

/-- [iterator.synopsis] The associated constraints shared by the three
partial specializations for deduced `T`, `U`: `common_with<U, T>` (from the
*type-constraint* `common_with<T> U`) and
`input_iterator<common_type_t<T, U>>`. -/
def bciConstraint (E : CommonEnv) (t u : LibType) : Bool :=
  E.commonWith u t && match E.commonType t u with
    | some c => E.inputIterator c
    | none => false

/-- [temp.spec.partial.match]/2: a partial specialization matches when its
arguments can be deduced and its associated constraints are satisfied. -/
def BciSpec.matches (E : CommonEnv) (s : BciSpec) (a b : LibType) : Bool :=
  match s.deduce a b with
  | some (t, u) => bciConstraint E t u
  | none => false

/-- [iterator.synopsis] The member `type` of a matching partial
specialization: `basic_const_iterator<common_type_t<T, U>>`. -/
def BciSpec.type (E : CommonEnv) (s : BciSpec) (a b : LibType) : Option LibType :=
  if s.matches E a b then
    (s.deduce a b).bind fun (t, u) => (E.commonType t u).map .basicConstIterator
  else none

/-- [iterator.synopsis] Whenever one of the partial specializations matches,
it has a member `type`, and that type is a `basic_const_iterator`
specialization of an `input_iterator` (so that the constraint of
`basic_const_iterator` is met). -/
theorem BciSpec.type_of_matches (E : CommonEnv) (s : BciSpec) (a b : LibType)
    (h : s.matches E a b = true) :
    ∃ c, s.type E a b = some (.basicConstIterator c) ∧ E.inputIterator c = true := by
  unfold BciSpec.type
  unfold BciSpec.matches at h
  cases hd : s.deduce a b with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨t, u⟩ := p
    simp only [hd, bciConstraint] at h
    cases hc : E.commonType t u with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Bool.and_eq_true] at h
      refine ⟨c, ?_, h.2⟩
      simp [BciSpec.matches, hd, bciConstraint, hc, h.1, h.2]

/-- Outcome of selecting among the partial specializations
([temp.spec.partial.match]/1). -/
inductive BciSelection where
  /-- No partial specialization of the synopsis matches: the specialization is
  generated from another declaration of `common_type`. -/
  | noMatch
  /-- Exactly one most specialized match. -/
  | unique (s : BciSpec)
  /-- Several match and none is more specialized than all others: the
  program is ill-formed. -/
  | ambiguous
  deriving Repr, DecidableEq

/-- [temp.spec.partial.match]/1 applied to the three partial specializations:
`both` is more specialized than `left` and than `right`
([temp.spec.partial.order]: its arguments match theirs but not conversely),
while `left` and `right` are unordered. -/
def selectBciSpec (E : CommonEnv) (a b : LibType) : BciSelection :=
  if BciSpec.both.matches E a b then .unique .both
  else match BciSpec.left.matches E a b, BciSpec.right.matches E a b with
    | true, true => .ambiguous
    | true, false => .unique .left
    | false, true => .unique .right
    | false, false => .noMatch

/-- [iterator.synopsis] Use of `common_type<A, B>` under the synopsis'
partial specializations: well-formedness and, when one is selected, the
member `type`. -/
def bciCommonType (E : CommonEnv) (a b : LibType) : Conformance × Option LibType :=
  match selectBciSpec E a b with
  | .unique s => (.wellFormed, s.type E a b)
  | .ambiguous => (.illFormed, none)
  | .noMatch => (.wellFormed, none)

/-- [iterator.synopsis] When neither argument is a `basic_const_iterator`,
none of the partial specializations applies. -/
theorem selectBciSpec_other (E : CommonEnv) (s t : QualType) :
    selectBciSpec E (.other s) (.other t) = .noMatch := rfl

/-- [iterator.synopsis] When only the first argument is a
`basic_const_iterator<T>`, only the `left` specialization can be selected, and
`common_type_t<basic_const_iterator<T>, U>` is
`basic_const_iterator<common_type_t<T, U>>`. -/
theorem selectBciSpec_left (E : CommonEnv) (t : LibType) (u : QualType) :
    selectBciSpec E (.basicConstIterator t) (.other u) =
      if bciConstraint E t (.other u) then .unique .left else .noMatch := by
  simp only [selectBciSpec, BciSpec.matches, BciSpec.deduce]
  cases bciConstraint E t (.other u) <;> simp

/-- [iterator.synopsis] Symmetrically for the second argument. -/
theorem selectBciSpec_right (E : CommonEnv) (t : LibType) (u : QualType) :
    selectBciSpec E (.other u) (.basicConstIterator t) =
      if bciConstraint E t (.other u) then .unique .right else .noMatch := by
  simp only [selectBciSpec, BciSpec.matches, BciSpec.deduce]
  cases bciConstraint E t (.other u) <;> simp

/-- [iterator.synopsis] The selected specialization always matches. -/
theorem selectBciSpec_matches {E : CommonEnv} {a b : LibType} {s : BciSpec}
    (h : selectBciSpec E a b = .unique s) : s.matches E a b = true := by
  unfold selectBciSpec at h
  split at h
  · cases h; assumption
  · split at h <;> first | cases h; assumption | cases h

/-- [iterator.synopsis] Whenever a specialization is selected,
`common_type<A, B>::type` is a `basic_const_iterator` over an
`input_iterator`. -/
theorem bciCommonType_unique {E : CommonEnv} {a b : LibType} {s : BciSpec}
    (h : selectBciSpec E a b = .unique s) :
    ∃ c, bciCommonType E a b = (.wellFormed, some (.basicConstIterator c)) ∧
      E.inputIterator c = true := by
  obtain ⟨c, hc, hi⟩ := BciSpec.type_of_matches E s a b (selectBciSpec_matches h)
  exact ⟨c, by simp [bciCommonType, h, hc], hi⟩

/-! ## `make_const_iterator`, `make_const_sentinel` -/

/-- [const.iterators.alias]/3–4 (minimal local definition, used for the
return types below): `const_iterator<I>` is `I` if `I` models
`constant-iterator`, otherwise `basic_const_iterator<I>`; `const_sentinel<S>`
is `const_iterator<S>` if `S` models `input_iterator`, otherwise `S`. -/
def constIterator (isConstantIterator : LibType → Bool) (i : LibType) : LibType :=
  if isConstantIterator i then i else .basicConstIterator i

/-- [iterator.synopsis] ([const.iterators.alias]) `const_sentinel<S>` is
`const_iterator<S>` if `S` models `input_iterator`, otherwise `S`. -/
def constSentinel (isConstantIterator isInputIterator : LibType → Bool) (s : LibType) : LibType :=
  if isInputIterator s then constIterator isConstantIterator s else s

/-- [iterator.synopsis] Specification of the two functions the synopsis
defines inline, `make_const_iterator(I it) { return it; }` and
`make_const_sentinel(S s) { return s; }`, over abstract values: `Arg` is the
parameter type, `Ret` the return type (`const_iterator<I>`, resp.
`const_sentinel<S>`), `convert` the implicit conversion used to
copy-initialize the result from the returned operand ([stmt.return]/2). -/
structure MakeConstSpec (Arg Ret : Type) where
  /-- Implicit conversion `Arg → Ret` ([conv]). -/
  convert : Arg → Ret
  /-- The function. -/
  call : Arg → Ret
  /-- *Returns*: its argument, converted to the return type. -/
  returns : ∀ x, call x = convert x

/-- [iterator.synopsis] The specification has exactly one implementation. -/
def MakeConstSpec.ofConvert {Arg Ret : Type} (convert : Arg → Ret) : MakeConstSpec Arg Ret :=
  { convert, call := convert, returns := fun _ => rfl }

/-- [iterator.synopsis] The specification determines the function. -/
theorem MakeConstSpec.call_unique {Arg Ret : Type} (s₁ s₂ : MakeConstSpec Arg Ret)
    (h : s₁.convert = s₂.convert) : s₁.call = s₂.call := by
  funext x; rw [s₁.returns, s₂.returns, h]

/-- [iterator.synopsis] When `I` models `constant-iterator`,
`const_iterator<I>` is `I`, the conversion is the identity, and
`make_const_iterator` returns its argument unchanged. -/
theorem MakeConstSpec.call_id {A : Type} (s : MakeConstSpec A A) (h : s.convert = id) (x : A) :
    s.call x = x := by
  rw [s.returns, h]; rfl

/-- [iterator.synopsis] The declared return type of `make_const_iterator<I>`
is `I` exactly when wrapping is unnecessary, and `basic_const_iterator<I>`
otherwise. -/
theorem constIterator_cases (isConstantIterator : LibType → Bool) (i : LibType) :
    (isConstantIterator i = true ∧ constIterator isConstantIterator i = i) ∨
    (isConstantIterator i = false ∧
      constIterator isConstantIterator i = .basicConstIterator i) := by
  unfold constIterator
  cases isConstantIterator i <;> simp

end CppStd.Iterators.Part01
