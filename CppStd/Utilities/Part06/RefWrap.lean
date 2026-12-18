import CppStd.Utilities.Part06.Functional

/-!
# [refwrap] Class template `reference_wrapper`

A `reference_wrapper<T>` is modelled by the reference it stores. References
are values of a type `Ref` (identities of objects or functions of type `T`);
the referenced values are obtained from a store `Ref → T` where needed.
-/

namespace CppStd.Utilities.Part06

/-! ## [refwrap.general] -/

/-- [refwrap.general]/1: `reference_wrapper<T>` is a wrapper around a
reference to an object or function of type `T`; its state is the stored
reference. -/
structure ReferenceWrapper (Ref : Type) where
  /-- the stored reference -/
  ref : Ref
  deriving DecidableEq, Repr

/-- The members and helper functions of [refwrap]. -/
inductive RefWrapMember where
  | convertingConstructor | copyConstructor | copyAssignment
  | conversionToRef | get | call
  | eqWrapWrap | eqWrapValue | eqWrapConstWrap
  | cmpWrapWrap | cmpWrapValue | cmpWrapConstWrap
  | ref | refOfWrapper | cref | crefOfWrapper
  deriving Repr, DecidableEq

/-- [refwrap.general] class synopsis: the members declared `noexcept`
unconditionally. The converting constructor ([refwrap.const]/4) and
`operator()` have conditional exception specifications; the comparison
operators have none. -/
def RefWrapMember.isNoexcept : RefWrapMember → Bool
  | .copyConstructor | .copyAssignment | .conversionToRef | .get
  | .ref | .refOfWrapper | .cref | .crefOfWrapper => true
  | _ => false

/-- [refwrap.general]/3, [refwrap.helpers]/1, [refwrap.invoke]/1: the
template parameter `T` may be an incomplete type; the only member that
*mandates* a complete `T` is `operator()`. For the comparison operators an
incomplete `T` can lead to an ill-formed program, no diagnostic required
([refwrap.general]/3, note). -/
def RefWrapMember.incompleteT : RefWrapMember → Conformance
  | .call => .illFormed
  | .eqWrapWrap | .eqWrapValue | .eqWrapConstWrap
  | .cmpWrapWrap | .cmpWrapValue | .cmpWrapConstWrap => .illFormedNDR
  | _ => .wellFormed

#guard RefWrapMember.incompleteT .ref = .wellFormed
#guard RefWrapMember.incompleteT .get = .wellFormed
#guard RefWrapMember.incompleteT .call = .illFormed

/-- [refwrap.general]/1–2: `reference_wrapper<T>` is *Cpp17CopyConstructible*
and *Cpp17CopyAssignable* (/1) and a trivially copyable type (/2): all of its
copy and move operations are eligible, trivial, constexpr and non-throwing. -/
def referenceWrapperProps : SpecialMemberProps where
  moveConstructible := true
  destructible := true
  copyConstructible := true
  copyAssignable := true
  copyMoveAssignConstexpr := true
  copyMoveAssignNothrow := true

/-- [refwrap.general]/1–2 with [func.require]/6: `reference_wrapper` has the
copy properties required of a simple call wrapper. -/
theorem referenceWrapperProps_simple : referenceWrapperProps.isSimpleCallWrapper = true := rfl

namespace ReferenceWrapper

variable {Ref : Type}

/-! ## [refwrap.const] -/

/-- [refwrap.const]/1: the exposition-only overload set
`void FUN(T&) noexcept; void FUN(T&&) = delete;` applied to `declval<U>()`.
The inputs are the facts of overload resolution ([over.match]) about the
argument type `U`. -/
structure FunArgument where
  /-- `FUN(T&)` is viable: `T& r = std::forward<U>(u)` is well-formed -/
  lvalueViable : Bool
  /-- `FUN(T&&)` is viable -/
  rvalueViable : Bool
  /-- when both are viable, the better candidate by [over.ics.rank], if any
  (e.g. `some .lvalue` for a function lvalue, `some .rvalue` for an rvalue
  of `const T`); `none` means the call is ambiguous -/
  better : Option RefKind
  /-- the conversion of the argument to `T&` cannot throw -/
  conversionNoexcept : Bool
  /-- `is_same_v<remove_cvref_t<U>, reference_wrapper>` -/
  isSameWrapper : Bool
  deriving Repr, DecidableEq

/-- [refwrap.const]/1–2: the expression `FUN(declval<U>())` is well-formed:
overload resolution selects `FUN(T&)`, not the deleted `FUN(T&&)`. -/
def FunArgument.funWellFormed (a : FunArgument) : Bool :=
  a.lvalueViable && (!a.rvalueViable || a.better == some .lvalue)

/-- [refwrap.const]/2: *Constraints* of the converting constructor:
`FUN(declval<U>())` is well-formed and
`is_same_v<remove_cvref_t<U>, reference_wrapper>` is `false`. -/
def FunArgument.constraints (a : FunArgument) : Bool :=
  a.funWellFormed && !a.isSameWrapper

/-- [refwrap.const]/4: the exception specification of the converting
constructor is equivalent to `noexcept(FUN(declval<U>()))`; `FUN(T&)` itself
is `noexcept`, so only the argument conversion matters. -/
def FunArgument.ctorNoexcept (a : FunArgument) : Bool :=
  a.funWellFormed && a.conversionNoexcept

/-- [refwrap.const]/3: `reference_wrapper(U&& u)`: creates a variable `r` as
if by `T& r = std::forward<U>(u)` — `bind u` is the entity the reference
binds to — then constructs a `reference_wrapper` that stores a reference to
`r`. Not available (`none`) if the constraints (/2) are not satisfied. -/
def construct {U : Type} (a : FunArgument) (bind : U → Ref) (u : U) :
    Option (ReferenceWrapper Ref) :=
  if a.constraints then some ⟨bind u⟩ else none

/-- [refwrap.const]/2: an rvalue of type `T` selects the deleted overload,
so a `reference_wrapper` cannot be constructed from a temporary. -/
theorem construct_rvalue {U : Type} (bind : U → Ref) (u : U) (ne s : Bool) :
    construct ⟨false, true, none, ne, s⟩ bind u = none := rfl

/-- [refwrap.const]/2–3: an lvalue of type `T` constructs a wrapper storing
a reference to it. -/
theorem construct_lvalue (r : Ref) (ne : Bool) :
    construct ⟨true, false, none, ne, false⟩ id r = some ⟨r⟩ := rfl

/-- [refwrap.const]/5: `reference_wrapper(const reference_wrapper& x)`
constructs a `reference_wrapper` object that stores a reference to
`x.get()`. -/
def copy (x : ReferenceWrapper Ref) : ReferenceWrapper Ref := ⟨x.ref⟩

/-! ## [refwrap.assign] -/

/-- [refwrap.assign]/1: `operator=(const reference_wrapper& x)`.
*Postconditions*: `*this` stores a reference to `x.get()`. The old state of
`*this` is irrelevant; the referenced objects are not modified (the
function has no access to a store). -/
def assign (_self x : ReferenceWrapper Ref) : ReferenceWrapper Ref := ⟨x.ref⟩

/-! ## [refwrap.access] -/

/-- [refwrap.access]/2: `get()` returns the stored reference. -/
def get (w : ReferenceWrapper Ref) : Ref := w.ref

/-- [refwrap.access]/1: `operator T&()` returns the stored reference. -/
def toRef (w : ReferenceWrapper Ref) : Ref := w.ref

/-- [refwrap.access]/1–2: the conversion and `get` agree. -/
theorem toRef_eq_get (w : ReferenceWrapper Ref) : w.toRef = w.get := rfl

/-- [refwrap.const]/5: the copy refers to the same entity. -/
theorem get_copy (x : ReferenceWrapper Ref) : x.copy.get = x.get := rfl

/-- [refwrap.general]/2: copying is value-preserving (a trivially copyable
type's copy has the same value). -/
theorem copy_eq (x : ReferenceWrapper Ref) : x.copy = x := rfl

/-- [refwrap.assign]/1: the postcondition of assignment. -/
theorem get_assign (self x : ReferenceWrapper Ref) : (self.assign x).get = x.get := rfl

/-! ## [refwrap.invoke] -/

/-- [refwrap.invoke]/1: *Mandates*: `T` is a complete type. -/
def callMandates (tIsComplete : Bool) : Conformance :=
  if tIsComplete then .wellFormed else RefWrapMember.incompleteT .call

/-- [refwrap.invoke] declaration: `operator()(ArgTypes&&...)` has return
type `invoke_result_t<T&, ArgTypes...>` and is
`noexcept(is_nothrow_invocable_v<T&, ArgTypes...>)`, where `tRef` is the
type `T&`. -/
def callSpec {Ty : Type} (it : InvokeTyping Ty) (tRef : Ty) (argTypes : List Ty) :
    InvokeCallSpec Ty :=
  invokeSpec it tRef argTypes

/-- [refwrap.invoke]/2: `operator()(args...)` returns
`INVOKE(get(), std::forward<ArgTypes>(args)...)`; `inj` views the stored
reference as a callable value of the `INVOKE` model. -/
def call {V R : Type} (ops : InvokeOps V R) (form : InvokeForm) (inj : Ref → V)
    (w : ReferenceWrapper Ref) (args : List V) : R :=
  INVOKE ops form (inj w.get) args

/-- [refwrap.invoke]/2: calling the wrapper is calling the referenced
entity. -/
theorem call_eq_invoke {V R : Type} (ops : InvokeOps V R) (form : InvokeForm) (inj : Ref → V)
    (w : ReferenceWrapper Ref) (args : List V) :
    w.call ops form inj args = invoke ops form (inj w.get) args := rfl

#guard (ReferenceWrapper.mk ExVal.twice).call exOps .call id [.int 5] = some 10
#guard callMandates false = .illFormed

/-! ## [refwrap.comparisons] -/

/-- The result of a three-way comparison: a value of one of the comparison
category types of [cmp.categories]. -/
inductive ThreeWay where
  /-- `strong_ordering` -/
  | strong (o : Ordering)
  /-- `weak_ordering` -/
  | weak (o : Ordering)
  /-- `partial_ordering`; `none` is `unordered` -/
  | partialOrder (o : Option Ordering)
  deriving Repr, DecidableEq

/-- The comparison expressions available on operand types `A` and `B`
([expr.eq], [expr.rel], [expr.spaceship], [over.match.oper]); `none` means
the expression is not well-formed (or, for `eq`, its result is not
convertible to `bool`; for `cmp3`, the types do not model
`three_way_comparable_with`). -/
structure CompareOps (A B : Type) where
  /-- `a == b`, converted to `bool` -/
  eq : Option (A → B → Bool)
  /-- `a <=> b` -/
  cmp3 : Option (A → B → ThreeWay)
  /-- `a < b` (*boolean-testable*) -/
  lt : Option (A → B → Bool)
  /-- `b < a` -/
  gt : Option (A → B → Bool)

/-- [expos.only.entity] *synth-three-way*`(a, b)`: `a <=> b` if the types
model `three_way_comparable_with`; otherwise, if `a < b` and `b < a` are
well-formed, `weak_ordering::less` if `a < b`, `weak_ordering::greater` if
`b < a`, and `weak_ordering::equivalent` otherwise. `none` if the expression
is not well-formed. -/
def synthThreeWay {A B : Type} (ops : CompareOps A B) : Option (A → B → ThreeWay) :=
  match ops.cmp3, ops.lt, ops.gt with
  | some c, _, _ => some c
  | none, some lt, some gt =>
    some fun a b => if lt a b then .weak .lt else if gt a b then .weak .gt else .weak .eq
  | none, _, _ => none

/-- [refwrap.comparisons]/1–2: `operator==(reference_wrapper x,
reference_wrapper y)`. *Constraints* (/1): `x.get() == y.get()` is
well-formed and its result is convertible to `bool` (otherwise `none`: the
operator is not a candidate). *Returns* (/2): `x.get() == y.get()`. -/
def eqWrapWrap {T : Type} (store : Ref → T) (ops : CompareOps T T)
    (x y : ReferenceWrapper Ref) : Option Bool :=
  ops.eq.map fun eq => eq (store x.get) (store y.get)

/-- [refwrap.comparisons]/3–4: `operator==(reference_wrapper x, const T& y)`.
*Constraints*: `x.get() == y` is well-formed and its result is convertible
to `bool`. *Returns*: `x.get() == y`. -/
def eqWrapValue {T : Type} (store : Ref → T) (ops : CompareOps T T)
    (x : ReferenceWrapper Ref) (y : T) : Option Bool :=
  ops.eq.map fun eq => eq (store x.get) y

/-- [refwrap.comparisons]/5–6: `operator==(reference_wrapper x,
reference_wrapper<const T> y)`. *Constraints*: `is_const_v<T>` is `false`
and `x.get() == y.get()` is well-formed and its result is convertible to
`bool`. *Returns*: `x.get() == y.get()`. -/
def eqWrapConstWrap {T : Type} (store : Ref → T) (ops : CompareOps T T) (tIsConst : Bool)
    (x y : ReferenceWrapper Ref) : Option Bool :=
  if tIsConst then none else ops.eq.map fun eq => eq (store x.get) (store y.get)

/-- [refwrap.comparisons]/7–8: `operator<=>(reference_wrapper x,
reference_wrapper y)`. *Constraints*: `synth-three-way(x.get(), y.get())` is
well-formed. *Returns*: `synth-three-way(x.get(), y.get())`. -/
def cmpWrapWrap {T : Type} (store : Ref → T) (ops : CompareOps T T)
    (x y : ReferenceWrapper Ref) : Option ThreeWay :=
  (synthThreeWay ops).map fun c => c (store x.get) (store y.get)

/-- [refwrap.comparisons]/9–10: `operator<=>(reference_wrapper x,
const T& y)`. *Constraints*: `synth-three-way(x.get(), y)` is well-formed.
*Returns*: `synth-three-way(x.get(), y)`. -/
def cmpWrapValue {T : Type} (store : Ref → T) (ops : CompareOps T T)
    (x : ReferenceWrapper Ref) (y : T) : Option ThreeWay :=
  (synthThreeWay ops).map fun c => c (store x.get) y

/-- [refwrap.comparisons]/11–12: `operator<=>(reference_wrapper x,
reference_wrapper<const T> y)`. *Constraints*: `is_const_v<T>` is `false`
and `synth-three-way(x.get(), y.get())` is well-formed. *Returns*:
`synth-three-way(x.get(), y.get())`. -/
def cmpWrapConstWrap {T : Type} (store : Ref → T) (ops : CompareOps T T) (tIsConst : Bool)
    (x y : ReferenceWrapper Ref) : Option ThreeWay :=
  if tIsConst then none else (synthThreeWay ops).map fun c => c (store x.get) (store y.get)

/-- [refwrap.comparisons]/2,4: comparing two wrappers is comparing the first
with the object the second refers to. -/
theorem eqWrapWrap_eq_eqWrapValue {T : Type} (store : Ref → T) (ops : CompareOps T T)
    (x y : ReferenceWrapper Ref) :
    eqWrapWrap store ops x y = eqWrapValue store ops x (store y.get) := rfl

/-- [refwrap.comparisons]/5–6: when `T` is not const, the mixed comparison
with `reference_wrapper<const T>` agrees with the homogeneous one. -/
theorem eqWrapConstWrap_eq {T : Type} (store : Ref → T) (ops : CompareOps T T)
    (x y : ReferenceWrapper Ref) :
    eqWrapConstWrap store ops false x y = eqWrapWrap store ops x y := rfl

/-- [refwrap.comparisons]/2: wrappers compare the referenced values, not the
references: wrappers of the same reference are equal whenever `==` on `T` is
reflexive. -/
theorem eqWrapWrap_self {T : Type} (store : Ref → T) (eq : T → T → Bool)
    (hrefl : ∀ a, eq a a = true) (x : ReferenceWrapper Ref) :
    eqWrapWrap store ⟨some eq, none, none, none⟩ x x = some true := by
  simp [eqWrapWrap, hrefl]

/-- [refwrap.comparisons]/7: `<=>` is available whenever both `<`
comparisons are, even without a `<=>` on `T`. -/
theorem cmpWrapWrap_isSome_of_lt {T : Type} (store : Ref → T) (ops : CompareOps T T)
    (x y : ReferenceWrapper Ref) (hlt : ops.lt.isSome = true) (hgt : ops.gt.isSome = true) :
    (cmpWrapWrap store ops x y).isSome = true := by
  cases hc : ops.cmp3 <;> cases hl : ops.lt <;> cases hg : ops.gt <;>
    simp_all [cmpWrapWrap, synthThreeWay]

/-- [refwrap.comparisons]: Comparison expressions on `Int`, with a strong `<=>`. -/
def intOps : CompareOps Int Int where
  eq := some (· == ·)
  cmp3 := some fun a b => .strong (compare a b)
  lt := some (· < ·)
  gt := some (· > ·)

/-- [refwrap.comparisons]: A type with `<` only. -/
def ltOnlyOps : CompareOps Int Int where
  eq := none
  cmp3 := none
  lt := some (· < ·)
  gt := some (· > ·)

/-- [refwrap.comparisons]: An example store: references are indices into `[10, 20, 10]`. -/
def exStore : Nat → Int := fun i => [10, 20, 10].getD i 0

#guard eqWrapWrap exStore intOps ⟨0⟩ ⟨2⟩ = some true
#guard eqWrapWrap exStore intOps ⟨0⟩ ⟨1⟩ = some false
#guard eqWrapValue exStore intOps ⟨1⟩ 20 = some true
#guard eqWrapConstWrap exStore intOps true ⟨0⟩ ⟨2⟩ = none
#guard eqWrapWrap exStore ltOnlyOps ⟨0⟩ ⟨2⟩ = none
#guard cmpWrapWrap exStore intOps ⟨0⟩ ⟨1⟩ = some (.strong .lt)
#guard cmpWrapWrap exStore ltOnlyOps ⟨1⟩ ⟨0⟩ = some (.weak .gt)
#guard cmpWrapValue exStore ltOnlyOps ⟨0⟩ 10 = some (.weak .eq)
#guard cmpWrapConstWrap exStore intOps false ⟨0⟩ ⟨2⟩ = some (.strong .eq)
#guard cmpWrapConstWrap exStore intOps true ⟨0⟩ ⟨2⟩ = none

end ReferenceWrapper

/-! ## [refwrap.helpers] -/

/-- [functional.syn], [refwrap.helpers]: overload resolution for a call
`ref(e)` or `cref(e)` with an argument that is not a `reference_wrapper`:
an lvalue selects `ref(T&)` / `cref(const T&)`; an rvalue selects the
deleted `ref(const T&&)` / `cref(const T&&)`, so the call is ill-formed. -/
def refCallConformance : ValueCategory → Conformance
  | .lvalue => .wellFormed
  | _ => .illFormed

/-- [refwrap.helpers]/2: `ref(T& t)` returns `reference_wrapper<T>(t)`. -/
def ref {Ref : Type} (t : Ref) : ReferenceWrapper Ref := ⟨t⟩

/-- [refwrap.helpers]/3: `ref(reference_wrapper<T> t)` returns `t`. -/
def refOfWrapper {Ref : Type} (t : ReferenceWrapper Ref) : ReferenceWrapper Ref := t

/-- [refwrap.helpers]/4: `cref(const T& t)` returns
`reference_wrapper<const T>(t)`. The const-qualification of the referenced
type lives in the type `reference_wrapper<const T>`; the stored reference
designates the same entity. -/
def cref {Ref : Type} (t : Ref) : ReferenceWrapper Ref := ⟨t⟩

/-- [refwrap.helpers]/5: `cref(reference_wrapper<T> t)` returns `t`
(converted to the return type `reference_wrapper<const T>`: a wrapper of
`t.get()`). -/
def crefOfWrapper {Ref : Type} (t : ReferenceWrapper Ref) : ReferenceWrapper Ref := ⟨t.get⟩

/-- [refwrap.helpers]/2–3: `ref(ref(t))` is `ref(t)`: wrappers do not nest. -/
theorem refOfWrapper_ref {Ref : Type} (t : Ref) : refOfWrapper (ref t) = ref t := rfl

/-- [refwrap.helpers]/4–5: `cref(ref(t))` refers to `t`. -/
theorem crefOfWrapper_ref {Ref : Type} (t : Ref) : (crefOfWrapper (ref t)).get = t := rfl

/-- [refwrap.helpers]/2: `ref(t).get()` is `t`. -/
theorem get_ref {Ref : Type} (t : Ref) : (ref t).get = t := rfl

#guard refCallConformance .prvalue = .illFormed
#guard refCallConformance .xvalue = .illFormed

/-! ## [refwrap.common.ref] -/

/-- The type-level operations used by [refwrap.common.ref], on types `Ty`
(owned by [meta.trans.other], [concept.convertible]). -/
structure CommonRefEnv (Ty : Type) where
  /-- `some U` iff the type is `reference_wrapper<U>`; then `R::type` is `U` -/
  wrapped : Ty → Option Ty
  /-- `T&` ([dcl.ref]) -/
  lvalueRef : Ty → Ty
  /-- `common_reference_t<A, B>`, if it exists -/
  commonReference : Ty → Ty → Option Ty
  /-- `convertible_to<From, To>` -/
  convertibleTo : Ty → Ty → Bool

namespace CommonRefEnv

variable {Ty : Type} (env : CommonRefEnv Ty)

/-- [refwrap.common.ref]: the exposition-only variable template
*is-ref-wrapper*`<T>`: `true` exactly for `reference_wrapper<U>`. -/
def isRefWrapper (t : Ty) : Bool := (env.wrapped t).isSome

/-- [refwrap.common.ref]: the type `common_reference_t<typename R::type&,
TQ>` named by the concept and the specializations, if `R` is a
`reference_wrapper` and the common reference exists. -/
def wrappedCommonReference (r tq : Ty) : Option Ty :=
  (env.wrapped r).bind fun u => env.commonReference (env.lvalueRef u) tq

/-- [refwrap.common.ref]: the exposition-only concept
*ref-wrap-common-reference-exists-with*`<R, T, RQ, TQ>`:
*is-ref-wrapper*`<R>` and `common_reference_t<typename R::type&, TQ>`
exists and `convertible_to<RQ, common_reference_t<typename R::type&, TQ>>`.
(The parameter `T` is unused by the definition.) -/
def existsWith (r _t rq tq : Ty) : Bool :=
  env.isRefWrapper r &&
  match env.wrappedCommonReference r tq with
  | some c => env.convertibleTo rq c
  | none => false

/-- [refwrap.common.ref]: the two specializations of
`basic_common_reference`. For types `a`, `b` with `aq = AQual<a>`,
`bq = BQual<b>`:

* `basic_common_reference<R, T, RQual, TQual>` (with `R = a`, `T = b`)
  requires *exists-with*`<R, T, RQual<R>, TQual<T>>` and not
  *exists-with*`<T, R, TQual<T>, RQual<R>>`, and has
  `type = common_reference_t<typename R::type&, TQual<T>>`;
* `basic_common_reference<T, R, TQual, RQual>` (with `T = a`, `R = b`) has
  the same requirement and the same `type`.

The result is the member `type` of the applicable specialization, if any. -/
def basicCommonReference (a b aq bq : Ty) : Option Ty :=
  if env.existsWith a b aq bq && !env.existsWith b a bq aq then
    env.wrappedCommonReference a bq
  else if env.existsWith b a bq aq && !env.existsWith a b aq bq then
    env.wrappedCommonReference b aq
  else none

/-- [refwrap.common.ref]: the requirements of the two specializations are
mutually exclusive, so at most one applies. -/
theorem specializations_exclusive (a b aq bq : Ty) :
    ¬ ((env.existsWith a b aq bq && !env.existsWith b a bq aq) = true ∧
       (env.existsWith b a bq aq && !env.existsWith a b aq bq) = true) := by
  cases env.existsWith a b aq bq <;> cases env.existsWith b a bq aq <;> simp

/-- [refwrap.common.ref]: the two specializations make
`basic_common_reference` symmetric in its two types. -/
theorem basicCommonReference_comm (a b aq bq : Ty) :
    env.basicCommonReference a b aq bq = env.basicCommonReference b a bq aq := by
  unfold basicCommonReference
  cases env.existsWith a b aq bq <;> cases env.existsWith b a bq aq <;> simp

/-- [refwrap.common.ref]: when a specialization applies, `type` exists. -/
theorem basicCommonReference_isSome (a b aq bq : Ty)
    (h : (env.existsWith a b aq bq && !env.existsWith b a bq aq) = true) :
    (env.basicCommonReference a b aq bq).isSome = true := by
  simp only [basicCommonReference, h, ite_true]
  simp only [Bool.and_eq_true, existsWith] at h
  cases hc : env.wrappedCommonReference a bq <;> simp_all

/-- [refwrap.common.ref]: if both types are reference wrappers satisfying
the concept in both directions, neither specialization applies. -/
theorem basicCommonReference_ambiguous (a b aq bq : Ty)
    (h₁ : env.existsWith a b aq bq = true) (h₂ : env.existsWith b a bq aq = true) :
    env.basicCommonReference a b aq bq = none := by
  simp [basicCommonReference, h₁, h₂]

end CommonRefEnv

/-- Example types for [refwrap.common.ref]: `int`, `int&`, `const int&`,
and `reference_wrapper<int>` with reference qualifications. -/
inductive ExTy where
  | int | intRef | constIntRef | rw | rwRef
  deriving Repr, DecidableEq

/-- [refwrap.common.ref]: Example environment: `reference_wrapper<int>` wraps `int`;
`common_reference_t<int&, int&>` is `int&` and
`common_reference_t<int&, const int&>` is `const int&`; a
`reference_wrapper<int>` converts to `int&` and `const int&`. -/
def exCommonRefEnv : CommonRefEnv ExTy where
  wrapped | .rw => some .int | _ => none
  lvalueRef | .int => .intRef | t => t
  commonReference
    | .intRef, .intRef => some .intRef
    | .intRef, .constIntRef => some .constIntRef
    | _, _ => none
  convertibleTo
    | .rwRef, .intRef | .rwRef, .constIntRef | .rw, .intRef | .rw, .constIntRef => true
    | a, b => a == b

-- common_reference_t<reference_wrapper<int>&, int&> is int&
#guard exCommonRefEnv.basicCommonReference .rw .int .rwRef .intRef = some .intRef
#guard exCommonRefEnv.basicCommonReference .int .rw .intRef .rwRef = some .intRef
#guard exCommonRefEnv.basicCommonReference .rw .int .rwRef .constIntRef = some .constIntRef
#guard exCommonRefEnv.basicCommonReference .int .int .intRef .intRef = none
#guard exCommonRefEnv.isRefWrapper .rw && !exCommonRefEnv.isRefWrapper .int

end CppStd.Utilities.Part06
