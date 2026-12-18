import CppStd.Iterators.Part02.TypeEq
import CppStd.Iterators.Part02.Types

/-!
# Expressions, requires-requirements and the language oracle

The iterator concepts are defined through `requires`-expressions whose
atomic requirements are well-formedness of expressions, `typename` requirements
and compound-requirement return-type constraints. Whether an expression is
well-formed and what its type and value category are is owned by [expr] and
[over.match]; `CppStd.Iterators.Part02.Lang` is the structure of oracles for those
facts and for the concepts of Clause [concepts] that the iterator concepts
build on. Everything the draft defines in [iterator.requirements] is then
computed from these oracles.
-/

namespace CppStd.Iterators.Part02

open CppStd

/-! ## Requires-expression contexts ([expr.req]/3) -/

/-- A variable of a requires-expression's parameter list, with the type and
value category of the expression naming it (`I i` : lvalue of type `I`;
`Out&& o` : xvalue of type `Out`). -/
structure Var where
  name : String
  ty : QualType
  vc : ValueCategory
  deriving Inhabited

/-- A context: the in-scope variables of a requires-expression. -/
abbrev Ctx := List Var

/-- `T x;` an lvalue of type `T` named `x`. -/
def lval (x : String) (T : QualType) : Var := ⟨x, T, .lvalue⟩
/-- `T&& x` an xvalue of type `T` named `x`. -/
def xval (x : String) (T : QualType) : Var := ⟨x, T, .xvalue⟩

/-- Lookup of a variable. -/
def Ctx.lookup (ctx : Ctx) (x : String) : Option Var := ctx.find? (·.name == x)

theorem Ctx.lookup_mem {ctx : Ctx} {x : String} {v : Var} (h : ctx.lookup x = some v) : v ∈ ctx := by
  unfold lookup at h
  induction ctx with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.find?_cons] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)

/-! ## Expressions used by the iterator concepts -/

/-- Unary operators of the requires-expressions. -/
inductive UnOp where
  /-- `*e` -/
  | deref
  /-- `++e` -/
  | preInc
  /-- `e++` -/
  | postInc
  /-- `--e` -/
  | preDec
  /-- `e--` -/
  | postDec
  deriving Repr, DecidableEq, Inhabited

/-- Binary operators of the requires-expressions and requirement tables. -/
inductive BinOp where
  /-- `a + b` -/
  | add
  /-- `a - b` -/
  | sub
  /-- `a += b` -/
  | addAssign
  /-- `a -= b` -/
  | subAssign
  /-- `a = b` -/
  | assign
  /-- `a == b` -/
  | eq
  /-- `a != b` -/
  | ne
  /-- `a < b` -/
  | lt
  /-- `a > b` -/
  | gt
  /-- `a <= b` -/
  | le
  /-- `a >= b` -/
  | ge
  deriving Repr, DecidableEq, Inhabited

/-- Named functions invoked by the expressions of this subclause. -/
inductive Call where
  /-- `iter_move(E)` with `iter_move` found by argument-dependent lookup
  only ([iterator.cust.move]/1, first bullet). -/
  | adlIterMove
  /-- `iter_swap(E1, E2)` with overload resolution in the context of the
  deleted unconstrained overload and without `ranges::iter_swap`
  ([iterator.cust.swap]/3, first bullet). -/
  | adlIterSwap
  /-- `ranges::iter_move(E)`. -/
  | rangesIterMove
  /-- `ranges::iter_swap(E1, E2)`. -/
  | rangesIterSwap
  /-- `ranges::swap(E1, E2)`. -/
  | rangesSwap
  /-- `std::move(E)`. -/
  | stdMove
  /-- The exposition-only `iter-exchange-move` ([iterator.cust.swap]/2). -/
  | iterExchangeMove
  /-- `std::to_address(E)`. -/
  | toAddress
  /-- `addressof(E)`. -/
  | addressof
  /-- `E.operator->()` ([iterator.traits]/3). -/
  | arrow
  deriving Repr, DecidableEq, Inhabited

/-- The expressions of [iterator.requirements]: variables, the iterator
operators and calls to the named functions. -/
inductive Expr where
  /-- A variable of the context. -/
  | var (x : String)
  /-- A unary operator application. -/
  | un (op : UnOp) (e : Expr)
  /-- A binary operator application. -/
  | bin (op : BinOp) (a b : Expr)
  /-- `a[b]`. -/
  | index (a b : Expr)
  /-- `const_cast<T>(e)`. -/
  | constCast (T : QualType) (e : Expr)
  /-- `std::forward<T>(e)`. -/
  | forward (T : QualType) (e : Expr)
  /-- A call to a named function. -/
  | call (f : Call) (args : List Expr)
  deriving Inhabited

/-- `*e`. -/
def Expr.deref (e : Expr) : Expr := .un .deref e
/-- `++e`. -/
def Expr.preInc (e : Expr) : Expr := .un .preInc e
/-- `e++`. -/
def Expr.postInc (e : Expr) : Expr := .un .postInc e
/-- `--e`. -/
def Expr.preDec (e : Expr) : Expr := .un .preDec e
/-- `e--`. -/
def Expr.postDec (e : Expr) : Expr := .un .postDec e
/-- `a = b`. -/
def Expr.assign (a b : Expr) : Expr := .bin .assign a b

/-! ## Atomic requirements ([expr.req]/4) -/

/-- Return-type constraints of compound requirements `{ e } -> P<T>`
([expr.req.compound]): `decltype((e))` must model `P`. -/
inductive TypePred where
  /-- `same_as<T>` -/
  | sameAs (T : QualType)
  /-- `convertible_to<T>` -/
  | convertibleTo (T : QualType)
  /-- The exposition-only concept `can-reference` ([iterator.syn]):
  `typename T::reference` is valid or `T` is an lvalue reference. -/
  | canReference
  /-- The exposition-only concept `boolean-testable` ([concept.booleantestable]). -/
  | booleanTestable
  /-- `integral` ([concept.integral]). -/
  | integral
  deriving Inhabited

/-- An atomic requirement of a requires-expression. -/
inductive Req where
  /-- `typename T::name;` : the member type names a type (`T::name` given as
  an optional member lookup). -/
  | typeName (T : Option QualType)
  /-- `e;` : `e` is a well-formed expression. -/
  | valid (e : Expr)
  /-- `{ e } -> P<T>` : `e` is well-formed and `decltype((e))` models `P<T>`. -/
  | yields (e : Expr) (P : TypePred)
  deriving Inhabited

/-! ## The language oracle -/

/-- An integer-class type ([iterator.concept.winc]/2–3): a member of the
implementation-defined set, with its signedness and width `N`. -/
structure IntegerClass where
  /-- Signed: range `[-2^(N-1), 2^(N-1)-1]`; unsigned: `[0, 2^N-1]`. -/
  signed : Bool
  /-- The width `N`. -/
  width : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The member types of an `iterator_traits<I>` specialization
([iterator.traits]/1, /3, /5). `none` means the member is absent. -/
structure IteratorTraits where
  /-- `iterator_category` -/
  iteratorCategory : Option QualType := none
  /-- `iterator_concept` (only in explicit or partial specializations, /4). -/
  iteratorConcept : Option QualType := none
  valueType : Option QualType := none
  differenceType : Option QualType := none
  pointer : Option QualType := none
  reference : Option QualType := none
  deriving Inhabited

/-- Facts owned by other subclauses that [iterator.requirements] relies on. -/
structure Lang where
  /-- Type and value category of an expression in a context; `none` if the
  expression is ill-formed ([expr], [over.match]). -/
  exprType : Ctx → Expr → Option (QualType × ValueCategory) := fun _ _ => none
  /-- Member type lookup `T::name` for a class type `T` ([class.mem.lookup]);
  `none` if the qualified-id is invalid or does not denote a type. -/
  memberType : EntityId → String → Option QualType := fun _ _ => none
  /-- `derived_from<From>` ([concept.derived]). -/
  derivedFrom : QualType → QualType → Bool := fun _ _ => false
  /-- `common_reference_t<T, U>` ([concept.commonref]); `none` if ill-formed. -/
  commonReference : QualType → QualType → Option QualType := fun _ _ => none
  /-- `convertible_to<T, U>` ([concept.convertible]). -/
  convertibleTo : QualType → QualType → Bool := fun _ _ => false
  /-- `invoke_result_t<F, Args...>` ([func.invoke.call]); `none` if not
  invocable. -/
  invokeResult : QualType → List QualType → Option QualType := fun _ _ => none
  /-- `boolean_testable` ([concept.booleantestable]). -/
  booleanTestable : QualType → Bool := fun _ => false
  /-- `default_initializable` ([concept.defaultinit]). -/
  defaultInitializable : QualType → Bool := fun _ => false
  /-- `move_constructible` ([concept.moveconstructible]). -/
  moveConstructible : QualType → Bool := fun _ => false
  /-- `constructible_from<T, Args...>` ([concept.constructible]). -/
  constructibleFrom : QualType → List QualType → Bool := fun _ _ => false
  /-- `assignable_from<T, U>` ([concept.assignable]). -/
  assignableFrom : QualType → QualType → Bool := fun _ _ => false
  /-- `swappable` ([concept.swappable]). -/
  swappable : QualType → Bool := fun _ => false
  /-- `swappable_with<T, U>` ([concept.swappable]). -/
  swappableWith : QualType → QualType → Bool := fun _ _ => false
  /-- `equality_comparable` ([concept.equalitycomparable]). -/
  equalityComparable : QualType → Bool := fun _ => false
  /-- `totally_ordered` ([concept.totallyordered]). -/
  totallyOrdered : QualType → Bool := fun _ => false
  /-- `weakly-equality-comparable-with<T, U>` ([concept.equalitycomparable]). -/
  weaklyEqualityComparableWith : QualType → QualType → Bool := fun _ _ => false
  /-- `regular_invocable<F, Args...>` ([concept.regularinvocable]). -/
  regularInvocable : QualType → List QualType → Bool := fun _ _ => false
  /-- `equivalence_relation<F, T, U>` ([concept.equiv]). -/
  equivalenceRelation : QualType → QualType → QualType → Bool := fun _ _ _ => false
  /-- `strict_weak_order<F, T, U>` ([concept.strictweakorder]). -/
  strictWeakOrder : QualType → QualType → QualType → Bool := fun _ _ _ => false
  /-- `three_way_comparable<T, strong_ordering>` ([cmp.concept]). -/
  threeWayComparable : QualType → Bool := fun _ => false
  /-- The implementation-defined set of integer-class types
  ([iterator.concept.winc]/2); `none` for types outside the set. -/
  integerClass : QualType → Option IntegerClass := fun _ => none
  /-- Explicit or partial specializations of `iterator_traits` provided by the
  program ([iterator.traits]/4), by cv-unqualified iterator type. -/
  iteratorTraitsSpec : QualType → Option IteratorTraits := fun _ => none
  /-- Value of `disable_sized_sentinel_for<S, I>` ([iterator.concept.sizedsentinel]/3). -/
  disableSizedSentinelFor : QualType → QualType → Bool := fun _ _ => false
  /-- Explicit or partial specializations of `incrementable_traits` on
  program-defined types ([incrementable.traits]/3), by cv-unqualified type:
  the `difference_type` member, `none` if there is no such specialization. -/
  incrementableTraitsSpec : QualType → Option QualType := fun _ => none
  /-- Explicit or partial specializations of `indirectly_readable_traits` on
  program-defined types ([readable.traits]/3), by cv-unqualified type:
  the `value_type` member, `none` if there is no such specialization. -/
  indirectlyReadableTraitsSpec : QualType → Option QualType := fun _ => none
  /-- `ptrdiff_t` ([support.srcloc.syn]): the implementation-defined signed
  integer type of a pointer difference. -/
  ptrdiffT : Fundamental := .long
  /-- Whether a type is of class or enumeration type ([basic.compound]), for
  the argument-dependent-lookup bullets of the customization points. -/
  isClassOrEnum : QualType → Bool := fun _ => false
  /-- Whether a type is program-defined ([namespace.std]): declared outside of
  the standard library. -/
  isProgramDefined : QualType → Bool := fun _ => false
  /-- Whether a type is an instantiation of the exposition-only alias
  `projected<I, Proj>` ([projected]). -/
  isProjected : QualType → Bool := fun _ => false
  /-- The `Proj` of a `projected<I, Proj>` type. -/
  projectedProjOf : QualType → QualType := fun T => T
  /-- The `I` of a `projected<I, Proj>` type. -/
  projectedIteratorOf : QualType → QualType := fun T => T
  /-- The type `projected<I, Proj>` ([projected]/1): `remove_cvref_t<Proj>` is its
  nested `_Proj` and `operator*` yields `_Proj&`, so `iter_reference_t<projected<I, Proj>>`
  is `_Proj&`. -/
  projected : QualType → QualType → QualType := fun I _ => I
  deriving Inhabited

namespace Lang

variable (L : Lang)

/-- Whether an expression is well-formed in a context. -/
def wf (ctx : Ctx) (e : Expr) : Bool := (L.exprType ctx e).isSome

/-- `decltype((e))` in a context, if well-formed. -/
def typeOf (ctx : Ctx) (e : Expr) : Option QualType := (L.exprType ctx e).map Prod.fst

/-- The value category of an expression. -/
def categoryOf (ctx : Ctx) (e : Expr) : Option ValueCategory := (L.exprType ctx e).map Prod.snd

/-- `iter_reference_t<I>` ([iterator.syn]): `decltype(*declval<I&>())`;
`none` if `*i` is not well-formed for an xvalue `i` of type `I`. -/
def iterReferenceT (I : QualType) : Option QualType := L.typeOf [xval "i" I] (.deref (.var "i"))

/-- `same_as<T, U>` ([concept.same]): `T` and `U` are the same type. -/
def sameAs (a b : QualType) : Bool := sameQualType a b

theorem sameAs_refl (a : QualType) : sameAs a a = true := sameQualType_refl a

theorem sameAs_symm {a b : QualType} (h : sameAs a b = true) : sameAs b a = true :=
  sameQualType_symm h

/-- `T::name` for any type syntax: member lookup for class types, `none`
otherwise. -/
def memberTypeNamed (T : QualType) (name : String) : Option QualType :=
  match QualType.ty T with
  | .class_ id => L.memberType id name
  | _ => none

/-- A type models the return-type constraint of a compound requirement. -/
def modelsPred (ctx : Ctx) (e : Expr) (P : TypePred) : Bool :=
  match L.exprType ctx e with
  | some (T, _) =>
    match P with
    | .sameAs U => sameAs T U
    | .convertibleTo U => L.convertibleTo T U
    | .canReference => (L.memberTypeNamed T "reference").isSome || isLvalueReference T
    | .booleanTestable => L.booleanTestable T
    | .integral => isIntegral T
  | none => false

/-- An atomic requirement holds in a context. -/
def satisfies (ctx : Ctx) : Req → Bool
  | .typeName T => T.isSome
  | .valid e => L.wf ctx e
  | .yields e P => L.modelsPred ctx e P

/-- All atomic requirements of a requires-expression hold. -/
def satisfiesAll (ctx : Ctx) (rs : List Req) : Bool := rs.all (L.satisfies ctx)

/-- A requires-expression holds exactly when all of its atomic requirements do. -/
theorem satisfiesAll_iff (ctx : Ctx) (rs : List Req) :
    L.satisfiesAll ctx rs = true ↔ ∀ r ∈ rs, L.satisfies ctx r = true := by
  unfold satisfiesAll
  induction rs with
  | nil => simp
  | cons a as ih => simp [ih]

/-- `common_reference_with<T, U>` ([concept.commonref]): `common_reference_t`
exists and both types convert to it. -/
def commonReferenceWith (a b : QualType) : Bool :=
  match L.commonReference a b with
  | some c => L.convertibleTo a c && L.convertibleTo b c
  | none => false

/-- `invocable<F, Args...>` ([concept.invocable]). -/
def invocable (F : QualType) (args : List QualType) : Bool := (L.invokeResult F args).isSome

/-- `predicate<F, Args...>` ([concept.predicate]): regular-invocable with a
`boolean-testable` result. -/
def predicate (F : QualType) (args : List QualType) : Bool :=
  L.regularInvocable F args && (match L.invokeResult F args with | some r => L.booleanTestable r | none => false)

/-- `indirect_result_t<F, I>` of [indirectcallable.traits] is not needed here;
`invoke_result_t<F&, iter_reference_t<I>>` is. -/
def invokeResultRef (F : QualType) (args : List QualType) : Option QualType := L.invokeResult F args

/-- `movable<T>` ([concept.movable]). -/
def movable (T : QualType) : Bool :=
  L.moveConstructible T && L.assignableFrom (QualType.unqual (.reference .lvalue T)) T && L.swappable T

/-- `copy_constructible<T>` ([concept.copyconstructible]). -/
def copyConstructible (T : QualType) : Bool :=
  L.moveConstructible T && L.constructibleFrom T [T, QualType.unqual (.reference .lvalue (T.addCV CV.c))]

/-- `copyable<T>` ([concept.copyable]). -/
def copyable (T : QualType) : Bool :=
  L.copyConstructible T && L.assignableFrom (QualType.unqual (.reference .lvalue T)) (QualType.unqual (.reference .lvalue (T.addCV CV.c)))

/-- `semiregular<T>` ([concept.semiregular]). -/
def semiregular (T : QualType) : Bool := L.defaultInitializable T && L.copyable T

/-- `regular<T>` ([concept.regular]). -/
def regular (T : QualType) : Bool := L.semiregular T && L.equalityComparable T

/-- Integer-class types are not cv-qualified in the set; strip cv first. -/
def integerClassOf (T : QualType) : Option IntegerClass := L.integerClass T.removeCV

/-- `is-integer-like<T>` ([iterator.concept.winc]/12): integral or
integer-class, other than cv `bool`. Covers [iterator.concept.winc]/4. -/
def isIntegerLike (T : QualType) : Bool :=
  !isCvBool T && (isIntegral T || (L.integerClassOf T).isSome)

/-- `is-signed-integer-like<T>` ([iterator.concept.winc]/12). -/
def isSignedIntegerLike (T : QualType) : Bool :=
  signedIntegral T || (match L.integerClassOf T with | some c => c.signed | none => false)

/-- `is-unsigned-integer-like<T>` ([iterator.concept.winc]/12). -/
def isUnsignedIntegerLike (T : QualType) : Bool :=
  unsignedIntegral T || (match L.integerClassOf T with | some c => !c.signed | none => false)

/-- Integer-likeness is invariant under cv-qualification: cv-qualification does
not change the underlying type, which is what the definition inspects. -/
theorem isIntegerLike_cvInvariant {T : QualType} {c : CV} (h : isIntegerLike L T = true) :
    isIntegerLike L (T.addCV c) = true := by
  unfold isIntegerLike integerClassOf at h ⊢
  rw [show isCvBool (T.addCV c) = isCvBool T from rfl,
    show isIntegral (T.addCV c) = isIntegral T from rfl,
    show (T.addCV c).removeCV = T.removeCV from rfl]
  exact h

end Lang

end CppStd.Iterators.Part02
