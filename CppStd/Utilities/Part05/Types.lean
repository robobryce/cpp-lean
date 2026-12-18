import CppStd.Core

/-!
# [expected.expected], [expected.void]: type-level vocabulary

Type identity, the type transformations of [meta.trans] and the type-property
queries of [meta.unary.prop] / [meta.rel] that the *Constraints*, *Mandates*
and *Remarks* paragraphs of `std::expected` are stated in.
-/

namespace CppStd.Utilities.Part05
open CppStd

/-! ## Type identity (`is_same_v`, [meta.rel]) -/

mutual
/-- [basic.types.general]: structural identity of possibly cv-qualified types,
used for `is_same_v` ([meta.rel]) in the constraints of [expected.expected]. -/
def qbeq : QualType → QualType → Bool
  | .mk c t, .mk c' t' => c == c' && tbeq t t'
/-- [basic.types.general]: structural identity of types (companion of `qbeq`). -/
def tbeq : CppType → CppType → Bool
  | .fundamental a, .fundamental b => a == b
  | .pointer a, .pointer b => qbeq a b
  | .reference k a, .reference k' b => k == k' && qbeq a b
  | .array a n, .array b m => qbeq a b && n == m
  | .function r ps v c rq ne, .function r' ps' v' c' rq' ne' =>
      qbeq r r' && lbeq ps ps' && v == v' && c == c' && rq == rq' && ne == ne'
  | .class_ a, .class_ b => a == b
  | .enum a, .enum b => a == b
  | .memberPointer c m, .memberPointer c' m' => c == c' && qbeq m m'
  | _, _ => false
/-- [dcl.fct]: identity of parameter-type-lists (companion of `qbeq`). -/
def lbeq : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => qbeq a b && lbeq as bs
  | _, _ => false
end

mutual
/-- `qbeq` is sound: it only identifies equal types ([meta.rel] `is_same`). -/
theorem qbeq_eq : ∀ a b, qbeq a b = true → a = b
  | .mk c t, .mk c' t', h => by
    simp only [qbeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tbeq_eq t t' h.2]
/-- [basic.types.general]: `tbeq` is sound. -/
theorem tbeq_eq : ∀ a b, tbeq a b = true → a = b
  | .fundamental a, .fundamental b, h => by simp_all [tbeq]
  | .pointer a, .pointer b, h => by simp only [tbeq] at h; rw [qbeq_eq a b h]
  | .reference k a, .reference k' b, h => by
    simp only [tbeq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, qbeq_eq a b h.2]
  | .array a n, .array b m, h => by
    simp only [tbeq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.2, qbeq_eq a b h.1]
  | .function r ps v c rq ne, .function r' ps' v' c' rq' ne', h => by
    simp only [tbeq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rw [qbeq_eq r r' h1, lbeq_eq ps ps' h2, h3, h4, h5, h6]
  | .class_ a, .class_ b, h => by simp_all [tbeq]
  | .enum a, .enum b, h => by simp_all [tbeq]
  | .memberPointer c m, .memberPointer c' m', h => by
    simp only [tbeq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, qbeq_eq m m' h.2]
  | .fundamental _, .pointer _, h | .fundamental _, .reference .., h | .fundamental _, .array .., h
  | .fundamental _, .function .., h | .fundamental _, .class_ _, h | .fundamental _, .enum _, h
  | .fundamental _, .memberPointer .., h => by simp [tbeq] at h
  | .pointer _, .fundamental _, h | .pointer _, .reference .., h | .pointer _, .array .., h
  | .pointer _, .function .., h | .pointer _, .class_ _, h | .pointer _, .enum _, h
  | .pointer _, .memberPointer .., h => by simp [tbeq] at h
  | .reference .., .fundamental _, h | .reference .., .pointer _, h | .reference .., .array .., h
  | .reference .., .function .., h | .reference .., .class_ _, h | .reference .., .enum _, h
  | .reference .., .memberPointer .., h => by simp [tbeq] at h
  | .array .., .fundamental _, h | .array .., .pointer _, h | .array .., .reference .., h
  | .array .., .function .., h | .array .., .class_ _, h | .array .., .enum _, h
  | .array .., .memberPointer .., h => by simp [tbeq] at h
  | .function .., .fundamental _, h | .function .., .pointer _, h | .function .., .reference .., h
  | .function .., .array .., h | .function .., .class_ _, h | .function .., .enum _, h
  | .function .., .memberPointer .., h => by simp [tbeq] at h
  | .class_ _, .fundamental _, h | .class_ _, .pointer _, h | .class_ _, .reference .., h
  | .class_ _, .array .., h | .class_ _, .function .., h | .class_ _, .enum _, h
  | .class_ _, .memberPointer .., h => by simp [tbeq] at h
  | .enum _, .fundamental _, h | .enum _, .pointer _, h | .enum _, .reference .., h
  | .enum _, .array .., h | .enum _, .function .., h | .enum _, .class_ _, h
  | .enum _, .memberPointer .., h => by simp [tbeq] at h
  | .memberPointer .., .fundamental _, h | .memberPointer .., .pointer _, h | .memberPointer .., .reference .., h
  | .memberPointer .., .array .., h | .memberPointer .., .function .., h | .memberPointer .., .class_ _, h
  | .memberPointer .., .enum _, h => by simp [tbeq] at h
/-- [basic.types.general]: `lbeq` is sound. -/
theorem lbeq_eq : ∀ a b, lbeq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [lbeq, Bool.and_eq_true] at h; rw [qbeq_eq a b h.1, lbeq_eq as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [lbeq] at h
end

mutual
/-- `qbeq` is complete: every type is the same as itself ([meta.rel] `is_same`). -/
theorem qbeq_refl : ∀ a, qbeq a a = true
  | .mk c t => by simp [qbeq, tbeq_refl t]
/-- [basic.types.general]: `tbeq` is reflexive. -/
theorem tbeq_refl : ∀ a, tbeq a a = true
  | .fundamental a => by simp [tbeq]
  | .pointer a => by simp [tbeq, qbeq_refl a]
  | .reference k a => by simp [tbeq, qbeq_refl a]
  | .array a n => by simp [tbeq, qbeq_refl a]
  | .function r ps v c rq ne => by simp [tbeq, qbeq_refl r, lbeq_refl ps]
  | .class_ a => by simp [tbeq]
  | .enum a => by simp [tbeq]
  | .memberPointer c m => by simp [tbeq, qbeq_refl m]
/-- [basic.types.general]: `lbeq` is reflexive. -/
theorem lbeq_refl : ∀ a, lbeq a a = true
  | [] => rfl
  | a :: as => by simp [lbeq, qbeq_refl a, lbeq_refl as]
end

/-- [meta.rel] `is_same_v<T, U>` is decidable: type identity of `QualType`. -/
instance : DecidableEq QualType := fun a b =>
  if h : qbeq a b = true then isTrue (qbeq_eq a b h)
  else isFalse (fun e => h (e ▸ qbeq_refl a))

/-- [meta.rel] `is_same_v<T, U>` on bare types. -/
instance : DecidableEq CppType := fun a b =>
  if h : tbeq a b = true then isTrue (tbeq_eq a b h)
  else isFalse (fun e => h (e ▸ tbeq_refl a))

/-! ## Type transformations ([meta.trans]) -/

/-- [meta.trans.cv] `remove_cv_t<T>`. -/
def removeCV (q : QualType) : QualType := q.removeCV

/-- [meta.trans.ref] `remove_reference_t<T>`. -/
def removeRef (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => r
  | _ => q

/-- [meta.trans.other] `remove_cvref_t<T>`. -/
def removeCVRef (q : QualType) : QualType := removeCV (removeRef q)

/-- [defns.referenceable]: [defns.referenceable]: an object type, a function type without
cv-qualifiers or ref-qualifier, or a reference type. -/
def isReferenceable (q : QualType) : Bool :=
  match q.ty with
  | .fundamental .void => false
  | .function _ _ _ cv ref _ => cv == CV.none && ref.isNone
  | _ => true

/-- [meta.trans.ref] `add_lvalue_reference_t<T>`, with the reference
collapsing of [dcl.ref]/6. -/
def addLRef (q : QualType) : QualType :=
  if isReferenceable q then
    match q.ty with
    | .reference _ r => .unqual (.reference .lvalue r)
    | _ => .unqual (.reference .lvalue q)
  else q

/-- [meta.trans.ref] `add_rvalue_reference_t<T>`, with the reference
collapsing of [dcl.ref]/6. -/
def addRRef (q : QualType) : QualType :=
  if isReferenceable q then
    match q.ty with
    | .reference _ _ => q
    | _ => .unqual (.reference .rvalue q)
  else q

/-- [meta.trans.cv] `add_const_t<T>`: no effect on reference and function
types. -/
def addConst (q : QualType) : QualType :=
  if q.ty.isReference || q.ty.isFunction then q else q.addCV CV.c

/-- `const T&` as written in the synopses of [expected.object.general]. -/
def constLRef (q : QualType) : QualType := addLRef (addConst q)

/-- [meta.trans.cv]: `remove_cv_t` is idempotent. -/
theorem removeCV_idem (q : QualType) : removeCV (removeCV q) = removeCV q := by
  cases q; rfl

/-- [meta.unary.cat] `is_void_v<T>`: `T` is *cv* `void`. -/
def isVoid (q : QualType) : Bool := q.ty.isVoid

/-- "`T` is *cv* `bool`" as used in [expected.object.cons]/18 and /23. -/
def isCvBool (q : QualType) : Bool :=
  match q.ty with
  | .fundamental .bool => true
  | _ => false

/-- The cv-ref qualification of the object expression a member function is
called on: the four overload flavours `&`, `const &`, `&&`, `const &&` that
[expected.object.obs] and [expected.object.monadic] specify in pairs. -/
inductive ObjectRef where
  | lref | constLref | rref | constRref
  deriving Repr, DecidableEq, Inhabited

namespace ObjectRef

/-- [expected.object.obs]: Whether the overload is for rvalue object expressions (`&&`,
`const &&`), i.e. the member is accessed through `std::move`. -/
def isRvalue : ObjectRef → Bool
  | rref | constRref => true
  | _ => false

/-- [expected.object.obs]: Whether the overload is `const`-qualified. -/
def isConst : ObjectRef → Bool
  | constLref | constRref => true
  | _ => false

/-- The type `decltype((m))` (lvalue overloads) or `decltype(std::move(m))`
(rvalue overloads) of a member `m` of declared type `M` inside a member
function with this qualification; e.g. `decltype(error())` and
`decltype(std::move(error()))` in [expected.object.monadic]/2 and /6. -/
def apply (r : ObjectRef) (M : QualType) : QualType :=
  match r with
  | lref => addLRef M
  | constLref => addLRef (addConst M)
  | rref => addRRef M
  | constRref => addRRef (addConst M)

/-- [basic.lval]: value category of the member access for this overload. -/
def category (r : ObjectRef) : ValueCategory :=
  if r.isRvalue then .xvalue else .lvalue

end ObjectRef

/-! ## Class types the specification refers to -/

/-- What a class type is, as far as [expected.expected] needs to know:
a specialization of `expected` ([expected.expected]), of `unexpected`
([expected.unexpected]), of `initializer_list` ([support.initlist]), the tag
types `in_place_t` ([utility.inplace]) and `unexpect_t` ([expected.syn]), or
anything else. -/
inductive ClassKind where
  | expected (T E : QualType)
  | unexpected (E : QualType)
  | initializerList (U : QualType)
  | inPlaceT
  | unexpectT
  | other
  deriving DecidableEq

/-- The parts of the translation environment that the specification of
`expected` is parameterized on. Each field is owned by another subclause:
`classify`/`expectedId`/`unexpectedId`/`initializerListId` by [temp.spec]
(naming specializations), `isComplete` by [basic.types.general],
`constructible`… by [meta.unary.prop], `convertible` by [meta.rel],
`cpp17Destructible` by [utility.arg.requirements] (Table
[tab:cpp17.destructible]), `swappable` by [swappable.requirements],
`eqComparable` is "the expression `a == b` is well-formed and its result is
convertible to `bool`" ([expr.eq], [conv]), `invokeResult` by [meta.trans.other]
(`invoke_result_t`), `initFromInvoke` is "the declaration
`U u(invoke(f, args...));` is well-formed" ([dcl.init], [func.invoke]). -/
structure TypeEnv where
  /-- What the class with a given identity is. -/
  classify : EntityId → ClassKind
  /-- Identity of the class `expected<T, E>`. -/
  expectedId : QualType → QualType → EntityId
  /-- Identity of the class `unexpected<E>`. -/
  unexpectedId : QualType → EntityId
  /-- Identity of the class `initializer_list<U>`. -/
  initializerListId : QualType → EntityId
  /-- The type is complete ([basic.types.general]/5). -/
  isComplete : QualType → Bool
  /-- `is_constructible_v<T, Args...>`. -/
  constructible : QualType → List QualType → Bool
  /-- `is_nothrow_constructible_v<T, Args...>`. -/
  nothrowConstructible : QualType → List QualType → Bool
  /-- `is_trivially_constructible_v<T, Args...>`. -/
  triviallyConstructible : QualType → List QualType → Bool
  /-- `is_assignable_v<T, U>`. -/
  assignable : QualType → QualType → Bool
  /-- `is_nothrow_assignable_v<T, U>`. -/
  nothrowAssignable : QualType → QualType → Bool
  /-- `is_trivially_assignable_v<T, U>`. -/
  triviallyAssignable : QualType → QualType → Bool
  /-- `is_convertible_v<From, To>`. -/
  convertible : QualType → QualType → Bool
  /-- `is_trivially_destructible_v<T>`. -/
  triviallyDestructible : QualType → Bool
  /-- The type meets the *Cpp17Destructible* requirements. -/
  cpp17Destructible : QualType → Bool
  /-- `is_swappable_v<T>`. -/
  swappable : QualType → Bool
  /-- `is_nothrow_swappable_v<T>`. -/
  nothrowSwappable : QualType → Bool
  /-- For glvalue types `A`, `B`: `declval<A>() == declval<B>()` is
  well-formed and its result is convertible to `bool`. -/
  eqComparable : QualType → QualType → Bool
  /-- `invoke_result_t<F, Args...>`, if `F` is invocable with `Args...`. -/
  invokeResult : QualType → List QualType → Option QualType
  /-- `U u(invoke(declval<F>(), declval<Args>()...));` is well-formed. -/
  initFromInvoke : (U F : QualType) → List QualType → Bool

namespace TypeEnv

/-- The consistency conditions that [meta.unary.prop], [meta.rel] and
[temp.spec] impose on an environment: nothrow/trivial variants imply the plain
trait, and the names of specializations decode to what they name. -/
structure Lawful (env : TypeEnv) : Prop where
  nothrow_constructible : ∀ T A, env.nothrowConstructible T A = true → env.constructible T A = true
  trivially_constructible : ∀ T A, env.triviallyConstructible T A = true → env.constructible T A = true
  nothrow_assignable : ∀ T U, env.nothrowAssignable T U = true → env.assignable T U = true
  trivially_assignable : ∀ T U, env.triviallyAssignable T U = true → env.assignable T U = true
  nothrow_swappable : ∀ T, env.nothrowSwappable T = true → env.swappable T = true
  classify_expected : ∀ T E, env.classify (env.expectedId T E) = .expected T E
  classify_unexpected : ∀ E, env.classify (env.unexpectedId E) = .unexpected E
  classify_initializerList : ∀ U, env.classify (env.initializerListId U) = .initializerList U

variable (env : TypeEnv)

/-- The type `expected<T, E>` ([expected.object.general] synopsis). -/
def expectedTy (T E : QualType) : QualType := .unqual (.class_ (env.expectedId T E))

/-- The type `unexpected<E>`; the member typedef `unexpected_type` of
[expected.object.general] and [expected.void.general]. -/
def unexpectedTy (E : QualType) : QualType := .unqual (.class_ (env.unexpectedId E))

/-- [support.initlist]: The type `initializer_list<U>` ([initializer.list.syn]). -/
def initializerListTy (U : QualType) : QualType := .unqual (.class_ (env.initializerListId U))

/-- [expected.object.cons]/23: The kind of a (possibly cv-qualified) type, `other` for non-class types. -/
def kindOf (q : QualType) : ClassKind :=
  match q.ty with
  | .class_ id => env.classify id
  | _ => .other

/-- [expected.object.cons]/23: "is a specialization of `expected`"; yields the template arguments. -/
def asExpected (q : QualType) : Option (QualType × QualType) :=
  match env.kindOf q with
  | .expected T E => some (T, E)
  | _ => none

/-- [expected.object.cons]/23: "is a specialization of `expected`". -/
def isExpectedSpec (q : QualType) : Bool := (env.asExpected q).isSome

/-- [expected.un.general]/2: "is a specialization of `unexpected`". -/
def isUnexpectedSpec (q : QualType) : Bool :=
  match env.kindOf q with
  | .unexpected _ => true
  | _ => false

/-- [expected.object.general]/2: The type is (possibly cv-qualified) `in_place_t`. -/
def isInPlaceT (q : QualType) : Bool := env.kindOf q == .inPlaceT

/-- [expected.object.general]/2: The type is (possibly cv-qualified) `unexpect_t`. -/
def isUnexpectT (q : QualType) : Bool := env.kindOf q == .unexpectT

/-- [meta.unary.prop] `is_default_constructible_v<T>`:
`is_constructible_v<T>`. -/
def defaultConstructible (T : QualType) : Bool := env.constructible T []

/-- [meta.unary.prop] `is_copy_constructible_v<T>`: for a referenceable `T`,
`is_constructible_v<T, const T&>`, otherwise `false`. -/
def copyConstructible (T : QualType) : Bool :=
  isReferenceable T && env.constructible T [constLRef T]

/-- [meta.unary.prop] `is_move_constructible_v<T>`: for a referenceable `T`,
`is_constructible_v<T, T&&>`, otherwise `false`. -/
def moveConstructible (T : QualType) : Bool :=
  isReferenceable T && env.constructible T [addRRef T]

/-- [meta.unary.prop] `is_nothrow_move_constructible_v<T>`. -/
def nothrowMoveConstructible (T : QualType) : Bool :=
  isReferenceable T && env.nothrowConstructible T [addRRef T]

/-- [meta.unary.prop] `is_trivially_copy_constructible_v<T>`. -/
def triviallyCopyConstructible (T : QualType) : Bool :=
  isReferenceable T && env.triviallyConstructible T [constLRef T]

/-- [meta.unary.prop] `is_trivially_move_constructible_v<T>`. -/
def triviallyMoveConstructible (T : QualType) : Bool :=
  isReferenceable T && env.triviallyConstructible T [addRRef T]

/-- [meta.unary.prop] `is_copy_assignable_v<T>`: for a referenceable `T`,
`is_assignable_v<T&, const T&>`, otherwise `false`. -/
def copyAssignable (T : QualType) : Bool :=
  isReferenceable T && env.assignable (addLRef T) (constLRef T)

/-- [meta.unary.prop] `is_move_assignable_v<T>`: for a referenceable `T`,
`is_assignable_v<T&, T&&>`, otherwise `false`. -/
def moveAssignable (T : QualType) : Bool :=
  isReferenceable T && env.assignable (addLRef T) (addRRef T)

/-- [meta.unary.prop] `is_nothrow_move_assignable_v<T>`. -/
def nothrowMoveAssignable (T : QualType) : Bool :=
  isReferenceable T && env.nothrowAssignable (addLRef T) (addRRef T)

/-- [meta.unary.prop] `is_trivially_copy_assignable_v<T>`. -/
def triviallyCopyAssignable (T : QualType) : Bool :=
  isReferenceable T && env.triviallyAssignable (addLRef T) (constLRef T)

/-- [meta.unary.prop] `is_trivially_move_assignable_v<T>`. -/
def triviallyMoveAssignable (T : QualType) : Bool :=
  isReferenceable T && env.triviallyAssignable (addLRef T) (addRRef T)

/-- [meta.unary.prop]: in a lawful environment
`is_nothrow_move_constructible_v<T>` implies `is_move_constructible_v<T>`. -/
theorem moveConstructible_of_nothrow {env : TypeEnv} (h : env.Lawful) (T : QualType)
    (hn : env.nothrowMoveConstructible T = true) : env.moveConstructible T = true := by
  simp only [nothrowMoveConstructible, moveConstructible, Bool.and_eq_true] at *
  exact ⟨hn.1, h.nothrow_constructible _ _ hn.2⟩

/-- [optional.ctor]/1 exposition-only *converts-from-any-cvref*`<T, W>`
(used by [expected.object.cons]/1): the disjunction of
`is_constructible_v<T, W&>`, `is_constructible_v<T, W>`,
`is_constructible_v<T, const W&>`, `is_constructible_v<T, const W>`,
`is_convertible_v<W&, T>`, `is_convertible_v<W, T>`,
`is_convertible_v<const W&, T>` and `is_convertible_v<const W, T>`. -/
def convertsFromAnyCvref (T W : QualType) : Bool :=
  env.constructible T [addLRef W] || env.constructible T [W] ||
  env.constructible T [constLRef W] || env.constructible T [addConst W] ||
  env.convertible (addLRef W) T || env.convertible W T ||
  env.convertible (constLRef W) T || env.convertible (addConst W) T

/-- [expected.un.general]/2: a valid template argument for `unexpected` is
an object type that is not an array type, not a specialization of
`unexpected`, and not cv-qualified. -/
def validUnexpectedArg (E : QualType) : Bool :=
  E.ty.isObjectType && !E.ty.isArray && !env.isUnexpectedSpec E && E.cv == CV.none

/-- [expected.object.general]/2: `T` is a *valid value type for `expected`*
if `remove_cv_t<T>` is `void` or a complete non-array object type that is not
`in_place_t`, `unexpect_t`, or a specialization of `unexpected`. -/
def validValueType (T : QualType) : Bool :=
  let U := removeCV T
  isVoid U ||
    (env.isComplete U && U.ty.isObjectType && !U.ty.isArray &&
      !env.isInPlaceT U && !env.isUnexpectT U && !env.isUnexpectedSpec U)

end TypeEnv

/-! ## A small concrete environment for the checks -/

namespace Toy

/-- [expected.object.general]/2 (checks): `int`. -/
def int : QualType := .unqual (.fundamental .int)
/-- [expected.object.general]/2 (checks): `long`. -/
def long : QualType := .unqual (.fundamental .long)
/-- [expected.object.general]/2 (checks): `bool`. -/
def bool : QualType := .unqual (.fundamental .bool)
/-- [expected.object.general]/2 (checks): `void`. -/
def void : QualType := .unqual (.fundamental .void)
/-- [expected.object.general]/2 (checks): `const int`. -/
def constInt : QualType := .mk CV.c (.fundamental .int)

/-- [expected.object.general]/2 (checks): Registry of the class types of the toy environment: `in_place_t`,
`unexpect_t`, `unexpected<long>`, `expected<int, long>`,
`expected<long, long>`, `expected<void, long>`, `unexpected<int>`. -/
def registry : List (Nat × ClassKind) :=
  [(0, .inPlaceT), (1, .unexpectT), (2, .unexpected long), (3, .expected int long),
   (4, .expected long long), (5, .expected void long), (6, .unexpected int)]

/-- [expected.object.general]/2 (checks): Identity in the toy registry of the class of a given kind. -/
def idOf (k : ClassKind) : EntityId :=
  match registry.find? (fun p => p.2 == k) with
  | some p => ⟨p.1⟩
  | none => ⟨1000⟩

/-- [expected.object.general]/2 (checks): Arithmetic non-reference type, ignoring cv-qualification. -/
def isArith (q : QualType) : Bool := q.ty.isArithmetic

/-- [expected.object.general]/2 (checks): Toy `is_constructible_v`: arithmetic types are constructible from nothing
or from one argument of (reference to) arithmetic type; class types of the
registry from one argument of (reference to) the same class type. -/
def constructible (T : QualType) (args : List QualType) : Bool :=
  if isArith T then
    match args with
    | [] => true
    | [a] => isArith (removeCVRef a)
    | _ => false
  else if T.ty.isClass then
    match args with
    | [a] => removeCVRef a == removeCV T
    | _ => false
  else false

/-- [expected.object.general]/2 (checks): Toy `is_assignable_v`: the target is an lvalue reference to a non-const
arithmetic (resp. class) type and the source is arithmetic (resp. the same
class). -/
def assignable (T U : QualType) : Bool :=
  match T.ty with
  | .reference .lvalue r =>
      !r.cv.const && ((isArith r && isArith (removeCVRef U)) ||
        (r.ty.isClass && removeCVRef U == removeCV r))
  | _ => false

/-- [expected.object.general]/2 (checks): The toy environment: arithmetic types behave as in C++ (trivial,
non-throwing operations), registry classes are copyable. -/
def env : TypeEnv where
  classify id := (registry.lookup id.id).getD .other
  expectedId T E := idOf (.expected T E)
  unexpectedId E := idOf (.unexpected E)
  initializerListId U := idOf (.initializerList U)
  isComplete q := !isVoid q
  constructible := constructible
  nothrowConstructible := constructible
  triviallyConstructible T args := isArith T && constructible T args
  assignable := assignable
  nothrowAssignable := assignable
  triviallyAssignable T U := isArith (removeCVRef T) && assignable T U
  convertible From To := constructible To [From]
  triviallyDestructible q := isArith q
  cpp17Destructible q := q.ty.isObjectType
  swappable q := isArith q && !q.cv.const
  nothrowSwappable q := isArith q && !q.cv.const
  eqComparable A B := isArith (removeCVRef A) && isArith (removeCVRef B)
  invokeResult _ _ := none
  initFromInvoke _ _ _ := false

end Toy

/-! ### Checks of the transformations and of [expected.object.general]/2 -/

#guard addLRef (addLRef Toy.int) == addLRef Toy.int
#guard addRRef (addLRef Toy.int) == addLRef Toy.int
#guard addLRef (addRRef Toy.int) == addLRef Toy.int
#guard addLRef Toy.void == Toy.void
#guard removeCVRef (constLRef Toy.int) == Toy.int
#guard ObjectRef.constRref.apply Toy.int == addRRef Toy.constInt
#guard Toy.env.validValueType Toy.int
#guard Toy.env.validValueType Toy.constInt
#guard Toy.env.validValueType Toy.void
#guard Toy.env.validValueType (.mk CV.cv (.fundamental .void))
#guard !Toy.env.validValueType (.unqual (.array Toy.int (some 3)))
#guard !Toy.env.validValueType (addLRef Toy.int)
#guard !Toy.env.validValueType (.unqual (.class_ ⟨0⟩))
#guard !Toy.env.validValueType (.unqual (.class_ ⟨1⟩))
#guard !Toy.env.validValueType (Toy.env.unexpectedTy Toy.long)
#guard Toy.env.validValueType (Toy.env.expectedTy Toy.int Toy.long)
#guard Toy.env.validUnexpectedArg Toy.long
#guard !Toy.env.validUnexpectedArg Toy.constInt
#guard !Toy.env.validUnexpectedArg Toy.void
#guard !Toy.env.validUnexpectedArg (Toy.env.unexpectedTy Toy.long)
#guard !Toy.env.validUnexpectedArg (.unqual (.array Toy.int none))
#guard Toy.env.copyConstructible Toy.int && Toy.env.nothrowMoveConstructible Toy.int
#guard Toy.env.copyAssignable Toy.int && !Toy.env.copyAssignable Toy.constInt
#guard !Toy.env.copyConstructible Toy.void

end CppStd.Utilities.Part05
