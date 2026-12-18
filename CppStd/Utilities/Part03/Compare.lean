import CppStd.Utilities.Part03.Ref

/-!
# [optional.nullopt], [optional.bad.access], [optional.relops],
# [optional.nullops], [optional.comp.with.t], [optional.specalg],
# [optional.hash]
-/

namespace CppStd.Utilities.Part03

variable {ε α β κ : Type}

/-! ## [optional.nullopt] -/

/-- [optional.nullopt]/1: `nullopt_t` is an empty class type used as a
unique type to indicate the state of not containing a value; its only
value of interest is the constant `nullopt`. -/
inductive NulloptT where
  /-- `inline constexpr nullopt_t nullopt(unspecified);` -/
  | nullopt
  deriving Repr, DecidableEq

/-- [optional.nullopt]/1: `nullopt_t` is an empty class: all its values are
indistinguishable. -/
theorem NulloptT.unique (a b : NulloptT) : a = b := by cases a; cases b; rfl

/-- [optional.nullopt]/2: `nullopt_t` models
`three_way_comparable<strong_ordering>`; being empty, any two values compare
equal. -/
instance : Ord NulloptT := ⟨fun _ _ => .eq⟩

/-- [optional.nullopt]/1: "`optional<T>` has a constructor with `nullopt_t`
as a single argument; this indicates that an optional object not containing
a value shall be constructed." -/
def nulloptCtor (_ : NulloptT) : Outcome ε Unit (Optional α) := ⟨[], (), .ok none⟩

/-- [optional.nullopt]/1, [optional.ctor]/1: the constructed object does not
contain a value, and no contained value is initialized. -/
theorem nulloptCtor_ensures (n : NulloptT) :
    (nulloptCtor (ε := ε) (α := α) n).returned = some none ∧
    (nulloptCtor (ε := ε) (α := α) n).calls = [] := ⟨rfl, rfl⟩

/-- [optional.nullopt]/1: for `optional<T&>`, `optional(nullopt_t) noexcept :
optional() {}`. -/
def refNulloptCtor {Addr : Type} (_ : NulloptT) : OptionalRef Addr := refDefaultCtor

/-- The class properties of a type that [optional.nullopt]/2 speaks of. -/
structure ClassShape where
  /-- Is an empty class ([class.prop]). -/
  empty : Bool
  /-- Has a default constructor ([class.default.ctor]). -/
  defaultCtor : Bool
  /-- Has an initializer-list constructor ([dcl.init.list]). -/
  initListCtor : Bool
  /-- Is an aggregate ([dcl.init.aggr]). -/
  aggregate : Bool
  /-- Models `copyable` ([concepts.object]). -/
  copyable : Bool
  /-- Models `three_way_comparable<strong_ordering>` ([cmp.concept]). -/
  threeWayComparableStrong : Bool
  deriving Repr, DecidableEq

/-- [optional.nullopt]/1–2: `nullopt_t` is an empty class type; it "does not
have a default constructor or an initializer-list constructor, and is not an
aggregate"; it models `copyable` and
`three_way_comparable<strong_ordering>`. -/
def nulloptTShape : ClassShape :=
  { empty := true, defaultCtor := false, initListCtor := false, aggregate := false
    copyable := true, threeWayComparableStrong := true }

/-- Whether an object of a class with the given shape can be
list-initialized from `{}` ([dcl.init.list]/3: aggregate initialization,
value-initialization through a default constructor, or an initializer-list
constructor). -/
def ClassShape.initFromEmptyBraces (s : ClassShape) : Conformance :=
  if s.aggregate || s.defaultCtor || s.initListCtor then .wellFormed else .illFormed

/-- [optional.nullopt]/2 (purpose of the rule): `nullopt_t` cannot be
initialized from `{}`, so `opt = {}` unambiguously selects the
`optional` assignment. -/
theorem nullopt_not_from_empty_braces : nulloptTShape.initFromEmptyBraces = .illFormed := rfl

/-- [optional.nullopt] (itemdecl): `struct nullopt_t{see below};
inline constexpr nullopt_t nullopt(unspecified);` — the constructor
argument used to initialize `nullopt` is unspecified. -/
def nulloptInitializerBehavior : BehaviorClass := .unspecified

/-! ## [optional.bad.access] -/

/-- [optional.bad.access] (class synopsis): `class bad_optional_access :
public exception`. -/
def badOptionalAccessBases (E : Env) : List EntityId := [E.exceptionId]

/-- [optional.bad.access]/2: the implementation's choice of the value
returned by `bad_optional_access::what()`: an implementation-defined NTBS
which during constant evaluation is encoded with the ordinary literal
encoding ([lex.ccon]). `ordinaryEncodable` is the set of characters
representable in that encoding. -/
structure BadOptionalAccessImpl (ordinaryEncodable : Char → Bool) where
  /-- The characters of the string, without the terminating null. -/
  what : List Char
  /-- It is a null-terminated byte string: no embedded null character
  ([defns.ntbs]). -/
  ntbs : ∀ c ∈ what, c ≠ '\x00'
  /-- It is encodable in the ordinary literal encoding. -/
  encodable : ∀ c ∈ what, ordinaryEncodable c = true

/-- [optional.bad.access]/2: `what()` returns the implementation's string;
it does not depend on the (stateless) exception object. -/
def BadOptionalAccess.what {enc : Char → Bool} (I : BadOptionalAccessImpl enc)
    (_ : BadOptionalAccess) : List Char := I.what

/-- [optional.bad.access]/2: the return value of `what` is
implementation-defined. -/
def badOptionalAccessWhatBehavior : BehaviorClass := .implementationDefined

/-- [optional.bad.access] (synopsis): `constexpr const char* what() const
noexcept override;`. -/
def badOptionalAccessWhatDecl : Decl := { noexcept := true, constexpr := true }

/-- [optional.bad.access]/1: `bad_optional_access` is "the type of objects
thrown as exceptions to report the situation where an attempt is made to
access the value of an optional object that does not contain a value":
`value()` throws it in exactly that situation, and nothing else. -/
theorem badOptionalAccess_reports (o : Optional α) :
    (∃ e, value o = .error e) ↔ hasValue o = false := by
  cases o <;> simp [value] <;> exact ⟨.mk, trivial⟩

/-- [optional.bad.access]/1, for `optional<T&>`. -/
theorem badOptionalAccess_reports_ref {Addr : Type} (o : OptionalRef Addr) :
    (∃ e, o.value = .error e) ↔ o.hasValue = false := by
  cases o with
  | mk v => cases v <;> simp [OptionalRef.value, OptionalRef.hasValue] <;> exact ⟨.mk, trivial⟩

/-- An admissible implementation choice exists (e.g. the string
`"bad optional access"` when every character is encodable). -/
def BadOptionalAccessImpl.example : BadOptionalAccessImpl (fun _ => true) :=
  { what := "bad optional access".toList
    ntbs := by decide
    encodable := by intros; rfl }

/-! ## [optional.relops] -/

/-- The meaning of each relational operator on a three-way comparison
result ([expr.rel], [expr.eq], [class.compare.secondary]). -/
def RelOp.ofOrdering : RelOp → Ordering → Bool
  | .eq, o => o == .eq
  | .ne, o => o != .eq
  | .lt, o => o == .lt
  | .gt, o => o == .gt
  | .le, o => o != .gt
  | .ge, o => o != .lt

/-- [optional.relops]/2, /5, /8, /11, /14, /17 *Returns*, operator by
operator, as worded in the draft. `cmp a b` is the value of `*x op *y`
converted to `bool`. -/
def relop (op : RelOp) (cmp : α → β → Bool) (x : Optional α) (y : Optional β) : Bool :=
  match op with
  | .eq =>
    -- "If x.has_value() != y.has_value(), false; otherwise if
    -- x.has_value() == false, true; otherwise *x == *y."
    if hasValue x != hasValue y then false
    else match x, y with
      | some a, some b => cmp a b
      | _, _ => true
  | .ne =>
    if hasValue x != hasValue y then true
    else match x, y with
      | some a, some b => cmp a b
      | _, _ => false
  | .lt =>
    -- "If !y, false; otherwise, if !x, true; otherwise *x < *y."
    match y, x with
    | none, _ => false
    | some _, none => true
    | some b, some a => cmp a b
  | .gt =>
    -- "If !x, false; otherwise, if !y, true; otherwise *x > *y."
    match x, y with
    | none, _ => false
    | some _, none => true
    | some a, some b => cmp a b
  | .le =>
    -- "If !x, true; otherwise, if !y, false; otherwise *x <= *y."
    match x, y with
    | none, _ => true
    | some _, none => false
    | some a, some b => cmp a b
  | .ge =>
    -- "If !y, true; otherwise, if !x, false; otherwise *x >= *y."
    match y, x with
    | none, _ => true
    | some _, none => false
    | some b, some a => cmp a b

/-- [optional.relops]/2–17: uniformly, two engaged optionals compare as
their contained values; otherwise the operators compare `has_value()` as
`bool`s (`false < true`): an empty optional is less than any engaged one and
equal to another empty one. -/
theorem relop_eq (op : RelOp) (cmp : α → β → Bool) (x : Optional α) (y : Optional β) :
    relop op cmp x y =
      match x, y with
      | some a, some b => cmp a b
      | _, _ => op.ofOrdering (compare (hasValue x) (hasValue y)) := by
  cases op <;> cases x <;> cases y <;> rfl

/-- [optional.relops]/2: for a contained type with decidable equality,
`operator==` with `*x == *y` being equality is equality of optionals. -/
theorem relop_eq_iff [DecidableEq α] (x y : Optional α) :
    relop .eq (fun a b => decide (a = b)) x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [relop]

/-- [optional.relops]/2, /5: if `*x != *y` is the negation of `*x == *y`,
`operator!=` is the negation of `operator==`. -/
theorem relop_ne_not_eq (eq : α → β → Bool) (x : Optional α) (y : Optional β) :
    relop .ne (fun a b => !eq a b) x y = !relop .eq eq x y := by
  cases x <;> cases y <;> rfl

/-- [optional.relops]/8, /11: `x > y` is `y < x` when the element
comparisons are so related. -/
theorem relop_gt_flip (lt : β → α → Bool) (x : Optional α) (y : Optional β) :
    relop .gt (fun a b => lt b a) x y = relop .lt lt y x := by
  cases x <;> cases y <;> rfl

/-- [optional.relops]/11, /14: `x <= y` is `!(x > y)` when the element
comparisons are so related. -/
theorem relop_le_not_gt (gt : α → β → Bool) (x : Optional α) (y : Optional β) :
    relop .le (fun a b => !gt a b) x y = !relop .gt gt x y := by
  cases x <;> cases y <;> rfl

/-- [optional.relops]/8, /17: `x >= y` is `!(x < y)` when the element
comparisons are so related. -/
theorem relop_ge_not_lt (lt : α → β → Bool) (x : Optional α) (y : Optional β) :
    relop .ge (fun a b => !lt a b) x y = !relop .lt lt x y := by
  cases x <;> cases y <;> rfl

/-- [optional.relops]/8: `operator<` is irreflexive when `<` on `T` is. -/
theorem relop_lt_irrefl (lt : α → α → Bool) (h : ∀ a, lt a a = false) (x : Optional α) :
    relop .lt lt x x = false := by
  cases x <;> simp [relop, h]

/-- [optional.relops]/8: `operator<` is transitive when `<` on `T` is. -/
theorem relop_lt_trans (lt : α → α → Bool)
    (h : ∀ a b c, lt a b = true → lt b c = true → lt a c = true) (x y z : Optional α)
    (hxy : relop .lt lt x y = true) (hyz : relop .lt lt y z = true) :
    relop .lt lt x z = true := by
  cases x <;> cases y <;> cases z <;> simp_all [relop]
  exact h _ _ _ hxy hyz

/-- [optional.relops]/8: the empty optional is the least element. -/
theorem relop_lt_none (lt : α → α → Bool) (y : Optional α) :
    relop .lt lt none y = hasValue y := by
  cases y <;> rfl

/-- [optional.relops]/1, /3, /4, /6, …, /18: `template<class T, class U>
constexpr bool operator@(const optional<T>&, const optional<U>&)`.
*Constraints*: the expression `*x @ *y` is well-formed and its result is
convertible to `bool`. *Remarks*: specializations for which `*x @ *y` is a
core constant expression are constexpr functions. -/
def relopDecl (E : Env) (op : RelOp) (T U : QualType) : Decl :=
  { participates := E.relExprBool op (lref (addConst T)) (lref (addConst U))
    constexpr := E.relExprConstant op (lref (addConst T)) (lref (addConst U)) }

/-- [optional.relops]/19 *Returns*: `operator<=>`: if `x && y`,
`*x <=> *y`; otherwise `x.has_value() <=> y.has_value()`. `κ` is
`compare_three_way_result_t<T, U>`; `ofStrong` is the implicit conversion of
`strong_ordering` (the type of `bool <=> bool`) to it ([cmp.strongord]). -/
def spaceship (ofStrong : Ordering → κ) (cmp : α → β → κ) (x : Optional α) (y : Optional β) : κ :=
  match x, y with
  | some a, some b => cmp a b
  | _, _ => ofStrong (compare (hasValue x) (hasValue y))

/-- [optional.relops]/19: an empty optional is less than an engaged one and
equivalent to another empty one. -/
theorem spaceship_none (cmp : α → β → Ordering) (b : β) (a : α) :
    spaceship id cmp none (some b) = .lt ∧
    spaceship id cmp (some a) (none : Optional β) = .gt ∧
    spaceship id cmp (none : Optional α) (none : Optional β) = .eq := ⟨rfl, rfl, rfl⟩

/-- [optional.relops]/8, /19: `operator<` synthesized from the element `<=>`
agrees with `operator<=>` of the optionals — the relational operators and
`<=>` define the same order. -/
theorem relop_of_spaceship (op : RelOp) (cmp : α → β → Ordering) (x : Optional α)
    (y : Optional β) :
    relop op (fun a b => op.ofOrdering (cmp a b)) x y = op.ofOrdering (spaceship id cmp x y) := by
  rw [relop_eq]
  cases x <;> cases y <;> rfl

/-- [optional.relops]/19–20: `template<class T, three_way_comparable_with<T>
U> constexpr compare_three_way_result_t<T, U> operator<=>(const
optional<T>&, const optional<U>&)`; constexpr when `*x <=> *y` is a core
constant expression. -/
def spaceshipDecl (E : Env) (T U : QualType) : Decl :=
  { participates := E.threeWayComparableWith U T
    constexpr := E.spaceshipConstant (lref (addConst T)) (lref (addConst U)) }

/-- [optional.relops]/19 (itemdecl): the return type
`compare_three_way_result_t<T, U>`. -/
def spaceshipResultType (E : Env) (T U : QualType) : Option QualType :=
  E.compareThreeWayResult T U

/-! ## [optional.nullops] -/

/-- [optional.nullops]/1: `operator==(const optional<T>& x, nullopt_t)
noexcept`. *Returns*: `!x`. -/
def eqNullopt (x : Optional α) (_ : NulloptT) : Bool := !toBool x

/-- [optional.nullops]/2: `operator<=>(const optional<T>& x, nullopt_t)
noexcept`. *Returns*: `x.has_value() <=> false`. -/
def spaceshipNullopt (x : Optional α) (_ : NulloptT) : Ordering := compare (hasValue x) false

/-- [optional.nullops]/1–2: both are `noexcept`. -/
def nulloptCmpDecl : Decl := { noexcept := true }

/-- [optional.nullops]/1: `x == nullopt` iff `x` does not contain a value. -/
theorem eqNullopt_iff (x : Optional α) (n : NulloptT) : eqNullopt x n = true ↔ x = none := by
  cases x <;> simp [eqNullopt, toBool]

/-- [optional.nullops]/2: no optional is less than `nullopt`. -/
theorem spaceshipNullopt_ne_lt (x : Optional α) (n : NulloptT) : spaceshipNullopt x n ≠ .lt := by
  cases x <;> simp [spaceshipNullopt] <;> decide

/-- [optional.nullops]/1–2: `==` and `<=>` with `nullopt` are consistent. -/
theorem spaceshipNullopt_eq_iff (x : Optional α) (n : NulloptT) :
    spaceshipNullopt x n = .eq ↔ eqNullopt x n = true := by
  cases x <;> simp [spaceshipNullopt, eqNullopt, toBool] <;> decide

/-- [optional.nullops]: comparing with `nullopt` is comparing with a
disengaged optional ([optional.relops]/2, /19). -/
theorem nullops_eq_relops (cmp : α → α → Bool) (cmp3 : α → α → Ordering) (x : Optional α)
    (n : NulloptT) :
    eqNullopt x n = relop .eq cmp x none ∧
    spaceshipNullopt x n = spaceship id cmp3 x none := by
  cases x <;> exact ⟨rfl, rfl⟩

/-! ## [optional.comp.with.t] -/

/-- Which operand of a mixed comparison is the optional. -/
inductive OptSide where
  /-- `operator@(const optional<T>& x, const U& v)`. -/
  | left
  /-- `operator@(const T& v, const optional<U>& x)`. -/
  | right
  deriving Repr, DecidableEq

/-- [optional.comp.with.t]/2, /4, …, /24: the value returned by each of the
twelve operators when `x.has_value()` is false (the trailing `return`
statement of each "Equivalent to" block), as a table. -/
def emptyResult : RelOp → OptSide → Bool
  | .eq, .left => false   -- /2
  | .eq, .right => false  -- /4
  | .ne, .left => true    -- /6
  | .ne, .right => true   -- /8
  | .lt, .left => true    -- /10
  | .lt, .right => false  -- /12
  | .gt, .left => false   -- /14
  | .gt, .right => true   -- /16
  | .le, .left => true    -- /18
  | .le, .right => false  -- /20
  | .ge, .left => false   -- /22
  | .ge, .right => true   -- /24

/-- [optional.comp.with.t]/2, /6, /10, /14, /18, /22 *Effects*:
`if (x.has_value()) return *x @ v; return <emptyResult>;`. -/
def relopValue (op : RelOp) (cmp : α → β → Bool) (x : Optional α) (v : β) : Bool :=
  match x with
  | some a => cmp a v
  | none => emptyResult op .left

/-- [optional.comp.with.t]/4, /8, /12, /16, /20, /24 *Effects*:
`if (x.has_value()) return v @ *x; return <emptyResult>;`. -/
def valueRelop (op : RelOp) (cmp : α → β → Bool) (v : α) (x : Optional β) : Bool :=
  match x with
  | some b => cmp v b
  | none => emptyResult op .right

/-- [optional.comp.with.t]: comparing an optional with a value `v` gives the
same result as comparing it with an optional containing `v`
([optional.relops]). -/
theorem relopValue_eq_relop (op : RelOp) (cmp : α → β → Bool) (x : Optional α) (v : β) :
    relopValue op cmp x v = relop op cmp x (some v) := by
  cases op <;> cases x <;> rfl

/-- [optional.comp.with.t]: likewise with the value on the left. -/
theorem valueRelop_eq_relop (op : RelOp) (cmp : α → β → Bool) (v : α) (x : Optional β) :
    valueRelop op cmp v x = relop op cmp (some v) x := by
  cases op <;> cases x <;> rfl

/-- [optional.comp.with.t]: the empty-case table says exactly that an empty
optional is less than (and not equal to) every value. -/
theorem emptyResult_eq (op : RelOp) :
    emptyResult op .left = op.ofOrdering .lt ∧ emptyResult op .right = op.ofOrdering .gt := by
  cases op <;> exact ⟨rfl, rfl⟩

/-- [optional.comp.with.t]/1, /5, /9, /13, /17, /21: `operator@(const
optional<T>& x, const U& v)`. *Constraints*: `U` is not a specialization of
`optional`; the expression `*x @ v` is well-formed and its result is
convertible to `bool`. -/
def relopValueDecl (E : Env) (op : RelOp) (T U : QualType) : Decl :=
  { participates :=
      !E.isOptionalSpec U && E.relExprBool op (lref (addConst T)) (lref (addConst U)) }

/-- [optional.comp.with.t]/3, /7, /11, /15, /19, /23: `operator@(const T& v,
const optional<U>& x)`. *Constraints*: `T` is not a specialization of
`optional`; the expression `v @ *x` is well-formed and its result is
convertible to `bool`. -/
def valueRelopDecl (E : Env) (op : RelOp) (T U : QualType) : Decl :=
  { participates :=
      !E.isOptionalSpec T && E.relExprBool op (lref (addConst T)) (lref (addConst U)) }

/-- [optional.comp.with.t]/1: an optional operand never selects the mixed
overload, so comparisons of two optionals are not ambiguous. -/
theorem relopValueDecl_optional (E : Env) (op : RelOp) (T U : QualType) :
    (relopValueDecl E op T (E.optionalOf U)).use = none := by
  rw [Decl.use_none_iff]
  simp [relopValueDecl, Env.isOptionalSpec_optionalOf]

/-- [optional.comp.with.t]/25 *Effects*: `operator<=>(const optional<T>& x,
const U& v)`: equivalent to
`return x.has_value() ? *x <=> v : strong_ordering::less;`. -/
def spaceshipValue (ofStrong : Ordering → κ) (cmp : α → β → κ) (x : Optional α) (v : β) : κ :=
  match x with
  | some a => cmp a v
  | none => ofStrong .lt

/-- [optional.comp.with.t]/25 agrees with [optional.relops]/19 applied to an
optional containing `v`. -/
theorem spaceshipValue_eq_spaceship (ofStrong : Ordering → κ) (cmp : α → β → κ)
    (x : Optional α) (v : β) :
    spaceshipValue ofStrong cmp x v = spaceship ofStrong cmp x (some v) := by
  cases x <;> rfl

/-- [optional.comp.with.t]/25 (itemdecl): `template<class T, class U>
requires (!is-derived-from-optional<U>) && three_way_comparable_with<T, U>
constexpr compare_three_way_result_t<T, U> operator<=>(const optional<T>&,
const U&)`. -/
def spaceshipValueDecl (E : Env) (T U : QualType) : Decl :=
  { participates := !E.isDerivedFromOptional U && E.threeWayComparableWith T U }

/-! ## [optional.specalg] -/

/-- [optional.specalg]/1: `template<class T> constexpr void
swap(optional<T>& x, optional<T>& y) noexcept(noexcept(x.swap(y)))`.
*Constraints*: `is_reference_v<T> || (is_move_constructible_v<T> &&
is_swappable_v<T>)`. The exception specification is that of the member
`swap` of the specialization selected by `T` ([optional.swap]/5,
[optional.ref.swap]). -/
def freeSwapDecl (E : Env) (T : QualType) : Decl :=
  { participates := T.ty.isReference || (E.isMoveConstructible T && E.isSwappable T)
    noexcept := if isLvalueRef T then refNoexceptMemberDecl.noexcept else (swapDecl E T).noexcept }

/-- [optional.specalg]/2 *Effects*: calls `x.swap(y)` (primary template). -/
def freeSwap (swapT : α → α → Option ε × α × α) (move : α → Except ε α × α)
    (x y : Optional α) : Outcome ε (Optional α × Optional α) Unit :=
  swap swapT move x y

/-- [optional.specalg]/2 *Effects*: calls `x.swap(y)` (`optional<T&>`). -/
def freeSwapRef {Addr : Type} (x y : OptionalRef Addr) : OptionalRef Addr × OptionalRef Addr :=
  x.swap y

/-- [optional.specalg]/1: `swap` of `optional<T&>` never throws. -/
theorem freeSwapDecl_ref_noexcept (E : Env) (T : QualType) (h : isLvalueRef T = true) :
    (freeSwapDecl E T).noexcept = true := by
  simp [freeSwapDecl, h, refNoexceptMemberDecl]

/-- [optional.specalg]/3: `template<class T> constexpr optional<decay_t<T>>
make_optional(T&& v)`. *Constraints*: the call does not use an explicit
*template-argument-list* that begins with a type *template-argument*. -/
def makeOptionalDecl (explicitLeadingTypeArg : Bool) : Decl :=
  { participates := !explicitLeadingTypeArg }

/-- [optional.specalg]/3 (itemdecl): the return type `optional<decay_t<T>>`. -/
def makeOptionalType (E : Env) (T : QualType) : QualType := E.optionalOf (E.decay T)

/-- [optional.specalg]/4 *Effects*: equivalent to
`return optional<decay_t<T>>(std::forward<T>(v));`. `init` is the
initialization of the contained `decay_t<T>` from `v`. -/
def makeOptional (init : β → Except ε α) (v : β) : Outcome ε Unit (Optional α) :=
  ctorValue (init v)

/-- [optional.specalg]/5–6: `make_optional<T>(args...)` and
`make_optional<T>(il, args...)`. *Effects*: equivalent to
`return optional<T>(in_place, std::forward<Args>(args)...);` (resp. with
`il`). `init` is the outcome of the selected constructor of `T`. -/
def makeOptionalInPlace (init : Except ε α) : Outcome ε Unit (Optional α) :=
  ctorValue init

/-- [optional.specalg]/5–6: these overloads exist exactly when the
corresponding `in_place_t` constructor of `optional<T>` participates
([optional.ctor]/13, /18). -/
def makeOptionalInPlaceDecl (E : Env) (T : QualType) (Args : List QualType) : Decl :=
  inPlaceCtorDecl E T Args

/-- [optional.specalg]/6: the `initializer_list<U>` form. -/
def makeOptionalInitListDecl (E : Env) (T U : QualType) (Args : List QualType) : Decl :=
  inPlaceInitListCtorDecl E T U Args

/-- [optional.specalg]/4–6: a successful `make_optional` returns an optional
that contains a value. -/
theorem makeOptional_ensures (init : β → Except ε α) (v : β) (o : Optional α)
    (h : (makeOptional init v).result = .ok o) : hasValue o = true :=
  ctorValue_ensures (init v) o h

/-- [optional.specalg]/4: `make_optional(v)` contains the value initialized
from `v`. -/
theorem makeOptional_value (f : β → α) (v : β) :
    (makeOptional (ε := ε) (fun b => .ok (f b)) v).returned = some (some (f v)) := rfl

/-! ## [optional.hash] -/

/-- [optional.hash]/1: "The specialization `hash<optional<T>>` is enabled
([unord.hash]) if and only if `hash<remove_const_t<T>>` is enabled." -/
def hashOptionalEnabled (E : Env) (T : QualType) : Bool := E.hashEnabled (removeConst T)

/-- [optional.hash]/1: when enabled, for an object `o` of type
`optional<T>`, if `o.has_value()`, `hash<optional<T>>()(o)` evaluates to the
same value as `hash<remove_const_t<T>>()(*o)` (`h`); otherwise it evaluates
to an unspecified value (`unspecifiedValue`, the implementation's choice). -/
def hashOptional (h : α → Nat) (unspecifiedValue : Nat) (o : Optional α) : Nat :=
  match o with
  | some a => h a
  | none => unspecifiedValue

/-- [optional.hash]/1: the hash of an engaged optional is the hash of its
contained value, whatever the implementation's choice for the empty case. -/
theorem hashOptional_some (h : α → Nat) (u u' : Nat) (a : α) :
    hashOptional h u (some a) = h a ∧ hashOptional h u (some a) = hashOptional h u' (some a) :=
  ⟨rfl, rfl⟩

/-- [optional.hash]/1: the value for a disengaged optional is unspecified. -/
def hashOptionalBehavior (o : Optional α) : BehaviorClass :=
  if hasValue o then .defined else .unspecified

/-- [optional.hash]/1: equal optionals hash equally ([hash.requirements]),
given this holds for the contained type. -/
theorem hashOptional_congr (h : α → Nat) (u : Nat) (x y : Optional α) (hxy : x = y) :
    hashOptional h u x = hashOptional h u y := by rw [hxy]

/-- [optional.hash]/1: "The member functions are not guaranteed to be
`noexcept`." -/
def hashOptionalDecl (E : Env) (T : QualType) : Decl :=
  { participates := hashOptionalEnabled E T, noexcept := false }

/-! ## Checks -/

#guard relop .eq (· == ·) (some 1) (some 1) = true
#guard relop .eq (· == ·) (some 1) (none : Optional Nat) = false
#guard relop .eq (· == ·) (none : Optional Nat) (none : Optional Nat) = true
#guard relop .ne (· != ·) (none : Optional Nat) (some 1) = true
#guard relop .lt (· < ·) (none : Optional Nat) (some 0) = true
#guard relop .lt (· < ·) (some 0) (none : Optional Nat) = false
#guard relop .lt (· < ·) (none : Optional Nat) (none : Optional Nat) = false
#guard relop .le (· ≤ ·) (none : Optional Nat) (none : Optional Nat) = true
#guard relop .gt (· > ·) (some 0) (none : Optional Nat) = true
#guard relop .ge (· ≥ ·) (none : Optional Nat) (some 0) = false
#guard relop .ge (· ≥ ·) (some 3) (some 2) = true
#guard spaceship id (compare · ·) (some 1) (some 2) = .lt
#guard spaceship id (compare · ·) (none : Optional Nat) (some 0) = .lt
#guard spaceship id (compare · ·) (some 0) (none : Optional Nat) = .gt
#guard eqNullopt (none : Optional Nat) .nullopt = true
#guard spaceshipNullopt (some 1) .nullopt = .gt
#guard spaceshipNullopt (none : Optional Nat) .nullopt = .eq
#guard relopValue .lt (· < ·) (none : Optional Nat) 0 = true
#guard valueRelop .lt (· < ·) 0 (none : Optional Nat) = false
#guard valueRelop .gt (· > ·) 0 (none : Optional Nat) = true
#guard relopValue .eq (· == ·) (some 2) 2 = true
#guard spaceshipValue id (compare · ·) (none : Optional Nat) 0 = .lt
#guard spaceshipValue id (compare · ·) (some 5) 3 = .gt
#guard (makeOptional (ε := String) (fun (n : Nat) => .ok n) 4).returned = some (some 4)
#guard hashOptional (fun n => n * 31) 0 (some 2) = 62
#guard hashOptional (fun n => n * 31) 7 (none : Optional Nat) = 7
#guard compare NulloptT.nullopt NulloptT.nullopt = .eq

end CppStd.Utilities.Part03
