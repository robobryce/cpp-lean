import CppStd.Utilities.Part01.Basic

/-!
# [pairs.general], [pairs.pair] Class template `pair`
-/

namespace CppStd.Utilities.Part01

/-! ## Abstract state and synopsis -/

/-- [pairs.general]/1, [pairs.pair] synopsis: `template<class T1, class T2>
struct pair { T1 first; T2 second; ... }`: a heterogeneous pair of values.
The abstract state of a `pair` object is the state of its two members. -/
structure Pair (α β : Type) where
  first : α
  second : β
  deriving Repr, DecidableEq

/-- [pairs.pair] synopsis: a specialization `pair<T1, T2>` with its member
typedefs `first_type` and `second_type`. -/
structure PairType where
  firstType : QualType
  secondType : QualType

/-- [pairs.pair] synopsis: kinds of members of `pair`. -/
inductive PairMemberKind where
  | typedef | dataMember | defaultedCtor | ctor | assignment | swap | deductionGuide
  deriving Repr, DecidableEq

/-- [pairs.pair] synopsis: one member declaration. -/
structure PairMemberDecl where
  kind : PairMemberKind
  decl : String
  /-- Declared `const` (assignment to and swap of proxy references). -/
  constQualified : Bool := false
  /-- `explicit(see below)`. -/
  conditionallyExplicit : Bool := false
  /-- Member template. -/
  template : Bool := false
  deriving Repr, DecidableEq

/-- [pairs.pair] synopsis: the members of `pair<T1, T2>` (all constructors,
assignment operators and `swap` members other than the defaulted copy and
move constructors are `constexpr`), and the deduction guide. -/
def pairSynopsis : List PairMemberDecl := [
  { kind := .typedef, decl := "using first_type = T1;" },
  { kind := .typedef, decl := "using second_type = T2;" },
  { kind := .dataMember, decl := "T1 first;" },
  { kind := .dataMember, decl := "T2 second;" },
  { kind := .defaultedCtor, decl := "pair(const pair&) = default;" },
  { kind := .defaultedCtor, decl := "pair(pair&&) = default;" },
  { kind := .ctor, decl := "pair();", conditionallyExplicit := true },
  { kind := .ctor, decl := "pair(const T1& x, const T2& y);", conditionallyExplicit := true },
  { kind := .ctor, decl := "pair(U1&& x, U2&& y);", conditionallyExplicit := true,
    template := true },
  { kind := .ctor, decl := "pair(pair<U1, U2>& p);", conditionallyExplicit := true,
    template := true },
  { kind := .ctor, decl := "pair(const pair<U1, U2>& p);", conditionallyExplicit := true,
    template := true },
  { kind := .ctor, decl := "pair(pair<U1, U2>&& p);", conditionallyExplicit := true,
    template := true },
  { kind := .ctor, decl := "pair(const pair<U1, U2>&& p);", conditionallyExplicit := true,
    template := true },
  { kind := .ctor, decl := "pair(P&& p);", conditionallyExplicit := true, template := true },
  { kind := .ctor,
    decl := "pair(piecewise_construct_t, tuple<Args1...> first_args, tuple<Args2...> second_args);",
    template := true },
  { kind := .assignment, decl := "pair& operator=(const pair& p);" },
  { kind := .assignment, decl := "const pair& operator=(const pair& p) const;",
    constQualified := true },
  { kind := .assignment, decl := "pair& operator=(const pair<U1, U2>& p);", template := true },
  { kind := .assignment, decl := "const pair& operator=(const pair<U1, U2>& p) const;",
    constQualified := true, template := true },
  { kind := .assignment, decl := "pair& operator=(pair&& p) noexcept(see below);" },
  { kind := .assignment, decl := "const pair& operator=(pair&& p) const;",
    constQualified := true },
  { kind := .assignment, decl := "pair& operator=(pair<U1, U2>&& p);", template := true },
  { kind := .assignment, decl := "const pair& operator=(pair<U1, U2>&& p) const;",
    constQualified := true, template := true },
  { kind := .assignment, decl := "pair& operator=(P&& p);", template := true },
  { kind := .assignment, decl := "const pair& operator=(P&& p) const;",
    constQualified := true, template := true },
  { kind := .swap, decl := "void swap(pair& p) noexcept(see below);" },
  { kind := .swap, decl := "void swap(const pair& p) const noexcept(see below);",
    constQualified := true },
  { kind := .deductionGuide, decl := "pair(T1, T2) -> pair<T1, T2>;", template := true }]

#guard (pairSynopsis.filter (·.kind == .ctor)).length = 9
#guard (pairSynopsis.filter (·.kind == .assignment)).length = 10
#guard (pairSynopsis.filter fun d => d.kind == .assignment && d.constQualified).length = 5
#guard (pairSynopsis.filter (·.conditionallyExplicit)).length = 8
#guard pairSynopsis.all fun d => !d.conditionallyExplicit || d.kind == .ctor

/-- [pairs.pair] synopsis, [over.match.class.deduct]: the deduction guide
`template<class T1, class T2> pair(T1, T2) -> pair<T1, T2>;` takes its
arguments by value, so the deduced types are the decayed argument types
([temp.deduct.call]/2). -/
def deductionGuide (arg1 arg2 : QualType) : PairType := ⟨decay arg1, decay arg2⟩

/-- `const T&` (with reference collapsing). -/
def constLref (t : QualType) : QualType := addLvalueRef (addConst t)

/-! ## Element-wise operations and exceptions ([pairs.pair]/1) -/

section Effects
variable {ε α β σ₁ σ₂ : Type}

/-- [pairs.pair]/6, /9, /12, /16, /19 *Effects* of the constructors:
initializes `first` and then `second` ([class.base.init]: declaration
order) with the given element-wise initializations, each of which either
yields a value or throws (`Except.error`). -/
def Pair.construct (init1 : Except ε α) (init2 : Except ε β) : Except ε (Pair α β) := do
  let a ← init1
  let b ← init2
  pure ⟨a, b⟩

/-- [pairs.pair]/6 *Effects*: `pair()` value-initializes `first` and
`second`; `v1`, `v2` are the element-wise value-initializations
([dcl.init.general]). -/
def Pair.defaultCtor (v1 : Except ε α) (v2 : Except ε β) : Except ε (Pair α β) :=
  Pair.construct v1 v2

/-- [pairs.pair]/9, /12, /16 *Effects*: initializes `first` with `x` and
`second` with `y`, where for
* `pair(const T1& x, const T2& y)` the sources are `x`, `y`;
* `pair(U1&& x, U2&& y)` they are `std::forward<U1>(x)`,
  `std::forward<U2>(y)`;
* the converting constructors they are `get<0>(FWD(p))`, `get<1>(FWD(p))`.
`init1`, `init2` are the element-wise initializations from the sources. -/
def Pair.ctorFrom (init1 : σ₁ → Except ε α) (init2 : σ₂ → Except ε β) (x : σ₁) (y : σ₂) :
    Except ε (Pair α β) :=
  Pair.construct (init1 x) (init2 y)

/-- [pairs.pair]/16 *Effects* of the converting constructors, stated on the
source pair: `first` from `get<0>(FWD(p))`, `second` from
`get<1>(FWD(p))`. -/
def Pair.convertingCtor (init1 : σ₁ → Except ε α) (init2 : σ₂ → Except ε β) (p : Pair σ₁ σ₂) :
    Except ε (Pair α β) :=
  Pair.ctorFrom init1 init2 p.first p.second

/-- [pairs.pair]/19 *Effects*, *piecewise construction*: initializes
`first` with arguments of types `Args1...` obtained by forwarding the
elements of `first_args` and `second` with arguments obtained by forwarding
the elements of `second_args`; here `σ₁`, `σ₂` are the argument tuples and
`init1`, `init2` the constructor calls of `T1`, `T2` on the forwarded
elements. -/
def Pair.piecewiseCtor (init1 : σ₁ → Except ε α) (init2 : σ₂ → Except ε β)
    (firstArgs : σ₁) (secondArgs : σ₂) : Except ε (Pair α β) :=
  Pair.ctorFrom init1 init2 firstArgs secondArgs

/-- [pairs.pair]/20–50 *Effects* and *Returns* of every `operator=`:
assigns the first source to `first`, then the second source to `second`,
and returns `*this` (here: the state of `*this` after the assignment). The
sources are `p.first`/`p.second` (copy forms),
`std::forward<U1>(p.first)`/`std::forward<U2>(p.second)` (move forms) or
`get<0>(std::forward<P>(p))`/`get<1>(std::forward<P>(p))` (*pair-like*
forms); `assign1`, `assign2` are the element-wise assignments, mapping the
old member state and the source to the new member state. -/
def Pair.assign (assign1 : α → σ₁ → Except ε α) (assign2 : β → σ₂ → Except ε β)
    (self : Pair α β) (p : Pair σ₁ σ₂) : Except ε (Pair α β) := do
  let a ← assign1 self.first p.first
  let b ← assign2 self.second p.second
  pure ⟨a, b⟩

/-- [pairs.pair]/53 *Effects* of `swap`: swaps `first` with `p.first` and
`second` with `p.second`; `swap1`, `swap2` are the element-wise swaps
([swappable.requirements]). Returns the new states of `*this` and `p`. -/
def Pair.swapWith (swap1 : α → α → Except ε (α × α)) (swap2 : β → β → Except ε (β × β))
    (self p : Pair α β) : Except ε (Pair α β × Pair α β) := do
  let (a, a') ← swap1 self.first p.first
  let (b, b') ← swap2 self.second p.second
  pure (⟨a, b⟩, ⟨a', b'⟩)

/-- [pairs.pair]/1: a constructor of `pair` does not throw unless one of
the element-wise initializations throws; an exception thrown is the one of
that element-wise operation. -/
theorem Pair.construct_error {init1 : Except ε α} {init2 : Except ε β} {e : ε}
    (h : Pair.construct init1 init2 = .error e) : init1 = .error e ∨ init2 = .error e := by
  cases init1 with
  | error e1 => left; simpa [Pair.construct, bind, Except.bind] using h
  | ok a =>
    cases init2 with
    | error e2 => right; simpa [Pair.construct, bind, Except.bind] using h
    | ok b => simp [Pair.construct, bind, Except.bind, pure, Except.pure] at h

/-- [pairs.pair]/1, /6, /9, /12, /16, /19: if no element-wise
initialization throws, the constructor does not throw and the members hold
the initialized values. -/
theorem Pair.construct_ok (a : α) (b : β) :
    Pair.construct (ε := ε) (.ok a) (.ok b) = .ok ⟨a, b⟩ := rfl

/-- [pairs.pair]/1 for assignment: it throws only an exception thrown by an
element-wise assignment. -/
theorem Pair.assign_error {assign1 : α → σ₁ → Except ε α} {assign2 : β → σ₂ → Except ε β}
    {self : Pair α β} {p : Pair σ₁ σ₂} {e : ε} (h : Pair.assign assign1 assign2 self p = .error e) :
    assign1 self.first p.first = .error e ∨ assign2 self.second p.second = .error e := by
  unfold Pair.assign at h
  cases h1 : assign1 self.first p.first with
  | error e1 => left; simpa [h1, bind, Except.bind] using h
  | ok a =>
    cases h2 : assign2 self.second p.second with
    | error e2 => right; simpa [h1, h2, bind, Except.bind] using h
    | ok b => simp [h1, h2, bind, Except.bind, pure, Except.pure] at h

/-- [pairs.pair]/1 for `swap`: it throws only an exception thrown by an
element-wise swap. -/
theorem Pair.swapWith_error {swap1 : α → α → Except ε (α × α)}
    {swap2 : β → β → Except ε (β × β)} {self p : Pair α β} {e : ε}
    (h : Pair.swapWith swap1 swap2 self p = .error e) :
    swap1 self.first p.first = .error e ∨ swap2 self.second p.second = .error e := by
  unfold Pair.swapWith at h
  cases h1 : swap1 self.first p.first with
  | error e1 => left; simpa [h1, bind, Except.bind] using h
  | ok a =>
    cases h2 : swap2 self.second p.second with
    | error e2 => right; simpa [h1, h2, bind, Except.bind] using h
    | ok b => simp [h1, h2, bind, Except.bind, pure, Except.pure] at h

/-- [pairs.pair]/21, /24, /27, ... *Effects*, *Returns*: with element-wise
assignments that store the (converted) source value, the returned `*this`
holds the converted members of `p`. -/
theorem Pair.assign_value (conv1 : σ₁ → α) (conv2 : σ₂ → β) (self : Pair α β) (p : Pair σ₁ σ₂) :
    Pair.assign (ε := ε) (fun _ x => .ok (conv1 x)) (fun _ y => .ok (conv2 y)) self p
      = .ok ⟨conv1 p.first, conv2 p.second⟩ := rfl

/-- [pairs.pair]/53: with element-wise swaps that exchange values, `swap`
exchanges the values of `*this` and `p`. -/
theorem Pair.swapWith_value (self p : Pair α β) :
    Pair.swapWith (ε := ε) (fun x y => .ok (y, x)) (fun x y => .ok (y, x)) self p
      = .ok (p, self) := rfl

/-- [pairs.pair]/52 *Preconditions* of `swap`: `first` is swappable with
`p.first` and `second` is swappable with `p.second`; the swappable-with
relations of [swappable.requirements] are parameters. -/
def Pair.SwapPre (sw1 : α → α → Prop) (sw2 : β → β → Prop) (self p : Pair α β) : Prop :=
  sw1 self.first p.first ∧ sw2 self.second p.second

/-- [pairs.pair]/52: decidability of the precondition of `swap`. -/
instance (sw1 : α → α → Prop) (sw2 : β → β → Prop) [DecidableRel sw1] [DecidableRel sw2]
    (self p : Pair α β) : Decidable (Pair.SwapPre sw1 sw2 self p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- [pairs.pair]/52 with [structure.specifications]/3: calling `swap` when
the precondition does not hold is undefined behavior. -/
def Pair.swapBehavior (sw1 : α → α → Prop) (sw2 : β → β → Prop) [DecidableRel sw1]
    [DecidableRel sw2] (self p : Pair α β) : BehaviorClass :=
  preconditionBehavior (Pair.SwapPre sw1 sw2 self p)

end Effects

#guard (Pair.construct (ε := String) (.ok 1) (.ok "a")).toOption = some ⟨1, "a"⟩
#guard (Pair.construct (α := Nat) (β := Nat) (.error "first") (.error "second")).toOption = none
#guard (match Pair.construct (α := Nat) (β := Nat) (.error "first") (.error "second") with
  | .error e => e == "first" | .ok _ => false)

/-! ## Type-level properties ([pairs.pair]/2–4) -/

/-- [pairs.pair]/2: which defaulted constructor. -/
inductive DefaultedCtor where
  | copy | move
  deriving Repr, DecidableEq

/-- [pairs.pair]/2: the defaulted move and copy constructor, respectively,
of `pair` is a constexpr function if and only if all required element-wise
initializations for move and copy, respectively, would be
constexpr-suitable ([dcl.constexpr]); `suitable k T` says so for the
initialization of a `T` member by constructor kind `k`. -/
def defaultedCtorIsConstexpr (suitable : DefaultedCtor → QualType → Bool) (k : DefaultedCtor)
    (P : PairType) : Bool :=
  suitable k P.firstType && suitable k P.secondType

/-- [pairs.pair]/2 ("if and only if"). -/
theorem defaultedCtorIsConstexpr_iff (suitable : DefaultedCtor → QualType → Bool)
    (k : DefaultedCtor) (P : PairType) :
    defaultedCtorIsConstexpr suitable k P = true ↔
      suitable k P.firstType = true ∧ suitable k P.secondType = true := by
  simp [defaultedCtorIsConstexpr]

/-- [pairs.pair]/3, /4: requirements on the properties of the class type
`pair<T1, T2>` (given as `pairTy T1 T2`) in terms of the properties of `T1`
and `T2`:
* /3: if `is_trivially_destructible_v<T1> && is_trivially_destructible_v<T2>`
  is `true`, then the destructor of `pair` is trivial;
* /4: `pair<T, U>` is a structural type if `T` and `U` are both structural
  types. -/
structure PairTypeRequirements (Tr : Traits) (pairTy : QualType → QualType → QualType) :
    Prop where
  trivialDestructor : ∀ T1 T2, Tr.isTriviallyDestructible T1 = true →
    Tr.isTriviallyDestructible T2 = true → Tr.isTriviallyDestructible (pairTy T1 T2) = true
  structural : ∀ T U, Tr.isStructural T = true → Tr.isStructural U = true →
    Tr.isStructural (pairTy T U) = true

/-- [pairs.pair]/4: two values `p1` and `p2` of type `pair<T, U>` are
template-argument-equivalent ([temp.type]) if and only if `p1.first` and
`p2.first` are template-argument-equivalent and `p1.second` and `p2.second`
are template-argument-equivalent; `e1`, `e2` are that relation on `T` and
`U`. -/
def Pair.TemplateArgEquiv {α β : Type} (e1 : α → α → Prop) (e2 : β → β → Prop)
    (p1 p2 : Pair α β) : Prop :=
  e1 p1.first p2.first ∧ e2 p1.second p2.second

/-- [pairs.pair]/4: template-argument-equivalence of pairs is an
equivalence relation when it is one on the element types. -/
theorem Pair.templateArgEquiv_equivalence {α β : Type} {e1 : α → α → Prop} {e2 : β → β → Prop}
    (h1 : Equivalence e1) (h2 : Equivalence e2) : Equivalence (Pair.TemplateArgEquiv e1 e2) where
  refl _ := ⟨h1.refl _, h2.refl _⟩
  symm h := ⟨h1.symm h.1, h2.symm h.2⟩
  trans h h' := ⟨h1.trans h.1 h'.1, h2.trans h.2 h'.2⟩

/-- [pairs.pair]/4: when template-argument-equivalence on the element types
is identity, it is identity on pairs. -/
theorem Pair.templateArgEquiv_eq {α β : Type} (p1 p2 : Pair α β) :
    Pair.TemplateArgEquiv (· = ·) (· = ·) p1 p2 ↔ p1 = p2 := by
  cases p1; cases p2; simp [Pair.TemplateArgEquiv]

/-! ## Constructors ([pairs.pair]/5–19) -/

section Specs
variable (Tr : Traits) (P : PairType)

/-- [pairs.pair]/5, /7: `constexpr explicit(see below) pair();`
*Constraints*: `is_default_constructible_v<T1>` and
`is_default_constructible_v<T2>` are `true`. *Remarks*: the expression
inside `explicit` evaluates to `true` if and only if either `T1` or `T2` is
not implicitly default-constructible. -/
def defaultCtorSpec : TemplateSpec where
  constraints := Tr.isDefaultConstructible P.firstType && Tr.isDefaultConstructible P.secondType
  explicit := !Tr.isImplicitlyDefaultConstructible P.firstType ||
    !Tr.isImplicitlyDefaultConstructible P.secondType

/-- [pairs.pair]/8, /10: `constexpr explicit(see below) pair(const T1& x,
const T2& y);` *Constraints*: `is_copy_constructible_v<T1>` and
`is_copy_constructible_v<T2>` are `true`. *Remarks*: `explicit` iff
`!is_convertible_v<const T1&, T1> || !is_convertible_v<const T2&, T2>`. -/
def elementCopyCtorSpec : TemplateSpec where
  constraints := Tr.isCopyConstructible P.firstType && Tr.isCopyConstructible P.secondType
  explicit := !Tr.isConvertible (constLref P.firstType) P.firstType ||
    !Tr.isConvertible (constLref P.secondType) P.secondType

/-- [pairs.pair] synopsis: parameter types of `pair(const T1& x, const T2&
y)`. -/
def elementCopyCtorParams : List QualType := [constLref P.firstType, constLref P.secondType]

/-- [pairs.pair]/11, /13: `template<class U1 = T1, class U2 = T2> constexpr
explicit(see below) pair(U1&& x, U2&& y);` *Constraints*:
`is_constructible_v<T1, U1>` and `is_constructible_v<T2, U2>` are `true`.
*Remarks*: `explicit` iff `!is_convertible_v<U1, T1> ||
!is_convertible_v<U2, T2>`; defined as deleted if
`reference_constructs_from_temporary_v<first_type, U1&&>` or
`reference_constructs_from_temporary_v<second_type, U2&&>` is `true`. -/
def elementForwardCtorSpec (U1 U2 : QualType) : TemplateSpec where
  constraints := Tr.isConstructible P.firstType [U1] && Tr.isConstructible P.secondType [U2]
  explicit := !Tr.isConvertible U1 P.firstType || !Tr.isConvertible U2 P.secondType
  deleted := Tr.referenceConstructsFromTemporary P.firstType (addRvalueRef U1) ||
    Tr.referenceConstructsFromTemporary P.secondType (addRvalueRef U2)

/-- [pairs.pair] synopsis: for a braced or omitted template argument the
defaults `U1 = T1`, `U2 = T2` apply (e.g. `pair<A, B> p({}, {})`). -/
def elementForwardCtorDefaultArgs : QualType × QualType := (P.firstType, P.secondType)

/-- [pairs.pair]/14 and [pair.astuple]/3: the four ways a `pair<U1, U2>`
argument `p` is taken by the converting constructors: `pair<U1, U2>&`,
`const pair<U1, U2>&`, `pair<U1, U2>&&`, `const pair<U1, U2>&&`. -/
inductive PairRef where
  | lvalue | constLvalue | rvalue | constRvalue
  deriving Repr, DecidableEq

/-- [pairs.pair]/14: with `FWD(u)` being `static_cast<decltype(u)>(u)`, the
type `decltype(get<I>(FWD(p)))` for a member of declared type `U` of the
pair argument ([pair.astuple]/3–4): `U&`, `const U&`, `U&&`, `const U&&`
(with reference collapsing). -/
def getElemType (k : PairRef) (U : QualType) : QualType :=
  match k with
  | .lvalue => addLvalueRef U
  | .constLvalue => addLvalueRef (addConst U)
  | .rvalue => addRvalueRef U
  | .constRvalue => addRvalueRef (addConst U)

/-- [pairs.pair]/15, /17: the five converting constructors
`pair(pair<U1, U2>& p)`, `pair(const pair<U1, U2>& p)`,
`pair(pair<U1, U2>&& p)`, `pair(const pair<U1, U2>&& p)` and
`template<pair-like P> pair(P&& p)`, specified together in terms of
`E0 = decltype(get<0>(FWD(p)))` and `E1 = decltype(get<1>(FWD(p)))`.
*Constraints*: for the last overload, `remove_cvref_t<P>` is not a
specialization of `ranges::subrange` (`isSubrange`, always `false` for the
first four); `is_constructible_v<T1, E0>` and `is_constructible_v<T2, E1>`
are `true`. *Remarks*: `explicit` iff `!is_convertible_v<E0, T1> ||
!is_convertible_v<E1, T2>`; deleted if
`reference_constructs_from_temporary_v<first_type, E0> ||
reference_constructs_from_temporary_v<second_type, E1>` is `true`. -/
def convertingCtorSpec (E0 E1 : QualType) (isSubrange : Bool := false) : TemplateSpec where
  constraints := !isSubrange && Tr.isConstructible P.firstType [E0] &&
    Tr.isConstructible P.secondType [E1]
  explicit := !Tr.isConvertible E0 P.firstType || !Tr.isConvertible E1 P.secondType
  deleted := Tr.referenceConstructsFromTemporary P.firstType E0 ||
    Tr.referenceConstructsFromTemporary P.secondType E1

/-- [pairs.pair]/15, /17: the first four converting constructors, for a
`pair<U1, U2>` argument taken as `k`. -/
def pairConvertingCtorSpec (k : PairRef) (U : PairType) : TemplateSpec :=
  convertingCtorSpec Tr P (getElemType k U.firstType) (getElemType k U.secondType)

/-- [pairs.pair]/18: `template<class... Args1, class... Args2> constexpr
pair(piecewise_construct_t, tuple<Args1...> first_args, tuple<Args2...>
second_args);` *Mandates*: `is_constructible_v<T1, Args1...>` and
`is_constructible_v<T2, Args2...>` are `true`. -/
def piecewiseCtorSpec (Args1 Args2 : List QualType) : TemplateSpec where
  mandates := Tr.isConstructible P.firstType Args1 && Tr.isConstructible P.secondType Args2

/-- [pairs.pair]/19: forwarding an element `x` of type `U` within a `tuple`
object means calling `std::forward<U>(x)`, an expression of type `U&&`
([forward]); the types of the arguments with which `first` (resp.
`second`) is initialized. -/
def piecewiseForwardedTypes (Args : List QualType) : List QualType := Args.map addRvalueRef

/-- [pairs.pair]/19 (note) with [class.base.init]: if a data member of
`pair` is of reference type and its initialization binds it to a temporary
object, the program is ill-formed. -/
def piecewiseCtorConformance (Args1 Args2 : List QualType)
    (bindsTemporary1 bindsTemporary2 : Bool) : Conformance :=
  if !(piecewiseCtorSpec Tr P Args1 Args2).mandates then .illFormed
  else if (P.firstType.ty.isReference && bindsTemporary1) ||
      (P.secondType.ty.isReference && bindsTemporary2) then .illFormed
  else .wellFormed

/-! ## Assignment ([pairs.pair]/20–50) -/

/-- [pairs.pair]/20–50: the ten assignment operators. The *pair-like*
forms carry `E0 = decltype(get<0>(std::forward<P>(p)))`,
`E1 = decltype(get<1>(std::forward<P>(p)))`, whether
*different-from*`<P, pair>` ([range.utility.helpers]) holds and whether
`remove_cvref_t<P>` is a specialization of `ranges::subrange`. -/
inductive PairAssign where
  /-- /20–22 `pair& operator=(const pair& p);` -/
  | copy
  /-- /23–25 `const pair& operator=(const pair& p) const;` -/
  | copyConst
  /-- /26–28 `pair& operator=(const pair<U1, U2>& p);` -/
  | convCopy (U : PairType)
  /-- /29–31 `const pair& operator=(const pair<U1, U2>& p) const;` -/
  | convCopyConst (U : PairType)
  /-- /32–35 `pair& operator=(pair&& p) noexcept(see below);` -/
  | move
  /-- /36–38 `const pair& operator=(pair&& p) const;` -/
  | moveConst
  /-- /39–41 `pair& operator=(pair<U1, U2>&& p);` -/
  | convMove (U : PairType)
  /-- /42–44 `template<pair-like P> pair& operator=(P&& p);` -/
  | pairLike (E0 E1 : QualType) (differentFrom isSubrange : Bool)
  /-- /45–47 `template<pair-like P> const pair& operator=(P&& p) const;` -/
  | pairLikeConst (E0 E1 : QualType) (differentFrom isSubrange : Bool)
  /-- /48–50 `const pair& operator=(pair<U1, U2>&& p) const;` -/
  | convMoveConst (U : PairType)

/-- [pairs.pair]/22, /25, ..., /50 *Returns*: `*this`; the return type is
`const pair&` for the `const`-qualified operators and `pair&` otherwise. -/
def PairAssign.returnsConst : PairAssign → Bool
  | .copyConst | .convCopyConst _ | .moveConst | .convMoveConst _ | .pairLikeConst .. => true
  | _ => false

/-- [pairs.pair]/20–50: *Constraints*, deletedness and exception
specification of each assignment operator:
* /22 copy: defined as deleted unless `is_copy_assignable_v<T1>` and
  `is_copy_assignable_v<T2>`;
* /23: `is_copy_assignable_v<const T1>`, `is_copy_assignable_v<const T2>`;
* /26: `is_assignable_v<T1&, const U1&>`, `is_assignable_v<T2&, const U2&>`;
* /29: `is_assignable_v<const T1&, const U1&>`,
  `is_assignable_v<const T2&, const U2&>`;
* /32, /35: `is_move_assignable_v<T1>`, `is_move_assignable_v<T2>`;
  `noexcept(is_nothrow_move_assignable_v<T1> &&
  is_nothrow_move_assignable_v<T2>)`;
* /36: `is_assignable_v<const T1&, T1>`, `is_assignable_v<const T2&, T2>`;
* /39: `is_assignable_v<T1&, U1>`, `is_assignable_v<T2&, U2>`;
* /42: *different-from*`<P, pair>`, not a `subrange`,
  `is_assignable_v<T1&, E0>`, `is_assignable_v<T2&, E1>`;
* /45: the same with `const T1&`, `const T2&`;
* /48: `is_assignable_v<const T1&, U1>`, `is_assignable_v<const T2&, U2>`. -/
def assignSpec : PairAssign → TemplateSpec
  | .copy =>
    { deleted := !(Tr.isCopyAssignable P.firstType && Tr.isCopyAssignable P.secondType) }
  | .copyConst =>
    { constraints := Tr.isCopyAssignable (addConst P.firstType) &&
        Tr.isCopyAssignable (addConst P.secondType) }
  | .convCopy U =>
    { constraints := Tr.isAssignable (addLvalueRef P.firstType) (constLref U.firstType) &&
        Tr.isAssignable (addLvalueRef P.secondType) (constLref U.secondType) }
  | .convCopyConst U =>
    { constraints := Tr.isAssignable (constLref P.firstType) (constLref U.firstType) &&
        Tr.isAssignable (constLref P.secondType) (constLref U.secondType) }
  | .move =>
    { constraints := Tr.isMoveAssignable P.firstType && Tr.isMoveAssignable P.secondType
      noexcept := Tr.isNothrowMoveAssignable P.firstType &&
        Tr.isNothrowMoveAssignable P.secondType }
  | .moveConst =>
    { constraints := Tr.isAssignable (constLref P.firstType) P.firstType &&
        Tr.isAssignable (constLref P.secondType) P.secondType }
  | .convMove U =>
    { constraints := Tr.isAssignable (addLvalueRef P.firstType) U.firstType &&
        Tr.isAssignable (addLvalueRef P.secondType) U.secondType }
  | .pairLike E0 E1 differentFrom isSubrange =>
    { constraints := differentFrom && !isSubrange &&
        Tr.isAssignable (addLvalueRef P.firstType) E0 &&
        Tr.isAssignable (addLvalueRef P.secondType) E1 }
  | .pairLikeConst E0 E1 differentFrom isSubrange =>
    { constraints := differentFrom && !isSubrange &&
        Tr.isAssignable (constLref P.firstType) E0 &&
        Tr.isAssignable (constLref P.secondType) E1 }
  | .convMoveConst U =>
    { constraints := Tr.isAssignable (constLref P.firstType) U.firstType &&
        Tr.isAssignable (constLref P.secondType) U.secondType }

/-- [pairs.pair]/21, /24, /27, /30, /33, /37, /40, /43, /46, /49 *Effects*:
the types of the expressions assigned to `first` and `second`:
`p.first`/`p.second` as const lvalues for the copy forms,
`std::forward<T>(p.first)` etc. (type `T&&`) for the move forms, and
`get<I>(std::forward<P>(p))` for the *pair-like* forms. -/
def assignSourceTypes : PairAssign → QualType × QualType
  | .copy | .copyConst => (constLref P.firstType, constLref P.secondType)
  | .convCopy U | .convCopyConst U => (constLref U.firstType, constLref U.secondType)
  | .move | .moveConst => (addRvalueRef P.firstType, addRvalueRef P.secondType)
  | .convMove U | .convMoveConst U => (addRvalueRef U.firstType, addRvalueRef U.secondType)
  | .pairLike E0 E1 .. | .pairLikeConst E0 E1 .. => (E0, E1)

/-- [pairs.pair]/22: selecting the copy assignment operator of a `pair`
whose elements are not both copy-assignable is ill-formed (deleted), rather
than removing it from overload resolution. -/
theorem assignSpec_copy_select :
    (assignSpec Tr P .copy).select =
      some (if Tr.isCopyAssignable P.firstType && Tr.isCopyAssignable P.secondType
        then .wellFormed else .illFormed) := by
  cases h : (Tr.isCopyAssignable P.firstType && Tr.isCopyAssignable P.secondType) <;>
    simp [assignSpec, TemplateSpec.select, h]

/-- [pairs.pair]/35: a non-throwing move assignment exists only when the
operator participates in overload resolution. -/
theorem assignSpec_move_noexcept_imp (h : (assignSpec Tr P .move).noexcept = true) :
    (assignSpec Tr P .move).constraints = true := by
  simp only [assignSpec, Bool.and_eq_true] at h ⊢
  exact ⟨Tr.isMoveAssignable_of_nothrow h.1, Tr.isMoveAssignable_of_nothrow h.2⟩

/-! ## `swap` ([pairs.pair]/51–54) -/

/-- [pairs.pair]/51, /54: `constexpr void swap(pair& p) noexcept(see
below);` (`isConst = false`) and `constexpr void swap(const pair& p) const
noexcept(see below);` (`isConst = true`). *Mandates*: `is_swappable_v<T1>`
and `is_swappable_v<T2>` (resp. of `const T1`, `const T2`) are `true`.
*Remarks*: the exception specification is `is_nothrow_swappable_v<T1> &&
is_nothrow_swappable_v<T2>` (resp. of `const T1`, `const T2`). -/
def memberSwapSpec (isConst : Bool) : TemplateSpec :=
  let q (t : QualType) := if isConst then addConst t else t
  { mandates := Tr.isSwappable (q P.firstType) && Tr.isSwappable (q P.secondType)
    noexcept := Tr.isNothrowSwappable (q P.firstType) && Tr.isNothrowSwappable (q P.secondType) }

/-- [pairs.pair]/51, /54: a `swap` that is declared non-throwing meets its
*Mandates*. -/
theorem memberSwapSpec_noexcept_imp (isConst : Bool)
    (h : (memberSwapSpec Tr P isConst).noexcept = true) :
    (memberSwapSpec Tr P isConst).mandates = true := by
  simp only [memberSwapSpec, Bool.and_eq_true] at h ⊢
  exact ⟨Tr.isSwappable_of_nothrow h.1, Tr.isSwappable_of_nothrow h.2⟩

end Specs

end CppStd.Utilities.Part01
