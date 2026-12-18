import CppStd.Utilities.Part04.Basic

/-!
# [variant.general] – [variant.swap]: class template `variant`

Two views of `variant<Types...>` are formalized.

* The *type-level* view (`VariantSig`): the alternative types and the traits
  of [meta]; it carries the *Constraints*, *Mandates* and *Remarks*
  (participation in overload resolution, deletedness, triviality, exception
  specification) of every member.
* The *value-level* view (`VariantState`): the abstract state "holds a value
  of alternative `i`, or holds no value", on which *Effects*, *Postconditions*,
  *Returns* and *Throws* are stated.
-/

set_option autoImplicit false

namespace CppStd.Utilities.Part04

/-! ## [variant.general], [variant.variant.general]: abstract state -/

/-- [variant.general]/1, [variant.variant.general]/1: a `variant` with `n`
alternatives, the `i`-th having values `Val i`, at any given time either
holds a value of one of its alternative types (its *contained value*) or
holds no value. -/
abbrev VariantState (n : Nat) (Val : Fin n → Type) := Option (Σ i : Fin n, Val i)

/-- [variant.syn]: `inline constexpr size_t variant_npos = -1;`, i.e. the
largest value of `size_t`, whose width ([support.types.layout]) is a
parameter. -/
def variantNpos (sizeWidth : Nat) : Nat := 2 ^ sizeWidth - 1

#guard variantNpos 64 = 18446744073709551615

namespace VariantState
variable {n : Nat} {Val : Fin n → Type}

/-- [variant.status]/1: `valueless_by_exception()` returns `false` if and
only if the variant holds a value. -/
def valuelessByException (v : VariantState n Val) : Bool := v.isNone

/-- [variant.status]/3: `index()` is `variant_npos` if
`valueless_by_exception()`, otherwise the zero-based index of the
alternative of the contained value. -/
def index (npos : Nat) : VariantState n Val → Nat
  | none => npos
  | some ⟨i, _⟩ => i.val

/-- [variant.status]/1: `valueless_by_exception()` is `false` iff the
variant holds a value. -/
theorem valueless_false_iff (v : VariantState n Val) :
    v.valuelessByException = false ↔ ∃ i a, v = some ⟨i, a⟩ := by
  cases v with
  | none => simp [valuelessByException]
  | some s => exact ⟨fun _ => ⟨s.1, s.2, rfl⟩, fun _ => rfl⟩

/-- [variant.status]/3: provided the number of alternatives does not exceed
`variant_npos`, `index() == variant_npos` iff the variant is valueless. -/
theorem index_eq_npos_iff (npos : Nat) (h : n ≤ npos) (v : VariantState n Val) :
    v.index npos = npos ↔ v.valuelessByException = true := by
  cases v with
  | none => simp [index, valuelessByException]
  | some s =>
    have := s.1.isLt
    simp [index, valuelessByException]; omega

/-- [variant.status]/3: a variant that holds a value has an index smaller
than the number of alternatives. -/
theorem index_lt (npos : Nat) (i : Fin n) (a : Val i) :
    VariantState.index npos (some ⟨i, a⟩ : VariantState n Val) < n := i.isLt

end VariantState

/-- [variant.variant.general]/5: two values `x`, `y` of a variant type are
template-argument-equivalent ([temp.type]) iff `x.index() == y.index()` and
either `x` is valueless or the contained objects are
template-argument-equivalent (`eqv i`, owned by [temp.type]). -/
def templateArgumentEquivalent {n : Nat} {Val : Fin n → Type}
    (eqv : ∀ i, Val i → Val i → Prop) : VariantState n Val → VariantState n Val → Prop
  | none, none => True
  | some ⟨i, a⟩, some ⟨j, b⟩ => ∃ h : i = j, eqv j (h ▸ a) b
  | _, _ => False

/-- [variant.variant.general]/5: the relation is reflexive when the
alternatives' relations are. -/
theorem templateArgumentEquivalent_refl {n : Nat} {Val : Fin n → Type}
    (eqv : ∀ i, Val i → Val i → Prop) (hr : ∀ i a, eqv i a a) (x : VariantState n Val) :
    templateArgumentEquivalent eqv x x := by
  cases x with
  | none => trivial
  | some s => exact ⟨rfl, hr _ _⟩

/-- [variant.variant.general]/5: the relation is symmetric when the
alternatives' relations are. -/
theorem templateArgumentEquivalent_symm {n : Nat} {Val : Fin n → Type}
    (eqv : ∀ i, Val i → Val i → Prop) (hs : ∀ i a b, eqv i a b → eqv i b a)
    {x y : VariantState n Val} (h : templateArgumentEquivalent eqv x y) :
    templateArgumentEquivalent eqv y x := by
  match x, y, h with
  | none, none, _ => trivial
  | some ⟨i, a⟩, some ⟨j, b⟩, ⟨hij, hab⟩ =>
    subst hij; exact ⟨rfl, hs _ _ _ hab⟩

/-- [variant.variant.general]/5: the relation is transitive when the
alternatives' relations are. -/
theorem templateArgumentEquivalent_trans {n : Nat} {Val : Fin n → Type}
    (eqv : ∀ i, Val i → Val i → Prop) (ht : ∀ i a b c, eqv i a b → eqv i b c → eqv i a c)
    {x y z : VariantState n Val} (h₁ : templateArgumentEquivalent eqv x y)
    (h₂ : templateArgumentEquivalent eqv y z) : templateArgumentEquivalent eqv x z := by
  match x, y, z, h₁, h₂ with
  | none, none, none, _, _ => trivial
  | some ⟨i, a⟩, some ⟨j, b⟩, some ⟨k, c⟩, ⟨hij, hab⟩, ⟨hjk, hbc⟩ =>
    subst hij; subst hjk; exact ⟨rfl, ht _ _ _ _ hab hbc⟩

/-! ## Type-level view -/

/-- The template arguments of a specialization `variant<Types...>`
([variant.variant.general]) together with the type `variant<Types...>`
itself (`self`), over an abstract universe of types. -/
structure VariantSig (Ty : Type) where
  /-- The alternatives `Types...` ([variant.general]/1). -/
  types : List Ty
  /-- The type `variant<Types...>`. -/
  self : Ty

section TypeLevel
variable {Ty : Type} [DecidableEq Ty] (T : Traits Ty) (S : VariantSig Ty)

/-- [variant.variant.general]/2: all types in `Types` shall meet the
*Cpp17Destructible* requirements (`destructible`, Table
[tab:cpp17.destructible]). -/
def VariantSig.alternativesDestructible (destructible : Ty → Prop) : Prop :=
  ∀ t ∈ S.types, destructible t

/-- [variant.variant.general]/3–4: a program that instantiates the
definition of `variant` with no template arguments is ill-formed; a program
that declares an explicit or partial specialization of `variant` is
ill-formed, no diagnostic required. -/
def VariantSig.instantiationConformance (programSpecializesVariant : Bool) : Conformance :=
  if programSpecializesVariant then .illFormedNDR
  else if S.types.isEmpty then .illFormed
  else .wellFormed

/-- [variant.variant.general]/5: `variant<Types...>` is a structural type
([temp.param]) if each type in `Types` is a structural type. -/
def VariantSig.isStructural (structural : Ty → Bool) : Bool := S.types.all structural

/-- "`T` occurs exactly once in `Types`" ([variant.ctor]/20, [variant.mod]/1,
[variant.get]/1 …). -/
def VariantSig.occursExactlyOnce (t : Ty) : Bool := S.types.count t == 1

/-- "The zero-based index of `T` in `Types`" ([variant.mod]/2,
[variant.get]/2). -/
def VariantSig.indexOf (t : Ty) : Nat := S.types.idxOf t

/-- [variant.ctor]/1: `T_i`, the `i`-th type in `Types`, for `i` in
`[0, sizeof...(Types))`. -/
def VariantSig.alt (i : Nat) : Option Ty := S.types[i]?

/-- A trait holds "for all `i`" ([variant.ctor]/1). -/
def VariantSig.allAlts (p : Ty → Bool) : Bool := S.types.all p

/-- A trait of `T_I`; `false` when `I` is out of range. -/
def VariantSig.altSat (i : Nat) (p : Ty → Bool) : Bool :=
  match S.alt i with
  | some t => p t
  | none => false

/-! ### [variant.ctor] -/

/-- [variant.ctor]/2, /6: `variant()`. *Constraints*:
`is_default_constructible_v<T_0>`. *Remarks*: constexpr iff
value-initialization of `T_0` would be constexpr-suitable; exception
specification equivalent to `is_nothrow_default_constructible_v<T_0>`. -/
def defaultCtorProps : DeclProps where
  participates := S.altSat 0 T.isDefaultConstructible
  noexcept := S.altSat 0 T.isNothrowDefaultConstructible
  constexpr := S.altSat 0 T.valueInitConstexprSuitable

/-- [variant.ctor]/9: `variant(const variant&)` is defined as deleted unless
`is_copy_constructible_v<T_i>` for all `i`; trivial if
`is_trivially_copy_constructible_v<T_i>` for all `i`; the exception
specification is the logical AND of `is_nothrow_copy_constructible_v<T_i>`. -/
def copyCtorProps : DeclProps where
  deleted := !S.allAlts T.isCopyConstructible
  trivial := S.allAlts T.isTriviallyCopyConstructible
  noexcept := S.allAlts T.isNothrowCopyConstructible

/-- [variant.ctor]/10, /13: `variant(variant&&)`. *Constraints*:
`is_move_constructible_v<T_i>` for all `i`. *Remarks*: noexcept iff all
`is_nothrow_move_constructible_v<T_i>`; trivial if all
`is_trivially_move_constructible_v<T_i>`. -/
def moveCtorProps : DeclProps where
  participates := S.allAlts T.isMoveConstructible
  trivial := S.allAlts T.isTriviallyMoveConstructible
  noexcept := S.allAlts T.isNothrowMoveConstructible

/-- The inputs of the imaginary overload set `FUN` of [variant.ctor]/14 and
[variant.assign]/11 for one argument expression `std::forward<T>(t)`. Both
are determined by other clauses ([dcl.init.list], [over.ics.rank]). -/
structure FunCandidates (n : Nat) where
  /-- Whether `T_i x[] = {std::forward<T>(t)};` is well-formed for some
  invented variable `x` ([dcl.init.list]); if so `FUN(T_i)` is built. -/
  arrayInitWellFormed : Fin n → Bool
  /-- Whether `FUN(T_i)` is a better viable function than `FUN(T_j)` for the
  argument ([over.match.best]). -/
  better : Fin n → Fin n → Bool

namespace FunCandidates
variable {n : Nat} (c : FunCandidates n)

/-- [variant.ctor]/14: the alternatives `T_i` for which `FUN(T_i)` is
built. -/
def built : List (Fin n) := (List.finRange n).filter c.arrayInitWellFormed

/-- [over.match.best]/2: `FUN(T_i)` is the best viable function if it is
better than every other built `FUN(T_j)`. -/
def isBest (i : Fin n) : Bool := c.built.all fun j => j == i || c.better i j

/-- [variant.ctor]/14, [variant.assign]/11: the alternative `T_j` whose
overload `FUN(T_j)` is selected by overload resolution for
`FUN(std::forward<T>(t))`; `none` when the expression is ill-formed (no
candidate, or ambiguity). -/
def selected : Option (Fin n) := c.built.find? c.isBest

/-- [variant.ctor]/14: the selected alternative is one for which `FUN` was
built and is best. -/
theorem selected_spec {j : Fin n} (h : c.selected = some j) :
    c.arrayInitWellFormed j = true ∧ c.isBest j = true := by
  have hm := List.mem_of_find?_eq_some h
  have hb := List.find?_some h
  simp [built] at hm
  exact ⟨hm, hb⟩

/-- [over.match.best]: when "better" is asymmetric, overload resolution is
unambiguous — any best built candidate is the selected one, so `T_j` is
uniquely determined. -/
theorem selected_unique (hasym : ∀ i j, c.better i j = true → c.better j i = false)
    {i j : Fin n} (hi : c.arrayInitWellFormed i = true) (hbest : c.isBest i = true)
    (h : c.selected = some j) : i = j := by
  have ⟨hj, hjbest⟩ := c.selected_spec h
  have himem : i ∈ c.built := by simp [built, hi]
  have hjmem : j ∈ c.built := by simp [built, hj]
  simp only [isBest, List.all_eq_true] at hbest hjbest
  have h1 := hbest j hjmem
  have h2 := hjbest i himem
  by_cases hij : i = j
  · exact hij
  · have hji : ¬ j = i := fun h => hij h.symm
    simp [hij, hji] at h1 h2
    have := hasym _ _ h1
    simp [h2] at this

end FunCandidates

/-- [variant.ctor]/15 note: `variant<string, string> v("abc");` is
ill-formed, as both alternative types have an equally viable constructor for
the argument. -/
example : (FunCandidates.mk (n := 2) (fun _ => true) (fun _ _ => false)).selected = none := by
  decide

/-- `variant<int, string> v("abc")`: only `FUN(string)` is built, so `T_j`
is `string` ([variant.ctor]/14). -/
example : (FunCandidates.mk (n := 2) (fun i => i.val == 1) (fun _ _ => false)).selected
    = some 1 := by decide

/-- `variant<long, double> v(1.0)`-style resolution: both built, `FUN(T_1)`
better ([variant.ctor]/14). -/
example : (FunCandidates.mk (n := 2) (fun _ => true) (fun i j => i.val == 1 && j.val == 0)).selected
    = some 1 := by decide

/-- [variant.ctor]/15, /19: `template<class T> variant(T&&)` for argument
type `T = argTy`, where `c` gives the `FUN` overload set.
*Constraints*: `sizeof...(Types)` is nonzero;
`is_same_v<remove_cvref_t<T>, variant>` is false; `remove_cvref_t<T>` is not
a specialization of `in_place_type_t` or `in_place_index_t`;
`is_constructible_v<T_j, T>`; `FUN(std::forward<T>(t))` is well-formed.
*Remarks*: noexcept equivalent to `is_nothrow_constructible_v<T_j, T>`. -/
def convertingCtorProps (argTy : Ty) (c : FunCandidates S.types.length) : DeclProps where
  participates :=
    !S.types.isEmpty && T.removeCvref argTy != S.self &&
    !T.isInPlaceTypeSpec (T.removeCvref argTy) && !T.isInPlaceIndexSpec (T.removeCvref argTy) &&
    (match c.selected with
     | some j => T.isConstructible S.types[j] [argTy]
     | none => false)
  noexcept :=
    match c.selected with
    | some j => T.isNothrowConstructible S.types[j] [argTy]
    | none => false

/-- [variant.ctor]/20, /25:
`variant(in_place_type_t<T>, Args&&...)` (`il = none`) and
`variant(in_place_type_t<T>, initializer_list<U>, Args&&...)`
(`il = some U`). *Constraints*: there is exactly one occurrence of `T` in
`Types...` and `is_constructible_v<T, Args...>` (resp.
`is_constructible_v<T, initializer_list<U>&, Args...>`). Both are
`explicit`. -/
def inPlaceTypeCtorProps (t : Ty) (il : Option Ty) (args : List Ty) : DeclProps where
  participates := S.occursExactlyOnce t &&
    T.isConstructible t ((il.map T.initListLRef).toList ++ args)
  explicit := true

/-- [variant.ctor]/30, /35: `variant(in_place_index_t<I>, Args&&...)` and
the `initializer_list<U>` form. *Constraints*: `I < sizeof...(Types)` and
`is_constructible_v<T_I, Args...>` (resp. with `initializer_list<U>&`
first). Both are `explicit`. -/
def inPlaceIndexCtorProps (i : Nat) (il : Option Ty) (args : List Ty) : DeclProps where
  participates := decide (i < S.types.length) &&
    S.altSat i fun t => T.isConstructible t ((il.map T.initListLRef).toList ++ args)
  explicit := true

/-- [variant.ctor]/19, /24, /29, /34, /39 (*Remarks*): the constructor is a
constexpr constructor if the selected constructor of the alternative is a
constexpr constructor (`selectedCtorIsConstexpr`, owned by
[dcl.constexpr]). -/
def initializingCtorIsConstexpr (selectedCtorIsConstexpr : Bool) : Bool := selectedCtorIsConstexpr

/-! ### [variant.dtor] -/

/-- [variant.dtor]/2: if `is_trivially_destructible_v<T_i>` for all `T_i`,
the destructor is trivial. -/
def dtorProps : DeclProps where
  trivial := S.allAlts T.isTriviallyDestructible

/-! ### [variant.assign] -/

/-- [variant.assign]/5: `operator=(const variant&)` is defined as deleted
unless `is_copy_constructible_v<T_i> && is_copy_assignable_v<T_i>` for all
`i`; trivial if `is_trivially_copy_constructible_v<T_i> &&
is_trivially_copy_assignable_v<T_i> && is_trivially_destructible_v<T_i>`
for all `i`. -/
def copyAssignProps : DeclProps where
  deleted := !S.allAlts fun t => T.isCopyConstructible t && T.isCopyAssignable t
  trivial := S.allAlts fun t =>
    T.isTriviallyCopyConstructible t && T.isTriviallyCopyAssignable t && T.isTriviallyDestructible t

/-- [variant.assign]/7, /10: `operator=(variant&&)`. *Constraints*:
`is_move_constructible_v<T_i> && is_move_assignable_v<T_i>` for all `i`.
*Remarks*: trivial if all alternatives are trivially move constructible,
trivially move assignable and trivially destructible; noexcept equivalent
to `is_nothrow_move_constructible_v<T_i> && is_nothrow_move_assignable_v<T_i>`
for all `i`. -/
def moveAssignProps : DeclProps where
  participates := S.allAlts fun t => T.isMoveConstructible t && T.isMoveAssignable t
  trivial := S.allAlts fun t =>
    T.isTriviallyMoveConstructible t && T.isTriviallyMoveAssignable t && T.isTriviallyDestructible t
  noexcept := S.allAlts fun t => T.isNothrowMoveConstructible t && T.isNothrowMoveAssignable t

/-- [variant.assign]/12, /16: `template<class T> operator=(T&&)`.
*Constraints*: `is_same_v<remove_cvref_t<T>, variant>` is false;
`is_assignable_v<T_j&, T> && is_constructible_v<T_j, T>`;
`FUN(std::forward<T>(t))` is well-formed. *Remarks*: noexcept equivalent to
`is_nothrow_assignable_v<T_j&, T> && is_nothrow_constructible_v<T_j, T>`. -/
def convertingAssignProps (argTy : Ty) (c : FunCandidates S.types.length) : DeclProps where
  participates :=
    T.removeCvref argTy != S.self &&
    (match c.selected with
     | some j => T.isAssignableLRef S.types[j] argTy && T.isConstructible S.types[j] [argTy]
     | none => false)
  noexcept :=
    match c.selected with
    | some j => T.isNothrowAssignableLRef S.types[j] argTy &&
        T.isNothrowConstructible S.types[j] [argTy]
    | none => false

/-! ### [variant.mod] -/

/-- [variant.mod]/1, /3: `emplace<T>(Args&&...)` and
`emplace<T>(initializer_list<U>, Args&&...)`. *Constraints*:
`is_constructible_v<T, Args...>` (resp. with `initializer_list<U>&` first)
and `T` occurs exactly once in `Types`. -/
def emplaceTypeProps (t : Ty) (il : Option Ty) (args : List Ty) : DeclProps where
  participates := T.isConstructible t ((il.map T.initListLRef).toList ++ args) &&
    S.occursExactlyOnce t

/-- [variant.mod]/5–6, /12–13: `emplace<I>(Args&&...)` and
`emplace<I>(initializer_list<U>, Args&&...)`. *Mandates*:
`I < sizeof...(Types)`. *Constraints*: `is_constructible_v<T_I, Args...>`
(resp. with `initializer_list<U>&` first). -/
def emplaceIndexProps (i : Nat) (il : Option Ty) (args : List Ty) : DeclProps where
  mandates := decide (i < S.types.length)
  participates := S.altSat i fun t => T.isConstructible t ((il.map T.initListLRef).toList ++ args)

/-- [variant.mod]/2, /4: `emplace<T>(args...)` is equivalent to
`emplace<I>(args...)` where `I` is the zero-based index of `T` in `Types`:
the two have the same constraints whenever `T` occurs exactly once. -/
theorem emplaceType_participates_iff (t : Ty) (il : Option Ty) (args : List Ty)
    (h : S.occursExactlyOnce t = true) :
    (emplaceTypeProps T S t il args).participates
      = (emplaceIndexProps T S (S.indexOf t) il args).participates := by
  have hmem : t ∈ S.types := by
    simp [VariantSig.occursExactlyOnce] at h
    exact List.count_pos_iff.mp (by omega)
  have hlt : S.types.idxOf t < S.types.length := List.idxOf_lt_length_of_mem hmem
  simp [emplaceTypeProps, emplaceIndexProps, VariantSig.altSat, VariantSig.alt,
    VariantSig.indexOf, h, List.getElem?_eq_getElem hlt]

/-! ### [variant.status], [variant.swap] -/

/-- [variant.swap]/1, /5: `swap(variant&)`. *Mandates*:
`is_move_constructible_v<T_i>` for all `i`. *Remarks*: noexcept equivalent
to the AND of `is_nothrow_move_constructible_v<T_i> &&
is_nothrow_swappable_v<T_i>` for all `i`. -/
def swapProps : DeclProps where
  mandates := S.allAlts T.isMoveConstructible
  noexcept := S.allAlts fun t => T.isNothrowMoveConstructible t && T.isNothrowSwappable t

/-- [variant.status]: `valueless_by_exception()` and `index()` are
`constexpr` and `noexcept` (class synopsis, [variant.variant.general]). -/
def statusProps : DeclProps where
  noexcept := true

end TypeLevel

/-! ## Value-level view: operations of the alternatives -/

/-- The observable behavior of the alternative types' own operations, which
`variant` invokes. Each may exit via an exception of type `ε`; the resulting
states are "as defined by the exception safety guarantee" of the
alternative's operation ([variant.assign]/10, [variant.swap]/5), hence part
of the data. -/
structure AltOps (ε : Type) {n : Nat} (Val : Fin n → Type) where
  /-- Direct-initialization of a `T_i` from a const lvalue `T_i`. -/
  copyConstruct : ∀ i, Val i → Except ε (Val i)
  /-- Direct-initialization of a `T_i` from an rvalue `T_i`: the state the
  source is left in, and the new object or the exception. -/
  moveConstruct : ∀ i, Val i → Val i × Except ε (Val i)
  /-- `dst = src` (copy assignment of `T_i`): new state of `dst`, and the
  exception if one was thrown. -/
  copyAssign : ∀ i, (dst src : Val i) → Effect ε (Val i)
  /-- `dst = std::move(src)`: new states of `dst` and `src`. -/
  moveAssign : ∀ i, (dst src : Val i) → Effect ε (Val i × Val i)
  /-- `swap(a, b)` on lvalues of `T_i` ([swappable.requirements]). -/
  swap : ∀ i, (a b : Val i) → Effect ε (Val i × Val i)

namespace VariantState
variable {n : Nat} {Val : Fin n → Type} {ε : Type}

/-! ### [variant.ctor] effects -/

/-- [variant.ctor]/3–5: `variant()` constructs a variant holding a
value-initialized `T_0` (`init` is the outcome of that
value-initialization); throws any exception it throws. -/
def defaultCtor (h : 0 < n) (init : Except ε (Val ⟨0, h⟩)) : Except ε (VariantState n Val) :=
  init.map fun a => some ⟨⟨0, h⟩, a⟩

/-- [variant.ctor]/4: after `variant()`, `valueless_by_exception()` is
`false` and `index()` is `0`. -/
theorem defaultCtor_ensures (npos : Nat) (h : 0 < n) (init : Except ε (Val ⟨0, h⟩))
    {v : VariantState n Val} (hv : defaultCtor h init = .ok v) :
    v.valuelessByException = false ∧ v.index npos = 0 := by
  cases init with
  | error e => simp [defaultCtor, Except.map] at hv
  | ok a =>
    simp [defaultCtor, Except.map] at hv
    subst hv; exact ⟨rfl, rfl⟩

/-- [variant.ctor]/7–8: `variant(const variant& w)`: if `w` holds a value,
holds the same alternative, direct-initialized with `GET<j>(w)`; otherwise
holds no value. Throws any exception thrown by the initialization. -/
def copyCtor (ops : AltOps ε Val) : VariantState n Val → Except ε (VariantState n Val)
  | none => .ok none
  | some ⟨j, b⟩ => (ops.copyConstruct j b).map fun a => some ⟨j, a⟩

/-- [variant.ctor]/7: the copy holds the same alternative as `w`. -/
theorem copyCtor_index (npos : Nat) (ops : AltOps ε Val) (w v : VariantState n Val)
    (h : copyCtor ops w = .ok v) : v.index npos = w.index npos := by
  cases w with
  | none => simp [copyCtor] at h; subst h; rfl
  | some s =>
    obtain ⟨j, b⟩ := s
    simp only [copyCtor] at h
    cases hc : ops.copyConstruct j b with
    | error e => simp [hc, Except.map] at h
    | ok a => simp [hc, Except.map] at h; subst h; rfl

/-- [variant.ctor]/11–12: `variant(variant&& w)`: if `w` holds a value,
holds the same alternative, direct-initialized with `GET<j>(std::move(w))`;
otherwise holds no value. Returns the state `w` is left in together with
the new variant or the exception thrown by the initialization. -/
def moveCtor (ops : AltOps ε Val) :
    VariantState n Val → VariantState n Val × Except ε (VariantState n Val)
  | none => (none, .ok none)
  | some ⟨j, b⟩ =>
    let r := ops.moveConstruct j b
    (some ⟨j, r.1⟩, r.2.map fun a => some ⟨j, a⟩)

/-- [variant.ctor]/11: the moved-from variant still holds the same
alternative (its contained value is moved from, not destroyed). -/
theorem moveCtor_source_index (npos : Nat) (ops : AltOps ε Val) (w : VariantState n Val) :
    (moveCtor ops w).1.index npos = w.index npos := by
  cases w with
  | none => rfl
  | some s => rfl

/-- [variant.ctor]/16–18, /21–23, /26–28, /31–33, /36–38: the converting
constructor and the `in_place_type_t` / `in_place_index_t` constructors
initialize `*this` to hold alternative `j` (`T_j` selected by `FUN`, the
index of `T`, or `I`) and direct-non-list-initialize the contained value
(`init` is the outcome of that initialization); they throw any exception
thrown by it. -/
def initCtor (j : Fin n) (init : Except ε (Val j)) : Except ε (VariantState n Val) :=
  init.map fun a => some ⟨j, a⟩

/-- [variant.ctor]/17, /22, /27, /32, /37: after these constructors
`index()` is `j` (equivalently `holds_alternative<T_j>(*this)`). -/
theorem initCtor_ensures (npos : Nat) (j : Fin n) (init : Except ε (Val j))
    {v : VariantState n Val} (hv : initCtor j init = .ok v) : v.index npos = j.val := by
  cases init with
  | error e => simp [initCtor, Except.map] at hv
  | ok a => simp [initCtor, Except.map] at hv; subst hv; rfl

/-- [variant.ctor]/18 etc. (*Throws*): the constructor exits via an
exception exactly when the initialization of the contained value does, with
the same exception. -/
theorem initCtor_throws (j : Fin n) (init : Except ε (Val j)) (e : ε) :
    initCtor (n := n) j init = .error e ↔ init = .error e := by
  cases init <;> simp [initCtor, Except.map]

/-! ### [variant.dtor] -/

/-- [variant.dtor]/1: `~variant()` destroys the currently contained value
if `valueless_by_exception()` is `false`: the list of contained values
destroyed. -/
def dtorDestroys : VariantState n Val → List (Σ i : Fin n, Val i)
  | none => []
  | some s => [s]

/-! ### [variant.mod] effects -/

/-- [variant.mod]/7–11, /14–18: `emplace<I>(args...)`. Destroys the
currently contained value if any, then direct-non-list-initializes the
contained value of type `T_I` (`init` is the outcome). On success the
variant holds the new value and a reference to it is returned. If the
initialization throws, that exception is thrown and the variant *is
permitted to* not hold a value: the post-state is not otherwise
constrained by the draft. -/
def EmplaceSpec (I : Fin n) (init : Except ε (Val I)) (post : VariantState n Val)
    (ret : Except ε (Val I)) : Prop :=
  match init with
  | .ok a => post = some ⟨I, a⟩ ∧ ret = .ok a
  | .error e => ret = .error e

/-- A reference behavior for `emplace<I>` that leaves the variant valueless
when the initialization throws ([variant.mod]/11, [variant.status]/2
note). -/
def emplace (I : Fin n) (init : Except ε (Val I)) : VariantState n Val × Except ε (Val I) :=
  match init with
  | .ok a => (some ⟨I, a⟩, .ok a)
  | .error e => (none, .error e)

/-- The reference `emplace` satisfies [variant.mod]/7–11. -/
theorem emplace_spec (I : Fin n) (init : Except ε (Val I)) :
    EmplaceSpec I init (emplace I init).1 (emplace I init).2 := by
  cases init <;> simp [EmplaceSpec, emplace]

/-- [variant.mod]/8, /15: if `emplace<I>` returns, `index()` is `I`. -/
theorem EmplaceSpec.ensures (npos : Nat) {I : Fin n} {init : Except ε (Val I)}
    {post : VariantState n Val} {ret : Except ε (Val I)} (h : EmplaceSpec I init post ret)
    {a : Val I} (hr : ret = .ok a) : post.index npos = I.val ∧ post = some ⟨I, a⟩ := by
  cases init with
  | error e => simp [EmplaceSpec] at h; simp [h] at hr
  | ok b =>
    simp only [EmplaceSpec] at h
    obtain ⟨hp, hret⟩ := h
    rw [hret] at hr
    cases hr
    exact ⟨by rw [hp]; rfl, hp⟩

/-- [variant.mod]/10, /17: `emplace<I>` throws exactly the exception thrown
during the initialization of the contained value. -/
theorem EmplaceSpec.throws {I : Fin n} {init : Except ε (Val I)}
    {post : VariantState n Val} {ret : Except ε (Val I)} (h : EmplaceSpec I init post ret)
    (e : ε) : ret = .error e ↔ init = .error e := by
  cases init with
  | error e' => simp [EmplaceSpec] at h; simp [h]
  | ok b => simp only [EmplaceSpec] at h; simp [h.2]

/-- [variant.status]/2 note: `variant<float, int> v{12.f}; v.emplace<1>(S());`
where the conversion throws `42` can leave `v` valueless. -/
example :
    let Val : Fin 2 → Type := fun _ => Int
    (emplace (Val := Val) (ε := Nat) 1 (.error 42)).1.valuelessByException = true := rfl

/-! ### [variant.assign] effects -/

/-- [variant.assign]/6, /8–10: `operator=(variant&& rhs)`, with `j` being
`rhs.index()`. Returns the new states of `*this` and `rhs` and the
exception, if any.
* Neither holds a value: no effect.
* `*this` holds a value but `rhs` does not: destroys it; `*this` holds no
  value.
* `index() == j`: assigns `GET<j>(std::move(rhs))` to the contained value
  (on exception the state is as defined by `T_j`'s move assignment and
  `index()` remains `j`).
* Otherwise equivalent to `emplace<j>(GET<j>(std::move(rhs)))`; if `T_j`'s
  move construction throws, the variant holds no value. -/
def moveAssign (ops : AltOps ε Val) :
    VariantState n Val → VariantState n Val → Effect ε (VariantState n Val × VariantState n Val)
  | none, none => ((none, none), none)
  | some _, none => ((none, none), none)
  | none, some ⟨j, b⟩ =>
    let r := ops.moveConstruct j b
    match r.2 with
    | .ok c => ((some ⟨j, c⟩, some ⟨j, r.1⟩), none)
    | .error e => ((none, some ⟨j, r.1⟩), some e)
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    if h : i = j then
      let r := ops.moveAssign j (h ▸ a) b
      ((some ⟨j, r.1.1⟩, some ⟨j, r.1.2⟩), r.2)
    else
      let r := ops.moveConstruct j b
      match r.2 with
      | .ok c => ((some ⟨j, c⟩, some ⟨j, r.1⟩), none)
      | .error e => ((none, some ⟨j, r.1⟩), some e)

/-- [variant.assign]/8: if move assignment returns, `*this` holds the
alternative `rhs` held (`index() == j`). -/
theorem moveAssign_index (npos : Nat) (ops : AltOps ε Val) (v rhs : VariantState n Val)
    (h : (moveAssign ops v rhs).2 = none) :
    (moveAssign ops v rhs).1.1.index npos = rhs.index npos := by
  match v, rhs with
  | none, none => rfl
  | some _, none => rfl
  | none, some ⟨j, b⟩ =>
    simp only [moveAssign] at h ⊢
    split <;> simp_all [index]
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    simp only [moveAssign] at h ⊢
    split
    · rfl
    · split <;> simp_all [index]

/-- [variant.assign]/10, first bullet: if an exception is thrown during
`T_j`'s move construction (the type-changing case), the variant holds no
value. -/
theorem moveAssign_construct_throws (ops : AltOps ε Val) (v : VariantState n Val)
    (j : Fin n) (b : Val j) (hne : ∀ i a, v = some ⟨i, a⟩ → i ≠ j) (e : ε)
    (hthrow : (ops.moveConstruct j b).2 = .error e) :
    (moveAssign ops v (some ⟨j, b⟩)).1.1 = none ∧ (moveAssign ops v (some ⟨j, b⟩)).2 = some e := by
  match v with
  | none => simp [moveAssign, hthrow]
  | some ⟨i, a⟩ =>
    have : i ≠ j := hne i a rfl
    simp [moveAssign, this, hthrow]

/-- [variant.assign]/10, second bullet: if an exception is thrown during
`T_j`'s move assignment, `index()` will be `j`. -/
theorem moveAssign_assign_throws (npos : Nat) (ops : AltOps ε Val) (j : Fin n) (a b : Val j) :
    (moveAssign ops (some ⟨j, a⟩) (some ⟨j, b⟩)).1.1.index npos = j.val := by
  simp [moveAssign, index]

/-- [variant.assign]/1–2, /4: `operator=(const variant& rhs)`, with `j` being
`rhs.index()`; `post` is the new state of `*this` and `exn` the exception
thrown, if any.
* Neither holds a value: no effect.
* `*this` holds a value but `rhs` does not: destroys it; `*this` holds no
  value.
* `index() == j`: assigns the value contained in `rhs` to the value
  contained in `*this`.
* Otherwise, if `is_nothrow_copy_constructible_v<T_j>` or
  `!is_nothrow_move_constructible_v<T_j>` (`direct j`): equivalent to
  `emplace<j>(GET<j>(rhs))`.
* Otherwise equivalent to `operator=(variant(rhs))`. -/
def CopyAssignSpec (ops : AltOps ε Val) (direct : Fin n → Bool)
    (pre rhs post : VariantState n Val) (exn : Option ε) : Prop :=
  let typeChanging (j : Fin n) (b : Val j) : Prop :=
    if direct j then
      ∃ ret, EmplaceSpec j (ops.copyConstruct j b) post ret ∧
        exn = (match ret with | .ok _ => none | .error e => some e)
    else
      match ops.copyConstruct j b with
      | .error e => post = pre ∧ exn = some e
      | .ok tmp =>
        post = (moveAssign ops pre (some ⟨j, tmp⟩)).1.1 ∧
        exn = (moveAssign ops pre (some ⟨j, tmp⟩)).2
  match pre, rhs with
  | none, none => post = none ∧ exn = none
  | some _, none => post = none ∧ exn = none
  | none, some ⟨j, b⟩ => typeChanging j b
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    if h : i = j then
      post = some ⟨j, (ops.copyAssign j (h ▸ a) b).1⟩ ∧ exn = (ops.copyAssign j (h ▸ a) b).2
    else typeChanging j b

/-- [variant.assign]/2, fourth bullet: the condition under which the
type-changing copy assignment emplaces directly, from the traits of `T_j`. -/
def copyAssignDirect {Ty : Type} (T : Traits Ty) (types : List Ty) (j : Fin types.length) : Bool :=
  T.isNothrowCopyConstructible types[j] || !T.isNothrowMoveConstructible types[j]

/-- [variant.assign]/3: if copy assignment returns,
`index() == rhs.index()`. -/
theorem CopyAssignSpec.ensures (npos : Nat) {ops : AltOps ε Val} {direct : Fin n → Bool}
    {pre rhs post : VariantState n Val} {exn : Option ε}
    (h : CopyAssignSpec ops direct pre rhs post exn) (hok : exn = none) :
    post.index npos = rhs.index npos := by
  subst hok
  have tc : ∀ (j : Fin n) (b : Val j),
      (if direct j then
        ∃ ret, EmplaceSpec j (ops.copyConstruct j b) post ret ∧
          (none : Option ε) = (match ret with | .ok _ => none | .error e => some e)
      else
        match ops.copyConstruct j b with
        | .error e => post = pre ∧ (none : Option ε) = some e
        | .ok tmp =>
          post = (moveAssign ops pre (some ⟨j, tmp⟩)).1.1 ∧
          none = (moveAssign ops pre (some ⟨j, tmp⟩)).2) → post.index npos = j.val := by
    intro j b hh
    split at hh
    · obtain ⟨ret, hs, hr⟩ := hh
      cases ret with
      | error e => simp at hr
      | ok a => exact (hs.ensures npos rfl).1
    · split at hh
      · simp at hh
      · obtain ⟨hp, he⟩ := hh
        rw [hp]
        exact moveAssign_index npos ops pre _ he.symm
  match pre, rhs with
  | none, none => simp [CopyAssignSpec] at h; simp [h]
  | some _, none => simp [CopyAssignSpec] at h; simp [h]
  | none, some ⟨j, b⟩ => exact tc j b h
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    simp only [CopyAssignSpec] at h
    split at h
    · rw [h.1]; rfl
    · exact tc j b h

/-- [variant.assign]/13, second and third bullets: the type-changing case of
`operator=(T&&)`. If `direct`, equivalent to
`emplace<j>(std::forward<T>(t))`; otherwise equivalent to
`emplace<j>(T_j(std::forward<T>(t)))` (a temporary is constructed first, so
if that throws `*this` is unchanged). -/
def ConvertingAssignTypeChanging (ops : AltOps ε Val) (j : Fin n)
    (construct : Except ε (Val j)) (direct : Bool)
    (pre post : VariantState n Val) (exn : Option ε) : Prop :=
  if direct then
    ∃ ret, EmplaceSpec j construct post ret ∧
      exn = (match ret with | .ok _ => none | .error e => some e)
  else
    match construct with
    | .error e => post = pre ∧ exn = some e
    | .ok tmp =>
      ∃ ret, EmplaceSpec j (ops.moveConstruct j tmp).2 post ret ∧
        exn = (match ret with | .ok _ => none | .error e => some e)

/-- [variant.assign]/13–16: `operator=(T&& t)` where `T_j` is the
alternative selected by `FUN`. `assign a` is the outcome of assigning
`std::forward<T>(t)` to a contained `T_j` value `a`; `construct` the outcome
of initializing a `T_j` from `std::forward<T>(t)`; `direct` is
`is_nothrow_constructible_v<T_j, T> || !is_nothrow_move_constructible_v<T_j>`.
* `*this` holds a `T_j`: assigns to the contained value (if that throws,
  `valueless_by_exception()` will be `false`).
* Otherwise see `ConvertingAssignTypeChanging`. -/
def ConvertingAssignSpec (ops : AltOps ε Val) (j : Fin n) (assign : Val j → Effect ε (Val j))
    (construct : Except ε (Val j)) (direct : Bool)
    (pre post : VariantState n Val) (exn : Option ε) : Prop :=
  match pre with
  | none => ConvertingAssignTypeChanging ops j construct direct pre post exn
  | some ⟨i, a⟩ =>
    if h : i = j then post = some ⟨j, (assign (h ▸ a)).1⟩ ∧ exn = (assign (h ▸ a)).2
    else ConvertingAssignTypeChanging ops j construct direct pre post exn

/-- [variant.assign]/13: the condition for emplacing directly, from the
traits of `T_j` and the argument type. -/
def convertingAssignDirect {Ty : Type} (T : Traits Ty) (tj argTy : Ty) : Bool :=
  T.isNothrowConstructible tj [argTy] || !T.isNothrowMoveConstructible tj

/-- [variant.assign]/14: if `operator=(T&&)` returns,
`holds_alternative<T_j>(*this)` is `true`. -/
theorem ConvertingAssignSpec.ensures (npos : Nat) {ops : AltOps ε Val} {j : Fin n}
    {assign : Val j → Effect ε (Val j)} {construct : Except ε (Val j)} {direct : Bool}
    {pre post : VariantState n Val} {exn : Option ε}
    (h : ConvertingAssignSpec ops j assign construct direct pre post exn) (hok : exn = none) :
    post.index npos = j.val := by
  subst hok
  have tc : ConvertingAssignTypeChanging ops j construct direct pre post none →
      post.index npos = j.val := by
    intro hh
    unfold ConvertingAssignTypeChanging at hh
    split at hh
    · obtain ⟨ret, hs, hr⟩ := hh
      cases ret with
      | error e => simp at hr
      | ok a => exact (hs.ensures npos rfl).1
    · split at hh
      · simp at hh
      · obtain ⟨ret, hs, hr⟩ := hh
        cases ret with
        | error e => simp at hr
        | ok a => exact (hs.ensures npos rfl).1
  match pre with
  | none => exact tc h
  | some ⟨i, a⟩ =>
    simp only [ConvertingAssignSpec] at h
    split at h
    · rw [h.1]; rfl
    · exact tc h

/-- [variant.assign]/16, first bullet: if an exception is thrown during the
assignment to the contained `T_j` value, `valueless_by_exception()` will be
`false`. -/
theorem ConvertingAssignSpec.same_alt_not_valueless {ops : AltOps ε Val} {j : Fin n}
    {assign : Val j → Effect ε (Val j)} {construct : Except ε (Val j)} {direct : Bool}
    {a : Val j} {post : VariantState n Val} {exn : Option ε}
    (h : ConvertingAssignSpec ops j assign construct direct (some ⟨j, a⟩) post exn) :
    post.valuelessByException = false := by
  simp [ConvertingAssignSpec] at h
  rw [h.1]; rfl

/-! ### [variant.swap] effects -/

/-- [variant.swap]/2: *Preconditions*: each `T_i` meets the
*Cpp17Swappable* requirements ([swappable.requirements]); violating a
library precondition is undefined behavior ([structure.specifications]). -/
def swapBehavior (allSwappable : Bool) : BehaviorClass :=
  if allSwappable then .defined else .undefined

/-- [variant.swap]/3–5: `swap(variant& rhs)`; `l'`, `r'` are the new states
of `*this` and `rhs`, `exn` the exception thrown, if any.
* Both valueless: no effect.
* `index() == rhs.index()`: calls `swap(GET<i>(*this), GET<i>(rhs))`; an
  exception it throws is propagated and the states are those determined by
  `swap` for `T_i`.
* Otherwise exchanges the values of `rhs` and `*this`; only an exception
  thrown by the move constructor of `T_i` or `T_j` can be thrown, in which
  case the states are those determined by `variant`'s move constructor
  (unconstrained here). -/
def SwapSpec (ops : AltOps ε Val) (l r l' r' : VariantState n Val) (exn : Option ε) : Prop :=
  let moveThrows (e : ε) (s : VariantState n Val) : Prop :=
    ∃ i a, s.isSome ∧ s.map Sigma.fst = some i ∧ (ops.moveConstruct i a).2 = .error e
  let exchange : Prop :=
    match exn with
    | none => l' = r ∧ r' = l
    | some e => moveThrows e l ∨ moveThrows e r
  match l, r with
  | none, none => l' = none ∧ r' = none ∧ exn = none
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    if h : i = j then
      let res := ops.swap j (h ▸ a) b
      l' = some ⟨j, res.1.1⟩ ∧ r' = some ⟨j, res.1.2⟩ ∧ exn = res.2
    else exchange
  | _, _ => exchange

/-- [variant.swap]/3: when no exception is thrown and the alternatives'
`swap` exchanges values, `swap` exchanges the states of the two
variants. -/
theorem SwapSpec.exchanges {ops : AltOps ε Val}
    (hswap : ∀ i a b, (ops.swap i a b).2 = none → (ops.swap i a b).1 = (b, a))
    {l r l' r' : VariantState n Val} (h : SwapSpec ops l r l' r' none) : l' = r ∧ r' = l := by
  match l, r with
  | none, none => simp [SwapSpec] at h; simp [h]
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    simp only [SwapSpec] at h
    split at h
    · rename_i hij
      subst hij
      obtain ⟨h1, h2, h3⟩ := h
      have := hswap _ _ _ h3.symm
      simp [h1, h2, this]
    · exact h
  | none, some _ => simpa [SwapSpec] using h
  | some _, none => simpa [SwapSpec] using h

end VariantState

end CppStd.Utilities.Part04
