import CppStd.Utilities.Part02.Types

/-!
# [tuple.tuple.general], [tuple.cnstr]

The class template `tuple`: abstract state, the properties of
[tuple.tuple.general], and the constructors.
-/

namespace CppStd.Utilities.Part02

open CppStd Ty

/-! ## Parameters owned by other clauses -/

/-- The comparison category types of [cmp.categories], ordered from weakest
to strongest. -/
inductive CmpCat where
  | partialOrdering | weakOrdering | strongOrdering
  deriving DecidableEq, Repr

/-- The type traits and type-level queries that [tuple] uses and that are
defined in other clauses. They are parameters of every rule here. -/
structure Traits where
  /-- `is_constructible_v<T, Args...>` ([meta.unary.prop]). -/
  isConstructible : Ty → List Ty → Bool
  /-- `is_nothrow_constructible_v<T, Args...>` ([meta.unary.prop]). -/
  isNothrowConstructible : Ty → List Ty → Bool
  /-- `is_convertible_v<From, To>` ([meta.rel]). -/
  isConvertible : Ty → Ty → Bool
  /-- `is_assignable_v<T, U>` ([meta.unary.prop]). -/
  isAssignable : Ty → Ty → Bool
  /-- `is_nothrow_assignable_v<T, U>` ([meta.unary.prop]). -/
  isNothrowAssignable : Ty → Ty → Bool
  /-- `is_swappable_v<T>` ([meta.unary.prop]). -/
  isSwappable : Ty → Bool
  /-- `is_nothrow_swappable_v<T>` ([meta.unary.prop]). -/
  isNothrowSwappable : Ty → Bool
  /-- `is_trivially_destructible_v<T>` ([meta.unary.prop]). -/
  isTriviallyDestructible : Ty → Bool
  /-- `reference_constructs_from_temporary_v<T, U>` ([meta.unary.prop]). -/
  refConstructsFromTemporary : Ty → Ty → Bool
  /-- Whether `T` is copy-list-initializable from an empty list, i.e. whether
  `const T&` can be initialized with `{}` ([dcl.init.list]; [tuple.cnstr]/8). -/
  copyListInitFromEmpty : Ty → Bool
  /-- Whether `T` is a structural type ([temp.param]). -/
  isStructural : Ty → Bool
  /-- Whether initializing a `T` from an expression of the given `decltype`
  is constexpr-suitable ([dcl.constexpr]). -/
  constexprSuitableInit : Ty → Ty → Bool
  /-- `common_reference_t<T, U>` if it denotes a type ([meta.trans.other]). -/
  commonReference : Ty → Ty → Option Ty
  /-- `common_type_t<T, U>` if it denotes a type ([meta.trans.other]). -/
  commonType : Ty → Ty → Option Ty
  /-- Whether a type meets the *Cpp17Allocator* requirements
  ([allocator.requirements.general]). -/
  meetsAllocator : Ty → Bool
  /-- Whether, for const lvalues `a` of type `T` and `b` of type `U`,
  `a == b` is a valid expression whose type models *boolean-testable*
  ([concept.booleantestable]). -/
  eqComparable : Ty → Ty → Bool
  /-- *synth-three-way-result*`<T, U>` ([expos.only.entity]), if valid. -/
  synthThreeWayResult : Ty → Ty → Option CmpCat
  /-- `invoke_result_t<F, Args...>` if `INVOKE` is well-formed
  ([meta.trans.other], [func.require]). -/
  invokeResult : Ty → List Ty → Option Ty
  /-- `is_nothrow_invocable_v<F, Args...>` ([meta.rel]). -/
  isNothrowInvocable : Ty → List Ty → Bool

namespace Traits

variable (tr : Traits)

/-- `is_default_constructible_v<T>` ([meta.unary.prop]):
`is_constructible_v<T>`. -/
def isDefaultConstructible (t : Ty) : Bool := tr.isConstructible t []

/-- `is_copy_constructible_v<T>` ([meta.unary.prop]):
`is_constructible_v<T, const T&>`. -/
def isCopyConstructible (t : Ty) : Bool := tr.isConstructible t [addLRef (addConst t)]

/-- `is_nothrow_copy_constructible_v<T>` ([meta.unary.prop]). -/
def isNothrowCopyConstructible (t : Ty) : Bool :=
  tr.isNothrowConstructible t [addLRef (addConst t)]

/-- `is_move_constructible_v<T>` ([meta.unary.prop]):
`is_constructible_v<T, T&&>`. -/
def isMoveConstructible (t : Ty) : Bool := tr.isConstructible t [addRRef t]

/-- `is_copy_assignable_v<T>` ([meta.unary.prop]):
`is_assignable_v<T&, const T&>`. -/
def isCopyAssignable (t : Ty) : Bool := tr.isAssignable (addLRef t) (addLRef (addConst t))

/-- `is_move_assignable_v<T>` ([meta.unary.prop]):
`is_assignable_v<T&, T&&>`. -/
def isMoveAssignable (t : Ty) : Bool := tr.isAssignable (addLRef t) (addRRef t)

/-- `is_nothrow_move_assignable_v<T>` ([meta.unary.prop]). -/
def isNothrowMoveAssignable (t : Ty) : Bool :=
  tr.isNothrowAssignable (addLRef t) (addRRef t)

end Traits

/-- Pointwise conjunction over two packs of the same length, as in
`(P<Types, UTypes> && ...)`; `false` when the packs differ in length (the
expansion would be ill-formed). -/
def all2 {α β : Type} (p : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) => p x y

/-- Pointwise disjunction over two packs, as in `(P<Types, UTypes> || ...)`. -/
def any2 {α β : Type} (p : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  (xs.zip ys).any fun (x, y) => p x y

/-! ## [tuple.general]/1, [tuple.tuple.general]: abstract state -/

/-- [tuple.general]/1: a `tuple<Types...>` is a heterogeneous, fixed-size
collection of values, one element per template argument. `V` is the type of
element values (for an element of reference type, the value identifies the
referenced object or function). -/
structure Tuple (V : Type) (types : List Ty) where
  /-- The element values, in order. -/
  elems : List V
  /-- One element for each type in `Types`. -/
  size_eq : elems.length = types.length

namespace Tuple

variable {V : Type} {types : List Ty}

/-- [tuple.elem]/2: `get<I>(t)` denotes the `I`th element of `t`,
zero-based; defined when the *Mandates* `I < sizeof...(Types)` of /1 holds. -/
def get (t : Tuple V types) (i : Nat) (h : i < types.length) : V :=
  t.elems[i]'(by rw [t.size_eq]; exact h)

/-- [tuple.elem]/6: `get<T>(t)` denotes the element corresponding to the
type `T`; defined when `T` occurs exactly once in `Types` (/5). -/
def getByType (t : Tuple V types) (ty : Ty) : Option V :=
  (getByTypeIndex ty types).bind fun i => t.elems[i]?

/-- The empty tuple `tuple<>`. -/
def empty : Tuple V [] := ⟨[], rfl⟩

/-- [tuple.general]/1: tuples are fixed-size — the number of elements is
`sizeof...(Types)`, i.e. `tuple_size_v<tuple<Types...>>`. -/
theorem size_eq_tupleSize (t : Tuple V types) :
    tupleSize (tup types) = some t.elems.length := by
  simp [t.size_eq]

/-- [tuple.elem]/2, /6: both forms of `get` agree on the element selected. -/
theorem getByType_eq_get (t : Tuple V types) (ty : Ty) (i : Nat)
    (h : getByTypeIndex ty types = some i) (hi : i < types.length) :
    t.getByType ty = some (t.get i hi) := by
  simp [getByType, h, get, t.size_eq, hi]

end Tuple

/-- [tuple.tuple.general]/1: if a program declares an explicit or partial
specialization of `tuple`, the program is ill-formed, no diagnostic
required. -/
def specializationConformance (declaresTupleSpecialization : Bool) : Conformance :=
  if declaresTupleSpecialization then .illFormedNDR else .wellFormed

/-- [tuple.tuple.general]/2: `tuple<Types...>` is designated a structural
type if each type in `Types` is a structural type. -/
def isStructuralTuple (tr : Traits) (types : List Ty) : Bool :=
  types.all tr.isStructural

/-- [tuple.tuple.general]/2: two values `x` and `y` of type
`tuple<Types...>` are template-argument-equivalent iff for every `I` in
`[0, sizeof...(Types))`, either `Types...[I]` is a reference type and
`get<I>(x)`, `get<I>(y)` refer to the same object or function, or otherwise
the referenced objects are template-argument-equivalent ([temp.type]).
`sameEntity` and `tae` are the relations of [temp.type] on element values. -/
def TemplateArgEquivalent {V : Type} (sameEntity : V → V → Prop) (tae : Ty → V → V → Prop)
    {types : List Ty} (x y : Tuple V types) : Prop :=
  ∀ (i : Nat) (h : i < types.length),
    if types[i].isRef then sameEntity (x.get i h) (y.get i h)
    else tae types[i] (x.get i h) (y.get i h)

/-- [tuple.tuple.general]/2: template-argument-equivalence of tuples is
reflexive when the element relations are. -/
theorem TemplateArgEquivalent.refl {V : Type} {sameEntity : V → V → Prop}
    {tae : Ty → V → V → Prop} (hs : ∀ a, sameEntity a a) (ht : ∀ T a, tae T a a)
    {types : List Ty} (x : Tuple V types) : TemplateArgEquivalent sameEntity tae x x := by
  intro i h
  split
  · exact hs _
  · exact ht _ _

/-- [tuple.tuple.general]/2: ... and symmetric when the element relations
are. -/
theorem TemplateArgEquivalent.symm {V : Type} {sameEntity : V → V → Prop}
    {tae : Ty → V → V → Prop} (hs : ∀ a b, sameEntity a b → sameEntity b a)
    (ht : ∀ T a b, tae T a b → tae T b a)
    {types : List Ty} {x y : Tuple V types} (hxy : TemplateArgEquivalent sameEntity tae x y) :
    TemplateArgEquivalent sameEntity tae y x := by
  intro i h
  have := hxy i h
  split
  · rename_i hr; simp only [hr, ite_true] at this; exact hs _ _ this
  · rename_i hr; simp only [hr, Bool.false_eq_true, ite_false] at this; exact ht _ _ _ this

/-- [tuple.tuple.general]/2: ... and transitive when the element relations
are. -/
theorem TemplateArgEquivalent.trans {V : Type} {sameEntity : V → V → Prop}
    {tae : Ty → V → V → Prop} (hs : ∀ a b c, sameEntity a b → sameEntity b c → sameEntity a c)
    (ht : ∀ T a b c, tae T a b → tae T b c → tae T a c)
    {types : List Ty} {x y z : Tuple V types} (hxy : TemplateArgEquivalent sameEntity tae x y)
    (hyz : TemplateArgEquivalent sameEntity tae y z) :
    TemplateArgEquivalent sameEntity tae x z := by
  intro i h
  have h1 := hxy i h
  have h2 := hyz i h
  split
  · rename_i hr; simp only [hr, ite_true] at h1 h2; exact hs _ _ _ h1 h2
  · rename_i hr; simp only [hr, Bool.false_eq_true, ite_false] at h1 h2; exact ht _ _ _ _ h1 h2

/-! ### Deduction guides ([tuple.tuple.general] synopsis) -/

/-- The five deduction guides declared after the class definition in
[tuple.tuple.general], applied to the (decayed, by-value) argument types of
a class template argument deduction `tuple(args...)`:

* `tuple(UTypes...) -> tuple<UTypes...>`
* `tuple(pair<T1, T2>) -> tuple<T1, T2>`
* `tuple(allocator_arg_t, Alloc, UTypes...) -> tuple<UTypes...>`
* `tuple(allocator_arg_t, Alloc, pair<T1, T2>) -> tuple<T1, T2>`
* `tuple(allocator_arg_t, Alloc, tuple<UTypes...>) -> tuple<UTypes...>`

Where several guides match, the more specialized one is selected
([over.match.best], [temp.func.order]); this function returns the type
deduced by that guide. Candidates from constructors ([over.match.class.deduct])
are not modelled. -/
def deductionGuide : List Ty → Ty
  | [pair t1 t2] => tup [t1, t2]
  | [allocatorArgT, _, pair t1 t2] => tup [t1, t2]
  | [allocatorArgT, _, tuple us] => tuple us
  | allocatorArgT :: _ :: us => tup us
  | us => tup us

#guard deductionGuide [int, double] = tup [int, double]
#guard deductionGuide [pair int double] = tup [int, double]
#guard deductionGuide [allocatorArgT, .class_ ⟨0⟩, int, char] = tup [int, char]
#guard deductionGuide [allocatorArgT, .class_ ⟨0⟩, pair int char] = tup [int, char]
#guard deductionGuide [allocatorArgT, .class_ ⟨0⟩, tup [int, char]] = tup [int, char]
#guard deductionGuide [] = tup []

/-! ## [tuple.cnstr] Construction -/

/-- The four cv/ref forms `T&`, `const T&`, `T&&`, `const T&&` in which the
converting constructors of [tuple.cnstr] take their `tuple<UTypes...>` or
`pair<U1, U2>` argument. -/
inductive ParamForm where
  | lref | constLref | rref | constRref
  deriving DecidableEq, Repr

/-- `decltype(u)` for a parameter `u` declared with the given form. -/
def ParamForm.apply : ParamForm → Ty → Ty
  | .lref, t => Ty.lref t
  | .constLref, t => Ty.lref (addConst t)
  | .rref, t => Ty.rref t
  | .constRref, t => Ty.rref (addConst t)

/-- The constructors of `tuple<Types...>` declared in the class synopsis of
[tuple.tuple.general] (without the leading `allocator_arg_t, const Alloc&`
parameters of the allocator-extended forms, see `Ctor`). -/
inductive CtorKind where
  /-- `tuple()` — [tuple.cnstr]/6–8. -/
  | default
  /-- `tuple(const Types&...)` — [tuple.cnstr]/9–11. -/
  | copyElems
  /-- `template<class... UTypes> tuple(UTypes&&...)` with the deduced
  `UTypes` — [tuple.cnstr]/12–15. -/
  | convElems (us : List Ty)
  /-- `tuple(const tuple&) = default` — [tuple.cnstr]/16–17. -/
  | copy
  /-- `tuple(tuple&&) = default` — [tuple.cnstr]/18–19. -/
  | move
  /-- `tuple(tuple<UTypes...>&)`, `(const tuple<UTypes...>&)`,
  `(tuple<UTypes...>&&)`, `(const tuple<UTypes...>&&)` — [tuple.cnstr]/20–23. -/
  | convTuple (q : ParamForm) (us : List Ty)
  /-- `tuple(pair<U1, U2>&)` and its three siblings — [tuple.cnstr]/24–27. -/
  | convPair (q : ParamForm) (u1 u2 : Ty)
  /-- `template<tuple-like UTuple> tuple(UTuple&&)` with the deduced
  `UTuple` — [tuple.cnstr]/28–31. -/
  | tupleLike (u : Ty)
  deriving DecidableEq, Repr

/-- A constructor of `tuple<Types...>`: one of the `CtorKind`s, or its
allocator-extended form `tuple(allocator_arg_t, const Alloc& a, ...)` with
the given `Alloc` ([tuple.cnstr]/32–33). -/
structure Ctor where
  kind : CtorKind
  /-- `some Alloc` for the allocator-extended form. -/
  alloc : Option Ty := none
  deriving DecidableEq, Repr

/-- How one element is initialized by a constructor. -/
inductive Init where
  /-- Value-initialization ([dcl.init.general]). -/
  | value
  /-- Direct-initialization from an expression `e` with `decltype((e)) = src`. -/
  | from (src : Ty)
  deriving DecidableEq, Repr

namespace CtorKind

variable (tr : Traits) (types : List Ty)

/-- `decltype(get<I>(FWD(u)))...` for the argument of the tuple, pair and
tuple-like converting constructors; `FWD(u)` is `static_cast<decltype(u)>(u)`
([tuple.cnstr]/20, /24) resp. `std::forward<UTuple>(u)` (/28), whose
`decltype` is `decltype(u)&&` after reference collapsing. -/
def sourceTypes : CtorKind → List Ty
  | convTuple q us => getTypes (addRRef (q.apply (tup us)))
  | convPair q u1 u2 => getTypes (addRRef (q.apply (pair u1 u2)))
  | tupleLike u => getTypes (addRRef u)
  | _ => []

/-- *Effects* of each constructor, as the initializer of each element in
order ([tuple.cnstr]/1: `i` ranges over `[0, sizeof...(Types))` in order):

* /7 value-initializes each element;
* /10 initializes each element with the value of the corresponding
  parameter (of type `const Tᵢ&`);
* /14 with the corresponding value in `std::forward<UTypes>(u)`;
* /17 with the corresponding element of `u` (a `const tuple&`);
* /19 with `std::forward<Tᵢ>(get<i>(u))`;
* /22, /26, /30 with `get<i>(FWD(u))`. -/
def inits : CtorKind → List Init
  | default => types.map fun _ => .value
  | copyElems => types.map fun t => .from (addLRef (addConst t))
  | convElems us => us.map fun u => .from (addRRef u)
  | copy => types.map fun t => .from (addLRef (addConst t))
  | move => types.map fun t => .from (addRRef t)
  | k => k.sourceTypes.map .from

/-- [tuple.cnstr]/12: the exposition-only *disambiguating-constraint* of
`tuple(UTypes&&...)`:
* `negation<is_same<remove_cvref_t<U₀>, tuple>>` if `sizeof...(Types)` is 1;
* otherwise `!is_same_v<remove_cvref_t<U₀>, allocator_arg_t> ||
  is_same_v<remove_cvref_t<T₀>, allocator_arg_t>` if `sizeof...(Types)` is 2
  or 3;
* otherwise `true_type`. -/
def disambiguatingConstraint (us : List Ty) : Bool :=
  match types, us with
  | [_], u0 :: _ => u0.removeCVRef != tup types
  | [t0, _], u0 :: _ | [t0, _, _], u0 :: _ =>
    u0.removeCVRef != allocatorArgT || t0.removeCVRef == allocatorArgT
  | _, _ => true

/-- *Constraints* of each constructor ([tuple.cnstr]/6, /9, /13, /18, /21,
/25, /29); the constructor does not participate in overload resolution when
this is `false`. The copy constructor has a *Mandates* instead (/16). -/
def constraints : CtorKind → Bool
  -- /6: `is_default_constructible_v<Tᵢ>` for all `i`.
  | default => types.all tr.isDefaultConstructible
  -- /9: `sizeof...(Types) ≥ 1` and `is_copy_constructible_v<Tᵢ>` for all `i`.
  | copyElems => decide (1 ≤ types.length) && types.all tr.isCopyConstructible
  -- /13: same size, `sizeof...(Types) ≥ 1`, and
  -- `conjunction_v<disambiguating-constraint, is_constructible<Types, UTypes>...>`.
  | convElems us =>
    types.length == us.length && decide (1 ≤ types.length) &&
      (disambiguatingConstraint types us && all2 (fun t u => tr.isConstructible t [u]) types us)
  | copy => true
  -- /18: `is_move_constructible_v<Tᵢ>` for all `i`.
  | move => types.all tr.isMoveConstructible
  -- /21: same size; `(is_constructible_v<Types, decltype(get<I>(FWD(u)))> && ...)`;
  -- and either `sizeof...(Types)` is not 1, or `is_convertible_v<decltype(u), T>`,
  -- `is_constructible_v<T, decltype(u)>` and `is_same_v<T, U>` are all `false`.
  | convTuple q us =>
    types.length == us.length &&
      all2 (fun t s => tr.isConstructible t [s]) types (convTuple q us).sourceTypes &&
      (match types, us with
       | [t], [u] =>
         !tr.isConvertible (q.apply (tup us)) t && !tr.isConstructible t [q.apply (tup us)] &&
           t != u
       | _, _ => true)
  -- /25: `sizeof...(Types)` is 2 and `is_constructible_v<Tⱼ, decltype(get<j>(FWD(u)))>`.
  | convPair q u1 u2 =>
    types.length == 2 &&
      all2 (fun t s => tr.isConstructible t [s]) types (convPair q u1 u2).sourceTypes
  -- /29: `different-from<UTuple, tuple>`; `remove_cvref_t<UTuple>` is not a
  -- specialization of `ranges::subrange`; `sizeof...(Types)` equals
  -- `tuple_size_v<remove_cvref_t<UTuple>>`; elementwise constructible; and
  -- either `sizeof...(Types)` is not 1, or `is_convertible_v<UTuple, T>` and
  -- `is_constructible_v<T, UTuple>` are both `false`.
  | tupleLike u =>
    isTupleLike u && u.removeCVRef != tup types && !u.removeCVRef.isSubrangeSpec &&
      tupleSize u.removeCVRef == some types.length &&
      all2 (fun t s => tr.isConstructible t [s]) types (tupleLike u).sourceTypes &&
      (match types with
       | [t] => !tr.isConvertible u t && !tr.isConstructible t [u]
       | _ => true)

/-- *Mandates* ([tuple.cnstr]/16): for the defaulted copy constructor,
`is_copy_constructible_v<Tᵢ>` is `true` for all `i`; otherwise the program
is ill-formed. Other constructors have no *Mandates*. -/
def mandates : CtorKind → Conformance
  | copy => if types.all tr.isCopyConstructible then .wellFormed else .illFormed
  | _ => .wellFormed

/-- The value of the expression inside `explicit` ([tuple.cnstr]/8, /11,
/15, /23, /27, /31). The defaulted copy and move constructors are not
explicit. -/
def isExplicit : CtorKind → Bool
  -- /8: `true` iff `Tᵢ` is not copy-list-initializable from an empty list
  -- for at least one `i`.
  | default => types.any fun t => !tr.copyListInitFromEmpty t
  -- /11: `!conjunction_v<is_convertible<const Types&, Types>...>`.
  | copyElems => !types.all fun t => tr.isConvertible (addLRef (addConst t)) t
  -- /15: `!conjunction_v<is_convertible<UTypes, Types>...>`.
  | convElems us => !all2 (fun t u => tr.isConvertible u t) types us
  | copy | move => false
  -- /23, /27, /31: `!(is_convertible_v<decltype(get<I>(FWD(u))), Types> && ...)`.
  | k => !all2 (fun t s => tr.isConvertible s t) types k.sourceTypes

/-- Whether the constructor is defined as deleted ([tuple.cnstr]/15, /23,
/27, /31): `(reference_constructs_from_temporary_v<Types, S> || ...)` where
`S` is `UTypes&&` resp. `decltype(get<I>(FWD(u)))`. -/
def isDeleted : CtorKind → Bool
  | default | copyElems | copy | move => false
  | convElems us => any2 (fun t u => tr.refConstructsFromTemporary t (addRRef u)) types us
  | k => any2 (fun t s => tr.refConstructsFromTemporary t s) types k.sourceTypes

/-- The exception specification where the declaration gives one
([tuple.cnstr] itemdecls before /9 and /12):
`noexcept((is_nothrow_copy_constructible_v<Types> && ...))` and
`noexcept((is_nothrow_constructible_v<Types, UTypes> && ...))`. `none` for
constructors declared without a *noexcept-specifier*. -/
def noexceptSpec : CtorKind → Option Bool
  | copyElems => some (types.all tr.isNothrowCopyConstructible)
  | convElems us => some (all2 (fun t u => tr.isNothrowConstructible t [u]) types us)
  | _ => none

/-- [tuple.cnstr]/3: the defaulted copy constructor is a constexpr function
iff all required element-wise initializations for copy would be
constexpr-suitable. -/
def copyCtorIsConstexpr : Bool :=
  types.all fun t => tr.constexprSuitableInit t (addLRef (addConst t))

/-- [tuple.cnstr]/3: likewise for the defaulted move constructor. -/
def moveCtorIsConstexpr : Bool :=
  types.all fun t => tr.constexprSuitableInit t (addRRef t)

end CtorKind

/-- [tuple.cnstr]/3: the defaulted move and copy constructor of `tuple<>`
are constexpr functions. -/
theorem CtorKind.empty_copy_move_constexpr (tr : Traits) :
    CtorKind.copyCtorIsConstexpr tr [] = true ∧ CtorKind.moveCtorIsConstexpr tr [] = true :=
  ⟨rfl, rfl⟩

/-- [tuple.cnstr]/9, /13: `tuple<>` has neither the `const Types&...` nor
the `UTypes&&...` constructor ("only if `sizeof...(Types) >= 1`" in the
synopsis). -/
theorem CtorKind.empty_no_elem_ctors (tr : Traits) (us : List Ty) :
    CtorKind.copyElems.constraints tr [] = false ∧
      (CtorKind.convElems us).constraints tr [] = false := by
  simp [CtorKind.constraints]

/-- [tuple.cnstr]/25: the `pair` constructors exist only if
`sizeof...(Types) == 2` (as the synopsis comments say). -/
theorem CtorKind.convPair_size (tr : Traits) (types : List Ty) (q : ParamForm) (u1 u2 : Ty)
    (h : (CtorKind.convPair q u1 u2).constraints tr types = true) : types.length = 2 := by
  simp [CtorKind.constraints] at h
  exact h.1

/-- [tuple.cnstr]/13, /21, /29: the converting constructors require as many
source elements as `sizeof...(Types)`. -/
theorem CtorKind.convElems_size (tr : Traits) (types us : List Ty)
    (h : (CtorKind.convElems us).constraints tr types = true) : types.length = us.length := by
  simp [CtorKind.constraints] at h
  exact h.1.1

theorem CtorKind.convTuple_size (tr : Traits) (types us : List Ty) (q : ParamForm)
    (h : (CtorKind.convTuple q us).constraints tr types = true) : types.length = us.length := by
  simp [CtorKind.constraints] at h
  exact h.1.1

/-- Implementation properties of `tuple` that [tuple.cnstr] constrains but
does not fully determine. -/
structure TupleProperties (tr : Traits) where
  /-- Whether the destructor of `tuple<Types...>` is trivial. -/
  destructorTrivial : List Ty → Bool
  /-- Whether the default constructor of `tuple<Types...>` is trivial. -/
  defaultCtorTrivial : List Ty → Bool
  /-- [tuple.cnstr]/4: if `is_trivially_destructible_v<Tᵢ>` is `true` for all
  `Tᵢ`, then the destructor of `tuple` is trivial. -/
  destructor_trivial : ∀ types : List Ty,
    types.all tr.isTriviallyDestructible = true → destructorTrivial types = true
  /-- [tuple.cnstr]/5: the default constructor of `tuple<>` is trivial. -/
  defaultCtor_trivial_empty : defaultCtorTrivial [] = true

/-- [tuple.cnstr]/4: in particular the destructor of `tuple<>` is trivial. -/
theorem TupleProperties.destructor_trivial_empty {tr : Traits} (p : TupleProperties tr) :
    p.destructorTrivial [] = true := p.destructor_trivial [] rfl

namespace Ctor

variable (tr : Traits) (types : List Ty)

/-- *Constraints* of a possibly allocator-extended constructor:
[tuple.cnstr]/33 "equivalent to the preceding constructors". -/
def constraints (c : Ctor) : Bool := c.kind.constraints tr types

/-- `explicit` of a possibly allocator-extended constructor
([tuple.cnstr]/33); the allocator-extended copy and move forms are declared
without `explicit`. -/
def isExplicit (c : Ctor) : Bool := c.kind.isExplicit tr types

/-- Deletedness of a possibly allocator-extended constructor
([tuple.cnstr]/33). -/
def isDeleted (c : Ctor) : Bool := c.kind.isDeleted tr types

/-- [tuple.cnstr]/32: *Preconditions* of the allocator-extended
constructors: `Alloc` meets the *Cpp17Allocator* requirements; otherwise the
behavior is undefined ([structure.specifications]). -/
def precondition (c : Ctor) : BehaviorClass :=
  match c.alloc with
  | some a => if tr.meetsAllocator a then .defined else .undefined
  | none => .defined

end Ctor

/-! ### Semantics of construction -/

/-- The element-level operations ([dcl.init], [expr.assign],
[swappable.requirements], [allocator.uses.construction]) through which
[tuple] specifies its *Effects*. `V` is the type of element values and `E`
the type of exceptions; each operation either yields a result or throws. -/
structure Sem (V E : Type) where
  /-- Value-initialize an object of type `T` ([dcl.init.general]). -/
  valueInit : Ty → Except E V
  /-- Initialize an element of type `T` from an expression of the given
  `decltype` and value ([dcl.init.general]). -/
  init : (T src : Ty) → V → Except E V
  /-- Uses-allocator construction of a `T` with allocator `a` of type
  `Alloc` and no further arguments ([allocator.uses.construction]). -/
  usesAllocValueInit : (Alloc : Ty) → (a : V) → (T : Ty) → Except E V
  /-- Uses-allocator construction of a `T` with allocator `a` from one
  argument ([allocator.uses.construction]). -/
  usesAllocInit : (Alloc : Ty) → (a : V) → (T src : Ty) → V → Except E V
  /-- Evaluate `lhs = rhs` where `lhs` and `rhs` have the given `decltype`s;
  `old` is the value of the object `lhs` denotes; yields its new value
  ([expr.assign], [over.assign]). -/
  assign : (lhs rhs : Ty) → (old : V) → V → Except E V
  /-- Evaluate `swap(a, b)` for two lvalues of the given type in the context
  of [swappable.requirements]; yields the new values of both. -/
  swap : (T : Ty) → V → V → Except E (V × V)
  /-- Direct-initialize an object of type `T` from a parenthesized list of
  expressions, `T(args...)` ([dcl.init.general]). -/
  constructFrom : (T : Ty) → List (Ty × V) → Except E V

/-- An element initializer together with the value it reads. -/
inductive InitArg (V : Type) where
  | value
  | from (src : Ty) (v : V)

/-- Pair the element initializers of a constructor with the values of the
corresponding source elements (arguments, or elements of `u`), in order.
`none` if there are fewer values than non-value initializers. -/
def planInits {V : Type} : List Init → List V → Option (List (InitArg V))
  | [], _ => some []
  | .value :: is, vs => (planInits is vs).map (.value :: ·)
  | .from s :: is, v :: vs => (planInits is vs).map (.from s v :: ·)
  | .from _ :: _, [] => none

namespace Sem

variable {V E : Type} (sem : Sem V E)

/-- Initialize one element. With an allocator ([tuple.cnstr]/33) each
element of non-reference type is constructed with uses-allocator
construction; elements of reference type are initialized as by the
corresponding non-allocator constructor. -/
def elemInit (alloc : Option (Ty × V)) (T : Ty) : InitArg V → Except E V
  | .value =>
    match alloc with
    | some (A, a) => if T.isRef then sem.valueInit T else sem.usesAllocValueInit A a T
    | none => sem.valueInit T
  | .from src v =>
    match alloc with
    | some (A, a) => if T.isRef then sem.init T src v else sem.usesAllocInit A a T src v
    | none => sem.init T src v

/-- Initialize the elements in order ([tuple.cnstr]/1); the first exception
thrown by an element initialization propagates and ends the construction. -/
def runInits (alloc : Option (Ty × V)) : List Ty → List (InitArg V) → Except E (List V)
  | T :: Ts, a :: as =>
    match sem.elemInit alloc T a with
    | .error e => .error e
    | .ok v =>
      match runInits alloc Ts as with
      | .error e => .error e
      | .ok vs => .ok (v :: vs)
  | _, _ => .ok []

/-- *Effects* of constructing a `tuple<Types...>` with constructor `c`
([tuple.cnstr]/7, /10, /14, /17, /19, /22, /26, /30, /33). `args` are the
values of the source elements in order (the arguments of the element-wise
constructors; the elements of `u` otherwise; none for the default
constructor); `alloc` is the value of `a` for an allocator-extended
constructor. `none` if `args` does not supply every element. The result is
the list of element values of the new tuple, or the exception thrown. -/
def construct (types : List Ty) (c : Ctor) (alloc : Option V) (args : List V) :
    Option (Except E (List V)) :=
  let al := match c.alloc, alloc with
    | some A, some a => some (A, a)
    | _, _ => none
  (planInits (c.kind.inits types) args).map (sem.runInits al types)

/-- [tuple.cnstr]/2: for each `tuple` constructor, an exception is thrown
only if the construction of one of the types in `Types` throws an
exception. -/
theorem runInits_throws_only_if (alloc : Option (Ty × V)) :
    ∀ (types : List Ty) (as : List (InitArg V)) (e : E),
      sem.runInits alloc types as = .error e →
      ∃ (i : Nat) (T : Ty) (a : InitArg V), types[i]? = some T ∧ as[i]? = some a ∧ sem.elemInit alloc T a = .error e
  | [], _, e, h => by simp [runInits] at h
  | _ :: _, [], e, h => by simp [runInits] at h
  | T :: Ts, a :: as, e, h => by
    simp only [runInits] at h
    split at h
    · rename_i e' he
      cases h
      exact ⟨0, T, a, rfl, rfl, he⟩
    · split at h
      · rename_i e' he
        cases h
        obtain ⟨i, T', a', h1, h2, h3⟩ := runInits_throws_only_if alloc Ts as e he
        exact ⟨i + 1, T', a', by simpa using h1, by simpa using h2, h3⟩
      · cases h

/-- [tuple.cnstr]/2, stated for `construct`. -/
theorem construct_throws_only_if (types : List Ty) (c : Ctor) (alloc : Option V)
    (args : List V) (e : E) (h : sem.construct types c alloc args = some (.error e)) :
    ∃ al T a, T ∈ types ∧ sem.elemInit al T a = .error e := by
  simp only [construct, Option.map_eq_some_iff] at h
  obtain ⟨plan, _, hrun⟩ := h
  obtain ⟨i, T, a, h1, _, h3⟩ := sem.runInits_throws_only_if _ types plan e hrun
  exact ⟨_, T, a, List.mem_of_getElem? h1, h3⟩

/-- A successful construction yields exactly one element per type when every
element has an initializer ([tuple.general]/1: fixed size). -/
theorem runInits_length (alloc : Option (Ty × V)) :
    ∀ (types : List Ty) (as : List (InitArg V)) (vs : List V),
      types.length = as.length → sem.runInits alloc types as = .ok vs →
      vs.length = types.length
  | [], [], vs, _, h => by simp [runInits] at h; simp [← h]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | T :: Ts, a :: as, vs, hl, h => by
    simp only [runInits] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i vs' hvs
        cases h
        have := runInits_length alloc Ts as vs' (by simpa using hl) hvs
        simp [this]

/-- [tuple.cnstr]/33: the allocator-extended constructors differ from the
preceding ones only for elements of non-reference type; for a tuple of
references they have the same effects. -/
theorem runInits_alloc_of_all_ref (A : Ty) (a : V) :
    ∀ (types : List Ty) (as : List (InitArg V)), types.all Ty.isRef = true →
      sem.runInits (some (A, a)) types as = sem.runInits none types as
  | [], _, _ => by simp [runInits]
  | _ :: _, [], _ => by simp [runInits]
  | T :: Ts, x :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := runInits_alloc_of_all_ref A a Ts as h.2
    have he : sem.elemInit (some (A, a)) T x = sem.elemInit none T x := by
      cases x <;> simp [elemInit, h.1]
    simp only [runInits, he, ih]

/-- [tuple.cnstr]/7: `tuple<>()` constructs the empty tuple and cannot
throw. -/
theorem construct_default_empty :
    sem.construct [] { kind := .default } none [] = some (.ok []) := by
  simp [construct, CtorKind.inits, planInits, runInits]

end Sem

end CppStd.Utilities.Part02
