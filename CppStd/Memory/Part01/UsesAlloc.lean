import CppStd.Core
import CppStd.Memory.Part01.Basic

/-!
# [allocator.tag], [allocator.uses.trait], [allocator.uses.construction]

Uses-allocator construction is modelled symbolically: constructor argument
lists are lists of `CArg`, and the constructed object is a term `Built`
recording which constructor was invoked with which arguments. One fixed
allocator object `alloc` of type `Alloc` is implicit throughout.
-/

namespace CppStd.Memory.Part01

/-! ## [allocator.tag] -/

/-- [allocator.tag]/1: `struct allocator_arg_t { explicit allocator_arg_t() = default; };`
— an empty class type: it has exactly one value and carries no data. -/
inductive AllocatorArgT where
  | mk
  deriving Repr, DecidableEq

/-- [allocator.tag]: `inline constexpr allocator_arg_t allocator_arg{};` -/
def allocatorArg : AllocatorArgT := .mk

/-- [allocator.tag]/1: `allocator_arg_t` is an empty class: all of its
values are equal. -/
theorem allocatorArgT_subsingleton (a b : AllocatorArgT) : a = b := by
  cases a; cases b; rfl

/-- [allocator.tag]/1 (supporting definition): The kinds of constructor parameter that matter for allocator-aware
construction: the tag type `allocator_arg_t`, a type that meets the
*Cpp17Allocator* requirements ([allocator.requirements.general]), or
anything else. -/
inductive ParamKind where
  | allocatorArgT | allocator | other
  deriving Repr, DecidableEq

/-- [allocator.tag]/1: the constructor shape the tag disambiguates:
"`allocator_arg_t` as the first argument, immediately followed by an
argument of a type that meets the *Cpp17Allocator* requirements". -/
def isAllocatorArgConstructor : List ParamKind → Bool
  | .allocatorArgT :: .allocator :: _ => true
  | _ => false

/-- [allocator.uses.trait]/1, second bullet: "the last argument of a
constructor has type `Alloc`". -/
def isTrailingAllocatorConstructor (ps : List ParamKind) : Bool :=
  ps.getLast? == some .allocator

#guard isAllocatorArgConstructor [.allocatorArgT, .allocator, .other, .other]
#guard !isAllocatorArgConstructor [.allocator, .allocatorArgT]
#guard !isAllocatorArgConstructor [.allocatorArgT, .other]
#guard isTrailingAllocatorConstructor [.other, .allocator]

/-! ## [allocator.uses.trait] -/

/-- [allocator.uses.trait]/1: the definition of `uses_allocator<T, Alloc>`
the implementation shall provide: derived from `true_type` if the
qualified-id `T::allocator_type` is valid and denotes a type and
`is_convertible_v<Alloc, T::allocator_type> != false`, otherwise derived
from `false_type`. `isConvertible` is `is_convertible_v` ([meta.rel]). -/
def usesAllocatorDefault (env : TypeEnv) (isConvertible : QualType → QualType → Bool)
    (t alloc : QualType) : Bool :=
  match env.member t .allocatorType with
  | some at_ => isConvertible alloc at_
  | none => false

/-- [allocator.uses.trait]/1: a program's specialization of
`uses_allocator<T, Alloc>` deriving from `true_type` is permitted for a
program-defined type `T` that does not have a nested `allocator_type` but
can be constructed with an allocator: some constructor (given by its
parameter kinds) either starts with `allocator_arg_t, Alloc` or ends with
`Alloc`. -/
def UsesAllocatorSpecializationAllowed (env : TypeEnv) (programDefined : QualType → Bool)
    (constructors : QualType → List (List ParamKind)) (t : QualType) : Prop :=
  programDefined t = true ∧ env.member t .allocatorType = none ∧
    ∃ c ∈ constructors t,
      isAllocatorArgConstructor c = true ∨ isTrailingAllocatorConstructor c = true

/-- [allocator.uses.trait]/1: the value of `uses_allocator_v<T, Alloc>`
([memory.syn]: `uses_allocator<T, Alloc>::value`), given the set of
program specializations (`specialized t alloc`). -/
def usesAllocatorV (env : TypeEnv) (isConvertible : QualType → QualType → Bool)
    (specialized : QualType → QualType → Bool) (t alloc : QualType) : Bool :=
  specialized t alloc || usesAllocatorDefault env isConvertible t alloc

/-- [allocator.uses.trait]/1: "automatically detects whether `T` has a
nested `allocator_type` that is convertible from `Alloc`". -/
theorem usesAllocatorDefault_iff (env : TypeEnv) (isConvertible : QualType → QualType → Bool)
    (t alloc : QualType) :
    usesAllocatorDefault env isConvertible t alloc = true ↔
      ∃ at_, env.member t .allocatorType = some at_ ∧ isConvertible alloc at_ = true := by
  unfold usesAllocatorDefault
  cases env.member t .allocatorType <;> simp

/-- [allocator.uses.trait]/1: a type without a nested `allocator_type` does
not use any allocator unless the program specializes the trait. -/
theorem usesAllocatorV_of_no_member {env : TypeEnv}
    {isConvertible : QualType → QualType → Bool} {specialized : QualType → QualType → Bool}
    {t alloc : QualType} (h : env.member t .allocatorType = none) :
    usesAllocatorV env isConvertible specialized t alloc = specialized t alloc := by
  simp [usesAllocatorV, usesAllocatorDefault, h]

/-! ## [allocator.uses.construction] -/

/-- [allocator.uses.construction]/5 (supporting definition): One constructor argument in an argument list produced by
`uses_allocator_construction_args`: the tag `allocator_arg`, the allocator
`alloc` (as `const Alloc&`), or one of the caller's forwarded arguments. -/
inductive CArg (V : Type) where
  | allocatorArg
  | alloc
  | val (v : V)
  deriving Repr, DecidableEq

/-- [allocator.uses.construction]: the type `T` being constructed, as far
as these functions inspect it: either `remove_cv_t<T>` is a specialization
`pair<T1, T2>` (/6: `T1` is `T::first_type`, `T2` is `T::second_type`), or
it is not a specialization of `pair`. -/
inductive Target where
  | nonPair (t : QualType)
  | pair (first second : Target)

/-- How `uses_allocator_construction_args` overload resolution sees a
single forwarded argument `u` ([allocator.uses.construction]/14–19). -/
inductive ArgClass (V : Type) where
  /-- `piecewise_construct` ([pair.piecewise]). -/
  | piecewiseConstruct
  /-- A tuple with the given elements (argument `Tuple1`/`Tuple2` of the
  piecewise overload, /6–8). -/
  | tuple (elems : List V)
  /-- A `pair<U, V>` (lvalue or rvalue, /12–15), or a type satisfying
  *pair-like* that is not a specialization of `ranges::subrange` (/16–17),
  or a type for which `FUN(u)` is well-formed (/18–19: it converts to
  `const pair<A, B>&` by deduction): `first`/`second` are the appropriately
  forwarded `get<0>`, `get<1>` (resp. `pr.first`, `pr.second`). -/
  | pairLike (first second : V)
  /-- /19: a specialization of `ranges::subrange`, or a type that neither
  satisfies *pair-like* nor makes `FUN(u)` well-formed. -/
  | other
  deriving Repr, DecidableEq

/-- [allocator.uses.construction]/5 (supporting definition): The compile-time facts uses-allocator construction depends on. -/
structure UsesAllocOracle (V : Type) where
  /-- `uses_allocator_v<remove_cv_t<T>, Alloc>` ([allocator.uses.trait]). -/
  usesAllocator : QualType → Bool
  /-- `is_constructible_v<T, Args...>` for the given argument list
  ([meta.unary.prop]). -/
  constructible : QualType → List (CArg V) → Bool
  /-- Classification of an argument. -/
  classify : V → ArgClass V
  /-- /20: the result of implicitly converting `u` to *pair-type*
  (`const pair-type&` or `pair-type&&` parameter of *do-construct*), as the
  pair's two members; `none` if there is no such conversion. -/
  toPair : V → Option (V × V)

/-- [allocator.uses.construction]/5 (supporting definition): The result of `uses_allocator_construction_args`: a tuple.
* `args l`: a tuple of constructor arguments (/5);
* `piecewise x y`: `make_tuple(piecewise_construct, x, y)` (/8);
* `pairConstructor u`: `make_tuple(pc)` for a *pair-constructor* object
  whose `u_` member refers to `u` and `alloc_` to `alloc` (/20–21). -/
inductive CtorArgs (V : Type) where
  | args (l : List (CArg V))
  | piecewise (x y : CtorArgs V)
  | pairConstructor (u : V)
  deriving Repr, DecidableEq

/-- [allocator.uses.construction]/2: the three conventions for passing
`alloc` to a constructor. -/
inductive Convention where
  /-- `alloc` is ignored. -/
  | ignored
  /-- `T(allocator_arg_t{}, alloc, args...)`. -/
  | leading
  /-- `T(args..., alloc)`. -/
  | trailing
  deriving Repr, DecidableEq

/-- [allocator.uses.construction]/5: which convention the first overload
(for `T` not a specialization of `pair`) selects; `none`: "otherwise, the
program is ill-formed". -/
def convention {V : Type} (o : UsesAllocOracle V) (t : QualType) (args : List V) :
    Option Convention :=
  let as := args.map CArg.val
  if !o.usesAllocator t && o.constructible t as then some .ignored
  else if o.usesAllocator t && o.constructible t (.allocatorArg :: .alloc :: as) then
    some .leading
  else if o.usesAllocator t && o.constructible t (as ++ [.alloc]) then some .trailing
  else none

/-- [allocator.uses.construction]/2, /5: the argument list of a
convention. -/
def Convention.apply {V : Type} (c : Convention) (args : List V) : List (CArg V) :=
  match c with
  | .ignored => args.map .val
  | .leading => .allocatorArg :: .alloc :: args.map .val
  | .trailing => args.map .val ++ [.alloc]

/-- [allocator.uses.construction]/4–5: `uses_allocator_construction_args<T>(alloc, args...)`
for `T` not a specialization of `pair` (the *Constraints* of /4). -/
def ucaNonPair {V : Type} (o : UsesAllocOracle V) (t : QualType) (args : List V) :
    Option (CtorArgs V) :=
  (convention o t args).map fun c => .args (c.apply args)

/-- [allocator.uses.construction]/3–21: `uses_allocator_construction_args<T>(alloc, args...)`:
all overloads, selected as overload resolution with the stated *Constraints*
selects them. `none` means the program is ill-formed (/5 last bullet, or no
viable overload).

* `T` not a pair (/4–5): `ucaNonPair`.
* `T` a pair, `(piecewise_construct, x, y)` (/6–8): apply the function
  recursively for `T1` to the elements of `x` and for `T2` to those of `y`.
* `T` a pair, no arguments (/9–10): as piecewise with two empty tuples.
* `T` a pair, `(u, v)` (/11–12): as piecewise with `(u)` and `(v)`.
* `T` a pair, one pair-like argument (/13–18): as piecewise with its two
  members.
* `T` a pair, one other argument (/19–22): `make_tuple(pc)`. -/
def usesAllocatorConstructionArgs {V : Type} (o : UsesAllocOracle V) :
    Target → List V → Option (CtorArgs V)
  | .nonPair t, args => ucaNonPair o t args
  | .pair t1 t2, args =>
    let piecewise (x y : List V) : Option (CtorArgs V) :=
      match usesAllocatorConstructionArgs o t1 x, usesAllocatorConstructionArgs o t2 y with
      | some a, some b => some (.piecewise a b)
      | _, _ => none
    match args with
    | [] => piecewise [] []
    | [u] =>
      match o.classify u with
      | .pairLike a b => piecewise [a] [b]
      | _ => some (.pairConstructor u)
    | [u, v] => piecewise [u] [v]
    | [pc, x, y] =>
      match o.classify pc, o.classify x, o.classify y with
      | .piecewiseConstruct, .tuple xs, .tuple ys => piecewise xs ys
      | _, _, _ => none
    | _ => none

/-- [allocator.uses.construction]/23 (supporting definition): The object produced by a constructor call, as a term: an object of
non-pair type `t` initialized by `t(args...)`, or a pair whose members were
constructed piecewise. -/
inductive Built (V : Type) where
  | obj (t : QualType) (args : List (CArg V))
  | pair (first second : Built V)

/-- [allocator.uses.construction]/23–24: constructing a `T` from the tuple
returned by `uses_allocator_construction_args` — `make_from_tuple<T>(tuple)`
([tuple.apply]), equivalently `construct_at(p, xs...)` on the tuple's
elements.

A pair is constructed from `(piecewise_construct, x, y)` by constructing
its members from `x` and `y` ([pairs.pair]); from a *pair-constructor* `pc`
by its conversion to *pair-type* (/20), which yields
`make_obj_using_allocator<pair-type>(alloc_, std::forward<U>(u_))` after
`u_` is converted to *pair-type*. -/
def construct {V : Type} (o : UsesAllocOracle V) : Target → CtorArgs V → Option (Built V)
  | .nonPair t, .args l => some (.obj t l)
  | .pair t1 t2, .piecewise x y =>
    match construct o t1 x, construct o t2 y with
    | some a, some b => some (.pair a b)
    | _, _ => none
  | .pair t1 t2, .pairConstructor u =>
    match o.toPair u with
    | some (a, b) =>
      match usesAllocatorConstructionArgs o t1 [a], usesAllocatorConstructionArgs o t2 [b] with
      | some x, some y =>
        match construct o t1 x, construct o t2 y with
        | some a, some b => some (.pair a b)
        | _, _ => none
      | _, _ => none
    | none => none
  | _, _ => none

/-- [allocator.uses.construction]/23:
`make_obj_using_allocator<T>(alloc, args...)`, equivalent to
`make_from_tuple<T>(uses_allocator_construction_args<T>(alloc, args...))`. -/
def makeObjUsingAllocator {V : Type} (o : UsesAllocOracle V) (t : Target) (args : List V) :
    Option (Built V) :=
  (usesAllocatorConstructionArgs o t args).bind (construct o t)

/-- [allocator.uses.construction]/1: *uses-allocator construction* with
allocator `alloc` and constructor arguments `args...` of an object of type
`T`: "equivalent to initializing it with the value of the expression
`make_obj_using_allocator<T>(alloc, args...)`". -/
def UsesAllocatorConstruction {V : Type} (o : UsesAllocOracle V) (t : Target)
    (args : List V) (result : Built V) : Prop :=
  makeObjUsingAllocator o t args = some result

/-- [allocator.uses.construction]/24:
`uninitialized_construct_using_allocator(p, alloc, args...)`: constructs the
object in place at `p` (`construct_at`, [specialized.construct]) from the
same modified arguments and returns `p`. `store` maps addresses to the
objects constructed there. `none`: ill-formed. -/
def uninitializedConstructUsingAllocator {V : Type} (o : UsesAllocOracle V) (t : Target)
    (store : Nat → Option (Built V)) (p : Nat) (args : List V) :
    Option ((Nat → Option (Built V)) × Nat) :=
  (makeObjUsingAllocator o t args).map fun b =>
    (fun q => if q = p then some b else store q, p)

/-- [allocator.uses.construction]/3: `make_obj_using_allocator` and
`uninitialized_construct_using_allocator` "apply the modified constructor
arguments to construct an object of type `T` as a return value or in-place,
respectively": the object placed at `p` is the one the former returns. -/
theorem uninitializedConstruct_eq_makeObj {V : Type} (o : UsesAllocOracle V) (t : Target)
    (store : Nat → Option (Built V)) (p : Nat) (args : List V) (b : Built V)
    (h : makeObjUsingAllocator o t args = some b) :
    ∃ store', uninitializedConstructUsingAllocator o t store p args = some (store', p) ∧
      store' p = some b ∧ ∀ q, q ≠ p → store' q = store q := by
  refine ⟨_, by simp [uninitializedConstructUsingAllocator, h]; rfl, by simp, ?_⟩
  intro q hq; simp [hq]

/-- [allocator.uses.construction]/2, first bullet: if `T` does not use an
allocator compatible with `alloc`, then `alloc` is ignored: the constructor
arguments are exactly `args...`. -/
theorem convention_of_not_uses {V : Type} (o : UsesAllocOracle V) (t : QualType)
    (args : List V) (h : o.usesAllocator t = false) (c : Convention)
    (hc : convention o t args = some c) : c = .ignored := by
  unfold convention at hc
  simp only [h] at hc
  split at hc
  · exact (Option.some.inj hc).symm
  · simp at hc

/-- [allocator.uses.construction]/2, second bullet: if `T` uses the
allocator and has a constructor invocable as
`T(allocator_arg_t{}, alloc, args...)`, that form is chosen (even when the
trailing form is also available). -/
theorem convention_leading {V : Type} (o : UsesAllocOracle V) (t : QualType) (args : List V)
    (h : o.usesAllocator t = true)
    (hc : o.constructible t (.allocatorArg :: .alloc :: args.map .val) = true) :
    convention o t args = some .leading := by
  simp [convention, h, hc]

/-- [allocator.uses.construction]/2, third bullet: otherwise, if `T` has a
constructor invocable as `T(args..., alloc)`, that form is chosen. -/
theorem convention_trailing {V : Type} (o : UsesAllocOracle V) (t : QualType) (args : List V)
    (h : o.usesAllocator t = true)
    (hl : o.constructible t (.allocatorArg :: .alloc :: args.map .val) = false)
    (hc : o.constructible t (args.map .val ++ [.alloc]) = true) :
    convention o t args = some .trailing := by
  simp [convention, h, hl, hc]

/-- [allocator.uses.construction]/5 (note): "this definition prevents a
silent failure to pass the allocator to a constructor of a type for which
`uses_allocator_v<T, Alloc>` is `true`": for such a type every well-formed
result contains `alloc`. -/
theorem alloc_passed_of_uses {V : Type} (o : UsesAllocOracle V) (t : QualType)
    (args : List V) (h : o.usesAllocator t = true) (l : List (CArg V))
    (hl : ucaNonPair o t args = some (.args l)) : CArg.alloc ∈ l := by
  unfold ucaNonPair convention at hl
  simp only [h] at hl
  split at hl
  · simp at *
  · split at hl
    · simp [Convention.apply] at hl; subst hl; simp
    · split at hl
      · simp [Convention.apply] at hl; subst hl; simp
      · simp at hl

/-- [allocator.uses.construction]/5: the chosen argument list is one the
type is constructible from. -/
theorem convention_constructible {V : Type} (o : UsesAllocOracle V) (t : QualType)
    (args : List V) (c : Convention) (h : convention o t args = some c) :
    o.constructible t (c.apply args) = true := by
  unfold convention at h
  dsimp only at h
  split at h
  · cases h; simp_all [Convention.apply]
  · split at h
    · cases h; simp_all [Convention.apply]
    · split at h
      · cases h; simp_all [Convention.apply]
      · cases h

/-- [allocator.uses.construction]/9–10: the no-argument overload for a pair
is equivalent to the piecewise overload with two empty tuples. -/
theorem uca_pair_nil {V : Type} (o : UsesAllocOracle V) (t1 t2 : Target) (pc x y : V)
    (hpc : o.classify pc = .piecewiseConstruct) (hx : o.classify x = .tuple [])
    (hy : o.classify y = .tuple []) :
    usesAllocatorConstructionArgs o (.pair t1 t2) [] =
      usesAllocatorConstructionArgs o (.pair t1 t2) [pc, x, y] := by
  simp [usesAllocatorConstructionArgs, hpc, hx, hy]

/-- [allocator.uses.construction]/11–12: the `(u, v)` overload for a pair
is equivalent to the piecewise overload with `forward_as_tuple(u)` and
`forward_as_tuple(v)`. -/
theorem uca_pair_two {V : Type} (o : UsesAllocOracle V) (t1 t2 : Target) (u v pc x y : V)
    (hpc : o.classify pc = .piecewiseConstruct) (hx : o.classify x = .tuple [u])
    (hy : o.classify y = .tuple [v]) :
    usesAllocatorConstructionArgs o (.pair t1 t2) [u, v] =
      usesAllocatorConstructionArgs o (.pair t1 t2) [pc, x, y] := by
  simp [usesAllocatorConstructionArgs, hpc, hx, hy]

/-- [allocator.uses.construction]/13–18: the overloads taking a pair or
pair-like `p` are equivalent to the `(u, v)` overload applied to its two
(forwarded) members. -/
theorem uca_pair_pairLike {V : Type} (o : UsesAllocOracle V) (t1 t2 : Target) (p a b : V)
    (hp : o.classify p = .pairLike a b) :
    usesAllocatorConstructionArgs o (.pair t1 t2) [p] =
      usesAllocatorConstructionArgs o (.pair t1 t2) [a, b] := by
  simp [usesAllocatorConstructionArgs, hp]

/-- [allocator.uses.construction]/19–22: for any other single argument the
result is `make_tuple(pc)`. -/
theorem uca_pair_other {V : Type} (o : UsesAllocOracle V) (t1 t2 : Target) (u : V)
    (hu : o.classify u = .other) :
    usesAllocatorConstructionArgs o (.pair t1 t2) [u] = some (.pairConstructor u) := by
  simp [usesAllocatorConstructionArgs, hu]

/-- [allocator.uses.construction]/20–22: constructing a pair from the
*pair-constructor* gives the same object as uses-allocator construction
from the two members of the pair that `u` converts to. -/
theorem construct_pairConstructor {V : Type} (o : UsesAllocOracle V) (t1 t2 : Target)
    (u a b : V) (h : o.toPair u = some (a, b)) :
    construct o (.pair t1 t2) (.pairConstructor u) =
      makeObjUsingAllocator o (.pair t1 t2) [a, b] := by
  simp only [construct, h, makeObjUsingAllocator, usesAllocatorConstructionArgs]
  cases usesAllocatorConstructionArgs o t1 [a] <;>
    cases usesAllocatorConstructionArgs o t2 [b] <;> simp [construct]

/-! ### Examples -/

namespace Example

/-- [allocator.uses.construction]/5 (supporting definition): Argument values for the examples: integers, the tag
`piecewise_construct`, tuples of integers, pairs of integers, and a
`subrange`-like object convertible to a pair. -/
inductive Val where
  | int (n : Int)
  | piecewise
  | tuple (l : List Int)
  | pair (a b : Int)
  | subrange (a b : Int)
  deriving Repr, DecidableEq

/-- [allocator.uses.construction]/5 (supporting definition): Class 10: a type like `std::vector<int, Alloc>` (uses the allocator,
trailing-allocator constructors only). Class 11: a type like
`std::tuple`-style leading-allocator type that also has trailing
constructors. `int` does not use allocators. -/
def oracle : UsesAllocOracle Val where
  usesAllocator t :=
    match t.ty with
    | .class_ c => c.id == 10 || c.id == 11
    | _ => false
  constructible t args :=
    match t.ty with
    | .fundamental .int => args.length ≤ 1 && args.all (fun a => a matches .val (.int _))
    | .class_ c =>
      if c.id == 10 then args.getLast? == some .alloc && args.head? != some .allocatorArg
      else if c.id == 11 then true
      else false
    | _ => false
  classify
    | .int _ => .other
    | .piecewise => .piecewiseConstruct
    | .tuple l => .tuple (l.map .int)
    | .pair a b => .pairLike (.int a) (.int b)
    | .subrange _ _ => .other
  toPair
    | .pair a b => some (.int a, .int b)
    | .subrange a b => some (.int a, .int b)
    | _ => none

/-- [allocator.uses.construction]/5 (supporting definition): A vector-like type. -/
def vec : QualType := .mk {} (.class_ ⟨10⟩)
/-- [allocator.uses.construction]/5 (supporting definition): A type with both leading and trailing allocator constructors. -/
def both : QualType := .mk {} (.class_ ⟨11⟩)

-- /2 first bullet, /5 first bullet: `int` ignores the allocator.
#guard usesAllocatorConstructionArgs oracle (.nonPair int) [.int 3] ==
  some (.args [.val (.int 3)])
-- /5 third bullet: trailing-allocator convention.
#guard usesAllocatorConstructionArgs oracle (.nonPair vec) [.int 3] ==
  some (.args [.val (.int 3), .alloc])
-- /5 second bullet: the leading-allocator convention is preferred.
#guard usesAllocatorConstructionArgs oracle (.nonPair both) [.int 3] ==
  some (.args [.allocatorArg, .alloc, .val (.int 3)])
-- /5 last bullet: `int` is not constructible from two arguments: ill-formed.
#guard usesAllocatorConstructionArgs oracle (.nonPair int) [.int 3, .int 4] == none
-- /11–12: `pair<vec, int>` from `(3, 4)`: allocator goes to `first` only.
#guard usesAllocatorConstructionArgs oracle (.pair (.nonPair vec) (.nonPair int))
    [.int 3, .int 4] ==
  some (.piecewise (.args [.val (.int 3), .alloc]) (.args [.val (.int 4)]))
-- /13–15: from a `pair<int, int>` the result is the same.
#guard usesAllocatorConstructionArgs oracle (.pair (.nonPair vec) (.nonPair int))
    [.pair 3 4] ==
  usesAllocatorConstructionArgs oracle (.pair (.nonPair vec) (.nonPair int)) [.int 3, .int 4]
-- /6–8: piecewise, with nested pairs: `pair<pair<vec, both>, int>`.
#guard usesAllocatorConstructionArgs oracle
    (.pair (.pair (.nonPair vec) (.nonPair both)) (.nonPair int))
    [.piecewise, .tuple [1, 2], .tuple []] ==
  some (.piecewise
    (.piecewise (.args [.val (.int 1), .alloc]) (.args [.allocatorArg, .alloc, .val (.int 2)]))
    (.args []))
-- /9–10: no arguments.
#guard usesAllocatorConstructionArgs oracle (.pair (.nonPair vec) (.nonPair int)) [] ==
  some (.piecewise (.args [.alloc]) (.args []))
-- /19–22: a subrange argument yields a pair-constructor …
#guard usesAllocatorConstructionArgs oracle (.pair (.nonPair vec) (.nonPair int))
    [.subrange 3 4] == some (.pairConstructor (.subrange 3 4))
-- … and constructing from it is uses-allocator construction from the converted pair.
example : makeObjUsingAllocator oracle (.pair (.nonPair vec) (.nonPair int)) [.subrange 3 4] =
    makeObjUsingAllocator oracle (.pair (.nonPair vec) (.nonPair int)) [.int 3, .int 4] := by
  rfl

end Example

end CppStd.Memory.Part01
