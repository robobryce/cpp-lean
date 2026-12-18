import CppStd.Core
import CppStd.Memory.Part01.Synopsis

/-!
# [mem.general], [memory.general], [memory.syn], [pointer.traits], [pointer.conversion]

Type-level content (`pointer_traits` member types, `POINTER_OF`) is computed
over a `TypeEnv`, which answers the questions the draft delegates to
[temp.deduct] ("the qualified-id `T::name` is valid and denotes a type").
Value-level content (`pointer_to`, `to_address`) is specified over abstract
pointer values.
-/

namespace CppStd.Memory.Part01

/-! ## [mem.general] -/

/-- [mem.general]/2, Table [mem.summary]: one row of the memory management
library summary — the subclause label, its title and its headers. -/
structure SummaryRow where
  subclause : String
  title : String
  headers : List String
  deriving Repr, DecidableEq

/-- [mem.general]/2, Table [mem.summary]: "Memory management library
summary". -/
def memSummary : List SummaryRow := [
  ⟨"memory", "Memory", ["cstdlib", "memory"]⟩,
  ⟨"smartptr", "Smart pointers", ["memory"]⟩,
  ⟨"ptrtag", "Pointer tagging", ["memory"]⟩,
  ⟨"mem.composite.types", "Types for composite class design", ["memory"]⟩,
  ⟨"mem.res", "Memory resources", ["memory_resource"]⟩,
  ⟨"allocator.adaptor", "Scoped allocators", ["scoped_allocator"]⟩]

/-- [mem.general]/2: the headers of the Clause, without repetition. -/
def memHeaders : List String := (memSummary.flatMap (·.headers)).eraseDups

#guard memSummary.length == 6
#guard memHeaders == ["cstdlib", "memory", "memory_resource", "scoped_allocator"]

/-! ## [memory.general] -/

/-- [memory.general]/1: how much of a header subclause [memory] describes:
all of `<memory>`, but only some of `<cstdlib>`. -/
inductive HeaderExtent where
  | all | some
  deriving Repr, DecidableEq

/-- [memory.general]/1: "Subclause [memory] describes the contents of the
header `<memory>` and some of the contents of the header `<cstdlib>`." -/
def memoryDescribes : List (String × HeaderExtent) :=
  [("memory", .all), ("cstdlib", .some)]

/-- [memory.general]/1 with [c.malloc]: the `<cstdlib>` functions that
subclause [memory] describes. -/
def cstdlibFunctionsDescribed : List String :=
  ["aligned_alloc", "calloc", "malloc", "realloc", "free"]

/-- [memory.general]/1 agrees with the `memory` row of Table [mem.summary]:
the same two headers. -/
theorem memoryDescribes_matches_summary :
    (memSummary.filter (·.subclause == "memory")).flatMap (·.headers) =
      ["cstdlib", "memory"] ∧
    memoryDescribes.map (·.1) = ["memory", "cstdlib"] := by
  decide

/-! ## Type environment -/

/-- [pointer.traits.types]/1 (supporting definition): Identity of a class template (owned by [temp]). -/
structure TemplateId where
  id : Nat
  deriving Repr, DecidableEq

/-- Names of the nested types and alias templates that this unit looks up
with a qualified-id `T::name` ([pointer.traits.types], [allocator.traits.types],
[allocator.uses.trait], [memory.syn]/2). -/
inductive MemberName where
  | pointer | elementType | differenceType | rebind
  | constPointer | voidPointer | constVoidPointer | sizeType
  | propagateOnContainerCopyAssignment | propagateOnContainerMoveAssignment
  | propagateOnContainerSwap | isAlwaysEqual | allocatorType
  | firstType | secondType | valueType
  /-- `rebind<T>::other` ([allocator.traits.types]/11), looked up with `memberTemplate`. -/
  | rebindOther
  deriving Repr, DecidableEq

/-- [pointer.traits.types]/1 (supporting definition): The facts about a program's class types that the type computations of
this unit need. They are owned by [class.mem], [temp.spec] and [temp.deduct]
and are therefore parameters here. -/
structure TypeEnv where
  /-- [temp.deduct]: `some t` iff the qualified-id `C::name` is valid and
  denotes the type `t`. -/
  memberType : EntityId → MemberName → Option QualType
  /-- `some t` iff the qualified-id `C::name<U>` (a member alias or class
  template applied to one type argument) is valid and denotes the type `t`. -/
  memberTemplate : EntityId → MemberName → QualType → Option QualType
  /-- `some (S, [T, Args...])` iff the class is a class template
  specialization of the form `S<T, Args...>` in which every template argument
  is a type ([pointer.traits.types]/1, /6, [allocator.traits.types]/11). -/
  specializationOf : EntityId → Option (TemplateId × List QualType)
  /-- The specialization `S<Args...>`, if it is a valid type. -/
  instantiate : TemplateId → List QualType → Option QualType
  /-- `std::ptrdiff_t` ([support.types.layout]; implementation-defined
  signed integer type). -/
  ptrdiffT : Fundamental
  /-- `ptrdiff_t` is a signed integer type. -/
  ptrdiffT_signed : ptrdiffT.isSignedInteger = true

namespace TypeEnv

/-- [pointer.traits.types]/1 (supporting definition): `T::name`, valid only when `T` is a class type that has it. -/
def member (env : TypeEnv) (t : QualType) (n : MemberName) : Option QualType :=
  match t.ty with
  | .class_ c => env.memberType c n
  | _ => none

/-- [pointer.traits.types]/1 (supporting definition): `T::name<U>`. -/
def memberApply (env : TypeEnv) (t : QualType) (n : MemberName) (u : QualType) :
    Option QualType :=
  match t.ty with
  | .class_ c => env.memberTemplate c n u
  | _ => none

/-- [pointer.traits.types]/1 (supporting definition): If `T` is `S<T₁, Args...>` with type arguments only: `S`, `T₁`, `Args`. -/
def templateForm (env : TypeEnv) (t : QualType) :
    Option (TemplateId × QualType × List QualType) :=
  match t.ty with
  | .class_ c =>
    match env.specializationOf c with
    | some (s, first :: rest) => some (s, first, rest)
    | _ => none
  | _ => none

/-- Replace the first template argument: `S<T, Args...>` ↦ `S<U, Args...>`
([pointer.traits.types]/6, [allocator.traits.types]/11). -/
def replaceFirstArg (env : TypeEnv) (t u : QualType) : Option QualType :=
  match env.templateForm t with
  | some (s, _, rest) => env.instantiate s (u :: rest)
  | none => none

end TypeEnv

/-- [pointer.traits.general]/1 (supporting definition): The type `T*` (pointer to possibly cv-qualified `T`). -/
def ptrTo (t : QualType) : QualType := .mk {} (.pointer t)

/-- [pointer.traits.general]/1 (supporting definition): The pointee of an object or function pointer type. -/
def pointee? (t : QualType) : Option QualType :=
  match t.ty with
  | .pointer p => some p
  | _ => none

/-- [pointer.traits.general]/1: the pointee of `T*` is `T`. -/
theorem pointee?_ptrTo (t : QualType) : pointee? (ptrTo t) = some t := rfl

/-! ## [pointer.traits] -/

/-- [pointer.traits.types]/1: the exposition-only class template
*ptr-traits-elem*. `some t` iff `ptr-traits-elem<Ptr>::type` exists and is
`t`: `Ptr::element_type` if that is valid; otherwise `T` if `Ptr` has the
form `SomePointer<T, Args...>`; otherwise there is no member `type`. -/
def ptrTraitsElem (env : TypeEnv) (ptr : QualType) : Option QualType :=
  match env.member ptr .elementType with
  | some e => some e
  | none => (env.templateForm ptr).map (·.2.1)

/-- [pointer.traits.types]/1: the exposition-only concept *has-elem-type*. -/
def hasElemType (env : TypeEnv) (ptr : QualType) : Bool :=
  (ptrTraitsElem env ptr).isSome

/-- [pointer.traits.general]/1: the "uniform interface to certain attributes
of pointer-like types" — the member types of a specialization of
`pointer_traits`. `rebind u = none` means that the instantiation of
`rebind<U>` is ill-formed. -/
structure PointerTraits where
  /-- `pointer` -/
  pointer : QualType
  /-- `element_type` -/
  elementType : QualType
  /-- `difference_type` -/
  differenceType : QualType
  /-- `template<class U> using rebind` -/
  rebind : QualType → Option QualType

/-- [pointer.traits.general]/1 synopsis: the partial specialization
`pointer_traits<T*>`: `pointer = T*`, `element_type = T`,
`difference_type = ptrdiff_t`, `rebind<U> = U*`. -/
def pointerTraitsRaw (env : TypeEnv) (t : QualType) : PointerTraits where
  pointer := ptrTo t
  elementType := t
  differenceType := .mk {} (.fundamental env.ptrdiffT)
  rebind u := some (ptrTo u)

/-- [pointer.traits.types]/5: `difference_type` of the primary template:
`Ptr::difference_type` if valid, otherwise `ptrdiff_t`. -/
def primaryDifferenceType (env : TypeEnv) (ptr : QualType) : QualType :=
  (env.member ptr .differenceType).getD (.mk {} (.fundamental env.ptrdiffT))

/-- [pointer.traits.types]/6: `rebind<U>` of the primary template:
`Ptr::rebind<U>` if valid; otherwise `SomePointer<U, Args>` if `Ptr` is
`SomePointer<T, Args>`; otherwise ill-formed (`none`). -/
def primaryRebind (env : TypeEnv) (ptr u : QualType) : Option QualType :=
  match env.memberApply ptr .rebind u with
  | some r => some r
  | none => env.replaceFirstArg ptr u

/-- [pointer.traits.types]/2–6: the members of a specialization generated
from the primary template. `none` means "no members by any of those names"
(when `Ptr` does not satisfy *has-elem-type*). -/
def pointerTraitsPrimary (env : TypeEnv) (ptr : QualType) : Option PointerTraits :=
  match ptrTraitsElem env ptr with
  | none => none
  | some elem => some
    { pointer := ptr                                  -- /3
      elementType := elem                             -- /4
      differenceType := primaryDifferenceType env ptr -- /5
      rebind := primaryRebind env ptr }               -- /6

/-- [pointer.traits.general]/1: `pointer_traits<Ptr>` — the partial
specialization for (cv-unqualified) object/function pointer types, otherwise
the primary template. Program-defined specializations are not modelled here
(see `UserPointerTraits` for the optional member they may add). -/
def pointerTraits (env : TypeEnv) (ptr : QualType) : Option PointerTraits :=
  match ptr with
  | .mk ⟨false, false⟩ (.pointer t) => some (pointerTraitsRaw env t)
  | _ => pointerTraitsPrimary env ptr

/-- [pointer.traits.types]/2: the primary template has the members exactly
when `Ptr` satisfies *has-elem-type*. -/
theorem pointerTraitsPrimary_isSome (env : TypeEnv) (ptr : QualType) :
    (pointerTraitsPrimary env ptr).isSome = hasElemType env ptr := by
  unfold pointerTraitsPrimary hasElemType
  cases ptrTraitsElem env ptr <;> rfl

/-- [pointer.traits.types]/3: `pointer` is `Ptr`. -/
theorem pointerTraitsPrimary_pointer {env : TypeEnv} {ptr : QualType} {pt : PointerTraits}
    (h : pointerTraitsPrimary env ptr = some pt) : pt.pointer = ptr := by
  unfold pointerTraitsPrimary at h
  split at h
  · cases h
  · cases h; rfl

/-- [pointer.traits.types]/4: `element_type` is `ptr-traits-elem<Ptr>::type`. -/
theorem pointerTraitsPrimary_elementType {env : TypeEnv} {ptr : QualType} {pt : PointerTraits}
    (h : pointerTraitsPrimary env ptr = some pt) :
    ptrTraitsElem env ptr = some pt.elementType := by
  unfold pointerTraitsPrimary at h
  split at h
  · cases h
  · rename_i e he; cases h; exact he

/-- [pointer.traits.general]/1: for `T*` every member of the synopsis. -/
theorem pointerTraits_raw (env : TypeEnv) (t : QualType) :
    pointerTraits env (ptrTo t) = some (pointerTraitsRaw env t) := rfl

/-- [pointer.traits.types]/1: a non-class, non-pointer type (e.g. `int`) has
no `element_type`, so `pointer_traits<int>` has no members. -/
theorem pointerTraitsPrimary_fundamental (env : TypeEnv) (cv : CV) (f : Fundamental) :
    (pointerTraitsPrimary env (.mk cv (.fundamental f))).isNone = true := rfl

/-! ### [memory.syn]/2–3: `POINTER_OF` -/

/-- [memory.syn]/2: `POINTER_OF(T)`: `T::pointer` if valid; otherwise
`T::element_type*` if `T::element_type` is valid; otherwise
`pointer_traits<T>::element_type*`. `none` when none of the three is valid. -/
def pointerOf (env : TypeEnv) (t : QualType) : Option QualType :=
  match env.member t .pointer with
  | some p => some p
  | none =>
    match env.member t .elementType with
    | some e => some (ptrTo e)
    | none => (pointerTraits env t).map fun pt => ptrTo pt.elementType

/-- [memory.syn]/3: `POINTER_OF_OR(T, U)`: `POINTER_OF(T)` if that is valid
and denotes a type, otherwise `U`. -/
def pointerOfOr (env : TypeEnv) (t u : QualType) : QualType :=
  (pointerOf env t).getD u

/-- [memory.syn]/2, first bullet. -/
theorem pointerOf_of_pointer {env : TypeEnv} {t p : QualType}
    (h : env.member t .pointer = some p) : pointerOf env t = some p := by
  simp [pointerOf, h]

/-- [memory.syn]/2, third bullet for a raw pointer `E*`: `POINTER_OF(E*)`
is `E*`. -/
theorem pointerOf_raw (env : TypeEnv) (e : QualType) :
    pointerOf env (ptrTo e) = some (ptrTo e) := rfl

/-- [memory.syn]/3: `POINTER_OF_OR` falls back to `U` exactly when
`POINTER_OF(T)` is not valid. -/
theorem pointerOfOr_eq_fallback {env : TypeEnv} {t : QualType} (u : QualType)
    (h : pointerOf env t = none) : pointerOfOr env t u = u := by
  simp [pointerOfOr, h]

/-! ### Examples for the type computations -/

namespace Example

/-- [pointer.traits.types]/1 (supporting definition): `int`. -/
def int : QualType := .mk {} (.fundamental .int)
/-- [pointer.traits.types]/1 (supporting definition): `long`. -/
def long : QualType := .mk {} (.fundamental .long)
/-- [pointer.traits.types]/1 (supporting definition): `const int`. -/
def constInt : QualType := .mk CV.c (.fundamental .int)

/-- [pointer.traits.types]/1 (supporting definition): A program with three class types:
* class 1 is `SP<int>` for a class template `SP` (template 0) that declares
  no nested types (like a minimal smart pointer);
* class 2 is `SP<long>`;
* class 3 is a non-template class `P` with `element_type = const int`,
  `difference_type = int` and `rebind<U> = SP<U>`;
* class 4 is a non-template class with no nested types at all. -/
def env : TypeEnv where
  memberType c n :=
    if c.id = 3 then
      match n with
      | .elementType => some constInt
      | .differenceType => some int
      | _ => none
    else none
  memberTemplate c n u :=
    if c.id = 3 then
      match n, u with
      | .rebind, .mk _ (.fundamental .int) => some (.mk {} (.class_ ⟨1⟩))
      | .rebind, .mk _ (.fundamental .long) => some (.mk {} (.class_ ⟨2⟩))
      | _, _ => none
    else none
  specializationOf c :=
    if c.id = 1 then some (⟨0⟩, [int])
    else if c.id = 2 then some (⟨0⟩, [long])
    else none
  instantiate s args :=
    match s.id, args with
    | 0, [.mk _ (.fundamental .int)] => some (.mk {} (.class_ ⟨1⟩))
    | 0, [.mk _ (.fundamental .long)] => some (.mk {} (.class_ ⟨2⟩))
    | _, _ => none
  ptrdiffT := .long
  ptrdiffT_signed := rfl

/-- [pointer.traits.types]/1 (supporting definition): `SP<int>`. -/
def spInt : QualType := .mk {} (.class_ ⟨1⟩)
/-- [pointer.traits.types]/1 (supporting definition): `SP<long>`. -/
def spLong : QualType := .mk {} (.class_ ⟨2⟩)
/-- [pointer.traits.types]/1 (supporting definition): `P`. -/
def p : QualType := .mk {} (.class_ ⟨3⟩)
/-- [pointer.traits.types]/1 (supporting definition): A class with no nested types. -/
def plain : QualType := .mk {} (.class_ ⟨4⟩)

-- [pointer.traits.types]/1: `SP<int>` has no `element_type`; third specialization applies.
example : ptrTraitsElem env spInt = some int := rfl
-- [pointer.traits.types]/1: `P::element_type` is used when present.
example : ptrTraitsElem env p = some constInt := rfl
example : hasElemType env plain = false := rfl
example : (pointerTraits env plain).isNone = true := rfl
-- [pointer.traits.types]/5
example : (pointerTraits env spInt).map (·.differenceType) = some long := rfl
example : (pointerTraits env p).map (·.differenceType) = some int := rfl
-- [pointer.traits.types]/6: `SP<int>` rebinds to `SP<long>` by replacing the first argument,
example : (pointerTraits env spInt).bind (·.rebind long) = some spLong := rfl
-- `P` rebinds through `P::rebind<U>`,
example : (pointerTraits env p).bind (·.rebind long) = some spLong := rfl
-- and `P::rebind<P>` is ill-formed.
example : (pointerTraits env p).bind (·.rebind p) = none := rfl
-- `pointer_traits<int*>::rebind<long>` is `long*`.
example : (pointerTraits env (ptrTo int)).bind (·.rebind long) = some (ptrTo long) := rfl
-- [memory.syn]/2: `POINTER_OF(P)` is `const int*` (second bullet),
example : pointerOf env p = some (ptrTo constInt) := rfl
-- `POINTER_OF(SP<int>)` is `int*` (third bullet),
example : pointerOf env spInt = some (ptrTo int) := rfl
-- and `POINTER_OF_OR(plain, long)` is `long` ([memory.syn]/3).
example : pointerOfOr env plain long = long := rfl

end Example

/-! ### [pointer.traits.functions], [pointer.traits.optmem]: values -/

/-- [pointer.traits.functions]/4: the type of the parameter `r` of
`pointer_to`: `element_type&`, or unspecified (`none`) if `element_type` is
cv `void`. -/
def pointerToParamType (elementType : QualType) : Option QualType :=
  if elementType.ty.isVoid then none
  else some (.mk {} (.reference .lvalue elementType))

example : pointerToParamType Example.int =
    some (.mk {} (.reference .lvalue Example.int)) := rfl
example : pointerToParamType (.mk CV.c (.fundamental .void)) = none := rfl

/-- The value-level operations of a pointer-like class type `Ptr` whose
values are `P`, over objects `Obj` and raw addresses `A`. `staticPointerTo`
is the user's `Ptr::pointer_to` (if `Ptr::pointer_to(r)` is well-formed);
`deref` is indirection through a `P` (`none`: indirection not valid);
`addressOf` is `std::addressof` ([specialized.addressof]). -/
structure FancyPointerOps (P Obj A : Type) where
  staticPointerTo : Option (Obj → P)
  deref : P → Option Obj
  addressOf : Obj → A

/-- [pointer.traits.functions]/1: *Mandates* of the first member function. -/
def pointerToMandates {P Obj A : Type} (ops : FancyPointerOps P Obj A) : Conformance :=
  if ops.staticPointerTo.isSome then .wellFormed else .illFormed

/-- [pointer.traits.functions]/2: *Preconditions* of the first member
function; violating it is undefined behavior ([structure.specifications]). -/
def pointerToPre {P Obj A : Type} (ops : FancyPointerOps P Obj A) (r : Obj) : Prop :=
  ∃ f, ops.staticPointerTo = some f ∧ ops.deref (f r) = some r

/-- [pointer.traits.functions]/3: the value returned by the first member
function, `Ptr::pointer_to(r)`; `none` when the call is ill-formed. -/
def pointerTo {P Obj A : Type} (ops : FancyPointerOps P Obj A) (r : Obj) : Option P :=
  ops.staticPointerTo.map (· r)

/-- [pointer.traits.functions]/3: the second member function,
`pointer_traits<T*>::pointer_to(r)`, returns `addressof(r)`; it is
`noexcept` and has no precondition. -/
def pointerToRaw {P Obj A : Type} (ops : FancyPointerOps P Obj A) (r : Obj) : A :=
  ops.addressOf r

/-- [pointer.traits.functions]/2–3: when the precondition holds, the result
of `pointer_to(r)` can be indirected through and yields `r`. -/
theorem pointerTo_deref {P Obj A : Type} (ops : FancyPointerOps P Obj A) (r : Obj)
    (h : pointerToPre ops r) : ∃ p, pointerTo ops r = some p ∧ ops.deref p = some r := by
  obtain ⟨f, hf, hd⟩ := h
  exact ⟨f r, by simp [pointerTo, hf], hd⟩

/-- [pointer.traits.functions]/1: the call is well-formed exactly when it
has a result. -/
theorem pointerToMandates_wellFormed_iff {P Obj A : Type} (ops : FancyPointerOps P Obj A)
    (r : Obj) : pointerToMandates ops = .wellFormed ↔ (pointerTo ops r).isSome = true := by
  unfold pointerToMandates pointerTo
  cases ops.staticPointerTo <;> simp

/-- [pointer.traits.optmem]/1–2: the optional member a program-defined
specialization of `pointer_traits` may declare:
`static element_type* to_address(pointer p) noexcept`. A specialization
generated from the primary template has no member by this name (`none`). -/
abbrev OptionalToAddress (P A : Type) := Option (P → A)

/-- [pointer.traits.optmem]/1: a specialization generated from the primary
template has no `to_address` member. -/
def primaryToAddress (P A : Type) : OptionalToAddress P A := none

/-- [pointer.traits.optmem]/2 *Returns*: "a pointer of type `element_type*`
that references the same location as the argument `p`", where `location`
gives the storage location a pointer-like value or raw pointer references. -/
def ToAddressMemberSpec {P A Loc : Type} (locP : P → Loc) (locA : A → Loc)
    (toAddress : P → A) : Prop :=
  ∀ p, locA (toAddress p) = locP p

/-- [pointer.traits.optmem]/3 (note): `to_address` is intended to be the
inverse of `pointer_to`. Stated for a specialization whose `pointer_to`
references the object's own location and whose raw pointers are determined
by their location: `to_address(pointer_to(r)) = addressof(r)`. -/
theorem toAddress_pointerTo_inverse {P Obj A Loc : Type}
    (ops : FancyPointerOps P Obj A) (locP : P → Loc) (locA : A → Loc)
    (toAddress : P → A) (hspec : ToAddressMemberSpec locP locA toAddress)
    (hinj : ∀ a b, locA a = locA b → a = b)
    (f : Obj → P) (hloc : ∀ r, locP (f r) = locA (ops.addressOf r)) (r : Obj) :
    toAddress (f r) = pointerToRaw ops r := by
  apply hinj
  rw [hspec, hloc]; rfl

/-! ## [pointer.conversion] -/

/-- [pointer.conversion]/1 *Mandates* of `to_address(T* p)`: `T` is not a
function type. -/
def toAddressRawMandates (t : QualType) : Conformance :=
  if t.ty.isFunction then .illFormed else .wellFormed

/-- [pointer.conversion]/2 *Returns* of `to_address(T* p)`: `p`. -/
def toAddressRaw {A : Type} (p : A) : A := p

/-- [pointer.conversion]/3: a pointer-like argument of `to_address`, as far
as that function can observe it. A value is either a raw pointer, or an
object of class type `Ptr` for which `pointer_traits<Ptr>::to_address(p)`
is well-formed and yields `a` (`custom`), or an object for which it is not
and whose `p.operator->()` yields another such value (`arrow`). -/
inductive PtrLike (A : Type) where
  | raw (p : A)
  | custom (a : A)
  | arrow (next : PtrLike A)
  deriving Repr, DecidableEq

/-- [pointer.conversion]/2–3 *Returns* of `to_address`: for a raw pointer,
`p`; otherwise `pointer_traits<Ptr>::to_address(p)` if that expression is
well-formed, otherwise `to_address(p.operator->())`. -/
def toAddress {A : Type} : PtrLike A → A
  | .raw p => toAddressRaw p
  | .custom a => a
  | .arrow next => toAddress next

/-- [pointer.conversion]/3 (supporting definition): Number of `operator->` applications `to_address` performs. -/
def PtrLike.arrowDepth {A : Type} : PtrLike A → Nat
  | .arrow next => next.arrowDepth + 1
  | _ => 0

/-- [pointer.conversion]/2. -/
theorem toAddress_raw {A : Type} (p : A) : toAddress (.raw p) = p := rfl

/-- [pointer.conversion]/3, first alternative. -/
theorem toAddress_custom {A : Type} (a : A) : toAddress (PtrLike.custom a) = a := rfl

/-- [pointer.conversion]/3, second alternative. -/
theorem toAddress_arrow {A : Type} (q : PtrLike A) : toAddress (.arrow q) = toAddress q := rfl

/-- [pointer.conversion]/1: `to_address` of a pointer to function is
ill-formed; of a pointer to object type it is well-formed. -/
example : toAddressRawMandates
    (.mk {} (.function Example.int [] false {} none false)) = .illFormed := rfl
example : toAddressRawMandates Example.int = .wellFormed := rfl

-- a fancy pointer wrapping a fancy pointer wrapping the raw pointer 42
#guard toAddress (PtrLike.arrow (.arrow (.raw 42))) == 42
#guard toAddress (PtrLike.arrow (.custom 7)) == 7
#guard (PtrLike.arrow (PtrLike.arrow (PtrLike.raw 42))).arrowDepth == 2

end CppStd.Memory.Part01
