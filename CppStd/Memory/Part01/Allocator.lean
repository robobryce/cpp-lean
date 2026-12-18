import CppStd.Core
import CppStd.Memory.Part01.Basic

/-!
# [allocator.traits], [default.allocator], [specialized.addressof], [c.malloc]
-/

namespace CppStd.Memory.Part01

/-! ## [allocator.traits.general], [allocator.traits.types] -/

/-- [allocator.traits.general]/1: "an allocator cannot be a non-class type,
however, even if `allocator_traits` supplies the entire required
interface". -/
def allocatorTypeOk (alloc : QualType) : Conformance :=
  match alloc.ty with
  | .class_ _ => .wellFormed
  | _ => .illFormed

/-- [allocator.traits.general]/1: "if a program declares an explicit or
partial specialization of `allocator_traits`, the program is ill-formed, no
diagnostic required". -/
def allocatorTraitsSpecializationConformance (programDeclaresSpecialization : Bool) :
    Conformance :=
  if programDeclaresSpecialization then .illFormedNDR else .wellFormed

/-- [allocator.traits.types]/7 (supporting definition): A type used for its `::value` (`true_type`, `false_type`, or a nested
type the allocator names). -/
inductive BoolTraitType where
  | trueType
  | falseType
  | named (t : QualType)

/-- [allocator.traits.types]/7–10: `Alloc::name` if valid, otherwise the
given default. -/
def boolTraitOr (env : TypeEnv) (alloc : QualType) (n : MemberName) (dflt : BoolTraitType) :
    BoolTraitType :=
  match env.member alloc n with
  | some t => .named t
  | none => dflt

/-- [allocator.traits.types]/6 (supporting definition): `make_unsigned_t` ([meta.trans.sign]) on the integer types of
`CppStd.Core`, preserving cv-qualification; `none` for types this model
does not cover (enumerations) or for which it is ill-formed. -/
def makeUnsigned (t : QualType) : Option QualType :=
  match t.ty with
  | .fundamental f =>
    if f.isSignedInteger || f.isUnsignedInteger then
      some (.mk t.cv (.fundamental f.toUnsigned))
    else none
  | _ => none

/-- [allocator.traits.types]/2 (supporting definition): `const T`. -/
def constOf (t : QualType) : QualType := t.addCV CV.c

/-- [allocator.traits.types]/3 (supporting definition): `void`. -/
def voidT : QualType := .mk {} (.fundamental .void)

/-- [allocator.traits.general] synopsis: the member types of
`allocator_traits<Alloc>`. Members whose defining type expression is
ill-formed are `none`. -/
structure AllocatorTraits where
  /-- `allocator_type = Alloc` -/
  allocatorType : QualType
  /-- `value_type = Alloc::value_type` -/
  valueType : QualType
  /-- /1 -/
  pointer : QualType
  /-- /2 -/
  constPointer : Option QualType
  /-- /3 -/
  voidPointer : Option QualType
  /-- /4 -/
  constVoidPointer : Option QualType
  /-- /5 -/
  differenceType : Option QualType
  /-- /6 -/
  sizeType : Option QualType
  /-- /7 -/
  propagateOnContainerCopyAssignment : BoolTraitType
  /-- /8 -/
  propagateOnContainerMoveAssignment : BoolTraitType
  /-- /9 -/
  propagateOnContainerSwap : BoolTraitType
  /-- /10 -/
  isAlwaysEqual : BoolTraitType
  /-- /11: `rebind_alloc<T>`; `none`: the instantiation is ill-formed. -/
  rebindAlloc : QualType → Option QualType

/-- [allocator.traits.types]/1: `pointer`: `Alloc::pointer` if valid,
otherwise `value_type*`. -/
def atPointer (env : TypeEnv) (alloc valueType : QualType) : QualType :=
  (env.member alloc .pointer).getD (ptrTo valueType)

/-- [allocator.traits.types]/2–4: `Alloc::name` if valid, otherwise
`pointer_traits<pointer>::rebind<U>`. -/
def atReboundPointer (env : TypeEnv) (alloc pointer : QualType) (n : MemberName)
    (u : QualType) : Option QualType :=
  match env.member alloc n with
  | some t => some t
  | none => (pointerTraits env pointer).bind (·.rebind u)

/-- [allocator.traits.types]/5: `difference_type`: `Alloc::difference_type`
if valid, otherwise `pointer_traits<pointer>::difference_type`. -/
def atDifferenceType (env : TypeEnv) (alloc pointer : QualType) : Option QualType :=
  match env.member alloc .differenceType with
  | some t => some t
  | none => (pointerTraits env pointer).map (·.differenceType)

/-- [allocator.traits.types]/6: `size_type`: `Alloc::size_type` if valid,
otherwise `make_unsigned_t<difference_type>`. -/
def atSizeType (env : TypeEnv) (alloc : QualType) (differenceType : Option QualType) :
    Option QualType :=
  match env.member alloc .sizeType with
  | some t => some t
  | none => differenceType.bind makeUnsigned

/-- [allocator.traits.types]/11: `rebind_alloc<T>`: `Alloc::rebind<T>::other`
if valid; otherwise `Alloc<T, Args>` if `Alloc` is a class template
specialization of the form `Alloc<U, Args>`; otherwise ill-formed. -/
def atRebindAlloc (env : TypeEnv) (alloc t : QualType) : Option QualType :=
  match env.memberApply alloc .rebindOther t with
  | some r => some r
  | none => env.replaceFirstArg alloc t

/-- [allocator.traits.general] synopsis, [allocator.traits.types]/1–11:
`allocator_traits<Alloc>`. `isEmpty` is `is_empty_v` ([meta.unary.prop]).
`none` if `Alloc::value_type` is not valid. -/
def allocatorTraits (env : TypeEnv) (isEmpty : QualType → Bool) (alloc : QualType) :
    Option AllocatorTraits :=
  match env.member alloc .valueType with
  | none => none
  | some vt =>
    let pointer := atPointer env alloc vt
    let diff := atDifferenceType env alloc pointer
    some
      { allocatorType := alloc
        valueType := vt
        pointer := pointer
        constPointer := atReboundPointer env alloc pointer .constPointer (constOf vt)
        voidPointer := atReboundPointer env alloc pointer .voidPointer voidT
        constVoidPointer := atReboundPointer env alloc pointer .constVoidPointer (constOf voidT)
        differenceType := diff
        sizeType := atSizeType env alloc diff
        propagateOnContainerCopyAssignment :=
          boolTraitOr env alloc .propagateOnContainerCopyAssignment .falseType
        propagateOnContainerMoveAssignment :=
          boolTraitOr env alloc .propagateOnContainerMoveAssignment .falseType
        propagateOnContainerSwap := boolTraitOr env alloc .propagateOnContainerSwap .falseType
        isAlwaysEqual :=
          boolTraitOr env alloc .isAlwaysEqual (if isEmpty alloc then .trueType else .falseType)
        rebindAlloc := atRebindAlloc env alloc }

/-- [allocator.traits.general] synopsis:
`rebind_traits<T> = allocator_traits<rebind_alloc<T>>`. -/
def rebindTraits (env : TypeEnv) (isEmpty : QualType → Bool) (alloc t : QualType) :
    Option AllocatorTraits :=
  (allocatorTraits env isEmpty alloc).bind fun tr =>
    (tr.rebindAlloc t).bind (allocatorTraits env isEmpty)

/-- [allocator.traits.types]/1–6: for a minimal allocator — one that
declares only `value_type` — the pointer-ish members are the raw pointer
types and the integer members are `ptrdiff_t` and its unsigned
counterpart. -/
theorem allocatorTraits_minimal (env : TypeEnv) (isEmpty : QualType → Bool)
    (alloc vt : QualType) (hv : env.member alloc .valueType = some vt)
    (hmin : ∀ n, n ≠ .valueType → env.member alloc n = none) :
    ∃ tr, allocatorTraits env isEmpty alloc = some tr ∧
      tr.pointer = ptrTo vt ∧
      tr.constPointer = some (ptrTo (constOf vt)) ∧
      tr.voidPointer = some (ptrTo voidT) ∧
      tr.constVoidPointer = some (ptrTo (constOf voidT)) ∧
      tr.differenceType = some (.mk {} (.fundamental env.ptrdiffT)) ∧
      tr.sizeType = some (.mk {} (.fundamental env.ptrdiffT.toUnsigned)) := by
  have hp : atPointer env alloc vt = ptrTo vt := by
    simp [atPointer, hmin .pointer (by decide)]
  have hs := env.ptrdiffT_signed
  simp only [allocatorTraits, hv]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  rw [hp]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [atReboundPointer, hmin .constPointer (by decide), pointerTraits_raw, pointerTraitsRaw]
  · simp [atReboundPointer, hmin .voidPointer (by decide), pointerTraits_raw, pointerTraitsRaw]
  · simp [atReboundPointer, hmin .constVoidPointer (by decide), pointerTraits_raw,
      pointerTraitsRaw]
  · simp [atDifferenceType, hmin .differenceType (by decide), pointerTraits_raw,
      pointerTraitsRaw]
  · simp [atSizeType, atDifferenceType, hmin .sizeType (by decide),
      hmin .differenceType (by decide), pointerTraits_raw, pointerTraitsRaw, makeUnsigned,
      QualType.ty, QualType.cv, hs]

/-- [allocator.traits.types]/7–9: the propagation traits default to
`false_type`. -/
theorem boolTraitOr_default (env : TypeEnv) (alloc : QualType) (n : MemberName)
    (d : BoolTraitType) (h : env.member alloc n = none) : boolTraitOr env alloc n d = d := by
  simp [boolTraitOr, h]

/-! ## [allocator.traits.members], [allocator.traits.other] -/

/-- [allocator.traits.other]/1, [memory.syn]: `allocation_result<Pointer,
SizeType>`: exactly the data members `ptr` and `count`, no base classes and
no other members. -/
structure AllocationResult (Pointer SizeType : Type) where
  ptr : Pointer
  count : SizeType
  deriving Repr, DecidableEq

/-- [allocator.traits.other]/1: an `allocation_result` has no members other
than `ptr` and `count`: it is determined by them. -/
theorem AllocationResult.eq_of {P S : Type} (a b : AllocationResult P S)
    (hp : a.ptr = b.ptr) (hc : a.count = b.count) : a = b := by
  cases a; cases b; simp_all

/-- [allocator.traits.members]/1 (supporting definition): The effect type of allocator operations: a computation over a program
state `σ` that may exit with an exception of type `E`. -/
abbrev Eff (σ E : Type) (α : Type) : Type := σ → Except E (α × σ)

/-- [allocator.traits.members]/5: "Throws: Nothing" for an effectful
operation. -/
def NoThrow {σ E α : Type} (x : Eff σ E α) : Prop := ∀ s, ∃ r, x s = .ok r

/-- [allocator.traits.members]/1 (supporting definition): The member functions an allocator type `Alloc` provides
([allocator.requirements.general]): the required ones, and the optional
ones (`none` when the corresponding expression is not well-formed). `P` is
`pointer`, `CVP` is `const_void_pointer`, `size_type` values are `Nat`,
`RawP` are the `T*` arguments of `construct`/`destroy` and `Args` their
argument packs. -/
structure AllocatorMembers (σ E A P CVP RawP Args : Type) where
  /-- `a.allocate(n)` -/
  allocate : A → Nat → Eff σ E P
  /-- `a.allocate(n, hint)` -/
  allocateHint : Option (A → Nat → CVP → Eff σ E P)
  /-- `a.allocate_at_least(n)` -/
  allocateAtLeast : Option (A → Nat → Eff σ E (AllocationResult P Nat))
  /-- `a.deallocate(p, n)` -/
  deallocate : A → P → Nat → Eff σ E Unit
  /-- `a.construct(p, args...)` -/
  construct : Option (A → RawP → Args → Eff σ E Unit)
  /-- `a.destroy(p)` -/
  destroy : Option (A → RawP → Eff σ E Unit)
  /-- `a.max_size()` -/
  maxSize : Option (A → Nat)
  /-- `rhs.select_on_container_copy_construction()` -/
  selectOnContainerCopyConstruction : Option (A → A)

/-- [allocator.traits.members]/1 (supporting definition): The library facilities `allocator_traits` falls back to. -/
structure TraitsFallbacks (σ E RawP Args : Type) where
  /-- `construct_at(p, args...)` ([specialized.construct]). -/
  constructAt : RawP → Args → Eff σ E Unit
  /-- `destroy_at(p)` ([specialized.destroy]). -/
  destroyAt : RawP → Eff σ E Unit
  /-- `numeric_limits<size_type>::max()`. -/
  sizeTypeMax : Nat
  /-- `sizeof(value_type)`. -/
  sizeofValueType : Nat

namespace AllocatorMembers
variable {σ E A P CVP RawP Args : Type} (m : AllocatorMembers σ E A P CVP RawP Args)
  (fb : TraitsFallbacks σ E RawP Args)

/-- [allocator.traits.members]/1: `allocate(a, n)` returns `a.allocate(n)`. -/
def traitsAllocate (a : A) (n : Nat) : Eff σ E P := m.allocate a n

/-- [allocator.traits.members]/2: `allocate(a, n, hint)` returns
`a.allocate(n, hint)` if that expression is well-formed; otherwise
`a.allocate(n)`. -/
def traitsAllocateHint (a : A) (n : Nat) (hint : CVP) : Eff σ E P :=
  match m.allocateHint with
  | some f => f a n hint
  | none => m.allocate a n

/-- [allocator.traits.members]/3: `allocate_at_least(a, n)` returns
`a.allocate_at_least(n)` if that expression is well-formed; otherwise
`{a.allocate(n), n}`. -/
def traitsAllocateAtLeast (a : A) (n : Nat) : Eff σ E (AllocationResult P Nat) :=
  match m.allocateAtLeast with
  | some f => f a n
  | none => fun s =>
    match m.allocate a n s with
    | .ok (p, s') => .ok (⟨p, n⟩, s')
    | .error e => .error e

/-- [allocator.traits.members]/4: `deallocate(a, p, n)` calls
`a.deallocate(p, n)`. -/
def traitsDeallocate (a : A) (p : P) (n : Nat) : Eff σ E Unit := m.deallocate a p n

/-- [allocator.traits.members]/6: `construct(a, p, args...)` calls
`a.construct(p, args...)` if that call is well-formed; otherwise invokes
`construct_at(p, args...)`. -/
def traitsConstruct (a : A) (p : RawP) (args : Args) : Eff σ E Unit :=
  match m.construct with
  | some f => f a p args
  | none => fb.constructAt p args

/-- [allocator.traits.members]/7: `destroy(a, p)` calls `a.destroy(p)` if
that call is well-formed; otherwise invokes `destroy_at(p)`. -/
def traitsDestroy (a : A) (p : RawP) : Eff σ E Unit :=
  match m.destroy with
  | some f => f a p
  | none => fb.destroyAt p

/-- [allocator.traits.members]/8: `max_size(a)` returns `a.max_size()` if
that expression is well-formed; otherwise
`numeric_limits<size_type>::max() / sizeof(value_type)`. -/
def traitsMaxSize (a : A) : Nat :=
  match m.maxSize with
  | some f => f a
  | none => fb.sizeTypeMax / fb.sizeofValueType

/-- [allocator.traits.members]/9: `select_on_container_copy_construction(rhs)`
returns `rhs.select_on_container_copy_construction()` if that expression is
well-formed; otherwise `rhs`. -/
def traitsSelectOnContainerCopyConstruction (rhs : A) : A :=
  match m.selectOnContainerCopyConstruction with
  | some f => f rhs
  | none => rhs

/-- [allocator.traits.members]/5: `deallocate` throws nothing — given that
the allocator's own `deallocate` does not ([allocator.requirements.general]
requires it not to exit via an exception). -/
theorem traitsDeallocate_noThrow (h : ∀ a p n, NoThrow (m.deallocate a p n))
    (a : A) (p : P) (n : Nat) : NoThrow (m.traitsDeallocate a p n) := h a p n

/-- [allocator.traits.members]/3: in the fallback case the reported count
is exactly `n` and the pointer and final state are those of
`a.allocate(n)`. -/
theorem traitsAllocateAtLeast_fallback (h : m.allocateAtLeast = none) (a : A) (n : Nat)
    (s s' : σ) (p : P) (hp : m.allocate a n s = .ok (p, s')) :
    m.traitsAllocateAtLeast a n s = .ok (⟨p, n⟩, s') := by
  simp [traitsAllocateAtLeast, h, hp]

/-- [allocator.traits.members]/3: in the fallback case an exception from
`a.allocate(n)` propagates. -/
theorem traitsAllocateAtLeast_fallback_throws (h : m.allocateAtLeast = none) (a : A)
    (n : Nat) (s : σ) (e : E) (hp : m.allocate a n s = .error e) :
    m.traitsAllocateAtLeast a n s = .error e := by
  simp [traitsAllocateAtLeast, h, hp]

end AllocatorMembers

/-- [allocator.traits.members]/8: with a 64-bit `size_type` and an 8-byte
`value_type`, a minimal allocator's `max_size` is `2^61 - 1`. -/
example : (AllocatorMembers.traitsMaxSize (σ := Unit) (E := Unit) (A := Unit) (P := Nat)
    (CVP := Nat) (RawP := Nat) (Args := Unit)
    { allocate := fun _ _ s => .ok (0, s), allocateHint := none, allocateAtLeast := none,
      deallocate := fun _ _ _ s => .ok ((), s), construct := none, destroy := none,
      maxSize := none, selectOnContainerCopyConstruction := none }
    { constructAt := fun _ _ s => .ok ((), s), destroyAt := fun _ s => .ok ((), s),
      sizeTypeMax := 2 ^ 64 - 1, sizeofValueType := 8 } ()) = 2 ^ 61 - 1 := by decide

/-! ## [default.allocator] -/

/-- [default.allocator.general] synopsis: the member types of
`std::allocator<T>`: `value_type = T`, `size_type = size_t`,
`difference_type = ptrdiff_t`,
`propagate_on_container_move_assignment = true_type`. -/
structure DefaultAllocatorTypes where
  valueType : QualType
  sizeType : QualType
  differenceType : QualType
  propagateOnContainerMoveAssignment : BoolTraitType

/-- [default.allocator.general] synopsis. `sizeT` is `std::size_t`. -/
def defaultAllocatorTypes (env : TypeEnv) (sizeT : Fundamental) (t : QualType) :
    DefaultAllocatorTypes where
  valueType := t
  sizeType := .mk {} (.fundamental sizeT)
  differenceType := .mk {} (.fundamental env.ptrdiffT)
  propagateOnContainerMoveAssignment := .trueType

/-- A type environment describes `a` as the specialization
`std::allocator<T>` of [default.allocator.general]: `a` is
`allocator<T>`, its nested types are exactly those of the synopsis, and
`allocator<U>` exists for every `U` (so that it can be rebound). -/
structure IsDefaultAllocator (env : TypeEnv) (sizeT : Fundamental) (allocTemplate : TemplateId)
    (a : EntityId) (t : QualType) : Prop where
  spec : env.specializationOf a = some (allocTemplate, [t])
  valueType : env.memberType a .valueType = some t
  sizeType : env.memberType a .sizeType = some (.mk {} (.fundamental sizeT))
  differenceType : env.memberType a .differenceType = some (.mk {} (.fundamental env.ptrdiffT))
  pocma : ∃ tt, env.memberType a .propagateOnContainerMoveAssignment = some tt
  others : ∀ n, n ∉ [MemberName.valueType, .sizeType, .differenceType,
    .propagateOnContainerMoveAssignment] → env.memberType a n = none
  noRebind : ∀ u, env.memberTemplate a .rebindOther u = none

/-- [default.allocator.general]/2:
`allocator_traits<allocator<T>>::is_always_equal::value` is `true` for any
`T`. In this model that is the statement that `allocator<T>` is an empty
class (`is_empty_v`), since the synopsis declares no `is_always_equal`. -/
theorem defaultAllocator_isAlwaysEqual {env : TypeEnv} {sizeT : Fundamental}
    {tmpl : TemplateId} {a : EntityId} {t : QualType}
    (h : IsDefaultAllocator env sizeT tmpl a t) (isEmpty : QualType → Bool)
    (hempty : isEmpty (.mk {} (.class_ a)) = true) :
    ∃ tr, allocatorTraits env isEmpty (.mk {} (.class_ a)) = some tr ∧
      (tr.isAlwaysEqual matches .trueType) ∧ tr.pointer = ptrTo t := by
  have hv : env.member (.mk {} (.class_ a)) .valueType = some t := h.valueType
  have hia : env.member (.mk {} (.class_ a)) .isAlwaysEqual = none := h.others _ (by decide)
  have hp : env.member (.mk {} (.class_ a)) .pointer = none := h.others _ (by decide)
  simp only [allocatorTraits, hv]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [boolTraitOr, hia, hempty]
  · simp [atPointer, hp]

/-- [default.allocator.general] synopsis with [allocator.traits.types]/11:
`allocator<T>` rebinds to `allocator<U>` through the "replace the first
template argument" rule. -/
theorem defaultAllocator_rebind {env : TypeEnv} {sizeT : Fundamental}
    {tmpl : TemplateId} {a : EntityId} {t : QualType}
    (h : IsDefaultAllocator env sizeT tmpl a t) (u : QualType) :
    atRebindAlloc env (.mk {} (.class_ a)) u = env.instantiate tmpl [u] := by
  have h1 : env.memberApply (.mk {} (.class_ a)) .rebindOther u = none := h.noRebind u
  simp [atRebindAlloc, h1, TypeEnv.replaceFirstArg, TypeEnv.templateForm, QualType.ty, h.spec]

/-! ### [allocator.members] -/

/-- [allocator.members]/3 (supporting definition): A block of storage obtained from the default allocator: the pointer
returned, the element count requested, the element count of the array
actually created, and whether it came from `allocate_at_least`. -/
structure Block where
  ptr : Nat
  requested : Nat
  count : Nat
  viaAtLeast : Bool
  deriving Repr, DecidableEq

/-- [allocator.members]/3 (supporting definition): Abstract state of the default allocator's storage. -/
structure HeapState where
  /-- Outstanding blocks; each is an array object of `count` `T` within its
  lifetime ([allocator.members]/5, /9). -/
  blocks : List Block
  /-- Array elements within their lifetime (by address). -/
  elementAlive : Nat → Bool
  /-- Number of calls made to `::operator new` so far. -/
  operatorNewCalls : Nat
  /-- Number of calls made to `::operator delete` so far. -/
  operatorDeleteCalls : Nat

/-- [allocator.members]/2, /6 *Mandates* of `allocate` and
`allocate_at_least`: `T` is not an incomplete type (`sizeofT = none`). -/
def allocateMandates (sizeofT : Option Nat) : Conformance :=
  if sizeofT.isSome then .wellFormed else .illFormed

/-- [allocator.members]/3 (supporting definition): The ways a call to `allocate`/`allocate_at_least` can complete. -/
inductive AllocOutcome where
  | returned (r : AllocationResult Nat Nat)
  | badArrayNewLength
  | badAlloc
  deriving Repr, DecidableEq

/-- [allocator.members]/3 (supporting definition): Two byte ranges do not overlap. -/
def Disjoint (p n q k : Nat) : Prop := p + n ≤ q ∨ q + k ≤ p

/-- [allocator.members]/3–5, /7–9: the specification shared by
`allocate(n)` (`atLeast = false`) and `allocate_at_least(n)`
(`atLeast = true`), relating the state before and after and the outcome.
`sizeofT` is `sizeof(T)` and `sizeMax` is `numeric_limits<size_t>::max()`.

* *Throws* `bad_array_new_length` if `sizeMax / sizeof(T) < n`; `bad_alloc`
  if the storage cannot be obtained. Nothing is allocated in either case.
* *Returns* a pointer to the initial element of an array of `count` `T`,
  where `count = n` for `allocate` and `count ≥ n` for `allocate_at_least`.
  The array's storage is disjoint from every outstanding block.
* *Remarks*: the storage is obtained by calling `::operator new`, but it is
  unspecified when or how often (the call count may grow by any amount, or
  not at all). The lifetime of the array object is started (it is recorded
  in `blocks`) but not that of any array element (`elementAlive` is
  unchanged). -/
structure AllocateSpec (sizeofT sizeMax : Nat) (atLeast : Bool) (pre : HeapState) (n : Nat)
    (outcome : AllocOutcome) (post : HeapState) : Prop where
  too_large : sizeMax / sizeofT < n → outcome = .badArrayNewLength
  not_too_large : outcome = .badArrayNewLength → sizeMax / sizeofT < n
  throws_unchanged : (outcome = .badArrayNewLength ∨ outcome = .badAlloc) →
    post.blocks = pre.blocks
  returned : ∀ r, outcome = .returned r →
    (if atLeast then n ≤ r.count else r.count = n) ∧
    post.blocks = ⟨r.ptr, n, r.count, atLeast⟩ :: pre.blocks ∧
    ∀ b ∈ pre.blocks, Disjoint r.ptr (r.count * sizeofT) b.ptr (b.count * sizeofT)
  operatorNew_monotone : pre.operatorNewCalls ≤ post.operatorNewCalls
  operatorDelete_unchanged : post.operatorDeleteCalls = pre.operatorDeleteCalls
  elements_not_started : post.elementAlive = pre.elementAlive

/-- [allocator.members]/10 *Preconditions* of `deallocate(p, n)`:
* if `p` is memory that was obtained by a call to `allocate_at_least`, with
  `ret` the value returned and `req` the value passed: `p` equals `ret.ptr`
  and `req ≤ n ≤ ret.count`;
* otherwise `p` is a pointer value obtained from `allocate` and `n` equals
  the value passed to the invocation of `allocate` which returned `p`. -/
def DeallocatePre (h : HeapState) (p n : Nat) : Prop :=
  ∃ b ∈ h.blocks, b.ptr = p ∧
    if b.viaAtLeast then b.requested ≤ n ∧ n ≤ b.count else n = b.requested

instance (h : HeapState) (p n : Nat) : Decidable (DeallocatePre h p n) := by
  unfold DeallocatePre; exact inferInstance

/-- [allocator.members]/10: behavior of `deallocate(p, n)`: undefined when
the precondition is violated. -/
def deallocateBehavior (h : HeapState) (p n : Nat) : BehaviorClass :=
  if DeallocatePre h p n then .defined else .undefined

/-- [allocator.members]/11–12 *Effects* of `deallocate(p, n)`: deallocates
the storage referenced by `p`. *Remarks*: uses `::operator delete`, but it
is unspecified when this function is called (the count may grow by any
amount). -/
structure DeallocateSpec (pre : HeapState) (p : Nat) (post : HeapState) : Prop where
  removed : post.blocks = pre.blocks.filter (·.ptr != p)
  operatorDelete_monotone : pre.operatorDeleteCalls ≤ post.operatorDeleteCalls
  operatorNew_unchanged : post.operatorNewCalls = pre.operatorNewCalls

/-- [allocator.members]/3, /10: a successful `allocate(n)` establishes the
precondition of `deallocate(p, n)` for the returned `p`. -/
theorem allocate_then_deallocatePre {sizeofT sizeMax n : Nat} {pre post : HeapState}
    {r : AllocationResult Nat Nat}
    (h : AllocateSpec sizeofT sizeMax false pre n (.returned r) post) :
    DeallocatePre post r.ptr n := by
  obtain ⟨_, hb, _⟩ := h.returned r rfl
  exact ⟨_, by rw [hb]; exact List.mem_cons_self, rfl, by simp⟩

/-- [allocator.members]/7, /10: after a successful `allocate_at_least(n)`
returning `{ptr, count}`, `deallocate(ptr, m)` is permitted exactly for the
`m` with `n ≤ m ≤ count` (as far as this block is concerned). -/
theorem allocateAtLeast_then_deallocatePre {sizeofT sizeMax n m : Nat} {pre post : HeapState}
    {r : AllocationResult Nat Nat}
    (h : AllocateSpec sizeofT sizeMax true pre n (.returned r) post)
    (h1 : n ≤ m) (h2 : m ≤ r.count) : DeallocatePre post r.ptr m := by
  obtain ⟨_, hb, _⟩ := h.returned r rfl
  exact ⟨_, by rw [hb]; exact List.mem_cons_self, rfl, by simp [h1, h2]⟩

/-- [allocator.members]/3: `allocate` reports `bad_array_new_length`
exactly when `n * sizeof(T)` would exceed `size_t`. -/
theorem allocate_badArrayNewLength_iff {sizeofT sizeMax n : Nat} {atLeast : Bool}
    {pre post : HeapState} {o : AllocOutcome}
    (h : AllocateSpec sizeofT sizeMax atLeast pre n o post) :
    o = .badArrayNewLength ↔ sizeMax / sizeofT < n :=
  ⟨h.not_too_large, h.too_large⟩

/-- [allocator.members]/1: an event in the history of one particular unit
of storage: a call that allocates it or a call that deallocates it. -/
inductive StorageEvent where
  | allocate | deallocate
  deriving Repr, DecidableEq

/-- [allocator.members]/1: "calls to these functions that allocate or
deallocate a particular unit of storage shall occur in a single total order
[the list], and each such deallocation call shall happen before the next
allocation (if any) in this order": the history strictly alternates,
starting with an allocation. -/
def storageHistoryOk : List StorageEvent → Bool
  | [] => true
  | [.allocate] => true
  | .allocate :: .deallocate :: rest => storageHistoryOk rest
  | _ => false

#guard storageHistoryOk [.allocate, .deallocate, .allocate, .deallocate]
#guard storageHistoryOk [.allocate, .deallocate, .allocate]
#guard !storageHistoryOk [.allocate, .allocate]
#guard !storageHistoryOk [.deallocate]

/-- [allocator.members]/1: in a valid history the unit of storage is never
allocated twice without an intervening deallocation: allocations exceed
deallocations by at most one. -/
theorem storageHistoryOk_count : ∀ (l : List StorageEvent), storageHistoryOk l = true →
    l.count .deallocate ≤ l.count .allocate ∧ l.count .allocate ≤ l.count .deallocate + 1
  | [], _ => by simp
  | [.allocate], _ => by simp
  | .allocate :: .deallocate :: rest, h => by
    have ih := storageHistoryOk_count rest (by simpa [storageHistoryOk] using h)
    simp only [List.count_cons, beq_self_eq_true, ite_true]
    simp; omega
  | .deallocate :: _, h => by simp [storageHistoryOk] at h
  | .allocate :: .allocate :: _, h => by simp [storageHistoryOk] at h

/-- [allocator.members]/1: "except for the destructor, member functions of
the default allocator shall not introduce data races as a result of
concurrent calls to those member functions from different threads". -/
inductive DefaultAllocatorMember where
  | defaultCtor | copyCtor | convertingCtor | destructor | copyAssign
  | allocate | allocateAtLeast | deallocate
  deriving Repr, DecidableEq

/-- [allocator.members]/1: the members that must be free of data races
under concurrent calls: all but the destructor. -/
def mustNotIntroduceDataRaces (m : DefaultAllocatorMember) : Bool := m != .destructor

/-! ### [allocator.globals] -/

/-- [allocator.globals]/1: `operator==(const allocator<T>&, const
allocator<U>&)` returns `true`. `Alloc T` is the type of `allocator<T>`
objects. -/
def allocatorEq {Alloc : Type → Type} {T U : Type} (_ : Alloc T) (_ : Alloc U) : Bool := true

/-- [allocator.globals]/1: consequently all default allocators compare
equal: storage allocated through one can be deallocated through any other
([allocator.requirements.general]). -/
theorem allocatorEq_true {Alloc : Type → Type} {T U : Type} (a : Alloc T) (b : Alloc U) :
    allocatorEq a b = true := rfl

/-! ## [specialized.addressof] -/

/-- [specialized.addressof]/1 (supporting definition): An object or function as seen by `&` and `addressof`: its actual
address, and what an overloaded `operator&` selected for it would return
(`none` if the built-in operator applies). -/
structure Addressable (R : Type) where
  actualAddress : Nat
  overloadedAmp : Option R

/-- [specialized.addressof]/1 (supporting definition): The result of the expression `&r`: the overloaded operator's result if
one is selected ([over.match.oper]), else the actual address. -/
def ampersand {R : Type} (r : Addressable R) : Sum Nat R :=
  match r.overloadedAmp with
  | some v => .inr v
  | none => .inl r.actualAddress

/-- [specialized.addressof]/1 *Returns*: "the actual address of the object
or function referenced by `r`, even in the presence of an overloaded
`operator&`". -/
def addressof {R : Type} (r : Addressable R) : Nat := r.actualAddress

/-- [specialized.addressof]/1: `addressof` does not depend on an overloaded
`operator&`. -/
theorem addressof_ignores_overload {R : Type} (a : Nat) (o o' : Option R) :
    addressof ⟨a, o⟩ = addressof ⟨a, o'⟩ := rfl

/-- [specialized.addressof]/1: without an overloaded `operator&`,
`addressof(r)` is `&r`. -/
theorem ampersand_eq_addressof {R : Type} (r : Addressable R) (h : r.overloadedAmp = none) :
    ampersand r = .inl (addressof r) := by
  simp [ampersand, addressof, h]

/-- [memory.syn], [specialized.addressof]: overload resolution for
`addressof(E)`: `addressof(T&)` accepts lvalues (and, with `T` deduced
const, nothing else); rvalues select the deleted
`addressof(const T&&) = delete`, making the call ill-formed. -/
def addressofCallConformance : ValueCategory → Conformance
  | .lvalue => .wellFormed
  | _ => .illFormed

/-- Expressions relevant to [specialized.addressof]/2. -/
inductive AddrExpr where
  /-- An lvalue expression, with whether it is a constant subexpression
  ([defns.const.subexpr]). -/
  | lvalue (isConstantSubexpression : Bool)
  /-- `addressof(E)`. -/
  | addressof (e : AddrExpr)

/-- [specialized.addressof]/2 *Remarks*: "an expression `addressof(E)` is a
constant subexpression if `E` is an lvalue constant subexpression". -/
def AddrExpr.isConstantSubexpression : AddrExpr → Bool
  | .lvalue c => c
  | .addressof (.lvalue c) => c
  | .addressof (.addressof _) => false  -- the argument is a prvalue: ill-formed call

example : (AddrExpr.addressof (.lvalue true)).isConstantSubexpression = true := rfl

/-! ## [c.malloc] -/

/-- [c.malloc]/4 (supporting definition): Observable events of the C allocation functions. -/
inductive CEvent where
  /-- Storage `[p, p + n)` allocated. -/
  | allocate (p n : Nat)
  /-- Storage at `p` deallocated. -/
  | deallocate (p : Nat)
  /-- Objects implicitly created ([intro.object]) in `[p, p + n)`. -/
  | createObjects (p n : Nat)
  /-- Storage `[p, p + n)` zeroed (`calloc`). -/
  | zero (p n : Nat)
  /-- `n` bytes copied from `src` to `dst` (`realloc`). -/
  | copy (dst src n : Nat)
  /-- A call to `::operator new` / `::operator new()`. -/
  | operatorNew
  /-- A call to `::operator delete`. -/
  | operatorDelete
  deriving Repr, DecidableEq

/-- The functions of [c.malloc]. -/
inductive CAllocFn where
  | alignedAlloc (alignment size : Nat)
  | calloc (nmemb size : Nat)
  | malloc (size : Nat)
  | realloc (ptr : Option Nat) (size : Nat)
  | free (ptr : Option Nat)
  deriving Repr, DecidableEq

/-- [c.malloc]/2, /6, /8: "the semantics specified in the C standard
library" (ISO C 7.24.4), as a parameter: for each call and prior state `σ`,
the returned pointer (`none`: null; meaningless for `free`), the new state,
and the events performed; and when `free(ptr)` has well-defined
behavior. -/
structure CLibrary (σ : Type) where
  run : CAllocFn → σ → Option Nat × σ × List CEvent
  freeDefined : σ → Option Nat → Prop

/-- [c.malloc]/4 (supporting definition): The requested size of the region a successful allocation call
returns. -/
def CAllocFn.regionSize : CAllocFn → Nat
  | .alignedAlloc _ size => size
  | .calloc nmemb size => nmemb * size
  | .malloc size => size
  | .realloc _ size => size
  | .free _ => 0

/-- [c.malloc]/4 (supporting definition): `a` occurs before `b` in an event list. -/
def Before (es : List CEvent) (a b : CEvent) : Prop :=
  ∃ pre mid post, es = pre ++ a :: mid ++ b :: post

/-- [c.malloc]/3–4, /7, /9: what C++ requires of these functions on top of
the C semantics.

* /3, /7: `aligned_alloc`, `calloc`, `malloc`, `realloc` do not attempt to
  allocate storage by calling `::operator new()`.
* /9: `free` does not attempt to deallocate storage by calling
  `::operator delete()`.
* /4, /7: when a non-null pointer is returned by an allocating function,
  objects are implicitly created in the returned region of storage (and the
  returned pointer points to a suitable created object, which lies in that
  region — it has the returned address).
* /4: for `calloc`, the objects are created before the storage is zeroed.
* /7: for `realloc`, the objects are created before the storage is
  copied. -/
structure CMallocRequirements {σ : Type} (c : CLibrary σ) : Prop where
  no_operator_new : ∀ f s, (∀ p, f ≠ .free p) → CEvent.operatorNew ∉ (c.run f s).2.2
  free_no_operator_delete : ∀ p s, CEvent.operatorDelete ∉ (c.run (.free p) s).2.2
  implicit_objects : ∀ f s p, (∀ q, f ≠ .free q) → (c.run f s).1 = some p →
    CEvent.createObjects p f.regionSize ∈ (c.run f s).2.2
  calloc_order : ∀ nmemb size s p, (c.run (.calloc nmemb size) s).1 = some p →
    ∀ q n, CEvent.zero q n ∈ (c.run (.calloc nmemb size) s).2.2 →
      Before (c.run (.calloc nmemb size) s).2.2 (.createObjects p (nmemb * size)) (.zero q n)
  realloc_order : ∀ ptr size s p, (c.run (.realloc ptr size) s).1 = some p →
    ∀ d src n, CEvent.copy d src n ∈ (c.run (.realloc ptr size) s).2.2 →
      Before (c.run (.realloc ptr size) s).2.2 (.createObjects p size) (.copy d src n)

/-- [c.malloc]/5 *Preconditions* of `realloc(ptr, size)`: `free(ptr)` has
well-defined behavior. -/
def ReallocPre {σ : Type} (c : CLibrary σ) (s : σ) (ptr : Option Nat) : Prop :=
  c.freeDefined s ptr

/-- [c.malloc]/5–6: the behavior class of a call `realloc(ptr, size)`:
undefined if the precondition fails; erroneous if `ptr` is not null and
`size` is zero; otherwise defined (by ISO C). -/
def reallocBehavior (preHolds : Bool) (ptr : Option Nat) (size : Nat) : BehaviorClass :=
  if !preHolds then .undefined
  else if ptr.isSome && size == 0 then .erroneous
  else .defined

/-- [c.malloc]/6 *Effects* of `realloc`: if `ptr` is not null and `size` is
zero, the effects are implementation-defined (`implZeroRealloc`); otherwise
the function has the semantics specified in the C standard library. -/
def realloc {σ : Type} (c : CLibrary σ)
    (implZeroRealloc : Nat → σ → Option Nat × σ × List CEvent)
    (ptr : Option Nat) (size : Nat) (s : σ) : Option Nat × σ × List CEvent :=
  match ptr, size with
  | some p, 0 => implZeroRealloc p s
  | _, _ => c.run (.realloc ptr size) s

/-- [c.malloc]/2, /8 *Effects* of `aligned_alloc`, `calloc`, `malloc` and
`free`: the semantics specified in the C standard library. -/
def cAlloc {σ : Type} (c : CLibrary σ) (f : CAllocFn) (s : σ) : Option Nat × σ × List CEvent :=
  c.run f s

/-- [c.malloc]/6: `realloc(nullptr, size)` and `realloc(ptr, size)` with
`size > 0` have the C semantics. -/
theorem realloc_eq_c {σ : Type} (c : CLibrary σ)
    (impl : Nat → σ → Option Nat × σ × List CEvent) (ptr : Option Nat) (size : Nat) (s : σ)
    (h : reallocBehavior true ptr size = .defined) :
    realloc c impl ptr size s = c.run (.realloc ptr size) s := by
  unfold realloc
  split
  · simp [reallocBehavior] at h
  · rfl

#guard reallocBehavior true (some 4096) 0 == .erroneous
#guard reallocBehavior true none 0 == .defined
#guard reallocBehavior true (some 4096) 16 == .defined
#guard reallocBehavior false (some 4096) 16 == .undefined

/-- [c.malloc]/4: under the C++ requirements, a successful `calloc` creates
objects in the returned region. -/
theorem calloc_creates_objects {σ : Type} {c : CLibrary σ} (h : CMallocRequirements c)
    (nmemb size : Nat) (s : σ) (p : Nat) (hp : (cAlloc c (.calloc nmemb size) s).1 = some p) :
    CEvent.createObjects p (nmemb * size) ∈ (cAlloc c (.calloc nmemb size) s).2.2 :=
  h.implicit_objects _ s p (by intro q; simp) hp

end CppStd.Memory.Part01
