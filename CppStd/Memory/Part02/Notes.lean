import CppStd.Memory.Part02.Create
import CppStd.Memory.Part02.Special

/-!
# Notes and examples: [unique.ptr.general]/5, [unique.ptr.single.general]/5,
# [unique.ptr.single.observers]/7

Non-normative paragraphs, formalized against the model of the earlier
files:

* the uses of `unique_ptr` listed in the note of [unique.ptr.general]/5,
  as data and as theorems about scope exit, by-value parameters and
  function return values;
* the example of [unique.ptr.single.general]/5: allocator pointer types
  (`allocator_traits<X>::pointer` and friends) as
  `unique_ptr<T, D>::pointer`;
* the note of [unique.ptr.single.observers]/7: a use of `operator->`
  typically requires a complete class type ([expr.ref]/2), while the
  operator itself does not.
-/

namespace CppStd.Memory.Part02

/-! ## [unique.ptr.general]/5 — the uses of `unique_ptr` -/

/-- The uses of `unique_ptr` that the note lists: "providing exception
safety for dynamically allocated memory, passing ownership of dynamically
allocated memory to a function, and returning dynamically allocated memory
from a function". -/
inductive Use where
  /-- Providing exception safety for dynamically allocated memory. -/
  | exceptionSafety
  /-- Passing ownership of dynamically allocated memory to a function. -/
  | passOwnership
  /-- Returning dynamically allocated memory from a function. -/
  | returnOwnership
  deriving Repr, DecidableEq

/-- [unique.ptr.general]/5: the list of uses in the note, in order. -/
def uses : List Use := [.exceptionSafety, .passOwnership, .returnOwnership]

variable {W P Dl : Type} [DecidableEq P]

/-- [stmt.dcl]/4: "On any exit from a scope (however accomplished), the
objects with automatic storage duration constructed within that scope are
destroyed, in reverse order of their construction." The unique pointer
objects at the addresses `locals`, in declaration order, are destroyed
right-to-left with `Single.destroy`. -/
def exitScope (M : Sem W P Dl) (locals : List Addr) (s : State W P Dl) :
    Result (State W P Dl) Unit :=
  locals.foldr (fun a sofar => sofar.bind fun _ s' => Single.destroy M a s') (.ok () s)

/-- A block with body `body` and the local unique pointers `locals`: the
body runs first; whichever way it exits, the locals are destroyed
([stmt.dcl]/4 "however accomplished"). An exception leaving the body
stays an exception; undefined behavior stays undefined. -/
def runBlock (M : Sem W P Dl) (locals : List Addr)
    (body : State W P Dl → Result (State W P Dl) Unit) (s : State W P Dl) :
    Result (State W P Dl) Unit :=
  match body s with
  | .ok _ s' => exitScope M locals s'
  | .throws s' => (exitScope M locals s').bind fun _ s'' => .throws s''
  | .ub => .ub

theorem exitScope_nil (M : Sem W P Dl) (s : State W P Dl) : exitScope M [] s = .ok () s := rfl

/-- [stmt.dcl]/4: destroying a single local that owns `q`, with a deleter
that returns normally, completes normally and ends the object's lifetime. -/
theorem exitScope_single_of_owns (M : Sem W P Dl) (a : Addr) (s s₂ : State W P Dl)
    (u : UniquePtr P Dl) (h : s.objs a = some u) (hn : u.p ≠ M.null)
    (hi : M.invoke u.d u.p s = .ok () s₂) :
    exitScope M [a] s = .ok () (s₂.set a none) := by
  exact Single.destroy_of_owns M a s s₂ u h hn hi

/-- [unique.ptr.single.dtor]/2 with [stmt.dcl]/4: if the deleter of a local
throws while the scope is left, the behavior is undefined. -/
theorem exitScope_single_behavior_of_throws (M : Sem W P Dl) (a : Addr) (s s₁ : State W P Dl)
    (u : UniquePtr P Dl) (h : s.objs a = some u) (hn : u.p ≠ M.null)
    (hi : M.invoke u.d u.p s = .throws s₁) :
    (exitScope M [a] s).behavior = .undefined := by
  exact Single.destroy_throw_ub M a s s₁ u h hn hi

/-- [unique.ptr.general]/5, use 1 (exception safety): when the body of the
block throws, the owned object is disposed of by the local's deleter
before the exception leaves the block, and the exception still leaves the
block. -/
theorem runBlock_exception_disposes (M : Sem W P Dl) (a : Addr) (body : State W P Dl → Result (State W P Dl) Unit)
    (s s₁ s₂ : State W P Dl) (u : UniquePtr P Dl) (hb : body s = .throws s₁)
    (h : s₁.objs a = some u) (hn : u.p ≠ M.null)
    (hi : M.invoke u.d u.p s₁ = .ok () s₂) :
    runBlock M [a] body s = .throws (s₂.set a none) := by
  simp only [runBlock, hb, exitScope_single_of_owns M a s₁ s₂ u h hn hi, Result.bind]

/-- [unique.ptr.general]/5, use 1 (exception safety): when the block
completes normally, the local's owned object is likewise disposed of —
the disposal does not depend on how the block is left. -/
theorem runBlock_normal_disposes (M : Sem W P Dl) (a : Addr)
    (body : State W P Dl → Result (State W P Dl) Unit) (s s₁ s₂ : State W P Dl)
    (u : UniquePtr P Dl) (hb : body s = .ok () s₁)
    (h : s₁.objs a = some u) (hn : u.p ≠ M.null)
    (hi : M.invoke u.d u.p s₁ = .ok () s₂) :
    runBlock M [a] body s = .ok () (s₂.set a none) := by
  simp only [runBlock, hb, exitScope_single_of_owns M a s₁ s₂ u h hn hi]

/-- The state right after the unique pointer object at `param` has been
initialized from the object `src` at `arg` ([unique.ptr.single.ctor]/17). -/
def afterMove (M : Sem W P Dl) (param arg : Addr) (src : UniquePtr P Dl) (s : State W P Dl) :
    State W P Dl :=
  (s.set arg (some ⟨M.null, (M.transferD src.d).2⟩)).set param (some ⟨src.p, (M.transferD src.d).1⟩)

omit [DecidableEq P] in
theorem moveConstruct_eq_afterMove (M : Sem W P Dl) (param arg : Addr) (src : UniquePtr P Dl)
    (s : State W P Dl) (h : s.objs arg = some src) :
    Single.moveConstruct M param arg s = .ok () (afterMove M param arg src s) := by
  simp only [Single.moveConstruct, h, afterMove]

/-- [unique.ptr.general]/5, use 2 (passing ownership to a function): a
by-value parameter of type `unique_ptr<T, D>` is initialized from the
argument by the move constructor ([expr.call]/12, [unique.ptr.single.ctor]/15).
When the callee returns, its parameter is destroyed and disposes of the
owned object; the caller's argument owns nothing throughout ([unique.ptr.single.ctor]/18). -/
theorem passOwnership_then_return_disposes (M : Sem W P Dl) (param arg : Addr) (s s₂ : State W P Dl)
    (src : UniquePtr P Dl) (h : s.objs arg = some src) (hne : param ≠ arg)
    (hn : src.p ≠ M.null)
    (hi : M.invoke (M.transferD src.d).1 src.p (afterMove M param arg src s) = .ok () s₂) :
    (Single.moveConstruct M param arg s).bind (fun _ s' => Single.destroy M param s') = .ok () (s₂.set param none) ∧
      (afterMove M param arg src s).get arg = some M.null ∧ (s₂.set param none).get param = none := by
  have h1 : Single.destroy M param (afterMove M param arg src s) = .ok () (s₂.set param none) := by
    refine Single.destroy_of_owns M param _ s₂ ⟨src.p, (M.transferD src.d).1⟩ ?_ hn hi
    simp [afterMove, State.set_same]
  rw [moveConstruct_eq_afterMove M param arg src s h]
  simp only [Result.bind, h1]
  refine ⟨trivial, ?_, ?_⟩
  · simp [afterMove, State.get, State.set_other _ _ hne.symm]
  · simp [State.get, State.set_same]

omit [DecidableEq P] in
/-- [unique.ptr.general]/5, use 3 (returning dynamically allocated memory
from a function): a `unique_ptr` returned by value transfers its stored
pointer to the caller's object; the returned object owns nothing
afterwards ([stmt.return]/2, [unique.ptr.single.ctor]/18). -/
theorem returnOwnership_transfers (M : Sem W P Dl) (caller ret : Addr) (r : UniquePtr P Dl)
    (s : State W P Dl) (hne : caller ≠ ret) :
    Single.moveConstruct M caller ret (s.set ret (some r)) = .ok () (afterMove M caller ret r (s.set ret (some r))) ∧
      (afterMove M caller ret r (s.set ret (some r))).get caller = some r.p ∧
      (afterMove M caller ret r (s.set ret (some r))).get ret = some M.null := by
  rw [moveConstruct_eq_afterMove M caller ret r _ (State.set_same s ret _)]
  simp [afterMove, State.get, State.set_same, State.set_other _ _ hne.symm]

/-- [unique.ptr.general]/5, use 3 with [unique.ptr.create]/2, /4, /7, /9:
the object returned by `make_unique<T>(args)` / `make_unique<T>(n)` owns
a freshly allocated object, and returning it from a function leaves the
caller's `unique_ptr` owning that object. -/
theorem returnOwnership_from_make_unique {A : Type} (al : Allocator A) (c : Create.Call A)
    (caller ret : Addr) (h : Heap A)
    (s : State (Heap A) HPtr DeleteForm) :
    let r := (Create.run al c h).1
    let M := defaultDeleteSem A c.deleter
    Single.moveConstruct M caller ret (s.set ret (some r)) =
        .ok () (afterMove M caller ret r (s.set ret (some r))) ∧
      (afterMove M caller ret r (s.set ret (some r))).get caller = some (al.fresh h) := by
  refine ⟨moveConstruct_eq_afterMove _ _ _ _ _ (State.set_same s ret _), ?_⟩
  simp [afterMove, State.get, State.set_same, Create.run, Heap.new]

/-! ## [unique.ptr.single.general]/5 — example: allocator pointer types -/

/-- The four member types of `A = allocator_traits<X>` that the example
names: `A::pointer`, `A::const_pointer`, `A::void_pointer`,
`A::const_void_pointer`. -/
inductive AllocatorPtrKind where
  /-- `A::pointer`. -/
  | pointer
  /-- `A::const_pointer`. -/
  | constPointer
  /-- `A::void_pointer`. -/
  | voidPointer
  /-- `A::const_void_pointer`. -/
  | constVoidPointer
  deriving Repr, DecidableEq

/-- The part of an allocator type `X` ([allocator.requirements.general])
that [allocator.traits.types] consults for the four pointer types: the
*qualified-ids* `X::pointer`, `X::const_pointer`, `X::void_pointer`,
`X::const_void_pointer` when valid and denoting a type ([temp.deduct]),
the `value_type`, and the `pointer_traits<XX::pointer>::rebind<...>`
results used as defaults. -/
structure AllocatorType where
  /-- `X::pointer` etc., if the *qualified-id* is valid and denotes a type
  ([allocator.traits.types]). -/
  nested : AllocatorPtrKind → Option QualType
  /-- `X::value_type`. -/
  valueType : QualType
  /-- `pointer_traits<X::pointer>::rebind<const T>`, `rebind<void>` and
  `rebind<const void>`: the defaults of the three other members
  ([allocator.traits.types]); required to be valid by *Mandates*. -/
  rebind : AllocatorPtrKind → QualType

/-- [allocator.traits.types]: `A::pointer` is `X::pointer` when that
*qualified-id* is valid and denotes a type, otherwise `T*`; the other
three default to the `pointer_traits<X::pointer>::rebind<...>` types. -/
def AllocatorTraits.pointer (X : AllocatorType) : AllocatorPtrKind → QualType
  | .pointer => (X.nested .pointer).getD (ptrTo X.valueType)
  | k => (X.nested k).getD (X.rebind k)

/-- [allocator.traits.types]: a member type whose *qualified-id* is valid
denotes that type. -/
theorem AllocatorTraits.pointer_of_nested (X : AllocatorType) (k : AllocatorPtrKind) (t : QualType)
    (h : X.nested k = some t) : AllocatorTraits.pointer X k = t := by
  cases k <;> simp [AllocatorTraits.pointer, h]

/-- [allocator.traits.types]: when `X` has no member `pointer`,
`A::pointer` is `T*`. -/
theorem AllocatorTraits.pointer_default (X : AllocatorType) (h : X.nested .pointer = none) :
    AllocatorTraits.pointer X .pointer = ptrTo X.valueType := by
  simp [AllocatorTraits.pointer, h]

/-- [allocator.requirements.general] Table 51: each of `X::pointer`,
`X::const_pointer`, `X::void_pointer` and `X::const_void_pointer` meets
the *Cpp17NullablePointer* requirements, and so does `T*`
([cpp17.nullablepointer]/4). Recorded as the instance of the /4 obligation
of [unique.ptr.single.general] for an allocator pointer type. -/
structure IsAllocatorPointer (R : ReqEnv) (X : AllocatorType) (k : AllocatorPtrKind) : Prop where
  nullablePointer : R.meets .nullablePointer (AllocatorTraits.pointer X k)

/-- A deleter type `D` whose nested type `pointer` is one of the allocator's
pointer types, e.g. a deleter holding an allocator and disposing through
`A::deallocate` ([allocator.requirements.general]). -/
structure AllocatorDeleter (env : TypeEnv) (X : AllocatorType) (k : AllocatorPtrKind) where
  /-- The deleter type `D` of `unique_ptr<T, D>`. -/
  D : QualType
  /-- `remove_reference_t<D>::pointer` is `A::pointer` (resp. `A::const_pointer`, ...). -/
  nested : env.nestedPointer (removeReference D) = some (AllocatorTraits.pointer X k)

/-- [unique.ptr.single.general]/5 with /4: for such a `D`,
`unique_ptr<T, D>::pointer` is the allocator's pointer type, whatever `T`
is. -/
theorem AllocatorDeleter.inst_pointer {env : TypeEnv} {X : AllocatorType} {k : AllocatorPtrKind}
    (d : AllocatorDeleter env X k) (t : QualType) :
    (⟨t, d.D⟩ : Inst).pointer env = AllocatorTraits.pointer X k := by
  simp only [Inst.pointer, d.nested]

/-- [unique.ptr.single.general]/5 with /2–/4: the client requirements for
`unique_ptr<T, D>` with an allocator pointer type reduce to the form of `D`
and the validity of `d(ptr)`; the *NullablePointer* obligation of /4 is
discharged by the allocator requirements. -/
theorem AllocatorDeleter.clientRequirements {env : TypeEnv} {R : ReqEnv} {X : AllocatorType}
    {k : AllocatorPtrKind} (d : AllocatorDeleter env X k) (t : QualType)
    (hp : IsAllocatorPointer R X k)
    (hform : (⟨t, d.D⟩ : Inst).deleterTypeFormOk env = true)
    (hcall : env.callValid d.D (AllocatorTraits.pointer X k) = true)
    (hdest : isRefType d.D = false → R.meets .destructible d.D) :
    (⟨t, d.D⟩ : Inst).ClientRequirements env R := by
  refine ⟨hform, ?_, hdest, ?_⟩
  · rw [d.inst_pointer t]; exact hcall
  · rw [d.inst_pointer t]; exact hp.nullablePointer

/-- The default case of the example: with an allocator `X` that has no
member `pointer` (a minimal allocator), `A::pointer` is `T*`, which is
also the default `unique_ptr<T, D>::pointer` of [unique.ptr.single.general]/4
for a deleter `D` without a nested `pointer` type. -/
theorem AllocatorTraits.pointer_default_is_default {env : TypeEnv} (X : AllocatorType)
    (h : X.nested .pointer = none) (t : QualType) (d : QualType)
    (ht : X.valueType = t) (hd : env.nestedPointer (removeReference d) = none)
    (he : (⟨t, d⟩ : Inst).elementType = t) :
    AllocatorTraits.pointer X .pointer = (⟨t, d⟩ : Inst).pointer env := by
  simp [AllocatorTraits.pointer_default X h, Inst.pointer, hd, he, ht]

/-- A concrete instance of the example: `X` is a class type with a nested
`pointer` type `PP` and a `const_void_pointer` type `CVP`; a deleter class
`DD` whose `pointer` member is `X::const_void_pointer`; `T` is `int`. Then
`unique_ptr<int, DD>::pointer` is `X::const_void_pointer`, as the example
says it may be. -/
def exampleEnv : TypeEnv where
  isComplete := fun _ => true
  implicitlyConvertible := fun _ _ => false
  isConstructible := fun _ _ => false
  isAssignable := fun _ _ => false
  isSwappable := fun _ => false
  nestedPointer := fun q =>
    match q.ty with
    | .class_ { id := 3 } => some (.unqual (.class_ { id := 9 }))
    | _ => none
  hasCallOperator := fun _ => true
  callValid := fun _ _ => true
  derefType := fun q => some (lref q)
  derefNoexcept := fun _ => true
  refConvertsFromTemporary := fun _ _ => false
  commonType := fun _ _ => none
  threeWayComparableWith := fun _ _ => false
  compareThreeWayResult := fun _ _ => none
  streamInsertValid := fun _ _ _ => false
  defaultDelete := fun _ => ⟨7⟩

/-- `allocator_traits<X>` for a class `X` with members `pointer = PP`,
`const_pointer = PC`, `void_pointer = PV`, `const_void_pointer = CVP` and
`value_type = int`. -/
def exampleAlloc : AllocatorType where
  nested := fun k =>
    match k with
    | .pointer => some (.unqual (.class_ { id := 8 }))
    | .constPointer => some (.unqual (.class_ { id := 9 }))
    | .voidPointer => some (.unqual (.pointer (.unqual (.fundamental .void))))
    | .constVoidPointer => some (.unqual (.class_ { id := 9 }))
  valueType := .unqual (.fundamental .int)
  rebind := fun _ => .unqual (.pointer (.unqual (.fundamental .void)))

/-- The example, checked: `A::pointer`, `A::const_pointer`, `A::void_pointer`
and `A::const_void_pointer` each can be `unique_ptr<int, D>::pointer`. -/
example : AllocatorTraits.pointer exampleAlloc .pointer = .unqual (.class_ { id := 8 }) ∧
    AllocatorTraits.pointer exampleAlloc .voidPointer =
      .unqual (.pointer (.unqual (.fundamental .void))) := by
  constructor <;> rfl

/-- With `D` the class `⟨3⟩`, whose `pointer` member is `⟨9⟩`
(`X::const_void_pointer`), `unique_ptr<int, D>::pointer` is
`A::const_void_pointer`. -/
def exampleDeleter : AllocatorDeleter exampleEnv exampleAlloc .constVoidPointer :=
  ⟨.unqual (.class_ { id := 3 }), by rfl⟩

/-- `X::const_void_pointer` in the example. -/
def cvpType : QualType := .unqual (.class_ { id := 9 })

example : (⟨.unqual (.fundamental .int), exampleDeleter.D⟩ : Inst).pointer exampleEnv = cvpType := by
  rw [exampleDeleter.inst_pointer]
  rfl

/-- With `D` the class `⟨3⟩` and `k = .pointer` the nested-type field does
not match `A::pointer = ⟨8⟩`, so no `AllocatorDeleter exampleEnv exampleAlloc .pointer`
with this `D` exists: `D::pointer` is `A::const_void_pointer`, not `A::pointer`. -/
example (d : AllocatorDeleter exampleEnv exampleAlloc .pointer) : d.D.ty ≠ .class_ { id := 3 } := by
  intro h
  have hn := d.nested
  cases hD : d.D with
  | mk c ty =>
    rw [hD] at hn
    rw [hD] at h
    simp only [QualType.ty] at h
    have hty : ty = CppType.class_ { id := 3 } := h
    subst hty
    simp [exampleEnv, AllocatorTraits.pointer, exampleAlloc] at hn
    cases hn

/-- The same for a minimal allocator `X` without a nested `pointer`:
`A::pointer` is `int*`. -/
example : AllocatorTraits.pointer
    { nested := fun _ => none, valueType := .unqual (.fundamental .int),
      rebind := fun _ => .unqual (.pointer (.unqual (.fundamental .void))) } .pointer =
    ptrTo (.unqual (.fundamental .int)) := by
  rfl

/-! ## [unique.ptr.single.observers]/7 — note on `operator->` -/

/-- A use of `operator->`: the expression `u->m` ([expr.ref]/1:
"`E1->E2` is converted to the equivalent form `(*(E1)).E2`"), where `E1` is
`u.operator->()` of type `pointer` and `*E1` has the class type `objType`
(`decltype(*declval<pointer>())` with the reference removed). -/
structure ArrowUse where
  /-- The class type of the object expression `*(u.operator->())`. -/
  objType : QualType
  /-- The member `E2` names ([basic.lookup.classref]). -/
  member : EntityId
  /-- Whether the access appears in the definition of `objType`
  ([expr.ref]/2), the one case in which the class may be incomplete. -/
  inClassDefinition : Bool

/-- [expr.ref]/2: "the object expression shall be of class type. The class
type shall be complete unless the class member access appears in the
definition of that class." -/
def ArrowUse.wellFormed (env : TypeEnv) (a : ArrowUse) : Bool :=
  a.objType.ty.isClass && (env.isComplete a.objType || a.inClassDefinition)

/-- `operator->` ([unique.ptr.single.observers]/5, /6):
`constexpr pointer operator->() const noexcept;` — no *Constraints*,
*Mandates* or type-level *Preconditions* in the synopsis; the run-time
*Precondition* `get() != nullptr` is `Single.DerefExpects`. -/
def Single.opArrowSpec (_i : Inst) : FnSpec where
  constraints := true
  mandates := true
  expects := True
  isNoexcept := true
  isExplicit := false
  deleted := false

/-- [unique.ptr.single.observers]/7: the operator itself is well-formed
whatever the completeness of `T` or of the class type of
`*declval<pointer>()`. -/
theorem Single.opArrow_conformance (i : Inst) : (Single.opArrowSpec i).conformance = .wellFormed := rfl

omit [DecidableEq P] in
/-- [unique.ptr.single.observers]/6: *Returns:* `get()`, so `u->m` is
`(*(u.get())).m`. -/
theorem Single.opArrow_eq_get (u : UniquePtr P Dl) : opArrow u = get u := rfl

/-- [unique.ptr.single.observers]/7: if `*declval<pointer>()` has type `C&`
then a well-formed use `u->m` outside the definition of `C` requires `C`
to be complete. -/
theorem ArrowUse.wellFormed_requires_complete {env : TypeEnv} {a : ArrowUse}
    (h : a.wellFormed env = true) (hout : a.inClassDefinition = false) :
    env.isComplete a.objType = true := by
  simp only [ArrowUse.wellFormed, hout, Bool.or_false, Bool.and_eq_true] at h
  exact h.2

/-- [unique.ptr.single.observers]/7: the arrow use of a `unique_ptr<T, D>`
whose `pointer` dereferences to `T&`: the object expression is of class
type `T`, so outside the definition of `T` the use needs a complete `T`. -/
def arrowUse (env : TypeEnv) (i : Inst) (m : EntityId) (inClass : Bool) : ArrowUse :=
  ⟨removeReference ((env.derefType (i.pointer env)).getD (lref i.T)), m, inClass⟩

/-- [unique.ptr.single.observers]/7: for `pointer` whose `operator*` yields
`T&`, a well-formed `u->m` outside the definition of `T` requires `T` to
be complete — "typically requires that `T` be a complete type". -/
theorem arrowUse_requires_complete {env : TypeEnv} {i : Inst} {m : EntityId}
    (hd : env.derefType (i.pointer env) = some (lref i.T))
    (h : ArrowUse.wellFormed env (arrowUse env i m false) = true) : env.isComplete i.T = true := by
  have hout : (arrowUse env i m false).inClassDefinition = false := rfl
  have hw : ArrowUse.wellFormed env (arrowUse env i m false) = true := h
  have hc := ArrowUse.wellFormed_requires_complete (a := arrowUse env i m false) hw hout
  simp only [arrowUse, hd, Option.getD_some, removeReference] at hc
  exact hc

/-- [unique.ptr.single.observers]/7: the exception — the access appears in
the definition of the class — makes the use well-formed with an incomplete
class; this is why the note says "typically". -/
theorem arrowUse_inClassDefinition_ok {env : TypeEnv} {i : Inst} {m : EntityId}
    (hd : env.derefType (i.pointer env) = some (lref i.T))
    (hcls : i.T.ty.isClass = true) (hinc : env.isComplete i.T = false) :
    ArrowUse.wellFormed env (arrowUse env i m true) = true := by
  simp only [arrowUse, hd, Option.getD_some, removeReference, lref, QualType.unqual, ArrowUse.wellFormed, hinc,
    hcls, Bool.or_true, Bool.true_and]

/-- The *noexcept-specifier* `noexcept(`*see below*`)` of the synopsis
resolved with the value of the operand of its inner `noexcept`. -/
def NoexceptSpec.resolve (n : NoexceptSpec) (cond : Bool) : Bool :=
  match n with
  | .yes => true
  | .no => false
  | .conditional => cond

/-- [unique.ptr.single.general] synopsis, [unique.ptr.single.observers]/1:
`operator*` is declared `noexcept(noexcept(*declval<pointer>()))`; the
exception specification is the `TypeEnv` parameter `derefNoexcept`. -/
theorem synopsis_opStar_noexcept (env : TypeEnv) (i : Inst) :
    (MemberDecl.find? Single.synopsis .opStar).map (fun d => d.noexc.resolve (env.derefNoexcept (i.pointer env))) =
      some (Single.opStar env i).isNoexcept := by
  simp [Single.synopsis, MemberDecl.find?, Single.opStar, NoexceptSpec.resolve]

/-- [unique.ptr.single.observers]/1, /2: whether `operator*` is
`noexcept` does not affect its well-formedness, which depends only on the
*Constraints* and *Mandates*. -/
theorem Single.opStar_conformance_independent_of_noexcept (env : TypeEnv) (b : Bool) (i : Inst) :
    ({ Single.opStar env i with isNoexcept := b }).conformance = (Single.opStar env i).conformance := rfl

/-- [unique.ptr.single.observers]/1, /2: for a `pointer` whose `operator*`
is `noexcept` (e.g. `T*`), `operator*` is `noexcept`. -/
example (env : TypeEnv) (i : Inst) (h : env.derefNoexcept (i.pointer env) = true) :
    (Single.opStar env i).isNoexcept = true := h

end CppStd.Memory.Part02
