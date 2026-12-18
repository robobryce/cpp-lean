import CppStd.Ub.Part01.Model

/-!
# Annex [ub.basic]: undefined behavior in [basic] and [intro]

Each entry of the annex is a predicate describing the circumstances under which
the behavior is undefined, packaged as a `UBEntry` whose consequence is
`BehaviorClass.undefined`. The draft's examples are checked against the model.
-/

namespace CppStd.Ub.Part01

/-- Convenience constructor for an entry of the annex. -/
def ub (source annexSection : String) (c : Prop) : UBEntry where
  source := source
  annexSection := annexSection
  circumstance := c

/-! ## An implementation with 32-bit `int` (used by the examples) -/

/-- An implementation as assumed in the examples of [ub.expr]: `int` has 32
bits, `long long` and `unsigned long long` 64 bits. -/
def impl32 : Implementation where
  charBit := 8
  charBit_ge := by decide
  width :=
    fun t =>
      match t with
      | .void | .bool | .char | .signedChar | .unsignedChar | .char8T => 8
      | .short | .unsignedShort | .char16T => 16
      | .int | .unsignedInt | .wcharT | .char32T | .float => 32
      | .long | .unsignedLong | .longLong | .unsignedLongLong | .extSigned _ | .extUnsigned _ => 64
      | .double | .longDouble | .extFloat _ => 64
      | .nullptrT | .metaInfo => 64
  charIsSigned := true
  wcharIsSigned := false
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by
    intro t
    cases t <;> rfl

theorem impl32_int32 : impl32.width .int = 32 := rfl

/-! ## Objects and pointer values -/

/-- The pointer value `p` points to the object `o`: it has the object's address
and a type similar to the object's type ([basic.compound]/3). -/
def pointsTo (p : PtrVal) (o : Object) : Bool :=
  p.addr == some o.addr && Similar p.ty (.unqual o.ty)

/-- The pointer value points to an object that is not within its lifetime
(`outside of its lifetime`). -/
def pointsOutsideLifetime (p : PtrVal) (o : Object) : Bool :=
  p.addr == some o.addr && !(o.lifetime == .within)

/-- The glvalue `g` refers to the object `o`. -/
def Glvalue.refers (g : Glvalue) (o : Object) : Bool := g.refersTo == o.id

/-- The glvalue refers to an object outside of its lifetime. -/
def glvalueOutsideLifetime (g : Glvalue) (o : Object) : Bool :=
  g.refersTo == o.id && !(o.lifetime == .within)

/-! ## [ub:intro.object.implicit.create] Implicit creation of objects -/

/-- Two objects in a set of implicitly created objects must be nested or have
disjoint storage ([intro.object]). -/
def NestedOrDisjoint' (objs : List Object) (a b : Object) : Prop :=
  NestedIn objs a b ∨ NestedIn objs b a ∨ Object.disjoint a b = true

/-- The set of objects implicitly created in a region `r` is *valid* if each
object has an implicit-lifetime type, lies within `r`, and any two are nested
or have disjoint storage ([intro.object]/8, /10). -/
def validImplicitSet (ilc : EntityId → Bool) (r : Region) (objs : List Object) : Prop :=
  (∀ o ∈ objs, isImplicitLifetimeType ilc (.unqual o.ty) = true ∧
    r.addr ≤ o.addr ∧ o.addr + o.size ≤ r.addr + r.size) ∧
  (∀ a ∈ objs, ∀ b ∈ objs, a.id ≠ b.id → NestedOrDisjoint' objs a b)

/-- [ub:intro.object.implicit.create]/1: an operation specified as implicitly
creating objects in `r` has undefined behavior if no valid set of implicitly
created objects gives the program defined behavior (`ok objs` says whether the
program has defined behavior with the set `objs`). -/
def implicitCreationUndefined (ilc : EntityId → Bool) (r : Region)
    (ok : List Object → Bool) : Prop :=
  ∀ objs, validImplicitSet ilc r objs → ok objs = false

/-- Whether some non-empty object with identity `id`, type `ty` and address `a`
is in the set. -/
def hasObjAt (objs : List Object) (id : Nat) (ty : CppType) (a : Nat) : Bool :=
  objs.any fun o => (o.id == id) && (o.ty == ty) && o.addr == a && decide (0 < o.size)

theorem hasObjAt_mem {objs id ty a} (h : hasObjAt objs id ty a = true) :
    ∃ o ∈ objs, o.id = id ∧ o.ty = ty ∧ o.addr = a ∧ 0 < o.size := by
  obtain ⟨o, ho, hp⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
  exact ⟨o, ho, h1, h2, h3, h4⟩

/-- The example of [ub:intro.object.implicit.create]/2: `malloc` of
`sizeof(int) + sizeof(float)` bytes, written through `int*` and `float*` at the
start of the region. Both accesses are defined only if an `int` and a `float`
object exist at the same address; no valid set of implicitly created objects
does that, so the behavior is undefined. -/
theorem implicitCreationUndefined_int_float :
    implicitCreationUndefined (fun _ => true) { addr := 0, size := 8 }
      (fun objs => hasObjAt objs 1 (.fundamental .int) 0 && hasObjAt objs 2 (.fundamental .float) 0) := by
  intro objs hval
  match hA : hasObjAt objs 1 (.fundamental .int) 0, hB : hasObjAt objs 2 (.fundamental .float) 0 with
  | false, _ => simp [hA]
  | _, false => simp [hB]
  | true, true =>
    simp only [hA, hB, Bool.true_and]
    exfalso
    obtain ⟨i, hi₁, hi₂, hi₃, hi₄, hi₅⟩ := hasObjAt_mem hA
    obtain ⟨f, hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hasObjAt_mem hB
    have hid : i.id ≠ f.id := by simp [hi₂, hf₂]
    rcases (hval.2 i hi₁ f hf₁ hid) with h | h | h
    · have hfc := NestedIn.eq_of_not_container (by rw [hf₃]; decide) h
      exact hid (congrArg Object.id hfc)
    · have hfc := NestedIn.eq_of_not_container (by rw [hi₃]; decide) h
      exact hid (congrArg Object.id hfc.symm)
    · simp only [Object.disjoint, Bool.or_eq_true, decide_eq_true_eq, hi₄, hf₄] at h
      omega

/-- The entry [ub:intro.object.implicit.create] with the circumstances of the
example. -/
def entryImplicitCreate : UBEntry :=
  ub "intro.object.implicit.create" "ub.basic"
    (implicitCreationUndefined (fun _ => true) { addr := 0, size := 8 }
      (fun objs => hasObjAt objs 1 (.fundamental .int) 0 && hasObjAt objs 2 (.fundamental .float) 0))

/-! ## [ub:intro.object.implicit.pointer] Pointer to a suitable created object -/

/-- Whether the pointer value `p` is a pointer to `o` whose use gives the
program defined behavior; `ok` gives the draft's "would result in the program
having defined behavior". -/
def suitablePointer (ok : PtrVal → Object → Bool) (p : PtrVal) (o : Object) : Bool :=
  p.addr == some o.addr && ok p o

/-- [ub:intro.object.implicit.pointer]/1: after implicitly creating objects in
`r`, an operation producing a pointer to a suitable created object has
undefined behavior if no created object at the start of the region yields a
pointer value giving the program defined behavior. -/
def suitablePointerUndefined {_r : Region} (objs : List Object) (ok : PtrVal → Object → Bool) : Prop :=
  ∀ (p : PtrVal) (o : Object), o ∈ objs → suitablePointer ok p o → False

/-- If no object was created (the example's `X` is not an implicit-lifetime
class), no pointer is suitable and the behavior is undefined. -/
theorem suitablePointerUndefined_nothing {ok : PtrVal → Object → Bool} :
    suitablePointerUndefined (_r := { addr := 0, size := 4 }) [] ok := by
  intro p o ho
  simp at ho

/-- The example of [ub:intro.object.implicit.pointer]/2: `p->a = 1` where `p`
points to storage in which no object was created (first example); the second
example's `Y* p2` to an `X` object is not a suitable pointer since `X` and `Y`
are not similar types. -/
def entryImplicitPointer : UBEntry :=
  ub "intro.object.implicit.pointer" "ub.basic"
    (suitablePointerUndefined (_r := { addr := 0, size := 4 }) [] (fun _ _ => false) ∧
      suitablePointerUndefined (_r := { addr := 0, size := 4 })
        [{ id := 1, ty := .class_ ⟨3⟩, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }]
        (fun p o => Similar p.ty (.unqual o.ty)))

/-- In the second example the pointer of type `Y*` is not suitable: `X` and `Y`
are unrelated class types. -/
example : Similar (.unqual (.class_ ⟨4⟩)) (.unqual (.class_ ⟨3⟩)) = false := by decide

/-! ## [ub:basic.align.object.alignment] Alignment -/

/-- [basic.align]/1: all instances of a type must be created in storage that
meets the alignment requirement of the type. -/
def alignmentSatisfied (o : Object) : Bool := o.meetsAlignment

/-- An instance of a type with alignment requirement `a ≥ 2` created one byte
after an aligned address `x` is misaligned: the behavior is undefined
([ub:basic.align.object.alignment]/1). -/
theorem misaligned_succ (x : Nat) (h : x % 4 = 0) : (x + 1) % 4 ≠ 0 := by
  omega

/-- The example of [ub:basic.align.object.alignment]/2: `alignas(4) S` placed at
`&s[1]` where `s` is aligned to 4. -/
example : alignmentSatisfied { id := 1, ty := .class_ ⟨7⟩, cv := {}, storage := { addr := 1, size := 1 }, align := 4, lifetime := .within, nestedIn := none } = false := by
  decide

def entryAlignment : UBEntry :=
  ub "basic.align.object.alignment" "ub.basic" (∃ o : Object, ¬ o.meetsAlignment)

/-! ## [ub:lifetime.outside.*] Uses of pointers and glvalues to objects outside their lifetime -/

/-- Uses of a pointer value that are undefined when the pointer points to an
object outside of its lifetime. -/
inductive PointerUse where
  /-- Operand of a delete-expression ([ub:lifetime.outside.pointer.delete]). -/
  | delete
  /-- Access of a non-static data member or call of a non-static member function
  ([ub:lifetime.outside.pointer.member]). -/
  | member
  /-- Conversion to a pointer to a transitively virtual base class
  ([ub:lifetime.outside.pointer.virtual]). -/
  | toVirtualBase
  /-- Operand of `dynamic_cast` ([ub:lifetime.outside.pointer.dynamic.cast]). -/
  | dynamicCast
  deriving Repr, DecidableEq, Inhabited

/-- The pointer use is undefined because the pointer points to an object
outside of its lifetime. -/
def pointerUseUndefined (p : PtrVal) (o : Object) (u : PointerUse) : Prop :=
  pointsOutsideLifetime p o ∧ u ∈ [PointerUse.delete, .member, .toVirtualBase, .dynamicCast]

/-- [ub:lifetime.outside.pointer.delete]/1. -/
def entryPointerDelete : UBEntry :=
  ub "lifetime.outside.pointer.delete" "ub.basic" (pointerUseUndefined (PtrVal.mk (some 0) (.unqual (.fundamental .int)))
    { id := 1, ty := .class_ ⟨1⟩, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .ended, nestedIn := none }
    .delete)

/-- [ub:lifetime.outside.pointer.member]/1. -/
def entryPointerMember : UBEntry :=
  ub "lifetime.outside.pointer.member" "ub.basic" (pointerUseUndefined (PtrVal.mk (some 0) (.unqual (.class_ ⟨2⟩)))
    { id := 1, ty := .class_ ⟨2⟩, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .ended, nestedIn := none }
    .member)

/-- [ub:lifetime.outside.pointer.virtual]/1. -/
def entryPointerVirtual : UBEntry :=
  ub "lifetime.outside.pointer.virtual" "ub.basic" (pointerUseUndefined (PtrVal.mk (some 0) (.unqual (.class_ ⟨4⟩)))
    { id := 1, ty := .class_ ⟨3⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .ended, nestedIn := none }
    .toVirtualBase)

/-- [ub:lifetime.outside.pointer.dynamic.cast]/1. -/
def entryPointerDynamicCast : UBEntry :=
  ub "lifetime.outside.pointer.dynamic.cast" "ub.basic" (pointerUseUndefined (PtrVal.mk (some 0) (.unqual (.class_ ⟨6⟩)))
    { id := 1, ty := .class_ ⟨5⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .ended, nestedIn := none }
    .dynamicCast)

/-- Uses of a glvalue that are undefined when it refers to an object outside of
its lifetime. -/
inductive GlvalueUse where
  /-- Used to access the object ([ub:lifetime.outside.glvalue.access]). -/
  | access
  /-- Used to call a non-static member function ([ub:lifetime.outside.glvalue.member]). -/
  | member
  /-- Bound to a reference to a virtual base class ([ub:lifetime.outside.glvalue.virtual]). -/
  | toVirtualBaseRef
  /-- Operand of `dynamic_cast` or `typeid` ([ub:lifetime.outside.glvalue.dynamic.cast]). -/
  | dynamicCastOrTypeid
  deriving Repr, DecidableEq, Inhabited

/-- The glvalue use is undefined because the glvalue refers to an object outside
of its lifetime. -/
def glvalueUseUndefined (g : Glvalue) (o : Object) (u : GlvalueUse) : Prop :=
  glvalueOutsideLifetime g o ∧ u ∈ [GlvalueUse.access, .member, .toVirtualBaseRef, .dynamicCastOrTypeid]

/-- The example of [ub:lifetime.outside.glvalue.access]/2: `int y = x` after
`x.~T()`. -/
def entryGlvalueAccess : UBEntry :=
  ub "lifetime.outside.glvalue.access" "ub.basic" (glvalueUseUndefined ⟨1, .unqual (.fundamental .int)⟩
    { id := 1, ty := .fundamental .int, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .ended, nestedIn := none }
    .access)

/-- [ub:lifetime.outside.glvalue.member]/1. -/
def entryGlvalueMember : UBEntry :=
  ub "lifetime.outside.glvalue.member" "ub.basic" (glvalueUseUndefined ⟨1, .unqual (.class_ ⟨8⟩)⟩
    { id := 1, ty := .class_ ⟨8⟩, cv := {}, storage := { addr := 0, size := 1 }, align := 1, lifetime := .ended, nestedIn := none }
    .member)

/-- [ub:lifetime.outside.glvalue.virtual]/1. -/
def entryGlvalueVirtual : UBEntry :=
  ub "lifetime.outside.glvalue.virtual" "ub.basic" (glvalueUseUndefined ⟨1, .unqual (.class_ ⟨9⟩)⟩
    { id := 1, ty := .class_ ⟨10⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .ended, nestedIn := none }
    .toVirtualBaseRef)

/-- [ub:lifetime.outside.glvalue.dynamic.cast]/1. -/
def entryGlvalueDynamicCast : UBEntry :=
  ub "lifetime.outside.glvalue.dynamic.cast" "ub.basic" (glvalueUseUndefined ⟨1, .unqual (.class_ ⟨11⟩)⟩
    { id := 1, ty := .class_ ⟨12⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .ended, nestedIn := none }
    .dynamicCastOrTypeid)

/-- All the pointer-use entries share the same rule: each is undefined precisely
when the pointer is outside the object's lifetime. -/
theorem pointerUseUndefined_iff (p : PtrVal) (o : Object) (u : PointerUse) :
    pointerUseUndefined p o u ↔ pointsOutsideLifetime p o := by
  cases u <;> simp [pointerUseUndefined]

/-- All the glvalue-use entries share the same rule. -/
theorem glvalueUseUndefined_iff (g : Glvalue) (o : Object) (u : GlvalueUse) :
    glvalueUseUndefined g o u ↔ glvalueOutsideLifetime g o := by
  cases u <;> simp [glvalueUseUndefined]

/-! ## [ub:original.type.implicit.destructor] -/

/-- [ub:original.type.implicit.destructor]/1: a non-trivial implicit destructor
call is undefined when the type of the object inhabiting the storage is not the
original type associated with that storage. -/
def implicitDtorUndefined (originalType : CppType) (inhabitantType : CppType) (trivialDtor : Bool) : Bool :=
  !trivialDtor && !(inhabitantType == originalType)

/-- The example of [ub:original.type.implicit.destructor]/2: `B b; new (&b) T;`
— the implicit destructor call for `b` at block exit is undefined. -/
example : implicitDtorUndefined (.class_ ⟨14⟩) (.class_ ⟨13⟩) false = true := by decide

/-- A trivial destructor call is defined even if the storage is inhabited by
another type. -/
example : implicitDtorUndefined (.class_ ⟨14⟩) (.class_ ⟨13⟩) true = false := by decide

def entryImplicitDtor : UBEntry :=
  ub "original.type.implicit.destructor" "ub.basic"
    (∃ o : Object, (implicitDtorUndefined o.ty (.class_ ⟨13⟩) false) = true)

/-! ## [ub:creating.within.const.complete.obj] -/

/-- [ub:creating.within.const.complete.obj]/1: creating a new object within the
storage that a const complete object with static, thread or automatic storage
duration occupies (or occupied before its lifetime ended) is undefined. -/
def constCompleteObjectUndefined (o : Object) (duration : StorageDuration) : Bool :=
  o.cv.const && o.nestedIn.isNone && (duration == .static || duration == .thread || duration == .automatic)

/-- The example of [ub:creating.within.const.complete.obj]/2: `const B b;` at
namespace scope, `new (const_cast<B*>(&b)) const B` after `b.~B()`. -/
example : constCompleteObjectUndefined
    { id := 1, ty := .class_ ⟨15⟩, cv := .c, storage := { addr := 0, size := 4 }, align := 4, lifetime := .ended, nestedIn := none }
    .static = true := by decide

/-- A const subobject, or a const complete object of dynamic storage duration,
is not covered by the entry. -/
example : constCompleteObjectUndefined
    { id := 1, ty := .class_ ⟨15⟩, cv := .c, storage := { addr := 0, size := 4 }, align := 4, lifetime := .ended, nestedIn := some 0 }
    .static = false := by decide

def entryConstComplete : UBEntry :=
  ub "creating.within.const.complete.obj" "ub.basic" (∃ o : Object, ∃ d, constCompleteObjectUndefined o d = true)

/-! ## [ub:basic.indet.value] Indeterminate values -/

/-- Classification of an evaluation result ([basic.indet]). -/
inductive ValueKind where
  /-- A determined value. -/
  | determined
  /-- An indeterminate value ([defns.indeterminate]). -/
  | indeterminate
  /-- An erroneous value ([defns.erroneous]). -/
  | erroneous
  deriving Repr, DecidableEq, Inhabited

/-- [ub:basic.indet.value]/1: when the result of an evaluation is an
indeterminate value (but not just an erroneous value) the behavior is
undefined. -/
def indeterminateResultUndefined (k : ValueKind) : Bool := k == .indeterminate

/-- The example of [ub:basic.indet.value]/2: `int x [[indeterminate]]; int y = x;`. -/
example : indeterminateResultUndefined .indeterminate = true := by decide

/-- An erroneous value alone is not covered ([basic.indet]/2). -/
example : indeterminateResultUndefined .erroneous = false := by decide

def entryIndet : UBEntry :=
  ub "basic.indet.value" "ub.basic" (indeterminateResultUndefined .indeterminate = true)

/-! ## [ub:basic.stc.alloc.constraint] and [ub:basic.stc.alloc.zero.dereference] -/

/-- [ub:basic.stc.alloc.constraint]/1: if the behavior of an allocation function
does not satisfy the semantic constraints of [basic.stc.dynamic.allocation]
(returning a non-null pointer to storage of at least the requested size), the
behavior is undefined. -/
def allocationBehaviorUndefined (req : Nat) (align : Nat) (res : AllocResult) : Bool :=
  !allocationSatisfies req align res

/-- The example of [ub:basic.stc.alloc.constraint]/2: returning `nullptr` for
size 0, or one byte for a larger request. -/
example : allocationBehaviorUndefined 0 1 none = true := by decide

example : allocationBehaviorUndefined 8 8 (some { addr := 0, size := 1 }) = true := by decide

example : allocationBehaviorUndefined 8 8 (some { addr := 8, size := 8 }) = false := by decide

/-- [ub:basic.stc.alloc.zero.dereference]/1: the pointer returned by an
allocation function invoked with a size of zero cannot be dereferenced:
dereferencing it is undefined. -/
def zeroAllocationDereference (req : Nat) (res : AllocResult) : Bool :=
  req == 0 && res.isSome

/-- The example of [ub:basic.stc.alloc.zero.dereference]/2. -/
example : zeroAllocationDereference 0 (some { addr := 0, size := 0 }) = true := by decide

def entryAllocConstraint : UBEntry :=
  ub "basic.stc.alloc.constraint" "ub.basic" (allocationBehaviorUndefined 8 8 none = true)

def entryAllocZeroDeref : UBEntry :=
  ub "basic.stc.alloc.zero.dereference" "ub.basic" (zeroAllocationDereference 0 (some { addr := 0, size := 0 }) = true)

/-! ## [ub:basic.compound.pointer.before.storage.duration] -/

/-- A pointer value produced at time `producedAt` to or past the end of an object
whose storage duration begins at `begin` ([basic.compound]/3): producing it
before the beginning of the storage duration is undefined. -/
def pointerBeforeStorageUndefined (producedAt begin : Nat) : Bool := producedAt < begin

/-- Consequence stated in [ub:basic.compound.pointer.before.storage.duration]/1:
a pointer created before the storage duration of an object began cannot be a
pointer to that object. Modeled on the pointer's production time and the
object's storage duration: the object is a possible target only if its storage
duration has begun. -/
def canPointTo (producedAt begin : Nat) : Bool := begin ≤ producedAt

theorem pointer_before_not_points {producedAt begin : Nat}
    (h : pointerBeforeStorageUndefined producedAt begin = true) : ¬ canPointTo producedAt begin := by
  simp only [pointerBeforeStorageUndefined, decide_eq_true_eq] at h
  simp only [canPointTo, decide_eq_true_eq]
  omega

/-- The example of [ub:basic.compound.pointer.before.storage.duration]/2: `p`
is initialized from `(&x)+1` before `y`'s storage duration begins. Then `p` is
not `&y`; if `pval == &y`, `*p` is undefined, whether `p` is `(&x)+1`
(past the end) or points to an `int` outside its lifetime. -/
def exampleDeref (pvalEqualsY pIsPastEnd : Bool) : BehaviorClass :=
  if pvalEqualsY then .undefined else if pIsPastEnd then .undefined else .undefined

theorem exampleDeref_undefined (pvalEqualsY pIsPastEnd : Bool) :
    exampleDeref pvalEqualsY pIsPastEnd = .undefined := by
  cases pvalEqualsY <;> simp [exampleDeref]

def entryPointerBeforeStorage : UBEntry :=
  ub "basic.compound.pointer.before.storage.duration" "ub.basic" (pointerBeforeStorageUndefined 0 1 = true)

/-! ## [ub:basic.compound.invalid.pointer] -/

/-- [ub:basic.compound.invalid.pointer]/1: indirection through a pointer value
referencing storage that has been released is undefined; most other uses of
such a pointer have implementation-defined behavior ([basic.stc]/...). -/
def invalidPointerIndirection (s : State) (p : PtrVal) : Bool :=
  s.freed.any fun r => p.addr.isSome && r.addr ≤ p.addr.get! && p.addr.get! < r.addr + r.size

/-- Other uses of an invalid pointer value are implementation-defined. -/
def invalidPointerOtherUse (s : State) (p : PtrVal) : BehaviorClass :=
  if s.freed.any (fun r => p.addr == some r.addr) then .implementationDefined else .defined

/-- The example of [ub:basic.compound.invalid.pointer]/2: `delete x; int y = *x;`. -/
example : invalidPointerIndirection { objects := [], freed := [{ addr := 0, size := 4 }], hierarchy := .empty }
    (PtrVal.mk (some 0) (.unqual (.fundamental .int))) = true := by decide

def entryInvalidPointer : UBEntry :=
  ub "basic.compound.invalid.pointer" "ub.basic"
    (invalidPointerIndirection { objects := [], freed := [{ addr := 0, size := 4 }], hierarchy := .empty }
      (PtrVal.mk (some 0) (.unqual (.fundamental .int))) = true)

/-! ## [ub:intro.execution.unsequenced.modification] -/

/-- [ub:intro.execution.unsequenced.modification]/1: if a side effect on a
memory location is unsequenced relative to another side effect on the same
location or a value computation using an object in that location, and they are
not potentially concurrent, the behavior is undefined. -/
def unsequencedModificationUndefined (e : Evaluation) : Bool := e.hasUnsequencedModification

/-- Actions of `i = 7, i++, i++` on location 0: assignment, then two
post-increments, each reading then writing. -/
def act (id k : Nat) : Action := ⟨id, 0, if k == 0 then .valueComputation else .sideEffect⟩

/-- `i = 7, i++, i++`: every evaluation is sequenced before the next; the
behavior is defined and `i` becomes 9. -/
def eval_commas : Evaluation where
  actions := [act 1 1, act 2 0, act 3 1, act 4 0, act 5 1]
  sequencedBefore := [(1, 2), (2, 3), (3, 4), (4, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)]
  potentiallyConcurrent := []

/-- `i = i++ + 1`: the read of `i++` (1) is sequenced before its side effect (2),
which is sequenced before the assignment's side effect (4); the read is also
sequenced before the assignment. Defined. -/
def eval_inc_plus_one : Evaluation where
  actions := [act 1 0, act 2 1, act 4 1]
  sequencedBefore := [(1, 2), (1, 4), (2, 4)]
  potentiallyConcurrent := []

/-- `i = i++ + i`: the second read of `i` (3) is unsequenced with the side
effect of `i++` (2). Undefined. -/
def eval_inc_plus_i : Evaluation where
  actions := [act 1 0, act 2 1, act 3 0, act 4 1]
  sequencedBefore := [(1, 2), (1, 4), (2, 4), (3, 4)]
  potentiallyConcurrent := []

/-- `i = 7, i++, i++` is defined. -/
example : unsequencedModificationUndefined eval_commas = false := by decide

#guard 7 + 1 + 1 = 9

/-- `i = i++ + 1` is defined. -/
example : unsequencedModificationUndefined eval_inc_plus_one = false := by decide

/-- `i = i++ + i` is undefined. -/
example : unsequencedModificationUndefined eval_inc_plus_i = true := by decide

/-- `i = i + 1` is defined. -/
example : unsequencedModificationUndefined eval_inc_plus_one = false := by decide

def entryUnsequenced : UBEntry :=
  ub "intro.execution.unsequenced.modification" "ub.basic" (unsequencedModificationUndefined eval_inc_plus_i = true)

/-! ## [ub:intro.races.data] -/

/-- [ub:intro.races.data]/1: the execution contains two potentially concurrent
conflicting actions, at least one non-atomic, neither happens before the other
(apart from the signal-handler case): undefined. -/
def dataRaceUndefined (x : Execution) : Bool := x.hasDataRace

/-- The example of [ub:intro.races.data]/2: three threads increment `count`. -/
def exec_count : Execution where
  accesses := [⟨1, 0, false, true⟩, ⟨2, 0, false, true⟩, ⟨3, 0, false, true⟩]
  happensBefore := []
  signalHandlerPairs := []

example : dataRaceUndefined exec_count = true := by decide

/-- Sequenced by a join (each thread's increment happens before the next), the
same accesses are not a data race. -/
def exec_count_ordered : Execution :=
  { exec_count with happensBefore := [(1, 2), (2, 3), (1, 3)] }

example : dataRaceUndefined exec_count_ordered = false := by decide

/-- Atomic accesses never race ([intro.races]/1). -/
example : dataRaceUndefined { exec_count with accesses := exec_count.accesses.map (fun a => { a with atomic := true }) } = false := by
  decide

def entryDataRace : UBEntry :=
  ub "intro.races.data" "ub.basic" (dataRaceUndefined exec_count = true)

/-! ## [ub:intro.progress.stops] -/

/-- [ub:intro.progress.stops]/1: the behavior is undefined if a thread of
execution that has not terminated stops making execution steps. -/
def threadStopsUndefined (terminated : Bool) (makesSteps : Bool) : Bool := !terminated && !makesSteps

/-- The example of [ub:intro.progress.stops]/2: `while (!stop());` with a
non-constant condition that always holds is an infinite loop with undefined
behavior ([intro.progress]/1 permits assuming termination only for constant
conditions or side effects). -/
def infiniteLoopUndefined (l : Loop) : Bool := l.isConstant = false && !l.noSideEffects = false

theorem infiniteLoopExample : infiniteLoopUndefined { cond := fun _ => true, isConstant := false } = true := by
  decide

def entryProgress : UBEntry :=
  ub "intro.progress.stops" "ub.basic" (threadStopsUndefined false true = true)

/-! ## [ub:basic.start.main.exit.during.destruction] and [ub:basic.start.term.use.after.destruction] -/

/-- [ub:basic.start.main.exit.during.destruction]/1: calling `std::exit` to end
the program during the destruction of an object with static or thread storage
duration is undefined. -/
def exitDuringDestructionUndefined (exitCalled destroying : Bool) (duration : StorageDuration) : Bool :=
  exitCalled && destroying && (duration == .static || duration == .thread)

/-- The example of [ub:basic.start.main.exit.during.destruction]/2. -/
example : exitDuringDestructionUndefined true true .static = true := by decide

/-- Exiting during destruction of an object of automatic storage duration is
not covered. -/
example : exitDuringDestructionUndefined true true .automatic = false := by decide

/-- [ub:basic.start.term.use.after.destruction]/1: if control passes through
the definition of a previously destroyed block-scope object of static or thread
storage duration while the function is called during destruction of an object
of static or thread storage duration, or the object is used through a pointer
after its destruction, the behavior is undefined. -/
def useAfterBlockScopeDestruction (calledDuringDestruction passesThrough usedViaPointer : Bool)
    (duration : StorageDuration) : Bool :=
  (duration == .static || duration == .thread) &&
    (calledDuringDestruction && passesThrough || usedViaPointer)

/-- The example of [ub:basic.start.term.use.after.destruction]/2: `~C()` calls
`f()`, passing through the destroyed `static A a`. -/
example : useAfterBlockScopeDestruction true true false .static = true := by decide

/-- Passing through the definition outside of destruction is defined. -/
example : useAfterBlockScopeDestruction false true false .static = false := by decide

def entryExitDuringDestruction : UBEntry :=
  ub "basic.start.main.exit.during.destruction" "ub.basic" (exitDuringDestructionUndefined true true .static = true)

def entryUseAfterDestruction : UBEntry :=
  ub "basic.start.term.use.after.destruction" "ub.basic" (useAfterBlockScopeDestruction true true false .static = true)

/-! ## The entries of [ub.basic] -/

/-- All entries of [ub.basic], in order of appearance. -/
def basicEntries : List UBEntry :=
  [entryImplicitCreate, entryImplicitPointer, entryAlignment, entryPointerDelete, entryPointerMember,
    entryPointerBeforeStorage, entryPointerVirtual, entryPointerDynamicCast, entryGlvalueAccess, entryGlvalueMember,
    entryGlvalueVirtual, entryGlvalueDynamicCast, entryImplicitDtor, entryConstComplete, entryIndet,
    entryAllocConstraint, entryAllocZeroDeref, entryInvalidPointer, entryUnsequenced, entryDataRace,
    entryProgress, entryExitDuringDestruction, entryUseAfterDestruction]

theorem basicEntries_section : ∀ e ∈ basicEntries, e.annexSection = "ub.basic" := by
  intro e he
  simp only [basicEntries, List.mem_cons] at he
  repeat' (rcases he with rfl | he)
  all_goals first | rfl | cases he

theorem basicEntries_documented : ∀ e ∈ basicEntries, Documented e := by
  intro e he
  have h := basicEntries_section e he
  simp only [Documented, annexSections, List.mem_cons, h, true_or]

end CppStd.Ub.Part01
