import CppStd.Threads.Part02.Wait

/-!
# [atomics.ref.generic], [atomics.ref.generic.general] Class template `atomic_ref`

The abstract object model of `atomic_ref<T>`: which types it accepts, the
lifetime and access rules for the referenced object, and atomicity with respect
to other `atomic_ref` objects.
-/

namespace CppStd.Threads.Part02

/-! ## The `atomic_ref` environment -/

/-- Type traits the `atomic_ref` specification depends on; they are owned by
[meta.unary.prop] and [conv.qual] and not part of `CppStd.Core`. -/
structure RefTraits where
  /-- `is_trivially_copyable_v<T>` ([meta.unary.prop]). -/
  isTriviallyCopyable : QualType → Bool
  /-- `is_convertible_v<U*, T*>` ([meta.unary.prop]) for (unqualified) pointee
  types `U` and `T`. -/
  isConvertiblePtr : QualType → QualType → Prop
  /-- Similar types ([conv.qual]/2): `T` and `U` are similar if they have the
  same qualification-adjusted type. -/
  similar : QualType → QualType → Prop
  /-- Every type is similar to itself. -/
  similar_refl : ∀ T, similar T T
  /-- Similarity ignores top-level cv-qualification. -/
  similar_removeCV : ∀ T U, similar T U → similar T.removeCV U.removeCV
  /-- Similarity is symmetric. -/
  similar_symm : ∀ T U, similar T U → similar U T

/-- Parameters of the `atomic_ref` specification. -/
structure AtomicRefEnv (E : AtomicModel) where
  /-- Implementation-defined quantities. -/
  impl : AtomicImpl
  /-- Type traits. -/
  traits : RefTraits
  /-- The value type `remove_cv_t<T>` of a referred type `T`. -/
  Val : QualType → Type
  /-- Equality of value representations ([basic.types]) of values of the value
  type: `compare_exchange` compares value representations. -/
  sameRep : {T : QualType} → Val T → Val T → Prop

/-! ## [atomics.ref.generic.general]/1: the referenced object is atomic -/

/-- An `atomic_ref<T>` object ([atomics.ref.generic.general]): a reference to an
object of type `T`, living over an interval of time, through which atomic
operations are applied to the referenced object. -/
structure AtomicRef (E : AtomicModel) (T : QualType) where
  /-- The referenced object `*ptr`. -/
  ref : E.Obj
  /-- Begin of the lifetime of the `atomic_ref`. -/
  birth : Nat
  /-- End of the lifetime of the `atomic_ref`. -/
  death : Nat
  birth_le : birth ≤ death
  /-- The operations applied through this `atomic_ref`. -/
  ops : List E.Op

/-- [atomics.ref.generic.general]/1: an `atomic_ref` object applies atomic
operations to the object referenced by `*ptr` such that, for the lifetime of
the `atomic_ref` object, the object referenced by `*ptr` is an atomic object:
every operation applied through the reference is an atomic operation on the
referenced object, performed within the reference's lifetime. -/
def AtomicRef.appliesAtomically (E : AtomicModel) (T : QualType) (r : AtomicRef E T)
    (timeOf : E.Op → Nat) : Prop :=
  ∀ o ∈ r.ops, E.isAtomic o ∧ E.objOf o = some r.ref ∧ r.birth ≤ timeOf o ∧ timeOf o ≤ r.death

/-- Under that rule, all operations applied through the reference are accesses
to the same atomic object. -/
theorem AtomicRef.appliesAtomically_sameObj (E : AtomicModel) (T : QualType) (r : AtomicRef E T)
    (timeOf : E.Op → Nat) (h : r.appliesAtomically E T timeOf) (a b : E.Op)
    (ha : a ∈ r.ops) (hb : b ∈ r.ops) : E.objOf a = E.objOf b := by
  rw [(h a ha).2.1, (h b hb).2.1]

/-! ## [atomics.ref.generic.general]/2: well-formedness -/

/-- [atomics.ref.generic.general]/2: the program is ill-formed if
`is_trivially_copyable_v<T>` is `false`. -/
def atomicRefWellFormed (traits : RefTraits) (T : QualType) : Conformance :=
  if traits.isTriviallyCopyable T then .wellFormed else .illFormed

/-- [atomics.ref.generic.general]/5: the program is ill-formed if
`is_always_lock_free` is `false` and `is_volatile_v<T>` is `true`. -/
def atomicRefVolatileWellFormed (I : AtomicImpl) (T : QualType) : Conformance :=
  if I.refAlwaysLockFree T = false ∧ T.cv.volatile = true then .illFormed else .wellFormed

/-- A `const`-qualified or non-volatile referred type with a trivially
copyable type is well-formed. -/
theorem atomicRefVolatileWellFormed_of_notVolatile (I : AtomicImpl) (T : QualType)
    (h : T.cv.volatile = false) : atomicRefVolatileWellFormed I T = .wellFormed := by
  simp [atomicRefVolatileWellFormed, h]

/-- A volatile referred type that is always lock-free is well-formed. -/
theorem atomicRefVolatileWellFormed_of_lockFree (I : AtomicImpl) (T : QualType)
    (h : I.refAlwaysLockFree T = true) : atomicRefVolatileWellFormed I T = .wellFormed := by
  simp [atomicRefVolatileWellFormed, h]

/-- A volatile referred type that is not always lock-free is ill-formed. -/
theorem atomicRefVolatileWellFormed_volatile (I : AtomicImpl) (T : QualType)
    (h : I.refAlwaysLockFree T = false) (hv : T.cv.volatile = true) :
    atomicRefVolatileWellFormed I T = .illFormed := by
  simp [atomicRefVolatileWellFormed, h, hv]

/-- `is_const_v<T>`: whether the referred type is const. -/
def isConstT (T : QualType) : Bool := T.cv.const

/-- The *constraints* of the modifying members ([atomics.ref.ops]):
`is_const_v<T>` is `false`. -/
def notConstT (T : QualType) : Prop := T.cv.const = false

/-- Constraints are violated only for const-qualified types. -/
theorem notConstT_iff (T : QualType) : notConstT T ↔ T.cv.const = false := Iff.rfl

/-! ## [atomics.ref.generic.general]/3: lifetime and access rules -/

/-- The object referenced by `*ptr` and its lifetime. -/
structure ReferencedObject (E : AtomicModel) where
  /-- The object. -/
  obj : E.Obj
  /-- Birth and death of the object's lifetime ([basic.life]). -/
  birth : Nat
  death : Nat
  birth_le : birth ≤ death

/-- [atomics.ref.generic.general]/3: the lifetime of the object referenced by
`*ptr` shall exceed the lifetime of all `atomic_ref`s that reference the
object. -/
def lifetimeExceeds (obj : ReferencedObject E) (rs : List (AtomicRef E T)) : Prop :=
  ∀ r ∈ rs, r.ref = obj.obj → obj.birth ≤ r.birth ∧ r.death ≤ obj.death

/-- The rule is violated by an `atomic_ref` outliving the object. -/
theorem lifetimeExceeds_violated (obj : ReferencedObject E) (r : AtomicRef E T)
    (href : r.ref = obj.obj) (h : r.death > obj.death) : ¬ lifetimeExceeds obj [r] := by
  intro hl
  have := hl r (List.mem_singleton.mpr rfl) href
  omega

/-- [atomics.ref.generic.general]/3: while any `atomic_ref` instances exist
that reference the `*ptr` object, all accesses to that object shall exclusively
occur through those `atomic_ref` instances. -/
def accessesThroughRefs (E : AtomicModel) (timeOf : E.Op → Nat) (isAccessTo : E.Op → E.Obj → Prop)
    (obj : E.Obj) (rs : List (AtomicRef E T)) : Prop :=
  ∀ a : E.Op, isAccessTo a obj → ∃ r ∈ rs, r.birth ≤ timeOf a ∧ timeOf a ≤ r.death → a ∈ r.ops

/-- Two `atomic_ref` objects are concurrent when their lifetimes overlap. -/
def Concurrent (r r' : AtomicRef E T) : Prop := r.birth ≤ r'.death ∧ r'.birth ≤ r.death

/-- [atomics.ref.generic.general]/3: no subobject of the object referenced by
`atomic_ref` shall be concurrently referenced by any other `atomic_ref`
object: no two distinct concurrent references reference an object and its
subobject. -/
def noConcurrentSubobjectRef (subobjectOf : E.Obj → E.Obj → Prop) (rs : List (AtomicRef E T)) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs, subobjectOf r'.ref r.ref → r ≠ r' → ¬ Concurrent r r'

/-- The rule holds for a single reference. -/
theorem noConcurrentSubobjectRef_singleton (subobjectOf : E.Obj → E.Obj → Prop) (r : AtomicRef E T) :
    noConcurrentSubobjectRef subobjectOf [r] := by
  intro a ha b hb _ hne
  exact fun _ => hne ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)

/-- A reference concurrent with itself does not violate the rule. -/
theorem Concurrent_refl (r : AtomicRef E T) : Concurrent r r := ⟨r.birth_le, r.birth_le⟩

/-! ## [atomics.ref.generic.general]/4: atomicity with respect to other references -/

/-- [atomics.ref.generic.general]/4: atomic operations applied to an object
through a referencing `atomic_ref` are atomic with respect to atomic operations
applied through any other `atomic_ref` referencing the same object: they are
operations on the same atomic object. -/
def AtomicRef.atomicWithRespectTo (E : AtomicModel) (T : QualType) (r r' : AtomicRef E T)
    (timeOf : E.Op → Nat) (_hr : r.appliesAtomically E T timeOf) (_hr' : r'.appliesAtomically E T timeOf)
    (_hsame : r.ref = r'.ref) : Prop :=
  ∀ a ∈ r.ops, ∀ b ∈ r'.ops, E.isAtomic a ∧ E.isAtomic b ∧ E.objOf a = E.objOf b

/-- Two side effects applied through different references to the same object
are ordered in the modification order of that object. -/
theorem AtomicRef.atomicWithRespectTo_ordered (E : AtomicModel) (T : QualType) (r r' : AtomicRef E T)
    (timeOf : E.Op → Nat) (hr : r.appliesAtomically E T timeOf) (hr' : r'.appliesAtomically E T timeOf)
    (hsame : r.ref = r'.ref) (a : E.Op) (ha : a ∈ r.ops) (b : E.Op) (hb : b ∈ r'.ops)
    (hsa : E.isSideEffect a) (hsb : E.isSideEffect b) (hne : a ≠ b) :
    E.modBefore r.ref a b ∨ E.modBefore r.ref b a := by
  have ha' := hr a ha
  have hb' := hr' b hb
  rw [← hsame] at hb'
  exact E.modBefore_total r.ref a b hsa hsb ha'.2.1 hb'.2.1 hne

end CppStd.Threads.Part02
