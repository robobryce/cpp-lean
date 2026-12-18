import CppStd.Memory.Part05.PolymorphicAllocator

/-!
# Notes and mandates of [mem.poly.allocator.mem]

The notes of [mem.poly.allocator.mem]/6, /9 and /12 explain why `allocate_bytes`
returns `void*` and why `T` is never deduced by `allocate_object` and
`new_object`; the *Mandates* of /14 requires the uses-allocator construction
of `T` to be well-formed. These are modelled here with a minimal account of
`static_cast` between pointers ([expr.static.cast]), of template argument
deduction from a function call ([temp.deduct.call]) and of the selection rule
of uses-allocator construction ([allocator.uses.construction]/1).
-/

namespace CppStd.Memory.Part05

/-! ## [mem.poly.allocator.mem]/6: why the return type of `allocate_bytes` is `void*` -/

/-- `T*` as a type. -/
def ptrType (t : CppType) : CppType := .pointer (.unqual t)

/-- `void*`. -/
def voidPtrType : CppType := ptrType (.fundamental .void)

/-- Identity of types ([basic.types.general]/1), which the core language owns
and `CppStd.Core` does not decide: it is a parameter of the pointer-conversion
rule below, with the properties the draft guarantees. -/
structure TypeIdentity where
  /-- Whether two types are the same type. -/
  same : CppType → CppType → Bool
  /-- Every type is the same as itself. -/
  same_refl : ∀ t, same t t = true
  /-- Distinct fundamental types are distinct. -/
  same_fundamental : ∀ a b : Fundamental, same (.fundamental a) (.fundamental b) = decide (a = b)

/-- [expr.static.cast]/12 (a pointer to `cv void` converts to a pointer to
object type), [conv.ptr] (conversion to `void*`) and the identity conversion:
a pointer value of type `src` can be converted to `dst` by `static_cast` when
both are pointers and the pointee of `src` is `void`, or the pointee of `dst`
is `void`, or the pointees are the same type. Other pointer conversions
(derived-to-base, base-to-derived) need a class hierarchy and are not
considered here. -/
def StaticCastablePointer (Id : TypeIdentity) (src dst : CppType) : Bool :=
  match src, dst with
  | .pointer f, .pointer t =>
      Id.same f.ty t.ty || (f.ty.isVoid && t.ty.isObjectType) || t.ty.isVoid
  | _, _ => false

/-- [expr.static.cast]/12: `void*` converts to the pointer to any object type
`U`, which is what lets a `U` object be constructed in the memory returned by
`allocate_bytes` ([mem.poly.allocator.mem]/6 note). -/
theorem StaticCastablePointer_void (Id : TypeIdentity) (U : CppType) (h : U.isObjectType = true) :
    StaticCastablePointer Id voidPtrType (ptrType U) = true := by
  simp [StaticCastablePointer, voidPtrType, ptrType, QualType.ty, QualType.unqual, CppType.isVoid, h]

/-- [expr.static.cast]/12: `void*` converts to `const void*` and to itself. -/
theorem StaticCastablePointer_void_void (Id : TypeIdentity) :
    StaticCastablePointer Id voidPtrType voidPtrType = true := by
  simp [StaticCastablePointer, voidPtrType, ptrType, QualType.ty, QualType.unqual, CppType.isVoid, Id.same_refl]

/-- The identity conversion: every pointer converts to its own type. -/
theorem StaticCastablePointer_refl (Id : TypeIdentity) (t : QualType) :
    StaticCastablePointer Id (.pointer t) (.pointer t) = true := by
  simp [StaticCastablePointer, Id.same_refl]

/-- A pointer to a concrete object type such as `byte*` does not convert to
the pointer to an unrelated object type by `static_cast`: the note of
[mem.poly.allocator.mem]/6 would not be satisfied by returning `byte*`. -/
theorem StaticCastablePointer_char_int (Id : TypeIdentity) :
    StaticCastablePointer Id (ptrType (.fundamental .char)) (ptrType (.fundamental .int)) = false := by
  simp [StaticCastablePointer, ptrType, QualType.ty, QualType.unqual, CppType.isVoid, Id.same_fundamental]

/-- Conversely, every object pointer converts to `void*` ([conv.ptr]/2). -/
theorem StaticCastablePointer_to_void (Id : TypeIdentity) (t : QualType) :
    StaticCastablePointer Id (.pointer t) (ptrType (.fundamental .void)) = true := by
  obtain ⟨c, tt⟩ := t
  simp [StaticCastablePointer, ptrType, QualType.ty, QualType.unqual, CppType.isVoid]

/-- [mem.poly.allocator.mem]/10: `allocate_object<T>(n)` returns
`static_cast<T*>(allocate_bytes(n * sizeof(T), alignof(T)))`: the address of
the storage returned by `allocate_bytes` is the pointer value of type `T*`
obtained by the conversion of the note. -/
theorem PolymorphicAllocator.allocateObject_noOverflow {T : CppType} {a : PolymorphicAllocator U}
    {n : Nat} {w : W} (h : n * L.sizeof T ≤ L.sizeTMax) :
    PolymorphicAllocator.allocateObject ops L T a n w =
      PolymorphicAllocator.allocateBytes ops a (n * L.sizeof T) (L.alignof T) w := by
  unfold PolymorphicAllocator.allocateObject
  rw [sizeOverflow_false_iff L T n |>.mpr h]
  simp

/-- The address returned by `allocate_bytes` converts to `U*` for every object
type `U` ([mem.poly.allocator.mem]/6): the block returned by
`allocateObject<T>` is a `T*`, and the same storage can be viewed as a `U*`
for constructing a `U` object in it. -/
theorem PolymorphicAllocator.allocateBytes_address_casts (Id : TypeIdentity) {U : CppType}
    {a : PolymorphicAllocator U} (hobj : U.isObjectType = true) (nbytes alignment : Nat) (w : W) :
    ∀ blk w', PolymorphicAllocator.allocateBytes ops a nbytes alignment w = Except.ok (blk, w') →
      StaticCastablePointer Id voidPtrType (ptrType U) = true :=
  fun _ _ _ => StaticCastablePointer_void Id U hobj

/-! ## [mem.poly.allocator.mem]/9 and /12: `T` is not deduced -/

/-- The types occurring in a function-template signature, as far as the
deduction of one template parameter `T` from a call is concerned. -/
inductive FT where
  /-- A type not mentioning `T`. -/
  | other
  /-- `size_t`. -/
  | sizeT
  /-- The template parameter `T`. -/
  | tmpl
  /-- `U*` for `U` built by `FT`. -/
  | ptr (u : FT)
  /-- A forwarding reference `Pack&&` to a pack of other template parameters. -/
  | forwardingPack
  /-- A non-deduced context ([temp.deduct.type]/5): the type mentions `T`
  but does not deduce it. -/
  | nonDeduced (u : FT)
  deriving Repr, DecidableEq, Inhabited

/-- Whether a type mentions the template parameter `T`. -/
def FT.mentions : FT → Bool
  | .other => false
  | .sizeT => false
  | .tmpl => true
  | .ptr u => u.mentions
  | .forwardingPack => false
  | .nonDeduced u => u.mentions

/-- [temp.deduct.type]: a parameter of type `p` deduces `T` when `T` appears
in it in a deduced context: `T` itself or `T*`, but not a non-deduced
context. -/
def FT.deduces : FT → Bool
  | .other => false
  | .sizeT => false
  | .tmpl => true
  | .ptr u => u.deduces
  | .forwardingPack => false
  | .nonDeduced _ => false

/-- A function template signature: parameter types and the return type. -/
structure TemplateSignature where
  /-- Parameter types, in order. -/
  params : List FT
  /-- Return type. -/
  ret : FT
  deriving Repr, DecidableEq

/-- [temp.deduct.call]/1: the template arguments are deduced from the types
of the call arguments, i.e. from the parameter types; the return type is not
used for deduction. -/
def TemplateSignature.deduced (s : TemplateSignature) : Bool :=
  s.params.any (·.deduces)

/-- [temp.deduct.call]/1, [temp.arg.explicit]: a call that provides no
explicit template argument for `T` is well-formed exactly when `T` is
deduced from an argument; otherwise `T` must be provided as a template
argument. -/
def TemplateSignature.callWithoutExplicit (s : TemplateSignature) : Conformance :=
  if s.deduced then Conformance.wellFormed else Conformance.illFormed

theorem TemplateSignature.callWithoutExplicit_iff {s : TemplateSignature} :
    s.callWithoutExplicit = Conformance.wellFormed ↔ s.deduced = true := by
  unfold TemplateSignature.callWithoutExplicit
  cases h : s.deduced <;> simp

/-- The signature of `template<class T> T* allocate_object(size_t n = 1);`
([mem.poly.allocator.mem]/8): the only parameter type is `size_t`. -/
def allocateObjectSignature : TemplateSignature :=
  { params := [.sizeT], ret := .ptr .tmpl }

/-- The signature of `template<class T, class... CtorArgs> T* new_object(CtorArgs&&...
ctor_args);` ([mem.poly.allocator.mem]/11). -/
def newObjectSignature : TemplateSignature :=
  { params := [.forwardingPack], ret := .ptr .tmpl }

/-- [mem.poly.allocator.mem]/9 note: `T` is not deduced by `allocate_object`
and must be provided as a template argument. -/
theorem allocateObjectSignature_needsExplicit :
    allocateObjectSignature.callWithoutExplicit = Conformance.illFormed := by
  decide

/-- [mem.poly.allocator.mem]/12 note: `T` is not deduced by `new_object` and
must be provided as a template argument. -/
theorem newObjectSignature_needsExplicit :
    newObjectSignature.callWithoutExplicit = Conformance.illFormed := by
  decide

/-- In both signatures `T` occurs only in the return type `T*`, which
mentions `T` but is not a deduction source ([temp.deduct.call]/1). -/
theorem allocateObjectSignature_T_in_return :
    allocateObjectSignature.ret.mentions = true ∧ allocateObjectSignature.ret.deduces = true ∧
      allocateObjectSignature.deduced = false := by
  decide

theorem newObjectSignature_T_in_return :
    newObjectSignature.ret.mentions = true ∧ newObjectSignature.ret.deduces = true ∧
      newObjectSignature.deduced = false := by
  decide

/-! ## [mem.poly.allocator.mem]/14: the *Mandates* of `construct` -/

/-- The forms of construction considered by uses-allocator construction
([allocator.uses.construction]/1). -/
inductive CtorForm where
  /-- `T(args...)`: plain construction. -/
  | plain
  /-- `T(allocator_arg, alloc, args...)`. -/
  | allocatorArg
  /-- `T(alloc, args...)`. -/
  | allocatorFirst
  deriving Repr, DecidableEq, Inhabited

/-- [allocator.uses.construction]/1: the form used to construct a `T` object
with allocator `alloc` and arguments `args`, given
`uses_allocator_v<T, decltype(alloc)>` (`uses`) and the well-formedness of
each form (`accepts form` is `is_constructible_v<T, ...>` for that form):
prefer `allocator_arg_t, Alloc, Args...`, then `Alloc, Args...`; if `T` does
not use an allocator, construct from `args` alone. `none` means every
candidate is ill-formed. -/
def UsesAllocatorConstruction.select (uses : Bool) (accepts : CtorForm → Bool) : Option CtorForm :=
  if uses then
    if accepts .allocatorArg then some .allocatorArg
    else if accepts .allocatorFirst then some .allocatorFirst
    else none
  else if accepts .plain then some .plain else none

theorem UsesAllocatorConstruction.select_of_uses {accepts : CtorForm → Bool} (h : accepts .allocatorArg = true) :
    UsesAllocatorConstruction.select true accepts = some .allocatorArg := by
  simp [UsesAllocatorConstruction.select, h]

theorem UsesAllocatorConstruction.select_of_uses_second {accepts : CtorForm → Bool}
    (h1 : accepts .allocatorArg = false) (h2 : accepts .allocatorFirst = true) :
    UsesAllocatorConstruction.select true accepts = some .allocatorFirst := by
  simp [UsesAllocatorConstruction.select, h1, h2]

theorem UsesAllocatorConstruction.select_not_uses {accepts : CtorForm → Bool}
    (h : accepts .plain = true) :
    UsesAllocatorConstruction.select false accepts = some .plain := by
  simp [UsesAllocatorConstruction.select, h]

/-- [allocator.uses.construction]/1: when `T` uses the allocator but no
allocator-aware constructor is well-formed, uses-allocator construction is
ill-formed. -/
theorem UsesAllocatorConstruction.select_none_iff {uses : Bool} {accepts : CtorForm → Bool}
    (huses : uses = true) :
    UsesAllocatorConstruction.select uses accepts = none ↔
      accepts .allocatorArg = false ∧ accepts .allocatorFirst = false := by
  unfold UsesAllocatorConstruction.select
  rw [huses]
  by_cases h1 : accepts CtorForm.allocatorArg = true
  · simp [h1]
  · by_cases h2 : accepts CtorForm.allocatorFirst = true
    · simp [h1, h2]
    · simp [h1, h2]

/-- The well-formedness of each construction form of a type with an allocator
and constructor arguments, and whether the type uses the allocator: the
properties of `T` that [mem.poly.allocator.mem]/14 and
[allocator.uses.construction] depend on. -/
structure ConstructorOps (W : Type) where
  /-- `uses_allocator_v<T, polymorphic_allocator<T>>`. -/
  uses : CppType → Bool
  /-- `is_constructible_v<T, ...>` for the arguments of each form. -/
  accepts : CppType → List Nat → CtorForm → Bool
  /-- Runs the selected constructor in the storage at `p`. -/
  run : CppType → CtorForm → (p : Nat) → (args : List Nat) → W → Throws W
  /-- `p->~T()` ([mem.poly.allocator.mem]/17), owned by the core language
  ([class.dtor]). -/
  destroyObj : CppType → Nat → W → W

/-- [mem.poly.allocator.mem]/14: *Mandates*: uses-allocator construction of `T`
with allocator `*this` and arguments `args` is well-formed. -/
def UsesAllocatorConstruction.WellFormed (C : ConstructorOps W) (T : CppType) (args : List Nat) : Prop :=
  UsesAllocatorConstruction.select (C.uses T) (C.accepts T args) ≠ none

instance (C : ConstructorOps W) (T : CppType) (args : List Nat) :
    Decidable (UsesAllocatorConstruction.WellFormed C T args) :=
  inferInstanceAs (Decidable (UsesAllocatorConstruction.select (C.uses T) (C.accepts T args) ≠ none))

/-- [mem.poly.allocator.mem]/14: a violation of the mandate makes the program
ill-formed. -/
def PolymorphicAllocator.constructConformance (C : ConstructorOps W) (T : CppType) (args : List Nat) :
    Conformance :=
  if UsesAllocatorConstruction.WellFormed C T args then Conformance.wellFormed else Conformance.illFormed

/-- The construction operation driven by uses-allocator construction
([allocator.uses.construction]/1): `construct(p, args)` selects the constructor
form and runs it in the storage at `p`. -/
def ObjectOperations.constructOf (C : ConstructorOps W) (T : CppType) (p : Nat) (args : List Nat)
    (w : W) : Throws W :=
  match UsesAllocatorConstruction.select (C.uses T) (C.accepts T args) with
  | some form => C.run T form p args w
  | none => Except.error (Exception.arbitrary 0)

/-- The core-language operations for `construct` and `destroy` ([mem.poly.allocator.mem]/14,
/17) driven by uses-allocator construction. -/
def ObjectOperations.ofUsesAllocator (C : ConstructorOps W) : ObjectOperations W where
  construct T _a p args w := ObjectOperations.constructOf C T p args w
  destroy T p w := C.destroyObj T p w

/-- [mem.poly.allocator.mem]/15-16: `construct(p, args)` constructs a `T`
object in the storage at `p` by uses-allocator construction; the constructor
selected by [allocator.uses.construction]/1 is the one run, and it throws
only if that constructor throws. -/
theorem PolymorphicAllocator.construct_of_usesAllocator {C : ConstructorOps W} {T : CppType}
    {a : PolymorphicAllocator T} {p : Nat} {args : List Nat} {w : W} {form : CtorForm}
    (h : UsesAllocatorConstruction.select (C.uses T) (C.accepts T args) = some form) :
    PolymorphicAllocator.construct (ObjectOperations.ofUsesAllocator C) T a p args w =
      C.run T form p args w := by
  show ObjectOperations.constructOf C T p args w = _
  unfold ObjectOperations.constructOf
  rw [h]

end CppStd.Memory.Part05
