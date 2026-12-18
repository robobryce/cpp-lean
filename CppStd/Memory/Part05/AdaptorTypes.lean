import CppStd.Memory.Part05.ScopedAdaptor

/-!
# Member types, construction constraints and remaining members of
[allocator.adaptor]

The synopsis of `scoped_allocator_adaptor` ([allocator.adaptor.syn]) inherits
most member typedefs from `allocator_traits<OuterAlloc>` and defines
`inner_allocator_type` ([allocator.adaptor.types]); `OUTERMOST_ALLOC_TRAITS`
([allocator.adaptor.members]/1) supplies the types used by `construct` and
`destroy`. Types are not part of `AllocatorTraits`, so the member types of a
plain allocator are a parameter (`TraitsTypes`).
-/

namespace CppStd.Memory.Part05

/-! ## [allocator.adaptor.syn]: member types -/

/-- The member typedefs of `allocator_traits<A>` ([allocator.traits]) that
`scoped_allocator_adaptor` inherits unchanged from `allocator_traits<OuterAlloc>`
([allocator.adaptor.syn], synopsis). -/
structure TraitTypes where
  /-- `value_type`. -/
  value_type : CppType
  /-- `size_type`. -/
  size_type : CppType
  /-- `difference_type`. -/
  difference_type : CppType
  /-- `pointer`. -/
  pointer : CppType
  /-- `const_pointer`. -/
  const_pointer : CppType
  /-- `void_pointer`. -/
  void_pointer : CppType
  /-- `const_void_pointer`. -/
  const_void_pointer : CppType
  deriving Inhabited

/-- The member types of the allocators that are not `scoped_allocator_adaptor`s
(owned by [allocator.traits]). -/
structure TraitsTypes (W : Type) where
  /-- `allocator_traits<A>` member types for a plain allocator `A`. -/
  of : AllocatorTraits W → TraitTypes

/-- [allocator.adaptor.syn], [allocator.adaptor.types]/1-5: the member types
of `scoped_allocator_adaptor<OuterAlloc, InnerAllocs...>`: those of
`allocator_traits<OuterAlloc>`, which is the outer allocator's node unless the
outer allocator is itself an adaptor, in which case its inherited types are
used; the inner allocators play no part. -/
def AllocNode.inheritedTypes (T : TraitsTypes W) : AllocNode W → TraitTypes
  | .leaf t => T.of t
  | .adaptorNoInner outer => AllocNode.inheritedTypes T outer
  | .adaptor outer _ => AllocNode.inheritedTypes T outer

/-- The inner allocators do not affect the member types ([allocator.adaptor.syn]). -/
theorem AllocNode.inheritedTypes_adaptor (T : TraitsTypes W) (outer inner : AllocNode W) :
    (AllocNode.adaptor outer inner).inheritedTypes T = outer.inheritedTypes T := rfl

/-- [allocator.adaptor.types]/3: `propagate_on_container_move_assignment` is
`true_type` if the trait is `true` for any `A` in the set of `OuterAlloc` and
`InnerAllocs...`. -/
theorem AllocNode.traits_propagateMove (usesArgs : Nat → List Nat → List Nat)
    (outer inner : AllocNode W) :
    (AllocNode.traits usesArgs (.adaptor outer inner)).propagateMove =
      ((AllocNode.traits usesArgs outer).propagateMove ||
        (AllocNode.traits usesArgs inner).propagateMove) := rfl

/-- [allocator.adaptor.types]/4: `propagate_on_container_swap` is `true_type` if
the trait is `true` for any `A` in the set of `OuterAlloc` and `InnerAllocs...`. -/
theorem AllocNode.traits_propagateSwap (usesArgs : Nat → List Nat → List Nat)
    (outer inner : AllocNode W) :
    (AllocNode.traits usesArgs (.adaptor outer inner)).propagateSwap =
      ((AllocNode.traits usesArgs outer).propagateSwap ||
        (AllocNode.traits usesArgs inner).propagateSwap) := rfl

/-- [allocator.adaptor.types]/3-4: for an adaptor without inner allocators the
flags are the outer allocator's. -/
theorem AllocNode.traits_propagateMove_noInner (usesArgs : Nat → List Nat → List Nat)
    (outer : AllocNode W) :
    (AllocNode.traits usesArgs (.adaptorNoInner outer)).propagateMove =
      (AllocNode.traits usesArgs outer).propagateMove := rfl

theorem AllocNode.traits_propagateSwap_noInner (usesArgs : Nat → List Nat → List Nat)
    (outer : AllocNode W) :
    (AllocNode.traits usesArgs (.adaptorNoInner outer)).propagateSwap =
      (AllocNode.traits usesArgs outer).propagateSwap := rfl

/-- The member types of an adaptor are those of `allocator_traits<OuterAlloc>`,
i.e. of the outer allocator's node. -/
theorem AllocNode.inheritedTypes_noInner (T : TraitsTypes W) (outer : AllocNode W) :
    (AllocNode.adaptorNoInner outer).inheritedTypes T = outer.inheritedTypes T := rfl

/-- [allocator.adaptor.members]/1: the member types of
`OUTERMOST_ALLOC_TRAITS(*this)`, i.e. of `allocator_traits<remove_reference_t<decltype(OUTERMOST(*this))>>`. -/
def AllocNode.outermostTypes (T : TraitsTypes W) (a : AllocNode W) : TraitTypes :=
  a.outermost.inheritedTypes T

/-- [allocator.adaptor.members]/1: `OUTERMOST_ALLOC_TRAITS(*this)` is the
`allocator_traits` of the outermost allocator, which is reached through the
chain of outer allocators; since the member types are inherited through that
same chain, `OUTERMOST_ALLOC_TRAITS(*this)` has the same member types as
`allocator_traits<OuterAlloc>`, i.e. as the adaptor itself. -/
theorem AllocNode.outermostTypes_eq_inherited (T : TraitsTypes W) (a : AllocNode W) :
    a.outermostTypes T = a.inheritedTypes T := by
  induction a with
  | leaf t => rfl
  | adaptorNoInner outer ih => exact ih
  | adaptor outer inner ih => exact ih

/-- [allocator.adaptor.members]/1: for an allocator that is not an adaptor,
`OUTERMOST_ALLOC_TRAITS(x)` is `allocator_traits` of `x` itself. -/
theorem AllocNode.outermostTypes_leaf (T : TraitsTypes W) (t : AllocatorTraits W) :
    (AllocNode.leaf t).outermostTypes T = T.of t := rfl

/-- [allocator.adaptor.syn], synopsis: `rebind<Tp>` of a
`scoped_allocator_adaptor<OuterAlloc, InnerAllocs...>` is
`scoped_allocator_adaptor<OuterTraits::rebind_alloc<Tp>, InnerAllocs...>`: the
outer allocator is rebound and the inner allocators are kept. -/
def AllocNode.rebind (re : AllocatorTraits W → CppType → AllocatorTraits W) (Tp : CppType) :
    AllocNode W → AllocNode W
  | .leaf t => .leaf (re t Tp)
  | .adaptorNoInner outer => .adaptorNoInner (AllocNode.rebind re Tp outer)
  | .adaptor outer inner => .adaptor (AllocNode.rebind re Tp outer) inner

/-- `rebind` keeps the inner allocator type. -/
theorem AllocNode.rebind_innerAllocatorType (re : AllocatorTraits W → CppType → AllocatorTraits W)
    (Tp : CppType) (outer inner : AllocNode W) :
    ((AllocNode.adaptor outer inner).rebind re Tp).innerAllocatorType = inner := rfl

/-- `rebind` yields a node whose `OUTERMOST` is a plain allocator, like the
node it is applied to ([allocator.adaptor.members]/1 note). -/
theorem AllocNode.rebind_outermost (re : AllocatorTraits W → CppType → AllocatorTraits W)
    (Tp : CppType) (a : AllocNode W) :
    ∃ t, (a.rebind re Tp).outermost = .leaf t :=
  AllocNode.outermost_isLeaf _

/-- [allocator.adaptor.syn]: the deduction guide
`scoped_allocator_adaptor(OuterAlloc, InnerAllocs...) -> scoped_allocator_adaptor<OuterAlloc, InnerAllocs...>`:
the argument types, in order, are the types of the allocators within the adaptor. -/
def AllocNode.allocatorTypes : AllocNode W → List (AllocatorTraits W)
  | .leaf t => [t]
  | .adaptorNoInner outer => outer.allocatorTypes
  | .adaptor outer inner => outer.allocatorTypes ++ inner.allocatorTypes

/-- The adaptor node for a list of allocator types `[OuterAlloc, InnerAllocs...]`. -/
def AllocNode.ofTypes : List (AllocatorTraits W) → AllocNode W
  | [] => .leaf Inhabited.default
  | [o] => .adaptorNoInner (.leaf o)
  | o :: rest => .adaptor (.leaf o) (.ofTypes rest)

/-- [allocator.adaptor.syn]: the deduction guide is a left inverse of
`allocatorTypes` for non-empty lists: deducing the template arguments from
arguments of the allocator types and building the adaptor yields an adaptor
whose allocators have the given types. -/
theorem AllocNode.ofTypes_allocatorTypes : ∀ (ts : List (AllocatorTraits W)), ts ≠ [] →
    (AllocNode.ofTypes ts).allocatorTypes = ts
  | [], h => absurd rfl h
  | [_], _ => rfl
  | o :: i :: rest, _ => by
    simp only [AllocNode.ofTypes, AllocNode.allocatorTypes, List.singleton_append,
      AllocNode.ofTypes_allocatorTypes (i :: rest) (by simp)]

/-- [allocator.adaptor.syn]: for an adaptor whose outer allocator is not itself
an adaptor, the deduction guide recovers the adaptor from the types of the
allocators within it (nested adaptors are not recoverable since
`scoped_allocator_adaptor<scoped_allocator_adaptor<X>>` contains the same
allocator types as `scoped_allocator_adaptor<X>`). -/
theorem AllocNode.ofTypes_allocatorTypes_adaptor (o i : AllocatorTraits W) :
    AllocNode.ofTypes (AllocNode.adaptor (.leaf o) (.adaptorNoInner (.leaf i))).allocatorTypes =
      AllocNode.adaptor (.leaf o) (.adaptorNoInner (.leaf i)) := rfl

theorem AllocNode.ofTypes_allocatorTypes_noInner (o : AllocatorTraits W) :
    AllocNode.ofTypes (AllocNode.adaptorNoInner (.leaf o)).allocatorTypes =
      AllocNode.adaptorNoInner (.leaf o) := rfl

/-! ## [allocator.adaptor.cnstr]: default constructibility and constraints -/

/-- Whether an allocator type is default-constructible, and the object produced
by value-initialization ([dcl.init]/8), which `scoped_allocator_adaptor()` needs
for every allocator within the adaptor ([allocator.adaptor.cnstr]/1). -/
structure DefaultConstructibility (W : Type) where
  /-- `some v` when the allocator type denoted by the node has a default
  constructor whose value-initialization yields the allocator object with
  traits `v`, `none` when it has none (then the default constructor of an
  adaptor containing it is ill-formed). -/
  valueInit : AllocNode W → Option (AllocatorTraits W)

/-- Value-initialize each allocator type of a list; `none` when one of them has
no default constructor. -/
def AllocNode.mapValueInit (D : DefaultConstructibility W) : List (AllocNode W) →
    Option (List (AllocatorTraits W))
  | [] => some []
  | c :: rest =>
      match D.valueInit c with
      | none => none
      | some v => (AllocNode.mapValueInit D rest).map (fun vs => v :: vs)

theorem AllocNode.mapValueInit_cons_some (D : DefaultConstructibility W) (c : AllocNode W)
    (v : AllocatorTraits W) (rest : List (AllocNode W)) (hv : D.valueInit c = some v) :
    AllocNode.mapValueInit D (c :: rest) = (AllocNode.mapValueInit D rest).map (fun vs => v :: vs) := by
  rw [AllocNode.mapValueInit, hv]

/-- [allocator.adaptor.cnstr]/1: `scoped_allocator_adaptor()` is well-formed
exactly when every allocator within the adaptor has a default constructor; it
value-initializes each of them. -/
def ScopedAdaptor.ofValues (shape : AllocNode W) (allocators : List (AllocatorTraits W)) :
    ScopedAdaptor W :=
  ⟨shape, allocators⟩

theorem ScopedAdaptor.ofValues_shape (shape : AllocNode W) (allocators : List (AllocatorTraits W)) :
    (ScopedAdaptor.ofValues shape allocators).shape = shape := rfl

theorem ScopedAdaptor.ofValues_allocators (shape : AllocNode W) (allocators : List (AllocatorTraits W)) :
    (ScopedAdaptor.ofValues shape allocators).allocators = allocators := rfl

/-- Mapping a function over an optional value yields `some b` exactly when the
value is `some a` with `f a = b`. -/
theorem Option.map_eq_some_iff'' {α β : Type} (f : α → β) (o : Option α) (b : β) :
    Option.map f o = some b ↔ ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => simp
  | some a => simp [Option.map_some]

def ScopedAdaptor.defaultChecked (D : DefaultConstructibility W) (shape : AllocNode W) :
    Option (ScopedAdaptor W) :=
  (AllocNode.mapValueInit D shape.components).map (ScopedAdaptor.ofValues shape)

/-- Mapping `valueInit` over a list of allocator types fails exactly when one
of them has no default constructor. -/
theorem List.mapM_valueInit_eq_none_iff (D : DefaultConstructibility W) :
    ∀ (l : List (AllocNode W)), AllocNode.mapValueInit D l = none ↔ ∃ c ∈ l, D.valueInit c = none := by
  intro l
  induction l with
  | nil => simp [AllocNode.mapValueInit]
  | cons c rest ih =>
    cases hc : D.valueInit c with
    | none =>
      rw [AllocNode.mapValueInit, hc]
      exact ⟨fun _ => ⟨c, List.mem_cons_self .., hc⟩, fun _ => rfl⟩
    | some v =>
      rw [AllocNode.mapValueInit_cons_some _ _ _ _ hc]
      constructor
      · intro h
        obtain ⟨d, hd, hD⟩ := ih.mp (Option.map_eq_none_iff.mp h)
        exact ⟨d, List.mem_cons_of_mem _ hd, hD⟩
      · intro ⟨d, hd, hD⟩
        cases List.mem_cons.mp hd with
        | inl e => rw [e, hc] at hD; simp at hD
        | inr h' => rw [ih.mpr ⟨d, h', hD⟩]; rfl

/-- Mapping `valueInit` over a list of allocator types succeeds exactly when each
of them has a default constructor. -/
theorem List.mapM_valueInit_ne_none_iff (D : DefaultConstructibility W) :
    ∀ (l : List (AllocNode W)), AllocNode.mapValueInit D l ≠ none ↔ ∀ c ∈ l, ∃ v, D.valueInit c = some v := by
  intro l
  induction l with
  | nil => simp [AllocNode.mapValueInit]
  | cons c rest ih =>
    cases hc : D.valueInit c with
    | none =>
      rw [AllocNode.mapValueInit, hc]
      constructor
      · intro h
        exact absurd rfl h
      · intro hall
        obtain ⟨v, hv⟩ := hall c (List.mem_cons_self ..)
        rw [hc] at hv
        simp at hv
    | some v =>
      rw [AllocNode.mapValueInit_cons_some _ _ _ _ hc]
      constructor
      · intro h
        intro d hd
        cases List.mem_cons.mp hd with
        | inl e => exact ⟨v, by rw [e, hc]⟩
        | inr h' =>
          refine ih.mp (fun hnone => h ?_) d h'
          rw [hnone]
          rfl
      · intro hall
        intro hnone
        obtain ⟨d, hd, hD⟩ := (List.mapM_valueInit_eq_none_iff D rest).mp (Option.map_eq_none_iff.mp hnone)
        obtain ⟨v, hv⟩ := hall d (List.mem_cons_of_mem _ hd)
        rw [hD] at hv
        simp at hv

/-- [allocator.adaptor.cnstr]/1: the default constructor is usable exactly when
every allocator type within the adaptor has a default constructor, and then
produces an adaptor whose allocators are the value-initialized objects. -/
theorem ScopedAdaptor.defaultChecked_eq_some (D : DefaultConstructibility W) (shape : AllocNode W)
    (x : ScopedAdaptor W) :
    ScopedAdaptor.defaultChecked D shape = some x ↔
      x.shape = shape ∧
        ∃ vs, AllocNode.mapValueInit D shape.components = some vs ∧ x.allocators = vs := by
  unfold ScopedAdaptor.defaultChecked
  rw [Option.map_eq_some_iff'']
  constructor
  · rintro ⟨vs, hm, hx⟩
    exact ⟨by rw [← hx]; rfl, vs, hm, by rw [← hx]; rfl⟩
  · rintro ⟨h1, vs, hm, h2⟩
    exact ⟨vs, hm, by rw [← h1, ← h2]; rfl⟩

/-- [allocator.adaptor.cnstr]/1: for an adaptor without inner allocators the
inner allocator is `*this`, so only the outer allocator needs a default
constructor; the adaptor is then `⟨shape, [v]⟩`. -/
theorem ScopedAdaptor.defaultChecked_noInner (D : DefaultConstructibility W) (outer : AllocNode W)
    (v : AllocatorTraits W) (hv : D.valueInit outer = some v) :
    ScopedAdaptor.defaultChecked D (.adaptorNoInner outer) = some ⟨.adaptorNoInner outer, [v]⟩ := by
  unfold ScopedAdaptor.defaultChecked
  simp only [AllocNode.components, AllocNode.mapValueInit, hv, Option.map_some]
  rfl

/-- [allocator.adaptor.cnstr]/1: if the outer allocator of an adaptor without
inner allocators has no default constructor, the default constructor of the
adaptor is ill-formed. -/
theorem ScopedAdaptor.defaultChecked_noInner_none (D : DefaultConstructibility W) (outer : AllocNode W)
    (hv : D.valueInit outer = none) :
    ScopedAdaptor.defaultChecked D (.adaptorNoInner outer) = none := by
  unfold ScopedAdaptor.defaultChecked
  simp only [AllocNode.components, AllocNode.mapValueInit, hv, Option.map_none]

/-- [allocator.adaptor.cnstr]/1: with a totally default-constructible outer
allocator the checked default constructor agrees with `ScopedAdaptor.default`. -/
theorem ScopedAdaptor.defaultChecked_total (D : DefaultConstructibility W) (shape : AllocNode W)
    (hd : ∀ c : AllocNode W, D.valueInit c = some Inhabited.default) :
    ScopedAdaptor.defaultChecked D shape = some (ScopedAdaptor.default shape) := by
  unfold ScopedAdaptor.defaultChecked ScopedAdaptor.default
  have hm : AllocNode.mapValueInit D shape.components = some (shape.components.map fun _ => Inhabited.default) := by
    induction shape.components with
    | nil => rfl
    | cons c rest ih => rw [AllocNode.mapValueInit_cons_some _ _ _ _ (hd c), ih, List.map_cons, Option.map_some]
  rw [hm]
  rfl

/-- [allocator.adaptor.cnstr]/1: the conformance of a call to the default
constructor: well-formed exactly when every allocator within the adaptor is
default-constructible. -/
def ScopedAdaptor.defaultConformance (D : DefaultConstructibility W) (shape : AllocNode W) : Conformance :=
  match AllocNode.mapValueInit D shape.components with
  | none => Conformance.illFormed
  | some _ => Conformance.wellFormed

theorem ScopedAdaptor.defaultConformance_iff (D : DefaultConstructibility W) (shape : AllocNode W) :
    ScopedAdaptor.defaultConformance D shape = Conformance.wellFormed ↔
      ∀ c ∈ shape.components, ∃ v, D.valueInit c = some v := by
  unfold ScopedAdaptor.defaultConformance
  cases hm : AllocNode.mapValueInit D shape.components with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro h
    obtain ⟨c, hc, hv⟩ := (List.mapM_valueInit_eq_none_iff D shape.components).mp hm
    obtain ⟨v, hv'⟩ := h c hc
    rw [hv] at hv'
    cases hv'
  | some vs =>
    constructor
    · intro _
      exact (List.mapM_valueInit_ne_none_iff D shape.components).mp (by rw [hm]; simp)
    · intro _
      trivial

/-- The default constructor is usable (`defaultChecked` returns a value) exactly
when the call is well-formed. -/
theorem ScopedAdaptor.defaultConformance_checked (D : DefaultConstructibility W) (shape : AllocNode W) :
    ScopedAdaptor.defaultConformance D shape = Conformance.wellFormed ↔
      ScopedAdaptor.defaultChecked D shape ≠ none := by
  unfold ScopedAdaptor.defaultConformance ScopedAdaptor.defaultChecked
  cases hm : AllocNode.mapValueInit D shape.components with
  | none => simp
  | some vs => simp

/-- [allocator.adaptor.cnstr]/6-7: the converting constructor from an adaptor
with a const outer allocator is usable exactly when
`is_constructible_v<OuterAlloc, const OuterA2&>` holds, and then initializes each
allocator within the adaptor with the corresponding allocator of `other`. -/
theorem ScopedAdaptor.converting_eq_some (C : AdaptorConstraints W) (other : ScopedAdaptor W)
    (h : C.constructibleFromConst other.shape other.allocators.head! other.shape.outermostTraits = true) :
    ScopedAdaptor.converting C true other = some ⟨other.shape, other.allocators⟩ := by
  simp [ScopedAdaptor.converting, h]

/-- [allocator.adaptor.cnstr]/6-7: the constraint of the const version is
`is_constructible_v<OuterAlloc, const OuterA2&>`. -/
theorem ScopedAdaptor.converting_eq_none (C : AdaptorConstraints W) (other : ScopedAdaptor W)
    (h : C.constructibleFromConst other.shape other.allocators.head! other.shape.outermostTraits = false) :
    ScopedAdaptor.converting C true other = none := by
  simp [ScopedAdaptor.converting, h]

/-- [allocator.adaptor.cnstr]/8-9: the constraint of the rvalue version is
`is_constructible_v<OuterAlloc, OuterA2>` (a different predicate from the const
version). -/
theorem ScopedAdaptor.converting_rvalue_eq_some (C : AdaptorConstraints W) (other : ScopedAdaptor W)
    (h : C.constructibleFrom other.shape other.allocators.head! other.shape.outermostTraits = true) :
    ScopedAdaptor.converting C false other = some ⟨other.shape, other.allocators⟩ := by
  simp [ScopedAdaptor.converting, h]

/-- [allocator.adaptor.cnstr]/4-5: the copy and move constructors need no
constraint: the allocators within `other` have the same types as those of the
new adaptor, and allocators are copy- and move-constructible by the *Allocator*
requirements ([allocator.requirements.general] Table). -/
theorem ScopedAdaptor.copy_shape (other : ScopedAdaptor W) :
    (other.copy).shape = other.shape ∧ (other.move).shape = other.shape := ⟨rfl, rfl⟩

theorem ScopedAdaptor.copy_allocators (other : ScopedAdaptor W) :
    (other.copy).allocators = other.allocators ∧ (other.move).allocators = other.allocators := ⟨rfl, rfl⟩

/-! ## [allocator.adaptor.members]: remaining members -/

/-- [allocator.adaptor.members]/4: `outer_allocator() const` returns
`static_cast<const OuterAlloc&>(*this)`: the same subobject as the non-const
overload, const-qualified. -/
def ScopedAdaptor.outerAllocatorConst (x : ScopedAdaptor W) : AllocatorTraits W :=
  x.allocators.head!

/-- The two overloads of `outer_allocator()` denote the same allocator subobject
([allocator.adaptor.members]/3-4). -/
theorem ScopedAdaptor.outerAllocatorConst_eq (x : ScopedAdaptor W) :
    x.outerAllocatorConst = x.outerAllocator' := rfl

/-- [allocator.adaptor.members]/6: `allocate(n, hint)` returns
`allocator_traits<OuterAlloc>::allocate(outer_allocator(), n, hint)`, where
`hint` is a `const_void_pointer` of the outer allocator's traits. -/
def ScopedAdaptor.allocateWithHint
    (allocateHint : AllocatorTraits W → Nat → Nat → W → Except Exception (Block × W))
    (x : ScopedAdaptor W) (n hint : Nat) (w : W) : Except Exception (Block × W) :=
  allocateHint x.outerAllocator' n hint w

/-- [allocator.adaptor.members]/5-6: when the hinted overload of the outer
allocator's `allocate` ignores the hint, `allocate(n, hint)` is `allocate(n)`. -/
theorem ScopedAdaptor.allocateWithHint_ignoreHint
    (allocateHint : AllocatorTraits W → Nat → Nat → W → Except Exception (Block × W))
    (h : ∀ a n hint w, allocateHint a n hint w = a.allocate n w)
    (x : ScopedAdaptor W) (n hint : Nat) (w : W) :
    ScopedAdaptor.allocateWithHint allocateHint x n hint w = x.allocate n w := by
  unfold ScopedAdaptor.allocateWithHint ScopedAdaptor.allocate
  exact h _ _ _ _

/-- [allocator.adaptor.members]/11-12: `construct` and `destroy` use the types
`pointer`, `size_type` and `const_void_pointer` of `OUTERMOST_ALLOC_TRAITS(*this)`
([allocator.adaptor.members]/1), which are those of the outer allocator's traits
(`AllocNode.outermostTypes_eq_inherited`). -/
theorem ScopedAdaptor.outermostTypes (T : TraitsTypes W) (x : ScopedAdaptor W) :
    x.shape.outermostTypes T = x.shape.outermost.inheritedTypes T := rfl

/-- [allocator.adaptor.syn], synopsis: copy and move assignment are defaulted:
the allocators within `*this` are assigned from the corresponding allocators of
`other`, which for the traits modelled here yields the allocators of `other`. -/
def ScopedAdaptor.assign (other : ScopedAdaptor W) : ScopedAdaptor W :=
  ⟨other.shape, other.allocators⟩

theorem ScopedAdaptor.assign_allocators (other : ScopedAdaptor W) :
    (other.assign).allocators = other.allocators ∧ (other.assign).shape = other.shape := ⟨rfl, rfl⟩

/-- [allocator.adaptor.syn], synopsis: `~scoped_allocator_adaptor()` is trivial
(inferred from the trivial destructibility of the allocators) and has no effect
on the world; unlike a pool resource's destructor it releases nothing. -/
def ScopedAdaptor.destroyObject (_x : ScopedAdaptor W) (w : W) : W := w

theorem ScopedAdaptor.destroyObject_noEffect (x : ScopedAdaptor W) (w : W) :
    x.destroyObject w = w := rfl

end CppStd.Memory.Part05
