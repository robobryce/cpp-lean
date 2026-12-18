import CppStd.Memory.Part01.Allocator

/-!
# [default.allocator.general]/1: the allocator completeness requirements;
# [default.allocator.general] synopsis: special member functions

Paragraph 1 says every specialization of the default allocator meets the
allocator completeness requirements of [allocator.requirements.completeness].
That subclause lives outside this unit, so its content is restated as a
minimal local structure (`Completeness`, `MeetsAllocatorCompleteness`)
and the claim is proved for `allocator<T>` for every `T`, complete or not.
-/

namespace CppStd.Memory.Part01

/-! ## Allocator completeness requirements ([allocator.requirements.completeness]) -/

/-- [allocator.requirements.completeness]/1 (minimal local definition; the
subclause belongs to [allocator.requirements]): which types are complete
types ([basic.types]), with the facts the draft fixes there: every
non-void fundamental type and every pointer type is complete — in
particular `T*` is complete whether or not `T` is — and `std::true_type` /
`std::false_type` ([meta.help]), which `allocator_traits` names for its
default traits, are complete class types. -/
structure Completeness where
  /-- `complete t = true` iff `t` is a complete type ([basic.types]). -/
  complete : QualType → Bool
  /-- [basic.fundamental]: every fundamental type other than `void` is complete. -/
  fundamental : ∀ f : Fundamental, f ≠ .void → complete (.mk {} (.fundamental f)) = true
  /-- [basic.compound]: a pointer type is complete whether or not its pointee is. -/
  pointer : ∀ q : QualType, complete (ptrTo q) = true
  /-- `std::true_type` ([meta.help]). -/
  trueType : QualType
  /-- `std::true_type` is a complete class type. -/
  trueTypeComplete : complete trueType = true
  /-- `std::false_type` ([meta.help]). -/
  falseType : QualType
  /-- `std::false_type` is a complete class type. -/
  falseTypeComplete : complete falseType = true

/-- [allocator.traits.general] synopsis, [allocator.requirements.completeness]/1:
the member types of `allocator_traits<Alloc>` other than `value_type` that
exist (`none`: the instantiation is ill-formed). -/
def AllocatorTraits.memberTypes (tr : AllocatorTraits) : List QualType :=
  tr.pointer :: [tr.constPointer, tr.voidPointer, tr.constVoidPointer, tr.differenceType,
    tr.sizeType].flatMap Option.toList

/-- [allocator.traits.types]/7–10: the Boolean traits among the member types
of `allocator_traits<Alloc>`. -/
def AllocatorTraits.boolTraits (tr : AllocatorTraits) : List BoolTraitType :=
  [tr.propagateOnContainerCopyAssignment, tr.propagateOnContainerMoveAssignment,
    tr.propagateOnContainerSwap, tr.isAlwaysEqual]

/-- [allocator.requirements.completeness]/1: completeness of a Boolean
trait member type: a type named by the allocator must be complete; the
symbolic `true_type`/`false_type` are the complete class types `comp`
names. -/
def BoolTraitType.completeIn (comp : Completeness) : BoolTraitType → Bool
  | .named t => comp.complete t
  | .trueType => comp.complete comp.trueType
  | .falseType => comp.complete comp.falseType

/-- [allocator.requirements.general] Table [tab:alloc.req], [allocator.requirements.completeness]/1:
`Alloc` is an allocator class for type `T` (`Alloc::value_type` is `T`) that
meets the allocator completeness requirements: `Alloc` is a complete type
and all the member types of `allocator_traits<Alloc>` other than
`value_type` are complete types — whether or not `T` is a complete type
(`value_type = T` is exempt and may be incomplete). -/
structure MeetsAllocatorCompleteness (env : TypeEnv) (isEmpty : QualType → Bool)
    (comp : Completeness) (alloc : QualType) (t : QualType) : Prop where
  /-- `Alloc::value_type` is `T`. -/
  valueType : env.member alloc .valueType = some t
  /-- "X is a complete type". -/
  allocatorComplete : comp.complete alloc = true
  /-- `allocator_traits<Alloc>` is well-formed and each of its member types
  other than `value_type` is a complete type. -/
  traits : ∃ tr : AllocatorTraits, allocatorTraits env isEmpty alloc = some tr ∧
    (∀ q ∈ tr.memberTypes, comp.complete q = true) ∧
    (∀ b ∈ tr.boolTraits, b.completeIn comp = true)

/-- [support.types.layout] (supporting definition): `ptrdiff_t` is a signed
integer type, hence not `void`. -/
theorem TypeEnv.ptrdiffT_ne_void (env : TypeEnv) : env.ptrdiffT ≠ .void := by
  intro h
  have hs := env.ptrdiffT_signed
  simp only [h, Fundamental.isSignedInteger] at hs
  exact absurd hs (by decide)

/-- [default.allocator.general]/1: all specializations of the default
allocator meet the allocator completeness requirements
[allocator.requirements.completeness]. `allocator<T>` is an allocator class
for `T`, it is a complete type (given by `halloc`: the synopsis is a class
definition whose member declarations do not require `T` to be complete),
and every member type of `allocator_traits<allocator<T>>` other than
`value_type` — `pointer`, `const_pointer`, `void_pointer`,
`const_void_pointer`, `difference_type`, `size_type`, the three propagation
traits and `is_always_equal` — is a complete type: the pointer types are
complete whether or not `T` is complete ([basic.compound]), `ptrdiff_t`
and `size_t` are non-void fundamental types, and the traits are
`true_type`/`false_type` (`propagate_on_container_move_assignment` is
`true_type` per the synopsis: `hpocma`). The statement has no hypothesis on
`T` being complete. -/
theorem defaultAllocator_meetsCompleteness {env : TypeEnv} {sizeT : Fundamental}
    {tmpl : TemplateId} {a : EntityId} {t : QualType} (comp : Completeness)
    (isEmpty : QualType → Bool) (h : IsDefaultAllocator env sizeT tmpl a t)
    (hempty : isEmpty (.mk {} (.class_ a)) = true)
    (halloc : comp.complete (.mk {} (.class_ a)) = true) (hsize : sizeT ≠ .void)
    (hpocma : env.member (.mk {} (.class_ a)) .propagateOnContainerMoveAssignment =
      some comp.trueType) :
    MeetsAllocatorCompleteness env isEmpty comp (.mk {} (.class_ a)) t := by
  have hv : env.member (.mk {} (.class_ a)) .valueType = some t := h.valueType
  have hp : env.member (.mk {} (.class_ a)) .pointer = none := h.others _ (by decide)
  have hcp : env.member (.mk {} (.class_ a)) .constPointer = none := h.others _ (by decide)
  have hvp : env.member (.mk {} (.class_ a)) .voidPointer = none := h.others _ (by decide)
  have hcvp : env.member (.mk {} (.class_ a)) .constVoidPointer = none := h.others _ (by decide)
  have hia : env.member (.mk {} (.class_ a)) .isAlwaysEqual = none := h.others _ (by decide)
  have hd : env.member (.mk {} (.class_ a)) .differenceType =
      some (.mk {} (.fundamental env.ptrdiffT)) := h.differenceType
  have hst : env.member (.mk {} (.class_ a)) .sizeType = some (.mk {} (.fundamental sizeT)) :=
    h.sizeType
  have hpm : env.member (.mk {} (.class_ a)) .propagateOnContainerMoveAssignment =
      some comp.trueType := hpocma
  have hpc : ∀ n ∈ [MemberName.propagateOnContainerCopyAssignment,
    .propagateOnContainerSwap], env.member (.mk {} (.class_ a)) n = none := by
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn'
    · exact h.others _ (by decide)
    · rcases List.mem_singleton.mp hn' with rfl
      exact h.others _ (by decide)
  refine ⟨hv, halloc, ?_⟩
  simp only [allocatorTraits, hv]
  refine ⟨_, rfl, ?_, ?_⟩
  · -- the member types are `T*`, `const T*`, `void*`, `const void*`, `ptrdiff_t`, `size_t`
    intro q hq
    simp only [AllocatorTraits.memberTypes, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.mem_cons, atPointer, hp, Option.getD_none,
      atReboundPointer, hcp, hvp, hcvp, pointerTraits_raw, pointerTraitsRaw, Option.bind_some,
      atDifferenceType, atSizeType, hd, hst] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | h
    · exact comp.pointer _
    · exact comp.pointer _
    · exact comp.pointer _
    · exact comp.pointer _
    · exact comp.fundamental _ (TypeEnv.ptrdiffT_ne_void env)
    · exact comp.fundamental _ hsize
    · exact absurd h (by simp)
  · -- the Boolean traits: `false_type`, `true_type`, `false_type`, `true_type`
    intro b hb
    simp [AllocatorTraits.boolTraits, boolTraitOr, hia, hempty, hpm,
      hpc MemberName.propagateOnContainerCopyAssignment (by decide),
      hpc MemberName.propagateOnContainerSwap (by decide), List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact comp.falseTypeComplete
    · exact comp.trueTypeComplete
    · exact comp.falseTypeComplete
    · exact comp.trueTypeComplete

/-! ## [default.allocator.general]/1 (example): an incomplete `T` -/

/-- [basic.fundamental] (example): `size_t` is a 64-bit unsigned integer type. -/
def exSizeT : QualType := .mk {} (.fundamental .unsignedLong)

/-- [basic.fundamental] (example): `ptrdiff_t` is `long`. -/
def exPtrdiffT : QualType := .mk {} (.fundamental .long)

/-- [default.allocator.general] (example): a type environment in which
entity 1 is `allocator<U>` for `U = u` with exactly the member types of the
synopsis (`propagate_on_container_move_assignment` is entity 2), entity 2 is
`true_type` and entity 3 is `false_type`. -/
def exampleAllocatorEnv (u : QualType) : TypeEnv where
  memberType c n :=
    if c.id = 1 then
      match n with
      | .valueType => some u
      | .sizeType => some exSizeT
      | .differenceType => some exPtrdiffT
      | .propagateOnContainerMoveAssignment => some (.mk {} (.class_ ⟨2⟩))
      | _ => none
    else none
  memberTemplate _ _ _ := none
  specializationOf c := if c.id = 1 then some (⟨5⟩, [u]) else none
  instantiate s args := if s.id = 5 then args[0]? else none
  ptrdiffT := .long
  ptrdiffT_signed := by decide

/-- [default.allocator.general] synopsis (example): entity 1 of
`exampleAllocatorEnv u` is `allocator<u>` with the synopsis' members. -/
theorem exampleIsDefaultAllocator (u : QualType) :
    IsDefaultAllocator (exampleAllocatorEnv u) .unsignedLong ⟨5⟩ ⟨1⟩ u := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ?_, ?_⟩
  · intro n hn
    cases n <;> simp_all <;> rfl
  · intro u'; rfl

/-- [basic.types] (example): a completeness oracle: every type is complete
except `void` and the class type with entity id 99, which stands for an
incomplete class. -/
def exampleComplete : QualType → Bool
  | .mk _ (.fundamental .void) => false
  | .mk _ (.fundamental _) => true
  | .mk _ (.pointer _) => true
  | .mk _ (.class_ c) => c.id != 99
  | _ => true

/-- [allocator.requirements.completeness]/1 (example): the oracle as a `Completeness`. -/
def exampleCompleteness : Completeness where
  complete := exampleComplete
  fundamental := by
    intro f hf
    cases f <;> simp [exampleComplete] at hf ⊢
  pointer := by intro q; rfl
  trueType := .mk {} (.class_ ⟨2⟩)
  trueTypeComplete := by decide
  falseType := .mk {} (.class_ ⟨3⟩)
  falseTypeComplete := by decide

-- [default.allocator.general]/1 (example): `allocator<Incomplete>`, where
-- `Incomplete` is an incomplete class type, still has complete
-- `allocator_traits` member types other than `value_type`: `Incomplete*`,
-- `const Incomplete*`, `void*`, `const void*`, `ptrdiff_t` and `size_t` are
-- all complete, and `is_always_equal` is `true_type`.
#guard !exampleComplete (.mk {} (.class_ ⟨99⟩))
#guard ((allocatorTraits (exampleAllocatorEnv (.mk {} (.class_ ⟨99⟩))) (fun _ => true)
    (.mk {} (.class_ ⟨1⟩))).map (AllocatorTraits.memberTypes · |>.map exampleComplete))
  == some [true, true, true, true, true, true]
example : ((allocatorTraits (exampleAllocatorEnv (.mk {} (.class_ ⟨99⟩))) (fun _ => true)
    (.mk {} (.class_ ⟨1⟩))).map (·.isAlwaysEqual)) = some BoolTraitType.trueType := by rfl

/-- [default.allocator.general]/1 (example): the theorem instantiated with
the example environment and oracle, for the incomplete `T`. -/
example : MeetsAllocatorCompleteness (exampleAllocatorEnv (.mk {} (.class_ ⟨99⟩)))
    (fun _ => true) exampleCompleteness (.mk {} (.class_ ⟨1⟩)) (.mk {} (.class_ ⟨99⟩)) :=
  defaultAllocator_meetsCompleteness exampleCompleteness _ (exampleIsDefaultAllocator _)
    rfl (by decide) (by decide) rfl

/-! ## [default.allocator.general] synopsis: special member functions -/

/-- [default.allocator.general] synopsis: the special member functions of
`allocator<T>` on an abstract object state `Alloc T` (one type per `T`):
`constexpr allocator() noexcept`, `constexpr allocator(const allocator&)
noexcept`, `template<class U> constexpr allocator(const allocator<U>&)
noexcept`, `constexpr ~allocator()` and `constexpr allocator& operator=
(const allocator&) = default` (constexpr-ness is not modelled; the
`Eff` monad records exceptions). -/
structure DefaultAllocatorSpecialMembers (E : Type) (Alloc : Type → Type) where
  /-- `allocator()` -/
  defaultCtor {T : Type} : Eff (Alloc T) E (Alloc T)
  /-- `allocator(const allocator& a)` -/
  copyCtor {T : Type} : Alloc T → Eff (Alloc T) E (Alloc T)
  /-- `template<class U> allocator(const allocator<U>& a)` -/
  convertingCtor {T U : Type} : Alloc U → Eff (Alloc T) E (Alloc T)
  /-- `~allocator()` -/
  destructor {T : Type} : Alloc T → Eff (Alloc T) E Unit
  /-- `operator=(const allocator& a)` -/
  copyAssign {T : Type} : Alloc T → Alloc T → Eff (Alloc T) E (Alloc T)

/-- [default.allocator.general] synopsis: the allocator has no state (the
synopsis declares no data members), so on a subsingleton object type every
special member is the stateless one: default construction and conversion
yield the (unique) state, copy construction and copy assignment yield their
argument, destruction does nothing, and the state thread is untouched. -/
def statelessSpecialMembers (E : Type) (Alloc : Type → Type)
    [∀ T, Subsingleton (Alloc T)] [∀ T, Inhabited (Alloc T)] :
    DefaultAllocatorSpecialMembers E Alloc where
  defaultCtor s := .ok (default, s)
  copyCtor a s := .ok (a, s)
  convertingCtor _ s := .ok (default, s)
  destructor _ s := .ok ((), s)
  copyAssign _ a s := .ok (a, s)

/-- [default.allocator.general] synopsis: all five special members are
`noexcept`. -/
theorem statelessSpecialMembers_noThrow (E : Type) (Alloc : Type → Type)
    [∀ T, Subsingleton (Alloc T)] [∀ T, Inhabited (Alloc T)]
    (T U : Type) (a : Alloc T) (b : Alloc U) (_s : Alloc T) :
    NoThrow ((statelessSpecialMembers E Alloc).defaultCtor (T := T)) ∧
    NoThrow ((statelessSpecialMembers E Alloc).copyCtor (T := T) a) ∧
    NoThrow ((statelessSpecialMembers E Alloc).convertingCtor (T := T) (U := U) b) ∧
    NoThrow ((statelessSpecialMembers E Alloc).destructor (T := T) a) ∧
    NoThrow ((statelessSpecialMembers E Alloc).copyAssign (T := T) a a) := by
  simp [statelessSpecialMembers, NoThrow]

/-- [default.allocator.general] synopsis: copy construction returns its
argument and copy assignment its right operand. -/
theorem statelessSpecialMembers_copy (E : Type) (Alloc : Type → Type)
    [∀ T, Subsingleton (Alloc T)] [∀ T, Inhabited (Alloc T)]
    {T : Type} (a b : Alloc T) (s : Alloc T) :
    (statelessSpecialMembers E Alloc).copyCtor (T := T) a s = .ok (a, s) ∧
      (statelessSpecialMembers E Alloc).copyAssign (T := T) a b s = .ok (b, s) :=
  ⟨rfl, rfl⟩

end CppStd.Memory.Part01
