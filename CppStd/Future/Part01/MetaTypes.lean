import CppStd.Future.Part01.Deprecation

/-!
# [depr.meta.types] Deprecated type traits

`is_trivial`, `is_pod`, `aligned_storage`, `aligned_union` and the
definitions of *trivial type* and *POD type* they rely on.
-/

namespace CppStd.Future.Part01

/-! A class, as far as [depr.meta.types]/3–4 are concerned, and a type as
far as the traits are concerned, are mutually recursive through the
non-static data members. -/
mutual
  structure ClassInfo where
    /-- The class is trivially copyable ([class.prop]). -/
    triviallyCopyable : Bool
    /-- Whether each eligible default constructor is trivial; empty if there
    is no eligible default constructor. -/
    defaultCtors : List Bool
    /-- The class is a standard-layout class ([class.prop]). -/
    standardLayout : Bool
    /-- Types of the non-static data members. -/
    members : List TypeDesc
    /-- No non-static data member is of non-POD class type (or array thereof). -/
    membersPod : Bool

  inductive TypeDesc where
    /-- `void`. -/
    | void
    /-- A scalar type ([basic.types.general]/9). -/
    | scalar
    /-- A class type with the given properties. -/
    | classOf (c : ClassInfo)
    /-- An array of the element type. -/
    | array (elem : TypeDesc)
    /-- A cv-qualified type. -/
    | cvq (cv : CV) (t : TypeDesc)
    /-- A closure type ([expr.prim.lambda.closure]); whether it is trivial or
    POD is unspecified. -/
    | closure
end

instance : Inhabited TypeDesc := ⟨.scalar⟩
instance : Inhabited ClassInfo := ⟨false, [], false, [], false⟩

/-- The unspecified facts about closure types ([depr.meta.types]/7, /13). -/
structure ClosureFacts where
  /-- Whether a closure type is a trivial type. -/
  closureIsTrivial : Bool
  /-- Whether a closure type is a POD type. -/
  closureIsPod : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [depr.meta.types]/3: a *trivial class* is a class that is trivially
copyable and has one or more eligible default constructors, all of which are
trivial. -/
def ClassInfo.isTrivial (c : ClassInfo) : Bool :=
  c.triviallyCopyable && (c.defaultCtors != []) && c.defaultCtors.all id

/-- [depr.meta.types]/3: a *trivial type* is a scalar type, a trivial class,
an array of such a type, or a cv-qualified version of one of these types.
Whether a closure type is trivial is unspecified ([depr.meta.types]/7). -/
def ClosureFacts.isTrivialType (F : ClosureFacts) : TypeDesc → Bool
  | .scalar => true
  | .classOf c => c.isTrivial
  | .array e => ClosureFacts.isTrivialType F e
  | .cvq _ t => ClosureFacts.isTrivialType F t
  | .closure => F.closureIsTrivial
  | .void => false

/-- [depr.meta.types]/4: a *POD class* is a class that is both a trivial
class and a standard-layout class, and has no non-static data members of type
non-POD class (or array thereof); a *POD type* is a scalar type, a POD class,
an array of such a type, or a cv-qualified version of one of these types.
Whether a closure type is POD is unspecified ([depr.meta.types]/13). -/
def ClosureFacts.isPodType (F : ClosureFacts) : TypeDesc → Bool
  | .scalar => true
  | .classOf c => c.isTrivial && c.standardLayout && c.membersPod
  | .array e => ClosureFacts.isPodType F e
  | .cvq _ t => ClosureFacts.isPodType F t
  | .closure => F.closureIsPod
  | .void => false

/-- The condition on the members of a POD class: every non-static data
member has POD type. -/
def ClassInfo.membersArePod (F : ClosureFacts) (c : ClassInfo) : Bool :=
  c.members.all (ClosureFacts.isPodType F)

/-- [depr.meta.types]/1 synopsis: `is_trivial<T>::value` and `is_pod<T>::value`
([depr.meta.types]/6, /10 Remarks): base characteristic `true_type` if `T` is a
trivial (POD) type, `false_type` otherwise. -/
def ClosureFacts.isTrivialValue (F : ClosureFacts) (T : TypeDesc) : Bool :=
  ClosureFacts.isTrivialType F T
def ClosureFacts.isPodValue (F : ClosureFacts) (T : TypeDesc) : Bool :=
  ClosureFacts.isPodType F T

/-- The POD-ness of the class members only matters for members of class
(array-of-class) type: scalar members are POD. -/
theorem ClassInfo.isPodType_members_iff (F : ClosureFacts) (c : ClassInfo) :
    ClosureFacts.isPodType F (.classOf c) = true ↔
      c.isTrivial = true ∧ c.standardLayout = true ∧ c.membersPod = true := by
  simp only [ClosureFacts.isPodType, Bool.and_eq_true, and_assoc]

/-- Every POD class is trivial; the converse fails for a trivial class with a
non-POD member (`metaE`). -/
theorem isPod_implies_isTrivial (F : ClosureFacts) (c : ClassInfo)
    (h : ClosureFacts.isPodType F (.classOf c) = true) : c.isTrivial = true := by
  simp only [ClosureFacts.isPodType, Bool.and_eq_true] at h
  exact h.1.1

/-- A class whose `membersPod` field records the POD-ness of its members is a
POD class exactly under the paragraph's definition. -/
theorem isPodType_class_iff (F : ClosureFacts) (c : ClassInfo)
    (h : c.membersPod = ClassInfo.membersArePod F c) :
    ClosureFacts.isPodType F (.classOf c) = (c.isTrivial && c.standardLayout && ClassInfo.membersArePod F c) := by
  rw [ClosureFacts.isPodType, h]

/-- Trivial types are closed under cv-qualification; POD types under arrays
and cv-qualification. -/
theorem isTrivialType_cvq (F : ClosureFacts) (cv : CV) (t : TypeDesc) :
    ClosureFacts.isTrivialType F (.cvq cv t) = ClosureFacts.isTrivialType F t := rfl
theorem isPodType_cvq (F : ClosureFacts) (cv : CV) (t : TypeDesc) :
    ClosureFacts.isPodType F (.cvq cv t) = ClosureFacts.isPodType F t := rfl
theorem isPodType_array (F : ClosureFacts) (t : TypeDesc) :
    ClosureFacts.isPodType F (.array t) = ClosureFacts.isPodType F t := rfl

/-- A class with no eligible default constructor is not trivial, whatever
else is true of it. -/
theorem isTrivial_noDefaultCtor (c : ClassInfo) (h : c.defaultCtors = []) : c.isTrivial = false := by
  simp [ClassInfo.isTrivial, h]

/-- A class with a non-trivial eligible default constructor is not trivial. -/
theorem isTrivial_nonTrivialDefaultCtor (c : ClassInfo) (d : Bool) (hd : d ∈ c.defaultCtors)
    (h : d = false) : c.isTrivial = false := by
  have hfalse : c.defaultCtors.all id = false := by
    cases hall : c.defaultCtors.all id with
    | false => rfl
    | true =>
        have := List.all_eq_true.1 hall d hd
        rw [h] at this
        exact Bool.noConfusion this
  simp only [ClassInfo.isTrivial, hfalse, Bool.and_false]

/-! ### Examples -/

/-- `struct A { int i; }` — trivially copyable, trivial default constructor,
standard-layout, POD members. -/
def metaA : ClassInfo := ⟨true, [true], true, [.scalar], true⟩
/-- `struct B { B(B&&); };` — no eligible default constructor: not trivial. -/
def metaB : ClassInfo := ⟨true, [], true, [.scalar], true⟩
/-- `struct C { virtual void f(); };` — not trivially copyable. -/
def metaC : ClassInfo := ⟨false, [true], true, [.scalar], true⟩
/-- `struct D { A a; };` — member of POD class type: POD. -/
def metaD : ClassInfo := ⟨true, [true], true, [.classOf metaA], true⟩
/-- `struct E { C c; };` — trivial and standard-layout but with a member of
non-POD class type: not POD. -/
def metaE : ClassInfo := ⟨true, [true], true, [.classOf metaC], false⟩

/-- An implementation for which closure types are neither trivial nor POD. -/
def closuresNotTrivial : ClosureFacts := ⟨false, false⟩

#guard metaA.isTrivial = true
#guard metaB.isTrivial = false
#guard metaC.isTrivial = false
#guard ClosureFacts.isTrivialType closuresNotTrivial (.classOf metaA) = true
#guard ClosureFacts.isTrivialType closuresNotTrivial (.array (.classOf metaA)) = true
#guard ClosureFacts.isTrivialType closuresNotTrivial (.cvq .cv (.classOf metaA)) = true
#guard ClosureFacts.isTrivialType closuresNotTrivial .void = false
#guard ClosureFacts.isPodType closuresNotTrivial .scalar = true
#guard ClosureFacts.isPodType closuresNotTrivial (.classOf metaD) = true
#guard ClosureFacts.isPodType closuresNotTrivial (.classOf metaE) = false
#guard metaE.isTrivial = true
#guard ClosureFacts.isTrivialType closuresNotTrivial .closure = false
#guard ClosureFacts.isTrivialType ⟨true, true⟩ .closure = true
#guard ClosureFacts.isTrivialValue closuresNotTrivial (.classOf metaB) = false
#guard ClosureFacts.isPodValue closuresNotTrivial (.array (.classOf metaD)) = true
#guard metaE.membersArePod closuresNotTrivial = false
#guard metaD.membersArePod closuresNotTrivial = true

/-- `remove_all_extents_t<T>` ([meta.trans.arr]): strips all array extents. -/
def TypeDesc.removeAllExtents : TypeDesc → TypeDesc
  | .array e => e.removeAllExtents
  | t => t

/-- `cv void`. -/
def TypeDesc.isCvVoid : TypeDesc → Bool
  | .void => true
  | .cvq _ .void => true
  | _ => false

/-- [depr.meta.types]/5, /9 Expects: `remove_all_extents_t<T>` is a complete
type or `cv void`. Completeness of a type is a property of the program, given
as a parameter. -/
def expectsCompleteOrCvVoid (complete : TypeDesc → Bool) (T : TypeDesc) : Prop :=
  complete T.removeAllExtents = true ∨ T.removeAllExtents.isCvVoid = true

/-- For `cv void` the Expects clause holds whatever `complete` says, and for
an array of `T` it reduces to the clause for `T`. -/
theorem expectsCompleteOrCvVoid_void (complete : TypeDesc → Bool) (cv : CV) :
    expectsCompleteOrCvVoid complete (.cvq cv .void) := Or.inr rfl
theorem expectsCompleteOrCvVoid_array (complete : TypeDesc → Bool) (T : TypeDesc) :
    expectsCompleteOrCvVoid complete (.array T) = expectsCompleteOrCvVoid complete T := rfl

/-! ## [depr.meta.types]/2 -/

/-- [depr.meta.types]/2: the behavior of a program that adds specializations
for any of the templates of this subclause is undefined, unless explicitly
permitted by the specification of the corresponding template. -/
def addsSpecializationOf (templates : List String) (programSpecializations : List String) : Bool :=
  programSpecializations.any (· ∈ templates)

/-- The deprecated templates of this subclause. -/
def deprMetaTemplates : List String :=
  ["is_trivial", "is_trivial_v", "is_pod", "is_pod_v", "aligned_storage", "aligned_storage_t",
   "aligned_union", "aligned_union_t"]

/-- Behavior of a program that adds specializations: undefined unless every
added specialization is explicitly permitted. -/
def behaviorOfProgram (programSpecializations : List String) (permitted : String → Bool) :
    BehaviorClass :=
  if addsSpecializationOf deprMetaTemplates programSpecializations then
    if programSpecializations.all permitted then .defined else .undefined
  else .defined

/-- A program adding an unpermitted specialization has undefined behavior. -/
theorem behaviorOfProgram_undefined (ps : List String) (permitted : String → Bool)
    (h : addsSpecializationOf deprMetaTemplates ps = true) (hp : ps.all permitted = false) :
    behaviorOfProgram ps permitted = .undefined := by
  simp only [behaviorOfProgram, h, hp, ite_true]
  rfl

/-- A program that adds no specialization of these templates has defined
behavior as far as this rule is concerned. -/
theorem behaviorOfProgram_noSpecialization (ps : List String) (permitted : String → Bool)
    (h : addsSpecializationOf deprMetaTemplates ps = false) :
    behaviorOfProgram ps permitted = .defined := by
  simp only [behaviorOfProgram, h, Bool.false_eq_true, ite_false]

#guard behaviorOfProgram ["is_trivial"] (fun _ => false) = .undefined
#guard behaviorOfProgram ["is_trivial"] (fun _ => true) = .defined
#guard behaviorOfProgram ["vector<int>"] (fun _ => false) = .defined

/-! ## `aligned_storage` -/

/-- The maximum of a list of natural numbers (0 for the empty list). -/
def natMaximum : List Nat → Nat
  | [] => 0
  | a :: l => max a (natMaximum l)

theorem natMaximum_mem {l : List Nat} (h : l ≠ []) : natMaximum l ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
      cases l with
      | nil =>
          rw [natMaximum, natMaximum, Nat.max_eq_left (Nat.zero_le a)]
          exact List.mem_cons.2 (Or.inl rfl)
      | cons b l' =>
          rcases Nat.le_total a (natMaximum (b :: l')) with hle | hle
          · rw [natMaximum, Nat.max_eq_right hle]
            exact List.mem_cons.2 (Or.inr (ih (by simp)))
          · rw [natMaximum, Nat.max_eq_left hle]
            exact List.mem_cons.2 (Or.inl rfl)

theorem natMaximum_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) : natMaximum l ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
      refine (Nat.max_le).2 ⟨h a (List.mem_cons.2 (Or.inl rfl)),
        ih (fun x hx => h x (List.mem_cons.2 (Or.inr hx)))⟩

theorem natMaximum_le_maximum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ natMaximum l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- The layout facts about object types that `aligned_storage` and
`aligned_union` depend on. -/
structure Layout where
  /-- `sizeof(T)`. -/
  sizeOf : TypeDesc → Nat
  /-- `alignof(T)`. -/
  alignOf : TypeDesc → Nat
  /-- The object types of the implementation (the set [basic.types] ranges
  over for `default-alignment`). -/
  objectTypes : List TypeDesc
  /-- Every object type has non-zero size and alignment. -/
  size_pos : ∀ t ∈ objectTypes, 0 < sizeOf t ∧ 0 < alignOf t
  /-- `char` is an object type of size 1 ([basic.fundamental]). -/
  charType : TypeDesc
  char_mem : charType ∈ objectTypes
  char_size : sizeOf charType = 1

variable (L : Layout)

/-- [depr.meta.types]/11: `default-alignment` is the most stringent alignment
requirement for any object type whose size is no greater than `Len`. -/
def Layout.defaultAlignment (L : Layout) (len : Nat) : Nat :=
  natMaximum ((L.objectTypes.filter fun t => L.sizeOf t ≤ len).map L.alignOf)

/-- For `Len` ≥ 1 the most stringent alignment is that of some object type of
size ≤ `Len`. -/
theorem defaultAlignment_isAlignOf (L : Layout) (len : Nat) (hlen : 0 < len) :
    ∃ t, t ∈ L.objectTypes ∧ L.sizeOf t ≤ len ∧ L.alignOf t = L.defaultAlignment len := by
  have hne : (L.objectTypes.filter fun t => decide (L.sizeOf t ≤ len)) ≠ [] := by
    intro hc
    have : L.charType ∉ L.objectTypes.filter fun t => decide (L.sizeOf t ≤ len) := by rw [hc]; simp
    exact this (List.mem_filter.2 ⟨L.char_mem, by rw [L.char_size]; simp [Nat.succ_le_of_lt hlen]⟩)
  have hmap : (L.objectTypes.filter fun t => decide (L.sizeOf t ≤ len)).map L.alignOf ≠ [] := by
    intro hc
    exact hne (List.map_eq_nil_iff.1 hc)
  have hm : natMaximum ((L.objectTypes.filter fun t => decide (L.sizeOf t ≤ len)).map L.alignOf) ∈
      (L.objectTypes.filter fun t => decide (L.sizeOf t ≤ len)).map L.alignOf := natMaximum_mem hmap
  rcases List.mem_map.1 hm with ⟨t, ht, hval⟩
  exact ⟨t, (List.mem_filter.1 ht).1, of_decide_eq_true (List.mem_filter.1 ht).2, hval⟩

/-- [depr.meta.types]/12 Mandates: `Len` is not zero; `Align` is `alignof(T)`
for some type `T` or `default-alignment`. -/
def alignedStorageMandates (L : Layout) (len : Nat) (align : Nat) : Prop :=
  len ≠ 0 ∧ (∃ t, L.alignOf t = align ∨ align = L.defaultAlignment len)

/-- A storage type is *suitable for use as uninitialized storage* for an
object of type `t` if it is large enough and sufficiently aligned. -/
def SuitableFor (L : Layout) (storage obj : TypeDesc) : Prop :=
  L.sizeOf obj ≤ L.sizeOf storage ∧ L.alignOf obj ∣ L.alignOf storage

/-- Whether a type is a standard-layout type. -/
def TypeDesc.isStandardLayout : TypeDesc → Bool
  | .classOf c => c.standardLayout
  | _ => false

/-- [depr.meta.types]/13: the member typedef `type` of `aligned_storage<Len, Align>`
denotes a trivial standard-layout type suitable for use as uninitialized
storage for any object whose size is at most `Len` and whose alignment is a
divisor of `Align`. -/
structure AlignedStorageType (L : Layout) (len align : Nat) where
  /-- `aligned_storage<Len, Align>::type`. -/
  storage : TypeDesc
  is_trivial : ClosureFacts.isTrivialType ⟨false, false⟩ storage = true
  is_standard_layout : storage.isStandardLayout = true
  suitable : ∀ obj, L.sizeOf obj ≤ len → L.alignOf obj ∣ align → SuitableFor L storage obj

/-- A storage type of size at least `Len` and alignment `Align` is suitable
(the note's `std::byte[Len]` with `alignas(Align)` is such a type). -/
def AlignedStorageType.mk' (L : Layout) (len align : Nat) (storage : TypeDesc)
    (ht : ClosureFacts.isTrivialType ⟨false, false⟩ storage = true) (hl : storage.isStandardLayout = true)
    (hs : len ≤ L.sizeOf storage) (ha : L.alignOf storage = align) :
    AlignedStorageType L len align :=
  ⟨storage, ht, hl, fun _obj hsize halign => ⟨Nat.le_trans hsize hs, ha ▸ halign⟩⟩

/-! ## `aligned_union` -/

/-- [depr.meta.types]/17 Mandates: at least one type is provided and each
type in `Types` is a complete object type. -/
def alignedUnionMandates (L : Layout) (complete : TypeDesc → Bool) (types : List TypeDesc) : Prop :=
  types ≠ [] ∧ ∀ t ∈ types, complete t = true ∧ t ∈ L.objectTypes

/-- [depr.meta.types]/18: `alignment_value` is the strictest alignment of all
types listed in `Types`. -/
def Layout.alignmentValue (L : Layout) (types : List TypeDesc) : Nat :=
  natMaximum (types.map L.alignOf)

/-- `alignment_value` is the alignment of some listed type when the list is
non-empty, and at least the alignment of every listed type. -/
theorem alignmentValue_mem (L : Layout) (types : List TypeDesc) (h : types ≠ []) :
    ∃ t, t ∈ types ∧ L.alignOf t = L.alignmentValue types := by
  have hmap : types.map L.alignOf ≠ [] := by
    intro hc
    cases types with
    | nil => exact absurd rfl h
    | cons _ _ => simp at hc
  rcases List.mem_map.1 (natMaximum_mem hmap) with ⟨t, ht, hval⟩
  exact ⟨t, ht, hval⟩

theorem le_alignmentValue (L : Layout) (types : List TypeDesc) (t : TypeDesc) (ht : t ∈ types) :
    L.alignOf t ≤ L.alignmentValue types :=
  natMaximum_le_maximum (List.mem_map.2 ⟨t, ht, rfl⟩)

/-- [depr.meta.types]/18: the member typedef `type` denotes a trivial
standard-layout type suitable for use as uninitialized storage for any
object whose type is listed in `Types`; its size is at least `Len`. -/
structure AlignedUnionType (L : Layout) (len : Nat) (types : List TypeDesc) where
  storage : TypeDesc
  is_trivial : ClosureFacts.isTrivialType ⟨false, false⟩ storage = true
  is_standard_layout : storage.isStandardLayout = true
  size_at_least : len ≤ L.sizeOf storage
  suitable : ∀ t ∈ types, SuitableFor L storage t

/-- If the storage is large enough for every listed type, suitability follows
from the size and alignment conditions. -/
def AlignedUnionType.ofSizes (L : Layout) (len : Nat) (types : List TypeDesc) (storage : TypeDesc)
    (ht : ClosureFacts.isTrivialType ⟨false, false⟩ storage = true) (hl : storage.isStandardLayout = true)
    (hs : len ≤ L.sizeOf storage)
    (hall : ∀ t ∈ types, L.sizeOf t ≤ L.sizeOf storage ∧ L.alignOf t ∣ L.alignOf storage) :
    AlignedUnionType L len types :=
  ⟨storage, ht, hl, hs, fun t ht => hall t ht⟩

/-- A storage type that is large enough for `Len` and for every listed
type, and whose alignment is a multiple of every listed alignment, is a
valid `aligned_union<Len, Types...>::type`. -/
def AlignedUnionType.ofSizes' (L : Layout) (len : Nat) (types : List TypeDesc) (storage : TypeDesc)
    (ht : ClosureFacts.isTrivialType ⟨false, false⟩ storage = true) (hl : storage.isStandardLayout = true)
    (hlen : len ≤ L.sizeOf storage)
    (hsizes : ∀ t ∈ types, L.sizeOf t ≤ L.sizeOf storage)
    (hdiv : ∀ t ∈ types, L.alignOf t ∣ L.alignOf storage) :
    AlignedUnionType L len types :=
  AlignedUnionType.ofSizes L len types storage ht hl hlen (fun t ht => ⟨hsizes t ht, hdiv t ht⟩)

/-- The size condition of `aligned_union` for the largest listed size: a
storage type of size at least the maximum of `Len` and the sizes in `Types`
is large enough. -/
theorem sizeAtLeast_of_maximum (L : Layout) (len : Nat) (types : List TypeDesc) (storage : TypeDesc)
    (h : natMaximum (len :: types.map L.sizeOf) ≤ L.sizeOf storage) : len ≤ L.sizeOf storage :=
  Nat.le_trans (Nat.le_max_left _ _) h

end CppStd.Future.Part01
