import CppStd.Classes.Part01.MemLayout
import CppStd.Classes.Part01.Prop

/-!
# Content of four notes: [class.prop]/5, [class.prop]/7 and
[class.mem.general]/21–22

Each of these paragraphs is a note whose sentence points at normative text in
another subclause. That text is modelled here as data, predicates and theorems
over the class model of this unit.
-/

namespace CppStd.Classes.Part01

/-! ## [class.prop]/5 – the layout of standard-layout classes

"Standard-layout classes are useful for communicating with code written in
other programming languages. Their layout is specified in [class.mem.general]
and [expr.rel]." The layout rules referred to are the address-order note of
[class.mem.general]/24 and the address rules of [class.mem.general]/31.
-/

/-- The layout an implementation chooses for objects of one class: the size
and alignment of the object, the offset of each direct non-static data member
subobject (declaration order) and of each direct base class subobject
(base-specifier-list order), all relative to the address of the object. -/
structure LayoutTable where
  /-- `sizeof(T)` -/
  size : Nat
  /-- `alignof(T)` -/
  alignment : Nat
  /-- Offsets of the direct non-static data member subobjects. -/
  memberOffsets : List Nat
  /-- Offsets of the direct base class subobjects. -/
  baseOffsets : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The offsets of the non-variant, non-zero-size members, in declaration
order; these are the members the ordering rule of [class.mem.general]/24
applies to. -/
def orderedMemberOffsets (X : ClassShape) (offsets : List Nat) : List Nat :=
  ((X.members.zip offsets).filter (fun p => memberSubjectToOrderRule p.1)).map Prod.snd

/-- [class.mem.general]/24 (the part [expr.rel] relies on): the layout of a
class has one offset per non-static data member and the non-variant,
non-zero-size members are allocated so that later members have higher
addresses within a class object. -/
def memberOrderConstraint (X : ClassShape) (L : LayoutTable) : Prop :=
  L.memberOffsets.length = X.members.length ∧
    addressesIncrease (orderedMemberOffsets X L.memberOffsets) = true

/-- [class.mem.general]/31: for a standard-layout class object the address of
the object is the address of its first non-static data member (if that is not
a bit-field) and of each of its base class subobjects; padding may occur
within the object but not at its beginning. -/
def standardLayoutAddressConstraint (X : ClassShape) (L : LayoutTable) : Prop :=
  L.baseOffsets.length = X.bases.length ∧
    paddingAtStart L.memberOffsets = false ∧
    sameAddressAsFirstMember X (fun s => L.memberOffsets[s.index]?.getD 0) 0 ∧
    L.baseOffsets.all (· == 0) = true

/-! ### Address order: lemmas about `addressesIncrease` -/

/-- In an increasing list, every element of the tail is greater than the head. -/
private theorem addressesIncrease_head_gt :
    ∀ (l : List Nat), addressesIncrease l = true →
      ∀ (a b : Nat) (l₂ : List Nat), l = a :: l₂ → b ∈ l₂ → a < b := by
  intro l
  induction l with
  | nil => intro _ a b l₂ heq _; simp at heq
  | cons x t ih =>
    intro h a b l₂ heq hb
    injection heq with hx ht
    subst hx; subst ht
    cases t with
    | nil => simp at hb
    | cons c r =>
      simp only [addressesIncrease, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hb with hb | hb
      · subst hb
        exact h.1
      · exact Nat.lt_trans h.1 (ih h.2 c b r rfl hb)

/-- The tail of a list of length at least two increases as well. -/
private theorem addressesIncrease_tail (x : Nat) (t : List Nat) (ht : t ≠ [])
    (h : addressesIncrease (x :: t) = true) : addressesIncrease t = true := by
  cases t with
  | nil => simp at ht
  | cons c r =>
    simp only [addressesIncrease, Bool.and_eq_true] at h
    exact h.2

/-- In an increasing list, every element after a given element `a` is greater
than `a`. -/
private theorem addressesIncrease_later : ∀ (l l₁ : List Nat) (a : Nat) (l₂ : List Nat),
    addressesIncrease l = true → l = l₁ ++ a :: l₂ → ∀ b ∈ l₂, a < b := by
  intro l l₁
  induction l₁ generalizing l with
  | nil =>
    intro a l₂ h heq b hb
    rw [List.nil_append] at heq
    subst heq
    exact addressesIncrease_head_gt _ h a b l₂ rfl hb
  | cons x l₁' ih =>
    intro a l₂ h heq b hb
    rw [List.cons_append] at heq
    subst heq
    exact ih (l₁' ++ a :: l₂) a l₂ (addressesIncrease_tail x _ (by simp) h) rfl b hb

/-- [class.mem.general]/24, [expr.rel]: in any class, a non-variant,
non-zero-size data member that is declared before another such member has a
lower address within the object. Stated on the zipped member/offset list:
`(m, o)` occurs at some position and `(m', o')` later. -/
theorem memberOrderConstraint_member_order {X : ClassShape} {L : LayoutTable}
    (h : memberOrderConstraint X L) :
    ∀ (pre : List (DataMember × Nat)) (m : DataMember) (o : Nat) (rest : List (DataMember × Nat)),
      X.members.zip L.memberOffsets = pre ++ (m, o) :: rest → memberSubjectToOrderRule m = true →
      ∀ m' o', (m', o') ∈ rest → memberSubjectToOrderRule m' = true → o < o' := by
  intro pre m o rest heq hm m' o' hmem hm'
  have hinc := h.2
  have hf : orderedMemberOffsets X L.memberOffsets =
      ((pre.filter (fun p => memberSubjectToOrderRule p.1)).map Prod.snd) ++ o ::
        ((rest.filter (fun p => memberSubjectToOrderRule p.1)).map Prod.snd) := by
    rw [orderedMemberOffsets, heq]
    simp [hm]
  rw [hf] at hinc
  refine addressesIncrease_later _ _ _ _ hinc rfl o' ?_
  simp only [List.mem_map]
  exact ⟨(m', o'), List.mem_filter.mpr ⟨hmem, hm'⟩, rfl⟩

/-- The index of an element of a list splits the list. -/
private theorem split_at_index {α : Type} : ∀ (z : List α) (i : Nat) (p : α), z[i]? = some p →
    ∃ pre rest, z = pre ++ p :: rest ∧ pre.length = i := by
  intro z
  induction z with
  | nil => intro i p h; cases h
  | cons x t ih =>
    intro i p h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨[], t, rfl, rfl⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨pre, rest, heq, hlen⟩ := ih i' p h
      exact ⟨x :: pre, rest, by simp [heq], by simp [hlen]⟩

/-- [class.mem.general]/24, [expr.rel]: in any class, if the `i`-th and the
`j`-th non-static data members (in declaration order, `i < j`) are both
non-variant and of non-zero size, the `i`-th has the lower address. -/
theorem memberOrderConstraint_member_order_index {X : ClassShape} {L : LayoutTable}
    (h : memberOrderConstraint X L) {i j : Nat} (hij : i < j)
    {m₁ : DataMember} {o₁ : Nat} (hm₁ : X.members[i]? = some m₁) (ho₁ : L.memberOffsets[i]? = some o₁)
    {m₂ : DataMember} {o₂ : Nat} (hm₂ : X.members[j]? = some m₂) (ho₂ : L.memberOffsets[j]? = some o₂)
    (hs₁ : memberSubjectToOrderRule m₁ = true) (hs₂ : memberSubjectToOrderRule m₂ = true) :
    o₁ < o₂ := by
  have hzip₁ : (X.members.zip L.memberOffsets)[i]? = some (m₁, o₁) :=
    List.getElem?_zip_eq_some.mpr ⟨hm₁, ho₁⟩
  have hzip₂ : (X.members.zip L.memberOffsets)[j]? = some (m₂, o₂) :=
    List.getElem?_zip_eq_some.mpr ⟨hm₂, ho₂⟩
  obtain ⟨pre, rest, heq, hlen⟩ := split_at_index _ i (m₁, o₁) hzip₁
  have hmem : (m₂, o₂) ∈ rest := by
    have hj' : j - pre.length = j - pre.length - 1 + 1 := by rw [hlen]; omega
    rw [heq, List.getElem?_append_right (by rw [hlen]; omega), hj', List.getElem?_cons_succ] at hzip₂
    exact List.mem_of_getElem? hzip₂
  exact memberOrderConstraint_member_order h pre m₁ o₁ rest heq hs₁ m₂ o₂ hmem hs₂

/-! ### The implementation's layout function and what a standard-layout class gets from it -/

/-- [class.prop]/5 note: the layout of standard-layout classes is specified in
[class.mem.general] and [expr.rel]. An implementation's layout function is an
explicit parameter constrained by those rules: the address-order rule holds for
every class, and the address rules of [class.mem.general]/31 hold for every
standard-layout class. -/
structure LayoutImplementation where
  /-- The layout the implementation chooses for objects of each class. -/
  layout : ClassShape → LayoutTable
  /-- [class.mem.general]/24: non-variant, non-zero-size members are allocated
  in increasing address order in every class. -/
  order : ∀ X, memberOrderConstraint X (layout X)
  /-- [class.mem.general]/31: address rules for standard-layout classes. -/
  standardLayoutAddress : ∀ X, standardLayout X = true → standardLayoutAddressConstraint X (layout X)

/-- The address of a member subobject `s` of an object of class `X` laid out
as `L` at address `objAddr`. -/
def subobjectAddress (L : LayoutTable) (objAddr : Nat) (s : Subobject) : Nat :=
  objAddr + L.memberOffsets[s.index]?.getD 0

/-- [expr.rel], [class.mem.general]/24: for any class, pointers to two
non-variant, non-zero-size member subobjects of the same object compare in
declaration order. -/
theorem LayoutImplementation.member_pointers_ordered (I : LayoutImplementation) (X : ClassShape)
    {i j : Nat} (hij : i < j) {m₁ : DataMember} {o₁ : Nat}
    (hm₁ : X.members[i]? = some m₁) (ho₁ : (I.layout X).memberOffsets[i]? = some o₁)
    {m₂ : DataMember} {o₂ : Nat}
    (hm₂ : X.members[j]? = some m₂) (ho₂ : (I.layout X).memberOffsets[j]? = some o₂)
    (hs₁ : memberSubjectToOrderRule m₁ = true) (hs₂ : memberSubjectToOrderRule m₂ = true)
    (objAddr : Nat) :
    subobjectAddress (I.layout X) objAddr (.member m₁ i) <
      subobjectAddress (I.layout X) objAddr (.member m₂ j) := by
  have hlt := memberOrderConstraint_member_order_index (L := I.layout X) (I.order X) hij hm₁ ho₁ hm₂ ho₂ hs₁ hs₂
  rw [subobjectAddress, subobjectAddress]
  simp only [Subobject.index]
  rw [ho₁, ho₂]
  simp only [Option.getD_some]
  omega

/-- [class.mem.general]/31: for a standard-layout class, the first non-static
data member (if not a bit-field) has the same address as the object; here, it
is at offset 0. -/
theorem LayoutImplementation.standardLayout_firstMemberOffset (I : LayoutImplementation)
    (X : ClassShape) (hsl : standardLayout X = true) {m : DataMember}
    (hm : X.members.head? = some m) (hb : m.bitFieldWidth.isNone) :
    (I.layout X).memberOffsets[0]? = some 0 := by
  obtain ⟨hlen, hpad, haddr, hbases⟩ := I.standardLayoutAddress X hsl
  cases hm₂ : X.members with
  | nil =>
    rw [hm₂] at hm
    cases hm
  | cons m' rest =>
    rw [hm₂] at hm
    simp only [List.head?_cons, Option.some.injEq] at hm
    subst hm
    simp only [sameAddressAsFirstMember, hm₂] at haddr
    rcases haddr with hbf | haddr'
    · simp_all
    · simp only [Subobject.index] at haddr'
      have hlen' : (I.layout X).memberOffsets.length = rest.length + 1 := by
        rw [(I.order X).1, hm₂]; rfl
      cases ho : (I.layout X).memberOffsets[0]? with
      | none =>
        rw [ho, Option.getD_none] at haddr'
        rw [List.getElem?_eq_none_iff] at ho
        omega
      | some o =>
        rw [ho, Option.getD_some] at haddr'
        rw [← haddr']

/-- [class.mem.general]/31: for a standard-layout class, every direct base
class subobject has the same address as the object (offset 0). -/
theorem LayoutImplementation.standardLayout_baseOffsets (I : LayoutImplementation)
    (X : ClassShape) (hsl : standardLayout X = true) :
    ((I.layout X).baseOffsets.all (· == 0)) = true :=
  (I.standardLayoutAddress X hsl).2.2.2

/-- [class.mem.general]/31: for a standard-layout class there is no padding at
the start of the object. -/
theorem LayoutImplementation.standardLayout_noPaddingAtStart (I : LayoutImplementation)
    (X : ClassShape) (hsl : standardLayout X = true) :
    paddingAtStart (I.layout X).memberOffsets = false :=
  (I.standardLayoutAddress X hsl).2.1

/-- [class.mem.general]/31: every base class subobject of a standard-layout
class object is at the object's address. -/
theorem LayoutImplementation.standardLayout_baseAddress (I : LayoutImplementation)
    (X : ClassShape) (hsl : standardLayout X = true) (objAddr : Nat) (k : Nat)
    (hk : k < X.bases.length) :
    objAddr + ((I.layout X).baseOffsets[k]?.getD 0) = objAddr := by
  have hlen := (I.standardLayoutAddress X hsl).1
  have hk' : k < (I.layout X).baseOffsets.length := by rw [hlen]; exact hk
  have hall := I.standardLayout_baseOffsets X hsl
  have h0 : (I.layout X).baseOffsets[k]? = some 0 := by
    rw [List.getElem?_eq_getElem hk']
    rw [show ((I.layout X).baseOffsets[k]) = 0 from
      beq_iff_eq.mp ((List.all_eq_true.mp hall) _ (List.getElem_mem hk'))]
  rw [h0]
  simp

/-! ### Checks -/

/-- `int` as a data member type. -/
private def intMember (n : String) : DataMember :=
  { name := some n, ty := .scalar (.mk {} (.fundamental .int)), access := .publicAccess }

private def cls (id : Nat) (bases : List BaseClass) (members : List DataMember) : ClassShape :=
  { id := EntityId.mk id, key := .struct, bases := bases, members := members, isAggregate := true }
private def base (id : Nat) (f : ClassFacts) : BaseClass :=
  { id := EntityId.mk id, name := .identifier "", virtual := false, access := .publicAccess, facts := f }

/-- `struct B { int i; };` -/
private def B' : ClassShape := cls 1 [] [intMember "i"]
/-- `struct C : B { };` -/
private def C' : ClassShape := cls 2 [base 1 (computedFacts B')] []
/-- `struct POD { int i; int j; };` -/
private def POD' : ClassShape := cls 3 [] [intMember "i", intMember "j"]

/-- The natural layout of `B`: `i` at offset 0, size and alignment 4. -/
private def BLayout : LayoutTable := { size := 4, alignment := 4, memberOffsets := [0], baseOffsets := [] }

/-- The natural layout of `POD`, with `i` at offset 0 and `j` at offset 4. -/
private def PODLayout : LayoutTable :=
  { size := 8, alignment := 4, memberOffsets := [0, 4], baseOffsets := [] }

/-- The natural layout of `C : B`: one base subobject at offset 0, no members. -/
private def CLayout : LayoutTable := { size := 4, alignment := 4, memberOffsets := [], baseOffsets := [0] }

example : memberOrderConstraint POD' PODLayout := by
  simp only [memberOrderConstraint, orderedMemberOffsets, cls, intMember, POD', PODLayout]; decide

example : standardLayoutAddressConstraint POD' PODLayout := by
  simp only [standardLayoutAddressConstraint, sameAddressAsFirstMember, paddingAtStart, cls, intMember, POD', PODLayout]; decide

example : standardLayoutAddressConstraint B' BLayout := by
  simp only [standardLayoutAddressConstraint, sameAddressAsFirstMember, paddingAtStart, cls, intMember, B', BLayout]; decide

/-- Padding at the start violates [class.mem.general]/31 for a standard-layout class. -/
example : ¬ (standardLayoutAddressConstraint POD' { PODLayout with memberOffsets := [4, 8] }) := by
  simp only [standardLayoutAddressConstraint, sameAddressAsFirstMember, paddingAtStart, cls, intMember, POD', PODLayout]; decide
/-- Later members with lower addresses violate [class.mem.general]/24 for any class. -/
example : ¬ (memberOrderConstraint POD' { PODLayout with memberOffsets := [4, 0] }) := by
  simp only [memberOrderConstraint, orderedMemberOffsets, cls, intMember, POD']; decide
/-- Members of zero size (`[[no_unique_address]]`) are not subject to the order rule. -/
example :
    orderedMemberOffsets { POD' with members := POD'.members ++ [{ name := some "e", ty := .scalar (.mk {} (.fundamental .char)), zeroSize := true }] }
      [0, 4, 0] = [0, 4] := by decide
example : standardLayoutAddressConstraint C' CLayout := by
  simp only [standardLayoutAddressConstraint, sameAddressAsFirstMember, paddingAtStart, cls, C', CLayout]; decide

example : memberOrderConstraint C' CLayout := by
  simp only [memberOrderConstraint, orderedMemberOffsets, cls, C', CLayout]; decide

/-- `POD` has no padding at offset 0 and no base class subobjects. -/
example : paddingAtStart PODLayout.memberOffsets = false := by decide
example : PODLayout.baseOffsets.all (· == 0) = true := by decide
/-- Pointers to the two members of a `POD` object compare in declaration order. -/
example : subobjectAddress PODLayout 100 (.member (intMember "i") 0) <
    subobjectAddress PODLayout 100 (.member (intMember "j") 1) := by decide

/-! ## [class.prop]/7 – aggregates of class type

"Aggregates of class type are described in [dcl.init.aggr]." The defining
conditions of [dcl.init.aggr]/1 and the elements of [dcl.init.aggr]/2, as
they apply to classes, are restated over the class model. -/

/-- [dcl.init.aggr]/1: whether `X` has an inherited constructor (one
introduced by a using-declaration naming a base class constructor). -/
def ClassShape.hasInheritedCtor (X : ClassShape) : Bool :=
  X.smfs.any (fun f => f.inheritedViaUsing && (f.kind == .defaultCtor || isCtorKind f.kind))

/-- [dcl.init.aggr]/1: an *aggregate* of class type is a class with no
user-declared or inherited constructors, no private or protected direct
non-static data members, no private or protected direct base classes, and no
virtual functions or virtual base classes. -/
def isClassTypeAggregate (X : ClassShape) : Bool :=
  !X.userDeclaredCtor && !X.hasInheritedCtor && !X.hasUserDeclaredAny [.copyCtor, .moveCtor]
    && X.members.all (fun m => m.access == .publicAccess)
    && X.bases.all (fun b => b.access == .publicAccess)
    && !X.hasVirtualFunctions && !X.hasVirtualBases

/-- The `isAggregate` field of a class shape is consistent with the
definition of [dcl.init.aggr]/1. -/
def aggregateFieldAgrees (X : ClassShape) : Prop := X.isAggregate = isClassTypeAggregate X

/-- An element of an aggregate of class type ([dcl.init.aggr]/2). -/
inductive AggregateElement where
  /-- A direct base class. -/
  | base (b : EntityId)
  /-- A direct non-static data member that is not a member of an anonymous union. -/
  | member (m : DataMember)
  deriving DecidableEq, Repr, Inhabited

/-- [dcl.init.aggr]/2: the elements of an aggregate of class type are the
direct base classes in declaration order, followed by the direct non-static
data members that are not members of an anonymous union (modelled as the
non-variant members), in declaration order. -/
def aggregateElements (X : ClassShape) : List AggregateElement :=
  X.bases.map (fun b => .base b.id) ++ (X.members.filter (fun m => !m.variant)).map AggregateElement.member

/-- The number of elements is the number of direct base classes plus the
number of non-variant members. -/
theorem aggregateElements_length (X : ClassShape) :
    (aggregateElements X).length = X.bases.length + (X.members.filter (fun m => !m.variant)).length := by
  simp [aggregateElements]

/-- A direct non-static data member is an element iff it is not a member of an
anonymous union. -/
theorem mem_aggregateElements_member (X : ClassShape) {m : DataMember} (hm : m ∈ X.members) :
    (AggregateElement.member m ∈ aggregateElements X) ↔ m.variant = false := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp h
      cases hb
    · obtain ⟨m', hmem, hb⟩ := List.mem_map.mp h
      cases hb
      obtain ⟨_, hv⟩ := List.mem_filter.mp hmem
      simpa using hv
  · intro hv
    refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp [hv]⟩, rfl⟩))

/-- [dcl.init.aggr]/3: the associated element of a member `M` of an aggregate
`T` is `M` itself if `M` is an element of `T`, and otherwise the element of
`T` that contains `M` (given as a parameter: the anonymous union that has
`M` as a variant member). -/
def associatedElement (X : ClassShape) (containing : DataMember → Option AggregateElement)
    (m : DataMember) : Option AggregateElement :=
  if (aggregateElements X).contains (.member m) then some (.member m) else containing m

/-- A member that is an element is its own associated element. -/
theorem associatedElement_of_element (X : ClassShape) (containing : DataMember → Option AggregateElement)
    {m : DataMember} (hm : m ∈ X.members) (hv : m.variant = false) :
    associatedElement X containing m = some (.member m) := by
  unfold associatedElement
  split
  · rfl
  · next hc => exact absurd ((List.contains_iff_mem).mpr ((mem_aggregateElements_member X hm).mpr hv)) hc

/-- [class.prop]/8 + [dcl.init.aggr]/1: an aggregate of class type whose
destructor is not user-provided is an implicit-lifetime class, provided the
`isAggregate` field agrees with [dcl.init.aggr]. -/
theorem classAggregate_implicitLifetime (atoms : List Nat) (X : ClassShape)
    (hagg : aggregateFieldAgrees X) (h : isClassTypeAggregate X = true) (hd : X.dtorUserProvided = false) :
    implicitLifetime atoms X = true := by
  simp only [implicitLifetime, hd, Bool.not_false, Bool.and_true]
  rw [hagg.trans h]
  rfl

/-- Every data member of an aggregate of class type has public access. -/
theorem classAggregate_membersPublic (X : ClassShape) (h : isClassTypeAggregate X = true) :
    ∀ m ∈ X.members, m.access = .publicAccess := by
  have h₁ := (Eq.mp (Bool.and_eq_true _ _) h).1
  have h₂ := (Eq.mp (Bool.and_eq_true _ _) h₁).1
  have h₃ := (Eq.mp (Bool.and_eq_true _ _) h₂).1
  have hall := (Eq.mp (Bool.and_eq_true _ _) h₃).2
  intro m hm
  exact beq_iff_eq.mp ((List.all_eq_true).mp hall m hm)

/-- [class.prop]/7, [dcl.init.aggr]/1: the examples of [class.prop]/6 as
aggregates. `POD` and `SL` (user-provided destructor but no user-declared
constructor) are aggregates; `T` (private member) and `N` (virtual function)
are not. -/
private def SLShape : ClassShape :=
  { POD' with dtorUserProvided := true, smfs := [{ kind := .dtor, userProvided := true }] }
private def TShape : ClassShape :=
  { POD' with members := [intMember "i", { (intMember "j") with access := .privateAccess }] }
private def NShape : ClassShape := { POD' with hasVirtualFunctions := true }

example : isClassTypeAggregate POD' = true := by decide
example : aggregateFieldAgrees POD' := by unfold aggregateFieldAgrees; decide
example : isClassTypeAggregate SLShape = true := by decide
example : isClassTypeAggregate TShape = false := by decide
example : isClassTypeAggregate NShape = false := by decide
example : isClassTypeAggregate { POD' with userDeclaredCtor := true } = false := by decide
example : isClassTypeAggregate { POD' with bases := [base 1 (computedFacts B')] } = true := by decide
example : aggregateFieldAgrees { POD' with bases := [base 1 (computedFacts B')] } := by
  unfold aggregateFieldAgrees; decide
/-- A private base class excludes a class from being an aggregate. -/
example : isClassTypeAggregate { POD' with bases := [{ (base 1 (computedFacts B')) with access := .protectedAccess }] }
    = false := by decide
/-- `POD` is an implicit-lifetime class via the aggregate clause of [class.prop]/8. -/
example : implicitLifetime [] POD' = true := by decide
example : implicitLifetime [] SLShape = false := by decide

/-- The elements of a class with one public base and no members. -/
example : aggregateElements { POD' with bases := [base 1 (computedFacts B')], members := [] } =
    [AggregateElement.base (EntityId.mk 1)] := by decide
/-- `POD` has its two members as elements. -/
example : aggregateElements POD' =
    [AggregateElement.member (intMember "i"), AggregateElement.member (intMember "j")] := by decide
/-- A variant member (a member of an anonymous union) is not an element. -/
example : aggregateElements { POD' with members := POD'.members ++ [{ name := none, ty := .reference false, variant := true }] }
    = aggregateElements POD' := by decide
/-- The associated element of an element member is the member itself. -/
example : associatedElement POD' (fun _ => none) (intMember "i") =
    some (AggregateElement.member (intMember "i")) := by decide

/-! ## [class.mem.general]/21 – restrictions on the use of non-static members

"See [expr.prim.id] for restrictions on the use of non-static data members and
non-static member functions." The restriction is [expr.prim.id.general]/7: an
id-expression that designates a non-static data member or implicit object
member function can only be used as part of a class member access whose object
expression refers to the member's class or a class derived from it, to form a
pointer to member, or (for data members only) in an unevaluated operand.
-/

/-- How an id-expression designating a non-static member is used
([expr.prim.id.general]/7). -/
inductive MemberIdUse where
  /-- As part of a class member access whose object expression has class
  type `C` (after the implicit `this->` transformation of a use in the body
  of a non-static member function of `C`). -/
  | memberAccess (objectClass : EntityId)
  /-- To form a pointer to member ([expr.unary.op]). -/
  | pointerToMember
  /-- Inside an unevaluated operand ([expr.context]). -/
  | unevaluatedOperand
  /-- In any other context. -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- Whether `C` is `B` or derived from `B`. -/
def sameOrDerived (derivedFrom : EntityId → EntityId → Bool) (C B : EntityId) : Bool :=
  C == B || derivedFrom C B

/-- [expr.prim.id.general]/7: whether the use of a non-static member of class
`memberClass` is permitted. -/
def MemberIdUse.permitted (derivedFrom : EntityId → EntityId → Bool) (memberClass : EntityId)
    (isDataMember : Bool) : MemberIdUse → Bool
  | .memberAccess C => sameOrDerived derivedFrom C memberClass
  | .pointerToMember => true
  | .unevaluatedOperand => isDataMember
  | .other => false

/-- The rule of [expr.prim.id.general]/7 for an entity used in a given way:
only non-static members are restricted; a violation makes the program
ill-formed. -/
def memberIdUseRule (derivedFrom : EntityId → EntityId → Bool) (e : Entity) (memberClass : EntityId)
    (u : MemberIdUse) : Conformance :=
  if !isNonStaticMember e then .wellFormed
  else if u.permitted derivedFrom memberClass (isDataMember e) then .wellFormed else .illFormed

/-- [class.mem.general]/21: the restriction concerns non-static members only;
static members and non-members are unrestricted. -/
theorem memberIdUseRule_static (derivedFrom : EntityId → EntityId → Bool) (e : Entity)
    (memberClass : EntityId) (h : isStaticMember e = true) (u : MemberIdUse) :
    memberIdUseRule derivedFrom e memberClass u = .wellFormed := by
  have hs : e.isStatic = true :=
    ((by simpa [isStaticMember] using h : e.isStatic = true ∧ _)).1
  have hn : isNonStaticMember e = false := by simp only [isNonStaticMember, hs, Bool.not_true, Bool.false_and]
  simp only [memberIdUseRule, hn, Bool.not_false, ite_true]

/-- A non-static member used in a member access of an object of its own class is permitted. -/
theorem permitted_memberAccess_sameClass (derivedFrom : EntityId → EntityId → Bool) (C : EntityId)
    (isDataMember : Bool) : (MemberIdUse.memberAccess C).permitted derivedFrom C isDataMember = true := by
  simp [MemberIdUse.permitted, sameOrDerived]

/-- A non-static member function named in an unevaluated operand is not permitted. -/
theorem not_permitted_unevaluated_function (derivedFrom : EntityId → EntityId → Bool) (C : EntityId) :
    (MemberIdUse.unevaluatedOperand).permitted derivedFrom C false = false := rfl

/-- `struct tnode { char tword[20]; int count; tnode *left, *right; };` of
[class.mem.general]/23, and the members referred to in its example. -/
private def tnode : EntityId := EntityId.mk 20
private def count' : Entity := { name := some "count", kind := .dataMember, isStatic := false }
private def noDerivation : EntityId → EntityId → Bool := fun _ _ => false

/-- `count` in the body of a member function of `tnode` is a member access
with object expression `*this`, which is of class `tnode`: OK. -/
example : memberIdUseRule noDerivation count' tnode (MemberIdUse.memberAccess tnode) = Conformance.wellFormed := by
  decide
/-- `sp->count` with `sp` a `tnode*`: OK. -/
example : memberIdUseRule noDerivation count' tnode (MemberIdUse.memberAccess tnode) = Conformance.wellFormed := by
  decide
/-- `count` used unqualified in a non-member function: ill-formed. -/
example : memberIdUseRule noDerivation count' tnode MemberIdUse.other = Conformance.illFormed := by decide
/-- `sizeof(S::m)` ([expr.prim.id.general]/7 example): a data member in an
unevaluated operand is OK. -/
example : memberIdUseRule noDerivation count' tnode MemberIdUse.unevaluatedOperand = Conformance.wellFormed := by
  decide
/-- A non-static member function in an unevaluated operand is not permitted. -/
example : memberIdUseRule noDerivation { count' with kind := .memberFunction } tnode MemberIdUse.unevaluatedOperand
    = Conformance.illFormed := by decide
/-- `&tnode::count` forms a pointer to member: OK. -/
example : memberIdUseRule noDerivation count' tnode MemberIdUse.pointerToMember = Conformance.wellFormed := by
  decide
/-- A member access through an object of an unrelated class is ill-formed;
through an object of a class derived from the member's class it is OK. -/
example : (MemberIdUse.memberAccess (EntityId.mk 21)).permitted noDerivation tnode true = false := by decide
example : (MemberIdUse.memberAccess (EntityId.mk 21)).permitted (fun C B => C == EntityId.mk 21 && B == tnode) tnode true
    = true := by decide

/-! ## [class.mem.general]/22 – member types are ordinary types

"The type of a non-static member function is an ordinary function type, and
the type of a non-static data member is an ordinary object type. There are no
special member function types or data member types."
-/

/-- The declared signature of a non-static member function: the components of
its function type ([dcl.fct]). -/
structure MemberFunctionSignature where
  ret : QualType
  params : List QualType
  variadic : Bool := false
  /-- Trailing cv-qualifier-seq. -/
  cv : CV := {}
  /-- Ref-qualifier. -/
  ref : RefQualifier := none
  noexcept : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The type of a non-member function with signature `s`: an ordinary
function type. -/
def MemberFunctionSignature.ordinaryType (s : MemberFunctionSignature) : CppType :=
  .function s.ret s.params s.variadic s.cv s.ref s.noexcept

/-- [class.mem.general]/22 note: the type of a non-static member function of
class `X` with signature `s` is the ordinary function type; nothing in it
records the class. -/
def memberFunctionType (_X : EntityId) (s : MemberFunctionSignature) : CppType :=
  s.ordinaryType

/-- There is no special member function type: member functions of different
classes with the same signature have the same type, which is also the type of
a non-member function with that signature. -/
theorem memberFunctionType_independent_of_class (X Y : EntityId) (s : MemberFunctionSignature) :
    memberFunctionType X s = memberFunctionType Y s := rfl

@[simp] theorem memberFunctionType_eq_ordinary (X : EntityId) (s : MemberFunctionSignature) :
    memberFunctionType X s = s.ordinaryType := rfl

/-- Two member functions have the same type iff they have the same signature. -/
theorem memberFunctionType_inj (X : EntityId) (s₁ s₂ : MemberFunctionSignature)
    (h : memberFunctionType X s₁ = memberFunctionType X s₂) : s₁ = s₂ := by
  cases s₁; cases s₂
  simp only [memberFunctionType, MemberFunctionSignature.ordinaryType] at h
  injection h with h₁ h₂ h₃ h₄ h₅ h₆
  simp only [MemberFunctionSignature.mk.injEq]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- [over.match.funcs]: for overload resolution a non-static member function of
class `X` is regarded as having an implicit object parameter of type
"lvalue reference to cv X" (no ref-qualifier or `&`) or "rvalue reference to
cv X" (`&&`). -/
def implicitObjectParameterType (X : EntityId) (cv : CV) (ref : RefQualifier) : QualType :=
  match ref with
  | some .rvalue => .mk {} (.reference .rvalue (.mk cv (.class_ X)))
  | _ => .mk {} (.reference .lvalue (.mk cv (.class_ X)))

/-- The function type augmented by the implicit object parameter, as used for
overload resolution only. -/
def functionTypeWithImplicitObjectParameter (X : EntityId) (s : MemberFunctionSignature) : CppType :=
  .function s.ret (implicitObjectParameterType X s.cv s.ref :: s.params) s.variadic s.cv s.ref s.noexcept

/-- The implicit object parameter is not part of the type of a member
function: the type with the parameter added is a different type. -/
theorem memberFunctionType_ne_withImplicitObjectParameter (X : EntityId) (s : MemberFunctionSignature) :
    memberFunctionType X s ≠ functionTypeWithImplicitObjectParameter X s := by
  simp only [memberFunctionType, MemberFunctionSignature.ordinaryType,
    functionTypeWithImplicitObjectParameter]
  intro h
  injection h with _ h
  exact List.cons_ne_self _ _ h.symm

/-- The type of `&X::f` where `f` is a non-static member function of `X` with
signature `s` ([expr.unary.op], [dcl.mptr]): a pointer to member function, not
a member function type. -/
def pointerToMemberFunctionType (X : EntityId) (s : MemberFunctionSignature) : CppType :=
  .memberPointer X (.mk {} s.ordinaryType)

/-- The type of `&X::m` where `m` is a non-static data member of `X` of type
`T` ([dcl.mptr]). -/
def pointerToDataMemberType (X : EntityId) (T : QualType) : CppType :=
  .memberPointer X T

/-- A pointer to member function is a pointer type, not a function type and
not a data member type: the only "member" flavour of a type is the
pointer-to-member form. -/
theorem pointerToMemberFunctionType_isNotFunctionType (X : EntityId) (s : MemberFunctionSignature) :
    (pointerToMemberFunctionType X s).isFunction = false := rfl

theorem pointerToMemberFunctionType_isNotObjectType (X : EntityId) (s : MemberFunctionSignature) :
    (pointerToMemberFunctionType X s).isMemberPointer = true := rfl

/-- A type that can be the type of a non-static data member: an object type or
a reference type (not a function type, not `void`). -/
def isDataMemberType (t : CppType) : Bool := !t.isFunction && !t.isVoid

/-- A type that can be the type of a non-static member function: a function type. -/
def isMemberFunctionType (t : CppType) : Bool := t.isFunction

/-- No type is both a data member type and a member function type. -/
theorem isDataMemberType_not_isMemberFunctionType (t : CppType) (h : isDataMemberType t = true) :
    isMemberFunctionType t = false := by
  simp only [isDataMemberType, Bool.and_eq_true] at h
  simp only [isMemberFunctionType]
  simpa using h.1

/-- The object type of a non-static data member, as an ordinary `QualType`:
its declared type if that is an object type (scalar or class type); `none` for
reference members, whose type is a reference type, not an object type. -/
def DataMember.objectType (m : DataMember) : Option QualType :=
  match m.ty with
  | .scalar q => if q.ty.isObjectType then some q else none
  | .classType id _ _ => some (.mk {} (.class_ id))
  | .reference _ => none

/-- A member has an object type iff it is not of reference type and its
declared type is an object type (which holds for every class-type member). -/
theorem DataMember.objectType_isSome (m : DataMember) :
    m.objectType.isSome = true ↔ m.isReference = false ∧
      (match m.ty with | .scalar q => q.ty.isObjectType | _ => true) = true := by
  rcases m with ⟨_, ty, _, _, _, _, _, _, _, _⟩
  cases ty with
  | scalar q =>
    simp only [DataMember.objectType, DataMember.isReference]
    cases hb : q.ty.isObjectType <;> simp [*]
  | classType id arr f => simp [DataMember.objectType, DataMember.isReference]
  | reference r => simp [DataMember.objectType, DataMember.isReference]

/-- The object type of a data member is an ordinary object type. -/
theorem DataMember.objectType_isObjectType (m : DataMember) (q : QualType) (h : m.objectType = some q) :
    q.ty.isObjectType = true := by
  rcases m with ⟨_, ty, _, _, _, _, _, _, _, _⟩
  cases ty with
  | scalar t =>
    simp only [DataMember.objectType] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      assumption
    · cases h
  | classType id arr f =>
    simp only [DataMember.objectType, Option.some.injEq] at h
    subst h
    rfl
  | reference r => simp only [DataMember.objectType] at h; cases h

/-- A member whose declared type is a scalar object type has that type as its
object type. -/
theorem DataMember.objectType_of_scalar (m : DataMember) (q : QualType)
    (h : m.ty = .scalar q) (ho : q.ty.isObjectType = true) : m.objectType = some q := by
  simp only [DataMember.objectType, h, ho, ite_true]

/-- The type of a data member depends only on its declared type: renaming the
member or changing its access leaves its type unchanged. -/
theorem DataMember.objectType_independent (m : DataMember) (name : Option String) (access : Access) :
    { m with name := name, access := access }.objectType = m.objectType := rfl

/-- `int X::*` for a data member `int X::i` and `void (X::*)()` for a member
function `void X::f()`. -/
example : (pointerToDataMemberType (EntityId.mk 1) (.mk {} (.fundamental .int))).isMemberPointer = true := by
  decide
example : memberFunctionType (EntityId.mk 1) { ret := .mk {} (.fundamental .void), params := [] } =
    .function (.mk {} (.fundamental .void)) [] false {} none false := by decide
example : memberFunctionType (EntityId.mk 1) { ret := .mk {} (.fundamental .void), params := [] } =
    memberFunctionType (EntityId.mk 2) { ret := .mk {} (.fundamental .void), params := [] } := by decide
example : (implicitObjectParameterType (EntityId.mk 1) CV.c none).ty =
    .reference .lvalue (.mk CV.c (.class_ (EntityId.mk 1))) := by decide
example : (implicitObjectParameterType (EntityId.mk 1) {} (some .rvalue)).ty =
    .reference .rvalue (.mk {} (.class_ (EntityId.mk 1))) := by decide
example : isDataMemberType (.memberPointer (EntityId.mk 1) (.mk {} (.fundamental .int))) = true := by
  decide
example : isDataMemberType (.function (.mk {} (.fundamental .void)) [] false {} none false) = false := by
  decide

/-- The object type of `int i;` is `int`, which is an object type. -/
example : (intMember "i").objectType = some (.mk {} (.fundamental .int)) := by decide
example : (intMember "i").objectType.isSome = true := by decide
/-- A reference member has no object type. -/
example : { (intMember "r") with ty := .reference false }.objectType = none := by decide
example : { (intMember "r") with ty := .reference false }.isReference = true := by decide

end CppStd.Classes.Part01
