import CppStd.Classes.Part03.AccessModel

/-!
# [class.access] Member access control: general rules, access specifiers,
accessibility of base classes and their members, multiple access, nested classes

The executable model of classes, members, friends and contexts, and the
definitions of *accessible base class* ([class.access.base]/4) and
*accessible member* ([class.access.base]/5) live in `CppStd.Classes.Part03.AccessModel`;
this file states the remaining paragraphs of [class.access.general],
[class.access.spec], [class.access.base], [class.paths] and [class.access.nest].
-/

namespace CppStd.Classes.Part03

open Access
open Program

/-! ## [class.access.general] General -/

/-- [class.access.general]/1: the three kinds of member access, as a property
of a declaration `R` naming member `m` of class `C`. `private`: nameable only
by members and friends of `C`; `protected`: also by classes derived from `C`
and their friends; `public`: nameable without restriction. -/
def NamingPermission (P : Program) (C : EntityId) (m : String) : Access → Prop
  | priv => ∀ R : Context, accessible P R (.inClass C) m = true →
      R.occursInDirectMemberOf C = true ∨ P.occursInFriendOf R C = true
  | prot => ∀ R : Context, accessible P R (.inClass C) m = true →
      R.occursInDirectMemberOf C = true ∨ P.occursInFriendOf R C = true ∨
      ∃ D, P.isDerivedFrom D C = true ∧ (R.occursInDirectMemberOf D = true ∨ P.occursInFriendOf R D = true)
  | pub => ∀ R : Context, accessible P R (.inClass C) m = true

/-- [class.access.general]/1 (note): a constructor or destructor can be named
by an expression even though it has no name; access to it is still checked
against the class in which it is declared. -/
def ConstructorNaming (P : Program) (R : Context) (C : EntityId) : Conformance :=
  if P.memberAccessible R C "ctor" ∨ P.memberAccessible R C "dtor" then .wellFormed else .illFormed

/-- [class.access.general]/3: the default access. Members of a `class` are
private by default; members of a `struct` or `union` are public by default. -/
def defaultAccess (k : ClassKey) : Access :=
  match k with
  | .classKey => priv
  | .structKey | .unionKey => pub

@[simp] theorem defaultAccess_class : defaultAccess .classKey = priv := rfl
@[simp] theorem defaultAccess_struct : defaultAccess .structKey = pub := rfl
@[simp] theorem defaultAccess_union : defaultAccess .unionKey = pub := rfl

/-- [class.access.general]/4: access control is applied uniformly to
declarations and expressions; for an overload set it is applied only to the
function selected by overload resolution. The check of a *selected* declaration
is the only one performed. -/
def AccessCheck (P : Program) (R : Context) (d : MemberDesignation) (m : String) : Conformance :=
  if accessible P R d m then .wellFormed else .illFormed

@[simp] theorem accessCheck_accessible {P : Program} {R : Context} {d : MemberDesignation} {m : String}
    (h : accessible P R d m = true) : AccessCheck P R d m = .wellFormed := by
  simp only [AccessCheck, h]; rfl

@[simp] theorem accessCheck_inaccessible {P : Program} {R : Context} {d : MemberDesignation} {m : String}
    (h : accessible P R d m = false) : AccessCheck P R d m = .illFormed := by
  simp only [AccessCheck, h]; rfl

/-- [class.access.general]/5: if the interpretation established for a construct
makes use of inaccessible members or base classes, the construct is ill-formed. -/
theorem illFormed_of_inaccessible_member {P : Program} {R : Context} {N : EntityId} {m : String}
    (h : accessible P R (.inClass N) m = false) : AccessCheck P R (.inClass N) m = .illFormed :=
  accessCheck_inaccessible h

theorem inaccessible_base_not_accessible {P : Program} {R : Context} {N B : EntityId}
    (h : P.baseAccessible R N B = false) :
    ∀ k, k + 1 ≤ 4 * P.size * P.size + 4 → ¬ BaseAccessible P k R N B := by
  intro k hk hd
  have := baseAccessible_complete_fuel P R N B k hd hk
  rw [this] at h; exact Bool.noConfusion h

/-- [class.access.general]/4 (note): access control applied to a type alias
considers only the accessibility of the alias declaration itself; the
accessibility of the underlying entity is not considered. The check of an
alias member is a check of the alias declaration alone. -/
def accessCheckOfAlias (P : Program) (R : Context) (A : EntityId) (alias : String) : Conformance :=
  AccessCheck P R (.inClass A) alias

/-- [class.access.general]/6: all access checks affect the ability to name a
member from the declaration of a particular entity, including the parts of
the declaration preceding the name of the entity and the definitions of
members appearing outside the class. A *context* of a use is the member or
friend of a class in which the use occurs, independently of the position of
the use within that declaration. -/
def Context.ofDeclaration (cls : EntityId) : Context := .member cls

/-- [class.access.general]/7: access checking of a use in the declaration of a
member may need to be deferred until it is determined that the use is in the
declaration of a member of the class (the example's `A::I` as return type of
`A::f`). The deferral changes *when* the context is known, not the check. -/
def DeferredCheck (P : Program) (declCls : Option EntityId) (m : String) : Conformance :=
  match declCls with
  | some C => AccessCheck P (.member C) (.inClass C) m
  | none => .illFormed

/-- [class.access.general]/8: access for a default argument is checked at the
point of declaration, not at points of use. -/
def CheckedAtDeclaration (check : Context → Conformance) (declPoint _usePoint : Context) : Conformance :=
  check declPoint

@[simp] theorem checkedAtDeclaration_ignores_use (check : Context → Conformance) (d u : Context) :
    CheckedAtDeclaration check d u = check d := rfl

/-- [class.access.general]/9: access for a default template-argument is checked
in the context in which it appears rather than at points of use. -/
def CheckedInContext (check : Context → Conformance) (ctx : Context) : Conformance := check ctx

/-! ## [class.access.spec] Access specifiers -/

/-- [class.access.spec]/1: an access-specifier specifies the access of the
member declarations following it until the end of the class or the next
access-specifier. -/
def accessInForce' (k : ClassKey) : List Access → Access
  | [] => defaultAccess k
  | specs => match specs.getLast? with
    | some a => a
    | none => defaultAccess k

@[simp] theorem accessInForce'_nil (k : ClassKey) : accessInForce' k [] = defaultAccess k := rfl

/-- Only the latest access-specifier matters. -/
theorem accessInForce'_snoc (k : ClassKey) (specs : List Access) (a : Access) :
    accessInForce' k (specs ++ [a]) = a := by
  simp [accessInForce']

/-- A member-specification ([class.mem]) with its access specifiers: for each
member declaration in order, the access specifiers seen before it. -/
structure MemberSpecification where
  members : List (List Access × String)
  deriving Repr, DecidableEq, Inhabited

/-- The access of the `i`-th member declaration. -/
def MemberSpecification.accessOf (k : ClassKey) (ms : MemberSpecification) (i : Nat) : Option Access :=
  ms.members[i]?.map (fun (specs, _) => accessInForce' k specs)

/-- [class.access.spec]/2: any number of access specifiers is allowed and no
particular order is required: whatever the sequence of specifiers before a
member declaration, that member gets an access (the one in force), so every
member-specification is admissible and assigns an access to every member. -/
def anyOrderAllowed (k : ClassKey) (ms : MemberSpecification) : Prop :=
  ∀ i, i < ms.members.length → ∃ a, ms.accessOf k i = some a

theorem anyOrderAllowed_any (k : ClassKey) (ms : MemberSpecification) : anyOrderAllowed k ms := by
  intro i hi
  simp only [MemberSpecification.accessOf, Option.map_eq_some_iff]
  exact ⟨_, _, List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, rfl⟩

/-- Only the last access-specifier before a member determines its access, so
the order of the earlier specifiers is irrelevant. -/
theorem anyOrderAllowed_last (k : ClassKey) (specs : List Access) (a : Access) (n : String) :
    (⟨[(specs ++ [a], n)]⟩ : MemberSpecification).accessOf k 0 = some a := by
  simp only [MemberSpecification.accessOf, List.getElem?_cons_zero, Option.map_some, accessInForce'_snoc]

/-- [class.access.spec]/3: when a member is redeclared within its class
definition, the access at the redeclaration shall be the same as at the
initial declaration. -/
def RedeclarationConsistent (k : ClassKey) (ms : MemberSpecification) : Prop :=
  ∀ (i j : Nat) (m : String) (specs_i specs_j : List Access),
    ms.members[i]? = some (specs_i, m) → ms.members[j]? = some (specs_j, m) →
    accessInForce' k specs_i = accessInForce' k specs_j

/-- Violating the redeclaration rule makes the program ill-formed. -/
theorem redeclaration_requirement (k : ClassKey) (ms : MemberSpecification) :
    ({ holds := RedeclarationConsistent k ms, onViolation := .illFormed } : Requirement).onViolation = .illFormed := rfl

/-- A redeclaration under a different access-specifier violates the rule. -/
theorem redeclaration_inconsistent_of_different (k : ClassKey) (specs : List Access) (a b : Access) (m : String)
    (hab : a ≠ b) :
    ¬ RedeclarationConsistent k ⟨[(specs ++ [a], m), (specs ++ [b], m)]⟩ := by
  intro h
  have := h 0 1 m (specs ++ [a]) (specs ++ [b]) (by simp) (by simp)
  rw [accessInForce'_snoc, accessInForce'_snoc] at this
  exact hab this

/-- [class.access.spec]/4 (note): the injected-class-name of a base class
found by lookup in a derived class has the access of the base class as a
member of the derived class, which may be less than the access of the base
class's name in its own scope. -/
def injectedClassNameAccess (baseAccess : Access) : Option Access := inheritedMemberAccess baseAccess pub

@[simp] theorem injectedClassNameAccess_public : injectedClassNameAccess pub = some pub := rfl
@[simp] theorem injectedClassNameAccess_protected : injectedClassNameAccess prot = some prot := rfl
@[simp] theorem injectedClassNameAccess_private : injectedClassNameAccess priv = some priv := rfl

/-- In the note's example, the injected-class-name `A` in `B` is private, so
`A* p;` in `C` is ill-formed while `::A* q;` is well-formed. -/
theorem note_example_injected (P : Program) (R : Context) (B : EntityId)
    (h : P.declaredMember? B "A" = some { name := "A", kind := .nestedClass, access := priv })
    (hNF : P.occursInMemberOrFriendOf R B = false) :
    AccessCheck P R (.inClass B) "A" = .illFormed := by
  refine accessCheck_inaccessible ?_
  show Program.memberAccessible P R B "A" = false
  rw [Program.memberAccessible]
  rw [show 4 * P.size * P.size + 4 = (4 * P.size * P.size + 3) + 1 from by omega]
  rw [Program.memberAccessibleF_succ_some _ _ _ _ _ _ h]
  unfold Program.memberStep
  rw [hNF]
  simp

/-! ## [class.access.base] Accessibility of base classes and base class members -/

/-- [class.access.base]/1: a base class declared `public` makes the public
members of the base public members of the derived class and the protected
members protected; declared `protected`, public and protected members become
protected; declared `private`, they become private. -/
def inheritedAccess (baseAccess m : Access) : Option Access := inheritedMemberAccess baseAccess m

@[simp] theorem inheritedAccess_public_public : inheritedAccess pub pub = some pub := rfl
@[simp] theorem inheritedAccess_public_protected : inheritedAccess pub prot = some prot := rfl
@[simp] theorem inheritedAccess_public_private : inheritedAccess pub priv = none := rfl
@[simp] theorem inheritedAccess_protected_public : inheritedAccess prot pub = some prot := rfl
@[simp] theorem inheritedAccess_protected_protected : inheritedAccess prot prot = some prot := rfl
@[simp] theorem inheritedAccess_protected_private : inheritedAccess prot priv = none := rfl
@[simp] theorem inheritedAccess_private_public : inheritedAccess priv pub = some priv := rfl
@[simp] theorem inheritedAccess_private_protected : inheritedAccess priv prot = some priv := rfl
@[simp] theorem inheritedAccess_private_private : inheritedAccess priv priv = none := rfl

/-- [class.access.base]/1 (footnote): private members of a base class remain
inaccessible even to derived classes. -/
theorem private_members_of_base_inaccessible (a b : Access) (h : inheritedAccess a priv = some b) : False := by
  cases a <;> simp at h

/-- [class.access.base]/2: in the absence of an access-specifier for a base
class, `public` is assumed when the class is defined with `struct` and
`private` when defined with `class`. -/
def defaultBaseAccess (k : ClassKey) : Access := defaultAccess k

theorem defaultBaseAccess_struct (k : ClassKey) (h : k = .structKey) : defaultBaseAccess k = pub := by
  subst h; rfl

theorem defaultBaseAccess_class (k : ClassKey) (h : k = .classKey) : defaultBaseAccess k = priv := by
  subst h; rfl

/-- [class.access.base]/4: a base class `B` of `N` is *accessible* at `R`. -/
abbrev AccessibleBase' (P : Program) (R : Context) (N B : EntityId) : Prop := AccessibleBase P R N B

/-- The executable check is sound for the inductive definition. -/
theorem baseAccessible_sound' (P : Program) (R : Context) (N B : EntityId) :
    P.baseAccessible R N B = true → AccessibleBase' P R N B :=
  baseAccessible_sound P R N B

/-- [class.access.base]/5: the designating class of an expression designating
member `m` is the innermost class of which `m` is directly a member if the
expression is a splice-expression, otherwise the class in whose scope name
lookup found `m`. -/
def designatingClass (P : Program) (d : MemberDesignation) (m : String) : Option EntityId :=
  match d with
  | MemberDesignation.splice => P.allClassIds.find? (fun C => (P.declaredMember? C m).isSome)
  | MemberDesignation.inClass N => some N

/-- For a splice-expression, the designating class declares `m`. -/
theorem designatingClass_splice_declares (P : Program) (m : String) (N : EntityId)
    (h : designatingClass P MemberDesignation.splice m = some N) :
    (P.declaredMember? N m).isSome = true := by
  simp only [designatingClass] at h
  exact List.find?_some (p := fun C => (P.declaredMember? C m).isSome) h

/-- [class.access.base]/5: a member `m` is accessible at `R` when designated in
class `N`. -/
abbrev AccessibleMember' (P : Program) (R : Context) (N : EntityId) (m : String) : Prop :=
  AccessibleMember P R N m

/-- The executable check is sound for the inductive definition. -/
theorem memberAccessible_sound' (P : Program) (R : Context) (N : EntityId) (m : String) :
    P.memberAccessible R N m = true → AccessibleMember' P R N m :=
  memberAccessible_sound P R N m

/-- A member designated by a splice-expression is accessible ([class.access.base]/5, first bullet). -/
theorem accessible_splice (P : Program) (R : Context) (m : String) :
    accessible P R MemberDesignation.splice m = true := rfl

/-- [class.access.base]/6: if a class member access operator is used to access
a non-static data member or non-static member function, the reference is
ill-formed if the left operand cannot be implicitly converted to a pointer to
the designating class of the right operand. Convertibility is owned by [conv.ptr]. -/
def MemberAccessWellFormed (converts : Bool) : Conformance :=
  if converts then .wellFormed else .illFormed

@[simp] theorem memberAccessWellFormed_conv : MemberAccessWellFormed true = .wellFormed := rfl
@[simp] theorem memberAccessWellFormed_noconv : MemberAccessWellFormed false = .illFormed := rfl

/-- The requirement of [class.access.base]/6 is in addition to the
requirement that the member be accessible as designated. -/
def memberAccessRequiresBoth (P : Program) (R : Context) (N : EntityId) (m : String) (converts : Bool) : Conformance :=
  match AccessCheck P R (.inClass N) m, MemberAccessWellFormed converts with
  | .wellFormed, .wellFormed => .wellFormed
  | _, _ => .illFormed

@[simp] theorem memberAccessRequiresBoth_both (P : Program) (R : Context) (N : EntityId) (m : String)
    (h1 : accessible P R (.inClass N) m = true) : memberAccessRequiresBoth P R N m true = .wellFormed := by
  simp [memberAccessRequiresBoth, h1]

@[simp] theorem memberAccessRequiresBoth_noconv (P : Program) (R : Context) (N : EntityId) (m : String) :
    memberAccessRequiresBoth P R N m false = .illFormed := by
  simp [memberAccessRequiresBoth]

/-! ## [class.paths] Multiple access -/

/-- The join of optional accesses along a list of base paths is at least any
single element's access. -/
theorem foldl_maxOption_ge (l : List (Option Access)) : ∀ (acc : Option Access) (a : Access),
    acc = some a → ∃ b, l.foldl Access.maxOption acc = some b ∧ a.rank ≤ b.rank := by
  induction l with
  | nil => intro acc a h; exact ⟨a, by simp [h], Nat.le_refl _⟩
  | cons x l ih =>
    intro acc a h
    show ∃ b, (x :: l).foldl Access.maxOption acc = some b ∧ a.rank ≤ b.rank
    rw [List.foldl_cons]
    cases x with
    | none => rw [Access.maxOption_none_right]; exact ih acc a h
    | some c =>
      rw [h]
      obtain ⟨b, hb, hle⟩ := ih _ (Access.max a c) rfl
      refine ⟨b, hb, Nat.le_trans ?_ hle⟩
      cases a <;> cases c <;> simp [Access.max, Access.rank] <;> omega

/-- The join along a list is at least the access of any member of the list. -/
theorem foldl_maxOption_ge_mem (l : List (Option Access)) : ∀ (acc : Option Access) (x : Option Access),
    x ∈ l → ∀ a, x = some a → ∃ b, l.foldl Access.maxOption acc = some b ∧ a.rank ≤ b.rank := by
  induction l with
  | nil => exact fun acc x hmem => absurd hmem (by simp)
  | cons y l ih =>
    intro acc x hmem a hx
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hx]
      obtain ⟨a', ha', hle⟩ : ∃ a', Access.maxOption acc (some a) = some a' ∧ a.rank ≤ a'.rank := by
        cases acc with
        | none => exact ⟨a, rfl, Nat.le_refl _⟩
        | some c => exact ⟨Access.max c a, rfl, by cases c <;> cases a <;> simp [Access.max, Access.rank] <;> omega⟩
      obtain ⟨b, hb, hle'⟩ := foldl_maxOption_ge l _ a' ha'
      exact ⟨b, hb, Nat.le_trans hle hle'⟩
    · obtain ⟨b, hb, hle⟩ := ih _ x hmem a hx
      exact ⟨b, hb, hle⟩

/-- [class.paths]/1: if a declaration can be reached by several paths through a
multiple inheritance graph, the access is that of the path that gives most
access: the access of `n` as a member of `N` is at least its access along any
direct-base path on which it is a member. -/
theorem accessAsMemberOf_most_access (P : Program) (N : EntityId) (n : String) (s : BaseSpec)
    (hmem : s ∈ P.directBases N) (hdecl : P.declaredMember? N n = none) (a : Access)
    (hpath : accessAsMemberOfF P.size P s.base n >>= inheritedMemberAccess s.access = some a) :
    ∃ b, P.accessAsMemberOf N n = some b ∧ a.rank ≤ b.rank := by
  simp only [accessAsMemberOf, accessAsMemberOfF, hdecl]
  rw [← List.foldl_map]
  refine foldl_maxOption_ge_mem _ none _ ?_ a hpath
  exact List.mem_map_of_mem hmem

/-! ## [class.access.nest] Nested classes -/

/-- [class.access.nest]/1: a nested class is a member and as such has the same
access rights as any other member; the members of an enclosing class have no
special access to members of a nested class. A use inside a nested class `I`
of `E` is a use in a member of `E` (the `Context.member E` case), and a use in
`E` of a private member of `I` is inaccessible unless `E` is a friend of `I`. -/
theorem enclosing_class_no_special_access (P : Program) (E I : EntityId) (m : String) (k : MemberKind)
    (hne : E ≠ I)
    (hpriv : P.declaredMember? I m = some { name := m, kind := k, access := priv })
    (hnotFriend : P.isFriendClassOf E I = false) :
    P.memberAccessible (.member E) I m = false := by
  rw [Program.memberAccessible]
  rw [show 4 * P.size * P.size + 4 = (4 * P.size * P.size + 3) + 1 from by omega]
  rw [Program.memberAccessibleF_succ_some _ _ _ _ _ _ hpriv]
  have hocc : P.occursInMemberOrFriendOf (.member E) I = false := by
    simp [Program.occursInMemberOrFriendOf, Context.occursInDirectMemberOf, Program.occursInFriendOf,
      hne, hnotFriend]
  unfold Program.memberStep
  rw [show (priv == pub) = false from rfl, show (priv == priv) = true from rfl,
    show (priv == prot) = false from rfl, hocc]
  simp

end CppStd.Classes.Part03
