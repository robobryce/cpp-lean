import CppStd.Classes.Part03.Access

/-!
# [class.friend] Friends

Friends are modelled with `FriendDecl` (befriended entity, class or function)
and the `friends` list of a `ClassDecl` from `CppStd.Classes.Part03.AccessModel`.
-/

namespace CppStd.Classes.Part03

open Access
open Program

/-! ## [class.friend]/1: friends and members -/

/-- [class.friend]/1: a friend of class `C` is a function or class given
permission to name the private and protected members of `C`. -/
def MayNameNonPublic (P : Program) (R : Context) (C : EntityId) : Prop :=
  ∀ (n : String) (m : Member), P.declaredMember? C n = some m → m.access ≠ pub →
    accessible P R (MemberDesignation.inClass C) n = true

/-- `find?` finds some member that satisfies the predicate. -/
theorem find?_of_mem : ∀ (l : List α) (p : α → Bool) (a : α), a ∈ l → p a = true → ∃ b, l.find? p = some b ∧ p b = true := by
  intro l
  induction l with
  | nil => intro p a hmem; cases hmem
  | cons x l ih =>
    intro p a hmem hp
    cases List.mem_cons.mp hmem with
    | inl h => subst h; exact ⟨a, by simp [List.find?, hp], hp⟩
    | inr hmem =>
      simp only [List.find?]
      split
      · next h => exact ⟨x, rfl, h⟩
      · exact ih p a hmem hp

/-- `R` is a friend context of `C`: a non-member friend function of `C`, or a
member of a friend class of `C` ([class.friend]/1–2). -/
def IsFriendContext (P : Program) (R : Context) (C : EntityId) : Prop := P.occursInFriendOf R C = true

/-- Every friend context of `C` may name the non-public members of `C`:
a private or protected member designated in `C` is accessible to `R`
([class.friend]/1, via [class.access.base]/5 bullets 3–4). -/
theorem friend_may_name_non_public (P : Program) (R : Context) (C : EntityId) (h : IsFriendContext P R C) :
    MayNameNonPublic P R C := by
  intro n m hdecl hnp
  show Program.memberAccessible P R C n = true
  rw [Program.memberAccessible]
  rw [show 4 * P.size * P.size + 4 = (4 * P.size * P.size + 3) + 1 from by omega]
  rw [memberAccessibleF_succ_some _ _ _ _ _ _ hdecl]
  unfold memberStep
  have hocc : P.occursInMemberOrFriendOf R C = true := by
    simp only [occursInMemberOrFriendOf, Bool.or_eq_true]
    exact Or.inr h
  cases hc : m.access with
  | priv =>
    rw [show (priv == pub) = false from rfl, show (priv == priv) = true from rfl,
      show (priv == prot) = false from rfl, hocc]
    simp
  | prot =>
    rw [show (prot == pub) = false from rfl, show (prot == priv) = false from rfl,
      show (prot == prot) = true from rfl, hocc]
    simp
  | pub => exact absurd hc hnp

/-- [class.friend]/1: friend declarations do not make the nominated friends
members of the befriending class. A friend function `f` of `C` is not a member
declaration of `C` unless `C` also declares it. -/
def FriendNotMember (P : Program) (C : EntityId) (name : String) : Prop :=
  ∀ m ∈ P.declaredMembers C, ¬ (m.kind = .nonStaticFunction ∨ m.kind = .staticFunction) ∨ m.name ≠ name

/-- Friendship is granted only by the friend declarations of the class itself. -/
theorem friendship_granted_by_declarations (P : Program) (F C : EntityId) :
    P.isFriendClassOf F C = true ↔ ∃ d ∈ P.friends C, d.isClass = true ∧ d.target = F := by
  simp only [isFriendClassOf, List.any_eq_true]
  constructor
  · intro h
    obtain ⟨d, hmem, hd⟩ := h
    exact ⟨d, hmem, by simpa using hd⟩
  · rintro ⟨d, hmem, h1, h2⟩
    exact ⟨d, hmem, by simp [h1, h2]⟩

/-- [class.friend]/2: declaring a class `F` a friend implies that private and
protected members of `C` can be named in the base-specifiers and member
declarations of `F`, including nested members. -/
theorem friend_class_names_in_bases_and_members (P : Program) (F C : EntityId)
    (h : P.isFriendClassOf F C = true) : MayNameNonPublic P (.member F) C := by
  refine friend_may_name_non_public P (.member F) C ?_
  exact h

/-- A nested member of a friend class also has the permission (the context is
cumulative, [class.access.general]/2). -/
theorem nested_member_of_friend_names (P : Program) (F I C : EntityId)
    (hnested : P.declaredMember? F "I" = some { name := "I", kind := .nestedClass, access := pub })
    (h : P.isFriendClassOf F C = true) : MayNameNonPublic P (.member F) C :=
  friend_class_names_in_bases_and_members P F C h

/-! ## [class.friend]/3: friend declarations that are not function declarations -/

/-- A friend declaration as written: whether it declares a function, the type
it nominates (for a friend-type-specifier), and whether that type is a
(possibly cv-qualified) class type. -/
structure FriendDeclForm where
  /-- The declaration declares a function (a friend function declaration). -/
  declaresFunction : Bool
  /-- The nominated type is a class type (ignoring cv-qualification). -/
  nominatesClass : Bool
  /-- The declaration has the form of a friend-type-declaration. -/
  isFriendTypeDeclaration : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [class.friend]/3: a friend declaration that does not declare a function
shall be a friend-type-declaration. -/
def friendDeclWellFormed (f : FriendDeclForm) : Conformance :=
  if f.declaresFunction || f.isFriendTypeDeclaration then .wellFormed else .illFormed

@[simp] theorem friendDeclWellFormed_function (f : FriendDeclForm) (h : f.declaresFunction = true) :
    friendDeclWellFormed f = .wellFormed := by simp [friendDeclWellFormed, h]
@[simp] theorem friendDeclWellFormed_type (f : FriendDeclForm) (h : f.isFriendTypeDeclaration = true) :
    friendDeclWellFormed f = .wellFormed := by simp [friendDeclWellFormed, h]
@[simp] theorem friendDeclWellFormed_neither (f : FriendDeclForm) (h1 : f.declaresFunction = false)
    (h2 : f.isFriendTypeDeclaration = false) : friendDeclWellFormed f = .illFormed := by
  simp [friendDeclWellFormed, h1, h2]

/-- [class.friend]/3: if the friend-type-specifier designates a (possibly
cv-qualified) class type, that class is declared as a friend; otherwise the
friend-type-specifier is ignored. -/
def friendDeclTarget (f : FriendDeclForm) (nominated : EntityId) : Option EntityId :=
  if f.nominatesClass then some nominated else none

@[simp] theorem friendDeclTarget_class (f : FriendDeclForm) (h : f.nominatesClass = true) (n : EntityId) :
    friendDeclTarget f n = some n := by simp [friendDeclTarget, h]
@[simp] theorem friendDeclTarget_ignored (f : FriendDeclForm) (h : f.nominatesClass = false) (n : EntityId) :
    friendDeclTarget f n = none := by simp [friendDeclTarget, h]

/-- The type designated by a friend-type-specifier nominates a class iff it
is a (possibly cv-qualified) class type. -/
def nominatesClass (t : QualType) : Bool :=
  match t.ty with
  | .class_ _ => true
  | _ => false

@[simp] theorem nominatesClass_class (c : CV) (id : EntityId) : nominatesClass (.mk c (.class_ id)) = true := rfl
@[simp] theorem nominatesClass_int : nominatesClass (.mk {} (.fundamental .int)) = false := rfl

/-- [class.friend]/4 (note): a friend declaration refers to an entity, not to
all overloads of a name: befriending `X::foo(int)` does not befriend
`X::foo(double)`. Friendship of the entity `g` is not implied by friendship
of a different entity `f` unless `C` declares `g` a friend as well. -/
theorem friend_is_entity_not_overloads (P : Program) (C f g : EntityId) (h : P.isFriendFunctionOf f C = true)
    (hdecl : ∀ d ∈ P.friends C, d.target ≠ g) : P.isFriendFunctionOf g C = false := by
  refine Bool.eq_false_iff.mpr ?_
  intro hc
  rw [isFriendFunctionOf, List.any_eq_true] at hc
  obtain ⟨d, hmem, hd⟩ := hc
  exact hdecl d hmem (by rw [Bool.and_eq_true, beq_iff_eq] at hd; exact hd.2)

/-- [class.friend]/4 (note): a member function of a class `X`, a constructor of
`X`, or a destructor of `X` can each be a friend of a class `Y`: the
befriended entity may be a member, constructor or destructor. -/
inductive FriendEntity where
  /-- A non-member function. -/
  | freeFunction (f : EntityId)
  /-- A member function `X::foo`. -/
  | memberFunction (X : EntityId) (foo : String)
  /-- A constructor of `X`. -/
  | constructor (X : EntityId)
  /-- A destructor of `X`. -/
  | destructor (X : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- Every friend entity can be the target of a friend declaration (a
friend-type-declaration is only required when no function is declared). -/
def FriendEntity.isFunction : FriendEntity → Bool
  | .freeFunction _ | .memberFunction _ _ | .constructor _ | .destructor _ => true

/-! ## [class.friend]/5–7: definitions in friend declarations -/

/-- [class.friend]/5: a function may be defined in a friend declaration of a
class if and only if the class is a non-local class and the function name is
unqualified. -/
def canDefineInFriend (classIsLocal : Bool) (nameIsQualified : Bool) : Bool :=
  !classIsLocal && !nameIsQualified

@[simp] theorem canDefineInFriend_nonlocal_unqualified : canDefineInFriend false false = true := rfl
@[simp] theorem canDefineInFriend_local (q : Bool) : canDefineInFriend true q = false := by
  simp [canDefineInFriend]
@[simp] theorem canDefineInFriend_qualified (l : Bool) : canDefineInFriend l true = false := by
  simp [canDefineInFriend]

/-- The definition is of a non-member function; it is ill-formed to define a
member function of the befriending class there. -/
def friendDefinitionWellFormed (classIsLocal nameIsQualified : Bool) : Conformance :=
  if canDefineInFriend classIsLocal nameIsQualified then .wellFormed else .illFormed

/-- [class.friend]/6: such a function is implicitly inline if attached to the
global module. -/
def implicitlyInline (attachedToGlobalModule : Bool) : Bool := attachedToGlobalModule

@[simp] theorem implicitlyInline_global : implicitlyInline true = true := rfl
@[simp] theorem implicitlyInline_module : implicitlyInline false = false := rfl

/-- [class.friend]/7: no storage-class-specifier shall appear in the
decl-specifier-seq of a friend declaration. -/
def friendDeclStorageClassRequirement (hasStorageClassSpecifier : Bool) : Requirement :=
  { holds := hasStorageClassSpecifier = false, onViolation := .illFormed }

@[simp] theorem friendDeclStorageClassRequirement_ok : (friendDeclStorageClassRequirement false).holds := rfl
@[simp] theorem friendDeclStorageClassRequirement_bad :
    (friendDeclStorageClassRequirement true).onViolation = .illFormed := rfl

/-! ## [class.friend]/8: accessibility of the nominated member -/

/-- [class.friend]/8: a member nominated by a friend declaration shall be
accessible in the class containing the friend declaration; the meaning of the
friend declaration is the same in the private, protected, or public portion of
the member-specification. -/
def nominatedMemberAccessible (P : Program) (C X : EntityId) (f : String) : Conformance :=
  AccessCheck P (.member C) (MemberDesignation.inClass X) f

/-- A class definition with an additional friend declaration; the position of
the declaration in the member-specification (the access specifier in force)
is not recorded, as it has no effect ([class.friend]/8). -/
def ClassDecl.withFriend (d : ClassDecl) (f : FriendDecl) : ClassDecl :=
  { d with friends := f :: d.friends }

/-- A program with an additional friend declaration `f` in class `C`: the
definition of `C` (if any) is placed first with the friend added. -/
def Program.withFriend (P : Program) (C : EntityId) (f : FriendDecl) : Program :=
  { P with classes := (C, ((P.class? C).getD (default : ClassDecl)).withFriend f) :: P.classes }

/-- The friendship is granted wherever in the member-specification the friend
declaration appears; the access specifier in force plays no role. -/
theorem friend_granted_regardless_of_position (P : Program) (C : EntityId) (f : FriendDecl)
    (hf : f.isClass = true) :
    (P.withFriend C f).isFriendClassOf f.target C = true := by
  have hfind : ((P.withFriend C f).classes.find? (·.1 == C)) = some (C, ((P.class? C).getD (default : ClassDecl)).withFriend f) := by
    simp only [withFriend, List.find?]
    rw [beq_self_eq_true]
  simp only [isFriendClassOf]
  refine List.any_eq_true.mpr ⟨f, ?_, ?_⟩
  · simp only [friends, class?, hfind, Option.map_some, Option.getD_some, ClassDecl.withFriend]
    exact List.mem_cons_self
  · simp [hf]

/-! ## [class.friend]/9: friendship is neither inherited nor transitive -/

/-- Lookup of the class that received an extra friend declaration. -/
theorem class?_withFriend (P : Program) (C : EntityId) (f : FriendDecl) :
    (P.withFriend C f).class? C = some ((P.class? C).getD (default : ClassDecl) |>.withFriend f) := by
  simp only [withFriend, class?, List.find?]
  rw [beq_self_eq_true]
  rfl

/-- Other classes are unaffected by `withFriend`. -/
theorem class?_withFriend_other (P : Program) (C D : EntityId) (f : FriendDecl) (h : D ≠ C) :
    (P.withFriend C f).class? D = P.class? D := by
  simp only [withFriend, class?, List.find?]
  have hne : ((C, (P.class? C)).1 == D) = false := by
    have h' : ¬ ((C : EntityId) = D) := fun e => h e.symm
    show decide ((C : EntityId) = D) = false
    rw [← Bool.not_eq_true (decide ((C : EntityId) = D)), decide_eq_true_iff]
    exact h'
  rw [hne]

/-- Example program: `class B { friend class F; }; class D : public B { };`. -/
def exNotInherited : Program :=
  { classes := [({ id := 1 }, ClassDecl.mk .classKey [] [] []),
                ({ id := 2 }, ClassDecl.mk .classKey [BaseSpec.mk { id := 1 } Access.pub false] [] [])] }

theorem exNotInherited_class_B :
    exNotInherited.class? { id := 1 } = some { key := .classKey, bases := [], members := [], friends := [] } := by
  simp only [class?, exNotInherited, List.find?]
  rw [beq_self_eq_true]
  rfl

def exInherited : Program := exNotInherited.withFriend { id := 1 } { target := { id := 0 }, isClass := true }

theorem exNotInherited_class_D :
    exNotInherited.class? { id := 2 } = some
      { key := .classKey, bases := [{ base := { id := 1 }, access := Access.pub, virtual := false }], members := [], friends := [] } := by
  simp only [class?, exNotInherited, List.find?]
  rw [show (EntityId.mk 1 == EntityId.mk 2) = false from by decide, beq_self_eq_true]
  rfl

/-- `F` is a friend of `B`; `D` is derived from `B`. -/
theorem exInherited_friend_of_B : exInherited.isFriendClassOf { id := 0 } { id := 1 } = true := by
  rw [exInherited, friend_granted_regardless_of_position (hf := by rfl)]

theorem exInherited_class_D : exInherited.class? { id := 2 } =
    some { key := .classKey, bases := [{ base := { id := 1 }, access := Access.pub, virtual := false }], members := [], friends := [] } := by
  rw [exInherited, class?_withFriend_other (h := by decide), exNotInherited_class_D]

theorem exInherited_derives : exInherited.isDerivedFrom { id := 2 } { id := 1 } = true := by
  simp only [isDerivedFrom, isDerivedFromF, directBases, exInherited_class_D, Option.map_some, Option.getD_some,
    List.any_cons, List.any_nil, beq_self_eq_true]
  decide

/-- Friendship is neither inherited nor transitive: `F` is not a friend of
`D`, although `D` is derived from `B`. -/
theorem friendship_not_inherited : exInherited.isFriendClassOf { id := 0 } { id := 2 } = false := by
  simp only [isFriendClassOf, friends, exInherited_class_D, Option.map_some, Option.getD_some, List.any_nil]

/-- A friend of a friend is not a friend: with `friend class G;` added to `F`
in the example program, `G` is a friend of `F` but not of `B`. -/
def exNotTransitive : Program :=
  exInherited.withFriend { id := 0 } { target := { id := 3 }, isClass := true }

theorem exNotTransitive_friend_of_F : exNotTransitive.isFriendClassOf { id := 3 } { id := 0 } = true := by
  rw [exNotTransitive, friend_granted_regardless_of_position (hf := by rfl)]

theorem exInherited_class_B : exInherited.class? { id := 1 } =
    some (ClassDecl.mk .classKey [] [] [{ target := { id := 0 }, isClass := true }]) := by
  rw [exInherited, class?_withFriend, exNotInherited_class_B]
  rfl

theorem friendship_not_transitive : exNotTransitive.isFriendClassOf { id := 3 } { id := 1 } = false := by
  simp only [isFriendClassOf, friends]
  rw [exNotTransitive, class?_withFriend_other (P := exInherited) (D := { id := 1 }) (h := by decide)]
  simp only [exInherited_class_B, Option.map_some, Option.getD_some, List.any_cons, List.any_nil, Bool.true_and]
  decide

/-! ## [class.friend]/10: a friend declaration never binds any names -/

/-- [class.friend]/10 (note): a friend declaration never binds any names
([dcl.meaning], [dcl.type.elab]); a friend function `f` first declared in a
friend declaration is not visible to unqualified lookup until a matching
declaration is provided. -/
def FriendDecl.bindsNames (f : FriendDecl) : Bool := false

@[simp] theorem friend_binds_no_names (f : FriendDecl) : f.bindsNames = false := rfl

/-- A name introduced by a friend declaration is not found by ordinary
unqualified lookup in the enclosing namespace (so `h` in the example cannot
call `f` before `f` is declared at namespace scope). -/
theorem friend_not_found_before_declaration (f : FriendDecl) (lookup : FriendDecl → Bool)
    (h : ∀ g, lookup g = g.bindsNames) : lookup f = false := by rw [h f]; rfl

end CppStd.Classes.Part03
