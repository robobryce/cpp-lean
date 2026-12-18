import CppStd.Classes.Part03.Access

/-!
# [class.protected] Protected member access, [class.access.virt] Access to virtual functions
-/

namespace CppStd.Classes.Part03

open Access
open Program

/-! ## [class.protected] Protected member access -/

/-- The additional access check of [class.protected]/1 applies when a non-static
data member or non-static member function is a protected member of its
designating class and is not designated by a splice-expression (footnote: not
to static data members or enumerator member constants). -/
def additionalProtectedCheckApplies (kind : MemberKind) (designatedBySplice : Bool) : Bool :=
  (kind = .nonStaticData || kind = .nonStaticFunction) && !designatedBySplice

@[simp] theorem additionalProtectedCheck_data (s : Bool) :
    additionalProtectedCheckApplies .nonStaticData s = !s := by simp [additionalProtectedCheckApplies]
@[simp] theorem additionalProtectedCheck_function (s : Bool) :
    additionalProtectedCheckApplies .nonStaticFunction s = !s := by simp [additionalProtectedCheckApplies]
@[simp] theorem additionalProtectedCheck_static_data (s : Bool) :
    additionalProtectedCheckApplies .staticData s = false := by simp [additionalProtectedCheckApplies]
@[simp] theorem additionalProtectedCheck_enumeration (s : Bool) :
    additionalProtectedCheckApplies .enumeration s = false := by simp [additionalProtectedCheckApplies]

/-- A use of a protected non-static member: the class `C` whose friend or
direct member grants access ([class.access.base]/5 bullets 3–4), whether the
access forms a pointer to member, the class designated by the
nested-name-specifier in that case, and the class of the object expression
otherwise. -/
structure ProtectedUse where
  /-- The class in a direct member or friend of which the reference occurs. -/
  C : EntityId
  /-- Whether the access forms a pointer to member ([expr.unary.op]). -/
  formsPointerToMember : Bool
  /-- The class designated by the nested-name-specifier, when forming a
  pointer to member. -/
  nestedNameDesignates : Option EntityId
  /-- The class of the (possibly implicit) object expression, if any. -/
  objectExpressionClass : Option EntityId
  deriving Repr, DecidableEq, Inhabited

/-- [class.protected]/1: if the access forms a pointer to member, the
nested-name-specifier shall designate `C` or a class derived from `C`;
otherwise, if the access involves an object expression, the class of the
object expression shall be `C` or a class derived from `C`. -/
def protectedUseWellFormed (P : Program) (u : ProtectedUse) : Conformance :=
  if u.formsPointerToMember then
    match u.nestedNameDesignates with
    | some D => if D == u.C || P.isDerivedFrom D u.C then .wellFormed else .illFormed
    | none => .illFormed
  else
    match u.objectExpressionClass with
    | some D => if D == u.C || P.isDerivedFrom D u.C then .wellFormed else .illFormed
    | none => .wellFormed

@[simp] theorem protectedUse_pointer_self (P : Program) (u : ProtectedUse) (h : u.formsPointerToMember = true)
    (hn : u.nestedNameDesignates = some u.C) : protectedUseWellFormed P u = .wellFormed := by
  simp [protectedUseWellFormed, h, hn]

@[simp] theorem protectedUse_pointer_derived (P : Program) (u : ProtectedUse) (h : u.formsPointerToMember = true)
    (hn : u.nestedNameDesignates = some D) (hd : P.isDerivedFrom D u.C = true) :
    protectedUseWellFormed P u = .wellFormed := by
  simp [protectedUseWellFormed, h, hn, hd]

@[simp] theorem protectedUse_pointer_other (P : Program) (u : ProtectedUse) (h : u.formsPointerToMember = true)
    (hn : u.nestedNameDesignates = some D) (hne : D ≠ u.C) (hd : P.isDerivedFrom D u.C = false) :
    protectedUseWellFormed P u = .illFormed := by
  simp [protectedUseWellFormed, h, hn, hd, hne]

@[simp] theorem protectedUse_object_derived (P : Program) (u : ProtectedUse) (D : EntityId) (h : u.formsPointerToMember = false)
    (ho : u.objectExpressionClass = some D) (hd : (D == u.C) = true ∨ P.isDerivedFrom D u.C = true) :
    protectedUseWellFormed P u = .wellFormed := by
  simp only [protectedUseWellFormed, h, ho]
  rcases hd with hd | hd
  · rw [hd]; rfl
  · rw [hd]; simp

@[simp] theorem protectedUse_object_other (P : Program) (u : ProtectedUse) (h : u.formsPointerToMember = false)
    (ho : u.objectExpressionClass = some D) (hne : D ≠ u.C) (hd : P.isDerivedFrom D u.C = false) :
    protectedUseWellFormed P u = .illFormed := by
  simp [protectedUseWellFormed, h, ho, hd, hne]

@[simp] theorem protectedUse_no_object (P : Program) (u : ProtectedUse) (h : u.formsPointerToMember = false)
    (ho : u.objectExpressionClass = none) : protectedUseWellFormed P u = .wellFormed := by
  simp [protectedUseWellFormed, h, ho]

/-- The full rule for naming a protected member: the general access rules of
[class.access] (access granted through a friend or direct member of `C`)
and, when the check applies, the additional check. -/
def protectedMemberAccess (P : Program) (R : Context) (N : EntityId) (m : Member) (u : ProtectedUse)
    (designatedBySplice : Bool) (haccess : accessible P R (MemberDesignation.inClass N) m.name = true) :
    Conformance :=
  if additionalProtectedCheckApplies m.kind designatedBySplice then
    protectedUseWellFormed P u
  else .wellFormed

@[simp] theorem protectedMemberAccess_static (P : Program) (R : Context) (N : EntityId) (m : Member) (u : ProtectedUse)
    (s : Bool) (h : accessible P R (MemberDesignation.inClass N) m.name = true) (hk : m.kind = .staticData) :
    protectedMemberAccess P R N m u s h = .wellFormed := by
  simp [protectedMemberAccess, hk]

/-! ### The example of [class.protected]/1 -/

/-- The classes of the example: `B` with protected `i` and static `j`, `D1 : B`
and `D2 : B` with a friend `fr` and a member `mem`. -/
def exB : EntityId := ⟨1⟩
def exD1 : EntityId := ⟨2⟩
def exD2 : EntityId := ⟨3⟩

def exDecl : ClassDecl :=
  { key := .classKey, bases := [], members :=
      [{ name := "i", kind := .nonStaticData, access := prot }, { name := "j", kind := .staticData, access := prot }],
    friends := [] }
def exD1Decl : ClassDecl :=
  { key := .classKey, bases := [{ base := exB, access := pub }], members := [], friends := [] }
def exD2Decl : ClassDecl :=
  { key := .classKey, bases := [{ base := exB, access := pub }], members := [],
    friends := [{ target := ⟨4⟩, isClass := false }] }

/-- The program of the example. -/
def exProgram : Program :=
  { classes := [(exB, exDecl), (exD1, exD1Decl), (exD2, exD2Decl)] }

@[simp] theorem exProgram_derives_D1 : exProgram.isDerivedFrom exD1 exB = true := by
  decide
@[simp] theorem exProgram_derives_D2 : exProgram.isDerivedFrom exD2 exB = true := by
  decide
@[simp] theorem exProgram_D1_not_derived_from_D2 : exProgram.isDerivedFrom exD1 exD2 = false := by
  decide
@[simp] theorem exProgram_B_not_derived_from_D2 : exProgram.isDerivedFrom exB exD2 = false := by
  decide

/-- In `fr(B*, D1*, D2*)`, a friend of `D2` (so `C = D2`): `pb->i` and `p1->i`
are ill-formed (object of class `B` or `D1`, not derived from `D2`), `p2->i`
and `p2->B::i` are well-formed (object of class `D2`), `&B::i` is ill-formed
and `&D2::i` well-formed, and `B::j`, `D2::j` are well-formed since the
additional check does not apply to static members. -/
theorem example_fr :
    protectedUseWellFormed exProgram ⟨exD2, false, none, some exB⟩ = .illFormed ∧
    protectedUseWellFormed exProgram ⟨exD2, false, none, some exD1⟩ = .illFormed ∧
    protectedUseWellFormed exProgram ⟨exD2, false, none, some exD2⟩ = .wellFormed ∧
    protectedUseWellFormed exProgram ⟨exD2, true, some exB, none⟩ = .illFormed ∧
    protectedUseWellFormed exProgram ⟨exD2, true, some exD2, none⟩ = .wellFormed ∧
    additionalProtectedCheckApplies .staticData false = false := by
  decide

/-- In the example program, the only member named `i` is the protected
non-static data member of `B`. -/
theorem exProgram_declared_i (M : EntityId) (m : Member) (hm : exProgram.declaredMember? M "i" = some m) :
    m = { name := "i", kind := .nonStaticData, access := prot } := by
  simp only [declaredMember?, declaredMembers] at hm
  have hmem := List.mem_of_find?_eq_some hm
  cases hc : exProgram.class? M with
  | none => rw [hc] at hmem; simp at hmem
  | some d =>
    rw [hc] at hmem
    simp only [Option.map_some, Option.getD_some] at hmem
    obtain ⟨x, hx1, hx2⟩ := (Option.map_eq_some_iff).mp hc
    have hxmem : x ∈ exProgram.classes := List.mem_of_find?_eq_some hx1
    simp only [exProgram, List.mem_cons, List.not_mem_nil, or_false] at hxmem
    rcases hxmem with rfl | rfl | rfl <;> rw [← hx2] at hmem
    · simp only [exDecl, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hn := List.find?_some hm
      rcases hmem with rfl | hmem
      · rfl
      · rw [hmem] at hn; exact absurd hn (by decide)
    · simp [exD1Decl] at hmem
    · simp [exD2Decl] at hmem

/-- Outside any friend or member of `D2` (function `g`), the access to `i` is
not granted at all by [class.access] (`B::i` is protected and `R` occurs in
no member or friend of `B`, `D1`, or `D2`). -/
theorem example_g (N : EntityId) :
    accessible exProgram (.nonmember) (MemberDesignation.inClass N) "i" = false := by
  rw [accessible]
  show Program.memberAccessible exProgram .nonmember N "i" = false
  rw [Program.memberAccessible]
  refine memberAccessibleF_false_of exProgram .nonmember "i" ?_ _ N
  intro M m hm
  rw [exProgram_declared_i M m hm]
  unfold memberStep
  simp [occursInMemberOrFriendOf, occursInFriendOf, Context.occursInDirectMemberOf]

/-! ## [class.access.virt] Access to virtual functions -/

/-- The access of a member function as declared in class `C`. -/
def declaredAccessOf (P : Program) (C : EntityId) (f : String) : Option Access :=
  (P.declaredMember? C f).map (·.access)

/-- [class.access.virt]/2: access is checked at the call point using the type of
the expression used to denote the object for which the member function is
called. -/
def callPointAccessCheck (P : Program) (R : Context) (staticType : EntityId) (f : String) : Conformance :=
  AccessCheck P R (MemberDesignation.inClass staticType) f

/-- [class.access.virt]/1: the access rules for a virtual function are
determined by its declaration and are not affected by the rules for a function
that later overrides it. The check depends only on the declaration in the
static type of the object expression. -/
theorem override_does_not_affect_access (P : Program) (R : Context) (B D : EntityId) (f : String) :
    callPointAccessCheck P R B f = AccessCheck P R (MemberDesignation.inClass B) f := rfl

/-- The example of [class.access.virt]/1: `B::f` is public, `D::f` (overriding)
is private; `pb->f()` with `pb : B*` is well-formed while `pd->f()` with
`pd : D*` is ill-formed. -/
def exVpB : EntityId := ⟨10⟩
def exVpD : EntityId := ⟨11⟩
def exVpProgram : Program :=
  { classes :=
      [ (exVpB, { key := .classKey, bases := [], members := [{ name := "f", kind := .nonStaticFunction, access := pub }], friends := [] }),
        (exVpD, { key := .classKey, bases := [{ base := exVpB, access := pub }], members := [{ name := "f", kind := .nonStaticFunction, access := priv }], friends := [] }) ] }

@[simp] theorem exVp_declared_pub : declaredAccessOf exVpProgram exVpB "f" = some pub := rfl
@[simp] theorem exVp_declared_priv : declaredAccessOf exVpProgram exVpD "f" = some priv := rfl

theorem example_virt :
    callPointAccessCheck exVpProgram .nonmember exVpB "f" = .wellFormed ∧
    callPointAccessCheck exVpProgram .nonmember exVpD "f" = .illFormed := by
  constructor
  · refine accessCheck_accessible ?_
    rw [accessible]
    show Program.memberAccessible exVpProgram .nonmember exVpB "f" = true
    rw [Program.memberAccessible]
    rw [show 4 * exVpProgram.size * exVpProgram.size + 4 = (4 * exVpProgram.size * exVpProgram.size + 3) + 1 from by
      omega]
    rw [Program.memberAccessibleF_succ_some _ _ _ _ _ _ rfl]
    rfl
  · refine accessCheck_inaccessible ?_
    rw [accessible]
    show Program.memberAccessible exVpProgram .nonmember exVpD "f" = false
    rw [Program.memberAccessible]
    rw [show 4 * exVpProgram.size * exVpProgram.size + 4 = (4 * exVpProgram.size * exVpProgram.size + 3) + 1 from by
      omega]
    rw [Program.memberAccessibleF_succ_some _ _ _ _ _ _ rfl]
    unfold Program.memberStep
    simp [occursInMemberOrFriendOf, occursInFriendOf, Context.occursInDirectMemberOf]

end CppStd.Classes.Part03
