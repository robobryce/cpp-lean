import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext

/-!
# [meta.reflection.access.queries] Member accessibility queries
-/

namespace CppStd.Meta.Part04

open Info

namespace Model

/-- Direct members of a class `D`: the entities declared in its scope
([class.mem.general]), plus the variant members of its nested anonymous
unions ([class.union.anon]). -/
def isDirectOrVariantMember (m : Model) (D : EntityId) (M : Info) : Bool :=
  (m.declarationsIn (.cls D)).any (fun d => d.ent == M.construct) || (m.variantMembers D).contains M

/-- `M` is a (possibly indirect or variant) member of `D`: a direct or variant
member of `D`, or a member of a direct base class of `D` ([class.access.base]
"member of"). `fuel` bounds the depth of the base class graph. -/
def isMemberOfFuel (m : Model) : Nat → EntityId → Info → Bool
  | 0, _, _ => false
  | fuel + 1, D, M =>
      m.isDirectOrVariantMember D M ||
      (m.baseSpecs D).any fun b =>
        match b.base.ty with
        | .class_ B => m.isMemberOfFuel fuel B M
        | _ => false

/-- `X` is `D` itself or a (direct or indirect) base class of `D`. -/
def isSelfOrBaseFuel (m : Model) : Nat → EntityId → EntityId → Bool
  | 0, _, _ => false
  | fuel + 1, D, X =>
      D = X ||
      (m.baseSpecs D).any fun b =>
        match b.base.ty with
        | .class_ B => m.isSelfOrBaseFuel fuel B X
        | _ => false

/-- Membership with the class universe as fuel ([meta.reflection.access.queries]/3). -/
def isMemberOf (m : Model) (D : EntityId) (M : Info) : Bool :=
  m.isMemberOfFuel m.allClasses.length D M

/-- `X` is `D` or a base class of `D`, with the class universe as fuel. -/
def isSelfOrBase (m : Model) (D : EntityId) (X : EntityId) : Bool :=
  m.isSelfOrBaseFuel m.allClasses.length D X

/-- A direct or variant member is a member with any positive fuel. -/
theorem isMemberOfFuel_of_direct (m : Model) (fuel : Nat) (D : EntityId) (M : Info)
    (h : m.isDirectOrVariantMember D M = true) : m.isMemberOfFuel (fuel + 1) D M = true := by
  show (m.isDirectOrVariantMember D M || _) = true
  rw [h, Bool.true_or]

/-- Unfolding of one fuel step. -/
theorem isMemberOfFuel_succ (m : Model) (fuel : Nat) (D : EntityId) (M : Info) :
    m.isMemberOfFuel (fuel + 1) D M =
      (m.isDirectOrVariantMember D M ||
        (m.baseSpecs D).any fun b =>
          match b.base.ty with
          | .class_ B => m.isMemberOfFuel fuel B M
          | _ => false) := rfl

end Model

/-- [meta.reflection.access.queries]/1 `PARENT-CLS(r)`: if `parent_of(r)`
represents a class `C`, then `C`; otherwise `PARENT-CLS(parent_of(r))`. The
recursion ends at the null reflection, whose parent is itself; for the
reflections to which it is applied (class members, whose parent is their
class, or members of enumerations nested in classes) two steps suffice. -/
def parentCls (r : Info) : Info :=
  if (parentOf r).dealias.classId?.isSome then parentOf r
  else if (parentOf (parentOf r)).dealias.classId?.isSome then parentOf (parentOf r)
  else null

/-- The parent class of a class member is `PARENT-CLS`. -/
theorem parentCls_classMember (r : Info) (o : EntityId) (h : r.construct.ownerOf? = some o) :
    parentCls r = ⟨.type (.unqual (.class_ o))⟩ := by
  simp only [parentCls]
  rw [parentOf_classMember r o h]
  simp only [Info.dealias, Info.classId?, Info.construct, Construct.classId?, Option.isSome]
  rfl

/-- [meta.reflection.access.queries]/2 `DESIGNATING-CLS(r, ctx)`: if
`ctx.designating_class()` represents a class `C`, then `C`; otherwise
`PARENT-CLS(r)`. -/
def designatingCls (m : Model) (r : Info) (ctx : AccessContext) : Info :=
  if ctx.designatingClass.dealias.classId?.isSome then ctx.designatingClass else m.parentCls r

theorem null_classId : (null : Info).dealias.classId? = none := by
  simp [Info.dealias, Info.classId?, Construct.classId?, Info.null, Info.construct]

/-- The designating class of any reflection under `unchecked()` is its parent
class (or the null reflection). -/
theorem designatingCls_unchecked (m : Model) (r : Info) :
    designatingCls m r AccessContext.unchecked = m.parentCls r := by
  simp only [designatingCls, AccessContext.unchecked, null_classId, Option.isSome]
  rfl

/-- When the context has a designating class, it is the designating class of
every reflection. -/
theorem designatingCls_designating (m : Model) (r : Info) (ctx : AccessContext) (c : EntityId)
    (h : ctx.designatingClass.dealias.classId? = some c) :
    designatingCls m r ctx = ctx.designatingClass := by
  simp only [designatingCls, h, Option.isSome, ite_eq_left]

/-- `via` yields a context whose designating class is its argument. -/
theorem designatingCls_via (m : Model) (ec : EvalContext) (ac : AccessContext) (cls : Info)
    (c : EntityId) (h : cls.dealias.classId? = some c)
    (hc : m.completeClassFromSomePoint ec cls = true) (r : Info) :
    (AccessContext.via m ec ac cls).map (designatingCls m r) = .ok cls := by
  rw [AccessContext.via_ok m ec ac cls (Or.inr hc)]
  exact congrArg MetaResult.ok
    (designatingCls_designating m r { scope := ac.scope, designatingClass := cls } c h)

/-- The hypothetical non-static data member `r_H` of
[meta.reflection.access.queries]/3: an unnamed bit-field is treated as a class
member with the same access. -/
def hypotheticalMember (r : Info) : Info :=
  match r.construct with
  | .unnamedBitField owner d => ⟨.nonstaticDataMember "_" owner d⟩
  | _ => r

theorem hypotheticalMember_id (r : Info) (h : r.isUnnamedBitField = false) :
    hypotheticalMember r = r := by
  cases r with | mk c =>
  cases c with
  | unnamedBitField _ _ => rw [isUnnamedBitField, Info.construct] at h; simp at h
  | _ => rfl

theorem hypotheticalMember_unnamed (owner : EntityId) (d : DataMemberDescription) :
    hypotheticalMember ⟨.unnamedBitField owner d⟩ = ⟨.nonstaticDataMember "_" owner d⟩ := rfl

/-- [meta.reflection.access.queries]/2: the class id of `DESIGNATING-CLS(r, ctx)`. -/
def designatingClsId (m : Model) (r : Info) (ctx : AccessContext) : Option EntityId :=
  (designatingCls m r ctx).dealias.classId?

/-- [meta.reflection.access.queries]/3, third bullet: whether `r` is a member
of `DESIGNATING-CLS(r, ctx)` — for a member `M`, `M` is a (possibly indirect
or variant) member; for a direct base class relationship `(D, B)`, `D` is
`DESIGNATING-CLS` or a (direct or indirect) base class thereof. -/
def designatingClassHas (m : Model) (r : Info) (ctx : AccessContext) : Bool :=
  match r.construct with
  | .directBaseClassRelationship d _ =>
      match designatingClsId m r ctx with
      | some D => m.isSelfOrBase D d
      | none => false
  | _ =>
      match designatingClsId m r ctx with
      | some D => m.isMemberOf D r
      | none => false

/-- [meta.reflection.access.queries]/3, bullets 2–4: the accessibility of a
reflection that is not an unnamed bit-field. -/
def isAccessibleMemberBody (m : Model) (ctx : AccessContext) (r : Info) : Bool :=
  if !(m.isClassMember r || r.isDirectBaseClassRelationship) then true
  else if !designatingClassHas m r ctx then false
  else if ctx.scope.isNull then true
  else if r.isDirectBaseClassRelationship then
    match designatingClsId m r ctx with
    | some D =>
        match r.construct with
        | .directBaseClassRelationship _ b =>
            match b.ty with
            | .class_ B => m.baseAccessibleAt B D ctx.scope
            | _ => false
        | _ => false
    | none => false
  else
    match designatingClsId m r ctx with
    | some D => m.memberAccessibleAt r D ctx.scope
    | none => false

/-- [meta.reflection.access.queries]/4: `is_accessible(r, ctx)` throws
`meta::exception` if `r` represents a class member for which `PARENT-CLS(r)`
is an incomplete class. -/
def isAccessibleThrows (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  m.isClassMember r && !m.completeClassFromSomePoint ec (m.parentCls r)

/-- `consteval bool is_accessible(info r, access_context ctx);`
([meta.reflection.access.queries]/3–4). An unnamed bit-field `F` is treated as
the hypothetical member `r_H` with the same access. -/
def isAccessible (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext) :
    MetaResult Bool :=
  MetaResult.guardProp (isAccessibleThrows m ec r = false)
    (isAccessibleMemberBody m ctx (hypotheticalMember r))

theorem isAccessible_ok (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext)
    (h : isAccessibleThrows m ec r = false) :
    isAccessible m ec r ctx = .ok (isAccessibleMemberBody m ctx (hypotheticalMember r)) := by
  simp [isAccessible, h, MetaResult.guardProp_ok]

theorem isAccessible_throws (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext)
    (h : isAccessibleThrows m ec r = true) : isAccessible m ec r ctx = .throwsMetaException := by
  simp [isAccessible, h, MetaResult.guardProp_false]

theorem unnamedBitField_isClassMember (m : Model) (owner : EntityId) (d : DataMemberDescription)
    (h : m.memberOwner (.unnamedBitField owner d) = some owner) :
    m.isClassMember ⟨.unnamedBitField owner d⟩ = true := by
  simp only [Model.isClassMember, Info.construct, h, Option.isSome]

theorem unnamedBitField_isClassMember_default (owner : EntityId) (d : DataMemberDescription) :
    isClassMember ⟨.unnamedBitField owner d⟩ = true := rfl

/-- A reflection that is neither a class member nor a base relationship is
accessible in every context and never throws. -/
theorem isAccessible_notMember (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext)
    (hbf : r.isUnnamedBitField = false) (hc : m.isClassMember r = false)
    (hb : r.isDirectBaseClassRelationship = false) :
    isAccessible m ec r ctx = .ok true := by
  rw [isAccessible_ok m ec r ctx (by rw [isAccessibleThrows, hc]; rfl)]
  rw [hypotheticalMember_id r hbf]
  simp [isAccessibleMemberBody, hc, hb]

/-- Under `unchecked()` (null scope) a class member of a complete class that
is a member of its designating class is accessible. -/
theorem isAccessible_unchecked_member (m : Model) (ec : EvalContext) (r : Info)
    (hbf : r.isUnnamedBitField = false) (hb : r.isDirectBaseClassRelationship = false)
    (hm : m.isClassMember r = true)
    (hcomplete : m.completeClassFromSomePoint ec (m.parentCls r) = true)
    (D : EntityId) (hD : designatingClsId m r ⟨null, null⟩ = some D)
    (hmember : m.isMemberOf D r = true) :
    isAccessible m ec r ⟨null, null⟩ = .ok true := by
  rcases r with ⟨c⟩
  have hhas : designatingClassHas m ⟨c⟩ ⟨null, null⟩ = true := by
    simp only [designatingClassHas, hD]
    cases c with
    | directBaseClassRelationship _ _ => simp [Info.construct, isDirectBaseClassRelationship] at hb
    | _ => simp [Info.construct, hmember]
  rw [isAccessible_ok m ec _ _ (by simp [isAccessibleThrows, hm, hcomplete])]
  rw [hypotheticalMember_id _ hbf]
  have h₁ : (!m.isClassMember ⟨c⟩ || (⟨c⟩ : Info).isDirectBaseClassRelationship) = false := by
    simp [hm, hb]
  have h₂ : (!designatingClassHas m ⟨c⟩ ⟨null, null⟩) = false := by rw [hhas]; rfl
  have h₃ : (⟨null, null⟩ : AccessContext).scope.isNull = true := rfl
  simp only [isAccessibleMemberBody, h₂, h₃]
  simp

/-! ## The example of [meta.reflection.access.queries]/5 -/

namespace AccessExample

/-- The private member `Cls::mem`. -/
def mem : Info :=
  ⟨.nonstaticDataMember "mem" ⟨1⟩ (.mk (.unqual (.fundamental .int)) none none none false .nil)⟩

/-- The befriended function `fn` returning the access context. -/
def fn : Info := ⟨.function ⟨2⟩ none .nonMember (.unqual (.fundamental .void))⟩

/-- A program with class `Cls` (complete everywhere) whose only member is
`mem`, where a member is accessible at a point iff the point's immediate
scope is the friend `fn`. -/
def model : Model :=
  { (default : Model) with
    declarationsIn := fun s => match s with
      | .cls ⟨1⟩ =>
          [{ ent := mem.construct, hostScope := s, isFriend := false, isExplicitInstantiation := false,
             inNestedAnonymousUnion := false, declaresClosureType := false, declaresCallOperator := false,
             declaresSpecialization := false, tu := 0, pos := 0, annotations := [] }]
      | _ => []
    completeAt := fun _ _ => true
    allClasses := [⟨1⟩]
    memberAccessibleAt := fun _ _ scope => scope == fn }

/- `PARENT-CLS(^^Cls::mem)` is `Cls`. -/
#guard parentCls mem == ⟨Construct.type (.unqual (.class_ ⟨1⟩))⟩
/-- A program point in namespace scope of the translation unit. -/
def P : Point := { tu := 0, pos := 10, scope := .global }

/- `is_accessible(Cls::r, fn())` holds: the scope is the friend. -/
#guard isAccessible model [P] mem ⟨fn, Info.mk Construct.null⟩ == .ok true
/- `is_accessible(Cls::r, access_context::current())` fails from the class scope. -/
#guard isAccessible model [P] mem ⟨⟨Construct.type (.unqual (.class_ ⟨1⟩))⟩, Info.mk Construct.null⟩ == .ok false
/- `is_accessible(Cls::r, access_context::unchecked())` holds. -/
#guard isAccessible model [P] mem AccessContext.unchecked == .ok true

end AccessExample

end CppStd.Meta.Part04
