import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext
import CppStd.Meta.Part04.AccessQueries

/-!
# [meta.reflection.member.queries] Reflection member queries
-/

namespace CppStd.Meta.Part04

open Info

/-- [meta.reflection.member.queries]/1: a declaration `D` *members-of-precedes*
a point `P` if `D` precedes either `P` or the point immediately following the
`class-specifier` of the outermost class for which `P` is in a
complete-class context ([class.mem.general]/7). -/
def membersOfPrecedes (m : Model) (d : Declaration) (P : Point) : Bool :=
  m.precedes d P ||
    (match m.afterCompleteClassContext P with
    | some Q => m.precedes d Q
    | none => false)

/-- The scope associated with a class or namespace reflection. -/
def hostScopeOf (Q : Info) : Option Scope := Scope.ofInfo Q

/-- [meta.reflection.member.queries]/6: the class represented by `dealias(type)`
(`none` if it is not a class). -/
def classOf (type : Info) : Option EntityId := (dealias type).construct.classId?

/-- [meta.reflection.member.queries]/7: throws unless `dealias(type)` is a class
complete from some point of the evaluation context. -/
def classCompleteThrows (m : Model) (ec : EvalContext) (type : Info) : Bool :=
  match classOf type with
  | some c => !m.completeFromSomePoint ec c
  | none => true

/-- [meta.reflection.member.queries]/2: a declaration `D` of a member `M` of a
class or namespace `Q` is *Q-members-of-eligible*. -/
def membersOfEligible (m : Model) (d : Declaration) (Q : Info) : Bool :=
  hostScopeOf Q == some d.hostScope && !d.isFriend && !d.declaresClosureType && !d.declaresSpecialization &&
    (match Q.dealias.classId? with
    | none => true
    | some c =>
        if m.isClosureType c then d.declaresCallOperator || m.closureOtherMembersEligible c
        else !d.inNestedAnonymousUnion)

/-- [meta.reflection.member.queries]/3: the kinds of members that can be
`Q`-members-of-representable. -/
def representableKind (m : Model) (e : Construct) : Bool :=
  match e with
  | .type (.mk _ (.class_ _)) | .type (.mk _ (.enum _)) => true
  | .typeAlias _ _ => true
  | .template _ _ => true
  | .variable _ _ ty => !m.hasUndeducedPlaceholder ty
  | .function _ _ _ ty =>
      !m.hasUndeducedPlaceholder ty && m.constraintsSatisfied ⟨e⟩ &&
        (!m.isProspectiveDestructor ⟨e⟩ || m.isSelectedDestructor ⟨e⟩)
  | .nonstaticDataMember _ _ _ => true
  | .namespace _ => true
  | .namespaceAlias _ _ => true
  | _ => false

/-- [meta.reflection.member.queries]/3: a member `M` of `Q` is
*Q-members-of-representable* from a point `P`. -/
def membersOfRepresentableFrom (m : Model) (Q : Info) (M : Construct) (P : Point) : Bool :=
  representableKind m M &&
    (m.declarationsIn ((hostScopeOf Q).getD .global)).any fun d =>
      d.ent == M && membersOfEligible m d Q && membersOfPrecedes m d P

/-- Representable from some point of the evaluation context. -/
def membersOfRepresentable (m : Model) (ec : EvalContext) (Q : Info) (M : Construct) : Bool :=
  representableKind m M &&
    (m.declarationsIn ((hostScopeOf Q).getD .global)).any fun d =>
      d.ent == M && membersOfEligible m d Q && ec.any (membersOfPrecedes m d)

/-- The declarations of a class or namespace in whose scope members of `Q`
are declared ([meta.reflection.member.queries]/4). -/
def scopeDeclarations (m : Model) (Q : Info) : List Declaration :=
  m.declarationsIn ((hostScopeOf Q).getD .global)

/-- Keep the first declaration of each entity, preserving order. -/
def dedupByEntity (ds : List Declaration) : List Declaration :=
  ds.foldr (fun d acc => if acc.any (fun e => e.ent == d.ent) then acc else d :: acc) []

theorem mem_of_mem_dedupByEntity (ds : List Declaration) (d : Declaration) :
    d ∈ dedupByEntity ds → d ∈ ds := by
  induction ds with
  | nil => simp [dedupByEntity]
  | cons x xs ih =>
    intro h
    simp only [dedupByEntity, List.foldr_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- `is_accessible(M, ctx)` answers `true` (a thrown exception counts as
"not true"). -/
def accessibleIn (m : Model) (ec : EvalContext) (M : Info) (ctx : AccessContext) : Bool :=
  match isAccessible m ec M ctx with
  | .ok b => b
  | .throwsMetaException => false

theorem accessibleIn_true (m : Model) (ec : EvalContext) (M : Info) (ctx : AccessContext) :
    accessibleIn m ec M ctx = true ↔ isAccessible m ec M ctx = .ok true := by
  simp only [accessibleIn]
  cases h : isAccessible m ec M ctx with
  | ok b => cases b <;> simp
  | throwsMetaException => simp

/-- [meta.reflection.member.queries]/4: the members and unnamed bit-fields of
`Q` that are representable from the evaluation context and accessible in
`ctx`, in declaration order. -/
def membersOfBody (m : Model) (ec : EvalContext) (Q : Info) (ctx : AccessContext) : List Info :=
  (dedupByEntity ((scopeDeclarations m Q).filter fun (d : Declaration) =>
    membersOfRepresentable m ec Q d.ent ||
      (match d.ent with
      | .unnamedBitField _ _ => true
      | _ => false) && ec.any (fun P => membersOfPrecedes m d P))).map (fun d => ⟨d.ent⟩)
  |>.filter fun M => accessibleIn m ec M ctx

/-- Whether `r` represents a namespace. -/
def isNamespace (r : Info) : Bool :=
  match r.dealias.construct with
  | .namespace _ => true
  | _ => false

/-- [meta.reflection.member.queries]/5: `members_of(r, ctx)` throws unless
`dealias(r)` is a reflection of a class type complete from some point in the
evaluation context or of a namespace. -/
def membersOfThrows (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  classCompleteThrows m ec r && !isNamespace r

/-- `consteval vector<info> members_of(info r, access_context ctx);` -/
def membersOf (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext) :
    MetaResult (List Info) :=
  MetaResult.guardProp (membersOfThrows m ec r = false) (membersOfBody m ec (dealias r) ctx)

theorem membersOf_ok (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext)
    (h : membersOfThrows m ec r = false) :
    membersOf m ec r ctx = .ok (membersOfBody m ec (dealias r) ctx) := by
  simp [membersOf, h, MetaResult.guardProp_ok]

theorem membersOf_throws (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext)
    (h : membersOfThrows m ec r = true) : membersOf m ec r ctx = .throwsMetaException := by
  simp [membersOf, h, MetaResult.guardProp_false]

/-- Every element of `members_of` is representable from the context or an
unnamed bit-field. -/
theorem mem_membersOfBody (m : Model) (ec : EvalContext) (Q : Info) (ctx : AccessContext)
    (M : Info) (h : M ∈ membersOfBody m ec Q ctx) :
    membersOfRepresentable m ec Q M.construct ∨ M.isUnnamedBitField := by
  simp only [membersOfBody] at h
  have hacc := (List.mem_filter.mp h).2
  have hmem : M ∈ (dedupByEntity ((scopeDeclarations m Q).filter fun (d : Declaration) =>
    membersOfRepresentable m ec Q d.ent ||
      (match d.ent with
      | .unnamedBitField _ _ => true
      | _ => false) && ec.any (fun P => membersOfPrecedes m d P))).map (fun d => ⟨d.ent⟩) :=
    (List.mem_filter.mp h).1
  rw [List.mem_map] at hmem
  rcases hmem with ⟨d, hd, rfl⟩
  have hd' : d ∈ (scopeDeclarations m Q).filter fun (d : Declaration) =>
    membersOfRepresentable m ec Q d.ent ||
      (match d.ent with
      | .unnamedBitField _ _ => true
      | _ => false) && ec.any (fun P => membersOfPrecedes m d P) := mem_of_mem_dedupByEntity _ _ hd
  rw [List.mem_filter, Bool.or_eq_true] at hd'
  rcases hd' with ⟨_, h' | h'⟩
  · exact Or.inl h'
  · rw [Bool.and_eq_true] at h'; exact Or.inr h'.1

/-- Every element of `members_of` is accessible. -/
theorem accessibleIn_of_mem_membersOfBody (m : Model) (ec : EvalContext) (Q : Info) (ctx : AccessContext)
    (M : Info) (h : M ∈ membersOfBody m ec Q ctx) : isAccessible m ec M ctx = .ok true := by
  simp only [membersOfBody] at h
  exact (accessibleIn_true m ec M ctx).mp (List.mem_filter.mp h).2

/-- The direct base class relationships of a class, in `base-specifier-list`
order ([meta.reflection.member.queries]/6). -/
def baseRelationships (c : EntityId) (bs : List BaseSpec) : List Info :=
  bs.map fun b => ⟨.directBaseClassRelationship c b.base⟩

/-- `consteval vector<info> bases_of(info type, access_context ctx);` -/
def basesOf (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext) :
    MetaResult (List Info) :=
  MetaResult.guardProp (classCompleteThrows m ec type = false)
    (match classOf type with
    | some c => (baseRelationships c (m.baseSpecs c)).filter fun B => accessibleIn m ec B ctx
    | none => [])

theorem basesOf_ok (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext)
    (h : classCompleteThrows m ec type = false) (c : EntityId) (hc : classOf type = some c) :
    basesOf m ec type ctx = .ok ((baseRelationships c (m.baseSpecs c)).filter fun B => accessibleIn m ec B ctx) := by
  simp only [basesOf, h, MetaResult.guardProp_ok, hc]

theorem basesOf_throws (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext)
    (h : classCompleteThrows m ec type = true) : basesOf m ec type ctx = .throwsMetaException := by
  simp [basesOf, h, MetaResult.guardProp_false]

/-- Every base relationship of `bases_of` is accessible and belongs to the class. -/
theorem mem_basesOf (m : Model) (ec : EvalContext) (ctx : AccessContext)
    (c : EntityId)
    (h : B ∈ (baseRelationships c (m.baseSpecs c)).filter fun B => accessibleIn m ec B ctx) :
    (∃ b, b ∈ m.baseSpecs c ∧ B = ⟨.directBaseClassRelationship c b.base⟩) ∧ isAccessible m ec B ctx = .ok true := by
  rw [List.mem_filter] at h
  rcases h with ⟨hmem, hacc⟩
  simp only [baseRelationships] at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨b, hb, hB⟩
  exact ⟨⟨b, hb, hB.symm⟩, (accessibleIn_true m ec B ctx).mp hacc⟩

/-- For a class reflection the two *Throws* conditions of
[meta.reflection.member.queries]/5–7 coincide. -/
theorem membersOfThrows_class (m : Model) (ec : EvalContext) (type : Info) (c : EntityId)
    (hc : classOf type = some c) : membersOfThrows m ec type = classCompleteThrows m ec type := by
  simp only [membersOfThrows, classOf, isNamespace] at *
  cases hd : type.dealias.construct <;> (rw [hd] at hc <;> simp_all only [Construct.classId?] <;> simp_all)

/-- [meta.reflection.member.queries]/8–9: `static_data_members_of(type, ctx)`
throws unless `dealias(type)` is a complete class. -/
def staticDataMembersOfThrows (m : Model) (ec : EvalContext) (type : Info) : Bool :=
  classCompleteThrows m ec type

/-- `consteval vector<info> static_data_members_of(info type, access_context ctx);` -/
def staticDataMembersOf (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext) :
    MetaResult (List Info) :=
  MetaResult.guardProp (classCompleteThrows m ec type = false)
    (match membersOf m ec type ctx with
    | .ok l => l.filter isVariable
    | .throwsMetaException => [])

theorem staticDataMembersOf_ok (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext)
    (c : EntityId) (hc : classOf type = some c) (h : classCompleteThrows m ec type = false) :
    staticDataMembersOf m ec type ctx = .ok ((membersOfBody m ec (dealias type) ctx).filter isVariable) := by
  have h' : membersOfThrows m ec type = false := by rw [membersOfThrows_class m ec type c hc]; exact h
  simp only [staticDataMembersOf, h, MetaResult.guardProp_ok, membersOf_ok m ec type ctx h']

/-- `consteval vector<info> nonstatic_data_members_of(info type, access_context ctx);` -/
def nonstaticDataMembersOf (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext) :
    MetaResult (List Info) :=
  MetaResult.guardProp (classCompleteThrows m ec type = false)
    (match membersOf m ec type ctx with
    | .ok l => l.filter isNonstaticDataMember
    | .throwsMetaException => [])

theorem nonstaticDataMembersOf_ok (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext)
    (c : EntityId) (hc : classOf type = some c) (h : classCompleteThrows m ec type = false) :
    nonstaticDataMembersOf m ec type ctx = .ok ((membersOfBody m ec (dealias type) ctx).filter isNonstaticDataMember) := by
  have h' : membersOfThrows m ec type = false := by rw [membersOfThrows_class m ec type c hc]; exact h
  simp only [nonstaticDataMembersOf, h, MetaResult.guardProp_ok,
    membersOf_ok m ec type ctx h']

/-- [meta.reflection.member.queries]/10: `subobjects_of(type, ctx)` contains
each element of `bases_of(type, ctx)` followed by each element of
`nonstatic_data_members_of(type, ctx)`. -/
def subobjectsOf (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext) :
    MetaResult (List Info) :=
  MetaResult.guardProp (classCompleteThrows m ec type = false)
    (match basesOf m ec type ctx, nonstaticDataMembersOf m ec type ctx with
    | .ok b, .ok n => b ++ n
    | _, _ => [])

theorem subobjectsOf_ok (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext)
    (c : EntityId) (hc : classOf type = some c) (h : classCompleteThrows m ec type = false) :
    subobjectsOf m ec type ctx = .ok
      ((baseRelationships c (m.baseSpecs c)).filter (fun B => accessibleIn m ec B ctx) ++
        (membersOfBody m ec (dealias type) ctx).filter isNonstaticDataMember) := by
  simp only [subobjectsOf, h, MetaResult.guardProp_ok, basesOf_ok m ec type ctx h c hc,
    nonstaticDataMembersOf_ok m ec type ctx c hc h]

/-- The length of `subobjects_of` is the sum of the lengths of its parts. -/
theorem subobjectsOf_length (m : Model) (ec : EvalContext) (type : Info) (ctx : AccessContext)
    (c : EntityId) (hc : classOf type = some c) (h : classCompleteThrows m ec type = false) :
    (subobjectsOf m ec type ctx).map List.length =
      ((basesOf m ec type ctx).map List.length).bind fun a =>
        (nonstaticDataMembersOf m ec type ctx).map fun b => a + b.length := by
  rw [subobjectsOf_ok m ec type ctx c hc h, basesOf_ok m ec type ctx h c hc,
    nonstaticDataMembersOf_ok m ec type ctx c hc h]
  simp [MetaResult.map, MetaResult.bind, List.length_append]

/-- [meta.reflection.member.queries]/11: throws unless `dealias(type_enum)` is
an enumeration type and `is_enumerable_type(type_enum)`. -/
def enumeratorsOfThrows (m : Model) (ec : EvalContext) (type_enum : Info) : Bool :=
  match (dealias type_enum).construct with
  | .type (.mk _ (.enum _)) => !m.isEnumerableType ec (dealias type_enum)
  | _ => true

/-- `consteval vector<info> enumerators_of(info type_enum);` -/
def enumeratorsOf (m : Model) (ec : EvalContext) (type_enum : Info) : MetaResult (List Info) :=
  MetaResult.guardProp (enumeratorsOfThrows m ec type_enum = false)
    (match (dealias type_enum).construct with
    | .type (.mk _ (.enum e)) => m.enumeratorsOf e
    | _ => [])

theorem enumeratorsOf_ok (m : Model) (ec : EvalContext) (e : EntityId)
    (h : m.isEnumerableType ec ⟨.type (.unqual (.enum e))⟩ = true) :
    enumeratorsOf m ec ⟨.type (.unqual (.enum e))⟩ = .ok (m.enumeratorsOf e) := by
  simp only [enumeratorsOf, enumeratorsOfThrows, Info.dealias, h]
  rfl

/-! ## [meta.reflection.access.queries]/6–9: inaccessible subobject queries -/

/-- [meta.reflection.access.queries]/6–7
`has_inaccessible_nonstatic_data_members(r, ctx)`: `true` iff
`is_accessible(R, ctx)` is `false` for some `R` in
`nonstatic_data_members_of(r, unchecked())`. -/
def hasInaccessibleIn (m : Model) (ec : EvalContext) (ctx : AccessContext) :
    List Info → MetaResult Bool
  | [] => .ok false
  | R :: Rs =>
      match isAccessible m ec R ctx with
      | .ok false => .ok true
      | .ok true => hasInaccessibleIn m ec ctx Rs
      | .throwsMetaException => .throwsMetaException

/-- [meta.reflection.access.queries]/7: throws if the evaluation of
`nonstatic_data_members_of(r, unchecked())` would exit via an exception or
`r` represents a closure type. -/
def hasInaccessibleNonstaticDataMembersThrows (m : Model) (ec : EvalContext) (r : Info) : Bool :=
  match (dealias r).classId? with
  | some c => classCompleteThrows m ec r || m.isClosureType c
  | none => classCompleteThrows m ec r

/-- `consteval bool has_inaccessible_nonstatic_data_members(info r, access_context ctx);` -/
def hasInaccessibleNonstaticDataMembers (m : Model) (ec : EvalContext) (r : Info)
    (ctx : AccessContext) : MetaResult Bool :=
  MetaResult.bind (fun _ =>
    MetaResult.bind (hasInaccessibleIn m ec ctx) (nonstaticDataMembersOf m ec r AccessContext.unchecked))
    (MetaResult.guard (hasInaccessibleNonstaticDataMembersThrows m ec r = false) ())

/-- [meta.reflection.access.queries]/8: throws if the evaluation of
`bases_of(r, unchecked())` would exit via an exception. -/
def hasInaccessibleBases (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext) :
    MetaResult Bool :=
  MetaResult.bind (fun _ =>
    MetaResult.bind (hasInaccessibleIn m ec ctx) (basesOf m ec r AccessContext.unchecked))
    (MetaResult.guard (classCompleteThrows m ec r = false) ())

/-- [meta.reflection.access.queries]/9 `has_inaccessible_subobjects(r, ctx)` is
equivalent to `has_inaccessible_bases(r, ctx) || has_inaccessible_nonstatic_data_members(r, ctx)`:
the second operand is evaluated only when the first yields `false`. -/
def hasInaccessibleSubobjects (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext) :
    MetaResult Bool :=
  match hasInaccessibleBases m ec r ctx with
  | .ok true => .ok true
  | .ok false => hasInaccessibleNonstaticDataMembers m ec r ctx
  | .throwsMetaException => .throwsMetaException

theorem hasInaccessibleSubobjects_shortcut (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext)
    (h : hasInaccessibleBases m ec r ctx = .ok true) :
    hasInaccessibleSubobjects m ec r ctx = .ok true := by
  rw [hasInaccessibleSubobjects, h]

theorem hasInaccessibleSubobjects_equiv (m : Model) (ec : EvalContext) (r : Info) (ctx : AccessContext)
    (h₁ : hasInaccessibleBases m ec r ctx = .ok false)
    (h₂ : hasInaccessibleNonstaticDataMembers m ec r ctx = .ok b) :
    hasInaccessibleSubobjects m ec r ctx = .ok b := by
  rw [hasInaccessibleSubobjects, h₁, h₂]

/-! ## The example of [meta.reflection.member.queries]/5 -/

namespace MembersExample

/- Entity ids: class `B` is 1, class `S` is 2, the private nested class `S::I`
is 3, the namespace `NS` is 4. -/
def bId : EntityId := ⟨1⟩
def sId : EntityId := ⟨2⟩
def iId : EntityId := ⟨3⟩
def nsId : EntityId := ⟨4⟩

/- The six special members of `S` ([special]): default constructor, copy and
move constructors, copy and move assignment operators, and destructor. -/
def specialMembers : List Construct :=
  (List.range 6).map fun i =>
    .function ⟨10 + i⟩ (some sId) .implicitObjectMember (.unqual (.fundamental .void))

/- The member `S::m`. -/
def mMem : Construct :=
  .nonstaticDataMember "m" sId (.mk (.unqual (.fundamental .int)) (some "m") none none false .nil)

/- The private nested class `S::I`. -/
def iType : Construct := .type (.unqual (.class_ iId))

/- `int NS::m` and `static int NS::l`. -/
def nsM : Construct := .variable ⟨20⟩ none (.unqual (.fundamental .int))
def nsL : Construct := .variable ⟨21⟩ none (.unqual (.fundamental .int))

/- A declaration of `ent` in scope `s` at position `pos` of translation unit `tu`. -/
def decl (tu : Nat) (s : Scope) (pos : Nat) (ent : Construct) : Declaration :=
  { (default : Declaration) with ent := ent, hostScope := s, pos := pos, tu := tu }

/- A program with class `B`, class `S : B` with private `I` and public `m`,
and namespace `NS` with `m` (exported) and `l` (internal linkage) in TU 1.
Members are accessible
at a point iff they are public; a declaration precedes a point in the same
translation unit, and `NS::m` (exported) precedes everywhere. -/
def model : Model :=
  { (default : Model) with
    baseSpecs := fun c => if c = sId then
        [⟨.«public», false, .unqual (.class_ bId), []⟩] else []
    declarationsIn := fun s => match s with
      | .cls c => if c = sId then
          [decl 0 s 1 iType, decl 0 s 2 mMem] ++ (specialMembers.map (decl 0 s 3)) ++
            [decl 0 (.cls iId) 0 iType]
        else []
      | .ns c => if c = nsId then [decl 0 s 1 nsM, decl 0 s 2 nsL] else []
      | _ => []
    completeAt := fun _ _ => true
    memberAccessibleAt := fun M _ _ => match M.construct with
      | .type (.mk _ (.class_ c)) => c != iId
      | _ => true
    accessOf := fun M => match M.construct with
      | .type (.mk _ (.class_ c)) => if c = iId then .«private» else .«public»
      | _ => .«public»
    hasUndeducedPlaceholder := fun _ => false
    constraintsSatisfied := fun _ => true
    isProspectiveDestructor := fun _ => false
    precedes := fun d P => d.tu == P.tu || d.ent == nsM
    memberOwner := fun c => match c with
      | .type (.mk _ (.class_ c')) => if c' = iId then some sId else Construct.ownerOf? c
      | _ => Construct.ownerOf? c
    allClasses := [sId, bId, iId] }

/- A point in global scope of the first translation unit. -/
def P1 : Point := { tu := 0, pos := 100, scope := .global }

/- A point in global scope of the second translation unit. -/
def P2 : Point := { tu := 1, pos := 100, scope := .global }

/- The context `current()`: the global namespace, no designating class. -/
def ctx : AccessContext := ⟨⟨.namespace ⟨0⟩⟩, Info.null⟩

/- `members_of(^^NS, current()).size() == 1` in TU2: `NS::l` does not precede. -/
#guard membersOf model [P2] ⟨.namespace nsId⟩ ctx == .ok [⟨nsM⟩]

/- `members_of(^^S, current()).size() == 7`: six special members and `m`;
the base class is not a member and `S::I` is private. -/
#guard (membersOf model [P1] ⟨.type (.unqual (.class_ sId))⟩ ctx).map List.length == MetaResult.ok 7

/- `members_of(^^S, unchecked()).size() == 8`: `S::I` is included. -/
#guard (membersOf model [P1] ⟨.type (.unqual (.class_ sId))⟩ AccessContext.unchecked).map List.length == MetaResult.ok 8

/- `bases_of(^^S, unchecked())` contains the single base relationship `(S, B)`. -/
#guard basesOf model [P1] ⟨.type (.unqual (.class_ sId))⟩ AccessContext.unchecked == MetaResult.ok [⟨.directBaseClassRelationship sId (.unqual (.class_ bId))⟩]

/- `static_data_members_of(^^S, unchecked())` is empty; `nonstatic_data_members_of`
holds `m`. -/
#guard staticDataMembersOf model [P1] ⟨.type (.unqual (.class_ sId))⟩ AccessContext.unchecked == MetaResult.ok []
#guard nonstaticDataMembersOf model [P1] ⟨.type (.unqual (.class_ sId))⟩ AccessContext.unchecked == MetaResult.ok [⟨mMem⟩]

/- `subobjects_of` is `bases_of` followed by `nonstatic_data_members_of`. -/
#guard subobjectsOf model [P1] ⟨.type (.unqual (.class_ sId))⟩ AccessContext.unchecked == MetaResult.ok [⟨.directBaseClassRelationship sId (.unqual (.class_ bId))⟩, ⟨mMem⟩]

/- `members_of` of a non-class, non-namespace reflection throws. -/
#guard membersOf model [P1] ⟨.type (.unqual (.fundamental .int))⟩ AccessContext.unchecked == MetaResult.throwsMetaException

/- `has_inaccessible_nonstatic_data_members(^^S, current())` is false. -/
#guard hasInaccessibleNonstaticDataMembers model [P1] ⟨.type (.unqual (.class_ sId))⟩ ctx == .ok false

end MembersExample

end CppStd.Meta.Part04
