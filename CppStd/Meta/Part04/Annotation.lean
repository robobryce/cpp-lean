import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext
import CppStd.Meta.Part04.AccessQueries
import CppStd.Meta.Part04.MemberQueries
import CppStd.Meta.Part04.Layout

/-!
# [meta.reflection.annotation] Annotation reflection
-/

namespace CppStd.Meta.Part04

open Info

/-- [meta.reflection.annotation]/3: `annotations_of(item)` throws unless `item`
represents a type, type alias, variable, function, function parameter,
namespace, enumerator, direct base class relationship, or non-static data
member. -/
def annotationsOfThrows (r : Info) : Bool :=
  match r.construct with
  | .type _ | .typeAlias _ _ | .variable _ _ _ | .function _ _ _ _ | .functionParameter _ _
  | .namespace _ | .enumerator _ _ | .directBaseClassRelationship _ _
  | .nonstaticDataMember _ _ _ => false
  | _ => true

/-- [meta.reflection.annotation]/1: the declarations `S(F)` of a function `F`:
the declarations of `F` or of a templated function of which `F` is a
specialization, ignoring explicit instantiations. -/
def declarationsOfFunction (m : Model) (F : Construct) : List Declaration :=
  (m.declarationsOf F).filter fun d => !d.isExplicitInstantiation

/-- [meta.reflection.annotation]/2: the declarations whose annotations apply
to `item`. -/
def annotationDeclarations (m : Model) (item : Info) : List Declaration :=
  match item.construct with
  | .functionParameter F _ =>
      (declarationsOfFunction m (Construct.function F none .nonMember (.unqual (.fundamental .void)))).filter fun d =>
        d.ent.entityId? = some F
  | .function F _ _ _ =>
      (declarationsOfFunction m item.construct).filter fun d => d.ent.entityId? = some F
  | _ => m.declarationsOf item.construct

/-- The annotations of a declaration applying to `item`. -/
def annotationsOfDecl (m : Model) (item : Info) (d : Declaration) : List Info :=
  match item.construct with
  | .functionParameter _ i =>
      match (m.parameterAnnotations d)[i]? with
      | some (some anns) => anns.toList
      | _ => []
  | _ => d.annotations

/-- The base-specifier of `D` corresponding to a direct base class
relationship `(D, B)` ([meta.reflection.annotation]/2). -/
def baseSpecOf (m : Model) (D : EntityId) (B : QualType) : Option BaseSpec :=
  (m.baseSpecs D).find? fun s => s.base = B

/-- [meta.reflection.annotation]/2: the annotations applying to `item` whose
declarations are reachable from the evaluation context. -/
def annotationsOfBody (m : Model) (ec : EvalContext) (item : Info) : List Info :=
  if item.isDirectBaseClassRelationship then
    match item.construct with
    | .directBaseClassRelationship D B =>
        match baseSpecOf m D B with
        | some s => s.annotations
        | none => []
    | _ => []
  else
    ((annotationDeclarations m item).filter fun d => m.reachableFromContext ec d).flatMap
      (annotationsOfDecl m item)

/-- `consteval vector<info> annotations_of(info item);` -/
def annotationsOf (m : Model) (ec : EvalContext) (item : Info) : MetaResult (List Info) :=
  MetaResult.guard (annotationsOfThrows item = false) (annotationsOfBody m ec item)

theorem annotationsOf_ok (m : Model) (ec : EvalContext) (item : Info)
    (h : annotationsOfThrows item = false) :
    annotationsOf m ec item = .ok (annotationsOfBody m ec item) := by
  simp [annotationsOf, h, MetaResult.guard_true]

theorem annotationsOf_throws (m : Model) (ec : EvalContext) (item : Info)
    (h : annotationsOfThrows item = true) : annotationsOf m ec item = .throwsMetaException := by
  simp [annotationsOf, h, MetaResult.guard_false]

/-- Every annotation of a non-base-relationship item comes from a reachable
declaration of the item. -/
theorem mem_annotationsOfBody (m : Model) (ec : EvalContext) (item : Info)
    (h : ¬ item.isDirectBaseClassRelationship) (R : Info)
    (hR : R ∈ annotationsOfBody m ec item) :
    ∃ d, d ∈ annotationDeclarations m item ∧ m.reachableFromContext ec d ∧
      R ∈ annotationsOfDecl m item d := by
  simp only [annotationsOfBody] at hR
  rw [show item.isDirectBaseClassRelationship = false from Bool.eq_false_iff.mpr h] at hR
  simp only [Bool.false_eq_true, if_false] at hR
  rw [List.mem_flatMap] at hR
  rcases hR with ⟨d, hd, hR'⟩
  rw [List.mem_filter] at hd
  exact ⟨d, hd.1, by simpa using hd.2, hR'⟩

/-- Concatenating the results of `f` over a list split at two elements. -/
theorem List.flatMap_split (f : α → List β) (l₁ l₂ l₃ : List α) (d d' : α) :
    (l₁ ++ d :: l₂ ++ d' :: l₃).flatMap f =
      (l₁.flatMap f) ++ f d ++ (l₂.flatMap f) ++ f d' ++ (l₃.flatMap f) := by
  induction l₁ with
  | nil => simp
  | cons x xs _ih => simp [List.append_assoc]

/-- The order of annotations follows the order of declarations
([meta.reflection.annotation]/2): if a declaration `d` appears before a
declaration `d'` among the reachable declarations, then the annotations of `d`
form a block of `annotations_of(item)` preceding the block of the annotations
of `d'`. -/
theorem annotationsOfBody_order (m : Model) (ec : EvalContext) (item : Info)
    (h : ¬ item.isDirectBaseClassRelationship) (l₁ l₂ l₃ : List Declaration) (d d' : Declaration)
    (hsplit : (annotationDeclarations m item).filter (fun d => m.reachableFromContext ec d) =
      l₁ ++ d :: l₂ ++ d' :: l₃) :
    ∃ p q s, annotationsOfBody m ec item = p ++ annotationsOfDecl m item d ++ q ++
      annotationsOfDecl m item d' ++ s := by
  refine ⟨l₁.flatMap (annotationsOfDecl m item), l₂.flatMap (annotationsOfDecl m item),
    l₃.flatMap (annotationsOfDecl m item), ?_⟩
  simp only [annotationsOfBody]
  rw [show item.isDirectBaseClassRelationship = false from Bool.eq_false_iff.mpr h]
  simp only [Bool.false_eq_true, if_false]
  rw [hsplit]
  exact List.flatMap_split _ _ _ _ _ _

/-- In the situation above, the annotations of `d` all appear before the
annotations of `d'`: `annotations_of(item)` splits into an initial part
containing every annotation of `d` and a final part containing every annotation
of `d'`. -/
theorem annotationsOfBody_order' (m : Model) (ec : EvalContext) (item : Info)
    (h : ¬ item.isDirectBaseClassRelationship) (l₁ l₂ l₃ : List Declaration) (d d' : Declaration)
    (hsplit : (annotationDeclarations m item).filter (fun d => m.reachableFromContext ec d) =
      l₁ ++ d :: l₂ ++ d' :: l₃) :
    ∃ u v, annotationsOfBody m ec item = u ++ v ∧
      (∀ R ∈ annotationsOfDecl m item d, R ∈ u) ∧
      (∀ R' ∈ annotationsOfDecl m item d', R' ∈ v) := by
  obtain ⟨p, q, s, hdecomp⟩ := annotationsOfBody_order m ec item h l₁ l₂ l₃ d d' hsplit
  have heq : annotationsOfBody m ec item =
      (p ++ annotationsOfDecl m item d ++ q) ++ (annotationsOfDecl m item d' ++ s) := by
    rw [hdecomp]
    simp only [List.append_assoc]
  refine ⟨p ++ annotationsOfDecl m item d ++ q, annotationsOfDecl m item d' ++ s, ?_, ?_, ?_⟩
  · exact heq
  · intro R hR
    simp only [List.mem_append]
    exact Or.inl (Or.inr hR)
  · intro R' hR'
    exact List.mem_append_left _ hR'

/-- [meta.reflection.annotation]/5: `annotations_of_with_type(item, type)`
throws unless `annotations_of(item)` does not throw, `dealias(type)` represents
a type and `is_complete_type(type)` is `true`. -/
def annotationsOfWithTypeThrows (m : Model) (ec : EvalContext) (item : Info) (type : Info) : Bool :=
  annotationsOfThrows item || !(dealias type).isType || !m.isCompleteType ec type

/-- `consteval vector<info> annotations_of_with_type(info item, info type);`:
the elements `e` of `annotations_of(item)` with
`remove_const(type_of(e)) == remove_const(type)`. -/
def annotationsOfWithType (m : Model) (ec : EvalContext) (item : Info) (type : Info) :
    MetaResult (List Info) :=
  MetaResult.guard (annotationsOfWithTypeThrows m ec item type = false)
    ((annotationsOfBody m ec item).filter fun e =>
      (typeOf e).dealias.construct = (dealias type).construct)

theorem annotationsOfWithType_ok (m : Model) (ec : EvalContext) (item : Info) (type : Info)
    (h : annotationsOfWithTypeThrows m ec item type = false) :
    annotationsOfWithType m ec item type = .ok
      ((annotationsOfBody m ec item).filter fun e =>
        (typeOf e).dealias.construct = (dealias type).construct) := by
  simp [annotationsOfWithType, h, MetaResult.guard_true]

theorem annotationsOfWithType_throws (m : Model) (ec : EvalContext) (item : Info) (type : Info)
    (h : annotationsOfWithTypeThrows m ec item type = true) :
    annotationsOfWithType m ec item type = .throwsMetaException := by
  simp [annotationsOfWithType, h, MetaResult.guard_false]

/-- Every element of `annotations_of_with_type` is an annotation of `item`. -/
theorem mem_annotationsOfWithType (m : Model) (ec : EvalContext) (item : Info) (type : Info)
    (e : Info) (he : e ∈ (annotationsOfBody m ec item).filter fun e =>
      (typeOf e).dealias.construct = (dealias type).construct) :
    e ∈ annotationsOfBody m ec item := (List.mem_filter.mp he).1

/-! ## The example of [meta.reflection.annotation]/4 -/

namespace AnnotationExample

/- `void g()` is declared with `[[=2, =3]]` and again with `[[=4]]`. -/
def gId : EntityId := ⟨7⟩
def gDecl (pos : Nat) (anns : List Info) : Declaration :=
  { (default : Declaration) with ent := .function gId none .nonMember (.unqual (.fundamental .void)), pos := pos, annotations := anns }
def ann (n : Nat) : Info := ⟨.annotation n none (.value (.unqual (.fundamental .int)) (.integral n))⟩

def model : Model :=
  { (default : Model) with
    declarationsOf := fun c => match c with
      | .function id none .nonMember _ => if id = gId then [gDecl 1 [ann 2, ann 3], gDecl 2 [ann 4]] else []
      | _ => []
    reachable := fun _ _ => true }

/-- A point after the declarations of `g`. -/
def P : Point := { tu := 0, pos := 10, scope := .global }

/- `annotations_of(^^g).size() == 3`. -/
#guard (annotationsOf model [P] ⟨.function gId none .nonMember (.unqual (.fundamental .void))⟩).map List.length == .ok 3

/- `extract<int>(annotations_of(^^g)[1]) == 3` and `[2] == 4`. -/
#guard (annotationsOf model [P] ⟨.function gId none .nonMember (.unqual (.fundamental .void))⟩).map
    (fun l => [l[1]!.underlyingConstant, l[2]!.underlyingConstant])
  == .ok [⟨.value (.unqual (.fundamental .int)) (.integral 3)⟩, ⟨.value (.unqual (.fundamental .int)) (.integral 4)⟩]

end AnnotationExample

end CppStd.Meta.Part04
