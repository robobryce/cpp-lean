import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext
import CppStd.Meta.Part04.AccessQueries
import CppStd.Meta.Part04.MemberQueries
import CppStd.Meta.Part04.Layout
import CppStd.Meta.Part04.Annotation
import CppStd.Meta.Part04.Extract
import CppStd.Meta.Part04.Substitute
import CppStd.Meta.Part04.Result

/-!
# [meta.reflection.traits] Reflection type traits
-/

namespace CppStd.Meta.Part04

open Info

/-- [meta.reflection.traits]/2: every function of the subclause throws unless
`is_type(p)` for every `info` parameter and `all_of(r, is_type)` for every
`reflection_range` parameter. -/
def traitArgsOk (args : List Info) : Bool := args.all Info.isType

/-- A call to a `consteval bool` trait function of [meta.reflection.traits]:
throws unless every argument is a type; otherwise the result of the
specialization `S` of the associated class template, or `meta::exception`
when `S::value` is not available ([meta.reflection.traits]/3). -/
def BoolTrait.query (m : Model) (t : BoolTrait) (args : List Info) : MetaResult Bool :=
  MetaResult.bind (fun _ => m.boolTrait t args) (MetaResult.guard (traitArgsOk args) ())

/-- A call to a `consteval info` transformation of [meta.reflection.traits],
with the same *Throws* rule; the result is `S::type`. -/
def InfoTrait.query (m : Model) (t : InfoTrait) (args : List Info) : MetaResult Info :=
  MetaResult.bind (fun _ => m.infoTrait t args) (MetaResult.guard (traitArgsOk args) ())

theorem BoolTrait.query_throws (m : Model) (t : BoolTrait) (args : List Info)
    (h : traitArgsOk args = false) : BoolTrait.query m t args = .throwsMetaException := by
  simp only [BoolTrait.query, h, MetaResult.guard_false, MetaResult.bind_throws]

theorem InfoTrait.query_throws (m : Model) (t : InfoTrait) (args : List Info)
    (h : traitArgsOk args = false) : InfoTrait.query m t args = .throwsMetaException := by
  simp only [InfoTrait.query, h, MetaResult.guard_false, MetaResult.bind_throws]

/-- When the arguments are types, the call is the specialization's result. -/
theorem BoolTrait.query_ok (m : Model) (t : BoolTrait) (args : List Info) (b : Bool)
    (h : traitArgsOk args = true) (hs : m.boolTrait t args = .ok b) :
    BoolTrait.query m t args = .ok b := by
  simp only [BoolTrait.query, h, MetaResult.guard_true, hs, MetaResult.bind_ok]

theorem InfoTrait.query_ok (m : Model) (t : InfoTrait) (args : List Info) (r : Info)
    (h : traitArgsOk args = true) (hs : m.infoTrait t args = .ok r) :
    InfoTrait.query m t args = .ok r := by
  simp only [InfoTrait.query, h, MetaResult.guard_true, hs, MetaResult.bind_ok]

/-- [meta.reflection.traits]/3, second bullet: when the instantiation of `S`
would have undefined behavior due to an incomplete type, the call is not a
constant subexpression; the model records this as an exception. -/
theorem BoolTrait.query_notConstant (m : Model) (t : BoolTrait) (args : List Info)
    (h : traitArgsOk args = true) (hs : m.boolTrait t args = .throwsMetaException) :
    BoolTrait.query m t args = .throwsMetaException := by
  simp only [BoolTrait.query, h, MetaResult.guard_true, hs, MetaResult.bind_ok]

/-- A type reflection is a type. -/
theorem Info.isType_type (T : QualType) : (Info.mk (.type T)).isType = true := by
  simp only [Info.isType]
  rw [Info.dealias]
  rfl
  rintro _ _ h
  cases h

/-- `is_same_type(^^T, ^^T)` holds for every type (reflexivity of [meta.rel]). -/
theorem BoolTrait.query_isSameType_refl (m : Model) (T : QualType)
    (h : m.tae ⟨.type T⟩ ⟨.type T⟩ = true)
    (hs : m.boolTrait .IsSameType [⟨.type T⟩, ⟨.type T⟩] = .ok true) :
    BoolTrait.query m .IsSameType [⟨.type T⟩, ⟨.type T⟩] = .ok true := by
  refine BoolTrait.query_ok m _ _ true ?_ hs
  simp only [traitArgsOk, List.all_cons, List.all_nil, Info.isType_type, Bool.and_true]

end CppStd.Meta.Part04
