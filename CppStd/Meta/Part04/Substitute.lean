import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext
import CppStd.Meta.Part04.AccessQueries
import CppStd.Meta.Part04.MemberQueries
import CppStd.Meta.Part04.Layout
import CppStd.Meta.Part04.Annotation
import CppStd.Meta.Part04.Extract

/-!
# [meta.reflection.substitute] Reflection substitution
-/

namespace CppStd.Meta.Part04

open Info

/-- [meta.reflection.substitute]/1: `TARG-SPLICE(x)` is `template [:x:]` for a
template, `typename [:x:]` for a type, and `([:x:])` otherwise. -/
inductive TargSplice (x : Info) where
  /-- `template [: x :]` when `is_template(x)`. -/
  | template (h : x.isTemplate = true)
  /-- `typename [: x :]` when `is_type(x)` and not a template. -/
  | type (h : x.isType = true) (hnt : x.isTemplate = false)
  /-- `([: x :])` otherwise. -/
  | value

/-- `TARG-SPLICE(x)` is determined by `x`. -/
def targSplice (x : Info) : TargSplice x :=
  if h : x.isTemplate = true then .template h
  else if h' : x.isType = true then .type h' (by simpa using h) else .value

/-- The `reflection_range` concept: a range whose values and references are
`info`. -/
structure ReflectionRange (R : Type) where
  /-- The reflections held by the elements, in order. -/
  elements : List Info
  [inst : Inhabited R]

/-- [meta.reflection.substitute]/3: `can_substitute(templ, arguments)` throws
unless `templ` represents a template and every reflection in `arguments`
represents a construct usable as a template argument. -/
def canSubstituteThrows (m : Model) (templ : Info) (args : List Info) : Bool :=
  !templ.isTemplate || !(args.all fun a => m.usableAsTemplateArgument a.construct)

/-- [meta.reflection.substitute]/2: `true` if `Z<TARG-SPLICE(Args)...>` is a
valid template-id that does not name a function with an undeduced placeholder
type. -/
def canSubstituteBody (m : Model) (templ : Info) (args : List Info) : Bool :=
  match templ.construct with
  | .template Z _ => m.templateIdValid Z args
  | _ => false

/-- `consteval bool can_substitute(info templ, R&& arguments);` -/
def canSubstitute (m : Model) (templ : Info) (args : List Info) : MetaResult Bool :=
  MetaResult.guard (canSubstituteThrows m templ args = false) (canSubstituteBody m templ args)

theorem canSubstitute_ok (m : Model) (templ : Info) (args : List Info)
    (h : canSubstituteThrows m templ args = false) :
    canSubstitute m templ args = .ok (canSubstituteBody m templ args) := by
  simp [canSubstitute, h, MetaResult.guard_true]

theorem canSubstitute_throws (m : Model) (templ : Info) (args : List Info)
    (h : canSubstituteThrows m templ args = true) :
    canSubstitute m templ args = .throwsMetaException := by
  simp [canSubstitute, h, MetaResult.guard_false]

/-- [meta.reflection.substitute]/6: `substitute(templ, arguments)` throws unless
`can_substitute(templ, arguments)` is `true`. -/
def substituteThrows (m : Model) (templ : Info) (args : List Info) : Bool :=
  canSubstituteThrows m templ args || !canSubstituteBody m templ args

/-- `consteval info substitute(info templ, R&& arguments);` returns
`^^Z<TARG-SPLICE(Args)...>`. -/
def substitute (m : Model) (templ : Info) (args : List Info) : MetaResult Info :=
  MetaResult.guard (substituteThrows m templ args = false)
    (match templ.construct with
    | .template Z _ => (m.instantiate templ args).getD .null
    | _ => .null)

theorem substitute_ok (m : Model) (templ : Info) (args : List Info) (R : Info) (Z : EntityId)
    (ht : templ.construct = .template Z .functionTemplate) (inst : m.instantiate templ args = some R)
    (h : canSubstituteThrows m templ args = false) (hv : m.templateIdValid Z args = true) :
    substitute m templ args = .ok R := by
  simp [substitute, substituteThrows, canSubstituteBody, h, hv, ht, inst, MetaResult.guard_true]

theorem substitute_throws (m : Model) (templ : Info) (args : List Info)
    (h : canSubstituteThrows m templ args = true) :
    substitute m templ args = .throwsMetaException := by
  simp [substitute, substituteThrows, h, MetaResult.guard_false]

/-- `substitute` never yields a value when `can_substitute` is `false`. -/
theorem substitute_of_not_canSubstitute (m : Model) (templ : Info) (args : List Info)
    (h : canSubstituteThrows m templ args = false) (hv : canSubstituteBody m templ args = false) :
    substitute m templ args = .throwsMetaException := by
  simp [substitute, substituteThrows, h, hv, MetaResult.guard_false]

/-! ## The example of [meta.reflection.substitute]/9 -/

namespace SubstituteExample

/- `integral_constant<unsigned, 2>` is produced by substituting `^^unsigned`
and `reflect_constant(2)` into `^^integral_constant`. -/
def icId : EntityId := ⟨30⟩

def model : Model :=
  { (default : Model) with
    usableAsTemplateArgument := fun _ => true
    templateIdValid := fun Z args => Z = icId && args.length = 2
    instantiate := fun _ args => some ⟨.templateId icId (.template icId .classTemplate) (InfoList.ofList args)⟩ }

/- `to_integral_constant(2)` represents the type `integral_constant<unsigned, 2>`. -/
#guard substitute model ⟨.template icId .classTemplate⟩
    [⟨.type (.unqual (.fundamental .unsignedInt))⟩, ⟨.value (.unqual (.fundamental .unsignedInt)) (.integral 2)⟩]
  == .ok (⟨.templateId icId (.template icId .classTemplate)
      (InfoList.ofList [⟨.type (.unqual (.fundamental .unsignedInt))⟩,
        ⟨.value (.unqual (.fundamental .unsignedInt)) (.integral 2)⟩])⟩ : Info)

/- `substitute(^^fn1, {^^int})` throws when `fn1<int>` has an undeduced
placeholder return type (`can_substitute` is `false`). -/
#guard substitute { model with templateIdValid := fun _ _ => false }
    ⟨.template ⟨31⟩ .functionTemplate⟩ [⟨.type (.unqual (.fundamental .int))⟩] == .throwsMetaException

end SubstituteExample

end CppStd.Meta.Part04
