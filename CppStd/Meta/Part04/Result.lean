import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext
import CppStd.Meta.Part04.AccessQueries
import CppStd.Meta.Part04.MemberQueries
import CppStd.Meta.Part04.Layout
import CppStd.Meta.Part04.Annotation
import CppStd.Meta.Part04.Extract
import CppStd.Meta.Part04.Substitute

/-!
# [meta.reflection.result] Expression result reflection
-/

namespace CppStd.Meta.Part04

open Info

/-- [meta.reflection.result]/2: the Mandates of `reflect_constant<T>(expr)`:
`T` is copy-constructible and a cv-unqualified structural type that is not a
reference type. -/
def reflectConstantMandates (m : Model) (T : QualType) : Bool :=
  m.isCopyConstructible T && !T.cv.const && !T.cv.volatile && m.isStructuralType T && !T.ty.isReference

/-- [meta.reflection.result]/3: `V` is an object template-argument-equivalent
to the value of `expr` for a class type `T`, and the value of `expr` otherwise. -/
def reflectConstantValue (m : Model) (T : QualType) (v : Value) : Value :=
  match T with
  | .mk _ (.class_ _) => m.taEquivalentObject v
  | _ => v

/-- [meta.reflection.result]/5: `reflect_constant<T>(expr)` returns
`template_arguments_of(^^TCls<V>)[0]`: a reflection of an object for class
types, of a value otherwise. -/
def reflectConstantBody (m : Model) (T : QualType) (v : Value) : Info :=
  match T with
  | .mk _ (.class_ _) => ⟨.object ⟨0⟩ T (reflectConstantValue m T v)⟩
  | _ => ⟨.value T (reflectConstantValue m T v)⟩

/-- [meta.reflection.result]/6: throws unless `TCls<V>` would be valid. -/
def reflectConstantThrows (m : Model) (T : QualType) (v : Value) : Bool :=
  !m.templateIdValid ⟨0⟩ [reflectConstantBody m T v]

/-- `template<class T> consteval info reflect_constant(T expr);` -/
def reflectConstant (m : Model) (T : QualType) (v : Value) : MetaResult Info :=
  MetaResult.guard (reflectConstantThrows m T v = false) (reflectConstantBody m T v)

theorem reflectConstant_ok (m : Model) (T : QualType) (v : Value)
    (h : m.templateIdValid ⟨0⟩ [reflectConstantBody m T v] = true) :
    reflectConstant m T v = .ok (reflectConstantBody m T v) := by
  simp [reflectConstant, reflectConstantThrows, h, MetaResult.guard_true]

theorem reflectConstant_class (m : Model) (c : EntityId) (v : Value)
    (h : m.templateIdValid ⟨0⟩ [⟨.object ⟨0⟩ (.unqual (.class_ c)) (m.taEquivalentObject v)⟩] = true) :
    reflectConstant m (.unqual (.class_ c)) v
      = .ok ⟨.object ⟨0⟩ (.unqual (.class_ c)) (m.taEquivalentObject v)⟩ := by
  have hb : reflectConstantBody m (.unqual (.class_ c)) v
      = ⟨.object ⟨0⟩ (.unqual (.class_ c)) (m.taEquivalentObject v)⟩ := rfl
  simp [reflectConstant, reflectConstantThrows, hb, h, MetaResult.guard_true]

theorem reflectConstant_value (m : Model) (cv : CV) (t : CppType) (ht : ¬ t.isClass) (v : Value)
    (h : m.templateIdValid ⟨0⟩ [⟨.value (.mk cv t) v⟩] = true) :
    reflectConstant m (.mk cv t) v = .ok ⟨.value (.mk cv t) v⟩ := by
  have hb : reflectConstantBody m (.mk cv t) v = ⟨.value (.mk cv t) v⟩ := by
    cases t with
    | class_ c => exact absurd rfl ht
    | _ => rfl
  simp [reflectConstant, reflectConstantThrows, hb, h, MetaResult.guard_true]

/-- [meta.reflection.result]/9: `reflect_object<T>(expr)` throws if the
object is not suitable as a constant template argument of type `T&`. -/
def reflectObjectThrows (m : Model) (T : QualType) (id : EntityId) : Bool :=
  !m.suitableConstantTemplateArgument (.unqual (.reference .lvalue T)) ⟨.object id T (.integral 0)⟩

/-- `template<class T> consteval info reflect_object(T& expr);`: a reflection of
the object designated by `expr`. -/
def reflectObject (m : Model) (T : QualType) (id : EntityId) (v : Value) : MetaResult Info :=
  MetaResult.guard (reflectObjectThrows m T id = false) ⟨.object id T v⟩

/-- `reflect_object` yields a reflection of the object designated by `expr`. -/
theorem reflectObject_ok (m : Model) (T : QualType) (id : EntityId) (v : Value)
    (h : m.suitableConstantTemplateArgument (.unqual (.reference .lvalue T)) ⟨.object id T (.integral 0)⟩ = true) :
    reflectObject m T id v = .ok ⟨.object id T v⟩ := by
  simp [reflectObject, reflectObjectThrows, h, MetaResult.guard_true]

/-- [meta.reflection.result]/12: `reflect_function<T>(fn)` throws if the
function is not suitable as a constant template argument of type `T&`. -/
def reflectFunctionThrows (m : Model) (T : QualType) (F : EntityId) : Bool :=
  !m.suitableConstantTemplateArgument (.unqual (.reference .lvalue T)) ⟨.function F none .nonMember T⟩

/- `template<class T> consteval info reflect_function(T& fn);`: a reflection of
the function designated by `fn`. -/
def reflectFunction (m : Model) (T : QualType) (F : EntityId) : MetaResult Info :=
  MetaResult.guard (reflectFunctionThrows m T F = false) ⟨.function F none .nonMember T⟩

theorem reflectFunction_ok (m : Model) (T : QualType) (F : EntityId)
    (h : m.suitableConstantTemplateArgument (.unqual (.reference .lvalue T)) ⟨.function F none .nonMember T⟩ = true) :
    reflectFunction m T F = .ok ⟨.function F none .nonMember T⟩ := by
  simp [reflectFunction, reflectFunctionThrows, h, MetaResult.guard_true]

/-! ## The example of [meta.reflection.result]/7 -/

namespace ResultExample

/- A model in which every `TCls<V>` is valid and class values are kept. -/
def model : Model :=
  { (default : Model) with
    templateIdValid := fun _ _ => true
    isStructuralType := fun _ => true
    isCopyConstructible := fun _ => true }

/- `reflect_constant(42)` is a reflection of a value. -/
#guard reflectConstant model (.unqual (.fundamental .int)) (.integral 42)
  == .ok ⟨.value (.unqual (.fundamental .int)) (.integral 42)⟩

/- `reflect_constant(N{42})` is a reflection of an object. -/
#guard reflectConstant model (.unqual (.class_ ⟨5⟩)) (.integral 42)
  == .ok ⟨.object ⟨0⟩ (.unqual (.class_ ⟨5⟩)) (.integral 42)⟩

end ResultExample

end CppStd.Meta.Part04
