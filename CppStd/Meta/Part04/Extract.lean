import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext
import CppStd.Meta.Part04.AccessQueries
import CppStd.Meta.Part04.MemberQueries
import CppStd.Meta.Part04.Layout
import CppStd.Meta.Part04.Annotation

/-!
# [meta.reflection.extract] Value extraction
-/

namespace CppStd.Meta.Part04

open Info

/-- The type `U` of the object or variable a reflection represents, if any. -/
def objectType? (r : Info) : Option QualType :=
  match r.construct with
  | .object _ ty _ | .variable _ _ ty | .value ty _ => some ty
  | _ => none

/-- Sets the `noexcept` specifier of a function type. -/
def setNoexceptType : CppType → CppType
  | .function r ps v cv rf _ => .function r ps v cv rf true
  | t => t

/-- Whether `F'` is `F` or `F noexcept`. -/
def sameFnIgnoringNoexcept (F F' : CppType) : Bool :=
  decide (F = F') ||
    (match F, F' with
    | .function r ps v cv rf _, .function r' ps' v' cv' rf' true =>
        decide (r = r') && decide (ps = ps') && decide (v = v') && decide (cv = cv') && decide (rf = rf')
    | _, _ => false)

/-- [meta.reflection.extract]/4: the *Throws* conditions of `extract-ref<T>(r)`:
`r` represents a variable or object of type `U`, only a qualification
conversion is needed from `U` to the reference type `T`, and a variable is
usable in constant expressions or its lifetime began within the current
evaluation. -/
def extractRefThrows (m : Model) (r : Info) (T : QualType) : Bool :=
  match r.construct with
  | .object _ U _ => !m.qualificationConvertible U T
  | .variable id _ U =>
      !(m.qualificationConvertible U T &&
        (m.usableInConstantExpressions id || m.lifetimeBeganInCurrentEvaluation r))
  | _ => true

/-- \exposid{extract-ref}<T>(r): a reference to the object, or to the object
declared or referred to by the variable. -/
def extractRef (m : Model) (r : Info) (T : QualType) : MetaResult Value :=
  MetaResult.guard (extractRefThrows m r T = false) (r.value?.getD (.integral 0))

/-- [meta.reflection.extract]/6: the *Throws* conditions of
`extract-member-or-function<T>(r)`. -/
def extractMemberOrFunctionThrows (m : Model) (r : Info) (T : QualType) : Bool :=
  match r.construct with
  | .nonstaticDataMember name C (.mk X _ none width _ _) =>
      !(width.isNone && match T.ty with
        | .memberPointer C' X' => C' = C && m.similarTypes X.ty X'.ty && m.isConvertible X.ty X'.ty
        | _ => false)
  | .function F (some C) kind Fty =>
      match kind, T.ty with
      | .implicitObjectMember, .memberPointer C' F' =>
          !(C' = C && (sameFnIgnoringNoexcept Fty.ty F'.ty ||
            sameFnIgnoringNoexcept (setNoexceptType Fty.ty) F'.ty))
      | _, _ => true
  | .function F _ kind Fty =>
      match kind, T.ty with
      | kind, .pointer F' =>
          if kind == .nonMember || kind == .staticMember || kind == .explicitObjectMember then
            !(sameFnIgnoringNoexcept Fty.ty F'.ty || sameFnIgnoringNoexcept (setNoexceptType Fty.ty) F'.ty)
          else true
      | _, _ => true
  | _ => true

/-- \exposid{extract-member-or-function}<T>(r): a pointer to the function, or
a pointer-to-member designating the member. -/
def extractMemberOrFunction (m : Model) (r : Info) (T : QualType) : MetaResult Value :=
  MetaResult.guard (extractMemberOrFunctionThrows m r T = false)
    (match r.construct with
    | .function F _ kind _ =>
        match kind with
        | .implicitObjectMember =>
            match T.ty with
            | .memberPointer C _ => .memberPointer C none
            | _ => .pointer (some F)
        | _ => .pointer (some F)
    | .nonstaticDataMember name C _ => .memberPointer C (some name)
    | _ => .integral 0)

/-- The pointee of a pointer, or the element type of an array. -/
def removeExtent (t : CppType) : CppType :=
  match t with
  | .array e _ => e.ty
  | t => t

/-- Whether a type is a pointer to a function. -/
def isFunctionPointer (t : CppType) : Bool :=
  match t with
  | .pointer p => p.ty.isFunction
  | _ => false

/-- Whether a type is a closure type; a model predicate. -/
def isClosure : CppType → Bool
  | .class_ _ => false
  | _ => false

/-- [meta.reflection.extract]/9: the *Throws* conditions of
`extract-value<T>(r)`, where `r` represents a value of type `U`. -/
def extractValueThrows (m : Model) (r : Info) (T : CppType) : Bool :=
  match r.construct with
  | .value U v =>
      if U.ty.isPointer then
        !(m.similarTypes U.ty T || (isFunctionPointer U.ty && isFunctionPointer T) &&
          m.isConvertible U.ty T)
      else if U.ty.isArray then
        !(T.isPointer && m.similarTypes (removeExtent U.ty) T && m.valueConvertible U.ty v T)
      else if isClosure U.ty then
        !(isFunctionPointer T && m.valueConvertible U.ty v T)
      else
        !(U.removeCV = (QualType.unqual T).removeCV)
  | _ => true

/-- \exposid{extract-value}<T>(r): `static_cast<T>([:r:])`. The model supplies
the converted value. -/
def extractValue (m : Model) (r : Info) (T : CppType) : MetaResult Value :=
  MetaResult.guard (extractValueThrows m r T = false) (r.value?.getD (.integral 0))

/-- [meta.reflection.extract]/10: `extract<T>(r)` dispatches on `T` and `r`. -/
def extractThrows (m : Model) (r : Info) (T : QualType) : Bool :=
  if T.ty.isReference then extractRefThrows m r T
  else if r.isNonstaticDataMember || r.isFunction then extractMemberOrFunctionThrows m r T.removeCV
  else match r.value? with
    | some _ => false
    | none => true

/-- `template<class T> consteval T extract(info r);` -/
def extract (m : Model) (r : Info) (T : QualType) : MetaResult Value :=
  if T.ty.isReference then extractRef m r T
  else if r.isNonstaticDataMember || r.isFunction then extractMemberOrFunction m r T.removeCV
  else extractValue m r T.removeCV.ty

theorem extract_ref (m : Model) (r : Info) (T : QualType) (h : T.ty.isReference = true) :
    extract m r T = extractRef m r T := by
  simp [extract, h]

theorem extract_member (m : Model) (r : Info) (T : QualType)
    (h : T.ty.isReference = false) (hm : r.isNonstaticDataMember || r.isFunction = true) :
    extract m r T = extractMemberOrFunction m r T.removeCV := by
  have hm' : r.isNonstaticDataMember = true ∨ r.isFunction = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hm; exact hm
  simp only [extract, h, Bool.false_eq_true, ite_false, Bool.or_eq_true, hm', if_true]

theorem extract_value (m : Model) (r : Info) (T : QualType)
    (h : T.ty.isReference = false) (hm : r.isNonstaticDataMember = false) (hf : r.isFunction = false) :
    extract m r T = extractValue m r T.removeCV.ty := by
  simp only [extract, h, Bool.false_eq_true, ite_false, hm, hf, Bool.false_or, if_false]

end CppStd.Meta.Part04
