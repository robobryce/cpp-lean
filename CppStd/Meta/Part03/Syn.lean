import CppStd.Meta.Part03.Exception

/-!
# [meta.syn] and [meta.string.literal]

General rules for the header `<meta>` and the function `is_string_literal`.
-/

namespace CppStd.Meta.Part03

/-! ## [meta.syn]/1: designated addressable functions -/

/-- The functions specified in `<meta>`: `stdFunctions` are those in
namespace `std` and `metaFunctions` those in namespace `std::meta`, each a
function entity of the program. -/
structure Header where
  stdFunctions : List EntityId := []
  metaFunctions : List EntityId := []
  /-- The functions of [meta.reflection.scope] (`current_function`,
  `current_class`, `current_namespace`): specified in this header but not
  addressable ([meta.reflection.scope]/2). -/
  scopeFunctions : List EntityId := []
  /-- The scope functions are specified in namespace `std::meta`. -/
  scopeFunctions_mem : ∀ id ∈ scopeFunctions, id ∈ metaFunctions
  /-- The scope functions are not in namespace `std`. -/
  scopeFunctions_not_std : ∀ id ∈ scopeFunctions, id ∉ stdFunctions

instance : Inhabited Header := ⟨⟨[], [], [], by simp, by simp⟩⟩

/-- [meta.syn]/1: unless otherwise specified, each function, and each
specialization of any function template, specified in this header is a
designated addressable function ([namespace.std]); the functions of
[meta.reflection.scope] are the exception. -/
def Header.isAddressable (H : Header) (id : EntityId) : Bool :=
  (id ∈ H.stdFunctions || id ∈ H.metaFunctions) && !(id ∈ H.scopeFunctions)

/-- [namespace.std]: unless `F` is designated an addressable function, it is
unspecified if or how a reflection value designating the associated entity
can be formed. -/
def Header.reflectionFormable (H : Header) (id : EntityId) : BehaviorClass :=
  if H.isAddressable id then .defined else .unspecified

theorem Header.std_not_scope (H : Header) (id : EntityId) (h : id ∈ H.stdFunctions) :
    id ∉ H.scopeFunctions := fun h₂ => H.scopeFunctions_not_std id h₂ h

/-- Every function of namespace `std` specified in the header is addressable. -/
theorem Header.isAddressable_std (H : Header) (id : EntityId) (h : id ∈ H.stdFunctions) :
    H.isAddressable id = true := by
  simp only [Header.isAddressable, h, H.std_not_scope id h]
  simp

/-- A function of `std::meta` other than the scope functions is addressable. -/
theorem Header.isAddressable_meta (H : Header) (id : EntityId)
    (h : id ∈ H.metaFunctions) (h₂ : id ∉ H.scopeFunctions) : H.isAddressable id = true := by
  simp only [Header.isAddressable, h, h₂]
  simp

/-- [meta.reflection.scope]/2: none of the functions of that subclause is an
addressable function, so forming their reflection is unspecified. -/
theorem Header.reflectionFormable_scope (H : Header) (id : EntityId) (h : id ∈ H.scopeFunctions) :
    H.reflectionFormable id = .unspecified := by
  simp only [Header.reflectionFormable, Header.isAddressable, h]
  simp

theorem Header.reflectionFormable_std (H : Header) (id : EntityId) (h : id ∈ H.stdFunctions) :
    H.reflectionFormable id = .defined := by
  simp only [Header.reflectionFormable, H.isAddressable_std id h, ite_true]

/-! ## [meta.syn]/4: implicit instantiation -/

/-- The template and arguments of the class specialization that `r`
represents, when the template's definition is reachable from the evaluation
context. -/
def Program.classSpecialization? (_P : Program) (C : EvalContext) (r : Reflection) :
    Option (EntityId × List TemplateArg) :=
  match r with
  | .specialization templ args =>
      if C.reachableEntity templ then some (templ, args) else none
  | _ => none

/-- [meta.syn]/4: for functions whose semantics depend on completeness, a
specialization of a templated class with a reachable definition is
implicitly instantiated; the evaluation context then records the
specialization as complete. -/
def EvalContext.instantiate (C : EvalContext) (P : Program) (r : Reflection) : EvalContext :=
  match P.classSpecialization? C r with
  | some s => { C with completeSpecializations := s :: C.completeSpecializations }
  | none => C

theorem EvalContext.instantiate_specialization (C : EvalContext) (_P : Program)
    (templ : EntityId) (args : List TemplateArg) (h : C.reachableEntity templ = true) :
    (C.instantiate P (.specialization templ args)).completeSpecializations =
      (templ, args) :: C.completeSpecializations := by
  simp only [EvalContext.instantiate, Program.classSpecialization?, h, ite_true]

/-- A reflection that is not a reachable class specialization instantiates
nothing. -/
theorem EvalContext.instantiate_other (C : EvalContext) (_P : Program) (r : Reflection)
    (h : P.classSpecialization? C r = none) : C.instantiate P r = C := by
  simp only [EvalContext.instantiate, h]

/-- Example of [meta.syn]/4: `size_of(^^X<int>)` instantiates `X<int>`. -/
example (C : EvalContext) (P : Program) (X : EntityId) (h : C.reachableEntity X = true) :
    (C.instantiate P (.specialization X [.type_ (QualType.unqual (CppType.fundamental .int))])).completeSpecializations.length
      = C.completeSpecializations.length + 1 := by
  rw [EvalContext.instantiate_specialization C P X _ h]; simp

/-! ## [meta.string.literal] `is_string_literal` -/

/-- An object that a pointer passed to `is_string_literal` may point into. -/
structure MemObject where
  /-- Identity. -/
  id : Nat
  /-- Whether it is a string literal object ([lex.string]). -/
  isStringLiteralObject : Bool
  /-- Its size in `CharT` units. -/
  size : Nat
  deriving Repr, DecidableEq, Inhabited

/-- What such a pointer points to: an unspecified object ([expr.const.core]),
or a subobject at `offset` of the object `o`. -/
inductive Pointee where
  /-- An unspecified object. -/
  | unspecified
  /-- A subobject at `offset` of the object `o`. -/
  | subobject (o : MemObject) (offset : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [meta.string.literal]/1: `is_string_literal(p)`. `false` if `p` points to
an unspecified object; otherwise `true` iff `p` points to a subobject of a
string literal object (an offset strictly inside it); otherwise `false`. -/
def isStringLiteral (p : Pointee) : Bool :=
  match p with
  | .unspecified => false
  | .subobject o offset => o.isStringLiteralObject && offset < o.size

theorem isStringLiteral_unspecified : isStringLiteral .unspecified = false := rfl

/-- Pointing inside a string literal object yields `true`, at any offset
strictly inside it. -/
theorem isStringLiteral_inLiteral (o : MemObject) (h : o.isStringLiteralObject = true)
    (offset : Nat) (h₂ : offset < o.size) :
    isStringLiteral (.subobject o offset) = true := by
  simp [isStringLiteral, h, h₂]

/-- Pointing past the end of a string literal object yields `false`. -/
theorem isStringLiteral_pastEnd (o : MemObject) (offset : Nat) (h : o.size ≤ offset) :
    isStringLiteral (.subobject o offset) = false := by
  simp only [isStringLiteral, Bool.and_eq_false_iff]
  simp [Nat.not_lt.mpr h]

/-- Pointing into an object that is not a string literal yields `false`. -/
theorem isStringLiteral_ordinary (o : MemObject) (h : o.isStringLiteralObject = false)
    (offset : Nat) : isStringLiteral (.subobject o offset) = false := by
  simp only [isStringLiteral, h, Bool.false_and]

/-- The five overloads of `is_string_literal` (for `char`, `wchar_t`,
`char8_t`, `char16_t`, `char32_t`) have identical semantics. -/
def isStringLiteralFor (CharT : Fundamental) (_ : CharT.isCharacter = true) (p : Pointee) : Bool :=
  isStringLiteral p

theorem isStringLiteralFor_indep (CharT₁ CharT₂ : Fundamental) (h₁ : CharT₁.isCharacter = true)
    (h₂ : CharT₂.isCharacter = true) (p : Pointee) :
    isStringLiteralFor CharT₁ h₁ p = isStringLiteralFor CharT₂ h₂ p := rfl

/-- The result is independent of the character type, for each of the five
overloads. -/
example : isStringLiteralFor .char (by decide) (.subobject ⟨0, true, 3⟩ 2) = true := by
  simp only [isStringLiteralFor, isStringLiteral]; decide

example : isStringLiteralFor .char8T (by decide) (.subobject ⟨0, true, 3⟩ 3) = false := by
  simp only [isStringLiteralFor, isStringLiteral]; decide

example : isStringLiteralFor .wcharT (by decide) .unspecified = false := rfl

/-! ## [meta.syn]/5: string views returned by this header -/

/-- The objects that back the elements of a `string_view` returned by the
functions of this clause: each element of `V.data() + [0, V.size())` is an
object with static storage duration, usable in constant expressions, and
potentially non-unique ([intro.object]). -/
def StringView.elementObject (v : StringView) (charTy : QualType) (i : Nat) : Object where
  id := (v.elements.take i).length
  ty := charTy
  storage := .static
  usableInConstExpr := true
  potentiallyNonUnique := true

theorem StringView.elementObject_static (v : StringView) (charTy : QualType) (i : Nat) :
    (v.elementObject charTy i).storage = .static := rfl

theorem StringView.elementObject_usable (v : StringView) (charTy : QualType) (i : Nat) :
    (v.elementObject charTy i).usableInConstExpr = true := rfl

theorem StringView.elementObject_nonUnique (v : StringView) (charTy : QualType) (i : Nat) :
    (v.elementObject charTy i).potentiallyNonUnique = true := rfl

/-- [temp.arg.nontype]: a constant template argument of pointer type is
suitable only if the object it points to is not potentially non-unique
([meta.syn]/5). -/
def suitablePointerTemplateArgument (target : Object) : Bool := !target.potentiallyNonUnique

/-- "A pointer to such an element is not suitable for use as a template
argument for a constant template parameter of pointer type." -/
theorem StringView.elementObject_notSuitable (v : StringView) (charTy : QualType) (i : Nat) :
    suitablePointerTemplateArgument (v.elementObject charTy i) = false := by
  simp only [suitablePointerTemplateArgument, StringView.elementObject_nonUnique, Bool.not_true]

end CppStd.Meta.Part03
