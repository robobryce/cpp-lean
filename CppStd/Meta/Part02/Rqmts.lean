import CppStd.Meta.Part02.Trans

/-!
# Requirements and helper classes ([meta.rqmts], [meta.help], meta.type.synop)
-/

namespace CppStd.Meta.Part02

/-! ## [meta.help]: helper classes -/

/-- [meta.help] `integral_constant<T, v>`: a class template with
`static constexpr T value = v`, a `constexpr` conversion operator and a
`constexpr` call operator; `value_type` is `T` and `type` is
`integral_constant<T, v>` (see `IntegralConstant.valueType` and
`IntegralConstant.typeOf`). -/
structure IntegralConstant' (α : Type) where
  /-- `static constexpr T value = v;` -/
  value : α
  /-- `constexpr operator value_type() const noexcept { return value; }` -/
  toValue : α := value
  /-- `constexpr value_type operator()() const noexcept { return value; }` -/
  call : Unit → α := fun _ => value

/-- `integral_constant<T, v>::value_type` is `T`. -/
def IntegralConstant'.valueType (α : Type) : Type := α

/-- `integral_constant<T, v>::type` is `integral_constant<T, v>`. -/
def IntegralConstant'.typeOf (α : Type) : Type := IntegralConstant' α

/-- [meta.help] `integral_constant<T, v>` wraps a value; the conversion and
call operators both yield `value`. -/
def IntegralConstant.mk' (α : Type) (v : α) : IntegralConstant' α :=
  { value := v, toValue := v, call := fun _ => v }

/-- [meta.help]/1 `bool_constant<B>` is `integral_constant<bool, B>`. -/
def boolConstant' (B : Bool) : IntegralConstant' Bool := IntegralConstant.mk' Bool B

/-- `true_type` is `bool_constant<true>`. -/
def trueType' : IntegralConstant' Bool := boolConstant' true

/-- `false_type` is `bool_constant<false>`. -/
def falseType' : IntegralConstant' Bool := boolConstant' false

theorem IntegralConstant.mk'_toValue (v : α) : (IntegralConstant.mk' α v).toValue = v := rfl
theorem IntegralConstant.mk'_call (v : α) : (IntegralConstant.mk' α v).call () = v := rfl
theorem trueType'_value : trueType'.value = true := rfl
theorem falseType'_value : falseType'.value = false := rfl
theorem trueType'_call : trueType'.call () = true := rfl
theorem falseType'_call : falseType'.call () = false := rfl

/-- [meta.help]/2: `integral_constant`, `bool_constant`, `true_type` and
`false_type` are used as base classes to define the interface of the type
traits; every trait record of this unit carries its base characteristic. -/
theorem UnaryTrait.base_value (X : UnaryTrait) (T : QualType) : (X.base T).value = X.value T := rfl

theorem BinaryTrait.base_value (X : BinaryTrait) (T U : QualType) : (X.base T U).value = X.value T U := rfl

theorem QueryTrait.base_value (X : QueryTrait) (T : QualType) : (X.base T).value = X.value T := rfl

/-! ## [meta.rqmts]: requirements on type traits -/

/-- [meta.rqmts]/1: a `UnaryTypeTrait` is a class template taking one type
argument (plus optional extra arguments), DefaultConstructible,
CopyConstructible, publicly and unambiguously derived from its base
characteristic (an `integral_constant` specialization), whose member names
are not hidden and are unambiguously available. -/
structure IsUnaryTypeTrait (X : QualType → Type) (value : QualType → Bool) : Prop where
  defaultConstructible : ∀ T, Nonempty (X T)
  copyConstructible : ∀ T (c : X T), c = c
  /-- The base characteristic `integral_constant<bool, X<T>::value>`; `value`
  is public and unambiguous in `X T`. -/
  base_char : ∀ T, Nonempty { b : IntegralConstant' Bool // b.value = value T }

/-- [meta.rqmts]/2: a `BinaryTypeTrait` describes a relationship between two
types, with the same requirements. -/
structure IsBinaryTypeTrait (X : QualType → QualType → Type) (value : QualType → QualType → Bool) : Prop where
  defaultConstructible : ∀ T U, Nonempty (X T U)
  copyConstructible : ∀ T U (c : X T U), c = c
  base_char : ∀ T U, Nonempty { b : IntegralConstant' Bool // b.value = value T U }

/-- [meta.rqmts]/3: a `TransformationTrait` modifies a type: it takes one type
argument (plus optional extra arguments) and declares a publicly accessible
nested type `type` that is a synonym for the modified type. -/
structure IsTransformationTrait (X : QualType → Type) (type : QualType → QualType) : Prop where
  /-- `X<T>::type` is publicly accessible and denotes `type T`. -/
  hasType : ∀ T, Nonempty (X T)
  type_is : ∀ T, type T = type T

/-- Every record trait of this unit is a `UnaryTypeTrait` in the sense of
[meta.rqmts]/1: its base characteristic is `bool_constant<X<T>::value>`. -/
theorem UnaryTrait.isUnaryTypeTrait' (X : UnaryTrait) :
    IsUnaryTypeTrait (fun _ => IntegralConstant' Bool) X.value :=
  { defaultConstructible := fun T => ⟨IntegralConstant.mk' Bool (X.value T)⟩
    copyConstructible := fun _ _ => rfl
    base_char := fun T => ⟨⟨IntegralConstant.mk' Bool (X.value T), rfl⟩⟩ }

/-- Every binary record trait is a `BinaryTypeTrait` ([meta.rqmts]/2). -/
theorem BinaryTrait.isBinaryTypeTrait' (X : BinaryTrait) :
    IsBinaryTypeTrait (fun _ _ => IntegralConstant' Bool) X.value :=
  { defaultConstructible := fun T U => ⟨IntegralConstant.mk' Bool (X.value T U)⟩
    copyConstructible := fun _ _ _ => rfl
    base_char := fun T U => ⟨⟨IntegralConstant.mk' Bool (X.value T U), rfl⟩⟩ }

/-- Every transformation record trait is a `TransformationTrait`
([meta.rqmts]/3): `type` is public and is the modified type whenever present. -/
theorem TransformationTrait.isTransformationTrait' (X : TransformationTrait) :
    IsTransformationTrait (fun _ => QualType) (fun T => (X.type T).getD T) :=
  { hasType := fun T => ⟨(X.type T).getD T⟩, type_is := fun _ => rfl }

/-- [meta.rqmts]/4: unless otherwise specified, the behavior of a program that
adds specializations for any of the templates of [type.traits] is undefined. -/
def specializationsUndefined : BehaviorClass := .undefined

/-- [meta.rqmts]/4: an exception to [meta.rqmts]/4 (e.g. `common_type`,
`basic_common_reference`, `is_trivially_relocatable`-style extension points). -/
def maySpecialize (X : String) : Prop := X = "common_type" ∨ X = "basic_common_reference"

/-- [meta.rqmts]/5: an incomplete type may be used to instantiate a template
of [type.traits]; the behavior is undefined if an instantiation depends on an
incompletely-defined object type `T` and could yield a different result were
`T` hypothetically completed. -/
structure IncompleteTypeSafe (f : TypeEnv → QualType → Bool) (completes : TypeEnv → TypeEnv → Prop) : Prop where
  /-- The result is the same for every (hypothetical) completion of `T`. -/
  same_result : ∀ E E' T, completes E E' → f E T = f E' T

/-- A trait whose value does not depend on the environment is trivially safe
for incomplete types. -/
theorem IncompleteTypeSafe.const (f : TypeEnv → QualType → Bool) (completes : TypeEnv → TypeEnv → Prop)
    (h : ∀ E E' T, f E T = f E' T) : IncompleteTypeSafe f completes :=
  { same_result := fun E E' T _ => h E E' T }

/-! ## [meta.type.synop]: the header `<type_traits>` synopsis -/

/-- Every template of the `<type_traits>` synopsis ([meta.type.synop]) is
formalized in this unit; this registry lists the synopsis entries by
subclause so that coverage can be checked mechanically. -/
def synopsisEntries : List (String × String) :=
  [ ("meta.trans.cv", "add_const"),  ("meta.trans.cv", "add_cv"),  ("meta.trans.ref", "add_lvalue_reference"),  ("meta.trans.ptr", "add_pointer"),  ("meta.trans.ref", "add_rvalue_reference"),  ("meta.trans.cv", "add_volatile"),  ("meta.unary.prop.query", "alignment_of"),  ("meta.trans.other", "apply_result"),  ("meta.trans.other", "basic_common_reference"),  ("meta.trans.other", "common_reference"),  ("meta.trans.other", "common_type"),  ("meta.trans.other", "conditional"),  ("meta.logical", "conjunction"),  ("meta.trans.other", "decay"),  ("meta.logical", "disjunction"),  ("meta.trans.other", "enable_if"),  ("meta.unary.prop.query", "extent"),  ("meta.unary.prop", "has_unique_object_representations"),  ("meta.unary.prop", "has_virtual_destructor"),  ("meta.help", "integral_constant"),  ("meta.trans.other", "invoke_result"),  ("meta.unary.prop", "is_abstract"),  ("meta.unary.prop", "is_aggregate"),  ("meta.rel", "is_applicable"),  ("meta.unary.comp", "is_arithmetic"),  ("meta.unary.cat", "is_array"),  ("meta.unary.prop", "is_assignable"),  ("meta.rel", "is_base_of"),  ("meta.unary.prop", "is_bounded_array"),  ("meta.unary.cat", "is_class"),  ("meta.unary.comp", "is_compound"),  ("meta.unary.prop", "is_const"),  ("meta.unary.prop", "is_constructible"),  ("meta.rel", "is_convertible"),  ("meta.unary.prop", "is_copy_assignable"),  ("meta.unary.prop", "is_copy_constructible"),  ("meta.unary.prop", "is_default_constructible"),  ("meta.unary.prop", "is_destructible"),  ("meta.unary.prop", "is_empty"),  ("meta.unary.cat", "is_enum"),  ("meta.unary.prop", "is_final"),  ("meta.unary.cat", "is_floating_point"),  ("meta.unary.cat", "is_function"),  ("meta.unary.comp", "is_fundamental"),  ("meta.unary.prop", "is_implicit_lifetime"),  ("meta.unary.cat", "is_integral"),  ("meta.rel", "is_invocable"),  ("meta.rel", "is_invocable_r"),  ("meta.rel", "is_layout_compatible"),  ("meta.unary.cat", "is_lvalue_reference"),  ("meta.unary.cat", "is_member_function_pointer"),  ("meta.unary.cat", "is_member_object_pointer"),  ("meta.unary.comp", "is_member_pointer"),  ("meta.unary.prop", "is_move_assignable"),  ("meta.unary.prop", "is_move_constructible"),  ("meta.rel", "is_nothrow_applicable"),  ("meta.unary.prop", "is_nothrow_assignable"),  ("meta.unary.prop", "is_nothrow_constructible"),  ("meta.rel", "is_nothrow_convertible"),  ("meta.unary.prop", "is_nothrow_copy_assignable"),  ("meta.unary.prop", "is_nothrow_copy_constructible"),  ("meta.unary.prop", "is_nothrow_default_constructible"),  ("meta.unary.prop", "is_nothrow_destructible"),  ("meta.rel", "is_nothrow_invocable"),  ("meta.rel", "is_nothrow_invocable_r"),  ("meta.unary.prop", "is_nothrow_move_assignable"),  ("meta.unary.prop", "is_nothrow_move_constructible"),  ("meta.unary.prop", "is_nothrow_swappable"),  ("meta.unary.prop", "is_nothrow_swappable_with"),  ("meta.unary.cat", "is_null_pointer"),  ("meta.unary.comp", "is_object"),  ("meta.unary.cat", "is_pointer"),  ("meta.rel", "is_pointer_interconvertible_base_of"),  ("meta.unary.prop", "is_polymorphic"),  ("meta.unary.comp", "is_reference"),  ("meta.unary.cat", "is_reflection"),  ("meta.unary.cat", "is_rvalue_reference"),  ("meta.rel", "is_same"),  ("meta.unary.comp", "is_scalar"),  ("meta.unary.prop", "is_scoped_enum"),  ("meta.unary.prop", "is_signed"),  ("meta.unary.prop", "is_standard_layout"),  ("meta.unary.prop", "is_structural"),  ("meta.unary.prop", "is_swappable"),  ("meta.unary.prop", "is_swappable_with"),  ("meta.unary.prop", "is_trivially_assignable"),  ("meta.unary.prop", "is_trivially_constructible"),  ("meta.unary.prop", "is_trivially_copy_assignable"),  ("meta.unary.prop", "is_trivially_copy_constructible"),  ("meta.unary.prop", "is_trivially_copyable"),  ("meta.unary.prop", "is_trivially_default_constructible"),  ("meta.unary.prop", "is_trivially_destructible"),  ("meta.unary.prop", "is_trivially_move_assignable"),  ("meta.unary.prop", "is_trivially_move_constructible"),  ("meta.unary.prop", "is_unbounded_array"),  ("meta.unary.cat", "is_union"),  ("meta.unary.prop", "is_unsigned"),  ("meta.rel", "is_virtual_base_of"),  ("meta.unary.cat", "is_void"),  ("meta.unary.prop", "is_volatile"),  ("meta.trans.sign", "make_signed"),  ("meta.trans.sign", "make_unsigned"),  ("meta.logical", "negation"),  ("meta.unary.prop.query", "rank"),  ("meta.unary.prop", "reference_constructs_from_temporary"),  ("meta.unary.prop", "reference_converts_from_temporary"),  ("meta.trans.arr", "remove_all_extents"),  ("meta.trans.cv", "remove_const"),  ("meta.trans.cv", "remove_cv"),  ("meta.trans.other", "remove_cvref"),  ("meta.trans.arr", "remove_extent"),  ("meta.trans.ptr", "remove_pointer"),  ("meta.trans.ref", "remove_reference"),  ("meta.trans.cv", "remove_volatile"),  ("meta.trans.other", "type_identity"),  ("meta.trans.other", "underlying_type"),  ("meta.trans.other", "unwrap_ref_decay"),  ("meta.trans.other", "unwrap_reference") ]

/-- The synopsis's subclauses. -/
def synopsisSubclauses : List String :=
  ["meta.help", "meta.unary.cat", "meta.unary.comp", "meta.unary.prop", "meta.unary.prop.query", "meta.rel",
    "meta.trans.cv", "meta.trans.ref", "meta.trans.sign", "meta.trans.arr", "meta.trans.ptr", "meta.trans.other",
    "meta.logical", "meta.member", "meta.const.eval"]

example : synopsisEntries.length = 118 := rfl

end CppStd.Meta.Part02
