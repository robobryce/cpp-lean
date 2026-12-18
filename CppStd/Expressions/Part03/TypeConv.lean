import CppStd.Expressions.Part03.Call

/-!
# [expr.type.conv] Explicit type conversion (functional notation)
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

#guard rules.find? "type-conversion-expression" == some ⟨"type-conversion-expression", "expr.type.conv", [
  [.nt "simple-type-specifier", .t "(", .opt (.nt "expression-list"), .t ")"],
  [.nt "typename-specifier", .t "(", .opt (.nt "expression-list"), .t ")"],
  [.nt "simple-type-specifier", .nt "braced-init-list"],
  [.nt "typename-specifier", .nt "braced-init-list"]]⟩

/-- The initializer of a type-conversion expression. -/
inductive Initializer where
  /-- A parenthesized optional expression-list. -/
  | paren (exprs : List Expr)
  /-- A braced-init-list. -/
  | braced
  deriving Inhabited

/-- Why a type-conversion expression is ill-formed. -/
inductive TypeConvError where
  /-- `T` is `cv void` but the initializer is neither `()`` nor `{}`. -/
  | voidInitializer
  /-- `T` is an array type and the initializer is parenthesized. -/
  | arrayWithParen
  deriving Repr, DecidableEq, Inhabited

/-- What a type-conversion expression does. -/
inductive TypeConvKind where
  /-- Equivalent to the corresponding cast expression `T(e)` ([expr.cast]). -/
  | cast (operand : Expr)
  /-- A prvalue of type `cv void` that performs no initialization. -/
  | voidPrvalue
  /-- Direct-initialization of an invented variable `t` of reference type `T`
  from the initializer; the result is `t`. -/
  | referenceToInventedVariable
  /-- A prvalue of type `T` whose result object is direct-initialized with
  the initializer. -/
  | directInitializedPrvalue
  deriving Inhabited

/-- The non-cast cases of [expr.type.conv]/1: a `cv void` type requires an
empty initializer and yields a prvalue performing no initialization; a
reference type invents a variable `t` of the reference type and yields `t`;
any other type yields a prvalue of type `T` whose result object is
direct-initialized from the initializer. A parenthesized initializer cannot be
used for an array type. `paren` tells whether the initializer is
parenthesized. -/
def typeConversionNonCast (T : QualType) (paren empty : Bool) :
    Except TypeConvError (QualType × ValueCategory × TypeConvKind) :=
  if T.ty.isVoid then
    if empty then return (T, .prvalue, .voidPrvalue) else throw .voidInitializer
  else if T.ty.isReference then
    return (T, valueCategoryFor T, .referenceToInventedVariable)
  else if T.ty.isArray then
    if paren then throw .arrayWithParen else return (T, .prvalue, .directInitializedPrvalue)
  else return (T, .prvalue, .directInitializedPrvalue)

/-- [expr.type.conv]/1: `T(simple-type-specifier or typename-specifier)`
followed by an initializer. `T` is the type after replacing a placeholder for a
deduced class type or a placeholder type. -/
def typeConversion (T : QualType) (init : Initializer) :
    Except TypeConvError (QualType × ValueCategory × TypeConvKind) :=
  match init with
  | .paren [e] => return (T, valueCategoryFor T, .cast e)
  | .paren [] => typeConversionNonCast T true true
  | .paren (_ :: _ :: _) => typeConversionNonCast T true false
  | .braced => typeConversionNonCast T false true

/-- A single parenthesized assignment-expression is equivalent to the cast
expression `T(e)`: same type and value category as `static_cast<T>(e)`. -/
theorem typeConversion_single (T : QualType) (e : Expr) :
    typeConversion T (.paren [e]) = Except.ok (T, valueCategoryFor T, .cast e) := rfl

/-- `T()` and `T{}` for `T = cv void` are prvalues of type `void` performing no
initialization; any other parenthesized initializer of `cv void` is
ill-formed. -/
theorem typeConversion_void (T : QualType) (h : T.ty.isVoid = true) :
    typeConversion T (.paren []) = Except.ok (T, .prvalue, .voidPrvalue) ∧
    typeConversion T .braced = Except.ok (T, .prvalue, .voidPrvalue) ∧
    (∀ e e' : Expr, typeConversion T (.paren [e, e']) = Except.error .voidInitializer) := by
  refine ⟨?_, ?_, fun e e' => ?_⟩ <;> simp [typeConversion, typeConversionNonCast, h] <;> rfl

/-- A parenthesized initializer cannot produce an array. -/
theorem typeConversion_array_paren (T : QualType) (ha : T.ty.isArray = true)
    (hv : T.ty.isVoid = false) :
    typeConversion T (.paren []) = Except.error .arrayWithParen ∧
    (∀ e e' : Expr, typeConversion T (.paren [e, e']) = Except.error .arrayWithParen) ∧
    typeConversion T .braced = Except.ok (T, .prvalue, .directInitializedPrvalue) := by
  have hr : T.ty.isReference = false := by
    cases hT : T.ty with
    | array _ _ => rfl
    | _ => simp [CppType.isArray, hT] at ha
  refine ⟨?_, fun e e' => ?_, ?_⟩ <;> simp [typeConversion, typeConversionNonCast, hv, ha, hr] <;> rfl

/-- A braced initializer for an array type gives a prvalue of the array type. -/
example (n : Nat) : typeConversion (.mk {} (.array (.mk {} (CppType.fundamental .int)) (some n))) .braced =
    Except.ok ((.mk {} (.array (.mk {} (CppType.fundamental .int)) (some n))), .prvalue, .directInitializedPrvalue) :=
  rfl

/-- For a reference type `T` the result is an lvalue if `T` is an lvalue
reference type or an rvalue reference to function type, and an xvalue
otherwise. -/
theorem typeConversion_ref_category (T : QualType) (h : T.ty.isReference = true)
    (hv : T.ty.isVoid = false) :
    (typeConversion T (.paren [])).map (fun r => (r.2.1, r.2.2)) =
      Except.ok (valueCategoryFor T, .referenceToInventedVariable) := by
  simp [typeConversion, typeConversionNonCast, h, hv]
  rfl

/-- The example of [expr.type.conv]: overload resolution between
`void f(A&)` (#1) and `void f(A&&)` (#2): an lvalue selects #1, a prvalue
selects #2 (binding a reference to the temporary result object). -/
def selectA (cat : ValueCategory) : Nat :=
  match cat with
  | .lvalue => 1
  | _ => 2

/-- `f(g())` where `A& g()`: `g()` is an lvalue, so #1 is called. -/
example : selectA (valueCategoryFor (QualType.refTo .lvalue (.mk {} (CppType.class_ 1)))) = 1 := rfl

/-- `f(A(g()))`: `A(g())` is a prvalue, so #2 is called with a temporary. -/
example : selectA (valueCategoryFor (.mk {} (CppType.class_ 1))) = 2 := rfl

/-- `f(auto(g()))`: `auto` is deduced as `A` from the initializer, giving the
same prvalue as `A(g())`, so #2 is called. -/
def deduceAuto (init : Expr) : QualType :=
  QualType.unqualified ((QualType.referent? init.ty).getD init.ty)

theorem deduceAuto_example (g : Expr) (hg : g.ty = QualType.refTo .lvalue (.mk {} (CppType.class_ 1))) :
    deduceAuto g = .mk {} (CppType.class_ 1) ∧
      typeConversion (deduceAuto g) (.paren [g]) = typeConversion (.mk {} (CppType.class_ 1)) (.paren [g]) := by
  refine ⟨?_, ?_⟩
  · simp [deduceAuto, hg, QualType.referent?, QualType.refTo, QualType.unqualified, QualType.removeCV, QualType.ty]
  · rw [show deduceAuto g = .mk {} (CppType.class_ 1) from by
      simp [deduceAuto, hg, QualType.referent?, QualType.refTo, QualType.unqualified, QualType.removeCV, QualType.ty]]

end CppStd.Expressions.Part03
