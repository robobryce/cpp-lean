import CppStd.Meta.Part02.Prop

/-!
# Type property queries ([meta.unary.prop.query])
-/

namespace CppStd.Meta.Part02

section
variable (L : Lang)

/-- [meta.unary.prop.query]/1 `alignment_of<T>`: `alignof(T)` ([expr.alignof]),
provided by the implementation for complete object types. -/
def alignOf (L : Lang) (T : QualType) : Nat :=
  match (removeAllExtents T).ty with
  | .fundamental .void => 1
  | .fundamental f => L.alignOf f
  | .class_ c => (L.E.cls c).alignment
  | .enum e =>
    match (L.E.enm e).underlying.ty with
    | .fundamental f => L.alignOf f  -- the underlying type is integral ([dcl.enum])
    | _ => 1
  | _ => L.alignOf .nullptrT

/-- [meta.unary.prop.query] `alignment_of<T>`. -/
def alignmentOf : QueryTrait :=
  { value := fun T => alignOf L T
    pre := fun T => T.ty.isObjectType ∧ L.E.complete T
    needsComplete := fun T => true }

/-- [meta.unary.prop.query] `rank<T>`: the number of dimensions of `T` if `T`
is an array type, otherwise 0. -/
def rankAux : QualType → Nat
  | .mk _ (.array e _) => rankAux e + 1
  | _ => 0

/-- [meta.unary.prop.query] `rank<T>`. -/
def rank : QueryTrait :=
  { value := rankAux }

/-- [meta.unary.prop.query] `extent<T, I>`: if `T` is not an array type, or
has rank at most `I`, or `I` is 0 and `T` is "array of unknown bound of `U`",
then 0; otherwise the bound of the `I`th dimension. -/
def extentAux : QualType → Nat → Nat
  | .mk _ (.array _ (some n)), 0 => n
  | .mk _ (.array _ none), 0 => 0
  | .mk _ (.array e _), i + 1 => extentAux e i
  | _, _ => 0

/-- [meta.unary.prop.query] `extent<T, I = 0>`. -/
def extent (T : QualType) (I : Nat := 0) : Nat := extentAux T I

/-- [meta.unary.prop.query]/2: each query is a `UnaryTypeTrait` whose base
characteristic is `integral_constant<size_t, Value>`. -/
def QueryTrait.integralConstant (X : QueryTrait) (T : QualType) : IntegralConstant Nat :=
  ⟨X.value T⟩

/- [meta.unary.prop.query]/3 example. -/
#guard rank.value (fund .int) = 0
#guard rank.value (QualType.mk {} (.array (fund .int) (some 2))) = 1
#guard rank.value (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 4))) none)) = 2

/- [meta.unary.prop.query]/4 example. -/
#guard extent (fund .int) = 0
#guard extent (QualType.mk {} (.array (fund .int) (some 2))) = 2
#guard extent (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 4))) (some 2))) = 2
#guard extent (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 4))) none)) = 0
#guard extent (fund .int) 1 = 0
#guard extent (QualType.mk {} (.array (fund .int) (some 2))) 1 = 0
#guard extent (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 4))) (some 2))) 1 = 4
#guard extent (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 4))) none)) 1 = 4

/-- `rank` of an array is one more than the rank of its element. -/
theorem rank_array (e : QualType) (n : Option Nat) :
    (rank).value (QualType.mk {} (.array e n)) = (rank).value e + 1 := by
  simp [rank, rankAux, QualType.ty_mk]

/-- `extent` of a non-array type is 0. -/
theorem extent_nonarray (T : QualType) (h : ¬ T.ty.isArray) (I : Nat) : extent T I = 0 := by
  cases T with
  | mk c t =>
    cases t with
    | array e n => simp [CppType.isArray] at h
    | _ => simp [extent, extentAux, CppType.isArray] at *

/-- `extent<T, 0>` of "array of unknown bound of `U`" is 0. -/
theorem extent_unbounded (e : QualType) : extent (QualType.mk {} (.array e none)) 0 = 0 := rfl

end

end CppStd.Meta.Part02
