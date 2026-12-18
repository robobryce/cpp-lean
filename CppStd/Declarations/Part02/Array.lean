import CppStd.Declarations.Part02.Mptr

/-!
# [dcl.array]: Arrays

The array declarator with a bound (/1) and with an omitted bound (/2), the
array type and its element type (/3, /4), the cv-qualification adjustment
(/5), the elements of an array object (/6), the cases where the bound may be
omitted (/7, /8) and the notes on multidimensional arrays (/9).
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.array]/1: the array declarator with a bound -/

/-- [dcl.array]/1: in a declaration `T D` where `D` has the form
`D1 [ constant-expression ] attribute-specifier-seq opt` and the type of the
declarator-id in `T D1` is "derived-declarator-type-list `T`", the type of the
declarator-id in `D` is "derived-declarator-type-list array of `N` `T`". -/
theorem typeOf_array_bound (d : Declarator) (n : Nat) (a : AttrSeq) (T : QualType) :
    typeOf (.array d (some n) a) T = typeOf d (QualType.mk {} (CppType.array T (some n))) := by
  simp [typeOf]

/-- Facts about the constant-expression that specifies an array bound. -/
structure BoundExpression where
  /-- Whether the expression is a converted constant expression. -/
  converted : Bool
  /-- Whether the expression has type `std::size_t`. -/
  isSizeT : Bool
  /-- The value of the expression. -/
  value : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.array]/1: the constant-expression shall be a converted constant
expression of type `std::size_t`, whose value `N` is greater than zero. -/
def arrayBound_wf (b : BoundExpression) : Bool :=
  b.converted && b.isSizeT && b.value > 0

/-- `int a[5]` : the bound is well-formed. -/
example : arrayBound_wf ⟨true, true, 5⟩ = true := by decide
/-- An array bound of zero is ill-formed. -/
example : arrayBound_wf ⟨true, true, 0⟩ = false := by decide
/-- A non-constant expression is ill-formed. -/
example : arrayBound_wf ⟨false, true, 5⟩ = false := by decide
/-- An expression of type `int` is ill-formed. -/
example : arrayBound_wf ⟨true, false, 5⟩ = false := by decide

/-- [dcl.array]/1: the array bound is the number of elements in the array. -/
def elementCount (bound : Option Nat) : Option Nat := bound

/-! ## [dcl.array]/2: the array declarator with an omitted bound -/

/-- [dcl.array]/2: in a declaration `T D` where `D` has the form
`D1 [ ] attribute-specifier-seq opt`, the type of the declarator-id in `D` is
"derived-declarator-type-list array of unknown bound of `T`". -/
theorem typeOf_array_nobound (d : Declarator) (a : AttrSeq) (T : QualType) :
    typeOf (.array d none a) T = typeOf d (QualType.mk {} (CppType.array T none)) := by
  simp [typeOf]

/-- An array of unknown bound is an incomplete type ([basic.types.general]/9)). -/
def isCompleteArrayType (bound : Option Nat) : Bool := bound.isSome

example : isCompleteArrayType (some 5) = true ∧ isCompleteArrayType none = false := by decide

/-! ## [dcl.array]/3: the array type -/

/-- [dcl.array]/3: a type of the form "array of `N` `U`" or "array of unknown
bound of `U`" is an array type; the optional attribute-specifier-seq
appertains to the array type. -/
def isArrayType (q : QualType) : Bool :=
  match q.ty with
  | .array _ _ => true
  | _ => false

/-- The attribute-specifier-seq of the array declarator is attached to the
array node of the declarator. -/
theorem attrs_appertain_to_array (d : Declarator) (b : Option Nat) (attrs : AttrSeq) :
    (Declarator.array d b attrs).attrSeqs = attrs :: d.attrSeqs := by
  simp [Declarator.attrSeqs]

/-! ## [dcl.array]/4: the element type -/

/-- [dcl.array]/4: the element type `U` shall not be a reference type, a
function type, an array of unknown bound, or `cv void`. -/
def elementType_wf (U : QualType) : Bool :=
  !U.ty.isReference && !U.ty.isFunction &&
    (match U.ty with
     | .array _ b => b.isSome
     | _ => true) && !U.ty.isVoid

namespace Ex

/-- `float`. -/
def aFloat : QualType := .unqual (.fundamental .float)

/-- `float fa[17]` : an array of 17 `float`. -/
example : typeOf (.array (.id "fa" false []) (some 17) []) aFloat ==
    .unqual (.array aFloat (some 17)) := by decide

/-- `float *afp[17]` : an array of 17 pointers to `float`. -/
example : typeOf (.op (.star {} []) (.array (.id "afp" false []) (some 17) [])) aFloat ==
    .unqual (.array (QualType.mk {} (CppType.pointer aFloat)) (some 17)) := by decide

/-- Arrays can be constructed from a fundamental type, a pointer, a pointer to
member, a class, an enumeration type, or an array of known bound. -/
example :
    elementType_wf (.unqual (.fundamental .int)) ∧ elementType_wf (.unqual (.pointer aFloat)) ∧
      elementType_wf (.unqual (.memberPointer ⟨1⟩ aFloat)) ∧ elementType_wf (.unqual (.class_ ⟨2⟩)) ∧
      elementType_wf (.unqual (.enum ⟨3⟩)) ∧
      elementType_wf (.unqual (.array aFloat (some 3))) := by
  decide

/-- ... but not from `cv void`, a reference type, a function type or an array
of unknown bound. -/
example :
    !elementType_wf (.mk CV.c (.fundamental .void)) ∧ !elementType_wf (.unqual (.reference .lvalue aFloat)) ∧
      !elementType_wf (mVoidInt) ∧ !elementType_wf (.unqual (.array aFloat none)) := by
  decide

end Ex

/-! ## [dcl.array]/5: cv-qualification of array types -/

/-- [dcl.array]/5: "cv-qualifier-seq array of `N` `U`" is adjusted to "array of
`N` cv-qualifier-seq `U`", and similarly for arrays of unknown bound; the
adjustment is applied recursively to multidimensional arrays. -/
def adjustArrayCV : Nat → QualType → QualType
  | 0, q => q
  | n + 1, QualType.mk c (CppType.array e b) =>
      QualType.mk {}
        (CppType.array
          (adjustArrayCV n (QualType.mk ⟨c.const || e.cv.const, c.volatile || e.cv.volatile⟩ e.ty)) b)
  | _, q => q

/-- The adjustment for arrays of depth at most 8. -/
def adjustArray (q : QualType) : QualType := adjustArrayCV 8 q

/-- The adjustment of "cv array of `N` `U`" where `U` is not itself an array. -/
theorem adjustArrayCV_shallow (c : CV) (U : QualType) (b : Option Nat) (h : U.ty.isArray = false)
    (hc : U.cv.const = false) (hv : U.cv.volatile = false) :
    adjustArrayCV 8 (QualType.mk c (CppType.array U b)) =
      QualType.mk {} (CppType.array (QualType.mk c U.ty) b) := by
  have e1 :
      adjustArrayCV 8 (QualType.mk c (CppType.array U b)) =
        QualType.mk {}
          (CppType.array
            (adjustArrayCV 7 (QualType.mk ⟨c.const || U.cv.const, c.volatile || U.cv.volatile⟩ U.ty)) b) := by
    simp [adjustArrayCV]
  rw [e1]
  simp only [hc, hv, Bool.or_false]
  cases U with
  | mk c' t' =>
    cases t' <;> simp_all [adjustArrayCV, CppType.isArray, QualType.ty]

namespace Ex

/-- `typedef int A[5], AA[2][3]; typedef const A CA;` : the type of `CA` is
"array of 5 `const int`". -/
example : adjustArray (QualType.mk CV.c (CppType.array (.unqual (.fundamental .int)) (some 5))) ==
    .unqual (.array (.mk CV.c (.fundamental .int)) (some 5)) := by decide

/-- `typedef const AA CAA;` : the type of `CAA` is "array of 2 array of 3
`const int`". -/
example :
    adjustArray (QualType.mk CV.c
      (CppType.array (.unqual (.array (.unqual (.fundamental .int)) (some 3))) (some 2))) ==
    .unqual (.array (.unqual (.array (.mk CV.c (.fundamental .int)) (some 3))) (some 2)) := by
  decide

/-- An "array of `N` cv-qualified `U`" has cv-qualified type. -/
example : isArrayType (adjustArray (QualType.mk CV.c (CppType.array Ex.aFloat (some 2)))) ∧
    (QualType.mk {} (CppType.array (QualType.mk CV.c Ex.aFloat.ty) (some 2))).ty.isArray = true := by
  decide

end Ex

/-! ## [dcl.array]/6: the elements of an array object -/

/-- [dcl.array]/6: an object of type "array of `N` `U`" consists of a
contiguously allocated sequence of `N` subobjects of type `U`, numbered
`0` to `N-1`. -/
def elements (N : Nat) : List Nat := List.range N

/-- The element numbered `0` is the first element of the array. -/
def firstElement : Nat := 0

/-- An index is valid for an array of `N` elements if it is in `0..N-1`. -/
def index_wf (i N : Nat) : Bool := i < N

/-- Contiguous allocation: the offset of element `i` is `i` times the size of
an element. -/
def elementOffset (i : Nat) (elemSize : Nat) : Nat := i * elemSize

/-- The elements of an array of 3 elements are numbered 0, 1, 2. -/
example : elements 3 = [0, 1, 2] ∧ elements 0 = [] := by decide
/-- Element indices are in range. -/
example : index_wf 2 3 = true ∧ index_wf 3 3 = false := by decide
/-- The first element is at offset zero. -/
example : elementOffset firstElement 4 = 0 ∧ elementOffset 2 4 = 8 := by decide

/-! ## [dcl.array]/7: omitted bounds -/

/-- Contexts in which an array bound may be omitted ([dcl.array]/7). -/
inductive BoundOmissionContext where
  /-- Declaration in which an incomplete object type is allowed. -/
  | incompleteAllowed
  /-- Declaration of a function parameter ([dcl.fct]). -/
  | functionParameter
  /-- An object (but not a non-static data member) of array type that is
  initialized, where the declarator is followed by an initializer. -/
  | initializedObject
  /-- No applicable case. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.array]/7: a bound may be omitted in the listed contexts. -/
def boundMayBeOmitted (ctx : BoundOmissionContext) : Bool := ctx != .none

/-- When the bound is omitted and the object is initialized, the bound is
calculated from the number `N` of initial elements supplied. -/
def boundFromInitializer (initialElements : List Nat) : Option Nat := some initialElements.length

/-- A non-static data member cannot have its bound omitted even when
initialized in a member-specifier. -/
def memberBoundMayBeOmitted (isNonStaticDataMember : Bool) : Bool := !isNonStaticDataMember

example : boundMayBeOmitted .functionParameter = true ∧ boundMayBeOmitted .incompleteAllowed = true ∧
    boundMayBeOmitted .none = false ∧ boundFromInitializer [1, 2, 3] = some 3 ∧
    memberBoundMayBeOmitted true = false := by decide

/-! ## [dcl.array]/8: bounds from earlier declarations -/

/-- [dcl.array]/8: if there is a reachable declaration of the entity that
specifies a bound and has the same host scope, an omitted array bound is taken
to be the same as in that earlier declaration. -/
def inheritedBound (earlier : Option Nat) (reachable : Bool) (sameHostScope : Bool) : Option Nat :=
  if reachable && sameHostScope then earlier else none

namespace Ex

/-- `extern int x[10]; int x[];` : the bound is 10. -/
example : inheritedBound (some 10) true true = some 10 := by decide

/-- `struct S { static int y[10]; }; int S::y[];` : the bound is 10. -/
example : inheritedBound (some 10) true true = some 10 := by decide

/-- `void f() { extern int x[]; int i = sizeof(x); }` : error, `x` has
incomplete object type inside `f` since the reachable declaration there
specifies no bound. -/
example : inheritedBound none true true = none ∧
    isCompleteArrayType (inheritedBound none true true) = false := by decide

/-- `namespace A { extern int z[3]; } int A::z[] = {};` : defines an array of
3 elements. -/
example : inheritedBound (some 3) true true = some 3 := by decide

end Ex

/-! ## [dcl.array]/9 (note): multidimensional arrays -/

/-- When several "array of" specifications are adjacent, a multidimensional
array type is created. The bounds are listed outermost first; only the first
can be omitted. -/
def onlyFirstBoundOmittable : List (Option Nat) → Bool
  | [] => true
  | _ :: bs => bs.all (fun x => x.isSome)

/-- `int x3d[3][5][7]` : array of 3 arrays of 5 arrays of 7 `int`. The
declarator node closest to the declarator-id carries the first bound. -/
def x3d : Declarator :=
  .array (.array (.array (.id "x3d" false []) (some 3) []) (some 5) []) (some 7) []

/-- The type of `x3d` is an array of three elements, each an array of five
elements, each an array of seven integers. -/
example : typeOf x3d (.unqual (.fundamental .int)) ==
    .unqual (.array (.unqual (.array (.unqual (.array (.unqual (.fundamental .int)) (some 7))) (some 5))) (some 3)) := by
  decide

/-- The rank of the array is `3 × 5 × 7`. -/
def rank (bounds : List Nat) : Nat := bounds.foldr (· * ·) 1

example : rank [3, 5, 7] = 105 := by decide

/-- `x3d[i]` is equivalent to `*(x3d + i)`, where `x3d` is converted to a
pointer to its first element, an array of rank `5 × 7`. -/
def pointerToArray (e : QualType) : QualType := .unqual (.pointer e)

/-- The element type of an array type. -/
def arrayElem : CppType → QualType
  | .array e _ => e
  | t => .unqual t

/-- `x3d` converts to a pointer to an array of 5 arrays of 7 `int`. -/
example : pointerToArray (arrayElem (typeOf x3d (.unqual (.fundamental .int))).ty) ==
    .unqual (.pointer (.unqual (.array (.unqual (.array (.unqual (.fundamental .int)) (some 7))) (some 5)))) := by
  decide


/-- On typical implementations, adding `i` to that pointer multiplies `i` by
the length of the object pointed to, `sizeof(int) × 5 × 7`. -/
def pointerStride (sizeofInt : Nat) : Nat := sizeofInt * rank [5, 7]

example : pointerStride 4 = 140 := by decide

/-- The result of `x3d[i]` is an lvalue denoting the `i`th array element of
`x3d`, of type "array of 5 array of 7 `int`"; it has rank `5 × 7`. -/
example : rank [5, 7] = 35 ∧ arrayElem (typeOf x3d (.unqual (.fundamental .int))).ty ==
    .unqual (.array (.unqual (.array (.unqual (.fundamental .int)) (some 7))) (some 5)) := by
  decide

/-- The expression `x3d[i][j]` denotes the `j`th element of the `i`th element
of `x3d`, of type "array of 7 `int`". -/
example : arrayElem (arrayElem (typeOf x3d (.unqual (.fundamental .int))).ty).ty ==
    .unqual (.array (.unqual (.fundamental .int)) (some 7)) := by decide

/-- The expression `x3d[i][j][k]` denotes an `int`. -/
example : arrayElem (arrayElem (arrayElem (typeOf x3d (.unqual (.fundamental .int))).ty).ty).ty ==
    .unqual (.fundamental .int) := by decide

/-- Only the first of the bounds can be omitted. -/
example : onlyFirstBoundOmittable [none, some 5, some 7] = true ∧
    onlyFirstBoundOmittable [some 3, none, some 7] = false := by decide

/-- The first subscript in the declaration helps determine the amount of
storage consumed by an array but plays no other part in subscript
calculations: the stride of `x3d[i]` depends only on the inner bounds. -/
example : pointerStride 4 = 4 * rank [5, 7] ∧ pointerStride 4 ≠ 4 * rank [3, 5, 7] := by decide

/-! ## [dcl.array]/10, /11 (notes) -/

/-- [dcl.array]/10: conversions affecting expressions of array type are
described in [conv.array] (array-to-pointer conversion). -/
def arrayToPointerConversion (q : QualType) : QualType :=
  match q.ty with
  | .array e _ => .unqual (.pointer e)
  | t => .unqual t

/-- `x3d` converts to a pointer to its first element. -/
example : arrayToPointerConversion (typeOf x3d (.unqual (.fundamental .int))) ==
    pointerToArray (.unqual (.array (.unqual (.array (.unqual (.fundamental .int)) (some 7))) (some 5))) := by
  decide

/-- [dcl.array]/11: the subscript operator can be overloaded for a class
([over.sub]); for the operator's built-in meaning, see [expr.sub]. -/
def subscriptOverloadable (isClassType : Bool) : Bool := isClassType

example : subscriptOverloadable (CppType.class_ ⟨1⟩).isClass = true ∧
    subscriptOverloadable (CppType.fundamental .int).isClass = false := by decide

end CppStd.Declarations.Part02
