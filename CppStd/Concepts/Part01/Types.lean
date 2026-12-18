import CppStd.Core

/-!
# Types, type transformations and core-language oracles used by [concepts]

The concepts of [concepts] are defined in terms of type traits ([meta]) and of
the validity of expressions (Clause [expr], [over]). The purely structural
traits are computed here; everything that needs a program's declarations
(overload resolution, conversions, `common_reference_t`, ...) is a field of
the parameter structure `Lang`.
-/

namespace CppStd.Concepts.Part01
open CppStd

/-! ## Decidable type identity ([meta.rel] `is_same`) -/

mutual
/-- [meta.rel] `is_same`: two possibly cv-qualified types are the same type
([basic.types.general]); decision procedure for `QualType`. -/
def decEqQualType : (a b : QualType) → Decidable (a = b)
  | .mk c₁ t₁, .mk c₂ t₂ =>
    haveI := decEqCppType t₁ t₂
    decidable_of_iff (c₁ = c₂ ∧ t₁ = t₂) (by rw [QualType.mk.injEq])
/-- [meta.rel] `is_same`: decision procedure for type identity of `CppType`. -/
def decEqCppType : (a b : CppType) → Decidable (a = b)
  | .fundamental a, .fundamental b =>
    decidable_of_iff (a = b) (by rw [CppType.fundamental.injEq])
  | .pointer a, .pointer b =>
    haveI := decEqQualType a b
    decidable_of_iff (a = b) (by rw [CppType.pointer.injEq])
  | .reference k₁ a, .reference k₂ b =>
    haveI := decEqQualType a b
    decidable_of_iff (k₁ = k₂ ∧ a = b) (by rw [CppType.reference.injEq])
  | .array a n₁, .array b n₂ =>
    haveI := decEqQualType a b
    decidable_of_iff (a = b ∧ n₁ = n₂) (by rw [CppType.array.injEq])
  | .function r₁ p₁ v₁ c₁ q₁ n₁, .function r₂ p₂ v₂ c₂ q₂ n₂ =>
    haveI := decEqQualType r₁ r₂
    haveI := decEqQualTypeList p₁ p₂
    decidable_of_iff (r₁ = r₂ ∧ p₁ = p₂ ∧ v₁ = v₂ ∧ c₁ = c₂ ∧ q₁ = q₂ ∧ n₁ = n₂)
      (by rw [CppType.function.injEq])
  | .class_ a, .class_ b => decidable_of_iff (a = b) (by rw [CppType.class_.injEq])
  | .enum a, .enum b => decidable_of_iff (a = b) (by rw [CppType.enum.injEq])
  | .memberPointer c₁ a, .memberPointer c₂ b =>
    haveI := decEqQualType a b
    decidable_of_iff (c₁ = c₂ ∧ a = b) (by rw [CppType.memberPointer.injEq])
  | .fundamental .., .pointer .. => isFalse nofun
  | .fundamental .., .reference .. => isFalse nofun
  | .fundamental .., .array .. => isFalse nofun
  | .fundamental .., .function .. => isFalse nofun
  | .fundamental .., .class_ .. => isFalse nofun
  | .fundamental .., .enum .. => isFalse nofun
  | .fundamental .., .memberPointer .. => isFalse nofun
  | .pointer .., .fundamental .. => isFalse nofun
  | .pointer .., .reference .. => isFalse nofun
  | .pointer .., .array .. => isFalse nofun
  | .pointer .., .function .. => isFalse nofun
  | .pointer .., .class_ .. => isFalse nofun
  | .pointer .., .enum .. => isFalse nofun
  | .pointer .., .memberPointer .. => isFalse nofun
  | .reference .., .fundamental .. => isFalse nofun
  | .reference .., .pointer .. => isFalse nofun
  | .reference .., .array .. => isFalse nofun
  | .reference .., .function .. => isFalse nofun
  | .reference .., .class_ .. => isFalse nofun
  | .reference .., .enum .. => isFalse nofun
  | .reference .., .memberPointer .. => isFalse nofun
  | .array .., .fundamental .. => isFalse nofun
  | .array .., .pointer .. => isFalse nofun
  | .array .., .reference .. => isFalse nofun
  | .array .., .function .. => isFalse nofun
  | .array .., .class_ .. => isFalse nofun
  | .array .., .enum .. => isFalse nofun
  | .array .., .memberPointer .. => isFalse nofun
  | .function .., .fundamental .. => isFalse nofun
  | .function .., .pointer .. => isFalse nofun
  | .function .., .reference .. => isFalse nofun
  | .function .., .array .. => isFalse nofun
  | .function .., .class_ .. => isFalse nofun
  | .function .., .enum .. => isFalse nofun
  | .function .., .memberPointer .. => isFalse nofun
  | .class_ .., .fundamental .. => isFalse nofun
  | .class_ .., .pointer .. => isFalse nofun
  | .class_ .., .reference .. => isFalse nofun
  | .class_ .., .array .. => isFalse nofun
  | .class_ .., .function .. => isFalse nofun
  | .class_ .., .enum .. => isFalse nofun
  | .class_ .., .memberPointer .. => isFalse nofun
  | .enum .., .fundamental .. => isFalse nofun
  | .enum .., .pointer .. => isFalse nofun
  | .enum .., .reference .. => isFalse nofun
  | .enum .., .array .. => isFalse nofun
  | .enum .., .function .. => isFalse nofun
  | .enum .., .class_ .. => isFalse nofun
  | .enum .., .memberPointer .. => isFalse nofun
  | .memberPointer .., .fundamental .. => isFalse nofun
  | .memberPointer .., .pointer .. => isFalse nofun
  | .memberPointer .., .reference .. => isFalse nofun
  | .memberPointer .., .array .. => isFalse nofun
  | .memberPointer .., .function .. => isFalse nofun
  | .memberPointer .., .class_ .. => isFalse nofun
  | .memberPointer .., .enum .. => isFalse nofun
/-- [meta.rel] `is_same` lifted to parameter-type-lists ([dcl.fct]). -/
def decEqQualTypeList : (a b : List QualType) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
    haveI := decEqQualType a b
    haveI := decEqQualTypeList as bs
    decidable_of_iff (a = b ∧ as = bs) (by rw [List.cons.injEq])
end

/-- [meta.rel] `is_same_v<T, U>` is decidable. -/
scoped instance : DecidableEq QualType := decEqQualType
/-- [meta.rel] `is_same_v<T, U>` is decidable (unqualified types). -/
scoped instance : DecidableEq CppType := decEqCppType

/-! ## Type classification and transformation traits ([meta.unary], [meta.trans]) -/

/-- [defns.referenceable]: an object type, a function type that does not have
cv-qualifiers or a ref-qualifier, or a reference type. -/
def isReferenceable (q : QualType) : Bool :=
  match q.ty with
  | .fundamental .void => false
  | .function _ _ _ cv ref _ => decide (cv = {}) && ref.isNone
  | _ => true

/-- [meta.unary.cat] `is_lvalue_reference_v`. -/
def isLvalueReference (q : QualType) : Bool :=
  match q.ty with | .reference .lvalue _ => true | _ => false

/-- [meta.unary.cat] `is_rvalue_reference_v`. -/
def isRvalueReference (q : QualType) : Bool :=
  match q.ty with | .reference .rvalue _ => true | _ => false

/-- [meta.unary.comp] `is_object_v`. -/
def isObject (q : QualType) : Bool := q.ty.isObjectType

/-- [meta.unary.cat] `is_integral_v` (cv-qualification is ignored). -/
def isIntegral (q : QualType) : Bool := q.ty.isIntegral

/-- [meta.unary.cat] `is_floating_point_v`. -/
def isFloatingPoint (q : QualType) : Bool := q.ty.isFloatingPoint

/-- [meta.unary.prop] `is_signed_v<T>`: `T` is an arithmetic type and
`T(-1) < T(0)`. For integral types this is the implementation's signedness
([basic.fundamental]); floating-point types are signed; `bool` is not. -/
def isSigned (I : Implementation) (q : QualType) : Bool :=
  match q.ty with
  | .fundamental f => f.isFloatingPoint || (f.isIntegral && f != .bool && I.isSigned f)
  | _ => false

/-- [meta.trans.ref] `remove_reference_t`. -/
def removeReference (q : QualType) : QualType :=
  match q.ty with | .reference _ r => r | _ => q

/-- [meta.trans.other] `remove_cvref_t`. -/
def removeCVRef (q : QualType) : QualType := (removeReference q).removeCV

/-- [meta.trans.ref] `add_lvalue_reference_t`: `T&` if `T` is referenceable
(with reference collapsing, [dcl.ref]), otherwise `T`. -/
def addLvalueReference (q : QualType) : QualType :=
  if isReferenceable q then
    match q.ty with
    | .reference _ r => .unqual (.reference .lvalue r)
    | _ => .unqual (.reference .lvalue q)
  else q

/-- [meta.trans.ref] `add_rvalue_reference_t`: `T&&` if `T` is referenceable
(with reference collapsing, [dcl.ref]), otherwise `T`. -/
def addRvalueReference (q : QualType) : QualType :=
  if isReferenceable q then
    match q.ty with
    | .reference _ _ => q
    | _ => .unqual (.reference .rvalue q)
  else q

/-- [meta.trans.cv] `add_const_t` / the type `const T`: no effect on reference
and function types ([dcl.ref]/1, [dcl.fct]). -/
def addConst (q : QualType) : QualType :=
  match q.ty with
  | .reference .. | .function .. => q
  | _ => q.addCV .c

/-- The type `T&` written directly ([dcl.ref]): ill-formed (`none`) if `T` is
not referenceable. -/
def lrefTo (q : QualType) : Option QualType :=
  if isReferenceable q then some (addLvalueReference q) else none

/-- The type `T&&` written directly ([dcl.ref]): ill-formed (`none`) if `T`
is not referenceable. -/
def rrefTo (q : QualType) : Option QualType :=
  if isReferenceable q then some (addRvalueReference q) else none

/-- The type `const remove_reference_t<T>&` used by [concept.assignable],
[concept.equalitycomparable] and [concept.totallyordered]. -/
def constLRefOfRemoveRef (q : QualType) : Option QualType :=
  lrefTo (addConst (removeReference q))

/-- The type `cv T*` ([dcl.ptr]); ill-formed for reference types. -/
def pointerTo (q : QualType) : Option QualType :=
  if q.ty.isReference then none else some (.unqual (.pointer q))

/-- [basic.type.qualifier]: whether the type (or, for a reference, nothing)
is `const`-qualified at top level. -/
def isConst (q : QualType) : Bool := q.cv.const

/-! ## Types and value categories of expressions ([expr.type], [dcl.type.decltype]) -/

/-- The type (never a reference, [expr.type]/1) and value category
([basic.lval]) of an expression. -/
structure ExprTy where
  ty : QualType
  cat : ValueCategory
  deriving DecidableEq

namespace ExprTy

/-- [dcl.type.decltype]/1: `decltype((e))` is `T&` for an lvalue, `T&&` for an
xvalue and `T` for a prvalue of type `T`. -/
def decltypeParen (e : ExprTy) : QualType :=
  match e.cat with
  | .lvalue => .unqual (.reference .lvalue e.ty)
  | .xvalue => .unqual (.reference .rvalue e.ty)
  | .prvalue => e.ty

/-- The type and value category of any expression `e` such that
`decltype((e))` is `q` (the phrase "let `e` be an expression such that
`decltype((e))` is `T`" used throughout [concepts]). -/
def ofDecltype (q : QualType) : ExprTy :=
  match q.ty with
  | .reference .lvalue r => ⟨r, .lvalue⟩
  | .reference .rvalue r => ⟨r, .xvalue⟩
  | _ => ⟨q, .prvalue⟩

/-- [dcl.type.decltype]: `ofDecltype` inverts `decltypeParen` on expressions
of non-reference type ([expr.type]/1). -/
theorem ofDecltype_decltypeParen (e : ExprTy) (h : e.ty.ty.isReference = false) :
    ofDecltype (decltypeParen e) = e := by
  obtain ⟨⟨cv, t⟩, c⟩ := e
  cases c
  · rfl
  · rfl
  · cases t <;> first | rfl | (simp [QualType.ty, CppType.isReference] at h)

/-- [declval]: the type and value category of `declval<T>()`, whose return
type is `add_rvalue_reference_t<T>`. -/
def declval (q : QualType) : ExprTy := ofDecltype (addRvalueReference q)

/-- [expr.prim.id.unqual]: an *id-expression* naming a variable or parameter
declared with type `q` is an lvalue of type `remove_reference_t<q>`. -/
def idExpr (q : QualType) : ExprTy := ⟨removeReference q, .lvalue⟩

/-- [utility.as.const] `as_const(E)`: for an lvalue of type `T`, an lvalue of
type `const T`; the rvalue overload is deleted. -/
def asConst (e : ExprTy) : Option ExprTy :=
  match e.cat with
  | .lvalue => some ⟨addConst e.ty, .lvalue⟩
  | _ => none

/-- [forward] `std::move(E)`: an xvalue of the type of `E`. -/
def move (e : ExprTy) : ExprTy := ⟨e.ty, .xvalue⟩

end ExprTy

/-! ## Core-language oracles -/

/-- The binary operators whose validity the concepts of this unit ask about
([expr.assign], [expr.eq], [expr.rel]). -/
inductive BinOp where
  | assign | eq | ne | lt | gt | le | ge
  deriving Repr, DecidableEq, Inhabited

/-- [concept.default.init]/1: the context in which the validity of `T t;` is
judged: access checking as if in a context unrelated to `T`, and only the
immediate context of the variable initialization. -/
structure InitCheckContext where
  accessUnrelatedToT : Bool
  immediateContextOnly : Bool
  deriving Repr, DecidableEq

/-- Facts about a program that [concepts] consumes but that are owned by other
clauses. Each field names its owning subclause. -/
structure Lang where
  /-- [meta.rel] `is_base_of_v<Base, Derived>`. -/
  isBaseOf (base derived : QualType) : Bool
  /-- [meta.rel] `is_convertible_v<From, To>` ([conv.general]). -/
  isConvertible (src dst : QualType) : Bool
  /-- [expr.static.cast]: validity of `static_cast<To>(E)`. -/
  staticCastValid (dst : QualType) (e : ExprTy) : Bool
  /-- [meta.trans.other] `common_reference_t<T, U>`, if well-formed. -/
  commonReference : QualType → QualType → Option QualType
  /-- [meta.trans.other] `common_type_t<T, U>`, if well-formed. -/
  commonType : QualType → QualType → Option QualType
  /-- [meta.unary.prop] `is_nothrow_destructible_v<T>`. -/
  isNothrowDestructible : QualType → Bool
  /-- [meta.unary.prop] `is_constructible_v<T, Args...>`. -/
  isConstructible : QualType → List QualType → Bool
  /-- [meta.unary.prop] `is_nothrow_move_constructible_v<T>`. -/
  isNothrowMoveConstructible : QualType → Bool
  /-- [meta.unary.prop] `is_nothrow_move_assignable_v<T>`. -/
  isNothrowMoveAssignable : QualType → Bool
  /-- [dcl.init]: whether the variable definition `T t;` is well-formed when
  judged in the given context. -/
  varDefWellFormed : InitCheckContext → QualType → Bool
  /-- [expr.type.conv]: validity of the expression `T{}`. -/
  braceInitValid : QualType → Bool
  /-- [expr.assign], [expr.eq], [expr.rel], [over.match.oper]: `decltype((a op b))`
  if the expression is valid. -/
  binop : BinOp → ExprTy → ExprTy → Option QualType
  /-- [expr.unary.op], [over.match.oper]: `decltype((!a))` if valid. -/
  lnot : ExprTy → Option QualType
  /-- [func.invoke], [meta.trans.other]: `invoke_result_t<F, Args...>`, present
  exactly when `invoke(declval<F>(), declval<Args>()...)` is valid. -/
  invokeResult : QualType → List QualType → Option QualType
  /-- [concept.swappable]/2.1, [over.match]: whether `(void)swap(E1, E2)` is
  valid when overload resolution is performed in a context that includes
  `template<class T> void swap(T&, T&) = delete;` and no declaration of
  `ranges::swap`; if so, the value of `noexcept` of that expression. -/
  adlSwap : ExprTy → ExprTy → Option Bool
  /-- [term.literal.type]: `T` is a literal type. -/
  isLiteral : QualType → Bool
  /-- [defns.const.subexpr]: both `E1 = std::move(E2)` and `E2 = std::move(E1)`
  are constant subexpressions. -/
  moveAssignsConstant : ExprTy → ExprTy → Bool
  /-- [defns.const.subexpr]: the full-expressions of the initializers of
  `T t1(std::move(E1)); T t2(std::move(E2));` are constant subexpressions. -/
  moveInitsConstant : ExprTy → ExprTy → Bool

/-- A *type-constraint* `{ E } -> C` of a compound requirement
([expr.prim.req.compound]): `E` is valid and `C<decltype((E))>` is satisfied. -/
def compoundReq (r : Option QualType) (c : QualType → Bool) : Bool :=
  match r with
  | some t => c t
  | none => false

end CppStd.Concepts.Part01
