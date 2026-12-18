import CppStd.Ub.Part01.Basic

/-!
# Annex [ub.expr]: undefined behavior in [expr]
-/

namespace CppStd.Ub.Part01

set_option maxRecDepth 8000

/-! ## Arithmetic results ([ub:expr.expr.eval], [ub:expr.mul.*], [ub:expr.shift.neg.and.width]) -/

/-- Decidable version of `Implementation.representable`. -/
def representableB (I : Implementation) (t : Fundamental) (v : Int) : Bool :=
  decide (I.representable t v)

/-- The mathematical result of evaluating an expression: `none` when the result
is not mathematically defined (division by zero). -/
def MathResult := Option Int

/-- [ub:expr.expr.eval]/1: if during the evaluation of an expression the result
is not mathematically defined or not in the range of representable values for
its type, the behavior is undefined. -/
def evalResultUndefined (I : Implementation) (t : Fundamental) (r : MathResult) : Bool :=
  match r with
  | none => true
  | some v => !representableB I t v

/-- The example of [ub:expr.expr.eval]/2 with `std::int32_t` = `int`:
`INT_MAX + 1`, `INT_MIN / -1` and `INT_MIN * -1` are not representable. -/
example : evalResultUndefined impl32 .int (some 2147483648) = true := by decide

example : evalResultUndefined impl32 .int (some (-2147483648 / -1)) = true := by decide

example : evalResultUndefined impl32 .int (some (-2147483648 * -1)) = true := by decide

example : evalResultUndefined impl32 .int (some 2147483647) = false := by decide

/-- A `float` type without NaN or infinities, as assumed by the example of
[ub:expr.expr.eval]/3. -/
def floatNoInf : FPType where
  maxFinite := 2 ^ 127
  hasInf := false

/-- Overflow of a floating-point result: not in the range of `float`. -/
def fpResultUndefined (t : FPType) (v : FPVal) : Bool := !FPVal.inRange t v

/-- The example of [ub:expr.expr.eval]/3: `FLT_MAX * 2` overflows. -/
example : fpResultUndefined floatNoInf (.fin (2 ^ 128) 0) = true := by decide

/-- A `double` type with a wider range than `floatNoInf`, without infinities. -/
def doubleNoInf : FPType where
  maxFinite := 2 ^ 200
  hasInf := false

/-- [ub:conv.double.out.of.range]/1: converting a floating-point value to a
type that cannot represent it and does not have two adjacent values in the
destination type (no infinity to clamp towards) is undefined. -/
def fpConvertOutOfRange (dst : FPType) (v : FPVal) : Bool :=
  !FPVal.inRange dst v && !dst.hasInf

/-- The example of [ub:conv.double.out.of.range]/2: `DBL_MAX` converted to
`float` without infinities. -/
example : fpConvertOutOfRange floatNoInf (.fin (2 ^ 128) 0) = true := by decide

/-- A value within range has adjacent values and converts with defined
behavior. -/
example : fpConvertOutOfRange floatNoInf (.fin 4 0) = false := by decide

/-- A `float` type whose range is narrower than that of `unsigned long long`
and has no infinity, as assumed by the example of [ub:conv.fpint.int.not.represented]. -/
def smallFloat : FPType where
  maxFinite := 2 ^ 24
  hasInf := false

/-- [ub:conv.fpint.int.not.represented]/1: converting a value of integer or
unscoped enumeration type to a floating-point type when the value is not
representable in the destination type is undefined. -/
def intToFPUndefined (t : FPType) (n : Int) : Bool := !FPVal.intInFPRange t n

/-- The example of [ub:conv.fpint.int.not.represented]/2. -/
example : intToFPUndefined smallFloat (2 ^ 64 - 1) = true := by decide

/-- The example of [ub:conv.fpint.float.not.represented]/2: `2^31`, infinities
and NaN are not representable as `std::int32_t`; `-0.5` truncates to 0. -/
example : FPVal.fpToIntUndefined impl32 .int (.fin 2147483648 0) = true := by decide

example : FPVal.fpToIntUndefined impl32 .int .inf = true := by decide

example : FPVal.fpToIntUndefined impl32 .int .ninf = true := by decide

example : FPVal.fpToIntUndefined impl32 .int .nan = true := by decide

example : FPVal.fpToIntUndefined impl32 .int (.fin (-1) 1) = false := by decide

/-- Division by zero is not mathematically defined ([ub:expr.mul.div.by.zero]/1). -/
def divByZero (a b : Int) : MathResult := if b == 0 then none else some (a / b)

example : evalResultUndefined impl32 .int (divByZero 1 0) = true := by decide

example : evalResultUndefined impl32 .int (divByZero 1 2) = false := by decide

def entryDivByZero : UBEntry :=
  ub "expr.mul.div.by.zero" "ub.expr" (evalResultUndefined impl32 .int (divByZero 1 0) = true)

/-- [ub:expr.mul.representable.type.result]/1: if the quotient `a / b` is
representable in the type of the result, `(a / b) * b + a % b` equals `a`;
otherwise the behavior of both `a / b` and `a % b` is undefined. -/
def divModDefined (I : Implementation) (t : Fundamental) (a b : Int) : Bool :=
  representableB I t (a / b) ∧ b != 0

/-- The identity holds in `Int` whenever `b ≠ 0`. -/
theorem divMod_identity (a b : Int) : (a / b) * b + a % b = a := by
  rw [Int.mul_comm]
  exact Int.mul_ediv_add_emod a b

/-- The example of [ub:expr.mul.representable.type.result]/2: `INT_MIN / -1` and
`INT_MIN % -1` are undefined. -/
example : divModDefined impl32 .int (-2147483648) (-1) = false := by decide

example : divModDefined impl32 .int 7 2 = true := by decide

#guard (7 / 2 : Int) * 2 + 7 % 2 = 7

/-- [ub:expr.shift.neg.and.width]/1: shifting by a negative amount or by an
amount ≥ the width of the (promoted) type is undefined. -/
def shiftUndefined (I : Implementation) (t : Fundamental) (n : Int) : Bool :=
  n < 0 ∨ (I.width t : Int) ≤ n

/-- The example of [ub:expr.shift.neg.and.width]/2. -/
example : shiftUndefined impl32 .unsignedInt (-1) = true := by decide

example : shiftUndefined impl32 .unsignedInt 32 = true := by decide

example : shiftUndefined impl32 .unsignedInt 31 = false := by decide

/-! ## Pointer arithmetic ([ub:expr.add.*]) -/

/-- [ub:expr.add.out.of.bounds]/1: creating an out of bounds pointer (index
greater than the number of elements) is undefined. -/
def pointerArithDefined (index : Nat) (length : Nat) : Bool := index ≤ length

/-- The example of [ub:expr.add.out.of.bounds]/2: `arr + 11` for `arr` of
length 10. -/
example : pointerArithDefined 11 10 = false := by decide

/-- `arr + 10` (one past the end) is defined. -/
example : pointerArithDefined 10 10 = true := by decide

/-- [ub:expr.add.sub.pointers.rep]/1: subtracting two pointers whose difference
is not representable in `std::ptrdiff_t` is undefined. -/
def ptrdiffRep (I : Implementation) (d : Int) : Bool := representableB I .long d

/-- The example of [ub:expr.add.sub.pointers.rep]/2: an array of
`PTRDIFF_MAX + 1` bytes. -/
example : ptrdiffRep impl32 (2 ^ 63) = false := by decide

/-- [ub:expr.add.sub.diff.pointers]/1: subtracting pointers that are not part
of the same array is undefined. -/
def sameArray (p q : PtrVal) : Bool :=
  p.addr.isSome && q.addr.isSome && p.ty == q.ty && sameArrayRegion p q
where sameArrayRegion (p q : PtrVal) : Bool :=
  (p.addr.getD 0 / 16) == (q.addr.getD 0 / 16)

/-- The example of [ub:expr.add.sub.diff.pointers]/2: `x` and `y` are different
arrays; `p1 - p2` is undefined. -/
example : sameArray (PtrVal.mk (some 0) (.unqual (.fundamental .int)))
    (PtrVal.mk (some 16) (.unqual (.fundamental .int))) = false := by decide

/-- Pointers into one array can be subtracted. -/
example : sameArray (PtrVal.mk (some 0) (.unqual (.fundamental .int)))
    (PtrVal.mk (some 4) (.unqual (.fundamental .int))) = true := by decide

/-- [ub:expr.add.not.similar]/1: adding or subtracting `P` and `Q` where one has
type "pointer to cv T" and `T` is not similar to the array element type is
undefined. -/
def addNotSimilar (T : QualType) (elementType : QualType) : Bool := !Similar T elementType

/-- The example of [ub:expr.add.not.similar]/2: `const S*` stepping over a
`T[]`. -/
example : addNotSimilar (.unqual (.class_ ⟨1⟩)) (.unqual (.class_ ⟨2⟩)) = true := by decide

/-! ## Lvalues, references and aliasing -/

/-- [ub:expr.basic.lvalue.strict.aliasing.violation]/1: accessing the stored
value of an object of dynamic type `T` through a glvalue whose type is not
similar to `T` (or its corresponding signed or unsigned types) is undefined. -/
def strictAliasingUndefined (Tobj : CppType) (Tref : QualType) : Bool :=
  !(Similar (.unqual Tobj) Tref || correspondingSignedOrUnsigned Tobj Tref.ty)

/-- The example of [ub:expr.basic.lvalue.strict.aliasing.violation]/2: an
`int` object accessed through `float*`. -/
example : strictAliasingUndefined (.fundamental .int) (.unqual (.fundamental .float)) = true := by decide

/-- Accessing an `int` object through an `unsigned int` glvalue is defined. -/
example : strictAliasingUndefined (.fundamental .int) (.unqual (.fundamental .unsignedInt)) = false := by decide

/-- [ub:expr.basic.lvalue.union.initialization]/1: a defaulted copy/move
constructor or copy/move assignment of a union with an argument that is not an
object of a similar type within its lifetime is undefined. -/
inductive UnionOp where
  | copyCtor | moveCtor | copyAssign | moveAssign
  deriving Repr, DecidableEq, Inhabited

def defaultedUnionOpUndefined (unionTy : CppType) (defaulted : Bool) (arg : Object) : Bool :=
  defaulted && !(Similar (.unqual arg.ty) (.unqual unionTy) && arg.lifetime == .within)

/-- The example of [ub:expr.basic.lvalue.union.initialization]/2: `U o =
reinterpret_cast<U&>(u)` where `u` is a `char` array with no `U` object in it. -/
example : defaultedUnionOpUndefined (.class_ ⟨3⟩) true
    { id := 1, ty := .array (.unqual (.fundamental .char)) (some 4), cv := {}, storage := { addr := 0, size := 4 },
      align := 1, lifetime := .within, nestedIn := none } = true := by decide

/-- [ub:expr.type.reference.lifetime]/1: evaluating a reference when an
equivalent use of a pointer denoting the same object would be invalid is
undefined. -/
def referenceEvalUndefined (ptrUseValid : Bool) : Bool := !ptrUseValid

/-- [ub:expr.ref.member.not.similar]/1: in `E1.E2` with `E2` a non-static
member, undefined if `E1` refers to an object whose type is not similar to the
type of `E1`. -/
def memberAccessUndefined (E1type : QualType) (obj : Object) : Bool :=
  !Similar E1type (.unqual obj.ty)

/-- The example of [ub:expr.ref.member.not.similar]/2: `reinterpret_cast<B&>(a).j`
where `a` is an `A`. -/
example : memberAccessUndefined (.unqual (.class_ ⟨5⟩))
    { id := 1, ty := .class_ ⟨4⟩, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none } = true := by decide

/-- [ub:conv.lval.valid.representation]/1: lvalue-to-rvalue conversion on an
object whose value representation is not valid for its type is undefined. -/
def ValueRepresentationValid : Fundamental → Nat → Bool
  | .bool, n => n == 0 || n == 1
  | _, _ => true

/-- The example of [ub:conv.lval.valid.representation]/2: a `bool` holding the
representation `42`. -/
example : ValueRepresentationValid .bool 42 = false := by decide

/-- [ub:conv.array.dissimilar.type]/1: array-to-pointer conversion on an
expression that refers to an object whose type is not similar to the type of
the expression is undefined. -/
example : Similar (.mk {} (.array (.unqual (.fundamental .int)) (some 2)))
    (.mk {} (.array (.unqual (.fundamental .int)) (some 4))) = false := by decide

/-- [ub:conv.ptr.virtual.base]/1: converting a pointer to a derived class to a
pointer to a virtual base class that does not point to a valid object within
its lifetime is undefined. -/
def virtualBaseConversionUndefined (p : PtrVal) (baseObj : Object) : Bool :=
  !pointsTo p baseObj || !(baseObj.lifetime == .within)

/-- The example of [ub:conv.ptr.virtual.base]/2: `ds + 1`, one past the end of
`D ds[1]`, has no `B` subobject. -/
example : virtualBaseConversionUndefined (PtrVal.mk (some 8) (.unqual (.class_ ⟨7⟩)))
    { id := 1, ty := .class_ ⟨6⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .within, nestedIn := none } = true := by decide

/-- [ub:conv.member.missing.member]/1: converting a pointer to a member of a
base class to a pointer to member of a derived class that could not contain
that member is undefined. -/
def memberPtrConversionUndefined (h : ClassHierarchy) (containing derived : EntityId) : Bool :=
  !(isBaseOrSelf h containing derived || isBaseOf h derived containing)

/-- The example of [ub:conv.member.missing.member]/2: `int (D2::*)` from a
member of `D1`, where `D1` and `D2` are siblings. -/
def hier1 : ClassHierarchy :=
  .mk' [{ derived := ⟨1⟩, base := ⟨9⟩, virtual := false }, { derived := ⟨2⟩, base := ⟨9⟩, virtual := false }]
    (fun e => if e.id == 9 then 0 else 1) (by decide)

example : memberPtrConversionUndefined hier1 ⟨1⟩ ⟨2⟩ = true := by decide

/-- Converting to the class that contains the member is defined. -/
example : memberPtrConversionUndefined hier1 ⟨1⟩ ⟨1⟩ = false := by decide

/-- [ub:expr.static.cast.does.not.contain.original.member]/1: a pointer to
member of derived class `D` can be cast to a pointer to member of base class
`B` as long as `B` contains the original member, or is a base or derived class
of the class containing the original member; otherwise undefined. -/
def memberPtrUpcastUndefined (h : ClassHierarchy) (containing : EntityId) (B : EntityId) : Bool :=
  !(isBaseOrSelf h B containing || isBaseOf h containing B)

/-- The example of [ub:expr.static.cast.does.not.contain.original.member]/2:
`D : A, B` with member `c` in `A`; casting `&D::c` to `int B::*` is undefined
since `B` does not contain `c`. -/
def hier2 : ClassHierarchy :=
  .mk' [{ derived := ⟨10⟩, base := ⟨11⟩, virtual := false }, { derived := ⟨10⟩, base := ⟨12⟩, virtual := false }]
    (fun e => if e.id == 10 then 2 else 1) (by decide)

example : memberPtrUpcastUndefined hier2 ⟨11⟩ ⟨12⟩ = true := by decide

example : memberPtrUpcastUndefined hier2 ⟨11⟩ ⟨10⟩ = false := by decide

/-! ## Function calls and references ([ub:expr.call.different.type], [ub:dcl.ref.incompatible.function]) -/

/-- [ub:expr.call.different.type]/1: calling a function through an expression
whose function type is not call-compatible with the function's definition is
undefined. -/
def callThroughIncompatibleTypeUndefined (call func : CppType) : Bool := !CallCompatible call func

/-- The example of [ub:expr.call.different.type]/2: `int(*)(float)` called as
`int(*)(int)`. -/
example : callThroughIncompatibleTypeUndefined (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .int)] false {} none false)
    (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .float)] false {} none false) = true := by decide

/-- Calling through the same type is defined. -/
example : callThroughIncompatibleTypeUndefined (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .int)] false {} none false)
    (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .int)] false {} none false) = false := by decide

/-! ## Casts ([ub:expr.static.cast.*], [ub:expr.dynamic.cast.*], [ub:expr.reinterpret.cast.invalid.pointer.value]) -/

/-- [ub:expr.static.cast.base.class]/1: a glvalue of type `B` can be cast to
"reference to `D`" if `B` is a base class of `D`; otherwise undefined. -/
def baseToDerivedRefUndefined (h : ClassHierarchy) (B D : EntityId) : Bool := !isBaseOf h D B

/-- The example of [ub:expr.static.cast.base.class]/2: a `D1` object accessed as
`D2&` where both derive from `B`. -/
example : baseToDerivedRefUndefined hier1 ⟨9⟩ ⟨1⟩ = false := by decide

example : baseToDerivedRefUndefined hier1 ⟨9⟩ ⟨2⟩ = false := by decide

/-- The example's cast is undefined because the object is a `D1`, not a `D2`:
`static_cast<D2&>(b)` where `b` denotes a `D1`. -/
def downcastRefDefined (h : ClassHierarchy) (objType D : EntityId) : Bool := isBaseOrSelf h objType D

example : downcastRefDefined hier1 ⟨1⟩ ⟨2⟩ = false := by decide

/-- [ub:expr.static.cast.downcast.wrong.derived.type]/1: casting a pointer to a
base class to a pointer to a derived class when there is no enclosing object of
that derived class at the location is undefined. -/
def downcastPtrUndefined (h : ClassHierarchy) (enclosing D : EntityId) : Bool :=
  !isBaseOrSelf h enclosing D

/-- The example of [ub:expr.static.cast.downcast.wrong.derived.type]/2:
`static_cast<D2*>(bp)` where `bp` points to a `D1`. -/
example : downcastPtrUndefined hier1 ⟨1⟩ ⟨2⟩ = true := by decide

example : downcastPtrUndefined hier1 ⟨1⟩ ⟨1⟩ = false := by decide

/-- [ub:expr.static.cast.enum.outside.range]/1: for an enumeration without fixed
underlying type, a value outside the range of enumeration values
([dcl.enum]/8) is undefined when cast to the enumeration type. -/
def enumCastUndefined (fixed : Bool) (values : List Int) (v : Int) : Bool :=
  !fixed && !inEnumRange (enumIsSigned values) values v

/-- `enum A { e1 = 1, e2 }`: the values of the enumeration are `0..3`. -/
example : inEnumRange false [1, 2] 3 = true := by decide

/-- `static_cast<A>(4)` is undefined. -/
example : enumCastUndefined false [1, 2] 4 = true := by decide

/-- `static_cast<A>(2)` is defined. -/
example : enumCastUndefined false [1, 2] 2 = false := by decide

#guard enumWidth false [1, 2] = 2

/-- [ub:expr.static.cast.fp.outside.range]/1: an explicit conversion of a
floating-point value outside the range of the target type is undefined. -/
example : fpResultUndefined floatNoInf (.fin (2 ^ 131) 0) = true := by decide

/-- [ub:expr.dynamic.cast.pointer.lifetime]/1: `dynamic_cast` on a non-null
pointer to a polymorphic object of the wrong type, or to an object not within
its lifetime, is undefined. -/
def dynCastPtrUndefined (h : ClassHierarchy) (p : PtrVal) (o : Object) (objClass target : EntityId) : Bool :=
  p.addr.isSome && (!(o.lifetime == .within) || !isBaseOrSelf h objClass target)

/-- The example of [ub:expr.dynamic.cast.pointer.lifetime]/2: `bp->~B()` then
`dynamic_cast<D*>(bp)`. -/
example : dynCastPtrUndefined hier1 (PtrVal.mk (some 0) (.unqual (.class_ ⟨9⟩)))
    { id := 1, ty := .class_ ⟨9⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .ended, nestedIn := none } ⟨9⟩ ⟨1⟩ = true := by decide

/-- [ub:expr.dynamic.cast.glvalue.lifetime]/1: `dynamic_cast` on a reference
denoting an object of a type not similar to the referenced type, or to an
object not within its lifetime, is undefined. -/
def dynCastRefUndefined (h : ClassHierarchy) (g : Glvalue) (o : Object) (objClass target : EntityId) : Bool :=
  (!(o.lifetime == .within) || !Similar g.ty (.unqual o.ty)) && !isBaseOrSelf h objClass target

/-- [ub:expr.reinterpret.cast.invalid.pointer.value]/1: converting an integral
or enumeration value to a pointer when at least one pointer value converts to
that value but none gives the program defined behavior is undefined. -/
def intToPointerUndefined (v : Nat) (candidates : List Object) (definedWith : PtrVal → Object → Bool) : Bool :=
  candidates.any (fun o => o.addr == v) && !candidates.any (fun o => definedWith (PtrVal.mk (some v) (.unqual o.ty)) o)

/-- The example of [ub:expr.reinterpret.cast.invalid.pointer.value]/2: `pval` is
`(&x)+1`; if it equals `&y` then `q` is `&y` but `q - 1` is undefined, and if
`q` is `(&x)+1` then `*q` is undefined. -/
def reinterpretExample (pvalIsY : Bool) : Bool :=
  if pvalIsY then
    intToPointerUndefined 0
      [{ id := 1, ty := .fundamental .int, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }]
      (fun p o => Similar p.ty (.unqual o.ty) && p.addr == some o.addr && false)
  else
    intToPointerUndefined 0
      [{ id := 1, ty := .fundamental .int, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }]
      (fun _ _ => false)

/-- In both branches of the example the conversion is undefined. -/
example : reinterpretExample true = true := by decide

example : reinterpretExample false = true := by decide

/-! ## Dereference, new and delete -/

/-- [ub:expr.unary.dereference]/1: dereferencing a pointer that does not point to
an object or function is undefined. -/
def derefUndefined (objs : List Object) (p : PtrVal) : Bool :=
  p.addr.isNone || !objs.any (fun o => pointsTo p o)

/-- The example of [ub:expr.unary.dereference]/2: `*nullptr`. -/
example : derefUndefined [] (PtrVal.mk none (.unqual (.fundamental .int))) = true := by decide

/-- The example of [ub:basic.compound.invalid.pointer] is also a dereference
of a pointer that no longer points to an object. -/
example : derefUndefined [] (PtrVal.mk (some 0) (.unqual (.fundamental .int))) = true := by decide

/-- Dereferencing a pointer to an existing object is defined. -/
example : derefUndefined
    [{ id := 1, ty := .fundamental .int, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }]
    (PtrVal.mk (some 0) (.unqual (.fundamental .int))) = false := by decide

/-- [ub:expr.new.non.allocating.null]/1: if the allocation function is a
non-allocating form that returns null, the behavior is undefined. -/
def nonAllocatingNewUndefined (res : AllocResult) : Bool := res.isNone

/-- The example of [ub:expr.new.non.allocating.null]/2: `operator new(size, ptr)`
returning `nullptr`. -/
example : nonAllocatingNewUndefined none = true := by decide

/-- The kind of a `new`-expression ([expr.new]). -/
inductive NewKind where
  /-- Single object. -/
  | single
  /-- Array. -/
  | array
  deriving Repr, DecidableEq, Inhabited

/-- [ub:expr.delete.mismatch]/1 and [ub:expr.delete.array.mismatch]/1: a
delete-expression must match the kind of the `new`-expression. -/
def deleteKindDefined (allocKind deleteKind : NewKind) : Bool := allocKind == deleteKind

/-- `delete x` where `x = new int[10]` is undefined. -/
example : deleteKindDefined .array .single = false := by decide

/-- `delete[] x` where `x = new int` is undefined. -/
example : deleteKindDefined .single .array = false := by decide

example : deleteKindDefined .single .single = true := by decide

/-- [ub:expr.delete.dynamic.type.differ]/1: if the static type of the object
differs from its dynamic type and the selected deallocation function is not a
destroying operator delete, the static type shall be a base class of the
dynamic type and have a virtual destructor; otherwise undefined. -/
def deleteDynamicTypeDefined (h : ClassHierarchy) (staticTy dynTy : EntityId) (destroying : Bool)
    (virtualDtor : Bool) : Bool :=
  staticTy == dynTy || (destroying || (isBaseOf h dynTy staticTy && virtualDtor))

/-- The example of [ub:expr.delete.dynamic.type.differ]/2: `delete b` where `b`
points to a `D` without a virtual destructor. -/
example : deleteDynamicTypeDefined hier1 ⟨9⟩ ⟨1⟩ false false = false := by decide

/-- With a virtual destructor the deletion is defined. -/
example : deleteDynamicTypeDefined hier1 ⟨9⟩ ⟨1⟩ false true = true := by decide

/-- [ub:expr.delete.dynamic.array.dynamic.type.differ]/1: in an array
delete-expression, a dynamic type differing from the static type is
undefined. -/
def arrayDeleteDynamicTypeDefined (staticTy dynTy : EntityId) : Bool := staticTy == dynTy

/-- The example of [ub:expr.delete.dynamic.array.dynamic.type.differ]/2:
`delete[] bp` where `bp` is a `B*` to `D[i]` objects. -/
example : arrayDeleteDynamicTypeDefined ⟨9⟩ ⟨1⟩ = false := by decide

/-! ## Pointer-to-member operations -/

/-- [ub:expr.mptr.oper.not.contain.member]/1: in `E1.*E2`, undefined if `E1`
refers to an object whose type is not similar to the type of `E1`, or whose most
derived object does not contain the member referred to by `E2`. -/
def mptrDerefUndefined (h : ClassHierarchy) (E1type : QualType) (obj : Object) (mostDerived : EntityId)
    (memberClass : EntityId) : Bool :=
  !Similar E1type (.unqual obj.ty) || !isBaseOrSelf h mostDerived memberClass

/-- The example of [ub:expr.mptr.oper.not.contain.member]/2: `c.*pc` where the
member is `D::x` and `C` does not contain it; and `reinterpret_cast<A&>(b).*pa`. -/
def hier3 : ClassHierarchy :=
  .mk' [{ derived := ⟨20⟩, base := ⟨21⟩, virtual := false }] (fun e => if e.id == 20 then 1 else 0) (by decide)

example : mptrDerefUndefined hier3 (.unqual (.class_ ⟨21⟩))
    { id := 1, ty := .class_ ⟨21⟩, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }
    ⟨21⟩ ⟨20⟩ = true := by decide

example : mptrDerefUndefined hier3 (.unqual (.class_ ⟨22⟩))
    { id := 1, ty := .class_ ⟨23⟩, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }
    ⟨23⟩ ⟨23⟩ = true := by decide

/-- [ub:expr.mptr.oper.member.func.null]/1: if the second operand of `.*` is the
null member pointer value, the behavior is undefined. -/
def nullMptrDerefUndefined (p : PtrVal) : Bool := p.addr.isNone

/-- The null member pointer value ([conv.mem]). -/
def nullMemberPointer : PtrVal := ⟨none, .unqual (.fundamental .int)⟩

/-- The example of [ub:expr.mptr.oper.member.func.null]/2: `(cs.*pm)()` with
`pm == nullptr`. -/
example : nullMptrDerefUndefined nullMemberPointer = true := by decide

/-! ## Assignment -/

/-- [ub:expr.assign.overlap]/1: overlap in the storage between the source and
the destination of an assignment can result in undefined behavior. -/
def assignOverlap (dst src : Region) : Bool :=
  !(Object.disjoint { storage := dst, ty := .fundamental .int, cv := {}, align := 1, id := 0, lifetime := .within, nestedIn := none }
      { storage := src, ty := .fundamental .int, cv := {}, align := 1, id := 1, lifetime := .within, nestedIn := none })

/-- The behavior of an overlapping assignment is not guaranteed defined. -/
theorem assignOverlap_behavior (dst src : Region) (_h : assignOverlap dst src = true) :
    BehaviorClass.undefined ∈ [BehaviorClass.undefined, BehaviorClass.unspecified] := by
  simp

/-- The example of [ub:expr.assign.overlap]/2: `x = *c` where `c` aliases `x`. -/
example : assignOverlap { addr := 0, size := 4 } { addr := 0, size := 1 } = true := by decide

example : assignOverlap { addr := 0, size := 4 } { addr := 4, size := 1 } = false := by decide

/-! ## The entries of [ub.expr] -/

/-- The entries of [ub.expr], in order of appearance; each circumstance is
instantiated with the example of the draft. -/
def exprEntries : List UBEntry :=
  let h := hier1
  [ub "expr.expr.eval" "ub.expr" (evalResultUndefined impl32 .int (some 2147483648) = true),
   ub "expr.basic.lvalue.strict.aliasing.violation" "ub.expr"
     (strictAliasingUndefined (.fundamental .int) (.unqual (.fundamental .float)) = true),
   ub "expr.basic.lvalue.union.initialization" "ub.expr" (defaultedUnionOpUndefined (.class_ ⟨3⟩) true
      { id := 1, ty := .array (.unqual (.fundamental .char)) (some 4), cv := {}, storage := { addr := 0, size := 4 },
        align := 1, lifetime := .within, nestedIn := none } = true),
   ub "expr.type.reference.lifetime" "ub.expr" (referenceEvalUndefined false = true),
   ub "conv.lval.valid.representation" "ub.expr" (ValueRepresentationValid .bool 42 = false),
   ub "conv.array.dissimilar.type" "ub.expr"
     (Similar (.mk {} (.array (.unqual (.fundamental .int)) (some 2))) (.mk {} (.array (.unqual (.fundamental .int)) (some 4))) = false),
   ub "conv.double.out.of.range" "ub.expr" (fpConvertOutOfRange floatNoInf (.fin (2 ^ 128) 0) = true),
   ub "conv.fpint.float.not.represented" "ub.expr" (FPVal.fpToIntUndefined impl32 .int (.fin 2147483648 0) = true),
   ub "conv.fpint.int.not.represented" "ub.expr" (intToFPUndefined smallFloat (2 ^ 64 - 1) = true),
   ub "conv.ptr.virtual.base" "ub.expr" (virtualBaseConversionUndefined (PtrVal.mk (some 8) (.unqual (.class_ ⟨7⟩)))
      { id := 1, ty := .class_ ⟨6⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .within, nestedIn := none } = true),
   ub "conv.member.missing.member" "ub.expr" (memberPtrConversionUndefined h ⟨1⟩ ⟨2⟩ = true),
   ub "expr.call.different.type" "ub.expr" (callThroughIncompatibleTypeUndefined
      (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .int)] false {} none false)
      (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .float)] false {} none false) = true),
   ub "expr.ref.member.not.similar" "ub.expr" (memberAccessUndefined (.unqual (.class_ ⟨5⟩))
      { id := 1, ty := .class_ ⟨4⟩, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none } = true),
   ub "expr.dynamic.cast.pointer.lifetime" "ub.expr" (dynCastPtrUndefined h (PtrVal.mk (some 0) (.unqual (.class_ ⟨9⟩)))
      { id := 1, ty := .class_ ⟨9⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .ended, nestedIn := none } ⟨9⟩ ⟨1⟩ = true),
   ub "expr.dynamic.cast.glvalue.lifetime" "ub.expr" (dynCastRefUndefined h ⟨1, .unqual (.class_ ⟨9⟩)⟩
      { id := 1, ty := .class_ ⟨9⟩, cv := {}, storage := { addr := 0, size := 8 }, align := 4, lifetime := .ended, nestedIn := none } ⟨9⟩ ⟨1⟩ = true),
   ub "expr.static.cast.base.class" "ub.expr" (downcastRefDefined h ⟨1⟩ ⟨2⟩ = false),
   ub "expr.static.cast.enum.outside.range" "ub.expr" (enumCastUndefined false [1, 2] 4 = true),
   ub "expr.static.cast.fp.outside.range" "ub.expr" (fpResultUndefined floatNoInf (.fin (2 ^ 131) 0) = true),
   ub "expr.static.cast.downcast.wrong.derived.type" "ub.expr" (downcastPtrUndefined h ⟨1⟩ ⟨2⟩ = true),
   ub "expr.static.cast.does.not.contain.original.member" "ub.expr" (memberPtrUpcastUndefined hier2 ⟨11⟩ ⟨12⟩ = true),
   ub "expr.reinterpret.cast.invalid.pointer.value" "ub.expr" (reinterpretExample true = true),
   ub "expr.unary.dereference" "ub.expr" (derefUndefined [] (PtrVal.mk none (.unqual (.fundamental .int))) = true),
   ub "expr.new.non.allocating.null" "ub.expr" (nonAllocatingNewUndefined none = true),
   ub "expr.delete.mismatch" "ub.expr" (deleteKindDefined .array .single = false),
   ub "expr.delete.array.mismatch" "ub.expr" (deleteKindDefined .single .array = false),
   ub "expr.delete.dynamic.type.differ" "ub.expr" (deleteDynamicTypeDefined h ⟨9⟩ ⟨1⟩ false false = false),
   ub "expr.delete.dynamic.array.dynamic.type.differ" "ub.expr" (arrayDeleteDynamicTypeDefined ⟨9⟩ ⟨1⟩ = false),
   ub "expr.mptr.oper.not.contain.member" "ub.expr" (mptrDerefUndefined hier3 (.unqual (.class_ ⟨21⟩))
      { id := 1, ty := .class_ ⟨21⟩, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }
      ⟨21⟩ ⟨20⟩ = true),
   ub "expr.mptr.oper.member.func.null" "ub.expr" (nullMptrDerefUndefined nullMemberPointer = true),
   ub "expr.mul.div.by.zero" "ub.expr" (evalResultUndefined impl32 .int (divByZero 1 0) = true),
   ub "expr.mul.representable.type.result" "ub.expr" (divModDefined impl32 .int (-2147483648) (-1) = false),
   ub "expr.add.out.of.bounds" "ub.expr" (pointerArithDefined 11 10 = false),
   ub "expr.add.sub.pointers.rep" "ub.expr" (ptrdiffRep impl32 (2 ^ 63) = false),
   ub "expr.add.sub.diff.pointers" "ub.expr" (sameArray (PtrVal.mk (some 0) (.unqual (.fundamental .int)))
      (PtrVal.mk (some 16) (.unqual (.fundamental .int))) = false),
   ub "expr.add.not.similar" "ub.expr" (addNotSimilar (.unqual (.class_ ⟨1⟩)) (.unqual (.class_ ⟨2⟩)) = true),
   ub "expr.shift.neg.and.width" "ub.expr" (shiftUndefined impl32 .unsignedInt 32 = true),
   ub "expr.assign.overlap" "ub.expr" (assignOverlap { addr := 0, size := 4 } { addr := 0, size := 1 } = true)]

theorem exprEntries_section : ∀ e ∈ exprEntries, e.annexSection = "ub.expr" := by
  intro e he
  simp only [exprEntries, List.mem_cons] at he
  repeat' (rcases he with rfl | he)
  all_goals first | rfl | (rename_i he; cases he)

end CppStd.Ub.Part01
