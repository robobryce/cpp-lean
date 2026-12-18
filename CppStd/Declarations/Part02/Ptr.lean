import CppStd.Declarations.Part02.Meaning

/-!
# [dcl.ptr]: Pointers

The type denoted by `* cv D1` ([dcl.ptr]/1), the example of /2 as checks of
types and of well-formed assignments, and the notes of /3 as predicates.
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.ptr]/1: the pointer declarator -/

/-- The pointee of a pointer type (the type itself if it is not a pointer). -/
def pointee (q : QualType) : QualType :=
  match q.ty with
  | .pointer p => p
  | _ => q

/-- cv-qualifiers at each level of a pointer chain, outermost first, ending
with the ultimate (non-pointer) type's cv-qualifiers, computed with `fuel`. -/
def pointerLevels (fuel : Nat) (q : QualType) : List CV :=
  match fuel, q.ty with
  | 0, _ => [q.cv]
  | n + 1, .pointer p => q.cv :: pointerLevels n p
  | _, _ => [q.cv]

/-- The cv-qualifiers at each level of a pointer chain of depth at most 8. -/
def levels (q : QualType) : List CV := pointerLevels 8 q

/-- The ultimate type of a chain of pointers of depth at most 8. -/
def ultimateType (fuel : Nat) (q : QualType) : CppType :=
  match fuel, q.ty with
  | 0, _ => q.ty
  | n + 1, .pointer p => ultimateType n p
  | _, _ => q.ty

/-- A pointer type is not a reference type. -/
theorem pointer_not_reference (T : QualType) : (CppType.pointer T).isReference = false := by
  cases T with
  | mk c t => cases t <;> rfl

/-- [dcl.ptr]/1: in a declaration `T D` where `D` has the form
`* attribute-specifier-seq opt cv-qualifier-seq opt D1`, the type of the
declarator-id in `D` is "derived-declarator-type-list cv-qualifier-seq pointer
to `T`", where the type in `T D1` is "derived-declarator-type-list `T`". -/
theorem typeOf_star (cv : CV) (a : AttrSeq) (d : Declarator) (T : QualType) :
    typeOf (.op (.star cv a) d) T = typeOf d (QualType.mk cv (CppType.pointer T)) := by
  simp [typeOf]

/-- The cv-qualifiers of the ptr-operator apply to the pointer, not to the
object pointed to: the pointee keeps the cv-qualifiers of `T` (for a `T` that
is not a reference type, cf. [dcl.ref]/1). -/
theorem typeOf_star_pointee (cv : CV) (T : QualType) (h : T.ty.isReference = false) :
    typeOf (.op (.star cv []) (.id "p" false [])) T =
      QualType.mk cv (CppType.pointer T) := by
  simp [typeOf, dropCVOnReference, h, QualType.ty, pointer_not_reference]

/-! ## [dcl.ptr]/2: the example -/

namespace Ex

/-- The type specifiers `const int` of the first declaration. -/
def constInt : QualType := .mk CV.c (.fundamental .int)
/-- `int`. -/
def intT : QualType := .unqual (.fundamental .int)

/-- `ci` : a constant integer. -/
example : typeOf (.id "ci" false []) constInt == constInt := by decide
/-- `pc` : a pointer to a constant integer. -/
example : typeOf (.op (.star {} []) (.id "pc" false [])) constInt ==
  QualType.mk {} (CppType.pointer constInt) := by decide
/-- `cpc` : a constant pointer to a constant integer. -/
example : typeOf (.op (.star CV.c []) (.id "cpc" false [])) constInt ==
  QualType.mk CV.c (CppType.pointer constInt) := by decide
/-- `ppc` : a pointer to a pointer to a constant integer. -/
example : typeOf (.op (.star {} []) (.op (.star {} []) (.id "ppc" false []))) constInt ==
  QualType.mk {} (CppType.pointer (QualType.mk {} (CppType.pointer constInt))) := by decide
/-- `i` : an integer. -/
example : typeOf (.id "i" false []) intT == intT := by decide
/-- `p` : a pointer to integer. -/
example : typeOf (.op (.star {} []) (.id "p" false [])) intT ==
  QualType.mk {} (CppType.pointer intT) := by decide
/-- `cp` : a constant pointer to integer. -/
example : typeOf (.op (.star CV.c []) (.id "cp" false [])) intT ==
  QualType.mk CV.c (CppType.pointer intT) := by decide

/-- The types of the seven variables of the example. -/
def ci : QualType := typeOf (.id "ci" false []) constInt
def pc : QualType := typeOf (.op (.star {} []) (.id "pc" false [])) constInt
def cpc : QualType := typeOf (.op (.star CV.c []) (.id "cpc" false [])) constInt
def ppc : QualType := typeOf (.op (.star {} []) (.op (.star {} []) (.id "ppc" false []))) constInt
def i : QualType := typeOf (.id "i" false []) intT
def p : QualType := typeOf (.op (.star {} []) (.id "p" false [])) intT
def cp : QualType := typeOf (.op (.star CV.c []) (.id "cp" false [])) intT

end Ex

/-! ## Modifiable lvalues and qualification conversion -/

/-- [defns.modifiable.lvalue], [basic.lval]: an lvalue of object type is
modifiable if it is not const-qualified and not of array or function type. -/
def isModifiableLvalue (q : QualType) : Bool :=
  !q.cv.const && !q.ty.isArray && !q.ty.isFunction

/-- [conv.qual]/2: a pointer value of type `src` can be converted to the
similar pointer type `dst` if `dst` is at least as cv-qualified at every level,
and whenever `const` is added at a level `i > 0`, it is present at every
pointer level `j` with `0 < j < i`. -/
def qualConverts (src dst : QualType) : Bool :=
  let fs := levels src
  let ts := levels dst
  let ultimate := ultimateType 8 src == ultimateType 8 dst
  let le (f t : CV) : Bool := (f.const → t.const) && (f.volatile → t.volatile)
  let constAddedAt (j : Nat) : Bool := j > 0 && !(fs.getD j {}).const && (ts.getD j {}).const
  let innerConst (j : Nat) : Bool := (List.range j).all fun k => 0 < k → (ts.getD k {}).const
  fs.length == ts.length && ultimate && (fs.zip ts).all (fun (f, t) => le f t) &&
    (List.range fs.length).all fun j => !constAddedAt j || innerConst j

/-- The number of levels of a pointer chain type: one more than the number of
pointers, counting the ultimate type's cv-qualifiers. -/
example : (levels Ex.ppc).length = 3 := by decide

/-- The pointer levels of `const int**`. -/
example : levels Ex.ppc = [{}, {}, CV.c] := by decide

/-! ## [expr.ass]: well-formed assignments of the example -/

/-- [expr.ass]/2: the left operand of a simple assignment shall be a modifiable
lvalue, and the right operand shall be convertible to the type of the left
operand ([conv.qual] for pointers). -/
def assignment_wf (lhs rhs : QualType) : Bool :=
  isModifiableLvalue lhs &&
    (if lhs.ty.isPointer then qualConverts (rhs.removeCV) lhs else rhs.removeCV == lhs.removeCV)

namespace Ex

/-- `i = ci` : OK. -/
example : assignment_wf i ci = true := by decide
/-- `*cp = ci` : OK, `cp` points to a non-const `int`. -/
example : assignment_wf (pointee Ex.cp).removeCV ci = true := by decide
/-- `pc++` : OK, the pointer is not const. -/
example : isModifiableLvalue pc = true := by decide
/-- `pc = cpc` : OK (top-level const of the right operand is ignored). -/
example : assignment_wf pc cpc = true := by decide
/-- `pc = p` : OK, `int*` converts to `const int*`. -/
example : assignment_wf pc p = true := by decide
/-- `ppc = &pc` : OK, same type. -/
example : assignment_wf ppc (QualType.mk {} (CppType.pointer pc)) = true := by decide

/-- `ci = 1` : error, `ci` is const. -/
example : assignment_wf ci intT = false := by decide
/-- `ci++` : error. -/
example : isModifiableLvalue ci = false := by decide
/-- `*pc = 2` : error, the object pointed to is const. -/
example : assignment_wf (pointee Ex.pc) intT = false := by decide
/-- `cp = &ci` : error, `const int*` does not convert to `int*`. -/
example : assignment_wf cp (QualType.mk {} (CppType.pointer ci)) = false := by decide
/-- `cpc++` : error, the pointer is const. -/
example : isModifiableLvalue cpc = false := by decide
/-- `p = pc` : error. -/
example : assignment_wf p pc = false := by decide
/-- `ppc = &p` : error, adding `const` at the inner level without `const` at
the intermediate pointer level. -/
example : assignment_wf ppc (QualType.mk {} (CppType.pointer p)) = false := by decide

/-- `int**` does not convert to `const int**` but does convert to
`const int* const*`: const is added at every pointer level below the level at
which it is added. -/
example :
    qualConverts (QualType.mk {} (CppType.pointer p)) ppc = false ∧
      qualConverts (QualType.mk {} (CppType.pointer p))
        (QualType.mk {} (CppType.pointer (QualType.mk CV.c (CppType.pointer ci)))) = true := by
  decide

/-- A pointer converts to itself, and `int*` to `const int*`. -/
example : qualConverts p p = true ∧ qualConverts p pc = true := by decide

end Ex

/-! ## [dcl.ptr]/3 (notes): ill-formed pointer types -/

/-- [dcl.ptr]/3: forming a pointer to reference type is ill-formed ([dcl.ref]/5);
forming a function pointer type is ill-formed if the function type has
cv-qualifiers or a ref-qualifier ([dcl.fct]/11). -/
def pointerTo_wf (T : QualType) : Bool :=
  !T.ty.isReference &&
    (match T.ty with
     | .function _ _ _ cv ref _ => cv == CV.none && ref.isNone
     | _ => true)

/-- A pointer to a reference type is ill-formed. -/
example : pointerTo_wf (.unqual (.reference .lvalue (.unqual (.fundamental .int)))) = false := by decide

/-- A pointer to `int` is fine. -/
example : pointerTo_wf (.unqual (.fundamental .int)) = true := by decide

/-- A pointer to a cv-qualified or ref-qualified function type is ill-formed. -/
example :
    pointerTo_wf (.unqual (.function (.unqual (.fundamental .void)) [] false CV.c none false)) = false ∧
      pointerTo_wf (.unqual (.function (.unqual (.fundamental .void)) [] false {} (some .lvalue) false)) = false ∧
      pointerTo_wf (.unqual (.function (.unqual (.fundamental .void)) [] false {} none false)) = true := by
  decide

/-- [dcl.ptr]/3: since the address of a bit-field ([class.bit]) cannot be
taken, a pointer can never point to a bit-field. Whether an expression
designates a bit-field is not a property of its type; the fact is recorded as
the statement that taking the address of a bit-field is never allowed. -/
def canTakeAddress (isBitField : Bool) : Bool := !isBitField

end CppStd.Declarations.Part02
