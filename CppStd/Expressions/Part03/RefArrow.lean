import CppStd.Expressions.Part03.Ref

/-!
# [expr.ref] The arrow form, pseudo-destructors, bit-fields and `mutable` members

[expr.ref]/1 (rewriting `E1->E2` to `(*(E1)).E2`), /3 (pseudo-destructors on
scalar object expressions), /7 (bit-fields) and /8 (the type of a member
access: reference members and the `mutable` rule) are modelled here on top of
`MemberAccess`.
-/

namespace CppStd.Expressions.Part03

/-! ## The arrow form ([expr.ref]/1) -/

/- Why a postfix expression followed by an arrow is ill-formed ([expr.ref]/1). -/
inductive ArrowError where
  /- The expression before `->` is not a prvalue having pointer type. -/
  | notPointerPrvalue
  deriving Repr, DecidableEq, Inhabited

/-- [expr.ref]/1: `E1->E2` is converted to the equivalent form `(*(E1)).E2`.
The expression `E1` shall be a prvalue having pointer type; `*E1` is an
lvalue whose type is the (cv-qualified) pointee type of `E1`. -/
def arrowToDot (a : MemberAccess) : Except ArrowError MemberAccess :=
  if a.arrow then
    if a.object.isPrvalue && a.object.ty.ty.isPointer then
      match QualType.pointee? a.object.ty with
      | some p => return ⟨⟨p, .lvalue⟩, false, a.id⟩
      | none => throw .notPointerPrvalue
    else throw .notPointerPrvalue
  else return a

/-- A dot is not rewritten. -/
theorem arrowToDot_dot (a : MemberAccess) (h : a.arrow = false) : arrowToDot a = Except.ok a := by
  simp only [arrowToDot, h]
  rfl

/-- The rewritten form uses a dot. -/
theorem arrowToDot_arrow (a : MemberAccess) (h : a.arrow = true) (hp : a.object.isPrvalue = true)
    (ht : a.object.ty.ty.isPointer = true) (p : QualType) (hpt : QualType.pointee? a.object.ty = some p) :
    arrowToDot a = Except.ok ⟨⟨p, .lvalue⟩, false, a.id⟩ := by
  simp only [arrowToDot, h, hp, ht, hpt]
  rfl

/-- A type without a pointee is not a pointer type. -/
theorem pointee_none_notPointer (q : QualType) (h : QualType.pointee? q = none) : q.ty.isPointer = false := by
  cases q with
  | mk cv t =>
    cases t with
    | pointer p =>
      rw [show QualType.pointee? (QualType.mk cv (CppType.pointer p)) = some p from rfl] at h
      exact absurd h (by simp)
    | _ => rfl

/-- `*E1` is an lvalue: the object expression of the rewritten form is an
lvalue of the pointee type. -/
theorem arrowToDot_object (a : MemberAccess) (a' : MemberAccess) (hp : a.arrow = true)
    (hpr : a.object.isPrvalue = true) (ht : a.object.ty.ty.isPointer = true)
    (h : arrowToDot a = Except.ok a') :
    a'.arrow = false ∧ a'.object.cat = .lvalue ∧ a'.object.ty = (QualType.pointee? a.object.ty).get! := by
  match hpt : QualType.pointee? a.object.ty with
  | some p =>
    rw [arrowToDot_arrow a hp hpr ht p hpt] at h
    simp only [Except.ok.injEq] at h
    obtain rfl := h
    exact ⟨rfl, rfl, by simp [hpt]⟩
  | none =>
    have hf : a.object.ty.ty.isPointer = false := pointee_none_notPointer _ hpt
    rw [hf] at ht
    exact absurd ht (by simp)

/-- A prvalue of non-pointer type before `->` is ill-formed. -/
theorem arrowToDot_notPointer (a : MemberAccess) (h : a.arrow = true) (ht : a.object.ty.ty.isPointer = false) :
    arrowToDot a = Except.error .notPointerPrvalue := by
  simp only [arrowToDot, h, ht, Bool.and_false]
  rfl

/-- An lvalue of pointer type before `->` is ill-formed: the operand of the
built-in `->` is a prvalue. -/
theorem arrowToDot_notPrvalue (a : MemberAccess) (h : a.arrow = true) (hp : a.object.isPrvalue = false) :
    arrowToDot a = Except.error .notPointerPrvalue := by
  simp only [arrowToDot, h, hp, Bool.false_and]
  rfl

/-- The rewritten form designates the same class: member lookup through the
dot form `(*(E1)).E2` agrees with the arrow form `E1->E2`. -/
theorem arrowToDot_objectClass (E : Env) (a a' : MemberAccess) (hp : a.arrow = true)
    (hpr : a.object.isPrvalue = true) (ht : a.object.ty.ty.isPointer = true)
    (h : arrowToDot a = Except.ok a') : MemberAccess.objectClass E a' = MemberAccess.objectClass E a := by
  match hpt : QualType.pointee? a.object.ty with
  | some p =>
    rw [arrowToDot_arrow a hp hpr ht p hpt] at h
    simp only [Except.ok.injEq] at h
    obtain rfl := h
    simp only [MemberAccess.objectClass, hpt, Bool.false_eq_true, if_false, hp]
    rfl
  | none =>
    have hf : a.object.ty.ty.isPointer = false := pointee_none_notPointer _ hpt
    rw [hf] at ht
    exact absurd ht (by simp)

/-! ## Pseudo-destructors ([expr.ref]/3, [expr.call]/4) -/

/-- The type named by a pseudo-destructor `~T` or `T::~T`
([expr.prim.id.dtor]). -/
structure PseudoDtorName where
  /-- The scalar type whose destructor is named. -/
  T : CppType
  deriving Inhabited

/-- Why an access naming a pseudo-destructor is ill-formed. -/
inductive PseudoDtorError where
  /-- The object expression has scalar type but `E2` names the
  pseudo-destructor of a different type. -/
  | wrongType (object : QualType) (named : CppType)
  /-- The object expression is not of scalar type and `E2` names a
  pseudo-destructor. -/
  | notScalar (object : QualType)
  deriving Inhabited

/-- [expr.ref]/3: if the object expression `E1` is of scalar type, `E2` shall
name the pseudo-destructor of that same type (ignoring cv-qualifications) and
`E1.E2` is a prvalue of type "function of () returning void". -/
def checkPseudoDtor (obj : Expr) (n : PseudoDtorName) : Except PseudoDtorError Expr :=
  if CppType.isScalar obj.ty.ty then
    if beqQualType (QualType.removeCV obj.ty) (.mk {} n.T) then
      Except.ok ⟨voidFn, .prvalue⟩
    else throw (.wrongType obj.ty n.T)
  else throw (.notScalar obj.ty)

theorem checkPseudoDtor_wrongType (obj : Expr) (n : PseudoDtorName)
    (hs : CppType.isScalar obj.ty.ty = true)
    (h : beqQualType (QualType.removeCV obj.ty) (.mk {} n.T) = false) :
    checkPseudoDtor obj n = Except.error (.wrongType obj.ty n.T) := by
  simp only [checkPseudoDtor, hs, h]
  rfl

theorem checkPseudoDtor_notScalar (obj : Expr) (n : PseudoDtorName)
    (hs : CppType.isScalar obj.ty.ty = false) :
    checkPseudoDtor obj n = Except.error (.notScalar obj.ty) := by
  simp only [checkPseudoDtor, hs]
  rfl

/-- The result of a member access naming a pseudo-destructor: a prvalue of
type "function of () returning void". -/
theorem checkPseudoDtor_result (obj : Expr) (n : PseudoDtorName)
    (hs : CppType.isScalar obj.ty.ty = true)
    (h : beqQualType (QualType.removeCV obj.ty) (.mk {} n.T) = true) :
    checkPseudoDtor obj n = Except.ok ⟨voidFn, .prvalue⟩ := by
  simp only [checkPseudoDtor, hs, h]
  rfl

/- An `int` object with `~int` named: well-formed; the result is a `void()`
prvalue. -/
#guard (result? (checkPseudoDtor (Expr.ofType (.mk CV.c (CppType.fundamental .int)) .lvalue)
  ⟨CppType.fundamental .int⟩)).map (fun e => (e.cat, beqQualType e.ty voidFn)) == some (.prvalue, true)

/- A cv-qualified `int` with `~int`: the cv-qualification is ignored. -/
#guard (result? (checkPseudoDtor (Expr.ofType (.mk CV.cv (CppType.fundamental .int)) .lvalue)
  ⟨CppType.fundamental .int⟩)).map (fun e => (e.cat, beqQualType e.ty voidFn)) == some (.prvalue, true)

/- A `double` object with `~int` named: ill-formed. --/
#guard (result? (checkPseudoDtor (Expr.ofType (.mk {} (CppType.fundamental .double)) .lvalue)
  ⟨CppType.fundamental .int⟩)).isNone

/- A class object with `~int` named: ill-formed. --/
#guard (result? (checkPseudoDtor (Expr.ofType (.mk {} (CppType.class_ 1)) .lvalue)
  ⟨CppType.fundamental .int⟩)).isNone

/- [expr.call]/4: a call of a pseudo-destructor has type `void` and
destroys the object of scalar type denoted by the object expression. Live
objects are tracked by their identity. -/
abbrev ObjectRef := Nat

/- The call `E1.~T()` destroys the object `r` denoted by `E1`. -/
def pseudoDtorCall (live : List ObjectRef) (r : ObjectRef) : List ObjectRef × Expr :=
  (live.filter fun q => q != r, ⟨voidFn, .prvalue⟩)

/-- The destroyed object is no longer live. -/
theorem pseudoDtorCall_destroys (live : List ObjectRef) (r : ObjectRef) :
    (pseudoDtorCall live r).2 = Expr.ofType voidFn .prvalue ∧ r ∉ (pseudoDtorCall live r).1 := by
  refine ⟨rfl, fun h => ?_⟩
  exact absurd (List.mem_filter.mp h).2 (by simp)

/-- Other objects stay live. -/
theorem pseudoDtorCall_other (live : List ObjectRef) (r q : ObjectRef) (h : q ∈ live) (hne : q ≠ r) :
    q ∈ (pseudoDtorCall live r).1 := by
  simp only [pseudoDtorCall, List.mem_filter]
  exact ⟨h, by simp [hne]⟩

/-! ## Bit-fields ([expr.ref]/7) -/

/-- [expr.ref]/7: if `E2` designates a bit-field, `E1.E2` is a bit-field. -/
def MemberAccess.resultIsBitField (m : Member) : Bool :=
  match m.kind with
  | .nonStaticDataMember => m.isBitField
  | _ => false

/-- A non-static data member marked as a bit-field gives a bit-field. -/
theorem MemberAccess.resultIsBitField_bitField (m : Member) (h : m.kind = .nonStaticDataMember)
    (hb : m.isBitField = true) : MemberAccess.resultIsBitField m = true := by simp only [MemberAccess.resultIsBitField, h, hb]

/-- A static data member or member function is never a bit-field. -/
theorem MemberAccess.resultIsBitField_static (m : Member) (h : m.kind ≠ .nonStaticDataMember) :
    MemberAccess.resultIsBitField m = false := by
  cases h' : m.kind with
  | nonStaticDataMember => exact absurd h' h
  | _ => simp only [MemberAccess.resultIsBitField, h']

/-! ## The type of the result ([expr.ref]/8) -/

/-- [expr.ref]/8, first sentence: if `E2` is declared to have type "reference
to `T`", `E1.E2` is an lvalue of type `T`. -/
def Member.isReferenceMember (m : Member) : Bool := m.ty.ty.isReference

/-- The cv-qualification of the object expression, after applying `->`. -/
def MemberAccess.objectCV (a : MemberAccess) : CV :=
  if a.arrow then QualType.cv (QualType.referent a.object.ty) else QualType.cv a.object.ty

/-- [expr.ref]/8: the type of `E1.E2`. A reference member gives the
referenced type. For a non-static data member of type `cv2 T` of an object
of type `cv1 X`: a `mutable` member has type `vq12 T` (the union of the
volatile qualifiers only); any other member has type `cq12 vq12 T` (the
union of both qualifiers), which is `MemberAccess.resultType`. -/
def MemberAccess.resultType' (a : MemberAccess) (m : Member) : QualType :=
  if m.isReferenceMember then (QualType.referent? m.ty).getD m.ty
  else if m.isMutable then
    .mk { m.ty.cv with volatile := m.ty.cv.volatile || (MemberAccess.objectCV a).volatile } m.ty.ty
  else a.resultType m

/-- For a non-`mutable`, non-reference member the type of /8 is the type
computed by `MemberAccess.resultType`. -/
theorem MemberAccess.resultType'_nonMutable (a : MemberAccess) (m : Member) (hm : m.isMutable = false)
    (hr : m.isReferenceMember = false) : a.resultType' m = a.resultType m := by
  simp only [MemberAccess.resultType', hm, hr, Bool.false_eq_true, if_false]

/-- A reference member gives an lvalue of the referenced type, whatever the
object expression's cv-qualification. -/
theorem MemberAccess.resultType'_reference (a : MemberAccess) (m : Member) (T : QualType)
    (h : m.ty = QualType.refTo .lvalue T) : a.resultType' m = T := by
  simp only [MemberAccess.resultType', Member.isReferenceMember, h, QualType.refTo, CppType.isReference,
    QualType.ty, eq_self, if_true, QualType.referent?, Option.getD_some]

/-- A `mutable` member of a `const` object keeps its own const-qualification
only: the object's `const` is not added. -/
theorem MemberAccess.resultType'_mutable (a : MemberAccess) (m : Member) (hm : m.isMutable = true)
    (hr : m.isReferenceMember = false) (c : CV) (f : Fundamental)
    (hm' : m.ty = .mk {} (CppType.fundamental f)) (ho : a.object.ty = .mk c (CppType.class_ 1))
    (ha : a.arrow = false) :
    a.resultType' m = .mk { m.ty.cv with volatile := m.ty.cv.volatile || c.volatile } (CppType.fundamental f) := by
  simp only [MemberAccess.resultType', MemberAccess.objectCV, hm, hr, ho, ha, QualType.cv, hm']
  rfl

/-- `mutable int x;` in a `const C` object: `c.x` has type `int`, not
`const int`; a non-mutable `int y;` has type `const int`. -/
def mutableX : Member := ⟨"x", .nonStaticDataMember, intT, true, false⟩
def plainY : Member := ⟨"y", .nonStaticDataMember, intT, false, false⟩

#guard beqQualType (MemberAccess.resultType' ⟨Expr.ofType (.mk CV.c (CppType.class_ 1)) .lvalue, false, .unqualified false "x"⟩ mutableX) intT
#guard beqQualType (MemberAccess.resultType' ⟨Expr.ofType (.mk CV.c (CppType.class_ 1)) .lvalue, false, .unqualified false "y"⟩ plainY)
  (.mk CV.c (CppType.fundamental .int))

/- A reference member `int& r;`: `c.r` is an lvalue of type `int`. -/
#guard beqQualType (MemberAccess.resultType' ⟨Expr.ofType (.mk CV.c (CppType.class_ 1)) .lvalue, false, .unqualified false "r"⟩
  ⟨"r", .nonStaticDataMember, QualType.refTo .lvalue intT, false, false⟩) intT
#guard MemberAccess.resultCategory ⟨Expr.ofType (.mk CV.c (CppType.class_ 1)) .lvalue, false, .unqualified false "r"⟩
  ⟨"r", .nonStaticDataMember, QualType.refTo .lvalue intT, false, false⟩ == .lvalue

/- A `volatile` object makes a `mutable` member `volatile`. -/
#guard beqQualType (MemberAccess.resultType' ⟨Expr.ofType (.mk CV.v (CppType.class_ 1)) .lvalue, false, .unqualified false "x"⟩ mutableX)
  (.mk CV.v (CppType.fundamental .int))

end CppStd.Expressions.Part03
