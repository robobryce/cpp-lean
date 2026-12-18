import CppStd.Expressions.Part03.StaticCast

/-!
# [expr.static.cast] Bit-field operands and arrays of unknown bound

[expr.static.cast]/3 (casting a bit-field lvalue to an rvalue reference
type) and the notes of /5 (inaccessible or ambiguous bases; an array of
unknown bound is given bound 1 by the direct-initialization).
-/

namespace CppStd.Expressions.Part03

/-! ## Casting a bit-field to an rvalue reference ([expr.static.cast]/3) -/

/-- The lvalue-to-rvalue conversion applied to a bit-field ([conv.lval]):
a prvalue of the unqualified type of the bit-field. -/
def lvalueToRvalueBitField (e : Expr) : Expr := ⟨QualType.removeCV e.ty, .prvalue⟩

theorem lvalueToRvalueBitField_category (e : Expr) : (lvalueToRvalueBitField e).cat = .prvalue := rfl

theorem lvalueToRvalueBitField_type (e : Expr) : (lvalueToRvalueBitField e).ty = QualType.removeCV e.ty := rfl

/-- [expr.static.cast]/3: the operand used for the remainder of the
subclause. If the value is not a bit-field the result refers to the object;
otherwise the lvalue-to-rvalue conversion is applied to the bit-field and
the resulting prvalue is the operand. -/
def rvalueRefCastOperand (e : Expr) (isBitField : Bool) : Expr :=
  if isBitField then lvalueToRvalueBitField e else e

/-- A non-bit-field operand is used unchanged. -/
theorem rvalueRefCastOperand_notBitField (e : Expr) (h : isBitField = false) :
    rvalueRefCastOperand e isBitField = e := by simp only [rvalueRefCastOperand, h, Bool.false_eq_true, if_false]

/-- A bit-field operand becomes a prvalue. -/
theorem rvalueRefCastOperand_bitField (e : Expr) (h : isBitField = true) :
    rvalueRefCastOperand e isBitField = lvalueToRvalueBitField e := by
  simp only [rvalueRefCastOperand, h, reduceIte]

/-- [dcl.init.ref]/9: `T1` is reference-compatible with `T2` if they are
similar (the same type ignoring cv-qualification, with `T1` at least as
qualified as `T2`), or `T1` is a base class of `T2` with the same
constraint. -/
def referenceCompatible (isBase : EntityId → EntityId → Bool) (T1 T2 : QualType) : Bool :=
  if cvAtLeast T2.cv T1.cv then
    beqQualType (QualType.removeCV T1) (QualType.removeCV T2) ||
      match CppType.classId? T1.ty, CppType.classId? T2.ty with
      | some b, some d => isBase b d
      | _, _ => false
  else false

/-- Similar types with `T1` at least as qualified are reference-compatible. -/
theorem referenceCompatible_similar (isBase : EntityId → EntityId → Bool) (T1 T2 : QualType)
    (hcv : cvAtLeast T2.cv T1.cv = true) (hs : beqQualType (QualType.removeCV T1) (QualType.removeCV T2) = true) :
    referenceCompatible isBase T1 T2 = true := by
  simp only [referenceCompatible, hcv, reduceIte, hs, Bool.true_or]

/-- A base class is reference-compatible with its derived class. -/
theorem referenceCompatible_base (isBase : EntityId → EntityId → Bool) (b d : EntityId) (cv1 cv2 : CV)
    (hcv : cvAtLeast cv2 cv1 = true) (hb : isBase b d = true)
    (hs : beqQualType (.mk {} (CppType.class_ b)) (.mk {} (CppType.class_ d)) = false) :
    referenceCompatible isBase (.mk cv1 (CppType.class_ b)) (.mk cv2 (CppType.class_ d)) = true := by
  simp only [referenceCompatible, hcv, reduceIte, CppType.classId?, QualType.removeCV, QualType.ty, QualType.cv,
    hs, hb, Bool.or_true]

/-- A derived class is not reference-compatible with its base class. -/
theorem referenceCompatible_derived (isBase : EntityId → EntityId → Bool) (b d : EntityId)
    (hcv : cvAtLeast {} {} = true)
    (hs : beqQualType (.mk {} (CppType.class_ d)) (.mk {} (CppType.class_ b)) = false)
    (hb : isBase d b = false) :
    referenceCompatible isBase (.mk {} (CppType.class_ d)) (.mk {} (CppType.class_ b)) = false := by
  simp only [referenceCompatible, hcv, reduceIte, hs, CppType.classId?, QualType.removeCV, QualType.ty, QualType.cv, hb,
    Bool.false_or]

/-- A less qualified type is not reference-compatible with a more qualified
one. -/
theorem referenceCompatible_lessCV (isBase : EntityId → EntityId → Bool) (T1 T2 : QualType)
    (hcv : cvAtLeast T2.cv T1.cv = false) : referenceCompatible isBase T1 T2 = false := by
  simp only [referenceCompatible, hcv, Bool.false_eq_true, if_false]

/-- Whether `B` is an inaccessible or ambiguous base class of `D`: there
is not exactly one `B` subobject, or it is not publicly reachable. -/
def ClassGraph.isInaccessibleOrAmbiguousBase (g : ClassGraph) (B D : EntityId) : Bool :=
  g.countSubobjects B D != 1 || !g.publicReachable D [D] [D, B]

/-- The class of a (possibly cv-qualified) class type. -/
def qualClass? (T : QualType) : Option EntityId := CppType.classId? T.ty

/-- Applied to optional class ids: a non-class operand or target is never an
inaccessible base. -/
def ClassGraph.isInaccessibleOrAmbiguousBase? (g : ClassGraph) (B D : Option EntityId) : Bool :=
  match B, D with
  | some b, some d => g.isInaccessibleOrAmbiguousBase b d
  | _, _ => false

/-- What the cast of an lvalue to an rvalue reference produces. -/
inductive RvalueRefResult where
  /-- The result refers to the object or the specified base class subobject. -/
  | refersToObject
  /-- The operand was a bit-field: the result refers to a temporary
  initialized from the prvalue obtained by the lvalue-to-rvalue conversion. -/
  | temporary
  deriving Repr, DecidableEq, Inhabited

/-- [expr.static.cast]/3: `static_cast<T2&&>(e)` for an lvalue `e`. A
non-bit-field operand is checked as the lvalue-to-rvalue-reference cast of
`checkStaticCast`; a bit-field operand is converted to a prvalue which must
be reference-compatible with `T2`, and `T2` must not be an inaccessible or
ambiguous base class of the operand's type. -/
def checkRvalueRefCast (E : Env) (T : QualType) (e : Expr) (isBitField : Bool) :
    Except StaticCastError RvalueRefResult :=
  match T.ty with
  | .reference .rvalue r =>
    if !isBitField then (checkStaticCast E T e).map (fun _ => .refersToObject)
    else if referenceCompatible E.graph.isBase (QualType.removeCV e.ty) (QualType.removeCV r) then
      if E.graph.isInaccessibleOrAmbiguousBase? (qualClass? e.ty) (qualClass? r) then
        throw (.inaccessibleOrAmbiguousBase ((qualClass? e.ty).getD 0) ((qualClass? r).getD 0))
      else Except.ok .temporary
    else throw .noConversion
  | _ => throw .noConversion

/-- For a non-bit-field the cast is the lvalue-to-rvalue-reference cast of
[expr.static.cast]/3. -/
theorem checkRvalueRefCast_notBitField (E : Env) (_c : CV) (r : QualType) (e : Expr) (h : isBitField = false) :
    checkRvalueRefCast E (.mk c (.reference .rvalue r)) e isBitField =
      (checkStaticCast E (.mk c (.reference .rvalue r)) e).map (fun _ => .refersToObject) := by
  simp only [checkRvalueRefCast, QualType.ty, h, Bool.not_false, eq_self, if_true]

/-- Any other target type is not an rvalue-reference cast. -/
theorem checkRvalueRefCast_notRvalueRef (E : Env) (T : QualType) (e : Expr) (isBitField : Bool)
    (h : ∀ (c : CV) (r : QualType), T.ty ≠ .reference .rvalue r) :
    checkRvalueRefCast E T e isBitField = Except.error .noConversion := by
  cases hT : T.ty with
  | reference k r =>
    cases k with
    | rvalue => exact absurd hT (h T.cv _)
    | lvalue => simp only [checkRvalueRefCast, hT, reduceIte]; rfl
  | _ => simp only [checkRvalueRefCast, hT]; rfl

/-- A bit-field is converted to a prvalue which is used as the operand for
the remainder of the subclause. -/
theorem checkRvalueRefCast_bitField (E : Env) (r : QualType) (e : Expr) (h : isBitField = true)
    (hc : referenceCompatible E.graph.isBase (QualType.removeCV e.ty) (QualType.removeCV r) = true)
    (ha : E.graph.isInaccessibleOrAmbiguousBase? (qualClass? e.ty) (qualClass? r) = false) :
    checkRvalueRefCast E (.mk {} (.reference .rvalue r)) e isBitField = Except.ok .temporary := by
  simp only [checkRvalueRefCast, QualType.ty, h, Bool.not_false, hc, ha, Bool.false_eq_true, if_false]
  rfl

/- `static_cast<int&&>(b)` where `b` is an `int` bit-field: well-formed,
the result refers to a temporary. -/
#guard result? (checkRvalueRefCast scEnv (.mk {} (.reference .rvalue intT))
  (Expr.ofType (.mk CV.c (CppType.fundamental .int)) .lvalue) true) == some .temporary

/- `static_cast<B&&>(d)` where `d` is a `D` lvalue that is not a bit-field:
the existing rule applies and the result refers to the `B` subobject of `d`. -/
#guard result? (checkRvalueRefCast scEnv (.mk {} (.reference .rvalue (.mk {} (CppType.class_ 1))))
  (Expr.ofType (.mk {} (CppType.class_ 2)) .lvalue) false) == some .refersToObject

/-! ## Direct-initialization and bases ([expr.static.cast]/5) -/

/-- A unique public base is accessible and unambiguous. -/
theorem ClassGraph.isInaccessibleOrAmbiguousBase_false (g : ClassGraph) (B D : EntityId)
    (h1 : g.countSubobjects B D = 1) (h2 : g.publicReachable D [D] [D, B] = true) :
    g.isInaccessibleOrAmbiguousBase B D = false := by
  simp only [ClassGraph.isInaccessibleOrAmbiguousBase, h1, h2, Bool.not_true, Bool.or_false]
  rfl

/-- [expr.static.cast]/5 note: the conversion of a class type to an
inaccessible or ambiguous base class is ill-formed. -/
def directInitToBaseCheck (E : Env) (T e : QualType) : Except StaticCastError Unit :=
  match CppType.classId? T.ty, CppType.classId? e.ty with
  | some b, some d =>
    if E.graph.isBase b d then
      if E.graph.isInaccessibleOrAmbiguousBase b d then throw (.inaccessibleOrAmbiguousBase b d)
      else Except.ok ()
    else Except.ok ()
  | _, _ => Except.ok ()

theorem directInitToBaseCheck_inaccessible (E : Env) (b d : EntityId) (hb : E.graph.isBase b d = true)
    (hi : E.graph.isInaccessibleOrAmbiguousBase b d = true) :
    directInitToBaseCheck E (.mk {} (CppType.class_ b)) (.mk {} (CppType.class_ d)) =
      Except.error (.inaccessibleOrAmbiguousBase b d) := by
  simp only [directInitToBaseCheck, CppType.classId?, QualType.ty, hb, hi, reduceIte]
  rfl

theorem directInitToBaseCheck_ok (E : Env) (b d : EntityId) (hb : E.graph.isBase b d = true)
    (hi : E.graph.isInaccessibleOrAmbiguousBase b d = false) :
    directInitToBaseCheck E (.mk {} (CppType.class_ b)) (.mk {} (CppType.class_ d)) = Except.ok () := by
  simp only [directInitToBaseCheck, CppType.classId?, QualType.ty, hb, hi, reduceIte]
  rfl

/- In the environment of the examples `B` (1) is an accessible base of
`D` (2). -/
#guard (result? (directInitToBaseCheck scEnv (.mk {} (CppType.class_ 1)) (.mk {} (CppType.class_ 2)))).isSome

/-- [expr.static.cast]/5 note: if `T` is "array of unknown bound of `U`",
the direct-initialization defines the type of the expression as `U[1]`. -/
def staticCastDirectInitType (T : QualType) : QualType :=
  match T.ty with
  | .array e none => .mk T.cv (.array e (some 1))
  | _ => T

/-- An array of unknown bound gets bound 1. -/
theorem staticCastDirectInitType_unknownBound (c : CV) (e : QualType) :
    staticCastDirectInitType (.mk c (.array e none)) = .mk c (.array e (some 1)) := rfl

/-- Any other type is unchanged. -/
theorem staticCastDirectInitType_other (T : QualType) (h : ∀ e, T.ty ≠ .array e none) :
    staticCastDirectInitType T = T := by
  cases T with
  | mk cv t =>
    cases ht : t with
    | array e b =>
      cases b with
      | none => exact absurd ht (h e)
      | some n => rfl
    | _ => rfl

/- `static_cast<int[]>` is ill-formed as a cast to an array, but the
direct-initialization rule gives the expression type `int[1]`. -/
#guard beqQualType (staticCastDirectInitType (.mk {} (.array intT none))) (.mk {} (.array intT (some 1)))
#guard beqQualType (staticCastDirectInitType (.mk {} (.array intT (some 3)))) (.mk {} (.array intT (some 3)))
#guard beqQualType (staticCastDirectInitType intT) intT

end CppStd.Expressions.Part03
