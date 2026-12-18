import CppStd.Expressions.Part03.ConstCast
import CppStd.Expressions.Part03.ReinterpretImpl

/-!
# [expr.const.cast] Writes through a `const_cast` and the function-pointer note

The note under [expr.const.cast]/5 (a write through the result of a cast
that casts away constness produces undefined behavior depending on the
type of the object) and the note under [expr.const.cast]/8 (conversions
between function pointers are not covered).
-/

namespace CppStd.Expressions.Part03

/-! ## Writing through the result ([expr.const.cast]/5) -/

/-- [expr.const.cast]/5 note, [dcl.type.cv]/4: a write through the pointer,
lvalue or pointer to data member resulting from a `const_cast` is undefined
only if the cast casts away constness *and* the object denoted was
originally `const`. -/
def constCastWrite (castsAwayConstness : Bool) (originallyConst : Bool) : BehaviorClass :=
  if castsAwayConstness && originallyConst then .undefined else .defined

/-- A cast that does not cast away constness never makes a write
undefined. -/
theorem constCastWrite_keepsConst (originallyConst : Bool) (h : castsAwayConstness = false) :
    constCastWrite castsAwayConstness originallyConst = .defined := by
  simp only [constCastWrite, h, Bool.false_and, Bool.false_eq_true, if_false]

/-- Writing an object that was not `const` is defined, even through a cast
away of constness. -/
theorem constCastWrite_nonConst (c : Bool) (h : originallyConst = false) :
    constCastWrite c originallyConst = .defined := by
  simp only [constCastWrite, h, Bool.and_false, Bool.false_eq_true, if_false]

/-- Writing a `const` object through a cast that casts away constness is
undefined. -/
theorem constCastWrite_const (h : castsAwayConstness = true) (h' : originallyConst = true) :
    constCastWrite castsAwayConstness originallyConst = .undefined := by
  simp only [constCastWrite, h, h', Bool.true_and, reduceIte]

/-- Whether a pointer conversion casts away constness, from the draft's
definition ([expr.const.cast]/6), and the resulting write behavior. -/
def constCastWriteOfTypes (T1 T2 : QualType) (originallyConst : Bool) : BehaviorClass :=
  constCastWrite (castsAwayConstnessB T1 T2) originallyConst

/- `const_cast<int*>(p)` where `p` is `const int*` pointing to a `const`
object: writing is undefined. -/
#guard constCastWriteOfTypes (.mk {} (.pointer (.mk CV.c (CppType.fundamental .int))))
  (.mk {} (.pointer (.mk {} (CppType.fundamental .int)))) true == BehaviorClass.undefined

/- The same cast on a pointer to a non-`const` object: defined. -/
#guard constCastWriteOfTypes (.mk {} (.pointer (.mk CV.c (CppType.fundamental .int))))
  (.mk {} (.pointer (.mk {} (CppType.fundamental .int)))) false == BehaviorClass.defined

/-- A cast between identical types does not cast away constness: writing a
`const` object is still undefined by [dcl.type.cv] itself, not by this
rule. -/
theorem constCastWriteOfTypes_self (T : QualType) (h : castsAwayConstnessB T T = false) :
    constCastWriteOfTypes T T true = .defined := constCastWrite_keepsConst true h

/-! ## Function pointers ([expr.const.cast]/8 note) -/

/-- [expr.const.cast]/8 note: conversions between function pointers are not
covered by `const_cast`, because their use would cause undefined behavior;
the destination must be an object pointer or a pointer to data member. -/
theorem constCastPointerOk_fnTarget (T1 : QualType) (f : CppType) (hf : f.isObjectType = false)
    (_hT : T1.ty = .pointer (.mk {} f)) :
    constCastPointerOk (.mk {} (.pointer (.mk {} f))) T1 = false := by
  simp [constCastPointerOk, _hT, isDataPointer, QualType.ty, hf]

/-- The operand must be an object pointer or pointer to data member too:
a function pointer cannot be converted to an object pointer. -/
theorem constCastPointerOk_fnOperand (T2 : QualType) (f : CppType) (hf : f.isObjectType = false) :
    constCastPointerOk (.mk {} (.pointer (.mk {} f))) T2 = false := by
  simp [constCastPointerOk, isDataPointer, QualType.ty, hf]

/-- A function pointer type as destination is not covered either. -/
theorem constCastPointerOk_fnDest (T1 : QualType) (f : CppType) (hf : f.isObjectType = false) :
    constCastPointerOk T1 (.mk {} (.pointer (.mk {} f))) = false := by
  simp [constCastPointerOk, isDataPointer, QualType.ty, hf]

/-- Pointers to member functions, in particular from a pointer to a const
member function to a pointer to a non-const member function, are not
covered either. -/
theorem constCastPointerOk_memberFn (c : EntityId) (f : QualType) (hf : f.ty.isObjectType = false)
    (T2 : QualType) : constCastPointerOk (.mk {} (.memberPointer c f)) T2 = false := by
  obtain ⟨cv, t⟩ := f
  simp only [constCastPointerOk]
  rw [show isDataPointer (.mk {} (.memberPointer c (.mk cv t))) = false from hf]
  simp only [Bool.and_false, Bool.false_and]

/-- `const_cast<void(*)()>` is ill-formed: no conversion is performed. -/
theorem checkConstCast_toFnPtr (e : Expr) (f : CppType) (hf : f.isObjectType = false) :
    checkConstCast (.mk {} (.pointer (.mk {} f))) e = Except.error .noConversion := by
  simp only [checkConstCast, QualType.ty, constCastPointerOk_fnDest e.ty f hf, Bool.false_eq_true, if_false]
  rfl

/-- Using a function pointer of a type not call-compatible with the
definition is undefined ([expr.call]), the reason these conversions are
excluded. -/
theorem constCastFnPtr_excluded_reason (compatible : Bool) (h : compatible = false) :
    callThroughIncompatibleUB compatible = .undefined := callThroughIncompatibleUB_false h

end CppStd.Expressions.Part03
