import CppStd.Utilities.Part06.Functional

/-!
# [func.def]/1: the scope of the definitions of this Clause
-/

namespace CppStd.Utilities.Part06

/-- [func.def]/2–8: the terms defined in [func.def]. -/
inductive FuncDefTerm where
  /-- [func.def]/2 *call signature* -/
  | callSignature
  /-- [func.def]/3 *callable type* -/
  | callableType
  /-- [func.def]/4 *callable object* -/
  | callableObject
  /-- [func.def]/5 *call wrapper type* -/
  | callWrapperType
  /-- [func.def]/6 *call wrapper* -/
  | callWrapper
  /-- [func.def]/7 *bound argument entities* -/
  | boundArgumentEntities
  /-- [func.def]/8 *state entities* -/
  | stateEntities
  deriving Repr, DecidableEq

/-- [func.def]: the term of [func.def] and the paragraph that defines it. -/
def funcDefTermParagraph : FuncDefTerm → Nat
  | .callSignature => 2
  | .callableType => 3
  | .callableObject => 4
  | .callWrapperType => 5
  | .callWrapper => 6
  | .boundArgumentEntities => 7
  | .stateEntities => 8

/-- [func.def]/1: the paragraph that introduces the definitions. -/
def funcDefIntroParagraph : Nat := 1

/-- [func.def]/1: the list of terms introduced by paragraph 1, in order of
the paragraph that defines them. -/
def funcDefTerms : List FuncDefTerm :=
  [.callSignature, .callableType, .callableObject, .callWrapperType, .callWrapper,
    .boundArgumentEntities, .stateEntities]

/-- [func.def]/1: paragraph 1 introduces every definition of [func.def]:
the terms listed are exactly the seven, each with a distinct defining
paragraph, and they are in paragraph order. -/
theorem funcDefTerms_complete :
    funcDefTerms.map funcDefTermParagraph = [2, 3, 4, 5, 6, 7, 8] := rfl

/-- [func.def]/1: the definitions of paragraph 1 are distinct terms. -/
theorem funcDefTerms_nodup : funcDefTerms.Nodup := by
  simp [funcDefTerms, List.Nodup]

/-- [function.objects]: the subclauses of the Clause *Function objects* to
which the definitions of [func.def]/1 apply. -/
def functionObjectsSubclauses : List String :=
  ["function.objects.general", "functional.syn", "func.def", "func.require", "func.invoke",
   "refwrap", "refwrap.general", "refwrap.const", "refwrap.assign", "refwrap.access",
   "refwrap.invoke", "refwrap.comparisons", "refwrap.helpers", "refwrap.common.ref",
   "arithmetic.operations", "arithmetic.operations.general", "arithmetic.operations.plus",
   "arithmetic.operations.minus", "arithmetic.operations.multiplies", "arithmetic.operations.divides",
   "arithmetic.operations.modulus", "arithmetic.operations.negate", "comparisons",
   "comparisons.general", "comparisons.equal.to", "comparisons.not.equal.to",
   "comparisons.greater", "comparisons.less", "comparisons.greater.equal",
   "comparisons.less.equal", "comparisons.three.way", "range.cmp", "logical.operations",
   "logical.operations.general", "bitwise.operations", "bitwise.operations.general",
   "func.identity", "func.not.fn", funcBindFrontBackLabel, "func.bind", "func.memfn",
   "func.wrap.func", "func.wrap.func.alg", "func.wrap.func.nullptr", "func.wrap.move",
   "func.wrap.copy", "func.wrap.ref", "func.wrap.badcall", "func.search"]

/-- [func.def]/1: the definitions apply to a subclause exactly if it is one of
the subclauses of this Clause. -/
def funcDefAppliesTo (label : String) : Bool :=
  functionObjectsSubclauses.contains label

/-- [func.def]/1: the definitions apply to [func.def] itself and to every
subclause that uses one of its terms. -/
theorem funcDefAppliesTo_self : funcDefAppliesTo "func.def" = true := by
  decide

/-- [func.def]/1: the definitions apply to each subclause of this Clause
named in the synopsis of `<functional>`. The only entry of the synopsis whose
subclause lies outside this Clause is `hash` ([unord.hash]). -/
theorem funcDefAppliesTo_synopsis_refs :
    (functionalSynopsis.filter fun e => !funcDefAppliesTo e.ref).map (·.name) = ["hash"] := by
  decide

/-- [func.def]/1: the subclauses in which each defined term is used later in
this Clause (the normative text referring to the term), as `label`/paragraph
pairs. A term with an empty list is used only outside this Clause or only in
its own definition. -/
def funcDefTermUsedIn : FuncDefTerm → List (String × Nat)
  | .callSignature => []
  | .callableType => []
  | .callableObject => []
  | .callWrapperType => [("func.require", 4)]
  | .callWrapper => [("func.require", 3), ("func.require", 4), ("func.require", 6)]
  | .boundArgumentEntities => []
  | .stateEntities => [("func.require", 4), ("func.require", 7), ("func.require", 8)]

/-- [func.def]/1: every use of a defined term within this Clause lies in a
subclause to which the definitions apply. -/
theorem funcDefTermUsedIn_applies (t : FuncDefTerm) :
    (funcDefTermUsedIn t).all fun p => funcDefAppliesTo p.1 := by
  cases t <;> simp [funcDefTermUsedIn, funcDefAppliesTo, functionObjectsSubclauses]

/-- [func.def]/1: the terms that the rest of this Clause uses are exactly
*call wrapper type*, *call wrapper* and *state entities*. -/
theorem funcDefTerms_used :
    (funcDefTerms.filter fun t => !(funcDefTermUsedIn t).isEmpty) =
  [.callWrapperType, .callWrapper, .stateEntities] := by
  decide

/-- [func.def]/1: each term introduced by paragraph 1 has a model in this
Clause's formalization: the Lean declaration that defines it. -/
def funcDefTermModel : FuncDefTerm → String
  | .callSignature => "CppStd.Utilities.Part06.CallSignature"
  | .callableType => "CppStd.Utilities.Part06.isCallableType"
  | .callableObject => "CppStd.Utilities.Part06.TypedObject.isCallableObject"
  | .callWrapperType => "CppStd.Utilities.Part06.CallWrapper"
  | .callWrapper => "CppStd.Utilities.Part06.CallWrapper"
  | .boundArgumentEntities => "CppStd.Utilities.Part06.BoundArgumentEntity"
  | .stateEntities => "CppStd.Utilities.Part06.CallWrapper.stateEntities"

/-- [func.def]/1: every term of paragraph 1 is mapped to some model. -/
theorem funcDefTermModel_ne_nil (t : FuncDefTerm) : (funcDefTermModel t).isEmpty = false := by
  cases t <;> decide

/-- [func.def]/1: a *call signature* is spelled `R(Args...)`; in this
Clause call signatures arise as the type of the callable object that a call
wrapper's target denotes. -/
def TargetObject.callSignatureOf (t : TargetObject) : Option CallSignature :=
  match t.callableObject.ty with
  | .function ret args _ _ _ _ => some ⟨ret, args⟩
  | .pointer q | .memberPointer _ q =>
    match q.ty with
    | .function ret args _ _ _ _ => some ⟨ret, args⟩
    | _ => none
  | _ => none

/-- [func.def]/2, /5: the call signature of a target object holding a
function pointer `int(*)(int)` is `int(int)`. -/
theorem TargetObject.callSignatureOf_functionPointer :
    (TargetObject.callable ⟨exampleFunctionPointer, 0⟩).callSignatureOf
      = some ⟨QualType.unqual (.fundamental .int), [QualType.unqual (.fundamental .int)]⟩ := rfl

/-- [func.def]/2, /5: a target object that represents a callable object of
class type has no call signature of its own (a class type is not a function
type); its call operation is the class's `operator()`. -/
theorem TargetObject.callSignatureOf_class :
    (TargetObject.callable ⟨.class_ ⟨0⟩, 0⟩).callSignatureOf = none := rfl

end CppStd.Utilities.Part06
