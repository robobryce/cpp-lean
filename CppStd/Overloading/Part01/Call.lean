import CppStd.Overloading.Part01.Resolve

/-!
# Overload resolution for the function call syntax: [over.match.call.general],
# [over.call.func], [over.call.object]
-/

namespace CppStd.Overloading.Part01

/-! ## [over.match.call.general] -/

/-- What the postfix-expression of a function-call-expression denotes. -/
inductive PostfixExpression where
  /-- Names at least one function or function template (an id-expression or a
  splice-expression denoting an overload set). -/
  | namesFunctions (os : OverloadSet) (form : OverloadSetForm)
  /-- Denotes an object of class type `cv T`. -/
  | classObject (cv : CV) (T : EntityId)
  /-- The address of an overload set. -/
  | addressOfOverloadSet (os : OverloadSet)
  deriving Repr

/-- [over.match.call.general]/1: overload resolution is applied as in
[over.call.func] if the postfix-expression names at least one function or
function template, and as in [over.call.object] if it denotes an object of
class type. -/
def PostfixExpression.callRule : PostfixExpression → (ResolutionKind × String)
  | namesFunctions _ _ => (.callDesignated, "over.call.func")
  | classObject _ _ => (.callObject, "over.call.object")
  | addressOfOverloadSet _ => (.callDesignated, "over.match.call.general/2")

/-- [over.match.call.general]/2: overload resolution for the address of an
overload set uses that set as the candidate functions and adds no implied
object argument. -/
def addressOfOverloadSetResolution (o : Oracles ICS) (os : OverloadSet)
    (args : List Argument) : Option Candidate :=
  resolve o ⟨.callDesignated, os.members.map (toCandidate {} false), args⟩

/-- [over.match.call.general]/2: if the function selected for the address of
an overload set is an implicit object member function, the program is
ill-formed. -/
def AddressOfOverloadSet.conformance (o : Oracles ICS) (os : OverloadSet)
    (args : List Argument) : Conformance :=
  match addressOfOverloadSetResolution o os args with
  | some c => if c.fn.isImplicitObjectMember then .illFormed
              else invocationConformance o ⟨.callDesignated, os.members.map (toCandidate {} false), args⟩
  | none => .illFormed

theorem addressOfOverloadSet_member_illFormed (o : Oracles ICS) (os : OverloadSet)
    {c : Candidate} (args : List Argument) (h : addressOfOverloadSetResolution o os args = some c)
    (hm : c.fn.isImplicitObjectMember) : AddressOfOverloadSet.conformance o os args = .illFormed := by
  simp only [AddressOfOverloadSet.conformance, h, hm]
  rfl

/-- No implied object argument is added: the argument list is that of the
function call ([over.match.call.general]/2 note). -/
theorem addressOfOverloadSet_arguments (o : Oracles ICS) (os : OverloadSet) (args : List Argument) :
    addressOfOverloadSetResolution o os args =
      resolve o ⟨.callDesignated, os.members.map (toCandidate {} false), args⟩ := rfl

/-! ## [over.call.func]/1: qualified function calls -/

/-- A qualified function call ([over.call.func]/1): a function-call-expression
whose postfix-expression is a (possibly parenthesized) class-member-access
expression `E` denoting an overload set. Member calls `A->B` are normalized
to `(*A).B`; the left operand of `.` has type `cv T` where `T` is a class. -/
structure QualifiedCall where
  /-- Type `cv T` of the object expression (the left operand of `.`). -/
  objectType : QualType
  /-- Value category of the object expression. -/
  objectCategory : ValueCategory := .lvalue
  /-- The class `T`. -/
  objectClass : EntityId
  /-- The overload set denoted by `E` (found by name lookup for an
  id-expression, or as specified in [expr.prim.splice] for a
  splice-expression). -/
  overloadSet : List Function := []
  deriving Repr, Inhabited

/-- The argument list of a qualified function call: the arguments of the
function call augmented by the left operand of `.` as the implied object
argument ([over.call.func]/1). -/
def QualifiedCall.arguments (qc : QualifiedCall) (args : List Argument) : List Argument :=
  withImpliedObject { type := qc.objectType, category := qc.objectCategory } args

/-- The candidate functions of a qualified function call: the overload set,
each with its implicit object parameter defined in terms of the class of the
object expression ([over.call.func]/1, [over.match.funcs.general]/4). -/
def QualifiedCall.candidates (qc : QualifiedCall) : List Candidate :=
  qc.overloadSet.map fun f =>
    -- the implicit object parameter's type uses the class of the object expression
    toCandidate { impliedObjectClass := some qc.objectClass, usingNomination := some qc.objectClass }
      true f

/-- Overload resolution for a qualified function call. -/
def qualifiedCallResolution (o : Oracles ICS) (qc : QualifiedCall) (args : List Argument) :
    Option Candidate :=
  resolve o ⟨.callDesignated, qc.candidates, qc.arguments args⟩

theorem qualifiedCall_impliedObject (qc : QualifiedCall) (args : List Argument) :
    (qc.arguments args).head? = some { type := qc.objectType, category := qc.objectCategory } := by
  simp [QualifiedCall.arguments, withImpliedObject]

/-! ## [over.call.func]/2: unqualified function calls -/

/-- An unqualified function call ([over.call.func]/2): a function-call-
expression whose postfix-expression is a (possibly parenthesized)
id-expression or splice-expression denoting an overload set. -/
structure UnqualifiedCall where
  /-- The candidates are all member functions of this class, if they are
  members; `none` if they are all non-member functions. -/
  memberClass : Option EntityId := none
  /-- The overload set. -/
  overloadSet : List Function := []
  /-- The arguments of the function call. -/
  args : List Argument := []
  /-- `E` is a splice-expression or the address of an overload set: no implied
  object argument is added. -/
  noImpliedObject : Bool := false
  /-- The current class is, or is derived from, the candidates' class and
  `this` refers to it. -/
  thisAvailable : Bool := false
  /-- The call appears in a precondition assertion of a constructor or a
  postcondition assertion of a destructor. -/
  inConstructorPreconditionOrDestructorPostcondition : Bool := false
  deriving Repr, Inhabited

/-- Whether an implied object argument is added to the argument list
([over.call.func]/2). -/
def UnqualifiedCall.hasImpliedObject (uc : UnqualifiedCall) : Bool :=
  uc.memberClass.isSome && !uc.noImpliedObject

/-- The implied object argument: `(*this)` when the current class is, or is
derived from, the candidates' class and `this` refers to it; otherwise a
contrived object of type `T`, which is not used in the call to the selected
function. -/
def UnqualifiedCall.impliedObject? (uc : UnqualifiedCall) : Option Argument :=
  if uc.hasImpliedObject then
    some (if uc.thisAvailable then lval (classQual {} (uc.memberClass.getD default))
          else prval (classQual {} (uc.memberClass.getD default)))
  else none

/-- The argument list submitted to overload resolution. -/
def UnqualifiedCall.arguments (uc : UnqualifiedCall) : List Argument :=
  uc.impliedObject?.elim uc.args (withImpliedObject · uc.args)

/-- The candidate functions. -/
def UnqualifiedCall.candidates (uc : UnqualifiedCall) : List Candidate :=
  uc.overloadSet.map fun f =>
    if uc.hasImpliedObject then
      toCandidate { usingNomination := uc.memberClass, impliedObjectClass := uc.memberClass } true f
    else toCandidate {} false f

/-- Overload resolution for an unqualified function call. -/
def unqualifiedCallResolution (o : Oracles ICS) (uc : UnqualifiedCall) : Option Candidate :=
  resolve o ⟨.callDesignated, uc.candidates, uc.arguments⟩

/-- [over.call.func]/2: the conformance of an unqualified function call whose
overload resolution selects `c`. If the current class is, or is derived from,
`T` and `this` refers to it: the call is ill-formed when it appears in a
precondition assertion of a constructor or a postcondition assertion of a
destructor and selects a non-static member function; otherwise the implied
object argument is `(*this)`. Otherwise, the call is ill-formed if a
non-static member function is selected; a contrived object is the implied
object argument. -/
def UnqualifiedCall.conformanceOf (uc : UnqualifiedCall) (c : Candidate) : Conformance :=
  if uc.thisAvailable then
    if uc.inConstructorPreconditionOrDestructorPostcondition && c.fn.isImplicitObjectMember then .illFormed
    else .wellFormed
  else if c.fn.isImplicitObjectMember then .illFormed else .wellFormed

/-- The conformance of an unqualified function call: resolution failing, or
selecting a function that the context cannot call, is ill-formed. -/
def UnqualifiedCall.conformance (o : Oracles ICS) (uc : UnqualifiedCall) : Conformance :=
  match unqualifiedCallResolution o uc with
  | some c => uc.conformanceOf c
  | none => .illFormed

theorem UnqualifiedCall.conformance_noThis_member (o : Oracles ICS) (uc : UnqualifiedCall)
    {c : Candidate} (h : unqualifiedCallResolution o uc = some c)
    (ht : ¬ uc.thisAvailable) (hm : c.fn.isImplicitObjectMember) :
    uc.conformance o = .illFormed := by
  simp only [UnqualifiedCall.conformance, h, UnqualifiedCall.conformanceOf, ht, hm]
  rfl

theorem UnqualifiedCall.conformance_ctorPre_member (o : Oracles ICS) (uc : UnqualifiedCall)
    {c : Candidate} (h : unqualifiedCallResolution o uc = some c)
    (ht : uc.thisAvailable) (hp : uc.inConstructorPreconditionOrDestructorPostcondition)
    (hm : c.fn.isImplicitObjectMember) : uc.conformance o = .illFormed := by
  simp only [UnqualifiedCall.conformance, h, UnqualifiedCall.conformanceOf, ht, hp, hm]
  rfl

theorem UnqualifiedCall.conformance_static (o : Oracles ICS) (uc : UnqualifiedCall)
    {c : Candidate} (h : unqualifiedCallResolution o uc = some c)
    (hs : c.fn.isStaticMember) : uc.conformance o = .wellFormed := by
  simp only [UnqualifiedCall.conformance, h, UnqualifiedCall.conformanceOf,
    Function.isStaticMember_not_implicitObjectMember c.fn hs]
  cases uc.thisAvailable <;> cases uc.inConstructorPreconditionOrDestructorPostcondition <;> simp

/-- A static member function selected through an implied object argument is
not ill-formed even without `this`: its implicit object parameter matches any
object ([over.match.funcs.general]/4) and the object is discarded. -/
theorem UnqualifiedCall.arguments_contrived (uc : UnqualifiedCall) (T : EntityId)
    (hm : uc.memberClass = some T) (hn : !uc.noImpliedObject) (ht : ¬ uc.thisAvailable) :
    uc.arguments = withImpliedObject (prval (classQual {} T)) uc.args := by
  simp only [UnqualifiedCall.arguments, UnqualifiedCall.hasImpliedObject, hm, hn,
    UnqualifiedCall.impliedObject?, ht]
  rfl

/-! ## [over.call.object]/1: call to an object of class type -/

/-- The function call operators of a class `T`: the results of a search for
the name `operator()` in the scope of `T` ([over.call.object]/1). -/
structure CallToObject where
  /-- The class `T`. -/
  cls : EntityId
  /-- cv-qualification `cv` of the type `cv T` of the object. -/
  cv : CV := {}
  /-- Value category of the object expression `E`. -/
  category : ValueCategory := .lvalue
  /-- Results of the search for `operator()` in the scope of `T`. -/
  callOperators : List Function := []
  /-- The conversion functions declared in `T` and in its base classes that
  are not hidden in `T`, with the class declaring each. -/
  conversionFunctions : List ConversionFunction := []
  /-- The arguments present in the function call syntax. -/
  args : List Argument := []
  deriving Repr, Inhabited

/-- The conversion functions of [over.call.object]/2 have one of these
forms. -/
inductive CallableForm where
  /-- Pointer to function of `(P₁, …, Pₙ)` returning `R`. -/
  | pointerToFunction (ret : QualType) (params : List QualType) (variadic : Bool)
  /-- Reference to pointer to function. -/
  | referenceToPointerToFunction (ret : QualType) (params : List QualType) (variadic : Bool)
  /-- Reference to function. -/
  | referenceToFunction (ret : QualType) (params : List QualType) (variadic : Bool)
  deriving Repr

/-- A function type `R(P₁, …, Pₙ)`, possibly variadic. -/
def FunctionSig := QualType × List QualType × Bool

/-- The function type designated by a type of the form "pointer to function",
"reference to pointer to function" or "reference to function", if it has one
of these forms, together with the form. -/
def functionTypeDesignated? (t : QualType) : Option (FunctionSig × CallableForm) :=
  match t.ty with
  | .pointer f =>
      match f.ty with
      | .function r ps v _ _ _ => some ((r, ps, v), .pointerToFunction r ps v)
      | _ => none
  | .reference _ f =>
      match f.ty with
      | .function r ps v _ _ _ => some ((r, ps, v), .referenceToFunction r ps v)
      | .pointer g =>
          match g.ty with
          | .function r ps v _ _ _ => some ((r, ps, v), .referenceToPointerToFunction r ps v)
          | _ => none
      | _ => none
  | _ => none

/-- Recognizes the conversion-type-ids of the forms above. -/
def callableForm? (t : QualType) : Option CallableForm := (functionTypeDesignated? t).map (·.2)

/-- The surrogate call function ([over.call.object]/2) for a non-explicit
conversion function declared with cv-qualification at least `cv`, whose
conversion-type-id has one of the callable forms: a function with the unique
name `call-function` and declaration `R call-function(conversion-type-id F,
P₁ a₁, …, Pₙ aₙ)`. -/
def surrogateCallFunction (cf : ConversionFunction) (cv : CV) : Option Function :=
  if cf.fn.explicit || !(cv ≤ cf.fn.cv) then none
  else match functionTypeDesignated? cf.fn.returnType with
  | some ((r, ps, v), _) =>
      some { name := "call-function", params := cf.fn.returnType :: ps, variadic := v,
             returnType := r, cv := cf.fn.cv, ref := cf.fn.ref }
  | none => none

/-- The surrogate call function candidates derived from the conversion
functions declared in `T` and in its base classes, the latter only when not
hidden within `T` ([over.call.object]/2). -/
def CallToObject.surrogateCandidates (c : CallToObject) : List Candidate :=
  (c.conversionFunctions.filter fun cf => !cf.hidden).filterMap fun cf =>
    (surrogateCallFunction cf c.cv).map fun f =>
      { fn := f, params := f.params.map Param.ofType, variadic := f.variadic,
        origin := .surrogateCallFunction }

/-- The candidate functions: at least the function call operators of `T`
([over.call.object]/1) and the surrogate call functions. -/
def CallToObject.candidates (c : CallToObject) : List Candidate :=
  c.callOperators.map (toCandidate { impliedObjectClass := some c.cls } true) ++ c.surrogateCandidates

/-- [over.call.object]/3: the argument list consists of the argument
expressions present in the function call syntax preceded by the implied object
argument `(E)`. -/
def CallToObject.arguments (c : CallToObject) : List Argument :=
  withImpliedObject { type := classQual c.cv c.cls, category := c.category } c.args

/-- Overload resolution for a call to an object of class type. -/
def callToObjectResolution (o : Oracles ICS) (c : CallToObject) : Option Candidate :=
  resolve o ⟨.callObject, c.candidates, c.arguments⟩

/-- Every surrogate call function candidate arises from a non-hidden conversion
function of the class or its base classes ([over.call.object]/2). -/
theorem mem_surrogateCandidates (c : CallToObject) {s : Candidate}
    (h : s ∈ c.surrogateCandidates) : s.origin = .surrogateCallFunction ∧
      ∃ f ∈ c.conversionFunctions, ¬ f.hidden ∧ surrogateCallFunction f c.cv = some s.fn := by
  simp only [CallToObject.surrogateCandidates, List.mem_filterMap] at h
  obtain ⟨f, hf, hm⟩ := h
  obtain ⟨hf, hh⟩ := List.mem_filter.mp hf
  cases hsf : surrogateCallFunction f c.cv with
  | none => rw [hsf] at hm; simp at hm
  | some g =>
      rw [hsf] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      subst hm
      simp only [Bool.not_eq_true'] at hh
      exact ⟨rfl, f, hf, by simpa using hh, hsf⟩

end CppStd.Overloading.Part01
