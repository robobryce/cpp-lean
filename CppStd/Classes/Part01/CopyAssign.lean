import CppStd.Classes.Part01.CopyCtor

/-!
# [class.copy.assign] Copy/move assignment operator (paragraphs 1–6, 8,
10–16; the deleted rule of paragraph 7 and the triviality rule of paragraph 9
are in `Ops.lean`).
-/

namespace CppStd.Classes.Part01

/-! ## [class.copy.assign]/1–3 – definitions -/

/-- The signature of `X::operator=` as far as [class.copy.assign]/1,3 need it. -/
structure AssignSignature where
  /-- Declared with a template-parameter-list. -/
  isTemplate : Bool := false
  /-- Declared `static`. -/
  isStatic : Bool := false
  /-- The non-object parameters. -/
  params : List ParamType := []
  /-- The class of which it is a member. -/
  cls : EntityId := EntityId.mk 0
  deriving DecidableEq, Repr, Inhabited

/-- Exactly one non-object parameter of kind `lvalueRef` or `byValue` to `cv X`. -/
def AssignSignature.oneLvalueOrValueParamOf (s : AssignSignature) : Bool :=
  match s.params with
  | [p] => (p.kind == ParamKind.lvalueRef || p.kind == ParamKind.byValue) && p.cls == s.cls
  | _ => false

/-- Exactly one non-object parameter of kind `rvalueRef` to `cv X`. -/
def AssignSignature.oneRvalueParamOf (s : AssignSignature) : Bool :=
  match s.params with
  | [p] => p.kind == ParamKind.rvalueRef && p.cls == s.cls
  | _ => false

/-- [class.copy.assign]/1: a user-declared copy assignment operator `X::operator=`
is a non-static non-template member function of class `X` with exactly one
non-object parameter of type `X`, `X&`, `const X&`, `volatile X&` or
`const volatile X&`. -/
def isCopyAssignOp (s : AssignSignature) : Bool :=
  !s.isStatic && !s.isTemplate && s.oneLvalueOrValueParamOf

/-- [class.copy.assign]/3: a user-declared move assignment operator `X::operator=`
is a non-static non-template member function of class `X` with exactly one
non-object parameter of type `X&&`, `const X&&`, `volatile X&&` or
`const volatile X&&`. -/
def isMoveAssignOp (s : AssignSignature) : Bool :=
  !s.isStatic && !s.isTemplate && s.oneRvalueParamOf

/-- [class.copy.assign]/1 footnote: a template assignment operator or one
taking an rvalue reference parameter is never a copy assignment operator, so
it does not suppress the implicit declaration of a copy assignment operator. -/
theorem isCopyAssignOp_not_template (s : AssignSignature) (h : s.isTemplate = true) :
    isCopyAssignOp s = false := by simp [isCopyAssignOp, h]

/-- [class.copy.assign]/1 note: more than one form of copy assignment operator
can be declared for a class. -/
def allCopyAssignForms (x : EntityId) : List SMF :=
  [ { kind := .copyAssign, firstParam := some { cv := {}, kind := .byValue, cls := x } },
    { kind := .copyAssign, firstParam := some { cv := {}, kind := .lvalueRef, cls := x } },
    { kind := .copyAssign, firstParam := some { cv := CV.c, kind := .lvalueRef, cls := x } } ]

/-- The three forms, indexed by `i` = 0, 1, 2 as in `allCopyAssignForms`. -/
def copyAssignForm (x : EntityId) (i : Nat) : SMF :=
  if i = 0 then { kind := .copyAssign, firstParam := some { cv := {}, kind := ParamKind.byValue, cls := x } }
  else if i = 1 then { kind := .copyAssign, firstParam := some { cv := {}, kind := ParamKind.lvalueRef, cls := x } }
  else { kind := .copyAssign, firstParam := some { cv := CV.c, kind := ParamKind.lvalueRef, cls := x } }

/-- The three forms are pairwise of different kinds. -/
theorem copyAssignForm_distinct_0_1 (x : EntityId) : sameKind (copyAssignForm x 0) (copyAssignForm x 1) = false := by
  simp [copyAssignForm, sameKind, isAssignKind, optEq]
theorem copyAssignForm_distinct_0_2 (x : EntityId) : sameKind (copyAssignForm x 0) (copyAssignForm x 2) = false := by
  simp [copyAssignForm, sameKind, isAssignKind, optEq]
theorem copyAssignForm_distinct_1_2 (x : EntityId) : sameKind (copyAssignForm x 1) (copyAssignForm x 2) = false := by
  simp [copyAssignForm, sameKind, isAssignKind, optEq, cvEq, CV.c]
theorem copyAssignForm_same (x : EntityId) (i : Nat) : sameKind (copyAssignForm x i) (copyAssignForm x i) = true := by
  simp only [copyAssignForm, sameKind, isAssignKind, isCtorKind, optEq, cvEq, refEq]
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : i = 1
  · simp [h1]
  · simp [h0, h1]

/-- Each form is of the same kind as exactly one of the three forms. -/
theorem allCopyAssignForms_pairwise_distinct (x : EntityId) :
    (List.range 3).all (fun i => ((List.range 3).filter (fun j => sameKind (copyAssignForm x i) (copyAssignForm x j))).length == 1) := by
  simp [List.range_succ, List.range_zero, copyAssignForm_distinct_0_1, copyAssignForm_distinct_0_2,
    copyAssignForm_distinct_1_2, copyAssignForm_same, sameKind_symm]

/-- [class.copy.assign]/1 note: if a class `X` only has a copy assignment
operator with a non-object parameter of type `X&`, an expression of type
`const X` cannot be assigned to an object of type `X`. -/
def canAssignFrom (fs : List SMF) (sourceCv : CV) : Bool :=
  fs.any (fun f =>
    f.kind == .copyAssign && !f.deleted &&
      (match f.firstParam with
        | some p => (!sourceCv.const || p.cv.const) && (!sourceCv.volatile || p.cv.volatile)
        | none => false))

/-- `struct X { X(); X& operator=(X&); }; const X cx; x = cx;` is an error. -/
private def exXAssign : List SMF :=
  [{ kind := .copyAssign, firstParam := some { cv := {}, kind := ParamKind.lvalueRef, cls := EntityId.mk 1 } }]

example : canAssignFrom exXAssign {} = true := by decide
example : canAssignFrom exXAssign CV.c = false := by decide
/-- With `X& operator=(const X&)` a `const X` source can be assigned. -/
example : canAssignFrom
    [{ kind := .copyAssign, firstParam := some { cv := CV.c, kind := ParamKind.lvalueRef, cls := EntityId.mk 1 } }]
    CV.c = true := by decide

/-! ## [class.copy.assign]/2 – implicit declaration and form -/

/-- [class.copy.assign]/2: if the class does not have a user-declared copy
assignment operator and is not an anonymous union, one is declared implicitly;
deleted if a move constructor or move assignment operator is user-declared,
otherwise defaulted. -/
theorem implicitlyDeclaredCopyAssign (X : ClassShape) (h : X.hasUserDeclared .copyAssign = false)
    (h' : X.anonymousUnion = false) :
    implicitlyDeclared X .copyAssign =
      some (if X.hasUserDeclaredAny [.moveCtor, .moveAssign] then DeclaredAs.deleted else DeclaredAs.defaulted) := by
  simp [implicitlyDeclared, h, h']

/-- [class.copy.assign]/2: the latter case is deprecated ([depr.impldec]) if the
class has a user-declared copy constructor or a user-declared destructor. -/
def copyAssignImplicitDeclarationDeprecated (X : ClassShape) : Bool :=
  implicitlyDeclared X .copyAssign == some .defaulted && X.hasUserDeclaredAny [.copyCtor, .dtor]

/-- [class.copy.assign]/2: the implicitly-declared copy assignment operator
has the form `X& X::operator=(const X&)` if each direct base class `B` has a
copy assignment operator whose non-object parameter is of type `const B&`,
`const volatile B&` or `B`, and for all non-static data members of class type
`M` (or array thereof), `M` has such a copy assignment operator; otherwise it
has the form `X& X::operator=(X&)`. -/
def implicitCopyAssignParam (X : ClassShape) : ParamType :=
  if X.bases.all (fun b => b.facts.constCopyAssignParam) &&
      X.members.all (fun m => (m.classFacts.map (·.constCopyAssignParam)).getD true)
  then { cv := CV.c, kind := .lvalueRef, cls := X.id }
  else { cv := {}, kind := .lvalueRef, cls := X.id }

/-- [class.copy.assign]/2 footnote: hence the reference parameter of the
implicitly-declared copy assignment operator cannot bind to a `volatile` lvalue. -/
theorem implicitCopyAssignParam_not_volatile (X : ClassShape) :
    (implicitCopyAssignParam X).cv.volatile = false := by
  simp only [implicitCopyAssignParam]
  split <;> rfl

/-! ## [class.copy.assign]/4–5 – move assignment operator -/

/-- [class.copy.assign]/4: if the definition of a class `X` does not explicitly
declare a move assignment operator, one is implicitly declared as defaulted iff
`X` is not an anonymous union and has no user-declared copy constructor, move
constructor, copy assignment operator or destructor. -/
theorem implicitlyDeclaredMoveAssign (X : ClassShape) :
    implicitlyDeclared X .moveAssign = (if X.moveImplicitlyDeclared then some DeclaredAs.defaulted else none) := by
  simp [implicitlyDeclared]

/-- [class.copy.assign]/4 example: `struct S { int a; S& operator=(const S&) = default; };`
has no implicitly declared move assignment operator. -/
example : implicitlyDeclared { id := EntityId.mk 1, smfs := [{ kind := SpecialKind.copyAssign }] }
    SpecialKind.moveAssign = none := by decide
/- With both defaulted operators declared, the move assignment operator exists. -/
/-- `struct S { int a; S& operator=(const S&) = default; S& operator=(S&&) = default; };`
has a user-declared (explicitly defaulted) move assignment operator. -/
example : ({ id := EntityId.mk 2, smfs := [{ kind := SpecialKind.copyAssign }, { kind := SpecialKind.moveAssign }] } :
    ClassShape).hasUserDeclared SpecialKind.moveAssign = true := by decide

/-- [class.copy.assign]/5: the implicitly-declared move assignment operator has the form `X& X::operator=(X&&)`. -/
theorem implicitMoveAssignParam (X : ClassShape) :
    defaultFirstParam X.id .moveAssign = some { cv := {}, kind := .rvalueRef, cls := X.id } := rfl

/-- [class.copy.assign]/6: the implicitly-declared copy/move assignment operator
has the return type `X&` and is an inline public member of its class. -/
def implicitAssignReturnType (X : ClassShape) : ParamType := { cv := {}, kind := .lvalueRef, cls := X.id }

/-- [class.copy.assign]/6: the implicitly-declared copy/move assignment operator
is a public member. -/
def implicitAssignAccess (_X : ClassShape) : Access := Access.publicAccess

/-! ## [class.copy.assign]/8 – hiding; using-declarations -/

/-- [class.copy.assign]/8: because a copy/move assignment operator is
implicitly declared for a class if not declared by the user, a base class
copy/move assignment operator is always hidden by the corresponding assignment
operator of a derived class ([over.assign]). -/
def hidesBaseAssign (derived : ClassShape) (baseHasAssign : Bool) (k : SpecialKind) : Bool :=
  (derived.hasUserDeclared k || (implicitlyDeclared derived k).isSome) && baseHasAssign

/-- A derived class always has a copy assignment operator, so a base's is hidden. -/
theorem alwaysHidesCopyAssign (D : ClassShape) (h : !D.anonymousUnion) (baseHasCopyAssign : Bool) :
    hidesBaseAssign D baseHasCopyAssign .copyAssign = baseHasCopyAssign := by
  simp only [hidesBaseAssign, implicitlyDeclared, h, Bool.not_true]
  by_cases hd : D.hasUserDeclared SpecialKind.copyAssign = true
  · simp [hd]
  · simp [hd]

/-- [class.copy.assign]/8 note: a using-declaration in a derived class `C`
naming an assignment operator from a base class never suppresses the implicit
declaration of an assignment operator of `C`. -/
theorem implicitlyDeclaredAssign_independent_of_inherited (X : ClassShape) (inherited : List SMF) :
    implicitlyDeclared ({ X with smfs := X.smfs ++ inherited.map inheritedConstructorViaUsing } : ClassShape) SpecialKind.copyAssign =
      implicitlyDeclared X SpecialKind.copyAssign ∧
      implicitlyDeclared ({ X with smfs := X.smfs ++ inherited.map inheritedConstructorViaUsing } : ClassShape) SpecialKind.moveAssign =
        implicitlyDeclared X SpecialKind.moveAssign := by
  refine ⟨?_, ?_⟩
  · exact implicitlyDeclared_independent_of_inherited X inherited SpecialKind.copyAssign
  · exact implicitlyDeclared_independent_of_inherited X inherited SpecialKind.moveAssign

/-! ## [class.copy.assign]/10–11 – constexpr; implicit definition -/

/-- [class.copy.assign]/10: an implicitly-defined copy/move assignment operator
is constexpr. -/
def implicitAssignIsConstexpr (_X : ClassShape) (_move : Bool) : Bool := true

/-- [class.copy.assign]/11: before the defaulted copy/move assignment operator
for a class is implicitly defined, all non-user-provided copy/move assignment
operators for its direct base classes and non-static data members are
implicitly defined; an implicitly-declared one has an implied exception
specification. -/
inductive AssignDefinitionEvent where
  /-- The copy/move assignment operator of class `X` is implicitly defined. -/
  | assignOf (X : EntityId)
  /-- The assignment operators of the direct base classes and members of `X`. -/
  | subobjectAssignsOf (X : EntityId)
  deriving DecidableEq, Repr, Inhabited

/-- The required ordering of implicit definitions. -/
def assignDefinitionOrderRespected (events : List AssignDefinitionEvent) (X : ClassShape) : Bool :=
  events.takeWhile (· != .assignOf X.id) |>.any (· == .subobjectAssignsOf X.id)

/-! ## [class.copy.assign]/12 – memberwise assignment -/

/-- How a subobject is assigned by the implicitly-defined copy/move assignment
operator of a non-union class ([class.copy.assign]/12). -/
inductive AssignStepKind where
  /-- Of class type: as if by a call to `operator=` with the subobject as
  object expression and the corresponding subobject of `x` as the single
  argument, as if by explicit qualification (ignoring virtual overriding
  functions in more derived classes). -/
  | qualifiedOperatorCall
  /-- An array: each element is assigned in the manner appropriate to its
  element type. -/
  | elementwise
  /-- Of scalar type: the built-in assignment operator is used. -/
  | builtin
  deriving DecidableEq, Repr, Inhabited

/-- One step of the memberwise assignment. -/
structure AssignStep where
  target : SubobjectInitialization
  kind : AssignStepKind
  deriving DecidableEq, Repr

/-- The manner appropriate to a member's type. -/
def assignKindForMember (m : DataMember) : AssignStepKind :=
  match m.ty with
  | .classType _ true _ => .elementwise
  | .classType _ false _ => .qualifiedOperatorCall
  | _ => .builtin

/-- [class.copy.assign]/12: the implicitly-defined copy/move assignment operator
for a non-union class `X` performs memberwise copy/move assignment of its
subobjects: the direct base classes first, in base-specifier-list order, then
the immediate non-static data members, in declaration order. -/
def memberwiseAssignPlan (X : ClassShape) : List AssignStep :=
  X.bases.map (fun b => { target := .base b, kind := .qualifiedOperatorCall }) ++
    X.members.map (fun m => { target := .member m, kind := assignKindForMember m })

/-- The plan assigns exactly the direct bases and members in the stated order. -/
theorem memberwiseAssignPlan_targets (X : ClassShape) :
    (memberwiseAssignPlan X).map (·.target) = ctorCallOrder X := by
  simp [memberwiseAssignPlan, ctorCallOrder, Function.comp_def]

/-- It is unspecified whether subobjects representing virtual base classes are
assigned more than once by the implicitly-defined copy/move assignment
operator: the implementation chooses how many times each virtual base is
assigned, subject to being at least once. -/
structure VirtualBaseAssignmentChoice (X : ClassShape) where
  /-- How many times each virtual base class subobject is assigned. -/
  count : BaseClass → Nat
  /-- Every virtual base is assigned at least once. -/
  atLeastOnce : ∀ b ∈ X.bases, b.virtual → count b ≥ 1

/-- [class.copy.assign]/12 example: `struct V { }; struct A : virtual V { };
struct B : virtual V { }; struct C : B, A { };` — it is unspecified whether
`V` is assigned twice for `C`. -/
private def exV : ClassFacts := Inhabited.default
private def exC : ClassShape :=
  { id := EntityId.mk 2, hasVirtualBases := true,
    bases := [{ id := EntityId.mk 3, name := ClassName.identifier "B", virtual := false, facts := exV },
      { id := EntityId.mk 4, name := ClassName.identifier "A", virtual := false, facts := exV }] }

/-- Two virtual bases (one through `A`, one through `B`) are both assigned at least once. -/
def exampleCChoiceOnce : VirtualBaseAssignmentChoice exC where
  count := fun _ => 1
  atLeastOnce := fun _ _ _ => Nat.le_refl 1

/-- An implementation may assign a virtual base twice. -/
def exampleCChoiceTwice : VirtualBaseAssignmentChoice exC where
  count := fun _ => 2
  atLeastOnce := fun _ _ _ => by omega

/-! ## [class.copy.assign]/13–14 – unions; result -/

/-- [class.copy.assign]/13: the implicitly-defined copy/move assignment operator
for a union `X` copies the object representation of `X`. If source and
destination are not the same object, then for each object nested within the
source, a corresponding object `o` nested within the destination is created,
and the lifetime of `o` begins before the copy is performed. -/
def unionAssignResult (sameObject : Bool) (dest representation : List Nat) : List Nat :=
  if sameObject then dest else representation

/-- Nested objects of the destination are created only when source and
destination differ. -/
def unionAssignCreatesNestedObjects (sameObject : Bool) : Bool := !sameObject

/-! ## [class.copy.assign]/14–16 – returned object; placeholder return types -/

/-- [class.copy.assign]/14: the implicitly-defined copy/move assignment operator
returns the object for which it is invoked, i.e. the object assigned to. -/
def implicitAssignReturns (_X : ClassShape) (object : EntityId) : EntityId := object

/-- Placeholder types for the return type ([dcl.fct.def.default]). -/
inductive PlaceholderType where
  /-- `auto`: the return type is deduced as a prvalue of the operand type. -/
  | auto
  /-- `decltype(auto)`: the return type is deduced as the operand's type and
  value category. -/
  | decltypeAuto
  deriving DecidableEq, Repr, Inhabited

/-- The expression `return r;` where `r` is an lvalue of type `X`: deduced
return type as a parameter type (`cv X`, `X&` or `X&&`). -/
def deduceReturnType (p : PlaceholderType) (X : EntityId) : ParamType :=
  match p with
  | .auto => { cv := {}, kind := .byValue, cls := X }
  | .decltypeAuto => { cv := {}, kind := .lvalueRef, cls := X }

/-- [class.copy.assign]/15, [dcl.fct.def.default]: a defaulted copy/move
assignment operator shall return `X&`. -/
def defaultedAssignReturnTypeRule (p : PlaceholderType) (X : EntityId) : Requirement :=
  ⟨(deduceReturnType p X).kind == ParamKind.lvalueRef, Conformance.illFormed⟩

/-- [class.copy.assign]/16 example: `struct A { decltype(auto) operator=(A&&) = default; };`
is OK — the return type is `A&`. -/
example : (defaultedAssignReturnTypeRule PlaceholderType.decltypeAuto (EntityId.mk 1)).holds := by
  simp [defaultedAssignReturnTypeRule, deduceReturnType]
/-- `struct B { auto operator=(B&&) = default; };` — error: the return type is
`B`, which violates [dcl.fct.def.default]. -/
example : ¬ (defaultedAssignReturnTypeRule PlaceholderType.auto (EntityId.mk 2)).holds := by
  simp [defaultedAssignReturnTypeRule, deduceReturnType]

end CppStd.Classes.Part01
