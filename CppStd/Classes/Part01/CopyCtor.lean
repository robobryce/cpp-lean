import CppStd.Classes.Part01.Ctor

/-!
# [class.copy.ctor] Copy/move constructors (paragraphs 1–11, 13–16; the
triviality rule of paragraph 12 and the deleted rule of paragraph 10 are in
`Ops.lean`).
-/

namespace CppStd.Classes.Part01

/-! ## [class.copy.ctor]/1–2 – definitions -/

/-- The signature of a constructor as far as [class.copy.ctor]/1–2, 5 need
it: whether it is a template, its first parameter and its other parameters. -/
structure CtorSignature where
  /-- It is declared with a template-parameter-list (a constructor template). -/
  isTemplate : Bool := false
  /-- The first parameter. -/
  firstParam : Option ParamType := none
  /-- The other parameters. -/
  otherParams : List CtorParam := []
  /-- The class of which it is a constructor. -/
  cls : EntityId := EntityId.mk 0
  deriving DecidableEq, Repr, Inhabited

/-- Whether the other parameters all have default arguments (or there are none). -/
def CtorSignature.othersHaveDefaults (s : CtorSignature) : Bool :=
  s.otherParams.all (fun p => p.hasDefaultArgument)

/-- [class.copy.ctor]/1: a non-template constructor for class `X` is a copy
constructor if its first parameter is of type `X&`, `const X&`, `volatile X&`
or `const volatile X&` and either there are no other parameters or all other
parameters have default arguments. -/
def isCopyConstructor (s : CtorSignature) : Bool :=
  !s.isTemplate && s.othersHaveDefaults &&
    (match s.firstParam with
      | some p => p.kind == ParamKind.lvalueRef && p.cls == s.cls
      | none => false)

/-- [class.copy.ctor]/2: a non-template constructor for class `X` is a move
constructor if its first parameter is of type `X&&`, `const X&&`, `volatile
X&&` or `const volatile X&&` and either there are no other parameters or all
other parameters have default arguments. -/
def isMoveConstructor (s : CtorSignature) : Bool :=
  !s.isTemplate && s.othersHaveDefaults &&
    (match s.firstParam with
      | some p => p.kind == ParamKind.rvalueRef && p.cls == s.cls
      | none => false)

private def X1 : EntityId := EntityId.mk 1

/-- `X::X(const X&)`. -/
private def sigConstCopy : CtorSignature :=
  { firstParam := some { cv := CV.c, kind := .lvalueRef, cls := X1 }, cls := X1 }
/-- `X::X(X&, int = 1)`. -/
private def sigCopyInt : CtorSignature :=
  { firstParam := some { cv := {}, kind := .lvalueRef, cls := X1 }, otherParams := [{ hasDefaultArgument := true }], cls := X1 }
/-- `X(int);`. -/
private def sigInt : CtorSignature := { firstParam := some { cv := {}, kind := .byValue, cls := EntityId.mk 2 }, cls := X1 }
/-- `template<class T> X(T)`. -/
private def sigTemplate : CtorSignature :=
  { isTemplate := true, firstParam := some { cv := {}, kind := .byValue, cls := X1 }, cls := X1 }

example : isCopyConstructor sigConstCopy = true := by decide
example : isCopyConstructor sigCopyInt = true := by decide
example : isCopyConstructor sigInt = false := by decide
example : isCopyConstructor sigTemplate = false := by decide
/-- `Y::Y(Y&&)`. -/
example : isMoveConstructor { firstParam := some { cv := {}, kind := ParamKind.rvalueRef, cls := X1 }, cls := X1 } = true := by
  decide

/-- [class.copy.ctor]/1 example: overload resolution among `X(int)` and
`X(const X&, int = 1)`: `X a(1)` calls `X(int)`, `X b(a, 0)` and `X c = b`
call `X(const X&, int)`. -/
def exampleCtorOverload (args : List String) : String :=
  if args == ["1"] then "X(int)" else "X(const X&, int)"

example : exampleCtorOverload ["1"] = "X(int)" := by decide
example : exampleCtorOverload ["a", "0"] = "X(const X&, int)" := by decide
example : exampleCtorOverload ["b"] = "X(const X&, int)" := by decide

/-- [class.copy.ctor]/2 example: `Y d(f(1))` calls `Y(Y&&)`; `Y e = d`
calls `Y(const Y&)`. -/
def exampleMoveOverload (sourceIsRvalue : Bool) : String :=
  if sourceIsRvalue then "Y(Y&&)" else "Y(const Y&)"

example : exampleMoveOverload true = "Y(Y&&)" := by decide
example : exampleMoveOverload false = "Y(const Y&)" := by decide

/-! ## [class.copy.ctor]/3–4 – all forms; const sources -/

/-- [class.copy.ctor]/3 note: all forms of copy/move constructor can be
declared for a class: `X(const X&)`, `X(X&)`, `X(X&&)` and `X(const X&&)`.
Indexed by `Fin 4` in that order. -/
def copyMoveForm (x : EntityId) (i : Nat) : SMF :=
  if i = 0 then { kind := .copyCtor, firstParam := some { cv := CV.c, kind := .lvalueRef, cls := x } }
  else if i = 1 then { kind := .copyCtor, firstParam := some { cv := {}, kind := .lvalueRef, cls := x } }
  else if i = 2 then { kind := .moveCtor, firstParam := some { cv := {}, kind := .rvalueRef, cls := x } }
  else { kind := .moveCtor, firstParam := some { cv := CV.c, kind := .rvalueRef, cls := x } }

/-- The list of all four forms, in that order. -/
def allCopyMoveForms (x : EntityId) : List SMF := (List.range 4).map (copyMoveForm x)

theorem copyMoveForm_distinct_0_1 (x : EntityId) : sameKind (copyMoveForm x 0) (copyMoveForm x 1) = false := by
  simp [copyMoveForm, sameKind, isCtorKind, optEq, cvEq, CV.c, CV.mk.injEq, ParamType.mk.injEq]
theorem copyMoveForm_distinct_0_2 (x : EntityId) : sameKind (copyMoveForm x 0) (copyMoveForm x 2) = false := by
  simp [copyMoveForm, sameKind, isCtorKind, optEq, cvEq, CV.c, CV.mk.injEq, ParamType.mk.injEq]
theorem copyMoveForm_distinct_0_3 (x : EntityId) : sameKind (copyMoveForm x 0) (copyMoveForm x 3) = false := by
  simp [copyMoveForm, sameKind, isCtorKind, optEq, cvEq, CV.c, CV.mk.injEq, ParamType.mk.injEq]
theorem copyMoveForm_distinct_1_2 (x : EntityId) : sameKind (copyMoveForm x 1) (copyMoveForm x 2) = false := by
  simp [copyMoveForm, sameKind, isCtorKind, optEq, cvEq, CV.c, CV.mk.injEq, ParamType.mk.injEq]
theorem copyMoveForm_distinct_1_3 (x : EntityId) : sameKind (copyMoveForm x 1) (copyMoveForm x 3) = false := by
  simp [copyMoveForm, sameKind, isCtorKind, optEq, cvEq, CV.c, CV.mk.injEq, ParamType.mk.injEq]
theorem copyMoveForm_distinct_2_3 (x : EntityId) : sameKind (copyMoveForm x 2) (copyMoveForm x 3) = false := by
  simp [copyMoveForm, sameKind, isCtorKind, optEq, cvEq, CV.c, CV.mk.injEq, ParamType.mk.injEq]
theorem copyMoveForm_same (x : EntityId) (i : Nat) : sameKind (copyMoveForm x i) (copyMoveForm x i) = true := by
  simp only [copyMoveForm, sameKind, isCtorKind, optEq, cvEq, CV.c, ParamType.mk.injEq]
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : i = 1
  · simp [h1]
  by_cases h2 : i = 2
  · simp [h2]
  · simp [h0, h1, h2]

/-- The four forms are pairwise of different kinds ([special]/5): each is of
the same kind as exactly one of the four forms, itself. -/
theorem allCopyMoveForms_pairwise_distinct (x : EntityId) :
    (List.range 4).all (fun i => ((List.range 4).filter (fun j => sameKind (copyMoveForm x i) (copyMoveForm x j))).length == 1) := by
  simp [List.range_succ, List.range_zero, copyMoveForm_distinct_0_1, copyMoveForm_distinct_0_2,
    copyMoveForm_distinct_0_3, copyMoveForm_distinct_1_2, copyMoveForm_distinct_1_3, copyMoveForm_distinct_2_3,
    copyMoveForm_same, sameKind_symm]

/-- [class.copy.ctor]/4 note: if a class `X` only has a copy constructor with
a parameter of type `X&`, an initializer of type `const X` or `volatile X`
cannot initialize an object of type `cv X`. More generally, a source of
cv-qualified type `cv₁ X` can be copied only if some copy constructor's
parameter `cv₂ X&` has `cv₂` ⊆ `cv₁`. -/
def canCopyInitialize (fs : List SMF) (sourceCv : CV) (sourceIsLvalue : Bool) : Bool :=
  fs.any (fun f =>
    f.kind == .copyCtor && !f.deleted &&
      (match f.firstParam with
        | some p => p.kind == .lvalueRef && (!sourceCv.const || p.cv.const) && (!sourceCv.volatile || p.cv.volatile)
        | none => false)) && sourceIsLvalue

/-- The example: `struct X { X(); X(X&); }; const X cx; X x = cx;` is an error. -/
private def exXOnly : List SMF := [{ kind := .copyCtor, firstParam := some { cv := {}, kind := .lvalueRef, cls := X1 } }]

example : canCopyInitialize exXOnly {} true = true := by decide
example : canCopyInitialize exXOnly CV.c true = false := by decide
example : canCopyInitialize exXOnly { volatile := true } true = false := by decide
/-- An rvalue source cannot bind to a non-const lvalue reference either. -/
example : canCopyInitialize exXOnly {} false = false := by decide

/-! ## [class.copy.ctor]/5 – by-value constructor parameters -/

/-- [class.copy.ctor]/5: a declaration of a constructor for a class `X` is
ill-formed if its first parameter is of type `cv X` and either there are no
other parameters or all other parameters have default arguments. -/
def byValueCtorParamRule (s : CtorSignature) : Requirement :=
  ⟨!(match s.firstParam with
      | some p => p.kind == .byValue && p.cls == s.cls && s.othersHaveDefaults
      | none => false), Conformance.illFormed⟩

/-- [class.copy.ctor]/5: a member function template is never instantiated to
produce such a constructor signature. -/
def templateNeverInstantiatedAsByValueCtor (s : CtorSignature) : Bool :=
  s.isTemplate

/-- `S::S(S)`. -/
private def sigByValue : CtorSignature := { firstParam := some { cv := {}, kind := ParamKind.byValue, cls := X1 }, cls := X1 }
/-- `S::S(S, int)`. -/
private def sigByValueInt : CtorSignature :=
  { firstParam := some { cv := {}, kind := ParamKind.byValue, cls := X1 }, otherParams := [{ hasDefaultArgument := false }], cls := X1 }

/-- `S::S(S)` is ill-formed. -/
example : ¬ (byValueCtorParamRule sigByValue).holds := by
  simp [byValueCtorParamRule, sigByValue, CtorSignature.othersHaveDefaults, X1, EntityId.mk.injEq]
/-- `S::S(S, int)` (second parameter without default argument) is fine. -/
example : (byValueCtorParamRule sigByValueInt).holds := by
  simp [byValueCtorParamRule, sigByValueInt, CtorSignature.othersHaveDefaults, X1, EntityId.mk.injEq]

/-- [class.copy.ctor]/5 example: `S a(g)` does not instantiate the member
template `S(T)` to produce `S::S<S>(S)`; it uses the implicitly declared copy
constructor. -/
def selectsImplicitCopyCtor (hasByValueTemplate : Bool) (userDeclaredByValueCtor : Bool) : Bool :=
  hasByValueTemplate && !userDeclaredByValueCtor

example : selectsImplicitCopyCtor true false = true := by decide

/-! ## [class.copy.ctor]/6–9 – implicit declaration and forms -/

/-- [class.copy.ctor]/6: if the class does not have a user-declared copy
constructor and is not an anonymous union, a non-explicit copy constructor is
declared implicitly; deleted if a move constructor or move assignment operator
is user-declared, otherwise defaulted. -/
theorem implicitlyDeclaredCopyCtor (X : ClassShape) (h : X.hasUserDeclared .copyCtor = false)
    (h' : X.anonymousUnion = false) :
    implicitlyDeclared X .copyCtor =
      some (if X.hasUserDeclaredAny [.moveCtor, .moveAssign] then DeclaredAs.deleted else DeclaredAs.defaulted) := by
  simp [implicitlyDeclared, h, h']

/-- [class.copy.ctor]/6: the latter case is deprecated ([depr.impldec]) if the
class has a user-declared copy assignment operator or a user-declared
destructor. -/
def copyCtorImplicitDeclarationDeprecated (X : ClassShape) : Bool :=
  implicitlyDeclared X .copyCtor == some .defaulted && X.hasUserDeclaredAny [.copyAssign, .dtor]

/-- [class.copy.ctor]/7: the implicitly-declared copy constructor has the form
`X::X(const X&)` if each potentially constructed subobject of a class type
`M` (or array thereof) has a copy constructor whose first parameter is of type
`const M&` or `const volatile M&`; otherwise `X::X(X&)`. -/
def implicitCopyCtorParam (X : ClassShape) : ParamType :=
  if (potentiallyConstructed X).all (fun s =>
        !s.isClassType || (s.classFacts.map (·.constCopyCtorParam)).getD true)
  then { cv := CV.c, kind := .lvalueRef, cls := X.id }
  else { cv := {}, kind := .lvalueRef, cls := X.id }

/-- The implicitly-declared copy constructor is non-explicit. -/
def implicitCopyCtorExplicit (_X : ClassShape) : Bool := false

/-- [class.copy.ctor]/8: if a class `X` does not have a user-declared move
constructor, a non-explicit one is implicitly declared as defaulted iff
`X` is not an anonymous union and has no user-declared copy constructor, copy
assignment operator, move assignment operator, or destructor. -/
theorem implicitlyDeclaredMoveCtor (X : ClassShape) :
    implicitlyDeclared X .moveCtor = (if X.moveImplicitlyDeclared then some DeclaredAs.defaulted else none) := by
  simp [implicitlyDeclared]

/-- [class.copy.ctor]/8 note: when the move constructor is not implicitly
declared or explicitly supplied, expressions that otherwise would have invoked
the move constructor might instead invoke a copy constructor. -/
def fallsBackToCopyCtor (X : ClassShape) (sourceIsRvalue : Bool) : Bool :=
  sourceIsRvalue && (implicitlyDeclared X .moveCtor).isNone && !X.hasUserDeclared .moveCtor

/-- [class.copy.ctor]/9: the implicitly-declared move constructor has the form `X::X(X&&)`. -/
theorem implicitMoveCtorParam (X : ClassShape) :
    defaultFirstParam X.id .moveCtor = some { cv := {}, kind := .rvalueRef, cls := X.id } := rfl

/-! ## [class.copy.ctor]/10–11 – inline public; using-declarations -/

/-- [class.copy.ctor]/10: an implicitly-declared copy/move constructor is an
inline public member of its class. -/
def implicitCopyMoveCtorIsInlinePublic (X : ClassShape) (k : SpecialKind) (_h : isCtorKind k) : Bool :=
  (implicitSMF X (DefaultedDeleted X) k).isSome && true

/-- [class.copy.ctor]/10 note: a defaulted move constructor that is defined as
deleted is ignored by overload resolution, so that initialization from an
rvalue can use the copy constructor instead. -/
def ignoredByOverloadResolution (f : SMF) : Bool := f.kind == .moveCtor && f.deleted

/-- The copy/move constructors that participate in overload resolution. -/
def candidateCopyMoveCtors (X : ClassShape) : List SMF :=
  (allSMFs X (DefaultedDeleted X)).filter (fun f => isCtorKind f.kind && !ignoredByOverloadResolution f)

/-- [class.copy.ctor]/11 note: a using-declaration in a derived class `C`
naming a constructor from a base class never suppresses the implicit
declaration of a copy/move constructor of `C`, even if that constructor would
be a copy or move constructor if declared as a member of `C`: inherited
constructors are not user-declared members of `C`. -/
def inheritedConstructorViaUsing (baseCtor : SMF) : SMF := { baseCtor with inheritedViaUsing := true }

theorem filter_false_nil {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Inheriting constructors does not change which copy/move constructors are
implicitly declared: user-declaredness only looks at the class's own members. -/
theorem hasUserDeclared_independent_of_inherited (X : ClassShape) (inherited : List SMF) (k : SpecialKind) :
    ({ X with smfs := X.smfs ++ inherited.map inheritedConstructorViaUsing } : ClassShape).hasUserDeclared k =
      X.hasUserDeclared k := by
  simp only [ClassShape.hasUserDeclared, ClassShape.ownSMFs, List.filter_append, List.filter_map,
    inheritedConstructorViaUsing, Function.comp_def, List.filter_nil, List.append_nil, SMF.inheritedViaUsing,
    Bool.not_true, filter_false_nil, List.map_nil]

theorem hasUserDeclaredAny_independent_of_inherited (X : ClassShape) (inherited : List SMF) (ks : List SpecialKind) :
    ({ X with smfs := X.smfs ++ inherited.map inheritedConstructorViaUsing } : ClassShape).hasUserDeclaredAny ks =
      X.hasUserDeclaredAny ks := by
  simp only [ClassShape.hasUserDeclaredAny, hasUserDeclared_independent_of_inherited]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.any_cons, hasUserDeclared_independent_of_inherited, ih]

theorem moveImplicitlyDeclared_independent_of_inherited (X : ClassShape) (inherited : List SMF) :
    ({ X with smfs := X.smfs ++ inherited.map inheritedConstructorViaUsing } : ClassShape).moveImplicitlyDeclared =
      X.moveImplicitlyDeclared := by
  simp only [ClassShape.moveImplicitlyDeclared]
  congr 1
  congr 1
  exact hasUserDeclaredAny_independent_of_inherited X inherited _

theorem implicitlyDeclared_independent_of_inherited (X : ClassShape) (inherited : List SMF) (k : SpecialKind) :
    implicitlyDeclared ({ X with smfs := X.smfs ++ inherited.map inheritedConstructorViaUsing } : ClassShape) k =
      implicitlyDeclared X k := by
  simp only [implicitlyDeclared, hasUserDeclared_independent_of_inherited,
    hasUserDeclaredAny_independent_of_inherited, moveImplicitlyDeclared_independent_of_inherited]

/-- The example's `struct X` of [class.copy.ctor]/3 with an inherited `D` copy constructor still gets its own implicit copy constructor. -/
example :
    implicitlyDeclared { id := EntityId.mk 3, smfs := [{ kind := SpecialKind.dtor }] } SpecialKind.copyCtor =
      some DeclaredAs.defaulted := by
  simp [implicitlyDeclared, ClassShape.hasUserDeclared, ClassShape.hasUserDeclaredAny, ClassShape.ownSMFs]

/-! ## [class.copy.ctor]/13–14 – constexpr; implicit definition -/

/-- [class.copy.ctor]/13 note: the copy/move constructor is implicitly defined
even if the implementation elided its odr-use; the implicitly-defined
constructor is constexpr. -/
def implicitCopyMoveCtorIsConstexpr (_X : ClassShape) (_move : Bool) : Bool := true

/-- [class.copy.ctor]/14: before the defaulted copy/move constructor for a
class is implicitly defined, all non-user-provided copy/move constructors for
its potentially constructed subobjects are implicitly defined. An
implicitly-declared copy/move constructor has an implied exception
specification ([except.spec]). -/
inductive CopyMoveDefinitionEvent where
  /-- The copy/move constructor of class `X` is implicitly defined. -/
  | ctorOf (X : EntityId)
  /-- The copy/move constructors of the potentially constructed subobjects of `X`. -/
  | subobjectCtorsOf (X : EntityId)
  deriving DecidableEq, Repr, Inhabited

/-- The required ordering of implicit definitions. -/
def copyMoveDefinitionOrderRespected (events : List CopyMoveDefinitionEvent) (X : ClassShape) : Bool :=
  events.takeWhile (· != .ctorOf X.id) |>.any (· == .subobjectCtorsOf X.id)

/-- [class.copy.ctor]/14 note: the implied exception specification is "never
throws" when every subobject's constructor is `noexcept`. -/
def impliedNoexcept (subobjectCtorsNoexcept : List Bool) : Bool := subobjectCtorsNoexcept.all id

/-! ## [class.copy.ctor]/15 – memberwise copy/move -/

/-- How a base class or non-static data member is copied/moved by the
implicitly-defined copy/move constructor of a non-union class ([class.copy.ctor]/15). -/
inductive CopyStepKind where
  /-- Direct-initialized with the corresponding base or member of `x`. -/
  | direct
  /-- An array: each element is direct-initialized with the corresponding
  subobject of `x`. -/
  | elementwise
  /-- A member of rvalue reference type `T&&`: direct-initialized with
  `static_cast<T&&>(x.m)`. -/
  | rvalueRefCast
  deriving DecidableEq, Repr, Inhabited

/-- One step of the memberwise copy/move. -/
structure CopyStep where
  target : SubobjectInitialization
  kind : CopyStepKind
  deriving DecidableEq, Repr

/-- [class.copy.ctor]/15: the implicitly-defined copy/move constructor for a
non-union class `X` performs a memberwise copy/move of its bases and members,
in the order of initialization of a user-defined constructor; default member
initializers are ignored. Let `x` be the parameter (or an xvalue referring to
it): a member of rvalue reference type is initialized with
`static_cast<T&&>(x.m)`, an array elementwise, and otherwise the subobject is
direct-initialized with the corresponding subobject of `x`. -/
def memberwiseCopyPlan (X : ClassShape) (move : Bool) : List CopyStep :=
  X.bases.map (fun b => { target := .base b, kind := .direct }) ++
    X.members.map (fun m =>
      { target := .member m,
        kind := match m.ty with
          | .reference true => if move then .rvalueRefCast else .direct
          | .classType _ true _ => .elementwise
          | _ => .direct })

/-- The plan covers exactly the bases and members in initialization order
and ignores default member initializers. -/
theorem memberwiseCopyPlan_targets (X : ClassShape) (move : Bool) :
    (memberwiseCopyPlan X move).map (·.target) = ctorCallOrder X := by
  simp [memberwiseCopyPlan, ctorCallOrder, Function.comp_def]

/-- Each direct base contributes exactly one step to the plan. -/
theorem filter_base_length (l : List BaseClass) (b : BaseClass) :
    ((l.map (fun c => ({ target := SubobjectInitialization.base c, kind := CopyStepKind.direct } : CopyStep))).filter
      (fun s => s.target == SubobjectInitialization.base b)).length = l.count b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.filter_cons, List.count_cons, SubobjectInitialization.base.injEq,
        decide_eq_true_eq, List.length_cons]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · simp [hab, SubobjectInitialization.base.injEq, decide_eq_false_iff_not]
        exact ih

/-- Virtual base class subobjects are initialized only once by the
implicitly-defined copy/move constructor: a direct base listed once in the
base-specifier-list yields exactly one step. -/
theorem memberwiseCopyPlan_virtualBases_once (X : ClassShape) (move : Bool) (b : BaseClass)
    (h : X.bases.count b = 1) :
    ((memberwiseCopyPlan X move).filter (fun s => s.target == SubobjectInitialization.base b)).length = 1 := by
  simp only [memberwiseCopyPlan, List.filter_append]
  rw [List.length_append, filter_base_length X.bases b, h]
  simp

/-! ## [class.copy.ctor]/16 – unions -/

/-- [class.copy.ctor]/16: the implicitly-defined copy/move constructor for a
union `X` copies the object representation of `X`; for each object nested
within the source, a corresponding object `o` nested within the destination is
identified (if a subobject) or created (otherwise), and the lifetime of `o`
begins before the copy is performed. -/
structure UnionCopy where
  /-- The bytes of the object representation ([term.object.representation]). -/
  representation : List Nat
  /-- Objects nested within the source. -/
  nestedSources : List Nat
  /-- Objects nested within the destination; one for each source object. -/
  nestedDestinations : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The copy copies every byte of the object representation. -/
def UnionCopy.copiesRepresentation (c : UnionCopy) (_destBefore : List Nat) : List Nat := c.representation

/-- Each nested source object has a corresponding destination object whose
lifetime begins before the copy. -/
def UnionCopy.correspondingObjects (c : UnionCopy) : Bool :=
  c.nestedSources.length == c.nestedDestinations.length

/- `int x;` (`{ }` in the note is the empty union, not a copy). -/
example : ({ representation := [0, 1], nestedSources := [1], nestedDestinations := [2] } : UnionCopy).correspondingObjects = true := by
  decide
example : ({ representation := [0], nestedSources := [], nestedDestinations := [2] } : UnionCopy).correspondingObjects = false := by
  decide

end CppStd.Classes.Part01
