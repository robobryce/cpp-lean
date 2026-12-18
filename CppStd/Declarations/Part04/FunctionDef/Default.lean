import CppStd.Declarations.Part04.FunctionDef.General

/-!
# [dcl.fct.def.default]: explicitly-defaulted functions (paragraphs 1–6)
-/

namespace CppStd.Declarations.Part04

/-! ## Paragraph 1: what may be explicitly defaulted -/

/- Special member functions ([special]). -/
inductive SpecialMemberKind where
  | defaultConstructor | copyConstructor | moveConstructor
  | destructor | copyAssignment | moveAssignment
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.default]/1: the kinds of function that may be explicitly
defaulted: a special member function ([special]), a comparison operator
function ([over.binary], [class.compare.default]) or a postfix increment or
decrement operator function ([over.inc.default]). -/
inductive DefaultableKind where
  | specialMember (k : SpecialMemberKind)
  | comparisonOperator
  | postfixIncDec
  deriving Repr, DecidableEq, Inhabited

/-- The part of a function's declaration that [dcl.fct.def.default] compares
with the corresponding implicitly-declared function. -/
structure SpecialMemberShape where
  /-- Return type. -/
  ret : CppType
  /-- Parameter types (explicit object parameter first, if any). -/
  params : List QualType := []
  /-- `ref-qualifier`, if any. -/
  ref : RefQualifier := none
  /-- Has a (non-throwing) `noexcept-specifier`. -/
  isNoexcept : Bool := false
  /-- Has a default argument. -/
  hasDefaultArgs : Bool := false
  deriving Inhabited

/-- How a function of a class is declared ([dcl.fct.def.default]/5,
[class.ctor], [class.copy.ctor], ...). -/
inductive DeclaredHow where
  /-- Implicitly declared ([class.ctor], ...). -/
  | implicit
  /-- Explicitly defaulted on its first declaration. -/
  | defaultedFirst
  /-- Explicitly defaulted after its first declaration. -/
  | defaultedLater
  /-- Deleted on its first declaration. -/
  | deletedFirst
  /-- User-provided body. -/
  | userDefined
  deriving Repr, DecidableEq, Inhabited

/-- A function as seen by [dcl.fct.def.default]. -/
structure DefaultedFn where
  name : String
  kind : Option DefaultableKind := none
  shape : SpecialMemberShape := default
  /-- How the function is declared or defined. -/
  how : DeclaredHow := .userDefined
  /-- The class of which it is a member (for an implicit object parameter). -/
  cls : EntityId := default
  /-- The function is constexpr-suitable ([dcl.constexpr]). -/
  isConstexprSuitable : Bool := false
  /-- Declared `inline`. -/
  isInline : Bool := false
  /-- Declared `constexpr`. -/
  isConstexpr : Bool := false
  deriving Inhabited

/-- [dcl.fct.def.default]/5: explicitly-defaulted and implicitly-declared
functions are collectively called *defaulted*. -/
def DefaultedFn.isDefaulted (f : DefaultedFn) : Bool :=
  match f.how with
  | .implicit | .defaultedFirst | .defaultedLater => true
  | _ => false

/-- [dcl.fct.def.default]/1: a function that is explicitly defaulted shall be
a special member function, comparison operator function, or postfix
increment or decrement operator function, and shall not have default
arguments ([dcl.fct.default]). -/
def explicitlyDefaultable (f : DefaultedFn) : Bool :=
  f.kind.isSome && !f.shape.hasDefaultArgs

theorem explicitlyDefaultable_requires_kind (f : DefaultedFn)
    (h : f.kind.isNone) : ¬explicitlyDefaultable f := by
  intro hc
  have hk := (Bool.and_eq_true_iff.mp hc).1
  cases hk' : f.kind with
  | none => rw [hk'] at h hk; simp at hk
  | some k => rw [hk'] at h; simp at h

theorem explicitlyDefaultable_requires_noDefaultArgs (f : DefaultedFn)
    (h : f.shape.hasDefaultArgs) : ¬explicitlyDefaultable f := by
  simp [explicitlyDefaultable, h]

/-! ## Paragraph 2: comparison with the implicitly-declared function -/

/-- The allowed differences ([dcl.fct.def.default]/2) between an explicitly
defaulted special member function F1 and the corresponding implicitly
declared special member function F2. -/
inductive AllowedDiff where
  /-- F1 is an assignment operator with the `&` ref-qualifier. -/
  | ampRefQual
  /-- F2 is an assignment operator (implicit object parameter ``lvalue
  reference to C``) and F1 has an explicit object parameter of that type. -/
  | explicitObjectParam
  /-- F1 and F2 have differing exception specifications. -/
  | noexcept
  /-- F2 has a non-object parameter of type ``lvalue reference to const C``
  and F1's is ``lvalue reference to C``. -/
  | constToNonconst (i : Nat)
  /-- F2 has a non-object parameter of type ``lvalue reference to C`` and
  F1's is ``lvalue reference to const C``; F1 is defined as deleted if
  explicitly defaulted on its first declaration, and otherwise the program is
  ill-formed. -/
  | nonconstToConst (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Whether `q` is ``lvalue reference to (optionally const) C``. -/
def isLrefToClass (const : Bool) (C : EntityId) (q : QualType) : Bool :=
  match q.ty with
  | CppType.reference .lvalue (.mk cv (CppType.class_ e)) =>
    e == C && cv.const == const && !cv.volatile
  | _ => false

/-- Difference between corresponding non-object parameters at index `i`. -/
def paramDiff (C : EntityId) (i : Nat) (p1 p2 : QualType) : Option (List AllowedDiff) :=
  if typeCode p1 == typeCode p2 then some []
  else if isLrefToClass false C p1 && isLrefToClass true C p2 then some [.constToNonconst i]
  else if isLrefToClass true C p1 && isLrefToClass false C p2 then some [.nonconstToConst i]
  else none

/-- Pairwise parameter differences; `none` if the lists differ anywhere else. -/
def paramsDiff (C : EntityId) : List QualType → List QualType → Nat →
    Option (List AllowedDiff)
  | [], [], _ => some []
  | p1 :: ps1, p2 :: ps2, i =>
    match paramDiff C i p1 p2 with
    | some ds => (paramsDiff C ps1 ps2 (i + 1)).map (ds ++ ·)
    | none => none
  | _, _, _ => none

theorem paramsDiff_refl (C : EntityId) (ps : List QualType) (i : Nat) :
    paramsDiff C ps ps i = some [] := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => simp [paramsDiff, paramDiff, ih]

/-- [dcl.fct.def.default]/2: compare an explicitly defaulted special member
function F1 of class C with the corresponding implicitly declared special
member function F2 (an assignment operator if `F2IsAssignment`, so F2 has an
implicit object parameter of type ``lvalue reference to C``). The result is
the list of allowed differences, or `none` if F1 differs from F2 in any other
way (the program is ill-formed). -/
def compareDefaulted (C : EntityId) (F2IsAssignment : Bool)
    (F1 F2 : SpecialMemberShape) : Option (List AllowedDiff) :=
  let exc (ds : List AllowedDiff) : Option (List AllowedDiff) :=
    if F1.isNoexcept == F2.isNoexcept then some ds else some (ds ++ [.noexcept])
  let refq (ds : List AllowedDiff) : Option (List AllowedDiff) :=
    match F1.ref, F2.ref with
    | some .lvalue, none => exc (ds ++ [.ampRefQual])
    | _, _ => if F1.ref == F2.ref then exc ds else none
  if !(typeCode (QualType.unqual F1.ret) == typeCode (QualType.unqual F2.ret)) then none
  else
    let base : Option (List AllowedDiff) :=
      match F1.params, F2.params with
      | e :: r1, r2 =>
        if F2IsAssignment && isLrefToClass false C e && r1.length == r2.length then
          (paramsDiff C r1 r2 1).map (· ++ [.explicitObjectParam])
        else paramsDiff C F1.params F2.params 0
      | [], [] => some []
      | _, _ => none
    match base with
    | some ds => refq ds
    | none => none

theorem compareDefaulted_refl (C : EntityId) (b : Bool) (F : SpecialMemberShape)
    (h : ∀ e ∈ F.params.head?, ¬isLrefToClass false C e) :
    compareDefaulted C b F F = some [] := by
  simp only [compareDefaulted]
  cases hp : F.params with
  | nil => cases F.ref <;> simp
  | cons e r =>
    rw [hp] at h
    cases F.ref <;> simp [h e (by simp), paramsDiff_refl]

/-! ## Paragraphs 2–3: consequences -/

/-- Conformance of an explicitly defaulted function ([dcl.fct.def.default]/1–2). -/
inductive DefaultedConformance where
  /-- Well-formed; the function is implicitly defined when used. -/
  | ok
  /-- Well-formed, but defined as deleted (F1 takes ``lvalue reference to
  const C`` where F2 takes ``lvalue reference to C``, defaulted on its first
  declaration). -/
  | okButDeleted
  /-- Ill-formed. -/
  | illFormed
  deriving Repr, DecidableEq

/-- [dcl.fct.def.default]/1–2: the program is ill-formed if an explicitly
defaulted function is not of a defaultable kind, has default arguments, or
differs from the implicitly declared function other than as allowed; the
last bullet makes the function deleted if defaulted on its first
declaration and the program ill-formed otherwise. -/
def defaultedConformance (f : DefaultedFn) (F2 : SpecialMemberShape) : DefaultedConformance :=
  if !explicitlyDefaultable f then .illFormed
  else
    match compareDefaulted f.cls (f.kind == some (.specialMember .copyAssignment) ||
      f.kind == some (.specialMember .moveAssignment)) f.shape F2 with
    | none => .illFormed
    | some ds =>
      if ds.any (fun d => match d with | .nonconstToConst _ => true | _ => false) then
        if f.how == .defaultedFirst || f.how == .implicit then .okButDeleted else .illFormed
      else .ok

/-- Properties that are given implicitly to a function
([dcl.fct.def.default]/3). -/
structure ImplicitProps where
  isInline : Bool
  isConstexpr : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.default]/3: a function explicitly defaulted on its first
declaration is implicitly `inline` ([dcl.inline]), and implicitly `constexpr`
([dcl.constexpr]) if it is constexpr-suitable. Other defaulted functions are
not implicitly constexpr. -/
def implicitProps (f : DefaultedFn) : ImplicitProps :=
  if f.how == .defaultedFirst then ⟨true, f.isConstexprSuitable⟩ else ⟨f.isInline, f.isConstexpr⟩

theorem implicitProps_defaultedFirst (f : DefaultedFn) (h : f.how = .defaultedFirst) :
    implicitProps f = ⟨true, f.isConstexprSuitable⟩ := by simp [implicitProps, h]

theorem implicitProps_other (f : DefaultedFn) (h : f.how ≠ .defaultedFirst) :
    implicitProps f = ⟨f.isInline, f.isConstexpr⟩ := by simp [implicitProps, h]

/-! ## Paragraph 5: defaulted functions and their definitions -/

/-- [dcl.fct.def.default]/5: a function is *user-provided* if it is
user-declared and not explicitly defaulted or deleted on its first
declaration. -/
def DefaultedFn.isUserProvided (f : DefaultedFn) : Bool :=
  match f.how with
  | .defaultedLater | .deletedFirst | .userDefined => true
  | _ => false

/-- Information about a defaulted function deciding whether its implicit
definition is deleted ([dcl.fct.def.default]/5). -/
structure DeletedInfo where
  /-- The function is a defaulted prospective destructor ([class.dtor]). -/
  isProspectiveDestructor : Bool := false
  /-- ... that is a destructor. -/
  isDestructor : Bool := false
  /-- The function is an eligible special member function ([special]). -/
  isEligibleSpecialMember : Bool := false
  /-- The function is a special member function. -/
  isSpecialMember : Bool := false
  deriving Inhabited

/-- [dcl.fct.def.default]/5: a defaulted prospective destructor that is not a
destructor is defined as deleted; a defaulted special member function that is
neither a prospective destructor nor an eligible special member function is
defined as deleted. -/
def DefaultedFn.implicitlyDeleted (f : DefaultedFn) (info : DeletedInfo) : Bool :=
  f.isDefaulted &&
    ((info.isProspectiveDestructor && !info.isDestructor) ||
      (info.isSpecialMember && !(info.isProspectiveDestructor || info.isEligibleSpecialMember)))

/-- When and how a function gets its definition ([dcl.fct.def.default]/5). -/
inductive DefinitionStatus where
  /-- Implicitly defined when odr-used ([basic.def.odr]) or needed for
  constant evaluation ([expr.const.defns]). -/
  | whenOdrUsed
  /-- (User-provided, explicitly defaulted after its first declaration.)
  Implicitly defined at the point where it is explicitly defaulted. -/
  | atPointOfDefaulting
  /-- Has a user-provided definition. -/
  | userProvided
  /-- Defined as deleted. -/
  | deleted
  /-- Ill-formed: explicitly defaulted after its first declaration but
  implicitly defined as deleted. -/
  | illFormed
  deriving Repr, DecidableEq

/-- [dcl.fct.def.default]/5. -/
def definitionStatus (f : DefaultedFn) (info : DeletedInfo) : DefinitionStatus :=
  if f.implicitlyDeleted info then
    if f.isUserProvided then
      if f.how == .defaultedLater then .illFormed else .deleted
    else .deleted
  else
    if f.isUserProvided then
      if f.how == .defaultedLater then .atPointOfDefaulting else .userProvided
    else if f.isDefaulted then .whenOdrUsed else .userProvided

theorem definitionStatus_defaulted_notDeleted (f : DefaultedFn) (info : DeletedInfo)
    (hd : f.isDefaulted) (hnp : ¬f.isUserProvided) (hnd : ¬f.implicitlyDeleted info) :
    definitionStatus f info = .whenOdrUsed := by
  have hnd' : f.implicitlyDeleted info = false := by simp [hnd]
  have hnp' : f.isUserProvided = false := by simp [hnp]
  simp [definitionStatus, hd, hnp', hnd']

/-- A user-provided explicitly-defaulted function is implicitly defined at the
point where it is explicitly defaulted. -/
theorem definitionStatus_defaultedLater (f : DefaultedFn) (info : DeletedInfo)
    (h : f.how = .defaultedLater) (hnd : ¬f.implicitlyDeleted info) :
    definitionStatus f info = .atPointOfDefaulting := by
  have hnd' : f.implicitlyDeleted info = false := by simp [hnd]
  simp [definitionStatus, DefaultedFn.isUserProvided, h, hnd']

/-- A user-provided explicitly-defaulted function that is implicitly defined
as deleted makes the program ill-formed. -/
theorem definitionStatus_defaultedLater_deleted (f : DefaultedFn) (info : DeletedInfo)
    (h : f.how = .defaultedLater) (hd : f.implicitlyDeleted info) :
    definitionStatus f info = .illFormed := by
  simp [definitionStatus, DefaultedFn.isUserProvided, hd, h]

/-- A defaulted function that is neither a prospective destructor nor an
eligible special member function is implicitly defined as deleted. -/
theorem definitionStatus_implicitlyDeleted (f : DefaultedFn) (info : DeletedInfo)
    (hs : f.how = .defaultedFirst) (hm : info.isSpecialMember)
    (hn : ¬info.isEligibleSpecialMember) (hp : ¬info.isProspectiveDestructor) :
    definitionStatus f info = .deleted := by
  simp [definitionStatus, DefaultedFn.implicitlyDeleted, DefaultedFn.isUserProvided,
    DefaultedFn.isDefaulted, hs, hm, hn, hp]

/-! ## The examples -/

/- The example of [dcl.fct.def.default]/4: `struct S`. `S(int a = 0)` is an
error (default argument), `void operator=(const S&) = default` is an error
(non-matching return type), `~S() noexcept(false) = default` is OK despite
the mismatched exception specification, and `S::S(S&) = default` outside the
class defines the copy constructor. -/

namespace Example4

def S : EntityId := ⟨1⟩

def SRef : CppType := CppType.reference .lvalue (QualType.mk {} (CppType.class_ S))

def intQ : QualType := QualType.unqual (CppType.fundamental Fundamental.int)

/- `S(int a = 0) = default;` -/
def ctorWithDefault : DefaultedFn :=
  ⟨"S", some (.specialMember .defaultConstructor), ⟨CppType.class_ S, [intQ], none, false, true⟩,
    .defaultedFirst, S, false, false, false⟩

/-- `void operator=(const S&) = default;` -/
def badAssign : DefaultedFn :=
  ⟨"operator=", some (.specialMember .copyAssignment),
    ⟨CppType.fundamental Fundamental.void,
      [QualType.mk {} (CppType.reference .lvalue (QualType.mk CV.c (CppType.class_ S)))], none, false, false⟩,
    .defaultedFirst, S, false, false, false⟩

/-- `~S() noexcept(false) = default;` -/
def dtorNoexceptFalse : DefaultedFn :=
  ⟨"~S", some (.specialMember .destructor), ⟨CppType.fundamental Fundamental.void, [], none, false, false⟩,
    .defaultedFirst, S, false, false, false⟩

/-- `S(S&) = default;` (not the first declaration). -/
def copyCtorLater : DefaultedFn :=
  ⟨"S", some (.specialMember .copyConstructor),
    ⟨CppType.class_ S, [QualType.mk {} (CppType.reference .lvalue (QualType.unqual (CppType.class_ S)))], none, true, false⟩,
    .defaultedLater, S, false, false, false⟩

/-- The implicitly declared counterparts F2. -/
def implicitCtorF2 : SpecialMemberShape := ⟨CppType.class_ S, [], none, true, false⟩
def implicitAssignF2 : SpecialMemberShape :=
  ⟨CppType.reference .lvalue (QualType.mk {} (CppType.class_ S)),
    [QualType.mk {} (CppType.reference .lvalue (QualType.mk CV.c (CppType.class_ S)))], none, true, false⟩
def implicitDtorF2 : SpecialMemberShape := ⟨CppType.fundamental Fundamental.void, [], none, true, false⟩
def implicitCopyF2 : SpecialMemberShape :=
  ⟨CppType.class_ S, [QualType.mk {} (CppType.reference .lvalue (QualType.mk CV.c (CppType.class_ S)))], none, true, false⟩

-- error: default argument
#guard defaultedConformance ctorWithDefault implicitCtorF2 = .illFormed
-- error: non-matching return type
#guard compareDefaulted S true badAssign.shape implicitAssignF2 = none
#guard defaultedConformance badAssign implicitAssignF2 = .illFormed
-- An assignment operator with an explicit object parameter and `&` is allowed.
def goodAssign : SpecialMemberShape :=
  ⟨CppType.reference .lvalue (QualType.mk {} (CppType.class_ S)),
    [QualType.mk {} (CppType.reference .lvalue (QualType.unqual (CppType.class_ S))),
      QualType.mk {} (CppType.reference .lvalue (QualType.mk CV.c (CppType.class_ S)))],
    some .lvalue, true, false⟩
#guard compareDefaulted S true goodAssign implicitAssignF2 = some [.explicitObjectParam, .ampRefQual]
-- OK, despite mismatched exception specification
#guard defaultedConformance dtorNoexceptFalse implicitDtorF2 = .ok
#guard compareDefaulted S false dtorNoexceptFalse.shape implicitDtorF2 = some [.noexcept]
-- OK, defines copy constructor
#guard compareDefaulted S false copyCtorLater.shape implicitCopyF2 = some [.constToNonconst 0]
#guard definitionStatus copyCtorLater {} = .atPointOfDefaulting

/- The part of the example with `struct T` and `struct U`: `U(U &&) noexcept
= default;` is well-formed although `T::T(T&&)` is `noexcept(false)`: the
exception specifications may differ. -/
def T : EntityId := ⟨2⟩
def U : EntityId := ⟨3⟩

def uMoveCtor : DefaultedFn :=
  ⟨"U", some (.specialMember .moveConstructor),
    ⟨CppType.class_ U,
      [QualType.mk {} (CppType.reference .rvalue (QualType.unqual (CppType.class_ U)))], none, true, false⟩,
    .defaultedFirst, U, false, false, false⟩

/-- The implicitly declared `U(U&&)`, whose exception specification is
potentially-throwing because the move constructor of member `t` of class
`T` is potentially-throwing ([except.spec]). -/
def uMoveF2 : SpecialMemberShape :=
  ⟨CppType.class_ U,
    [QualType.mk {} (CppType.reference .rvalue (QualType.unqual (CppType.class_ U)))], none, false, false⟩

#guard compareDefaulted U false uMoveCtor.shape uMoveF2 = some [.noexcept]
#guard defaultedConformance uMoveCtor uMoveF2 = .ok

/-- Outcome of calling a function whose implicit definition performs the
subobject operations `ops`, each of which either throws or not. -/
inductive CallOutcome where
  | returns
  /-- An operation exited via an exception which propagates to the caller. -/
  | throws
  /-- `std::terminate` is called because an exception would leave a
  potentially-throwing `noexcept` function ([except.terminate]). -/
  | terminates
  deriving Repr, DecidableEq, Inhabited

/-- If an exception escapes a `noexcept` function, `std::terminate` is
called. -/
def callOutcome (isNoexcept : Bool) (ops : List Bool) : CallOutcome :=
  if ops.any id then if isNoexcept then .terminates else .throws else .returns

-- `U u2 = static_cast<U&&>(u1);` calls `std::terminate` if `T::T(T&&)` throws.
#guard callOutcome true [true] = .terminates
#guard callOutcome true [false] = .returns
#guard callOutcome false [true] = .throws

end Example4

/- The example of [dcl.fct.def.default]/6: every member of `struct trivial`
is explicitly defaulted on its first declaration, hence a defaulted, not
user-provided function implicitly defined when odr-used;
`nontrivial1::nontrivial1() = default` is not the first declaration, so
that constructor is user-provided and defined at that point. -/

namespace Example6

def trivial : List SpecialMemberKind :=
  [.defaultConstructor, .copyConstructor, .moveConstructor, .copyAssignment,
    .moveAssignment, .destructor]

def trivialMember (k : SpecialMemberKind) : DefaultedFn :=
  ⟨"", some (.specialMember k), default, .defaultedFirst, default, false, false, false⟩

#guard trivial.all (fun k => definitionStatus (trivialMember k) {} = .whenOdrUsed)
#guard trivial.all (fun k => !(trivialMember k).isUserProvided)
#guard trivial.all (fun k => implicitProps (trivialMember k) |>.isInline)

def nontrivial1Ctor : DefaultedFn :=
  ⟨"nontrivial1", some (.specialMember .defaultConstructor), default, .defaultedLater, default, false, false, false⟩

#guard definitionStatus nontrivial1Ctor {} = .atPointOfDefaulting
#guard nontrivial1Ctor.isUserProvided

end Example6

end CppStd.Declarations.Part04
