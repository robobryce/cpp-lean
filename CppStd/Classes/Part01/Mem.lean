import CppStd.Classes.Part01.Name

/-!
# [class.mem.general] Class members — general (part 1: grammar and
declarations, paragraphs 1–12)
-/

namespace CppStd.Classes.Part01

/-! ## [class.mem.general]/1 – grammar-derived rules -/

/-- What the token sequence `= 0` in a member-declarator denotes. -/
inductive EqZeroMeaning where
  /-- A `pure-specifier`. -/
  | pureSpecifier
  /-- A `brace-or-equal-initializer`. -/
  | initializer
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/1: "In the absence of a virt-specifier-seq, the token
sequence `= 0` is treated as a pure-specifier if the type of the declarator-id
is a function type, and is otherwise treated as a brace-or-equal-initializer." -/
def interpretEqZero (declaratorIdType : CppType) (hasVirtSpecifierSeq : Bool) : EqZeroMeaning :=
  if !hasVirtSpecifierSeq && declaratorIdType.isFunction then .pureSpecifier else .initializer

/-- [class.mem.general]/1 note: if the member declaration acquires a function
type through template instantiation the program is ill-formed: a pure
specifier cannot appear on a declarator that was not of function type when
parsed. -/
def instantiationAcquiresFunctionType (parsedAs : EqZeroMeaning) (instantiatedType : CppType) : Conformance :=
  if parsedAs == .initializer && instantiatedType.isFunction then .illFormed else .wellFormed

private def fnType : CppType := .function (.mk {} (.fundamental .void)) [] false {} none false

/-- `T * p = 0;` where `T = void()`: the declarator has pointer type, so `= 0`
is a brace-or-equal-initializer. -/
example : interpretEqZero (.pointer (.mk {} fnType)) false = EqZeroMeaning.initializer := by decide
/-- `void f() override = 0;`: in the presence of a virt-specifier-seq, `= 0`
is a brace-or-equal-initializer, not a pure-specifier. -/
example : interpretEqZero fnType true = EqZeroMeaning.initializer := by decide
/-- `T f = 0;` without virt-specifier: a pure-specifier, as the declarator-id
has function type. -/
example : interpretEqZero fnType false = EqZeroMeaning.pureSpecifier := by decide
example : instantiationAcquiresFunctionType .initializer fnType = Conformance.illFormed := by decide

/-- [class.mem.general]/2: "The optional function-contract-specifier-seq in a
member-declarator shall be present only if the declarator declares a
function." -/
def contractSpecifierRule (d : MemberDeclarator) : Requirement :=
  ⟨!d.hasFunctionContracts || d.declarator.ty.isFunction, .illFormed⟩

/-- [class.mem.general]/12: "If a member-declaration matches the syntactic
requirements of friend-type-declaration, it is a friend-type-declaration." -/
def isFriendTypeDeclaration (d : MemberDeclaration) : Bool :=
  match d with
  | .friendType _ => true
  | _ => false

/-- [class.mem.general]/13: "In a member-declarator, an `=` immediately
following the declarator is interpreted as introducing a pure-specifier if
the declarator-id has function type, otherwise it is interpreted as
introducing a brace-or-equal-initializer." -/
def interpretEqAfterDeclarator (d : MemberDeclarator) : EqZeroMeaning :=
  if d.declarator.ty.isFunction then .pureSpecifier else .initializer

/-- [class.mem.general]/13 example: `using T = void(); T* p = 0;` and `virtual T f = 0;`. -/
private def ptrToFn : Declarator := { name := some "p", ty := .pointer (.mk {} fnType) }
private def fnDecl : Declarator := { name := some "f", ty := fnType }

example : interpretEqAfterDeclarator { declarator := ptrToFn, initializer := some "0" } = EqZeroMeaning.initializer := by
  decide
example : interpretEqAfterDeclarator { declarator := fnDecl, virtSpecifiers := [.override], pure := true }
    = EqZeroMeaning.pureSpecifier := by decide

/-! ## [class.mem.general]/3 – direct members -/

/-- Kinds of members ([class.mem.general]/3, /5). -/
inductive MemberKind where
  /-- A data member (non-function member). -/
  | dataMember
  /-- A member function. -/
  | memberFunction
  /-- A nested type (class, enumeration, typedef). -/
  | nestedType
  /-- An enumerator of an unscoped enumeration. -/
  | enumerator
  /-- A member template or a specialization thereof. -/
  | memberTemplate
  deriving DecidableEq, Repr, Inhabited

/-- A declared entity of a member-declaration. -/
structure Entity where
  /-- `none` for an unnamed bit-field. -/
  name : Option String
  kind : MemberKind
  /-- Declared `static`. -/
  isStatic : Bool := false
  /-- Declared `friend`. -/
  isFriend : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/4: a member-declaration does not itself declare new
members if it is a friend declaration, a deduction-guide, a template-declaration
whose declaration is one of these, a static_assert-declaration, a
consteval-block-declaration, a using-declaration or an empty-declaration. -/
def declaresNoMembers : MemberDeclaration → Bool
  | .friendType _ => true
  | .functionDefinition _ _ true => true
  | .deductionGuide => true
  | .staticAssert => true
  | .constevalBlock => true
  | .usingDeclaration _ => true
  | .emptyDeclaration => true
  | .template inner => declaresNoMembers inner
  | .explicitSpecialization inner => declaresNoMembers inner
  | _ => false

/-- Entities declared by one member-declarator. -/
def declaratorEntities (_attrs : List String) (specs : List DeclSpec) (d : MemberDeclarator) : List Entity :=
  let isStatic := specs.contains .static
  let isFriend := specs.contains .friend
  match d.declarator.name, d.bitFieldWidth with
  | none, some _ => [{ name := none, kind := .dataMember, isStatic := false }]
  | none, none => []
  | some n, _ =>
      if d.declarator.ty.isFunction then [{ name := some n, kind := .memberFunction, isStatic, isFriend }]
      else [{ name := some n, kind := .dataMember, isStatic, isFriend }]

/-- Entities declared by a member-declaration ([class.mem.general]/4). -/
def declaredEntities : MemberDeclaration → List Entity
  | .simple _ specs declarators =>
      match declarators with
      | none => []
      | some ds => ds.flatMap (declaratorEntities [] specs)
  | .functionDefinition _ declarator isFriend =>
      [{ name := declarator.name, kind := .memberFunction, isStatic := declarator.isStatic, isFriend }]
  | .friendType types => types.map fun t => { name := some t, kind := .nestedType, isFriend := true }
  | .template inner => (declaredEntities inner).map fun e => { e with kind := .memberTemplate }
  | .explicitSpecialization inner => declaredEntities inner
  | .aliasDeclaration n => [{ name := some n, kind := .nestedType }]
  | .fwdEnum n => [{ name := some n, kind := .nestedType }]
  | _ => []

/-- [class.mem.general]/4: "For any other member-declaration, each declared
entity that is not an unnamed bit-field is a member of the class, and each
such member-declaration shall either declare at least one member name of the
class or declare at least one unnamed bit-field." -/
def memberDeclarationRule (d : MemberDeclaration) : Requirement :=
  ⟨declaresNoMembers d ∨ (declaredEntities d).any (fun e => e.name.isSome || e.name.isNone), .illFormed⟩

/-- The members declared by a member-declaration: entities with a name. -/
def membersDeclaredBy (d : MemberDeclaration) : List Entity :=
  (declaredEntities d).filter (·.name.isSome)

/-- [class.mem.general]/3: the member-specification declares the full set of
members; a *direct member* of `X` is a member first declared within the
member-specification of `X` (including anonymous union members and direct
members thereof). -/
def directMembers (spec : ClassSpecifier) : List Entity :=
  (spec.members.flatMap membersDeclaredBy)

/-- [class.mem.general]/3: "no member can be added elsewhere": every member
of the class is among the direct members or is inherited. -/
def memberIsDirectOrInherited (spec : ClassSpecifier) (inherited : List Entity) (e : Entity) : Bool :=
  e ∈ directMembers spec || e ∈ inherited

/-- [class.mem.general]/4: a *user-declared* entity is a direct member or a
friend declared by a member-declaration. -/
def isUserDeclared (spec : ClassSpecifier) (e : Entity) : Bool :=
  e ∈ directMembers spec || (spec.members.flatMap declaredEntities).any (fun x => x == e && x.isFriend)

/-- [class.mem.general]/5: "A data member is either a non-function member
introduced by a member-declarator or an anonymous union member. A member
function is a member that is a function." -/
def isDataMember (e : Entity) : Bool := e.kind == .dataMember
def isMemberFunction (e : Entity) : Bool := e.kind == .memberFunction

/-- [class.mem.general]/5: nested types are classes and enumerations declared
in the class and arbitrary types declared by a typedef or alias-declaration. -/
def isNestedType (e : Entity) : Bool := e.kind == .nestedType

/-- [class.mem.general]/6: a data member or member function declared `static`
is a static member; any other is a non-static member. -/
def isStaticMember (e : Entity) : Bool := e.isStatic && (isDataMember e || isMemberFunction e)
def isNonStaticMember (e : Entity) : Bool := !e.isStatic && (isDataMember e || isMemberFunction e)

/-- [class.mem.general]/5 note: a specialization of a static data member
template is a static data member, of a member function template a member
function, of a member class template a nested class. -/
def specializationKind : MemberKind → MemberKind
  | .memberTemplate => .memberTemplate
  | k => k

/-! ## [class.mem.general]/7 – member subobjects and reference members -/

/-- [class.mem.general]/7: "Every object of class type has a unique member
subobject corresponding to each of its direct non-static data members." -/
def indexedMembers : Nat → List DataMember → List Subobject
  | _, [] => []
  | i, m :: ms => Subobject.member m i :: indexedMembers (i + 1) ms

/-- The member subobjects of an object of class type `X`, one per direct
non-static data member, in declaration order. -/
def memberSubobjects (X : ClassShape) : List Subobject := indexedMembers 0 X.members

/-- Index of a member subobject: its position among the members. -/
def Subobject.index : Subobject → Nat
  | .member _ i => i
  | .base _ i => i

/-- The member subobjects are indexed by their positions in the list. -/
theorem indexedMembers_indices (i : Nat) (l : List DataMember) :
    ((indexedMembers i l).map Subobject.index) = List.range' i l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons m ms ih => simp [indexedMembers, List.range'_succ, ih, Subobject.index]

/-- The member subobjects are indexed by the positions of the members. -/
theorem memberSubobjects_indices (X : ClassShape) :
    (memberSubobjects X).map Subobject.index = List.range X.members.length := by
  simpa [memberSubobjects, List.range_eq_range'] using indexedMembers_indices 0 X.members

/-- There are as many member subobjects as direct non-static data members. -/
theorem memberSubobjects_length (X : ClassShape) : (memberSubobjects X).length = X.members.length := by
  rw [← List.length_map Subobject.index, memberSubobjects_indices]
  simp

/-- Replaces a reference member `T&` by a pointer member `T*` ([class.mem.general]/7). -/
def deReference (m : DataMember) : DataMember :=
  match m.ty with
  | .reference _ => { m with ty := .scalar (.mk {} (.pointer (.mk {} (.fundamental .void)))) }
  | _ => m

theorem deReference_name (m : DataMember) : (deReference m).name = m.name := by
  unfold deReference; split <;> rfl

theorem deReference_not_reference (m : DataMember) : (deReference m).isReference = false := by
  unfold deReference; split <;> simp [DataMember.isReference]

/-- [class.mem.general]/7: for a class `C` with reference members, the
invented class `D` identical to `C` except that each non-static member of type
"reference to `T`" instead has type "pointer to `T`". -/
def inventedD (X : ClassShape) : ClassShape := { X with members := X.members.map deReference }

/-- `D` has the same members (by name), in the same order. -/
theorem inventedD_preserves_names (X : ClassShape) :
    (inventedD X).members.map (·.name) = X.members.map (·.name) := by
  simp [inventedD, List.map_map, deReference_name]

/-- `D` has no reference members. -/
theorem inventedD_no_references (X : ClassShape) : ((inventedD X).members.any (·.isReference)) = false := by
  show ((X.members.map deReference).any (·.isReference)) = false
  rw [List.any_map, List.any_eq_false]
  intro x _ h
  simp only [Function.comp_apply] at h
  rw [deReference_not_reference x] at h
  exact absurd h (by simp)

/-- [class.mem.general]/7: "Every member subobject of a complete object of
type `C` has the same size, alignment, and offset as that of the corresponding
subobject of a complete object of type `D`. The size and alignment of `C`
are the same as the size and alignment of `D`." -/
structure ClassLayout where
  size : Nat
  alignment : Nat
  /-- Offset of each non-static data member subobject, in declaration order. -/
  offsets : List Nat
  /-- Size of each non-static data member subobject. -/
  memberSizes : List Nat
  /-- Alignment of each non-static data member subobject. -/
  memberAlignments : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The layout constraint of [class.mem.general]/7 on an implementation's
layout function. -/
def referenceLayoutConstraint (layout : ClassShape → ClassLayout) : Prop :=
  ∀ X, (X.members.any (·.isReference)) = true →
    let LC := layout X
    let LD := layout (inventedD X)
    LC.size = LD.size ∧ LC.alignment = LD.alignment ∧ LC.offsets = LD.offsets ∧
      LC.memberSizes = LD.memberSizes ∧ LC.memberAlignments = LD.memberAlignments

/-! ## [class.mem.general]/8–9 – redeclaration -/

/-- [class.mem.general]/8: "A member shall not be declared twice in the
member-specification, except that a nested class or member class template
can be declared and then later defined, and an enumeration can be introduced
with an enum-declaration without an enumerator-list and later redeclared with an enum-specifier." -/
def redeclarationOK (previous : Entity) (previousIsDefinition : Bool) (next : MemberDeclaration) : Bool :=
  if !(previous.name.isSome) then true
  else
    match previous.kind, next with
    | .nestedType, .simple _ _ (some ds) =>
        !(ds.any (fun d => d.declarator.name == previous.name && d.declarator.ty.isClass)) ||
          !previousIsDefinition
    | .nestedType, .aliasDeclaration _ => false
    | .nestedType, .fwdEnum n => !(previous.name == some n) || !previousIsDefinition
    | _, _ => !(declaredEntities next).any (fun e => e.name == previous.name && e.kind == previous.kind)

/-- [class.mem.general]/8 note: a single name can denote several member
functions provided their types are sufficiently different. -/
def mayOverload (f g : Declarator) : Bool :=
  f.ty.isFunction && g.ty.isFunction && !(if f.ty = g.ty then true else false)

/-- [class.mem.general]/9: "A redeclaration of a class member outside its
class definition shall be a definition, an explicit specialization, or an
explicit instantiation. The member shall not be a non-static data member." -/
inductive OutsideRedeclaration where
  /-- Just a declaration ([dcl.dcl]). -/
  | declaration
  | definition
  | explicitSpecialization
  | explicitInstantiation
  deriving DecidableEq, Repr, Inhabited

def outsideRedeclarationRule (e : Entity) (kind : OutsideRedeclaration) : Requirement :=
  ⟨(kind ≠ .declaration) && !(isDataMember e && !e.isStatic), .illFormed⟩

/-! ## [class.mem.general]/10–11 – completeness -/

/-- [class.mem.general]/10: a *complete-class context* of a class (template). -/
inductive CompleteClassContext where
  /-- function body ([dcl.fct.def.general]) -/
  | functionBody
  /-- default argument ([dcl.fct.default]) -/
  | defaultArgument
  /-- default template argument ([temp.param]) -/
  | defaultTemplateArgument
  /-- noexcept-specifier ([except.spec]) -/
  | noexceptSpecifier
  /-- function-contract-specifier ([dcl.contract.func]) -/
  | functionContractSpecifier
  /-- default member initializer -/
  | defaultMemberInitializer
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/10 note: a complete-class context of a nested class
is also a complete-class context of any enclosing class in which it is
defined. -/
def enclosingAlsoComplete (nested : Option EntityId) (enclosing : EntityId) (c : CompleteClassContext) :
    List (EntityId × CompleteClassContext) :=
  match nested with
  | some n => [(n, c), (enclosing, c)]
  | none => [(enclosing, c)]

/-- A program point: whether the definition of the class is reachable from
it and whether it lies in a complete-class context of the class. -/
structure ProgramPoint where
  /-- [module.reach]: the definition is reachable from this point. -/
  definitionReachable : Bool
  /-- The point is inside one of the complete-class contexts of the class. -/
  inCompleteClassContext : Bool
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/11: "A class `C` is complete at a program point `P`
if the definition of `C` is reachable from `P` or if `P` is in a
complete-class context of `C`. Otherwise, `C` is incomplete at `P`." -/
def isCompleteAt (P : ProgramPoint) : Bool := P.definitionReachable || P.inCompleteClassContext

/-- [class.mem.general]/11: incomplete means not complete. -/
def isIncompleteAt (P : ProgramPoint) : Bool := !isCompleteAt P

theorem complete_or_incomplete (P : ProgramPoint) : isCompleteAt P || isIncompleteAt P := by
  simp [isCompleteAt, isIncompleteAt]
  cases P.definitionReachable <;> cases P.inCompleteClassContext <;> simp

example : isCompleteAt { definitionReachable := false, inCompleteClassContext := true } = true := by decide
example : isCompleteAt { definitionReachable := true, inCompleteClassContext := false } = true := by decide
example : isIncompleteAt { definitionReachable := false, inCompleteClassContext := false } = true := by decide

end CppStd.Classes.Part01
