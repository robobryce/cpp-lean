import CppStd.Classes.Part01.Model

/-!
# [class.pre] Preamble
-/

namespace CppStd.Classes.Part01

/-! ## [class.pre]/1 – grammar and basic notions -/

/-- [class.pre]/1: "A class is a type." The type named by a class with
identity `id` is `CppType.class_ id`. -/
def classType (id : EntityId) : CppType := .class_ id

/-- [class.pre]/1: a subobject of an object of class type. -/
inductive Subobject where
  /-- A member subobject. -/
  | member (m : DataMember) (index : Nat)
  /-- A base class subobject. -/
  | base (b : BaseClass) (index : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- [class.pre]/1: "An object of a class consists of a (possibly empty)
sequence of members and base class objects." -/
structure ClassObject where
  members : List Subobject
  bases : List Subobject
  deriving DecidableEq, Repr, Inhabited

/-- [class.pre]/1: the object of class `X` has one member subobject per
non-static data member and one base subobject per direct base. -/
def objectOf (X : ClassShape) : ClassObject where
  members := X.members.zipIdx.map fun (m, i) => .member m i
  bases := X.bases.zipIdx.map fun (b, i) => .base b i

/-- [class.pre]/1: "A class-specifier or an elaborated-type-specifier is
used to make a class-name": the name introduced by a class-specifier. -/
def ClassHead.introduces (h : ClassHead) : Option ClassName := h.name

/-- [class.pre]/1: whether the class-specifier defines an *unnamed class*
(class-head without class-head-name). -/
def ClassHead.isUnnamed (h : ClassHead) : Bool := h.name.isNone

/-- Kind of a declaration as far as [class.pre]/1 needs it. -/
inductive DeclarationKind where
  | ordinary | explicitSpecialization | narrowSpecialization
  deriving DecidableEq, Repr, Inhabited

/-- The requirement `p` with consequence "ill-formed". -/
def req (p : Prop) : Requirement := ⟨p, .illFormed⟩

/-- [class.pre]/1: "A class declaration where the class-name in the
class-head-name is a simple-template-id shall be an explicit specialization
or a narrowing specialization." -/
def ClassHead.templateIdHeadIsSpecialization (h : ClassHead) (kind : DeclarationKind) : Requirement :=
  req (!h.name.any (·.isTemplateId) ∨ kind = DeclarationKind.explicitSpecialization ∨
    kind = DeclarationKind.narrowSpecialization)

/-- [class.pre]/1: the grammar admits a `class-head` with a
`class-property-specifier-seq` only when a `class-head-name` is present
(`class-key attribute-specifier-seq_opt class-head-name class-property-specifier-seq_opt base-clause_opt`
or `class-key attribute-specifier-seq_opt base-clause_opt`). -/
def ClassHead.grammarAdmits (h : ClassHead) : Bool :=
  h.name.isSome || h.properties.isEmpty

/-- [class.pre]/1 note: "An unnamed class thus cannot be `final`." -/
theorem ClassHead.unnamed_not_final {h : ClassHead} (hunnamed : h.isUnnamed) (hadm : h.grammarAdmits) :
    h.properties.isEmpty := by
  cases h.name <;> simp_all [ClassHead.grammarAdmits, ClassHead.isUnnamed]

/-- [class.pre]/1: "Otherwise, the class-name is an identifier; it is not
looked up, and the class-specifier introduces it": a named class-head whose
name is an identifier declares a fresh name, one that must not already be
declared in the scope. -/
def ClassHead.introducesFreshName (h : ClassHead) (declared : List ClassName) : Requirement :=
  req (h.name.all fun n => !n.isTemplateId && !(n ∈ declared))

/-! ## [class.pre]/2 – injected-class-name and point of definition -/

/-- [class.pre]/2: the *injected-class-name*: the component name of the
class-name, bound in the scope of the class itself. -/
def injectedClassName (h : ClassHead) : Option ClassName := h.name

/-- [class.pre]/2: "For purposes of access checking, the injected-class-name
is treated as if it were a public member name." -/
def injectedClassNameAccess : Access := .publicAccess

/-- [class.pre]/2: whether a lookup of `n` in class `h` finds the injected
class name (a public member name). -/
def findsInjectedClassName (h : ClassHead) (n : String) : Bool :=
  h.name.any (fun c => c.component == n)

/-- [class.pre]/2: "A class is considered defined after the closing brace of
its class-specifier has been seen even though its member functions are in
general not yet defined." -/
def phaseAfter (seenClosingBrace : Bool) : ClassPhase := if seenClosingBrace then .defined else .declared

/-- [class.pre]/2: "A class-specifier is commonly referred to as a class
definition." -/
def isClassDefinition (spec : ClassSpecifier) : Bool := spec.head.name.isSome

/-- [class.pre]/2: the optional attribute-specifier-seq of the class-head
appertains to the class; these are the attributes of the class whenever it
is named. -/
def attributesOfClass (specs : List ClassSpecifier) (n : ClassName) : List String :=
  match specs.find? (fun s => s.head.name == some n) with
  | some s => s.head.attrs
  | none => []

/-! ## [class.pre]/3 – class-head-name with nested-name-specifier -/

/-- Kind of the scope inhabited by a class-specifier ([basic.scope]). -/
inductive ScopeKind where
  | classScope | namespaceScope | otherScope
  deriving DecidableEq, Repr, Inhabited

/-- A declaration nominable in a scope: a name and its target scope. -/
structure NominableDeclaration where
  name : ClassName
  /-- Target scope, identified by a label. -/
  targetScope : String
  deriving DecidableEq, Repr, Inhabited

/-- [class.pre]/3: "If a class-head-name contains a nested-name-specifier,
the class-specifier shall not inhabit a class scope." -/
def ClassHead.nestedNameNotInClassScope (h : ClassHead) (inhabited : ScopeKind) : Requirement :=
  req (h.nestedNameSpecifier.isNone ∨ inhabited ≠ ScopeKind.classScope)

/-- [class.pre]/3: "If its class-name is an identifier, the class-specifier
shall correspond to one or more declarations nominable in the class, class
template, or namespace to which the nested-name-specifier refers; they shall
all have the same target scope, and the target scope of the class-specifier
is that scope." Returns the target scope when the rule is satisfied. -/
def ClassHead.targetScope (h : ClassHead) (declarations : List NominableDeclaration) : Option String :=
  if h.name.any (·.isTemplateId) then none
  else
    let matching := declarations.filter (fun d => h.name == some d.name)
    match matching with
    | [] => none
    | d :: rest => if rest.all (·.targetScope == d.targetScope) then some d.targetScope else none

/-- [class.pre]/3: the requirement that there is such a scope. -/
def ClassHead.correspondsToDeclarations (h : ClassHead) (declarations : List NominableDeclaration) :
    Requirement :=
  req ((h.targetScope declarations).isSome)

/-- [class.pre]/3 example: `template<class T> struct A<T>::B {}` corresponds to the
declaration of `B` in `A`, whose target scope is `A`. -/
private def headB (ns : String) : ClassHead :=
  { key := ClassKey.struct, nestedNameSpecifier := some ns, name := some (ClassName.identifier "B") }

example : ClassHead.targetScope (headB "A<T>")
    [{ name := ClassName.identifier "B", targetScope := "N::A" }] = some "N::A" := by
  decide
/-- The declarations must agree on the target scope. -/
example : ClassHead.targetScope (headB "N")
    [{ name := ClassName.identifier "B", targetScope := "N" }, { name := ClassName.identifier "B", targetScope := "M" }] = none := by
  decide

/-! ## [class.pre]/4 – class-key -/

/-- [class.pre]/4 note: the class-key determines whether the class is a
union and whether access is public or private by default. -/
theorem ClassKey.union_iff_key {k : ClassKey} : k.isUnion = true ↔ k = .union := by
  cases k <;> simp [ClassKey.isUnion]

/-- [class.pre]/4, [class.union]: a union holds the value of at most one
data member at a time; modelled as a single active member. -/
structure UnionValue where
  active : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- [class.pre]/4: the access of a member declared without an
access-specifier is the default access of the class-key. -/
def defaultMemberAccess (k : ClassKey) : Access := k.defaultAccess

/-! ## [class.pre]/5 – class-property-specifier-seq -/

/-- [class.pre]/5: "Each class-property-specifier shall appear at most once
within a single class-property-specifier-seq." -/
def propertiesDistinct (props : List ClassProperty) : Bool :=
  props.length == props.eraseDups.length

/-- The same as a requirement. -/
def propertiesDistinctRequirement (props : List ClassProperty) : Requirement := req (propertiesDistinct props)

/-- The token following `final` in the disambiguation rule. -/
inductive FollowingToken where
  /-- `:` -/
  | colon
  /-- `{` -/
  | brace
  /-- anything else -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- [class.pre]/5: "Whenever a class-key is followed by a class-head-name,
the identifier `final`, and a colon or left brace, the identifier is
interpreted as a class-property-specifier." -/
def finalIsPropertySpecifier (key : String) (headName : Option String) (ident : String)
    (next : FollowingToken) : Bool :=
  key ∈ ["class", "struct", "union"] && headName.isSome && ident == "final" &&
  (next == .colon || next == .brace)

/-- [class.pre]/5 example: in `struct A final {};` `final` is a
class-property-specifier, not a variable being value-initialized. -/
example : finalIsPropertySpecifier "struct" (some "A") "final" .brace = true := by decide
/-- In `struct final {};` `final` is the class-head-name (there is no
class-head-name before it). -/
example : finalIsPropertySpecifier "struct" none "final" .brace = false := by decide

/-! ## [class.pre]/6 – `final` classes as base classes -/

/-- [class.pre]/6: "If a class is marked with the class-property-specifier
`final` and that class appears as a class-or-decltype in a base-clause, the
program is ill-formed." -/
def derivesFromFinal (bases : List BaseSpecifier) (finalClasses : List ClassName) : Conformance :=
  if bases.any (fun b => b.name ∈ finalClasses) then .illFormed else .wellFormed

/-- [class.pre]/6: the rule as a requirement on a class-specifier. -/
def ClassSpecifier.baseRule (spec : ClassSpecifier) (finalClasses : List ClassName) : Requirement :=
  req (!(spec.head.bases.any (fun b => b.name ∈ finalClasses)))

end CppStd.Classes.Part01

namespace CppStd.Classes.Part01

/-! ## [class.pre]/7–8 – notes on size and on class objects as values -/

/-- [class.pre]/7 note: complete objects of class type have nonzero size;
base class subobjects and members declared with `no_unique_address`
([dcl.attr.nouniqueaddr]) are not so constrained. -/
def objectSize (isCompleteObject : Bool) (naturalSize : Nat) : Nat :=
  if isCompleteObject then max 1 naturalSize else naturalSize

/-- Complete objects of class type have nonzero size. -/
theorem completeObject_nonzero (naturalSize : Nat) : objectSize true naturalSize ≥ 1 := by
  exact Nat.le_max_left 1 naturalSize

/-- A base class subobject or a `[[no_unique_address]]` member may have zero size. -/
example : objectSize false 0 = 0 := rfl

end CppStd.Classes.Part01
