import CppStd.Templates.Part04.Basic

/-!
# [temp.spec.general] Template instantiation and specialization — General
-/

namespace CppStd.Templates.Part04

/-! ## /1, /2: template instantiation and the names of its results -/

/-- [temp.spec.general]/1: *template instantiation* is the act of
instantiating a function, a variable, a class, a member of a class template,
or a member template: it takes a templated entity and template arguments to
the identity of the instantiated entity. The definition is total on the kinds
of `Templated`, which are exactly the five alternatives of the paragraph. -/
structure TemplateInstantiation where
  /-- What is instantiated. -/
  source : Templated
  /-- The template (or the class template owning the member). -/
  template : EntityId
  /-- The template arguments substituted. -/
  args : List TArg
  deriving Repr, DecidableEq

/-- The specialization produced by an instantiation. -/
def TemplateInstantiation.result (i : TemplateInstantiation) : SpecId :=
  ⟨i.template, i.args⟩

/-- [temp.spec.general]/2: the names the draft gives to instantiated
entities. -/
inductive InstantiatedEntity where
  | instantiatedFunction
  | instantiatedClass
  | instantiatedMemberFunction
  | instantiatedMemberClass
  | instantiatedMemberEnumeration
  | instantiatedStaticDataMember
  | instantiatedVariable
  deriving Repr, DecidableEq, Inhabited

/-- [temp.spec.general]/2: what the result of instantiating each kind of
templated entity is called. -/
def instantiatedEntity : Templated → InstantiatedEntity
  | .template .function => .instantiatedFunction
  | .template .class_ => .instantiatedClass
  | .template .variable => .instantiatedVariable
  | .memberOfClassTemplate .function => .instantiatedMemberFunction
  | .memberOfClassTemplate .class_ => .instantiatedMemberClass
  | .memberOfClassTemplate .enumeration => .instantiatedMemberEnumeration
  | .memberOfClassTemplate .staticDataMember => .instantiatedStaticDataMember
  | .memberTemplate .function => .instantiatedMemberFunction
  | .memberTemplate .class_ => .instantiatedMemberClass
  | .memberTemplate .staticDataMember => .instantiatedStaticDataMember

/-- [temp.spec.general]/2: every name of the paragraph is the name of the
result of instantiating some kind of templated entity. -/
theorem instantiatedEntity_surjective (e : InstantiatedEntity) :
    ∃ t, instantiatedEntity t = e := by
  cases e
  · exact ⟨.template .function, rfl⟩
  · exact ⟨.template .class_, rfl⟩
  · exact ⟨.memberOfClassTemplate .function, rfl⟩
  · exact ⟨.memberOfClassTemplate .class_, rfl⟩
  · exact ⟨.memberOfClassTemplate .enumeration, rfl⟩
  · exact ⟨.memberOfClassTemplate .staticDataMember, rfl⟩
  · exact ⟨.template .variable, rfl⟩

/-- The member of a class template that corresponds to a kind of member
template. -/
def MemberTemplateKind.toMemberKind : MemberTemplateKind → MemberKind
  | .function => .function
  | .class_ => .class_
  | .staticDataMember => .staticDataMember

/-- [temp.spec.general]/2: an entity instantiated from a member template has
the same name as the one instantiated from the member definition of a class
template (e.g. both are "instantiated member functions"). -/
theorem instantiatedEntity_memberTemplate (k : MemberTemplateKind) :
    instantiatedEntity (.memberTemplate k) =
      instantiatedEntity (.memberOfClassTemplate k.toMemberKind) := by
  cases k <;> rfl

/-- [temp.spec.general]/2: a member enumeration can only be instantiated
from the member definition of a class template (there are no enumeration
templates). -/
theorem instantiatedMemberEnumeration_source (t : Templated) :
    instantiatedEntity t = .instantiatedMemberEnumeration ↔
      t = .memberOfClassTemplate .enumeration := by
  rcases t with (k | k | k) <;> cases k <;> simp [instantiatedEntity]

/-! ## /3: explicit specialization declarations -/

/-- [temp.spec.general]/3: an explicit specialization may be declared for a
function template, a variable template, a class template, a member of a class
template, or a member template — that is, for every kind of templated
entity. -/
def mayBeExplicitlySpecialized : Templated → Bool
  | .template _ => true
  | .memberOfClassTemplate _ => true
  | .memberTemplate _ => true

/-- [temp.spec.general]/3: every kind of templated entity admits explicit
specialization. -/
theorem mayBeExplicitlySpecialized_all (t : Templated) : mayBeExplicitlySpecialized t = true := by
  cases t <;> rfl

/-- How a declaration names a template or specialization ([temp.names]). -/
inductive NameForm where
  /-- A plain *identifier* (or other *unqualified-id* without template
  arguments). -/
  | identifier
  /-- *simple-template-id*: *template-name* `<` arguments `>`, with the
  number of arguments written. -/
  | simpleTemplateId (nargs : Nat)
  /-- A *template-id* that is not a *simple-template-id*:
  *operator-function-id* or *literal-operator-id* followed by `<` arguments
  `>`. -/
  | operatorTemplateId (nargs : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Whether the form is a *template-id* ([temp.names]). -/
def NameForm.isTemplateId : NameForm → Bool
  | .identifier => false
  | _ => true

/-- Whether the form is a *simple-template-id*. -/
def NameForm.isSimpleTemplateId : NameForm → Bool
  | .simpleTemplateId _ => true
  | _ => false

/-- [temp.spec.general]/3: the parts of an explicit specialization
declaration that the paragraph constrains: the number of `template<>`
introducers, what is specialized, how the enclosing class template
specialization (for a member) is named, and how the entity itself is
named. -/
structure ExplicitSpecHead where
  /-- Number of `template<>` introducers. -/
  introducers : Nat
  target : Templated
  /-- For a member of a class template: how the class is specified. -/
  classForm : Option NameForm
  /-- How the specialized entity is specified. -/
  nameForm : NameForm
  deriving Repr, DecidableEq

/-- [temp.spec.general]/3: the variable or class that is explicitly
specialized shall be specified with a *simple-template-id*; a function may be
specified with a *template-id* or left to deduction. -/
def ExplicitSpecHead.nameOK (h : ExplicitSpecHead) : Bool :=
  match h.target with
  | .template .variable | .template .class_
  | .memberTemplate .class_ | .memberTemplate .staticDataMember =>
    h.nameForm.isSimpleTemplateId
  | .memberOfClassTemplate _ =>
    match h.classForm with
    | some f => f.isSimpleTemplateId
    | none => false
  | .template .function | .memberTemplate .function => true

/-- [temp.spec.general]/3: an explicit specialization declaration is
introduced by `template<>` and names its subject as required. -/
def ExplicitSpecHead.conformance (h : ExplicitSpecHead) : Conformance :=
  diagnosable (decide (0 < h.introducers) && h.nameOK)

/-- [temp.spec.general]/3 example: `template<> struct A<double> { };` and
`template<> struct A<> { };`. -/
example : (ExplicitSpecHead.mk 1 (.template .class_) none (.simpleTemplateId 1)).conformance
    = .wellFormed ∧
    (ExplicitSpecHead.mk 1 (.template .class_) none (.simpleTemplateId 0)).conformance
    = .wellFormed := by decide
/-- [temp.spec.general]/3 example: `template<> void g(char) { }` (argument
deduced) and `template<> void g<int>(int) { }`. -/
example : (ExplicitSpecHead.mk 1 (.template .function) none .identifier).conformance
    = .wellFormed ∧
    (ExplicitSpecHead.mk 1 (.template .function) none (.simpleTemplateId 1)).conformance
    = .wellFormed := by decide
/-- [temp.spec.general]/3 example: `template<> int A<char>::x = 0;` and
`template<> int B<>::x = 1;`. -/
example : (ExplicitSpecHead.mk 1 (.memberOfClassTemplate .staticDataMember)
      (some (.simpleTemplateId 1)) .identifier).conformance = .wellFormed ∧
    (ExplicitSpecHead.mk 1 (.memberOfClassTemplate .staticDataMember)
      (some (.simpleTemplateId 0)) .identifier).conformance = .wellFormed := by decide
/-- [temp.spec.general]/3: a class template cannot be explicitly specialized
by naming it with a bare identifier, nor without `template<>`. -/
example : (ExplicitSpecHead.mk 1 (.template .class_) none .identifier).conformance
    = .illFormed ∧
    (ExplicitSpecHead.mk 0 (.template .class_) none (.simpleTemplateId 1)).conformance
    = .illFormed := by decide

/-- [temp.spec.general]/3: a function template may always be named by a
*template-id* in its explicit specialization. -/
theorem function_nameOK (n : Nat) (c : Option NameForm) (f : NameForm) :
    (ExplicitSpecHead.mk n (.template .function) c f).nameOK = true := rfl

/-! ## /4: specializations -/

/-- [temp.spec.general]/4: how a specialization comes to exist. -/
inductive Origin where
  /-- Implicitly instantiated for a given argument list ([temp.inst]). -/
  | implicitInstantiation
  /-- Explicitly instantiated ([temp.explicit]). -/
  | explicitInstantiation
  /-- An explicit specialization ([temp.expl.spec]). -/
  | explicitSpecialization
  deriving Repr, DecidableEq, Inhabited

/-- [temp.spec.general]/4: an *instantiated* template specialization is
either implicitly or explicitly instantiated. -/
def Origin.isInstantiated : Origin → Bool
  | .implicitInstantiation | .explicitInstantiation => true
  | .explicitSpecialization => false

/-- [temp.spec.general]/4: the kinds of entity a specialization can be. -/
inductive SpecializationEntity where
  | class_ | variable | function | classMember
  deriving Repr, DecidableEq, Inhabited

/-- [temp.spec.general]/4: the kind of entity obtained from each kind of
templated entity. -/
def specializationEntity : Templated → SpecializationEntity
  | .template .class_ => .class_
  | .template .variable => .variable
  | .template .function => .function
  | .memberOfClassTemplate _ => .classMember
  | .memberTemplate _ => .classMember

/-- [temp.spec.general]/4: a *specialization* is a class, variable, function
or class member that is either instantiated from a templated entity or is an
explicit specialization of a templated entity. -/
structure Specialization where
  /-- The templated entity it specializes. -/
  source : Templated
  id : SpecId
  origin : Origin
  /-- The kind of entity it is. -/
  entity : SpecializationEntity
  /-- The entity kind is the one determined by the templated entity. -/
  entity_eq : entity = specializationEntity source

/-- [temp.spec.general]/4: every specialization is instantiated or is an
explicit specialization, and never both. -/
theorem Specialization.instantiated_xor_explicit (s : Specialization) :
    (s.origin.isInstantiated = true ∧ s.origin ≠ .explicitSpecialization) ∨
    (s.origin.isInstantiated = false ∧ s.origin = .explicitSpecialization) := by
  cases h : s.origin <;> simp [Origin.isInstantiated]

/-- [temp.spec.general]/4: the specializations of member templates and of
members of class templates are class members. -/
theorem specializationEntity_member (t : Templated) :
    specializationEntity t = .classMember ↔ ∀ k, t ≠ .template k := by
  rcases t with (k | k | k) <;> cases k <;> simp [specializationEntity]

/-! ## /5: uniqueness of explicit instantiations and specializations -/

/-- The occurrences of a program that concern the specialization `s` and
satisfy `p`. -/
def occsOf (occs : Occurrences) (s : SpecId) (p : OccKind → Bool) : List Occurrence :=
  occs.filter fun o => o.spec == s && p o.kind

/-- [temp.spec.general]/5, first bullet: an explicit instantiation definition
shall appear at most once in a program. -/
def instDefAtMostOnce (occs : Occurrences) (s : SpecId) : Bool :=
  (occsOf occs s (· == .explicitInst .definition)).length ≤ 1

/-- [temp.spec.general]/5, second bullet: an explicit specialization shall be
defined at most once in a program ([basic.def.odr]). -/
def specDefAtMostOnce (occs : Occurrences) (s : SpecId) : Bool :=
  (occsOf occs s (· == .explicitSpec true)).length ≤ 1

/-- [temp.spec.general]/5, third bullet: the pairs (explicit instantiation,
declaration of an explicit specialization) of `s` for which the explicit
specialization is not reachable from the explicit instantiation. -/
def unreachableSpecPairs (R : Reachability) (occs : Occurrences) (s : SpecId) :
    List (Occurrence × Occurrence) :=
  ((occsOf occs s OccKind.isExplicitInst).flatMap fun i =>
    (occsOf occs s OccKind.isExplicitSpec).map fun d => (i, d)).filter
    fun (i, d) => !R.reach d.loc i.loc

/-- [temp.spec.general]/5, third bullet: both an explicit instantiation and a
declaration of an explicit specialization shall not appear in a program
unless the explicit specialization is reachable from the explicit
instantiation. -/
def specReachableFromInst (R : Reachability) (occs : Occurrences) (s : SpecId) : Bool :=
  (unreachableSpecPairs R occs s).isEmpty

/-- All pairs of distinct positions of a list. -/
def distinctPairs {α} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (fun b => (a, b)) ++ distinctPairs as

/-- [temp.spec.general]/5: the pairs of declarations that together violate
the rule: two explicit instantiation definitions, two definitions of the
explicit specialization, or an explicit instantiation from which a declared
explicit specialization is not reachable. -/
def violatingPairs (R : Reachability) (occs : Occurrences) (s : SpecId) :
    List (Occurrence × Occurrence) :=
  distinctPairs (occsOf occs s (· == .explicitInst .definition)) ++
  distinctPairs (occsOf occs s (· == .explicitSpec true)) ++
  unreachableSpecPairs R occs s

/-- [temp.spec.general]/5: the status of a program with respect to one
specialization. A violation makes the program ill-formed; "an implementation
is not required to diagnose a violation of this rule if neither declaration
is reachable from the other". -/
def uniquenessConformance (R : Reachability) (occs : Occurrences) (s : SpecId) : Conformance :=
  match violatingPairs R occs s with
  | [] => .wellFormed
  | ps =>
    if ps.any fun (a, b) => R.reach a.loc b.loc || R.reach b.loc a.loc then .illFormed
    else .illFormedNDR

/-- `distinctPairs` is empty exactly for lists of length at most one. -/
theorem distinctPairs_eq_nil {α} (l : List α) : distinctPairs l = [] ↔ l.length ≤ 1 := by
  match l with
  | [] => simp [distinctPairs]
  | [a] => simp [distinctPairs]
  | a :: b :: r => simp [distinctPairs]

/-- [temp.spec.general]/5: a program satisfies the rule exactly when each of
its three bullets holds. -/
theorem uniquenessConformance_wellFormed (R : Reachability) (occs : Occurrences) (s : SpecId) :
    uniquenessConformance R occs s = .wellFormed ↔
      instDefAtMostOnce occs s = true ∧ specDefAtMostOnce occs s = true ∧
      specReachableFromInst R occs s = true := by
  unfold uniquenessConformance
  have key : violatingPairs R occs s = [] ↔
      instDefAtMostOnce occs s = true ∧ specDefAtMostOnce occs s = true ∧
      specReachableFromInst R occs s = true := by
    simp [violatingPairs, distinctPairs_eq_nil, instDefAtMostOnce, specDefAtMostOnce,
      specReachableFromInst]
  split
  · rename_i h; simpa [h] using key
  · rename_i h
    have : ¬ violatingPairs R occs s = [] := by simpa using h
    constructor
    · intro h'; split at h' <;> cases h'
    · intro h'; exact absurd (key.mpr h') this

section Examples5
/-- A specialization `X<int>` for the examples. -/
private def xInt : SpecId := ⟨⟨0⟩, [.type .int]⟩

/-- [temp.spec.general]/5: a single explicit instantiation definition is
fine; two in different translation units violate the rule, with no
diagnostic required since neither is reachable from the other. -/
example : uniquenessConformance .textual
    [⟨xInt, .explicitInst .definition, ⟨0, 1⟩⟩] xInt = .wellFormed := by decide
example : uniquenessConformance .textual
    [⟨xInt, .explicitInst .definition, ⟨0, 1⟩⟩,
     ⟨xInt, .explicitInst .definition, ⟨1, 1⟩⟩] xInt = .illFormedNDR := by decide
/-- [temp.spec.general]/5: two explicit instantiation definitions in one
translation unit are diagnosed. -/
example : uniquenessConformance .textual
    [⟨xInt, .explicitInst .definition, ⟨0, 1⟩⟩,
     ⟨xInt, .explicitInst .definition, ⟨0, 2⟩⟩] xInt = .illFormed := by decide
/-- [temp.spec.general]/5: an explicit specialization declared before the
explicit instantiation is reachable from it (well-formed); declared after it,
the violation is diagnosed; in another translation unit, no diagnostic is
required. -/
example : uniquenessConformance .textual
    [⟨xInt, .explicitSpec false, ⟨0, 1⟩⟩,
     ⟨xInt, .explicitInst .definition, ⟨0, 2⟩⟩] xInt = .wellFormed := by decide
example : uniquenessConformance .textual
    [⟨xInt, .explicitInst .declaration, ⟨0, 1⟩⟩,
     ⟨xInt, .explicitSpec true, ⟨0, 2⟩⟩] xInt = .illFormed := by decide
example : uniquenessConformance .textual
    [⟨xInt, .explicitInst .definition, ⟨0, 1⟩⟩,
     ⟨xInt, .explicitSpec true, ⟨1, 1⟩⟩] xInt = .illFormedNDR := by decide
end Examples5

/-! ## /6: access checking -/

/-- [temp.spec.general]/6: where a name can appear in a declaration of an
explicit instantiation or explicit specialization. -/
inductive NamePosition where
  /-- In a template argument of the declared name. -/
  | templateArgument
  /-- In the function declarator: parameter types, return type, exception
  specification. -/
  | functionDeclarator
  /-- Elsewhere in the *decl-specifier-seq* or *declarator*. -/
  | otherDeclarator
  | functionBody
  | defaultArgument
  | baseClause
  | memberSpecification
  | enumeratorList
  /-- Initializer of a static data member or variable template. -/
  | initializer
  deriving Repr, DecidableEq, Inhabited

/-- [temp.spec.general]/6: the positions excepted from the suspension of
access checking. -/
def NamePosition.isExcepted : NamePosition → Bool
  | .functionBody | .defaultArgument | .baseClause | .memberSpecification
  | .enumeratorList | .initializer => true
  | _ => false

/-- [temp.spec.general]/6: whether the usual access checking rules
([class.access]) apply to a name at the given position of a declaration;
`explicitInstOrSpec` tells whether the declaration is an explicit
instantiation or explicit specialization. -/
def accessCheckingApplies (explicitInstOrSpec : Bool) (p : NamePosition) : Bool :=
  !explicitInstOrSpec || p.isExcepted

/-- [temp.spec.general]/6: whether the use of a name is permitted, given
whether it is accessible there under [class.access]. -/
def nameUsePermitted (explicitInstOrSpec : Bool) (p : NamePosition) (accessible : Bool) : Bool :=
  !accessCheckingApplies explicitInstOrSpec p || accessible

/-- [temp.spec.general]/6 note: template arguments and names used in the
function declarator of an explicit instantiation or specialization can be
private types or objects that would normally not be accessible. -/
example : nameUsePermitted true .templateArgument false = true ∧
    nameUsePermitted true .functionDeclarator false = true ∧
    nameUsePermitted true .functionBody false = false ∧
    nameUsePermitted false .templateArgument false = false := by decide

/-- [temp.spec.general]/6: in ordinary declarations access checking always
applies; in explicit instantiations and specializations it applies exactly in
the excepted positions. -/
theorem accessCheckingApplies_iff (e : Bool) (p : NamePosition) :
    accessCheckingApplies e p = true ↔ e = false ∨ p.isExcepted = true := by
  cases e <;> simp [accessCheckingApplies]

/-! ## /7: static members of class template specializations -/

/-- A static data member declared in a class template, with its declared
(possibly dependent) type. -/
structure StaticMemberDecl where
  name : String
  type : Ty
  deriving Repr, DecidableEq

/-- [temp.spec.general]/7: a static member of a class template
specialization. Its identity includes the specialization, so each
specialization has its own copy. -/
structure StaticMember where
  owner : SpecId
  name : String
  /-- The type after substitution of the specialization's arguments. -/
  type : Ty
  deriving Repr, DecidableEq

/-- [temp.spec.general]/7: the static members of the specialization `s` of a
class template whose definition declares `members`. -/
def staticMembersOf (members : List StaticMemberDecl) (s : SpecId) : List StaticMember :=
  members.map fun m => ⟨s, m.name, m.type.subst s.args⟩

/-- [temp.spec.general]/7: each specialization has its own copy of every
static member of the template. -/
theorem staticMembersOf_length (members : List StaticMemberDecl) (s : SpecId) :
    (staticMembersOf members s).length = members.length := by
  simp [staticMembersOf]

/-- [temp.spec.general]/7: static members of different specializations are
different entities; no static member is shared. -/
theorem staticMembers_disjoint (members : List StaticMemberDecl) (s₁ s₂ : SpecId)
    (h : s₁ ≠ s₂) (m : StaticMember) :
    m ∈ staticMembersOf members s₁ → m ∉ staticMembersOf members s₂ := by
  simp only [staticMembersOf, List.mem_map, not_exists, not_and]
  rintro ⟨d, _, rfl⟩ d' _ h'
  exact h (congrArg StaticMember.owner h').symm

/-- [temp.spec.general]/7 example: `template<class T> class X { static T s; };`
— `X<int>` has a static member `s` of type `int` and `X<char*>` has a static
member `s` of type `char*`. -/
example :
    staticMembersOf [⟨"s", .param 0⟩] ⟨⟨0⟩, [.type .int]⟩ =
      [⟨⟨⟨0⟩, [.type .int]⟩, "s", .int⟩] ∧
    staticMembersOf [⟨"s", .param 0⟩] ⟨⟨0⟩, [.type (.pointer .char)]⟩ =
      [⟨⟨⟨0⟩, [.type (.pointer .char)]⟩, "s", .pointer .char⟩] := by decide

/-! ## /8: function type acquired through a dependent type -/

/-- A declaration in a template, as far as [temp.spec.general]/8 is
concerned: its declared type and whether it uses the syntactic form of a
function declarator ([dcl.fct]). -/
structure TemplatedDecl where
  type : Ty
  functionDeclarator : Bool
  deriving Repr, DecidableEq

/-- [temp.spec.general]/8: the instantiated declaration acquired its function
type through a dependent type without using the syntactic form of a function
declarator. -/
def acquiresFunctionTypeThroughDependentType (d : TemplatedDecl) (args : List TArg) : Bool :=
  (d.type.subst args).isFunction && d.type.isDependent && !d.functionDeclarator

/-- [temp.spec.general]/8: such a program is ill-formed. -/
def functionTypeConformance (d : TemplatedDecl) (args : List TArg) : Conformance :=
  diagnosable (!acquiresFunctionTypeThroughDependentType d args)

/-- [temp.spec.general]/8 example: with `typedef int function();`,
`A<function> a;` would declare `A<function>::t` (declared `static T t;`) as a
static member function: ill-formed. `A<int>` is fine. -/
example : functionTypeConformance ⟨.param 0, false⟩ [.type (.function .int .void)]
    = .illFormed ∧
    functionTypeConformance ⟨.param 0, false⟩ [.type .int] = .wellFormed := by decide

/-- [temp.spec.general]/8: a declaration that uses the syntactic form of a
function declarator, or whose type is not dependent, never violates the
rule. -/
theorem functionTypeConformance_wellFormed (d : TemplatedDecl) (args : List TArg)
    (h : d.functionDeclarator = true ∨ d.type.isDependent = false) :
    functionTypeConformance d args = .wellFormed := by
  rcases h with h | h <;>
    simp [functionTypeConformance, acquiresFunctionTypeThroughDependentType, diagnosable, h]

/-- [temp.spec.general]/8: a declaration whose template type is itself
written as a function type keeps a function type; the rule concerns only
function types that appear by substitution. -/
theorem subst_function (σ : List TArg) (r p : Ty) :
    ((Ty.function r p).subst σ).isFunction = true := rfl

end CppStd.Templates.Part04
