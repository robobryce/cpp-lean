import CppStd.Core
import CppStd.Grammar

/-!
# [temp.spec] Template instantiation and specialization — shared vocabulary

Types, template arguments, specialization identities, program occurrences and
reachability used by the formalization of [temp.spec.general], [temp.inst],
[temp.explicit] and [temp.expl.spec].
-/

namespace CppStd.Templates.Part04

/-! ## Types written in templates -/

/-- [temp.spec.general]/7, /8: the types that the rules and examples of
[temp.spec] talk about, as written inside a template. `param i` is the `i`-th
template parameter of the enclosing templates (a dependent type,
[temp.dep.type]); the other constructors mirror `CppStd.CppType`
([basic.compound]). -/
inductive Ty where
  | param (i : Nat)
  | fund (f : Fundamental)
  /-- A class or enumeration type that is not dependent. -/
  | named (id : EntityId)
  | pointer (t : Ty)
  | lref (t : Ty)
  | array (t : Ty) (bound : Option Nat)
  /-- A function type with at most one parameter, which is all the examples
  of [temp.spec] need; the parameter `void` stands for the empty
  parameter-type-list ([dcl.fct]/4). -/
  | function (ret : Ty) (param : Ty)
  deriving Repr, DecidableEq, Inhabited

/-- [temp.arg]: a template argument is a type, a constant value, or a
template. Only the identity of arguments matters to [temp.spec]. -/
inductive TArg where
  | type (t : Ty)
  | value (v : Int)
  | template (t : EntityId)
  deriving Repr, DecidableEq, Inhabited

namespace Ty

/-- [temp.dep.type]: a type is dependent if it mentions a template
parameter. -/
def isDependent : Ty → Bool
  | param _ => true
  | fund _ => false
  | named _ => false
  | pointer t => t.isDependent
  | lref t => t.isDependent
  | array t _ => t.isDependent
  | function r p => r.isDependent || p.isDependent

/-- [temp.spec.general]/1, [temp.deduct.general]: substitution of template
arguments for template parameters. A parameter with no corresponding type
argument (for instance a parameter of an inner template that remains
unspecialized) is left in place. -/
def subst (σ : List TArg) : Ty → Ty
  | param i => match σ[i]? with
    | some (.type t) => t
    | _ => param i
  | fund f => fund f
  | named id => named id
  | pointer t => pointer (t.subst σ)
  | lref t => lref (t.subst σ)
  | array t b => array (t.subst σ) b
  | function r p => function (r.subst σ) (p.subst σ)

/-- Whether the type is a function type ([dcl.fct]). -/
def isFunction : Ty → Bool
  | function .. => true
  | _ => false

/-- The `CppStd.CppType` denoted by a type that mentions no template
parameter; `none` for a dependent type. -/
def toCppType : Ty → Option CppType
  | param _ => none
  | fund f => some (.fundamental f)
  | named id => some (.class_ id)
  | pointer t => t.toCppType.map fun c => .pointer (.unqual c)
  | lref t => t.toCppType.map fun c => .reference .lvalue (.unqual c)
  | array t b => t.toCppType.map fun c => .array (.unqual c) b
  | function r p =>
    match r.toCppType, p.toCppType with
    | some r', some (.fundamental .void) => some (.function (.unqual r') [] false {} none false)
    | some r', some p' => some (.function (.unqual r') [.unqual p'] false {} none false)
    | _, _ => none

/-- `int`. -/
abbrev int : Ty := fund .int
/-- `char`. -/
abbrev char : Ty := fund .char
/-- `void`. -/
abbrev void : Ty := fund .void
/-- `float`. -/
abbrev float : Ty := fund .float
/-- `double`. -/
abbrev double : Ty := fund .double

end Ty

/-- Substituting into a type that is not dependent changes nothing
([temp.dep.type]). -/
theorem Ty.subst_of_not_dependent (σ : List TArg) (t : Ty) :
    t.isDependent = false → t.subst σ = t := by
  induction t <;> simp_all [Ty.isDependent, Ty.subst]

/-! ## Kinds of templated entities -/

/-- The three kinds of template that are not members ([temp.pre]/1 as used
by [temp.spec.general]/1). -/
inductive TemplateKind where
  | function | variable | class_
  deriving Repr, DecidableEq, Inhabited

/-- [temp.spec.general]/2: the kinds of member of a class template that are
instantiated from the member definition of the class template. -/
inductive MemberKind where
  | function | class_ | enumeration | staticDataMember
  deriving Repr, DecidableEq, Inhabited

/-- [temp.spec.general]/2: the kinds of member template. -/
inductive MemberTemplateKind where
  | function | class_ | staticDataMember
  deriving Repr, DecidableEq, Inhabited

/-- [temp.spec.general]/1: what can be instantiated — "a function, a
variable, a class, a member of a class template, or a member template". -/
inductive Templated where
  | template (k : TemplateKind)
  | memberOfClassTemplate (k : MemberKind)
  | memberTemplate (k : MemberTemplateKind)
  deriving Repr, DecidableEq, Inhabited

/-- Every `Templated` kind, for exhaustive checks. -/
def Templated.all : List Templated :=
  [.template .function, .template .variable, .template .class_,
   .memberOfClassTemplate .function, .memberOfClassTemplate .class_,
   .memberOfClassTemplate .enumeration, .memberOfClassTemplate .staticDataMember,
   .memberTemplate .function, .memberTemplate .class_, .memberTemplate .staticDataMember]

/-- `Templated.all` lists every kind. -/
theorem Templated.mem_all (t : Templated) : t ∈ Templated.all := by
  rcases t with (k | k | k) <;> cases k <;> decide

/-! ## Specializations, occurrences and reachability -/

/-- [temp.spec.general]/5: "a given template and a given set of
template-arguments" — the identity of a specialization. -/
structure SpecId where
  template : EntityId
  args : List TArg
  deriving Repr, DecidableEq, Inhabited

/-- A point of a program: a translation unit and a position in it
([basic.pre], [lex.separate]). -/
structure Loc where
  tu : Nat
  pos : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [temp.explicit]/2: the two forms of explicit instantiation. -/
inductive ExplicitInstForm where
  /-- `template` *declaration* -/
  | definition
  /-- `extern template` *declaration* -/
  | declaration
  deriving Repr, DecidableEq, Inhabited

/-- The declarations and uses of one specialization that the rules of
[temp.spec.general]/5, [temp.inst]/1, [temp.explicit]/7, /12 and
[temp.expl.spec]/7 relate. -/
inductive OccKind where
  /-- An explicit instantiation ([temp.explicit]). -/
  | explicitInst (form : ExplicitInstForm)
  /-- A declaration of an explicit specialization ([temp.expl.spec]);
  `isDefinition` tells whether it is also a definition. -/
  | explicitSpec (isDefinition : Bool)
  /-- A use that would cause an implicit instantiation to take place
  ([temp.inst]). -/
  | implicitUse
  deriving Repr, DecidableEq, Inhabited

/-- An occurrence of a declaration or use of a specialization at a point of
the program. -/
structure Occurrence where
  spec : SpecId
  kind : OccKind
  loc : Loc
  deriving Repr, DecidableEq, Inhabited

/-- A program, for the purposes of [temp.spec]: its occurrences. -/
abbrev Occurrences := List Occurrence

/-- Whether the occurrence is an explicit instantiation of either form. -/
def OccKind.isExplicitInst : OccKind → Bool
  | .explicitInst _ => true
  | _ => false

/-- Whether the occurrence is a declaration of an explicit specialization. -/
def OccKind.isExplicitSpec : OccKind → Bool
  | .explicitSpec _ => true
  | _ => false

/-- [module.reach]: reachability of a declaration from a point is owned by
[module.reach] and depends on module structure, so it is a parameter. The
one fact [temp.spec] relies on is kept as a field: a declaration is reachable
from every later point of the same translation unit ([module.reach]/3). -/
structure Reachability where
  /-- `reach d p`: a declaration at `d` is reachable from the point `p`. -/
  reach : Loc → Loc → Bool
  /-- [module.reach]/3: declarations appearing earlier in the same
  translation unit are reachable. -/
  earlier : ∀ d p : Loc, d.tu = p.tu → d.pos < p.pos → reach d p = true

/-- The reachability of a program without modules: exactly the declarations
that appear earlier in the same translation unit. -/
def Reachability.textual : Reachability where
  reach d p := d.tu == p.tu && decide (d.pos < p.pos)
  earlier d p h₁ h₂ := by simp [h₁, h₂]

/-- The worse of two translation-time statuses ([intro.compliance.general]):
a diagnosable violation dominates, then a violation for which no diagnostic
is required. -/
def worse : Conformance → Conformance → Conformance
  | .illFormed, _ | _, .illFormed => .illFormed
  | .illFormedNDR, _ | _, .illFormedNDR => .illFormedNDR
  | .wellFormed, .wellFormed => .wellFormed

/-- A list of rules is satisfied exactly when each of them is. -/
theorem worse_wellFormed (a b : Conformance) :
    worse a b = .wellFormed ↔ a = .wellFormed ∧ b = .wellFormed := by
  cases a <;> cases b <;> simp [worse]

/-- The status of a diagnosable rule ([intro.compliance.general]/2):
ill-formed when the rule is violated. -/
def diagnosable (holds : Bool) : Conformance :=
  if holds then .wellFormed else .illFormed

end CppStd.Templates.Part04
