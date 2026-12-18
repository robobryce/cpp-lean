import CppStd.Templates.Part04.Explicit

/-!
# [temp.expl.spec] Explicit specialization
-/

namespace CppStd.Templates.Part04

open CppStd.Grammar

/-! ## /1: what can be explicitly specialized, and the syntax -/

/-- [temp.expl.spec]/1: the kinds whose explicit specialization can be
declared by a declaration introduced by `template<>`: function template,
class template, variable template; member function, static data member,
member class, member enumeration of a class template; member class template
and member function template of a class or class template. (A static data
member template is not in this list, though /5 and /13 speak of its explicit
specialization.) -/
def listedExplicitSpecKind : Templated → Bool
  | .template _ => true
  | .memberOfClassTemplate _ => true
  | .memberTemplate .class_ | .memberTemplate .function => true
  | .memberTemplate .staticDataMember => false

/-- [temp.expl.spec]/1: the list has nine items. -/
theorem listedExplicitSpecKind_count :
    (Templated.all.filter listedExplicitSpecKind).length = 9 := by decide

/-- [temp.expl.spec]/1: every listed kind may be explicitly specialized
according to [temp.spec.general]/3. -/
theorem listed_mayBeExplicitlySpecialized (t : Templated) (_ : listedExplicitSpecKind t = true) :
    mayBeExplicitlySpecialized t = true := mayBeExplicitlySpecialized_all t

/-- [temp.expl.spec]/1: the grammar rule
`explicit-specialization: template < > declaration`. -/
def explicitSpecializationRule : Rule := rule_templates_28

/-- [temp.expl.spec]/1: the rule has the shape the paragraph displays. -/
theorem explicitSpecializationRule_eq :
    explicitSpecializationRule =
      ⟨"explicit-specialization", "temp.expl.spec",
        [[.t "template", .t "<", .t ">", .nt "declaration"]]⟩ := rfl

/-- [temp.expl.spec]/1: in any grammar containing the rule, a *declaration*
preceded by `template < >` is an *explicit-specialization*. -/
theorem derives_explicitSpecialization (g : Grammar) (interp : String → List String → Prop)
    (hg : explicitSpecializationRule ∈ g) (w : List String)
    (hd : Derives g interp (.nt "declaration") w) :
    Language g interp "explicit-specialization" ("template" :: "<" :: ">" :: w) := by
  have h := Derives.nt (g := g) (interp := interp) (n := "explicit-specialization") hg rfl
    (List.mem_singleton.mpr rfl)
    (DerivesSeq.cons (Derives.t "template") (DerivesSeq.cons (Derives.t "<")
      (DerivesSeq.cons (Derives.t ">") (DerivesSeq.cons hd DerivesSeq.nil))))
  simpa [Language] using h

/-- [temp.expl.spec]/1: strips the `template < >` introducers from a token
sequence, returning their number and the remaining tokens. -/
def stripIntroducers : List String → Nat × List String
  | "template" :: "<" :: ">" :: rest =>
    let r := stripIntroducers rest
    (r.1 + 1, r.2)
  | ts => (0, ts)

/-- [temp.expl.spec]/1 example: `template<> class stream<char> { … };` has
one introducer; [temp.expl.spec]/15 example:
`template<> template<> class A<int>::B<double>;` has two. -/
example : stripIntroducers ["template", "<", ">", "class", "stream", "<", "char", ">", ";"]
      = (1, ["class", "stream", "<", "char", ">", ";"]) ∧
    (stripIntroducers ["template", "<", ">", "template", "<", ">", "class", "A"]).1 = 2 ∧
    (stripIntroducers ["template", "<", "class", "T", ">", "class", "A"]).1 = 0 := by decide

/-- [temp.expl.spec]/1 example: which definition is used for the given
template arguments: the explicit specialization if one is declared for them,
otherwise a specialization instantiated from the template. -/
def definitionUsed (explicitSpecs : List (List TArg)) (args : List TArg) : Origin :=
  if args ∈ explicitSpecs then .explicitSpecialization else .implicitInstantiation

/-- [temp.expl.spec]/1 example: #1 is used as the definition of streams of
`char`; other streams are instantiated from the class template. #2 and #3
are used for `Array<int>` and `Array<char*>`; other `Array` types are sorted
by functions generated from the template. -/
example :
    definitionUsed [[.type .char]] [.type .char] = .explicitSpecialization ∧
    definitionUsed [[.type .char]] [.type .int] = .implicitInstantiation ∧
    definitionUsed [[.type .int], [.type (.pointer .char)]] [.type (.pointer .char)]
      = .explicitSpecialization ∧
    definitionUsed [[.type .int], [.type (.pointer .char)]] [.type .double]
      = .implicitInstantiation := by decide

/-! ## /2, /18: restrictions on the declaration -/

/-- The properties of the *declaration* of an *explicit-specialization*
constrained by [temp.expl.spec]/2 and /18. -/
structure ExplicitSpecDecl where
  /-- The *declaration* is an *export-declaration* ([module.interface]). -/
  isExportDeclaration : Bool := false
  /-- The declaration is a friend declaration ([class.friend]). -/
  isFriend : Bool := false
  specifiers : DeclSpecifiers := {}
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/2: the *declaration* in an *explicit-specialization*
shall not be an *export-declaration*; an explicit specialization shall not
use a *storage-class-specifier* other than `thread_local`. -/
def ExplicitSpecDecl.ok2 (d : ExplicitSpecDecl) : Bool :=
  !d.isExportDeclaration && d.specifiers.storageOK

/-- [temp.expl.spec]/18: an explicit specialization declaration shall not be
a friend declaration. -/
def ExplicitSpecDecl.ok18 (d : ExplicitSpecDecl) : Bool := !d.isFriend

/-- [temp.expl.spec]/2, /18: both restrictions. -/
def ExplicitSpecDecl.conformance (d : ExplicitSpecDecl) : Conformance :=
  diagnosable (d.ok2 && d.ok18)

/-- [temp.expl.spec]/2, /18: `template<> thread_local int v<int>;` is fine;
`template<> static void f<int>();`, `template<> export …` and
`template<> friend …` are ill-formed. Unlike an explicit instantiation
([temp.explicit]/3), an explicit specialization may be `inline`. -/
example :
    ExplicitSpecDecl.conformance { specifiers := { storage := [.threadLocal] } } = .wellFormed ∧
    ExplicitSpecDecl.conformance { specifiers := { storage := [.static] } } = .illFormed ∧
    ExplicitSpecDecl.conformance { isExportDeclaration := true } = .illFormed ∧
    ExplicitSpecDecl.conformance { isFriend := true } = .illFormed ∧
    ExplicitSpecDecl.conformance { specifiers := { inline := true } } = .wellFormed := by decide

/-! ## /3: scope -/

/-- The kinds of scope ([basic.scope.scope]) in which a declaration can
appear, as far as [temp.expl.spec]/3 needs them. -/
inductive DeclScope where
  | namespace_ (id : EntityId)
  | class_ (id : EntityId)
  | block
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/3: the scopes in which the primary template may be
defined, as determined by [dcl.meaning], [class.mem] and [temp.mem]; a
template is never defined in a block scope ([temp.pre]). -/
structure PrimaryTemplateScopes where
  mayBeDefinedIn : DeclScope → Bool
  not_block : mayBeDefinedIn .block = false

/-- [temp.expl.spec]/3: an explicit specialization may be declared in any
scope in which the corresponding primary template may be defined. -/
def explicitSpecScopeConformance (P : PrimaryTemplateScopes) (s : DeclScope) : Conformance :=
  diagnosable (P.mayBeDefinedIn s)

/-- [temp.expl.spec]/3: an explicit specialization at block scope is
ill-formed. -/
theorem explicitSpec_block_illFormed (P : PrimaryTemplateScopes) :
    explicitSpecScopeConformance P .block = .illFormed := by
  simp [explicitSpecScopeConformance, diagnosable, P.not_block]

/-! ## /4, /5, /14: reachability of the template -/

/-- [temp.expl.spec]/4: an explicit specialization does not introduce a
name ([basic.scope.scope]). -/
theorem explicitSpecialization_introduces_no_name :
    introducesName .explicitSpecialization = false := rfl

/-- What is known at the declaration of an explicit specialization about the
template being specialized. -/
structure SpecSurroundings where
  /-- Declarations of the function, class or variable template being
  specialized. -/
  templateDeclarations : List Loc := []
  /-- Definitions of the class or class template of which the specialized
  entity is a member. -/
  classDefinitions : List Loc := []
  /-- The explicit specialization declaration. -/
  at_ : Loc
  /-- [temp.expl.spec]/5: the explicit specialization names an
  implicitly-declared special member function ([special]). -/
  namesImplicitlyDeclaredSpecialMember : Bool := false
  /-- [temp.expl.spec]/14: the member or member template is defined in the
  class template definition. -/
  definedInClassTemplate : Bool := false
  deriving Repr, DecidableEq

/-- [temp.expl.spec]/4, /5: whether the reachability requirements hold.
A declaration (not necessarily a definition) of a function template, class
template, or variable template being explicitly specialized shall be
reachable from the declaration of the explicit specialization (/4); the
definition of the class or class template shall be reachable from an explicit
specialization for a member template of it (/4) or for a member of the class
template (/5). -/
def explicitSpecReachOK (R : Reachability) (target : Templated) (s : SpecSurroundings) : Bool :=
  match target with
  | .template _ => s.templateDeclarations.any (R.reach · s.at_)
  | .memberTemplate _ | .memberOfClassTemplate _ => s.classDefinitions.any (R.reach · s.at_)

/-- [temp.expl.spec]/4, /5, /14: an explicit specialization is ill-formed if
the needed declaration or definition is not reachable, or (/5) if, for a
member of a class template, it names an implicitly-declared special member
function. Whether the member is defined in the class template definition is
irrelevant (/14). -/
def explicitSpecReachConformance (R : Reachability) (target : Templated) (s : SpecSurroundings) :
    Conformance :=
  diagnosable (explicitSpecReachOK R target s &&
    !(match target with
      | .template _ => false
      | _ => s.namesImplicitlyDeclaredSpecialMember))

/-- [temp.expl.spec]/4 example: `template<> class X<int> { … };` before any
declaration of `X` is an error; after `template<class T> class X;` (a
declaration, not a definition), `template<> class X<char*> { … };` is OK. -/
example :
    explicitSpecReachConformance .textual (.template .class_)
      { templateDeclarations := [⟨0, 2⟩], at_ := ⟨0, 1⟩ } = .illFormed ∧
    explicitSpecReachConformance .textual (.template .class_)
      { templateDeclarations := [⟨0, 2⟩], at_ := ⟨0, 3⟩ } = .wellFormed := by decide

/-- [temp.expl.spec]/5: `template<> void A<int>::f(int);` needs the
definition of `A` to be reachable; `template<> A<int>::A();` naming an
implicitly-declared default constructor is ill-formed. -/
example :
    explicitSpecReachConformance .textual (.memberOfClassTemplate .function)
      { classDefinitions := [⟨0, 1⟩], at_ := ⟨0, 3⟩ } = .wellFormed ∧
    explicitSpecReachConformance .textual (.memberOfClassTemplate .function)
      { at_ := ⟨0, 3⟩ } = .illFormed ∧
    explicitSpecReachConformance .textual (.memberOfClassTemplate .function)
      { classDefinitions := [⟨0, 1⟩], at_ := ⟨0, 3⟩,
        namesImplicitlyDeclaredSpecialMember := true } = .illFormed := by decide

/-- [temp.expl.spec]/14: a member or member template of a class template may
be explicitly specialized for a given implicit instantiation of the class
template even if it is defined in the class template definition: the status
of the explicit specialization does not depend on that. -/
theorem explicitSpec_independent_of_inClassDefinition (R : Reachability) (target : Templated)
    (s : SpecSurroundings) (b : Bool) :
    explicitSpecReachConformance R target { s with definedInClassTemplate := b } =
      explicitSpecReachConformance R target s := by
  cases target <;> rfl

/-- [temp.expl.spec]/14 example: `template<> void A<int>::h(int) { }` where
`h` is defined in the class definition of `A`. -/
example :
    explicitSpecReachConformance .textual (.memberOfClassTemplate .function)
      { classDefinitions := [⟨0, 1⟩], at_ := ⟨0, 9⟩, definedInClassTemplate := true }
      = .wellFormed := by decide

/-! ## /6, /15, /16, /17: template headers of nested members -/

/-- The kind of a *template-parameter* ([temp.param]), with the type of a
constant template parameter. -/
inductive ParamKind where
  | type
  | constant (t : Ty)
  | template
  deriving Repr, DecidableEq, Inhabited

/-- A template header preceding a declaration: `template<>` or `template<`
*template-parameter-list*`>`. -/
inductive Header where
  /-- `template<>`. -/
  | empty
  /-- `template<` *template-parameter-list* `>`, with the kinds of its
  parameters. -/
  | params (ps : List ParamKind)
  deriving Repr, DecidableEq, Inhabited

/-- One component of the path naming a member in a declaration: an enclosing
class, or the member itself (last), described as [temp.expl.spec]/6, /15 and
/16 need. -/
inductive Level where
  /-- A class that is not a template (and not itself an explicit
  specialization), or a non-template member. -/
  | nonTemplate
  /-- A class that has itself been explicitly specialized as a class (a class
  template explicit specialization such as `A<int>`, or an explicitly
  specialized member class such as `A<char>::B`): a normal class (/6). -/
  | explicitlySpecializedClass
  /-- A template named with arguments for which this declaration explicitly
  specializes it (`A<int>` for an implicitly instantiated class, or the
  member template itself with arguments). -/
  | specialized
  /-- A template that remains unspecialized in this declaration; `primary`
  gives the kinds of the *template-parameter*s in the primary template
  definition. -/
  | unspecialized (primary : List ParamKind)
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/6: members of an explicitly specialized class template
— and of an explicitly specialized member class — are defined in the same
manner as members of normal classes: the components up to and including the
innermost explicitly specialized class contribute no template header. Returns
the remaining components. -/
def afterExplicitClass : List Level → List Level
  | [] => []
  | l :: ls =>
    if ls.contains .explicitlySpecializedClass then afterExplicitClass ls
    else if l == .explicitlySpecializedClass then ls
    else l :: ls

/-- [temp.expl.spec]/15, /16: the header a component requires: `template<>`
for each enclosing class template (or member template) that is explicitly
specialized; `template<`*template-parameter-list*`>` with the primary
template's parameter types for each that remains unspecialized. -/
def Level.header : Level → Option Header
  | .nonTemplate => none
  | .explicitlySpecializedClass => none
  | .specialized => some .empty
  | .unspecialized ps => some (.params ps)

/-- [temp.expl.spec]/6, /15, /16: the template headers that shall precede
the declaration of a member named through `path` (outermost first). -/
def requiredHeaders (path : List Level) : List Header :=
  (afterExplicitClass path).filterMap Level.header

/-- [temp.expl.spec]/16: the declaration shall not explicitly specialize a
class member template if its enclosing class templates are not explicitly
specialized as well: no specialized component follows an unspecialized one. -/
def specializedPrefix : List Level → Bool
  | [] => true
  | .unspecialized _ :: ls => !ls.contains .specialized && specializedPrefix ls
  | _ :: ls => specializedPrefix ls

/-- [temp.expl.spec]/6, /15, /16: a member declaration with the written
template headers is well-formed when the headers are exactly those required
and the specialized templates form a prefix of the enclosing templates. -/
def headersConformance (path : List Level) (written : List Header) : Conformance :=
  diagnosable (written == requiredHeaders path && specializedPrefix (afterExplicitClass path))

/-- [temp.expl.spec]/1, /16: the declaration is an explicit specialization
declaration when some component is explicitly specialized by it. -/
def isExplicitSpecDeclaration (path : List Level) : Bool :=
  (afterExplicitClass path).contains .specialized

/-- [temp.expl.spec]/17: a specialization of a member function template,
member class template, or static data member template of a non-specialized
class template is itself a template; more generally, the declared entity is
a template when some template on its path remains unspecialized. -/
def declaresTemplate (path : List Level) : Bool :=
  (afterExplicitClass path).any fun l => match l with
    | .unspecialized _ => true
    | _ => false

/-- [temp.expl.spec]/15: when every component is an explicitly specialized
template, the member declaration is preceded by one `template<>` for each. -/
theorem requiredHeaders_all_specialized (n : Nat) :
    requiredHeaders (List.replicate n .specialized) = List.replicate n .empty := by
  have h : ∀ n, afterExplicitClass (List.replicate n Level.specialized)
      = List.replicate n .specialized := by
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ, afterExplicitClass]
  rw [requiredHeaders, h]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Level.header, ih]

/-- [temp.expl.spec]/6: a member of an explicitly specialized class template
is defined without any template header. -/
theorem requiredHeaders_member_of_explicit_class :
    requiredHeaders [.explicitlySpecializedClass, .nonTemplate] = [] := by decide

/-- [temp.expl.spec]/6 example. `void A<int>::f(int) { }` — no `template<>`
for a member of an explicitly specialized class template;
`template<> struct A<char>::B { … };` then `void A<char>::B::f() { }` — also
none for a member of an explicitly specialized member class;
`template<> template<class U> struct A<char>::C { … };` then
`template<> template<class U> void A<char>::C<U>::f() { }` — `template<>` is
used for a member of a member class template specialized as a class
template. -/
example :
    headersConformance [.explicitlySpecializedClass, .nonTemplate] [] = .wellFormed ∧
    headersConformance [.specialized, .nonTemplate] [.empty] = .wellFormed ∧
    headersConformance [.specialized, .explicitlySpecializedClass, .nonTemplate] []
      = .wellFormed ∧
    headersConformance [.specialized, .unspecialized [.type]] [.empty, .params [.type]]
      = .wellFormed ∧
    headersConformance [.specialized, .unspecialized [.type], .nonTemplate]
      [.empty, .params [.type]] = .wellFormed := by decide

/-- [temp.expl.spec]/6 example, errors.
`template<> void A<short>::B::f() { }` — `template<>` not permitted;
`template<class U> void A<short>::C<U>::f() { }` — `template<>` required. -/
example :
    headersConformance [.specialized, .explicitlySpecializedClass, .nonTemplate] [.empty]
      = .illFormed ∧
    headersConformance [.specialized, .unspecialized [.type], .nonTemplate] [.params [.type]]
      = .illFormed := by decide

/-- [temp.expl.spec]/14 example: `template<> void A<int>::f(int);`,
`template<> template<class X1> void A<int>::g1(int, X1);` (a member template
specialization, itself a template by /17), and
`template<> template<> void A<int>::g1(int, char);`. -/
example :
    headersConformance [.specialized, .nonTemplate] [.empty] = .wellFormed ∧
    headersConformance [.specialized, .unspecialized [.type]] [.empty, .params [.type]]
      = .wellFormed ∧
    declaresTemplate [.specialized, .unspecialized [.type]] = true ∧
    headersConformance [.specialized, .specialized] [.empty, .empty] = .wellFormed ∧
    declaresTemplate [.specialized, .specialized] = false := by decide

/-- [temp.expl.spec]/15 example: `template<> template<> class
A<int>::B<double>;` and `template<> template<> void A<char>::B<char>::mf();`. -/
example :
    headersConformance [.specialized, .specialized] [.empty, .empty] = .wellFormed ∧
    headersConformance [.specialized, .specialized, .nonTemplate] [.empty, .empty]
      = .wellFormed ∧
    headersConformance [.specialized, .specialized, .nonTemplate] [.empty] = .illFormed := by
  decide

/-- [temp.expl.spec]/16 example: `template<> template<class X> class
A<int>::B { … };` and `template<> template<> template<class T> void
A<int>::B<double>::mf1(T t) { }` are fine;
`template<class Y> template<> void A<Y>::B<double>::mf2() { }` is an error:
`B<double>` is specialized but its enclosing class template `A` is not. A
*template-parameter-list* whose parameter types differ from the primary
template's is also ill-formed. -/
example :
    headersConformance [.specialized, .unspecialized [.type]] [.empty, .params [.type]]
      = .wellFormed ∧
    headersConformance [.specialized, .specialized, .unspecialized [.type]]
      [.empty, .empty, .params [.type]] = .wellFormed ∧
    headersConformance [.unspecialized [.type], .specialized, .nonTemplate]
      [.params [.type], .empty] = .illFormed ∧
    headersConformance [.specialized, .unspecialized [.type]]
      [.empty, .params [.constant .int]] = .illFormed := by decide

/-- [temp.expl.spec]/17: a specialization of a member template of a
non-specialized class template is itself a template. -/
theorem declaresTemplate_of_unspecialized_class (ps : List ParamKind) (l : Level)
    (hl : l ≠ .explicitlySpecializedClass) :
    declaresTemplate [.unspecialized ps, l] = true := by
  cases l <;> simp_all [declaresTemplate, afterExplicitClass]

/-! ## /6: members of an explicitly specialized class -/

/-- [temp.expl.spec]/6: "The definition of an explicitly specialized class
is unrelated to the definition of a generated specialization. That is, its
members need not have the same names, types, etc." The members of a class
template specialization: those instantiated from the class template for a
generated specialization, those the explicit specialization itself declares
(`own`) otherwise. -/
def specializationMembers {Key} (origin : Origin) (template : List (MemberDecl Key))
    (args : List TArg) (own : List (InstantiatedDecl Key)) : List (InstantiatedDecl Key) :=
  if origin.isInstantiated then instantiateMembers template args else own

/-- [temp.expl.spec]/6: a member of an explicitly specialized class is not
implicitly instantiated from the member declaration of the class template. -/
theorem explicitSpec_members_own {Key} (template : List (MemberDecl Key)) (args : List TArg)
    (own : List (InstantiatedDecl Key)) :
    specializationMembers .explicitSpecialization template args own = own := rfl

/-- [temp.expl.spec]/6: the member of the class template specialization
shall itself be explicitly defined if its definition is required; and the
definition of the class template explicit specialization shall be reachable
from the definition of any member of it. `memberDefinition` is where the
member is defined, if anywhere. -/
def explicitClassMemberConformance (R : Reachability) (classDefinition : Option Loc)
    (memberDefinition : Option Loc) (definitionRequired : Bool) : Conformance :=
  match memberDefinition with
  | none => diagnosable (!definitionRequired)
  | some m => diagnosable (match classDefinition with
    | some c => R.reach c m
    | none => false)

/-- [temp.expl.spec]/6 example: `template<> struct A<int> { void f(int); };
void h() { A<int> a; a.f(16); }` — `A<int>::f` must be defined somewhere;
`void A<int>::f(int) { … }` after the class definition is fine. -/
example :
    explicitClassMemberConformance .textual (some ⟨0, 2⟩) none true = .illFormed ∧
    explicitClassMemberConformance .textual (some ⟨0, 2⟩) none false = .wellFormed ∧
    explicitClassMemberConformance .textual (some ⟨0, 2⟩) (some ⟨0, 4⟩) true = .wellFormed ∧
    explicitClassMemberConformance .textual (some ⟨0, 5⟩) (some ⟨0, 4⟩) true = .illFormed := by
  decide

/-! ## /7: declaration before use; missing definitions -/

/-- [temp.expl.spec]/7: if a template, a member template or a member of a
class template is explicitly specialized, a declaration of that
specialization shall be reachable from every use of that specialization that
would cause an implicit instantiation to take place, in every translation
unit in which such a use occurs. -/
def specDeclaredBeforeUses (R : Reachability) (occs : Occurrences) (s : SpecId) : Bool :=
  (occsOf occs s OccKind.isExplicitSpec).isEmpty ||
  (occsOf occs s (· == .implicitUse)).all fun u =>
    (occsOf occs s OccKind.isExplicitSpec).any fun d => R.reach d.loc u.loc

/-- [temp.expl.spec]/7: the program provides a definition for the explicit
specialization. -/
def specDefinitionProvided (occs : Occurrences) (s : SpecId) : Bool :=
  !(occsOf occs s (· == .explicitSpec true)).isEmpty

/-- [temp.expl.spec]/7: if the program does not provide a definition for an
explicit specialization and either the specialization is used in a way that
would cause an implicit instantiation to take place or the member is a
virtual member function, the program is ill-formed, no diagnostic
required. -/
def specDefinitionOK (occs : Occurrences) (s : SpecId) (isVirtualMemberFunction : Bool) : Bool :=
  (occsOf occs s OccKind.isExplicitSpec).isEmpty || specDefinitionProvided occs s ||
    !(!(occsOf occs s (· == .implicitUse)).isEmpty || isVirtualMemberFunction)

/-- [temp.expl.spec]/7: both rules; a violation of either renders the
program ill-formed, no diagnostic required. -/
def explicitSpecUseConformance (R : Reachability) (occs : Occurrences) (s : SpecId)
    (isVirtualMemberFunction : Bool) : Conformance :=
  if specDeclaredBeforeUses R occs s && specDefinitionOK occs s isVirtualMemberFunction
  then .wellFormed else .illFormedNDR

/-- [temp.expl.spec]/7: "An implicit instantiation is never generated for an
explicit specialization that is declared but not defined": wherever a
declaration of the explicit specialization is reachable, the specialization
is a declared specialization ([temp.inst]/1) and so is not implicitly
instantiated, whether or not it is defined. -/
theorem no_implicitInstantiation_of_declared_spec (r : ReachableDecls) (t : SpecTraits)
    (h : r.explicitSpecDeclaration = true) (k : ImplicitKind)
    (hk : k ≠ .friendFunctionDefinition) (c : ReferenceContext) :
    implicitlyInstantiated k (isDeclaredSpecialization r t) c = false := by
  rw [declared_of_definition_or_spec r t (Or.inr h)]
  exact not_implicitlyInstantiated_of_declared k c hk

section Examples7
/-- `sort<String>` in the example of [temp.expl.spec]/7. -/
private def sortString : SpecId := ⟨⟨1⟩, [.type (.named ⟨10⟩)]⟩
/-- `sort<char*>` in the example of [temp.expl.spec]/7. -/
private def sortCharPtr : SpecId := ⟨⟨1⟩, [.type (.pointer .char)]⟩
/-- `A<char>::E` in the example of [temp.expl.spec]/7. -/
private def aCharE : SpecId := ⟨⟨2⟩, [.type .char]⟩
/-- `A<char>::S` in the example of [temp.expl.spec]/7. -/
private def aCharS : SpecId := ⟨⟨3⟩, [.type .char]⟩

/-- [temp.expl.spec]/7 example: `sort(v)` uses the primary template with `T`
= `String`; `template<> void sort<String>(Array<String>& v);` afterwards is
an error (specialization after use of primary template);
`template<> void sort<>(Array<char*>& v);` is OK, `sort<char*>` not yet
used. -/
example :
    explicitSpecUseConformance .textual
      [⟨sortString, .implicitUse, ⟨0, 4⟩⟩, ⟨sortString, .explicitSpec false, ⟨0, 6⟩⟩]
      sortString false = .illFormedNDR ∧
    explicitSpecUseConformance .textual
      [⟨sortString, .implicitUse, ⟨0, 4⟩⟩, ⟨sortCharPtr, .explicitSpec false, ⟨0, 7⟩⟩]
      sortCharPtr false = .wellFormed := by decide

/-- [temp.expl.spec]/7 example: after `template<class T> enum A<T>::E : T
{ eT };` and `template<class T> enum class A<T>::S : T { sT };`, the
instantiation of `A<char>` instantiates the definition of the unscoped
member enumeration `E` but only the declaration of the scoped `S`
([temp.inst]/3). Hence `template<> enum A<char>::E : char { echar };` is an
error and `template<> enum class A<char>::S : char { schar };` is OK. -/
example :
    let useOf (s : SpecId) (k : ClassMemberKind) : Occurrences :=
      if memberInstLevel k = .definition then [⟨s, .implicitUse, ⟨0, 5⟩⟩] else []
    explicitSpecUseConformance .textual
      (useOf aCharE .unscopedEnumeration ++ [⟨aCharE, .explicitSpec true, ⟨0, 6⟩⟩])
      aCharE false = .illFormedNDR ∧
    explicitSpecUseConformance .textual
      (useOf aCharS .scopedEnumeration ++ [⟨aCharS, .explicitSpec true, ⟨0, 7⟩⟩])
      aCharS false = .wellFormed := by decide

/-- [temp.expl.spec]/7: an explicit specialization that is declared, used,
and never defined is ill-formed, no diagnostic required; likewise a virtual
member function that is never defined, even if unused. -/
example :
    explicitSpecUseConformance .textual
      [⟨sortCharPtr, .explicitSpec false, ⟨0, 1⟩⟩, ⟨sortCharPtr, .implicitUse, ⟨0, 2⟩⟩]
      sortCharPtr false = .illFormedNDR ∧
    explicitSpecUseConformance .textual
      [⟨sortCharPtr, .explicitSpec false, ⟨0, 1⟩⟩, ⟨sortCharPtr, .implicitUse, ⟨0, 2⟩⟩,
       ⟨sortCharPtr, .explicitSpec true, ⟨1, 1⟩⟩]
      sortCharPtr false = .wellFormed ∧
    explicitSpecUseConformance .textual [⟨sortCharPtr, .explicitSpec false, ⟨0, 1⟩⟩]
      sortCharPtr true = .illFormedNDR ∧
    explicitSpecUseConformance .textual [⟨sortCharPtr, .explicitSpec false, ⟨0, 1⟩⟩]
      sortCharPtr false = .wellFormed := by decide
end Examples7

/-- [temp.expl.spec]/7: a specialization that is never explicitly
specialized is unaffected by the paragraph. -/
theorem explicitSpecUseConformance_no_spec (R : Reachability) (occs : Occurrences) (s : SpecId)
    (v : Bool) (h : (occsOf occs s OccKind.isExplicitSpec).isEmpty = true) :
    explicitSpecUseConformance R occs s v = .wellFormed := by
  simp [explicitSpecUseConformance, specDeclaredBeforeUses, specDefinitionOK, h]

/-! ## /9 (note): declared but not defined class specializations -/

/-- [temp.expl.spec]/9 note: a class template explicit specialization that
has been declared but not defined can be used exactly like other
incompletely-defined classes ([basic.types]). -/
def explicitClassSpecCompleteness (defined : Bool) : Completeness :=
  if defined then .complete else .incomplete

/-- [temp.expl.spec]/9 example: the two uses of `X<int>`. -/
inductive ClassUse where
  /-- `X<int>* p;` -/
  | pointerDeclaration
  /-- `X<int> x;` -/
  | objectDefinition
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/9 note: a pointer to a declared class is fine; an
object of incomplete class type is an error. -/
def classUseConformance (c : Completeness) : ClassUse → Conformance
  | .pointerDeclaration => .wellFormed
  | .objectDefinition => objectDefinitionConformance c

/-- [temp.expl.spec]/9 example: `template<> class X<int>; X<int>* p;` OK;
`X<int> x;` error: object of incomplete class `X<int>`. -/
example :
    classUseConformance (explicitClassSpecCompleteness false) .pointerDeclaration = .wellFormed ∧
    classUseConformance (explicitClassSpecCompleteness false) .objectDefinition = .illFormed ∧
    classUseConformance (explicitClassSpecCompleteness true) .objectDefinition = .wellFormed := by
  decide

/-! ## /10 (note): constraints -/

/-- [temp.expl.spec]/10 note: the satisfaction of constraints is determined
when forming the template name if all template arguments are specified, or,
for function templates, during template argument deduction when trailing
arguments are left unspecified — as for explicit instantiations.
`template<> void sort<int>(Array<int>&)` versus
`template<> void sort(Array<char*>&)`. -/
example : constraintCheckPoint true true = some .formingTemplateName ∧
    constraintCheckPoint true false = some .templateArgumentDeduction ∧
    constraintCheckPoint false true = some .formingTemplateName ∧
    constrainedTemplateConformance false = .illFormed := by decide

/-! ## /11: functions that are not explicit specializations -/

/-- The entity a function declaration declares. -/
inductive FunctionEntity where
  /-- A non-template function with the given name and type. -/
  | function (name : String) (type : Ty)
  /-- A specialization of a function template. -/
  | specialization (s : SpecId)
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/11: a function with the same name as a template and a
type that exactly matches that of a template specialization is not an
explicit specialization ([temp.fct]): the declaration declares the
specialization `s` only if it is introduced by `template<>`; otherwise it
declares a separate non-template function. -/
def declaredFunctionEntity (introducers : Nat) (name : String) (type : Ty) (s : SpecId) :
    FunctionEntity :=
  if introducers = 0 then .function name type else .specialization s

/-- [temp.expl.spec]/11: without `template<>`, the declaration never
declares the specialization, whatever its name and type. -/
theorem not_explicitSpec_without_introducer (name : String) (type : Ty) (s : SpecId) :
    declaredFunctionEntity 0 name type s ≠ .specialization s := by
  simp [declaredFunctionEntity]

/-- [temp.expl.spec]/11: with `template<class T> void f(T);`, the
declaration `void f(int);` is an ordinary function, while
`template<> void f(int);` is the specialization `f<int>`. -/
example :
    let ty : Ty := .function .void .int
    let s : SpecId := ⟨⟨1⟩, [.type .int]⟩
    declaredFunctionEntity 0 "f" ty s = .function "f" ty ∧
    declaredFunctionEntity 1 "f" ty s = .specialization s := by decide

/-! ## /12: inline, constexpr, constinit, consteval, attributes, contracts -/

/-- [temp.expl.spec]/12: the properties of a function or variable
declaration that an explicit specialization determines for itself. -/
structure DeclProperties where
  inline : Bool := false
  constexpr : Bool := false
  constinit : Bool := false
  consteval : Bool := false
  /-- The attributes appearing in the declaration. -/
  attributes : List String := []
  /-- The number of *function-contract-specifier*s in the declaration. -/
  contractSpecifiers : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/12: whether a specialization of a function or variable
template is inline, constexpr, constinit, or consteval, and which attributes
and *function-contract-specifier*s it has: for an explicit specialization
these are determined by the explicit specialization's own declaration
(`written`) and are independent of the template's; an instantiated
specialization has the template's. -/
def specializationProperties (origin : Origin) (template written : DeclProperties) :
    DeclProperties :=
  if origin.isInstantiated then template else written

/-- [temp.expl.spec]/12: the properties of an explicit specialization are
independent of those of the template. -/
theorem explicitSpec_properties_independent (t₁ t₂ written : DeclProperties) :
    specializationProperties .explicitSpecialization t₁ written =
      specializationProperties .explicitSpecialization t₂ written := rfl

/-- [temp.expl.spec]/12 example: `template<class T> void f(T)` with
`template<> inline void f<>(int)` — OK, inline;
`template<class T> inline T g(T)` with `template<> int g<>(int)` — OK, not
inline; `template<typename> [[noreturn]] void h(int)` with
`template<> void h<int>(int)` — the specialization is not `[[noreturn]]`. -/
example :
    (specializationProperties .explicitSpecialization {} { inline := true }).inline = true ∧
    (specializationProperties .explicitSpecialization { inline := true } {}).inline = false ∧
    (specializationProperties .explicitSpecialization { attributes := ["noreturn"] } {}).attributes
      = [] ∧
    (specializationProperties .implicitInstantiation { attributes := ["noreturn"] } {}).attributes
      = ["noreturn"] := by decide

/-! ## /13: static data members -/

/-- The form of the declarator tail in an explicit specialization of a
static data member (the three lines of the note of [temp.expl.spec]/13). -/
inductive StaticMemberSpecForm where
  /-- `template<> X Q<int>::x;` -/
  | noInitializer
  /-- `template<> X Q<int>::x ();` -/
  | emptyParens
  /-- `template<> X Q<int>::x = X();` or another *initializer*. -/
  | initializer
  deriving Repr, DecidableEq, Inhabited

/-- What such a declaration is. -/
inductive StaticMemberSpecMeaning where
  | declaration
  | definition
  /-- The declarator declares a function ([dcl.ambig.res]), which is an error
  for a static data member. -/
  | functionDeclaration
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/13: an explicit specialization of a static data member
of a template or of a static data member template is a definition if the
declaration includes an initializer; otherwise, it is a declaration. (With
`()` it declares a function.) -/
def staticMemberSpecMeaning : StaticMemberSpecForm → StaticMemberSpecMeaning
  | .noInitializer => .declaration
  | .emptyParens => .functionDeclaration
  | .initializer => .definition

/-- [temp.expl.spec]/13: the conformance of the three forms. -/
def staticMemberSpecConformance (f : StaticMemberSpecForm) : Conformance :=
  diagnosable (staticMemberSpecMeaning f != .functionDeclaration)

/-- [temp.expl.spec]/13: the occurrence such an explicit specialization
contributes to the program. -/
def staticMemberSpecOccKind (f : StaticMemberSpecForm) : OccKind :=
  .explicitSpec (staticMemberSpecMeaning f == .definition)

/-- [temp.expl.spec]/13 note: `template<> X Q<int>::x;` declaration;
`template<> X Q<int>::x ();` error: declares a function;
`template<> X Q<int>::x = X();` definition. -/
example : staticMemberSpecMeaning .noInitializer = .declaration ∧
    staticMemberSpecConformance .emptyParens = .illFormed ∧
    staticMemberSpecMeaning .initializer = .definition ∧
    staticMemberSpecOccKind .noInitializer = .explicitSpec false := by decide

/-- [temp.expl.spec]/13 with /7: a static data member explicitly specialized
without an initializer and then used has no definition: ill-formed, no
diagnostic required. -/
example :
    let s : SpecId := ⟨⟨7⟩, [.type .int]⟩
    explicitSpecUseConformance .textual
      [⟨s, staticMemberSpecOccKind .noInitializer, ⟨0, 1⟩⟩, ⟨s, .implicitUse, ⟨0, 2⟩⟩] s false
        = .illFormedNDR ∧
    explicitSpecUseConformance .textual
      [⟨s, staticMemberSpecOccKind .initializer, ⟨0, 1⟩⟩, ⟨s, .implicitUse, ⟨0, 2⟩⟩] s false
        = .wellFormed := by decide

/-! ## /19: default function arguments -/

/-- [temp.expl.spec]/19: the explicit specializations in whose declarations
or definitions default function arguments shall not be specified. -/
inductive FunctionSpecKind where
  /-- The explicit specialization of a function template. -/
  | functionTemplate
  /-- The explicit specialization of a member function template. -/
  | memberFunctionTemplate
  /-- The explicit specialization of a member function of a class template,
  with whether the class template specialization to which it belongs is
  implicitly instantiated (as opposed to explicitly specialized). -/
  | memberFunction (classImplicitlyInstantiated : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/19: whether default function arguments are forbidden.
The note: they can be specified for a member function of a class template
specialization that is explicitly specialized. -/
def forbidsDefaultArguments : FunctionSpecKind → Bool
  | .functionTemplate => true
  | .memberFunctionTemplate => true
  | .memberFunction implicitlyInstantiated => implicitlyInstantiated

/-- [temp.expl.spec]/19: default function arguments shall not be specified
in a declaration or a definition of such an explicit specialization. -/
def defaultArgumentsConformance (k : FunctionSpecKind) (defaultArgsSpecified : Nat) : Conformance :=
  diagnosable (!forbidsDefaultArguments k || defaultArgsSpecified == 0)

/-- [temp.expl.spec]/19: `template<> void f<int>(int = 0);` and
`template<> void A<int>::g(int = 0);` are ill-formed; inside
`template<> struct A<char> { void g(int = 0); };` the default argument is
allowed. -/
example : defaultArgumentsConformance .functionTemplate 1 = .illFormed ∧
    defaultArgumentsConformance .functionTemplate 0 = .wellFormed ∧
    defaultArgumentsConformance .memberFunctionTemplate 1 = .illFormed ∧
    defaultArgumentsConformance (.memberFunction true) 1 = .illFormed ∧
    defaultArgumentsConformance (.memberFunction false) 1 = .wellFormed := by decide

end CppStd.Templates.Part04
