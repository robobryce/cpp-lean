/-
Formalization of [temp.spec.partial] (Partial specialization): [temp.spec.partial.general],
[temp.spec.partial.match], [temp.spec.partial.order] and [temp.spec.partial.member].
-/
import CppStd.Templates.Part02.Fct

namespace CppStd.Templates.Part02

/-! ## [temp.spec.partial.general] General -/

/-- A partial specialization of a class template or variable template: the
`template-head` followed by a `simple-template-id` whose `template-argument-list`
is the template argument list of the partial specialization
([temp.spec.partial.general]/5). -/
structure PartialSpecialization where
  /-- The primary template being specialized. -/
  primary : EntityId
  /-- The `template-head` of the partial specialization. -/
  head : TemplateHead
  /-- The `template-argument-list` following the name of the template. -/
  args : List ArgPattern
  deriving DecidableEq, Inhabited

/-- The associated constraints of a `template-head`: the `type-constraint`s of its
parameters ([temp.constr.decl]). -/
def TemplateHead.satisfiedBy (sat : String → Bool) (h : TemplateHead) : Bool :=
  h.params.all (fun p => match p.typeConstraint with
    | some c => c.satisfies sat
    | none => true)

/-- [temp.spec.partial.general]/1: a partial specialization provides an alternative
definition used instead of the primary definition when the arguments match
([temp.spec.partial.match]); the primary template declaration shall precede any
partial specialization of it. -/
def List.indexOfKind (k : TemplateDeclKind) : List TemplateDeclaration → Nat
  | [] => 0
  | d :: ds => if d.declKind = k then 0 else (indexOfKind k ds) + 1

def primaryDeclaredBefore (decls : List TemplateDeclaration) : Bool :=
  decide (List.indexOfKind .primary decls ≤ List.indexOfKind .partialSpecialization decls)

def primaryDeclaredFirst (decls : List TemplateDeclaration) : Requirement :=
  ⟨primaryDeclaredBefore decls, .illFormed⟩

/-- [temp.spec.partial.general]/1: a partial specialization shall be reachable from any
use of a template specialization that would make use of it; no diagnostic required. -/
def reachableRequirement (_ps : PartialSpecialization) (reachable : Bool) (makesUse : Bool) : Requirement :=
  ⟨!makesUse ∨ reachable, .illFormedNDR⟩

/-- [temp.spec.partial.general]/2: two partial specialization declarations declare the
same entity if they are partial specializations of the same template and have
equivalent `template-head`s and template argument lists ([temp.over.link]); each
partial specialization is a distinct template. -/
def PartialSpecialization.sameEntity (a b : PartialSpecialization) : Bool :=
  a.primary = b.primary && a.head.equivalentHeads b.head && decide (a.args = b.args) = true

example : ¬ (⟨⟨1⟩, ⟨[.type_ none false false], none⟩, [.type (.param 0)]⟩ : PartialSpecialization).sameEntity
    ⟨⟨2⟩, ⟨[.type_ none false false], none⟩, [.type (.param 0)]⟩ := by decide

/-- `template<class T1, class T2, int I> class A` and its partial specializations
([temp.spec.partial.general]/3). -/
def headA3 : TemplateHead :=
  ⟨[.type_ none false false, .type_ none false false, .constant (QualType.unqual (.fundamental .int)) false false],
    none⟩

/-- `[primary, partial]` is a valid order … -/
example : primaryDeclaredBefore [⟨TemplateKind.class_, headA3, false⟩, ⟨TemplateKind.class_, headA3, true⟩] := by
  decide

/-- … `[partial, primary]` is not. -/
example : !primaryDeclaredBefore [⟨TemplateKind.class_, headA3, true⟩, ⟨TemplateKind.class_, headA3, false⟩] := by
  decide

/-- `template<class T, int I> class A<T, T*, I>` -/
def psA2 : PartialSpecialization :=
  ⟨⟨10⟩, ⟨[.type_ none false false, .constant (QualType.unqual (.fundamental .int)) false false], none⟩,
    [.type (.param 0), .type (.ptr (.param 0)), .constParam 1]⟩

/-- `template<class T1, class T2, int I> class A<T1*, T2, I>` -/
def psA3 : PartialSpecialization :=
  ⟨⟨10⟩, headA3, [.type (.ptr (.param 0)), .type (.param 1), .constParam 2]⟩

/-- `template<class T> class A<int, T*, 5>` -/
def psA4 : PartialSpecialization :=
  ⟨⟨10⟩, ⟨[.type_ none false false], none⟩,
    [.type (.concrete (QualType.unqual (.fundamental .int))), .type (.ptr (.param 0)), .constInt 5]⟩

/-- `template<class T1, class T2, int I> class A<T1, T2*, I>` -/
def psA5 : PartialSpecialization :=
  ⟨⟨10⟩, headA3, [.type (.param 0), .type (.ptr (.param 1)), .constParam 2]⟩

/-- Each is a distinct template. -/
example : psA2 ≠ psA3 ∧ psA3 ≠ psA5 := by decide

/-- [temp.spec.partial.general]/4: a partial specialization may be constrained. -/
example : (⟨⟨10⟩, headC1, [.type (.param 0)]⟩ : PartialSpecialization).head.satisfiedBy trueSat := by
  decide

/-- `template<C T> struct X<T>` (`#2`), constrained. -/
def psX2 : PartialSpecialization := ⟨⟨20⟩, headC1, [.type (.param 0)]⟩

/-- [temp.spec.partial.general]/4: both `#1` and `#2` are more specialized than the
primary template (see [temp.spec.partial.order] below). -/
def primaryX : PartialSpecialization := ⟨⟨20⟩, headT1, [.type (.param 0)]⟩

/-- [temp.spec.partial.general]/6: a partial specialization may be declared in any
scope in which the corresponding primary template may be defined. -/
def scopeRequirement (primaryScope psScope : Scope) : Requirement :=
  ⟨primaryScope.encloses psScope, .illFormed⟩

/-- A partial specialization at namespace scope of a primary template at namespace scope
is allowed. -/
example : (scopeRequirement ⟨1, .namespace⟩ ⟨2, .namespace⟩).holds := by
  simp [scopeRequirement, Scope.encloses]

/-- [temp.spec.partial.general]/7: partial specialization declarations do not introduce a
name; when the primary template name is used, any reachable partial
specializations of the primary template are also considered. -/
def PartialSpecialization.considered (useOfPrimary : EntityId) (reachable : Bool) (ps : PartialSpecialization) : Bool :=
  reachable && ps.primary = useOfPrimary

/-- The partial specialization found through a `using-declaration` naming the primary
template is considered. -/
example : (psA2.considered ⟨10⟩ true) && !(psA2.considered ⟨11⟩ true) := by decide

/-- A `using-declaration` referring to a class template does not restrict the set of
partial specializations found through it. -/
def usingDeclares (usingName : String) (primary : ClassTemplate) : Bool := usingName = primary.name

/-- [temp.spec.partial.general]/8: a constant template argument is non-specialized if
it is the name of a constant template parameter; all other constant template
arguments are specialized. -/
def ArgPattern.isNonSpecializedConstant : ArgPattern → Bool
  | .constParam _ => true
  | _ => false

/-- `template<class T, T t> struct C {}; template<class T> struct C<T, 1>;`: the type of
the parameter corresponding to the specialized argument `1` is `T`, which depends on
a parameter of the partial specialization ([temp.spec.partial.general]/9): within the
argument list of a partial specialization, the type of a template parameter corresponding to a specialized constant template
argument shall not be dependent on a parameter of the partial specialization.
`correspondingParamTypeDependent` holds if that type depends on a parameter of the
partial specialization. -/
def constantArgumentRequirement (correspondingParamTypeDependent isSpecialized : Bool) : Requirement :=
  ⟨!isSpecialized ∨ !correspondingParamTypeDependent, .illFormed⟩

/-- The restriction is violated by `C<T, 1>`: `1` is specialized and its parameter has
type `T`, which depends on `T`. -/
example : (constantArgumentRequirement true true).holds = false := by
  unfold constantArgumentRequirement
  decide

/-- `template<int X, int (*array_ptr)[X]> class A {}; template<int X> class A<X, &array>;` is
ill-formed for the same reason. -/
example : (constantArgumentRequirement true true).onViolation = Conformance.illFormed := by decide

/-- [temp.spec.partial.general]/9: the template parameter list of a partial specialization
shall not contain default template argument values. -/
def noDefaultTemplateArguments (h : TemplateHead) : Requirement :=
  ⟨h.params.all (fun p => match p with
    | .type_ _ _ d | .constant _ _ d | .tt _ _ _ d => !d), .illFormed⟩

example : (noDefaultTemplateArguments headA3).holds := by
  unfold noDefaultTemplateArguments
  decide

/-- [temp.spec.partial.general]/9: an argument shall not contain an unexpanded pack; if
an argument is a pack expansion it shall be the last argument. -/
def packRestriction (args : List ArgPattern) (isPackExpansion : ArgPattern → Bool) : Requirement :=
  ⟨args.zipIdx.all (fun (a, i) => !isPackExpansion a ∨ i + 1 = args.length), .illFormed⟩

/-- `A<T, T*, I>` and `A<T...>` are fine; `A<T..., U>` is ill-formed. -/
example : (packRestriction [.type (.param 0), .type (.ptr (.param 0)), .constParam 1] (fun _ => false)).holds := by
  unfold packRestriction
  decide

example : (packRestriction [.type (.param 0), .type (.param 1)] (fun a => a = .type (.param 0))).holds = false := by
  unfold packRestriction
  decide

mutual
  /-- Whether a type pattern mentions a parameter. -/
  def TypePattern.isDependent : TypePattern → Bool
    | .param _ => true
    | .concrete _ => false
    | .ptr p | .const_ p | .lref p | .rref p => p.isDependent
    | .classSpec _ as => as.any (·.isDependent)

  /-- Whether an argument of the `simple-template-id` is dependent (names a parameter). -/
  def ArgPattern.isDependent : ArgPattern → Bool
    | .type p => p.isDependent
    | .constParam _ | .autoPtr _ _ => true
    | .constInt _ => false
end

/-- [temp.spec.partial.general]/10: the usual access checking rules do not apply to
non-dependent names used to specify template arguments of the `simple-template-id`
of the partial specialization (they may be private); dependent names are checked
when substituting into the partial specialization. -/
def argumentAccessRequirement (args : List ArgPattern) (checkedAtSubstitution : ArgPattern → Prop) : Requirement :=
  ⟨∀ a ∈ args, a.isDependent → checkedAtSubstitution a, .illFormed⟩

/-- A `private` member used as a non-dependent argument is not access-checked; only the
dependent argument `T` is checked when substituting. -/
example : (argumentAccessRequirement [.type (.concrete (QualType.unqual (.class_ ⟨70⟩))), .type (.param 0)]
    (fun a => a.isDependent = true)).holds := by
  intro a ha hd
  simp [hd]

/-! ## [temp.spec.partial.match] Matching of partial specializations -/

/-- [temp.spec.partial.match]/2: a partial specialization matches a given actual
template argument list (written in the pattern language, concrete types being
`concrete` patterns) if the template arguments of the partial specialization can
be deduced from the actual template argument list ([temp.deduct]) and the deduced
template arguments satisfy the associated constraints of the partial
specialization. -/
def PartialSpecialization.matches (sat : String → Bool) (ps : PartialSpecialization)
    (actual : List ArgPattern) : Bool :=
  (deduceArgs [] ps.args actual).isSome && ps.head.satisfiedBy sat

/-- [temp.spec.partial.match]/1: the outcome of matching. -/
inductive Selection where
  /-- The instantiation is generated from the primary template. -/
  | primary
  /-- Exactly one (or a most specialized) matching partial specialization exists. -/
  | usePartial (ps : PartialSpecialization)
  /-- More than one partial specialization matches and none is most specialized. -/
  | ambiguous
  deriving DecidableEq, Inhabited

/-- [temp.spec.partial.order]/1: the rewrite of a partial specialization to a function
template: the same template parameters and associated constraints as the partial
specialization, and a single function parameter whose type is the class template
specialization with the partial specialization's template arguments. -/
def PartialSpecialization.rewrite (ps : PartialSpecialization) (offset : Nat) : FunctionTemplate :=
  { name := "f", head := ps.head,
    paramTypes := [TypePattern.shift offset (.classSpec (toString ps.primary.id) ps.args)],
    retType := .concrete (QualType.unqual (.fundamental .void)), hasDefault := fun _ => false, variadic := false }

/-- [temp.spec.partial.order]/1: the first partial specialization is more specialized than
the second if its rewritten function template is more specialized than the other's
according to the ordering rules for function templates ([temp.func.order]). -/
def moreSpecializedPartial (a b : PartialSpecialization) : Bool :=
  moreSpecialized (a.rewrite 100) (b.rewrite 200)

/-- If deduction succeeds for both, the one with more constraints is more specialized
([temp.constr.order]). -/
def moreSpecializedPartialByConstraint (a b : PartialSpecialization) : Bool :=
  let ta := a.rewrite 100
  let tb := b.rewrite 200
  !(moreSpecialized ta tb) && !(moreSpecialized tb ta) &&
    match partialOrderByDeduction ta tb with
    | .neither => true
    | _ => false

/-- `f` is more specialized than every other matching partial specialization. -/
def dominates (_sat : String → Bool) (ps : PartialSpecialization) (others : List PartialSpecialization) : Bool :=
  others.all (fun q => ps = q || moreSpecializedPartial ps q)

/-- [temp.spec.partial.match]/1 -/
def selectPartialSpecialization (sat : String → Bool) (specs : List PartialSpecialization)
    (actual : List ArgPattern) : Selection :=
  let matching := specs.filter (fun ps => ps.matches sat actual)
  match matching with
  | [] => .primary
  | [ps] => .usePartial ps
  | ps :: rest =>
      if dominates sat ps rest then .usePartial ps
      else match rest.filter (fun q => dominates sat q matching) with
        | q :: _ => .usePartial q
        | [] => .ambiguous

/-- The `A` example of [temp.spec.partial.match]/2. -/
def intT : QualType := QualType.unqual (.fundamental .int)

/-- `A<int, int, 1>` uses `#1` (the primary template). -/
example : selectPartialSpecialization trueSat [psA2, psA3, psA4, psA5]
    [.type (.concrete intT), .type (.concrete intT), .constInt 1] = .primary := by decide

/-- `A<int, int*, 1>` uses `#2`. -/
example : selectPartialSpecialization trueSat [psA2, psA3, psA4, psA5]
    [.type (.concrete intT), .type (.ptr (.concrete intT)), .constInt 1] = .usePartial psA2 := by
  decide

/-- `A<int, char*, 5>` uses `#4`. -/
example : selectPartialSpecialization trueSat [psA2, psA3, psA4, psA5]
    [.type (.concrete intT), .type (.ptr (.concrete (QualType.unqual (.fundamental .char)))), .constInt 5] = .usePartial psA4 := by decide

/-- `A<int, char*, 1>` uses `#5`. -/
example : selectPartialSpecialization trueSat [psA2, psA3, psA4, psA5]
    [.type (.concrete intT), .type (.ptr (.concrete (QualType.unqual (.fundamental .char)))), .constInt 1] = .usePartial psA5 := by decide

/-- `A<int*, int*, 2>` is ambiguous: matches `#3` and `#5`. -/
example : selectPartialSpecialization trueSat [psA2, psA3, psA4, psA5]
    [.type (.ptr (.concrete intT)), .type (.ptr (.concrete intT)), .constInt 2]
      = .ambiguous := by decide

/-- The `S` example: `S<int>` uses `#1` (the primary template) because the constraints
of `#2` (`C`) are not satisfied by `int`. -/
def falseSat : String → Bool := fun _ => false

example : selectPartialSpecialization falseSat [psX2] [.type (.concrete intT)] = .primary := by decide

/-- `S<Arg>` uses `#2`: both match and `#2` is more specialized. -/
example : selectPartialSpecialization trueSat [psX2] [.type (.concrete (QualType.unqual (.class_ ⟨30⟩)))] = .usePartial psX2 := by
  decide

mutual
  /-- Parameters in deducible positions of a type pattern (structural recursion). -/
  def deducibleTypeParams : TypePattern → List Nat
    | .param i => [i]
    | .concrete _ => []
    | .ptr p | .const_ p | .lref p | .rref p => deducibleTypeParams p
    | .classSpec _ as => deducibleList as

  /-- Parameters in deducible positions of an argument pattern (structural recursion). -/
  def deducibleArgParams : ArgPattern → List Nat
    | .type p => deducibleTypeParams p
    | .constParam i | .autoPtr i _ => [i]
    | .constInt _ => []

  /-- Parameters in deducible positions of an argument list (structural recursion). -/
  def deducibleList : List ArgPattern → List Nat
    | [] => []
    | p :: ps => deducibleArgParams p ++ deducibleList ps
end

/-- Membership by structural recursion (so that `decide` can evaluate it). -/
def deducibleContains (i : Nat) : List Nat → Bool
  | [] => false
  | j :: js => j = i || deducibleContains i js

/-- [temp.spec.partial.match]/3: if the template arguments of a partial specialization
cannot be deduced because of the structure of its `template-parameter-list` and
`template-id`, the program is ill-formed: every parameter occurs in a deducible
position of the argument list. -/
def deducibleRequirement (pats : List ArgPattern) (params : List TemplateParam) : Requirement :=
  ⟨params.zipIdx.all (fun (_, i) => deducibleContains i (deducibleList pats)), .illFormed⟩

/-- `template<int I> struct A<I+5, I*2>` is ill-formed (`I` is not in a deducible position). -/
example : (deducibleRequirement [.constInt 1, .constInt 2] [.constant intT false false]).holds = false := by
  unfold deducibleRequirement deducibleList deducibleContains deducibleArgParams
  decide

/-- `template<int I> struct A<I, I>` is well-formed. -/
example : (deducibleRequirement [.constParam 0, .constParam 0] [.constant intT false false]).holds := by
  unfold deducibleRequirement deducibleList deducibleContains deducibleArgParams
  decide

/-- `template<int I> struct B<I, I*2, 2>` is well-formed (`I` is deducible from the first
argument). -/
example : (deducibleRequirement [.constParam 0, .constInt 4, .constInt 2] [.constant intT false false]).holds := by
  unfold deducibleRequirement deducibleList deducibleContains deducibleArgParams
  decide

/-- [temp.spec.partial.match]/4: in a name that refers to a specialization of a class
or variable template, the argument list shall match the template parameter list of
the primary template; the template arguments of a partial specialization are
deduced from the arguments of the primary template. -/
def argumentListMatchesPrimary (primary : ClassTemplate) (args : List TemplateArgument) : Requirement :=
  ⟨args.length = primary.head.params.length, .illFormed⟩

/-- `A<int, int, 1>` matches the three-parameter primary template. -/
example : (argumentListMatchesPrimary { name := "A", id := ⟨10⟩, key := .struct_, head := headA3, members := [] }
    [.type intT, .type intT, .constant (.integral .int 1)]).holds := by
  unfold argumentListMatchesPrimary
  decide

/-- `A<int, int>` does not. -/
example : (argumentListMatchesPrimary { name := "A", id := ⟨10⟩, key := .struct_, head := headA3, members := [] }
    [.type intT, .type intT]).holds = false := by
  unfold argumentListMatchesPrimary
  decide

/-! ## [temp.spec.partial.order] Partial ordering of partial specializations -/

/-- [temp.spec.partial.general]/4: `#1` (`X<T*>`) is more specialized than the primary template
because deduction of its template arguments from the primary's succeeds and the reverse
does not. -/
def psX1 : PartialSpecialization := ⟨⟨20⟩, headT1, [.type (.ptr (.param 0))]⟩

example : moreSpecializedPartial psX1 primaryX := by decide

/-- `#2` (`X<T>` with `C T`) has equivalent template arguments but is more
constrained; both are more specialized than the primary template, so the
selection uses `#2` when its constraints are satisfied. -/
example : !(moreSpecializedPartial psX2 primaryX) && !(moreSpecializedPartial primaryX psX2) := by decide

/-- [temp.spec.partial.general]/9: the partial specialization shall be more specialized
than the primary template ([temp.spec.partial.order]). -/
def PartialSpecialization.primaryPattern (ps : PartialSpecialization) : PartialSpecialization :=
  { ps with head := ⟨ps.head.params, none⟩, args := ps.head.params.zipIdx.map (fun (p, i) => p.argument i) }

/-- [temp.spec.partial.general]/9: the partial specialization shall be more specialized
than the primary template ([temp.spec.partial.order]). -/
def moreSpecializedThanPrimaryRequirement (ps : PartialSpecialization) : Requirement :=
  ⟨moreSpecializedPartial ps ps.primaryPattern, .illFormed⟩

/-- `template<int I, int J, class T> class X`, `X<I, J, int>` (`#1`), `X<I, I, int>` (`#2`). -/
def headX : TemplateHead :=
  ⟨[.constant intT false false, .constant intT false false, .type_ none false false], none⟩
def psXa : PartialSpecialization := ⟨⟨40⟩, headX, [.constParam 0, .constParam 1, .type (.concrete intT)]⟩
def psXb : PartialSpecialization :=
  ⟨⟨40⟩, ⟨[.constant intT false false], none⟩, [.constParam 0, .constParam 0, .type (.concrete intT)]⟩

/-- [temp.spec.partial.order]/2: `#2` is more specialized than `#1`. -/
example : moreSpecializedPartial psXb psXa := by decide

/-- `template<auto v> class Y`, `Y<p>` with `auto* p` (`#3`), `Y<pp>` with `auto** pp` (`#4`). -/
def psY3 : PartialSpecialization := ⟨⟨50⟩, ⟨[.constant intT false false], none⟩, [.autoPtr 0 1]⟩
def psY4 : PartialSpecialization := ⟨⟨50⟩, ⟨[.constant intT false false], none⟩, [.autoPtr 0 2]⟩

/-- [temp.spec.partial.order]/2: `#4` is more specialized than `#3`. -/
example : moreSpecializedPartial psY4 psY3 := by decide

/-- The concept example: `#2` (`S<T>` with `D T`) is more specialized than `#1` (`S<T>` with
`C T`) because `B` is more constrained than `A` — `D` subsumes `C` and `C` does not
subsume `D`. -/
def conceptC : Constraint := .atom "C" "t"
def conceptD : Constraint := .and_ (.atom "C" "t") (.atom "f" "t")

example : conceptD.subsumes conceptC && !conceptC.subsumes conceptD := by decide

/-- [temp.spec.partial.order]/2: a partial specialization with a subsuming constraint is
more constrained. -/
def moreConstrainedBySubsumption (a b : Constraint) : Bool := a.subsumes b && !b.subsumes a

example : moreConstrainedBySubsumption conceptD conceptC := by decide

/-! ## [temp.spec.partial.member] Members of class template partial specializations -/

/-- A member of a class template partial specialization, identified by the partial
specialization and the member name. -/
structure PartialMember where
  /-- The partial specialization. -/
  ps : PartialSpecialization
  /-- The member name. -/
  name : String
  /-- Whether the member is defined. -/
  defined : Bool := false
  deriving DecidableEq, Inhabited

/-- [temp.spec.partial.member]/1: the members of a class template partial
specialization are unrelated to the members of the primary template; a member of a
partial specialization that is used in a way that requires a definition shall be
defined, and the definitions of members of the primary template are never used as
definitions for members of a class template partial specialization. -/
def memberDefinitionRequirement (use : PartialMember) (primaryDefinition : Option String) : Requirement :=
  ⟨!use.defined ∨ primaryDefinition.isNone, .illFormedNDR⟩
where
  /-- Whether a use requires a definition. -/
  PartialMember.requiresDefinition (_ : PartialMember) : Bool := true

/-- The definition of `A<T,I>::f()` in the primary template is not used for
`A<T,2>::f()`. -/
example : (memberDefinitionRequirement ⟨psA4, "f", true⟩ (some "A<T,I>::f")).holds = false := by
  unfold memberDefinitionRequirement
  decide

/-- `template<class T> struct A<T,2> { void f(); };` followed by `template<class T>
void A<T,2>::f() { }` defines the member of the partial specialization. -/
example : (memberDefinitionRequirement ⟨psA4, "f", true⟩ none).holds := by
  unfold memberDefinitionRequirement
  decide

/-- [temp.spec.partial.member]/1: an explicit specialization of a member of a class
template partial specialization is declared in the same way as an explicit
specialization of a member of the primary template. -/
def explicitMemberSpecialization (_m : PartialMember) (declaredLikePrimary : Bool) : Requirement :=
  ⟨declaredLikePrimary, .illFormed⟩

/-- `template<> void A<int,2>::f() { }` is an explicit specialization of a member of the
partial specialization `A<T,2>`. -/
example : (explicitMemberSpecialization ⟨psA4, "f", true⟩ true).holds := by
  unfold explicitMemberSpecialization
  decide

/-- A member template of a class template, possibly partially specialized, together with
its partial specializations. -/
structure MemberTemplate where
  /-- The enclosing class template. -/
  enclosing : EntityId
  /-- The member template name. -/
  name : String
  /-- The primary member template's `template-head`. -/
  head : TemplateHead
  /-- The partial specializations of the member template. -/
  partials : List PartialSpecialization
  deriving DecidableEq, Inhabited

/-- Which member template of a specialization is used: the primary, a partial
specialization, or an explicit specialization. -/
inductive MemberTemplateUse where
  /-- The primary member template. -/
  | primary
  /-- A partial specialization. -/
  | partial_ (ps : PartialSpecialization)
  /-- An explicit specialization of the primary member template. -/
  | explicitPrimary
  deriving DecidableEq, Inhabited

/-- [temp.spec.partial.member]/2: if the primary member template is explicitly
specialized for a given specialization of the enclosing class template, the partial
specializations of the member template are ignored for this specialization. -/
def selectMemberTemplate (primaryExplicitlySpecialized : Bool) (matching : List PartialSpecialization) :
    MemberTemplateUse :=
  if primaryExplicitlySpecialized then .explicitPrimary
  else match matching with
    | [] => .primary
    | ps :: _ => .partial_ ps

/-- `template<> template<class T2> struct A<short>::B {};`: `A<short>::B<int*>` uses `#3`,
not the partial specialization `#2`. -/
example : selectMemberTemplate true [psA2] = .explicitPrimary := by decide

/-- [temp.spec.partial.member]/2: member template partial specializations are member
templates of the enclosing class template: if the enclosing class template is
instantiated, a declaration for every member template partial specialization is also
instantiated as part of creating the members of the class template specialization. -/
def instantiatedMembers (m : MemberTemplate) : List PartialSpecialization :=
  m.partials.filter (fun _ => true)

/-- If a partial specialization of the member template is explicitly specialized for a
given specialization of the enclosing class template, the primary member template and its
other partial specializations are still considered. -/
def selectMemberTemplatePartialExplicit (partialExplicit : Bool) (matching : List PartialSpecialization) :
    MemberTemplateUse :=
  if partialExplicit then .primary
  else selectMemberTemplate false matching

/-- `A<char>::B<int*>` uses `#2` (no explicit specialization for `A<char>`). -/
example : selectMemberTemplatePartialExplicit false [psA2] = .partial_ psA2 := by decide

/-- `A<char>::B<int>` uses `#1`, the primary member template. -/
example : selectMemberTemplatePartialExplicit false [] = .primary := by decide

end CppStd.Templates.Part02
