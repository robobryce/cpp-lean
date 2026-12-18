import CppStd.Templates.Part04.InstPoint
import CppStd.Templates.Part04.ExplicitSpec

/-!
# [temp.expl.spec]/3 and /8: the scope of an explicit specialization, and the placement of explicit specialization declarations
-/

namespace CppStd.Templates.Part04

/-! ## /3: the scopes in which the corresponding primary template may be defined -/

/-- [temp.expl.spec]/3: whether the primary template is a member template
of a class or class template. -/
def Templated.isMemberTemplate : Templated → Bool
  | .memberTemplate _ => true
  | _ => false

/-- [temp.expl.spec]/3: whether the primary template is a member of a class
template or a member template, i.e. has an owner class. -/
def Templated.hasOwner : Templated → Bool
  | .template _ => false
  | _ => true

/-- [temp.expl.spec]/3 with [temp.pre]/4, [temp.mem]/1, /2 and [class.mem]/9:
the scopes in which the primary template corresponding to an explicit
specialization may be defined. The primary template of kind `t` is declared
in the namespace `ns`; `owner` is the class of which it is a member or a
member template, if any. A member may be defined inside its class or, as a
redeclaration outside the class, in the namespace enclosing it ([class.mem]/9,
[temp.mem]/1); a *template-declaration* can appear only as a namespace scope
or class scope declaration ([temp.pre]/4), never at block scope.
`ownerIsLocal` tells whether the owner is a local class of non-closure type:
such a class has no member templates ([temp.mem]/2), and nothing of it is
visible at namespace scope. -/
def primaryTemplateDefinable (t : Templated) (ns : EntityId) (owner : Option EntityId)
    (ownerIsLocal : Bool) : DeclScope → Bool
  | .namespace_ n => n == ns && !(t.isMemberTemplate && ownerIsLocal)
  | .class_ c => owner == some c && !(t.isMemberTemplate && ownerIsLocal)
  | .block => false

/-- [temp.expl.spec]/3: the primary-template scopes determined by
`primaryTemplateDefinable` are a valid instance of the parameter: a template
is never defined at block scope. -/
def primaryTemplateScopes (t : Templated) (ns : EntityId) (owner : Option EntityId)
    (ownerIsLocal : Bool) : PrimaryTemplateScopes where
  mayBeDefinedIn := primaryTemplateDefinable t ns owner ownerIsLocal
  not_block := rfl

/-- [temp.expl.spec]/3: the conformance of the scope of an explicit
specialization is decided exactly by whether the primary template may be
defined there. -/
theorem explicitSpecScopeConformance_primary (t : Templated) (ns : EntityId)
    (owner : Option EntityId) (l : Bool) (s : DeclScope) :
    explicitSpecScopeConformance (primaryTemplateScopes t ns owner l) s
      = diagnosable (primaryTemplateDefinable t ns owner l s) := rfl

/-- [temp.expl.spec]/3, [class.mem]/9, [temp.mem]/1: a member of a class
template, or a member template, may be explicitly specialized in the scope
of its class — unless it is a member template of a local class of non-closure
type ([temp.mem]/2) — or in the namespace enclosing the class; nowhere else. -/
theorem explicitSpec_memberScope_iff (t : Templated) (ns c : EntityId) (l : Bool)
    (ht : t.hasOwner = true) :
    ∀ s, primaryTemplateDefinable t ns (some c) l s = true ↔
      (s = .namespace_ ns ∨ s = .class_ c) ∧ !(t.isMemberTemplate && l) := by
  cases t with
  | template k => simp [Templated.hasOwner] at ht
  | memberOfClassTemplate k =>
    intro s
    cases s <;> simp [primaryTemplateDefinable, Templated.isMemberTemplate] <;>
      (try exact ⟨Eq.symm, Eq.symm⟩) <;> (intro _; exact ⟨Eq.symm, Eq.symm⟩)
  | memberTemplate k =>
    intro s
    cases s <;> simp [primaryTemplateDefinable, Templated.isMemberTemplate] <;>
      (try exact ⟨Eq.symm, Eq.symm⟩) <;> (intro _; exact ⟨Eq.symm, Eq.symm⟩)

/-- [temp.expl.spec]/3, [temp.pre]/4: a function, class or variable template
declared at namespace scope may be explicitly specialized in that namespace
scope only: not in a class scope, not at block scope, not in another
namespace. -/
theorem explicitSpec_namespaceTemplateScope (k : TemplateKind) (ns : EntityId) (s : DeclScope) :
    primaryTemplateDefinable (.template k) ns none false s = true ↔ s = .namespace_ ns := by
  cases s <;> simp [primaryTemplateDefinable]

/-- [temp.expl.spec]/3 with [temp.mem]/2: a local class of non-closure type
has no member templates, so there is no scope in which the primary template
of an explicit specialization of a member template of such a class may be
defined. -/
theorem explicitSpec_memberTemplateOfLocalClass (k : MemberTemplateKind) (ns c : EntityId) :
    ∀ s, primaryTemplateDefinable (.memberTemplate k) ns (some c) true s = false := by
  intro s
  cases s <;> simp [primaryTemplateDefinable, Templated.isMemberTemplate]

/-- [temp.expl.spec]/3 with [temp.mem]/2: the explicit specialization of a
member template of a non-closure local class is ill-formed wherever it is
declared. -/
theorem explicitSpec_memberTemplateOfLocalClass_illFormed (k : MemberTemplateKind)
    (ns c : EntityId) (s : DeclScope) :
    explicitSpecScopeConformance (primaryTemplateScopes (.memberTemplate k) ns (some c) true) s
      = .illFormed := by
  simp [explicitSpecScopeConformance, diagnosable, primaryTemplateScopes,
    explicitSpec_memberTemplateOfLocalClass]

/-- [temp.expl.spec]/3 examples: `template<> void A<int>::f(int);` and
`template<> template<class U> void A<int>::g(U);` at namespace scope are
fine; inside a function body (block scope) they are ill-formed; a
specialization of a namespace-scope template `sort` declared in a class is
ill-formed. -/
example :
    primaryTemplateDefinable (.memberOfClassTemplate .function) ⟨1⟩ (some ⟨2⟩) false
        (.namespace_ ⟨1⟩) = true ∧
    primaryTemplateDefinable (.memberTemplate .function) ⟨1⟩ (some ⟨2⟩) false (.class_ ⟨2⟩) = true ∧
    primaryTemplateDefinable (.memberOfClassTemplate .function) ⟨1⟩ (some ⟨2⟩) false .block = false ∧
    primaryTemplateDefinable (.template .function) ⟨1⟩ none false (.namespace_ ⟨1⟩) = true ∧
    primaryTemplateDefinable (.template .function) ⟨1⟩ none false (.class_ ⟨3⟩) = false ∧
    primaryTemplateDefinable (.template .function) ⟨1⟩ none false (.namespace_ ⟨4⟩) = false := by
  decide

/-! ## /8: the kinds of declaration whose placement matters -/

/-- [temp.expl.spec]/8: the kinds of entity whose explicit specialization
declarations the paragraph lists: the placement of their declarations, in
relation to their points of instantiation in the translation unit, can affect
whether a program is well-formed. -/
inductive PlacementKind where
  /-- function templates -/
  | functionTemplate
  /-- class templates -/
  | classTemplate
  /-- variable templates -/
  | variableTemplate
  /-- member functions of class templates -/
  | memberFunctionOfClassTemplate
  /-- static data members of class templates -/
  | staticDataMemberOfClassTemplate
  /-- member classes of class templates -/
  | memberClassOfClassTemplate
  /-- member enumerations of class templates -/
  | memberEnumerationOfClassTemplate
  /-- member class templates of class templates -/
  | memberClassTemplateOfClassTemplate
  /-- member function templates of class templates -/
  | memberFunctionTemplateOfClassTemplate
  /-- static data member templates of class templates -/
  | staticDataMemberTemplateOfClassTemplate
  /-- member functions of member templates of class templates -/
  | memberFunctionOfMemberTemplateOfClassTemplate
  /-- member functions of member templates of non-template classes -/
  | memberFunctionOfMemberTemplateOfClass
  /-- static data member templates of non-template classes -/
  | staticDataMemberTemplateOfClass
  /-- member function templates of member classes of class templates -/
  | memberFunctionTemplateOfMemberClassOfClassTemplate
  deriving Repr, DecidableEq, Inhabited

/-- The fourteen listed kinds. -/
def PlacementKind.all : List PlacementKind :=
  [.functionTemplate, .classTemplate, .variableTemplate, .memberFunctionOfClassTemplate,
    .staticDataMemberOfClassTemplate, .memberClassOfClassTemplate,
    .memberEnumerationOfClassTemplate, .memberClassTemplateOfClassTemplate,
    .memberFunctionTemplateOfClassTemplate, .staticDataMemberTemplateOfClassTemplate,
    .memberFunctionOfMemberTemplateOfClassTemplate, .memberFunctionOfMemberTemplateOfClass,
    .staticDataMemberTemplateOfClass, .memberFunctionTemplateOfMemberClassOfClassTemplate]

/-- Every kind is listed. -/
theorem PlacementKind.mem_all (k : PlacementKind) : k ∈ PlacementKind.all := by
  cases k <;> decide

/-- [temp.expl.spec]/8: the paragraph lists fourteen kinds (the list ends
with "etc."). -/
theorem PlacementKind.all_length : PlacementKind.all.length = 14 := rfl

/-- [temp.expl.spec]/8: the listed kinds are distinct. -/
theorem PlacementKind.nodup_all : PlacementKind.all.Nodup := by decide

/-- [temp.expl.spec]/8: the kinds of template whose partial specialization
declarations the paragraph lists. -/
inductive PartialSpecPlacementKind where
  /-- class templates -/
  | classTemplate
  /-- variable templates -/
  | variableTemplate
  /-- member class templates of non-template classes -/
  | memberClassTemplateOfClass
  /-- static data member templates of non-template classes -/
  | staticDataMemberTemplateOfClass
  /-- member class templates of class templates -/
  | memberClassTemplateOfClassTemplate
  deriving Repr, DecidableEq, Inhabited

/-- The five listed kinds. -/
def PartialSpecPlacementKind.all : List PartialSpecPlacementKind :=
  [.classTemplate, .variableTemplate, .memberClassTemplateOfClass,
    .staticDataMemberTemplateOfClass, .memberClassTemplateOfClassTemplate]

/-- Every kind is listed. -/
theorem PartialSpecPlacementKind.mem_all (k : PartialSpecPlacementKind) :
    k ∈ PartialSpecPlacementKind.all := by
  cases k <;> decide

/-- [temp.expl.spec]/8: five kinds of partial specialization are listed. -/
theorem PartialSpecPlacementKind.all_length : PartialSpecPlacementKind.all.length = 5 := rfl

/-- [temp.expl.spec]/8: the listed kinds are distinct. -/
theorem PartialSpecPlacementKind.nodup_all : PartialSpecPlacementKind.all.Nodup := by
  decide

/-- [temp.expl.spec]/8: the rules "above" whose outcome depends on the
relative position of an explicit specialization declaration and the uses
and other declarations of the specialization in the translation unit. -/
inductive PlacementRule where
  /-- [temp.spec.general]/5: an explicit specialization declaration and an
  explicit instantiation of the same specialization shall not both appear
  unless the specialization declaration is reachable from the explicit
  instantiation. -/
  | reachableFromExplicitInstantiation
  /-- [temp.expl.spec]/4: a declaration of the template being explicitly
  specialized shall be reachable from the declaration of the explicit
  specialization. -/
  | templateDeclarationReachable
  /-- [temp.expl.spec]/7: a declaration of the specialization shall be
  reachable from every use of the specialization that would cause an implicit
  instantiation to take place, in every translation unit in which such a use
  occurs. -/
  | declaredBeforeEveryUse
  deriving Repr, DecidableEq, Inhabited

/-- [temp.expl.spec]/8: for the explicit specialization declarations of every
listed kind, the same three rules of the preceding paragraphs are what makes
placement matter. -/
def placementRules : List PlacementRule :=
  [.reachableFromExplicitInstantiation, .templateDeclarationReachable, .declaredBeforeEveryUse]

/-- [temp.expl.spec]/8: every listed kind of explicit specialization is subject
to each of the three rules. -/
theorem placementRules_mem (r : PlacementRule) : r ∈ placementRules := by
  cases r <;> decide

/-- [temp.expl.spec]/4, /8: with the reachability of a program without
modules, the rule of /4 holds exactly when some declaration of the primary
template (or some definition of the enclosing class) precedes the explicit
specialization in its translation unit — a condition on relative positions
alone. -/
theorem explicitSpecReachOK_textual (target : Templated) (s : SpecSurroundings) :
    explicitSpecReachOK .textual target s =
      (match target with
      | .template _ => s.templateDeclarations
      | _ => s.classDefinitions).any fun d => d.tu == s.at_.tu && decide (d.pos < s.at_.pos) := by
  cases target <;> simp [explicitSpecReachOK, Reachability.textual]

/-- [temp.spec.general]/5, [temp.expl.spec]/8: with the reachability of a
program without modules, the pairs (explicit instantiation, declaration of
an explicit specialization) violating [temp.spec.general]/5 are exactly those
whose positions are in the wrong order: the explicit specialization declared
after the explicit instantiation, or in another translation unit. -/
theorem unreachableSpecPairs_textual (occs : Occurrences) (s : SpecId) :
    unreachableSpecPairs .textual occs s =
      ((occsOf occs s OccKind.isExplicitInst).flatMap fun i =>
        (occsOf occs s OccKind.isExplicitSpec).map fun d => (i, d)).filter
        fun (i, d) => !(d.loc.tu == i.loc.tu && decide (d.loc.pos < i.loc.pos)) := by
  simp [unreachableSpecPairs, Reachability.textual]

/-- [temp.expl.spec]/8 example: `template<> class X<int> { };` before any
declaration of `X` violates /4 by position alone; after `template<class T>
class X;` it does not, whatever else the program contains. -/
example :
    explicitSpecReachOK .textual (.template .class_) { at_ := ⟨0, 1⟩ } = false ∧
    explicitSpecReachOK .textual (.template .class_) { templateDeclarations := [⟨0, 0⟩], at_ := ⟨0, 1⟩ }
      = true ∧
    explicitSpecReachOK .textual (.template .class_) { templateDeclarations := [⟨1, 0⟩], at_ := ⟨0, 1⟩ }
      = false := by decide

/-! ## /8: relative positioning of declarations and points of instantiation -/

/-- [temp.expl.spec]/7, /8: the occurrences of one specialization `s` in a
program as /8 considers them: the uses of `s`, each of which would cause an
implicit instantiation to take place, and an explicit specialization of `s`
declared (as a definition) at `d`. -/
def placedOccurrences (s : SpecId) (uses : List Loc) (d : Loc) : Occurrences :=
  uses.map (fun u => ⟨s, .implicitUse, u⟩) ++ [⟨s, .explicitSpec true, d⟩]

/-- The largest position among a list of points (`0` if there are none). -/
def maxPos : List Loc → Nat
  | [] => 0
  | l :: ls => max l.pos (maxPos ls)

/-- Every point of the list is at or before `maxPos`. -/
theorem le_maxPos : ∀ (l : List Loc), ∀ x ∈ l, x.pos ≤ maxPos l := by
  intro l
  induction l with
  | nil => intro x h; cases h
  | cons a ls ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x h) (Nat.le_max_right _ _)

/-- [temp.expl.spec]/8: the largest position among the uses of the
specialization in translation unit `k` (`0` if there are none). -/
def maxUsePos (uses : List Loc) (k : Nat) : Nat := maxPos (uses.filter (·.tu == k))

/-- Every use in translation unit `k` is at or before `maxUsePos`. -/
theorem le_maxUsePos (uses : List Loc) (k : Nat) (u : Loc) (h : u ∈ uses) (hk : u.tu = k) :
    u.pos ≤ maxUsePos uses k :=
  le_maxPos _ u (List.mem_filter.mpr ⟨h, by simp [hk]⟩)

/-- [temp.expl.spec]/8: the occurrences of `s` that satisfy `p`: the
uses if `p` accepts `implicitUse`, the explicit specialization declaration
if `p` accepts it. -/
theorem occsOf_placed (s : SpecId) (uses : List Loc) (d : Loc) (p : OccKind → Bool) :
    occsOf (placedOccurrences s uses d) s p =
      (if p .implicitUse then uses.map (fun u => ⟨s, .implicitUse, u⟩) else []) ++
        (if p (.explicitSpec true) then [⟨s, .explicitSpec true, d⟩] else []) := by
  by_cases h1 : p .implicitUse = true <;> by_cases h2 : p (.explicitSpec true) = true <;>
    simp [occsOf, placedOccurrences, h1, h2]

/-- [temp.expl.spec]/8: the explicit specialization declarations of `s`. -/
theorem occsOf_placed_spec (s : SpecId) (uses : List Loc) (d : Loc) :
    occsOf (placedOccurrences s uses d) s OccKind.isExplicitSpec = [⟨s, .explicitSpec true, d⟩] := by
  simp [occsOf_placed, OccKind.isExplicitSpec]

/-- [temp.expl.spec]/8: the uses of `s` that would cause an implicit
instantiation to take place. -/
theorem occsOf_placed_use (s : SpecId) (uses : List Loc) (d : Loc) :
    occsOf (placedOccurrences s uses d) s (· == .implicitUse) =
      uses.map (fun u => ⟨s, .implicitUse, u⟩) := by
  simp [occsOf_placed]

/-- [temp.expl.spec]/7: the program provides a definition for the explicit
specialization. -/
theorem specDefinitionProvided_placed (s : SpecId) (uses : List Loc) (d : Loc) :
    specDefinitionProvided (placedOccurrences s uses d) s = true := by
  simp [specDefinitionProvided, occsOf_placed]

/-- [temp.expl.spec]/7: the declaration of the explicit specialization at `d`
is reachable from every use exactly when every use is in the same translation
unit, after the declaration. -/
theorem specDeclaredBeforeUses_placed (s : SpecId) (uses : List Loc) (d : Loc) :
    specDeclaredBeforeUses .textual (placedOccurrences s uses d) s =
      uses.all (fun u => d.tu == u.tu && decide (d.pos < u.pos)) := by
  simp only [specDeclaredBeforeUses, occsOf_placed_spec, occsOf_placed_use, Reachability.textual,
    List.any_cons, List.any_nil, List.isEmpty_cons, Bool.false_or, Bool.or_false, List.all_map,
    Function.comp_def]

/-- [temp.expl.spec]/7, /8: with the explicit specialization defined at `d`,
the program is well-formed exactly when every use that would cause an implicit
instantiation is preceded, in its own translation unit, by the declaration.
It is the position of the declaration relative to the uses — and so to their
points of instantiation, which for functions follow the referring declaration
([temp.point]/1) — that decides; the rule of /7 is not affected by the
definition being present. -/
theorem placedStatus_iff (s : SpecId) (uses : List Loc) (d : Loc) :
    explicitSpecUseConformance .textual (placedOccurrences s uses d) s false = .wellFormed ↔
      ∀ u ∈ uses, d.tu = u.tu ∧ d.pos < u.pos := by
  simp only [explicitSpecUseConformance, specDefinitionOK, occsOf_placed_spec,
    specDefinitionProvided_placed, List.isEmpty_cons, Bool.false_or, Bool.true_or, Bool.and_true,
    specDeclaredBeforeUses_placed]
  split
  · rename_i h
    rw [List.all_eq_true] at h
    simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ u hu => h u hu, fun _ => rfl⟩
  · simp_all

/-- [temp.expl.spec]/7: with the definition present, the status is never
diagnosably ill-formed: a violation of /7 is ill-formed, no diagnostic
required. -/
theorem placedStatus_ne_illFormed' (s : SpecId) (uses : List Loc) (d : Loc) (v : Bool) :
    explicitSpecUseConformance .textual (placedOccurrences s uses d) s v ≠ .illFormed := by
  simp only [explicitSpecUseConformance]
  split <;> simp

/-- [temp.expl.spec]/7, /8: the status of the program with respect to the
explicit specialization `⟨⟨0⟩, []⟩`, defined at `d`, given its uses. -/
def placedStatus (uses : List Loc) (d : Loc) : Conformance :=
  explicitSpecUseConformance .textual (placedOccurrences ⟨⟨0⟩, []⟩ uses d) ⟨⟨0⟩, []⟩ false

/-- [temp.expl.spec]/7, /8: the status is well-formed exactly when every use
is preceded, in its own translation unit, by the declaration. -/
theorem placedStatus_wellFormed_iff (uses : List Loc) (d : Loc) :
    placedStatus uses d = .wellFormed ↔ ∀ u ∈ uses, d.tu = u.tu ∧ d.pos < u.pos :=
  placedStatus_iff _ uses d

/-- [temp.expl.spec]/7: the status is never diagnosably ill-formed: a
violation of /7 is ill-formed, no diagnostic required. -/
theorem placedStatus_ne_illFormed (uses : List Loc) (d : Loc) : placedStatus uses d ≠ .illFormed :=
  placedStatus_ne_illFormed' ⟨⟨0⟩, []⟩ uses d false

/-- [temp.expl.spec]/7, /8: if some use is not preceded by the declaration
(in its own translation unit), the program is ill-formed, no diagnostic
required — whether because the declaration follows the use or because it is
in another translation unit. -/
theorem placedStatus_illFormedNDR_of_use (uses : List Loc) (d : Loc) (u : Loc) (hu : u ∈ uses)
    (h : ¬ (d.tu = u.tu ∧ d.pos < u.pos)) : placedStatus uses d = .illFormedNDR := by
  have hwf : placedStatus uses d ≠ .wellFormed := by
    intro hw
    rw [placedStatus_wellFormed_iff] at hw
    exact h (hw u hu)
  cases hc : placedStatus uses d with
  | wellFormed => exact absurd hc hwf
  | illFormed => exact absurd hc (placedStatus_ne_illFormed uses d)
  | illFormedNDR => rfl

/-- [temp.expl.spec]/7, /8: an explicit specialization declared after a use
in the same translation unit makes the program ill-formed, no diagnostic
required, even if the specialization is defined and the declaration precedes
the point of instantiation of the use. -/
theorem placedAfterUse_illFormedNDR (uses : List Loc) (d : Loc) (u : Loc) (hu : u ∈ uses)
    (hpos : ¬ d.pos < u.pos) : placedStatus uses d = .illFormedNDR :=
  placedStatus_illFormedNDR_of_use uses d u hu (fun h => hpos h.2)

/-- [temp.expl.spec]/8: whether the placement, in translation unit `k`, of
the declaration of an explicit specialization can affect whether the program
is well-formed: the status with the declaration at the start of the
translation unit differs from the status with it after the last use in that
translation unit. -/
def placementAffects (uses : List Loc) (k : Nat) : Bool :=
  decide (placedStatus uses ⟨k, 0⟩ ≠ placedStatus uses ⟨k, maxUsePos uses k + 1⟩)

/-- [temp.expl.spec]/8: a declaration placed after the last use in
translation unit `k` never makes the program well-formed when there is a
use: not for a use in `k` (it is after the use) nor for a use in another
translation unit (it is not reachable from there). -/
theorem placedStatus_afterLastUse_ne (uses : List Loc) (k : Nat) (u : Loc) (hu : u ∈ uses) :
    placedStatus uses ⟨k, maxUsePos uses k + 1⟩ ≠ .wellFormed := by
  intro hw
  rw [placedStatus_wellFormed_iff] at hw
  obtain ⟨h1, h2⟩ := hw u hu
  by_cases hk : u.tu = k
  · have := le_maxUsePos uses k u hu hk
    simp only [Loc.tu, Loc.pos] at h1 h2
    omega
  · simp only [Loc.tu] at h1
    exact absurd h1.symm hk

/-- [temp.expl.spec]/8: the placement of the declaration in translation unit
`k` can affect whether the program is well-formed exactly when there is a use,
and every use lies in translation unit `k`, after its first position: then a
declaration at the start of the translation unit makes the program well-formed,
and one after the last use makes it ill-formed, no diagnostic required. A
use in another translation unit, or at the first position of `k`, makes the
program ill-formed, no diagnostic required, wherever in `k` the declaration is
placed. -/
theorem placementAffects_iff (uses : List Loc) (k : Nat) :
    placementAffects uses k = true ↔
      uses ≠ [] ∧ ∀ u ∈ uses, u.tu = k ∧ 0 < u.pos := by
  simp only [placementAffects, decide_eq_true_eq, ne_eq]
  have hXcases : placedStatus uses ⟨k, 0⟩ = .wellFormed ∨
      placedStatus uses ⟨k, 0⟩ = .illFormedNDR := by
    cases h : placedStatus uses ⟨k, 0⟩ with
    | wellFormed => exact Or.inl rfl
    | illFormed => exact absurd h (placedStatus_ne_illFormed uses ⟨k, 0⟩)
    | illFormedNDR => exact Or.inr rfl
  by_cases hlast : ∃ u ∈ uses, u.tu = k
  · obtain ⟨u, hu, hk⟩ := hlast
    have h2 : placedStatus uses ⟨k, maxUsePos uses k + 1⟩ = .illFormedNDR :=
      placedStatus_illFormedNDR_of_use uses _ u hu (fun h => by
        have := le_maxUsePos uses k u hu hk
        simp only [Loc.tu, Loc.pos] at h
        omega)
    rcases hXcases with hX | hX
    · rw [hX, h2]
      have hne : ¬ (Conformance.wellFormed : Conformance) = .illFormedNDR := by decide
      simp only [hne]
      constructor
      · intro _
        refine ⟨fun h => ?_, fun u' hu' => ?_⟩
        · rw [h] at hu
          cases hu
        · exact ⟨((placedStatus_wellFormed_iff uses ⟨k, 0⟩).1 hX u' hu').1.symm,
            ((placedStatus_wellFormed_iff uses ⟨k, 0⟩).1 hX u' hu').2⟩
      · intro _ h
        exact h
    · rw [hX, h2]
      simp only [not_true_eq_false, false_iff]
      intro hconcl
      obtain ⟨_, hall⟩ := hconcl
      rw [(placedStatus_wellFormed_iff uses ⟨k, 0⟩).2 (fun u' hu' =>
        ⟨(hall u' hu').1.symm, (hall u' hu').2⟩)] at hX
      exact absurd hX (by decide)
  · rw [not_exists] at hlast
    have hsame : placedStatus uses ⟨k, 0⟩ = placedStatus uses ⟨k, maxUsePos uses k + 1⟩ := by
      cases huses : uses with
      | nil =>
        have hvac (d : Loc) : ∀ u ∈ ([] : List Loc), d.tu = u.tu ∧ d.pos < u.pos := by
          intro u hu
          cases hu
        exact (placedStatus_wellFormed_iff [] ⟨k, 0⟩).2 (hvac _) |>.trans
          ((placedStatus_wellFormed_iff [] ⟨k, maxUsePos [] k + 1⟩).2 (hvac ⟨k, maxUsePos [] k + 1⟩)).symm
      | cons u us =>
        rw [huses] at hlast
        have hnot : ¬u.tu = k := by
          intro hk
          exact hlast u ⟨List.mem_cons_self, hk⟩
        have hmem : u ∈ uses := by rw [huses]; exact List.mem_cons_self
        have hY := placedStatus_illFormedNDR_of_use uses ⟨k, maxUsePos uses k + 1⟩ u hmem
          (fun h => hnot h.1.symm)
        have hX := placedStatus_illFormedNDR_of_use uses ⟨k, 0⟩ u hmem
          (fun h => hnot h.1.symm)
        rw [← huses]
        exact hX.trans hY.symm
    rw [hsame]
    constructor
    · intro h
      exact (h rfl).elim
    · intro hconcl
      cases huses : uses with
      | nil => exact (hconcl.1 huses).elim
      | cons u us =>
        have hmem : u ∈ uses := by rw [huses]; exact List.mem_cons_self
        exact (hlast u ⟨hmem, (hconcl.2 u hmem).1⟩).elim

/-- [temp.expl.spec]/8 example: a specialization used at position 3 of
translation unit 0: the declaration at the start of the translation unit makes
the program well-formed; one after the use is ill-formed, no diagnostic
required; so its placement can affect whether the program is well-formed. -/
example : placementAffects [⟨0, 3⟩] 0 = true ∧
    placedStatus [⟨0, 3⟩] ⟨0, 0⟩ = .wellFormed ∧
    placedStatus [⟨0, 3⟩] ⟨0, 4⟩ = .illFormedNDR := by decide

/-- [temp.expl.spec]/8 example: with no use in translation unit 0 — there
are none at all, or all uses are in translation unit 1 — the placement of the
declaration in translation unit 0 cannot make the program well-formed, and
does not affect its status. -/
example : placementAffects [] 0 = false ∧ placementAffects [⟨1, 3⟩] 0 = false ∧
    placedStatus [⟨1, 3⟩] ⟨0, 0⟩ = .illFormedNDR := by decide

/-- [temp.expl.spec]/8 with [temp.point]/1: for a member function of a
class template used by a namespace scope declaration at `d`, the point of
instantiation determined by the use follows `d`, and the end of the
translation unit is also a point of instantiation; an explicit
specialization declared between the use and either point of instantiation is
nevertheless too late ([temp.expl.spec]/7). -/
example : pointsOfInstantiation .functionLike (.referringDeclaration ⟨0, 3⟩) false =
      [.afterReferringDeclaration, .afterDeclarationSeq] ∧
    placedStatus [⟨0, 3⟩] ⟨0, 5⟩ = .illFormedNDR := by decide

end CppStd.Templates.Part04
