import CppStd.Modules.Part01.Unit

/-!
# [module.interface] Export declaration
-/

namespace CppStd.Modules.Part01

/-- `export-declaration` ([module.interface]):
`export name-declaration | export { opt(declaration-seq) } |
export-keyword module-import-declaration`. -/
inductive ExportDeclaration where
  /-- `export name-declaration`. -/
  | declaration (d : Declaration)
  /-- `export { declaration-seq }`. -/
  | block (ds : List Declaration)
  /-- `export-keyword module-import-declaration`. -/
  | import (imp : ModuleImport)
  deriving Repr, DecidableEq, Inhabited

/-- The context of an export-declaration that its shall-rules refer to. -/
structure ExportContext where
  /-- Inhabits a namespace scope. -/
  inNamespaceScope : Bool := true
  /-- Appears in the purview of a module interface unit. -/
  inModuleInterfacePurview : Bool := false
  /-- Appears directly or indirectly within an unnamed namespace. -/
  inUnnamedNamespace : Bool := false
  /-- Appears within a private module fragment. -/
  inPrivateModuleFragment : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace ExportDeclaration

/-- The declarations whose declarative effects the export-declaration has
([module.interface]/1): its name-declaration or declaration-seq. -/
def declarations : ExportDeclaration → List Declaration
  | .declaration d => [d]
  | .block ds => ds
  | .import _ => []

/-- The module-import-declaration whose effects it has, if any. -/
def imports : ExportDeclaration → List ModuleImport
  | .import imp => [imp]
  | _ => []

/-- [module.interface]/1: the name-declaration shall not declare a partial
specialization ([temp.decls.general]). -/
def declaresPartialSpecialization : ExportDeclaration → Bool
  | .declaration d => d.isPartialSpecialization
  | _ => false

/-- [module.interface]/1: the declaration-seq shall not contain an
export-declaration or a module-import-declaration. -/
def blockContainsForbidden : ExportDeclaration → Bool
  | .block ds => ds.any fun d => d.withinExport || d.isModuleImport
  | _ => false

/-- The shall-rules of [module.interface]/1 on the placement and form of an
export-declaration, each as a Boolean. -/
def ruleBools (e : ExportDeclaration) (c : ExportContext) : List Bool :=
  [c.inNamespaceScope && c.inModuleInterfacePurview,
   !c.inUnnamedNamespace && !c.inPrivateModuleFragment,
   !e.declaresPartialSpecialization, !e.blockContainsForbidden]

/-- The same rules as requirements; a violation makes the program ill-formed. -/
def requirements (e : ExportDeclaration) (c : ExportContext) : List CppStd.Requirement :=
  (e.ruleBools c).map fun b => { holds := b = true, onViolation := .illFormed }

/-- Whether every shall-rule is satisfied, as a Boolean. -/
def satisfied (e : ExportDeclaration) (c : ExportContext) : Bool := (e.ruleBools c).all id

/-- Conformance of an export-declaration in a context. -/
def conformance (e : ExportDeclaration) (c : ExportContext) : CppStd.Conformance :=
  if e.satisfied c then .wellFormed else .illFormed

theorem List.all_holds_iff (bs : List Bool) :
    bs.all id = true ↔
      ∀ r ∈ bs.map (fun b : Bool => ({ holds := b = true, onViolation := CppStd.Conformance.illFormed } :
        CppStd.Requirement)), r.holds := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.all_cons, List.map_cons]
    simp only [List.forall_mem_cons]
    rw [Bool.and_eq_true, ih]
    exact Iff.rfl

theorem satisfied_iff (e : ExportDeclaration) (c : ExportContext) :
    e.satisfied c = true ↔ ∀ r ∈ e.requirements c, r.holds := by
  unfold satisfied requirements
  exact List.all_holds_iff _

end ExportDeclaration

/-- [module.interface]/1: an export-declaration does not establish a scope;
the declarations of its declaration-seq inhabit the scope of the enclosing
declaration-seq, recorded as their `inNamespaceScope`. -/
theorem ExportDeclaration.block_keepsScope (ds : List Declaration) (c : ExportContext)
    (h : c.inNamespaceScope = true)
    (hm : ∀ d ∈ ds, d.inNamespaceScope = c.inNamespaceScope) :
    ∀ d ∈ ds, d.inNamespaceScope = true := by
  intro d hd; rw [hm d hd, h]

/-! ## [module.interface]/2: exported declarations -/

/-- [module.interface]/2: a nested declaration is exported if declared within
an export-declaration and inhabiting a namespace scope, or (in a header unit)
if it introduces a name. -/
def NestedDecl.isExported (headerUnit : Bool) (n : NestedDecl) : Bool :=
  (n.withinExport && n.inNamespaceScope) || (headerUnit && n.introducesName)

/-- [module.interface]/2: a declaration is exported if it is declared within
an export-declaration and inhabits a namespace scope, or is a
namespace-definition that contains an exported declaration, or is a
declaration within a header unit that introduces at least one name. -/
def Declaration.isExported (headerUnit : Bool) (d : Declaration) : Bool :=
  (d.withinExport && d.inNamespaceScope) ||
  (d.isNamespaceDefinition && d.members.any (NestedDecl.isExported headerUnit)) ||
  (headerUnit && d.introducesName)

/-- Every declaration of a header unit that introduces a name is exported,
whatever else is true of it. -/
theorem Declaration.isExported_headerUnit {d : Declaration} (h : d.introducesName = true) :
    d.isExported true = true := by
  unfold Declaration.isExported
  simp [h]

/-- A namespace-definition containing an exported declaration is exported. -/
theorem Declaration.isExported_namespace {d : Declaration} (hns : d.isNamespaceDefinition = true)
    {n : NestedDecl} (hn : n ∈ d.members) (he : n.isExported headerUnit = true) :
    d.isExported headerUnit = true := by
  unfold Declaration.isExported
  simp [hns, List.any_eq_true.mpr ⟨n, hn, he⟩]

/-- Nothing is exported in a non-header context without being declared
within an export-declaration or being a namespace containing an exported
declaration. -/
theorem Declaration.isExported_iff {headerUnit : Bool} {d : Declaration}
    (hh : headerUnit = false) :
    d.isExported headerUnit = true ↔
      (d.withinExport && d.inNamespaceScope) = true ∨
      (d.isNamespaceDefinition && d.members.any (NestedDecl.isExported headerUnit)) = true := by
  unfold Declaration.isExported
  simp only [Bool.or_eq_true, Bool.and_eq_true, hh, Bool.false_and, Bool.false_eq_true, or_false]

namespace TranslationUnit

/-- Declarations of the unit that are exported ([module.interface]/2). -/
def exportedDeclarations (u : TranslationUnit) : List Declaration :=
  u.decls.filter fun d => d.isExported u.isHeaderUnit

end TranslationUnit

/-! ## [module.interface]/3, [module.interface]/4: linkage -/

/-- [module.interface]/3: an exported declaration not within a header unit
shall not declare a name with internal linkage. -/
def Declaration.exportLinkageHolds (headerUnit : Bool) (d : Declaration) : Prop :=
  ¬ (d.isExported headerUnit = true ∧ headerUnit = false ∧ d.nameLinkage = some .internal)

instance (h : Bool) (d : Declaration) : Decidable (d.exportLinkageHolds h) := by
  unfold Declaration.exportLinkageHolds; infer_instance

/-- The same as a requirement. -/
def Declaration.exportLinkageRule (headerUnit : Bool) (d : Declaration) : CppStd.Requirement :=
  { holds := d.exportLinkageHolds headerUnit, onViolation := .illFormed }

/-- An exported declaration that introduces no name obeys the linkage rule. -/
theorem Declaration.exportLinkageRule_noName {headerUnit : Bool} {d : Declaration}
    (h : d.nameLinkage = none) : d.exportLinkageHolds headerUnit := by
  unfold exportLinkageHolds
  rintro ⟨_, _, h3⟩; rw [h] at h3; cases h3

/-- In a header unit the linkage rule places no constraint. -/
theorem Declaration.exportLinkageRule_headerUnit {d : Declaration} (h : headerUnit = true) :
    (d.exportLinkageRule headerUnit).holds := by
  unfold exportLinkageRule; rintro ⟨_, h', _⟩; rw [h] at h'; exact absurd h' (by simp)

/-- Not being exported satisfies the linkage rule. -/
theorem Declaration.exportLinkageRule_notExported {headerUnit : Bool} {d : Declaration}
    (h : d.isExported headerUnit = false) : d.exportLinkageHolds headerUnit := by
  unfold exportLinkageHolds; rintro ⟨h', _, _⟩; rw [h] at h'; exact absurd h' (by simp)

/-- A using-declaration target that [module.interface]/5 permits: a type
alias or an entity introduced with a name having external linkage. -/
def UsingTarget.permitted (t : UsingTarget) : Bool :=
  match t with
  | .typeAlias => true
  | .entity .external => true
  | .entity _ => false

/-- [module.interface]/5: an exported `using-declaration` not within a header
unit shall name only type aliases and entities introduced with a name having
external linkage. -/
def Declaration.exportUsingHolds (headerUnit : Bool) (d : Declaration) : Prop :=
  ¬ (d.isExported headerUnit = true ∧ headerUnit = false ∧
      !(d.usingTargets.all UsingTarget.permitted) = true)

instance (h : Bool) (d : Declaration) : Decidable (d.exportUsingHolds h) := by
  unfold Declaration.exportUsingHolds; infer_instance

/-- The same as a requirement. -/
def Declaration.exportUsingRule (headerUnit : Bool) (d : Declaration) : CppStd.Requirement :=
  { holds := d.exportUsingHolds headerUnit, onViolation := .illFormed }

/-- The using-declaration rule is vacuous for declarations that are not
exported using-declarations. -/
theorem Declaration.exportUsingRule_notExported {headerUnit : Bool} {d : Declaration}
    (h : d.isExported headerUnit = false) : d.exportUsingHolds headerUnit := by
  unfold exportUsingHolds; rintro ⟨h', _, _⟩; rw [h] at h'; exact absurd h' (by simp)

/-- In a header unit the using-declaration rule places no constraint. -/
theorem Declaration.exportUsingRule_headerUnit {d : Declaration} (h : headerUnit = true) :
    (d.exportUsingRule headerUnit).holds := by
  unfold exportUsingRule; rintro ⟨_, h', _⟩; rw [h] at h'; exact absurd h' (by simp)

/-- A declaration introduces a name with external linkage, no linkage, or
internal linkage only in a header unit. -/
def Declaration.introducedNameLinkageOK (headerUnit : Bool) (d : Declaration) : Prop :=
  ∀ l, d.nameLinkage = some l →
    l = .none ∨ l = .external ∨ (headerUnit = true ∧ l = .internal)

/-- A declaration introducing no name satisfies the condition. -/
theorem Declaration.introducedNameLinkageOK_noName {headerUnit : Bool} {d : Declaration}
    (h : d.nameLinkage = none) : d.introducedNameLinkageOK headerUnit := by
  intro l hl; rw [h] at hl; cases hl

/-- [module.interface]/7 note: names introduced by exported declarations never
have module linkage; they have external linkage, no linkage, or (in header
units only) internal linkage. -/
def Program.exportedLinkageOK (p : Program) : Prop :=
  ∀ u ∈ p, ∀ d ∈ u.exportedDeclarations, d.introducedNameLinkageOK u.isHeaderUnit

/-- Exhaustive cases on a linkage. -/
theorem Linkage.cases (l : Linkage) :
    l = .none ∨ l = .internal ∨ l = .external ∨ l = .module := by
  cases l <;> simp

/-- [module.interface]/3 implies the linkage part of the note. -/
theorem exportedLinkageOK_of_rules (p : Program)
    (h : ∀ u ∈ p, ∀ d ∈ u.exportedDeclarations,
      d.exportLinkageHolds u.isHeaderUnit ∧ d.nameLinkage ≠ some .module) :
    p.exportedLinkageOK := by
  intro u hu d hd
  have h1 := (h u hu d hd).1
  have h2 := (h u hu d hd).2
  have hexp : d.isExported u.isHeaderUnit = true := (List.mem_filter.mp hd).2
  intro l hl'
  have hnm : l ≠ .module := fun e => h2 (by rw [hl', e])
  rcases Linkage.cases l with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · by_cases hl : u.isHeaderUnit = true
    · exact Or.inr (Or.inr ⟨hl, rfl⟩)
    · exact absurd hl' (fun e => h1 ⟨hexp, by simpa using hl, e⟩)
  · exact Or.inr (Or.inl rfl)
  · exact absurd rfl hnm

/-! ## [module.interface]/6: redeclaration -/

/-- [module.interface]/6: a redeclaration of an entity `X` is implicitly
exported if `X` was introduced by an exported declaration; otherwise it shall
not be exported unless it is a type alias, a namespace, or a namespace alias.
`intro` is the declaration that introduced `X`, `redecl` the redeclaration. -/
def Declaration.redeclarationHolds (headerUnit : Bool) (intro redecl : Declaration) : Prop :=
  ¬ (intro.isExported headerUnit = false ∧ redecl.isExported headerUnit = true ∧
    redecl.isAliasOrNamespace = false)

instance (h : Bool) (i r : Declaration) : Decidable (i.redeclarationHolds h r) := by
  unfold Declaration.redeclarationHolds; infer_instance

/-- The same as a requirement. -/
def Declaration.redeclarationRule (headerUnit : Bool) (intro redecl : Declaration) :
    CppStd.Requirement :=
  { holds := intro.redeclarationHolds headerUnit redecl, onViolation := .illFormed }

/-- [module.interface]/6: a redeclaration of an entity introduced by an
exported declaration is implicitly exported. -/
def Declaration.isImplicitlyExportedRedeclaration (headerUnit : Bool)
    (intro _redecl : Declaration) : Bool :=
  intro.isExported headerUnit

/-- If the introduction was exported, the rule holds whatever
the redeclaration is. -/
theorem Declaration.redeclarationRule_exportedIntro {headerUnit : Bool}
    {intro redecl : Declaration} (h : intro.isExported headerUnit = true) :
    intro.redeclarationHolds headerUnit redecl := by
  unfold redeclarationHolds; rintro ⟨h', _, _⟩; rw [h] at h'; exact absurd h' (by simp)

/-- A redeclaration that is implicitly exported obeys the redeclaration rule. -/
theorem Declaration.redeclarationHolds_of_implicit {headerUnit : Bool} {intro redecl : Declaration}
    (h : intro.isImplicitlyExportedRedeclaration headerUnit redecl = true) :
    intro.redeclarationHolds headerUnit redecl := Declaration.redeclarationRule_exportedIntro h

/-- If the introduction was not exported, the rule holds iff the
redeclaration is not exported or is an alias or namespace. -/
theorem Declaration.redeclarationRule_iff {headerUnit : Bool} {intro redecl : Declaration}
    (h : intro.isExported headerUnit = false) :
    intro.redeclarationHolds headerUnit redecl ↔
      (redecl.isExported headerUnit = false ∨ redecl.isAliasOrNamespace = true) := by
  unfold redeclarationHolds
  rw [h]
  simp only [true_and]
  constructor
  · intro hr
    by_cases he : redecl.isExported headerUnit = true
    · by_cases ha : redecl.isAliasOrNamespace = true
      · exact Or.inr ha
      · exact absurd (hr ⟨he, by simpa using ha⟩) (by simp)
    · exact Or.inl (by simpa using he)
  · rintro (he | he)
    · intro ⟨h', _⟩; rw [he] at h'; exact absurd h' (by simp)
    · intro ⟨_, h'⟩; rw [he] at h'; exact absurd h' (by simp)

/-! ## Checks from the examples -/

namespace Example

/-- `a.h` of [module.interface]/3: `export int x;`. -/
def aH : ExportDeclaration := .declaration { id := 1, withinExport := true, nameLinkage := some .external }

/-- The context of a declaration included in a global module fragment. -/
def inGlobalFragment : ExportContext := { inNamespaceScope := true, inModuleInterfacePurview := false }

/-- The context of a declaration in the purview of a module interface unit. -/
def inInterfacePurview : ExportContext := { inNamespaceScope := true, inModuleInterfacePurview := true }

-- Included in a global module fragment, the export-declaration of `a.h` is
-- not in the purview of a module interface unit: error.
#guard aH.conformance inGlobalFragment == CppStd.Conformance.illFormed
#guard aH.conformance inInterfacePurview == CppStd.Conformance.wellFormed

/-- Translation unit #1 of [module.interface]/3 in the purview of `M`. -/
def tu1 : TranslationUnit :=
  { moduleDecl := some { hasExport := true, name := { ident := "M" } },
    decls := [
      { id := 2, withinExport := true, category := .namespace none .internal, nameLinkage := some .internal },
      { id := 3, withinExport := true, inUnnamedNamespace := true, nameLinkage := some .internal },
      { id := 4, withinExport := true, nameLinkage := some .internal },
      { id := 5, withinExport := true, nameLinkage := some .external },
      { id := 6, withinExport := true, category := .namespace (some "N") .external },
      { id := 7, withinExport := true }] }

/-- The exported declarations of `tu1` violating [module.interface]/3. -/
def tu1Violations : List Declaration :=
  tu1.exportedDeclarations.filter fun d => !decide ((d.exportLinkageHolds false))

-- `export namespace {}`, `export int a2` and `export static int b` violate the linkage rule
#guard tu1Violations.map (·.id) == [2, 3, 4]
-- `export int f();` and `export namespace N { }` obey it
#guard (tu1.exportedDeclarations.filter fun d => d.nameLinkage == some .external).all
  fun d => decide ((d.exportLinkageHolds false))
#guard tu1.exportedDeclarations.map (·.id) == [2, 3, 4, 5, 6, 7]

/-- [module.interface]/5: `export using ::f, ::g, ::h;` is OK, `export using ::S;` and
`export using N::h;` are errors. -/
def usingFGH : Declaration :=
  { withinExport := true, category := .usingDeclaration [.entity .external, .entity .external, .entity .external] }
def usingS : Declaration := { withinExport := true, category := .usingDeclaration [.entity .module] }
def usingNH : Declaration :=
  { withinExport := true, category := .usingDeclaration [.entity .internal] }

#guard decide ((usingFGH.exportUsingHolds false))
#guard !decide ((usingS.exportUsingHolds false))
#guard !decide ((usingNH.exportUsingHolds false))
-- in a header unit the rule does not apply
#guard decide ((usingNH.exportUsingHolds true))

/-- [module.interface]/6: `typedef S S; export typedef S S;` is OK, `export struct S;`
after the non-exported `struct S { int n; }` is an error, and the exported
redeclaration of the non-exported namespace `N` is OK. -/
def structS : Declaration := { id := 1, category := .other, isDefinition := true }
def typedefS : Declaration := { id := 1, category := .typeAlias, withinExport := true }
def exportStructS : Declaration := { id := 1, category := .other, withinExport := true }
def namespaceN : Declaration := { id := 2, category := .namespace (some "N") .external }
def namespaceNAgain : Declaration :=
  { id := 2, category := .namespace (some "N") .external,
    members := [{ withinExport := true }] }

#guard decide (structS.redeclarationHolds false typedefS)
#guard !decide (structS.redeclarationHolds false exportStructS)
#guard decide (namespaceN.redeclarationHolds false namespaceNAgain)
-- a namespace containing an exported declaration is exported
#guard namespaceNAgain.isExported false
#guard !namespaceN.isExported false
-- and a redeclaration of an entity introduced by an exported declaration is
-- implicitly exported
#guard decide (typedefS.redeclarationHolds false exportStructS)
#guard exportStructS.isImplicitlyExportedRedeclaration (headerUnit := false) typedefS

end Example

end CppStd.Modules.Part01
