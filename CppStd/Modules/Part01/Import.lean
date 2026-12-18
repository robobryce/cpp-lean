import CppStd.Modules.Part01.Interface
import CppStd.Modules.Part01.Closure

/-!
# [module.import] Import declaration
-/

namespace CppStd.Modules.Part01

/-! ## Grammar -/

/-- `module-import-declaration` ([module.import]):
`import-keyword module-name | module-partition | header-name
opt(attribute-specifier-seq) ;`, optionally with a leading `export-keyword`
(the third form of `export-declaration`). A `header-name` is recognized as
three tokens `<`, `h`, `>` or as a single quoted token. -/
def parseModuleImport (hasExport : Bool) : List String → Option (ModuleImport × List String)
  | "import" :: ":" :: rest =>
      match parseModuleName rest with
      | some (pn, r) => finish (.partition pn) r
      | none => none
  | "import" :: "<" :: h :: ">" :: rest => finish (.header h) rest
  | "import" :: t :: rest =>
      if t.startsWith "\"" then finish (.header t) rest
      else match parseModuleName (t :: rest) with
        | some (m, r) => finish (.module_ m) r
        | none => none
  | _ => none
where
  /-- The attribute-specifier-seq, then `;`. -/
  finish (t : ImportTarget) (r : List String) : Option (ModuleImport × List String) :=
    match parseAttributes r with
    | some (attrs, ";" :: r') => some (⟨t, attrs, hasExport, true⟩, r')
    | _ => none

#guard parseModuleImport false ["import", "M", ";"] = some (⟨.module_ { ident := "M" }, [], false, true⟩, [])
#guard parseModuleImport true ["export", "import", ":Part", ";"] = none
#guard parseModuleImport true ["import", ":", "Part", ";"] = some (⟨.partition { ident := "Part" }, [], true, true⟩, [])
#guard parseModuleImport false ["import", "\"c.h\"", "[[", "a", "]]", ";", "x"] =
  some (⟨.header "\"c.h\"", [{ name := "a" }], false, true⟩, ["x"])
#guard parseModuleImport false ["import", "<", "cstdlib", ">", ";"] = some (⟨.header "cstdlib", [], false, true⟩, [])
#guard parseModuleImport false ["import", "M", ":", "P", ";"] = none

/-! ## [module.import]/1: placement -/

/-- [module.import]/1: a module-import-declaration shall inhabit the global
namespace scope. -/
def ModuleImport.scopeRequirement (i : ModuleImport) : CppStd.Requirement :=
  ⟨i.inGlobalNamespaceScope = true, .illFormed⟩

/-- [module.import]/1: in a module unit, all module-import-declarations and
export-declarations exporting module-import-declarations shall appear before
all other declarations in the declaration-seq of the translation-unit and of
the private-module-fragment (if any). In the model the import declarations
precede the declaration-seqs by construction; the rule is violated only if a
declaration of a declaration-seq is itself an import. -/
def TranslationUnit.importsFirst (u : TranslationUnit) : Bool :=
  !(u.decls.any (·.isModuleImport)) && !(u.privateDecls.any (·.isModuleImport))

/-- [module.import]/1: the shall-rules on the imports of a translation unit. -/
def TranslationUnit.importRequirements (u : TranslationUnit) : List CppStd.Requirement :=
  (u.imports ++ u.privateImports).map ModuleImport.scopeRequirement ++
  [{ holds := u.importsFirst = true, onViolation := .illFormed }]

/-- The attribute-specifier-seq of an import appertains to it
([module.import]/1). -/
theorem ModuleImport.attrAppertains_refl (i : ModuleImport) (declId : Nat)
    (h : i.attrs.all fun a => a.appertainsTo == declId) : i.attrAppertains declId = true := h

/-! ## Positions in a program -/

/-- The positions in `p` of the units satisfying `f`. -/
def Program.indices (p : Program) (f : TranslationUnit → Bool) : List Nat :=
  (List.range p.length).filter (fun k => (p[k]?.any f) == true)

theorem Program.mem_indices (p : Program) (f : TranslationUnit → Bool) (k : Nat) :
    k ∈ p.indices f ↔ k < p.length ∧ ∃ v, p[k]? = some v ∧ f v = true := by
  unfold indices
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hk, hf⟩
    refine ⟨hk, ?_⟩
    cases h : p[k]? with
    | none => rw [h] at hf; exact absurd hf (by simp)
    | some v => rw [h] at hf; exact ⟨v, rfl, by simpa using hf⟩
  · rintro ⟨hk, v, hv, hf⟩
    exact ⟨hk, by rw [hv]; simpa using hf⟩

theorem Program.indices_nodup (p : Program) (f : TranslationUnit → Bool) :
    (p.indices f).Nodup := (List.nodup_range (n := p.length)).filter _

theorem Program.indices_subset (p : Program) (f : TranslationUnit → Bool) :
    p.indices f ⊆ List.range p.length := fun k hk => List.mem_range.mpr ((Program.mem_indices p f k).mp hk).1

/-- The position of `u` in `p`, as a singleton list of indices. -/
def Program.indicesOf (p : Program) (u : TranslationUnit) : List Nat := p.indices (· == u)

theorem Program.mem_indicesOf (p : Program) (u : TranslationUnit) (k : Nat) :
    k ∈ p.indicesOf u ↔ k < p.length ∧ p[k]? = some u := by
  rw [indicesOf, mem_indices]
  constructor
  · rintro ⟨hk, v, hv, hf⟩
    rcases List.getElem?_eq_some_iff.mp hv with ⟨_, hv'⟩
    exact ⟨hk, by rw [hv]; exact congrArg some (beq_iff_eq.mp hf)⟩
  · rintro ⟨hk, hv⟩; exact ⟨hk, u, hv, by simp⟩

/-- A unit at a valid position is the value of the `getElem!`. -/
theorem Program.getElem?_getElem! (p : Program) {k : Nat} (h : k < p.length) :
    p[k]? = some p[k]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- A unit extracted by `getElem?` is the value of the `getElem!`. -/
theorem Program.getElem!_of_eq {p : Program} {k : Nat} {v : TranslationUnit} (h : p[k]? = some v) :
    p[k]! = v := by
  rw [List.getElem!_eq_getElem?_getD, h, Option.getD_some]

/-! ## [module.import]/3–5: what an import names -/

/-- [module.import]/3: the module interface units of the named module `m`. -/
def Program.interfaceUnitsOf (p : Program) (m : ModuleName) : List TranslationUnit :=
  (p.namedModule m).filter TranslationUnit.isModuleInterfaceUnit

/-- [module.import]/4: the module partition `pn` of the module named `m`. -/
def Program.partitionUnit? (p : Program) (m : ModuleName) (pn : ModuleName) : Option TranslationUnit :=
  (p.namedModule m).find? (fun u => u.partition == some pn)

/-- [module.import]/5: the header units synthesized from header `h`. -/
def Program.headerUnitsOf (p : Program) (h : String) : List TranslationUnit :=
  p.filter (fun u => u.header == some h)

/-- The translation units a module-import-declaration names
([module.import]/3–5]), as seen from the importing unit `u`: a module-name
names all module interface units of the named module; a module-partition
names the so-named module partition of the importing module ([module.import]/4,
which requires the importer to be a module unit); a header-name names the
header units synthesized from the header ([module.import]/5). -/
def Program.unitsNamedBy (p : Program) (u : TranslationUnit) (i : ModuleImport) :
    List TranslationUnit :=
  match i.target with
  | .module_ m => p.interfaceUnitsOf m
  | .partition pn => (p.partitionUnit? (u.moduleName.getD {}) pn).toList
  | .header h => p.headerUnitsOf h

/-- Their positions. -/
def Program.indicesNamedBy (p : Program) (u : TranslationUnit) (i : ModuleImport) : List Nat :=
  p.indices (fun v => v ∈ p.unitsNamedBy u i)

theorem Program.unitsNamedBy_module (p : Program) (u : TranslationUnit) (m : ModuleName) :
    p.unitsNamedBy u { target := .module_ m } = p.interfaceUnitsOf m := rfl

theorem Program.unitsNamedBy_header (p : Program) (u : TranslationUnit) (h : String) :
    p.unitsNamedBy u { target := .header h } = p.headerUnitsOf h := rfl

/-- A partition found by `partitionUnit?` is a module unit of the module with
that partition. -/
theorem Program.partitionUnit?_mem (p : Program) (m : ModuleName) (pn : ModuleName)
    {v : TranslationUnit} (h : p.partitionUnit? m pn = some v) :
    v ∈ p ∧ v.isModuleUnit = true ∧ v.moduleName = some m ∧ v.partition = some pn := by
  unfold partitionUnit? at h
  have hm := List.mem_of_find?_eq_some h
  have hf := List.mem_filter.mp hm
  have hp := List.find?_some h
  simp only [beq_iff_eq] at hp
  simp only [Bool.and_eq_true] at hf
  exact ⟨hf.1, hf.2.1, beq_iff_eq.mp hf.2.2, hp⟩

/-- Everything an import names is part of the program. -/
theorem Program.unitsNamedBy_subset (p : Program) (u : TranslationUnit) (i : ModuleImport) :
    p.unitsNamedBy u i ⊆ p := by
  intro v hv
  rcases i with ⟨t, _, _, _⟩
  cases t with
  | module_ m =>
    simp only [Program.unitsNamedBy, Program.interfaceUnitsOf, Program.namedModule, List.mem_filter] at hv
    exact hv.1.1
  | partition pn =>
    simp only [Program.unitsNamedBy] at hv
    cases hpw : p.partitionUnit? (u.moduleName.getD {}) pn with
    | none => rw [hpw] at hv; simp at hv
    | some w =>
      rw [hpw] at hv
      simp only [Option.toList_some, List.mem_singleton] at hv
      subst hv; exact (p.partitionUnit?_mem _ _ hpw).1
  | header h =>
    simp only [Program.unitsNamedBy, Program.headerUnitsOf, List.mem_filter] at hv
    exact hv.1

def ModuleImport.partitionRule (u : TranslationUnit) (i : ModuleImport) : CppStd.Requirement :=
  { holds := (match i.target with
      | .partition _ => u.isModuleUnit = true ∧ i ∈ u.imports
      | _ => True),
    onViolation := .illFormed }

/-- [module.import]/4: if the rule is satisfied the import names a partition
of the importer's module. -/
theorem Program.unitsNamedBy_partition (p : Program) (u : TranslationUnit) (m : ModuleName)
    (hm : u.moduleName = some m) (pn : ModuleName) :
    p.unitsNamedBy u { target := .partition pn } = (p.partitionUnit? m pn).toList := by
  show (p.partitionUnit? (u.moduleName.getD {}) pn).toList = _
  rw [hm]; rfl

/-! ## [module.import]/5: header units -/

/-- The implementation-defined part of [module.import]/5: the set of
importable headers, which shall include all importable C++ library headers,
and the translation (phases 1 to 7) of a header into a header unit. -/
structure ImportableHeaders where
  /-- The importable headers. -/
  headers : List String
  /-- Importable C++ library headers ([headers]). -/
  libraryHeaders : List String
  /-- The set includes all importable library headers. -/
  includes_library : ∀ h ∈ libraryHeaders, h ∈ headers
  /-- Translation of a header's source into a header unit: a translation unit
  formed by phases 1 to 7 that contains no module-declaration (the header
  nominated by the header-name shall not contain one). -/
  synthesize : String → Option TranslationUnit
  /-- A synthesized unit is a header unit without module-declaration. -/
  synthesize_header : ∀ h v, synthesize h = some v → v.header = some h ∧ v.moduleDecl = none

/-- [module.import]/5: `H` shall identify an importable header. -/
def headerIdentified (ih : ImportableHeaders) (h : String) : CppStd.Requirement :=
  ⟨h ∈ ih.headers, .illFormed⟩

/-- The header unit imported by a module-import-declaration naming `H`. -/
def importedHeaderUnit? (ih : ImportableHeaders) (i : ModuleImport) : Option TranslationUnit :=
  match i.target with
  | .header h => ih.synthesize h
  | _ => none

/-- A header unit synthesized from an importable header contains no
module-declaration and is a header unit. -/
theorem importedHeaderUnit?_spec (ih : ImportableHeaders) (h : String) (v : TranslationUnit)
    (hv : importedHeaderUnit? ih { target := .header h } = some v) : v.header = some h ∧ v.moduleDecl = none :=
  ih.synthesize_header h v hv

/-- How an implementation identifies header units across translation units
([module.import]/5): which header unit each import of a header denotes. -/
structure HeaderUnitAssignment (p : Program) where
  /-- The header unit denoted by an import of a header in unit `u`. -/
  unit : TranslationUnit → ModuleImport → Option TranslationUnit
  /-- The denoted unit is a header unit of that header. -/
  unit_header : ∀ u i h v, i.target = .header h → unit u i = some v → v.header = some h
  /-- If two header-names identify different headers or source files
  ([cpp.include]), they import distinct header units. -/
  distinct : ∀ u i j h₁ h₂ v w, i.target = .header h₁ → j.target = .header h₂ → h₁ ≠ h₂ →
    unit u i = some v → unit u j = some w → v ≠ w
  /-- Two such declarations in the same translation unit import the same
  header unit. -/
  same_unit : ∀ u i j h v w, i.target = .header h → j.target = .header h →
    unit u i = some v → unit u j = some w → v = w
  /-- Whether two such declarations in different translation units import the
  same header unit is unspecified. -/
  crossUnitUnspecified : BehaviorClass := .unspecified

/-- [module.import]/5 note: since two imports of one header in different
translation units may denote distinct header units, multiple copies of
entities declared with internal linkage may exist. -/
theorem HeaderUnitAssignment.distinct_copies_possible (p : Program) (a : HeaderUnitAssignment p)
    (u₁ u₂ : TranslationUnit) (h : String) (v w : TranslationUnit) (i j : ModuleImport)
    (hi : i.target = .header h) (hj : j.target = .header h)
    (hv : a.unit u₁ i = some v) (hw : a.unit u₂ j = some w) (hne : v ≠ w) :
    v ≠ w ∧ v.header = some h ∧ w.header = some h :=
  ⟨hne, a.unit_header _ _ _ _ hi hv, a.unit_header _ _ _ _ hj hw⟩

/-! ## [module.import]/6: header-unit constraints -/

/-- A declaration whose presence as a definition is forbidden in a header unit:
a non-inline function or variable whose name has external linkage. -/
def Declaration.forbiddenDefinitionInHeaderUnit (d : Declaration) : Bool :=
  d.isDefinition && d.isFunctionOrVariable && !d.isInline && d.nameLinkage == some .external

/-- [module.import]/6: a header unit shall not contain a definition of a
non-inline function or variable whose name has external linkage. Internal
linkage declarations are permitted (the `headerUnit` exemption of
`Declaration.exportLinkageHolds`). -/
def TranslationUnit.headerUnitRequirement (u : TranslationUnit) : CppStd.Requirement :=
  { holds := !u.isHeaderUnit ||
      !(u.items.any (fun it => (it.decl?.map Declaration.forbiddenDefinitionInHeaderUnit).getD false)),
    onViolation := .illFormed }

/-- [module.import]/6: the exemption of internal-linkage names from the export
rules applies exactly in header units. -/
theorem Declaration.exportLinkageHolds_headerUnit (d : Declaration) :
    d.exportLinkageHolds true := by
  unfold Declaration.exportLinkageHolds
  rintro ⟨_, h, _⟩; exact absurd h (by simp)

/-! ## [module.import]/7: imports -/

/-- Whether `u` and `v` are module units of the same module. -/
def Program.sameModule (_p : Program) (u v : TranslationUnit) : Bool :=
  u.moduleName.isSome && u.moduleName == v.moduleName

/-- [module.import]/7: the module-import-declarations of `v` whose targets
are also imported by an importer `u` of `v`: the exported ones, and — if `u`
and `v` are module units of the same module — the non-exported ones in the
module unit purview of `v`. -/
def Program.transmittedImports (p : Program) (u v : TranslationUnit) : List ModuleImport :=
  (v.imports ++ v.privateImports).filter (fun i => i.hasExport) ++
    (if p.sameModule u v then v.imports.filter (fun i => !i.hasExport) else [])

/-- `v` is named by one of the imports in `is`, as seen from `u`. -/
def Program.namedByAny (p : Program) (u v : TranslationUnit) (is : List ModuleImport) : Bool :=
  is.any (fun i => decide (v ∈ p.unitsNamedBy u i))

/-- The positions of the translation units directly imported by `u`. -/
def Program.importStartIdx (p : Program) (u : TranslationUnit) : List Nat :=
  p.indices (fun v => p.namedByAny u v (u.imports ++ u.privateImports))

/-- The positions of the translation units imported through the unit at `k`. -/
def Program.importSuccessorsIdx (p : Program) (u : TranslationUnit) (k : Nat) : List Nat :=
  p.indices (fun v => p.namedByAny p[k]! v (p.transmittedImports u p[k]!))

/-- The positions of all translation units imported by `u`, directly or
indirectly ([module.import]/7): the closure of the import relation. -/
def Program.importedIndices (p : Program) (u : TranslationUnit) : List Nat :=
  reach (p.importSuccessorsIdx u) p.length (p.importStartIdx u)

/-- The translation units imported by `u`. -/
def Program.importedUnits (p : Program) (u : TranslationUnit) : List TranslationUnit :=
  (p.importedIndices u).flatMap (fun k => (p[k]?).toList)

/-- `p.Imports u v`: `v` is imported by `u` ([module.import]/7). -/
def Program.Imports (p : Program) (u v : TranslationUnit) : Prop :=
  v ∈ p.importedUnits u

theorem Program.importStartIdx_subset (p : Program) (u : TranslationUnit) :
    p.importStartIdx u ⊆ List.range p.length := p.indices_subset _

theorem Program.importSuccessorsIdx_subset (p : Program) (u : TranslationUnit) (k : Nat) :
    p.importSuccessorsIdx u k ⊆ List.range p.length := p.indices_subset _

theorem Program.importedIndices_nodup (p : Program) (u : TranslationUnit) :
    (p.importedIndices u).Nodup :=
  reach_nodup _ _ (p.indices_nodup _)

/-- [module.import]/7: `v` is imported by `u` exactly when its position is in
the closure of the import relation. -/
theorem Program.imports_iff (p : Program) (u v : TranslationUnit) :
    p.Imports u v ↔ ∃ k, k ∈ p.importedIndices u ∧ p[k]? = some v := by
  unfold Program.Imports importedUnits
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨k, hk, hv⟩
    exact ⟨k, hk, Option.mem_toList.mp hv⟩
  · rintro ⟨k, hk, hv⟩
    exact List.mem_flatMap.mpr ⟨k, hk, Option.mem_toList.mpr hv⟩

instance (p : Program) (u v : TranslationUnit) : Decidable (p.Imports u v) :=
  inferInstanceAs (Decidable (v ∈ p.importedUnits u))

/-- The inductive import relation: `Reachable` under the index-level
successors. -/
def Program.ImportsIdx (p : Program) (u : TranslationUnit) (k : Nat) : Prop :=
  Reachable (p.importSuccessorsIdx u) (p.importStartIdx u) k

/-- The import relation on positions is exactly the computed closure. -/
theorem Program.importsIdx_iff (p : Program) (u : TranslationUnit) (k : Nat) :
    k ∈ p.importedIndices u ↔ p.ImportsIdx u k := by
  unfold importedIndices ImportsIdx
  have h := mem_reach_iff _ (List.range p.length) _ (p.importStartIdx_subset u)
    (fun x _ => p.importSuccessorsIdx_subset u x) (p.indices_nodup _) k
  rw [List.length_range] at h
  exact h

/-- A unit named by an import of `u` has its position in the start set. -/
theorem Program.mem_importStartIdx (p : Program) (u : TranslationUnit) (i : ModuleImport)
    (hi : i ∈ u.imports ++ u.privateImports) {v : TranslationUnit}
    (hv : v ∈ p.unitsNamedBy u i) : ∃ k, k ∈ p.importStartIdx u ∧ p[k]? = some v := by
  rcases List.getElem?_of_mem (p.unitsNamedBy_subset u i hv) with ⟨k, hk⟩
  refine ⟨k, ?_, hk⟩
  rw [importStartIdx, mem_indices]
  refine ⟨(List.getElem?_eq_some_iff.mp hk).1, v, hk, ?_⟩
  simp only [Program.namedByAny]
  exact List.any_eq_true.mpr ⟨i, hi, decide_eq_true hv⟩

/-- A unit named by a transmitted import of the unit at `k` has its position
among the successors of `k`. -/
theorem Program.mem_importSuccessorsIdx (p : Program) (u : TranslationUnit) (k : Nat)
    {i : ModuleImport} (hi : i ∈ p.transmittedImports u p[k]!) {v : TranslationUnit}
    (hv : v ∈ p.unitsNamedBy p[k]! i) : ∃ l, l ∈ p.importSuccessorsIdx u k ∧ p[l]? = some v := by
  rcases List.getElem?_of_mem (p.unitsNamedBy_subset p[k]! i hv) with ⟨l, hl⟩
  refine ⟨l, ?_, hl⟩
  rw [importSuccessorsIdx, mem_indices]
  refine ⟨(List.getElem?_eq_some_iff.mp hl).1, v, hl, ?_⟩
  simp only [Program.namedByAny]
  exact List.any_eq_true.mpr ⟨i, hi, decide_eq_true hv⟩

/-- [module.import]/7: a translation unit named by a module-import-declaration
of `u` is imported by `u`. -/
theorem Program.imports_direct (p : Program) (u : TranslationUnit) (i : ModuleImport)
    (hi : i ∈ u.imports ++ u.privateImports) {v : TranslationUnit}
    (hv : v ∈ p.unitsNamedBy u i) : p.Imports u v := by
  rw [Program.imports_iff]
  rcases p.mem_importStartIdx u i hi hv with ⟨k, hk, hkv⟩
  exact ⟨k, (p.importsIdx_iff u k).mpr (Reachable.start _ hk), hkv⟩

theorem Program.importsIdx_lt (p : Program) (u : TranslationUnit) {k : Nat}
    (h : p.ImportsIdx u k) : k < p.length := by
  have := reach_subset_nodes _ _ _ (p.importStartIdx_subset u)
    (fun x _ => p.importSuccessorsIdx_subset u x) ((p.importsIdx_iff u k).mpr h)
  exact List.mem_range.mp this

/-- The unit at an imported position is imported. -/
theorem Program.importsIdx_imports (p : Program) (u : TranslationUnit) {k : Nat}
    (h : p.ImportsIdx u k) {v : TranslationUnit} (hv : p[k]? = some v) : p.Imports u v :=
  (p.imports_iff u v).mpr ⟨k, (p.importsIdx_iff u k).mpr h, hv⟩

/-- [module.import]/7: imports are transitive along transmitted imports. -/
theorem Program.imports_trans (p : Program) {u w : TranslationUnit} (hw : p.Imports u w)
    {i : ModuleImport} (hi : i ∈ p.transmittedImports u w)
    {v : TranslationUnit} (hv : v ∈ p.unitsNamedBy w i) : p.Imports u v := by
  rw [Program.imports_iff] at hw ⊢
  rcases hw with ⟨l, hl, hlw⟩
  have hl' : p[l]! = w := p.getElem!_of_eq hlw
  rw [← hl'] at hi hv
  rcases p.mem_importSuccessorsIdx u l hi hv with ⟨m, hm, hmv⟩
  exact ⟨m, (p.importsIdx_iff u m).mpr (Reachable.step ((p.importsIdx_iff u l).mp hl) hm), hmv⟩

/-- The induction principle for imports: a property holds of all imported
units if it holds of the directly imported ones and is preserved by
transmitted imports. -/
theorem Program.imports_induction (p : Program) (u : TranslationUnit)
    (Q : TranslationUnit → Prop)
    (h_direct : ∀ i ∈ u.imports ++ u.privateImports, ∀ v ∈ p.unitsNamedBy u i, Q v)
    (h_trans : ∀ w, p.Imports u w → Q w → ∀ i ∈ p.transmittedImports u w,
      ∀ v ∈ p.unitsNamedBy w i, Q v) :
    ∀ v, p.Imports u v → Q v := by
  have hstep : ∀ k, p.ImportsIdx u k → ∀ v, p[k]? = some v → Q v := by
    intro k hk
    induction hk with
    | start x hx =>
      intro v hv
      rw [importStartIdx, mem_indices] at hx
      rcases hx.2 with ⟨v', hv', hn⟩
      have hv'v : v' = v := by rw [← p.getElem!_of_eq hv', ← p.getElem!_of_eq hv]
      rw [hv'v] at hn
      simp only [Program.namedByAny] at hn
      rcases List.any_eq_true.mp hn with ⟨i, hi, hvi⟩
      exact h_direct i hi v (of_decide_eq_true hvi)
    | @step y x hy hx ih =>
      intro v hv
      rw [importSuccessorsIdx, mem_indices] at hx
      rcases hx.2 with ⟨v', hv', hn⟩
      have hv'v : v' = v := by rw [← p.getElem!_of_eq hv', ← p.getElem!_of_eq hv]
      rw [hv'v] at hn
      simp only [Program.namedByAny] at hn
      rcases List.any_eq_true.mp hn with ⟨i, hi, hvi⟩
      have hyq : Q p[y]! := ih p[y]! (p.getElem?_getElem! (p.importsIdx_lt u hy))
      exact h_trans p[y]! (p.importsIdx_imports u hy (p.getElem?_getElem! (p.importsIdx_lt u hy))) hyq i hi v (of_decide_eq_true hvi)
  intro v hv
  rcases (p.imports_iff u v).mp hv with ⟨k, hk, hkv⟩
  exact hstep k ((p.importsIdx_iff u k).mp hk) v hkv

/-- Induction on the index-level relation. -/
theorem Program.importsIdx_induction_on {p : Program} {u : TranslationUnit} {k : Nat}
    (h : p.ImportsIdx u k) (Q : Nat → Prop)
    (h_start : ∀ x ∈ p.importStartIdx u, Q x)
    (h_step : ∀ {y x}, p.ImportsIdx u y → Q y → x ∈ p.importSuccessorsIdx u y → Q x) : Q k := by
  induction h with
  | start x hx => exact h_start x hx
  | @step y x hy hx ih => exact h_step hy ih hx

/-! ## [module.import]/8, [module.import]/9: implementation units -/

/-- The positions of the translation units exported by `w`: those named by
its exported module-import-declarations. -/
def Program.exportedUnits (p : Program) (w : TranslationUnit) : List TranslationUnit :=
  ((w.imports ++ w.privateImports).filter (fun i => i.hasExport)).flatMap (p.unitsNamedBy w)

/-- `v` is exported by `w`. -/
def Program.Exports (p : Program) (w v : TranslationUnit) : Prop := v ∈ p.exportedUnits w

instance (p : Program) (w v : TranslationUnit) : Decidable (p.Exports w v) :=
  inferInstanceAs (Decidable (v ∈ p.exportedUnits w))

theorem Program.exports_iff (p : Program) (w v : TranslationUnit) :
    p.Exports w v ↔ ∃ i, (i ∈ w.imports ++ w.privateImports) ∧ i.hasExport = true ∧
      v ∈ p.unitsNamedBy w i := by
  unfold Program.Exports exportedUnits
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨i, hi, hv⟩
    rcases List.mem_filter.mp hi with ⟨h1, h2⟩
    exact ⟨i, h1, h2, hv⟩
  · rintro ⟨i, h1, h2, hv⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨h1, h2⟩, hv⟩

/-- [module.import]/8: a module implementation unit shall not be exported. -/
def Program.implementationUnitExportedRequirement (p : Program) (w v : TranslationUnit) :
    CppStd.Requirement :=
  { holds := v.isModuleImplementationUnit = true → ¬ p.Exports w v, onViolation := .illFormed }

/-- [module.import]/8 example: `:Part` is an implementation unit, so
`export import :Part;` in the primary module interface unit of `M` violates
the rule. -/
def Program.implementationUnitExportedHolds (p : Program) : Prop :=
  ∀ w v, w ∈ p → v ∈ p → (v.isModuleImplementationUnit = true → ¬ p.Exports w v)

/-- [module.import]/9: a module implementation unit of a module `M` that is
not a module partition shall not contain a module-import-declaration
nominating `M`. -/
def TranslationUnit.selfImportRequirement (u : TranslationUnit) : CppStd.Requirement :=
  { holds := !(u.isModuleImplementationUnit && !u.isModulePartition) ||
      !(u.imports ++ u.privateImports).any
        (fun i => match i.target with
          | .module_ m => u.moduleName == some m
          | _ => false),
    onViolation := .illFormed }

/-- [module.import]/9 example: `import M;` in `module M;` violates the rule. -/
def TranslationUnit.selfImportHolds (u : TranslationUnit) : Prop :=
  (u.isModuleImplementationUnit && !u.isModulePartition) = false ∨
    ∀ i ∈ u.imports ++ u.privateImports, ∀ m, i.target = .module_ m → u.moduleName ≠ some m

/-! ## [module.unit]/3: module partitions are exported -/

/-- The positions of the translation units directly exported by `w`
([module.import]/7): those named by its exported module-import-declarations. -/
def Program.exportStartIdx (p : Program) (w : TranslationUnit) : List Nat :=
  p.indices (fun v => p.namedByAny w v ((w.imports ++ w.privateImports).filter (fun i => i.hasExport)))

/-- The positions exported through the unit at `k`. -/
def Program.exportSuccessorsIdx (p : Program) (k : Nat) : List Nat :=
  p.indices (fun v => p.namedByAny p[k]! v ((p[k]!.imports ++ p[k]!.privateImports).filter (fun i => i.hasExport)))

/-- The positions exported by `w`, directly or indirectly. -/
def Program.exportedIdx (p : Program) (w : TranslationUnit) : List Nat :=
  reach (p.exportSuccessorsIdx) p.length (p.exportStartIdx w)

/-- `v` is directly or indirectly exported by `w`. -/
def Program.ExportedBy (p : Program) (w v : TranslationUnit) : Prop :=
  ∃ k, k ∈ p.exportedIdx w ∧ p[k]? = some v

instance (p : Program) (w v : TranslationUnit) : Decidable (p.ExportedBy w v) :=
  inferInstanceAs (Decidable (∃ k, k ∈ p.exportedIdx w ∧ p[k]? = some v))

theorem Program.exportStartIdx_subset (p : Program) (w : TranslationUnit) :
    p.exportStartIdx w ⊆ List.range p.length := p.indices_subset _

theorem Program.exportSuccessorsIdx_subset (p : Program) (k : Nat) :
    p.exportSuccessorsIdx k ⊆ List.range p.length := p.indices_subset _

theorem Program.exportedIdx_nodup (p : Program) (w : TranslationUnit) : (p.exportedIdx w).Nodup :=
  reach_nodup _ _ (p.indices_nodup _)

/-- The inductive export relation on positions. -/
def Program.ExportedIdx (p : Program) (w : TranslationUnit) (k : Nat) : Prop :=
  Reachable (p.exportSuccessorsIdx) (p.exportStartIdx w) k

theorem Program.exportedIdx_iff (p : Program) (w : TranslationUnit) (k : Nat) :
    k ∈ p.exportedIdx w ↔ p.ExportedIdx w k := by
  unfold exportedIdx ExportedIdx
  have h := mem_reach_iff _ (List.range p.length) _ (p.exportStartIdx_subset w)
    (fun x _ => p.exportSuccessorsIdx_subset x) (p.indices_nodup _) k
  rw [List.length_range] at h
  exact h

/-- A unit named by an exported import of `w` has its position in the export
start set. -/
theorem Program.mem_exportStartIdx (p : Program) (w : TranslationUnit) {i : ModuleImport}
    (hi : i ∈ (w.imports ++ w.privateImports).filter (fun i => i.hasExport)) {v : TranslationUnit}
    (hv : v ∈ p.unitsNamedBy w i) : ∃ k, k ∈ p.exportStartIdx w ∧ p[k]? = some v := by
  rcases List.getElem?_of_mem (p.unitsNamedBy_subset w i hv) with ⟨k, hk⟩
  refine ⟨k, ?_, hk⟩
  rw [exportStartIdx, mem_indices]
  refine ⟨(List.getElem?_eq_some_iff.mp hk).1, v, hk, ?_⟩
  simp only [Program.namedByAny]
  exact List.any_eq_true.mpr ⟨i, hi, decide_eq_true hv⟩

/-- Direct export is export. -/
theorem Program.exportedOf_exports (p : Program) {w v : TranslationUnit} (h : p.Exports w v) :
    p.ExportedBy w v := by
  rcases p.exports_iff w v |>.mp h with ⟨i, hi, hi', hv⟩
  rcases p.mem_exportStartIdx w (List.mem_filter.mpr ⟨hi, hi'⟩) hv with ⟨k, hk, hkv⟩
  exact ⟨k, (p.exportedIdx_iff w k).mpr (Reachable.start _ hk), hkv⟩

/-- Export is transitive. -/
theorem Program.exportedOf_trans (p : Program) {w z v : TranslationUnit}
    (hz : p.ExportedBy w z) (hv : p.Exports z v) : p.ExportedBy w v := by
  rcases hz with ⟨l, hl, hlz⟩
  rcases p.exports_iff z v |>.mp hv with ⟨i, hi, hi', hvi⟩
  have hl' : p[l]! = z := p.getElem!_of_eq hlz
  rw [← hl'] at hi hvi
  rcases p.mem_exportStartIdx p[l]! (List.mem_filter.mpr ⟨hi, hi'⟩) hvi with ⟨k, hk, hkv⟩
  have hs : p.exportStartIdx p[l]! = p.exportSuccessorsIdx l := rfl
  rw [hs] at hk
  exact ⟨k, (p.exportedIdx_iff w k).mpr (Reachable.step ((p.exportedIdx_iff w l).mp hl) hk), hkv⟩

/-- [module.unit]/3: all module partitions of a module that are module
interface units shall be directly or indirectly exported by the primary module
interface unit of the module; no diagnostic is required. -/
def Program.partitionsExportedRequirement (p : Program) (m : ModuleName) : CppStd.Requirement :=
  { holds := p.interfacePartitions m |>.all (fun v =>
      (p.primaryInterfaceUnit? m).any (fun w => decide (p.ExportedBy w v))),
    onViolation := .illFormedNDR }

/-! ## [module.import]/10: interface dependency -/

/-- Whether `u` directly imports `v`: by one of its module-import-declarations
(including those in the private-module-fragment and export-declarations of
imports), or by the implicit import of the primary module interface unit of
its module ([module.unit]/4). -/
def Program.depPredOf (p : Program) (u v : TranslationUnit) : Bool :=
  p.namedByAny u v (u.imports ++ u.privateImports) ||
    u.implicitImports.any (fun m => v.isPrimaryModuleInterfaceUnit && v.moduleName == some m)

/-- The positions of the units on which the unit at `k` has a direct
interface dependency. -/
def Program.depSuccessorsIdx (p : Program) (k : Nat) : List Nat :=
  p.indices (p.depPredOf p[k]!)

/-- The positions of the units on which `u` has a direct interface dependency. -/
def Program.depStartIdx (p : Program) (u : TranslationUnit) : List Nat :=
  p.indices (p.depPredOf u)

/-- The positions of the units on which `u` has an interface dependency. -/
def Program.depClosureIdx (p : Program) (u : TranslationUnit) : List Nat :=
  reach (p.depSuccessorsIdx) p.length (p.depStartIdx u)

/-- [module.import]/10: `u` has an interface dependency on `v` if it contains
a declaration that imports `v`, or has an interface dependency on a unit that
has an interface dependency on `v`. -/
def Program.InterfaceDependency (p : Program) (u v : TranslationUnit) : Prop :=
  ∃ k, k ∈ p.depClosureIdx u ∧ p[k]? = some v

theorem Program.depStartIdx_subset (p : Program) (u : TranslationUnit) :
    p.depStartIdx u ⊆ List.range p.length := p.indices_subset _

theorem Program.depSuccessorsIdx_subset (p : Program) (k : Nat) :
    p.depSuccessorsIdx k ⊆ List.range p.length := p.indices_subset _

theorem Program.depClosureIdx_nodup (p : Program) (u : TranslationUnit) :
    (p.depClosureIdx u).Nodup := reach_nodup _ _ (p.indices_nodup _)

/-- The inductive interface-dependency relation on positions. -/
def Program.DepIdx (p : Program) (u : TranslationUnit) (k : Nat) : Prop :=
  Reachable (p.depSuccessorsIdx) (p.depStartIdx u) k

theorem Program.depIdx_iff (p : Program) (u : TranslationUnit) (k : Nat) :
    k ∈ p.depClosureIdx u ↔ p.DepIdx u k := by
  unfold depClosureIdx DepIdx
  have h := mem_reach_iff _ (List.range p.length) _ (p.depStartIdx_subset u)
    (fun x _ => p.depSuccessorsIdx_subset x) (p.indices_nodup _) k
  rw [List.length_range] at h
  exact h

theorem Program.depIdx_lt (p : Program) (u : TranslationUnit) {k : Nat} (h : p.DepIdx u k) :
    k < p.length := by
  have := reach_subset_nodes _ _ _ (p.depStartIdx_subset u)
    (fun x _ => p.depSuccessorsIdx_subset x) ((p.depIdx_iff u k).mpr h)
  exact List.mem_range.mp this

/-- [module.import]/10: a declaration of `u` importing `v` gives `u` an
interface dependency on `v`. -/
theorem Program.interfaceDependency_direct (p : Program) (u : TranslationUnit) (i : ModuleImport)
    (hi : i ∈ u.imports ++ u.privateImports) {v : TranslationUnit}
    (hv : v ∈ p.unitsNamedBy u i) : p.InterfaceDependency u v := by
  rcases List.getElem?_of_mem (p.unitsNamedBy_subset u i hv) with ⟨k, hk⟩
  refine ⟨k, ?_, hk⟩
  rw [depIdx_iff]
  apply Reachable.start
  rw [depStartIdx, mem_indices]
  refine ⟨(List.getElem?_eq_some_iff.mp hk).1, v, hk, ?_⟩
  simp only [Program.depPredOf, Program.namedByAny]
  exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨i, hi, decide_eq_true hv⟩))

/-- [module.import]/10: the implicit import of the primary module interface
unit is an interface dependency. -/
theorem Program.interfaceDependency_implicit (p : Program) (u : TranslationUnit) (m : ModuleName)
    (hm : m ∈ u.implicitImports) {v : TranslationUnit}
    (hp : v.isPrimaryModuleInterfaceUnit = true) (hn : v.moduleName = some m)
    (hvp : v ∈ p) : p.InterfaceDependency u v := by
  rcases List.getElem?_of_mem hvp with ⟨k, hk⟩
  refine ⟨k, ?_, hk⟩
  rw [depIdx_iff]
  apply Reachable.start
  rw [depStartIdx, mem_indices]
  refine ⟨(List.getElem?_eq_some_iff.mp hk).1, v, hk, ?_⟩
  simp only [Program.depPredOf]
  refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨m, hm, ?_⟩))
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨hp, hn⟩

/-- [module.import]/10: interface dependency is transitive. -/
theorem Program.interfaceDependency_trans (p : Program) {u w : TranslationUnit}
    (hw : p.InterfaceDependency u w) {i : ModuleImport} (hi : i ∈ w.imports ++ w.privateImports)
    {v : TranslationUnit} (hv : v ∈ p.unitsNamedBy w i) : p.InterfaceDependency u v := by
  rw [Program.InterfaceDependency] at hw ⊢
  rcases hw with ⟨l, hl, hlw⟩
  have hl' : p[l]! = w := p.getElem!_of_eq hlw
  rw [← hl'] at hi hv
  rcases List.getElem?_of_mem (p.unitsNamedBy_subset p[l]! i hv) with ⟨m, hm⟩
  refine ⟨m, ?_, hm⟩
  rw [depIdx_iff]
  have hmem : m ∈ p.depSuccessorsIdx l := by
    rw [depSuccessorsIdx, mem_indices]
    refine ⟨(List.getElem?_eq_some_iff.mp hm).1, v, hm, ?_⟩
    simp only [Program.depPredOf, Program.namedByAny]
    exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨i, hi, decide_eq_true hv⟩))
  exact Reachable.step ((p.depIdx_iff u l).mp hl) hmem

/-- [module.import]/10: a translation unit shall not have an interface
dependency on itself. -/
def Program.selfDependencyRequirement (p : Program) (u : TranslationUnit) : CppStd.Requirement :=
  { holds := ¬ p.InterfaceDependency u u, onViolation := .illFormed }

/-- Interface dependency is decidable. -/
instance (p : Program) (u v : TranslationUnit) : Decidable (p.InterfaceDependency u v) :=
  inferInstanceAs (Decidable (∃ k, k ∈ p.depClosureIdx u ∧ p[k]? = some v))

/-- The requirements of this clause are decidable. -/
instance (p : Program) (w v : TranslationUnit) :
    Decidable (p.implementationUnitExportedRequirement w v).holds :=
  inferInstanceAs (Decidable (v.isModuleImplementationUnit = true → ¬ p.Exports w v))

instance (u : TranslationUnit) : Decidable u.selfImportRequirement.holds :=
  inferInstanceAs (Decidable (!(u.isModuleImplementationUnit && !u.isModulePartition) ||
      !(u.imports ++ u.privateImports).any
        (fun i => match i.target with
          | .module_ m => u.moduleName == some m
          | _ => false)))

instance (p : Program) (u : TranslationUnit) : Decidable (p.selfDependencyRequirement u).holds :=
  inferInstanceAs (Decidable (¬ p.InterfaceDependency u u))

instance (p : Program) (m : ModuleName) : Decidable (p.partitionsExportedRequirement m).holds :=
  inferInstanceAs (Decidable (p.interfacePartitions m |>.all (fun v =>
      (p.primaryInterfaceUnit? m).any (fun w => decide (p.ExportedBy w v)))))

/-! ## Examples -/

namespace ImportExample

/-- [module.import]/8, translation unit #1: `module M:Part;`. -/
def part : TranslationUnit :=
  { id := 1, moduleDecl := some { name := { ident := "M" }, partition := some { ident := "Part" } } }

/-- [module.import]/8, translation unit #2: `export module M; export import :Part;`. -/
def primary : TranslationUnit :=
  { id := 2, moduleDecl := some { hasExport := true, name := { ident := "M" } },
    imports := [{ target := .partition { ident := "Part" }, hasExport := true }] }

def prog : Program := [part, primary]

-- `:Part` is an implementation unit.
#guard part.isModuleImplementationUnit
#guard !primary.isModuleImplementationUnit
-- It is named by `export import :Part;` in the primary module interface unit.
#guard prog.unitsNamedBy primary primary.imports.head! == [part]
#guard decide (prog.Exports primary part)
-- so the implementation unit is exported: error.
#guard !decide (prog.implementationUnitExportedRequirement primary part).holds
#guard match (prog.implementationUnitExportedRequirement primary part).onViolation with
  | .illFormed => true | _ => false

/-- [module.import]/9: `module M; import M;`. -/
def selfImport : TranslationUnit :=
  { moduleDecl := some { name := { ident := "M" } }, imports := [{ target := .module_ { ident := "M" } }] }

#guard selfImport.isModuleImplementationUnit
#guard !selfImport.isModulePartition
-- error: cannot import `M` in its own unit
#guard !decide selfImport.selfImportRequirement.holds

/-- [module.import]/10: interface unit of `M1`: `export module M1; import M2;`. -/
def m1 : TranslationUnit :=
  { id := 1, moduleDecl := some { hasExport := true, name := { ident := "M1" } },
    imports := [{ target := .module_ { ident := "M2" } }] }

/-- Interface unit of `M2`: `export module M2; import M3;`. -/
def m2 : TranslationUnit :=
  { id := 2, moduleDecl := some { hasExport := true, name := { ident := "M2" } },
    imports := [{ target := .module_ { ident := "M3" } }] }

/-- Interface unit of `M3`: `export module M3; import M1;`. -/
def m3 : TranslationUnit :=
  { id := 3, moduleDecl := some { hasExport := true, name := { ident := "M3" } },
    imports := [{ target := .module_ { ident := "M1" } }] }

def cyclic : Program := [m1, m2, m3]

-- M1 depends on M2, M2 on M3, M3 on M1, and so M1 on itself: cyclic.
#guard decide (cyclic.InterfaceDependency m1 m2)
#guard decide (cyclic.InterfaceDependency m2 m3)
#guard decide (cyclic.InterfaceDependency m1 m3)
#guard decide (cyclic.InterfaceDependency m1 m1)
#guard !decide (cyclic.selfDependencyRequirement m1).holds
#guard match (cyclic.selfDependencyRequirement m1).onViolation with
  | .illFormed => true | _ => false

/-- [module.unit]/3 example: `export module A; export import :Foo;` exports the
partition `A:Foo`. -/
def aFoo : TranslationUnit :=
  { id := 1, moduleDecl := some { hasExport := true, name := { ident := "A" }, partition := some { ident := "Foo" } } }
def aPrimary : TranslationUnit :=
  { id := 2, moduleDecl := some { hasExport := true, name := { ident := "A" } },
    imports := [{ target := .partition { ident := "Foo" }, hasExport := true }] }

def a : Program := [aFoo, aPrimary]

#guard decide (a.partitionsExportedRequirement { ident := "A" }).holds
-- Without the export, the partition is unexported (no diagnostic required).
def a' : Program := [aFoo, { aPrimary with imports := [] }]
#guard !decide (a'.partitionsExportedRequirement { ident := "A" }).holds
#guard match (a'.partitionsExportedRequirement { ident := "A" }).onViolation with
  | .illFormedNDR => true | _ => false

end ImportExample

end CppStd.Modules.Part01
