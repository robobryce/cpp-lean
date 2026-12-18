import CppStd.Modules.Part01.Common

/-!
# [module.unit] Module units and purviews

The grammar of `module-declaration`, read as a parser over a token list, and
the rules of [module.unit]/1–7.
-/

namespace CppStd.Modules.Part01

/-! ## Grammar -/

/-- `module-name` and `module-partition` ([module.unit]):
`opt(module-name-qualifier) identifier`, where `module-name-qualifier` is a
nonempty `identifier .`-sequence. Parses from the front of a token list. -/
def parseModuleName : List String → Option (ModuleName × List String)
  | i :: rest =>
    if isPlainIdentifier i then
      let rec go (qual : List String) (ident : String) : List String →
          Option (ModuleName × List String)
        | "." :: i' :: rest' => if isPlainIdentifier i' then go (qual ++ [ident]) i' rest' else none
        | rest' => some (⟨qual, ident⟩, rest')
      go [] i rest
    else none
  | [] => none

/-- An `attribute-specifier-seq` as a sequence of `[[ attribute ]]` groups. -/
def parseAttributes : List String → Option (List Attribute × List String)
  | "[[" :: a :: "]]" :: rest =>
      match parseAttributes rest with
      | some (as, r) => some (⟨a, 0⟩ :: as, r)
      | none => none
  | ts => some ([], ts)

/-- `module-declaration` ([module.unit]):
`opt(export-keyword) module-keyword module-name opt(module-partition)
opt(attribute-specifier-seq) ;`. -/
def parseModuleDeclaration : List String → Option (ModuleDeclaration × List String)
  | "export" :: rest => parseRest true rest
  | rest => parseRest false rest
where
  /-- After the (absent or consumed) `export-keyword`. -/
  parseRest (hasExport : Bool) : List String → Option (ModuleDeclaration × List String)
    | "module" :: r =>
        match parseModuleName r with
        | some (n, r) =>
            let (part, r) :=
              match r with
              | ":" :: r' => match parseModuleName r' with
                | some (pn, r'') => (some pn, r'')
                | none => (none, r)  -- ill-formed; the `;` check below then fails
              | _ => (none, r)
            match parseAttributes r with
            | some (attrs, ";" :: r') => some (⟨hasExport, n, part, attrs⟩, r')
            | _ => none
        | none => none
    | _ => none

/-- The whole token list must be exactly a module-declaration. -/
def moduleDeclaration? (ts : List String) : Option ModuleDeclaration :=
  (parseModuleDeclaration ts).bind fun (d, r) => if r.isEmpty then some d else none

#guard moduleDeclaration? ["export", "module", "A", ";"] = some { hasExport := true, name := { ident := "A" } }
#guard moduleDeclaration? ["module", "A", ":", "Foo", ";"] =
  some { name := { ident := "A" }, partition := some { ident := "Foo" } }
#guard moduleDeclaration? ["module", "A", ":", "Internals", ";"] = some { name := { ident := "A" }, partition := some { ident := "Internals" } }
#guard moduleDeclaration? ["module", "A", ";"] = some { name := { ident := "A" } }
#guard moduleDeclaration? ["export", "module", "std", ".", "io", ":", "fmt", "[[", "attr", "]]", ";"] =
  some { hasExport := true, name := { qualifier := ["std"], ident := "io" },
         partition := some { ident := "fmt" }, attrs := [{ name := "attr" }] }
#guard moduleDeclaration? ["module", "A"] = none
#guard moduleDeclaration? ["export", "import", "A", ";"] = none
#guard moduleDeclaration? ["module", "A", ".", ";"] = none

/-! ## [module.unit]/1 -/

/-- [module.unit]/1: the identifiers `module` and `import` shall not appear as
`identifier`s in the module-name or the module-partition. -/
def ModuleDeclaration.usesModuleKeywords (d : ModuleDeclaration) : Bool :=
  d.name.usesModuleKeywords || d.partition.any (·.usesModuleKeywords)

/-- Every name in the declaration is a well-formed dotted sequence of
identifiers. -/
def ModuleDeclaration.namesWellFormed (d : ModuleDeclaration) : Bool :=
  d.name.isWellFormed && d.partition.all (·.isWellFormed)

/-- [module.unit]/1: a module-declaration shall not specify a reserved module
name; no diagnostic is required. -/
def ModuleDeclaration.specifiesReservedName (d : ModuleDeclaration) : Bool := d.name.isReserved

/-- The shall-rules on a module-declaration. The diagnostic is required for
malformed names ([syntax], [lex.name]) and not for reserved names. -/
def ModuleDeclaration.requirements (d : ModuleDeclaration) : List CppStd.Requirement :=
  [{ holds := d.namesWellFormed = true, onViolation := .illFormed },
   { holds := d.usesModuleKeywords = false, onViolation := .illFormed },
   { holds := d.specifiesReservedName = false, onViolation := .illFormedNDR }]

/-- Conformance of a module-declaration. -/
def ModuleDeclaration.conformance (d : ModuleDeclaration) : CppStd.Conformance :=
  if !d.namesWellFormed || d.usesModuleKeywords then .illFormed
  else if d.specifiesReservedName then .illFormedNDR else .wellFormed

theorem ModuleDeclaration.conformance_iff (d : ModuleDeclaration) :
    d.conformance = .wellFormed ↔ ∀ r ∈ d.requirements, r.holds := by
  unfold ModuleDeclaration.conformance ModuleDeclaration.requirements
  by_cases h1 : d.namesWellFormed = true
  · by_cases h2 : d.usesModuleKeywords = true
    · simp [h1, h2]
    · have e1 : (!d.namesWellFormed || d.usesModuleKeywords) = false := by simp [h1, h2]
      rw [e1]
      by_cases h3 : d.specifiesReservedName = true
      · simp [h3]
      · simp [h1, h2, h3]
  · have e1 : (!d.namesWellFormed || d.usesModuleKeywords) = true := by simp [h1]
    rw [e1]
    simp [h1]

/-- A reserved module name shall not be specified; the reservation says for
whom it is reserved ([module.unit]/1). -/
theorem ModuleDeclaration.reserved_not_specifiable (d : ModuleDeclaration)
    (h : d.conformance = .wellFormed) : d.name.reservation = none := by
  have hall := (ModuleDeclaration.conformance_iff d).1 h
  have h3 : d.specifiesReservedName = false :=
    hall { holds := d.specifiesReservedName = false, onViolation := .illFormedNDR } (by
      rw [ModuleDeclaration.requirements]; simp)
  unfold ModuleDeclaration.specifiesReservedName ModuleName.isReserved at h3
  simp only [Bool.or_eq_false_iff] at h3
  unfold ModuleName.reservation
  split
  · rfl
  · next h =>
    exfalso
    have hb : d.name.isReserved = true := by
      cases hb : d.name.isReserved with
      | true => rfl
      | false => rw [hb] at h; simp at h
    unfold ModuleName.isReserved at hb
    rw [Bool.or_eq_true] at hb
    rcases hb with h | h
    · rw [h3.1] at h; simp at h
    · rw [h3.2] at h; simp at h

#guard (moduleDeclaration? ["export", "module", "A", ";"]).any (·.conformance = .wellFormed)
#guard (moduleDeclaration? ["export", "module", "std", ";"]).any (·.conformance = .illFormedNDR)
#guard (moduleDeclaration? ["export", "module", "import", ";"]).any (·.conformance = .illFormed)

/-! ## [module.unit]/2, [module.unit]/3 -/

/-- [module.unit]/2: a named module shall contain exactly one primary module
interface unit; no diagnostic is required. -/
def Program.primaryInterfaceRequirement (p : Program) (m : ModuleName) : CppStd.Requirement :=
  ⟨((p.namedModule m).filter TranslationUnit.isPrimaryModuleInterfaceUnit).length = 1, .illFormedNDR⟩

/-- The primary module interface unit of `m` in `p`, if it is the only one. -/
def Program.primaryInterfaceUnit? (p : Program) (m : ModuleName) : Option TranslationUnit :=
  match p.namedModule m |>.filter TranslationUnit.isPrimaryModuleInterfaceUnit with
  | [u] => some u
  | _ => none

theorem Program.primaryInterfaceUnit?_eq (p : Program) (m : ModuleName) :
    (p.primaryInterfaceRequirement m).holds ↔ ∃ u, p.primaryInterfaceUnit? m = some u := by
  unfold primaryInterfaceRequirement primaryInterfaceUnit?
  cases h : (p.namedModule m).filter TranslationUnit.isPrimaryModuleInterfaceUnit with
  | nil => simp
  | cons u us =>
    simp only [List.length_cons]
    cases us with
    | nil => simp
    | cons u' us' => simp

/-- The module partitions of a named module, one per module partition unit. -/
def Program.partitions (p : Program) (m : ModuleName) : List ModuleName :=
  ((p.namedModule m).filter TranslationUnit.isModulePartition).map (fun u => (u.partition).getD {})

/-- [module.unit]/3: a named module shall not contain multiple module
partitions with the same module-partition; no diagnostic is required. -/
def Program.distinctPartitionsRequirement (p : Program) (m : ModuleName) : CppStd.Requirement :=
  ⟨(p.partitions m).Nodup, .illFormedNDR⟩

/-- The interface partitions of `m`: module partitions that are module
interface units. -/
def Program.interfacePartitions (p : Program) (m : ModuleName) : List TranslationUnit :=
  (p.namedModule m).filter fun u => u.isModulePartition && u.isModuleInterfaceUnit

end CppStd.Modules.Part01

namespace CppStd.Modules.Part01

/-! ## [module.unit]/5: purviews -/

/-- The declaration an item is, if any. -/
def Item.decl? : Item → Option Declaration
  | .declaration d _ => some d
  | .moduleDeclaration _ => none

/-- [module.unit]/5: the purview of a named module `m` is the set of module
unit purviews of `m`'s module units. -/
def Program.modulePurview (p : Program) (m : ModuleName) : List (List Item) :=
  (p.namedModule m).map TranslationUnit.purview

/-- A declaration appears in the purview of named module `m`. -/
def Program.inModulePurview (p : Program) (m : ModuleName) (d : Declaration) : Bool :=
  (p.modulePurview m).any fun items => items.any (·.decl? == some d)

/-- [module.unit]/5: a declaration in the purview of a module unit appears in
the purview of its module. -/
theorem inModulePurview_of_unit (p : Program) (u : TranslationUnit) (h : u ∈ p)
    (hm : u.isModuleUnit = true) (d : Declaration)
    (hd : ∃ i, i ∈ u.purview ∧ i.decl? = some d) :
    p.inModulePurview (u.moduleName.getD {}) d = true := by
  rcases u with ⟨uid, gmf, md, decls, priv, hd', im, pim⟩
  unfold Program.inModulePurview Program.modulePurview TranslationUnit.moduleName
  cases md with
  | none => simp [TranslationUnit.isModuleUnit] at hm
  | some m =>
    simp only [Option.map_some, Option.getD_some]
    rw [List.any_eq_true]
    let v : TranslationUnit := ⟨uid, gmf, some m, decls, priv, hd', im, pim⟩
    refine ⟨TranslationUnit.purview v, ?_, ?_⟩
    · have hu : v ∈ p.namedModule m.name := by
        unfold Program.namedModule
        apply List.mem_filter.mpr; refine ⟨h, ?_⟩
        simp [v, TranslationUnit.isModuleUnit, TranslationUnit.moduleName]
      exact List.mem_map_of_mem hu
    · rw [List.any_eq_true]
      rcases hd with ⟨i, hi, hdi⟩
      exact ⟨i, hi, by simp [hdi]⟩

/-! ## [module.unit]/6: the global module and attachment -/

/-- [module.unit]/6: a module is either a named module or the global module. -/
inductive Module where
  /-- The global module: the collection of all global-module-fragments and all
  translation units that are not module units. -/
  | global
  /-- A named module. -/
  | named (m : ModuleName)
  deriving Repr, DecidableEq, Inhabited

/-- The translation units of the global module: those that are not module units. -/
def Program.globalModuleUnits (p : Program) : List TranslationUnit :=
  p.filter fun u => !u.isModuleUnit

/-- Declarations in the purview of the global module: those in the global
module fragments and in translation units that are not module units
([module.unit]/6). -/
def Program.inGlobalModulePurview (p : Program) (d : Declaration) : Bool :=
  p.any fun u => (!u.isModuleUnit && u.containsDecl d) || u.gmfDecls.contains d

/-- The global module has no module interface unit and is not introduced by
any module-declaration ([module.unit]/6 note). -/
theorem globalModule_noInterfaceUnit (p : Program) (u : TranslationUnit)
    (h : u ∈ p.globalModuleUnits) : u.isModuleInterfaceUnit = false ∧ u.moduleDecl = none := by
  have hb := (List.mem_filter.mp h).2
  rcases u with ⟨_, gmf, md, decls, priv, hdr⟩
  cases md with
  | none => exact ⟨rfl, rfl⟩
  | some d => exact absurd hb (by simp [TranslationUnit.isModuleUnit])

/-- [module.unit]/6, second bullet: the declaration is attached to the global
module because it declares a namespace whose name has external linkage,
declares a type alias, declares a namespace alias, or appears within a
linkage-specification ([dcl.link]). -/
def Declaration.attachesToGlobalModule (d : Declaration) : Bool :=
  (match d.category with
    | .namespace (some _) .external => true
    | .typeAlias | .namespaceAlias => true
    | _ => false) || d.inLinkageSpecification

/-- [module.unit]/6: the module a declaration is attached to. A non-dependent
friend declaration nominating as described is attached to the module of its
friend (`friendModule`); otherwise the second bullet applies; otherwise the
module in whose purview it appears (`surrounding`). -/
def Declaration.attachedTo (d : Declaration) (surrounding friendModule : Module) : Module :=
  if match d.category with
     | .friend false n => n.attachesToFriend
     | _ => false then friendModule
  else if d.attachesToGlobalModule then .global else surrounding

namespace Declaration

/-- A friend that follows the first bullet is attached to the friend's module,
whatever its surroundings. -/
theorem attachedTo_friend (n : FriendNomination) (hn : n.attachesToFriend = true)
    (s f : Module) (d : Declaration) (hd : d.category = .friend false n) :
    d.attachedTo s f = f := by
  rw [attachedTo, hd]; simp [hn]

/-- A declaration with external-linkage namespace, alias or linkage-specification
is attached to the global module whatever its surroundings and even if it is
a friend that does not follow the first bullet. -/
theorem attachedTo_global (d : Declaration) (h : d.attachesToGlobalModule = true) (s f : Module)
    (hf : (match d.category with | .friend false n => n.attachesToFriend | _ => false) = false) :
    d.attachedTo s f = .global := by
  rw [attachedTo]; simp [hf, h]

/-- A dependent friend or a friend with plain declarator-id / bare
elaborated-type-specifier nomination is attached like any other declaration. -/
theorem attachedTo_friendOther (d : Declaration) (s f : Module)
    (hf : (match d.category with | .friend false n => n.attachesToFriend | _ => false) = false)
    (hg : d.attachesToGlobalModule = false) : d.attachedTo s f = s := by
  rw [attachedTo]; simp [hf, hg]

end Declaration

/-! ## [module.unit]/7: implicit import -/

/-- [module.unit]/7: a module-declaration that contains neither an
`export-keyword` nor a `module-partition`. -/
def ModuleDeclaration.implicitlyImportsPrimary (d : ModuleDeclaration) : Bool :=
  !d.hasExport && d.partition.isNone

/-- [module.unit]/7: such a module-declaration implicitly imports the primary
module interface unit of the module as if by a module-import-declaration. -/
def TranslationUnit.implicitImports (u : TranslationUnit) : List ModuleName :=
  match u.moduleDecl with
  | some d => if d.implicitlyImportsPrimary then [d.name] else []
  | none => []

/-- Only module units whose module-declaration has neither `export-keyword`
nor `module-partition` implicitly import something: their own module. -/
theorem implicitImports_eq (u : TranslationUnit) :
    u.implicitImports = [u.moduleName.getD {}] ↔
      u.isModuleUnit = true ∧ u.moduleDecl.any ModuleDeclaration.implicitlyImportsPrimary = true := by
  rcases u with ⟨_, gmf, md, decls, priv, hdr⟩
  unfold TranslationUnit.implicitImports
  cases md with
  | none => simp [TranslationUnit.isModuleUnit, TranslationUnit.moduleName]
  | some d =>
    by_cases h : d.implicitlyImportsPrimary = true
    · simp [h, TranslationUnit.isModuleUnit, TranslationUnit.moduleName]
    · simp [h]

-- [module.unit]/7 example: `module B;` implicitly imports `B`, the
-- partition units do not.
#guard (moduleDeclaration? ["module", "B", ";"]).any ModuleDeclaration.implicitlyImportsPrimary
#guard !(moduleDeclaration? ["module", "B", ":", "X1", ";"]).any ModuleDeclaration.implicitlyImportsPrimary
#guard !(moduleDeclaration? ["export", "module", "B", ";"]).any ModuleDeclaration.implicitlyImportsPrimary
#guard ({ moduleDecl := moduleDeclaration? ["module", "B", ";"] } : TranslationUnit).implicitImports =
  [{ ident := "B" }]

end CppStd.Modules.Part01
