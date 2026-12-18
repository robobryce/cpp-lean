import CppStd.Modules.Part01.Unit
import CppStd.Modules.Part01.Interface

/-!
# [module.private.frag]: private module fragment
-/

namespace CppStd.Modules.Part01

/-! ## Grammar -/

-- `private-module-fragment`: `module-keyword : private ; opt(declaration-seq)`.
def parsePrivateModuleFragment : List String → Option (List String)
  | "module" :: ":" :: "private" :: ";" :: rest => some rest
  | _ => none

#guard parsePrivateModuleFragment ["module", ":", "private", ";", "int", "x", ";"] = some ["int", "x", ";"]
#guard parsePrivateModuleFragment ["module", ":", "private"] = none

/-! ## [module.private.frag]/1 -/

/-- [module.private.frag]/1: a private-module-fragment shall appear only in a
primary module interface unit. -/
def TranslationUnit.privateFragmentRequirement (u : TranslationUnit) : CppStd.Requirement :=
  ⟨u.priv.isNone ∨ u.isPrimaryModuleInterfaceUnit, .illFormed⟩

/-- [module.private.frag]/1: a module unit with a private-module-fragment
shall be the only module unit of its module; no diagnostic is required. -/
def Program.privateFragmentOnlyUnitRequirement (p : Program) (u : TranslationUnit) : CppStd.Requirement :=
  { holds := u.priv.isNone ∨ ∀ m, u.moduleName = some m → p.namedModule m == [u],
    onViolation := .illFormedNDR }

instance (u : TranslationUnit) : Decidable u.privateFragmentRequirement.holds :=
  inferInstanceAs (Decidable (u.priv.isNone ∨ u.isPrimaryModuleInterfaceUnit))

instance (p : Program) (u : TranslationUnit) : Decidable (p.privateFragmentOnlyUnitRequirement u).holds :=
  inferInstanceAs (Decidable (u.priv.isNone ∨ ∀ m, u.moduleName = some m → p.namedModule m == [u]))

-- The declarations of the private module fragment of a translation unit.
def TranslationUnit.privateDeclarations (u : TranslationUnit) : List Declaration := (u.priv.getD [])

/- [module.private.frag]/2: a private-module-fragment ends the portion of the
module interface unit that can affect the behavior of other translation units.
Its presence affects the points described in [module.context] and the
reachability of the declarations within it ([module.reach]/3): they are not
reachable from any other translation unit. -/

/-! ## [module.private.frag]/3: example -/

namespace PrivateFragExample

-- `export module A;` with a private module fragment.
def a : TranslationUnit :=
  { id := 1, moduleDecl := some { hasExport := true, name := { ident := "A" } },
    decls := [
      -- `export inline void fn_e();`
      { id := 1, declaresEntity := some { id := 1 }, isFunctionOrTemplate := true, isInline := true, withinExport := true },
      -- `inline void fn_m();`
      { id := 2, declaresEntity := some { id := 2 }, isFunctionOrTemplate := true, isInline := true },
      -- `static void fn_s();`
      { id := 3, declaresEntity := some { id := 3 }, isFunctionOrTemplate := true, nameLinkage := some .internal },
      -- `export struct X;`
      { id := 4, declaresEntity := some { id := 4 }, declaresClass := some { id := 4 }, withinExport := true },
      -- `export void g(X *x) { fn_s(); }`
      { id := 5, declaresEntity := some { id := 5 }, isFunctionOrTemplate := true, isDefinition := true,
        withinExport := true, names := [{ id := 4 }], namesFunction := [{ id := 3 }] },
      -- `export X *factory();`
      { id := 6, declaresEntity := some { id := 6 }, isFunctionOrTemplate := true, withinExport := true,
        names := [{ id := 4 }] }],
    priv := some [
      -- `struct X {};`
      { id := 7, declaresEntity := some { id := 4 }, declaresClass := some { id := 4 }, isDefinition := true },
      -- `X *factory() { return new X(); }`
      { id := 8, declaresEntity := some { id := 6 }, isFunctionOrTemplate := true, isDefinition := true,
        names := [{ id := 4 }] },
      -- `void fn_e() {}`
      { id := 9, declaresEntity := some { id := 1 }, isFunctionOrTemplate := true, isDefinition := true },
      -- `void fn_m() {}`
      { id := 10, declaresEntity := some { id := 2 }, isFunctionOrTemplate := true, isDefinition := true },
      -- `void fn_s() {}`
      { id := 11, declaresEntity := some { id := 3 }, isFunctionOrTemplate := true, isDefinition := true }] }

/-- The definition of the exported inline function `fn_e` shall appear
before the private module fragment ([dcl.inline], [module.private.frag]/2). -/
def definitionBeforePrivateRequirement (u : TranslationUnit) (d : Declaration) : CppStd.Requirement :=
  { holds := !(d.isInline && d.isFunctionOrTemplate && d.withinExport) ||
      u.privateDeclarations.all (·.declaresEntity ≠ d.declaresEntity),
    onViolation := .illFormed }

/-- The definition of a non-exported inline function shall appear in the
translation unit, before the private module fragment. -/
def nonExportedInlineBeforePrivateRequirement (u : TranslationUnit) (d : Declaration) : CppStd.Requirement :=
  { holds := !(d.isInline && d.isFunctionOrTemplate && !d.withinExport) ||
      u.privateDeclarations.all (·.declaresEntity ≠ d.declaresEntity),
    onViolation := .illFormed }

instance (u : TranslationUnit) (d : Declaration) : Decidable (definitionBeforePrivateRequirement u d).holds :=
  inferInstanceAs (Decidable (!(d.isInline && d.isFunctionOrTemplate && d.withinExport) ||
      u.privateDeclarations.all (·.declaresEntity ≠ d.declaresEntity)))

instance (u : TranslationUnit) (d : Declaration) :
    Decidable (nonExportedInlineBeforePrivateRequirement u d).holds :=
  inferInstanceAs (Decidable (!(d.isInline && d.isFunctionOrTemplate && !d.withinExport) ||
      u.privateDeclarations.all (·.declaresEntity ≠ d.declaresEntity)))

-- `A` is a primary module interface unit, so it may have a private module fragment.
#guard a.isPrimaryModuleInterfaceUnit
#guard decide a.privateFragmentRequirement.holds
-- `fn_e` and `fn_m` are defined only after `module :private;`: errors.
#guard !decide (definitionBeforePrivateRequirement a a.decls[0]!).holds
#guard !decide (nonExportedInlineBeforePrivateRequirement a a.decls[1]!).holds
-- `fn_s` is not inline, so the rule does not apply to it.
#guard decide (definitionBeforePrivateRequirement a a.decls[2]!).holds
-- `struct X` is not exported from the private fragment: the declaration of
-- `X` in the purview is exported, its definition is not.
#guard a.exportedDeclarations.any (·.declaresEntity == some { id := 4 })
#guard !(a.privateDeclarations.filter (fun d => d.withinExport)).any (·.declaresEntity == some { id := 4 })

-- A module implementation unit may not have a private module fragment.
#guard !decide ({ a with moduleDecl := some { name := { ident := "A" } } } : TranslationUnit).privateFragmentRequirement.holds

end PrivateFragExample

end CppStd.Modules.Part01
