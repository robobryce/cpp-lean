import CppStd.Modules.Part01.Context
import CppStd.Modules.Part01.GlobalFrag

/-!
# [module.reach]: reachability
-/

namespace CppStd.Modules.Part01

/-! ## [module.reach]/1: necessarily reachable translation units -/

/-- The position in a unit's items at which its imports begin: after the
global module fragment and the module-declaration. -/
def TranslationUnit.importsStartPos (u : TranslationUnit) : Nat :=
  (u.gmf.getD []).length + (if u.isModuleUnit then 1 else 0)

/-- [module.reach]/1: a translation unit `U` is necessarily reachable from a
point `P` if `U` is a module interface unit on which the translation unit
containing `P` has an interface dependency, or the translation unit containing
`P` imports `U`, in either case prior to `P`. -/
def Program.necessarilyReachableB (p : Program) (P : Point) (U : TranslationUnit) : Bool :=
  (p[P.tu]?).any fun V =>
    decide (V.importsStartPos ≤ P.pos) &&
      (U.isModuleInterfaceUnit && decide (p.InterfaceDependency V U) || decide (p.Imports V U))

/-- [module.reach]/1, as a proposition. -/
def Program.NecessarilyReachable (p : Program) (P : Point) (U : TranslationUnit) : Prop :=
  p.necessarilyReachableB P U = true

instance (p : Program) (P : Point) (U : TranslationUnit) : Decidable (p.NecessarilyReachable P U) :=
  inferInstanceAs (Decidable (p.necessarilyReachableB P U = true))

theorem Program.NecessarilyReachable_iff (p : Program) (P : Point) (U : TranslationUnit) :
    p.NecessarilyReachable P U ↔ ∃ V, p[P.tu]? = some V ∧ V.importsStartPos ≤ P.pos ∧
      ((U.isModuleInterfaceUnit = true ∧ p.InterfaceDependency V U) ∨ p.Imports V U) := by
  unfold Program.NecessarilyReachable necessarilyReachableB
  constructor
  · intro h
    rcases (Option.any_eq_true _ _).mp h with ⟨V, hV, hb⟩
    refine ⟨V, hV, ?_, ?_⟩
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
    · have h' := (Bool.and_eq_true_iff.mp hb).2
      rcases Bool.or_eq_true_iff.mp h' with h' | h'
      · exact Or.inl ⟨(Bool.and_eq_true_iff.mp h').1, of_decide_eq_true (Bool.and_eq_true_iff.mp h').2⟩
      · exact Or.inr (of_decide_eq_true h')
  · rintro ⟨V, hV, hpos, h⟩
    refine (Option.any_eq_true _ _).mpr ⟨V, hV, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos, ?_⟩⟩
    rcases h with ⟨hU, hd⟩ | hi
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨hU, decide_eq_true hd⟩))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hi))

/-- Necessarily reachable units are in the program. -/
theorem Program.NecessarilyReachable_mem (p : Program) (P : Point) (U : TranslationUnit)
    (h : p.NecessarilyReachable P U) : U ∈ p := by
  rcases p.NecessarilyReachable_iff P U |>.mp h with ⟨V, hV, hpos, (⟨_, hd⟩ | hi)⟩
  · obtain ⟨k, hk, hkU⟩ := hd
    exact List.mem_of_getElem? hkU
  · obtain ⟨k, hk, hkU⟩ := (p.imports_iff V U).mp hi
    exact List.mem_of_getElem? hkU

/-- A module interface unit on which the unit of `P` has an interface
dependency is necessarily reachable from every point after the imports. -/
theorem Program.necessarilyReachable_of_dependency (p : Program) (P : Point) {V U : TranslationUnit}
    (hV : p[P.tu]? = some V) (hpos : V.importsStartPos ≤ P.pos)
    (hU : U.isModuleInterfaceUnit = true) (hd : p.InterfaceDependency V U) :
    p.NecessarilyReachable P U :=
  p.NecessarilyReachable_iff P U |>.mpr ⟨V, hV, hpos, Or.inl ⟨hU, hd⟩⟩

/-- An imported unit is necessarily reachable from every point after the
imports. -/
theorem Program.necessarilyReachable_of_import (p : Program) (P : Point) {V U : TranslationUnit}
    (hV : p[P.tu]? = some V) (hpos : V.importsStartPos ≤ P.pos) (hi : p.Imports V U) :
    p.NecessarilyReachable P U :=
  p.NecessarilyReachable_iff P U |>.mpr ⟨V, hV, hpos, Or.inr hi⟩

/-- Transmitted imports are import declarations of the transmitting unit. -/
theorem Program.transmittedImports_subset (p : Program) (u w : TranslationUnit) :
    p.transmittedImports u w ⊆ w.imports ++ w.privateImports := by
  intro i hi
  simp only [transmittedImports] at hi
  rcases List.mem_append.mp hi with h | h
  · exact List.mem_filter.mp h |>.1
  · split at h
    · exact List.mem_append.mpr (Or.inl (List.mem_filter.mp h |>.1))
    · exact absurd h (by simp)

/-- Imports are interface dependencies. -/
theorem Program.imports_interfaceDependency (p : Program) (V U : TranslationUnit) (hi : p.Imports V U) :
    p.InterfaceDependency V U := by
  refine p.imports_induction V (p.InterfaceDependency V) ?_ ?_ U hi
  · intro i hi v hv
    exact p.interfaceDependency_direct V i hi hv
  · intro w _ hd i hi v hv
    exact p.interfaceDependency_trans hd (p.transmittedImports_subset V w hi) hv

/-! ## [module.reach]/2: reachable translation units -/

/-- The translation units reachable from a point `P`: all necessarily
reachable ones, and possibly additional translation units on which `P` has an
interface dependency; which additional units are reachable is unspecified. -/
structure ReachableUnits (p : Program) (P : Point) where
  /-- The reachable translation units. -/
  units : List TranslationUnit
  /-- All necessarily reachable translation units are reachable. -/
  necessarily : ∀ U, p.NecessarilyReachable P U → U ∈ units
  /-- Additional translation units have an interface dependency from `P`. -/
  additional : ∀ U ∈ units, ∃ V, p[P.tu]? = some V ∧ p.InterfaceDependency V U
  /-- Which additional translation units are reachable, and under what
  circumstances, is unspecified ([module.reach]/2). -/
  behavior : CppStd.BehaviorClass := .unspecified

/-- The least choice of reachable units: exactly the necessarily reachable
ones, which is always permitted. -/
def Program.minimalReachableUnits (p : Program) (P : Point) : ReachableUnits p P where
  units := p.filter (fun U => decide (p.NecessarilyReachable P U))
  necessarily := by
    intro U h
    exact List.mem_filter.mpr ⟨p.NecessarilyReachable_mem P U h, decide_eq_true h⟩
  additional := by
    intro U hU
    have h := of_decide_eq_true (List.mem_filter.mp hU).2
    rcases p.NecessarilyReachable_iff P U |>.mp h with ⟨V, hV, hpos, (⟨_, hd⟩ | hi)⟩
    · exact ⟨V, hV, hd⟩
    · exact ⟨V, hV, p.imports_interfaceDependency V U hi⟩

/-! ## [module.reach]/3: declarations reachable from a point -/

/-- The declarations appearing in the unit of `P` prior to `P`. -/
def Program.declarationsPrior (p : Program) (P : Point) : List Declaration :=
  match p[P.tu]? with
  | some V => (V.items.take P.pos).flatMap (fun it => (it.decl?).toList)
  | none => []

/-- Whether `D` is in the private-module-fragment of a unit. -/
def Declaration.inPrivateFragmentOf (D : Declaration) (U : TranslationUnit) : Bool :=
  (U.priv.getD []).contains D

/-- [module.reach]/3: a declaration `D` is reachable from a point `P` if `P`
is non-synthesized and either `D` appears prior to `P` in the same translation
unit, or `D` is not discarded, appears in a translation unit reachable from
`P`, and does not appear within a private-module-fragment; or `D` is the
injected declaration for which `P` is the corresponding synthesized point. -/
def Program.declarationReachableFrom (p : Program) (P : Point) (units : List TranslationUnit)
    (D : Declaration) : Prop :=
  (P.isOrdinary = true ∧
    (D ∈ p.declarationsPrior P ∨
      (∃ U ∈ units, ¬ D.discarded {} U ∧ D ∈ U.allDeclarations ∧ !D.inPrivateFragmentOf U))) ∨
    P.injected = some D.id

instance (p : Program) (P : Point) (units : List TranslationUnit) (D : Declaration) :
    Decidable (p.declarationReachableFrom P units D) := by
  unfold Program.declarationReachableFrom
  infer_instance

/-- [module.reach]/3 example: the injected declaration of a synthesized point
is reachable from it. -/
theorem Program.declarationReachableFrom_injected (p : Program) (P : Point) (units : List TranslationUnit)
    (D : Declaration) (h : P.injected = some D.id) : p.declarationReachableFrom P units D :=
  Or.inr h

/-- A reachable declaration either appears prior to `P` in the same unit, is
an injected declaration, or appears undiscarded outside any private module
fragment of a reachable unit. -/
theorem Program.declarationReachableFrom_cases (p : Program) (P : Point) (units : List TranslationUnit)
    {D : Declaration} (h : p.declarationReachableFrom P units D) :
    D ∈ p.declarationsPrior P ∨ P.injected = some D.id ∨
      ∃ U ∈ units, ¬ D.discarded {} U ∧ D ∈ U.allDeclarations ∧ !D.inPrivateFragmentOf U := by
  rcases h with ⟨_, h | h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Declarations that appear only within private module fragments are not
reachable from a point they do not precede ([module.private.frag]/2,
[module.reach]/3). -/
theorem Program.not_reachable_of_only_in_private (p : Program) (P : Point) (units : List TranslationUnit)
    {D : Declaration} (h : ∀ U ∈ units, D ∈ U.allDeclarations → D.inPrivateFragmentOf U = true)
    (hprior : D ∉ p.declarationsPrior P) (hinj : P.injected ≠ D.id) :
    ¬ p.declarationReachableFrom P units D := by
  rintro hreach
  rcases p.declarationReachableFrom_cases P units hreach with h | h | ⟨U, hU, _, hmem, hpriv⟩
  · exact hprior h
  · exact hinj h
  · rw [h U hU hmem] at hpriv
    exact absurd hpriv (by simp)

/-! ## [module.reach]/4, /5: reachable declarations -/

/-- [module.reach]/4: a declaration is reachable in a context if it is
reachable from any point in the instantiation context. -/
def Program.Reachable (p : Program) (ctx : List Point) (unitsAt : Point → List TranslationUnit)
    (D : Declaration) : Prop :=
  ∃ P ∈ ctx, p.declarationReachableFrom P (unitsAt P) D

instance (p : Program) (ctx : List Point) (unitsAt : Point → List TranslationUnit)
    (D : Declaration) : Decidable (p.Reachable ctx unitsAt D) :=
  inferInstanceAs (Decidable (∃ P ∈ ctx, p.declarationReachableFrom P (unitsAt P) D))

/-- [module.reach]/5: the accumulated properties of all reachable declarations
of an entity within a context: the declarations of the entity reachable in the
context, whose union determines the behavior of the entity in that context. -/
def Program.accumulatedProperties (p : Program) (ctx : List Point) (unitsAt : Point → List TranslationUnit)
    (e : EntityId) : List Declaration :=
  (p.flatMap (·.allDeclarations)).filter (fun D =>
    D.declaresEntity == some e && decide (p.Reachable ctx unitsAt D))

/-- Whether an entity has a reachable definition in a context. -/
def Program.hasReachableDefinition (p : Program) (ctx : List Point) (unitsAt : Point → List TranslationUnit)
    (e : EntityId) : Prop :=
  ∃ D, D.isDefinition = true ∧ D.declaresEntity = some e ∧ p.Reachable ctx unitsAt D

/-- Whether a declaration is visible to unqualified name lookup from a point:
it is exported, or appears earlier in the same translation unit. -/
def Program.visibleToLookup (p : Program) (P : Point) (units : List TranslationUnit) (D : Declaration) : Prop :=
  D ∈ p.declarationsPrior P ∨
    (∃ U ∈ units, D ∈ U.allDeclarations ∧ D.isExported U.isHeaderUnit ∧ !D.inPrivateFragmentOf U)

instance (p : Program) (P : Point) (units : List TranslationUnit) (D : Declaration) :
    Decidable (p.visibleToLookup P units D) :=
  inferInstanceAs (Decidable (D ∈ p.declarationsPrior P ∨
    (∃ U ∈ units, D ∈ U.allDeclarations ∧ D.isExported U.isHeaderUnit ∧ !D.inPrivateFragmentOf U)))

/-! ## Examples -/

namespace ReachExample

/-- [module.reach]/6 example, translation unit #1: `export module A;
struct X {}; export using Y = X;` -/
def a : TranslationUnit :=
  { id := 1, moduleDecl := some { hasExport := true, name := { ident := "A" } },
    decls := [
      { id := 1, declaresEntity := some { id := 1 }, declaresClass := some { id := 1 }, isDefinition := true },
      { id := 2, declaresEntity := some { id := 2 }, category := .typeAlias, withinExport := true }] }

/-- Translation unit #2: `import A; Y y; X x;` -/
def user : TranslationUnit :=
  { id := 2, imports := [{ target := .module_ { ident := "A" } }],
    decls := [
      { id := 3, declaresEntity := some { id := 3 }, isFunctionOrVariable := true, names := [{ id := 2 }] },
      { id := 4, declaresEntity := some { id := 4 }, isFunctionOrVariable := true, names := [{ id := 1 }] }] }

def prog : Program := [a, user]

/-- The point before `X x;` in translation unit #2. -/
def atX : Point := ⟨1, 1, none⟩

/-- The reachable units from `atX`: `A` is necessarily reachable (imported). -/
def units : ReachableUnits prog atX := prog.minimalReachableUnits atX

#guard decide (prog.NecessarilyReachable atX a)
#guard decide (prog.declarationReachableFrom atX units.units (a.decls[0]!))
-- `X` is reachable but not visible to unqualified lookup; `Y` is both.
#guard !decide (prog.visibleToLookup atX units.units (a.decls[0]!))
#guard decide (prog.visibleToLookup atX units.units (a.decls[1]!))

end ReachExample

end CppStd.Modules.Part01
