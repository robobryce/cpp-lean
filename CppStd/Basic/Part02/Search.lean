import CppStd.Basic.Part02.Linkage

/-!
# [basic.lookup.general]: name lookup, program points, single search, restrictions
-/

namespace CppStd.Basic.Part02

/-! ## [basic.lookup.general]/1: Name lookup -/

/-- What the declarations found by a lookup denote ([basic.lookup.general]/1). -/
inductive LookupOutcome where
  /-- No declarations found. -/
  | noDeclarations
  /-- All declarations found denote functions or function templates: an overload set. -/
  | overloadSet (ds : List Nat)
  /-- All declarations found denote the same entity. -/
  | singleEntity (e : CppStd.EntityId) (ds : List Nat)
  /-- The declarations do not all denote the same entity: ambiguous. -/
  | ambiguous (ds : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [basic.lookup.general]/1: the declarations found by name lookup form an
overload set if they all denote functions or function templates; otherwise
they must all denote the same entity. -/
def LookupOutcome.ofDeclarations (ds : List Decl) : LookupOutcome :=
  if ds.isEmpty then .noDeclarations
  else if ds.all (·.isFunction) then .overloadSet (ds.map (·.id))
  else if ds.all (·.entity == ds.head!.entity) then .singleEntity ds.head!.entity (ds.map (·.id))
  else .ambiguous (ds.map (·.id))

/-- [basic.lookup.general]/1: unless otherwise specified, the program is
ill-formed if no declarations are found, and ambiguous declarations make it
ill-formed. -/
def LookupOutcome.conformance (o : LookupOutcome) : CppStd.Conformance :=
  match o with
  | .noDeclarations | .ambiguous _ => .illFormed
  | .overloadSet _ | .singleEntity _ _ => .wellFormed

/-- The phases a use of a name goes through, in order ([basic.lookup.general]/1). -/
inductive LookupPhase where
  /-- Name lookup. -/
  | lookup
  /-- Function overload resolution, if applicable ([over.match], [over.over]). -/
  | overloadResolution
  /-- Access checking ([class.access]). -/
  | accessChecking
  /-- Use of the semantic properties introduced by the declarations. -/
  | use
  deriving Repr, DecidableEq, Inhabited

/-- Overload resolution takes place after name lookup succeeded; the access
rules are considered once lookup and overload resolution (if applicable) have
succeeded; semantic properties are used only after all three succeeded. -/
def LookupPhase.precedes : LookupPhase → LookupPhase → Bool
  | .lookup, .overloadResolution | .lookup, .accessChecking | .lookup, .use
  | .overloadResolution, .accessChecking | .overloadResolution, .use
  | .accessChecking, .use => true
  | _, _ => false

theorem LookupPhase.precedes_trans (a b c : LookupPhase) (h₁ : a.precedes b) (h₂ : b.precedes c) :
    a.precedes c := by
  cases a <;> cases b <;> cases c <;> simp [precedes] at *
theorem LookupPhase.precedes_antisymm (a b : LookupPhase) (h₁ : a.precedes b) : ¬b.precedes a := by
  revert h₁
  cases a <;> cases b <;> simp [precedes]
theorem LookupPhase.precedes_total (a b : LookupPhase) : a = b ∨ a.precedes b ∨ b.precedes a := by
  cases a <;> cases b <;> simp [precedes]

/-! ## [basic.lookup.general]/2: Program points and precedence -/

/-- A program point: a position between the tokens of a translation unit. -/
abbrev Point := Nat

namespace Program

/-- [basic.lookup.general]/2: `P` follows a declaration in the same translation
unit whose locus is before `P`. -/
def follows (_ : Program) (tu : Nat) (P : Point) (d : Decl) : Bool := d.tu == tu && d.locus < P

/-- The translation units imported by `tu`, directly or indirectly: a
`module-import-declaration` imports the named translation unit(s) and any
modules named by `export`ed `module-import-declaration`s within them,
recursively ([basic.lookup.general]/2 note). One step of the closure from `S`. -/
def importedUnitsStep (p : Program) (tu : Nat) (S : List Nat) : List Nat :=
  (S.flatMap fun u => u :: (if u == tu then (p.unit u).imports else (p.unit u).exportImports)).eraseDups

/-- The closure, computed with `n` steps. -/
def importedUnitsAux (p : Program) (tu : Nat) : Nat → List Nat
  | 0 => [tu]
  | n + 1 => p.importedUnitsStep tu (p.importedUnitsAux tu n)

/-- The translation units imported by `tu`, directly or indirectly, including `tu` itself. -/
def importedUnits (p : Program) (tu : Nat) : List Nat := p.importedUnitsAux tu (p.units.length + 1)

/-- Whether a declaration inhabits a namespace with internal linkage. -/
def inhabitsInternalLinkageNamespace (p : Program) (d : Decl) : Bool :=
  p.inhabitsNamespaceScope d && p.namespaceLinkage d.scope == .internal

/-- [basic.lookup.general]/2: a declaration *precedes* a program point `P` of
translation unit `tu` if `P` follows it, or it inhabits a class scope and is
reachable from `P`, or it appears in an imported translation unit `D` after
its `module-declaration` and before its `private-module-fragment`, and is
exported or belongs to the same module as `tu` without internal linkage. -/
def precedes (p : Program) (tu : Nat) (P : Point) (d : Decl) : Bool :=
  p.follows tu P d
  || (p.inhabitsClassScope d && p.reachable P d)
  || (d.tu != tu && (p.importedUnits tu).contains d.tu
      && !d.attrs.inGlobalModuleFragment && !d.attrs.inPrivateModuleFragment
      && (d.attrs.isExported
          || ((p.unit d.tu).module == (p.unit tu).module
              && !p.inhabitsInternalLinkageNamespace d && p.nameLinkage d != .internal)))

/-- Whether the declaration appears in the purview of its translation unit,
after the `module-declaration` (if any) and before the `private-module-fragment` (if any). -/
def inPurview (d : Decl) : Bool := !d.attrs.inGlobalModuleFragment && !d.attrs.inPrivateModuleFragment

end Program

/-! ## [basic.lookup.general]/3: Single search -/

namespace Program

/-- [basic.lookup.general]/3: a single search in scope `S` for name `N` from
program point `P` finds all declarations that precede `P` to which a name
that is the same as `N` is bound in `S`. A non-dependent `using-declarator`
is replaced by the declarations it names. -/
def singleSearch (p : Program) (tu : Nat) (P : Point) (S : Nat) (N : Name) : List Decl :=
  (p.bindingsIn S N).filter (p.precedes tu P ·) |>.flatMap fun d =>
    if d.isUsingDeclarator && !d.names.isEmpty then d.names.map p.decl else [d]

/-- A dependent or nameless `using-declarator` is left in place. -/
theorem singleSearch_keepsDependentUsing (p : Program) (tu P S : Nat) (N : Name) (d : Decl)
    (h : d ∈ p.bindingsIn S N) (h₁ : d.isUsingDeclarator) (h₂ : d.names.isEmpty)
    (hp : p.precedes tu P d) : d ∈ p.singleSearch tu P S N := by
  simp only [singleSearch, List.mem_filter, List.mem_flatMap]
  exact ⟨d, by simp [h, hp], by simp [h₁, h₂]⟩


end Program

/-! ## [basic.lookup.general]/4: Restrictions, hidden types and type-only lookup -/

/-- [basic.lookup.general]/4: after a restriction to certain kinds of
declarations, declarations of classes or enumerations are discarded if any
other declarations are found: a type is hidden by any other entity in its scope. -/
def discardHiddenTypes (ds : List Decl) : List Decl :=
  if ds.any (fun d => !d.isClassOrEnum) then ds.filter (fun d => !d.isClassOrEnum) else ds

/-- [basic.lookup.general]/4: in a type-only lookup only declarations of types
and of templates whose specializations are types are considered; a type alias
is discarded when its underlying entity is also found. -/
def discardAliasWithUnderlying (ds : List Decl) : List Decl :=
  let types := ds.filter (·.isTypeOrTypeTemplate)
  types.filter fun d =>
    match d.aliasOf with
    | none => true
    | some e => !types.any fun k => k.entity == e

/-- The result of a lookup after the restriction of the context: `allowed`
gives the kinds of declarations the context includes (the identity restriction
includes everything); a type-only lookup is one. -/
def applyRestriction (allowed : DeclKind → Bool) (typeOnly : Bool) (ds : List Decl) : List Decl :=
  let ds := ds.filter fun d => allowed d.kind
  if typeOnly then discardAliasWithUnderlying ds else discardHiddenTypes ds

/-- The unrestricted, non-type-only lookup leaves the hiding rule only. -/
theorem applyRestriction_none (ds : List Decl) :
    applyRestriction (fun _ => true) false ds = discardHiddenTypes ds := by
  simp [applyRestriction, List.filter_eq_self.mpr (fun _ _ => rfl)]

namespace HiddenTypeChecks

/-- A class declared in a scope is hidden by a variable of the same name
([basic.lookup.general]/4 note). -/

def intA : Decl := Decl.mkSimple 1 0 (.ordinary "A") .variable_ 1
def structA : Decl := Decl.mkSimple 2 0 (.ordinary "A") .class_ 2

#guard (discardHiddenTypes [structA]).map (·.id) == [2]
#guard (discardHiddenTypes [structA, intA]).map (·.id) == [1]
#guard (discardHiddenTypes [intA, structA]).map (·.id) == [1]
#guard (applyRestriction (fun _ => true) true [structA, intA]).map (·.id) == [2]
#guard (applyRestriction (fun _ => false) false [structA, intA]).map (·.id) == []

/-- An alias and its underlying entity: the alias is discarded in type-only lookup. -/
def aliasT : Decl := { Decl.mkSimple 3 0 (.ordinary "T") .typeAlias 3 with aliasOf := some ⟨2⟩ }
#guard (applyRestriction (fun _ => true) true [structA, aliasT]).map (·.id) == [2]
#guard (applyRestriction (fun _ => true) true [aliasT]).map (·.id) == [3]
#guard (discardAliasWithUnderlying [aliasT, intA]).map (·.id) == [3]
-- outside type-only lookup the alias hides the class, being "any other entity".
#guard (applyRestriction (fun _ => true) false [aliasT, structA]).map (·.id) == [3]

end HiddenTypeChecks

/-! ### Checks for [basic.lookup.general]/2 -/

namespace PrecedenceChecks

/-- `export module Q; export int sq(int i); int helper();` -/
def tuQ : TranslationUnit := { id := 0, module := 1, isInterface := true }
/-- `export module R; export import Q;` -/
def tuR : TranslationUnit := { id := 1, module := 2, isInterface := true, imports := [0], exportImports := [0] }
/-- `import R;` -/
def tuMain : TranslationUnit := { id := 2, module := 3, imports := [1, 3] }

def sq : Decl :=
  { Decl.mkSimple 1 0 (.ordinary "sq") .function 1 with tu := 0, attrs := { isExported := true } }

def helper : Decl := { Decl.mkSimple 2 0 (.ordinary "helper") .function 2 with tu := 0 }

/-- The three translation units of the example of [basic.lookup.general]/2. -/
def prog : Program :=
  { scopes := [{ id := 0, kind := .namespace }], units := [tuQ, tuR, tuMain], decls := [sq, helper] }

#guard prog.importedUnits 2 == [2, 1, 3, 0]
#guard prog.precedes 2 100 sq
-- `helper` is not exported and `Q` is not the module of the importing unit.
#guard !prog.precedes 2 100 helper
#guard !prog.precedes 0 0 sq
#guard prog.precedes 0 2 sq
-- A declaration of the same module that is not exported still precedes.
def sameModule : Decl := { helper with tu := 3 }
def progM : Program := { prog with units := [tuQ, tuR, tuMain, { id := 3, module := 3 }] }
#guard progM.precedes 2 100 sameModule
-- ... unless it has internal linkage.
#guard !progM.precedes 2 100 { sameModule with attrs := { isStatic := true } }
-- ... or inhabits a namespace with internal linkage.
def prog' : Program :=
  { progM with
    scopes := [{ id := 0, kind := .namespace },
      { id := 1, kind := .namespace, parent := some 0, ns := { unnamed := true } }] }
#guard !prog'.precedes 2 100 { sameModule with scope := 1 }
-- A declaration in a private module fragment does not precede.
#guard !prog.precedes 2 100 { sq with attrs := { isExported := true, inPrivateModuleFragment := true } }
#guard !prog.precedes 2 100 { sq with attrs := { isExported := true, inGlobalModuleFragment := true } }
-- A declaration in a class scope reachable from `P` precedes it.
def inClass : Decl := { helper with tu := 2, scope := 3, locus := 50 }
def progC : Program :=
  { prog with
    scopes := [{ id := 0, kind := .namespace }, { id := 3, kind := .class_, parent := some 0 }],
    reachable := fun P _ => P == 5 }
#guard progC.precedes 2 5 inClass
#guard !progC.precedes 2 6 inClass
-- A single search finds exactly the preceding declarations bound in the scope.
#guard (prog.singleSearch 0 100 0 (.ordinary "sq")).map (·.id) == [1]
#guard (prog.singleSearch 0 0 0 (.ordinary "sq")).map (·.id) == []
-- ... and `sq` is found in the main translation unit because it is exported by `Q`.
#guard (prog.singleSearch 2 100 0 (.ordinary "sq")).map (·.id) == [1]
#guard (prog.singleSearch 2 100 0 (.ordinary "helper")).map (·.id) == []

/-- A `using-declarator` is replaced by the declarations it names ([basic.lookup.general]/3]). -/
def base : Decl := Decl.mkSimple 10 0 (.ordinary "f") .function 10
def usingF : Decl :=
  { Decl.mkSimple 11 1 (.ordinary "f") .usingDeclarator 11 with names := [10], scope := 1 }
def progU : Program :=
  { scopes := [{ id := 0, kind := .namespace }, { id := 1, kind := .class_, parent := some 0 }],
    units := [{ id := 0 }], decls := [base, usingF] }
#guard (progU.singleSearch 0 100 1 (.ordinary "f")).map (·.id) == [10]
#guard (progU.singleSearch 0 100 0 (.ordinary "f")).map (·.id) == [10]
-- A dependent `using-declarator` names nothing and is found as itself.
#guard (progU.singleSearch 0 100 1 (.ordinary "g")).map (·.id) == []
def progU' : Program := { progU with decls := [base, { usingF with names := [] }] }
#guard (progU'.singleSearch 0 100 1 (.ordinary "f")).map (·.id) == [11]

-- [basic.lookup.general]/1: outcomes.
#guard LookupOutcome.ofDeclarations [] == .noDeclarations
#guard (LookupOutcome.ofDeclarations [base, { base with id := 12, entity := ⟨12⟩ }]).conformance =
  CppStd.Conformance.wellFormed
#guard (LookupOutcome.ofDeclarations [base, helper]).conformance = CppStd.Conformance.wellFormed
#guard (LookupOutcome.ofDeclarations [base, { base with kind := .variable_, entity := ⟨5⟩ }]).conformance =
  CppStd.Conformance.illFormed
#guard (LookupOutcome.ofDeclarations [{ helper with kind := .variable_ },
  { helper with kind := .variable_, entity := ⟨5⟩ }]).conformance = CppStd.Conformance.illFormed
#guard (LookupOutcome.ofDeclarations [helper, { helper with id := 12 }]).conformance =
  CppStd.Conformance.wellFormed
#guard (LookupOutcome.ofDeclarations [base, { base with id := 12, entity := ⟨12⟩ }]) =
  .overloadSet [10, 12]
#guard LookupOutcome.ofDeclarations [{ helper with kind := .variable_ },
  { helper with kind := .variable_, entity := ⟨5⟩ }] = .ambiguous [2, 2]
#guard LookupOutcome.ofDeclarations [helper, { helper with entity := ⟨5⟩ }] = .overloadSet [2, 2]

end PrecedenceChecks

end CppStd.Basic.Part02
