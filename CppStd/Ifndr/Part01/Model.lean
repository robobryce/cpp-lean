import CppStd.Core
/-!
# Shared model for Annex [ifndr] (ill-formed, no diagnostic required)

Every entry of the annex has the shape: *if a program contains a certain
circumstance, the program is ill-formed, no diagnostic required*. The
circumstances are stated on a small abstract model of a program: translation
units, points, declarations, entities and the reachability relation of
[module.reach]. This file defines that model once; the rule files build
their predicates on it.
-/

namespace CppStd.Ifndr.Part01

/-! ## Translation units and points -/

/-- A translation unit is identified by its index in `Program.units`. -/
abbrev Tu := Nat

/-- A point in a program ([module.reach]/3, [basic.def.odr]): a translation
unit together with a position in it. A declaration at position `p` is
*prior to* the point `⟨u, q⟩` when `p ≤ q`. -/
structure Point where
  unit : Tu := 0
  pos : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A definition domain ([basic.def.odr]/4): the private module fragment of a
translation unit, or the portion of the unit excluding it. -/
structure DefDomain where
  unit : Tu := 0
  isPrivate : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A module unit ([module.unit], [module.interface], [module.part],
[module.global.frag]) as far as the annex needs it. -/
structure ModuleUnit where
  /-- Name of the module the unit is a unit of; `none` for a non-module
  translation unit. -/
  module : Option String := none
  /-- Whether the unit is a module interface unit (primary or partition)
  rather than an implementation unit. -/
  isInterface : Bool := false
  /-- Partition name ([module.part]); `none` for a primary module interface
  unit or an implementation unit that is not a partition. -/
  partition : Option String := none
  /-- Partitions of the same module directly exported by this unit via
  `export import`. -/
  exports : List String := []
  /-- Position at which a `private-module-fragment` begins, if any. -/
  privateStart : Option Nat := none
  /-- One past the last position in the translation unit. -/
  endPos : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- One past the last position of translation unit `u` of a list of module units. -/
def unitEndOf (units : List ModuleUnit) (u : Tu) : Nat := (units[u]?).map (·.endPos) |>.getD 0

/-- A plain (non-module) translation unit whose positions are `< n`. -/
def ModuleUnit.plain (n : Nat) : ModuleUnit := { endPos := n }

/-! ## Declarations -/

/-- The information about a declaration that the annex entries have in
common. Rule-specific declarations extend this structure. -/
structure Decl where
  /-- The entity declared ([basic.def], [basic.def.odr]/3): declarations of
  the same entity share it. -/
  entity : Nat := 0
  /-- Translation unit containing the declaration. -/
  unit : Tu := 0
  /-- Position of the declaration within its translation unit. -/
  pos : Nat := 0
  /-- The named module the declaration is attached to ([module.unit]/1);
  `none` means the global module. -/
  module : Option String := none
  /-- Whether the declaration is a definition ([basic.def]). -/
  isDefinition : Bool := false
  /-- Whether the declaration is discarded ([module.global.frag]). -/
  discarded : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The point at which a declaration is complete ([module.reach]/3 "appears
prior to"). -/
def Decl.point (d : Decl) : Point := ⟨d.unit, d.pos⟩

/-- An odr-use ([basic.def.odr]) of an entity at a point. -/
structure Use where
  entity : Nat := 0
  point : Point := {}
  /-- Whether the use appears in a discarded statement ([stmt.if]). -/
  discarded : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-! ## Programs and reachability -/

/-- A program: its translation units, declarations and uses, and the
reachability relation between translation units of [module.reach]/1–2, which
is a parameter here (`unitReach`). -/
structure Program (D : Type) where
  /-- Translation units; the unit with index `u` is `units[u]`. -/
  units : List ModuleUnit
  /-- Projection of a rule-specific declaration onto its common part. -/
  toDecl : D → Decl
  /-- All declarations of the program. -/
  decls : List D
  /-- All odr-uses in the program. -/
  uses : List Use := []
  /-- [module.reach]/1–2: translation unit `u` is reachable from point `p`. -/
  unitReach : Point → Tu → Bool
  /-- A translation unit is reachable from every point within it. -/
  unitReach_self : ∀ p, unitReach p p.unit = true

namespace Program

variable {D : Type} (P : Program D)

/-- The number of translation units. -/
def numUnits (P : Program D) : Nat := P.units.length

/-- The module unit with index `u`, if any. -/
def unit (P : Program D) (u : Tu) : Option ModuleUnit := P.units[u]?

/-- One past the last position of translation unit `u`. -/
def unitEnd (P : Program D) (u : Tu) : Nat := unitEndOf P.units u

/-- Position at which the private module fragment of `u` begins, if any. -/
def privateStart? (P : Program D) (u : Tu) : Option Nat := (P.unit u).bind (·.privateStart)

/-- The end point of a definition domain ([basic.def.odr]/4). -/
def domainEnd (P : Program D) (dd : DefDomain) : Point :=
  ⟨dd.unit, if dd.isPrivate then P.unitEnd dd.unit else (P.privateStart? dd.unit).getD (P.unitEnd dd.unit)⟩

/-- The definition domains of the program: the non-private portion of every
unit and the private module fragment of every unit that has one. -/
def domains (P : Program D) : List DefDomain :=
  P.units.zipIdx.flatMap fun (u, i) => [{ unit := i, isPrivate := false }] ++
    (match u.privateStart with
      | some _ => [{ unit := i, isPrivate := true }]
      | none => [])

/-- Whether a declaration appears within a private module fragment
([module.global.frag]). -/
def inPrivateFragment (P : Program D) (d : Decl) : Bool :=
  (P.privateStart? d.unit).any (· ≤ d.pos)

/-- [module.reach]/3: the declaration `d` is reachable from the non-synthesized
point `p` if `d` appears prior to `p` in the same translation unit, or `d` is
not discarded, appears in a translation unit reachable from `p`, and does not
appear within a private module fragment. -/
def reach (P : Program D) (p : Point) (d : Decl) : Bool :=
  (d.unit = p.unit && d.pos ≤ p.pos) ||
    (P.unitReach p d.unit && !d.discarded && !P.inPrivateFragment d)

/-- `reach` lifted to rule-specific declarations. -/
def reachD (P : Program D) (p : Point) (d : D) : Bool := P.reach p (P.toDecl d)

/-- Whether `d` is reachable from the end of definition domain `dd`. -/
def reachFromDomainEnd (P : Program D) (dd : DefDomain) (d : D) : Bool :=
  P.reachD (P.domainEnd dd) d

/-- Whether `d` is reachable from the end of translation unit `u`. -/
def reachFromUnitEnd (P : Program D) (u : Tu) (d : D) : Bool :=
  P.reachD ⟨u, P.unitEnd u⟩ d

/-- Whether `d` is reachable from the end of every definition domain of the
program. -/
def reachableFromEveryDomainEnd (P : Program D) (d : D) : Bool :=
  P.domains.all fun dd => P.reachFromDomainEnd dd d

/-- Whether `d` is odr-used outside of a discarded statement. -/
def odrUsed (P : Program D) (d : D) : Bool :=
  P.uses.any fun x => x.entity == (P.toDecl d).entity && !x.discarded

/-- Whether `d` is odr-used outside of a discarded statement at a point
within definition domain `dd`. -/
def odrUsedIn (P : Program D) (dd : DefDomain) (d : D) : Bool :=
  P.uses.any fun x =>
    x.entity == (P.toDecl d).entity && !x.discarded && x.point.unit = dd.unit &&
      P.inPrivateFragment { unit := x.point.unit, pos := x.point.pos } = dd.isPrivate

/-- Whether `d` is attached to a named module ([module.unit]/1). -/
def attachedToNamedModule (P : Program D) (d : D) : Bool := (P.toDecl d).module.isSome

/-- Whether `d₁` is reachable at the point of `d₂`. -/
def reachableAt (P : Program D) (d₁ d₂ : D) : Bool := P.reachD (P.toDecl d₂).point d₁

/-- [basic.def.odr]/5, [basic.link]/13: whether the prior declaration `d₁` is
reachable at the point of the later declaration `d₂`, or vice versa. If
neither is, no diagnostic is required for a mismatch between them. -/
def mutuallyReachable (P : Program D) (d₁ d₂ : D) : Bool :=
  P.reachableAt d₁ d₂ || P.reachableAt d₂ d₁

/-- Whether `d₁` and `d₂` are in different translation units. -/
def diffUnits (P : Program D) (d₁ d₂ : D) : Bool := (P.toDecl d₁).unit ≠ (P.toDecl d₂).unit

/-- Whether some pair of distinct declarations `d₁`, `d₂` (in list order)
satisfies `p`. -/
def anyPair (P : Program D) (p : D → D → Bool) : Bool :=
  P.decls.any fun d₁ => P.decls.any fun d₂ =>
    ((P.toDecl d₂).unit ≠ (P.toDecl d₁).unit || (P.toDecl d₁).pos ≠ (P.toDecl d₂).pos) && p d₁ d₂

/-- The candidate points at which reachability can change: the points of all
declarations and the ends of all translation units. -/
def candidatePoints (P : Program D) : List Point :=
  P.decls.map (fun d => (P.toDecl d).point) ++ P.units.zipIdx.map fun (_, i) => ⟨i, P.unitEnd i⟩

/-- Whether `d₁` and `d₂` are both reachable from some candidate point. -/
def commonReachable (P : Program D) (d₁ d₂ : D) : Bool :=
  P.candidatePoints.any fun q => P.reachD q d₁ && P.reachD q d₂

/-- Whether `d` is a first declaration of its entity: no other declaration
of the entity is reachable at the point of `d`
([dcl.contract.func.mismatched.contract.specifiers]). -/
def firstDeclaration (P : Program D) (d : D) : Bool :=
  P.decls.all fun d' => (P.toDecl d') == (P.toDecl d) ||
    (P.toDecl d').entity ≠ (P.toDecl d).entity || !P.reachableAt d' d

/-- [basic.def.odr]/5: a diagnostic for a violation involving the definitions
`d₁`, `d₂` is required only if the item is attached to a named module and a
prior definition is reachable at the point where a later definition occurs. -/
def diagnosticRequired (P : Program D) (d₁ d₂ : D) : Bool :=
  P.attachedToNamedModule d₁ && P.attachedToNamedModule d₂ && P.mutuallyReachable d₁ d₂

/-- The exemption clause shared by several entries ([basic.def.odr.maximum.one.def],
[basic.def.odr.definition.matches]): "is not attached to a named module or
has definitions that are not reachable from one another". -/
def noDiagnosticCondition (P : Program D) (d₁ d₂ : D) : Bool := !P.diagnosticRequired d₁ d₂

/-- Two declarations of the same entity in different translation units for
which no diagnostic is required: neither is reachable from the other. -/
def unreachablePair (P : Program D) (d₁ d₂ : D) : Bool :=
  (P.toDecl d₁).entity == (P.toDecl d₂).entity && !P.mutuallyReachable d₁ d₂

/-- Two declarations in the same translation unit: one is always reachable at
the point of the other. -/
theorem reach_sameUnit (P : Program D) (d d' : Decl) (h : d'.unit = d.unit) :
    P.reach d.point d' = true ∨ P.reach d'.point d = true := by
  rcases Nat.le_total d'.pos d.pos with hle | hlt
  · exact Or.inl (by simp [reach, Decl.point, h, hle])
  · exact Or.inr (by simp [reach, Decl.point, ← h, hlt])

theorem unreachablePair_diffUnits (P : Program D) (d₁ d₂ : D) (h : P.unreachablePair d₁ d₂ = true) :
    (P.toDecl d₁).unit ≠ (P.toDecl d₂).unit := by
  intro heq
  simp only [unreachablePair, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨_, h⟩
  simp only [mutuallyReachable, reachableAt, reachD] at h
  rcases P.reach_sameUnit (P.toDecl d₂) (P.toDecl d₁) heq with h' | h'
  · rw [h'] at h; simp at h
  · rw [h'] at h; simp at h

end Program

/-! ## Consequences -/

/-- States an annex rule: the circumstance `b` shall not hold, and a program
in which it holds is ill-formed, no diagnostic required. -/
def noDiagRule (b : Bool) : Requirement := ⟨b = false, Conformance.illFormedNDR⟩

/-- `noDiagRule` for a circumstance stated as a proposition. -/
def noDiagRuleP (c : Prop) : Requirement := ⟨¬c, Conformance.illFormedNDR⟩

theorem noDiagRule_eq (b : Bool) : (noDiagRule b).holds = (b = false) := rfl
theorem noDiagRuleP_eq (c : Prop) : (noDiagRuleP c).holds = (¬c) := rfl

/-- [module.reach]/3 for points: whether point `q` is reachable from point
`p`, i.e. `q` is prior to `p` in the same translation unit or lies in a
translation unit reachable from `p`. -/
def Program.reachPoint (P : Program D) (p q : Point) : Bool :=
  (q.unit = p.unit && q.pos ≤ p.pos) || P.unitReach p q.unit

/-- Every point is reachable from itself. -/
theorem Program.reachPoint_self (P : Program D) (p : Point) : P.reachPoint p p = true := by
  simp [reachPoint, P.unitReach_self p]

theorem noDiagRule_violated {b : Bool} (_h : b = true) : (noDiagRule b).onViolation = Conformance.illFormedNDR := rfl

/-! ## Programs with a direct import relation -/

/-- Paths of length at most `n` in a direct relation. -/
def reachableWithin (n : Nat) (imports : List (Tu × Tu)) (a b : Tu) : Bool :=
  match n with
  | 0 => a = b
  | k + 1 => a = b || imports.any fun e => e.1 = a && reachableWithin k imports e.2 b

theorem reachableWithin_self (n : Nat) (imports : List (Tu × Tu)) (a : Tu) :
    reachableWithin n imports a a = true := by
  cases n <;> simp [reachableWithin]

/-- A program whose reachability between translation units ([module.reach]/1–2)
is the reflexive transitive closure of a list of direct imports, each pair
being (importing unit, imported unit). -/
def Program.mkSimple (units : List ModuleUnit) (toDecl : D → Decl) (decls : List D)
    (uses : List Use := []) (imports : List (Tu × Tu) := []) : Program D where
  units := units
  toDecl := toDecl
  decls := decls
  uses := uses
  unitReach := fun p u => reachableWithin units.length imports p.unit u
  unitReach_self := fun _p => reachableWithin_self _ _ _

/-- A program of two plain translation units, each with 100 positions, and no
imports between them: the shape of most two-translation-unit examples. -/
def twoUnitProgram (toDecl : D → Decl) (decls : List D) (uses : List Use := []) : Program D :=
  Program.mkSimple [.plain 100, .plain 100] toDecl decls uses

end CppStd.Ifndr.Part01
