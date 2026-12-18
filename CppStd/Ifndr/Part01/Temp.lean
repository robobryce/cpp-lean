import CppStd.Ifndr.Part01.Model

/-! # [ifndr.temp]: Templates — instantiation, specialization and points of
instantiation. -/

namespace CppStd.Ifndr.Part01

/-! ## [temp.pre.reach.def] -/

/-- A declaration of a templated entity ([temp.pre]). -/
structure TemplateDecl extends Decl where
  /-- Whether the declaration is of a template or a member of a template. -/
  templated : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- How a specialization of a template comes into existence. -/
inductive InstKind where
  /-- Implicit instantiation ([temp.inst]). -/
  | implicit
  /-- Explicit instantiation declaration (`extern template`). -/
  | explicitDeclaration
  /-- Explicit instantiation definition. -/
  | explicitDefinition
  deriving Repr, DecidableEq, Inhabited

/-- An instantiation of the specialization of entity `e` for some template
arguments, at some point. -/
structure Inst where
  entity : Nat := 0
  point : Point := {}
  kind : InstKind := .implicit
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.temp]/1 [temp.pre.reach.def]: a templated entity is implicitly
instantiated in a definition domain from whose end no definition of it is
reachable, and it is not explicitly instantiated (definition) anywhere. -/
def reachDefViolation (P : Program TemplateDecl) (insts : List Inst) : Bool :=
  insts.any fun i =>
    i.kind == .implicit &&
      !(P.decls.any fun d => (P.toDecl d).entity == i.entity && (P.toDecl d).isDefinition &&
        P.reachPoint i.point (P.toDecl d).point) &&
      !insts.any fun j => j.entity == i.entity && j.kind == .explicitDefinition

/-- [temp.pre.reach.def]: ill-formed, no diagnostic required. -/
def reachDefRule (P : Program TemplateDecl) (insts : List Inst) : Requirement :=
  noDiagRule (reachDefViolation P insts)

/-- Example [ifndr.temp]/2: `"a.h"` declares `f`, `"a.cpp"` calls `f<int>`. -/
def reachDefExample : Program TemplateDecl :=
  Program.mkSimple [.plain 100, .plain 100] TemplateDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, templated := true } ] : List TemplateDecl)
    (imports := [(1, 0)])

#guard reachDefViolation reachDefExample [{ entity := 1, point := ⟨1, 5⟩ }] = true
#guard reachDefViolation reachDefExample [{ entity := 1, point := ⟨1, 5⟩, kind := .explicitDefinition }] = false
#guard reachDefViolation reachDefExample
    [{ entity := 1, point := ⟨1, 5⟩ }, { entity := 1, point := ⟨1, 6⟩, kind := .explicitDefinition }] = false
#guard reachDefViolation
    (Program.mkSimple [.plain 100, .plain 100] TemplateDecl.toDecl
      [{ entity := 1, unit := 0, pos := 0, templated := true, isDefinition := true }] (imports := [(1, 0)]))
    [{ entity := 1, point := ⟨1, 5⟩ }] = false

/-! ## Partial specializations -/

/-- A partial specialization of a template ([temp.spec.partial]): it may
be selected for some template arguments, and has a specialization order
with respect to the others. -/
structure PartialSpec (A : Type) where
  /-- The declaration of the partial specialization. -/
  declaration : Decl := {}
  /-- Whether the specialization applies to the template arguments. -/
  applies : A → Bool := fun _ => false
  /-- More specialized partial specializations have a higher priority
  ([temp.spec.partial]/... , [temp.func.order]). -/
  priority : Nat := 0
  deriving Inhabited

instance : BEq (PartialSpec A) := ⟨fun x y => x.declaration == y.declaration⟩

/-- The partial specializations that match the arguments, most specialized
first. -/
def matchingPartials (ps : List (PartialSpec A)) (a : A) : List (PartialSpec A) :=
  List.mergeSort (ps.filter fun p => p.applies a) (fun x y => y.priority ≤ x.priority)

/-- [temp.spec.partial]/2: the partial specialization selected for arguments
`a` among the available ones: the most specialized matching one; `none` if
there is none or if the choice is ambiguous. -/
def selectSorted : List (PartialSpec A) → Option (PartialSpec A)
  | p :: q :: _ => if p.priority == q.priority then none else some p
  | [p] => some p
  | [] => none

def selectPartial (ps : List (PartialSpec A)) (a : A) : Option (PartialSpec A) :=
  selectSorted (matchingPartials ps a)

theorem selectPartial_consistent (ps : List (PartialSpec A)) (a : A) (h : selectPartial ps a = some p) :
    p.applies a = true ∧ p ∈ ps := by
  have mem : ∀ p' ∈ matchingPartials ps a, p'.applies a = true ∧ p' ∈ ps := by
    intro p' hp'
    have := List.mem_filter.mp (List.mem_mergeSort.mp hp')
    exact ⟨this.2, this.1⟩
  simp only [selectPartial] at h
  cases hp : matchingPartials ps a with
  | nil => rw [hp] at h; simp [selectSorted] at h
  | cons p' rest =>
    rw [hp] at h
    cases rest with
    | nil =>
      simp only [selectSorted, List.mem_singleton] at h ⊢
      have hp' : p' = p := Option.some.inj h
      subst hp'
      exact mem p' (by rw [hp]; simp)
    | cons _ _ =>
      simp only [selectSorted] at h
      split at h
      · simp at h
      · have hp' : p' = p := Option.some.inj h
        subst hp'
        exact mem p' (by rw [hp]; simp)

/-- [ifndr.temp]/3 [temp.arg.template.sat.constraints],
[ifndr.temp]/11 [temp.spec.partial.general.partial.reachable]: a partial
specialization that would be selected for arguments `a` at point `q` is not
reachable from `q` (a different one, or none, is selected among the
reachable ones). -/
def unreachableSelectedPartial (P : Program D) (toPartial : D → PartialSpec A) (q : Point) (a : A) : Bool :=
  selectPartial (P.decls.map toPartial) a != selectPartial ((P.decls.filter fun d => P.reachD q d).map toPartial) a

/-- [temp.arg.template.sat.constraints]: ill-formed, no diagnostic required. -/
def satConstraintsRule (P : Program D) (toPartial : D → PartialSpec A) (insts : List (A × Point)) : Requirement :=
  noDiagRule (insts.any fun (a, q) => unreachableSelectedPartial P toPartial q a)

/-- [temp.spec.partial.general.partial.reachable]: ill-formed, no diagnostic
required. -/
def partialReachableRule (P : Program D) (toPartial : D → PartialSpec A) (uses : List (A × Point)) : Requirement :=
  noDiagRule (uses.any fun (a, q) => unreachableSelectedPartial P toPartial q a)

/-- Template arguments of the examples: `int`, `int*`, `long`. -/
inductive Arg where
  | intT
  | intP
  | long
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Example [ifndr.temp]/12: `"a.cpp"` uses `A<int*>` and the partial
specialization `A<T*>` is declared in `"b.cpp"`, which `"a.cpp"` does not
import. -/
def partialExample : Program (PartialSpec Arg) :=
  Program.mkSimple [.plain 100, .plain 100] (fun p : PartialSpec Arg => p.declaration)
    ([ { declaration := { entity := 1, unit := 0, pos := 0 }, applies := fun _ => true, priority := 0 },
       { declaration := { entity := 1, unit := 1, pos := 0 }, applies := fun t => t == .intP, priority := 1 } ] :
      List (PartialSpec Arg))

#guard unreachableSelectedPartial partialExample id ⟨0, 10⟩ Arg.intT = false
#guard unreachableSelectedPartial partialExample id ⟨0, 11⟩ Arg.intP = true
#guard unreachableSelectedPartial partialExample id ⟨1, 11⟩ Arg.intP = false
#guard selectPartial (partialExample.decls.map id) Arg.intP == some (partialExample.decls[1]!)
#guard selectPartial ((partialExample.decls.filter fun d => partialExample.reachD ⟨0, 11⟩ d).map id)
    Arg.intP == some (partialExample.decls[0]!)

/-! ## [temp.expl.spec.unreachable.declaration] -/

/-- An explicit specialization ([temp.expl.spec]). -/
structure ExplSpec (A : Type) where
  /-- The declaration. -/
  declaration : Decl := {}
  /-- The template arguments of the specialization. -/
  args : List A := []
  deriving Inhabited

/-- [ifndr.temp]/39 [temp.expl.spec.unreachable.declaration]: an implicit
instantiation of a template would occur for arguments `a` at point `q`, and
an explicit specialization for `a` exists that is not reachable from `q`. -/
def unreachableExplSpecViolation [BEq A] (P : Program (ExplSpec A)) (insts : List (List A × Point)) : Bool :=
  insts.any fun (a, q) =>
    !(P.decls.any fun s => s.args == a && P.reachD q s) &&
      P.decls.any fun s => s.args == a

/-- [temp.expl.spec.unreachable.declaration]: ill-formed, no diagnostic
required. -/
def unreachableExplSpecRule [BEq A] (P : Program (ExplSpec A)) (insts : List (List A × Point)) : Requirement :=
  noDiagRule (unreachableExplSpecViolation P insts)

/-- Example [ifndr.temp]/40. -/
def unreachableExplSpecExample : Program (ExplSpec Arg) :=
  Program.mkSimple [.plain 100, .plain 100, .plain 100] (fun s : ExplSpec Arg => s.declaration)
    ([ { declaration := { entity := 1, unit := 1, pos := 0 }, args := [Arg.intT] } ] : List (ExplSpec Arg))

#guard unreachableExplSpecViolation unreachableExplSpecExample [([Arg.intT], ⟨2, 0⟩)] = true
#guard unreachableExplSpecViolation unreachableExplSpecExample [([Arg.intT], ⟨1, 1⟩)] = false
#guard unreachableExplSpecViolation unreachableExplSpecExample [([Arg.long], ⟨2, 0⟩)] = false

/-! ## [temp.expl.spec.missing.definition] -/

/-- [ifndr.temp]/41 [temp.expl.spec.missing.definition]: an explicit
specialization is declared but not defined, and the specialization is
odr-used. -/
def explSpecMissingDefinitionViolation (P : Program D) (explSpec : D → Bool) (uses : List Use) : Bool :=
  P.decls.any fun d =>
    explSpec d && !(P.toDecl d).isDefinition &&
      !(P.decls.any fun d' => (P.toDecl d').entity == (P.toDecl d).entity && (P.toDecl d').isDefinition) &&
      uses.any fun u => u.entity == (P.toDecl d).entity && !u.discarded

/-- [temp.expl.spec.missing.definition]: ill-formed, no diagnostic required. -/
def explSpecMissingDefinitionRule (P : Program D) (explSpec : D → Bool) (uses : List Use) : Requirement :=
  noDiagRule (explSpecMissingDefinitionViolation P explSpec uses)

/-- Example [ifndr.temp]/42. -/
def explSpecExample : Program Decl :=
  twoUnitProgram id [{ entity := 1, unit := 0, pos := 0 }] [{ entity := 1, point := ⟨0, 1⟩ }]

#guard explSpecMissingDefinitionViolation explSpecExample (fun _ => true) explSpecExample.uses = true
#guard explSpecMissingDefinitionViolation explSpecExample (fun _ => false) explSpecExample.uses = false
#guard explSpecMissingDefinitionViolation { explSpecExample with decls := [explSpecExample.decls[0]!, { explSpecExample.decls[0]! with isDefinition := true }] } (fun _ => true) explSpecExample.uses = false

/-! ## [temp.explicit.decl.implicit.inst] -/

/-- [ifndr.temp]/37 [temp.explicit.decl.implicit.inst]: an entity is the
subject of an explicit instantiation declaration, is used in a way that would
cause an implicit instantiation, and is not the subject of an explicit
instantiation definition anywhere in the program. -/
def explicitDeclViolation (insts : List Inst) : Bool :=
  insts.any fun i =>
    i.kind == .explicitDeclaration &&
      insts.any fun j => j.entity == i.entity && j.kind == .implicit &&
      !insts.any fun k => k.entity == i.entity && k.kind == .explicitDefinition

/-- [temp.explicit.decl.implicit.inst]: ill-formed, no diagnostic required. -/
def explicitDeclRule (insts : List Inst) : Requirement := noDiagRule (explicitDeclViolation insts)

/-- Example [ifndr.temp]/38: `extern template class std::vector<int>;` and a
use of `std::vector<int>()`. -/
def explicitDeclExample : List Inst :=
  [{ entity := 1, kind := .explicitDeclaration }, { entity := 1, point := ⟨0, 3⟩, kind := .implicit }]

#guard explicitDeclViolation explicitDeclExample = true
#guard explicitDeclViolation (explicitDeclExample ++ [{ entity := 1, kind := .explicitDefinition }]) = false
#guard explicitDeclViolation [explicitDeclExample[0]!] = false

/-! ## [temp.point.diff.pt.diff.meaning] -/

/-- A point of instantiation of a specialization ([temp.point]) with the
meaning the specialization has there. -/
structure Poi where
  /-- The specialization. -/
  spec : Nat := 0
  point : Point := {}
  /-- The meaning (selected specialization, [basic.def.odr]) at that point. -/
  meaning : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- [temp.point]/... : a specialization for a class template has at most one
point of instantiation within a translation unit. -/
def classPoiConsistent (pois : List Poi) : Bool :=
  pois.zipIdx.all fun (p, i) => pois.zipIdx.all fun (q, j) =>
    !(i < j && p.spec == q.spec && p.point.unit == q.point.unit)

/-- [ifndr.temp]/33 [temp.point.diff.pt.diff.meaning]: two points of
instantiation of a specialization in different translation units give it
different meanings. -/
def diffMeaningViolation (pois : List Poi) : Bool :=
  pois.zipIdx.any fun (p, i) =>
    pois.zipIdx.any fun (q, j) =>
      !(i == j) && p.spec == q.spec && p.point.unit != q.point.unit && p.meaning != q.meaning

/-- [temp.point.diff.pt.diff.meaning]: the program is ill-formed, no
diagnostic required. -/
def diffMeaningRule (pois : List Poi) : Requirement := noDiagRule (diffMeaningViolation pois)

/-- Example [ifndr.temp]/34: `is_complete<X>` is `false_type` in `"a.cpp"`
and `true_type` in `"b.cpp"`. -/
def diffMeaningExample : List Poi :=
  [{ spec := 1, point := ⟨0, 5⟩, meaning := 0 }, { spec := 1, point := ⟨1, 5⟩, meaning := 1 }]

#guard diffMeaningViolation diffMeaningExample = true
#guard classPoiConsistent diffMeaningExample = true
#guard diffMeaningViolation [diffMeaningExample[0]!, { diffMeaningExample[1]! with meaning := 0 }] = false
#guard classPoiConsistent [diffMeaningExample[0]!, { diffMeaningExample[1]! with point := ⟨0, 6⟩ }] = false

end CppStd.Ifndr.Part01
