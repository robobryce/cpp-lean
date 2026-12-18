import CppStd.Templates.Part01.Constr.Core

/-!
# Atomic identity and subsumption ([temp.constr.atomic]/2, [temp.constr.fold]/5,
[temp.constr.order])
-/

namespace CppStd.Templates.Part01

/-! ## Identity of atomic constraints -/

/--
[temp.constr.atomic]/2: two atomic constraints are *identical* if formed from
the same appearance of the same expression and their parameter mappings
map the parameters to the same template arguments (so the template-ids over
the hypothetical template are the same). Concept-dependent constraints, being
atomic constraints whose expression is a concept-id, follow the same rule
(the concept-id must be the same).
-/
def atomsIdentical : Constraint → Constraint → Bool
  | .atomic e₁ m₁, .atomic e₂ m₂ => e₁ == e₂ && decide (MappingEquiv m₁ m₂)
  | .conceptDep ci₁ m₁, .conceptDep ci₂ m₂ => ci₁ == ci₂ && decide (MappingEquiv m₁ m₂)
  | _, _ => false

/-- Whether a constraint is a leaf (atomic, concept-dependent or fold expanded). -/
def atomsIdentical_refl : Constraint → Bool
  | .atomic _ _ => true
  | .conceptDep _ _ => true
  | _ => false

theorem atomsIdentical_refl_leaf {a : Constraint} (h : atomsIdentical_refl a = true) :
    atomsIdentical a a = true := by
  cases a with
  | atomic e m => simp [atomsIdentical, MappingEquiv.refl]
  | conceptDep ci m => simp [atomsIdentical, MappingEquiv.refl]
  | _ => simp [atomsIdentical_refl] at h

theorem MappingEquiv.of_decide {m₁ m₂ : ParamMapping} (h : decide (MappingEquiv m₁ m₂) = true) :
    MappingEquiv m₁ m₂ := by
  exact of_decide_eq_true h

theorem atomsIdentical_symm {a b : Constraint} (h : atomsIdentical a b = true) :
    atomsIdentical b a = true := by
  cases a with
  | atomic e₁ m₁ =>
    cases b with
    | atomic e₂ m₂ =>
      simp only [atomsIdentical, Bool.and_eq_true, beq_iff_eq] at h
      simp [atomsIdentical, h.1.symm, MappingEquiv.of_decide h.2 |>.symm]
    | _ => simp [atomsIdentical] at h
  | conceptDep ci₁ m₁ =>
    cases b with
    | conceptDep ci₂ m₂ =>
      simp only [atomsIdentical, Bool.and_eq_true, beq_iff_eq] at h
      simp [atomsIdentical, h.1.symm, MappingEquiv.of_decide h.2 |>.symm]
    | _ => simp [atomsIdentical] at h
  | _ => simp [atomsIdentical] at h

/-! ## Fold expanded constraints -/

/--
[temp.constr.fold]/5: two fold expanded constraints are *compatible for
subsumption* if their constraints both contain an equivalent unexpanded pack,
i.e. a template parameter appearing in the parameter mappings of both. Two
fold constraints over no parameter at all are trivially compatible.
-/
def compatibleForSubsumption (a b : Constraint) : Bool :=
  match a, b with
  | .fold _ c₁, .fold _ c₂ =>
      (c₁.targets.any fun p => c₂.targets.contains p) || (c₁.targets.isEmpty && c₂.targets.isEmpty)
  | _, _ => false

/-! ## Disjunctive and conjunctive normal form -/

/--
The disjunctive clauses of a constraint ([temp.constr.order]/1 footnote): a
disjunction of conjunctions of leaves (fold expanded, concept-dependent or
atomic constraints). `A ∧ (B ∨ C)` has clauses `A ∧ B` and `A ∧ C`.
-/
def dnfClauses : Constraint → List (List Constraint)
  | c@(Constraint.atomic _ _) => [[c]]
  | c@(Constraint.conceptDep _ _) => [[c]]
  | c@(Constraint.fold _ _) => [[c]]
  | .conj a b => (dnfClauses a).flatMap fun pa => (dnfClauses b).map fun pb => pa ++ pb
  | .disj a b => dnfClauses a ++ dnfClauses b

/-- The conjunctive clauses of a constraint: a conjunction of disjunctions of
leaves. `A ∧ (B ∨ C)` has clauses `A` and `B ∨ C`. -/
def cnfClauses : Constraint → List (List Constraint)
  | c@(Constraint.atomic _ _) => [[c]]
  | c@(Constraint.conceptDep _ _) => [[c]]
  | c@(Constraint.fold _ _) => [[c]]
  | .disj a b => (cnfClauses a).flatMap fun pa => (cnfClauses b).map fun pb => pa ++ pb
  | .conj a b => cnfClauses a ++ cnfClauses b

theorem mem_dnfClauses_self (c : Constraint) (h : atomsIdentical_refl c = true) : [c] ∈ dnfClauses c := by
  cases c with
  | atomic _ _ | conceptDep _ _ | fold _ _ => simp [dnfClauses]
  | _ => simp [atomsIdentical_refl] at h

theorem mem_cnfClauses_self (c : Constraint) (h : atomsIdentical_refl c = true) : [c] ∈ cnfClauses c := by
  cases c with
  | atomic _ _ | conceptDep _ _ | fold _ _ => simp [cnfClauses]
  | _ => simp [atomsIdentical_refl] at h

/-! ## Subsumption -/

mutual

/-- [temp.constr.order]/1: a disjunctive clause `Pᵢ` subsumes a conjunctive
clause `Qⱼ` if some leaf of `Pᵢ` subsumes some leaf of `Qⱼ`. Leaves are
compared by `leafSubsumesF`; the four definitions are mutually recursive
through fold expanded constraints and `fuel` bounds that nesting. -/
def clauseSubsumesF (fuel : Nat) (pa pb : List Constraint) : Bool :=
  pa.any fun a => pb.any fun b => leafSubsumesF fuel a b
  termination_by fuel * 4 + 1
  decreasing_by all_goals omega

/-- Every disjunctive clause of `p` subsumes the conjunctive clause `Qⱼ`. -/
def dnfSubsumesF (fuel : Nat) (p : Constraint) (Qj : List Constraint) : Bool :=
  (dnfClauses p).all fun Pi => clauseSubsumesF fuel Pi Qj
  termination_by fuel * 4 + 2
  decreasing_by all_goals omega

/-- `subsumesF fuel p q`: `p` subsumes `q` if every disjunctive clause of `p`
subsumes every conjunctive clause of `q`. -/
def subsumesF (fuel : Nat) (p q : Constraint) : Bool :=
  (cnfClauses q).all fun Qj => dnfSubsumesF fuel p Qj
  termination_by fuel * 4 + 3
  decreasing_by all_goals omega

/--
Leaf subsumption: an atomic (or concept-dependent) constraint subsumes
another iff they are identical ([temp.constr.order]/1); a fold expanded
constraint subsumes another if they are compatible for subsumption, have the
same fold operator, and its constraint subsumes theirs.
-/
def leafSubsumesF : Nat → Constraint → Constraint → Bool
  | 0, _, _ => false
  | fuel + 1, .fold op₁ c₁, .fold op₂ c₂ =>
      op₁ == op₂ && compatibleForSubsumption (.fold op₁ c₁) (.fold op₂ c₂) && subsumesF fuel c₁ c₂
  | fuel + 1, a, b => atomsIdentical a b
  termination_by fuel _ _ => fuel * 4
  decreasing_by all_goals omega

end

/-! ### Subsumption is reflexive ([temp.constr.order]/1: "every constraint subsumes itself") -/

theorem any_contains_self (a : ParamId) (l : List ParamId) :
    (a :: l).any (fun x => (a :: l).contains x) = true := by
  simp

theorem compatibleForSubsumption_self (op : FoldOp) (c : Constraint) :
    compatibleForSubsumption (.fold op c) (.fold op c) = true := by
  simp only [compatibleForSubsumption]
  cases h : c.targets with
  | nil => simp
  | cons p t => rw [any_contains_self]; simp

theorem atomsIdentical_self_leaf (fuel : Nat) (e : CExpr) (m : ParamMapping) :
    leafSubsumesF (fuel + 1) (.atomic e m) (.atomic e m) = true := by
  simp [leafSubsumesF, atomsIdentical, MappingEquiv.refl]

theorem subsumesF_unfold (fuel : Nat) (p q : Constraint) :
    subsumesF fuel p q = true ↔
      ∀ Qj ∈ cnfClauses q, ∀ Pi ∈ dnfClauses p,
        ∃ x ∈ Pi, ∃ y ∈ Qj, leafSubsumesF fuel x y = true := by
  simp only [subsumesF, dnfSubsumesF, clauseSubsumesF, List.all_eq_true, List.any_eq_true]

/-- Nesting depth of fold expanded constraints. -/
def Constraint.depth : Constraint → Nat
  | .atomic _ _ | .conceptDep _ _ => 1
  | .conj a b | .disj a b => max a.depth b.depth
  | .fold _ c => c.depth + 1

theorem dnfClauses_conj_mem {a b : Constraint} {Pi : List Constraint}
    (hPi : Pi ∈ dnfClauses (.conj a b)) :
    ∃ pa pb, pa ∈ dnfClauses a ∧ pb ∈ dnfClauses b ∧ Pi = pa ++ pb := by
  obtain ⟨pa, hpa, hpb⟩ := List.mem_flatMap.mp hPi
  obtain ⟨pb, hpb, hEq⟩ := List.mem_map.mp hpb
  exact ⟨pa, pb, hpa, hpb, hEq.symm⟩

theorem cnfClauses_disj_mem {a b : Constraint} {Qj : List Constraint}
    (hQj : Qj ∈ cnfClauses (.disj a b)) :
    ∃ qa qb, qa ∈ cnfClauses a ∧ qb ∈ cnfClauses b ∧ Qj = qa ++ qb := by
  obtain ⟨qa, hqa, hqb⟩ := List.mem_flatMap.mp hQj
  obtain ⟨qb, hqb, hEq⟩ := List.mem_map.mp hqb
  exact ⟨qa, qb, hqa, hqb, hEq.symm⟩

/-- Every constraint subsumes itself ([temp.constr.order]/1 example), given
enough fuel for its nesting depth. -/
theorem subsumesF_self (fuel : Nat) (p : Constraint) (hf : p.depth ≤ fuel) :
    subsumesF fuel p p = true := by
  induction p generalizing fuel with
  | atomic e m =>
      simp only [Constraint.depth] at hf
      have hf1 : 1 ≤ fuel := hf
      simp only [subsumesF, cnfClauses, dnfClauses, List.all_cons, List.all_nil, Bool.and_true,
        dnfSubsumesF, clauseSubsumesF, List.any_cons, List.any_nil, Bool.or_false]
      rw [show fuel = (fuel - 1) + 1 by omega]
      exact atomsIdentical_self_leaf _ e m
  | conceptDep ci m =>
      simp only [Constraint.depth] at hf
      have hf1 : 1 ≤ fuel := hf
      simp only [subsumesF, cnfClauses, dnfClauses, List.all_cons, List.all_nil, Bool.and_true,
        dnfSubsumesF, clauseSubsumesF, List.any_cons, List.any_nil, Bool.or_false]
      rw [show fuel = (fuel - 1) + 1 by omega]
      simp [leafSubsumesF, atomsIdentical, MappingEquiv.refl]
  | fold op c ih =>
      simp only [Constraint.depth] at hf
      simp only [subsumesF, cnfClauses, dnfClauses, List.all_cons, List.all_nil, Bool.and_true,
        dnfSubsumesF, clauseSubsumesF, List.any_cons, List.any_nil, Bool.or_false]
      rw [show fuel = (fuel - 1) + 1 by omega]
      simp only [leafSubsumesF, beq_self_eq_true, compatibleForSubsumption_self, Bool.and_true]
      exact ih (fuel - 1) (by omega)
  | conj a b iha ihb =>
      rw [subsumesF_unfold]
      intro Qj hQj Pi hPi
      obtain ⟨pa, pb, hpa, hpb, rfl⟩ := dnfClauses_conj_mem hPi
      have hQ := List.mem_append.mp hQj
      cases hQ with
      | inl h =>
          have := (subsumesF_unfold fuel a a).mp (iha fuel (by simp only [Constraint.depth] at hf; exact Nat.le_trans (Nat.le_max_left _ _) hf)) Qj h pa hpa
          obtain ⟨x, hx, y, hy, hl⟩ := this
          exact ⟨x, List.mem_append.mpr (Or.inl hx), y, hy, hl⟩
      | inr h =>
          have := (subsumesF_unfold fuel b b).mp (ihb fuel (by simp only [Constraint.depth] at hf; exact Nat.le_trans (Nat.le_max_right _ _) hf)) Qj h pb hpb
          obtain ⟨x, hx, y, hy, hl⟩ := this
          exact ⟨x, List.mem_append.mpr (Or.inr hx), y, hy, hl⟩
  | disj a b iha ihb =>
      rw [subsumesF_unfold]
      intro Qj hQj Pi hPi
      obtain ⟨qa, qb, hqa, hqb, rfl⟩ := cnfClauses_disj_mem hQj
      have hP := List.mem_append.mp hPi
      cases hP with
      | inl h =>
          have := (subsumesF_unfold fuel a a).mp (iha fuel (by simp only [Constraint.depth] at hf; exact Nat.le_trans (Nat.le_max_left _ _) hf)) qa hqa Pi h
          obtain ⟨x, hx, y, hy, hl⟩ := this
          exact ⟨x, hx, y, List.mem_append.mpr (Or.inl hy), hl⟩
      | inr h =>
          have := (subsumesF_unfold fuel b b).mp (ihb fuel (by simp only [Constraint.depth] at hf; exact Nat.le_trans (Nat.le_max_right _ _) hf)) qb hqb Pi h
          obtain ⟨x, hx, y, hy, hl⟩ := this
          exact ⟨x, hx, y, List.mem_append.mpr (Or.inr hy), hl⟩

/-- [temp.constr.order]/1: `p` subsumes `q`. -/
def subsumes (p q : Constraint) : Bool := subsumesF (p.depth + q.depth) p q

/-- Every constraint subsumes itself ([temp.constr.order]/1 example). -/
theorem subsumes_refl (p : Constraint) : subsumes p p = true :=
  subsumesF_self _ p (by omega)

/-! ## The example of [temp.constr.order]/1 -/

/-- Example atomic constraints `A` and `B`. -/
def exA : Constraint := .atomic (.atom 1 []) []
def exB : Constraint := .atomic (.atom 2 []) []

private theorem subsumes_eval (p q : Constraint) : subsumes p q = true ↔ subsumesF (p.depth + q.depth) p q = true := Iff.rfl

example : subsumes (.conj exA exB) exA = true := by
  simp [subsumes, subsumesF, dnfSubsumesF, clauseSubsumesF, leafSubsumesF, atomsIdentical, MappingEquiv,
    dnfClauses, cnfClauses, Constraint.depth, exA, exB]
example : subsumes exA (.conj exA exB) = false := by
  simp [subsumes, subsumesF, dnfSubsumesF, clauseSubsumesF, leafSubsumesF, atomsIdentical, MappingEquiv,
    dnfClauses, cnfClauses, Constraint.depth, exA, exB]
example : subsumes exA (.disj exA exB) = true := by
  simp [subsumes, subsumesF, dnfSubsumesF, clauseSubsumesF, leafSubsumesF, atomsIdentical, MappingEquiv,
    dnfClauses, cnfClauses, Constraint.depth, exA, exB]
example : subsumes (.disj exA exB) exA = false := by
  simp [subsumes, subsumesF, dnfSubsumesF, clauseSubsumesF, leafSubsumesF, atomsIdentical, MappingEquiv,
    dnfClauses, cnfClauses, Constraint.depth, exA, exB]
example : subsumes (.conj exA exB) (.disj exA exB) = true := by
  simp [subsumes, subsumesF, dnfSubsumesF, clauseSubsumesF, leafSubsumesF, atomsIdentical, MappingEquiv,
    dnfClauses, cnfClauses, Constraint.depth, exA, exB]

/-! ## Constrained declarations ([temp.constr.order]/3–6) -/

/-- A declaration with optional associated constraints (`none`: unconstrained). -/
structure ConstrainedDecl where
  name : String
  constraints : Option Constraint
  deriving Repr, DecidableEq, Inhabited

/--
[temp.constr.order]/3: the associated constraints `C` of a declaration are
*eligible for subsumption* unless `C` contains a concept-dependent constraint.
-/
def Constraint.containsConceptDependent : Constraint → Bool
  | .conceptDep _ _ => true
  | .conj a b | .disj a b => a.containsConceptDependent || b.containsConceptDependent
  | .atomic _ _ => false
  | .fold _ c => c.containsConceptDependent

def ConstrainedDecl.eligibleForSubsumption (d : ConstrainedDecl) : Bool :=
  match d.constraints with
  | none => true
  | some c => !c.containsConceptDependent

/--
[temp.constr.order]/4: `D1` is *at least as constrained* as `D2` if both are
constrained declarations and `D1`'s associated constraints are eligible for
subsumption and subsume those of `D2`, or if `D2` has no associated constraints.
-/
def ConstrainedDecl.atLeastAsConstrained (d₁ d₂ : ConstrainedDecl) : Bool :=
  match d₁.constraints, d₂.constraints with
  | some c₁, some c₂ => d₁.eligibleForSubsumption && subsumes c₁ c₂
  | _, none => true
  | none, some _ => false

/-- [temp.constr.order]/5: `D1` is *more constrained* than `D2`. -/
def ConstrainedDecl.moreConstrained (d₁ d₂ : ConstrainedDecl) : Bool :=
  d₁.atLeastAsConstrained d₂ && !d₂.atLeastAsConstrained d₁

/-- More-constrained is irreflexive. -/
theorem ConstrainedDecl.moreConstrained_irrefl (d : ConstrainedDecl) :
    d.moreConstrained d = false := by
  simp [ConstrainedDecl.moreConstrained]

/-- [temp.constr.order]/6: a non-template function `F1` is *more
partial-ordering-constrained* than `F2` if they have the same non-object
parameter type lists, are both direct members of the same class if member
functions, have the same object parameter types if non-static member
functions, and the declaration of `F1` is more constrained than that of `F2`. -/
structure NonTemplateFunction where
  /-- Owner: `none` for a non-member function. -/
  owner : Option CppStd.EntityId
  /-- Non-object parameter types, as identifiers of types compared for
  identity ([temp.type], owned by the type equivalence subclause). -/
  params : List Nat
  /-- Object parameter type, for non-static member functions. -/
  objectParam : Option Nat
  decl : ConstrainedDecl
  deriving Repr, DecidableEq, Inhabited

def NonTemplateFunction.morePartialOrderingConstrained (f₁ f₂ : NonTemplateFunction) : Bool :=
  f₁.params == f₂.params && (!f₁.owner.isSome || f₁.owner == f₂.owner) &&
    (!f₁.objectParam.isSome || f₁.objectParam == f₂.objectParam) &&
    f₁.decl.moreConstrained f₂.decl

end CppStd.Templates.Part01
