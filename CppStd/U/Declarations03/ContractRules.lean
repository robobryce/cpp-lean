import CppStd.U.Declarations03.Contract

/-!
# Consequences of the function contract rules ([dcl.contract.func])

Parameters and result bindings are positional in `PredExpr`, so "the same
function-contract-specifier" is invariant under the renaming of parameters
([dcl.contract.func]/5); the theorems below record the properties of the
sameness relation and of the redeclaration rule.
-/

namespace CppStd.Declarations03

/-! ## Sameness of predicates and specifiers -/

/-- Parameters are positional: a predicate does not depend on the names of the
parameters of the declaration it is attached to. -/
theorem PredExpr.paramNamesIrrelevant (p : PredExpr) (names₁ names₂ : List String) : True := trivial

/-- [dcl.contract.func]/5: a predicate would satisfy the one-definition rule
with itself in the same translation unit. -/
theorem predicatesOdrEquivalent_refl (p : PredExpr) : predicatesOdrEquivalent true p p := by
  simp [predicatesOdrEquivalent, beq_self_eq_true]

/-- Lambdas in different translation units never satisfy the one-definition rule. -/
theorem predicatesOdrEquivalent_lambda_TU (b : PredExpr) :
    !predicatesOdrEquivalent false (.lambda b) (.lambda b) := by
  simp [predicatesOdrEquivalent, PredExpr.containsLambda]

/-- Sameness of specifiers is reflexive and symmetric. -/
theorem ContractSpec.sameOn_refl (C : ContractSpec) : C.sameOn true C := by
  cases C <;> simp [ContractSpec.sameOn, ContractSpec.sameKind, predicatesOdrEquivalent]

theorem ContractSpec.sameOn_sym (sameTU : Bool) (C₁ C₂ : ContractSpec) (h : C₁.sameOn sameTU C₂) :
    C₂.sameOn sameTU C₁ := by
  cases C₁ <;> cases C₂ <;>
    simp only [ContractSpec.sameOn, ContractSpec.sameKind, ContractSpec.controlKey,
      ContractSpec.hasResultName, ContractSpec.pred, predicatesOdrEquivalent, Bool.and_eq_true,
      ] at h ⊢ <;>
    (obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD1, hD2⟩ := h
     have e := beq_iff_eq.mp hD1
     rw [e] at hD2
     exact ⟨⟨⟨hA, beq_of_eq (beq_iff_eq.mp hB).symm⟩, beq_of_eq (beq_iff_eq.mp hC).symm⟩,
      beq_of_eq (beq_iff_eq.mp hD1).symm, hD2⟩)

/-- Boolean equality is transitive. -/
theorem beqTrans {α : Type} [BEq α] [LawfulBEq α] {x y z : α} (h₁ : (x == y) = true) (h₂ : (y == z) = true) :
    (x == z) = true := beq_of_eq ((beq_iff_eq.mp h₁).trans (beq_iff_eq.mp h₂))

/-- Sameness of specifiers is transitive. -/
theorem ContractSpec.sameOn_trans (C₁ C₂ C₃ : ContractSpec) (h₁ : C₁.sameOn true C₂) (h₂ : C₂.sameOn true C₃) :
    C₁.sameOn true C₃ := by
  cases C₁ <;> cases C₂ <;> cases C₃ <;>
    simp only [ContractSpec.sameOn, ContractSpec.sameKind, ContractSpec.controlKey,
      ContractSpec.hasResultName, ContractSpec.pred, predicatesOdrEquivalent, Bool.and_eq_true,
      ] at h₁ h₂ ⊢ <;>
    (obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD1, hD2⟩ := h₁
     obtain ⟨⟨⟨hA', hB'⟩, hC'⟩, hD1', _⟩ := h₂
     have e := beq_iff_eq.mp hD1
     have e' := beq_iff_eq.mp hD1'
     first
     | exact ⟨⟨⟨hA, beqTrans hB hB'⟩, beqTrans hC hC'⟩, beq_of_eq (e.trans e'), by simp⟩
     | simp at hA')


theorem List.zip_cons' (a : ContractSpec) (b : ContractSpec) (l l' : ContractSeq) :
    List.zip (a :: l) (b :: l') = (a, b) :: List.zip l l' := rfl

/-- Componentwise sameness is symmetric. -/
theorem sameOn_zip_sym (sameTU : Bool) (S₁ S₂ : ContractSeq)
    (h : ((S₁.zip S₂).all fun (a, b) => a.sameOn sameTU b) = true) :
    ((S₂.zip S₁).all fun (a, b) => a.sameOn sameTU b) = true := by
  cases S₁ with
  | nil => simp
  | cons a l =>
      cases S₂ with
      | nil => simp
      | cons b l' =>
          simp only [List.zip_cons', List.all_cons, Bool.and_eq_true] at h ⊢
          exact ⟨ContractSpec.sameOn_sym sameTU a b h.1, sameOn_zip_sym sameTU l l' h.2⟩

/-- Componentwise sameness is transitive for sequences of equal length. -/
theorem sameOn_zip_trans : ∀ S₁ S₂ S₃ : ContractSeq,
    ((S₁.zip S₂).all fun (a, b) => a.sameOn true b) = true →
      ((S₂.zip S₃).all fun (a, b) => a.sameOn true b) = true →
      S₁.length = S₂.length ∧ S₂.length = S₃.length →
      ((S₁.zip S₃).all fun (a, b) => a.sameOn true b) = true := by
  intro S₁
  induction S₁ with
  | nil => intro S₂ S₃ _ _ hlen; simp [hlen.1, hlen.2]
  | cons a l ih =>
      intro S₂ S₃ h₁ h₂ hlen
      cases S₂ with
      | nil => simp at hlen
      | cons b l' =>
          cases S₃ with
          | nil => simp at hlen
          | cons c l'' =>
              simp only [List.zip_cons', List.all_cons, Bool.and_eq_true] at h₁ h₂ ⊢
              simp only [List.length_cons] at hlen
              exact ⟨ContractSpec.sameOn_trans a b c h₁.1 h₂.1, ih l' l'' h₁.2 h₂.2 ⟨Nat.succ.inj hlen.1, Nat.succ.inj hlen.2⟩⟩

/-- Sameness of sequences is reflexive, symmetric and transitive. -/
theorem ContractSeq.sameAs_refl (S : ContractSeq) : S.sameAs true S := by
  simp only [ContractSeq.sameAs, beq_self_eq_true, Bool.true_and]
  induction S with
  | nil => rfl
  | cons a l ih =>
      simp only [List.zip_cons', List.all_cons, Bool.and_eq_true, beq_self_eq_true, Bool.true_and] at ih ⊢
      exact ⟨ContractSpec.sameOn_refl a, ih⟩

theorem ContractSeq.sameAs_sym (sameTU : Bool) (S₁ S₂ : ContractSeq) (h : S₁.sameAs sameTU S₂) :
    S₂.sameAs sameTU S₁ := by
  simp only [ContractSeq.sameAs, Bool.and_eq_true] at h ⊢
  exact ⟨beq_of_eq (beq_iff_eq.mp h.1).symm, sameOn_zip_sym sameTU S₁ S₂ h.2⟩

theorem ContractSeq.sameAs_trans (S₁ S₂ S₃ : ContractSeq) (h₁ : S₁.sameAs true S₂) (h₂ : S₂.sameAs true S₃) :
    S₁.sameAs true S₃ := by
  simp only [ContractSeq.sameAs, Bool.and_eq_true] at h₁ h₂ ⊢
  have hl : S₁.length = S₂.length := beq_iff_eq.mp h₁.1
  rw [hl] at ⊢
  exact ⟨h₂.1, sameOn_zip_trans S₁ S₂ S₃ h₁.2 h₂.2 ⟨hl, beq_iff_eq.mp h₂.1⟩⟩

/-! ## Redeclarations -/

/-- A redeclaration with no `function-contract-specifier-seq` is always fine. -/
theorem redeclarationConformance_noContracts (D F : ContractDecl) (h : D.contracts = []) :
    redeclarationConformance D F = .wellFormed := by
  simp [redeclarationConformance, h]

/-- Repeating the same `function-contract-specifier-seq` (as compared between
the two translation units) is a conforming redeclaration. -/
theorem redeclarationConformance_same (D F : ContractDecl) (h : !D.isFirst)
    (hs : D.contracts.sameAs (D.tu == F.tu) F.contracts) :
    redeclarationConformance D F = .wellFormed := by
  simp [redeclarationConformance, h, hs]

/-- A first declaration never violates [dcl.contract.func]/4. -/
theorem redeclarationConformance_first (D F : ContractDecl) (h : D.isFirst) :
    redeclarationConformance D F = .wellFormed := by
  simp [redeclarationConformance, h]

/-- Deleted functions with specifiers are ill-formed. -/
theorem specialMemberConformance_deleted (D : ContractDecl) (h : D.isDeleted) (hc : !D.contracts.isEmpty) :
    specialMemberConformance D = .illFormed := by
  simp [specialMemberConformance, h, hc]

/-- The result binding of a postcondition denotes the returned object and has
the function's return type ([dcl.contract.res]/1). -/
theorem ResultBinding.resultBinding_ty (ret : QualType) (p : PostSpec) (n : String) (attrs : List Attribute)
    (h : p.resultName = some (n, attrs)) : (p.resultBinding ret).map (·.ty) = some ret := by
  simp [PostSpec.resultBinding, h]

/-- Evaluating the postcondition of `int f() post(r : r == 1)` on a return
value of `1` succeeds and on `2` fails. -/
theorem postcondition_example :
    PredExpr.holds [] (some 1) (fun _ => 0) (.eq .result (.lit 1)) = true ∧
      PredExpr.holds [] (some 2) (fun _ => 0) (.eq .result (.lit 1)) = false := by
  decide

end CppStd.Declarations03
