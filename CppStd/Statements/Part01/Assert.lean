import CppStd.Statements.Part01.Decl

/-!
# Assertion statements ([stmt.contract.assert])
-/

namespace CppStd.Statements.Part01

/-- [stmt.contract.assert]/1: an assertion-statement introduces a contract
assertion ([contract.assert]); the optional attribute-specifier-seq
appertains to the introduced contract assertion. -/
structure ContractAssertion (E : Type) where
  /-- The predicate, a conditional-expression contextually converted to
  `bool`. -/
  predicate : E
  /-- The attribute-specifier-seq appertaining to the assertion. -/
  attrs : AttributeSeq
  /-- The optional label preceding the assertion-statement. -/
  label : Option Identifier

/-- [stmt.contract.assert]/2: the predicate is contextually converted to
`bool`; the evaluation is `true`, `false` or absent. -/
def ContractAssertion.value (H : Hooks E D St V) (c : ContractAssertion E) (σ : St) : Option Bool :=
  H.evalPredicate c.predicate σ

/-- [stmt.contract.assert]/2: the predicate must be contextually convertible
to `bool`. -/
def ContractAssertion.wellFormed (H : Hooks E D St V) (c : ContractAssertion E) (σ : St) : Conformance :=
  match c.value H σ with
  | some _ => .wellFormed
  | none => .illFormed

/-- [stmt.contract.assert]/2: a `true` assertion completes normally with
no side effects. -/
theorem Steps.assertTrue_iff {H : Hooks E D St V} {a : AttributeSeq} {l : Option Identifier}
    {atr : AttributeSeq} {p : E} {σ : St} (hp : H.evalPredicate p σ = some true) :
    Steps H (.assert a l atr p) σ (.normal σ) :=
  Steps.assertTrue _ _ _ _ _ _ hp

/-- [stmt.contract.assert]/2: a `false` assertion invokes the violation
handler, which produces the next state. -/
theorem Steps.assertFalse_iff {H : Hooks E D St V} {a : AttributeSeq} {l : Option Identifier}
    {atr : AttributeSeq} {p : E} {σ σ' : St} (hp : H.evalPredicate p σ = some false)
    (hv : H.onViolation σ = some σ') : Steps H (.assert a l atr p) σ (.normal σ') :=
  Steps.assertFalse _ _ _ _ _ _ _ hp hv

/-- [stmt.contract.assert]/3: the evaluation of consecutive
assertion-statements is an evaluation in sequence of the contract
assertions they introduce. -/
def StepsSeq.assertSequence (H : Hooks E D St V) : List (ContractAssertion E) → St → Option St
  | [], σ => some σ
  | c :: cs, σ =>
      match c.value H σ with
      | some true => StepsSeq.assertSequence H cs σ
      | some false => match H.onViolation σ with
        | some σ' => StepsSeq.assertSequence H cs σ'
        | none => none
      | none => none

/-- [stmt.contract.assert]/3: consecutive assertions execute as a block
in sequence. -/
theorem StepsSeq.consecutiveAsserts {H : Hooks E D St V} {a : AttributeSeq} {atr : AttributeSeq}
    {p q : E} {σ : St} (hp : H.evalPredicate p σ = some true)
    (hq : H.evalPredicate q σ = some true) :
    StepsSeq H (StmtList.ofList [.assert a none atr p, .assert a none atr q]) σ (.normal σ) := by
  exact StepsSeq.cons _ _ _ _ _ _ (Steps.assertTrue _ _ _ _ _ _ hp) (StepsSeq.single (Steps.assertTrue _ _ _ _ _ _ hq))

/-- [stmt.contract.assert]/3: a sequence of assertion-statements can be
repeatedly evaluated as a group: the group's evaluation from a state with
both predicates `true` ends in that state. -/
theorem StepsSeq.assertSequence_true {H : Hooks E D St V} (cs : List (ContractAssertion E)) {σ : St}
    (h : ∀ c ∈ cs, H.evalPredicate c.predicate σ = some true) :
    StepsSeq.assertSequence H cs σ = some σ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      rw [StepsSeq.assertSequence, ContractAssertion.value, h c (List.mem_cons_self)]
      rw [ih (fun c' hc => h c' (List.mem_cons_of_mem _ hc))]

end CppStd.Statements.Part01
