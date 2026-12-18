import CppStd.Expressions.Part02.IdQual

/-!
# [expr.prim.id.qual]/7–/8: the type of a qualified-id

Paragraph /7 makes the type of a qualified-id appearing in the predicate of a
contract assertion `const T` when it denotes an entity declared outside the
assertion; paragraph /8 states that otherwise the type is the type of the
result (the entity denoted by qualified name lookup, [expr.prim.id.qual]/6).
This file states both rules as theorems about the type of the result, and
transcribes the example of paragraph /2 (`TCls` and the six declarations
`v1`–`v6`) as a checked table.
-/

namespace CppStd.Expressions.Part02

/-! ## [expr.prim.id.qual]/7: when the contract-predicate rule applies -/

/-- [expr.prim.id.qual]/7: the rule applies when the qualified-id appears in
the predicate of contract assertion `C` (inPredicate), denotes a variable or a
structured binding whose declaration (or whose corresponding variable) is
outside of `C` (declaredOutside). -/
def contractPredicateRuleApplies (inPredicate : Bool) (declaredOutside : Bool) (t : QualifiedTarget) : Bool :=
  inPredicate && declaredOutside && (t == .variable || t == .structuredBinding)

/-- The object type `T` of which the expression has type `const T` when the
rule of /7 applies: the referenced type for a variable of reference type, the
declared type otherwise; `none` for any other designated member. -/
def QualifiedTarget.objectType (declaredType : QualType) : QualifiedTarget → Option QualType
  | .variable =>
      match referentOf declaredType.ty with
      | some T => some T
      | none => some declaredType
  | .structuredBinding => some declaredType
  | _ => none

/-- [expr.prim.id.qual]/7: if the rule applies, the type of the expression is
`const T`, where `T` is the object type of the designated entity. -/
theorem qualifiedIdType_of_contractPredicate (inPredicate declaredOutside : Bool) (t : QualifiedTarget)
    (declaredType : QualType) (h : contractPredicateRuleApplies inPredicate declaredOutside t = true) :
    ∃ T, t.objectType declaredType = some T ∧
      qualifiedIdType inPredicate declaredOutside t declaredType = qualifyConst T := by
  simp only [contractPredicateRuleApplies, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hi, ho⟩, ht⟩ := h
  rcases t with ⟨ns, amp⟩ | _ | _ | _ | _
  · rcases ht with ht | ht <;> exact absurd ht (by simp)
  · cases h' : referentOf declaredType.ty with
    | some T =>
        refine ⟨T, ?_, ?_⟩
        · simp [QualifiedTarget.objectType, h']
        · simp only [qualifiedIdType, DenotedEntity.contractType, contractPredicateType, hi, ho]
          simp only [QualifiedTarget.asDenotedEntity, DenotedEntity.asOuterEntity, DenotedEntity.of, h']
          simp [OuterEntity.qualifiedType]
    | none =>
        refine ⟨declaredType, ?_, ?_⟩
        · simp [QualifiedTarget.objectType, h']
        · simp only [qualifiedIdType, DenotedEntity.contractType, contractPredicateType, hi, ho]
          simp only [QualifiedTarget.asDenotedEntity, DenotedEntity.asOuterEntity, DenotedEntity.of, h']
          simp [OuterEntity.qualifiedType]
  · refine ⟨declaredType, rfl, ?_⟩
    simp only [qualifiedIdType, DenotedEntity.contractType, contractPredicateType, hi, ho]
    simp only [QualifiedTarget.asDenotedEntity, DenotedEntity.asOuterEntity, DenotedEntity.of]
    simp [OuterEntity.qualifiedType]
  · rcases ht with ht | ht <;> exact absurd ht (by simp)
  · rcases ht with ht | ht <;> exact absurd ht (by simp)

/-! ## [expr.prim.id.qual]/6, /8: otherwise, the type of the result -/

/-- The information about the result of a qualified-id ([expr.prim.id.qual]/6:
the entity it denotes, found by qualified name lookup) that its type and value
category depend on: what kind of member it is and its declared type. -/
structure QualifiedResult where
  /-- What the result is. -/
  target : QualifiedTarget
  /-- The declared type of the result (possibly a reference type). -/
  declaredType : QualType
  deriving Inhabited

/-- The result of a qualified-id, as found by lookup: `none` if the
nested-name-specifier is ill-formed or the name denotes a namespace or a
template, which cannot be the result of an id-expression. -/
def QualifiedResult.ofDesignated (entityType : EntityId → QualType)
    (targetOf : EntityId → QualifiedTarget) : Designated → Option QualifiedResult
  | .entity (.other id) => some (⟨targetOf id, entityType id⟩ : QualifiedResult)
  | _ => none

/-- [expr.prim.id.qual]/7–/9: the type of a qualified-id whose result is `r`. -/
def qualifiedIdResultType (inPredicate declaredOutside : Bool) (r : QualifiedResult) : QualType :=
  qualifiedIdType inPredicate declaredOutside r.target r.declaredType

/-- [expr.prim.id.qual]/8: otherwise, the type of the expression is the type of
the result. -/
theorem qualifiedIdType_of_result (inPredicate declaredOutside : Bool) (t : QualifiedTarget)
    (declaredType : QualType) (h : ¬ contractPredicateRuleApplies inPredicate declaredOutside t) :
    qualifiedIdType inPredicate declaredOutside t declaredType = declaredType := by
  simp only [qualifiedIdType, DenotedEntity.contractType, contractPredicateType]
  cases t <;> cases hi : inPredicate <;> cases ho : declaredOutside <;>
    simp_all [contractPredicateRuleApplies, QualifiedTarget.asDenotedEntity, DenotedEntity.asOuterEntity,
      DenotedEntity.of, OuterEntity.qualifiedType]

/-- [expr.prim.id.qual]/8, in terms of the result: when the rule of /7 does not
apply, the type of the expression is the declared type of the result. -/
theorem qualifiedIdResultType_of_result (inPredicate declaredOutside : Bool) (r : QualifiedResult)
    (h : ¬ contractPredicateRuleApplies inPredicate declaredOutside r.target) :
    qualifiedIdResultType inPredicate declaredOutside r = r.declaredType :=
  qualifiedIdType_of_result inPredicate declaredOutside r.target r.declaredType h

/-- The type of a qualified-id is either `const T` for the object type of a
variable or structured binding declared outside the contract assertion whose
predicate contains it, or the type of the result. -/
theorem qualifiedIdType_spec (inPredicate declaredOutside : Bool) (t : QualifiedTarget)
    (declaredType : QualType) :
    (∃ T, t.objectType declaredType = some T ∧
      qualifiedIdType inPredicate declaredOutside t declaredType = qualifyConst T) ∨
      qualifiedIdType inPredicate declaredOutside t declaredType = declaredType := by
  cases h : contractPredicateRuleApplies inPredicate declaredOutside t with
  | true =>
      obtain ⟨T, hT, hty⟩ := qualifiedIdType_of_contractPredicate inPredicate declaredOutside t declaredType h
      exact Or.inl ⟨T, hT, hty⟩
  | false => exact Or.inr (qualifiedIdType_of_result inPredicate declaredOutside t declaredType (by simp [h]))

/-- If the qualified-id does not denote a variable or structured binding, or is
not in a contract predicate, or the entity is declared inside `C`, its type is
the type of the result. -/
theorem qualifiedIdType_of_notApplicable (inPredicate declaredOutside : Bool) (t : QualifiedTarget)
    (declaredType : QualType) (h : t ≠ .variable ∧ t ≠ .structuredBinding) :
    qualifiedIdType inPredicate declaredOutside t declaredType = declaredType :=
  qualifiedIdType_of_result inPredicate declaredOutside t declaredType (by
    simp [contractPredicateRuleApplies, h.1, h.2])

/-- Names of functions, data members and other entities keep the type of the
result, even inside a contract predicate. -/
theorem qualifiedIdType_of_member (inPredicate declaredOutside : Bool) (t : QualifiedTarget)
    (declaredType : QualType) (h : t = .function false false ∨ t = .dataMember) :
    qualifiedIdType inPredicate declaredOutside t declaredType = declaredType := by
  rcases h with rfl | rfl
  · exact qualifiedIdType_of_result _ _ _ _ (by simp [contractPredicateRuleApplies])
  · exact qualifiedIdType_of_result _ _ _ _ (by simp [contractPredicateRuleApplies])

/-- `S::r` naming a variable `int& r` declared outside the assertion: within
the predicate, the type is `const int`. -/
theorem qualifiedIdType_reference_variable (inPredicate declaredOutside : Bool)
    (h : contractPredicateRuleApplies inPredicate declaredOutside .variable = true) :
    qualifiedIdType inPredicate declaredOutside .variable (lrefTo intT) = qualifyConst intT := by
  obtain ⟨T, hT, hty⟩ := qualifiedIdType_of_contractPredicate inPredicate declaredOutside .variable (lrefTo intT) h
  rw [hty]
  have h2 : QualifiedTarget.objectType (lrefTo intT) .variable = some intT := rfl
  exact congrArg qualifyConst (Option.some.inj (hT.symm.trans h2))

/-- `S::n` naming a variable `int n` declared outside the assertion: within the
predicate, the type is `const int`. -/
theorem qualifiedIdType_object_variable (inPredicate declaredOutside : Bool)
    (h : contractPredicateRuleApplies inPredicate declaredOutside .variable = true) :
    qualifiedIdType inPredicate declaredOutside .variable intT = qualifyConst intT := by
  obtain ⟨T, hT, hty⟩ := qualifiedIdType_of_contractPredicate inPredicate declaredOutside .variable intT h
  rw [hty]
  have h2 : QualifiedTarget.objectType intT .variable = some intT := rfl
  exact congrArg qualifyConst (Option.some.inj (hT.symm.trans h2))

/-- `S::b` naming a structured binding `int b` declared outside the assertion:
within the predicate, the type is `const int`. -/
theorem qualifiedIdType_structuredBinding (inPredicate declaredOutside : Bool)
    (h : contractPredicateRuleApplies inPredicate declaredOutside .structuredBinding = true) :
    qualifiedIdType inPredicate declaredOutside .structuredBinding intT = qualifyConst intT := by
  obtain ⟨T, hT, hty⟩ :=
    qualifiedIdType_of_contractPredicate inPredicate declaredOutside .structuredBinding intT h
  rw [hty]
  have h2 : QualifiedTarget.objectType intT .structuredBinding = some intT := rfl
  exact congrArg qualifyConst (Option.some.inj (hT.symm.trans h2))

/-! ## [expr.prim.id.qual]/2 (example): `template<int V> struct TCls` -/

/-- A declaration of the example of paragraph /2: its nested-name-specifier,
whether it is preceded by `typename`, and whether the example says it is OK. -/
structure SpliceExampleDecl where
  /-- The declaration. -/
  name : String
  /-- The nested-name-specifier used. -/
  nns : NestedNameSpecifier
  /-- Whether the nested-name-specifier is preceded by `typename`. -/
  precededByTypename : Bool
  /-- Whether the declaration is well-formed according to the example. -/
  ok : Bool
  deriving Repr, DecidableEq

/-- Whether a nested-name-specifier satisfies the rule of [expr.prim.id.qual]/2
for its splice-scope-specifier: `template` may be omitted from
`opt{template} splice-specialization-specifier ::` only when the
splice-specialization-specifier is preceded by `typename`. -/
def NestedNameSpecifier.spliceScopeWellFormed (precededByTypename : Bool) : NestedNameSpecifier → Bool
  | .spliceScope (.spliceSpecSpec tmpl _ _) => tmpl || precededByTypename
  | _ => true

/-- The nested-name-specifier `template [:^^TCls:]<2>::` etc. -/
def spliceNns (hasTemplate : Bool) (args : List String) : NestedNameSpecifier :=
  .spliceScope (.spliceSpecSpec hasTemplate "^^TCls" args)

/-- The six declarations of the example. -/
def spliceExampleDecls : List SpliceExampleDecl :=
  [⟨"v1", .spliceScope (.spliceSpec "^^TCls"), false, true⟩,
   ⟨"v2", spliceNns true ["2"], false, true⟩,
   ⟨"v3", spliceNns false ["3"], true, true⟩,
   ⟨"v4", spliceNns true ["3"], false, true⟩,
   ⟨"v5", spliceNns true ["3"], true, true⟩,
   ⟨"v6", spliceNns false ["3"], false, false⟩]

/-- The well-formedness of each declaration's nested-name-specifier is as the
example states: `v1`–`v5` are OK, `v6` is an error (unexpected `<`). -/
theorem spliceExampleDecls_ok : ∀ d ∈ spliceExampleDecls,
    d.nns.spliceScopeWellFormed d.precededByTypename = d.ok := by
  intro d hd
  simp only [spliceExampleDecls, List.mem_cons, List.not_mem_nil] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals first
    | decide
    | exact False.elim h

/-- Every declaration's nested-name-specifier is a splice-scope-specifier. -/
theorem spliceExampleDecls_isSpliceScope : ∀ d ∈ spliceExampleDecls, ∃ sp, d.nns = .spliceScope sp := by
  intro d hd
  simp only [spliceExampleDecls, List.mem_cons, List.not_mem_nil] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals first
    | exact ⟨_, rfl⟩
    | exact False.elim h

end CppStd.Expressions.Part02
