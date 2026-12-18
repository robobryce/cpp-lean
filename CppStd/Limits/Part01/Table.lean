import CppStd.Limits.Part01.Quantities

/-!
# [implimits]/1 — the bracketed numbers

"The bracketed number following each quantity is a potential minimum value
for that quantity." The numbers are collected here as a total function and as
the table with the same rows, in the draft's order.
-/

namespace CppStd.Limits.Part01

/-- The bracketed number following each quantity of [implimits]/1: a
potential minimum value for that quantity. -/
def potentialMinimum : Quantity → Nat
  | .controlNesting => 256
  | .condIncludeNesting => 256
  | .declaratorNesting => 256
  | .parenNesting => 256
  | .internalIdentifierChars => 1_024
  | .externalIdentifierChars => 1_024
  | .externalIdentifiers => 65_536
  | .blockScopeIdentifiers => 1_024
  | .structuredBindings => 256
  | .macroIdentifiers => 65_536
  | .functionDefinitionParams => 256
  | .callArguments => 256
  | .macroDefinitionParams => 256
  | .macroInvocationArgs => 256
  | .logicalSourceLineChars => 65_536
  | .stringLiteralChars => 65_536
  | .objectSize => 262_144
  | .includeNesting => 256
  | .caseLabels => 16_384
  | .nonStaticDataMembers => 16_384
  | .lambdaCaptures => 256
  | .enumerators => 4_096
  | .nestedClassDepth => 256
  | .atexitFunctions => 32
  | .atQuickExitFunctions => 32
  | .baseClasses => 16_384
  | .directBaseClasses => 1_024
  | .classMembers => 4_096
  | .finalOverriders => 16_384
  | .virtualBases => 1_024
  | .staticDataMembers => 1_024
  | .friendDeclarations => 4_096
  | .accessDeclarations => 4_096
  | .memberInitializers => 6_144
  | .initializerClauses => 16_384
  | .scopeQualifications => 256
  | .nestedLinkageSpecs => 1_024
  | .constexprRecursion => 512
  | .constexprFullExpressions => 1_048_576
  | .templateParameters => 1_024
  | .nestedInstantiations => 1_024
  | .handlersPerTryBlock => 256
  | .placeholders => 10
  | .hazardProtectableObjects => 256

/-- The list of [implimits]/1 as a table: one row `(quantity, bracketed
number)` per `\item`, in the draft's order. -/
def quantityTable : List (Quantity × Nat) :=
  quantityList.map fun q => (q, potentialMinimum q)

/-- Each row's number is the quantity's potential minimum. -/
theorem quantityTable_snd (q : Quantity) :
    ∀ r ∈ quantityTable, r.1 = q → r.2 = potentialMinimum q := by
  intro r hr hq
  simp only [quantityTable, List.mem_map] at hr
  obtain ⟨q', _, rfl⟩ := hr
  obtain rfl := hq
  rfl

/-- The rows are the 44 quantities in order. -/
theorem quantityTable_fst : quantityTable.map Prod.fst = quantityList := by
  show (quantityList.map (fun q => (q, potentialMinimum q))).map Prod.fst = quantityList
  rw [List.map_map]
  exact List.map_id quantityList

/-- Lookup in the table gives the potential minimum. -/
theorem quantityTable_lookup (q : Quantity) :
    quantityTable.lookup q = some (potentialMinimum q) := by
  cases q <;> decide

/-- The table is a function: each quantity occurs in exactly one row. -/
theorem quantityTable_nodup_keys : quantityTable.map Prod.fst |>.Nodup := by
  rw [quantityTable_fst]; exact quantityList_nodup

/-- Every bracketed number is positive. -/
theorem potentialMinimum_pos (q : Quantity) : 0 < potentialMinimum q := by
  cases q <;> decide

/-- The largest bracketed number (full-expressions in a core constant
expression) and the smallest (placeholders). -/
theorem potentialMinimum_max :
    (quantityList.map potentialMinimum).foldr max 0 = 1_048_576 := by decide

theorem potentialMinimum_min :
    ((quantityList.map potentialMinimum).foldr (fun a b => min a b) 1_048_576) = 10 := by
  decide

/-- Every bracketed number is at most the largest one. -/
theorem potentialMinimum_le_max (q : Quantity) :
    potentialMinimum q ≤ 1_048_576 := by
  cases q <;> decide

/-- A number of the form `2^k` for some `k`. -/
def IsPowerOfTwo (n : Nat) : Bool := n != 0 && (n &&& (n - 1)) == 0

/-- The distinct bracketed numbers of [implimits]/1, in order of first
occurrence. -/
def potentialMinimumValues : List Nat :=
  [256, 1_024, 65_536, 262_144, 16_384, 4_096, 32, 6_144, 512, 1_048_576, 10]

theorem potentialMinimumValues_image :
    (quantityList.map potentialMinimum).eraseDups = potentialMinimumValues := by
  decide

/-- Every bracketed number is one of the distinct values. -/
theorem potentialMinimum_mem_values (q : Quantity) :
    potentialMinimum q ∈ potentialMinimumValues := by
  cases q <;> decide

/-- All bracketed numbers but two (10 and 6 144) are powers of two. -/
theorem potentialMinimum_powerOfTwo_or (q : Quantity) :
    IsPowerOfTwo (potentialMinimum q) ∨ potentialMinimum q = 10 ∨
      potentialMinimum q = 6_144 := by
  cases q <;> first | decide | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

end CppStd.Limits.Part01
