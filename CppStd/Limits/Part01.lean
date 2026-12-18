import CppStd.Grammar
import CppStd.Limits.Part01.Quantities
import CppStd.Limits.Part01.Table
import CppStd.Limits.Part01.Limits
import CppStd.Limits.Part01.Measures

/-!
# Annex [implimits] — Implementation quantities

Annex [implimits] (informative) lists, in one numbered paragraph, quantities
for which implementations can exhibit limitations, each followed by a
bracketed potential minimum value.

- `CppStd.Limits.Part01.Quantity` — the 44 quantities, with cross-references.
- `CppStd.Limits.Part01.potentialMinimum` / `quantityTable` — the bracketed numbers.
- `CppStd.Limits.Part01.ImplementationLimits` — the limitations an implementation
  exhibits, as a parameter, and what it means for a program to be within them.
- `CppStd.Limits.Part01.Measures` content — executable measures for the quantities
  whose structure can be modelled (declarator nesting, control-structure
  nesting, case labels, parentheses, conditional inclusion, characters).
-/

namespace CppStd.Limits.Part01

open CppStd.Lex

/-- The quantities of [implimits]/1 with their cross-referenced subclauses
and bracketed numbers: the annex's list as data. -/
def annexEntries : List (Quantity × List String × Nat) :=
  quantityList.map fun q => (q, q.refs, potentialMinimum q)

theorem annexEntries_length : annexEntries.length = 44 := by
  simp [annexEntries, quantityList_length]

theorem annexEntries_lookup (q : Quantity) :
    annexEntries.lookup q = some (q.refs, potentialMinimum q) := by
  cases q <;> decide

/-- Every grammar nonterminal an entry names (`\grammarterm`) is defined by
the draft's grammar [syntax]. -/
theorem grammarTerms_defined (q : Quantity) (n : String) (h : n ∈ Quantity.grammarTerms q) :
    ∃ r : CppStd.Grammar.Rule, CppStd.Grammar.rules.find? n = some r ∧ r.name = n := by
  cases q with
  | stringLiteralChars =>
    simp only [Quantity.grammarTerms, Quantity.grammarTerm?, List.mem_singleton] at h
    subst h
    exact ⟨(CppStd.Grammar.rules.find? "string-literal").getD default, by decide, by decide⟩
  | lambdaCaptures =>
    simp only [Quantity.grammarTerms, Quantity.grammarTerm?, List.mem_singleton] at h
    subst h
    exact ⟨(CppStd.Grammar.rules.find? "lambda-expression").getD default, by decide, by decide⟩
  | nestedClassDepth =>
    simp only [Quantity.grammarTerms, Quantity.grammarTerm?, List.mem_singleton] at h
    subst h
    exact ⟨(CppStd.Grammar.rules.find? "member-specification").getD default, by decide, by decide⟩
  | classMembers =>
    simp only [Quantity.grammarTerms, Quantity.grammarTerm?, List.mem_singleton] at h
    subst h
    exact ⟨(CppStd.Grammar.rules.find? "member-specification").getD default, by decide, by decide⟩
  | initializerClauses =>
    simp only [Quantity.grammarTerms, Quantity.grammarTerm?, List.mem_singleton] at h
    subst h
    exact ⟨(CppStd.Grammar.rules.find? "braced-init-list").getD default, by decide, by decide⟩
  | nestedLinkageSpecs =>
    simp only [Quantity.grammarTerms, Quantity.grammarTerm?, List.mem_singleton] at h
    subst h
    exact ⟨(CppStd.Grammar.rules.find? "linkage-specification").getD default, by decide, by decide⟩
  | _ =>
    simp only [Quantity.grammarTerms, Quantity.grammarTerm?] at h
    cases h

/-- Entries that name no grammar nonterminal: no nonterminal is looked up. -/
theorem grammarTerms_eq_nil_of_none (q : Quantity) (hq : Quantity.grammarTerm? q = none) :
    Quantity.grammarTerms q = [] := by simp [Quantity.grammarTerms, hq]

/-! ### The annex's statement -/

/-- "Implementations can exhibit limitations for various quantities" ([implimits]/1):
the limitations are an explicit parameter of the implementation, one
`Limit` per quantity of the list, with no conformance consequence attached
(the annex is informative). -/
theorem implementationLimits_arbitrary (f : Quantity → Limit) :
    ∃ L : ImplementationLimits, L.limit = f :=
  ⟨⟨f⟩, rfl⟩

/-- "The bracketed number following each quantity is a potential minimum value
for that quantity": an implementation meeting the potential minimums supports
every value up to and including each bracketed number. -/
theorem supports_potentialMinimum_of_meets {L : ImplementationLimits}
    (h : L.MeetsPotentialMinimum) (q : Quantity) (n : Nat) (hn : n ≤ potentialMinimum q) :
    L.Supports q n :=
  (ImplementationLimits.meets_iff L).1 h q n hn

/-- Conversely, an implementation that supports exactly the bracketed numbers
meets the potential minimums; it rejects every larger value. -/
theorem exceeds_of_atPotentialMinimum (q : Quantity) (n : Nat)
    (hn : potentialMinimum q < n) :
    ImplementationLimits.atPotentialMinimum.Exceeds q n :=
  ⟨potentialMinimum q, rfl, hn⟩

/-- Example ([implimits]/1, bracketed numbers): 1 024 characters in an
internal identifier, 256 nested compound statements, 10 placeholders and
1 048 576 full-expressions in a core constant expression are all supported
by an implementation at the potential minimum. -/
example : ImplementationLimits.atPotentialMinimum.Supports .internalIdentifierChars 1_024 ∧
    ImplementationLimits.atPotentialMinimum.Supports .controlNesting 256 ∧
    ImplementationLimits.atPotentialMinimum.Supports .placeholders 10 ∧
    ImplementationLimits.atPotentialMinimum.Supports .constexprFullExpressions 1_048_576 :=
  ⟨ImplementationLimits.atPotentialMinimum_supports _ _ (Nat.le_refl _),
    ImplementationLimits.atPotentialMinimum_supports _ _ (Nat.le_refl _),
    ImplementationLimits.atPotentialMinimum_supports _ _ (Nat.le_refl _),
    ImplementationLimits.atPotentialMinimum_supports _ _ (Nat.le_refl _)⟩

/-- A program that nests 256 compound statements and uses identifiers of at
most 1 024 characters is within the limitations of any implementation meeting
the potential minimums. -/
example (L : ImplementationLimits) (hL : L.MeetsPotentialMinimum)
    (ids : List (List TChar)) (hids : ∀ s ∈ ids, s.length ≤ 1_024)
    (body : List Stmt) (hbody : controlDepth (.compound body) ≤ 256) :
    L.WithinLimits (fun q => match q with
      | .internalIdentifierChars => longestIdentifier ids
      | .controlNesting => controlDepth (.compound body)
      | _ => 0) := by
  intro q
  cases q with
  | internalIdentifierChars =>
    exact supports_potentialMinimum_of_meets hL _ _ (longestIdentifier_le ids _ hids)
  | controlNesting => exact supports_potentialMinimum_of_meets hL _ _ hbody
  | _ => exact supports_potentialMinimum_of_meets hL _ _ (Nat.zero_le _)

end CppStd.Limits.Part01
