import CppStd.Support.Part01.VersionData

set_option maxRecDepth 10000

/-!
# [version.syn] Header `<version>` synopsis: rules

The header supplies implementation-dependent information about the C++ standard
library ([version.syn]/1); which macros it defines is determined by the
implementation properties below.
-/

namespace CppStd.Support.Part01

/-- [version.syn]/1: the header `<version>` as provided by an implementation.
The feature-test macro table is fixed by the synopsis; the implementation
decides the "see below" values and whether it is hardened. -/
structure VersionHeader where
  /-- Whether all the default versions of the replaceable global allocation
  functions meet the requirements of a hosted implementation ([new.delete]). -/
  allocationFunctionsHosted : Bool
  /-- Whether the contract-violation handler is replaceable
  ([basic.contract.handler]). -/
  contractHandlerReplaceable : Bool
  /-- Whether this is a hardened implementation ([version.syn]/3). -/
  hardened : Bool
  /-- Implementation-dependent information about the library, e.g. version
  number and release date ([version.syn]/1). -/
  info : String

/-- [version.syn]/4: `cpp_lib_freestanding_operator_new` is `202306L` if all
the default versions of the replaceable global allocation functions meet the
requirements of a hosted implementation, and `0` otherwise. -/
def VersionHeader.freestandingOperatorNew (h : VersionHeader) : Nat :=
  if h.allocationFunctionsHosted then 202306 else 0

/-- [version.syn]/5: `cpp_lib_replaceable_contract_violation_handler` is
`202603L` if the contract-violation handler is replaceable, and `0`
otherwise. -/
def VersionHeader.replaceableContractViolationHandler (h : VersionHeader) : Nat :=
  if h.contractHandlerReplaceable then 202603 else 0

/-- The value of macro `n` after including `<version>` under `h`: the table
value, with the "see below" entries resolved by the paragraphs. -/
def VersionHeader.macroValue (h : VersionHeader) (n : String) : Option MacroValue :=
  match featureTestMacros.find? (·.name = n) with
  | none => none
  | some m =>
    match m.value with
    | MacroValue.seeBelow =>
      if n == "cpp_lib_freestanding_operator_new" then some (MacroValue.intLit h.freestandingOperatorNew)
      else if n == "cpp_lib_replaceable_contract_violation_handler" then
        some (MacroValue.intLit h.replaceableContractViolationHandler)
      else none
    | v => some v

/-- [version.syn]/3: the macros defined in a hardened implementation. -/
def VersionHeader.hardenedMacros' (h : VersionHeader) : List FeatureMacro :=
  if h.hardened then hardenedMacros else []

/-- [version.syn]/2: under `h`, macro `n` is defined after inclusion of header
`hd`: every macro of the synopsis is defined after `<version>` itself, and
also after inclusion of any header named in its comment. -/
def VersionHeader.definesAfter (h : VersionHeader) (hd : String) (n : String) : Prop :=
  (hd == "<version>" ∧ ∃ m, m ∈ featureTestMacros ∧ m.name = n) ∨
    (∃ m, (m ∈ featureTestMacros ∨ m ∈ h.hardenedMacros') ∧ m.name = n ∧ hd ∈ m.alsoIn)

theorem definesAfter_version (h : VersionHeader) {m : FeatureMacro} (hm : m ∈ featureTestMacros) :
    h.definesAfter "<version>" m.name := Or.inl ⟨by simp, ⟨m, hm, rfl⟩⟩

theorem definesAfter_alsoIn (h : VersionHeader) {m : FeatureMacro} (hm : m ∈ featureTestMacros)
    {hd : String} (hhd : hd ∈ m.alsoIn) : h.definesAfter hd m.name :=
  Or.inr ⟨m, Or.inl hm, rfl, hhd⟩

/-- The two "see below" entries of the synopsis ([version.syn]/2). -/
theorem freestandingOperatorNew_in_table :
    ∃ m, m ∈ featureTestMacros ∧ m.name = "cpp_lib_freestanding_operator_new" ∧ m.value = .seeBelow ∧
      m.freestanding = true ∧ m.alsoIn = ["new"] := by decide

theorem replaceableHandler_in_table :
    ∃ m, m ∈ featureTestMacros ∧ m.name = "cpp_lib_replaceable_contract_violation_handler" ∧
      m.value = .seeBelow := by decide

/-- The two "see below" entries are found in the table. -/
theorem find_freestandingOperatorNew :
    featureTestMacros.find? (·.name = "cpp_lib_freestanding_operator_new") =
    some ⟨"cpp_lib_freestanding_operator_new", MacroValue.seeBelow, true, ["new"]⟩ := by decide

theorem find_replaceableHandler :
    featureTestMacros.find? (·.name = "cpp_lib_replaceable_contract_violation_handler") =
    some ⟨"cpp_lib_replaceable_contract_violation_handler", MacroValue.seeBelow, true, ["contracts"]⟩ := by
  decide

theorem find_byte : featureTestMacros.find? (·.name = "cpp_lib_byte") =
    some ⟨"cpp_lib_byte", MacroValue.intLit 201603, true, ["cstddef"]⟩ := by decide

/-- Resolved value of `cpp_lib_freestanding_operator_new` ([version.syn]/4). -/
theorem macroValue_freestandingOperatorNew (h : VersionHeader) :
    h.macroValue "cpp_lib_freestanding_operator_new" = some (.intLit h.freestandingOperatorNew) := by
  rw [VersionHeader.macroValue, find_freestandingOperatorNew]
  simp

/-- Resolved value of `cpp_lib_replaceable_contract_violation_handler`
([version.syn]/5). -/
theorem macroValue_replaceableHandler (h : VersionHeader) :
    h.macroValue "cpp_lib_replaceable_contract_violation_handler" =
      some (.intLit h.replaceableContractViolationHandler) := by
  rw [VersionHeader.macroValue, find_replaceableHandler]
  simp

/-- Table values are returned unchanged. -/
theorem macroValue_byte (h : VersionHeader) :
    h.macroValue "cpp_lib_byte" = some (.intLit 201603) := by
  rw [VersionHeader.macroValue, find_byte]

/-- A macro not in the table has no value. -/
theorem macroValue_unknown (h : VersionHeader) : h.macroValue "cpp_lib_nonsense" = none := by
  rw [VersionHeader.macroValue]
  have : featureTestMacros.find? (·.name = "cpp_lib_nonsense") = none := by decide
  rw [this]

/-- The hosted/freestanding rule of [version.syn]/4. -/
example : (VersionHeader.mk true false false "").freestandingOperatorNew = 202306 := by decide
example : (VersionHeader.mk false false false "").freestandingOperatorNew = 0 := by decide
/-- The replaceability rule of [version.syn]/5. -/
example : (VersionHeader.mk false true false "").replaceableContractViolationHandler = 202603 := by
  decide
example : (VersionHeader.mk false false false "").replaceableContractViolationHandler = 0 := by
  decide

/-- [version.syn]/6 (recommended): freestanding implementations should only
define a macro from `<version>` if the implementation provides the
corresponding facility in its entirety. `providesInFull n` says the facility
named `n` is provided in its entirety. -/
def VersionHeader.recommendedFreestanding (h : VersionHeader) (providesInFull : String → Prop) : Prop :=
  ∀ m, (m ∈ featureTestMacros ∨ m ∈ h.hardenedMacros') → m.freestanding → providesInFull m.name

/-- [version.syn]/7 (recommended): a non-hardened implementation should not
define macros required for hardened implementations. -/
def VersionHeader.recommendedNonHardened (h : VersionHeader) (defines : String → Prop) : Prop :=
  h.hardened = false → ∀ m ∈ hardenedMacros, ¬ defines m.name

/-- A hardened implementation defines the hardened macros of [version.syn]/3. -/
theorem hardened_defines (h : VersionHeader) (hh : h.hardened = true) : h.hardenedMacros' = hardenedMacros := by
  simp [VersionHeader.hardenedMacros', hh]

/-- A non-hardened implementation defines none of them. -/
theorem nonHardened_defines_none (h : VersionHeader) (hh : h.hardened = false) :
    h.hardenedMacros' = [] := by simp [VersionHeader.hardenedMacros', hh]

end CppStd.Support.Part01
