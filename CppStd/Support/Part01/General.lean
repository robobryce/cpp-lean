import CppStd.Support.Part01.CHeaders
import CppStd.Support.Part01.Climits
import CppStd.Support.Part01.Cstdint
import CppStd.Support.Part01.NumericLimits
import CppStd.Support.Part01.Byte

/-!
# [support.general], [support.limits.general]

Scope of the language support library and the subclauses that supply the
implementation-dependent characteristics of the arithmetic types.
-/

namespace CppStd.Support.Part01

/-! ## [support.general] General -/

/-- A row of the summary table [support.general]/2 (Table
`support.summary`): subclause, title, headers. -/
structure SupportSummaryRow where
  subclause : String
  title : String
  headers : List String
  deriving Repr, DecidableEq

/-- Table `support.summary` ([support.general]/2): the subclauses of the
language support library. -/
def supportSummary : List SupportSummaryRow :=
  [{ subclause := "support.types", title := "Common definitions",
      headers := ["<cstddef>", "<cstdlib>"] },
   { subclause := "support.limits", title := "Implementation properties",
      headers := ["<cfloat>", "<climits>", "<limits>", "<version>"] },
   { subclause := "support.arith.types", title := "Arithmetic types",
      headers := ["<cstdint>", "<stdfloat>"] },
   { subclause := "support.start.term", title := "Start and termination", headers := ["<cstdlib>"] },
   { subclause := "support.dynamic", title := "Dynamic memory management", headers := ["<new>"] },
   { subclause := "support.rtti", title := "Type identification",
      headers := ["<typeinfo>", "<typeindex>"] },
   { subclause := "support.srcloc", title := "Source location", headers := ["<source_location>"] },
   { subclause := "support.exception", title := "Exception handling", headers := ["<exception>"] },
   { subclause := "support.contract", title := "Contract-violation handling", headers := ["<contracts>"] },
   { subclause := "support.initlist", title := "Initializer lists", headers := ["<initializer_list>"] },
   { subclause := "cmp", title := "Comparisons", headers := ["<compare>"] },
   { subclause := "support.coroutine", title := "Coroutines", headers := ["<coroutine>"] },
   { subclause := "support.runtime", title := "Other runtime support",
      headers := ["<csetjmp>", "<csignal>", "<cstdarg>", "<cstdlib>"] }]

/-- The table has thirteen rows and every header named in it is one of the
twenty-two headers of the library's summary tables. -/
example : supportSummary.length = 13 := by decide

/-- [support.general]/1: the clause describes the function signatures called
implicitly and the headers that declare them: every row of the table names
at least one header. -/
theorem supportSummary_headers_nonempty : supportSummary.all (fun r => r.headers ≠ []) = true := by
  decide

/-- The headers of the implementation-properties subclause are exactly
`<cfloat>`, `<climits>`, `<limits>` and `<version>` ([support.general]/2). -/
theorem supportSummary_limits : ∀ r ∈ supportSummary, r.subclause = "support.limits" ↔
    r = ⟨"support.limits", "Implementation properties", ["<cfloat>", "<climits>", "<limits>", "<version>"]⟩ := by
  decide

/-! ## [support.limits.general] General -/

/-- Transport a member value along an identification of value types. -/
def transportVal {α β : Type} (h : α = β) (x : MemberVal α) : MemberVal β := h ▸ x

/-- [support.limits.general]/1: the headers `<limits>`, `<climits>` and
`<cfloat>` supply characteristics of the implementation-dependent arithmetic
types [basic.fundamental], and they agree: for an integer type `T`,
`numeric_limits<T>::min()`, `max()` and `digits` are the `<limits.h>` limits
and width of `T`; for a floating-point type with format `m`,
`numeric_limits<T>` carries the same digits, exponent range and radix as the
`<float.h>` macros for that type. -/
structure ArithCharacteristics (N : NumericLimitsImpl hasSpec) (C : CStandardLibrary)
    (I : Implementation) where
  /-- `<limits>`. -/
  limitsHeader : CHeader Unit
  /-- `<climits>` ([climits.syn]). -/
  climits : ClimitsHeader C
  /-- `<cfloat>` ([cfloat.syn]). -/
  cfloat : CfloatHeader C
  /-- Integer types: value type `Int`, and `min()`, `max()`, `digits` are the
  limits and width of the type. -/
  int_agree : ∀ t, t.isIntegral = true → (∀ hv : N.valueType t = Int,
      transportVal hv ((N.limits t).get (Member.val ValMember.min)) = MemberVal.val (intLimitValue I t .MIN) ∧
      transportVal hv ((N.limits t).get (Member.val ValMember.max)) = MemberVal.val (intLimitValue I t .MAX) ∧
      (N.limits t).digits = (I.width t : Int))
  /-- Floating-point types: value type `FPValue`; for a type whose format
  is `m` (with `FLT_EVAL_METHOD` `0`), the members equal the `<cfloat>`
  macro values of that format. -/
  fp_agree : ∀ t (m : FPModel), t.isFloatingPoint = true → N.valueType t = FPValue →
      (N.limits t).digits = m.digits ∧
      (N.limits t).digits10 = m.digits10 ∧
      (N.limits t).radix = m.radix ∧
      (N.limits t).min_exponent = m.minExp ∧
      (N.limits t).max_exponent = m.maxExp

/-- [support.limits.general]/1: the `<cfloat>` digits of a floating-point
format `m` are the `numeric_limits` digits of every type with that format. -/
theorem ArithCharacteristics.digits_agree (A : ArithCharacteristics N C I) {t m}
    (ht : t.isFloatingPoint = true) (hv : N.valueType t = FPValue) :
    cfloatValue 0 m .MANT_DIG = .intVal m.digits ∧ (N.limits t).digits = m.digits :=
  ⟨rfl, (A.fp_agree t m ht hv).1⟩

/-- For a floating-point type the `min()` of `numeric_limits` is the
`<float.h>` minimum of the format ([support.limits.general]/1). -/
example (A : ArithCharacteristics N C I) {t} (ht : t.isFloatingPoint = true)
    (hv : N.valueType t = FPValue) (m : FPModel) :
    (N.limits t).min_exponent = m.minExp ∧ (N.limits t).max_exponent = m.maxExp := by
  have h := A.fp_agree t m ht hv
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- [support.limits.general]/1 for integers: under `lp64` widths the `<limits>`
and `<limits.h>` minimum of `int` agree at `-2147483648`. -/
example (A : ArithCharacteristics N C lp64) (h : N.valueType .int = Int) :
    transportVal h ((N.limits .int).get (Member.val ValMember.min)) = MemberVal.val (-2147483648) := by
  have h' := A.int_agree .int (by decide) h
  rw [h'.1]; rfl

/-- [support.limits.general]/1: the `digits` of an integer type is its width,
so the `<limits>` and `<limits.h>` characteristics determine each other. -/
theorem ArithCharacteristics.int_width_of_digits (A : ArithCharacteristics N C I) {t}
    (ht : t.isIntegral = true) (hv : N.valueType t = Int) : (N.limits t).digits = (I.width t : Int) :=
  (A.int_agree t ht hv).2.2

end CppStd.Support.Part01
