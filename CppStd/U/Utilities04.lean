import CppStd.U.Utilities04.Basic
import CppStd.U.Utilities04.Variant
import CppStd.U.Utilities04.VariantOps
import CppStd.U.Utilities04.Any
import CppStd.U.Utilities04.Expected
import CppStd.U.Utilities04.Synopsis

/-!
# Unit utilities-04: `source/utilities.tex` lines 5976–8477

[variant] (`Utilities04/Variant.lean`, `Utilities04/VariantOps.lean`),
[any] (`Utilities04/Any.lean`), and [expected] through [expected.bad.void]
(`Utilities04/Expected.lean`); shared vocabulary is in
`Utilities04/Basic.lean`.
-/

namespace CppStd.Utilities04

/-- The subclause labels formalized by this unit, in draft order
([variant] … [expected.bad.void]). -/
def unitLabels : List String :=
  ["variant", "variant.general", "variant.syn", "variant.variant", "variant.variant.general",
   "variant.ctor", "variant.dtor", "variant.assign", "variant.mod", "variant.status",
   "variant.swap", "variant.helper", "variant.get", "variant.relops", "variant.visit",
   "variant.monostate", "variant.monostate.relops", "variant.specalg", "variant.bad.access",
   "variant.hash", "any", "any.general", "any.synop", "any.bad.any.cast", "any.class",
   "any.class.general", "any.cons", "any.assign", "any.modifiers", "any.observers",
   "any.nonmembers", "expected", "expected.general", "expected.syn", "expected.unexpected",
   "expected.un.general", "expected.un.cons", "expected.un.obs", "expected.un.swap",
   "expected.un.eq", "expected.bad", "expected.bad.void"]

end CppStd.Utilities04
