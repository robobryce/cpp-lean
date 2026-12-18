import CppStd.Utilities.Part04.Basic
import CppStd.Utilities.Part04.Variant
import CppStd.Utilities.Part04.VariantOps
import CppStd.Utilities.Part04.Any
import CppStd.Utilities.Part04.Expected
import CppStd.Utilities.Part04.Synopsis

/-!
# Unit utilities-04: `source/utilities.tex` lines 5976–8477

[variant] (`Utilities.Part04/Variant.lean`, `Utilities.Part04/VariantOps.lean`),
[any] (`Utilities.Part04/Any.lean`), and [expected] through [expected.bad.void]
(`Utilities.Part04/Expected.lean`); shared vocabulary is in
`Utilities.Part04/Basic.lean`.
-/

namespace CppStd.Utilities.Part04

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

end CppStd.Utilities.Part04
