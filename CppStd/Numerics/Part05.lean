import CppStd.Numerics.Part05.Cmath
import CppStd.Numerics.Part05.Functions
import CppStd.Numerics.Part05.Special
import CppStd.Numerics.Part05.Numbers
import CppStd.Numerics.Part05.LinalgSyn
import CppStd.Numerics.Part05.LinalgGeneral

/-!
# Unit numerics-05: `source/numerics.tex` lines 9204-11660

* `Cmath`: [c.math], [cmath.syn], [c.math.abs]/1-3
* `Functions`: [c.math.abs]/4, [c.math.hypot3], [c.math.lerp], [c.math.fpclass]
* `Special`: [sf.cmath] and its subclauses
* `Numbers`: [numbers], [numbers.syn], [math.constants]
* `LinalgSyn`: [linalg], [linalg.overview], [linalg.syn]
* `LinalgGeneral`: [linalg.general]
-/

namespace CppStd.Numerics.Part05

/-- [c.math], [numbers], [linalg]: the subclause labels of this unit, in draft
order, with the helper module that formalizes each. -/
def unitLabels : List (String × String) := [
  ("c.math", "Cmath"), ("cmath.syn", "Cmath"), ("c.math.abs", "Cmath"),
  ("c.math.hypot3", "Functions"), ("c.math.lerp", "Functions"),
  ("c.math.fpclass", "Functions"), ("sf.cmath", "Special"),
  ("sf.cmath.general", "Special")] ++
  (SfId.all.map fun i => (i.label, "Special")) ++ [
  ("numbers", "Numbers"), ("numbers.syn", "Numbers"), ("math.constants", "Numbers"),
  ("linalg", "LinalgSyn"), ("linalg.overview", "LinalgSyn"), ("linalg.syn", "LinalgSyn"),
  ("linalg.general", "LinalgGeneral")]

#guard unitLabels.length = 36

end CppStd.Numerics.Part05
