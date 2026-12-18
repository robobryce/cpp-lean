/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: shared vocabulary for classifying the behavior of a program
  from a condition ([intro.multithread], [intro.execution]).
-/

import CppStd.Core

/-!
# Behavior classification

The draft classifies the behavior of a program as undefined, erroneous,
unspecified, or implementation-defined when a condition holds. `behaviorIf`
records such a rule as a function of the condition, and the theorems below
extract the classification.
-/

namespace CppStd.Basic.Part03

open Classical

/-- The behavior of a program is `b` if `cond` holds, and defined otherwise. -/
noncomputable def behaviorIf (cond : Prop) (b : BehaviorClass) : BehaviorClass :=
  if cond then b else .defined

theorem behaviorIf_of_cond {cond : Prop} (b : BehaviorClass) (h : cond) :
    behaviorIf cond b = b := by simp [behaviorIf, h]

theorem behaviorIf_not {cond : Prop} (b : BehaviorClass) (h : ¬cond) :
    behaviorIf cond b = .defined := by simp [behaviorIf, h]

/-- Undefined behavior if `cond` holds. -/
noncomputable abbrev ubIf (cond : Prop) : BehaviorClass := behaviorIf cond .undefined

/-- Erroneous behavior if `cond` holds. -/
noncomputable abbrev errIf (cond : Prop) : BehaviorClass := behaviorIf cond .erroneous

/-- Unspecified behavior if `cond` holds. -/
noncomputable abbrev unspecIf (cond : Prop) : BehaviorClass := behaviorIf cond .unspecified

/-- Implementation-defined behavior if `cond` holds. -/
noncomputable abbrev impldefIf (cond : Prop) : BehaviorClass := behaviorIf cond .implementationDefined

end CppStd.Basic.Part03
