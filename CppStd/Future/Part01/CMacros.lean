import CppStd.Future.Part01.Deprecation

/-!
# [depr.c.macros] Deprecated C macros, [depr.cerrno] Deprecated error numbers
-/

namespace CppStd.Future.Part01

/-- The value of a macro whose definition is delegated to the C standard
library: "the same as in C header `h`". -/
inductive MacroValue where
  /-- Defined as in the C standard library header `header` (ISO C section
  `section`). -/
  | sameAsC (header : String) (sec : String)
  /-- An integer value. -/
  | int (v : Int)
  deriving Repr, DecidableEq, Inhabited

/-- A C macro of a C++ standard library header. -/
structure CMacro where
  name : String
  /-- What the macro expands to. -/
  expansion : MacroValue
  deriving Repr, DecidableEq, Inhabited

/-! ## [depr.c.macros] -/

/-- [depr.c.macros]/1: the macros of `<cfloat>`, defined the same as in the C
standard library header `<float.h>` (ISO C 5.3.5.3.3, 7.33.6). -/
def cfloatMacros : List CMacro :=
  [⟨"FLT_HAS_SUBNORM", .sameAsC "float.h" "5.3.5.3.3, 7.33.6"⟩,
   ⟨"DBL_HAS_SUBNORM", .sameAsC "float.h" "5.3.5.3.3, 7.33.6"⟩,
   ⟨"LDBL_HAS_SUBNORM", .sameAsC "float.h" "5.3.5.3.3, 7.33.6"⟩,
   ⟨"DECIMAL_DIG", .sameAsC "float.h" "5.3.5.3.3, 7.33.6"⟩]

#guard cfloatMacros.map (·.name) = ["FLT_HAS_SUBNORM", "DBL_HAS_SUBNORM", "LDBL_HAS_SUBNORM", "DECIMAL_DIG"]
#guard cfloatMacros.all (fun m => match m.expansion with
    | MacroValue.sameAsC "float.h" _ => true | _ => false) = true

/-- The macros of `<cfloat>` agree with the C header `<float.h>` on these
names: the constraint on the implementation's `<cfloat>` is that each of
these names is defined with the value it has in `<float.h>`. -/
def cfloatAgreesWithC (cfloatH : List CMacro) (cFloatH : List CMacro) : Prop :=
  ∀ m ∈ cfloatMacros, ∃ v, (cfloatH.find? (·.name == m.name)).map (·.expansion) = some v ∧
    (cFloatH.find? (·.name == m.name)).map (·.expansion) = some v

/-- [depr.c.macros]/2: in addition to being available via `<cfloat>`, the
macros `INFINITY` and `NAN` are available when `<cmath>` is included
(ISO C 7.12). -/
def cmathMacros : List CMacro :=
  [⟨"INFINITY", .sameAsC "math.h" "7.12"⟩, ⟨"NAN", .sameAsC "math.h" "7.12"⟩]

/-- [depr.c.macros]/3: the macro of `<stdbool.h>` (ISO C 7.19). -/
def stdboolMacros : List CMacro := [⟨"bool_true_false_are_defined", .int 1⟩]

#guard stdboolMacros = [⟨"bool_true_false_are_defined", .int 1⟩]
#guard (stdboolMacros.find? (·.name == "bool_true_false_are_defined")).map (·.expansion) = some (.int 1)

/-- `INFINITY` and `NAN` are not among the `<cfloat>` macros; they are the
additional macros of `<cmath>`. -/
theorem cmathMacros_disjoint_cfloat : ∀ m ∈ cmathMacros, m ∉ cfloatMacros := by
  decide

/-! ## [depr.cerrno] -/

/-- [depr.cerrno]/1: the additional macros of `<cerrno>`; their meaning is
defined by the POSIX standard ([depr.cerrno]/2). -/
def deprecatedErrnoMacros : List CMacro :=
  [⟨"ENODATA", .sameAsC "errno.h (POSIX)" ""⟩, ⟨"ENOSR", .sameAsC "errno.h (POSIX)" ""⟩,
   ⟨"ENOSTR", .sameAsC "errno.h (POSIX)" ""⟩, ⟨"ETIME", .sameAsC "errno.h (POSIX)" ""⟩]

/-- The deprecated `enum errc` enumerators of [depr.cerrno]/3. -/
inductive DeprecatedErrc where
  /-- `no_message_available`, `ENODATA`. -/
  | no_message_available
  /-- `no_stream_resources`, `ENOSR`. -/
  | no_stream_resources
  /-- `not_a_stream`, `ENOSTR`. -/
  | not_a_stream
  /-- `stream_timeout`, `ETIME`. -/
  | stream_timeout
  deriving Repr, DecidableEq, Inhabited

/-- [depr.cerrno]/3: the enumerators of `enum errc` defined in addition to
[system.error.syn], paired with the `cerrno` macro of the synopsis. -/
def deprecatedErrcTable : List (String × DeprecatedErrc) :=
  [("ENODATA", .no_message_available), ("ENOSR", .no_stream_resources),
   ("ENOSTR", .not_a_stream), ("ETIME", .stream_timeout)]

#guard deprecatedErrcTable.map Prod.fst = deprecatedErrnoMacros.map (·.name)

/-- [depr.cerrno]/4: the value of each `enum errc` enumerator is the same as
the value of the `cerrno` macro shown in the synopsis. -/
structure ErrcMacroAgreement where
  /-- Value of each `cerrno` macro. -/
  macroValue : String → Option Int
  /-- Value of each deprecated `errc` enumerator. -/
  errcValue : DeprecatedErrc → Option Int
  /-- The enumerator values equal the macro values. -/
  agree : ∀ p ∈ deprecatedErrcTable, macroValue p.1 = errcValue p.2

variable (A : ErrcMacroAgreement)

/-- Each deprecated enumerator has the value of its macro. -/
theorem ErrcMacroAgreement.no_message_available (A : ErrcMacroAgreement) :
    A.errcValue .no_message_available = A.macroValue "ENODATA" :=
  (A.agree ("ENODATA", .no_message_available) (by decide)).symm

theorem ErrcMacroAgreement.stream_timeout (A : ErrcMacroAgreement) :
    A.errcValue .stream_timeout = A.macroValue "ETIME" :=
  (A.agree ("ETIME", .stream_timeout) (by decide)).symm

/-- An implementation in which the POSIX macros have their conventional
values. -/
def posixErrno : ErrcMacroAgreement where
  macroValue := fun n =>
    if n = "ENODATA" then some (-1) else if n = "ENOSR" then some (-2)
    else if n = "ENOSTR" then some (-3) else if n = "ETIME" then some (-4) else none
  errcValue := fun e =>
    match e with
    | .no_message_available => some (-1) | .no_stream_resources => some (-2)
    | .not_a_stream => some (-3) | .stream_timeout => some (-4)
  agree := by
    intro p hp
    have : p ∈ [("ENODATA", DeprecatedErrc.no_message_available), ("ENOSR", .no_stream_resources),
      ("ENOSTR", .not_a_stream), ("ETIME", .stream_timeout)] := hp
    simp only [List.mem_cons, List.not_mem_nil] at this
    rcases this with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all

end CppStd.Future.Part01
