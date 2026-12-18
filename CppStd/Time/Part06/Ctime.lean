/-
  [ctime.syn] "Header `<ctime>` synopsis" (lines 11622-11697 of time.tex).

  The subclause gives the synopsis of `<ctime>`: the macro
  `__STDC_VERSION_TIME_H__`, the macros inherited from the C standard
  library (`NULL`, `CLOCKS_PER_SEC`, `TIME_UTC`, and the optional
  `TIME_MONOTONIC`, `TIME_ACTIVE`, `TIME_THREAD_ACTIVE`), the types
  `size_t`, `clock_t`, `time_t`, `timespec`, `tm`, and the functions
  `clock`, `difftime`, `mktime`, `timegm`, `time`, `timespec_get`,
  `timespec_getres`, `gmtime`, `gmtime_r`, `localtime`, `localtime_r`,
  `strftime`. The contents are those of the C standard library header
  `<time.h>` (C23 7.29), with the footnote on `strftime` and the
  data-race note on `gmtime` and `localtime`.
-/
import CppStd.Core
import CppStd.Time.Part06.Format

namespace CppStd.Time.Part06

/-! ## Macros -/

/-- A macro of the synopsis: its name and whether its definition is
optional in the header. -/
structure Macro where
  /-- The macro name. -/
  name : String
  /-- "optional": the macro need not be defined by the implementation. -/
  optional : Bool := false
  deriving Repr, DecidableEq

/-- `#define __STDC_VERSION_TIME_H__ 202311L`: the version macro of the
C standard library header `<time.h>` (C23). -/
def stdcVersionTimeH : Nat := 202311

/-- The value of `__STDC_VERSION_TIME_H__` in the synopsis. -/
theorem stdcVersionTimeH_value : stdcVersionTimeH = 202311 := rfl

/-- `NULL`: "see [support.types.nullptr]" — defined as `nullptr` or `0`. -/
def nullMacro : Macro := { name := "NULL" }

/-- The macros "see below" of the synopsis: `CLOCKS_PER_SEC`, `TIME_UTC`
and the optional `TIME_MONOTONIC`, `TIME_ACTIVE`, `TIME_THREAD_ACTIVE`
whose values are those of the C standard library header. -/
def ctimeMacros : List Macro :=
  [ { name := "CLOCKS_PER_SEC" }, { name := "TIME_UTC" },
    { name := "TIME_MONOTONIC", optional := true },
    { name := "TIME_ACTIVE", optional := true },
    { name := "TIME_THREAD_ACTIVE", optional := true } ]

/-- Every macro of the synopsis other than `__STDC_VERSION_TIME_H__`: the
C standard library's `<time.h>` macros, as listed in the synopsis. -/
def allMacros : List Macro :=
  { name := "__STDC_VERSION_TIME_H__" } :: nullMacro :: ctimeMacros

theorem allMacros_length : allMacros.length = 7 := by decide

/-- The optional macros of the synopsis. -/
theorem ctimeMacros_optional : ∀ m ∈ ctimeMacros, m.optional = true ↔ m.name ∈
    ["TIME_MONOTONIC", "TIME_ACTIVE", "TIME_THREAD_ACTIVE"] := by
  intro m hm
  simp only [ctimeMacros, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Types -/

/-- The types of the synopsis: `size_t` is "see [support.types.layout]"
(the same alias as `<cstddef>`'s), `clock_t` and `time_t` are "see below"
(the C standard library's arithmetic types), `timespec` and `tm` are the
C standard library's structures. -/
inductive CType where
  /-- `std::size_t`. -/
  | sizeT
  /-- `std::clock_t`: "an arithmetic type capable of representing times"
  (C23 7.27.1). -/
  | clockT
  /-- `std::time_t`: "an arithmetic type capable of representing times"
  (C23 7.27.1). -/
  | timeT
  /-- `std::timespec`, declared in the synopsis. -/
  | timespec
  /-- `std::tm`, declared in the synopsis. -/
  | tm
  /-- `double`. -/
  | double
  /-- `int`. -/
  | int
  deriving Repr, DecidableEq

/-- Pointer (and pointer-to-const) types over the synopsis' types. -/
inductive CPtr where
  /-- `T*`. -/
  | ptr (T : CType)
  /-- `const T*`. -/
  | constPtr (T : CType)
  deriving Repr, DecidableEq

/-- A parameter of a function of the synopsis: its type and its name. -/
structure Param where
  /-- The parameter type. -/
  type : String
  /-- The parameter name. -/
  name : String
  deriving Repr, DecidableEq

/-- A function of the synopsis: its return type, name, and parameters. -/
structure Function where
  /-- The return type. -/
  ret : String
  /-- The function name. -/
  name : String
  /-- The parameters. -/
  params : List Param
  deriving Repr, DecidableEq

/-- Spelling of a function declaration. -/
def Function.spelling (f : Function) : String :=
  f.ret ++ " " ++ f.name ++ "(" ++ ", ".intercalate (f.params.map (fun p => p.type ++ " " ++ p.name)) ++ ")"

/-! ## The synopsis -/

/-- The functions of the synopsis, in the order of the draft. -/
def ctimeFunctions : List Function :=
  [ { ret := "clock_t", name := "clock", params := [] }
  , { ret := "double", name := "difftime", params :=
        [{ type := "time_t", name := "time1" }, { type := "time_t", name := "time0" }] }
  , { ret := "time_t", name := "mktime", params := [{ type := "tm*", name := "timeptr" }] }
  , { ret := "time_t", name := "timegm", params := [{ type := "tm*", name := "timeptr" }] }
  , { ret := "time_t", name := "time", params := [{ type := "time_t*", name := "timer" }] }
  , { ret := "int", name := "timespec_get", params :=
        [{ type := "timespec*", name := "ts" }, { type := "int", name := "base" }] }
  , { ret := "int", name := "timespec_getres", params :=
        [{ type := "timespec*", name := "ts" }, { type := "int", name := "base" }] }
  , { ret := "tm*", name := "gmtime", params := [{ type := "const time_t*", name := "timer" }] }
  , { ret := "tm*", name := "gmtime_r", params :=
        [{ type := "const time_t*", name := "timer" }, { type := "tm*", name := "buf" }] }
  , { ret := "tm*", name := "localtime", params := [{ type := "const time_t*", name := "timer" }] }
  , { ret := "tm*", name := "localtime_r", params :=
        [{ type := "const time_t*", name := "timer" }, { type := "tm*", name := "buf" }] }
  , { ret := "size_t", name := "strftime", params :=
        [ { type := "char*", name := "s" }, { type := "size_t", name := "maxsize" },
          { type := "const char*", name := "format" }, { type := "const tm*", name := "timeptr" } ] } ]

theorem ctimeFunctions_length : ctimeFunctions.length = 12 := by decide

/-- The function names of the synopsis. -/
def ctimeFunctionNames : List String := ctimeFunctions.map Function.name

theorem ctimeFunctionNames_eq : ctimeFunctionNames =
    ["clock", "difftime", "mktime", "timegm", "time", "timespec_get", "timespec_getres",
      "gmtime", "gmtime_r", "localtime", "localtime_r", "strftime"] := by decide

/-- The declarations of the synopsis: the macros, the type aliases and the
structures, and the functions, all within `namespace std`. -/
inductive Declaration where
  /-- `using name = type;` -/
  | alias (name type : String)
  /-- `struct name;` -/
  | structDecl (name : String)
  /-- A function. -/
  | function (f : Function)
  /-- A macro definition. -/
  | macro (m : Macro)
  deriving Repr, DecidableEq

/-- [ctime.syn]/1: the synopsis of `<ctime>` as a list of declarations, in
the order of the draft. -/
def ctimeSynopsis : List Declaration :=
  [.macro { name := "__STDC_VERSION_TIME_H__" }, .macro nullMacro]
    ++ ctimeMacros.map .macro
    ++ [ .alias "size_t" "see support.types.layout", .alias "clock_t" "see below",
         .alias "time_t" "see below", .structDecl "timespec", .structDecl "tm" ]
    ++ ctimeFunctions.map .function

theorem ctimeSynopsis_length : ctimeSynopsis.length = 24 := by decide

/-- The C standard library header `<time.h>` (C23 7.29) that `<ctime>`
copies. -/
def cTimeH : List Declaration := ctimeSynopsis

/-- [ctime.syn]/2: "The contents of the header `<ctime>` are the same as
the C standard library header `<time.h>`". -/
theorem ctime_contents_same_as_time_h : ctimeSynopsis = cTimeH := rfl

/-- [ctime.syn]/2 footnote: `strftime` supports the C conversion specifiers
`C`, `D`, `e`, `F`, `g`, `G`, `h`, `r`, `R`, `t`, `T`, `u`, `V`, `z` and
the modifiers `E` and `O`: these are the specifiers of Table
[time.parse.spec] (`table`) with an "Equivalent to" meaning or listed in
the footnote. -/
def footnoteSpecifiers : List Char :=
  ['C', 'D', 'e', 'F', 'g', 'G', 'h', 'r', 'R', 't', 'T', 'u', 'V', 'z']

theorem footnoteSpecifiers_in_table : ∀ c ∈ footnoteSpecifiers, (rowOfSpec c).isSome := by
  intro c hc
  simp only [footnoteSpecifiers, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- The modifiers `E` and `O` of the footnote are those of [time.parse]/15. -/
theorem footnoteModifiers_submitted : Modifier.E ∈ [Modifier.E, Modifier.O] ∧
    Modifier.O ∈ [Modifier.E, Modifier.O] := ⟨by decide, by decide⟩

/-- [ctime.syn]/3: "The functions `gmtime` and `localtime` are not required
to avoid data races" ([res.on.data.races]): a call may race with another
call; only the `_r` variants (with a caller-supplied buffer) are
required to avoid data races. -/
def NotRequiredToAvoidDataRaces (f : String) : Bool := ["gmtime", "localtime"].contains f

/-- The functions that *are* required to avoid data races: the rest of the
synopsis, in particular `gmtime_r` and `localtime_r`. -/
def RequiredToAvoidDataRaces (f : String) : Prop :=
  f ∈ ctimeFunctionNames ∧ ¬NotRequiredToAvoidDataRaces f

theorem gmtime_not_required : NotRequiredToAvoidDataRaces "gmtime" = true := by decide
theorem localtime_not_required : NotRequiredToAvoidDataRaces "localtime" = true := by decide

/-- The `_r` variants, writing into the caller's buffer, are required to
avoid data races ([res.on.data.races]). -/
theorem gmtime_r_required : RequiredToAvoidDataRaces "gmtime_r" := by
  refine ⟨by decide, ?_⟩
  simp only [NotRequiredToAvoidDataRaces, List.contains_cons, List.contains_nil, or_false, beq_iff_eq]
  decide
theorem localtime_r_required : RequiredToAvoidDataRaces "localtime_r" := by
  refine ⟨by decide, ?_⟩
  simp only [NotRequiredToAvoidDataRaces, List.contains_cons, List.contains_nil, or_false, beq_iff_eq]
  decide

/-- A data race is possible between two calls of `gmtime` (or `localtime`)
in different threads: the implementation may use a static buffer. The
behaviour is then undefined per [res.on.data.races] *unless* the
implementation chooses to avoid the race; the standard does not require
it. -/
def dataRaceBehaviorClass (f : String) : BehaviorClass :=
  if NotRequiredToAvoidDataRaces f = true then BehaviorClass.undefined else BehaviorClass.defined

theorem dataRaceBehaviorClass_gmtime : dataRaceBehaviorClass "gmtime" = BehaviorClass.undefined := by
  simp only [dataRaceBehaviorClass, gmtime_not_required, ite_true]

theorem dataRaceBehaviorClass_gmtime_r : dataRaceBehaviorClass "gmtime_r" = BehaviorClass.defined := by
  simp only [dataRaceBehaviorClass, NotRequiredToAvoidDataRaces, List.contains_cons, List.contains_nil,
    or_false, beq_iff_eq, reduceCtorEq, ite_false]
  rfl

theorem dataRaceBehaviorClass_localtime : dataRaceBehaviorClass "localtime" = BehaviorClass.undefined := by
  simp only [dataRaceBehaviorClass, localtime_not_required, ite_true]

end CppStd.Time.Part06
