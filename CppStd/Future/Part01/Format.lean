import CppStd.Future.Part01.Locale

/-!
# [depr.format], [depr.format.syn], [depr.format.arg], [depr.ctime]
-/

namespace CppStd.Future.Part01

/-! ## [depr.format.syn] Header `<format>` synopsis -/

/-- [depr.format.syn]/1: the addition to `<format>`. -/
def visitFormatArgSig : String :=
  "template<class Visitor, class Context> decltype(auto) visit_format_arg(Visitor&& vis, basic_format_arg<Context> arg)"
#guard visitFormatArgSig.startsWith "template<class Visitor, class Context>"
#guard visitFormatArgSig.endsWith "basic_format_arg<Context> arg)"

/-- A `basic_format_arg<Context>` holds one alternative of its variant. -/
structure BasicFormatArg (α : Type) where
  /-- The exposition-only `value_`. -/
  value : α

/-- [depr.format.arg]/2 Effects: Equivalent to
`return visit(std::forward<Visitor>(vis), arg.value_);`. -/
def visitFormatArg {α β : Type} (vis : α → β) (arg : BasicFormatArg α) : β :=
  vis arg.value

/-- The Effects clause is an identity. -/
theorem visitFormatArg_eq (vis : α → β) (a : α) : visitFormatArg vis ⟨a⟩ = vis a := rfl

/-! ## [depr.ctime] Deprecated time formatting -/

/-- The declaration signatures. -/
def asctimeSig : String := "char* asctime(const tm* timeptr)"
def ctimeSig : String := "char* ctime(const time_t* timer)"

/-- [depr.ctime]/1: the additions to `<ctime>`. -/
def ctimeSynopsis : List String := [asctimeSig ++ ";", ctimeSig ++ ";"]
#guard ctimeSynopsis.length = 2

/-- [depr.ctime]/2: `asctime` and `ctime` are not required to avoid data
races ([res.on.data.races]). -/
def avoidsDataRaces (f : String) : Bool :=
  if f ∈ ["asctime", "ctime"] then false else true

/-- The two functions are not required to avoid data races. -/
theorem asctime_ctime_notRequiredToAvoidDataRaces :
    avoidsDataRaces "asctime" = false ∧ avoidsDataRaces "ctime" = false := by
  simp [avoidsDataRaces]

/-- The header in which they are declared. -/
def ctimeHeader : String := "ctime"
example : ctimeHeader = "ctime" := rfl

example : ctimeSynopsis = [asctimeSig ++ ";", ctimeSig ++ ";"] := rfl

/-- [res.on.data.races] reimplemented: a call `f(obj)` avoids data races if
`f` accesses only `obj` and `obj` is not modified concurrently; a function
that may also modify static storage is not required to avoid data races. -/
def ResOnDataRacesMayModify (f : String) : Bool := !avoidsDataRaces f

/-- `asctime`/`ctime` may modify static storage (shared by both). -/
theorem asctime_ctime_mayModify : ResOnDataRacesMayModify "asctime" = true := by
  simp [ResOnDataRacesMayModify, avoidsDataRaces]

end CppStd.Future.Part01
