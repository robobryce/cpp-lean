import CppStd.Time.Part05.Chrono

/-!
# [time.zone.info] Information classes

`sys_info` and `local_info` are the low-level results of querying a
`time_zone`. Their data members are modelled as plain counts: `begin` and
`end` are `sys_seconds` (seconds since the system clock epoch), `offset` a
count of `seconds`, `save` a count of `minutes`.
-/

namespace CppStd.Time.Part05

/-! ## [time.zone.info.sys] Class `sys_info` -/

/-- [time.zone.info.sys]/1 synopsis. -/
structure SysInfo where
  /-- `begin`: start of the interval in which `offset` and `abbrev` apply. -/
  begin : Int
  /-- `end`: end of that interval (exclusive). -/
  «end» : Int
  /-- `offset`: `local_time - sys_time` in seconds. -/
  offset : Int
  /-- `save`: extra daylight-saving information in minutes. -/
  save : Int
  /-- `abbrev`: the abbreviation in effect. -/
  «abbrev» : String
  deriving Repr, DecidableEq, Inhabited

namespace SysInfo

/-- A zero-initialized `sys_info`. -/
def zero : SysInfo := ⟨0, 0, 0, 0, ""⟩

/-- [time.zone.info.sys]/4: `st` is in the range `[begin, end)`. -/
def containsSys (i : SysInfo) (st : Int) : Prop := i.begin ≤ st ∧ st < i.«end»

/-- [time.zone.info.sys]/4 read through /5: the `sys_time` `st` has local
time `lt` under `i` iff `lt = st + offset` (`offset = local_time - sys_time`). -/
def relatesLocal (i : SysInfo) (st : Int) (lt : Int) : Prop := lt = st + i.offset

/-- The local time `tp` is governed by `i` iff the `sys_time` `tp - offset`
is in `[begin, end)`. -/
def containsLocal (i : SysInfo) (tp : Int) : Prop := i.begin + i.offset ≤ tp ∧ tp < i.«end» + i.offset

/-- [time.zone.info.sys]/6: a `sys_info` is on daylight saving time iff
`save != 0min`. -/
def onDaylightSaving (i : SysInfo) : Bool := i.save != 0

/-- [time.zone.info.sys]/6: `offset - save` suggests the offset the time zone
might use off daylight saving time. -/
def suggestedStandardOffset (i : SysInfo) : Int := i.offset - i.save * 60

/-- Boolean form of `containsLocal`, used in executable lookups. -/
def containsLocalB (i : SysInfo) (tp : Int) : Bool :=
  i.begin + i.offset ≤ tp && tp < i.«end» + i.offset

theorem containsLocalB_iff (i : SysInfo) (tp : Int) : i.containsLocalB tp = true ↔ i.containsLocal tp := by
  simp [containsLocalB, containsLocal]

/-- Boolean form of `containsSys`. -/
def containsSysB (i : SysInfo) (st : Int) : Bool := i.begin ≤ st && st < i.«end»

theorem containsSysB_iff (i : SysInfo) (st : Int) : i.containsSysB st = true ↔ i.containsSys st := by
  simp [containsSysB, containsSys]

end SysInfo

/-- The implementation's choice of how `operator<<` streams a `sys_info`
([time.zone.info.sys]/8: an unspecified format). -/
structure SysInfoStream where
  /-- The characters produced for a `sys_info`. -/
  format : SysInfo → String

/-! ## [time.zone.info.local] Class `local_info` -/

/-- [time.zone.info.local]/2: the result of converting a `local_time` to a
`sys_time`. -/
inductive LocalResult where
  /-- `unique`: the conversion is unique. -/
  | unique
  /-- `nonexistent`: the `local_time` is in a gap between two `sys_time`s. -/
  | nonexistent
  /-- `ambiguous`: two `sys_time`s convert to this `local_time`. -/
  | ambiguous
  deriving Repr, DecidableEq, Inhabited

namespace LocalResult

/-- The `int` value of the corresponding `local_info` static member. -/
def toInt : LocalResult → Int
  | unique => 0
  | nonexistent => 1
  | ambiguous => 2

/-- The value is one of the three `local_info` constants. -/
theorem toInt_mem (r : LocalResult) : r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 := by
  cases r <;> simp [toInt]

end LocalResult

/-- [time.zone.info.local]/1 synopsis. -/
structure LocalInfo where
  /-- `result`: `unique` (0), `nonexistent` (1) or `ambiguous` (2). -/
  result : Int
  /-- `first`. -/
  first : SysInfo
  /-- `second`. -/
  second : SysInfo
  deriving Repr, DecidableEq, Inhabited

namespace LocalInfo

/-- `local_info::unique`. -/
def uniqueValue : Int := 0
/-- `local_info::nonexistent`. -/
def nonexistentValue : Int := 1
/-- `local_info::ambiguous`. -/
def ambiguousValue : Int := 2

theorem uniqueValue_eq : uniqueValue = LocalResult.unique.toInt := rfl
theorem nonexistentValue_eq : nonexistentValue = LocalResult.nonexistent.toInt := rfl
theorem ambiguousValue_eq : ambiguousValue = LocalResult.ambiguous.toInt := rfl

/-- [time.zone.info.local]/2, first bullet: a unique conversion fills `first`
and zero-initializes `second`. -/
def ofUnique (i : SysInfo) : LocalInfo := ⟨uniqueValue, i, SysInfo.zero⟩

/-- [time.zone.info.local]/2, second bullet: a nonexistent time fills `first`
with the `sys_info` that ends just prior and `second` with the one that
begins just after. -/
def ofNonexistent (before : SysInfo) (after : SysInfo) : LocalInfo :=
  ⟨nonexistentValue, before, after⟩

/-- [time.zone.info.local]/2, third bullet: an ambiguous time fills `first`
with the `sys_info` that ends just after and `second` with the one that
starts just before. -/
def ofAmbiguous (earlier : SysInfo) (later : SysInfo) : LocalInfo :=
  ⟨ambiguousValue, earlier, later⟩

/-- The `result` of a `local_info` is one of the three constants. -/
def validResult (li : LocalInfo) : Prop := li.result = uniqueValue ∨ li.result = nonexistentValue ∨ li.result = ambiguousValue

theorem ofUnique_validResult (i : SysInfo) : (ofUnique i).validResult := Or.inl rfl
theorem ofNonexistent_validResult (a b : SysInfo) : (ofNonexistent a b).validResult := Or.inr (Or.inl rfl)
theorem ofAmbiguous_validResult (a b : SysInfo) : (ofAmbiguous a b).validResult := Or.inr (Or.inr rfl)

end LocalInfo

/-- The implementation's choice of how `operator<<` streams a `local_info`
([time.zone.info.local]/3: an unspecified format). -/
structure LocalInfoStream where
  /-- The characters produced for a `local_info`. -/
  format : LocalInfo → String

end CppStd.Time.Part05
