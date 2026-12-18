import CppStd.Time.Part05.Details
import CppStd.Time.Part05.ZonedTime

/-!
# [time.zone.zonedtime.overview] /3, [time.zone.zonedtime.ctor]: class template
argument deduction, `time-zone-representation` and the `is_convertible_v`
constraints at arbitrary precision

The deduction guides of `zoned_time` are modelled as total functions from the
(period of the) argument types to the deduced class: a period `Duration` and
the `TimeZonePtr` the class is instantiated with. `time-zone-representation<T>`
is `const time_zone*` when `T` is convertible to `string_view` and
`remove_cvref_t<T>` otherwise. The constraints of the converting constructors
are `is_convertible_v<sys_time<Duration2>, sys_time<Duration>>`, i.e. the
period of `Duration` divides that of `Duration2` ([time.duration]/2,
[time.point]/1); the constructors below take that constraint as an explicit
`Option` and return `none` when it is not satisfied.
-/

namespace CppStd.Time.Part05

/-! ### [time.zone.zonedtime.overview] Deduction guides -/

/-- The first argument of the deduction guides of `zoned_time`: a type
convertible to `string_view` (a time zone name) or a time-zone pointer type
`P`. -/
inductive TimeZonePtrOrName where
  /-- `is_convertible_v<T, string_view>` is `true`: a zone name. -/
  | name
  /-- A time-zone pointer type. -/
  | ptr (P : Type)

/-- `time-zone-representation<T>` ([time.zone.zonedtime.overview]):
`conditional_t<is_convertible_v<T, string_view>, const time_zone*, remove_cvref_t<T>>`.
`const time_zone*` is `TimeZone` in this model. -/
def timeZoneRepresentation : TimeZonePtrOrName → Type
  | .name => TimeZone
  | .ptr P => P

theorem timeZoneRepresentation_name : timeZoneRepresentation .name = TimeZone := rfl

theorem timeZoneRepresentation_ptr (P : Type) : timeZoneRepresentation (.ptr P) = P := rfl

/-- The `TimeZonePtr` template argument deduced for a class
`zoned_time<Duration, TimeZonePtr>`. -/
abbrev TimeZonePtr := TimeZonePtrOrName

/-- The class deduced by a deduction guide: `zoned_time<Duration, TimeZonePtr>`. -/
structure DeducedZonedTime where
  /-- `Duration`, the second template argument. -/
  duration : Period
  /-- `TimeZonePtr`, the first template argument. -/
  ptr : TimeZonePtr


/-- `time-zone-representation<T>` as the template argument of the deduced
class: `const time_zone*` for names, `T` itself otherwise. -/
def timeZoneRepresentationArg : TimeZonePtrOrName → TimeZonePtrOrName
  | .name => .ptr TimeZone
  | .ptr P => .ptr P

theorem timeZoneRepresentationArg_name : timeZoneRepresentationArg .name = .ptr TimeZone := rfl

theorem timeZoneRepresentationArg_ptr (P : Type) : timeZoneRepresentationArg (.ptr P) = .ptr P := rfl

/-- [time.zone.zonedtime.overview] guide `zoned_time() -> zoned_time<seconds>`:
`zoned_time<seconds, const time_zone*>`. -/
def deduceDefault : DeducedZonedTime := ⟨Period.second, .ptr TimeZone⟩

instance : Inhabited DeducedZonedTime := ⟨deduceDefault⟩

/-- [time.zone.zonedtime.overview] guide
`zoned_time(TimeZonePtrOrName&&) -> zoned_time<seconds, time-zone-representation<T>>`. -/
def deduceZone (t : TimeZonePtrOrName) : DeducedZonedTime :=
  ⟨Period.second, timeZoneRepresentationArg t⟩

/-- [time.zone.zonedtime.overview] guide
`zoned_time(TimeZonePtrOrName&&, sys_time<Duration>) ->
zoned_time<common_type_t<Duration, seconds>, time-zone-representation<T>>`. -/
def deduceZoneSys (t : TimeZonePtrOrName) (p : Period) : DeducedZonedTime :=
  ⟨Period.common p Period.second, timeZoneRepresentationArg t⟩

/-- [time.zone.zonedtime.overview] guide
`zoned_time(TimeZonePtrOrName&&, local_time<Duration>, choose = choose::earliest) ->
zoned_time<common_type_t<Duration, seconds>, time-zone-representation<T>>`. -/
def deduceZoneLocal (t : TimeZonePtrOrName) (p : Period) (_c : Choose := .earliest) : DeducedZonedTime :=
  deduceZoneSys t p

/-- [time.zone.zonedtime.overview] guide
`zoned_time(TimeZonePtrOrName&&, zoned_time<Duration, TimeZonePtr2>, choose = choose::earliest) ->
zoned_time<common_type_t<Duration, seconds>, time-zone-representation<T>>`. -/
def deduceZoneZoned (t : TimeZonePtrOrName) (p : Period) (_c : Choose := .earliest) : DeducedZonedTime :=
  deduceZoneSys t p

/-- The default `choose` argument of the guides does not take part in
deduction: the deduced class does not depend on it. -/
theorem deduceZoneLocal_choose (t : TimeZonePtrOrName) (p : Period) (c : Choose) :
    deduceZoneLocal t p c = deduceZoneLocal t p := by
  cases c <;> rfl

theorem deduceZoneZoned_choose (t : TimeZonePtrOrName) (p : Period) (c : Choose) :
    deduceZoneZoned t p c = deduceZoneZoned t p := by
  cases c <;> rfl

/-- Deduction from a zone alone gives `seconds` precision; deduction from a
time point or a `zoned_time` gives the common type of its precision and
`seconds`, independently of the kind of zone argument. -/
theorem deduceZoneSys_duration (t : TimeZonePtrOrName) (p : Period) :
    (deduceZoneSys t p).duration = Period.common p Period.second := rfl

theorem deduceZone_duration (t : TimeZonePtrOrName) : (deduceZone t).duration = Period.second := rfl

/-- A name deduces `const time_zone*`; a pointer type deduces itself. -/
theorem deduceZoneSys_name (p : Period) :
    deduceZoneSys .name p = ⟨Period.common p Period.second, .ptr TimeZone⟩ := rfl

theorem deduceZoneSys_ptr (P : Type) (p : Period) :
    deduceZoneSys (.ptr P) p = ⟨Period.common p Period.second, .ptr P⟩ := rfl

/-! ### [time.zone.zonedtime.overview]/3 and the constructor constraints -/

/-- The constructors of `zoned_time` ([time.zone.zonedtime.ctor]), by the kind
of their first parameter. -/
inductive ZonedTimeCtor where
  /-- `zoned_time()` (/1). -/
  | default
  /-- `zoned_time(const sys_time<Duration>& st)` (/2). -/
  | sys
  /-- `zoned_time(TimeZonePtr z)` (/3). -/
  | zone
  /-- `zoned_time(string_view name)` (/4). -/
  | zoneName
  /-- `zoned_time(const zoned_time<Duration2, TimeZonePtr>& y)` (/5). -/
  | converting
  /-- `zoned_time(TimeZonePtr z, const sys_time<Duration>& st)` (/6). -/
  | zoneSys
  /-- `zoned_time(string_view name, const sys_time<Duration>& st)` (/7). -/
  | zoneNameSys
  /-- `zoned_time(TimeZonePtr z, const local_time<Duration>& tp)` (/8). -/
  | zoneLocal
  /-- `zoned_time(string_view name, const local_time<Duration>& tp)` (/9). -/
  | zoneNameLocal
  /-- `zoned_time(TimeZonePtr z, const local_time<Duration>& tp, choose c)` (/10). -/
  | zoneLocalChoose
  /-- `zoned_time(string_view name, const local_time<Duration>& tp, choose c)` (/11). -/
  | zoneNameLocalChoose
  /-- `zoned_time(TimeZonePtr z, const zoned_time<Duration2, TimeZonePtr2>& y)` (/12). -/
  | zoneZoned
  /-- `zoned_time(TimeZonePtr z, const zoned_time<Duration2, TimeZonePtr2>& y, choose)` (/13). -/
  | zoneZonedChoose
  /-- `zoned_time(string_view name, const zoned_time<Duration2, TimeZonePtr2>& y)` (/14). -/
  | zoneNameZoned
  /-- `zoned_time(string_view name, const zoned_time<Duration2, TimeZonePtr2>& y, choose c)` (/15). -/
  | zoneNameZonedChoose
  deriving Repr, DecidableEq, Inhabited

/-- The kind of the first parameter of a constructor of `zoned_time`. -/
inductive FirstParam where
  /-- No first parameter, or a time point. -/
  | none
  /-- A `TimeZonePtr`. -/
  | ptr
  /-- A `string_view`. -/
  | name
  deriving Repr, DecidableEq, Inhabited

/-- The kind of the first parameter of each constructor ([time.zone.zonedtime.ctor]). -/
def ZonedTimeCtor.firstParam : ZonedTimeCtor → FirstParam
  | .default => .none
  | .sys => .none
  | .zone => .ptr
  | .zoneName => .name
  | .converting => .none
  | .zoneSys => .ptr
  | .zoneNameSys => .name
  | .zoneLocal => .ptr
  | .zoneNameLocal => .name
  | .zoneLocalChoose => .ptr
  | .zoneNameLocalChoose => .name
  | .zoneZoned => .ptr
  | .zoneZonedChoose => .ptr
  | .zoneNameZoned => .name
  | .zoneNameZonedChoose => .name

/-- [time.zone.zonedtime.overview]/3: every constructor that accepts a
`string_view` as its first parameter does not participate in class template
argument deduction; the others do. -/
def ZonedTimeCtor.participatesInCtad (c : ZonedTimeCtor) : Bool :=
  !(c.firstParam == .name)

theorem ZonedTimeCtor.participatesInCtad_iff (c : ZonedTimeCtor) :
    c.participatesInCtad = false ↔ c.firstParam = .name := by
  simp only [ZonedTimeCtor.participatesInCtad]
  cases c <;> simp [ZonedTimeCtor.firstParam]

/-! ### `is_convertible_v<sys_time<Duration2>, sys_time<Duration>>` -/

/-- [time.duration]/2 and [time.point]/1: `sys_time<Duration2>` is implicitly
convertible to `sys_time<Duration>` exactly when `Duration2` is convertible
to `Duration`, i.e. `ratio_divide<Duration2::period, Duration::period>::den`
is `1`: the period of `Duration` divides that of `Duration2` (or `Duration`'s
`rep` is a floating-point type, which is not modelled). -/
def SysTimeConvertible (q p : Period) : Bool :=
  ((q.num * p.den) % (p.num * q.den)) == 0

theorem SysTimeConvertible_refl (p : Period) : SysTimeConvertible p p = true := by
  simp [SysTimeConvertible]

theorem SysTimeConvertible_of_eq {q p : Period} (h : q = p) : SysTimeConvertible q p = true := by
  rw [h]; exact SysTimeConvertible_refl p

/-- `common_type_t<Duration, seconds>` ([time.duration.common]): the period
`ratio<gcd(n1, n2), lcm(d1, d2)>` of the common type. -/
def commonPeriod (p q : Period) : Period :=
  ⟨Nat.gcd p.num q.num, Nat.lcm p.den q.den⟩

theorem commonPeriod_valid {p q : Period} (hp : p.Valid) (hq : q.Valid) :
    (commonPeriod p q).Valid := by
  refine ⟨Nat.gcd_pos_of_pos_left _ hp.1, ?_⟩
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hp.2) (Nat.ne_of_gt hq.2))

/-- `Duration` is convertible to `common_type_t<Duration, X>` for any `X`: the
constraints `is_convertible_v<sys_time<Duration2>, sys_time<duration>>` of
[time.zone.zonedtime.ctor]/5, /12 and /13 are satisfied when `duration` is the
common type of `Duration2` and `seconds`. -/
theorem SysTimeConvertible_commonPeriod (p q : Period) :
    SysTimeConvertible p (commonPeriod p q) = true := by
  simp only [SysTimeConvertible, commonPeriod, beq_iff_eq]
  refine Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))

/-- [time.zone.members]/3 returns `sys_time<Duration>` for a
`local_time<Duration>` argument, so the constraints of
[time.zone.zonedtime.ctor]/8 and /10,
`is_convertible_v<decltype(z->to_sys(local_time<Duration>{})), sys_time<duration>>`,
hold when `duration` is `common_type_t<Duration, seconds>`. -/
theorem toSysConstraint (p : Period) : SysTimeConvertible p (commonPeriod p Period.second) = true :=
  SysTimeConvertible_commonPeriod p Period.second

/-- When `Duration2` is convertible to `Duration`, converting a count from
`Duration2` to `Duration` and back is the identity: the conversion is exact,
so [time.zone.zonedtime.ctor]/5, /12 and /13 copy `y.tp_` unchanged. -/
theorem convert_convert_of_convertible {q p : Period} (hp : p.Valid) (hq : q.Valid) (c : Int)
    (h : SysTimeConvertible q p = true) : Period.convert p q (Period.convert q p c) = c := by
  simp only [SysTimeConvertible, beq_iff_eq] at h
  have hB : (0 : Int) < (q.den : Int) * p.num := by
    have h1 : (0 : Int) < (q.den : Int) := Int.ofNat_lt.mpr hq.2
    have h2 : (0 : Int) < (p.num : Int) := Int.ofNat_lt.mpr hp.1
    exact Int.mul_pos h1 h2
  have hA : (0 : Int) < (q.num : Int) * p.den := by
    have h1 : (0 : Int) < (q.num : Int) := Int.ofNat_lt.mpr hq.1
    have h2 : (0 : Int) < (p.den : Int) := Int.ofNat_lt.mpr hp.2
    exact Int.mul_pos h1 h2
  have h' : q.num * p.den % (q.den * p.num) = 0 := by
    rw [Nat.mul_comm p.num q.den] at h; exact h
  have hdvd : ((q.den : Int) * p.num) ∣ ((q.num : Int) * p.den) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h')
  obtain ⟨k, hk⟩ := hdvd
  simp only [Period.convert]
  have e1 : c * ((q.num : Int) * p.den) = (c * k) * ((q.den : Int) * p.num) := by
    rw [hk]
    simp only [Int.mul_comm, Int.mul_assoc]
  rw [e1, Period.truncDiv_exact (Int.mul_emod_left _ _), Int.mul_ediv_cancel _ (Int.ne_of_gt hB)]
  have e2 : (c * k) * ((p.num : Int) * q.den) = c * ((q.num : Int) * p.den) := by
    rw [hk]
    simp only [Int.mul_comm, Int.mul_assoc]
  rw [e2]
  have e3 : ((p.den : Int) * q.num) = ((q.num : Int) * p.den) := by
    simp only [Int.mul_comm]
  rw [e3, Period.truncDiv_exact (Int.mul_emod_left _ _), Int.mul_ediv_cancel _ (Int.ne_of_gt hA)]

/-! ### The converting constructors at arbitrary precision -/

/-- [time.zone.zonedtime.ctor]/5 `zoned_time(const zoned_time<Duration2, TimeZonePtr>& y)`:
participates only when `is_convertible_v<sys_time<Duration2>, sys_time<Duration>>`
is `true`; then `zone_` is `y.zone_` and `tp_` is `y.tp_` converted to
`Duration`. -/
def CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked (q p : Period) (z : TimeZone) (y : ZonedTimeP q) :
    Option (ZonedTimeP p) :=
  if SysTimeConvertible q p then some (CppStd.Time.Part05.ZonedTimeP.ofConverted z y) else none

/-- [time.zone.zonedtime.ctor]/12 and /13 `zoned_time(TimeZonePtr z, const zoned_time<Duration2, TimeZonePtr2>& y, choose)`: the same constraint; `zone_` is `z`, `tp_` is `y.tp_` (the `choose` parameter has no effect, /13). -/
def CppStd.Time.Part05.ZonedTimeP.ofZoneZonedChecked (q p : Period) (z : TimeZone) (y : ZonedTimeP q) (_c : Choose) :
    Option (ZonedTimeP p) :=
  CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked q p z y

theorem CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked_convertible {q p : Period} (h : SysTimeConvertible q p = true)
    (z : TimeZone) (y : ZonedTimeP q) :
    CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked q p z y = some (CppStd.Time.Part05.ZonedTimeP.ofConverted z y) := by
  simp only [CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked, ite_eq_left h]

/-- The constraint is satisfied for the `duration` (`common_type_t<Duration, seconds>`)
of the constructed `zoned_time`. -/
theorem CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked_commonPeriod (q : Period) (z : TimeZone) (y : ZonedTimeP q) :
    CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked q (commonPeriod q Period.second) z y =
      some (CppStd.Time.Part05.ZonedTimeP.ofConverted z y) :=
    CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked_convertible (SysTimeConvertible_commonPeriod q Period.second) z y

/-- [time.zone.zonedtime.ctor]/5, /12, /13: the `choose` parameter of /13 has
no effect. -/
theorem CppStd.Time.Part05.ZonedTimeP.ofZoneZonedChecked_choose (q p : Period) (z : TimeZone) (y : ZonedTimeP q)
    (c c' : Choose) : CppStd.Time.Part05.ZonedTimeP.ofZoneZonedChecked q p z y c = CppStd.Time.Part05.ZonedTimeP.ofZoneZonedChecked q p z y c' := rfl

/-- [time.zone.zonedtime.ctor]/5, /12, /13: when the constraint holds the
conversion of `y.tp_` is exact: viewed at `Duration2` again it is `y.tp_`. -/
theorem CppStd.Time.Part05.ZonedTimeP.ofConverted_convertible_exact {q p : Period} (hp : p.Valid) (hq : q.Valid)
    (h : SysTimeConvertible q p = true) (z : TimeZone) (y : ZonedTimeP q) :
    (CppStd.Time.Part05.ZonedTimeP.ofConverted z y (p := p)).tp.convertTo q = y.tp := by
  cases y
  simp only [CppStd.Time.Part05.ZonedTimeP.ofConverted, TimePoint.convertTo]
  congr 1
  exact convert_convert_of_convertible hp hq _ h

/-- [time.zone.zonedtime.ctor]/5, /12 and /13: when the constraint fails the
constructor does not participate in overload resolution. -/
theorem CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked_not {q p : Period} (h : SysTimeConvertible q p = false)
    (z : TimeZone) (y : ZonedTimeP q) : CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked q p z y = none := by
  rw [CppStd.Time.Part05.ZonedTimeP.ofConvertedChecked, ite_eq_right (fun hc => by rw [h] at hc; exact Bool.noConfusion hc)]

/- Examples ([time.duration]/2): `seconds` is convertible to `milliseconds`
(1 s = 1000 ms, exactly), `milliseconds` is not convertible to `seconds`
(1 ms = 1/1000 s is not a whole number of seconds); `ratio<3, 2>` and
`ratio<1, 1>` are not convertible to each other. -/
#guard SysTimeConvertible Period.second Period.millisecond = true
#guard SysTimeConvertible Period.millisecond Period.second = false
#guard SysTimeConvertible Period.second Period.second = true
#guard SysTimeConvertible (Period.mk 3 2) Period.second = false
#guard SysTimeConvertible Period.second (Period.mk 3 2) = false
#guard (commonPeriod Period.second Period.millisecond).num = 1
#guard (commonPeriod Period.second Period.millisecond).den = 1000
#guard (commonPeriod (Period.mk 3 2) Period.second).num = 1
#guard (commonPeriod (Period.mk 3 2) Period.second).den = 2

end CppStd.Time.Part05
