import CppStd.Time.Part05.Exceptions

/-!
# [time.zone.zonedtraits] `zoned_traits` and [time.zone.zonedtime] `zoned_time`

A `zoned_time` is a pair of a `time_zone` and a `sys_time` (modelled at
`seconds` precision). Constructors that may throw return `Except`, those
that may fail to locate a zone return `Option`.
-/

namespace CppStd.Time.Part05

/-! ## [time.zone.zonedtraits] Class template `zoned_traits` -/

/-- `zoned_traits<TimeZonePtr>`: the two hooks used by the constructors of
`zoned_time`. The `const time_zone*` specialization uses the database:
`default_zone()` is `current_zone()` and `locate_zone(name)` throws
`runtime_error` when the name is not found (modelled by `none`). -/
structure ZonedTraits (P : Type) where
  /-- `default_zone()`. -/
  default_zone : P
  /-- `locate_zone(name)`: `none` is the `runtime_error` case. -/
  locate_zone : String → Option P

/-- The zone used as `default_zone()` when the computer's zone is unknown:
UTC. -/
def utcZone : TimeZone := ⟨"UTC", [⟨0, 0, 0, 0, "UTC"⟩]⟩

/-- The `zoned_traits<const time_zone*>` specialization for a database and
a host zone. -/
def zonedTraitsTimeZone (db : Tzdb) (host : Option TimeZone) : ZonedTraits TimeZone :=
  ⟨host.getD utcZone, db.locateZone⟩

/-- The traits used with a database handle: `locate_zone` looks up the
database, `default_zone` is the computer's zone. -/
theorem zonedTraitsTimeZone_locate (db : Tzdb) (host : Option TimeZone) (tzName : String) :
    (zonedTraitsTimeZone db host).locate_zone tzName = db.locateZone tzName := rfl

theorem zonedTraitsTimeZone_default (db : Tzdb) (host : Option TimeZone) :
    (zonedTraitsTimeZone db host).default_zone = host.getD utcZone := rfl

namespace TimeZone

/-- If `to_sys(tp)` succeeds, the local time is unique and the result is
`tp - offset` ([time.zone.members]/4). -/
theorem toSys_ok_iff {tz : TimeZone} (h : WellFormed tz) (tp : Int) (st : Int)
    (hok : tz.toSys tp = .ok st) :
    ∃ i : SysInfo, localCandidates tz.segments tp = [i] ∧ st = tp - i.offset := by
  obtain ⟨r, -⟩ := localInfo_spec tz h tp
  rcases r with ⟨i, hc, -, -, -, -⟩ | ⟨i, j, hc, -, -, -, -, -, -⟩ | ⟨hc, k, a, b, hk, ha, hb, -, -, -, -⟩
  · exact ⟨i, hc, by rw [toSys_unique hc] at hok; injection hok with h; exact h.symm⟩
  · rw [toSys_ambiguous hc] at hok; simp at hok
  · rw [toSys_nonexistent hc hk ha hb] at hok; simp at hok

end TimeZone

/-! ## [time.zone.zonedtime] Class template `zoned_time` -/

/-- [time.zone.zonedtime.overview]/1: `zone_` and `tp_`. -/
structure ZonedTime where
  /-- `zone_`. -/
  zone : TimeZone
  /-- `tp_`, a `sys_time` at `seconds` precision or finer. -/
  tp : Int
  deriving Repr, DecidableEq, Inhabited

namespace ZonedTime

/-- [time.zone.zonedtime.overview]/2: the invariant of a `zoned_time`: it
refers to a valid time zone and `tp_` lies in one of its transitions. -/
def Invariant (zt : ZonedTime) : Prop :=
  ∃ i, zt.zone.getInfo zt.tp = some i ∧ i ∈ zt.zone.segments

/-! ### [time.zone.zonedtime.ctor] Constructors -/

/-- [time.zone.zonedtime.ctor]/1 `zoned_time()`: `traits::default_zone()` and a
default-constructed `tp_` (the epoch). -/
def defaultZone (tr : ZonedTraits TimeZone) : ZonedTime := ⟨tr.default_zone, 0⟩

/-- [time.zone.zonedtime.ctor]/2 `zoned_time(st)`: `default_zone()` and `st`. -/
def ofSysDefault (tr : ZonedTraits TimeZone) (st : Int) : ZonedTime := ⟨tr.default_zone, st⟩

/-- [time.zone.zonedtime.ctor]/3 `zoned_time(z)`: `z` and the epoch. -/
def ofZone (z : TimeZone) : ZonedTime := ⟨z, 0⟩

/-- [time.zone.zonedtime.ctor]/4 `zoned_time(name)`: `locate_zone(name)` and
the epoch. -/
def ofName (tr : ZonedTraits TimeZone) (name : String) : Except String ZonedTime :=
  match tr.locate_zone name with
  | some z => .ok ⟨z, 0⟩
  | none => .error ("cannot find time zone " ++ name)

/-- [time.zone.zonedtime.ctor]/6 `zoned_time(z, st)`. -/
def ofZoneSys (z : TimeZone) (st : Int) : ZonedTime := ⟨z, st⟩

/-- [time.zone.zonedtime.ctor]/7 `zoned_time(name, st)`: as
`{locate_zone(name), st}`. -/
def ofNameSys (tr : ZonedTraits TimeZone) (name : String) (st : Int) : Except String ZonedTime :=
  match tr.locate_zone name with
  | some z => .ok ⟨z, st⟩
  | none => .error ("cannot find time zone " ++ name)

/-- [time.zone.zonedtime.ctor]/8 `zoned_time(z, tp)`: `tp_ = z->to_sys(tp)`,
which throws for an ambiguous or nonexistent `tp`. -/
def ofZoneLocal (z : TimeZone) (tp : Int) : Except ZoneError ZonedTime :=
  match z.toSys tp with
  | .ok st => .ok ⟨z, st⟩
  | .error e => .error e

theorem ofZoneLocal_ok (z : TimeZone) {tp st : Int} (h : z.toSys tp = .ok st) :
    ofZoneLocal z tp = .ok ⟨z, st⟩ := by
  rw [ofZoneLocal, h]

theorem ofZoneLocal_error (z : TimeZone) {tp : Int} {e : ZoneError} (h : z.toSys tp = .error e) :
    ofZoneLocal z tp = .error e := by
  rw [ofZoneLocal, h]

/-- [time.zone.zonedtime.ctor]/10 `zoned_time(z, tp, c)`: `tp_ = z->to_sys(tp, c)`. -/
def ofZoneLocalChoose (z : TimeZone) (tp : Int) (c : Choose) : ZonedTime :=
  ⟨z, z.toSysChoose tp c⟩

/-- [time.zone.zonedtime.ctor]/13 `zoned_time(z, y)`: `z` and `y.tp_`. -/
def ofZoneZoned (z : TimeZone) (y : ZonedTime) : ZonedTime := ⟨z, y.tp⟩

/-- [time.zone.zonedtime.ctor]/15 `zoned_time(name, y)`: as
`{locate_zone(name), y}`. -/
def ofNameZoned (tr : ZonedTraits TimeZone) (name : String) (y : ZonedTime) :
    Except String ZonedTime :=
  match tr.locate_zone name with
  | some z => .ok ⟨z, y.tp⟩
  | none => .error ("cannot find time zone " ++ name)

/-- [time.zone.zonedtime.ctor]/14 and /16: the `choose` parameter has no
effect: `zoned_time(z, y, c)` is `zoned_time(z, y)`. -/
def ofZoneZonedChoose (z : TimeZone) (y : ZonedTime) (_c : Choose) : ZonedTime := ofZoneZoned z y

theorem ofZoneZonedChoose_eq (z : TimeZone) (y : ZonedTime) (c : Choose) :
    ofZoneZonedChoose z y c = ofZoneZoned z y := rfl

/-! ### [time.zone.zonedtime.members] Member functions -/

/-- [time.zone.zonedtime.members]/1 `operator=(st)`: after the assignment
`get_sys_time() == st`; the zone is unchanged. -/
def assignSys (zt : ZonedTime) (st : Int) : ZonedTime := ⟨zt.zone, st⟩

/-- [time.zone.zonedtime.members]/2 `operator=(lt)`: after the assignment
`get_local_time() == lt`; the zone is unchanged. Uses `to_sys(lt)` and so
throws for ambiguous or nonexistent local times. -/
def assignLocal (zt : ZonedTime) (lt : Int) : Except ZoneError ZonedTime :=
  ofZoneLocal zt.zone lt

/-- [time.zone.zonedtime.members]/3 `operator sys_time()`. -/
def toSys (zt : ZonedTime) : Int := zt.tp

/-- [time.zone.zonedtime.members]/5 `get_time_zone()`. -/
def get_time_zone (zt : ZonedTime) : TimeZone := zt.zone

/-- [time.zone.zonedtime.members]/6 `get_local_time()`. -/
def get_local_time (zt : ZonedTime) : Int := zt.zone.toLocal zt.tp

/-- [time.zone.zonedtime.members]/7 `get_sys_time()`. -/
def get_sys_time (zt : ZonedTime) : Int := zt.tp

/-- [time.zone.zonedtime.members]/8 `get_info()`. -/
def get_info (zt : ZonedTime) : Option SysInfo := zt.zone.getInfo zt.tp

/-- [time.zone.zonedtime.members]/4 `operator local_time()`. -/
def toLocal (zt : ZonedTime) : Int := zt.get_local_time

theorem get_local_time_eq (zt : ZonedTime) : zt.get_local_time = zt.zone.toLocal zt.tp := rfl

theorem get_sys_time_eq (zt : ZonedTime) : zt.get_sys_time = zt.tp := rfl

/-- [time.zone.zonedtime.members]/1: after `operator=(st)`, `get_sys_time() == st`. -/
theorem assignSys_sys (zt : ZonedTime) (st : Int) :
    (zt.assignSys st).get_sys_time = st ∧ (zt.assignSys st).get_time_zone = zt.get_time_zone := by
  simp [assignSys, get_sys_time, get_time_zone]

/-- [time.zone.zonedtime.members]/2: after `operator=(lt)` (if it does not
throw), `get_local_time() == lt` for a well-formed zone. -/
theorem assignLocal_local (zt : ZonedTime) (h : zt.zone.WellFormed) (lt : Int)
    {st : ZonedTime} (hst : zt.assignLocal lt = .ok st) :
    st.get_local_time = lt ∧ st.get_time_zone = zt.get_time_zone := by
  rcases st with ⟨z, t⟩
  simp only [assignLocal, ofZoneLocal] at hst
  split at hst
  · next st' heq =>
    obtain ⟨hz, htp⟩ := ZonedTime.mk.inj (Except.ok.inj hst).symm
    subst hz
    refine ⟨?_, rfl⟩
    simp only [get_local_time]
    rw [htp]
    obtain ⟨i, hc, rfl⟩ := zt.zone.toSys_ok_iff h lt _ heq
    obtain ⟨b, ht⟩ := h.tiles
    have h1 := TimeZone.toLocal_from_sys_unique ht (c := Choose.earliest) hc
    rw [TimeZone.toSysChooseRaw_unique Choose.earliest hc] at h1
    exact h1
  · simp at hst

/-- [time.zone.zonedtime.overview]/2: a `zoned_time` built from a `sys_time`
in a well-formed zone, not before its first transition, satisfies the
invariant. -/
theorem invariant_ofSys (z : TimeZone) (h : z.WellFormed) (st : Int)
    (hst : ((z.segments.head?).map (·.begin)).getD st ≤ st) : (⟨z, st⟩ : ZonedTime).Invariant := by
  obtain ⟨i, hi, himem, -, -⟩ := z.getInfo_spec h st hst
  exact ⟨i, hi, himem⟩

/-- [time.zone.zonedtime.members]/3 and /4: the conversions. -/
theorem toSys_eq (zt : ZonedTime) : zt.toSys = zt.tp := rfl

theorem toLocal_eq (zt : ZonedTime) : zt.toLocal = zt.zone.toLocal zt.tp := rfl

/-! ### [time.zone.zonedtime.nonmembers] Non-member functions -/

/-- [time.zone.zonedtime.nonmembers]/1 `operator==`. -/
def eqv (x y : ZonedTime) : Bool := x.zone.eqv y.zone && x.tp == y.tp

/-- [time.zone.zonedtime.nonmembers]/1: `x == y` iff the zones have equal
names and the time points are equal. -/
theorem eqv_iff (x y : ZonedTime) : x.eqv y = true ↔ x.zone.name = y.zone.name ∧ x.tp = y.tp := by
  simp [eqv, TimeZone.eqv_iff, beq_iff_eq]

/-- [time.zone.zonedtime.nonmembers]/2 `operator<<`: equivalent to
`format(os.getloc(), "{:L%F %T %Z}", t)`, i.e. to formatting
`local_time_format(t.get_local_time(), &info.abbrev, &info.offset)` with
`info = t.get_info()`; it throws if the abbreviation is unavailable. -/
def stream (loc : Format.Locale) (zt : ZonedTime) (i : SysInfo) : Except String String :=
  Format.format loc (Format.localTimeFormat zt.get_local_time (some i.«abbrev») (some i.offset)).input
    { specs := specs "%F %T %Z" }

theorem stream_eq (loc : Format.Locale) (zt : ZonedTime) (i : SysInfo) :
    stream loc zt i = Format.format loc
      (Format.localTimeFormat zt.get_local_time (some i.«abbrev») (some i.offset)).input
      { specs := specs "%F %T %Z" } := rfl

/-- `operator<<` with the default (C) locale streams
`local_time_format(get_local_time(), abbrev, offset)` with `"%F %T %Z"`. -/
theorem stream_default (zt : ZonedTime) (i : SysInfo) :
    stream Format.Locale.c zt i = Format.replaceAll 64 Format.Locale.c
      (Format.localTimeFormat zt.get_local_time (some i.«abbrev») (some i.offset)).input
      (specs "%F %T %Z") := by
  rw [stream_eq]
  have h : specs "%F %T %Z" =
      [Format.ChronoSpec.conversion ⟨.none, .F⟩, .literal ' ', .conversion ⟨.none, .T⟩, .literal ' ',
        .conversion ⟨.none, .Z⟩] := by
    decide
  rw [h]
  rfl

end ZonedTime

end CppStd.Time.Part05
