import CppStd.Time.Part05.TimeZone
import CppStd.Time.Part05.Format

/-!
# [time.zone.db] The time zone database, [time.zone.exception] the exception
classes, [time.zone.leap] `leap_second` and [time.zone.link] `time_zone_link`

`tzdb` is modelled by its four members; `locate_zone` and `current_zone` are
total functions returning an option (`none` is the `runtime_error` case).
`tzdb_list` is a list of `tzdb` whose head is `front()`; `erase_after` is
total and preserves the front. The local database is supplied by an
initialization oracle and the remote database by `remote_version` /
`reload_tzdb` parameters, exactly as the draft leaves them to the
implementation.
-/

namespace CppStd.Time.Part05

namespace TimeZone

/-! ## [time.zone.timezone] Member functions of `time_zone` -/

/-- [time.zone.members]/2 `get_info(st)`: the segment containing `st`. -/
def getInfo (tz : TimeZone) (st : Int) : Option SysInfo :=
  findSysInfo tz.segments st

/-- [time.zone.members]/2: `get_info(st)` returns `i` with `st ∈ [i.begin,
i.end)` when the zone is well-formed and `st` is not before its first
transition. -/
theorem getInfo_spec (tz : TimeZone) (h : WellFormed tz) (st : Int)
    (hst : ((tz.segments.head?).map (·.begin)).getD st ≤ st) :
    ∃ i, tz.getInfo st = some i ∧ i ∈ tz.segments ∧ i.begin ≤ st ∧
      (st < i.«end» ∨ Tiles.IsLast tz.segments i) := by
  obtain ⟨b, ht⟩ := h.tiles
  refine findSysInfo_exists ht h.nonempty ?_
  by_cases hb : ((tz.segments.head?).map (·.begin)) = none
  · have hnil : tz.segments = [] := by
      match hz : tz.segments with
      | [] => rfl
      | k :: l =>
          rw [hz, List.head?_cons, Option.map_some] at hb
          exact absurd hb (by simp)
    have hne := h.nonempty
    rw [hnil] at hne
    exact absurd rfl hne
  · match hb' : tz.segments.head? with
    | none => rw [hb'] at hb; simp at hb
    | some k =>
        obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hb'
        have ht' : Tiles (k :: l) b := hl ▸ ht
        have hbd : ((tz.segments.head?).map (·.begin) |>.getD st) = b := by
          rw [hb', Option.map_some, Option.getD_some, Tiles.head_begin ht']
        rw [hbd] at hst
        exact hst

/-- [time.zone.members]/4 `to_sys(tp)`: throws `ambiguous_local_time` or
`nonexistent_local_time`. -/
def toSys (tz : TimeZone) (tp : Int) : Except ZoneError Int :=
  match toSysRaw tz.segments tp with
  | .ok st => .ok st
  | .error li =>
      if li.result = LocalResult.ambiguous.toInt then .error (ZoneError.ambiguous tp li)
      else .error (ZoneError.nonexistent tp li)

/-- [time.zone.members]/5 `to_sys(tp, z)`. -/
def toSysChoose (tz : TimeZone) (tp : Int) (c : Choose) : Int :=
  toSysChooseRaw tz.segments tp c

/-- [time.zone.members]/6 `to_local(st)`. -/
def toLocal (tz : TimeZone) (st : Int) : Int := toLocalRaw tz.segments st

/-- [time.zone.nonmembers]/1 `operator==`: `x.name() == y.name()`. -/
def eqv (x y : TimeZone) : Bool := x.name == y.name

/-- [time.zone.nonmembers]/2 `operator<=>`: the lexicographic order of the
names (`string_view` comparison). -/
def cmp (x y : TimeZone) : Ordering :=
  if x.name = y.name then .eq else if x.name < y.name then .lt else .gt

theorem eqv_iff (x y : TimeZone) : x.eqv y = true ↔ x.name = y.name := by
  simp [eqv, beq_iff_eq]

theorem cmp_eq_iff (x y : TimeZone) : x.cmp y = .eq ↔ x.name = y.name := by
  by_cases h : x.name = y.name
  · simp [cmp, h]
  · rw [cmp]
    simp only [h, ite_false]
    by_cases hlt : x.name < y.name
    · simp [hlt]
    · simp only [hlt, ite_false]
      exact ⟨fun he => Ordering.noConfusion he, fun he => False.elim he⟩

theorem cmp_eq_of_eq (x y : TimeZone) (h : x.name = y.name) : x.cmp y = .eq := (cmp_eq_iff x y).mpr h

/-- `to_sys(tp)` returns `tp - offset` when the conversion is unique
([time.zone.members]/4). -/
theorem toSys_unique {tz : TimeZone} {tp : Int} {i : SysInfo}
    (hc : localCandidates tz.segments tp = [i]) : tz.toSys tp = Except.ok ((tp - i.offset : Int)) := by
  rw [toSys, toSysRaw_unique hc]

/-- `to_sys(tp)` throws `ambiguous_local_time` when the local time exists
twice ([time.zone.members]/4). -/
theorem toSys_ambiguous {tz : TimeZone} {tp : Int} {i j : SysInfo}
    (hc : localCandidates tz.segments tp = [i, j]) :
    tz.toSys tp = Except.error (ZoneError.ambiguous tp (LocalInfo.ofAmbiguous i j)) := by
  rw [toSys, toSysRaw_ambiguous hc]
  simp [LocalInfo.ofAmbiguous, LocalResult.toInt, LocalInfo.ambiguousValue]

/-- `to_sys(tp)` throws `nonexistent_local_time` when the local time is in a
gap ([time.zone.members]/4). -/
theorem toSys_nonexistent {tz : TimeZone} {tp : Int} {k : Nat} {a b : SysInfo}
    (hc : localCandidates tz.segments tp = []) (hk : gapIndex tz.segments tp = some k)
    (ha : nth tz.segments k = some a) (hb : nth tz.segments (k + 1) = some b) :
    tz.toSys tp = Except.error (ZoneError.nonexistent tp (LocalInfo.ofNonexistent a b)) := by
  rw [toSys, toSysRaw_nonexistent hc hk ha hb]
  simp [LocalInfo.ofNonexistent, LocalResult.toInt, LocalInfo.nonexistentValue]

/-- The conversions of a well-formed zone ([time.zone.members]/4, /5, /6 and /7). -/
theorem toSys_spec (tz : TimeZone) (h : WellFormed tz) (tp : Int) :
    (∃ i : SysInfo, tz.toSys tp = Except.ok (tp - i.offset)) ∨
    (∃ li : LocalInfo, tz.toSys tp = Except.error (ZoneError.ambiguous tp li)) ∨
    (∃ li : LocalInfo, tz.toSys tp = Except.error (ZoneError.nonexistent tp li)) := by
  obtain ⟨r, -⟩ := localInfo_spec tz h tp
  rcases r with ⟨i, hc, -, -, -, -⟩ | ⟨i, j, hc, -, -, -, -, -, -⟩ | ⟨hc, k, i, j, hk, hi, hj, -, -, -, -⟩
  · exact Or.inl ⟨i, toSys_unique hc⟩
  · exact Or.inr (Or.inl ⟨_, toSys_ambiguous hc⟩)
  · exact Or.inr (Or.inr ⟨_, toSys_nonexistent hc hk hi hj⟩)

/-- Round trips of a well-formed zone: `to_local(to_sys(tp, z)) == tp`
([time.zone.members]/6, /7 and /5). -/
theorem toLocal_toSysChoose (tz : TimeZone) (h : WellFormed tz) (tp : Int) (c : Choose)
    (hc : (localCandidates tz.segments tp).length = 1) : tz.toLocal (tz.toSysChoose tp c) = tp := by
  obtain ⟨b, ht⟩ := h.tiles
  match hc' : localCandidates tz.segments tp, hc with
  | [i], _ => exact toLocal_from_sys_unique ht (c := c) hc'
  | [], hlen => exact absurd hlen (by simp)
  | i :: j :: l, hlen =>
      have h2 : (localCandidates tz.segments tp).length ≤ 2 := h.atMostTwo tp
      rw [hc'] at h2
      simp only [List.length_cons] at h2 hlen
      omega

theorem toLocal_toSysChoose_ambiguous (tz : TimeZone) (h : WellFormed tz) (tp : Int) (c : Choose)
    {i j : SysInfo} (hc : localCandidates tz.segments tp = [i, j]) :
    tz.toLocal (tz.toSysChoose tp c) = tp := by
  obtain ⟨b, ht⟩ := h.tiles
  exact toLocal_from_sys_ambiguous ht hc c

/-- In the other direction, `to_sys(to_local(st), z) == st` when the local
time of `st` is unique. -/
theorem toSysChoose_toLocal (tz : TimeZone) (h : WellFormed tz) (st : Int) {i : SysInfo}
    (hi : tz.getInfo st = some i) (hu : localCandidates tz.segments (tz.toLocal st) = [i]) (c : Choose) :
    tz.toSysChoose (tz.toLocal st) c = st := by
  obtain ⟨b, ht⟩ := h.tiles
  exact toSys_from_toLocal_unique st hi hu c

/-- The local time of a `sys_time` is never nonexistent ([time.zone.members]/7
with /3). -/
theorem toLocal_not_nonexistent (tz : TimeZone) (h : WellFormed tz) (st : Int) {i : SysInfo}
    (hi : tz.getInfo st = some i) : localCandidates tz.segments (tz.toLocal st) ≠ [] := by
  obtain ⟨b, ht⟩ := h.tiles
  exact localInfo_of_toLocal_not_nonexistent ⟨_, ht⟩ st hi

end TimeZone

/-! ## [time.zone.db.tzdb] Class `tzdb` -/

/-- `time_zone_link` ([time.zone.link.overview]): an alternative name for a
`time_zone`. -/
structure TimeZoneLink where
  /-- `name()`: the alternative name. -/
  name : String
  /-- `target()`: the name of the target `time_zone`. -/
  target : String
  deriving Repr, DecidableEq, Inhabited

/-- `leap_second` ([time.zone.leap.overview]). -/
structure LeapSecond where
  /-- `date()`: when the leap second was inserted. -/
  date : Int
  /-- `value()`: `+1s` or `-1s`. -/
  value : Int
  deriving Repr, DecidableEq, Inhabited

/-- `tzdb` ([time.zone.db.tzdb]). -/
structure Tzdb where
  /-- `version`. -/
  version : String
  /-- `zones`, sorted for fast lookup ([time.zone.db.tzdb]/1). -/
  zones : List TimeZone
  /-- `links`. -/
  links : List TimeZoneLink
  /-- `leap_seconds`. -/
  leapSeconds : List LeapSecond
  deriving Repr, DecidableEq, Inhabited

/-- A filter whose head is `none` is empty. -/
theorem filter_eq_nil_of_head?_none {α : Type} {p : α → Bool} {l : List α}
    (h : (l.filter p).head? = none) : l.filter p = [] := by
  match h' : l.filter p with
  | [] => rfl
  | a :: _ => rw [h', List.head?_cons] at h; simp at h

namespace Tzdb

/-- [time.zone.db.tzdb]/2 `locate_zone(tz_name)`: the zone with that name, or
the target of the first link with that name; `none` is the `runtime_error`
case. -/
def locateZone (db : Tzdb) (tzName : String) : Option TimeZone :=
  ((db.zones.filter (fun tz => tz.name == tzName)).head?).orElse (fun _ =>
    ((db.links.filter (fun l => l.name == tzName)).head?).bind (fun l =>
      (db.zones.filter (fun tz => tz.name == l.target)).head?))

/-- [time.zone.db.tzdb]/3 `current_zone()`: the computer's local time zone,
an implementation-supplied zone. -/
def currentZone (_db : Tzdb) (host : Option TimeZone) : Option TimeZone := host

/-- A located zone is a zone of the database with the requested name, or the
target of a link with the requested name ([time.zone.db.tzdb]/2). -/
theorem locateZone_spec (db : Tzdb) (tzName : String) {tz : TimeZone}
    (h : db.locateZone tzName = some tz) :
    tz ∈ db.zones ∧ (tz.name == tzName ∨
      ∃ l, l ∈ db.links ∧ l.name == tzName ∧ l.target == tz.name) := by
  by_cases hz : (db.zones.filter (fun t => t.name == tzName)).head? = none
  · rw [locateZone, hz, Option.orElse_none] at h
    match h' : db.links.filter (fun x => x.name == tzName) with
    | [] => rw [h', List.head?_nil, Option.bind_none] at h; simp at h
    | l :: _ =>
        rw [h', List.head?_cons, Option.bind_some] at h
        have hm : l ∈ db.links.filter (fun x => x.name == tzName) := by
          rw [h']; exact List.mem_cons_self
        have hzmem : tz ∈ db.zones.filter (fun t => t.name == l.target) := List.mem_of_head? h
        exact ⟨(List.mem_filter.mp hzmem).1, Or.inr ⟨l, (List.mem_filter.mp hm).1,
          (List.mem_filter.mp hm).2, beq_iff_eq.mpr (beq_iff_eq.mp (List.mem_filter.mp hzmem).2).symm⟩⟩
  · match h' : db.zones.filter (fun t => t.name == tzName) with
    | [] => rw [h', List.head?_nil] at hz; exact absurd hz (by simp)
    | a :: _ =>
        rw [locateZone, h', List.head?_cons, Option.orElse_some] at h
        have hm : a ∈ db.zones.filter (fun t => t.name == tzName) := by
          rw [h']; exact List.mem_cons_self
        have hta : tz = a := (Option.some.inj h).symm
        subst hta
        exact ⟨(List.mem_filter.mp hm).1, Or.inl (List.mem_filter.mp hm).2⟩

/-- Locating the name of a zone of the database succeeds with a zone of that
name ([time.zone.db.tzdb]/2, first bullet). -/
theorem locateZone_of_mem (db : Tzdb) (tz : TimeZone) (h : tz ∈ db.zones)
    (hn : (tz.name == tzName) = true) :
    ∃ tz', db.locateZone tzName = some tz' ∧ tz' ∈ db.zones ∧ (tz'.name == tzName) = true := by
  have hf : tz ∈ db.zones.filter (fun t => t.name == tzName) := List.mem_filter.mpr ⟨h, hn⟩
  match hz : db.zones.filter (fun t => t.name == tzName) with
  | tz' :: _ =>
      have hm : tz' ∈ db.zones.filter (fun t => t.name == tzName) := by
        rw [hz]; exact List.mem_cons_self
      exact ⟨tz', by simp only [locateZone, hz, List.head?_cons, Option.orElse_some], (List.mem_filter.mp hm).1,
        (List.mem_filter.mp hm).2⟩
  | [] => rw [hz] at hf; simp at hf

/-- Every zone of the database is found by its own name. -/
theorem locateZone_self (db : Tzdb) (tz : TimeZone) (h : tz ∈ db.zones) :
    ∃ tz', db.locateZone tz.name = some tz' ∧ tz' ∈ db.zones ∧ (tz'.name == tz.name) = true :=
  locateZone_of_mem db tz h (beq_self_eq_true _)

/-- Locating the name of a link whose name is not a zone name succeeds with
the first zone whose name is the link's target ([time.zone.db.tzdb]/2,
second bullet). -/
theorem locateZone_of_link (db : Tzdb) (l : TimeZoneLink) (_hl : l ∈ db.links)
    (hfirst : (db.links.filter (fun x => x.name == tzName)).head? = some l)
    (ht : ∃ tz, tz ∈ db.zones ∧ (tz.name == l.target) = true) :
    (∃ tz', db.locateZone tzName = some tz' ∧ tz' ∈ db.zones ∧ (tz'.name == tzName) = true) ∨
    (∃ tz', db.locateZone tzName = some tz' ∧ tz' ∈ db.zones ∧ (tz'.name == l.target) = true) := by
  by_cases hz : (db.zones.filter (fun t => t.name == tzName)).head? = none
  · right
    obtain ⟨tz, htz, htn⟩ := ht
    have ht' : tz ∈ db.zones.filter (fun t => t.name == l.target) := List.mem_filter.mpr ⟨htz, htn⟩
    rw [locateZone, hz, Option.orElse_none, hfirst, Option.bind_some]
    match hz' : db.zones.filter (fun t => t.name == l.target) with
    | [] => rw [hz'] at ht'; simp at ht'
    | a :: _ =>
        have hm : a ∈ db.zones.filter (fun t => t.name == l.target) := by
          rw [hz']; exact List.mem_cons_self
        exact ⟨a, by rw [hz', List.head?_cons], (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩
  · left
    match h' : db.zones.filter (fun t => t.name == tzName) with
    | a :: _ =>
        have hm : a ∈ db.zones.filter (fun t => t.name == tzName) := by
          rw [h']; exact List.mem_cons_self
        exact ⟨a, by
          simp only [locateZone, h', List.head?_cons, Option.orElse_some], (List.mem_filter.mp hm).1,
          (List.mem_filter.mp hm).2⟩
    | [] => rw [h', List.head?_nil] at hz; exact absurd hz (by simp)

end Tzdb

/-! ## [time.zone.db.list] Class `tzdb_list` -/

/-- `tzdb_list` is a list of `tzdb`; `front()` is the head. -/
abbrev TzdbList := List Tzdb

/-- [time.zone.db.list]/2: `front()`; the list of a running program is never
empty (it is created with one element by `get_tzdb_list`). -/
def TzdbList.front (l : TzdbList) : Option Tzdb := l.head?

/-- [time.zone.db.list]/2 `erase_after(p)`: erases the element after index
`p`; `none` when there is no such element (the precondition "the iterator
following `p` is dereferenceable" is violated). The front is never erased. -/
def TzdbList.eraseAfter (l : TzdbList) (p : Nat) : Option (TzdbList × Nat) :=
  if _h : p + 1 < l.length then
    some (l.eraseIdx (p + 1), p + 1)
  else none

theorem eraseAfter_front (l : TzdbList) (p : Nat) {l' n} (h : l.eraseAfter p = some (l', n)) :
    l'.front = l.front := by
  simp only [TzdbList.eraseAfter] at h
  split at h
  · next hlt =>
    obtain ⟨rfl, -⟩ := Option.some.inj h
    simp only [TzdbList.front]
    match l with
    | [] => simp at hlt
    | a :: l => rw [List.eraseIdx_cons_succ]; rfl
  · exact absurd h (by simp)

theorem eraseAfter_length (l : TzdbList) (p : Nat) {l' n} (h : l.eraseAfter p = some (l', n)) :
    l'.length + 1 = l.length := by
  simp only [TzdbList.eraseAfter] at h
  split at h
  · next hlt =>
    obtain ⟨rfl, -⟩ := Option.some.inj h
    rw [List.length_eraseIdx_of_lt hlt]
    omega
  · exact absurd h (by simp)

/-- [time.zone.db.list]/2 `begin()` / `end()`: indices. -/
def TzdbList.beginIdx : Nat := 0
def TzdbList.endIdx (l : TzdbList) : Nat := l.length

/-! ## [time.zone.db.access] Time zone database access -/

/-- The database initialization oracle: the `tzdb` the implementation
supplies on first access. -/
structure TzdbInit where
  /-- The initial database. -/
  initial : Tzdb
  /-- The computer's local time zone, as known to the implementation. -/
  hostZone : Option TimeZone
  deriving Repr

/-- [time.zone.db.access]/1 `get_tzdb_list()`: the first access initializes
the database to a list holding a single `tzdb`. -/
def getTzdbList (init : TzdbInit) (current : Option TzdbList) : TzdbList :=
  current.getD [init.initial]

theorem getTzdbList_first (init : TzdbInit) :
    getTzdbList init none = [init.initial] ∧ (getTzdbList init none).length = 1 := by
  simp [getTzdbList]

theorem getTzdbList_later (init : TzdbInit) (l : TzdbList) : getTzdbList init (some l) = l := by
  simp [getTzdbList]

/-- [time.zone.db.access]/2 `get_tzdb()` = `get_tzdb_list().front()`. -/
def getTzdb (init : TzdbInit) (current : Option TzdbList) : Option Tzdb :=
  (getTzdbList init current).front

/-- [time.zone.db.access]/3 `locate_zone(tz_name)` =
`get_tzdb().locate_zone(tz_name)`. -/
def locateZone' (init : TzdbInit) (current : Option TzdbList) (tzName : String) : Option TimeZone :=
  (getTzdb init current).bind (fun db => db.locateZone tzName)

/-- [time.zone.db.access]/4 `current_zone()` = `get_tzdb().current_zone()`. -/
def currentZone' (init : TzdbInit) (current : Option TzdbList) : Option TimeZone :=
  (getTzdb init current).bind (fun db => db.currentZone init.hostZone)

theorem getTzdb_first (init : TzdbInit) : getTzdb init none = some init.initial := by
  simp [getTzdb, getTzdbList, TzdbList.front]

theorem locateZone'_first (init : TzdbInit) (tzName : String) :
    locateZone' init none tzName = init.initial.locateZone tzName := by
  simp [locateZone', getTzdb_first]

theorem currentZone'_first (init : TzdbInit) :
    currentZone' init none = init.initial.currentZone init.hostZone := by
  simp [currentZone', getTzdb_first]

theorem locateZone'_of_mem (init : TzdbInit) (current : Option TzdbList) (tz : TimeZone)
    (h : tz ∈ ((getTzdb init current).map (fun db => db.zones)).getD []) :
    ∃ tz', locateZone' init current tz.name = some tz' := by
  match hdb : getTzdb init current with
  | none => rw [hdb] at h; simp at h
  | some db =>
      rw [hdb, Option.map_some, Option.getD_some] at h
      obtain ⟨tz', hz, hmem, -⟩ := Tzdb.locateZone_of_mem db tz h (beq_self_eq_true _)
      refine ⟨tz', ?_⟩
      simp only [locateZone', hdb, Option.bind_some]
      exact hz

/-! ## [time.zone.db.remote] Remote time zone database support -/

/-- [time.zone.db.remote]/2: the remote database as supplied by the
implementation (`remote_version()` is `remote.tzdb.version`). -/
structure Remote where
  /-- The remote database. -/
  tzdb : Tzdb
  deriving Repr

/-- [time.zone.db.remote]/1: `reload_tzdb()` pushes the remote database to the
front of the list unless its version equals the local (front) version. -/
def reloadTzdb (l : TzdbList) (remote : Remote) : TzdbList :=
  match l.front with
  | some db => if db.version == remote.tzdb.version then l else remote.tzdb :: l
  | none => [remote.tzdb]

theorem reloadTzdb_same (l : TzdbList) (remote : Remote) (db : Tzdb) (h : l.front = some db)
    (hv : (db.version == remote.tzdb.version) = true) : reloadTzdb l remote = l := by
  simp [reloadTzdb, h, hv]

theorem reloadTzdb_new (l : TzdbList) (remote : Remote) (db : Tzdb) (h : l.front = some db)
    (hv : ¬ (db.version == remote.tzdb.version) = true) : reloadTzdb l remote = remote.tzdb :: l := by
  simp only [reloadTzdb, h]
  rw [ite_eq_right (fun hc => hv hc)]

/-- [time.zone.db.remote]/2: `reload_tzdb()` returns `get_tzdb_list().front()`,
which is the remote database after a reload with a new version. -/
theorem reloadTzdb_front_new (l : TzdbList) (remote : Remote) (db : Tzdb) (h : l.front = some db)
    (hv : ¬ (db.version == remote.tzdb.version) = true) :
    (reloadTzdb l remote).front = some remote.tzdb := by
  rw [reloadTzdb_new l remote db h hv]
  rfl

/-- [time.zone.db.remote]/2: no pointers, references or iterators are
invalidated: the old database is a suffix of the new list. -/
theorem reloadTzdb_suffix (l : TzdbList) (remote : Remote) :
    ∃ k, (reloadTzdb l remote).drop k = l := by
  simp only [reloadTzdb]
  split
  · split
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · next hnone =>
      match l with
      | [] => exact ⟨1, rfl⟩
      | a :: t => simp [TzdbList.front] at hnone

end CppStd.Time.Part05
