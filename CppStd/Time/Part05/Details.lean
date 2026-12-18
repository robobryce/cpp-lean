import CppStd.Time.Part05.ZonedTime

/-!
# Remaining paragraphs of [time.zone.db], [time.zone.info.sys],
[time.zone.zonedtime], [time.zone.leap.nonmembers] and [time.format]
-/

namespace CppStd.Time.Part05

/-! ### [time.zone.db.tzdb]/4: when `locate_zone` throws -/

namespace Tzdb

/-- `locate_zone(tz_name)` throws (`none`) exactly when no zone has that
name and the first link with that name, if any, has no target zone
([time.zone.db.tzdb]/2 and /4). -/
theorem locateZone_eq_none_iff (db : Tzdb) (tzName : String) :
    db.locateZone tzName = none ↔
      ((db.zones.filter (fun t => t.name == tzName)).head? = none ∧
        ∀ l, (db.links.filter (fun x => x.name == tzName)).head? = some l →
          (db.zones.filter (fun t => t.name == l.target)).head? = none) := by
  simp only [locateZone]
  by_cases hz : (db.zones.filter (fun t => t.name == tzName)).head? = none
  · rw [hz, Option.orElse_none]
    match hl : (db.links.filter (fun x => x.name == tzName)).head? with
    | none => simp [hl]
    | some l =>
        rw [hl, Option.bind_some]
        simp only [Option.some.injEq]
        exact ⟨fun h => ⟨trivial, fun l' hl' => by subst hl'; exact h⟩,
          fun ⟨_, h2⟩ => h2 l rfl⟩
  · match h' : (db.zones.filter (fun t => t.name == tzName)).head? with
    | none => exact absurd h' hz
    | some a => rw [h', Option.orElse_some]; simp

/-- If no zone and no link carries the name, `locate_zone` throws. -/
theorem locateZone_eq_none_of_forall (db : Tzdb) (tzName : String)
    (hz : ∀ tz ∈ db.zones, (tz.name == tzName) = false) (hl : ∀ l ∈ db.links, (l.name == tzName) = false) :
    db.locateZone tzName = none := by
  have hz' : (db.zones.filter (fun t => t.name == tzName)).head? = none := by
    rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
    exact fun a ha => by simpa using hz a ha
  have hl' : (db.links.filter (fun x => x.name == tzName)).head? = none := by
    rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
    exact fun a ha => by simpa using hl a ha
  rw [locateZone_eq_none_iff]
  exact ⟨hz', fun l h => absurd h (by rw [hl']; simp)⟩

/-- Conversely, when `locate_zone` throws, no zone of the database has that
name ([time.zone.db.tzdb]/4: a non-exceptional return is a valid zone). -/
theorem zones_name_ne_of_locateZone_eq_none (db : Tzdb) (tzName : String)
    (h : db.locateZone tzName = none) : ∀ tz ∈ db.zones, (tz.name == tzName) = false := by
  intro tz ht
  cases hb : tz.name == tzName with
  | false => rfl
  | true =>
      obtain ⟨tz', hz, -, -⟩ := locateZone_of_mem db tz ht hb
      rw [hz] at h; simp at h

end Tzdb

/-! ### [time.zone.db.list] `tzdb_list`: the remaining member paragraphs -/

/-- [time.zone.db.list]/1: the `tzdb_list` is a singleton; every access
goes through `get_tzdb_list()`, so the list is never empty. -/
theorem getTzdbList_nonempty (init : TzdbInit) (current : Option TzdbList)
    (hc : ∀ l, current = some l → l ≠ []) : 0 < (getTzdbList init current).length := by
  simp only [getTzdbList]
  match current with
  | none => simp
  | some l =>
      cases l with
      | nil => exact absurd rfl (hc [] rfl)
      | cons a t => simp

/-- [time.zone.db.list]/1: the unique `tzdb_list` is the one returned by
`get_tzdb_list()`; `get_tzdb()`, `locate_zone()` and `current_zone()` only
use its `front()`. -/
theorem getTzdbList_singleton (init : TzdbInit) (current : Option TzdbList) :
    getTzdb init current = (getTzdbList init current).front := rfl

/-- [time.zone.db.list]/2: `tzdb_list::const_iterator` is a constant forward
iterator with value type `tzdb`; here an index into the list. -/
abbrev TzdbList.Iterator := Nat

/-- The value `*it` of an iterator. -/
def TzdbList.deref (l : TzdbList) (it : Iterator) : Option Tzdb := l[it]?

/-- `++it`: the iterator referring to the next element, or `end()`. -/
def TzdbList.next (l : TzdbList) (it : Iterator) : Iterator :=
  if it + 1 < l.length then it + 1 else l.length

theorem TzdbList.next_le_end (l : TzdbList) (it : Iterator) : l.next it ≤ TzdbList.endIdx l := by
  simp only [next, TzdbList.endIdx]
  split
  · next hlt => exact Nat.le_of_lt hlt
  · exact Nat.le_refl _

theorem TzdbList.deref_next (l : TzdbList) (it : Iterator) (h : it + 1 < l.length) :
    l.deref (l.next it) = l.deref (it + 1) := by
  simp only [next, deref]
  split
  · next h' => rfl
  · next h' => exact (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.not_lt.mp h') h)).elim

/-- [time.zone.db.list]/2, /4 and /5: `begin()` / `cbegin()`: the first element. -/
def TzdbList.cbegin : Iterator := TzdbList.beginIdx

theorem TzdbList.cbegin_eq : TzdbList.cbegin = TzdbList.beginIdx := rfl

/-- [time.zone.db.list]/2, /6 and /7: `end()` / `cend()`: one past the last element. -/
def TzdbList.cend (l : TzdbList) : Iterator := TzdbList.endIdx l

theorem TzdbList.cend_eq (l : TzdbList) : TzdbList.cend l = TzdbList.endIdx l := rfl

theorem TzdbList.deref_begin (l : TzdbList) (h : l ≠ []) : l.deref TzdbList.beginIdx = l.front := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem TzdbList.deref_end (l : TzdbList) : l.deref (TzdbList.endIdx l) = none := by
  simp [deref, TzdbList.endIdx]

/-- [time.zone.db.list]/3 `front()`: `reload_tzdb()` pushes a new `tzdb` on the
front, and `erase_after` keeps the front. -/
theorem TzdbList.front_eraseAfter (l : TzdbList) (p : Iterator) {l' n} (h : l.eraseAfter p = some (l', n)) :
    l'.front = l.front := eraseAfter_front l p h

theorem TzdbList.front_reload (l : TzdbList) (remote : Remote) (db : Tzdb) (h : l.front = some db)
    (hv : ¬ (db.version == remote.tzdb.version) = true) :
    (reloadTzdb l remote).front = some remote.tzdb := reloadTzdb_front_new l remote db h hv

/-- Erasing index `i` keeps every element before it. -/
theorem eraseIdx_getElem?_lt : ∀ {α : Type} (l : List α) (i k : Nat), k < i → (l.eraseIdx i)[k]? = l[k]?
  | _, [], i, k, _ => by simp
  | _, a :: t, 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | _, a :: t, i + 1, 0, _ => rfl
  | _, a :: t, i + 1, k + 1, hk => by
      rw [List.eraseIdx_cons_succ]
      simp only [List.getElem?_cons_succ]
      exact eraseIdx_getElem?_lt t i k (Nat.lt_of_succ_lt_succ hk)

/-- Erasing index `i` shifts every later element down by one. -/
theorem eraseIdx_getElem?_ge : ∀ {α : Type} (l : List α) (i k : Nat), i ≤ k → (l.eraseIdx i)[k]? = l[k + 1]?
  | _, [], i, k, _ => by simp
  | _, a :: t, 0, k, _ => rfl
  | _, a :: t, i + 1, k + 1, hk => by
      rw [List.eraseIdx_cons_succ]
      simp only [List.getElem?_cons_succ]
      exact eraseIdx_getElem?_ge t i k (Nat.le_of_succ_le_succ hk)

/-- [time.zone.db.list]/3 `erase_after(p)`: no pointers, references or
iterators are invalidated except those referring to the erased `tzdb`: the
elements up to `p` stay in place. -/
theorem TzdbList.eraseAfter_before (l : TzdbList) (p : Iterator) {l' n} (h : l.eraseAfter p = some (l', n))
    (k : Nat) (hk : k ≤ p) : l'[k]? = l[k]? := by
  simp only [TzdbList.eraseAfter] at h
  split at h
  · next hlt =>
    obtain ⟨rfl, -⟩ := Option.some.inj h
    exact eraseIdx_getElem?_lt l (p + 1) k (Nat.lt_succ_of_le hk)
  · exact absurd h (by simp)

/-- [time.zone.db.list]/3 `erase_after(p)`: the elements after the erased one
shift down by one. -/
theorem TzdbList.eraseAfter_after (l : TzdbList) (p : Iterator) {l' n} (h : l.eraseAfter p = some (l', n))
    (k : Nat) (hk : p + 1 ≤ k) : l'[k]? = l[k + 1]? := by
  simp only [TzdbList.eraseAfter] at h
  split at h
  · next hlt =>
    obtain ⟨rfl, -⟩ := Option.some.inj h
    exact eraseIdx_getElem?_ge l (p + 1) k hk
  · exact absurd h (by simp)

/-- [time.zone.db.list]/3 `erase_after(p)`: it is not possible to erase the
`tzdb` referred to by `begin()`; the returned iterator points to the
element following the erased one, or to `end()`; nothing is thrown. -/
theorem TzdbList.eraseAfter_returns (l : TzdbList) (p : Iterator) {l' n} (h : l.eraseAfter p = some (l', n)) :
    n = p + 1 ∧ n ≤ TzdbList.endIdx l' ∧ l'.front = l.front := by
  simp only [TzdbList.eraseAfter] at h
  split at h
  · next hlt =>
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    refine ⟨rfl, ?_, ?_⟩
    · rw [TzdbList.endIdx, List.length_eraseIdx_of_lt hlt]; omega
    · simp only [TzdbList.front]
      match l with
      | [] => simp at hlt
      | a :: t => rw [List.eraseIdx_cons_succ]; rfl
  · exact absurd h (by simp)

/-- [time.zone.db.list]/3: `erase_after` is total: it throws nothing. -/
theorem TzdbList.eraseAfter_total (l : TzdbList) (p : Iterator) :
    (∃ l' n, l.eraseAfter p = some (l', n)) ∨ l.eraseAfter p = none := by
  simp only [TzdbList.eraseAfter]
  split <;> simp

/-! ### [time.zone.db.access] and [time.zone.db.remote]: remaining paragraphs -/

/-- [time.zone.db.access]/1: repeated access is idempotent, so the call is
safe from multiple threads (each observes the same list). -/
theorem getTzdbList_idem (init : TzdbInit) (current : Option TzdbList) :
    getTzdbList init (some (getTzdbList init current)) = getTzdbList init current := by
  simp [getTzdbList]

/-- [time.zone.db.access]/1: the returned list holds at least one `tzdb`
(the `runtime_error` case cannot occur with a valid initialization). -/
theorem getTzdbList_front (init : TzdbInit) (current : Option TzdbList)
    (hc : ∀ l, current = some l → l ≠ []) : ∃ db, (getTzdbList init current).front = some db := by
  have h := getTzdbList_nonempty init current hc
  match l : getTzdbList init current with
  | [] => rw [l] at h; simp at h
  | a :: t => exact ⟨a, rfl⟩

/-- [time.zone.db.access]/2: `get_tzdb()` is `get_tzdb_list().front()` and
never fails. -/
theorem getTzdb_some (init : TzdbInit) (current : Option TzdbList)
    (hc : ∀ l, current = some l → l ≠ []) : ∃ db, getTzdb init current = some db :=
  getTzdbList_front init current hc

/-- [time.zone.db.access]/3: `locate_zone(tz_name)` is
`get_tzdb().locate_zone(tz_name)`; the database is initialized on first use. -/
theorem locateZone'_eq (init : TzdbInit) (current : Option TzdbList) (tzName : String) :
    locateZone' init current tzName = (getTzdb init current).bind (fun db => db.locateZone tzName) := rfl

/-- [time.zone.db.access]/4: `current_zone()` is
`get_tzdb().current_zone()`; the database is initialized on first use. -/
theorem currentZone'_eq (init : TzdbInit) (current : Option TzdbList) :
    currentZone' init current = (getTzdb init current).bind (fun db => db.currentZone init.hostZone) := rfl

/-- [time.zone.db.remote]/2: `remote_version()` is the version of the remote
database supplied by the implementation. -/
def Remote.remoteVersion (remote : Remote) : String := remote.tzdb.version

/-- No list equals its own extension at the front. -/
theorem cons_ne_self (x : Tzdb) : ∀ l : List Tzdb, x :: l ≠ l
  | [] => by simp
  | a :: t => by
      intro h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      exact cons_ne_self x t (h1 ▸ h2)

/-- [time.zone.db.remote]/3: `reload_tzdb()` has no effect exactly when the
local and remote versions are equal; otherwise the remote database is pushed
to the front. -/
theorem reloadTzdb_iff (l : TzdbList) (remote : Remote) (db : Tzdb) (h : l.front = some db) :
    reloadTzdb l remote = l ↔ db.version = remote.remoteVersion := by
  constructor
  · intro he
    by_cases hv : (db.version == remote.tzdb.version) = true
    · exact beq_iff_eq.mp hv
    · rw [reloadTzdb_new l remote db h hv] at he
      exact absurd (cons_ne_self _ l he) (by simp)
  · intro hv
    exact reloadTzdb_same l remote db h (beq_iff_eq.mpr hv)

/-- [time.zone.db.remote]/4: `remote_version()` compared with
`get_tzdb().version` discovers whether the local and remote databases are
equivalent. -/
theorem reloadTzdb_no_effect_iff_version (init : TzdbInit) (current : Option TzdbList) (remote : Remote)
    (db : Tzdb) (h : (getTzdbList init current).front = some db) :
    reloadTzdb (getTzdbList init current) remote = getTzdbList init current ↔
      db.version = remote.remoteVersion :=
  reloadTzdb_iff _ remote db h


namespace CppStd.Time.Part05

/-! ### [time.zone.info.sys] and [time.zone.info.local]: remaining paragraphs -/

theorem nth_mem : ∀ (l : List SysInfo) (k : Nat) {i : SysInfo}, nth l k = some i → i ∈ l
  | [], k, i, h => by cases k <;> simp [nth] at h
  | a :: t, 0, i, h => by rw [nth] at h; rw [Option.some.inj h]; exact List.mem_cons_self
  | a :: t, k + 1, i, h => by
      rw [nth] at h
      exact List.mem_cons_of_mem _ (nth_mem t k h)

/-- [time.zone.info.sys]/1: a `sys_info` is obtained from a `time_zone` and a
`sys_time` (`get_info`), from a `time_zone` and a `local_time` (the `first`
/ `second` of `local_info`), or from a `zoned_time` (`get_info`). -/
theorem localInfo_members (tz : TimeZone) (h : tz.WellFormed) (tp : Int) :
    (localInfo tz.segments tp).first ∈ tz.segments ∧
    ((localInfo tz.segments tp).result = LocalResult.unique.toInt →
      (localInfo tz.segments tp).second = SysInfo.zero) ∧
    ((localInfo tz.segments tp).result ≠ LocalResult.unique.toInt →
      (localInfo tz.segments tp).second ∈ tz.segments) := by
  obtain ⟨r, -⟩ := TimeZone.localInfo_spec tz h tp
  rcases r with ⟨i, hc, hl, himem, -, -⟩ | ⟨i, j, hc, hl, himem, hjmem, -, -, -⟩ | ⟨hc, k, i, j, hk, ha, hb, hl, -, -, -⟩
  · rw [hl]; exact ⟨himem, fun _ => rfl, fun he => absurd he (by simp [LocalInfo.ofUnique, LocalInfo.uniqueValue_eq])⟩
  · rw [hl]; exact ⟨himem, fun he => absurd he (by simp [LocalInfo.ofAmbiguous, LocalInfo.ambiguousValue_eq, LocalResult.toInt]), fun _ => hjmem⟩
  · rw [hl]; exact ⟨nth_mem _ k ha, fun he => absurd he (by simp [LocalInfo.ofNonexistent, LocalInfo.nonexistentValue_eq, LocalResult.toInt]),
      fun _ => nth_mem _ (k + 1) hb⟩

/-- [time.zone.info.sys]/3: `begin` and `end` delimit the validity of `offset`
and `abbrev`, so the transitions of a `time_zone` can be iterated: the
segment following `i` is the one containing `i.end`. -/
theorem getInfo_next (tz : TimeZone) (ht : ∃ b, Tiles tz.segments b) {k : Nat} {i j : SysInfo}
    (hi : nth tz.segments k = some i) (hj : nth tz.segments (k + 1) = some j) :
    tz.getInfo i.«end» = some j := by
  obtain ⟨b, ht⟩ := ht
  have hjmem : j ∈ tz.segments := nth_mem _ (k + 1) hj
  refine findSysInfo_of_contains ht hjmem (Or.inr ?_) (Or.inl ?_)
  · rw [← nth_adjacent ht hi hj]; exact Int.le_refl _
  · rw [← nth_adjacent ht hi hj]; exact Tiles.head_lt' ht hjmem

/-- [time.zone.info.sys]/4: `offset = local_time - sys_time`. -/
theorem getInfo_offset (tz : TimeZone) (st : Int) {i : SysInfo} (hi : tz.getInfo st = some i) :
    tz.toLocal st - st = i.offset := by
  simp only [TimeZone.toLocal, TimeZone.toLocalRaw, TimeZone.offsetAt]
  simp only [TimeZone.getInfo] at hi
  rw [hi]
  simp only [Option.map_some, Option.getD_some]
  omega

/-- [time.zone.info.sys]/1: `zoned_time::get_info()` is the `sys_info` of its
zone and time point. -/
theorem ZonedTime.get_info_eq (zt : ZonedTime) : zt.get_info = zt.zone.getInfo zt.get_sys_time := rfl

/-! ### [time.zone.zonedtime.ctor]: precision conversion and deduction -/

/-- [time.zone.zonedtime.overview]/1: `zoned_time<Duration, TimeZonePtr>`
at an arbitrary precision `Duration`. -/
structure ZonedTimeP (p : Period) where
  /-- `zone_`. -/
  zone : TimeZone
  /-- `tp_` at precision `p`. -/
  tp : TimePoint Clock.sys p

/-- [time.zone.zonedtime.ctor]/6 `zoned_time(const zoned_time<Duration2, TimeZonePtr>& y)`:
`tp_` is converted from `Duration2` to `Duration`. -/
def ZonedTimeP.ofConverted (z : TimeZone) (y : ZonedTimeP q) : ZonedTimeP p :=
  ⟨z, y.tp.convertTo p⟩

/-- [time.zone.zonedtime.ctor]/6, /13: at equal precision the conversion is
the identity. -/
theorem ZonedTimeP.ofConverted_self (hp : p.Valid) (z : TimeZone) (y : ZonedTimeP p) :
    (y.ofConverted z (p := p)).tp = y.tp := by
  rw [ZonedTimeP.ofConverted, TimePoint.convertTo_self hp]

/-- The `seconds` view of a `zoned_time` at precision `p`. -/
def ZonedTimeP.toSeconds (y : ZonedTimeP p) : ZonedTime := ⟨y.zone, y.tp.inSeconds⟩

/-- [time.zone.zonedtime.ctor]/6, /13: a conversion at equal precision keeps
the `seconds` view of the time point. -/
theorem ZonedTimeP.toSeconds_ofConverted (hq : q.Valid) (z : TimeZone) (y : ZonedTimeP q) :
    (y.ofConverted z (p := q)).toSeconds = ZonedTime.ofZoneZoned z y.toSeconds := by
  rw [ZonedTimeP.toSeconds, ZonedTimeP.ofConverted, TimePoint.convertTo_self hq]
  rfl

/-- [time.zone.zonedtime.overview]/4: the deduction guide
`zoned_time() -> zoned_time<seconds>`. -/
def deducedDefault : Period := Period.second

/-- [time.zone.zonedtime.overview]/5: the deduction guide
`zoned_time(sys_time<Duration>) -> zoned_time<common_type_t<Duration, seconds>>`. -/
def deducedSys (p : Period) : Period := Period.common p Period.second

theorem deducedSys_second : deducedSys Period.second = Period.second :=
  Period.common_of_finest (Period.finerOrEq_refl Period.second)

theorem deducedSys_finest {p : Period} (_hp : p.Valid) (h : p.FinerOrEq Period.second) :
    deducedSys p = p := Period.common_of_finest h

/-- [time.zone.zonedtime.overview]/5: the common type is at least as fine as
`seconds`. -/
theorem deducedSys_finest' {p : Period} (hp : p.Valid) : (deducedSys p).FinerOrEq Period.second :=
  (Period.common_finest hp Period.second_valid).2

/-- [time.zone.zonedtime.ctor]/4 and /7, /9, /11, /15, /17: the constraints
"constructible from the return type of `traits::locate_zone`" hold: the
constructors taking a name succeed exactly when the zone is located. -/
theorem ZonedTime.ofName_iff (tr : ZonedTraits TimeZone) (name : String) :
    (∃ zt, ZonedTime.ofName tr name = .ok zt) ↔ ∃ z, tr.locate_zone name = some z := by
  cases h : tr.locate_zone name with
  | none => simp [ZonedTime.ofName, h]
  | some z => simp [ZonedTime.ofName, h]

theorem ZonedTime.ofNameSys_iff (tr : ZonedTraits TimeZone) (name : String) (st : Int) :
    (∃ zt, ZonedTime.ofNameSys tr name st = .ok zt) ↔ ∃ z, tr.locate_zone name = some z := by
  cases h : tr.locate_zone name with
  | none => simp [ZonedTime.ofNameSys, h]
  | some z => simp [ZonedTime.ofNameSys, h]

/-- [time.zone.zonedtime.ctor]/8, /10: `zoned_time(z, tp)` throws exactly when
`z->to_sys(tp)` throws; `zoned_time(z, tp, c)` never throws. -/
theorem ZonedTime.ofZoneLocal_iff (z : TimeZone) (tp : Int) :
    (∃ zt, ZonedTime.ofZoneLocal z tp = .ok zt) ↔ ∃ st, z.toSys tp = .ok st := by
  cases h : z.toSys tp with
  | ok st => simp [ZonedTime.ofZoneLocal, h]
  | error e => simp [ZonedTime.ofZoneLocal, h]

theorem ZonedTime.ofZoneLocalChoose_total (z : TimeZone) (tp : Int) (c : Choose) :
    ∃ zt, ZonedTime.ofZoneLocalChoose z tp c = zt := ⟨_, rfl⟩

/-! ### [time.zone.zonedtime.members]: `operator=` returns `*this` -/

/-- [time.zone.zonedtime.members]/2: `operator=(st)` returns `*this`, i.e. the
assigned object, with `get_sys_time() == st` and the zone unchanged. -/
theorem ZonedTime.assignSys_returns_this (zt : ZonedTime) (st : Int) :
    zt.assignSys st = ⟨zt.zone, st⟩ ∧ (zt.assignSys st).get_time_zone = zt.get_time_zone := by
  simp [ZonedTime.assignSys, ZonedTime.get_time_zone]

/-- [time.zone.zonedtime.members]/4: `operator=(lt)` returns `*this` after
`get_local_time() == lt`. -/
theorem ZonedTime.assignLocal_zone (zt : ZonedTime) (lt : Int) {st : ZonedTime}
    (hst : zt.assignLocal lt = .ok st) : st.zone = zt.zone := by
  rcases st with ⟨z, t⟩
  simp only [ZonedTime.assignLocal, ZonedTime.ofZoneLocal] at hst
  split at hst
  · exact (ZonedTime.mk.inj (Except.ok.inj hst).symm).1
  · simp at hst

/-! ### [time.zone.leap.nonmembers]: the remaining operators -/

namespace LeapSecond

/-- [time.zone.leap.nonmembers]/3 `operator==(const sys_time<Duration>& x, const leap_second& y)`:
`x == y.date()`. -/
def sysEq (x : Int) (y : LeapSecond) : Bool := x == y.date

/-- [time.zone.leap.nonmembers]/6 `operator<=(const sys_time<Duration>& x, const leap_second& y)`:
`!(y < x)`. -/
def sysLe (x : Int) (y : LeapSecond) : Bool := !(y.ltSys x)

/-- [time.zone.leap.nonmembers]/7 `operator>(const leap_second& x, const sys_time<Duration>& y)`:
`y < x`. -/
def gtSys' (x : LeapSecond) (y : Int) : Bool := LeapSecond.sysLt y x

/-- [time.zone.leap.nonmembers]/8 `operator>(const sys_time<Duration>& x, const leap_second& y)`:
`y < x`. -/
def sysGt (x : Int) (y : LeapSecond) : Bool := y.ltSys x

/-- [time.zone.leap.nonmembers]/9 `operator>=(const sys_time<Duration>& x, const leap_second& y)`:
`!(x < y)`. -/
def sysGe (x : Int) (y : LeapSecond) : Bool := !(LeapSecond.sysLt x y)

/-- [time.zone.leap.nonmembers]/10 `operator!=(...)`: `!(x == y)`. -/
def neqSys (x : LeapSecond) (y : Int) : Bool := !(x.eqSys y)

/-- [time.zone.leap.nonmembers]/11 `operator<=>`: `x.date() <=> y`. -/
def cmpSys (x : LeapSecond) (y : Int) : Ordering :=
  if x.date = y then .eq else if x.date < y then .lt else .gt

theorem sysEq_iff (x : Int) (y : LeapSecond) : sysEq x y = true ↔ x = y.date := by
  simp [sysEq]

theorem sysLe_iff (x : Int) (y : LeapSecond) : sysLe x y = true ↔ x ≤ y.date := by
  simp only [sysLe, LeapSecond.ltSys]
  cases h : decide (y.date < x) <;> cases h' : decide (x ≤ y.date) <;> simp_all <;> omega

theorem sysGe_iff (x : Int) (y : LeapSecond) : sysGe x y = true ↔ x ≥ y.date := by
  simp only [sysGe, LeapSecond.sysLt]
  cases h : decide (x < y.date) <;> cases h' : decide (x ≥ y.date) <;> simp_all <;> omega

theorem neqSys_eq (x : LeapSecond) (y : Int) : LeapSecond.neqSys x y = !(x.eqSys y) := rfl

theorem cmpSys_eq_iff (x : LeapSecond) (y : Int) : LeapSecond.cmpSys x y = Ordering.eq ↔ x.date = y := by
  unfold LeapSecond.cmpSys
  by_cases h : x.date = y
  · simp [h]
  · simp only [h, ite_false]
    by_cases hlt : x.date < y
    · simp [hlt]
    · simp only [hlt, ite_false]
      exact ⟨fun he => Ordering.noConfusion he, fun he => False.elim he⟩

/-- [time.zone.leap.nonmembers]/1: `operator==(const leap_second&, const leap_second&)`
is `x.date() == y.date()`. -/
theorem eqv_eq (x y : LeapSecond) : x.eqv y = (x.date == y.date) := rfl

end LeapSecond

/-! ### [time.format]: the `format_error` paragraphs -/

/-- [time.format]/7: if the type being formatted does not contain the
information the flag needs, `format_error` is thrown: a `duration` does not
contain enough information to format as a weekday. -/
theorem Format.replace_duration_a (loc : Format.Locale) (d : Int) :
    Format.replace loc { duration := some d } ⟨.none, .a⟩ = .error "value does not contain a date" := rfl

/-- [time.format]/7: but a flag referring to a time of day interprets a
non-negative `duration` as a time of day modulo 24h. -/
theorem Format.replace_duration_H (loc : Format.Locale) (d : Int) :
    Format.replace loc { duration := some d } ⟨.none, .H⟩ =
      (if 0 ≤ d then .ok (Format.two (d % 86400 / 3600)) else .error "negative duration") := rfl

theorem Format.replace_duration_H_neg (loc : Format.Locale) (d : Int) (hd : d < 0) :
    Format.replace loc { duration := some d } ⟨.none, .H⟩ = .error "negative duration" := by
  rw [Format.replace_duration_H, ite_eq_right (fun h => absurd h (Int.not_le.mpr hd))]

/-- [time.format]/7 ([time.format] `formatter<local-time-format-t>` remarks):
`%Z` is replaced with `*abbrev_` when `abbrev_` is not null, and `%z`
with `*offset-sec`; with null pointers `format_error` is thrown
(`formatter_local_Z`, `formatter_local_z`). -/
theorem Format.ltf_Z_some (loc : Format.Locale) (t : Int) (a : String) (o : Int) :
    Format.replace loc (Format.localTimeFormat t (some a) (some o)).input ⟨.none, .Z⟩ = .ok a := rfl

/-- The `formatter<zoned_time>` streams the abbreviation and offset of
`get_info()`; without a `sys_info` there is nothing to stream. -/
theorem ZonedTime.get_info_stream (zt : ZonedTime) (loc : Format.Locale) {i : SysInfo}
    (hi : zt.get_info = some i) :
    ZonedTime.stream loc zt i = ZonedTime.stream loc zt (zt.get_info.getD SysInfo.zero) := by
  rw [hi, Option.getD_some]

end CppStd.Time.Part05
