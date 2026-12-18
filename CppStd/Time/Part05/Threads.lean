import CppStd.Time.Part05.Tzdb
import CppStd.Time.Part05.Details

/-!
# [time.zone.db.access]/2, /4 and [time.zone.db.remote]/1, /3, /6: thread safety
and the `runtime_error` cases

The database is shared state: an optional `tzdb_list` (`none` before the first
access). Each of the functions of [time.zone.db.access] and [time.zone.db.remote]
is one atomic step on that state (`DbCall.step`), and a program is a schedule of
thread-tagged calls executed step by step (`run`). "Safe to call from multiple
threads" is then the statement that the effect and result of a call depend on
the shared state alone, not on the calling thread, that the access functions
only read the state (so a thread of access calls can be scheduled anywhere in
another thread's schedule), and that the invariants `front()` relies on hold
after every schedule. The `runtime_error` cases are `Except`-valued
specifications that agree with the total functions whenever a valid database
can be produced.
-/

namespace CppStd.Time.Part05

/-! ## Valid databases -/

/-- Zones sorted by name ([time.zone.db.tzdb]/1: "sorted to enable fast
lookup"). -/
def SortedByName : List TimeZone → Bool
  | [] => true
  | _ :: [] => true
  | a :: b :: t => decide (a.name ≤ b.name) && SortedByName (b :: t)

/-- Every link names an existing zone as its target. -/
def LinkTargetsExist (db : Tzdb) : Bool :=
  db.links.all (fun l => db.zones.any (fun z => z.name == l.target))

/-- Every zone has at least one transition. -/
def ZonesNonempty (db : Tzdb) : Bool := db.zones.all (fun z => decide (z.segments ≠ []))

/-- The decidable part of validity: sorted zones, resolvable links, nonempty
zones. -/
def Tzdb.StructurallyValid (db : Tzdb) : Bool :=
  SortedByName db.zones && LinkTargetsExist db && ZonesNonempty db

/-- A valid `tzdb` ([time.zone.db.access]/4, [time.zone.db.remote]/2): each zone
of the database is well-formed and the database is structurally valid. -/
def Tzdb.Valid (db : Tzdb) : Prop :=
  db.StructurallyValid = true ∧ ∀ z ∈ db.zones, z.WellFormed

/-- A `tzdb_list` holding one or more structurally valid databases
([time.zone.db.access]/4). -/
def TzdbList.StructurallyValid (l : TzdbList) : Bool :=
  !(l == []) && l.all (fun db => db.StructurallyValid)

/-- A valid `tzdb_list` ([time.zone.db.access]/4): one or more valid
databases. -/
def TzdbList.Valid (l : TzdbList) : Prop := l ≠ [] ∧ ∀ db ∈ l, db.Valid

/-- A valid list is structurally valid. -/
theorem TzdbList.StructurallyValid_of_Valid {l : TzdbList} (h : TzdbList.Valid l) :
    l.StructurallyValid = true := by
  simp only [TzdbList.StructurallyValid, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  refine ⟨?_, fun db hdb => (h.2 db hdb).1⟩
  by_cases hb : (l == []) = true
  · exact (h.1 (beq_iff_eq.mp hb)).elim
  · exact Bool.eq_false_iff.mpr hb

/-- [time.zone.db.access]/4: a structurally valid list is nonempty. -/
theorem TzdbList.nonempty_of_structurallyValid {l : TzdbList} (h : l.StructurallyValid = true) :
    l ≠ [] := by
  intro he
  rw [he] at h
  simp only [TzdbList.StructurallyValid, Bool.and_eq_true] at h
  simp at h

/-- Every database of a structurally valid list is structurally valid. -/
theorem TzdbList.mem_structurallyValid {l : TzdbList} (h : l.StructurallyValid = true) {db : Tzdb}
    (hdb : db ∈ l) : db.StructurallyValid = true := by
  simp only [TzdbList.StructurallyValid, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 db hdb

/-- [time.zone.db.tzdb]/2: in a structurally valid database, the name of a link
always resolves (`locate_zone` does not throw for it). -/
theorem Tzdb.locateZone_of_linkTarget (db : Tzdb) (hl : db.StructurallyValid = true)
    (l : TimeZoneLink) (hmem : l ∈ db.links) :
    ∃ tz, db.locateZone l.name = some tz := by
  have hp : LinkTargetsExist db := by
    simp only [Tzdb.StructurallyValid, Bool.and_eq_true, Bool.and_assoc] at hl; exact hl.2.1
  have hlt : ∀ l' ∈ db.links, ∃ z, z ∈ db.zones ∧ (z.name == l'.target) = true := by
    simp only [LinkTargetsExist, List.all_eq_true] at hp
    intro l' hl'
    have hany := hp l' hl'
    simp only [List.any_eq_true] at hany
    exact hany
  have hmem' : l ∈ db.links.filter (fun x => x.name == l.name) :=
    List.mem_filter.mpr ⟨hmem, beq_self_eq_true _⟩
  match h' : db.links.filter (fun x => x.name == l.name) with
  | [] => rw [h'] at hmem'; simp at hmem'
  | l₀ :: _ =>
      have hmem₀ : l₀ ∈ db.links :=
        (List.mem_filter.mp (List.mem_of_head? (by rw [h', List.head?_cons]))).1
      obtain ⟨z, hzmem, hzname⟩ := hlt l₀ hmem₀
      rcases locateZone_of_link db l₀ hmem₀ (by rw [h', List.head?_cons]) ⟨z, hzmem, hzname⟩ with
        ⟨tz, htz, _, _⟩ | ⟨tz, htz, _, _⟩
      · exact ⟨tz, htz⟩
      · exact ⟨tz, htz⟩

/-! ## Concurrent calls -/

/-- A call to one of the functions of [time.zone.db.access] and
[time.zone.db.remote], tagged with the calling thread. -/
inductive DbCall where
  /-- `get_tzdb_list()` -/
  | getTzdbList (thread : Nat)
  /-- `get_tzdb()` -/
  | getTzdb (thread : Nat)
  /-- `locate_zone(tz_name)` -/
  | locateZone (thread : Nat) (tzName : String)
  /-- `current_zone()` -/
  | currentZone (thread : Nat)
  /-- `reload_tzdb()` -/
  | reloadTzdb (thread : Nat)
  /-- `get_tzdb_list().erase_after(p)` -/
  | eraseAfter (thread : Nat) (p : Nat)
  deriving Repr, DecidableEq

/-- The result of a call. `none` is the `runtime_error` case of
`get_tzdb_list()`, `get_tzdb()`, `reload_tzdb()`, `locate_zone()` and
`current_zone()`. -/
inductive DbResult where
  /-- A reference to the list. -/
  | list (l : TzdbList)
  /-- A reference to a database. -/
  | db (db : Option Tzdb)
  /-- A pointer to a zone. -/
  | zone (tz : Option TimeZone)
  /-- The iterator returned by `erase_after`. -/
  | erased
  deriving Repr, DecidableEq

/-- The calls that only read the database. -/
def DbCall.IsRead : DbCall → Bool
  | .getTzdbList _ => true
  | .getTzdb _ => true
  | .locateZone _ _ => true
  | .currentZone _ => true
  | .reloadTzdb _ => false
  | .eraseAfter _ _ => false

/-- The only call that consults the remote database. -/
def DbCall.IsReload : DbCall → Bool
  | .reloadTzdb _ => true
  | _ => false

/-- One atomic step of the shared state: the state after the call and the
result of the call. `get_tzdb_list()` initializes the database if the state is
`none`; every other function accesses the list through `get_tzdb_list()` too.
`reload_tzdb()` throws (`none`) when the remote database cannot be obtained
and then leaves the state unchanged. -/
def DbCall.step (c : DbCall) (init : TzdbInit) (remote : Option Remote)
    (s : Option TzdbList) : Option TzdbList × DbResult :=
  match c with
  | .getTzdbList _ =>
      ⟨some (_root_.CppStd.Time.Part05.getTzdbList init s), .list (_root_.CppStd.Time.Part05.getTzdbList init s)⟩
  | .getTzdb _ =>
      ⟨some (_root_.CppStd.Time.Part05.getTzdbList init s), .db (_root_.CppStd.Time.Part05.getTzdb init s)⟩
  | .locateZone _ n =>
      ⟨some (_root_.CppStd.Time.Part05.getTzdbList init s), .zone (_root_.CppStd.Time.Part05.locateZone' init s n)⟩
  | .currentZone _ =>
      ⟨some (_root_.CppStd.Time.Part05.getTzdbList init s), .zone (_root_.CppStd.Time.Part05.currentZone' init s)⟩
  | .reloadTzdb _ =>
      match remote with
      | none => ⟨s, .db none⟩
      | some r =>
          ⟨some (_root_.CppStd.Time.Part05.reloadTzdb (_root_.CppStd.Time.Part05.getTzdbList init s) r),
            .db (_root_.CppStd.Time.Part05.reloadTzdb (_root_.CppStd.Time.Part05.getTzdbList init s) r).front⟩
  | .eraseAfter _ p =>
      match (_root_.CppStd.Time.Part05.getTzdbList init s).eraseAfter p with
      | some (l', _) => ⟨some l', .erased⟩
      | none => ⟨some (_root_.CppStd.Time.Part05.getTzdbList init s), .erased⟩

/-- A schedule of calls, executed one atomic step at a time. -/
def run (init : TzdbInit) (remote : Option Remote) (s : Option TzdbList) :
    List DbCall → Option TzdbList
  | [] => s
  | c :: cs => run init remote (c.step init remote s).1 cs

/-- Retag a call with another thread. -/
def DbCall.retag (t : Nat) : DbCall → DbCall
  | .getTzdbList _ => .getTzdbList t
  | .getTzdb _ => .getTzdb t
  | .locateZone _ n => .locateZone t n
  | .currentZone _ => .currentZone t
  | .reloadTzdb _ => .reloadTzdb t
  | .eraseAfter _ p => .eraseAfter t p

/-- [time.zone.db.access]/2 and [time.zone.db.remote]/3: the effect and result
of a call are a function of the shared state alone, not of the calling
thread. Hence a schedule in which several threads call the functions is
executed exactly as a serial execution of the same calls in schedule order. -/
theorem DbCall.step_retag (init : TzdbInit) (remote : Option Remote) (s : Option TzdbList)
    (t : Nat) (c : DbCall) : (c.retag t).step init remote s = c.step init remote s := by
  cases c <;> rfl

/-- [time.zone.db.access]/2: every access function reads the state without
changing it (once the database is initialized). -/
theorem DbCall.step_read (init : TzdbInit) (remote : Option Remote) (l : TzdbList)
    (c : DbCall) (hr : c.IsRead = true) : (c.step init remote (some l)).1 = some l := by
  cases c with
  | getTzdbList _ => simp [DbCall.step, getTzdbList_later]
  | getTzdb _ => simp [DbCall.step, getTzdbList_later]
  | locateZone _ _ => simp [DbCall.step, getTzdbList_later]
  | currentZone _ => simp [DbCall.step, getTzdbList_later]
  | reloadTzdb _ => exact absurd hr (by simp [DbCall.IsRead])
  | eraseAfter _ _ => exact absurd hr (by simp [DbCall.IsRead])

/-- [time.zone.db.access]/1 and /2: concurrent first accesses all observe the
same initialized singleton list; no partially initialized database is
observable. -/
theorem DbCall.step_first_access (init : TzdbInit) (remote : Option Remote) (c : DbCall)
    (hr : c.IsRead = true) : (c.step init remote none).1 = some [init.initial] := by
  cases c with
  | getTzdbList _ => simp [DbCall.step, (getTzdbList_first init).1]
  | getTzdb _ => simp [DbCall.step, (getTzdbList_first init).1]
  | locateZone _ _ => simp [DbCall.step, (getTzdbList_first init).1]
  | currentZone _ => simp [DbCall.step, (getTzdbList_first init).1]
  | reloadTzdb _ => exact absurd hr (by simp [DbCall.IsRead])
  | eraseAfter _ _ => exact absurd hr (by simp [DbCall.IsRead])

/-- `reload_tzdb()` yields a nonempty list. -/
theorem reloadTzdb_nonempty (l : TzdbList) (r : Remote) : reloadTzdb l r ≠ [] := by
  match l with
  | [] => simp [reloadTzdb, TzdbList.front]
  | a :: t =>
      simp only [reloadTzdb, TzdbList.front, List.head?_cons]
      split <;> simp

/-- The front of a nonempty list is an element of the list. -/
theorem front_mem : ∀ {l : TzdbList} {db : Tzdb}, l.front = some db → db ∈ l
  | [], db, h => absurd h (by simp [TzdbList.front])
  | a :: t, db, h => by
      rw [TzdbList.front, List.head?_cons] at h
      rw [← Option.some.inj h]
      exact List.mem_cons_self

/-- A nonempty list has a front. -/
theorem front_eq_some_of_nonempty {l : TzdbList} (hl : l ≠ []) : ∃ d, l.front = some d := by
  match l with
  | [] => exact absurd rfl hl
  | a :: t => exact ⟨a, rfl⟩

/-- `erase_after(p)` on a nonempty list yields a nonempty list: the front is
never erased ([time.zone.db.list]/3) and an element is only erased when there
is one after `p`. -/
theorem eraseAfter_nonempty (l : TzdbList) (p : Nat) (hl : l ≠ []) {l' n}
    (h : l.eraseAfter p = some (l', n)) : l' ≠ [] := by
  simp only [TzdbList.eraseAfter] at h
  split at h
  · next hlt =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      match l with
      | [] => exact absurd rfl hl
      | a :: t =>
          intro he
          have hlen := List.length_eraseIdx_of_lt (l := a :: t) (i := p + 1) hlt
          rw [he] at hlen
          simp only [List.length_nil, List.length_cons] at hlt hlen
          omega
  · exact absurd h (by simp)

/-- Every call on an initialized state leaves an initialized state. -/
theorem step_isSome (c : DbCall) (init : TzdbInit) (remote : Option Remote) (l : TzdbList) :
    ∃ l', (c.step init remote (some l)).1 = some l' := by
  cases c with
  | getTzdbList _ => exact ⟨l, rfl⟩
  | getTzdb _ => exact ⟨l, rfl⟩
  | locateZone _ _ => exact ⟨l, rfl⟩
  | currentZone _ => exact ⟨l, rfl⟩
  | reloadTzdb _ =>
      cases remote with
      | none => exact ⟨l, rfl⟩
      | some r => simp only [DbCall.step, getTzdbList_later]; exact ⟨_, rfl⟩
  | eraseAfter _ p =>
      simp only [DbCall.step, getTzdbList_later]
      match l.eraseAfter p with
      | some (l', n) => exact ⟨l', rfl⟩
      | none => exact ⟨l, rfl⟩

/-- Every call on an initialized (nonempty) state leaves an initialized
nonempty state. -/
theorem step_nonempty (c : DbCall) (init : TzdbInit) (remote : Option Remote) (l : TzdbList)
    (hl : l ≠ []) : ∃ l', (c.step init remote (some l)).1 = some l' ∧ l' ≠ [] := by
  cases c with
  | getTzdbList _ => exact ⟨l, rfl, hl⟩
  | getTzdb _ => exact ⟨l, rfl, hl⟩
  | locateZone _ _ => exact ⟨l, rfl, hl⟩
  | currentZone _ => exact ⟨l, rfl, hl⟩
  | reloadTzdb _ =>
      cases remote with
      | none => exact ⟨l, rfl, hl⟩
      | some r =>
          simp only [DbCall.step, getTzdbList_later]
          exact ⟨reloadTzdb l r, rfl, reloadTzdb_nonempty l r⟩
  | eraseAfter _ p =>
      simp only [DbCall.step, getTzdbList_later]
      match hp : l.eraseAfter p with
      | some (l', n) => exact ⟨l', rfl, eraseAfter_nonempty l p hl hp⟩
      | none => exact ⟨l, rfl, hl⟩

/-- [time.zone.db.remote]/3 (with [time.zone.db.access]/4): after every schedule
starting from an initialized list, the list is nonempty, so `get_tzdb_list()`
returns a reference to a list with one or more `tzdb`s and `front()` yields a
database: `reload_tzdb()` and `get_tzdb_list()` cannot throw `runtime_error`
once the database has been initialized. -/
theorem run_nonempty (init : TzdbInit) (remote : Option Remote) (l : TzdbList) (hl : l ≠ [])
    (cs : List DbCall) : ∃ l', run init remote (some l) cs = some l' ∧ l' ≠ [] := by
  induction cs generalizing l with
  | nil => exact ⟨l, rfl, hl⟩
  | cons c cs ih =>
      obtain ⟨l', hstep, hne⟩ := step_nonempty c init remote l hl
      rw [run, hstep]
      exact ih l' hne

/-- [time.zone.db.access]/1 and /2: before initialization, the first call
(even a failed `reload_tzdb()`) leaves the state either uninitialized or
initialized with a nonempty list, and every later state is nonempty. -/
theorem run_from_none (init : TzdbInit) (remote : Option Remote) (cs : List DbCall) :
    run init remote none cs = none ∨
      (∃ l', run init remote none cs = some l' ∧ l' ≠ []) := by
  match cs with
  | [] => exact Or.inl rfl
  | c :: cs =>
      have hinit : (c.step init remote none).1 = none ∨
          ∃ l', (c.step init remote none).1 = some l' ∧ l' ≠ [] := by
        cases c with
        | getTzdbList _ => exact Or.inr ⟨[init.initial], rfl, by simp⟩
        | getTzdb _ => exact Or.inr ⟨[init.initial], rfl, by simp⟩
        | locateZone _ _ => exact Or.inr ⟨[init.initial], rfl, by simp⟩
        | currentZone _ => exact Or.inr ⟨[init.initial], rfl, by simp⟩
        | reloadTzdb _ =>
            cases remote with
            | none => exact Or.inl rfl
            | some r =>
                simp only [DbCall.step, (getTzdbList_first init).1]
                exact Or.inr ⟨reloadTzdb [init.initial] r, rfl, reloadTzdb_nonempty _ r⟩
        | eraseAfter _ p =>
            simp only [DbCall.step, (getTzdbList_first init).1]
            match hp : TzdbList.eraseAfter [init.initial] p with
            | some (l', n) => exact Or.inr ⟨l', rfl, eraseAfter_nonempty _ p (by simp) hp⟩
            | none => exact Or.inr ⟨[init.initial], rfl, by simp⟩
      rcases hinit with h | ⟨l', h, hne⟩
      · rw [run, h]
        exact run_from_none init remote cs
      · rw [run, h]
        obtain ⟨l'', hr', hne'⟩ := run_nonempty init remote l' hne cs
        exact Or.inr ⟨l'', hr', hne'⟩

/-! ## Schedules of several threads -/

/-- `sched` is an interleaving of the calls of two threads. -/
inductive Interleave : List DbCall → List DbCall → List DbCall → Prop
  /-- -/
  | nil_left (cs : List DbCall) : Interleave [] cs cs
  /-- -/
  | cons_left (c : DbCall) (cs cs' sched : List DbCall) :
      Interleave cs cs' sched → Interleave (c :: cs) cs' (c :: sched)
  /-- -/
  | cons_right (c : DbCall) (cs cs' sched : List DbCall) :
      Interleave cs cs' sched → Interleave cs (c :: cs') (c :: sched)

/-- [time.zone.db.access]/2: a thread that only calls the access functions
(`get_tzdb_list()`, `get_tzdb()`, `locate_zone()`, `current_zone()`) can be
scheduled at any point among another thread's calls: every interleaving has
the same effect on the database as the other thread's calls alone, so each of
its results is the result of a serial execution. -/
theorem run_interleave_read_only (init : TzdbInit) (remote : Option Remote)
    {cs cs' sched : List DbCall} (hreads : ∀ c ∈ cs, c.IsRead = true)
    (h : Interleave cs cs' sched) :
    ∀ l, run init remote (some l) sched = run init remote (some l) cs' := by
  induction h with
  | nil_left cs' => intro _; rfl
  | @cons_left c cs cs' sched _ ih =>
      intro l
      have hr : c.IsRead = true := hreads c List.mem_cons_self
      rw [run, DbCall.step_read init remote l c hr,
        ih (fun c' hc' => hreads c' (List.mem_cons_of_mem _ hc')) l]
  | @cons_right c cs cs' sched _ ih =>
      intro l
      obtain ⟨l', hstep⟩ := step_isSome c init remote l
      rw [run, run, hstep]
      exact ih hreads l'

/-! ## [time.zone.db.remote]/1 and /3: the remote database and `reload_tzdb` -/

/-- [time.zone.db.remote]/1: the implementation may update the remote database
at any time; the update does not impact the program unless `reload_tzdb()` is
called: no other call reads the remote database. -/
theorem DbCall.step_independent_of_remote (init : TzdbInit) (remote : Option Remote)
    (s : Option TzdbList) (c : DbCall) (h : c.IsReload = false) :
    c.step init remote s = c.step init none s := by
  cases c with
  | getTzdbList _ => rfl
  | getTzdb _ => rfl
  | locateZone _ _ => rfl
  | currentZone _ => rfl
  | reloadTzdb _ => exact absurd h (by simp [DbCall.IsReload])
  | eraseAfter _ _ => rfl

/-- [time.zone.db.remote]/3: a `reload_tzdb()` that pushes the remote database
commutes with an `erase_after(p)` in flight, up to the index shift caused by
the new front element: erasing the element after `p` and then reloading gives
the same list as reloading and then erasing the element after `p + 1`. -/
theorem eraseAfter_reload_commute (l : TzdbList) (remote : Remote) (db : Tzdb)
    (h : l.front = some db) (hv : ¬ (db.version == remote.tzdb.version) = true) (p : Nat)
    {l' n} (he : l.eraseAfter p = some (l', n)) :
    (reloadTzdb l remote).eraseAfter (p + 1) = some (remote.tzdb :: l', n + 1) := by
  have hpush : reloadTzdb l remote = remote.tzdb :: l := reloadTzdb_new l remote db h hv
  have hfront : l'.front = some db := (eraseAfter_front l p he).trans h
  have hpush' : reloadTzdb l' remote = remote.tzdb :: l' := reloadTzdb_new l' remote db hfront hv
  simp only [TzdbList.eraseAfter] at he
  split at he
  · next hlt =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp only [hpush, TzdbList.eraseAfter, List.length_cons]
      have hlt' : p + 1 + 1 < l.length + 1 := by omega
      rw [dite_eq_left hlt']
      simp only [List.eraseIdx_cons_succ]
  · exact absurd he (by simp)

/-- Every element of a suffix of a list is an element of the list. -/
theorem mem_of_drop {α : Type} {x : α} : ∀ (k : Nat) (l : List α), x ∈ l.drop k → x ∈ l
  | 0, l, h => by simpa using h
  | _ + 1, [], h => by simp at h
  | k + 1, a :: t, h => List.mem_cons_of_mem _ (mem_of_drop k t h)

/-- [time.zone.db.remote]/3 and /4: `reload_tzdb()` is thread-safe with respect
to `get_tzdb_list().front()`: the database that was the front (like every
database of the old list) remains an element of the list after the reload, so
references obtained from `front()` stay valid. -/
theorem reload_front_valid (l : TzdbList) (remote : Remote) {db : Tzdb}
    (h : l.front = some db) : db ∈ reloadTzdb l remote := by
  obtain ⟨k, hk⟩ := reloadTzdb_suffix l remote
  have h' : db ∈ (reloadTzdb l remote).drop k := by rw [hk]; exact front_mem h
  exact mem_of_drop k _ h'

/-- [time.zone.db.remote]/5: the database returned by `reload_tzdb()` is
`get_tzdb_list().front()` and an element of the new list. -/
theorem reloadTzdb_front_mem (l : TzdbList) (remote : Remote) {db : Tzdb}
    (h : (reloadTzdb l remote).front = some db) : db ∈ reloadTzdb l remote :=
  front_mem h

/-- The step of `get_tzdb()` on an initialized state returns the front and
leaves the state unchanged. -/
theorem getTzdb_step (init : TzdbInit) (remote : Option Remote) (l : TzdbList) (t : Nat) :
    (DbCall.getTzdb t).step init remote (some l) = (some l, .db l.front) := by
  simp only [DbCall.step, getTzdbList_later, getTzdb, TzdbList.front]

/-- [time.zone.db.remote]/3: `get_tzdb()` concurrent with `reload_tzdb()`
returns the front of the list at its own step, an element of the list. -/
theorem getTzdb_step_mem (init : TzdbInit) (remote : Option Remote) (l : TzdbList)
    (t : Nat) {db : Tzdb}
    (h : (DbCall.getTzdb t).step init remote (some l) = (some l, .db (some db))) :
    db ∈ l := by
  rw [getTzdb_step init remote l t] at h
  obtain ⟨-, hdb⟩ := Prod.mk.inj h
  exact front_mem (DbResult.db.inj hdb)

/-- The step of `reload_tzdb()` on an initialized state when the remote database
cannot be obtained: `runtime_error`, no effect. -/
theorem reloadTzdb_step_none (init : TzdbInit) (l : TzdbList) (t : Nat) :
    (DbCall.reloadTzdb t).step init none (some l) = (some l, .db none) := by
  simp only [DbCall.step]

/-- The step of `reload_tzdb()` on an initialized state when the remote database
is available: the remote database is pushed (if its version differs) and the
new front is returned. -/
theorem reloadTzdb_step_some (init : TzdbInit) (remote : Remote) (l : TzdbList) (t : Nat) :
    (DbCall.reloadTzdb t).step init (some remote) (some l) =
      (some (reloadTzdb l remote), .db (reloadTzdb l remote).front) := by
  simp only [DbCall.step, getTzdbList_later]

/-! ## The `runtime_error` cases -/

/-- `std::runtime_error`, thrown by `get_tzdb_list()` and `reload_tzdb()`. -/
inductive DbError where
  /-- `runtime_error` -/
  | runtime_error
  deriving Repr, DecidableEq, Inhabited

/-- [time.zone.db.access]/1 and /4: `get_tzdb_list()` returns the list (the
singleton holding the database supplied on first access when this is the first
access) and throws `runtime_error` when for any reason a reference cannot be
returned to a valid `tzdb_list`: when no initialization is available or when
the list at hand is not structurally valid. -/
def getTzdbListE (init : Option TzdbInit) (current : Option TzdbList) :
    Except DbError TzdbList :=
  match current with
  | some l => if l.StructurallyValid then .ok l else .error .runtime_error
  | none =>
      match init with
      | some i => if TzdbList.StructurallyValid [i.initial] then .ok [i.initial] else .error .runtime_error
      | none => .error .runtime_error

/-- [time.zone.db.access]/4: when the database supplied on first access is
valid, `get_tzdb_list()` returns what the total model returns. -/
theorem getTzdbListE_first (init : TzdbInit) (hv : init.initial.Valid) :
    getTzdbListE (some init) none = .ok (getTzdbList init none) := by
  have hl : TzdbList.Valid [init.initial] :=
    ⟨by simp, fun db hdb => by rw [List.mem_singleton] at hdb; rw [hdb]; exact hv⟩
  simp only [getTzdbListE, getTzdbList, Option.getD_none,
    ite_eq_left (TzdbList.StructurallyValid_of_Valid hl)]

/-- [time.zone.db.access]/4: with a valid current list, `get_tzdb_list()` is
idempotent and returns it. -/
theorem getTzdbListE_later (init : TzdbInit) (l : TzdbList) (hv : TzdbList.Valid l) :
    getTzdbListE (some init) (some l) = .ok l := by
  simp only [getTzdbListE, ite_eq_left (TzdbList.StructurallyValid_of_Valid hv)]

/-- [time.zone.db.access]/4: `runtime_error` is thrown exactly when no
structurally valid list can be produced. -/
theorem getTzdbListE_error_iff (init : Option TzdbInit) (current : Option TzdbList) :
    getTzdbListE init current = .error .runtime_error ↔
      (match current with
       | some l => l.StructurallyValid = false
       | none => match init with
         | some i => TzdbList.StructurallyValid [i.initial] = false
         | none => True) := by
  simp only [getTzdbListE]
  match current with
  | some l => simp
  | none =>
      match init with
      | some i => simp
      | none => simp

/-- Whether the front of a list is a structurally valid database (vacuously
true for an empty list). -/
def FrontStructurallyValid (l : TzdbList) : Bool :=
  match l.front with
  | some db => db.StructurallyValid
  | none => true

/-- [time.zone.db.remote]/2, /5 and /6: `reload_tzdb()` returns
`get_tzdb_list().front()` after pushing the remote database and throws
`runtime_error` if for any reason a reference cannot be returned to a valid
`tzdb`: when the remote database cannot be obtained or is not structurally
valid, or when the front that would be returned unchanged is not valid. -/
def reloadTzdbE (l : TzdbList) (remote : Option Remote) :
    Except DbError (TzdbList × Tzdb) :=
  match remote with
  | none => .error .runtime_error
  | some r =>
      if r.tzdb.StructurallyValid && FrontStructurallyValid l then
        .ok (reloadTzdb l r, (reloadTzdb l r).front.getD r.tzdb)
      else .error .runtime_error

/-- [time.zone.db.remote]/6: when the remote database is valid and the front of
the list is valid, `reload_tzdb()` succeeds and returns the list of the total
model together with its front. -/
theorem reloadTzdbE_ok (l : TzdbList) (remote : Remote)
    (hv : remote.tzdb.Valid)
    (hfront : ∀ db, l.front = some db → db.Valid) :
    reloadTzdbE l (some remote) =
      .ok (reloadTzdb l remote, (reloadTzdb l remote).front.getD remote.tzdb) := by
  have hf : FrontStructurallyValid l = true := by
    unfold FrontStructurallyValid
    match hl : l.front with
    | none => rfl
    | some db => rw [← (hfront db hl).1]
  simp only [reloadTzdbE, Bool.and_eq_true, hv.1, hf]
  rfl

/-- [time.zone.db.remote]/5 and /6: on success the returned database is the
front of the returned list and is structurally valid. -/
theorem reloadTzdbE_ok_front {l : TzdbList} {remote : Remote} {l' db}
    (h : reloadTzdbE l (some remote) = .ok (l', db)) :
    l' = reloadTzdb l remote ∧ l'.front = some db ∧ db.StructurallyValid = true := by
  by_cases hcond : (remote.tzdb.StructurallyValid && FrontStructurallyValid l) = true
  · rw [reloadTzdbE, ite_eq_left hcond] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj h)
    subst h1
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨d, hd⟩ := front_eq_some_of_nonempty (reloadTzdb_nonempty l remote)
    rw [hd, Option.getD_some] at h2
    subst h2
    refine ⟨rfl, hd, ?_⟩
    unfold FrontStructurallyValid at hcond
    rw [reloadTzdb] at hd
    match hl : l.front with
    | none =>
        rw [hl] at hcond
        rw [hl] at hd
        simp only [TzdbList.front, List.head?_cons] at hd
        rw [← Option.some.inj hd]
        exact hcond.1
    | some e =>
        rw [hl] at hcond
        rw [hl] at hd
        by_cases hv : (e.version == remote.tzdb.version) = true
        · simp only [hv, ite_true] at hd
          rw [← Option.some.inj (hl.symm.trans hd)]
          exact hcond.2
        · simp only [hv, TzdbList.front] at hd
          rw [← Option.some.inj hd]
          exact hcond.1
  · rw [reloadTzdbE, ite_eq_right hcond] at h
    exact absurd h (by simp)

/-- [time.zone.db.remote]/6: when the remote database cannot be obtained,
`reload_tzdb()` throws `runtime_error`; it has no effect on the list. -/
theorem reloadTzdbE_none (l : TzdbList) : reloadTzdbE l none = .error .runtime_error := rfl

/-- [time.zone.db.remote]/6: when the remote database is not valid,
`reload_tzdb()` throws. -/
theorem reloadTzdbE_invalid (l : TzdbList) (r : Remote) (hv : r.tzdb.StructurallyValid = false) :
    reloadTzdbE l (some r) = .error .runtime_error := by
  simp [reloadTzdbE, hv]

/-- [time.zone.db.remote]/6: when the front of the list that would be returned
unchanged is not valid, `reload_tzdb()` throws. -/
theorem reloadTzdbE_invalid_front (l : TzdbList) (r : Remote) (db : Tzdb)
    (h : l.front = some db) (hv : db.StructurallyValid = false) :
    reloadTzdbE l (some r) = .error .runtime_error := by
  simp [reloadTzdbE, FrontStructurallyValid, h, hv]

end CppStd.Time.Part05
