import CppStd.Time.Part02.Clock
import CppStd.Time.Part02.Civil
import CppStd.Time.Part02.Parse

/-!
# Leap seconds ([time.clock.utc.overview]/2, [time.clock.utc.members]/2-3)

`utc_clock` counts time including leap seconds; `sys_time` does not. The leap
second table is an implementation parameter ([time.clock.utc.overview]/2):
`LeapTable` lists the instants (in `sys_seconds` since the epoch) just after
which a leap second was inserted, strictly increasing.
-/

namespace CppStd.Time.Part02

/-- Strictly increasing integers. -/
def increasing : List Int → Bool
  | [] => true
  | s :: l => l.all (fun x => decide (s < x)) && increasing l

theorem increasing_cons {s : Int} {l : List Int} (h : increasing (s :: l) = true) :
    (∀ x ∈ l, s < x) ∧ increasing l = true := by
  simp only [increasing, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- A leap second table: the instants `s`, in `sys_seconds` since the epoch, at
which the inserted leap second starts to be counted (`from_sys(s)` counts it),
strictly increasing. -/
structure LeapTable where
  /-- Insertion instants. -/
  instants : List Int
  increasing : increasing instants = true

/-- The number of leap seconds inserted at or before the `sys_time` instant `t`. -/
def cnt (L : List Int) (t : Int) : Int :=
  match L with
  | [] => 0
  | s :: l => (if s ≤ t then 1 else 0) + cnt l t

/-- The number of leap seconds counted at a `utc_time` instant `u`, where `r`
is the rank (index) of the first instant of `L` in the whole table: the leap
second of the instant `s` of rank `i` is counted from `s + i + 1` on, i.e. from
`from_sys(s)` on. -/
def utcCount (r : Int) (L : List Int) (u : Int) : Int :=
  match L with
  | [] => 0
  | s :: l => (if s + r + 1 ≤ u then 1 else 0) + utcCount (r + 1) l u

theorem cnt_nonneg (L : List Int) (t : Int) : 0 ≤ cnt L t := by
  induction L with
  | nil => simp [cnt]
  | cons s l ih =>
    rw [cnt]
    split
    · have := ih; omega
    · have := ih; omega

theorem cnt_zero {L : List Int} {t : Int} (h : ∀ x ∈ L, t < x) : cnt L t = 0 := by
  induction L with
  | nil => rfl
  | cons s l ih =>
    rw [cnt, if_neg (by have := h s (List.mem_cons_self); omega),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem cnt_eq_length {L : List Int} {t : Int} (h : ∀ x ∈ L, x ≤ t) : cnt L t = L.length := by
  induction L with
  | nil => rfl
  | cons s l ih =>
    rw [cnt, if_pos (h s (List.mem_cons_self)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [List.length_cons]
    omega

theorem cnt_le_length (L : List Int) (t : Int) : cnt L t ≤ L.length := by
  induction L with
  | nil => simp [cnt]
  | cons s l ih => rw [cnt]; simp only [List.length_cons]; omega

theorem cnt_app (A B : List Int) (t : Int) : cnt (A ++ B) t = cnt A t + cnt B t := by
  induction A with
  | nil => simp [cnt]
  | cons s l ih => rw [List.cons_append, cnt, cnt, ih]; omega

theorem utcCount_app (r : Int) (A B : List Int) (u : Int) :
    utcCount r (A ++ B) u = utcCount r A u + utcCount (r + A.length) B u := by
  induction A generalizing r with
  | nil => simp [utcCount]
  | cons s l ih =>
    rw [List.cons_append, utcCount, utcCount]
    simp only [List.length_append, List.length_cons]
    have hlen : r + ((l.length + 1 : Nat) : Int) = r + 1 + (l.length : Int) := by omega
    rw [hlen, ih (r := r + 1)]
    omega

theorem utcCount_le_length (r : Int) (L : List Int) (u : Int) : utcCount r L u ≤ L.length := by
  induction L generalizing r with
  | nil => simp [utcCount]
  | cons s l ih => rw [utcCount]; simp only [List.length_cons]; have := ih (r := r + 1); omega

/-- Elements of a list whose utc instants are all after `v + 1`: nothing is
counted at `v` nor at `v + 1`. -/
theorem utcCount_high {r : Int} {L : List Int} {v : Int} (h : ∀ x ∈ L, v + 1 < x + r) :
    utcCount r L (v + 1) = 0 ∧ utcCount r L v = 0 := by
  induction L generalizing r with
  | nil => simp [utcCount]
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := ih (r := r + 1) (fun x hx => by have := h x (List.mem_cons_of_mem _ hx); omega)
    simp only [utcCount]
    rw [if_neg (by have := h s (List.mem_cons_self); omega), if_neg (by
      have := h s (List.mem_cons_self); omega),
      show utcCount (r + 1) l (v + 1) = 0 from h1, show utcCount (r + 1) l v = 0 from h2]
    constructor <;> omega

/-- Elements of a list whose utc instants are all at or before `v`: every
element is counted at `v` and at `v + 1`. -/
theorem utcCount_low {r : Int} {L : List Int} {v : Int} (h : ∀ x ∈ L, x + r + L.length + 1 ≤ v) :
    utcCount r L (v + 1) = L.length ∧ utcCount r L v = L.length := by
  induction L generalizing r with
  | nil => simp [utcCount]
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := ih (r := r + 1) (fun x hx => by
      have := h x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons] at this ⊢
      omega)
    simp only [utcCount, List.length_cons]
    rw [if_pos (by have := h s (List.mem_cons_self); omega), if_pos (by
      have := h s (List.mem_cons_self); omega), show utcCount (r + 1) l (v + 1) = l.length from h1,
      show utcCount (r + 1) l v = l.length from h2]
    constructor <;> omega

/-- The elements before `s` in an increasing `P ++ s :: l` are below `s`. -/
theorem increasing_cons_app {P : List Int} {s : Int} {l : List Int}
    (h : increasing (P ++ s :: l) = true) :
    (∀ p ∈ P, p < s) ∧ (∀ x ∈ l, s < x) ∧ increasing l = true := by
  induction P with
  | nil => obtain ⟨h1, h2⟩ := increasing_cons h; exact ⟨fun p hp => absurd hp List.not_mem_nil, h1, h2⟩
  | cons p P ih =>
    obtain ⟨h1, h2⟩ := increasing_cons h
    obtain ⟨h3, h4, h5⟩ := ih h2
    refine ⟨fun x hx => ?_, h4, h5⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1 s (List.mem_append_right _ List.mem_cons_self)
    · exact h3 x hx

/-- Generalized counting lemma: for `L` after a prefix `P` of an increasing
list, the number of leap seconds counted at `from_sys(t)` restricted to `L`
equals the number of instants of `L` at or before `t`. -/
theorem utcCount_fromSys_gen (L : List Int) (t : Int) :
    ∀ (P : List Int), increasing (P ++ L) = true →
      utcCount P.length L (t + cnt (P ++ L) t) = cnt (P ++ L) t - cnt P t := by
  induction L with
  | nil => intro P _; simp [utcCount]
  | cons s l ih =>
    intro P hL
    obtain ⟨hp, _, hl⟩ := increasing_cons_app hL
    have hPs : (P ++ [s]) ++ l = P ++ s :: l := by rw [List.append_assoc, List.singleton_append]
    have hsplit : cnt (P ++ s :: l) t = cnt P t + (if s ≤ t then 1 else 0) + cnt l t := by
      rw [← hPs, cnt_app, cnt_app]
      simp only [cnt]
      omega
    rw [utcCount, hsplit]
    by_cases hst : s ≤ t
    · have hP : cnt P t = P.length := cnt_eq_length (fun p hp' => by have := hp p hp'; omega)
      have hPs' : cnt (P ++ [s]) t = P.length + 1 := by rw [cnt_app]; simp only [cnt, if_pos hst, hP]; omega
      have hIH := ih (P ++ [s]) (by rw [hPs]; exact hL)
      rw [hPs] at hIH
      simp only [List.length_nil, List.length_append, List.length_cons, cnt] at hIH
      have hcast : ((P.length + 1 : Nat) : Int) = (P.length : Int) + 1 := by omega
      rw [hcast, hPs', hsplit, hP, if_pos hst] at hIH
      have hcn := cnt_nonneg l t
      rw [hP, if_pos hst, if_pos (by omega)]
      omega
    · obtain ⟨_, hs, _⟩ := increasing_cons_app hL
      have hz : cnt l t = 0 := cnt_zero (fun x hx => by have := hs x hx; omega)
      have hPl := cnt_le_length P t
      have hPs' : cnt (P ++ [s]) t = cnt P t := by rw [cnt_app]; simp only [cnt, if_neg hst]; omega
      have hIH := ih (P ++ [s]) (by rw [hPs]; exact hL)
      rw [hPs] at hIH
      simp only [List.length_nil, List.length_append, List.length_cons, cnt] at hIH
      have hcast : ((P.length + 1 : Nat) : Int) = (P.length : Int) + 1 := by omega
      rw [hcast, hPs', hsplit, hz, if_neg hst] at hIH
      rw [hz, if_neg hst, if_neg (by omega)]
      have hcn := cnt_nonneg P t
      omega

/-- The counting lemma behind `to_sys(from_sys(t)) == t`: the number of leap
seconds counted at `from_sys(t)` equals the number inserted at or before `t`. -/
theorem utcCount_fromSys {L : List Int} (hL : increasing L = true) (t : Int) :
    utcCount 0 L (t + cnt L t) = cnt L t := by
  have h := utcCount_fromSys_gen L t [] (by simpa using hL)
  simpa [cnt] using h

/-- Whether `u` is during a positive leap second insertion: the instant
`u + 1` is one at which a leap second starts being counted. -/
def inGap (L : List Int) (u : Int) : Bool := decide (utcCount 0 L (u + 1) = utcCount 0 L u + 1)

/-- `from_sys(t)`: `utc_time` with `t.time_since_epoch() + (leap seconds
inserted at or before t)` ([time.clock.utc.members]/3). A leap second whose
insertion instant is exactly `t` is counted as inserted. -/
def fromSys (L : List Int) (t : Int) : Int := t + cnt L t

/-- `to_sys(u)` ([time.clock.utc.members]/2): the `t` with `from_sys(t) == u`
if it exists; when `u` is during a positive leap second insertion, the last
`sys_seconds` value prior to the insertion of that leap second. -/
def toSys (L : List Int) (u : Int) : Int :=
  if inGap L u then u + 1 - utcCount 0 L (u + 1) - 1 else u - utcCount 0 L u

/-- At the utc instant `s + P.length + 1` at which the leap second of `s`
(preceded by `P`) starts being counted, exactly the `P.length + 1` instants of
`P ++ [s]` are counted, and one fewer at the leap second itself. -/
theorem utcCount_leapInstant {P : List Int} {s : Int} {l : List Int} (hp : ∀ p ∈ P, p < s)
    (hs : ∀ x ∈ l, s < x) (v : Int) (hv : v = s + P.length + 1) :
    utcCount 0 (P ++ s :: l) v = P.length + 1 ∧ utcCount 0 (P ++ s :: l) (v - 1) = P.length := by
  have hsplit : ∀ w, utcCount 0 (P ++ s :: l) w
      = utcCount 0 P w + (if s + P.length + 1 ≤ w then 1 else 0) + utcCount (0 + P.length + 1) l w := by
    intro w
    rw [utcCount_app]
    simp only [utcCount, Int.zero_add]
    omega
  have hlow := utcCount_low (r := 0) (L := P) (v := v - 1)
    (fun p hp' => by have := hp p hp'; rw [hv]; omega)
  have hhigh := utcCount_high (r := 0 + P.length + 1) (L := l) (v := v - 1)
    (fun x hx => by have := hs x hx; rw [hv]; omega)
  have hv1 : v - 1 + 1 = v := by omega
  rw [hv1] at hlow hhigh
  rw [hsplit v, hlow.1, hhigh.1, if_pos (by rw [hv]; omega)]
  rw [hsplit (v - 1), hlow.2, hhigh.2, if_neg (by rw [hv]; omega)]
  constructor <;> omega

/-- Characterization of the leap second values: `u` is the leap second of
the instant `s` preceded by `P` in the table iff `u + 1` is the utc instant
from which that leap second is counted. -/
theorem inGap_iff {L : List Int} (u : Int) (inL : increasing L = true) :
    inGap L u = true ↔ ∃ P s l, L = P ++ s :: l ∧ u + 1 = s + P.length + 1 := by
  constructor
  · intro h
    have key : ∀ (L' : List Int) (r : Int), utcCount r L' (u + 1) = utcCount r L' u + 1 →
        ∃ P s l, L' = P ++ s :: l ∧ u + 1 = s + (r + P.length) + 1 := by
      intro L' r
      induction L' generalizing r with
      | nil => intro h; simp [utcCount] at h
      | cons s l ih =>
        intro h
        rw [utcCount, utcCount] at h
        by_cases h1 : s + r + 1 ≤ u
        · rw [if_pos h1, if_pos (by omega)] at h
          obtain ⟨P', x, l', rfl, hq⟩ := ih (r + 1) (by omega)
          refine ⟨s :: P', x, l', ?_, ?_⟩
          · rw [List.cons_append]
          · simp only [List.length_cons]
            omega
        · rw [if_neg h1] at h
          by_cases h2 : s + r + 1 ≤ u + 1
          · exact ⟨[], s, l, rfl, by simp only [List.length_nil]; omega⟩
          · rw [if_neg h2] at h
            obtain ⟨P', x, l', rfl, hq⟩ := ih (r + 1) (by omega)
            refine ⟨s :: P', x, l', ?_, ?_⟩
            · rw [List.cons_append]
            · simp only [List.length_cons]
              omega
    obtain ⟨P, s, l, rfl, hq⟩ := key L 0 (by rw [inGap] at h; exact of_decide_eq_true h)
    exact ⟨P, s, l, rfl, by omega⟩
  · intro h
    obtain ⟨P, s, l, rfl, hq⟩ := h
    obtain ⟨hp, hs, _⟩ := increasing_cons_app inL
    have h1 := utcCount_leapInstant hp hs (u + 1) (by omega)
    have h2 : utcCount 0 (P ++ s :: l) u = P.length := by
      have := h1.2
      rw [show u + 1 - 1 = u from by omega] at this
      exact this
    exact decide_eq_true (by rw [h1.1, h2])

/-- `from_sys(t)` never lands on a leap second: the mapping is into the
non-leap-second values. -/
theorem not_inGap_fromSys {L : List Int} (hL : increasing L = true) (t : Int) :
    inGap L (fromSys L t) = false := by
  rw [inGap, decide_eq_false]
  intro h
  have hin : inGap L (fromSys L t) = true := by rw [inGap, decide_eq_true]; exact h
  obtain ⟨P, s, l, rfl, hq⟩ := (inGap_iff _ hL).1 hin
  obtain ⟨hp, hs, _⟩ := increasing_cons_app hL
  have hq' : t + cnt (P ++ s :: l) t + 1 = s + P.length + 1 := hq
  have hsplit : cnt (P ++ s :: l) t = cnt P t + (if s ≤ t then 1 else 0) + cnt l t := by
    rw [← List.singleton_append, cnt_app, cnt_app]
    simp only [cnt]
    omega
  rw [hsplit] at hq'
  by_cases hst : s ≤ t
  · have hP : cnt P t = P.length := cnt_eq_length (fun p hp' => by have := hp p hp'; omega)
    have hn := cnt_nonneg l t
    rw [hP, if_pos hst] at hq'
    omega
  · have hz : cnt l t = 0 := cnt_zero (fun x hx => by have := hs x hx; omega)
    have hPl := cnt_le_length P t
    rw [hz, if_neg hst] at hq'
    omega

/-- [time.clock.utc.members]/2: `to_sys(from_sys(t)) == t` for every `t`. -/
theorem toSys_fromSys {L : List Int} (hL : increasing L = true) (t : Int) :
    toSys L (fromSys L t) = t := by
  rw [toSys, not_inGap_fromSys hL t]
  simp only [Bool.false_eq_true, if_false, fromSys, utcCount_fromSys hL, Int.add_zero]
  omega

/-- `from_sys(to_sys(u)) == u` for a `u` in the image of `from_sys`. -/
theorem fromSys_toSys {L : List Int} (hL : increasing L = true) {u : Int}
    (hex : ∃ t, u = fromSys L t) : fromSys L (toSys L u) = u := by
  obtain ⟨t, rfl⟩ := hex
  rw [toSys_fromSys hL]

/-- A leap second value of `utc_seconds` is mapped to the last `sys_seconds`
value before its insertion instant ([time.clock.utc.members]/2). -/
theorem toSys_gap {L : List Int} (inL : increasing L = true) {u : Int} (h : inGap L u = true) :
    ∃ s, s ∈ L ∧ toSys L u = s - 1 := by
  obtain ⟨P, s, l, hL, hq⟩ := (inGap_iff u inL).1 (of_decide_eq_true h)
  obtain ⟨hp, hs, _⟩ := increasing_cons_app (hL ▸ inL)
  have h1 := utcCount_leapInstant hp hs (u + 1) (by omega)
  subst hL
  refine ⟨s, List.mem_append_right _ List.mem_cons_self, ?_⟩
  rw [toSys, if_pos (by rw [inGap] at h; exact of_decide_eq_true h), h1.1]
  omega

/-- `leap_second_info` ([time.clock.utc.nonmembers]/2). -/
structure LeapSecondInfo where
  /-- `is`: `ut` is within a positive leap second insertion. -/
  is : Bool
  /-- `elapsed`: the sum of leap seconds between 1970-01-01 and `ut`, including
  the leap second `ut` is in. -/
  elapsed : Int

/-- `get_leap_second_info(ut)`. -/
def getLeapSecondInfo (L : List Int) (u : Int) : LeapSecondInfo :=
  ⟨inGap L u, utcCount 0 L u + (if inGap L u then 1 else 0)⟩

/-- For `u = from_sys(t)`, `elapsed` is the number of leap seconds inserted at
or before `t`, i.e. `u.time_since_epoch() - t.time_since_epoch()`
([time.clock.utc.members]/3 example). -/
theorem getLeapSecondInfo_fromSys {L : List Int} (hL : increasing L = true) (t : Int) :
    getLeapSecondInfo L (fromSys L t) = ⟨false, cnt L t⟩ := by
  have hg := not_inGap_fromSys hL t
  rw [getLeapSecondInfo, hg]
  simp only [Bool.false_eq_true, if_false, fromSys, utcCount_fromSys hL, Int.add_zero]

/-- For a leap second value, `is` is `true` and `elapsed` includes that leap
second. -/
theorem getLeapSecondInfo_gap {L : List Int} (hL : increasing L = true) {u : Int}
    (h : inGap L u = true) {P s l} (hLs : L = P ++ s :: l) (hq : u + 1 = s + P.length + 1) :
    getLeapSecondInfo L u = ⟨true, P.length + 1⟩ := by
  obtain ⟨hp, hs, _⟩ := increasing_cons_app (hLs ▸ hL)
  have h1 := utcCount_leapInstant hp hs (u + 1) (by omega)
  subst hLs
  have h2 : utcCount 0 (P ++ s :: l) u = P.length := by
    have := h1.2
    rw [show u + 1 - 1 = u from by omega] at this
    exact this
  rw [getLeapSecondInfo, h, if_pos rfl, h2]

end CppStd.Time.Part02
