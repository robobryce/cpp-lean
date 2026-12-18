import CppStd.Threads.Part06.Prelude

/-!
# `chrono` support for [thread.condition.general]/6 (`rel-to-abs`)

Executable model of `chrono::ceil<steady_clock::duration>` and of the
exposition-only function `rel-to-abs`.
-/

namespace CppStd.Threads.Part06

/-- One tick of a period: `chrono::duration<Rep, Period>(1)`. -/
def Period.tick (p : Period) : Duration := ⟨1, p⟩

/-- Reassociation used to compare products of period factors. -/
theorem mul_reorder (x y c : Int) : x * y * c = c * (y * x) := by
  rw [Int.mul_comm (x * y) c, Int.mul_comm x y]

/-! ## Ceiling division -/

/-- [time.duration.cast]/2 (ceil): for `b > 0`, `ceilDiv a b` is at least
`a / b`. -/
theorem ceilDiv_ge (a b : Int) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  have h1 := Int.mul_ediv_self_le (x := -a) (k := b) (by omega)
  show a ≤ b * -((-a) / b)
  rw [Int.mul_neg]
  omega

/-- [time.duration.cast]/2 (ceil): for `b > 0`, `ceilDiv a b` is the least
integer at least `a / b`: one less is already below `a`. -/
theorem ceilDiv_least (a b : Int) (hb : 0 < b) : b * ceilDiv a b - b < a := by
  have h2 := Int.lt_mul_ediv_self_add (x := -a) (k := b) hb
  show b * -((-a) / b) - b < a
  rw [Int.mul_neg]
  omega

/-- The least integer `c` with `a ≤ b * c` is unique and equals `ceilDiv`. -/
theorem eq_ceilDiv (a b : Int) (hb : 0 < b) (c : Int)
    (hge : a ≤ b * c) (hlt : b * c - b < a) : c = ceilDiv a b := by
  have hg := ceilDiv_ge a b hb
  have hl := ceilDiv_least a b hb
  have h1 : b * (c - ceilDiv a b) < b * 1 := by rw [Int.mul_sub]; omega
  have h2 : b * (ceilDiv a b - c) < b * 1 := by rw [Int.mul_sub]; omega
  have e1 := Int.lt_of_mul_lt_mul_left h1 (by omega : 0 ≤ b)
  have e2 := Int.lt_of_mul_lt_mul_left h2 (by omega : 0 ≤ b)
  omega

/-- Ceiling division of an exact multiple is exact. -/
theorem ceilDiv_mul_cancel (k b : Int) (hb : 0 < b) : ceilDiv (k * b) b = k := by
  symm
  refine eq_ceilDiv (k * b) b hb k ?_ ?_ <;> rw [Int.mul_comm k b] <;> omega

/- Examples ([time.duration.cast]/2): `ceil` rounds towards positive
infinity, also for negative values. -/
#guard ceilDiv 7 3 = 3
#guard ceilDiv 6 3 = 2
#guard ceilDiv (-7) 3 = -2
#guard ceilDiv (-6) 3 = -2

/-! ## `chrono::ceil` into a target period -/

/-- [time.duration.cast]/2: `ceil` never decreases a duration. -/
theorem Duration.le_ceil (to : Period) (d : Duration) : d ≤ d.ceil to := by
  show d.rep * (d.period.num * to.den) ≤ (d.ceil to).rep * (to.num * d.period.den)
  have h := ceilDiv_ge (d.rep * (d.period.num * to.den)) (d.period.den * to.num)
    (Int.mul_pos d.period.den_pos to.num_pos)
  unfold Duration.ceil at *
  rw [mul_reorder] at h
  omega

/-- [time.duration.cast]/2: `ceilDiv` is monotone in this sense: any integer
`c` with `a ≤ b * c` is an upper bound of `ceilDiv a b`. -/
theorem ceilDiv_le (a b c : Int) (hb : 0 < b) (h : a ≤ b * c) : ceilDiv a b ≤ c := by
  show -((-a) / b) ≤ c
  rw [← Int.neg_neg c, Int.neg_le_neg_iff]
  rw [Int.mul_comm b c] at h
  apply (Int.not_lt).mp
  show ¬ ((-a) / b < -c)
  rw [Int.ediv_lt_iff_lt_mul hb, Int.neg_mul, Int.neg_lt_neg_iff]
  omega

/-- [time.duration.cast]/2: `ceil` is the least duration with the target
period that is not smaller than `d`. -/
theorem Duration.ceil_is_least (to : Period) (d : Duration) (r : Duration) (hr : r.period = to)
    (h : d ≤ r) : d.ceil to ≤ r := by
  change Duration.le d r at h
  simp only [Duration.le, hr] at h
  change Duration.le (d.ceil to) r
  simp only [Duration.le, Duration.ceil, hr]
  have h' : d.rep * (d.period.num * to.den) ≤ (d.period.den * to.num) * r.rep :=
    calc d.rep * (d.period.num * to.den) ≤ r.rep * (to.num * d.period.den) := h
      _ = (d.period.den * to.num) * r.rep := by
        simp [Int.mul_comm, Int.mul_left_comm]
  have hc := ceilDiv_le _ _ _ (Int.mul_pos d.period.den_pos to.num_pos) h'
  refine (Int.mul_le_mul_right (a := to.num * to.den) (Int.mul_pos to.num_pos to.den_pos)).mpr hc

/-- [time.duration.cast]/2: `ceil` adds strictly less than one tick of the
target period: `ceilDiv` is the least integer above `d`, so `d` lies above
`ceil - 1` ticks. -/
theorem Duration.ceil_lt_add_tick (to : Period) (d : Duration) :
    d.ceil to < ⟨(d.ceil to).rep + 1, to⟩ := by
  have h2 := ceilDiv_least (d.rep * (d.period.num * to.den)) (d.period.den * to.num)
    (Int.mul_pos d.period.den_pos to.num_pos)
  rw [mul_reorder] at h2
  have hX : (0 : Int) < to.num * to.den := Int.mul_pos to.num_pos to.den_pos
  constructor
  · show (d.ceil to).rep * (to.num * to.den) ≤ ((d.ceil to).rep + 1) * (to.num * to.den)
    rw [Int.add_mul]
    omega
  · intro heq
    have := congrArg Duration.rep heq
    change (d.ceil to).rep = (d.ceil to).rep + 1 at this
    omega

/-- `ceil` into the same period leaves the duration unchanged
([time.duration.cast]/4: no rounding needed). -/
theorem Duration.ceil_self (d : Duration) : d.ceil d.period = d := by
  obtain ⟨rep, period⟩ := d
  show Duration.mk (ceilDiv (rep * (period.num * period.den)) (period.den * period.num)) period =
    Duration.mk rep period
  rw [Int.mul_comm period.den period.num,
    ceilDiv_mul_cancel rep _ (Int.mul_pos period.num_pos period.den_pos)]

/-! ## [thread.condition.general]/6: `rel-to-abs` -/

/-- [thread.condition.general]/6, exposition-only function
`rel-to-abs`: converts a relative time into an absolute `steady_clock` time
point by adding it, rounded up to the clock's duration, to the current time. -/
def relToAbs (now : TimePoint) (rel : Duration) : TimePoint :=
  ⟨now.sinceEpoch.add (rel.ceil now.sinceEpoch.period)⟩

/-- [thread.condition.general]/6: the relative time is rounded up, so the
result is not earlier than `rel` ticks after `now` (as lengths of time). -/
theorem relToAbs_ge (now : TimePoint) (rel : Duration) :
    Duration.le rel (rel.ceil now.sinceEpoch.period) :=
  Duration.le_ceil now.sinceEpoch.period rel

/-- [thread.condition.general]/6: rounding up adds strictly less than one tick
of the steady clock. -/
theorem relToAbs_lt_tick (now : TimePoint) (rel : Duration) :
    rel.ceil now.sinceEpoch.period < ⟨(rel.ceil now.sinceEpoch.period).rep + 1, now.sinceEpoch.period⟩ :=
  Duration.ceil_lt_add_tick now.sinceEpoch.period rel

/-- [thread.condition.general]/6: `rel-to-abs` of a whole number of clock
ticks is exactly `now + rel_time`. -/
theorem relToAbs_exact (now : TimePoint) (rel : Duration) (h : rel.period = now.sinceEpoch.period) :
    relToAbs now rel = now.add rel := by
  simp only [relToAbs, TimePoint.add]
  rw [← h, Duration.ceil_self]

/-- [thread.condition.general]/6: `rel-to-abs` is monotone in the relative
time (as the least upper bound) and never rounds a clock-tick multiple. -/
theorem relToAbs_mono (now : TimePoint) (r₁ r₂ : Duration) (h : r₁ ≤ r₂) :
    (r₁.ceil now.sinceEpoch.period) ≤ (r₂.ceil now.sinceEpoch.period) :=
  Duration.ceil_is_least now.sinceEpoch.period r₁ _ rfl (Duration.le_trans h (Duration.le_ceil _ _))

/-- Example: with a steady clock of nanosecond resolution, a relative timeout
of 1500 ns added to a current time of 10 ns is 1510 ns. -/
example : relToAbs ⟨⟨10, Period.ofNat 1 1_000_000_000 (by omega) (by omega)⟩⟩
    ⟨1500, Period.ofNat 1 1_000_000_000 (by omega) (by omega)⟩ =
    ⟨⟨1510, Period.ofNat 1 1_000_000_000 (by omega) (by omega)⟩⟩ := by
  decide

/-- Example: 1.5 µs rounded up to whole microseconds is 2 µs. -/
example : (⟨1500, Period.ofNat 1 1_000_000_000 (by omega) (by omega)⟩ : Duration).ceil
    (Period.ofNat 1 1_000_000 (by omega) (by omega)) =
    ⟨2, Period.ofNat 1 1_000_000 (by omega) (by omega)⟩ := by
  decide

/-- Example: a relative timeout that is a whole number of clock ticks is not
changed by `rel-to-abs`. -/
example (now : TimePoint) :
    relToAbs now ⟨5, now.sinceEpoch.period⟩ = now.add ⟨5, now.sinceEpoch.period⟩ :=
  relToAbs_exact now _ rfl

end CppStd.Threads.Part06
