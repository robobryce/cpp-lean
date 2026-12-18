import CppStd.Threads.Part01.Common

/-!
# [thread.req.timing] Timing specifications

Timeouts are modeled as a number of ticks (a `chrono::duration` value,
[thread.duration], with its period fixed by the clock) or a clock time
point ([thread.point]). The formulas of [thread.req.timing]/3-4 that give
the real-time duration of a timeout are executable, as are the rules that
propagate timeout-related exceptions ([thread.req.timing]/8).
-/

namespace CppStd.Threads.Part01

/-! ## Clocks, durations and time points ([time.clock.req], [time.duration], [time.point]) -/

/-- Minimal model of a clock ([time.clock.req]): an identity, whether it is
steady, and `now()`, which may throw. -/
structure Clock where
  id : Nat
  isSteady : Bool
  now : Unit → OutcomeS Unit Int
  deriving Inhabited

/-- Minimal model of a `chrono::duration<Rep, Period>` value: a count of
periods. -/
structure Duration where
  rep : Int
  /-- Numerator and (positive) denominator of the period. -/
  periodNum : Int
  periodDen : Nat
  periodPos : 0 < periodDen
  deriving Repr

/-- Minimal model of a `chrono::time_point<Clock, Duration>` value: an
offset from the clock's epoch. -/
structure TimePoint where
  clock : Clock
  offset : Duration

/-- [thread.req.timing]/1: a timeout is specified either as a duration or as
a time point. -/
inductive Timeout where
  /-- Relative timeout: a duration argument `Dt`. -/
  | rel (dt : Int)
  /-- Absolute timeout: a clock time point argument `Ct` of clock `c`. -/
  | abs (c : Clock) (ct : Int)

/-! ## Relative timeouts ([thread.req.timing]/3) -/

/-- [thread.req.timing]/3: functions whose names end in `_for` produce
relative timeouts; given a duration argument `Dt`, the real-time duration of
the timeout is `Dt + Di + Dm` (`Di` the "quality of implementation" delay,
`Dm` the "quality of management" delay). -/
def relativeTimeout (dt di dm : Int) : Int := dt + di + dm

/-- [thread.req.timing]/3: implementations should use a steady clock to
measure time for `_for` functions. -/
def forUsesSteadyClock (uses : Timeout → Clock) : Recommendation :=
  ⟨∀ dt, (uses (.rel dt)).isSteady = true⟩

/-! ## Absolute timeouts ([thread.req.timing]/4) -/

/-- What happens to the clock during an `_until` wait: no adjustment, or an
adjustment to the clock time `Ca` ([thread.req.timing]/4). -/
inductive ClockAdjustment where
  | none
  | adjustedTo (ca : Int)
  deriving Repr, DecidableEq

/-- [thread.req.timing]/4: given a clock time point argument `Ct`, the clock
time point of the return from the timeout is `Ct + Di + Dm` when the clock is
not adjusted during the timeout. -/
def untilWakeTime (ct di dm : Int) : ClockAdjustment → Int
  | .none => ct + di + dm
  | .adjustedTo ca => if ca > ct then ca + di + dm else ct + di + dm

theorem untilWakeTime_none (ct di dm : Int) : untilWakeTime ct di dm .none = ct + di + dm := rfl

/-- [thread.req.timing]/4: if the clock is adjusted backwards or not past
`Ct` (`Ca ≤ Ct`), the waiting function should not time out until
`Clock::now()` returns a time `Cn ≥ Ct`, i.e., it wakes at `Ct + Di + Dm`. -/
theorem untilWakeTime_notForward (ct di dm ca : Int) (h : ca ≤ ct) :
    untilWakeTime ct di dm (.adjustedTo ca) = untilWakeTime ct di dm .none := by
  simp [untilWakeTime, Int.not_lt.mpr h]

/-- [thread.req.timing]/4: if the clock is adjusted to `Ca > Ct`, the timeout
is already satisfied and the waiting function should wake as soon as
possible, i.e., at `Ca + Di + Dm`. -/
theorem untilWakeTime_forward (ct di dm ca : Int) (h : ct < ca) :
    untilWakeTime ct di dm (.adjustedTo ca) = ca + di + dm := by
  simp [untilWakeTime, h]

/-- The window in which an implementation may return from an `_until`
timeout: from the time specified in [thread.req.timing]/4 to the time it
would return from a steady-clock relative timeout on the difference between
`Ct` and the time point `Ccall` of the call, i.e., `Ct + Di + Dm`. -/
structure ReturnWindow where
  lower : Int
  upper : Int
  deriving Repr, DecidableEq

/-- [thread.req.timing]/4: "An implementation returns from such a timeout at
any point from the time specified above to the time it would return from a
steady-clock relative timeout on the difference between `Ct` and the time
point of the call". -/
def untilReturnWindow (ct ccall : Int) (di dm : Int) (adj : ClockAdjustment) : ReturnWindow :=
  ⟨untilWakeTime ct di dm adj, relativeTimeout (ct - ccall) di dm + ccall⟩

theorem untilReturnWindow_upper (ct ccall di dm : Int) (adj : ClockAdjustment) :
    (untilReturnWindow ct ccall di dm adj).upper = ct + di + dm := by
  simp [untilReturnWindow, relativeTimeout]; omega

/-- An implementation returns from an `_until` timeout at time `t` (clock
time) conforms to [thread.req.timing]/4 if `t` lies in the return window. -/
def ReturnsIn (w : ReturnWindow) (t : Int) : Prop := w.lower ≤ t ∧ t ≤ w.upper

/-- [thread.req.timing]/4: when the clock is not adjusted forwards, the
return window is a single instant `Ct + Di + Dm`. -/
theorem untilReturnWindow_singleton (ct ccall di dm ca : Int)
    (h : ca ≤ ct) :
    untilReturnWindow ct ccall di dm (.adjustedTo ca) = untilReturnWindow ct ccall di dm .none := by
  simp [untilReturnWindow, untilWakeTime_notForward ct di dm ca h]

/-- [thread.req.timing]/4: with non-negative delays, a wake-up time computed
by the rule is never earlier than the time point argument `Ct`. -/
theorem untilWakeTime_ge (ct di dm : Int) (adj : ClockAdjustment)
    (h : 0 ≤ di ∧ 0 ≤ dm) : ct ≤ untilWakeTime ct di dm adj := by
  cases adj with
  | none => simp [untilWakeTime]; omega
  | adjustedTo ca =>
    by_cases hca : ca ≤ ct
    · rw [untilWakeTime_notForward ct di dm ca hca, untilWakeTime_none]; omega
    · rw [untilWakeTime_forward ct di dm ca (Int.not_le.mp hca)]; omega

/-! ## Quality of implementation ([thread.req.timing]/2, /4 recommended) -/

/-- The delays of [thread.req.timing]/2: `Di` ("quality of implementation"
delay) and `Dm` ("quality of management" delay). Ideally `Di` is zero and
shorter delays are better in all cases. -/
structure TimingDelays where
  di : Int
  dm : Int
  /-- Delays are durations: not negative. -/
  nonneg : 0 ≤ di ∧ 0 ≤ dm

/-- [thread.req.timing]/4 recommended: implementations should decrease the
duration of the wait when the clock is adjusted forwards. `ret` gives the
real time instant at which an `_until` wait returns, given the adjustment. -/
def forwardAdjustmentRecommendation (ret : ClockAdjustment → Int) : Recommendation :=
  ⟨∀ ca ct, ct < ca → ret (.adjustedTo ca) ≤ ret .none⟩

/-! ## Native resolution ([thread.req.timing]/6) -/

/-- [thread.req.timing]/6: the resolutions (in ticks per unit) provided by
an implementation; at least one is provided. -/
structure Resolutions where
  provided : List Nat
  nonempty : provided ≠ []
  deriving Repr

/-- [thread.req.timing]/6: the finest resolution provided by an
implementation is called the *native resolution*; it is the smallest tick
duration, i.e., the largest number of ticks per unit among the provided
resolutions. -/
def nativeResolution (rs : List Nat) : Nat := List.foldr max 0 rs

theorem nativeResolution_nil : nativeResolution [] = 0 := rfl

/-- Every provided resolution is at most the native resolution. -/
theorem nativeResolution_ge (rs : List Nat) (r : Nat) (h : r ∈ rs) : r ≤ nativeResolution rs := by
  induction rs with
  | nil => cases h
  | cons a l ih =>
    simp only [nativeResolution, List.foldr_cons]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- [thread.req.timing]/6: the native resolution is itself one of the
resolutions provided by the implementation. -/
theorem nativeResolution_mem (rs : List Nat) (h : rs ≠ []) : nativeResolution rs ∈ rs := by
  induction rs with
  | nil => exact absurd rfl h
  | cons a l ih =>
    change max a (nativeResolution l) ∈ a :: l
    by_cases hr : nativeResolution l ≤ a
    · rw [Nat.max_eq_left hr]; exact List.mem_cons_self ..
    · rw [Nat.max_eq_right (Nat.le_of_not_le hr)]
      cases l with
      | nil => rw [nativeResolution_nil] at hr; omega
      | cons _ _ => exact List.mem_cons_of_mem _ (ih (List.cons_ne_nil _ _))

/-! ## Trivial clocks ([thread.req.timing]/7) -/

/-- [thread.req.timing]/7: implementation-provided clocks used for the
timing functions meet the `TrivialClock` requirements ([time.clock.req]);
in particular `now()` is `noexcept`: it never throws. -/
def TrivialClock (c : Clock) : Prop := ∀ _ : Unit, ∃ v, c.now () = OutcomeS.returns () v

/-- [thread.req.timing]/7: the implementation-provided clocks used by the
functions of this Clause. -/
structure TimingImplementation where
  /-- Clocks supplied by the implementation for `_until` functions. -/
  clocks : List Clock
  /-- Each of them meets the `TrivialClock` requirements. -/
  clocksTrivial : ∀ c ∈ clocks, TrivialClock c
  /-- Resolutions provided ([thread.req.timing]/6). -/
  resolutions : Resolutions
  /-- Real time instant of return from an `_until` wait. -/
  ret : ClockAdjustment → Int

/-! ## Timeout-related exceptions ([thread.req.timing]/8) -/

/-- Evaluation of the clock, time point and duration operations that a
function performs on its timeout argument, in order. -/
abbrev TimeoutOps := List (OutcomeS Unit Int)

/-- The values produced by the timeout operations, or the first exception
thrown by one of them. -/
def collectTimeoutOps : TimeoutOps → OutcomeS Unit (List Int)
  | [] => OutcomeS.returns () []
  | .throws _ e :: _ => .throws () e
  | .ok _ v :: rest => (collectTimeoutOps rest).map (fun vs => v :: vs)

theorem collectTimeoutOps_cons_throws (e : Exception) (rest : TimeoutOps) :
    collectTimeoutOps (.throws () e :: rest) = .throws () e := rfl



theorem collectTimeoutOps_throws (ops : TimeoutOps) (e : Exception)
    (h : OutcomeS.throws () e ∈ ops) : ∃ e', collectTimeoutOps ops = OutcomeS.throws () e' := by
  induction ops with
  | nil => cases h
  | cons o rest ih =>
    cases o with
    | throws => exact ⟨_, rfl⟩
    | ok _ _ =>
      cases h with
      | tail _ h' =>
        obtain ⟨e', he'⟩ := ih h'
        exact ⟨e', by simp only [collectTimeoutOps, he', OutcomeS.map_throws]⟩

theorem collectTimeoutOps_ok (ops : TimeoutOps)
    (h : ∀ o ∈ ops, ∃ v, o = OutcomeS.returns () v) :
    ∃ vs, collectTimeoutOps ops = OutcomeS.returns () vs := by
  induction ops with
  | nil => exact ⟨[], rfl⟩
  | cons o rest ih =>
    obtain ⟨v, hv⟩ := h _ (List.mem_cons_self ..)
    obtain ⟨vs, hv1⟩ := ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    exact ⟨v :: vs, by simp only [collectTimeoutOps, hv, hv1, OutcomeS.returns, OutcomeS.map_ok]⟩

/-- [thread.req.timing]/8: a function that takes an argument which specifies
a timeout will throw if, during its execution, a clock, time point or time
duration throws an exception ("timeout-related exceptions"). `body` is the
function's computation once the timeout argument has been evaluated. -/
def runTimed (ops : TimeoutOps) (body : List Int → OutcomeS Unit α) : OutcomeS Unit α :=
  match collectTimeoutOps ops with
  | .throws _ e => .throws () e
  | .ok _ vs => body vs

theorem runTimed_throws (ops : TimeoutOps) (body : List Int → OutcomeS Unit α)
    (e : Exception) (h : OutcomeS.throws () e ∈ ops) :
    ∃ e', runTimed ops body = OutcomeS.throws () e' := by
  obtain ⟨e', he'⟩ := collectTimeoutOps_throws ops e h
  exact ⟨e', by simp only [runTimed, he']⟩

theorem runTimed_ok (ops : TimeoutOps) (body : List Int → OutcomeS Unit α)
    (h : ∀ o ∈ ops, ∃ v, o = OutcomeS.returns () v) :
    ∃ vs, runTimed ops body = body vs := by
  obtain ⟨vs, hv1⟩ := collectTimeoutOps_ok ops h
  exact ⟨vs, by simp only [runTimed, hv1, OutcomeS.returns]⟩

/-- [thread.req.timing]/8 note: instantiations of clock, time point and
duration types supplied by the implementation as specified in [time.clock]
do not throw exceptions; this is the `TrivialClock` requirement of /7. -/
theorem implClocksDoNotThrow (I : TimingImplementation) (c : Clock) (h : c ∈ I.clocks) :
    TrivialClock c := I.clocksTrivial c h

end CppStd.Threads.Part01
