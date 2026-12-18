import CppStd.Core
import CppStd.Time.Part01.Duration

/-!
# [time.clock.req] — `Clock` requirements

`time_point` is specified in [time.point], outside this unit; the minimal
local definition below carries what the `Clock` requirements need.
-/

namespace CppStd.Time.Part01

/-! ### Minimal `time_point` ([time.point]) -/

/-- `chrono::time_point<Clock, Duration>` ([time.point.general]/1): a
`duration` since the clock's epoch. `clockId` identifies the `Clock`
template argument. -/
structure TimePoint (clockId : Nat) (R : Type) (P : Ratio) where
  /-- `d_`: the duration since the epoch ([time.point.general]). -/
  duration : Duration R P

/-- `time_point::clock`: the clock of a `time_point` type. -/
def TimePoint.clock (_tp : TimePoint clockId R P) : Nat := clockId

/-- `time_point::min()`, `zero()` and `max()` are the time points holding
`Duration::min()`, `zero()` and `max()` ([time.point.special]). -/
def TimePoint.min (R : Type) [Arith R] (DV : DurationValues R) : TimePoint clockId R P :=
  ⟨Duration.min DV⟩

/-- `time_point::zero()`. -/
def TimePoint.zero (R : Type) [Arith R] (DV : DurationValues R) : TimePoint clockId R P :=
  ⟨Duration.zero DV⟩

/-- `time_point::max()`. -/
def TimePoint.max (R : Type) [Arith R] (DV : DurationValues R) : TimePoint clockId R P :=
  ⟨Duration.max DV⟩

/-! ### The `Clock` bundle -/

/-- [time.clock.req]/1: a clock is a bundle consisting of a `duration`, a
`time_point`, and a function `now()` to get the current `time_point`; the
origin of the clock's `time_point` is the clock's *epoch*. -/
structure Clock where
  /-- Identity of the clock type. -/
  id : Nat
  /-- The epoch: the origin of the clock's `time_point`s. -/
  epoch : Nat
  /-- `C::rep`. -/
  rep : Type
  /-- `C::rep` is an arithmetic type or a class emulating one (Table [time.clock]). -/
  repArith : Arith rep
  /-- `duration_values<C::rep>`, used for `time_point::max()`. -/
  repValues : DurationValues rep
  /-- `C::period`. -/
  period : Ratio
  /-- `C::is_steady`. -/
  isSteady : Bool
  /-- The clock type of `C::time_point`: `time_point<C1>` (own id) or
  `time_point<C2, C1::duration>` (another id with the same epoch). -/
  timePointClockId : Nat
  /-- `C::now()`: the `i`th call in the order in which calls happen
  ([intro.multithread]) returns the current `time_point`. -/
  now : Nat → TimePoint timePointClockId rep period
  /-- The physical duration of one tick at the `i`th observation, in seconds;
  `now()` measures time by counting ticks of this length. -/
  tickSeconds : Nat → Ratio

/-- The environment of clock types named by a program: `clock i` is the clock
type with id `i`. -/
structure ClockEnv where
  /-- Look up a clock type by id. -/
  clock : Nat → Clock
  /-- The lookup is consistent: `clock i` has id `i`. -/
  valid : ∀ i, (clock i).id = i

/-- `C::duration` is `chrono::duration<C::rep, C::period>` (Table [time.clock]). -/
def Clock.durationType (C : Clock) : Type := Duration C.rep C.period

/-- `C::time_point` is `chrono::time_point<C2, C::duration>` where `C2` is
`C.timePointClockId` (Table [time.clock]). -/
def Clock.timePointType (C : Clock) : Type := TimePoint C.timePointClockId C.rep C.period

/-- `time_point<Clock, Duration>::max()` for the clock's own time point type. -/
def Clock.timePointMax (C : Clock) : TimePoint C.timePointClockId C.rep C.period :=
  letI : Arith C.rep := C.repArith
  TimePoint.max (R := C.rep) (clockId := C.timePointClockId) (P := C.period) C.repValues

/-- `rep_ <= rep_` in the clock's representation. -/
def Clock.le (C : Clock) (a b : C.rep) : Prop := @Arith.le C.rep C.repArith a b

/-- `rep_ < rep_` in the clock's representation. -/
def Clock.lt (C : Clock) (a b : C.rep) : Prop := @Arith.lt C.rep C.repArith a b

/-! ### Table [time.clock]: rows and their operational semantics -/

/-- The expressions of Table [time.clock]. -/
inductive ClockReqExpression where
  /-- `C1::rep`. -/
  | rep
  /-- `C1::period`. -/
  | period
  /-- `C1::duration`. -/
  | duration
  /-- `C1::time_point`. -/
  | time_point
  /-- `C1::is_steady`. -/
  | is_steady
  /-- `C1::now()`. -/
  | now
  deriving Repr, DecidableEq, Inhabited

/-- [time.clock.req]/2: `t1` and `t2` are values returned by `C1::now()` where
the call returning `t1` happens before the call returning `t2` (here: `i ≤ j`)
and both calls occur before `C1::time_point::max()`. -/
def Clock.BeforeMax (C : Clock) (i : Nat) : Prop :=
  Clock.lt C (C.now i).duration.rep (Clock.timePointMax C).duration.rep

/-- [time.clock.req]/2 note: because both calls occur before `max()`, `C1`
did not wrap around between `t1` and `t2`: a value before the maximum cannot
overflow when compared with a later value. -/
def Clock.NoWrap (C : Clock) (i j : Nat) : Prop :=
  Clock.BeforeMax C i → Clock.BeforeMax C j →
    Clock.le C (C.now i).duration.rep (C.now j).duration.rep ∨
    Clock.lt C (C.now j).duration.rep (C.now i).duration.rep

/-- `t1 <= t2` is always `true` for calls `i ≤ j` before `max()`. -/
def Clock.Monotonic (C : Clock) : Prop :=
  ∀ i j, i ≤ j → Clock.BeforeMax C i → Clock.BeforeMax C j →
    Clock.le C (C.now i).duration.rep (C.now j).duration.rep

/-- The time between clock ticks is constant. -/
def Clock.ConstantTick (C : Clock) : Prop :=
  ∀ i j, C.tickSeconds i = C.tickSeconds j

/-- `C1::is_steady` is `true` iff `t1 <= t2` is always `true` and the time
between clock ticks is constant (Table [time.clock]). -/
def Clock.IsSteadySpec (C : Clock) : Prop :=
  C.isSteady = true ↔ (Clock.Monotonic C ∧ Clock.ConstantTick C)

/-- [time.clock.req]/4: `C1` and `C2` (the clock of `C1::time_point`) shall
refer to the same epoch. -/
def Clock.SameEpochAsTimePointClock (env : ClockEnv) (C : Clock) : Prop :=
  (env.clock C.timePointClockId).epoch = C.epoch

/-- The operational semantics of each row of Table [time.clock] for a clock
`C` in environment `env`. -/
def ClockReqRowSemantics (env : ClockEnv) (C : Clock) : ClockReqExpression → Prop
  | .rep => Nonempty (Arith C.rep)
  | .period => C.period.IsPeriod
  | .duration => C.durationType = Duration C.rep C.period
  | .time_point => C.SameEpochAsTimePointClock env
  | .is_steady => C.IsSteadySpec
  | .now => ∀ i, (C.now i).clock = C.timePointClockId

/-- Table [time.clock]: `Clock` requirements, as data (expression, return type,
row number). -/
def clockReqTable : List (ClockReqExpression × String) :=
  [(.rep, "An arithmetic type or a class emulating an arithmetic type"),
   (.period, "a specialization of ratio"),
   (.duration, "chrono::duration<C1::rep, C1::period>"),
   (.time_point, "chrono::time_point<C1> or chrono::time_point<C2, C1::duration>"),
   (.is_steady, "const bool"),
   (.now, "C1::time_point")]

/-- Every row of the table is in the data, in order. -/
example : clockReqTable.map Prod.fst = [ClockReqExpression.rep, .period, .duration, .time_point, .is_steady, .now] :=
  rfl

/-- A clock `C` meets the `Clock` requirements (Table [time.clock]) in `env`
iff every row's operational semantics holds. -/
def Clock.MeetsRequirements (env : ClockEnv) (C : Clock) : Prop :=
  ∀ row ∈ clockReqTable.map Prod.fst, ClockReqRowSemantics env C row

theorem Clock.meets_iff (env : ClockEnv) (C : Clock) :
    C.MeetsRequirements env ↔
      Nonempty (Arith C.rep) ∧ C.period.IsPeriod ∧ C.durationType = Duration C.rep C.period ∧
      C.SameEpochAsTimePointClock env ∧ C.IsSteadySpec ∧
      ∀ i, (C.now i).clock = C.timePointClockId := by
  simp [Clock.MeetsRequirements, clockReqTable, ClockReqRowSemantics]

/-- The `rep` and `now` rows hold by construction for every `Clock` bundle:
`repArith` is an `Arith` instance and `now()` returns a `time_point` of the
clock's own time point type. -/
theorem Clock.rep_and_now_rows (env : ClockEnv) (C : Clock) :
    ClockReqRowSemantics env C .rep ∧ ClockReqRowSemantics env C .now := by
  simp [ClockReqRowSemantics]
  exact ⟨⟨C.repArith⟩, fun i => rfl⟩

/-- A steady clock is monotonic on values before `max()`. -/
theorem Clock.monotonic_of_steady {env : ClockEnv} {C : Clock}
    (h : C.MeetsRequirements env) (hs : C.isSteady = true) : Clock.Monotonic C :=
  (((Clock.meets_iff env C).mp h).2.2.2.2.1.mp hs).1

/-- A steady clock has constant ticks. -/
theorem Clock.constantTick_of_steady {env : ClockEnv} {C : Clock}
    (h : C.MeetsRequirements env) (hs : C.isSteady = true) : Clock.ConstantTick C :=
  (((Clock.meets_iff env C).mp h).2.2.2.2.1.mp hs).2

/-- A clock that is monotonic with constant ticks must report
`is_steady == true`. -/
theorem Clock.isSteady_of_spec {env : ClockEnv} {C : Clock}
    (h : C.MeetsRequirements env) (hm : Clock.Monotonic C) (ht : Clock.ConstantTick C) :
    C.isSteady = true :=
  ((Clock.meets_iff env C).mp h).2.2.2.2.1.mpr ⟨hm, ht⟩

/-- [time.clock.req]/3 note: the relative difference between the durations a
clock reports and the SI definition measures the quality of implementation;
it is the difference between `tickSeconds` and `period`. -/
def Clock.accuracyError (C : Clock) (i : Nat) : Ratio :=
  (C.tickSeconds i).div C.period

/-! ### `TrivialClock` [time.clock.req]/4 -/

/-- The C++ named requirements referenced by [time.clock.req]/4, over a
universe of types: `EqualityComparable` ([cpp17.equalitycomparable]),
`LessThanComparable` ([cpp17.lessthancomparable]), `Swappable`
([swappable.requirements]), the requirements of numeric types
([numeric.requirements]) with the note that operations do not throw, and the
requirement that `TC::now()` does not throw. -/
structure TypeReqs where
  /-- `EqualityComparable`. -/
  EqualityComparable : Type → Prop
  /-- `LessThanComparable`. -/
  LessThanComparable : Type → Prop
  /-- `Swappable`. -/
  Swappable : Type → Prop
  /-- Meets the numeric type requirements and operations do not throw. -/
  NumericNoThrow : Type → Prop
  /-- `TC::now()` does not throw exceptions. -/
  NowNoThrow : Clock → Prop

/-- The non-recursive bullets of [time.clock.req]/4 for a clock `C`:
`C` meets the `Clock` requirements; `C::rep`, `C::duration` and `C::time_point`
are `EqualityComparable`, `LessThanComparable`, `Swappable` and numeric
without throwing; `C::now()` does not throw. -/
def TrivialClockFacts (env : ClockEnv) (tr : TypeReqs) (C : Clock) : Prop :=
  C.MeetsRequirements env ∧
  tr.EqualityComparable C.rep ∧ tr.LessThanComparable C.rep ∧ tr.Swappable C.rep ∧
    tr.NumericNoThrow C.rep ∧
  tr.EqualityComparable C.durationType ∧ tr.LessThanComparable C.durationType ∧
    tr.Swappable C.durationType ∧ tr.NumericNoThrow C.durationType ∧
  tr.EqualityComparable C.timePointType ∧ tr.LessThanComparable C.timePointType ∧
    tr.Swappable C.timePointType ∧ tr.NumericNoThrow C.timePointType ∧
  tr.NowNoThrow C

/-- Follows `TC::time_point::clock` `k` times. -/
def Clock.iterateTimePointClock (env : ClockEnv) : Nat → Clock → Clock
  | 0, C => C
  | k + 1, C => env.clock (Clock.iterateTimePointClock env k C).timePointClockId

/-- [time.clock.req]/4: `TC` meets the `TrivialClock` requirements if it
satisfies the bullets, and `TC::time_point::clock` meets the `TrivialClock`
requirements, recursively: the bullets hold along the whole chain of
`time_point::clock` applications. -/
def TrivialClock (env : ClockEnv) (tr : TypeReqs) (C : Clock) : Prop :=
  ∀ k, TrivialClockFacts env tr (Clock.iterateTimePointClock env k C)

theorem Clock.iterate_succ_shift (env : ClockEnv) (k : Nat) (C : Clock) :
    Clock.iterateTimePointClock env (k + 1) C =
      Clock.iterateTimePointClock env k (env.clock C.timePointClockId) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Clock.iterateTimePointClock, ih]; rfl

/-- A `TrivialClock` meets the `Clock` requirements and has the stated
properties. -/
theorem TrivialClock.facts (env : ClockEnv) (tr : TypeReqs) {C : Clock}
    (h : TrivialClock env tr C) : TrivialClockFacts env tr C := h 0

/-- Recursively, the clock of a `TrivialClock`'s `time_point` is a
`TrivialClock`. -/
theorem TrivialClock.recursive (env : ClockEnv) (tr : TypeReqs) {C : Clock}
    (h : TrivialClock env tr C) : TrivialClock env tr (env.clock C.timePointClockId) := by
  intro k
  rw [← Clock.iterate_succ_shift env k C]
  exact h (k + 1)

/-- If `C::time_point` is `time_point<C>` then `C::time_point::clock` is `C`
itself and the recursive bullet adds nothing: `TrivialClock` is exactly the
non-recursive bullets. -/
theorem TrivialClock.of_own_time_point (env : ClockEnv) (tr : TypeReqs) {C : Clock}
    (h : C.timePointClockId = C.id) (hv : env.clock C.id = C) :
    TrivialClock env tr C ↔ TrivialClockFacts env tr C := by
  have hconst : ∀ k, Clock.iterateTimePointClock env k C = C := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [Clock.iterateTimePointClock, ih, h, hv]
  exact ⟨fun ht => by simpa [hconst] using ht 0, fun hf k => by simpa [hconst] using hf⟩

/-- In a consistent environment, `time_point<C>`'s clock is `C`, so every
`TrivialClock` is also a `TrivialClock` when viewed through its time point. -/
theorem TrivialClock.transitive (env : ClockEnv) (tr : TypeReqs) {C : Clock}
    (_h : TrivialClock env tr C) : TrivialClock env tr C ↔
      TrivialClockFacts env tr C ∧ TrivialClock env tr (env.clock C.timePointClockId) := by
  constructor
  · intro ht
    exact ⟨ht 0, TrivialClock.recursive env tr ht⟩
  · rintro ⟨hf, hr⟩ k
    cases k with
    | zero => exact hf
    | succ k =>
      have hs := Clock.iterate_succ_shift env k C
      rw [hs]
      exact hr k

end CppStd.Time.Part01
