/-
  [time.hash] "Hash support" (lines 11530-11620 of time.tex).

  The subclause lists the `hash` specializations for the chrono types and
  states when they are *enabled* ([unord.hash]); for the closing types the
  member functions are "not guaranteed to be `noexcept`".
-/
import CppStd.Core

namespace CppStd.Time.Part06

/-! ## The types of [time.hash] -/

/-- The types of [time.hash]: the representation type of a `duration`, the
duration of a `time_point`, the time zone pointer of a `zoned_time`, the
calendar types, `leap_second`, and the clocks. -/
inductive HashType where
  /-- A type outside [time.hash] whose `hash` specialization is the
implementation's business (`Rep`, `TimeZonePtr`, a clock). -/
  | external (id : Nat)
  /-- `chrono::duration<Rep, Period>`. -/
  | duration (rep : HashType)
  /-- `chrono::time_point<Clock, Duration>`. -/
  | timePoint (clock : HashType) (duration : HashType)
  /-- A calendar type `chrono::day`, ..., `chrono::year_month_weekday_last`. -/
  | calendar (name : String)
  /-- `chrono::zoned_time<Duration, TimeZonePtr>`. -/
  | zonedTime (duration : HashType) (tzPtr : HashType)
  /-- `chrono::leap_second`. -/
  | leapSecond
  deriving Repr, DecidableEq

/-- The fifteen calendar types with an explicit `hash<Key>` specialization
  of [time.hash]/3. -/
def calendarKeys : List String :=
  ["day", "month", "year", "weekday", "weekday_indexed", "weekday_last", "month_day",
    "month_day_last", "month_weekday", "month_weekday_last", "year_month", "year_month_day",
    "year_month_day_last", "year_month_weekday", "year_month_weekday_last"]

theorem calendarKeys_length : calendarKeys.length = 15 := by decide

theorem calendarKeys_nodup : calendarKeys.Nodup := by decide

/-- The member functions of a `hash` specialization whose exception
specification the subclause leaves open. -/
inductive HashMember where
  /-- The default constructor. -/
  | ctor
  /-- The copy-assignment operator. -/
  | copyAssign
  /-- The move-assignment operator. -/
  | moveAssign
  /-- `operator()` — the call operator computing the hash. -/
  | operatorCall
  deriving Repr, DecidableEq

/-- An implementation: which `hash<T>` specializations it enables
([unord.hash]), and the exception specification of each member function of
each specialization (`true` for `noexcept`). -/
structure HashImplementation where
  /-- Whether the `hash` specialization for a type is enabled. -/
  hashEnabled : HashType → Prop
  /-- Whether the given member function of the `hash` specialization for a
  type is declared `noexcept`. -/
  noexcept : HashType → HashMember → Bool

/-! ## When the specializations are enabled -/

/-- The constraints of [time.hash]/1, /2, /4, /7, /10 on an implementation. -/
structure Conforms (I : HashImplementation) : Prop where
  /-- [time.hash]/1. -/
  duration : ∀ rep, I.hashEnabled (.duration rep) ↔ I.hashEnabled rep
  /-- [time.hash]/2. -/
  timePoint : ∀ clock d, I.hashEnabled (.timePoint clock d) ↔ I.hashEnabled d
  /-- [time.hash]/4. -/
  calendar : ∀ name, I.hashEnabled (.calendar name)
  /-- [time.hash]/7. -/
  zonedTime : ∀ d p, I.hashEnabled (.zonedTime d p) ↔ (I.hashEnabled d ∧ I.hashEnabled p)
  /-- [time.hash]/10. -/
  leapSecond : I.hashEnabled .leapSecond

/-- [time.hash]/1: "The specialization `hash<chrono::duration<Rep, Period>>`
is enabled if and only if `hash<Rep>` is enabled." -/
theorem conforms_duration_iff {I : HashImplementation} (h : Conforms I) (rep : HashType) :
    I.hashEnabled (.duration rep) ↔ I.hashEnabled rep := h.duration rep

/-- [time.hash]/2: "The specialization `hash<chrono::time_point<Clock, Duration>>`
is enabled if and only if `hash<Duration>` is enabled." -/
theorem conforms_timePoint_iff {I : HashImplementation} (h : Conforms I) (clock d : HashType) :
    I.hashEnabled (.timePoint clock d) ↔ I.hashEnabled d := h.timePoint clock d

/-- [time.hash]/4: the calendar specializations "are enabled". -/
theorem conforms_calendar {I : HashImplementation} (h : Conforms I) (name : String) :
    I.hashEnabled (.calendar name) := h.calendar name

/-- [time.hash]/7: "The specialization
`hash<chrono::zoned_time<Duration, TimeZonePtr>>` is enabled if and only if
`hash<Duration>` is enabled and `hash<TimeZonePtr>` is enabled." -/
theorem conforms_zonedTime_iff {I : HashImplementation} (h : Conforms I) (d p : HashType) :
    I.hashEnabled (.zonedTime d p) ↔ (I.hashEnabled d ∧ I.hashEnabled p) := h.zonedTime d p

/-- A disabled component disables `hash<zoned_time<...>>`. -/
theorem conforms_zonedTime_not_of_not {I : HashImplementation} (h : Conforms I) (d p : HashType)
    (hd : ¬I.hashEnabled d) : ¬I.hashEnabled (.zonedTime d p) := by
  intro hz
  exact hd ((conforms_zonedTime_iff h d p).1 hz).1

/-- [time.hash]/10: `hash<chrono::leap_second>` "is enabled". -/
theorem conforms_leapSecond {I : HashImplementation} (h : Conforms I) :
    I.hashEnabled .leapSecond := h.leapSecond

/-- Every implementation choice of `hashEnabled` for the external types has a
conforming extension (the rules of [time.hash] determine the rest). -/
def extension (e : Nat → Prop) : HashType → Prop
  | .external i => e i
  | .duration rep => extension e rep
  | .timePoint _ d => extension e d
  | .calendar _ => True
  | .zonedTime d p => extension e d ∧ extension e p
  | .leapSecond => True

theorem extension_conforms (e : Nat → Prop) (n : HashType → HashMember → Bool) :
    Conforms { hashEnabled := extension e, noexcept := n } := by
  refine ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => trivial, fun _ _ => Iff.rfl, trivial⟩

/-- `hash<day>` etc. and `hash<leap_second>` are enabled whatever the
implementation makes of the other types. -/
theorem enabled_calendar_of_conforms {I : HashImplementation} (h : Conforms I) (name : String) :
    I.hashEnabled (.calendar name) ∧ I.hashEnabled .leapSecond := ⟨h.calendar name, h.leapSecond⟩

/-! ## `noexcept` -/

/-- [time.hash]/1, /2, /7: "The member functions are not guaranteed to be
`noexcept`": the standard places no constraint on the exception
specifications — flipping the `noexcept` specification of any member
function of any specialization again gives a conforming implementation. -/
theorem conforms_flip_noexcept {I : HashImplementation} (h : Conforms I) (T : HashType)
    (f : HashMember) :
    Conforms { I with noexcept := fun T' g => if T' = T ∧ g = f then !I.noexcept T g else I.noexcept T' g } := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Hence no program can rely on any member function being `noexcept`: for
every member function a conforming implementation declares it `noexcept`
and another one does not. -/
theorem notGuaranteedNoexcept (T : HashType) (f : HashMember) (b : Bool) :
    ∃ I : HashImplementation, Conforms I ∧ I.noexcept T f = b := by
  refine ⟨{ hashEnabled := extension (fun _ => True), noexcept := fun _ _ => b }, extension_conforms _ _, ?_⟩
  rfl

/-- [time.hash]/4 note: "All the `hash<Key>` specializations listed above
meet the `Hash` requirements, even when called on objects `k` of type `Key`
such that `k.ok()` is `false`." The `Hash` requirement ([unord.hash.hash])
that the note is about: equal keys (`==`, the type's equality operator)
hash equally, for *every* pair of keys. -/
def MeetsHashRequirements {Key : Type} [BEq Key] (h : Key → Nat) : Prop :=
  ∀ k₁ k₂ : Key, (k₁ == k₂) = true → h k₁ = h k₂

/-- The note's content: the requirement is not restricted to ok objects. -/
theorem hashRequirements_notOk {Key : Type} [BEq Key] (ok : Key → Bool)
    (h : Key → Nat) (hh : MeetsHashRequirements h) (k₁ k₂ : Key) (hk : (k₁ == k₂) = true)
    (_h₁ : ok k₁ = false) (_h₂ : ok k₂ = false) : h k₁ = h k₂ := hh k₁ k₂ hk

/-- Restricting the requirement to ok keys would be strictly weaker: a
hash function can be invariant on ok keys and still hash non-ok equal keys
differently. -/
theorem okOnly_is_weaker : ∃ (Key : Type) (_ : BEq Key) (ok : Key → Bool) (h : Key → Nat),
    (∀ k₁ k₂ : Key, (k₁ == k₂) = true → ok k₁ = true → h k₁ = h k₂) ∧
      ¬MeetsHashRequirements h := by
  letI : BEq Bool := ⟨fun a b => decide (a = b ∨ a = false)⟩
  refine ⟨Bool, inferInstance, fun a => a, fun a => if a then 0 else 1, ?_, ?_⟩
  · intro k₁ k₂ hk hok
    have hk' : k₁ = k₂ ∨ k₁ = false := of_decide_eq_true hk
    simp only [decide_eq_true_eq] at hok
    rcases hk' with rfl | rfl
    · rfl
    · simp at hok
  · intro h
    have h2 := h false true (by decide)
    simp at h2

/-- The note is a requirement on the implementation (a library `shall` for
`hash<Key>`): the `Hash` requirements hold for the call operator of each
calendar specialization, whether or not the key is ok. -/
def noteRequirement (Key : Type) [BEq Key] (h : Key → Nat) : Requirement where
  holds := MeetsHashRequirements h
  onViolation := Conformance.wellFormed

theorem noteRequirement_holds_of_meets {Key : Type} [BEq Key] (h : Key → Nat)
    (hh : MeetsHashRequirements h) : (noteRequirement Key h).holds := hh

end CppStd.Time.Part06
