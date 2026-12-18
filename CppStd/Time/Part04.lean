import CppStd.Time.Part04.Cal
import CppStd.Time.Part04.Support
import CppStd.Time.Part04.YmdLast
import CppStd.Time.Part04.Ymwd
import CppStd.Time.Part04.YmwdLast
import CppStd.Time.Part04.Operators
import CppStd.Time.Part04.Hms
import CppStd.Time.Part04.OperatorsIntro
import CppStd.Time.Part04.HmsNonmembers

/-!
# [time.12] 12/24 hours functions

These functions aid in translating between a 12h format time of day and a
24h format time of day. `hours` is modelled by `CppStd.Time.Part04.Hours`.
-/

namespace CppStd.Time.Part04

/-- [time.12]/1 `constexpr bool is_am(const hours& h) noexcept`; Returns
`0h <= h && h <= 11h`. -/
def isAm (h : Hours) : Bool := decide (0 ≤ h.count ∧ h.count ≤ 11)

/-- [time.12]/2 `constexpr bool is_pm(const hours& h) noexcept`; Returns
`12h <= h && h <= 23h`. -/
def isPm (h : Hours) : Bool := decide (12 ≤ h.count ∧ h.count ≤ 23)

theorem isAm_iff (h : Hours) : isAm h = true ↔ 0 ≤ h.count ∧ h.count ≤ 11 := by
  simp [isAm]

theorem isPm_iff (h : Hours) : isPm h = true ↔ 12 ≤ h.count ∧ h.count ≤ 23 := by
  simp [isPm]

/-- An hour is either ante meridiem or post meridiem exactly when it is in
the range `[0h, 23h]`. -/
theorem isAm_or_isPm_iff (h : Hours) : isAm h || isPm h = true ↔ 0 ≤ h.count ∧ h.count ≤ 23 := by
  simp only [isAm, isPm, decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by omega⟩
    · exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases hc : h.count ≤ 11
    · exact Or.inl ⟨h1, hc⟩
    · exact Or.inr ⟨by omega, h2⟩

theorem not_isAm_and_isPm (h : Hours) : ¬ (isAm h = true ∧ isPm h = true) := by
  simp [isAm, isPm]
  omega

/-- [time.12]/3 `constexpr hours make12(const hours& h) noexcept`; Returns
the 12-hour equivalent of `h` in the range `[1h, 12h]`. If `h` is not in
the range `[0h, 23h]`, the value returned is unspecified. -/
def make12 (h : Hours) : Hours :=
  if h.count % 12 = 0 then ⟨12⟩ else ⟨h.count % 12⟩

/-- [time.12]/4 `constexpr hours make24(const hours& h, bool is_pm) noexcept`;
Returns the 24-hour equivalent of `h` in the range `[0h, 11h]` if `is_pm`
is `false` (`h` an ante meridiem hour), otherwise in `[12h, 23h]` (`h` a post
meridiem hour). If `h` is not in the range `[1h, 12h]`, the value returned is
unspecified. -/
def make24 (h : Hours) (isPm' : Bool) : Hours :=
  if isPm' then ⟨h.count % 12 + 12⟩ else ⟨h.count % 12⟩

/-- The behavior class of `make12`: defined on `[0h, 23h]`, unspecified
outside. -/
def make12Behavior (h : Hours) : BehaviorClass :=
  if 0 ≤ h.count ∧ h.count ≤ 23 then .defined else .unspecified

/-- The behavior class of `make24`: defined on `[1h, 12h]`, unspecified
outside. -/
def make24Behavior (h : Hours) (_ : Bool) : BehaviorClass :=
  if 1 ≤ h.count ∧ h.count ≤ 12 then .defined else .unspecified

/-- `make12` returns a value in `[1h, 12h]` for every hour of the day. -/
theorem make12_range (h : Hours) (h0 : 0 ≤ h.count) (h23 : h.count ≤ 23) :
    1 ≤ (make12 h).count ∧ (make12 h).count ≤ 12 := by
  simp only [make12]
  have hm := Int.emod_nonneg h.count (by decide : (12 : Int) ≠ 0)
  have hl := Int.emod_lt (b := 12) h.count (by decide)
  have hl' : h.count % 12 < 12 := by simpa using hl
  split <;> dsimp only <;> omega

/-- `make12` is the 12-hour equivalent: `0h` and `12h` map to `12h`, and the
other hours `h` of `[0h, 23h]` map to `h % 12`. -/
theorem make12_eq (h : Hours) (h1 : 1 ≤ h.count) (h11 : h.count ≤ 11) : make12 h = h := by
  simp only [make12]
  have hm : h.count % 12 = h.count := Int.emod_eq_of_lt (by omega : 0 ≤ h.count) (by omega : h.count < 12)
  rw [hm, if_neg (by omega : ¬ (h.count = 0))]


theorem make12_of_zero : make12 ⟨0⟩ = ⟨12⟩ := by decide
theorem make12_of_noon : make12 ⟨12⟩ = ⟨12⟩ := by decide
theorem make12_of_13 : make12 ⟨13⟩ = ⟨1⟩ := by decide
theorem make12_of_23 : make12 ⟨23⟩ = ⟨11⟩ := by decide

/-- `make24` returns a value in `[0h, 11h]` for an ante meridiem hour and in
`[12h, 23h]` for a post meridiem hour. -/
theorem make24_range_am (h : Hours) (h1 : 1 ≤ h.count) (h12 : h.count ≤ 12) (isPm' : Bool)
    (h' : ¬ isPm' = true) :
    0 ≤ (make24 h isPm').count ∧ (make24 h isPm').count ≤ 11 := by
  rw [make24, if_neg h']
  dsimp only
  have hm := Int.emod_nonneg h.count (by decide : (12 : Int) ≠ 0)
  have hl := Int.emod_lt (b := 12) h.count (by decide)
  have hl' : h.count % 12 < 12 := by simpa using hl
  omega

theorem make24_range_pm (h : Hours) (h1 : 1 ≤ h.count) (h12 : h.count ≤ 12) (isPm' : Bool)
    (h' : isPm' = true) :
    12 ≤ (make24 h isPm').count ∧ (make24 h isPm').count ≤ 23 := by
  rw [make24, if_pos h']
  dsimp only
  have hm := Int.emod_nonneg h.count (by decide : (12 : Int) ≠ 0)
  have hl := Int.emod_lt (b := 12) h.count (by decide)
  have hl' : h.count % 12 < 12 := by simpa using hl
  omega

/-- `make24(h, false)` is `h` for `h` in `[1h, 11h]`, and `make24(h, true)`
is `h + 12h` for `h` in `[1h, 11h]`. -/
theorem make24_am_eq (h : Hours) (h1 : 1 ≤ h.count) (h11 : h.count ≤ 11) : make24 h false = h := by
  rw [make24, if_neg (by decide : ¬ (false = true))]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ h.count) (by omega : h.count < 12)]

theorem make24_pm_eq (h : Hours) (h1 : 1 ≤ h.count) (h11 : h.count ≤ 11) :
    make24 h true = ⟨h.count + 12⟩ := by
  rw [make24, if_pos (by decide : (true = true))]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ h.count) (by omega : h.count < 12)]

theorem make24_midnight : make24 ⟨12⟩ false = ⟨0⟩ := by decide
theorem make24_noon : make24 ⟨12⟩ true = ⟨12⟩ := by decide

/-- `make24(make12 h, is_pm h)` is `h` for every hour of the day: the two
functions are inverse on `[0h, 23h]`. -/
theorem make24_make12 (h : Hours) (h0 : 0 ≤ h.count) (h23 : h.count ≤ 23) :
    make24 (make12 h) (isPm h) = h := by
  rcases h with ⟨n⟩
  dsimp only at h0 h23
  by_cases h12 : n % 12 = 0
  · -- midnight or noon
    have hz : n = 0 ∨ n = 12 := by omega
    rcases hz with hz | hz
    · rw [hz]; decide
    · rw [hz]; decide
  · rw [make12, if_neg h12]
    by_cases hp : 12 ≤ n ∧ n ≤ 23
    · rw [make24, if_pos ((isPm_iff ⟨n⟩).mpr hp)]
      dsimp only
      have hm : n % 12 = n - 12 := by omega
      rw [hm]
      rw [Int.emod_eq_of_lt (by omega : 0 ≤ n - 12) (by omega : n - 12 < 12)]
      show (⟨n - 12 + 12⟩ : Hours) = ⟨n⟩
      congr 1
      omega
    · rw [make24, if_neg (fun hc => hp ((isPm_iff ⟨n⟩).mp hc))]
      dsimp only
      congr 1
      omega

/-! ### [time.12]/1: translating between the 12h and the 24h format -/

/-- [time.12]/1: a time of day in 24-hour format: an `hours` value in the
range `[0h, 23h]`. -/
structure Hour24 where
  /-- the hour of the day -/
  h : Hours
  deriving Repr, DecidableEq, Inhabited

/-- [time.12]/1: a time of day in 12-hour format: an `hours` value in the
range `[1h, 12h]` together with the flag telling whether it is an ante
meridiem (`false`) or a post meridiem (`true`) hour. -/
structure Hour12 where
  /-- the hour in the range `[1h, 12h]` -/
  h : Hours
  /-- `is_pm` -/
  pm : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Well-formedness of a 24-hour time of day: the hour is in `[0h, 23h]`. -/
def Hour24.ok (t : Hour24) : Prop := 0 ≤ t.h.count ∧ t.h.count ≤ 23

/-- Well-formedness of a 12-hour time of day: the hour is in `[1h, 12h]`
(the range on which `make24` is specified). -/
def Hour12.ok (t : Hour12) : Prop := 1 ≤ t.h.count ∧ t.h.count ≤ 12

instance (t : Hour24) : Decidable t.ok := by unfold Hour24.ok; infer_instance
instance (t : Hour12) : Decidable t.ok := by unfold Hour12.ok; infer_instance

/-- [time.12]/1, /4: the translation from the 12-hour to the 24-hour format,
`make24(h, is_pm)`. -/
def Hour12.to24 (t : Hour12) : Hour24 := ⟨make24 t.h t.pm⟩

/-- [time.12]/1, /3: the translation from the 24-hour to the 12-hour format,
`make12(h)` with `is_pm(h)` as the meridiem flag. -/
def Hour24.to12 (t : Hour24) : Hour12 := ⟨make12 t.h, isPm t.h⟩

/-- [time.12]/4: the 24-hour equivalent of a well-formed 12-hour time of day
is well-formed. -/
theorem Hour12.to24_ok (t : Hour12) (hok : t.ok) : t.to24.ok := by
  obtain ⟨h, p⟩ := t
  cases p with
  | false =>
      have h := make24_range_am h hok.1 hok.2 false (by decide)
      exact ⟨by simp only [Hour12.to24, Hour24.ok]; omega, by simp only [Hour12.to24, Hour24.ok]; omega⟩
  | true =>
      have h := make24_range_pm h hok.1 hok.2 true (by decide)
      exact ⟨by simp only [Hour12.to24, Hour24.ok]; omega, by simp only [Hour12.to24, Hour24.ok]; omega⟩

/-- [time.12]/3: the 12-hour equivalent of a well-formed 24-hour time of day
is well-formed: `make12` lands in `[1h, 12h]`. -/
theorem Hour24.to12_ok (t : Hour24) (hok : t.ok) : t.to12.ok := by
  simpa only [Hour24.to12, Hour12.ok] using make12_range t.h hok.1 hok.2

/-- [time.12]/1: translating a 24-hour time of day to the 12-hour format and
back returns it (`make24(make12(h), is_pm(h))` is `h`). -/
theorem Hour24.to12_to24 (t : Hour24) (hok : t.ok) : t.to12.to24 = t := by
  obtain ⟨h⟩ := t
  exact congrArg Hour24.mk (make24_make12 h hok.1 hok.2)

/-- [time.12]/1: translating a 12-hour time of day to the 24-hour format and
back returns it. -/
theorem Hour12.to24_to12 (t : Hour12) (hok : t.ok) : t.to24.to12 = t := by
  obtain ⟨⟨n⟩, p⟩ := t
  have h1 : 1 ≤ n := hok.1
  have h12 : n ≤ 12 := hok.2
  by_cases hn : n = 12
  · subst hn
    cases p <;> decide
  · have hn12 : n % 12 = n := Int.emod_eq_of_lt (by omega : 0 ≤ n) (by omega : n < 12)
    cases p
    · rw [Hour12.to24, Hour24.to12, make24, if_neg (by decide : ¬ (false = true)), hn12]
      dsimp only
      have h11 : (Hours.mk n).count ≤ 11 := by
        show n ≤ 11
        omega
      rw [make12_eq (Hours.mk n) h1 h11]
      have hp : isPm (Hours.mk n) = false := by
        simp only [isPm]
        have hle : ¬ (12 ≤ n ∧ n ≤ 23) := by omega
        rw [decide_eq_false hle]
      exact congrArg (Hour12.mk (Hours.mk n)) hp
    · rw [Hour12.to24, Hour24.to12, make24, if_pos rfl, hn12]
      have hm : (n + 12) % 12 = n := by omega
      rw [make12]
      dsimp only
      rw [if_neg (by rw [hm]; omega), hm]
      have hp : isPm (Hours.mk (n + 12)) = true := by
        simp only [isPm, decide_eq_true_eq]
        omega
      exact congrArg (Hour12.mk (Hours.mk n)) hp

/-- [time.12]/1: the translation from the 12-hour to the 24-hour format is
injective on well-formed times of day: distinct 12-hour times of day (hour
and meridiem) are distinct hours of the day. -/
theorem Hour12.to24_inj (s t : Hour12) (hs : s.ok) (ht : t.ok) (h : s.to24 = t.to24) : s = t := by
  rw [← s.to24_to12 hs, ← t.to24_to12 ht, h]

/- [time.12]/1: 0h (midnight) is `12h` ante meridiem, 12h (noon) is `12h`
post meridiem, 13h is `1h` post meridiem and 23h is `11h` post meridiem. -/
#guard ({ h := ⟨0⟩ : Hour24 }).to12 = Hour12.mk (⟨12⟩ : Hours) false
#guard ({ h := ⟨12⟩ : Hour24 }).to12 = Hour12.mk (⟨12⟩ : Hours) true
#guard ({ h := ⟨13⟩ : Hour24 }).to12 = Hour12.mk (⟨1⟩ : Hours) true
#guard ({ h := ⟨23⟩ : Hour24 }).to12 = Hour12.mk (⟨11⟩ : Hours) true
#guard (Hour12.mk (⟨12⟩ : Hours) false).to24 = Hour24.mk ⟨0⟩
#guard (Hour12.mk (⟨12⟩ : Hours) true).to24 = Hour24.mk ⟨12⟩
#guard (Hour12.mk (⟨7⟩ : Hours) true).to24 = Hour24.mk ⟨19⟩

end CppStd.Time.Part04
