import CppStd.U.Time04.Cal
import CppStd.U.Time04.Support
import CppStd.U.Time04.YmdLast
import CppStd.U.Time04.Ymwd
import CppStd.U.Time04.YmwdLast
import CppStd.U.Time04.Operators
import CppStd.U.Time04.Hms
import CppStd.U.Time04.Operators
import CppStd.U.Time04.Hms

/-!
# [time.12] 12/24 hours functions

These functions aid in translating between a 12h format time of day and a
24h format time of day. `hours` is modelled by `CppStd.Time04.Hours`.
-/

namespace CppStd.Time04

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

end CppStd.Time04
