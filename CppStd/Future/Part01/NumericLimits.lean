import CppStd.Future.Part01.Deprecation

/-!
# [depr.numeric.limits.has.denorm] `has_denorm` members in `numeric_limits`
-/

namespace CppStd.Future.Part01

/-- [depr.numeric.limits.has.denorm]/1: `std::float_denorm_style`, defined
in addition to the types of `<limits>`. -/
inductive FloatDenormStyle where
  /-- `-1`: whether the type supports denorm values is indeterminate. -/
  | denorm_indeterminate
  /-- `0`: the type does not support denorm values. -/
  | denorm_absent
  /-- `1`: the type allows denorm values. -/
  | denorm_present
  deriving Repr, DecidableEq, Inhabited

/-- The enumerator values of `float_denorm_style`. -/
def FloatDenormStyle.value : FloatDenormStyle → Int
  | .denorm_indeterminate => -1
  | .denorm_absent => 0
  | .denorm_present => 1

#guard FloatDenormStyle.value .denorm_indeterminate = -1
#guard FloatDenormStyle.value .denorm_absent = 0
#guard FloatDenormStyle.value .denorm_present = 1

/-- The three enumerators have pairwise distinct values. -/
theorem FloatDenormStyle.value_injective {a b : FloatDenormStyle} (h : a.value = b.value) : a = b := by
  cases a <;> cases b <;> simp_all [FloatDenormStyle.value]

/-- The deprecated members of a `numeric_limits` specialization. -/
structure DenormMembers where
  has_denorm : FloatDenormStyle
  has_denorm_loss : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [depr.numeric.limits.has.denorm]/2: the members defined in addition to
those of [numeric.limits.general], as declared for the primary template. -/
def primaryDenormMembers : DenormMembers := ⟨.denorm_absent, false⟩

/-- [depr.numeric.limits.has.denorm]/3–4: the values of `has_denorm` and
`has_denorm_loss` are unspecified for the specializations of
`numeric_limits`, except that `numeric_limits<bool>` has `denorm_absent`
and `false`. -/
structure NumericLimitsDenorm where
  /-- The member values of each specialization, chosen by the implementation. -/
  members : Fundamental → DenormMembers
  /-- `numeric_limits<bool>::has_denorm` is `denorm_absent` and
  `has_denorm_loss` is `false`. -/
  bool_spec : members .bool = ⟨.denorm_absent, false⟩

variable (N : NumericLimitsDenorm)

/-! The values for `bool` are as specified. -/
#guard (⟨fun T => if T = .bool then ⟨.denorm_absent, false⟩ else ⟨.denorm_present, true⟩,
        by simp⟩ : NumericLimitsDenorm).members .bool = ⟨.denorm_absent, false⟩

/-- The classification of the behavior of reading `has_denorm`: defined for
`bool`, unspecified for every other specialization ([depr.numeric.limits.has.denorm]/3). -/
def NumericLimitsDenorm.behavior (T : Fundamental) : BehaviorClass :=
  if T = .bool then .defined else .unspecified

/-- For `bool` the member values are the specified ones. -/
theorem NumericLimitsDenorm.bool_members (N : NumericLimitsDenorm) :
    (N.members .bool).has_denorm = .denorm_absent ∧ (N.members .bool).has_denorm_loss = false := by
  simp [N.bool_spec]

/-- Two implementations may differ on any specialization other than `bool`
without violating the specification: the only constraint is `bool_spec`. -/
theorem NumericLimitsDenorm.agree_only_on_bool (N N' : NumericLimitsDenorm) :
    N.members .bool = N'.members .bool := by
  rw [N.bool_spec, N'.bool_spec]

end CppStd.Future.Part01
