import CppStd.Iostreams.Part04.Istream

/-!
# Arithmetic extractors: [istream.formatted.arithmetic]

Also [input.streams.general]/1 / [istream.general]/1 (extended floating-point
overloads). The extractors delegate the conversion to the locale's
`num_get<>` facet ([locale.num.get]); that facet is modelled abstractly by
`NumGet`, and the draft's code fragments become `numGetBody`, `shortBody`,
`intBody` and `extFPBody`.
-/

namespace CppStd.Iostreams.Part04

open Iostate

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-! ### Extended floating-point types -/

/-- [istream.general]/1: the standard floating-point types, ordered by
floating-point conversion rank (`float` < `double` < `long double`). -/
inductive StandardFP where
  /-- `float` -/
  | float
  /-- `double` -/
  | double
  /-- `long double` -/
  | longDouble
  deriving Repr, DecidableEq, Inhabited

/-- Rank of a standard floating-point type: 1, 2 or 3. ([istream.formatted.arithmetic]/5). -/
def StandardFP.rank : StandardFP → Nat
  | .float => 1
  | .double => 2
  | .longDouble => 3

/-- [istream.formatted.arithmetic]/5: given the floating-point conversion rank
`r` of an extended floating-point type, the standard type `FP` used for the
conversion: `float` if `r` is at most the rank of `float`, `double` if at
most that of `double`, otherwise `long double`. -/
def fpOfRank (r : Nat) : StandardFP :=
  if r ≤ 1 then .float else if r ≤ 2 then .double else .longDouble

/-- [istream.formatted.arithmetic]/5: for a type whose rank does not exceed that
of `long double`, `FP`'s rank is at least the extended type's rank. -/
theorem fpOfRank_rank_ge {r : Nat} (hr : r ≤ 3) : r ≤ (fpOfRank r).rank := by
  by_cases h₁ : r ≤ 1
  · simp only [fpOfRank, if_pos h₁, StandardFP.rank]
    exact h₁
  · by_cases h₂ : r ≤ 2
    · simp only [fpOfRank, if_neg h₁, if_pos h₂, StandardFP.rank]
      omega
    · simp only [fpOfRank, if_neg h₁, if_neg h₂, StandardFP.rank]
      omega

/-- [istream.formatted.arithmetic]/5: the three cases of the choice of `FP`. -/
theorem fpOfRank_le_float {r : Nat} (h : r ≤ 1) : fpOfRank r = .float := by
  simp only [fpOfRank, if_pos h]

/-- [istream.formatted.arithmetic]/5: when the conversion rank of the extended type is at most that of `double`, the extraction goes through `double`. -/
theorem fpOfRank_double {r : Nat} (h₁ : 1 < r) (h₂ : r ≤ 2) : fpOfRank r = .double := by
  simp only [fpOfRank, if_neg (by omega : ¬ r ≤ 1), if_pos h₂]

/-- [istream.formatted.arithmetic]/5: when the conversion rank of the extended type is above `double`, the extraction goes through `long double`. -/
theorem fpOfRank_longDouble {r : Nat} (h : 2 < r) : fpOfRank r = .longDouble := by
  simp only [fpOfRank, if_neg (by omega : ¬ r ≤ 1), if_neg (by omega : ¬ r ≤ 2)]

/-- [istream.formatted.arithmetic]/4: an extended floating-point type whose
rank exceeds that of `long double`; invocations of `operator>>` for such a
type are conditionally supported with implementation-defined semantics. -/
def ExtFPLarge (r : Nat) : Prop := 3 < r

/-- [istream.formatted.arithmetic]/4: the behaviour class of `operator>>` for a
large extended floating-point type. -/
def extFPLargeBehavior (r : Nat) : BehaviorClass :=
  if 3 < r then .conditionallySupported else .defined

/-! ### `num_get` -/

/-- [locale.num.get] as used by [istream.formatted.arithmetic]/1: an abstract
`num_get<charT, istreambuf_iterator<charT, traits>>` facet. `get is state`
parses a value from the characters controlled by `is.rdbuf()`, bypassing the
stream (the `istreambuf_iterator` argument), and returns the updated local
error state, the stream (with its buffer advanced) and the parsed value, or
throws. -/
structure NumGet (C : Type) (T : Traits C) (E : Type) (B : Streambuf C T E) (α : Type) where
  /-- `use_facet<numget>(loc).get(*this, 0, *this, state, val)`. -/
  get : Istream C T E B → Iostate → Except E (Iostate × Istream C T E B × α)
  /-- The facet reads only through the stream buffer: every other member of
  the stream is left as it was, and the buffer only moves forward. -/
  get_preserves : ∀ is st r, get is st = .ok r →
    r.2.1.exceptions = is.exceptions ∧ r.2.1.gcount = is.gcount ∧ r.2.1.width = is.width ∧
      r.2.1.rdstate = is.rdstate ∧ B.Reach is.rdbuf r.2.1.rdbuf

/-- The value the facet produced, if it returned one. ([istream.formatted.arithmetic]/1). -/
def NumGet.value? (ng : NumGet C T E B α) (is : Istream C T E B) (st : Iostate) : Option α :=
  match ng.get is st with
  | .ok (_, _, v) => some v
  | .error _ => none

/-- The `sentry` object constructed by a formatted input function. ([istream.formatted.reqmts]/1). -/
def formattedSentry (impl : Impl) (is : Istream C T E B) : SentryResult C T E B :=
  sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws

/-! ### [istream.formatted.arithmetic]/1: the arithmetic extractors -/

/-- [istream.formatted.arithmetic]/1: the code fragment `use_facet<numget>(loc).get(*this, 0, *this, state, val)`
as the body of an arithmetic extractor: the conversion is performed by the
facet, the local error state becomes the facet's state, and `val` receives the
parsed value (the default one if the facet threw). -/
def numGetBody (ng : NumGet C T E B α) (dflt : α) (is : Istream C T E B) : Body C T E B α :=
  match ng.get is Iostate.goodbit with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, dflt⟩
  | .ok (st, is', v) => ⟨is'.rdbuf, is.width, st, false, 0, none, v⟩

/-- [istream.formatted.arithmetic]/1: `operator>>(val)` for `unsigned short`,
`unsigned int`, `long`, `unsigned long`, `long long`, `unsigned long long`,
`float`, `double`, `long double`, `bool` and `void*`: a formatted input
function whose conversion is done by the `num_get` facet `ng`; `dflt` is the
value written when nothing was parsed. -/
def extractArith (impl : Impl) (ng : NumGet C T E B α) (dflt : α) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × α :=
  inputFunction impl formattedOpts (numGetBody ng dflt) dflt is

/-- [istream.formatted.arithmetic]/1: arithmetic extractors are formatted input functions. -/
theorem extractArith_formatted (impl : Impl) (ng : NumGet C T E B α) (dflt : α) :
    FormattedInputFunction impl (extractArith impl ng dflt) := ⟨numGetBody ng dflt, dflt, rfl⟩

/-- [istream.general]/3: an arithmetic extractor obtains its input through the stream buffer. -/
theorem extractArith_obtains (impl : Impl) (ng : NumGet C T E B α) (dflt : α) :
    ObtainsInputViaBuffer (extractArith impl ng dflt) := by
  refine inputFunction_obtains_via_buffer impl _ (numGetBody ng dflt) dflt ?_
  intro is
  simp only [numGetBody]
  split
  · exact @Streambuf.Reach.refl C T E B _
  · rename_i st is' v hg
    exact (ng.get_preserves is Iostate.goodbit _ hg).2.2.2.2

/-- [istream.formatted.arithmetic]/1: when the sentry object converts to `true`
and the facet returns `(state, is', v)`, the extractor stores `v` in `val`. -/
theorem extractArith_value_of_get {impl : Impl} {ng : NumGet C T E B α} {dflt : α} {is : Istream C T E B}
    {st is' v} (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hg : ng.get (formattedSentry impl is).stream Iostate.goodbit = .ok (st, is', v)) :
    (extractArith impl ng dflt is).2.2 = v := by
  simp only [extractArith, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  simp only [he, hk, ite_true]
  simp only [numGetBody, hg]

/-- [istream.formatted.arithmetic]/1: when the sentry object converts to `true`
and the facet returns `(state, is', v)`, the stream's buffer is the facet's and
the local error state is the facet's `state`. -/
theorem extractArith_state_of_get {impl : Impl} {ng : NumGet C T E B α} {dflt : α} {is : Istream C T E B}
    {st is' v} (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hg : ng.get (formattedSentry impl is).stream Iostate.goodbit = .ok (st, is', v)) :
    (extractArith impl ng dflt is).1.rdbuf = is'.rdbuf ∧
      (extractArith impl ng dflt is).1.rdstate = (formattedSentry impl is).stream.rdstate.or st := by
  simp only [extractArith, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  simp only [he, hk, ite_true]
  simp only [numGetBody, hg]
  simp only [finishInput, setGcount, formattedOpts, ite_false, localError, Bool.false_eq_true, Istream.setstate_rdstate, Iostate.or_goodbit]
  constructor <;> simp only [Istream.setstate_rdbuf]
/-- [istream.formatted.arithmetic]/1: if the sentry object converts to `false`
(the stream is not good), `val` keeps the default value. -/
theorem extractArith_value_abort {impl : Impl} {ng : NumGet C T E B α} {dflt : α} {is : Istream C T E B}
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = false) :
    (extractArith impl ng dflt is).2.2 = dflt := by
  simp only [extractArith, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · rename_i e h
    rw [he] at h
  · simp [hk]

/-! ### [istream.formatted.arithmetic]/2-3: `short` and `int` -/

/-- The clamping in the code fragments of [istream.formatted.arithmetic]/2-3:
a `long` value below `mn` or above `mx` sets `failbit` and is replaced by that
bound; otherwise it is converted unchanged. -/
def clamp (lval mn mx : Int) : Int × Iostate :=
  if lval < mn then (mn, Iostate.failbit)
  else if mx < lval then (mx, Iostate.failbit)
  else (lval, Iostate.goodbit)

/-- The clamped value is always within `[mn, mx]` when that interval is non-empty. ([istream.formatted.arithmetic]/2-3). -/
theorem clamp_range (lval mn mx : Int) (h : mn ≤ mx) : mn ≤ (clamp lval mn mx).1 ∧ (clamp lval mn mx).1 ≤ mx := by
  simp only [clamp]
  split
  · omega
  · split
    · omega
    · omega

/-- A value in range is converted unchanged and sets no bits. ([istream.formatted.arithmetic]/2-3). -/
theorem clamp_in_range {lval mn mx : Int} (h₁ : mn ≤ lval) (h₂ : lval ≤ mx) :
    clamp lval mn mx = (lval, Iostate.goodbit) := by
  simp only [clamp, if_neg (by omega : ¬ lval < mn), if_neg (by omega : ¬ mx < lval)]

/-- A value below the minimum yields the minimum and sets `failbit`. ([istream.formatted.arithmetic]/2-3). -/
theorem clamp_below {lval mn mx : Int} (h : lval < mn) : clamp lval mn mx = (mn, Iostate.failbit) := by
  simp only [clamp, if_pos h]

/-- A value above the maximum yields the maximum and sets `failbit`. ([istream.formatted.arithmetic]/2-3). -/
theorem clamp_above {lval mn mx : Int} (h : mx < lval) (h₂ : mn ≤ lval) :
    clamp lval mn mx = (mx, Iostate.failbit) := by
  simp only [clamp, if_neg (by omega : ¬ lval < mn), if_pos h]

/-- [istream.formatted.arithmetic]/2-3: the code fragments for `short` and
`int`: the facet parses a `long` `lval`, which is clamped to `[mn, mx]`
(`numeric_limits<T>::min()`, `numeric_limits<T>::max()`), setting `failbit`
in the local error state when clamped. -/
def clampedBody (ng : NumGet C T E B Int) (mn mx : Int) (is : Istream C T E B) : Body C T E B Int :=
  match ng.get is Iostate.goodbit with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, mn⟩
  | .ok (st, is', lval) =>
    ⟨is'.rdbuf, is.width, st.or (clamp lval mn mx).2, false, 0, none, (clamp lval mn mx).1⟩

/-- [istream.formatted.arithmetic]/2-3: `operator>>(short& val)` (with `mn`,
`mx` the bounds of `short`) and `operator>>(int& val)`. -/
def extractClamped (impl : Impl) (ng : NumGet C T E B Int) (mn mx : Int) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Int :=
  inputFunction impl formattedOpts (clampedBody ng mn mx) mn is

/-- [istream.formatted.arithmetic]/2-3: these extractors are formatted input functions. -/
theorem extractClamped_formatted (impl : Impl) (ng : NumGet C T E B Int) (mn mx : Int) :
    FormattedInputFunction impl (extractClamped impl ng mn mx) := ⟨clampedBody ng mn mx, mn, rfl⟩

/-- [istream.formatted.arithmetic]/2-3: when the facet parses `lval` within
`[mn, mx]`, `val` receives `lval` and no bit is added to the facet's state. -/
theorem extractClamped_in_range {impl : Impl} {ng : NumGet C T E B Int} {mn mx lval : Int}
    {is is' : Istream C T E B} {st : Iostate} (h₁ : mn ≤ lval) (h₂ : lval ≤ mx)
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hg : ng.get (formattedSentry impl is).stream Iostate.goodbit = .ok (st, is', lval)) :
    (extractClamped impl ng mn mx is).2.2 = lval ∧
      (extractClamped impl ng mn mx is).1.rdstate = (formattedSentry impl is).stream.rdstate.or st := by
  simp only [extractClamped, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  simp only [he, hk, ite_true]
  simp only [clampedBody, hg, clamp_in_range h₁ h₂]
  simp only [finishInput, setGcount, formattedOpts, ite_false, localError, Bool.false_eq_true, Istream.setstate_rdstate, Iostate.or_goodbit]
  constructor <;> simp only [Istream.setstate_rdbuf]

/-- [istream.formatted.arithmetic]/2-3: when the facet parses `lval < mn`,
`val` receives `mn` and `failbit` is set in the local error state. -/
theorem extractClamped_below {impl : Impl} {ng : NumGet C T E B Int} {mn mx lval : Int}
    {is is' : Istream C T E B} {st : Iostate} (h : lval < mn)
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hg : ng.get (formattedSentry impl is).stream Iostate.goodbit = .ok (st, is', lval)) :
    (extractClamped impl ng mn mx is).2.2 = mn ∧
      (extractClamped impl ng mn mx is).1.rdstate = (formattedSentry impl is).stream.rdstate.or (st.or Iostate.failbit) := by
  simp only [extractClamped, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  simp only [he, hk, ite_true]
  simp only [clampedBody, hg, clamp_below h]
  simp only [finishInput, setGcount, formattedOpts, ite_false, localError, Bool.false_eq_true, Istream.setstate_rdstate, Iostate.or_goodbit]
  constructor <;> simp only [Istream.setstate_rdbuf]

/-- [istream.formatted.arithmetic]/2-3: when the facet parses `lval > mx`,
`val` receives `mx` and `failbit` is set in the local error state. -/
theorem extractClamped_above {impl : Impl} {ng : NumGet C T E B Int} {mn mx lval : Int}
    {is is' : Istream C T E B} {st : Iostate} (h : mx < lval) (h₂ : mn ≤ lval)
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hg : ng.get (formattedSentry impl is).stream Iostate.goodbit = .ok (st, is', lval)) :
    (extractClamped impl ng mn mx is).2.2 = mx ∧
      (extractClamped impl ng mn mx is).1.rdstate = (formattedSentry impl is).stream.rdstate.or (st.or Iostate.failbit) := by
  simp only [extractClamped, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  simp only [he, hk, ite_true]
  simp only [clampedBody, hg, clamp_above h h₂]
  simp only [finishInput, setGcount, formattedOpts, ite_false, localError, Bool.false_eq_true, Istream.setstate_rdstate, Iostate.or_goodbit]
  constructor <;> simp only [Istream.setstate_rdbuf]

/-- [istream.formatted.arithmetic]/2-3: the stored value is always within the
bounds (when they are consistent): a successful parse is clamped, a failed
one yields `mn`. -/
theorem extractClamped_range {impl : Impl} {ng : NumGet C T E B Int} {mn mx : Int} (h : mn ≤ mx)
    (is : Istream C T E B) :
    mn ≤ (extractClamped impl ng mn mx is).2.2 ∧ (extractClamped impl ng mn mx is).2.2 ≤ mx := by
  simp only [extractClamped, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · exact ⟨by simp, h⟩
  · split
    · rw [clampedBody]
      split
      · exact ⟨by simp, h⟩
      · rename_i st is' lval hg
        exact clamp_range lval mn mx h
    · exact ⟨by simp, h⟩

/-! ### [istream.formatted.arithmetic]/4-6: extended floating-point types -/

/-- [istream.formatted.arithmetic]/6: the code fragment for an extended
floating-point type with rank `r`: the facet parses a value of `FP` (the
standard type chosen by `fpOfRank r`), which is clamped to
`[-max, max]` (`numeric_limits<T>::max()`), setting `failbit` when clamped,
and converted to the extended type. -/
def extFPBody (ng : NumGet C T E B Int) (mx : Int) (is : Istream C T E B) : Body C T E B Int :=
  clampedBody ng (-mx) mx is

/-- [istream.formatted.arithmetic]/4-6: `operator>>(extended-floating-point-type& val)`
for an extended type whose rank is at most that of `long double`. -/
def extractExtFP (impl : Impl) (r : Nat) (ng : NumGet C T E B Int) (mx : Int) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Int :=
  if 3 < r then (is, none, 0)
  else inputFunction impl formattedOpts (extFPBody ng mx) (-mx) is

/-- [istream.formatted.arithmetic]/6: for a type not larger than `long double`,
the extractor is a formatted input function. -/
theorem extractExtFP_formatted {impl : Impl} {r : Nat} (hr : ¬ ExtFPLarge r) (ng : NumGet C T E B Int) (mx : Int) :
    FormattedInputFunction impl (extractExtFP impl r ng mx) := by
  refine ⟨extFPBody ng mx, -mx, ?_⟩
  funext is
  simp only [extractExtFP, if_neg (show ¬ 3 < r from hr)]

/-- [istream.formatted.arithmetic]/6: an in-range parsed value is stored unchanged. -/
theorem extractExtFP_in_range {impl : Impl} {r : Nat} (hr : ¬ ExtFPLarge r) {ng : NumGet C T E B Int} {mx lval : Int}
    {is is' : Istream C T E B} {st : Iostate} (h₁ : -mx ≤ lval) (h₂ : lval ≤ mx)
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hg : ng.get (formattedSentry impl is).stream Iostate.goodbit = .ok (st, is', lval)) :
    (extractExtFP impl r ng mx is).2.2 = lval := by
  simp only [extractExtFP, if_neg (show ¬ 3 < r from hr)]
  exact extractClamped_in_range h₁ h₂ he hk hg |>.1

/-- [istream.formatted.arithmetic]/6: a parsed value above `max` is clamped to `max` with `failbit`. -/
theorem extractExtFP_above {impl : Impl} {r : Nat} (hr : ¬ ExtFPLarge r) {ng : NumGet C T E B Int} {mx lval : Int}
    {is is' : Istream C T E B} {st : Iostate} (h : mx < lval) (h₂ : -mx ≤ lval)
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hg : ng.get (formattedSentry impl is).stream Iostate.goodbit = .ok (st, is', lval)) :
    (extractExtFP impl r ng mx is).2.2 = mx := by
  simp only [extractExtFP, if_neg (show ¬ 3 < r from hr)]
  exact extractClamped_above h h₂ he hk hg |>.1

end CppStd.Iostreams.Part04
