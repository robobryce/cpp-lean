import CppStd.Iostreams.Part05.Inserters
import CppStd.Iostreams.Part05.Manip

/-!
# [std.manip], [ext.manip] and [quoted.manip]: `<iomanip>` manipulators

The standard manipulators acting on `ios_base` data, the extended
manipulators for money and time, and the quoted-string manipulators.

Draft: `source/iostreams.tex`, lines 7153–7711.
-/

namespace CppStd.Iostreams.Part05

open StreambufVirtual

variable {charT Loc SB : Type}

/-! ## [std.manip]: standard manipulators -/

/-- The manipulators of [std.manip] (the header `<iomanip>`). -/
inductive StdManipulator (charT : Type) where
  /-- `resetiosflags(fmtflags mask)` ([std.manip]/2). -/
  | resetiosflags : FmtFlags → StdManipulator charT
  /-- `setiosflags(fmtflags mask)` ([std.manip]/3). -/
  | setiosflags : FmtFlags → StdManipulator charT
  /-- `setbase(int base)` ([std.manip]/4). -/
  | setbase : Int → StdManipulator charT
  /-- `setfill(char_type c)` ([std.manip]/5). -/
  | setfill : charT → StdManipulator charT
  /-- `setprecision(int n)` ([std.manip]/6). -/
  | setprecision : Int → StdManipulator charT
  /-- `setw(int n)` ([std.manip]/7). -/
  | setw : Int → StdManipulator charT
  deriving Repr

/-- `str.setf(fmtflags(0), mask)`: resets the flags in `mask`
([std.manip]/2, the function `f`). -/
def resetiosflagsAction (mask : FmtFlags) (s : OstreamState charT Loc SB) :
    OstreamState charT Loc SB :=
  { s with flags := FmtFlags.setfMasked s.flags 0 mask }

/-- `str.setf(mask)`: sets the flags in `mask` ([std.manip]/3, the function `f`). -/
def setiosflagsAction (mask : FmtFlags) (s : OstreamState charT Loc SB) :
    OstreamState charT Loc SB :=
  { s with flags := FmtFlags.setf s.flags mask }

/-- The base selected by `setbase(base)`: `oct` for `8`, `dec` for `10`,
`hex` for `16`, and `fmtflags(0)` otherwise ([std.manip]/4, the function `f`). -/
def setbaseFlags (base : Int) : FmtFlags :=
  if base = 8 then FmtFlags.oct else if base = 10 then FmtFlags.dec
  else if base = 16 then FmtFlags.hex else 0

/-- `str.setf(base == 8 ? oct : base == 10 ? dec : base == 16 ? hex : fmtflags(0), basefield)`
([std.manip]/4, the function `f`). -/
def setbaseAction (base : Int) (s : OstreamState charT Loc SB) : OstreamState charT Loc SB :=
  { s with flags := FmtFlags.setfMasked s.flags (setbaseFlags base) FmtFlags.basefield }

/-- `str.fill(c)` ([std.manip]/5, the function `f`). -/
def setfillAction (c : charT) (s : OstreamState charT Loc SB) : OstreamState charT Loc SB :=
  { s with fill := c }

/-- `str.precision(n)` ([std.manip]/6, the function `f`). -/
def setprecisionAction (n : Int) (s : OstreamState charT Loc SB) : OstreamState charT Loc SB :=
  { s with precision := n.toNat }

/-- `str.width(n)` ([std.manip]/7, the function `f`). -/
def setwAction (n : Int) (s : OstreamState charT Loc SB) : OstreamState charT Loc SB :=
  s.setWidth n.toNat

/-- The effect of a standard manipulator on a stream: the function `f` of the
corresponding paragraph, applied to the stream (seen as an `ios_base`). -/
def stdManipAction : StdManipulator charT → OstreamState charT Loc SB → OstreamState charT Loc SB
  | .resetiosflags mask, s => resetiosflagsAction mask s
  | .setiosflags mask, s => setiosflagsAction mask s
  | .setbase base, s => setbaseAction base s
  | .setfill c, s => setfillAction c s
  | .setprecision n, s => setprecisionAction n s
  | .setw n, s => setwAction n s

/-- `out << m` for a standard manipulator: "behaves as if it called
`f(out, ...)`"; the expression has type `basic_ostream<charT, traits>&` and
value `out` ([std.manip]/2–7). -/
def applyStdManip (m : StdManipulator charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) := .ok (stdManipAction m s)

/-- The manipulators never throw and return the stream. -/
theorem applyStdManip_ok (m : StdManipulator charT) (s : OstreamState charT Loc SB) :
    applyStdManip m s = .ok (stdManipAction m s) := rfl

/-- [std.manip]/2: `resetiosflags(mask)` clears `mask` in `flags()`
(`setf(fmtflags(0), mask)` is `unsetf(mask)`). -/
theorem resetiosflagsAction_flags (mask : FmtFlags) (s : OstreamState charT Loc SB) :
    (resetiosflagsAction mask s).flags = FmtFlags.unsetf s.flags mask := by
  simp only [resetiosflagsAction, FmtFlags.setfMasked, FmtFlags.unsetf]
  rw [Nat.zero_and, Nat.or_zero]

/-- [std.manip]/2: the cleared flags are indeed cleared. -/
theorem resetiosflagsAction_clears (mask : FmtFlags) (s : OstreamState charT Loc SB) :
    (resetiosflagsAction mask s).flags &&& mask = 0 := by
  rw [resetiosflagsAction_flags, FmtFlags.unsetf_and]

/-- [std.manip]/3: `setiosflags(mask)` sets `mask` in `flags()`. -/
theorem setiosflagsAction_flags (mask : FmtFlags) (s : OstreamState charT Loc SB) :
    (setiosflagsAction mask s).flags = s.flags ||| mask := rfl

/-- [std.manip]/4: `setbase` sets `basefield` to the selected base and clears
the other base bits. -/
theorem setbaseAction_flags (base : Int) (s : OstreamState charT Loc SB) :
    (setbaseAction base s).flags = FmtFlags.setfMasked s.flags (setbaseFlags base) FmtFlags.basefield :=
  rfl

theorem setbaseFlags_8 : setbaseFlags 8 = FmtFlags.oct := by simp [setbaseFlags]
theorem setbaseFlags_10 : setbaseFlags 10 = FmtFlags.dec := by simp [setbaseFlags]
theorem setbaseFlags_16 : setbaseFlags 16 = FmtFlags.hex := by simp [setbaseFlags]
theorem setbaseFlags_other {base : Int} (h₁ : base ≠ 8) (h₂ : base ≠ 10) (h₃ : base ≠ 16) :
    setbaseFlags base = 0 := by
  simp only [setbaseFlags, h₁, h₂, h₃]
  rfl

/-- After `setbase(8)`, `basefield` is exactly `oct`. -/
theorem setbaseAction_basefield_8 (s : OstreamState charT Loc SB) :
    (setbaseAction 8 s).flags &&& FmtFlags.basefield = FmtFlags.oct := by
  rw [setbaseAction_flags, setbaseFlags_8, FmtFlags.setfMasked_and]
  simp [FmtFlags.basefield_eq, FmtFlags.oct, FmtFlags.bit]

/-- After `setbase(10)`, `basefield` is exactly `dec`. -/
theorem setbaseAction_basefield_10 (s : OstreamState charT Loc SB) :
    (setbaseAction 10 s).flags &&& FmtFlags.basefield = FmtFlags.dec := by
  rw [setbaseAction_flags, setbaseFlags_10, FmtFlags.setfMasked_and]
  simp [FmtFlags.basefield_eq, FmtFlags.dec, FmtFlags.bit]

/-- After `setbase(16)`, `basefield` is exactly `hex`. -/
theorem setbaseAction_basefield_16 (s : OstreamState charT Loc SB) :
    (setbaseAction 16 s).flags &&& FmtFlags.basefield = FmtFlags.hex := by
  rw [setbaseAction_flags, setbaseFlags_16, FmtFlags.setfMasked_and]
  simp [FmtFlags.basefield_eq, FmtFlags.hex, FmtFlags.bit]

/-- [std.manip]/5: `setfill(c)` sets the fill character. -/
theorem setfillAction_fill (c : charT) (s : OstreamState charT Loc SB) :
    (setfillAction c s).fill = c := rfl

/-- [std.manip]/6: `setprecision(n)` sets the precision. -/
theorem setprecisionAction_precision (n : Int) (s : OstreamState charT Loc SB) :
    (setprecisionAction n s).precision = n.toNat := rfl

/-- [std.manip]/7: `setw(n)` sets the field width. -/
theorem setwAction_width (n : Int) (s : OstreamState charT Loc SB) :
    (setwAction n s).width = n.toNat := rfl

/-- None of the standard manipulators changes the error state, the buffer or
`exceptions()`. -/
theorem stdManipAction_state (m : StdManipulator charT) (s : OstreamState charT Loc SB) :
    (stdManipAction m s).rdstate = s.rdstate ∧
      (stdManipAction m s).rdbuf = s.rdbuf ∧
      (stdManipAction m s).exceptions = s.exceptions := by
  cases m <;> simp [stdManipAction, resetiosflagsAction, setiosflagsAction, setbaseAction,
    setfillAction, setprecisionAction, setwAction, OstreamState.setWidth] 

/-! ## [ext.manip]: extended manipulators -/

/-- The header `<iomanip>` manipulators for money and time ([ext.manip]/1). -/
inductive ExtManipulator where
  /-- `get_money(moneyT& mon, bool intl = false)` ([ext.manip]/2–4). -/
  | get_money : Bool → ExtManipulator
  /-- `put_money(const moneyT& mon, bool intl = false)` ([ext.manip]/5–6). -/
  | put_money : Bool → ExtManipulator
  /-- `get_time(tm* tmb, const charT* fmt)` ([ext.manip]/7–8). -/
  | get_time : List charT → ExtManipulator
  /-- `put_time(const tm* tmb, const charT* fmt)` ([ext.manip]/9–10). -/
  | put_time : List charT → ExtManipulator
  deriving Repr

/-- [ext.manip]/2, /5: the type `moneyT` is either `long double` or a
specialization of `basic_string`. -/
inductive MoneyKind where
  /-- `long double`. -/
  | longDouble
  /-- `basic_string<charT, traits, Allocator>` for some arguments. -/
  | basicString
  deriving Repr, DecidableEq

/-- [ext.manip]/2, /5: the mandate on `moneyT`. -/
def moneyKindOk : MoneyKind → Bool := fun _ => true

/-- A `money_put<charT, ostreambuf_iterator<charT, traits>>` facet as an
abstract operation ([ext.manip]/6, the call `mp.put(Iter(str.rdbuf()), intl, str, str.fill(), mon)`)
returning the end iterator. -/
structure MoneyPutFacet (charT Loc SB mon : Type) where
  put : OstreambufIterator SB → Bool → IosBaseView charT Loc → charT → mon →
    Outcome (OstreambufIterator SB)

/-- The generation step of `put_money` ([ext.manip]/6, the function `f`):
calls the facet's `put` with `str.fill()`; if the end iterator is failed,
`setstate(badbit)`. -/
def putMoneyGen (facet : MoneyPutFacet charT Loc SB mon) (intl : Bool) (mon : mon)
    (s₁ : OstreamState charT Loc SB) : OutputAttempt charT Loc SB :=
  match facet.put ⟨s₁.rdbuf⟩ intl (s₁.iosBaseView) s₁.fill mon with
  | .error e => .threw e
  | .ok it =>
    if it.failed then match s₁.setstate IosState.badbit with
      | .error e => .propagates e
      | .ok s₂ => .ok s₂
    else .ok { s₁ with rdbuf := it.sbuf }

/-- `out << put_money(mon, intl)` ([ext.manip]/6): behaves as a formatted
output function of `out` that calls `f(out, mon, intl)`; the expression has
type `basic_ostream<charT, traits>&` and value `out`. -/
def putMoney (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (facet : MoneyPutFacet charT Loc SB mon) (mon : mon) (intl : Bool)
    (s : OstreamState charT Loc SB) : Outcome (OstreamState charT Loc SB) :=
  formattedOutput impl ops u s fun s₁ => match putMoneyGen facet intl mon s₁ with
    | .ok s₂ => .ok (false, s₂)
    | .threw e => .error e
    | .propagates e => .error e

/-- [ext.manip]/6: if the facet succeeds, the stream is updated with the end
iterator's buffer and the error state is untouched. -/
theorem putMoney_of_success (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : MoneyPutFacet charT Loc SB mon) (mon : mon) (intl : Bool)
    (s : OstreamState charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB} {sb sb' : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hi : facet.put ⟨some sb⟩ intl (s₁.iosBaseView) s₁.fill mon = .ok ⟨some sb'⟩) :
    putMoney impl ops u facet mon intl s =
      .ok (sentryDtor ops u sen { s₁ with rdbuf := some sb' }) := by
  rw [putMoney]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [putMoneyGen, hs, hi, OstreambufIterator.failed, Option.isNone_some, Bool.false_eq_true,
    ite_false]

/-- [ext.manip]/6: if the end iterator is failed, `setstate(badbit)` is called. -/
theorem putMoney_of_failed (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : MoneyPutFacet charT Loc SB mon) (mon : mon) (intl : Bool)
    (s : OstreamState charT Loc SB) {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB} {sb : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hi : facet.put ⟨some sb⟩ intl (s₁.iosBaseView) s₁.fill mon = .ok ⟨none⟩)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    putMoney impl ops u facet mon intl s = .ok (sentryDtor ops u sen s₂) := by
  rw [putMoney]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [putMoneyGen, hs, hi, OstreambufIterator.failed, Option.isNone_none, ite_true, hst]

/-- A `time_put<charT, ostreambuf_iterator<charT, traits>>` facet as an
abstract operation ([ext.manip]/10, the call
`tp.put(Iter(str.rdbuf()), str, str.fill(), tmb, fmt, fmt + traits::length(fmt))`). -/
structure TimePutFacet (charT Loc SB tm : Type) where
  put : OstreambufIterator SB → IosBaseView charT Loc → charT → tm → List charT →
    Outcome (OstreambufIterator SB)

/-- The generation step of `put_time` ([ext.manip]/10, the function `f`). -/
def putTimeGen (facet : TimePutFacet charT Loc SB tm) (tmb : tm) (fmt : List charT)
    (s₁ : OstreamState charT Loc SB) : OutputAttempt charT Loc SB :=
  match facet.put ⟨s₁.rdbuf⟩ (s₁.iosBaseView) s₁.fill tmb fmt with
  | .error e => .threw e
  | .ok it =>
    if it.failed then match s₁.setstate IosState.badbit with
      | .error e => .propagates e
      | .ok s₂ => .ok s₂
    else .ok { s₁ with rdbuf := it.sbuf }

/-- `out << put_time(tmb, fmt)` ([ext.manip]/10): behaves as if it called
`f(out, tmb, fmt)`; the expression has type `basic_ostream<charT, traits>&`
and value `out`. -/
def putTime (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (facet : TimePutFacet charT Loc SB tm) (tmb : tm) (fmt : List charT)
    (s : OstreamState charT Loc SB) : Outcome (OstreamState charT Loc SB) :=
  formattedOutput impl ops u s fun s₁ => match putTimeGen facet tmb fmt s₁ with
    | .ok s₂ => .ok (false, s₂)
    | .threw e => .error e
    | .propagates e => .error e

/-- [ext.manip]/10: if the facet succeeds, the stream is updated with the end
iterator's buffer and the error state is untouched. -/
theorem putTime_of_success (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : TimePutFacet charT Loc SB tm) (tmb : tm) (fmt : List charT)
    (s : OstreamState charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB} {sb sb' : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hi : facet.put ⟨some sb⟩ (s₁.iosBaseView) s₁.fill tmb fmt = .ok ⟨some sb'⟩) :
    putTime impl ops u facet tmb fmt s =
      .ok (sentryDtor ops u sen { s₁ with rdbuf := some sb' }) := by
  rw [putTime]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [putTimeGen, hs, hi, OstreambufIterator.failed, Option.isNone_some, Bool.false_eq_true,
    ite_false]

/-- [ext.manip]/10: if the end iterator is failed, `setstate(badbit)` is called. -/
theorem putTime_of_failed (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : TimePutFacet charT Loc SB tm) (tmb : tm) (fmt : List charT)
    (s : OstreamState charT Loc SB) {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB} {sb : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hi : facet.put ⟨some sb⟩ (s₁.iosBaseView) s₁.fill tmb fmt = .ok ⟨none⟩)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    putTime impl ops u facet tmb fmt s = .ok (sentryDtor ops u sen s₂) := by
  rw [putTime]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [putTimeGen, hs, hi, OstreambufIterator.failed, Option.isNone_none, ite_true, hst]

/-- The error-state rule shared by the input-side extended manipulators
(`get_money`, `get_time`): `if (goodbit != err) str.setstate(err)`
([ext.manip]/4, /8). -/
def setStateIfErr (str : OstreamState charT Loc SB) (err : IosState) :
    Outcome (OstreamState charT Loc SB) :=
  if err ≠ IosState.goodbit then str.setstate err else .ok str

theorem setStateIfErr_good (str : OstreamState charT Loc SB) :
    setStateIfErr str IosState.goodbit = .ok str := by
  simp [setStateIfErr, IosState.goodbit]

theorem setStateIfErr_err (str : OstreamState charT Loc SB) {err : IosState}
    (h : err ≠ IosState.goodbit) :
    setStateIfErr str err = str.setstate err := by
  simp only [setStateIfErr]
  split
  · rfl
  · rename_i hneg
    exact absurd (Classical.byContradiction hneg) h

/-- The `get_money` extraction: a formatted input function whose facet call
reports `err` ([ext.manip]/4, the function `f`). The facet itself is
abstract: it is given the input iterator, `intl`, the stream and fills `mon`. -/
structure MoneyGetFacet (charT Loc SB mon : Type) where
  get : Bool → OstreamState charT Loc SB → Outcome (IosState × mon)

/-- `in >> get_money(mon, intl)` ([ext.manip]/3–4): a formatted input function
calling the facet; if `err != goodbit`, `setstate(err)`. The result is the
stream state and the extracted amount. -/
def getMoney (facet : MoneyGetFacet charT Loc SB mon) (intl : Bool)
    (str : OstreamState charT Loc SB) : Outcome (OstreamState charT Loc SB × mon) :=
  match facet.get intl str with
  | .error e => .error e
  | .ok (err, mon) => (setStateIfErr str err).map (fun s' => (s', mon))

theorem getMoney_of_good (facet : MoneyGetFacet charT Loc SB mon) (intl : Bool)
    (str : OstreamState charT Loc SB) {mon : mon} (h : facet.get intl str = .ok (IosState.goodbit, mon)) :
    getMoney facet intl str = .ok (str, mon) := by
  simp only [getMoney, h, setStateIfErr_good]
  rfl

theorem getMoney_of_err (facet : MoneyGetFacet charT Loc SB mon) (intl : Bool)
    (str : OstreamState charT Loc SB) {err : IosState} {mon : mon}
    (h : facet.get intl str = .ok (err, mon)) (herr : err ≠ IosState.goodbit) :
    getMoney facet intl str = (str.setstate err).map (fun s' => (s', mon)) := by
  simp only [getMoney, h, setStateIfErr_err str herr]

/-- The `get_time` extraction ([ext.manip]/8, the function `f`): the facet
`time_get` is given the format range `[fmt, fmt + length)`. -/
structure TimeGetFacet (charT Loc SB : Type) where
  get : OstreamState charT Loc SB → List charT → Outcome IosState

/-- `in >> get_time(tmb, fmt)` ([ext.manip]/8). -/
def getTime (facet : TimeGetFacet charT Loc SB) (str : OstreamState charT Loc SB)
    (fmt : List charT) : Outcome (OstreamState charT Loc SB) :=
  match facet.get str fmt with
  | .error e => .error e
  | .ok err => setStateIfErr str err

theorem getTime_of_good (facet : TimeGetFacet charT Loc SB) (str : OstreamState charT Loc SB)
    (fmt : List charT) (h : facet.get str fmt = .ok IosState.goodbit) :
    getTime facet str fmt = .ok str := by
  simp only [getTime, h, setStateIfErr_good]

theorem getTime_of_err (facet : TimeGetFacet charT Loc SB) (str : OstreamState charT Loc SB)
    (fmt : List charT) {err : IosState} (h : facet.get str fmt = .ok err)
    (herr : err ≠ IosState.goodbit) : getTime facet str fmt = str.setstate err := by
  simp only [getTime, h, setStateIfErr_err str herr]

/-! ## [quoted.manip]: quoted manipulators -/

/-- The character sequence `seq` produced by `out << quoted(s, delim, escape)`
([quoted.manip]/2): `delim`, each character of `s` preceded by `escape` when it
equals `escape` or `delim`, then `delim`. -/
def quotedSeq [DecidableEq charT] (delim escape : charT) (s : List charT) : List charT :=
  [delim] ++ s.flatMap (fun c => if c = escape ∨ c = delim then [escape, c] else [c]) ++ [delim]

/-- The number of characters in `s` that need escaping. -/
def escapeCount [DecidableEq charT] (delim escape : charT) : List charT → Nat
  | [] => 0
  | c :: cs => (if c = escape ∨ c = delim then 1 else 0) + escapeCount delim escape cs

/-- The escaped body of `seq` has one character per character of `s` plus
one `escape` per escaped character. -/
theorem escapedLength [DecidableEq charT] (delim escape : charT) (s : List charT) :
    (s.flatMap (fun c => if c = escape ∨ c = delim then [escape, c] else [c])).length =
      s.length + escapeCount delim escape s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, escapeCount, List.length_cons]
    by_cases h : c = escape ∨ c = delim
    · simp only [h, ite_true, List.length_cons, List.length_nil]; omega
    · simp only [h, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil]; omega

theorem quotedSeq_length [DecidableEq charT] (delim escape : charT) (s : List charT) :
    (quotedSeq delim escape s).length = s.length + 2 + escapeCount delim escape s := by
  simp only [quotedSeq, List.length_append, List.length_cons, List.length_nil, escapedLength]
  omega

/-- Every character of `seq` is `delim`, `escape`, or a character of `s`. -/
theorem quotedSeq_mem [DecidableEq charT] (delim escape : charT) (s : List charT) {c : charT}
    (h : c ∈ quotedSeq delim escape s) : c = delim ∨ c = escape ∨ c ∈ s := by
  simp only [quotedSeq, List.mem_append, List.mem_singleton] at h
  by_cases hd : c ∈ List.flatMap (fun a => if a = escape ∨ a = delim then [escape, a] else [a]) s
  · rcases List.mem_flatMap.1 hd with ⟨d, hdc, hm⟩
    by_cases hde : d = escape ∨ d = delim
    · simp only [hde, ite_true, List.mem_cons] at hm
      rcases hm with hm | hm | hm
      · exact Or.inr (Or.inl hm)
      · subst hm
        exact Or.inr (Or.inr hdc)
      · exact absurd hm (List.not_mem_nil)
    · simp only [hde, Bool.false_eq_true, ite_false, List.mem_cons] at hm
      rcases hm with hm | hm
      · subst hm
        exact Or.inr (Or.inr hdc)
      · exact absurd hm (List.not_mem_nil)
  · simp only [hd, or_false] at h
    rcases h with h | h <;> exact Or.inl h

/-- The padded sequence of `quoted` has `max(width(), x)` characters, where
`x` is the initial length of `seq` ([quoted.manip]/2: "`n` is the larger of
`out.width()` and `x`"). -/
theorem quoted_padded_length [DecidableEq charT] (delim escape fill : charT) (s : List charT)
    (width : Nat) (left : Bool) :
    (pad fill width left (quotedSeq delim escape s)).length =
      max width (s.length + 2 + escapeCount delim escape s) := by
  rw [pad_length, quotedSeq_length]

/-- `out << quoted(s, delim, escape)` ([quoted.manip]/2): a formatted output
function of `out` forming `seq`, padding it as in [ostream.formatted]/3 and
inserting it as if by `out.rdbuf()->sputn(seq, n)` with `n = max(width(), x)`;
then `out.width(0)` is called. -/
def quotedInserter [DecidableEq charT] (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (delim escape : charT) (s : List charT) (str : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  insertCharSeq impl ops u (quotedSeq delim escape s) str

/-- [quoted.manip]/2: the result is `out` with field width `0` when the
insertion did not throw. -/
theorem quotedInserter_width_zero [DecidableEq charT] (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (delim escape : charT) (s : List charT)
    (str : OstreamState charT Loc SB) {sen : Sentry} {s₁ s' : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops str = .ok (sen, s₁)) (hg : sen.ok = true)
    (hno : ∀ e, insertCharSeqGen ops
      (pad s₁.fill s₁.width (padsAfter s₁) (quotedSeq delim escape s)) s₁ ≠ .error e)
    (h : quotedInserter impl ops u delim escape s str = .ok s') : s'.width = 0 :=
  insertCharSeq_width_zero impl ops u _ str hc hg hno h

/-- The extraction `in >> quoted(s, delim, escape)` ([quoted.manip]/3): when
the first character is `delim`, characters are extracted until an unescaped
`delim` or `!in`, with `escape` introducing the next character; the final
`delim` is discarded. Returns the extracted characters and the remaining
input; `none` models `!in` occurring before the closing delimiter. -/
def unquote [DecidableEq charT] (delim escape : charT) :
    List charT → Option (List charT × List charT)
  | [] => none
  | [c] => if c = escape then none else if c = delim then some ([], []) else none
  | c :: d :: cs' =>
      if c = escape then (unquote delim escape cs').map (fun p => (d :: p.1, p.2))
      else if c = delim then some ([], d :: cs')
      else (unquote delim escape (d :: cs')).map (fun p => (c :: p.1, p.2))

/-- An empty input is `!in`: no closing delimiter is reached. -/
theorem unquote_nil [DecidableEq charT] (delim escape : charT) :
    unquote delim escape [] = none := rfl

/-- The closing delimiter ends the extraction and is discarded. -/
theorem unquote_delim [DecidableEq charT] (delim escape : charT) (h : escape ≠ delim)
    (cs' : List charT) :
    unquote delim escape (delim :: escape :: cs') = some ([], escape :: cs') := by
  simp only [unquote, Ne.symm h, Bool.false_eq_true, ite_false]
  rfl

theorem unquote_delim' [DecidableEq charT] (delim escape : charT) (h : escape ≠ delim)
    {d : charT} (cs' : List charT) :
    unquote delim escape (delim :: d :: cs') = some ([], d :: cs') := by
  simp only [unquote, Ne.symm h, Bool.false_eq_true, ite_false]
  rfl

/-- A lone delimiter closes an empty string. -/
theorem unquote_delim_single [DecidableEq charT] (delim escape : charT) (h : escape ≠ delim) :
    unquote delim escape [delim] = some ([], []) := by
  simp only [unquote, Ne.symm h, Bool.false_eq_true, ite_false]
  rfl

/-- An escape character introduces the next character, even a `delim`. -/
theorem unquote_escape [DecidableEq charT] (delim escape : charT) (d : charT) (cs' : List charT) :
    unquote delim escape (escape :: d :: cs') =
      (unquote delim escape cs').map (fun p => (d :: p.1, p.2)) := by
  simp only [unquote]
  rfl

/-- An ordinary character is appended and the extraction continues. -/
theorem unquote_cons [DecidableEq charT] (delim escape : charT) {c d : charT} (cs' : List charT)
    (h₁ : c ≠ escape) (h₂ : c ≠ delim) :
    unquote delim escape (c :: d :: cs') =
      (unquote delim escape (d :: cs')).map (fun p => (c :: p.1, p.2)) := by
  simp only [unquote, h₁, h₂, Bool.false_eq_true, ite_false]

end CppStd.Iostreams.Part05
