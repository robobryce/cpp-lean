import CppStd.Iostreams.Part05.General

/-!
# [ostream.cons], [ostream.assign] and [ostream.sentry]

Construction, destruction, move assignment and swap of `basic_ostream`, and
the `basic_ostream::sentry` class that does exception-safe prefix and suffix
operations for the output functions.

Draft: `source/iostreams.tex`, lines 6090–6268.
-/

namespace CppStd.Iostreams.Part05

open StreambufVirtual

variable {charT Loc SB : Type}

/-! ## [ostream.cons] Constructors -/

/-- `explicit basic_ostream(basic_streambuf<charT, traits>* sb)`
([ostream.cons]/1–2): initializes the base class subobject with
`basic_ios<charT, traits>::init(sb)`. `loc` is a copy of `locale()` and
`widenSpace` is `widen(' ')`, both parameters of [basic.ios.cons]. -/
def OstreamState.construct (loc : Loc) (widenSpace : charT) (sb : Option SB) :
    OstreamState charT Loc SB :=
  OstreamState.init loc widenSpace sb

/-- [ostream.cons]/2: postcondition `rdbuf() == sb`. -/
theorem OstreamState.construct_rdbuf (loc : Loc) (w : charT) (sb : Option SB) :
    (OstreamState.construct loc w sb).rdbuf = sb := rfl

/-- The construction is exactly the `init` postcondition table. -/
theorem OstreamState.construct_eq_init (loc : Loc) (w : charT) (sb : Option SB) :
    OstreamState.construct loc w sb = OstreamState.init loc w sb := rfl

/-- [ostream.cons]/1 via Table [basic.ios.cons]: after construction
`rdstate()` is `goodbit` for a non-null buffer and `badbit` for a null one. -/
theorem OstreamState.construct_rdstate (loc : Loc) (w : charT) (sb : Option SB) :
    (OstreamState.construct loc w sb).rdstate =
      if sb.isSome then IosState.goodbit else IosState.badbit := rfl

/-- A stream constructed on a null buffer is not good. -/
theorem OstreamState.construct_not_good (loc : Loc) (w : charT) (sb : Option SB) :
    (OstreamState.construct loc w (none : Option SB)).good = false := by
  simp [OstreamState.construct, OstreamState.good, OstreamState.init, IosState.badbit, IosState.goodbit]

/-- [ostream.cons]/3: `basic_ostream(basic_ostream&& rhs)` move constructs from
the rvalue `rhs` by default constructing the base class and calling
`basic_ios<charT, traits>::move(rhs)`. -/
def OstreamState.moveConstruct (rhs : OstreamState charT Loc SB) :
    OstreamState charT Loc SB :=
  rhs.moveFrom

/-- The new stream has the state `rhs` had, except that `rdbuf()` is null
([basic.ios.cons] `move`). -/
theorem OstreamState.moveConstruct_rdbuf (rhs : OstreamState charT Loc SB) :
    (rhs.moveConstruct).rdbuf = none := rfl

theorem OstreamState.moveConstruct_state (rhs : OstreamState charT Loc SB) :
    (rhs.moveConstruct).flags = rhs.flags ∧ (rhs.moveConstruct).tie = rhs.tie ∧
    (rhs.moveConstruct).fill = rhs.fill ∧ (rhs.moveConstruct).rdstate = rhs.rdstate ∧
    (rhs.moveConstruct).width = rhs.width := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [ostream.cons]/4: `virtual ~basic_ostream()` performs no operations on
`rdbuf()`: destruction leaves every observable unchanged. -/
def OstreamState.destroy (s : OstreamState charT Loc SB) : OstreamState charT Loc SB := s

theorem OstreamState.destroy_rdbuf (s : OstreamState charT Loc SB) :
    (s.destroy).rdbuf = s.rdbuf := rfl

theorem OstreamState.destroy_id (s : OstreamState charT Loc SB) : s.destroy = s := rfl

/-! ## [ostream.assign] Assignment and swap -/

/-- `basic_ostream& operator=(basic_ostream&& rhs)` ([ostream.assign]/1–2):
equivalent to `swap(rhs)`; the result is `*this`. -/
def OstreamState.moveAssign (a b : OstreamState charT Loc SB) :
    OstreamState charT Loc SB :=
  (a.swapWith b).1

theorem OstreamState.moveAssign_eq_swap (a b : OstreamState charT Loc SB) :
    a.moveAssign b = (a.swapWith b).1 := rfl

/-- After move assignment `*this` keeps its buffer and has the state `rhs`
had ([basic.ios.cons] `swap`). -/
theorem OstreamState.moveAssign_rdbuf (a b : OstreamState charT Loc SB) :
    (a.moveAssign b).rdbuf = a.rdbuf := rfl

theorem OstreamState.moveAssign_state (a b : OstreamState charT Loc SB) :
    (a.moveAssign b).flags = b.flags ∧ (a.moveAssign b).fill = b.fill ∧
    (a.moveAssign b).rdstate = b.rdstate ∧ (a.moveAssign b).tie = b.tie :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `void swap(basic_ostream& rhs)` ([ostream.assign]/3): calls
`basic_ios<charT, traits>::swap(rhs)`, exchanging the states except for the
buffers. -/
def OstreamState.ostreamSwap (a b : OstreamState charT Loc SB) :
    OstreamState charT Loc SB × OstreamState charT Loc SB :=
  a.swapWith b

theorem OstreamState.ostreamSwap_eq (a b : OstreamState charT Loc SB) :
    a.ostreamSwap b = a.swapWith b := rfl

theorem OstreamState.ostreamSwap_rdbuf (a b : OstreamState charT Loc SB) :
    (a.ostreamSwap b).1.rdbuf = a.rdbuf ∧ (a.ostreamSwap b).2.rdbuf = b.rdbuf :=
  a.swapWith_rdbuf b

/-! ## [ostream.sentry] Class `basic_ostream::sentry` -/

/-- `basic_ostream<charT, traits>::sentry` ([ostream.sentry]/1): responsible
for doing exception safe prefix and suffix operations. The only member is the
exposition-only `ok_`. -/
structure Sentry where
  /-- exposition-only `bool ok_`. -/
  ok : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `explicit operator bool() const` ([ostream.sentry]/5): returns `ok_`. -/
def Sentry.toBool (sen : Sentry) : Bool := sen.ok

theorem Sentry.toBool_eq (sen : Sentry) : sen.toBool = sen.ok := rfl

/-- The implementation-dependent choices of the `sentry` constructor: the
footnotes to [ostream.sentry]/2 allow it to skip the `os.tie()->flush()` call
when it can determine that no synchronization is necessary, and to perform
additional implementation-dependent operations (which may throw, e.g. through
`setstate(failbit)`). -/
structure SentryImpl (charT Loc SB : Type) where
  /-- Whether synchronization of the tied stream is necessary. -/
  syncNecessary : OstreamState charT Loc SB → Bool
  /-- Additional implementation-dependent preparation. -/
  extraPrep : OstreamState charT Loc SB → Outcome (OstreamState charT Loc SB)

/-- `os.tie()->flush()`: the tied stream is synchronized through its stream
buffer; a failure indication affects the tied stream, not `os`; an exception
propagates. -/
def flushTie (ops : StreambufOps charT SB) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  match s.tie with
  | none => .ok s
  | some tb =>
    match ops.pubsync tb with
    | .error e => .error e
    | .ok _ => .ok s

/-- `explicit sentry(basic_ostream& os)` ([ostream.sentry]/2): if
`os.good()` is nonzero, prepares for formatted or unformatted output (flushing
the tied stream when synchronization is necessary); afterwards `ok_` is `true`
iff `os.good()` is `true`. -/
def sentryCtor (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (s : OstreamState charT Loc SB) : Outcome (Sentry × OstreamState charT Loc SB) :=
  if s.good then
    match (if impl.syncNecessary s then flushTie ops s else .ok s) with
    | .error e => .error e
    | .ok s₁ =>
      match impl.extraPrep s₁ with
      | .error e => .error e
      | .ok s' => .ok (⟨s'.good⟩, s')
  else
    .ok (⟨false⟩, s)

/-- The postcondition of [ostream.sentry]/2: `ok_ == (os.good() after
preparation)`. -/
theorem sentryCtor_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (s : OstreamState charT Loc SB) {sen : Sentry} {s' : OstreamState charT Loc SB}
    (h : sentryCtor impl ops s = .ok (sen, s')) : sen.ok = s'.good := by
  simp only [sentryCtor] at h
  by_cases hg : s.good = true
  · rw [ite_eq_left hg] at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · cases h; rfl
  · rw [ite_eq_right hg] at h
    cases h; simp [hg]

/-- A stream that is not good gets a `false` sentry and is left untouched. -/
theorem sentryCtor_not_good (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (s : OstreamState charT Loc SB) (h : s.good = false) :
    sentryCtor impl ops s = .ok (⟨false⟩, s) := by
  simp only [sentryCtor, h, Bool.false_eq_true, ite_false]

/-- If the stream is good and the preparation leaves it good and does not
throw, the sentry is `true`. -/
theorem sentryCtor_good (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (s : OstreamState charT Loc SB) (hg : s.good = true)
    (h₁ : (if impl.syncNecessary s then flushTie ops s else .ok s) = .ok s₁)
    (h₂ : impl.extraPrep s₁ = .ok s') (h' : s'.good = true) :
    sentryCtor impl ops s = .ok (⟨true⟩, s') := by
  simp only [sentryCtor, hg, ite_eq_left, h₁, h₂, h']

/-- An exception during preparation (e.g. `ios_base::failure` from
`setstate(failbit)`) propagates out of the constructor. -/
theorem sentryCtor_error (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (s : OstreamState charT Loc SB) (hg : s.good = true) (e : Exn)
    (h : impl.extraPrep s₁ = .error e)
    (h₁ : (if impl.syncNecessary s then flushTie ops s else .ok s) = .ok s₁) :
    sentryCtor impl ops s = .error e := by
  simp only [sentryCtor, hg, ite_eq_left, h₁, h]

/-- Whether the destructor's condition holds:
`(os.flags() & unitbuf) && !uncaught_exceptions() && os.good()`. -/
def sentryDtorCondition (uncaughtExceptions : Bool) (s : OstreamState charT Loc SB) : Bool :=
  FmtFlags.has s.flags FmtFlags.unitbuf && !uncaughtExceptions && s.good

/-- `~sentry()` ([ostream.sentry]/3): if the condition holds, calls
`os.rdbuf()->pubsync()`; if that returns `-1` or exits via an exception, sets
`badbit` in `os.rdstate()` without propagating an exception. Never throws. -/
def sentryDtor (ops : StreambufOps charT SB) (uncaughtExceptions : Bool)
    (sen : Sentry) (s : OstreamState charT Loc SB) : OstreamState charT Loc SB :=
  if sentryDtorCondition uncaughtExceptions s then
    match s.rdbuf with
    | none => s.setStateDirect IosState.badbit
    | some sb =>
      match ops.pubsync sb with
      | .ok r => if r = -1 then s.setStateDirect IosState.badbit else s
      | .error _ => s.setStateDirect IosState.badbit
  else
    s

/-- The destructor does not consult `ok_`: it is specified on `os` alone. -/
theorem sentryDtor_ok_irrelevant (ops : StreambufOps charT SB) (u : Bool)
    (sen₁ sen₂ : Sentry) (s : OstreamState charT Loc SB) :
    sentryDtor ops u sen₁ s = sentryDtor ops u sen₂ s := rfl

/-- If the condition does not hold, the destructor does nothing. -/
theorem sentryDtor_of_not_condition (ops : StreambufOps charT SB) (u : Bool)
    (sen : Sentry) (s : OstreamState charT Loc SB)
    (h : sentryDtorCondition u s = false) : sentryDtor ops u sen s = s := by
  simp only [sentryDtor, h, Bool.false_eq_true, ite_false]

/-- If the condition holds and `pubsync` succeeds, the state is unchanged. -/
theorem sentryDtor_of_sync_ok (ops : StreambufOps charT SB) (u : Bool)
    (sen : Sentry) (s : OstreamState charT Loc SB) (sb : SB)
    (h : sentryDtorCondition u s = true) (hs : s.rdbuf = some sb)
    (hr : ops.pubsync sb = Except.ok r) (hr' : r ≠ -1) :
    sentryDtor ops u sen s = s := by
  unfold sentryDtor
  rw [ite_eq_left h, hs]
  simp only
  rw [hr]
  simp only
  rw [ite_eq_right hr']

/-- If the condition holds and `pubsync` fails, `badbit` is set (and nothing
is thrown: the result is a state). -/
theorem sentryDtor_of_sync_fail (ops : StreambufOps charT SB) (u : Bool)
    (sen : Sentry) (s : OstreamState charT Loc SB) (sb : SB)
    (h : sentryDtorCondition u s = true) (hs : s.rdbuf = some sb)
    (hr : ops.pubsync sb = Except.ok (-1)) :
    sentryDtor ops u sen s = s.setStateDirect IosState.badbit := by
  unfold sentryDtor
  rw [ite_eq_left h, hs]
  simp only
  rw [hr]
  simp only
  simp

/-- If the condition holds and `pubsync` throws, `badbit` is set and the
exception is not propagated. -/
theorem sentryDtor_of_sync_throw (ops : StreambufOps charT SB) (u : Bool)
    (sen : Sentry) (s : OstreamState charT Loc SB) (sb : SB) (e : Exn)
    (h : sentryDtorCondition u s = true) (hs : s.rdbuf = some sb)
    (hr : ops.pubsync sb = .error e) :
    sentryDtor ops u sen s = s.setStateDirect IosState.badbit := by
  unfold sentryDtor
  rw [ite_eq_left h, hs]
  simp only
  rw [hr]

/-- In every case where the destructor sets a bit it sets exactly `badbit`,
and `rdbuf()` is untouched. -/
theorem sentryDtor_rdstate (ops : StreambufOps charT SB) (u : Bool)
    (sen : Sentry) (s : OstreamState charT Loc SB) :
    (sentryDtor ops u sen s).rdstate = s.rdstate ∨
      (sentryDtor ops u sen s).rdstate = s.rdstate ||| IosState.badbit := by
  unfold sentryDtor
  by_cases h : sentryDtorCondition u s = true
  · rw [ite_eq_left h]
    rcases hr : s.rdbuf with _ | sb
    · rw [OstreamState.setStateDirect, hr]; exact Or.inr rfl
    · simp only
      cases hp : ops.pubsync sb with
      | error e => simp only; exact Or.inr rfl
      | ok r =>
        simp only
        by_cases hr' : r = -1
        · rw [ite_eq_left hr']; exact Or.inr rfl
        · rw [ite_eq_right hr']; exact Or.inl rfl
  · rw [ite_eq_right h]; exact Or.inl rfl

theorem sentryDtor_rdbuf (ops : StreambufOps charT SB) (u : Bool)
    (sen : Sentry) (s : OstreamState charT Loc SB) :
    (sentryDtor ops u sen s).rdbuf = s.rdbuf := by
  unfold sentryDtor
  by_cases h : sentryDtorCondition u s = true
  · rw [ite_eq_left h]
    rcases hr : s.rdbuf with _ | sb
    · rw [OstreamState.setStateDirect, hr]
    · simp only
      cases hp : ops.pubsync sb with
      | error e => exact hr
      | ok r =>
        simp only
        by_cases hr' : r = -1
        · rw [ite_eq_left hr']; exact hr
        · rw [ite_eq_right hr']; exact hr
  · rw [ite_eq_right h]

end CppStd.Iostreams.Part05
