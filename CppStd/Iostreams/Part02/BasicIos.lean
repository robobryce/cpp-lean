import CppStd.Core
import CppStd.Iostreams.Part02.Bitmask
import CppStd.Iostreams.Part02.Types
import CppStd.Iostreams.Part02.IosTypes
import CppStd.Iostreams.Part02.IosBase

/-!
# [ios]: class template `basic_ios` — [ios.overview], [basic.ios.cons], [basic.ios.members], [iostate.flags]

The abstract state of a `basic_ios<charT, traits>` object: its `ios_base` base
class subobject, the associated `basic_streambuf` pointer, the tied output
stream pointer, the error state, the exception mask and the fill character.
`basic_streambuf<charT, traits>*` is modelled as `Option SB`, the tied
`basic_ostream<charT, traits>*` as `Option OS`, `charT` as a type parameter and
the `ctype<charT>` facet lookup as a function from locales.
-/

namespace CppStd.Iostreams.Part02

/-- [facet.ctype.general]: the members of `ctype<charT>` that `basic_ios` uses. -/
structure CType (charT : Type) where
  /-- `widen(c)`: translate a `char` to `charT`. -/
  widen : Char → charT
  /-- `narrow(c, dfault)`: translate `charT` to `char`, `dfault` if no mapping. -/
  narrow : charT → Char → Char
  deriving Inhabited

/-- `basic_ios` ([ios.overview]): the member objects of [basic.ios.cons] Table
[basic.ios.cons] and the `ios_base` base class subobject. -/
structure BasicIos (L SB OS charT : Type) where
  /-- The `ios_base` base class subobject. -/
  base : IosBase L
  /-- `rdbuf()`: `nullptr` is `none`. -/
  rdbuf : Option SB
  /-- `tie()`: `nullptr` is `none`. -/
  tie : Option OS
  /-- `rdstate()`. -/
  rdstate : Iostate
  /-- `exceptions()`. -/
  exceptions : Iostate
  /-- `fill()`. -/
  fill : charT
  deriving Inhabited

namespace BasicIos

variable {L SB OS charT : Type}

/-! ### [basic.ios.cons] Constructors -/

/-- [basic.ios.cons]/2: `basic_ios()` leaves the member objects uninitialized;
the object shall be initialized by calling `init` before its first use or
destruction, otherwise the behavior is undefined. -/
def defaultCtor (u : BasicIos L SB OS charT) : BasicIos L SB OS charT :=
  { u with base := IosBase.ctor u.base }

/-- [basic.ios.cons]/2: using an object before `init` is undefined behavior. -/
def useBeforeInitIsUB (s : BasicIos L SB OS charT) : BehaviorClass :=
  behaviorUnless s.base.initialized

/-- [basic.ios.cons]/4: `void init(basic_streambuf<charT, traits>* sb)` assigns
initial values to the member objects as in Table [basic.ios.cons]; `space` is
`widen(' ')`. -/
def init (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) : BasicIos L SB OS charT :=
  { base := { flags := FmtFlags.initFlags, precision := 6, width := 0, loc := none,
              iarray := [], parray := [], callbacks := u.base.callbacks, initialized := true },
    rdbuf := sb, tie := none,
    rdstate := if sb.isNone then Iostate.badbit else Iostate.goodbit,
    exceptions := Iostate.goodbit, fill := space }

/-- [basic.ios.cons]/1: `explicit basic_ios(basic_streambuf<charT, traits>* sb)`
assigns initial values to its member objects by calling `init(sb)`. -/
def ctor (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) : BasicIos L SB OS charT :=
  init u sb space

theorem ctor_eq_init (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    ctor u sb space = init u sb space := rfl

/-- [basic.ios.cons]/3: `~basic_ios()` does not destroy `rdbuf()`: the stream
buffer is left as it was. -/
def dtor (s : BasicIos L SB OS charT) : Option SB := s.rdbuf

theorem dtor_keeps_rdbuf (s : BasicIos L SB OS charT) : dtor s = s.rdbuf := rfl

/-- Table [basic.ios.cons]: the postconditions of `init()`, as rows
(accessor, value). -/
def initTable : List (String × String) :=
  [("rdbuf()", "sb"), ("tie()", "0"), ("rdstate()", "goodbit if sb is not a null pointer, otherwise badbit"),
   ("exceptions()", "goodbit"), ("flags()", "skipws | dec"), ("width()", "0"), ("precision()", "6"),
   ("fill()", "widen(' ')"), ("getloc()", "a copy of the value returned by locale()"),
   ("iarray", "a null pointer"), ("parray", "a null pointer")]

/-- Table [basic.ios.cons] holds after `init`. -/
theorem init_rdbuf (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).rdbuf = sb := rfl
theorem init_tie (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).tie = none := rfl
theorem init_rdstate (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).rdstate = if sb.isNone then Iostate.badbit else Iostate.goodbit := rfl
theorem init_rdstate_nonnull (u : BasicIos L SB OS charT) (sb : SB) (space : charT) :
    (init u (some sb) space).rdstate = Iostate.goodbit := rfl
theorem init_rdstate_null (u : BasicIos L SB OS charT) (space : charT) :
    (init u none space).rdstate = Iostate.badbit := rfl
theorem init_exceptions (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).exceptions = Iostate.goodbit := rfl
theorem init_flags (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).base.flags = Bitmask.union FmtFlags.skipws FmtFlags.dec := rfl
theorem init_width (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).base.width = 0 := rfl
theorem init_precision (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).base.precision = 6 := rfl
theorem init_fill (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).fill = space := rfl
/-- `getloc()` is a copy of `locale()`: nothing has been imbued, so `getloc()`
returns the global locale. -/
theorem init_getloc (env : IosEnv L) (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).base.loc = none ∧ IosBase.getloc env (init u sb space).base = env.globalLocale :=
  ⟨rfl, IosBase.getloc_no_imbue env _ rfl⟩
theorem init_iarray (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).base.iarray = [] := rfl
theorem init_parray (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).base.parray = [] := rfl
/-- After `init`, the object is initialized: use is no longer undefined. -/
theorem init_initialized (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).base.initialized = true := rfl
theorem init_not_ub (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    useBeforeInitIsUB (init u sb space) = .defined := rfl

/-- `init` keeps the callbacks registered on the base object. -/
theorem init_keeps_callbacks (u : BasicIos L SB OS charT) (sb : Option SB) (space : charT) :
    (init u sb space).base.callbacks = u.base.callbacks := rfl

/-! ### [iostate.flags] Flags functions -/

/-- [iostate.flags]/10: `bool fail() const`: `true` if `failbit` or `badbit` is set in `rdstate()` (checking `badbit` too is historical practice, footnote). -/
def fail (s : BasicIos L SB OS charT) : Bool :=
  Bitmask.mem .failbit s.rdstate || Bitmask.mem .badbit s.rdstate
/-- [iostate.flags]/1: `explicit operator bool() const` returns `!fail()`. -/
def opBool (s : BasicIos L SB OS charT) : Bool := !fail s
/-- [iostate.flags]/2: `bool operator!() const` returns `fail()`. -/
def opNot (s : BasicIos L SB OS charT) : Bool := fail s
/-- [iostate.flags]/3: `iostate rdstate() const` returns the error state of the
stream buffer. -/
def getRdstate (s : BasicIos L SB OS charT) : Iostate := s.rdstate
/-- [iostate.flags]/6: `bool good() const` returns `rdstate() == 0`. -/
def good (s : BasicIos L SB OS charT) : Bool := Bitmask.isZero s.rdstate
/-- [iostate.flags]/7: `bool eof() const`: `true` if `eofbit` is set. -/
def eof (s : BasicIos L SB OS charT) : Bool := Bitmask.mem .eofbit s.rdstate
/-- [iostate.flags]/9: `bool bad() const`: `true` if `badbit` is set. -/
def bad (s : BasicIos L SB OS charT) : Bool := Bitmask.mem .badbit s.rdstate
/-- [iostate.flags]/11: `iostate exceptions() const`. -/
def exceptionsGet (s : BasicIos L SB OS charT) : Iostate := s.exceptions

theorem opBool_def (s : BasicIos L SB OS charT) : opBool s = !fail s := rfl
theorem opNot_def (s : BasicIos L SB OS charT) : opNot s = fail s := rfl
theorem good_iff (s : BasicIos L SB OS charT) : good s = true ↔ s.rdstate = Iostate.goodbit :=
  Iostate.eq_zero_iff_eq_goodbit s.rdstate
theorem eof_iff (s : BasicIos L SB OS charT) : eof s = true ↔ Bitmask.mem .eofbit s.rdstate = true := Iff.rfl
theorem fail_iff (s : BasicIos L SB OS charT) :
    fail s = true ↔ (Bitmask.mem .failbit s.rdstate = true ∨ Bitmask.mem .badbit s.rdstate = true) := by
  simp only [fail, Bool.or_eq_true]
theorem bad_iff (s : BasicIos L SB OS charT) : bad s = true ↔ Bitmask.mem .badbit s.rdstate = true := Iff.rfl
/-- `good()` implies neither `fail()` nor `eof()` nor `bad()`. -/
theorem fail_of_not_good (s : BasicIos L SB OS charT) (h : good s = true) : fail s = false := by
  rw [good_iff] at h
  simp only [fail, h, Iostate.goodbit, Bitmask.mem_empty, Bool.false_or]
/-- `operator bool` is `false` exactly when `fail()` is `true`. -/
theorem opBool_false_iff_fail (s : BasicIos L SB OS charT) : opBool s = false ↔ fail s = true := by
  cases hf : fail s <;> simp [opBool, hf]
/-- `good()` after `init` with a non-null buffer; `bad()` after `init` with null. -/
theorem init_good (u : BasicIos L SB OS charT) (sb : SB) (space : charT) :
    good (init u (some sb) space) = true := by simp [good, init, Iostate.goodbit_isZero]
theorem init_null_bad (u : BasicIos L SB OS charT) (space : charT) :
    bad (init u none space) = true ∧ fail (init u none space) = true ∧ opBool (init u none space) = false := by
  simp [bad, fail, opBool, init, Iostate.badbit, Bitmask.mem_singleton]

/-- The state that `clear` would assign. -/
@[simp] def clearState (s : BasicIos L SB OS charT) (state : Iostate) : Iostate :=
  Bitmask.union state (if s.rdbuf.isNone then Iostate.badbit else Iostate.goodbit)

/-- [iostate.flags]/4–5: `void clear(iostate state = goodbit)`. If
`((state | (rdbuf() ? goodbit : badbit)) & exceptions()) == 0` it returns,
setting `rdstate()` accordingly; otherwise it throws an object of class
`ios_base::failure` constructed with implementation-defined argument values
(`mkFailure`). -/
def clear (mkFailure : Failure) (s : BasicIos L SB OS charT) (state : Iostate) :
    Except Failure (BasicIos L SB OS charT) :=
  match Bitmask.overlaps (clearState s state) s.exceptions with
  | true => .error mkFailure
  | false => .ok { s with rdstate := clearState s state }

theorem clearState_nonnull (s : BasicIos L SB OS charT) (sb : SB) (state : Iostate) (h : s.rdbuf = some sb) :
    clearState s state = state := by simp [clearState, h, Iostate.goodbit, Bitmask.union_empty]
theorem clearState_null (s : BasicIos L SB OS charT) (state : Iostate) (h : s.rdbuf = none) :
    clearState s state = Bitmask.union state Iostate.badbit := by simp [clearState, h]

/-- On success, `clear` returns the argument with `rdstate()` set to `clearState`
and everything else unchanged. -/
theorem clear_ok_state (mkFailure : Failure) (s : BasicIos L SB OS charT) (st : Iostate)
    (t : BasicIos L SB OS charT) (h : clear mkFailure s st = .ok t) :
    t = { s with rdstate := clearState s st } := by
  simp only [clear] at h
  cases hov : Bitmask.overlaps (clearState s st) s.exceptions with
  | true => rw [hov] at h; exact absurd h (by simp)
  | false => rw [hov] at h; simp only [Except.ok.injEq] at h; exact h.symm

/-- On success, `clear` sets `rdstate()` to `clearState` and leaves `rdbuf()`. -/
theorem clear_ok_rdstate (mkFailure : Failure) (s : BasicIos L SB OS charT) (st : Iostate)
    (t : BasicIos L SB OS charT) (h : clear mkFailure s st = .ok t) :
    t.rdstate = clearState s st ∧ t.rdbuf = s.rdbuf := by
  rw [clear_ok_state mkFailure s st t h]; exact ⟨rfl, rfl⟩

/-- [iostate.flags]/5 `Ensures`: if `rdbuf() != 0` then `state == rdstate()`. -/
theorem clear_ensures_nonnull (mkFailure : Failure) (s : BasicIos L SB OS charT) (sb : SB)
    (state : Iostate) (h : s.rdbuf = some sb) (t : BasicIos L SB OS charT)
    (hok : clear mkFailure s state = .ok t) : t.rdstate = state := by
  rw [clear_ok_rdstate mkFailure s state t hok |>.1, clearState_nonnull s sb state h]
/-- [iostate.flags]/5 `Ensures`: if `rdbuf() == 0` then `rdstate() == (state | ios_base::badbit)`. -/
theorem clear_ensures_null (mkFailure : Failure) (s : BasicIos L SB OS charT) (state : Iostate)
    (h : s.rdbuf = none) (t : BasicIos L SB OS charT) (hok : clear mkFailure s state = .ok t) :
    t.rdstate = Bitmask.union state Iostate.badbit := by
  rw [clear_ok_rdstate mkFailure s state t hok |>.1, clearState_null s state h]

/-- `clear` throws exactly when the new state overlaps `exceptions()`. -/
theorem clear_throws_iff (mkFailure : Failure) (s : BasicIos L SB OS charT) (state : Iostate) :
    clear mkFailure s state = Except.error mkFailure ↔
      Bitmask.overlaps (clearState s state) s.exceptions = true := by
  simp only [clear]
  cases hov : Bitmask.overlaps (clearState s state) s.exceptions <;> simp

/-- [iostate.flags]/6: `void setstate(iostate state)` calls `clear(rdstate() | state)`,
which may throw `ios_base::failure`. -/
def setstate (mkFailure : Failure) (s : BasicIos L SB OS charT) (state : Iostate) :
    Except Failure (BasicIos L SB OS charT) :=
  clear mkFailure s (Bitmask.union s.rdstate state)

theorem setstate_eq_clear (mkFailure : Failure) (s : BasicIos L SB OS charT) (state : Iostate) :
    setstate mkFailure s state = clear mkFailure s (Bitmask.union s.rdstate state) := rfl

/-- `setstate` never throws when `exceptions()` is zero (`goodbit`). -/
theorem setstate_noexcept_goodbit (mkFailure : Failure) (s : BasicIos L SB OS charT)
    (h : s.exceptions = Iostate.goodbit) (state : Iostate) :
    ∃ s', setstate mkFailure s state = .ok s' := by
  simp only [setstate_eq_clear, clear, h]
  have hov : Bitmask.overlaps (clearState s (Bitmask.union s.rdstate state)) Iostate.goodbit = false := by
    simp only [Bitmask.overlaps, Bitmask.isZero, Iostate.goodbit, Bitmask.inter_empty]
    rfl
  rw [hov]
  exact ⟨_, rfl⟩

/-- [iostate.flags]/12–13: `void exceptions(iostate except)` calls `clear(rdstate())`
and then ensures `except == exceptions()`; it may throw. -/
def exceptionsSet (mkFailure : Failure) (s : BasicIos L SB OS charT) (except : Iostate) :
    Except Failure (BasicIos L SB OS charT) :=
  (clear mkFailure s s.rdstate).map (fun s' => { s' with exceptions := except })

theorem exceptionsSet_eq_clear (mkFailure : Failure) (s : BasicIos L SB OS charT) (except : Iostate) :
    exceptionsSet mkFailure s except = (clear mkFailure s s.rdstate).map (fun s' => { s' with exceptions := except }) := rfl

/-- [iostate.flags]/13 `Ensures`: on success, `except == exceptions()`. -/
theorem exceptionsSet_ensures (mkFailure : Failure) (s : BasicIos L SB OS charT) (except : Iostate)
    (s' : BasicIos L SB OS charT) (h : exceptionsSet mkFailure s except = .ok s') : s'.exceptions = except := by
  simp only [exceptionsSet_eq_clear] at h
  cases hc : clear mkFailure s s.rdstate with
  | error e => rw [hc] at h; simp only [Except.map] at h; cases h
  | ok t => rw [hc] at h; simp only [Except.map, Except.ok.injEq] at h; rw [← h]

/-- `exceptions(except)` throws exactly when `clear(rdstate())` throws. -/
theorem exceptionsSet_throws_iff (mkFailure : Failure) (s : BasicIos L SB OS charT) (except : Iostate) :
    exceptionsSet mkFailure s except = Except.error mkFailure ↔
      Bitmask.overlaps (clearState s s.rdstate) s.exceptions = true := by
  simp only [exceptionsSet_eq_clear, Except.map, clear]
  cases hov : Bitmask.overlaps (clearState s s.rdstate) s.exceptions <;> simp

/-! ### [basic.ios.members] Member functions -/

/-- [basic.ios.members]/1: `basic_ostream<charT, traits>* tie() const`: the
output sequence that is tied to (synchronized with) the sequence controlled by
the stream buffer. -/
def getTie (s : BasicIos L SB OS charT) : Option OS := s.tie

/-- [basic.ios.members]/2: `tie(basic_ostream<charT, traits>* tiestr)` requires
that if `tiestr` is not null it is not reachable by traversing the tied-stream
list from `tiestr->tie()`; ensures `tiestr == tie()` and returns the previous
value. -/
def tieSet (s : BasicIos L SB OS charT) (tiestr : Option OS) : Option OS × BasicIos L SB OS charT :=
  (s.tie, { s with tie := tiestr })

/-- Reachability through the chain of tied streams: `Reaches tieOf target start`
holds if `target` is `start` or can be reached from `start` by following `tieOf`. -/
inductive TieReaches (tieOf : OS → Option OS) (target : OS) : Option OS → Prop where
  /-- The chain starts at the target. -/
  | here : TieReaches tieOf target (some target)
  /-- One more step along the chain of tied streams. -/
  | step (o : OS) (next : Option OS) : tieOf o = next → TieReaches tieOf target next →
      TieReaches tieOf target (some o)
  /-- A null pointer ends the chain. -/
  | nil : False → TieReaches tieOf target none

/-- [basic.ios.members]/3: if `tiestr` is not null, `tiestr` is not reachable by traversing the linked list of tied stream objects starting from `tiestr->tie()`. -/
def tiePrecondition (tieOf : OS → Option OS) (tiestr : Option OS) : Prop :=
  match tiestr with
  | none => True
  | some o => ¬ TieReaches tieOf o (tieOf o)

theorem tieSet_ensures (s : BasicIos L SB OS charT) (tiestr : Option OS) :
    (tieSet s tiestr).2.tie = tiestr := rfl
theorem tieSet_returns (s : BasicIos L SB OS charT) (tiestr : Option OS) : (tieSet s tiestr).1 = s.tie := rfl
/-- A self tie is excluded by the precondition. -/
theorem tiePrecondition_not_self (tieOf : OS → Option OS) (o : OS) (h : tieOf o = some o) :
    ¬ tiePrecondition tieOf (some o) := by
  simp only [tiePrecondition, h]; exact fun hn => hn (TieReaches.here (tieOf := tieOf) (target := o))
/-- A tie chain of two distinct streams is allowed: tying `a` to `b` when `b` ties to nothing. -/
theorem TieReaches.some_cases {tieOf : OS → Option OS} {t o : OS} (h : TieReaches tieOf t (some o)) :
    o = t ∨ TieReaches tieOf t (tieOf o) := by
  cases h with
  | here => exact Or.inl rfl
  | step _ _ he hr => exact Or.inr (by rw [he]; exact hr)

theorem TieReaches.none_absurd {tieOf : OS → Option OS} {t : OS} (h : TieReaches tieOf t none) : False := by
  cases h with | nil hf => exact hf.elim

/-- A tie chain of two distinct streams is allowed: tying `a` to `b` when `b` ties to nothing. -/
theorem tiePrecondition_two (tieOf : OS → Option OS) (a b : OS) (h1 : tieOf a = some b) (h2 : tieOf b = none)
    (hne : b ≠ a) : tiePrecondition tieOf (some a) := by
  intro hr
  rw [h1] at hr
  cases TieReaches.some_cases hr with
  | inl e => exact hne e
  | inr h' => rw [h2] at h'; exact TieReaches.none_absurd h'

/-- [basic.ios.members]/4: `basic_streambuf<charT, traits>* rdbuf() const`. -/
def getRdbuf (s : BasicIos L SB OS charT) : Option SB := s.rdbuf

/-- [basic.ios.members]/5–7: `rdbuf(basic_streambuf<charT, traits>* sb)` calls
`clear()` and ensures `sb == rdbuf()`; returns the previous value of `rdbuf()`.
The call to `clear()` uses `rdstate()`; it may throw. -/
def rdbufSet (mkFailure : Failure) (s : BasicIos L SB OS charT) (sb : Option SB) :
    Except Failure (Option SB × BasicIos L SB OS charT) :=
  (clear mkFailure { s with rdbuf := sb } s.rdstate).map (fun s' => (s.rdbuf, s'))

theorem rdbufSet_ensures (mkFailure : Failure) (s : BasicIos L SB OS charT) (sb : Option SB)
    (r : Option SB × BasicIos L SB OS charT) (h : rdbufSet mkFailure s sb = .ok r) :
    r.2.rdbuf = sb ∧ r.1 = s.rdbuf := by
  simp only [rdbufSet] at h
  cases hc : clear mkFailure { s with rdbuf := sb } s.rdstate with
  | error e => rw [hc] at h; simp only [Except.map] at h; cases h
  | ok t =>
    rw [hc] at h
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    exact ⟨(clear_ok_rdstate mkFailure _ _ t hc).2, rfl⟩

/-- [basic.ios.members]/8: `locale imbue(const locale& loc)` calls
`ios_base::imbue(loc)` and, if `rdbuf() != 0`, `rdbuf()->pubimbue(loc)`
(`pubImbue`); returns the prior value of `ios_base::imbue()`. -/
def imbue (env : IosEnv L) (pubImbue : SB → L → SB) (s : BasicIos L SB OS charT) (loc : L) :
    L × BasicIos L SB OS charT :=
  let r := IosBase.imbue env s.base loc
  (r.1, { s with base := r.2, rdbuf := s.rdbuf.map (fun sb => pubImbue sb loc) })

theorem imbue_returns (env : IosEnv L) (pubImbue : SB → L → SB) (s : BasicIos L SB OS charT) (loc : L) :
    (imbue env pubImbue s loc).1 = IosBase.getloc env s.base := IosBase.imbue_returns_previous env s.base loc
theorem imbue_base (env : IosEnv L) (pubImbue : SB → L → SB) (s : BasicIos L SB OS charT) (loc : L) :
    (imbue env pubImbue s loc).2.base = (IosBase.imbue env s.base loc).2 := rfl
theorem imbue_pubimbue (env : IosEnv L) (pubImbue : SB → L → SB) (s : BasicIos L SB OS charT) (loc : L) (sb : SB)
    (h : s.rdbuf = some sb) : (imbue env pubImbue s loc).2.rdbuf = some (pubImbue sb loc) := by
  simp [imbue, h]
theorem imbue_no_pubimbue (env : IosEnv L) (pubImbue : SB → L → SB) (s : BasicIos L SB OS charT) (loc : L)
    (h : s.rdbuf = none) : (imbue env pubImbue s loc).2.rdbuf = none := by simp [imbue, h]
theorem imbue_ensures (env : IosEnv L) (pubImbue : SB → L → SB) (s : BasicIos L SB OS charT) (loc : L)
    (h : IosBase.CallbacksKeepLoc env) : IosBase.getloc env (imbue env pubImbue s loc).2.base = loc :=
  IosBase.imbue_ensures env s.base loc h

/-- [basic.ios.members]/9: `char narrow(char_type c, char dfault) const` returns
`use_facet<ctype<char_type>>(getloc()).narrow(c, dfault)`. -/
def narrow (facet : L → CType charT) (env : IosEnv L) (s : BasicIos L SB OS charT) (c : charT)
    (dfault : Char) : Char := (facet (IosBase.getloc env s.base)).narrow c dfault

/-- [basic.ios.members]/10: `char_type widen(char c) const` returns
`use_facet<ctype<char_type>>(getloc()).widen(c)`. -/
def widen (facet : L → CType charT) (env : IosEnv L) (s : BasicIos L SB OS charT) (c : Char) : charT :=
  (facet (IosBase.getloc env s.base)).widen c

/-- [basic.ios.members]/11: `char_type fill() const`: the character used to pad an
output conversion to the specified field width. -/
def getFill (s : BasicIos L SB OS charT) : charT := s.fill

/-- [basic.ios.members]/12: `fill(char_type fillch)` ensures
`traits::eq(fillch, fill())` and returns the previous value of `fill()`. -/
def fillSet (s : BasicIos L SB OS charT) (fillch : charT) : charT × BasicIos L SB OS charT :=
  (s.fill, { s with fill := fillch })

theorem fillSet_ensures (s : BasicIos L SB OS charT) (fillch : charT) : (fillSet s fillch).2.fill = fillch := rfl
theorem fillSet_returns (s : BasicIos L SB OS charT) (fillch : charT) : (fillSet s fillch).1 = s.fill := rfl

/-- The state of `*this` after the `erase_event` callbacks and the copy of the
members, before the `copyfmt_event` callbacks ([basic.ios.members]/17). -/
def copyMembers (deepCopy : PValue → PValue) (external : PValue → Bool)
    (s1 rhs : BasicIos L SB OS charT) : BasicIos L SB OS charT :=
  let pcopy : List (Option PValue) := rhs.base.parray.map
    (fun p => p.map (fun v => if external v then deepCopy v else v))
  let b2 : IosBase L :=
    { flags := rhs.base.flags, precision := rhs.base.precision, width := rhs.base.width, loc := rhs.base.loc,
      iarray := rhs.base.iarray, parray := pcopy, callbacks := rhs.base.callbacks,
      initialized := s1.base.initialized }
  { base := b2, rdbuf := s1.rdbuf, tie := rhs.tie, rdstate := s1.rdstate, exceptions := s1.exceptions,
    fill := rhs.fill }

/-- The state of `*this` just before the final `exceptions(rhs.exceptions())` call. -/
def copyfmtPre (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (s rhs : BasicIos L SB OS charT) : BasicIos L SB OS charT :=
  let s1 := { s with base := IosBase.runCallbacks env .eraseEvent s.base }
  let s2 := copyMembers deepCopy external s1 rhs
  { s2 with base := IosBase.runCallbacks env .copyfmtEvent s2.base }

/-- [basic.ios.members]/15–17: `basic_ios& copyfmt(const basic_ios& rhs)`. If
`this == addressof(rhs)` does nothing. Otherwise: calls each registered callback
pair with `erase_event`; copies all members of `rhs` except `rdstate()`,
`rdbuf()` and `exceptions()`, copying the *contents* of the `iword`/`pword`
arrays (pointer values pointing outside `rhs` to objects destroyed with `rhs`
are replaced by `deepCopy`); calls the callback pairs copied from `rhs` with
`copyfmt_event`; then calls `exceptions(rhs.exceptions())`. -/
def copyfmt (env : IosEnv L) (sameObject : Bool) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (mkFailure : Failure) (s rhs : BasicIos L SB OS charT) : Except Failure (BasicIos L SB OS charT) :=
  if sameObject then
    .ok s
  else
    exceptionsSet mkFailure (copyfmtPre env deepCopy external s rhs) rhs.exceptions

/-- Table [basic.ios.copyfmt]: the postconditions of `copyfmt()`. -/
def copyfmtTable : List (String × String) :=
  [("rdbuf()", "unchanged"), ("tie()", "rhs.tie()"), ("rdstate()", "unchanged"),
   ("exceptions()", "rhs.exceptions()"), ("flags()", "rhs.flags()"), ("width()", "rhs.width()"),
   ("precision()", "rhs.precision()"), ("fill()", "rhs.fill()"), ("getloc()", "rhs.getloc()")]

theorem copyfmt_same (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (mkFailure : Failure) (s : BasicIos L SB OS charT) :
    copyfmt env true deepCopy external mkFailure s s = .ok s := by simp [copyfmt]

/-- On success, `copyfmt` returns the pre-state with `exceptions()` set to `rhs.exceptions()`. -/
theorem copyfmt_parts (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (mkFailure : Failure) (s rhs : BasicIos L SB OS charT) (r : BasicIos L SB OS charT)
    (h : copyfmt env false deepCopy external mkFailure s rhs = .ok r) :
    ∃ t, clear mkFailure (copyfmtPre env deepCopy external s rhs)
        (copyfmtPre env deepCopy external s rhs).rdstate = .ok t ∧
      r = { t with exceptions := rhs.exceptions } := by
  simp only [copyfmt, Bool.false_eq_true, ite_false, exceptionsSet_eq_clear, Except.map] at h
  cases hc : clear mkFailure (copyfmtPre env deepCopy external s rhs)
      (copyfmtPre env deepCopy external s rhs).rdstate with
  | error e => rw [hc] at h; simp only [Except.map] at h; cases h
  | ok t => rw [hc] at h; simp only [Except.map, Except.ok.injEq] at h; exact ⟨t, rfl, h.symm⟩

theorem copyfmtPre_rdbuf (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (s rhs : BasicIos L SB OS charT) : (copyfmtPre env deepCopy external s rhs).rdbuf = s.rdbuf := rfl
theorem copyfmtPre_rdstate (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (s rhs : BasicIos L SB OS charT) : (copyfmtPre env deepCopy external s rhs).rdstate = s.rdstate := rfl
theorem copyfmtPre_tie (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (s rhs : BasicIos L SB OS charT) : (copyfmtPre env deepCopy external s rhs).tie = rhs.tie := rfl
theorem copyfmtPre_fill (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (s rhs : BasicIos L SB OS charT) : (copyfmtPre env deepCopy external s rhs).fill = rhs.fill := rfl

/-- `clearState` only depends on whether `rdbuf()` is null. -/
theorem clearState_congr {s s' : BasicIos L SB OS charT} (st : Iostate) (hr : s.rdbuf = s'.rdbuf) :
    s.clearState st = s'.clearState st := by simp only [clearState, hr]

/-- The callbacks of `env` leave the copied `ios_base` control information
(`flags()`, `precision()`, `width()`, `getloc()`) alone; under this
well-behavedness the `copyfmt` postcondition table is derivable. -/
def CallbacksKeepControl (env : IosEnv L) : Prop :=
  ∀ fn ev s idx, (env.runCallback fn ev s idx).flags = s.flags ∧
    (env.runCallback fn ev s idx).precision = s.precision ∧
    (env.runCallback fn ev s idx).width = s.width ∧ (env.runCallback fn ev s idx).loc = s.loc

theorem foldl_keeps_control (f : IosBase L → CallbackPair → IosBase L)
    (h : ∀ s p, (f s p).flags = s.flags ∧ (f s p).precision = s.precision ∧ (f s p).width = s.width ∧
      (f s p).loc = s.loc) :
    ∀ (ps : List CallbackPair) (s : IosBase L), (List.foldl f s ps).flags = s.flags ∧
      (List.foldl f s ps).precision = s.precision ∧ (List.foldl f s ps).width = s.width ∧
      (List.foldl f s ps).loc = s.loc := by
  intro ps
  induction ps with
  | nil => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    intro s; obtain ⟨e1, e2, e3, e4⟩ := h s p; obtain ⟨i1, i2, i3, i4⟩ := ih (f s p)
    simp only [List.foldl_cons, i1, i2, i3, i4]; exact ⟨e1, e2, e3, e4⟩

theorem copyfmtPre_control (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (s rhs : BasicIos L SB OS charT) (h : CallbacksKeepControl env) :
    (copyfmtPre env deepCopy external s rhs).base.flags = rhs.base.flags ∧
      (copyfmtPre env deepCopy external s rhs).base.width = rhs.base.width ∧
      (copyfmtPre env deepCopy external s rhs).base.precision = rhs.base.precision ∧
      (copyfmtPre env deepCopy external s rhs).base.loc = rhs.base.loc := by
  have hcb := foldl_keeps_control (fun s p => env.runCallback p.fn .copyfmtEvent s p.idx)
    (fun s p => h p.fn .copyfmtEvent s p.idx)
    (copyMembers deepCopy external { s with base := IosBase.runCallbacks env .eraseEvent s.base } rhs).base.callbacks.reverse
    (copyMembers deepCopy external { s with base := IosBase.runCallbacks env .eraseEvent s.base } rhs).base
  simp only [copyfmtPre, IosBase.runCallbacks, copyMembers] at hcb ⊢
  obtain ⟨f1, f2, f3, f4⟩ := hcb
  exact ⟨f1, f3, f2, f4⟩

/-- Table [basic.ios.copyfmt]: each row holds after a successful `copyfmt()`
(row `rdstate()`: `rdstate()` is `clearState s s.rdstate`, which is `s.rdstate`
whenever `rdbuf() != 0`, see `copyfmt_rdstate_unchanged`). -/
theorem copyfmt_table (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (mkFailure : Failure) (s rhs : BasicIos L SB OS charT) (r : BasicIos L SB OS charT)
    (h : copyfmt env false deepCopy external mkFailure s rhs = .ok r) (hc : CallbacksKeepControl env) :
    r.rdbuf = s.rdbuf ∧ r.tie = rhs.tie ∧ r.exceptions = rhs.exceptions ∧
      r.base.flags = rhs.base.flags ∧ r.base.width = rhs.base.width ∧ r.base.precision = rhs.base.precision ∧
      r.fill = rhs.fill ∧ r.base.loc = rhs.base.loc ∧ r.rdstate = clearState s s.rdstate := by
  obtain ⟨t, hcl, hr⟩ := copyfmt_parts env deepCopy external mkFailure s rhs r h
  rw [hr, clear_ok_state mkFailure _ _ t hcl]
  dsimp only
  have h2 := copyfmtPre_control env deepCopy external s rhs hc
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [copyfmtPre_rdbuf]
  · rw [copyfmtPre_tie]
  · rw [h2.1]
  · rw [h2.2.1]
  · rw [h2.2.2.1]
  · rw [copyfmtPre_fill]
  · rw [h2.2.2.2]
  · rw [copyfmtPre_rdstate, clearState_congr _ (copyfmtPre_rdbuf env deepCopy external s rhs)]

/-- [basic.ios.members]/17: the callback pairs that receive `copyfmt_event` are those
copied from `rhs`, so after `copyfmt` the callback list of `*this` has `rhs`'s
list as a prefix. -/
theorem copyfmt_callbacks_copied (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (mkFailure : Failure) (s rhs : BasicIos L SB OS charT) (r : BasicIos L SB OS charT)
    (h : copyfmt env false deepCopy external mkFailure s rhs = .ok r) :
    ∃ e, r.base.callbacks = rhs.base.callbacks ++ e := by
  obtain ⟨t, hcl, hr⟩ := copyfmt_parts env deepCopy external mkFailure s rhs r h
  rw [hr, clear_ok_state mkFailure _ _ t hcl]
  have hpre := IosBase.runCallbacks_callbacks_prefix env .copyfmtEvent
    (copyMembers deepCopy external { s with base := IosBase.runCallbacks env .eraseEvent s.base } rhs).base
  simp only [copyfmtPre, IosBase.runCallbacks] at hpre
  obtain ⟨e, he⟩ := hpre
  exact ⟨e, he⟩

/-- The `iword`/`pword` arrays are copies of the contents of `rhs`'s after the
members are copied; the subsequent `copyfmt_event` callbacks may legitimately
alter them ([basic.ios.members]/18 note). -/
theorem copyMembers_arrays (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (s rhs : BasicIos L SB OS charT) :
    (copyMembers deepCopy external { s with base := IosBase.runCallbacks env .eraseEvent s.base } rhs).base.iarray
        = rhs.base.iarray ∧
      (copyMembers deepCopy external { s with base := IosBase.runCallbacks env .eraseEvent s.base } rhs).base.parray =
        rhs.base.parray.map (fun p => p.map (fun v => if external v then deepCopy v else v)) := ⟨rfl, rfl⟩

/-- Table [basic.ios.copyfmt] row `rdstate()`: unchanged when `rdbuf() != 0`
(the final `exceptions(rhs.exceptions())` call would otherwise add `badbit` to a
null-buffered stream). -/
theorem copyfmt_rdstate_unchanged (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (mkFailure : Failure) (s rhs : BasicIos L SB OS charT) (r : BasicIos L SB OS charT)
    (h : copyfmt env false deepCopy external mkFailure s rhs = .ok r) (hc : CallbacksKeepControl env)
    (sb : SB) (hs : s.rdbuf = some sb) :
    r.rdstate = s.rdstate := by
  rw [(copyfmt_table env deepCopy external mkFailure s rhs r h hc).2.2.2.2.2.2.2.2]
  simp only [clearState, hs, Option.isNone_some, Bool.false_eq_true, ite_false]
  rw [show Iostate.goodbit = Bitmask.empty from rfl, Bitmask.union_empty]

/-- `copyfmt` returns `*this` ([basic.ios.members]/20 `Returns`). -/
theorem copyfmt_returns_this (env : IosEnv L) (deepCopy : PValue → PValue) (external : PValue → Bool)
    (mkFailure : Failure) (s rhs : BasicIos L SB OS charT) (r : BasicIos L SB OS charT)
    (h : copyfmt env false deepCopy external mkFailure s rhs = .ok r) :
    r.rdbuf = s.rdbuf := by
  obtain ⟨t, hcl, hr⟩ := copyfmt_parts env deepCopy external mkFailure s rhs r h
  rw [hr, clear_ok_state mkFailure _ _ t hcl, copyfmtPre_rdbuf]

/-- [basic.ios.members]/21: `void move(basic_ios& rhs)` / `move(basic_ios&& rhs)`:
`*this` has the state that `rhs` had, except that `rdbuf()` returns `nullptr`;
`rhs` is in a valid but unspecified state except that `rhs.rdbuf()` returns the
same value as before and `rhs.tie()` returns `nullptr`. Returns the new pair. -/
def move (rhs : BasicIos L SB OS charT) : BasicIos L SB OS charT × BasicIos L SB OS charT :=
  ({ rhs with rdbuf := none }, { rhs with tie := none })

theorem move_this (rhs : BasicIos L SB OS charT) : (move rhs).1.rdbuf = none := rfl
theorem move_this_state (rhs : BasicIos L SB OS charT) :
    (move rhs).1.base = rhs.base ∧ (move rhs).1.tie = rhs.tie ∧ (move rhs).1.rdstate = rhs.rdstate ∧
      (move rhs).1.exceptions = rhs.exceptions ∧ (move rhs).1.fill = rhs.fill := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem move_rhs_rdbuf (rhs : BasicIos L SB OS charT) : (move rhs).2.rdbuf = rhs.rdbuf := rfl
theorem move_rhs_tie (rhs : BasicIos L SB OS charT) : (move rhs).2.tie = none := rfl

/-- [basic.ios.members]/22: `void swap(basic_ios& rhs) noexcept`: the states of
`*this` and `rhs` are exchanged, except that each keeps its own `rdbuf()`. -/
def swap (s rhs : BasicIos L SB OS charT) : BasicIos L SB OS charT × BasicIos L SB OS charT :=
  ({ rhs with rdbuf := s.rdbuf }, { s with rdbuf := rhs.rdbuf })

theorem swap_rdbuf_kept (s rhs : BasicIos L SB OS charT) : (swap s rhs).1.rdbuf = s.rdbuf ∧ (swap s rhs).2.rdbuf = rhs.rdbuf :=
  ⟨rfl, rfl⟩
theorem swap_exchange (s rhs : BasicIos L SB OS charT) :
    (swap s rhs).1.base = rhs.base ∧ (swap s rhs).1.tie = rhs.tie ∧ (swap s rhs).1.rdstate = rhs.rdstate ∧
      (swap s rhs).1.exceptions = rhs.exceptions ∧ (swap s rhs).1.fill = rhs.fill := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem swap_twice (s rhs : BasicIos L SB OS charT) : swap (swap s rhs).1 (swap s rhs).2 = (s, rhs) := rfl

/-- [basic.ios.members]/23–25: `void set_rdbuf(basic_streambuf<charT, traits>* sb)`
expects `sb != nullptr`, associates `sb` with the stream without calling
`clear()`, ensures `rdbuf() == sb` and throws nothing. -/
def setRdbuf (s : BasicIos L SB OS charT) (sb : SB) : BasicIos L SB OS charT :=
  { s with rdbuf := some sb }

theorem setRdbuf_ensures (s : BasicIos L SB OS charT) (sb : SB) : (setRdbuf s sb).rdbuf = some sb := rfl
/-- `set_rdbuf` does not touch the state (no `clear()`), so `rdstate()` is unchanged. -/
theorem setRdbuf_no_clear (s : BasicIos L SB OS charT) (sb : SB) : (setRdbuf s sb).rdstate = s.rdstate := rfl

end BasicIos
