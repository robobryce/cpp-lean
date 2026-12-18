import CppStd.Iostreams.Part05.Seeks

/-!
# [ostream.formatted]: common requirements and arithmetic inserters

The protocol every formatted output function follows
([ostream.formatted.reqmts]), the padding rule, and the arithmetic inserters
`operator<<` of [ostream.inserters.arithmetic].

Draft: `source/iostreams.tex`, lines 6307–6475.
-/

namespace CppStd.Iostreams.Part05

open StreambufVirtual

variable {charT Loc SB : Type}

/-! ## [ostream.formatted.reqmts] Common requirements -/

/-- What a formatted output function does once its `sentry` returned `true`:
it "endeavors to generate the requested output" and reports whether the
generation failed ([ostream.formatted.reqmts]/1). It may throw. -/
abbrev FormattedGen (charT Loc SB : Type) :=
  OstreamState charT Loc SB → Outcome (Bool × OstreamState charT Loc SB)

/-- [ostream.formatted.reqmts]/1: every formatted output function
  1. constructs a `sentry`; if it converts to `true`, generates the output;
  2. on generation failure calls `setstate(ios_base::failbit)`, which can
     throw;
  3. on an exception during output sets `ios_base::badbit` in the error state
     (without throwing `ios_base::failure`) and rethrows the exception iff
     `(exceptions() & badbit) != 0`;
  4. destroys the `sentry` before leaving (whether or not an exception is
     thrown);
  5. returns `*this` if no exception is thrown.
The state after an exception is not observable, so on that path only the
exception matters. -/
def formattedOutput (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (s : OstreamState charT Loc SB) (gen : FormattedGen charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  match sentryCtor impl ops s with
  | .error e => .error e
  | .ok (sn, st) =>
    match sn.ok with
    | false => .ok (sentryDtor ops uncaughtExceptions sn st)
    | true =>
      match gen st with
      | .error e =>
        match IosState.has (sentryDtor ops uncaughtExceptions sn
            (st.setStateDirect IosState.badbit)).exceptions IosState.badbit with
        | true => .error e
        | false =>
          .ok (sentryDtor ops uncaughtExceptions sn (st.setStateDirect IosState.badbit))
      | .ok (failed, s₂) =>
        match failed with
        | false => .ok (sentryDtor ops uncaughtExceptions sn s₂)
        | true =>
          match s₂.setstate IosState.failbit with
          | .error e => .error e
          | .ok s₃ => .ok (sentryDtor ops uncaughtExceptions sn s₃)

/-- If the `sentry` is `false`, nothing is generated and no state bit is set
by the function itself. -/
theorem formattedOutput_of_not_good (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) (gen : FormattedGen charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = false) :
    formattedOutput impl ops u s gen = .ok (sentryDtor ops u sen s₁) := by
  simp only [formattedOutput, hc, hg]

/-- If generation succeeds, the result is the generated state (after the
`sentry` destructor); no state bit is set. -/
theorem formattedOutput_of_success (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) (gen : FormattedGen charT Loc SB)
    {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .ok (false, s₂)) :
    formattedOutput impl ops u s gen = .ok (sentryDtor ops u sen s₂) := by
  simp only [formattedOutput, hc, hg, hgen]

/-- If generation fails, the function calls `setstate(failbit)`, which may
throw `ios_base::failure`. -/
theorem formattedOutput_of_failure (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) (gen : FormattedGen charT Loc SB)
    {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .ok (true, s₂)) :
    formattedOutput impl ops u s gen =
      (match s₂.setstate IosState.failbit with
      | .error e => .error e
      | .ok s₃ => .ok (sentryDtor ops u sen s₃)) := by
  simp only [formattedOutput, hc, hg, hgen]

/-- `badbit` is set in `x | badbit`. -/
theorem has_badbit_of_or (x : IosState) : (x ||| IosState.badbit).has IosState.badbit = true := by
  rw [IosState.has_or_left]
  exact Bool.or_true _

/-- `failbit` is set in `x | badbit`? No: but `failbit` is set in
`x | failbit`. -/
theorem has_failbit_of_or_badbit (x : IosState) :
    (x ||| IosState.badbit ||| IosState.failbit).has IosState.failbit = true := by
  rw [IosState.has_or_left]
  exact Bool.or_true _

/-- If generation fails and nothing is thrown, `failbit` is set in the result. -/
theorem formattedOutput_failure_sets_failbit (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : FormattedGen charT Loc SB) {sen : Sentry} {s₁ s₂ s' : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .ok (true, s₂))
    (hr : formattedOutput impl ops u s gen = .ok s') :
    IosState.has s'.rdstate IosState.failbit = true := by
  rw [formattedOutput_of_failure impl ops u s gen hc hg hgen] at hr
  split at hr
  · exact absurd hr (by simp)
  · rename_i s₃ heq
    cases hr
    have hfail : IosState.has s₃.rdstate IosState.failbit = true := by
      rw [(OstreamState.clear_of_no_throw heq).1, IosState.has_or_left, IosState.has_or_left]
      simp [IosState.has, IosState.failbit]
    rcases sentryDtor_rdstate ops u sen s₃ with h | h
    · rw [h]; exact hfail
    · rw [h, IosState.has_or_left, hfail]; simp

/-- If the generation step throws, the exception is caught, `badbit` is set,
and the exception is rethrown iff `badbit` is set in `exceptions()`. -/
theorem formattedOutput_of_throw (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) (gen : FormattedGen charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (_hg : sen.ok = true)
    (hgen : gen s₁ = .error e) :
    formattedOutput impl ops u s gen =
      (if IosState.has (sentryDtor ops u sen (s₁.setStateDirect IosState.badbit)).exceptions
          IosState.badbit then .error e
      else .ok (sentryDtor ops u sen (s₁.setStateDirect IosState.badbit))) := by
  simp only [formattedOutput, hc, _hg, hgen]
  cases h : (sentryDtor ops u sen (s₁.setStateDirect IosState.badbit)).exceptions.has
    IosState.badbit <;> simp

/-- Variant of `formattedOutput_of_throw` with the rethrow condition supplied. -/
theorem formattedOutput_of_throw' (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) (gen : FormattedGen charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (_hg : sen.ok = true)
    (hgen : gen s₁ = .error e)
    (hbad : IosState.has (sentryDtor ops u sen (s₁.setStateDirect IosState.badbit)).exceptions
      IosState.badbit = true) :
    formattedOutput impl ops u s gen = .error e := by
  rw [formattedOutput_of_throw impl ops u s gen e hc _hg hgen, hbad]
  rfl

/-- Variant of `formattedOutput_of_throw` where the exception is swallowed. -/
theorem formattedOutput_of_throw_swallow (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : FormattedGen charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (_hg : sen.ok = true)
    (hgen : gen s₁ = .error e)
    (hbad : IosState.has (sentryDtor ops u sen (s₁.setStateDirect IosState.badbit)).exceptions
      IosState.badbit = false) :
    formattedOutput impl ops u s gen =
      .ok (sentryDtor ops u sen (s₁.setStateDirect IosState.badbit)) := by
  rw [formattedOutput_of_throw impl ops u s gen e hc _hg hgen, hbad]
  rfl

/-- The `sentry` destructor never changes `exceptions()`. -/
theorem sentryDtor_exceptions (ops : StreambufOps charT SB) (u : Bool) (sen : Sentry)
    (s : OstreamState charT Loc SB) :
    (sentryDtor ops u sen s).exceptions = s.exceptions := by
  unfold sentryDtor
  split
  · split
    · rfl
    · split
      · split <;> rfl
      · rfl
  · rfl

/-! ### Padding -/

/-- `os.width()` padding as used by the formatted output functions
([ostream.formatted]/3): a sequence is padded (on the right unless
`adjustfield == left`) with `fill()` characters to `width()`. -/
def pad (fill : charT) (width : Nat) (left : Bool) (seq : List charT) : List charT :=
  match left with
  | true => seq ++ List.replicate (width - seq.length) fill
  | false => List.replicate (width - seq.length) fill ++ seq

/-- Padding goes after the sequence unless `adjustfield == left`
([ostream.formatted]/3). -/
def padsAfter (s : OstreamState charT Loc SB) : Bool :=
  !(s.flags &&& FmtFlags.adjustfield == FmtFlags.left)

theorem padsAfter_iff (s : OstreamState charT Loc SB) :
    padsAfter s = true ↔ s.flags &&& FmtFlags.adjustfield ≠ FmtFlags.left := by
  simp [padsAfter]

theorem pad_length (fill : charT) (width : Nat) (left : Bool) (seq : List charT) :
    (pad fill width left seq).length = max width seq.length := by
  cases left <;> simp only [pad, List.length_append, List.length_replicate] <;> omega

theorem pad_left_eq (fill : charT) (width : Nat) (seq : List charT) :
    pad fill width true seq = seq ++ List.replicate (width - seq.length) fill := rfl

theorem pad_right_eq (fill : charT) (width : Nat) (seq : List charT) :
    pad fill width false seq = List.replicate (width - seq.length) fill ++ seq := rfl

/-- A sequence at least `width()` long is not padded ([ostream.formatted]/3). -/
theorem pad_of_long (fill : charT) (width : Nat) (left : Bool) (seq : List charT)
    (h : width ≤ seq.length) : pad fill width left seq = seq := by
  cases left <;> simp [pad_left_eq, pad_right_eq, Nat.sub_eq_zero_of_le h]

/-- Every character of a padded sequence is either from the sequence or the fill. -/
theorem pad_mem (fill : charT) (width : Nat) (left : Bool) (seq : List charT)
    {c : charT} (h : c ∈ pad fill width left seq) : c ∈ seq ∨ c = fill := by
  cases hl : left with
  | true =>
    simp only [hl] at h
    rw [pad_left_eq] at h
    rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_replicate.mp h).2
  | false =>
    simp only [hl] at h
    rw [pad_right_eq] at h
    rcases List.mem_append.mp h with h | h
    · exact Or.inr (List.mem_replicate.mp h).2
    · exact Or.inl h

/-- With width `0` (as set by `width(0)` after an insertion) no padding
is added. -/
theorem pad_zero (fill : charT) (left : Bool) (seq : List charT) :
    pad fill 0 left seq = seq := pad_of_long fill 0 left seq (Nat.zero_le _)

/-! ### The `num_put` facet interface -/

/-- The argument of an arithmetic inserter, as seen by `num_put::do_put`
([ostream.inserters.arithmetic]/1): the value and the conversion it selects. -/
inductive NumPutArg (fp : Type) where
  /-- `bool`. -/
  | bool : Bool → NumPutArg fp
  /-- `long` (or a type converted to it). -/
  | long : Int → NumPutArg fp
  /-- `unsigned long` (or a type converted to it). -/
  | unsignedLong : Nat → NumPutArg fp
  /-- `long long`. -/
  | longLong : Int → NumPutArg fp
  /-- `unsigned long long`. -/
  | unsignedLongLong : Nat → NumPutArg fp
  /-- A floating-point value converted to `double`. -/
  | double : fp → NumPutArg fp
  /-- `long double`. -/
  | longDouble : fp → NumPutArg fp
  /-- `const void*`. -/
  | constVoidPtr : Option Nat → NumPutArg fp

/-- The `ostreambuf_iterator` of [ostream.formatted]: it either designates
the stream buffer or is a failed iterator (no buffer). -/
structure OstreambufIterator (SB : Type) where
  /-- The designated stream buffer, if any. -/
  sbuf : Option SB

/-- An iterator over a stream with no buffer is failed at once
([ostream.iterator.cons], [ostream.inserters.arithmetic]/1). -/
def OstreambufIterator.failed (it : OstreambufIterator SB) : Bool := it.sbuf.isNone

theorem OstreambufIterator_failed_iff (it : OstreambufIterator SB) :
    it.failed = true ↔ it.sbuf = none := by
  simp [OstreambufIterator.failed]

/-- The `ios_base` data the facet has access to (`os` as an `ios_base&`). -/
structure IosBaseView (charT Loc : Type) where
  /-- `flags()`. -/
  flags : FmtFlags
  /-- `precision()`. -/
  precision : Nat
  /-- `width()`. -/
  width : Nat
  /-- `getloc()`. -/
  getloc : Loc

/-- The `ios_base` view of a stream state. -/
def OstreamState.iosBaseView (s : OstreamState charT Loc SB) : IosBaseView charT Loc :=
  { flags := s.flags, precision := s.precision, width := s.width, getloc := s.getloc }

/-- The `num_put` facet's `do_put` as an abstract operation: it writes
characters through the iterator and returns the (possibly rebound or failed)
iterator. -/
structure NumPutFacet (charT Loc SB fp : Type) where
  /-- `do_put(it, b, delim, v)`. -/
  put : SB → IosBaseView charT Loc → NumPutArg fp → Outcome (Option SB)

/-! ### Arithmetic inserters -/

/-- An arithmetic inserter `os << v` ([ostream.inserters.arithmetic]/1), i.e.
`os << v` is `formatted(os, os, v)` with generation by the `num_put` facet. -/
def arithInserter (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (arg : NumPutArg fp) : Outcome (OstreamState charT Loc SB) :=
  formattedOutput impl ops uncaughtExceptions s fun st =>
    match st.rdbuf with
    | none => match st.setstate IosState.badbit with
      | .error e => .error e
      | .ok s₂ => .ok (false, s₂)
    | some sb => match facet.put sb (st.iosBaseView) arg with
      | .error e => .error e
      | .ok none => match st.setstate IosState.badbit with
        | .error e => .error e
        | .ok s₂ => .ok (false, s₂)
      | .ok (some sb') => .ok (false, { st with rdbuf := some sb' })

/-- The formatted output protocol only depends on the generation action's
behavior on the state the `sentry` produced. -/
theorem formattedOutput_congr (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) {gen gen' : FormattedGen charT Loc SB}
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (hc : sentryCtor impl ops s = .ok (sen, s₁))
    (h : gen s₁ = gen' s₁) :
    formattedOutput impl ops u s gen = formattedOutput impl ops u s gen' := by
  simp only [formattedOutput, hc, h]

/-- If the facet succeeds, the inserter leaves the error state alone. -/
theorem arithInserter_of_success (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (arg : NumPutArg fp) {sen : Sentry} {s₁ : OstreamState charT Loc SB} {sb sb' : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hp : facet.put sb (s₁.iosBaseView) arg = .ok (some sb')) :
    arithInserter impl ops u facet s arg =
      .ok (sentryDtor ops u sen { s₁ with rdbuf := some sb' }) := by
  rw [arithInserter]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [hs, hp]

/-- If the facet fails and `setstate(badbit)` does not throw, the inserter
returns with `badbit` set. -/
theorem arithInserter_of_failure_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (arg : NumPutArg fp) {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB} {sb : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hp : facet.put sb (s₁.iosBaseView) arg = .ok none)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    arithInserter impl ops u facet s arg = .ok (sentryDtor ops u sen s₂) := by
  rw [arithInserter]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [hs, hp, hst]

/-- The `sentry` destructor and the direct `badbit` setting leave
`exceptions()` alone. -/
theorem exceptions_after_badbit (ops : StreambufOps charT SB) (u : Bool) (sen : Sentry)
    (s : OstreamState charT Loc SB) :
    IosState.has (sentryDtor ops u sen (s.setStateDirect IosState.badbit)).exceptions
      IosState.badbit = IosState.has s.exceptions IosState.badbit := by
  rw [sentryDtor_exceptions, OstreamState.setStateDirect_exceptions]

/-- If the facet fails and `setstate(badbit)` throws, the exception is
handled by the common rule of [ostream.formatted.reqmts]/1 (the generation
step throws). -/
theorem arithInserter_of_failure_throw (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (arg : NumPutArg fp) {sen : Sentry} {s₁ : OstreamState charT Loc SB} {sb : SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (_hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hp : facet.put sb (s₁.iosBaseView) arg = .ok none)
    (hst : s₁.setstate IosState.badbit = .error e) :
    arithInserter impl ops u facet s arg = formattedOutput impl ops u s fun _ => .error e := by
  rw [arithInserter, formattedOutput_congr impl ops u s (gen' := fun _ => .error e) hc
    (by simp only [hs, hp, hst])]

/-- If the facet itself throws, the exception is handled by the common rule. -/
theorem arithInserter_of_throw (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (arg : NumPutArg fp) {sen : Sentry} {s₁ : OstreamState charT Loc SB} {sb : SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (_hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hp : facet.put sb (s₁.iosBaseView) arg = .error e) :
    arithInserter impl ops u facet s arg = formattedOutput impl ops u s fun _ => .error e := by
  rw [arithInserter, formattedOutput_congr impl ops u s (gen' := fun _ => .error e) hc
    (by simp only [hs, hp])]

/-- If the facet fails and `setstate(badbit)` throws while `badbit` is set in
`exceptions()`, the exception is rethrown. -/
theorem arithInserter_of_failure_rethrow (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (arg : NumPutArg fp) {sen : Sentry} {s₁ : OstreamState charT Loc SB} {sb : SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hp : facet.put sb (s₁.iosBaseView) arg = .ok none)
    (hst : s₁.setstate IosState.badbit = .error e)
    (hbad : IosState.has s₁.exceptions IosState.badbit = true) :
    arithInserter impl ops u facet s arg = .error e := by
  rw [arithInserter_of_failure_throw impl ops u facet s arg (e := e) hc hg hs hp hst,
    formattedOutput_of_throw' impl ops u s _ (sen := sen) (s₁ := s₁) (e := e) hc hg rfl
      (by rw [exceptions_after_badbit]; exact hbad)]

/-- A stream with no buffer: the `ostreambuf_iterator` is failed at once, so
`setstate(badbit)` is called; if that does not throw the function returns
with `badbit` set. -/
theorem arithInserter_of_null_rdbuf (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (arg : NumPutArg fp) {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = none)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    arithInserter impl ops u facet s arg = .ok (sentryDtor ops u sen s₂) := by
  rw [arithInserter]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [hs, hst]

/-- On the common rule's error path the stream has `badbit` set when the
exception is not rethrown. -/
theorem formattedOutput_of_throw_sets_badbit (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : FormattedGen charT Loc SB) {sen : Sentry} {s₁ s' : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .error e)
    (hr : formattedOutput impl ops u s gen = .ok s') :
    IosState.has s'.rdstate IosState.badbit = true := by
  rw [formattedOutput, hc] at hr
  simp only at hr
  simp only [hg, hgen] at hr
  split at hr
  · exact absurd hr (by simp)
  · cases hr
    have hbad : IosState.has (s₁.setStateDirect IosState.badbit).rdstate IosState.badbit = true := by
      exact has_badbit_of_or _
    rcases sentryDtor_rdstate ops u sen (s₁.setStateDirect IosState.badbit) with h | h
    · rw [h]; exact hbad
    · rw [h]; exact has_badbit_of_or _

/-! ## The conversions of [ostream.inserters.arithmetic]/1 -/

/-- The arithmetic inserter parameter types of the synopsis that have
non-trivial conversions. -/
inductive ArithKind where
  | bool | short | unsignedShort | int | unsignedInt | long | unsignedLong
  | longLong | unsignedLongLong | float | double | longDouble | constVoidPtr
  | extFloat (rank : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [ostream.inserters.arithmetic]/1: the `val` argument handed to
`num_put::put` for each parameter type, given `baseflags = flags() & basefield`
and the widths of the integer types. `short` and `int` are converted to
`long` (through the unsigned type when the base is octal or hexadecimal),
`unsigned short` and `unsigned int` to `unsigned long`, `float` to `double`;
the other types are passed unchanged. -/
def NumPutArg.ofKind (I : Implementation) (baseflags : FmtFlags) : ArithKind → Int → fp → NumPutArg fp
  | .bool, v, _ => .bool (v ≠ 0)
  | .short, v, _ =>
      if baseflags == FmtFlags.oct || baseflags == FmtFlags.hex then
        .long (Int.emod v (2 ^ I.width Fundamental.unsignedShort))
      else .long v
  | .int, v, _ =>
      if baseflags == FmtFlags.oct || baseflags == FmtFlags.hex then
        .long (Int.emod v (2 ^ I.width Fundamental.unsignedInt))
      else .long v
  | .unsignedShort, v, _ => .unsignedLong v.toNat
  | .unsignedInt, v, _ => .unsignedLong v.toNat
  | .long, v, _ => .long v
  | .unsignedLong, v, _ => .unsignedLong v.toNat
  | .longLong, v, _ => .longLong v
  | .unsignedLongLong, v, _ => .unsignedLongLong v.toNat
  | .float, _, f => .double f
  | .double, _, f => .double f
  | .longDouble, _, f => .longDouble f
  | .constVoidPtr, v, _ => .constVoidPtr (if v == 0 then none else some v.toNat)
  | .extFloat _, _, f => .double f

/-- With an octal basefield, a `short` is formatted as the `long` value of
its `unsigned short` reinterpretation ([ostream.inserters.arithmetic]/1). -/
theorem NumPutArg.ofKind_short_oct {I : Implementation} {baseflags : FmtFlags} {v : Int} {f : fp}
    (h : (baseflags == FmtFlags.oct) = true) :
    NumPutArg.ofKind I baseflags (.short) v f =
      .long (Int.emod v (2 ^ I.width Fundamental.unsignedShort)) := by
  simp only [NumPutArg.ofKind, h]
  simp

/-- With a decimal basefield, a `short` is formatted as `long(val)`. -/
theorem NumPutArg.ofKind_short_dec {I : Implementation} {baseflags : FmtFlags} {v : Int} {f : fp}
    (h₁ : (baseflags == FmtFlags.oct) = false) (h₂ : (baseflags == FmtFlags.hex) = false) :
    NumPutArg.ofKind I baseflags (.short) v f = .long v := by
  simp only [NumPutArg.ofKind, h₁, h₂]
  simp

/-- The conversions never turn `short`/`int` into anything but `long`, and
`unsigned short`/`unsigned int`/`long long` keep their category. -/
theorem NumPutArg.ofKind_short_is_long (I : Implementation) (baseflags : FmtFlags) (v : Int)
    (f : fp) : ∃ w, NumPutArg.ofKind I baseflags (.short) v f = .long w := by
  simp only [NumPutArg.ofKind]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- `const_cast<const void*>(p)`: the cast ([expr.const.cast]) changes only the
type of the pointer, not its value. -/
def constCastToConstVoid (p : Option Nat) : Option Nat := p

theorem constCastToConstVoid_eq (p : Option Nat) : constCastToConstVoid p = p := rfl

/-- [ostream.inserters.arithmetic]/3: `operator<<(const volatile void* p)` is
equivalent to `return operator<<(const_cast<const void*>(p));`, i.e. the
`const void*` inserter applied to the same pointer value. -/
def insertConstVolatileVoidPtr (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (p : Option Nat) : Outcome (OstreamState charT Loc SB) :=
  arithInserter impl ops u facet s (.constVoidPtr (constCastToConstVoid p))

theorem insertConstVolatileVoidPtr_eq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (facet : NumPutFacet charT Loc SB fp) (s : OstreamState charT Loc SB)
    (p : Option Nat) :
    insertConstVolatileVoidPtr impl ops u facet s p =
      arithInserter impl ops u facet s (.constVoidPtr p) := rfl

/-- [ostream.inserters.arithmetic]/4: for an extended floating-point type of
floating-point conversion rank at most that of `double` ([conv.rank]) the
value is formatted as `static_cast<double>(val)`; otherwise, if the rank is
at most that of `long double`, as `static_cast<long double>(val)`. -/
def ExtFpPlan (rank rankDouble rankLongDouble : Nat) : ArithKind :=
  if rank ≤ rankDouble then .double
  else if rank ≤ rankLongDouble then .longDouble
  else .extFloat rank

theorem extFpPlan_of_le_double {rank rankDouble rankLongDouble : Nat}
    (h : rank ≤ rankDouble) : ExtFpPlan rank rankDouble rankLongDouble = .double := by
  simp only [ExtFpPlan, ite_eq_left h]

theorem extFpPlan_of_le_longDouble {rank rankDouble rankLongDouble : Nat}
    (h₁ : rankDouble < rank) (h₂ : rank ≤ rankLongDouble) :
    ExtFpPlan rank rankDouble rankLongDouble = .longDouble := by
  simp only [ExtFpPlan, ite_eq_right (show ¬ rank ≤ rankDouble by omega), ite_eq_left h₂]

/-- Otherwise an invocation of the operator function is conditionally
supported, with implementation-defined semantics. -/
def extFpBehavior (rank _rankDouble rankLongDouble : Nat) : BehaviorClass :=
  if rank ≤ rankLongDouble then .defined
  else .conditionallySupported

theorem extFpBehavior_of_gt {rank rankDouble rankLongDouble : Nat}
    (h : rankLongDouble < rank) : extFpBehavior rank rankDouble rankLongDouble = .conditionallySupported := by
  simp only [extFpBehavior, ite_eq_right (show ¬ rank ≤ rankLongDouble by omega)]

/-- The implementation-defined semantics of `operator<<` for extended
floating-point types of rank greater than `long double`. -/
structure ExtFpSemantics (charT Loc SB : Type) where
  /-- What the implementation does for such a `val`: a formatted output
  function ([ostream.formatted.reqmts]) with implementation-defined output. -/
  insert : OstreamState charT Loc SB → fp → Outcome (OstreamState charT Loc SB)

/-- The constraint [ostream.inserters.arithmetic]/4 puts on the rank-based
plan: it is one of the three cases. -/
theorem extFpPlan_cases (rank rankDouble rankLongDouble : Nat) :
    ExtFpPlan rank rankDouble rankLongDouble = .double ∨
    ExtFpPlan rank rankDouble rankLongDouble = .longDouble ∨
    ExtFpPlan rank rankDouble rankLongDouble = .extFloat rank := by
  simp only [ExtFpPlan]
  by_cases h₁ : rank ≤ rankDouble
  · rw [ite_eq_left h₁]; exact Or.inl rfl
  · rw [ite_eq_right h₁]
    by_cases h₂ : rank ≤ rankLongDouble
    · rw [ite_eq_left h₂]; exact Or.inr (Or.inl rfl)
    · rw [ite_eq_right h₂]; exact Or.inr (Or.inr rfl)

end CppStd.Iostreams.Part05
