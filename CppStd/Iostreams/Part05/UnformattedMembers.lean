import CppStd.Iostreams.Part05.Unformatted

/-!
# [ostream.unformatted]/2–10: `put`, `write` and `flush`

The three unformatted output member functions of `basic_ostream`.

Draft: `source/iostreams.tex`, lines 6899–6979.
-/

namespace CppStd.Iostreams.Part05

variable {charT Loc SB : Type}

/-! ## [ostream.unformatted]/2–4: `put(char_type c)` -/

/-- The generation step of `put`: "inserts the character `c`, if possible"
through `rdbuf()->sputc(c)`; a failed insertion reports failure
(`setstate(badbit)` is then called); an exception during the insertion is
reported as thrown during output. -/
def putGen (ops : StreambufOps charT SB) (c : charT) (s₁ : OstreamState charT Loc SB) :
    OutputAttempt charT Loc SB :=
  match s₁.rdbuf with
  | none => match s₁.setstate IosState.badbit with
    | .error e => .propagates e
    | .ok s₂ => .ok s₂
  | some sb =>
    match ops.sputc sb c with
    | .error e => .threw e
    | .ok none => match s₁.setstate IosState.badbit with
      | .error e => .propagates e
      | .ok s₂ => .ok s₂
    | .ok (some sb') => .ok { s₁ with rdbuf := some sb' }

/-- `os.put(c)` ([ostream.unformatted]/2–4): behaves as an unformatted output
function; returns `*this`. -/
def put (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (c : charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  unformattedOutput impl ops u s (putGen ops c)

theorem put_kind : outputFunctionKind .put = some .unformatted := rfl

/-- [ostream.unformatted]/3: when the character is inserted, the error state
is untouched. -/
theorem put_of_insert_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (c : charT) (s : OstreamState charT Loc SB) {sen : Sentry}
    {s₁ : OstreamState charT Loc SB} {sb sb' : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb) (hi : ops.sputc sb c = .ok (some sb')) :
    put impl ops u c s = .ok (sentryDtor ops u sen { s₁ with rdbuf := some sb' }) := by
  rw [put, unformattedOutput_of_success impl ops u s _ hc hg]
  · simp only [putGen, hs, hi]

/-- [ostream.unformatted]/3: otherwise `setstate(badbit)` is called, which may
throw `ios_base::failure`. -/
theorem put_of_insert_fail (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (c : charT) (s : OstreamState charT Loc SB) {sen : Sentry}
    {s₁ s₂ : OstreamState charT Loc SB} {sb : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb) (hi : ops.sputc sb c = .ok none)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    put impl ops u c s = .ok (sentryDtor ops u sen s₂) := by
  rw [put, unformattedOutput_of_success impl ops u s _ hc hg]
  · simp only [putGen, hs, hi, hst]

/-- A stream without a buffer cannot insert: `setstate(badbit)` is called. -/
theorem put_of_null_rdbuf (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (c : charT) (s : OstreamState charT Loc SB) {sen : Sentry}
    {s₁ s₂ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = none)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    put impl ops u c s = .ok (sentryDtor ops u sen s₂) := by
  rw [put, unformattedOutput_of_success impl ops u s _ hc hg]
  · simp only [putGen, hs, hst]

/-- If `setstate(badbit)` throws, `ios_base::failure` propagates. -/
theorem put_of_setstate_throw (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (c : charT) (s : OstreamState charT Loc SB) {sen : Sentry}
    {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hst : s₁.setstate IosState.badbit = .error e)
    (hr : ∀ (sb : SB), s₁.rdbuf = some sb → ops.sputc sb c = .ok none) :
    put impl ops u c s = .error e := by
  rw [put, unformattedOutput_of_propagates impl ops u s _ (e := e) hc hg]
  · cases hr' : s₁.rdbuf with
    | none => simp only [putGen, hr', hst]
    | some sb => simp only [putGen, hr', hr sb hr', hst]

/-! ## [ostream.unformatted]/5–7: `write(const char_type* s, streamsize n)` -/

/-- Inserts up to `n` characters, one at a time, through `rdbuf()->sputc`;
reports whether all `n` were inserted ([ostream.unformatted]/6). -/
def writeChars (ops : StreambufOps charT SB) : Nat → List charT → SB → Outcome (Bool × SB)
  | 0, _, sb => .ok (true, sb)
  | n + 1, cs, sb =>
    match cs with
    | [] => .ok (false, sb)
    | c :: cs' =>
      match ops.sputc sb c with
      | .error e => .error e
      | .ok none => .ok (false, sb)
      | .ok (some sb') => match writeChars ops n cs' sb' with
        | .error e => .error e
        | .ok (all, sb'') => .ok (all, sb'')

theorem writeChars_zero (ops : StreambufOps charT SB) (cs : List charT) (sb : SB) :
    writeChars ops 0 cs sb = .ok (true, sb) := rfl

/-- The generation step of `write`: obtains characters from successive
locations of the array and inserts them until `n` characters are inserted
or insertion fails, in which case `setstate(badbit)` is called. -/
def writeGen (ops : StreambufOps charT SB) (cs : List charT) (n : Nat)
    (s₁ : OstreamState charT Loc SB) : OutputAttempt charT Loc SB :=
  match s₁.rdbuf with
  | none => match s₁.setstate IosState.badbit with
    | .error e => .propagates e
    | .ok s₂ => .ok s₂
  | some sb =>
    match writeChars ops n cs sb with
    | .error e => .threw e
    | .ok (true, sb') => .ok { s₁ with rdbuf := some sb' }
    | .ok (false, sb') =>
      match { s₁ with rdbuf := some sb' }.setstate IosState.badbit with
      | .error e => .propagates e
      | .ok s₂ => .ok s₂

/-- `os.write(s, n)` ([ostream.unformatted]/5–7): behaves as an unformatted
output function; returns `*this`. -/
def write (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (cs : List charT) (n : Nat) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  unformattedOutput impl ops u s (writeGen ops cs n)

theorem write_kind : outputFunctionKind .write = some .unformatted := rfl

/-- [ostream.unformatted]/6: if `n` characters are inserted, the error state
is untouched. -/
theorem write_of_all_inserted (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (cs : List charT) (n : Nat) (s : OstreamState charT Loc SB) {sen : Sentry}
    {s₁ : OstreamState charT Loc SB} {sb sb' : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb) (hi : writeChars ops n cs sb = .ok (true, sb')) :
    write impl ops u cs n s = .ok (sentryDtor ops u sen { s₁ with rdbuf := some sb' }) := by
  rw [write, unformattedOutput_of_success impl ops u s _ hc hg]
  · simp only [writeGen, hs, hi]

/-- [ostream.unformatted]/6: if inserting fails, the function calls
`setstate(badbit)`, which may throw. -/
theorem write_of_insert_fail (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (cs : List charT) (n : Nat) (s : OstreamState charT Loc SB) {sen : Sentry}
    {s₁ s₂ : OstreamState charT Loc SB} {sb sb' : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb) (hi : writeChars ops n cs sb = .ok (false, sb'))
    (hst : { s₁ with rdbuf := some sb' }.setstate IosState.badbit = .ok s₂) :
    write impl ops u cs n s = .ok (sentryDtor ops u sen s₂) := by
  rw [write, unformattedOutput_of_success impl ops u s _ hc hg]
  · simp only [writeGen, hs, hi, hst]

/-- An empty remainder of the array with characters still to be inserted
reports failure: fewer than `n` characters are inserted. -/
theorem writeChars_of_nil (ops : StreambufOps charT SB) {n : Nat} (sb : SB) :
    writeChars ops (n + 1) [] sb = .ok (false, sb) := rfl

/-- A failed `sputc` reports failure right away. -/
theorem writeChars_of_sputc_fail (ops : StreambufOps charT SB) {n : Nat} {c : charT} {cs : List charT}
    {sb : SB} (h : ops.sputc sb c = .ok none) :
    writeChars ops (n + 1) (c :: cs) sb = .ok (false, sb) := by
  rw [writeChars, h]

/-- A successful `sputc` continues with the rest. -/
theorem writeChars_of_sputc_ok (ops : StreambufOps charT SB) {n : Nat} {c : charT} {cs : List charT}
    {sb sb' : SB} (h : ops.sputc sb c = .ok (some sb')) :
    writeChars ops (n + 1) (c :: cs) sb = writeChars ops n cs sb' := by
  simp only [writeChars, h]
  cases writeChars ops n cs sb' with
  | error e => rfl
  | ok p => rfl

/-! ## [ostream.unformatted]/8–10: `flush()` -/

/-- The generation step of `flush` when `rdbuf()` is not null: `pubsync()`;
a return value of `-1` leads to `setstate(badbit)`. -/
def flushGen (ops : StreambufOps charT SB) (s₁ : OstreamState charT Loc SB) :
    OutputAttempt charT Loc SB :=
  match s₁.rdbuf with
  | none => .ok s₁
  | some sb =>
    match ops.pubsync sb with
    | .ok r => if r = posFailure then
        match s₁.setstate IosState.badbit with
        | .error e => .propagates e
        | .ok s₂ => .ok s₂
      else .ok s₁
    | .error e => .threw e

/-- `os.flush()` ([ostream.unformatted]/8–10): behaves as an unformatted
output function. If `rdbuf()` is not a null pointer, a `sentry` is
constructed; if it returns `true`, `rdbuf()->pubsync()` is called; if that
returns `-1`, `setstate(badbit)` is called; if the `sentry` returns `false`,
nothing is done. -/
def flush (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) : Outcome (OstreamState charT Loc SB) :=
  if s.rdbuf.isSome then unformattedOutput impl ops u s (flushGen ops) else .ok s

theorem flush_kind : outputFunctionKind .flush = some .unformatted := rfl

/-- [ostream.unformatted]/8: with a null `rdbuf()`, `flush` does nothing and
returns `*this`. -/
theorem flush_of_null_rdbuf (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) (h : s.rdbuf = none) :
    flush impl ops u s = .ok s := by
  simp only [flush, h, Option.isSome_none, Bool.false_eq_true, ite_false]

/-- [ostream.unformatted]/8: `pubsync()` succeeding leaves the stream
untouched. -/
theorem flush_of_sync_ok (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB}
    {sb : SB} {r : Int} (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs₀ : s.rdbuf.isSome = true) (hs : s₁.rdbuf = some sb) (hi : ops.pubsync sb = .ok r) (hr : r ≠ posFailure) :
    flush impl ops u s = .ok (sentryDtor ops u sen s₁) := by
  simp only [flush, hs₀, ite_true]
  refine Eq.trans (unformattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [flushGen, hs, hi, hr, ite_false]

/-- [ostream.unformatted]/8: if `pubsync()` returns `-1`, `setstate(badbit)`
is called, which may throw `ios_base::failure`. -/
theorem flush_of_sync_fail (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB}
    {sb : SB} (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs₀ : s.rdbuf.isSome = true) (hs : s₁.rdbuf = some sb) (hi : ops.pubsync sb = .ok posFailure)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    flush impl ops u s = .ok (sentryDtor ops u sen s₂) := by
  simp only [flush, hs₀, ite_true]
  refine Eq.trans (unformattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [flushGen, hs, hi, hst, ite_true]
  
/-- [ostream.unformatted]/8: if the `sentry` returns `false`, the function
does nothing (beyond constructing and destroying the `sentry`). -/
theorem flush_of_not_good (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (s : OstreamState charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB}
    {sb : SB} (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = false)
    (hs₀ : s.rdbuf.isSome = true) :
    flush impl ops u s = .ok (sentryDtor ops u sen s₁) := by
  simp only [flush, hs₀, ite_true]
  exact unformattedOutput_of_not_good impl ops u s _ hc hg

end CppStd.Iostreams.Part05
