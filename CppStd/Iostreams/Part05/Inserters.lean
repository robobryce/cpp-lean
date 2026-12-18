import CppStd.Iostreams.Part05.Unformatted

/-!
# [ostream.inserters]: inserters and [ostream.inserters.character]

The manipulator inserters, `operator<<(basic_streambuf*)`,
`operator<<(nullptr_t)`, and the character inserters.

Draft: `source/iostreams.tex`, lines 6553–6799.
-/

namespace CppStd.Iostreams.Part05

open StreambufVirtual

variable {charT Loc SB : Type}

/-! ## [ostream.inserters]/1–6: manipulator inserters -/

/-- A function `basic_ostream& (*pf)(basic_ostream&)` as an action on the
stream state. -/
abbrev OstreamManip (charT Loc SB : Type) :=
  OstreamState charT Loc SB → Outcome (OstreamState charT Loc SB)

/-- A function `basic_ios<charT, traits>& (*pf)(basic_ios<charT, traits>&)`: it
acts on the `basic_ios` subobject, which is the same stream state. -/
abbrev IosManip (charT Loc SB : Type) :=
  OstreamState charT Loc SB → Outcome (OstreamState charT Loc SB)

/-- A function `ios_base& (*pf)(ios_base&)`: it acts on the `ios_base`
subobject, which is the same stream state. -/
abbrev IosBaseManip (charT Loc SB : Type) :=
  OstreamState charT Loc SB → Outcome (OstreamState charT Loc SB)

/-- `os << pf` for `pf : basic_ostream& (*)(basic_ostream&)`
([ostream.inserters]/1–2): "Effects: None. Does not behave as a formatted
output function. Returns: `pf(*this)`." -/
def insertOstreamManip (pf : OstreamManip charT Loc SB) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) := pf s

/-- [ostream.inserters]/2: the result is `pf(*this)`. -/
theorem insertOstreamManip_eq (pf : OstreamManip charT Loc SB) (s : OstreamState charT Loc SB) :
    insertOstreamManip pf s = pf s := rfl

/-- [ostream.inserters]/1: this inserter is not a formatted output function. -/
theorem insertOstreamManip_not_formatted :
    outputFunctionKind .manipInserter = none := rfl

/-- `os << pf` for `pf : basic_ios& (*)(basic_ios&)` ([ostream.inserters]/3–4):
"Effects: Calls `pf(*this)`. This inserter does not behave as a formatted
output function. Returns: `*this`." -/
def insertIosManip (pf : IosManip charT Loc SB) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) := pf s

/-- [ostream.inserters]/4: the result is `*this` (after `pf(*this)`). -/
theorem insertIosManip_eq (pf : IosManip charT Loc SB) (s : OstreamState charT Loc SB) :
    insertIosManip pf s = pf s := rfl

/-- [ostream.inserters]/3: this inserter is not a formatted output function. -/
theorem insertIosManip_not_formatted :
    outputFunctionKind .iosManipInserter = none := rfl

/-- `os << pf` for `pf : ios_base& (*)(ios_base&)` ([ostream.inserters]/5–6):
"Effects: Calls `pf(*this)`. This inserter does not behave as a formatted
output function. Returns: `*this`." -/
def insertIosBaseManip (pf : IosBaseManip charT Loc SB) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) := pf s

/-- [ostream.inserters]/6: the result is `*this` (after `pf(*this)`). -/
theorem insertIosBaseManip_eq (pf : IosBaseManip charT Loc SB) (s : OstreamState charT Loc SB) :
    insertIosBaseManip pf s = pf s := rfl

/-- [ostream.inserters]/5: this inserter is not a formatted output function. -/
theorem insertIosBaseManip_not_formatted :
    outputFunctionKind .iosBaseManipInserter = none := rfl

/-! ## [ostream.inserters]/7–10: `operator<<(basic_streambuf*)` -/

/-- What happened while getting characters from `sb` and inserting them. -/
structure PullResult (charT SB : Type) where
  /-- Number of characters inserted into `*this`. -/
  count : Nat
  /-- The output stream buffer after the insertions. -/
  out : Option SB
  /-- The exception thrown while getting a character, if any. -/
  exn : Option Exn

/-- [ostream.inserters]/8: "Characters are read from `sb` and inserted until any
of the following occurs: end-of-file occurs on the input sequence; inserting
in the output sequence fails (in which case the character to be inserted is
not extracted); an exception occurs while getting a character from `sb`."
Exceptions thrown while *inserting* are not caught here: they are
propagated as `.error` to the unformatted-output rule of [ostream.unformatted]/1.
The recursion is bounded by an explicit fuel. -/
def pullChars (ops : StreambufOps charT SB) : Nat → SB → Option SB →
    Outcome (PullResult charT SB)
  | 0, _, out => .ok ⟨0, out, none⟩
  | f + 1, sb, out =>
    match ops.sbumpc sb with
    | .error e => .ok ⟨0, out, some e⟩
    | .ok none => .ok ⟨0, out, none⟩
    | .ok (some (c, sb')) =>
      match out with
      | none => .ok ⟨0, none, none⟩
      | some ob =>
        match ops.sputc ob c with
        | .error e => .error e
        | .ok none => .ok ⟨0, some ob, none⟩
        | .ok (some ob') =>
          match pullChars ops f sb' (some ob') with
          | .error e => .error e
          | .ok r => .ok ⟨r.count + 1, r.out, r.exn⟩

/-- End of the input sequence stops the loop without inserting anything. -/
theorem pullChars_of_eof (ops : StreambufOps charT SB) {f : Nat} {sb : SB} {out : Option SB}
    (h : ops.sbumpc sb = .ok none) : pullChars ops (f + 1) sb out = .ok ⟨0, out, none⟩ := by
  rw [pullChars, h]

/-- An exception while getting a character stops the loop and is recorded. -/
theorem pullChars_of_throw (ops : StreambufOps charT SB) {f : Nat} {sb : SB} {out : Option SB}
    (e : Exn) (h : ops.sbumpc sb = .error e) :
    pullChars ops (f + 1) sb out = .ok ⟨0, out, some e⟩ := by
  rw [pullChars, h]

/-- The insertion step of the loop: a failed `sputc` leaves the character
unextracted ([ostream.inserters]/8). -/
theorem pullChars_of_insert_fail (ops : StreambufOps charT SB) {f : Nat} {sb ob : SB} {c : charT}
    {sb' : SB} (h₁ : ops.sbumpc sb = .ok (some (c, sb'))) (h₂ : ops.sputc ob c = .ok none) :
    pullChars ops (f + 1) sb (some ob) = .ok ⟨0, some ob, none⟩ := by
  simp only [pullChars, h₁, h₂]

/-- A successful insertion is followed by the rest of the loop. -/
theorem pullChars_of_insert_ok (ops : StreambufOps charT SB) {f : Nat} {sb ob : SB} {c : charT}
    {sb' ob' : SB} (h₁ : ops.sbumpc sb = .ok (some (c, sb')))
    (h₂ : ops.sputc ob c = .ok (some ob')) :
    pullChars ops (f + 1) sb (some ob) = (pullChars ops f sb' (some ob')).map
      (fun r => ⟨r.count + 1, r.out, r.exn⟩) := by
  simp only [pullChars, h₁, h₂]
  cases pullChars ops f sb' (some ob') with
  | error e => rfl
  | ok r => rfl

/-- An exception thrown while inserting propagates. -/
theorem pullChars_of_output_throw (ops : StreambufOps charT SB) {f : Nat} {sb ob : SB} {c : charT}
    {sb' : SB} (e : Exn) (h₁ : ops.sbumpc sb = .ok (some (c, sb')))
    (h₂ : ops.sputc ob c = .error e) : pullChars ops (f + 1) sb (some ob) = .error e := by
  simp only [pullChars, h₁, h₂]

/-- The generation step of the `basic_streambuf*` inserter after the `sentry`
returned `true` and `sb` is not null ([ostream.inserters]/8–9). -/
def streambufInserterGen (ops : StreambufOps charT SB) (f : Nat) (sb : SB)
    (s₁ : OstreamState charT Loc SB) : OutputAttempt charT Loc SB :=
  match pullChars ops f sb s₁.rdbuf with
  | .error e => .threw e
  | .ok ⟨n, out, exn⟩ =>
    match exn with
    | some e =>
      if IosState.has { s₁ with rdbuf := out }.exceptions IosState.failbit then
        .propagates e
      else .ok ({ s₁ with rdbuf := out }.setStateDirect IosState.failbit)
    | none =>
      if n = 0 then
        match { s₁ with rdbuf := out }.setstate IosState.failbit with
        | .error e => .propagates e
        | .ok s₃ => .ok s₃
      else .ok { s₁ with rdbuf := out }

/-- `os << sb` ([ostream.inserters]/7–10): behaves as an unformatted output
function. -/
def streambufInserter (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (f : Nat) (sb : Option SB) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  unformattedOutput impl ops u s fun s₁ =>
    match sb with
    | none => match s₁.setstate IosState.badbit with
      | .error e => .propagates e
      | .ok s₂ => .ok s₂
    | some sb => streambufInserterGen ops f sb s₁

/-- [ostream.inserters]/7: the inserter is an unformatted output function. -/
theorem streambufInserter_kind : outputFunctionKind .streambufInserter = some .unformatted := rfl

/-- [ostream.inserters]/7: if `sb` is null, `setstate(badbit)` is called (which
may throw `ios_base::failure`) and nothing else happens. -/
theorem streambufInserter_of_null (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (f : Nat) (s : OstreamState charT Loc SB) {sen : Sentry}
    {s₁ s₂ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    streambufInserter impl ops u f none s = .ok (sentryDtor ops u sen s₂) := by
  rw [streambufInserter]
  refine Eq.trans (unformattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [hst]

/-- [ostream.inserters]/7: if `sb` is null and `setstate(badbit)` throws,
`ios_base::failure` propagates out of the function. -/
theorem streambufInserter_of_null_throw (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (f : Nat) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hst : s₁.setstate IosState.badbit = .error e) :
    streambufInserter impl ops u f none s = .error e := by
  rw [streambufInserter]
  refine Eq.trans (unformattedOutput_of_propagates impl ops u s _ (e := e) hc hg ?_) rfl
  simp only [hst]

/-- The generation step, on a non-null `sb`: whatever it returns is the
result of the `sentry`-wrapped function, with exceptions handled by the
unformatted-output rule. -/
theorem streambufInserter_of_gen (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (f : Nat) (sb : SB) (s : OstreamState charT Loc SB) {sen : Sentry}
    {s₁ s₂ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (h : streambufInserterGen ops f sb s₁ = .ok s₂) :
    streambufInserter impl ops u f (some sb) s = .ok (sentryDtor ops u sen s₂) := by
  rw [streambufInserter]
  refine Eq.trans (unformattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [h]

/-- If the generation step reports an exception during output, the exception
goes through the unformatted-output rule ([ostream.unformatted]/1). -/
theorem streambufInserter_of_gen_throw (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (f : Nat) (sb : SB) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (h : streambufInserterGen ops f sb s₁ = .threw e) :
    streambufInserter impl ops u f (some sb) s =
      (match handleCalledException s₁ e with
      | .error e' => .error e'
      | .ok s₂ => .ok (sentryDtor ops u sen s₂)) :=
  unformattedOutput_of_throw impl ops u s _ (e := e) hc hg h

/-- If the generation step itself throws, the exception propagates. -/
theorem streambufInserter_of_gen_propagates (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (f : Nat) (sb : SB) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (h : streambufInserterGen ops f sb s₁ = .propagates e) :
    streambufInserter impl ops u f (some sb) s = .error e :=
  unformattedOutput_of_propagates impl ops u s _ (e := e) hc hg h

/-- An exception thrown while inserting (during the loop) is reported as
thrown during output. -/
theorem streambufInserterGen_of_output_throw (ops : StreambufOps charT SB) {f : Nat} {sb : SB}
    (s₁ : OstreamState charT Loc SB) (e : Exn) (h : pullChars ops f sb s₁.rdbuf = .error e) :
    streambufInserterGen ops f sb s₁ = .threw e := by
  simp only [streambufInserterGen, h]

/-- [ostream.inserters]/9: if the function inserts no characters (and no
exception was thrown while extracting), it calls `setstate(failbit)`, which
may throw. -/
theorem streambufInserterGen_of_no_chars (ops : StreambufOps charT SB) (f : Nat) (sb : SB)
    (s₁ : OstreamState charT Loc SB) {out : Option SB} {s₃ : OstreamState charT Loc SB}
    (hp : pullChars ops f sb s₁.rdbuf = .ok ⟨0, out, none⟩)
    (hst : { s₁ with rdbuf := out }.setstate IosState.failbit = .ok s₃) :
    streambufInserterGen ops f sb s₁ = .ok s₃ := by
  simp only [streambufInserterGen, hp, hst, ite_true]

/-- [ostream.inserters]/9: if characters were inserted and no exception was
thrown while extracting, the error state is untouched. -/
theorem streambufInserterGen_of_chars (ops : StreambufOps charT SB) {f : Nat} {sb : SB}
    (s₁ : OstreamState charT Loc SB) {n : Nat} {out : Option SB} (hn : n ≠ 0)
    (hp : pullChars ops f sb s₁.rdbuf = .ok ⟨n, out, none⟩) :
    streambufInserterGen ops f sb s₁ = .ok { s₁ with rdbuf := out } := by
  simp only [streambufInserterGen, hp, hn, ite_false]

/-- [ostream.inserters]/9: if an exception was thrown while extracting a
character, the function sets `failbit` in the error state; the exception is
rethrown iff `failbit` is set in `exceptions()`. -/
theorem streambufInserterGen_of_extract_throw (ops : StreambufOps charT SB) {f : Nat} {sb : SB}
    (s₁ : OstreamState charT Loc SB) (e : Exn) {out : Option SB}
    (hp : pullChars ops f sb s₁.rdbuf = .ok ⟨0, out, some e⟩)
    (hbad : ¬ IosState.has { s₁ with rdbuf := out }.exceptions IosState.failbit) :
    streambufInserterGen ops f sb s₁ =
      .ok ({ s₁ with rdbuf := out }.setStateDirect IosState.failbit) := by
  simp only [streambufInserterGen, hp, hbad, Bool.false_eq_true, ite_false]

/-- [ostream.inserters]/9: the exception is rethrown when `failbit` is set in
`exceptions()`. -/
theorem streambufInserterGen_of_extract_throw_rethrow (ops : StreambufOps charT SB) {f : Nat}
    {sb : SB} (s₁ : OstreamState charT Loc SB) (e : Exn) {out : Option SB}
    (hp : pullChars ops f sb s₁.rdbuf = .ok ⟨0, out, some e⟩)
    (hbad : IosState.has { s₁ with rdbuf := out }.exceptions IosState.failbit = true) :
    streambufInserterGen ops f sb s₁ = .propagates e := by
  simp only [streambufInserterGen, hp, hbad, ite_true]

/-- [ostream.inserters]/9 combined: no characters inserted and `setstate(failbit)`
does not throw — the function returns with `failbit` set. -/
theorem streambufInserter_of_no_chars (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (f : Nat) (sb : SB) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ s₃ : OstreamState charT Loc SB} {out : Option SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hp : pullChars ops f sb s₁.rdbuf = .ok ⟨0, out, none⟩)
    (hst : { s₁ with rdbuf := out }.setstate IosState.failbit = .ok s₃) :
    streambufInserter impl ops u f (some sb) s = .ok (sentryDtor ops u sen s₃) :=
  streambufInserter_of_gen impl ops u f sb s hc hg
    (streambufInserterGen_of_no_chars ops f sb s₁ hp hst)

/-- [ostream.inserters]/9: characters inserted, no exception while extracting:
the function returns with the error state untouched. -/
theorem streambufInserter_of_chars (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (f : Nat) (sb : SB) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} {n : Nat} {out : Option SB} (hn : n ≠ 0)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hp : pullChars ops f sb s₁.rdbuf = .ok ⟨n, out, none⟩) :
    streambufInserter impl ops u f (some sb) s =
      .ok (sentryDtor ops u sen { s₁ with rdbuf := out }) :=
  streambufInserter_of_gen impl ops u f sb s hc hg
    (streambufInserterGen_of_chars ops (s₁ := s₁) (hp := hp) (hn := hn))

/-- [ostream.inserters]/9: exception while extracting, `failbit` not in
`exceptions()`: `failbit` is set and the exception is swallowed. -/
theorem streambufInserter_of_extract_throw (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (f : Nat) (sb : SB) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn) {out : Option SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hp : pullChars ops f sb s₁.rdbuf = .ok ⟨0, out, some e⟩)
    (hbad : ¬ IosState.has { s₁ with rdbuf := out }.exceptions IosState.failbit) :
    streambufInserter impl ops u f (some sb) s =
      .ok (sentryDtor ops u sen ({ s₁ with rdbuf := out }.setStateDirect IosState.failbit)) :=
  streambufInserter_of_gen impl ops u f sb s hc hg
    (streambufInserterGen_of_extract_throw ops (s₁ := s₁) e hp hbad)

/-- [ostream.inserters]/9: exception while extracting, `failbit` in
`exceptions()`: the caught exception is rethrown. -/
theorem streambufInserter_of_extract_throw_rethrow (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (f : Nat) (sb : SB) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn) {out : Option SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hp : pullChars ops f sb s₁.rdbuf = .ok ⟨0, out, some e⟩)
    (hbad : IosState.has { s₁ with rdbuf := out }.exceptions IosState.failbit = true) :
    streambufInserter impl ops u f (some sb) s = .error e :=
  streambufInserter_of_gen_propagates impl ops u f sb s (e := e) hc hg
    (streambufInserterGen_of_extract_throw_rethrow ops (s₁ := s₁) e hp hbad)

/-- Inserts a prepared (already padded) sequence through the stream buffer
and reports whether all of it was inserted; `width(0)` is called
([ostream.inserters.character]/1, /2). -/
def insertCharSeqGen (ops : StreambufOps charT SB) (seq : List charT)
    (s₁ : OstreamState charT Loc SB) : Outcome (Bool × OstreamState charT Loc SB) :=
  match s₁.rdbuf with
  | none => match s₁.setstate IosState.badbit with
    | .error e => .error e
    | .ok s₂ => .ok (false, s₂.setWidth 0)
  | some sb =>
    match insertChars ops sb seq with
    | .error e => .error e
    | .ok (n, sb') => .ok (n < seq.length, { s₁ with rdbuf := some sb' }.setWidth 0)

/-- A formatted output function inserting the character sequence `seq`:
padding is determined as in [ostream.formatted]/3 and the sequence is inserted;
this is the common shape of the character inserters ([ostream.inserters.character]). -/
def insertCharSeq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (seq : List charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  formattedOutput impl ops u s fun s₁ =>
    insertCharSeqGen ops (pad s₁.fill s₁.width (padsAfter s₁) seq) s₁

/-- The `sentry` destructor does not change the field width. -/
theorem sentryDtor_width (ops : StreambufOps charT SB) (u : Bool) (sen : Sentry)
    (s : OstreamState charT Loc SB) : (sentryDtor ops u sen s).width = s.width := by
  unfold sentryDtor
  split
  · split
    · rfl
    · split
      · split <;> rfl
      · rfl
  · rfl

/-- `setstate` changes only `rdstate()`. -/
theorem setstate_width_of_ok {s : OstreamState charT Loc SB} {st : IosState}
    {s' : OstreamState charT Loc SB} (h : s.setstate st = .ok s') : s'.width = s.width := by
  simp only [OstreamState.setstate, OstreamState.clear] at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · cases h; rfl
  · split at h
    · exact absurd h (by simp)
    · cases h; rfl

/-- The generation step on a stream without a buffer. -/
theorem insertCharSeqGen_of_none (ops : StreambufOps charT SB) (seq : List charT)
    (s₁ : OstreamState charT Loc SB) (hr : s₁.rdbuf = none) :
    insertCharSeqGen ops seq s₁ =
      (match s₁.setstate IosState.badbit with
      | .error e => .error e
      | .ok s₂ => .ok (false, s₂.setWidth 0)) := by
  rw [insertCharSeqGen, hr]

/-- The generation step on a stream with a buffer. -/
theorem insertCharSeqGen_of_some (ops : StreambufOps charT SB) (seq : List charT)
    (s₁ : OstreamState charT Loc SB) {sb : SB} (hr : s₁.rdbuf = some sb) :
    insertCharSeqGen ops seq s₁ =
      (match insertChars ops sb seq with
      | .error e => .error e
      | .ok (n, sb') => .ok (n < seq.length, { s₁ with rdbuf := some sb' }.setWidth 0)) := by
  rw [insertCharSeqGen, hr]

/-- Whatever the generation step of the character inserters reports, the
state it produces has field width `0`. -/
theorem insertCharSeqGen_width (ops : StreambufOps charT SB) (seq : List charT)
    (s₁ : OstreamState charT Loc SB) {b : Bool} {s₂ : OstreamState charT Loc SB}
    (h : insertCharSeqGen ops seq s₁ = .ok (b, s₂)) : s₂.width = 0 := by
  rcases hr : s₁.rdbuf with _ | sb
  · rw [insertCharSeqGen_of_none ops seq s₁ hr] at h
    rcases hst : s₁.setstate IosState.badbit with _ | s₃
    · exact absurd h (by simp only [hst]; simp)
    · simp only [hst] at h
      cases h
      rfl
  · rw [insertCharSeqGen_of_some ops seq s₁ hr] at h
    rcases hi : insertChars ops sb seq with _ | ⟨n, sb'⟩
    · exact absurd h (by simp only [hi]; simp)
    · simp only [hi] at h
      cases h
      rfl

/-- [ostream.inserters.character]/1, /2: `out.width(0)` is called after the
insertion: whenever the insertion step did not throw, the resulting field
width is `0`. -/
theorem insertCharSeq_width_zero (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (seq : List charT) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} {s' : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hno : ∀ e, insertCharSeqGen ops (pad s₁.fill s₁.width (padsAfter s₁) seq) s₁ ≠ .error e)
    (h : insertCharSeq impl ops u seq s = .ok s') : s'.width = 0 := by
  rw [insertCharSeq] at h
  rcases hgen : (fun s₁ => insertCharSeqGen ops (pad s₁.fill s₁.width (padsAfter s₁) seq) s₁) s₁ with
  _ | ⟨failed, s₂⟩
  · exact absurd hgen (hno _)
  · have hw : s₂.width = 0 :=
      insertCharSeqGen_width ops _ s₁ (by simpa using hgen)
    cases failed with
    | false =>
      rw [formattedOutput_of_success impl ops u s (gen := fun s₁ => insertCharSeqGen ops
        (pad s₁.fill s₁.width (padsAfter s₁) seq) s₁) hc hg hgen] at h
      cases h
      rw [sentryDtor_width]; exact hw
    | true =>
      rw [formattedOutput_of_failure impl ops u s (gen := fun s₁ => insertCharSeqGen ops
        (pad s₁.fill s₁.width (padsAfter s₁) seq) s₁) hc hg hgen] at h
      rcases hst : s₂.setstate IosState.failbit with _ | s₃
      · exact absurd h (by simp only [hst]; simp)
      · simp only [hst] at h
        cases h
        rw [sentryDtor_width, setstate_width_of_ok hst]; exact hw

/-- If the `sentry` returned `true` and the padded sequence was inserted in
full, no state bit is set ([ostream.inserters.character]/1). -/
theorem insertCharSeq_of_success (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (seq : List charT) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} {sb sb' : SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hi : insertChars ops sb (pad s₁.fill s₁.width (padsAfter s₁) seq) =
      .ok ((pad s₁.fill s₁.width (padsAfter s₁) seq).length, sb')) :
    insertCharSeq impl ops u seq s =
      .ok (sentryDtor ops u sen ({ s₁ with rdbuf := some sb' }.setWidth 0)) := by
  rw [insertCharSeq]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [insertCharSeqGen, hs, hi, Nat.lt_irrefl, decide_false]


/-- If the padded sequence could not be inserted in full, the generation step
reports failure, so `setstate(failbit)` is called ([ostream.formatted.reqmts]/1). -/
theorem insertCharSeq_of_short (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (seq : List charT) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ : OstreamState charT Loc SB} {sb sb' : SB} {n : Nat}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hi : insertChars ops sb (pad s₁.fill s₁.width (padsAfter s₁) seq) = .ok (n, sb'))
    (hn : n < (pad s₁.fill s₁.width (padsAfter s₁) seq).length) :
    insertCharSeq impl ops u seq s =
      (match ({ s₁ with rdbuf := some sb' }.setWidth 0).setstate IosState.failbit with
      | .error e => .error e
      | .ok s₃ => .ok (sentryDtor ops u sen s₃)) := by
  rw [insertCharSeq, formattedOutput_of_failure impl ops u s _ hc hg]
  · rfl
  · show insertCharSeqGen ops (pad s₁.fill s₁.width (padsAfter s₁) seq) s₁ =
      .ok (true, { s₁ with rdbuf := some sb' }.setWidth 0)
    simp only [insertCharSeqGen_of_some ops (pad s₁.fill s₁.width (padsAfter s₁) seq) s₁ hs, hi, hn,
      decide_true]

/-- Short insertion with `setstate(failbit)` not throwing: the result has
`failbit` set and field width `0`. -/
theorem insertCharSeq_of_short_sets_failbit (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (seq : List charT) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ s₃ : OstreamState charT Loc SB} {sb sb' : SB} {n : Nat}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = some sb)
    (hi : insertChars ops sb (pad s₁.fill s₁.width (padsAfter s₁) seq) = .ok (n, sb'))
    (hn : n < (pad s₁.fill s₁.width (padsAfter s₁) seq).length)
    (hst : ({ s₁ with rdbuf := some sb' }.setWidth 0).setstate IosState.failbit = .ok s₃) :
    insertCharSeq impl ops u seq s = .ok (sentryDtor ops u sen s₃) ∧
      IosState.has (sentryDtor ops u sen s₃).rdstate IosState.failbit = true := by
  rw [insertCharSeq_of_short impl ops u seq s hc hg hs hi hn, hst]
  refine ⟨rfl, ?_⟩
  have hfail : IosState.has s₃.rdstate IosState.failbit = true := by
    rw [(OstreamState.clear_of_no_throw hst).1, IosState.has_or_left, IosState.has_or_left]
    simp [IosState.has, IosState.failbit]
  rcases sentryDtor_rdstate ops u sen s₃ with h | h
  · rw [h]; exact hfail
  · rw [h, IosState.has_or_left, hfail]
    rfl

/-- A stream without a buffer: the `ostreambuf_iterator` is failed at once,
`setstate(badbit)` is called and `width(0)` is called. -/
theorem insertCharSeq_of_null_rdbuf (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (seq : List charT) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hs : s₁.rdbuf = none)
    (hst : s₁.setstate IosState.badbit = .ok s₂) :
    insertCharSeq impl ops u seq s = .ok (sentryDtor ops u sen (s₂.setWidth 0)) := by
  rw [insertCharSeq]
  refine Eq.trans (formattedOutput_of_success impl ops u s _ hc hg ?_) rfl
  simp only [insertCharSeqGen, hs, hst]
/-! ## [ostream.inserters]/11: `operator<<(nullptr_t)` -/

/-- The implementation-defined NTCTS `s` of [ostream.inserters]/11: the
characters of the string (up to the terminating null). -/
def nullptrNtcts (I : Implementation) (charT : Type) : List charT := []

/-- [ostream.inserters]/11: `os << nullptr` is equivalent to `*this << s`
where `s` is an implementation-defined NTCTS: the character-pointer
inserter applied to that string. -/
def nullptrInserter (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (I : Implementation) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  insertCharSeq impl ops u (nullptrNtcts I charT) s

/-- [ostream.inserters]/11: the inserter behaves as a formatted output function. -/
theorem nullptrInserter_kind : outputFunctionKind .nullptrInserter = some .formatted := rfl

/-! ## [ostream.inserters.character]/1–2: `operator<<(charT c)`, `operator<<(char c)` -/

/-- The character sequence `seq` of [ostream.inserters.character]/1 for the
`char` overload: `out.widen(c)` when the stream's character container type
is not `char`, and `c` itself otherwise (on a `char` stream `widen` is the
identity). -/
def charInserterSeq {charT : Type} (widen : Char → charT) (c : Char) : List charT := [widen c]

/-- The sequence has one character. -/
theorem charInserterSeq_length {charT : Type} (widen : Char → charT) (c : Char) :
    (charInserterSeq widen c).length = 1 := rfl

/-- On a stream with character type `char`, `widen` is the identity and the
sequence is `[c]`. -/
theorem charInserterSeq_char (c : Char) : charInserterSeq id c = [c] := rfl

/-- `out << c` ([ostream.inserters.character]/1–2): a formatted output
function of `out` that inserts the (padded) one-character sequence `seq`
and calls `out.width(0)`; returns `out`. -/
def charInserter (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (widen : Char → charT) (c : charT) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  insertCharSeq impl ops u [c] s

/-- [ostream.inserters.character]/1: the `charT` overload inserts the padded
sequence `[c]`. -/
theorem charInserter_eq_insertCharSeq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (widen : Char → charT) (c : charT) (s : OstreamState charT Loc SB) :
    charInserter impl ops u widen c s = insertCharSeq impl ops u [c] s := rfl

/-- The `char` overload on a stream whose character type is not `char`:
`seq` consists of `out.widen(c)` ([ostream.inserters.character]/1). -/
def charInserterChar (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (widen : Char → charT) (c : Char) (s : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  insertCharSeq impl ops u (charInserterSeq widen c) s

theorem charInserterChar_eq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (widen : Char → charT) (c : Char) (s : OstreamState charT Loc SB) :
    charInserterChar impl ops u widen c s = insertCharSeq impl ops u [widen c] s := rfl

/-- [ostream.inserters.character]/1–2: `out.width(0)` is called (the resulting
field width is `0` whenever the insertion did not throw), for both
overloads. -/
theorem charInserter_width_zero (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (widen : Char → charT) (c : charT) (s : OstreamState charT Loc SB)
    {sen : Sentry} {s₁ s' : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hno : ∀ e, insertCharSeqGen ops (pad s₁.fill s₁.width (padsAfter s₁) [c]) s₁ ≠ .error e)
    (h : charInserter impl ops u widen c s = .ok s') : s'.width = 0 :=
  insertCharSeq_width_zero impl ops u [c] s hc hg hno h

/-! ## [ostream.inserters.character]/3–5: `operator<<(const charT* s)`, `operator<<(const char* s)` -/

/-- The three overloads of the pointer inserter ([ostream.inserters.character]/3). -/
inductive PtrInserterOverload where
  /-- `basic_ostream<charT, traits>&, const charT*`. -/
  | charTPtr
  /-- `basic_ostream<charT, traits>&, const char*`. -/
  | charPtr
  /-- `basic_ostream<char, traits>&, const char*` (specialization). -/
  | charPtrCharStream
  deriving Repr, DecidableEq, Inhabited

/-- [ostream.inserters.character]/3: "Expects: `s` is not a null pointer." A
null argument is a precondition violation (undefined behavior). -/
def ptrInserterExpects (s : Option (List Char)) : Requirement where
  holds := s.isSome

/-- `char_traits<char>::length(s)`: the number of characters before the
terminating null. -/
def charTraitsLength (s : List Char) : Nat := (s.takeWhile (fun c => c ≠ '\u0000')).length

/-- [ostream.inserters.character]/4: the number `n` of characters in `seq`,
computed as if by `traits::length(s)` for the `const charT*` overload and
the `char`-stream `const char*` specialization, and by
`char_traits<char>::length(s)` for the `const char*` overload on a
`basic_ostream<charT, traits>`. -/
def ptrInserterCount (ov : PtrInserterOverload) (traitsLength : List charT → Nat)
    (sₜ : List charT) (s : List Char) : Nat :=
  match ov with
  | .charTPtr => traitsLength sₜ
  | .charPtr => charTraitsLength s
  | .charPtrCharStream => traitsLength sₜ

/-- The sequence `seq` of `n` characters starting at `s`, each widened with
`out.widen()`. -/
def ptrInserterSeq (widen : Char → charT) (n : Nat) (s : List Char) : List charT :=
  (s.take n).map widen

theorem ptrInserterSeq_length (widen : Char → charT) {n : Nat} (h : n ≤ s.length) :
    (ptrInserterSeq widen n s).length = n := by
  simp [ptrInserterSeq, h]

/-- `out << s` ([ostream.inserters.character]/3–5): a formatted inserter of
`out` inserting the padded `seq`; returns `out`. -/
def ptrInserter (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB) (u : Bool)
    (widen : Char → charT) (traitsLength : List charT → Nat) (ov : PtrInserterOverload)
    (sₜ : List charT) (s : List Char) (s₀ : OstreamState charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  insertCharSeq impl ops u
    (ptrInserterSeq widen (ptrInserterCount ov traitsLength sₜ s) s) s₀

/-- [ostream.inserters.character]/4: for the `const charT*` overload the
count is `traits::length(s)`. -/
theorem ptrInserter_charTPtr (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (widen : Char → charT) (traitsLength : List charT → Nat)
    (sₜ : List charT) (s : List Char) (s₀ : OstreamState charT Loc SB) :
    ptrInserter impl ops u widen traitsLength .charTPtr sₜ s s₀ =
      insertCharSeq impl ops u (ptrInserterSeq widen (traitsLength sₜ) s) s₀ := rfl

/-- [ostream.inserters.character]/4: for the `const char*` overload on a
`basic_ostream<charT, traits>` the count is `char_traits<char>::length(s)`. -/
theorem ptrInserter_charPtr (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (widen : Char → charT) (traitsLength : List charT → Nat)
    (sₜ : List charT) (s : List Char) (s₀ : OstreamState charT Loc SB) :
    ptrInserter impl ops u widen traitsLength .charPtr sₜ s s₀ =
      insertCharSeq impl ops u (ptrInserterSeq widen (charTraitsLength s) s) s₀ := rfl

/-- [ostream.inserters.character]/4: for the `char`-stream specialization the
count is `traits::length(s)`, i.e. `char_traits<char>::length(s)` since the
traits type is `char_traits<char>`. -/
theorem ptrInserter_charPtrCharStream (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (widen : Char → charT) (traitsLength : List charT → Nat)
    (sₜ : List charT) (s : List Char) (s₀ : OstreamState charT Loc SB) :
    ptrInserter impl ops u widen traitsLength .charPtrCharStream sₜ s s₀ =
      insertCharSeq impl ops u (ptrInserterSeq widen (traitsLength sₜ) s) s₀ := rfl

/-- [ostream.inserters.character]/5: the padded sequence has `max(width(), n)`
characters, as [ostream.formatted]/3 requires. -/
theorem ptrInserter_padded_length (widen : Char → charT) {n : Nat} (s : List Char)
    (h : n ≤ s.length) (fill : charT) (width : Nat) (left : Bool) :
    (pad fill width left (ptrInserterSeq widen n s)).length = max width n := by
  rw [pad_length, ptrInserterSeq_length widen h]

/-- [ostream.inserters]/11: `os << nullptr` is `*this << s` for an
implementation-defined NTCTS `s`, i.e. the pointer inserter applied to that
string; the result is `*this`. -/
theorem nullptrInserter_eq (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (u : Bool) (I : Implementation) (s : OstreamState charT Loc SB) :
    nullptrInserter impl ops u I s = insertCharSeq impl ops u (nullptrNtcts I charT) s := rfl

end CppStd.Iostreams.Part05
