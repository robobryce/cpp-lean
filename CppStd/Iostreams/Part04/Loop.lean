import CppStd.Iostreams.Part04.Model

/-!
# Loops over a stream buffer

Input functions extract characters one at a time with `rdbuf()->sgetc()` and
`rdbuf()->sbumpc()` ([istream.general]/3). Over an abstract buffer state such
loops terminate because each extraction is a step forward ([streambuf] `step`);
this file provides the generic well-founded loop they are written with.
-/

namespace CppStd.Iostreams.Part04

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-- Result of one iteration of a loop with state `X`. ([istream.sentry]/2). -/
inductive Loop (X : Type) (E : Type) where
  /-- Stop with the given final state. -/
  | stop (x : X)
  /-- Continue with the given state; one character was extracted meanwhile. -/
  | more (x : X)
  /-- An exception `e` was thrown; the state is what it was when thrown. -/
  | threw (x : X) (e : E)

/-- A loop whose `.more` steps decrease along the well-founded relation `r`.
Returns the final state and the exception thrown, if any. ([istream.sentry]/2). -/
def iterate {X : Type} {E : Type} (r : X → X → Prop) (wf : WellFounded r)
    (step : X → Loop X E) (h : ∀ x x', step x = .more x' → r x' x) (x : X) : X × Option E :=
  WellFounded.fix (C := fun _ => X × Option E) wf (fun x rec =>
    match hx : step x with
    | .stop x' => (x', none)
    | .more x' => rec x' (h _ _ hx)
    | .threw x' e => (x', some e)) x

/-- Why a `peekLoop` stopped. ([istream.sentry]/2). -/
inductive StopCause where
  /-- `rdbuf()->sgetc()` returned `traits::eof()`. -/
  | eof
  /-- The loop's own decision function ended it. -/
  | decided
  deriving Repr, DecidableEq, Inhabited

/-- What a loop decides after peeking at the next available character `c`. ([istream.sentry]/3-4). -/
inductive Peek where
  /-- Stop; `c` is not extracted. -/
  | stop
  /-- Extract `c` and continue. -/
  | extract
  /-- Extract `c` and stop. -/
  | extractStop
  deriving Repr, DecidableEq, Inhabited

/-- `sbumpc()` returns the character `sgetc()` showed when that is not `eof()`. ([istream.general]/3). -/
theorem Istream.sbumpc_eq_sgetc {is : Istream C T E B} {c} (hs : Istream.sgetc is = .ok c)
    (he : isEof T c = false) : ∃ is', Istream.sbumpc is = .ok (c, is') := by
  match hb : is.rdbuf with
  | none => rw [Istream.sgetc_none hb] at hs; simp only [Except.ok.injEq] at hs; subst hs; exact ⟨is, Istream.sbumpc_none hb⟩
  | some sb =>
    rw [Istream.sgetc_some hb] at hs
    obtain ⟨s', hs'⟩ := B.sgetc_sbumpc sb c hs he
    rw [Istream.sbumpc_some hb, hs']
    exact ⟨_, rfl⟩

/-- A successful `sbumpc()` after a non-eof `sgetc()` is a step forward. ([istream.general]/3). -/
theorem Istream.sbumpc_step_of_sgetc {is is₂ : Istream C T E B} {c _c₂} (hs : Istream.sgetc is = .ok c)
    (he : isEof T c = false) (hb : Istream.sbumpc is = .ok (_c₂, is₂)) : @Istream.stepB C T E B is₂ is := by
  obtain ⟨is', hs'⟩ := Istream.sbumpc_eq_sgetc hs he
  rw [hb] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain rfl := hs'.1
  exact Istream.sbumpc_step hb he

/-- The common shape of the extraction loops of [istream.unformatted] members:
as long as the pre-check `done` is false, the next character is peeked at with
`rdbuf()->sgetc()`; at `traits::eof()` the loop stops with cause `eof`. For a
character `c`, `decide (is, y) c is` is consulted: `.stop` ends the loop
without extracting `c`; `.extract` extracts `c` (with `rdbuf()->sbumpc()`) and
continues with the pair returned by `decide`; `.extractStop` extracts `c` and
stops. An exception from the stream buffer stops the loop and is returned.

The state is the stream `is` (its buffer advances) plus a loop-specific
component `y`; `decide` returns the new `y`. ([istream.sentry]/3-4). -/
def peekLoop {Y : Type}
    (decide : Istream C T E B × Y → T.int_type → Istream C T E B → Y × Peek)
    (done : Istream C T E B × Y → Bool) (x : Istream C T E B × Y) :
    (Istream C T E B × Y) × StopCause × Option E :=
  WellFounded.fix (C := fun _ => (Istream C T E B × Y) × StopCause × Option E)
    (r := fun a b => @Istream.stepB C T E B a.1 b.1)
    (InvImage.wf (f := @Prod.fst (Istream C T E B) Y) (@Istream.stepB_wf C T E B))
    (fun x rec =>
    match hd : done x with
    | true => (x, .decided, none)
    | false =>
      match hs : x.1.sgetc with
      | .error e => (x, .decided, some e)
      | .ok c =>
        match he : isEof T c with
        | true => (x, .eof, none)
        | false =>
          let (y', pk) := decide x c x.1
          match pk with
          | .stop => ((x.1, y'), .decided, none)
          | .extractStop =>
              match hb : x.1.sbumpc with
              | .error e => ((x.1, y'), .decided, some e)
              | .ok (_, is₂) => ((is₂, y'), .decided, none)
          | .extract =>
              match hb : x.1.sbumpc with
              | .error e => ((x.1, y'), .decided, some e)
              | .ok (_c₂, is₂) =>
                rec (is₂, y') (Istream.sbumpc_step_of_sgetc hs he hb)) x

/-- The step relation of `peekLoop` is well-founded. ([istream.sentry]/3-4). -/
theorem peekLoop_wf {Y : Type} : WellFounded (fun (a b : Istream C T E B × Y) => @Istream.stepB C T E B a.1 b.1) :=
  InvImage.wf (f := @Prod.fst (Istream C T E B) Y) (@Istream.stepB_wf C T E B)

/-- `peekLoop` changes only the stream buffer (and the component `y`): every
other member of the stream is left as it was. ([istream.sentry]/3-4). -/
theorem peekLoop_preserves {Y : Type}
    (decide : Istream C T E B × Y → T.int_type → Istream C T E B → Y × Peek)
    (done : Istream C T E B × Y → Bool) (x : Istream C T E B × Y) :
    ((peekLoop decide done x).1.1).rdstate = x.1.rdstate ∧ ((peekLoop decide done x).1.1).exceptions = x.1.exceptions ∧
      ((peekLoop decide done x).1.1).skipws = x.1.skipws ∧ ((peekLoop decide done x).1.1).width = x.1.width ∧
      ((peekLoop decide done x).1.1).tie = x.1.tie ∧ ((peekLoop decide done x).1.1).loc = x.1.loc ∧
      ((peekLoop decide done x).1.1).gcount = x.1.gcount := by
  refine WellFounded.induction (C := fun x : Istream C T E B × Y => ((peekLoop decide done x).1.1).rdstate = x.1.rdstate ∧ ((peekLoop decide done x).1.1).exceptions = x.1.exceptions ∧
      ((peekLoop decide done x).1.1).skipws = x.1.skipws ∧ ((peekLoop decide done x).1.1).width = x.1.width ∧
      ((peekLoop decide done x).1.1).tie = x.1.tie ∧ ((peekLoop decide done x).1.1).loc = x.1.loc ∧
      ((peekLoop decide done x).1.1).gcount = x.1.gcount)
    (peekLoop_wf (Y := Y) (C := C) (T := T) (E := E) (B := B)) x ?_
  intro x ih
  unfold peekLoop at *
  rw [WellFounded.fix_eq]
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i hs
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rename_i he
        split
        · split
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rename_i hb
              exact Istream.sbumpc_preserves hb
          · split
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rename_i hb
              obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := Istream.sbumpc_preserves hb
              obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih (_, _) (Istream.sbumpc_step_of_sgetc hs he hb)
              exact ⟨h₁.trans p₁, h₂.trans p₂, h₃.trans p₃, h₄.trans p₄, h₅.trans p₅, h₆.trans p₆, h₇.trans p₇⟩

/-- The buffer only moves forward during a `peekLoop`: the final buffer state
is reachable from the initial one by `sbumpc()` steps. ([istream.sentry]/3-4). -/
theorem peekLoop_reach {Y : Type}
    (decide : Istream C T E B × Y → T.int_type → Istream C T E B → Y × Peek)
    (done : Istream C T E B × Y → Bool) (x : Istream C T E B × Y) :
    B.Reach x.1.rdbuf ((peekLoop decide done x).1.1).rdbuf := by
  refine WellFounded.induction (C := fun x : Istream C T E B × Y =>
      B.Reach x.1.rdbuf ((peekLoop decide done x).1.1).rdbuf)
    (peekLoop_wf (Y := Y) (C := C) (T := T) (E := E) (B := B)) x ?_
  intro x ih
  unfold peekLoop at *
  rw [WellFounded.fix_eq]
  split
  · exact @Streambuf.Reach.refl C T E B _
  · split
    · exact @Streambuf.Reach.refl C T E B _
    · rename_i hs
      split
      · exact @Streambuf.Reach.refl C T E B _
      · rename_i he
        have hc : ∃ c, x.1.sgetc = .ok c ∧ isEof T c = false := ⟨_, hs, he⟩
        obtain ⟨c, hs, he⟩ := hc
        split
        split
        · exact @Streambuf.Reach.refl C T E B _
        · split
          · exact @Streambuf.Reach.refl C T E B _
          · rename_i c' _ hb
            have hcc : c' = c := by
              obtain ⟨_, h'⟩ := Istream.sbumpc_eq_sgetc hs he
              rw [hb] at h'
              simp only [Except.ok.injEq, Prod.mk.injEq] at h'
              exact h'.1
            subst hcc
            exact @Streambuf.Reach.trans C T E B _ _ _ (Streambuf.stepOpt_reach (Istream.sbumpc_step hb he))
              (@Streambuf.Reach.refl C T E B _)
        · split
          · exact @Streambuf.Reach.refl C T E B _
          · rename_i c' is₂ hb
            have hcc : c' = c := by
              obtain ⟨_, h'⟩ := Istream.sbumpc_eq_sgetc hs he
              rw [hb] at h'
              simp only [Except.ok.injEq, Prod.mk.injEq] at h'
              exact h'.1
            subst hcc
            exact @Streambuf.Reach.trans C T E B _ _ _ (Streambuf.stepOpt_reach (Istream.sbumpc_step hb he))
              (ih (is₂, _) (Istream.sbumpc_step hb he))

/-- The exception mask is unchanged by a `peekLoop`. ([istream.sentry]/3-4). -/
theorem peekLoop_exceptions {Y : Type}
    (decide : Istream C T E B × Y → T.int_type → Istream C T E B → Y × Peek)
    (done : Istream C T E B × Y → Bool) (x : Istream C T E B × Y) :
    ((peekLoop decide done x).1.1).exceptions = x.1.exceptions :=
  (peekLoop_preserves decide done x).2.1

/-- The `gcount()` value is unchanged by a `peekLoop`. ([istream.sentry]/3-4). -/
theorem peekLoop_gcount {Y : Type}
    (decide : Istream C T E B × Y → T.int_type → Istream C T E B → Y × Peek)
    (done : Istream C T E B × Y → Bool) (x : Istream C T E B × Y) :
    ((peekLoop decide done x).1.1).gcount = x.1.gcount :=
  (peekLoop_preserves decide done x).2.2.2.2.2.2

/-- A `peekLoop` on a stream whose buffer is null stops at once with cause
`eof` (`rdbuf()->sgetc()` returns `traits::eof()`), leaving the stream unchanged. ([istream.sentry]/3-4). -/
theorem peekLoop_none {Y : Type} {decide : Istream C T E B × Y → T.int_type → Istream C T E B → Y × Peek}
    {done : Istream C T E B × Y → Bool} {x : Istream C T E B × Y} (hb : x.1.rdbuf = none)
    (hd : done x = false) : peekLoop decide done x = (x, .eof, none) := by
  unfold peekLoop
  rw [WellFounded.fix_eq]
  dsimp only
  split
  · rename_i h
    rw [hd] at h
    exact absurd h (by simp)
  · split
    · rename_i hs
      rw [Istream.sgetc_none hb] at hs
      exact absurd hs (by simp)
    · rename_i hs
      rw [Istream.sgetc_none hb] at hs
      injection hs with hs'
      subst hs'
      split
      · rfl
      · rename_i he
        rw [show isEof T T.eof = true from T.eq_int_refl _] at he
        exact Bool.noConfusion he

/-- When a `peekLoop` whose `done` is always `false` stops by its own decision
and without an exception, the next available character (if any) is one that the
decision function rejects (`Peek.stop`): the loop stopped because of the input,
not because of end-of-file. The decision must not depend on the loop's auxiliary
state `Y` and must never return `Peek.extractStop` (both hold for the whitespace
skip, whose `Y` is `Unit`). ([istream.sentry]/3-4, [istream.manip]/2). -/
theorem peekLoop_decided_stop {Y : Type}
    {decide : Istream C T E B × Y → T.int_type → Istream C T E B → Y × Peek}
    (hY : ∀ y y' c (is : Istream C T E B), (decide (is, y) c is).2 = (decide (is, y') c is).2)
    (hno : ∀ y c (is : Istream C T E B), (decide (is, y) c is).2 ≠ Peek.extractStop)
    {x : Istream C T E B × Y} {x' : Istream C T E B × Y}
    (h : peekLoop decide (fun _ => false) x = (x', .decided, none)) :
    ∃ c y, x'.1.sgetc = .ok c ∧ decide x' c x'.1 = (y, Peek.stop) := by
  have key : ∀ (x x' : Istream C T E B × Y), peekLoop decide (fun _ => false) x = (x', .decided, none) →
      ∃ c y, x'.1.sgetc = .ok c ∧ decide x' c x'.1 = (y, Peek.stop) := by
    intro x
    refine WellFounded.induction
      (C := fun x : Istream C T E B × Y => ∀ x', peekLoop decide (fun _ => false) x = (x', .decided, none) →
        ∃ c y, x'.1.sgetc = .ok c ∧ decide x' c x'.1 = (y, Peek.stop))
      (peekLoop_wf (Y := Y) (C := C) (T := T) (E := E) (B := B)) x ?_
    intro x ih x' h
    unfold peekLoop at *
    rw [WellFounded.fix_eq] at h
    split at h
    · rename_i hd
      exact absurd hd (by simp)
    · split at h
      · rename_i e hs
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, -, h3⟩ := h
        simp at h3
      · rename_i c hs
        split at h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨-, h2, -⟩ := h
          exact StopCause.noConfusion h2
        · rename_i he
          dsimp only at h
          cases hpk : (decide x c x.1).2 with
          | stop =>
            simp only [hpk] at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨h1, -, -⟩ := h
            refine ⟨c, (decide x' c x'.1).1, ?_, ?_⟩
            · rw [← h1]
              exact hs
            · refine Prod.ext rfl ?_
              rw [← h1]
              exact (hY _ x.2 c x.1).trans hpk
          | extractStop =>
            simp only [hpk] at h
            cases hb : x.1.sbumpc with
            | error e =>
              rw [hb] at h
              simp only [Prod.mk.injEq] at h
              obtain ⟨-, -, h3⟩ := h
              simp at h3
            | ok p =>
              exact absurd hpk (hno x.2 c x.1)
          | extract =>
            simp only [hpk] at h
            cases hb : x.1.sbumpc with
            | error e =>
              rw [hb] at h
              simp only [Prod.mk.injEq] at h
              obtain ⟨-, -, h3⟩ := h
              simp at h3
            | ok p =>
              rw [hb] at h
              exact ih _ (Istream.sbumpc_step_of_sgetc hs he hb) x' h
  exact key x x' h

end CppStd.Iostreams.Part04
