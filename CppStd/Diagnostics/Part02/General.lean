import CppStd.Core

/-!
# [debugging.general] General

Vocabulary for [debugging.general]/1: subclause [debugging] "describes
functionality to introspect and interact with the execution of the program",
and its note: the facilities "interact with a program that could be tracing
the execution of a C++ program, such as a debugger".

Paragraph 1 is a scope paragraph; its content is captured as the kinds of
functionality (`Capability`) and as the protocol by which the tracing
program takes part in an execution (`Tracer`, `Handoff`). The connecting
definitions and theorems (which facility has which capability, how a tracer
determines the semantics of the functions of [debugging.utility]) live in
`CppStd.Diagnostics.Part02`, which imports this file.
-/

namespace CppStd.Diagnostics.Part02

/-- [debugging.general]/1: the two kinds of functionality that subclause
[debugging] describes: functionality to *introspect* and functionality to
*interact with* the execution of the program. -/
inductive Capability where
  /-- Functionality that reports on the execution of the program. -/
  | introspect
  /-- Functionality that acts on the execution of the program. -/
  | interact
  deriving Repr, DecidableEq, Inhabited

namespace Capability

/-- [debugging.general]/1: both kinds of functionality, introspection and
interaction, are described by the subclause. -/
def all : List Capability := [.introspect, .interact]

/-- [debugging.general]/1: each kind of functionality is in scope. -/
theorem mem_all (c : Capability) : c ∈ Capability.all := by
  cases c <;> decide

/-- [debugging.general]/1: exactly two kinds of functionality. -/
theorem all_length : Capability.all.length = 2 := rfl

/-- [debugging.general]/1: the two kinds are distinct. -/
theorem introspect_ne_interact : Capability.introspect ≠ Capability.interact := by
  decide

end Capability

/-- What the tracing program does once execution of the C++ program has been
handed to it ([debugging.general]/1 note, [debugging.utility]/1 note): the
execution "temporarily halts ... until the program is either terminated by
the debugger or the debugger resumes execution of the program". -/
inductive Handoff (σ : Type) where
  /-- The tracing program resumes execution of the program in state
  `state`. -/
  | resume (state : σ)
  /-- The tracing program terminates the program. -/
  | terminate
  deriving Repr, DecidableEq

namespace Handoff

/-- [debugging.utility]/1 note: the halt is temporary; a handoff always ends
with the tracing program either resuming execution in some state or
terminating the program, and nothing else. -/
theorem resume_or_terminate {σ : Type} (h : Handoff σ) :
    (∃ s, h = .resume s) ∨ h = .terminate := by
  cases h with
  | resume s => exact .inl ⟨s, rfl⟩
  | terminate => exact .inr rfl

/-- [debugging.utility]/1 note: a handoff that is not a termination resumes
execution in some state. -/
def resumedState {σ : Type} [Inhabited σ] : Handoff σ → σ
  | .resume s => s
  | .terminate => default

/-- [debugging.utility]/1 note: the state resumed by a `resume` handoff is
the one it names. -/
theorem resumedState_resume {σ : Type} [Inhabited σ] (s : σ) :
    (Handoff.resume s).resumedState = s := rfl

/-- Whether the tracing program terminates the program. -/
def isTerminate {σ : Type} : Handoff σ → Bool
  | .terminate => true
  | _ => false

/-- A resumed handoff is not a termination. -/
theorem isTerminate_eq_false_of_resume {σ : Type} (s : σ) :
    (Handoff.resume (σ := σ) s).isTerminate = false := rfl

end Handoff

/-- [debugging.general]/1 note: "a program that could be tracing the
execution of a C++ program, such as a debugger". In a given execution state
it is either tracing the program or not, and when execution is handed to
it, it responds by resuming or terminating the program ([debugging.utility]/1
note). -/
structure Tracer (σ : Type) where
  /-- Whether the tracing program is tracing the execution of the program
  while it is in state `s`. -/
  present : σ → Bool
  /-- What the tracing program does when execution is handed to it while
  the program is in state `s`. -/
  handoff : σ → Handoff σ

namespace Tracer

/-- [debugging.utility]/4 note: "an immediate (uncached) query to determine
if the program is being traced by a debugger" — the answer in a state is
whether the program is being traced *in that state*. -/
def query (t : Tracer σ) (s : σ) : Bool := t.present s

/-- [debugging.utility]/4 note: the query is uncached. Its answer is a
function of the current execution only, so two states in which the program is
traced differently yield different answers; a cached answer could not. -/
theorem query_uncached (t : Tracer σ) (s s' : σ) (h : t.present s ≠ t.present s') :
    t.query s ≠ t.query s' := h

/-- [debugging.utility]/4 note: the query returns `true` exactly when the
program is being traced in the state it is made in. -/
theorem query_iff (t : Tracer σ) (s : σ) : t.query s = true ↔ t.present s = true := by
  simp [query]

/-- [debugging.utility]/1 note: when execution is handed to the tracing
program, the program is either terminated or resumed in some state. -/
theorem handoff_resume_or_terminate (t : Tracer σ) (s : σ) :
    (∃ s', t.handoff s = .resume s') ∨ t.handoff s = .terminate :=
  (t.handoff s).resume_or_terminate

/-- [debugging.utility]/1 note: the tracer's response is determined by the
state in which execution is handed to it; two tracers that agree on presence
and on their response agree everywhere as tracers. -/
theorem ext {σ : Type} (t t' : Tracer σ)
    (hp : ∀ s, t.present s = t'.present s)
    (hh : ∀ s, t.handoff s = t'.handoff s) : t = t' := by
  cases t with
  | mk p h =>
    cases t' with
    | mk p' h' =>
      have hp' : p = p' := funext hp
      have hh' : h = h' := funext hh
      rw [hp', hh']

/-- A tracing program that is never present and never resumes anything. -/
def absent (σ : Type) [Inhabited σ] : Tracer σ where
  present := fun _ => false
  handoff := fun _ => .terminate

/-- The absent tracer never traces the program. -/
theorem absent_present (σ : Type) [Inhabited σ] (s : σ) :
    (Tracer.absent σ).present s = false := rfl

/-- A tracing program that is always present and resumes the program in the
state in which execution was handed to it. -/
def transparent (σ : Type) : Tracer σ where
  present := fun _ => true
  handoff := fun s => .resume s

/-- The transparent tracer always traces the program. -/
theorem transparent_present (σ : Type) (s : σ) :
    (Tracer.transparent σ).present s = true := rfl

/-- The transparent tracer resumes execution in the very state in which it
received it. -/
theorem transparent_handoff (σ : Type) (s : σ) :
    (Tracer.transparent σ).handoff s = .resume s := rfl

end Tracer

end CppStd.Diagnostics.Part02
