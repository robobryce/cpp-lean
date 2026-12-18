import CppStd.Core

/-!
# [iostream.limits.imbue] Imbue limitations

Draft: `source/iostreams.tex`, lines 69–81.
-/

namespace CppStd.Iostreams.Part01

/-- A function that may participate in a call made by the iostreams library
([iostream.limits.imbue]/1). -/
inductive Participant where
  /-- A function declared in [input.output] (named by its qualified name). -/
  | library (name : String)
  /-- A user function called from a function declared in [input.output]. -/
  | user
  /-- An overriding virtual function of a class declared in [input.output]. -/
  | override
  deriving Repr, DecidableEq, Inhabited

/-- `ios_base::imbue`. -/
def iosBaseImbue : Participant := .library "ios_base::imbue"

/-- `basic_filebuf::pubimbue`. -/
def pubimbue : Participant := .library "basic_filebuf::pubimbue"

/-- The two functions of [input.output] that are excepted from the rule of
[iostream.limits.imbue]/1. -/
def ImbueException (f : Participant) : Prop := f = iosBaseImbue ∨ f = pubimbue

instance (f : Participant) : Decidable (ImbueException f) := by
  unfold ImbueException; infer_instance

/-- The `imbue` member functions the paragraph is about. -/
inductive ImbueTarget where
  /-- `basic_ios::imbue` -/
  | basicIos
  /-- `basic_streambuf::imbue` -/
  | basicStreambuf
  deriving Repr, DecidableEq, Inhabited

/-- Abstract model of the calls that occur while the library runs:
`Calls m a b` says that `a` directly invokes `b`, and `CallsImbue m p t`
says that `p` invokes instance `t` of an `imbue` member. -/
structure CallModel where
  /-- Direct invocation. -/
  Calls : Participant → Participant → Prop
  /-- Direct invocation of an `imbue` member. -/
  CallsImbue : Participant → ImbueTarget → Prop

/-- "Causes ... to be called" ([iostream.limits.imbue]/1): the transitive
closure of direct invocation. -/
inductive CallModel.Causes (m : CallModel) : Participant → Participant → Prop where
  /-- Directly. -/
  | direct {a b} (h : m.Calls a b) : m.Causes a b
  /-- Through an intermediate participant. -/
  | trans {a b c} (h₁ : m.Causes a b) (h₂ : m.Calls b c) : m.Causes a c

/-- Every directly invoked participant is caused. -/
theorem CallModel.Causes.refl (m : CallModel) {a b} (h : m.Calls a b) : m.Causes a b := .direct h

/-- Causing is transitive. -/
theorem CallModel.Causes.trans' {m : CallModel} {a b c} (h₁ : m.Causes a b) (h₂ : m.Causes b c) :
    m.Causes a c := by
  induction h₂ with
  | direct h => exact .trans h₁ h
  | trans _ h ih => exact .trans ih h

/-- Causing is the closure of direct invocation: a caused participant is
either invoked directly or reached through one more direct call. -/
theorem CallModel.Causes.cases' {m : CallModel} {a c} (h : m.Causes a c) :
    m.Calls a c ∨ ∃ b, m.Causes a b ∧ m.Calls b c := by
  induction h with
  | direct h => exact Or.inl h
  | trans h₁ h₂ ih =>
    rcases ih with h | ⟨b', hb₁, hb₂⟩
    · exact Or.inr ⟨_, h₁, h₂⟩
    · exact Or.inr ⟨_, .trans hb₁ hb₂, h₂⟩
/-- Causing is a precongruence: anything caused by a caused participant is
caused. -/
theorem CallModel.Causes.mono {m : CallModel} {a b} (h : m.Causes a b) {c} (h₂ : m.Causes b c) :
    m.Causes a c := Causes.trans' h h₂

/-- The function itself invokes an `imbue` member. -/
def CallModel.CallsImbueAny (m : CallModel) (p : Participant) : Prop :=
  ∃ t, m.CallsImbue p t

/-- A library function `f` causes an instance of `basic_ios::imbue` or
`basic_streambuf::imbue` to be called. -/
def CallModel.CausesImbue (m : CallModel) (f : Participant) : Prop :=
  ∃ p, m.Causes f p ∧ m.CallsImbueAny p

/-- [iostream.limits.imbue]/1, first sentence: a requirement on the
implementation. No function of [input.output] other than `ios_base::imbue`
and `basic_filebuf::pubimbue` causes an instance of `basic_ios::imbue` or
`basic_streambuf::imbue` to be called. -/
def ImbueRule (m : CallModel) : Prop :=
  ∀ f p n, f = Participant.library n → m.Causes f p → m.CallsImbueAny p → ImbueException f

/-- Consequence for the implementation: under the rule, an `imbue` call caused
by a library function that is not one of the two exceptions is impossible,
hence every `imbue` call caused by such a function is made by a library
function; and if a user function or an overriding virtual invoked (directly
or not) by a library function calls `imbue`, the caller is one of the two
exceptions. -/
theorem ImbueRule.library_only (m : CallModel) (hrule : ImbueRule m)
    {f : Participant} {n : String} (hf : f = Participant.library n)
    (hnot : ¬ ImbueException f) {p} (hc : m.Causes f p) (hi : m.CallsImbueAny p) :
    ∃ n, p = Participant.library n := by
  cases p with
  | library n => exact ⟨n, rfl⟩
  | user | override =>
    exfalso
    exact hnot (hrule f _ n hf hc hi)

/-- A library function invokes (directly or indirectly, through library
code or not) a participant that calls `imbue`. -/
def CallModel.ImbueThrough (m : CallModel) (f : Participant) (p : Participant) : Prop :=
  ∃ n, f = Participant.library n ∧ m.Causes f p ∧ m.CallsImbueAny p

/-- [iostream.limits.imbue]/1, second sentence: the condition on a program
under which behavior is undefined — some user function or overriding virtual
function called from a function declared in [input.output] calls `imbue`. -/
def CallModel.UserImbueCall (m : CallModel) (f : Participant) : Prop :=
  ∃ p, m.ImbueThrough f p ∧ (p = Participant.user ∨ p = Participant.override)

/-- [iostream.limits.imbue]/1, second sentence: the behavior class `b` of a
program in which library function `f` runs conforms to the paragraph if
behavior is undefined whenever a user function or overriding virtual
function called from `f` calls `imbue`. -/
def ImbueConformance (m : CallModel) (f : Participant) (b : BehaviorClass) : Prop :=
  m.UserImbueCall f → b = BehaviorClass.undefined

/-- If the behavior of the program is not undefined, no user function or
overriding virtual function called from `f` called `imbue` (contrapositive of
[iostream.limits.imbue]/1, second sentence). -/
theorem ImbueConformance.noUserCall_of_defined {m : CallModel} {f} {b : BehaviorClass}
    (h : ImbueConformance m f b) (hb : b ≠ BehaviorClass.undefined) : ¬ m.UserImbueCall f :=
  fun hu => hb (h hu)

/-- If a user function or overriding virtual called from the library function
`f` calls `imbue`, the behavior is undefined (the second sentence of
[iostream.limits.imbue]/1). -/
theorem ImbueConformance.undefined_of_userCall {m : CallModel} {f} {b : BehaviorClass}
    (h : ImbueConformance m f b) (hu : m.UserImbueCall f) : b = BehaviorClass.undefined :=
  h hu

/-- When no user function called from `f` calls `imbue` the paragraph imposes
no classification: any behavior class conforms. -/
theorem ImbueConformance.noCondition {m : CallModel} {f} (h : ¬ m.UserImbueCall f)
    (b : BehaviorClass) : ImbueConformance m f b := fun hu => absurd hu h

/-- The classification `undefined` always conforms. -/
theorem ImbueConformance.undefined (m : CallModel) (f : Participant) :
    ImbueConformance m f BehaviorClass.undefined := fun _ => rfl

theorem ImbueRule.not_userImbue_of_nonexception (m : CallModel) (hrule : ImbueRule m)
    {f : Participant} {n : String} (hf : f = Participant.library n)
    (hnot : ¬ ImbueException f) : ¬ m.UserImbueCall f := by
  rintro ⟨p, ⟨n', hf', hc, hi⟩, hu⟩
  obtain ⟨n'', rfl⟩ := hrule.library_only m hf hnot hc hi
  cases hu with
  | inl h => exact Participant.noConfusion h
  | inr h => exact Participant.noConfusion h

/-- Model of a library that satisfies the rule: nothing calls anything. -/
def emptyCallModel : CallModel where
  Calls _ _ := False
  CallsImbue _ _ := False

theorem emptyCallModel_satisfies : ImbueRule emptyCallModel := by
  intro f p n hf hc hi
  cases hc with
  | direct h => exact h.elim
  | trans h₁ h₂ => exact h₂.elim

end CppStd.Iostreams.Part01
