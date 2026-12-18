/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: [basic.life]/1 — "before" and "after" in the lifetime
  subclause refer to the "happens before" relation ([intro.multithread]).
-/

import CppStd.Core
import CppStd.Basic.Part03.Memory
import CppStd.Basic.Part03.Object
import CppStd.Basic.Part03.Behavior
import CppStd.Basic.Part03.Life

/-!
# "Happens before" in the lifetime subclause ([basic.life]/1)

In the subclause [basic.life], "before" and "after" refer to the "happens
before" relation of [intro.multithread]: an evaluation `A` *happens before*
an evaluation `B` if `A` is sequenced before `B`, or `A` synchronizes with
`B`, or `A` happens before some `X` and `X` happens before `B`
([intro.races]/9). `Execution` records the two relations of an execution,
`HappensBefore` is the relation they generate, and `Before` / `After` are the
readings this subclause gives to "before" and "after".

The object model of this unit stamps every event with a `Moment`, a natural
number, and orders events by `<`. `Execution.momentOrder` is the execution
in which time is that total order and nothing synchronizes; for it the
happens-before readings of the subclause's conditions coincide with the
`≤`/`<` readings used throughout the unit, which the `*_iff` theorems below
state.
-/

namespace CppStd.Basic.Part03

open Memory

/-! ## Executions and the "happens before" relation -/

/-- An execution of a program ([intro.multithread]/1): the moments of the
execution carry the two relations from which "happens before" is built. -/
structure Execution where
  /-- Evaluation `a` is *sequenced before* evaluation `b` ([intro.sequence]):
    a strict order (irreflexive and transitive), total among the evaluations
    of one thread. -/
  sequencedBefore : Moment → Moment → Prop
  /-- "Sequenced before" is irreflexive. -/
  sequenced_irrefl : ∀ a, ¬ sequencedBefore a a
  /-- "Sequenced before" is transitive. -/
  sequenced_trans : ∀ a b c, sequencedBefore a b → sequencedBefore b c → sequencedBefore a c
  /-- Synchronization operation `a` *synchronizes with* `b` ([intro.races]/4). -/
  synchronizesWith : Moment → Moment → Prop
  /-- No evaluation can reach itself through sequencing and synchronization:
  the union of the two relations is well-founded. -/
  wf : ∀ a, Acc (fun a b => sequencedBefore a b ∨ synchronizesWith a b) a

/-- Evaluation `a` *happens before* evaluation `b` ([intro.races]/9): `a` is
sequenced before `b`, or `a` synchronizes with `b`, or `a` happens before some
`x` and `x` happens before `b`. -/
inductive HappensBefore (E : Execution) : Moment → Moment → Prop where
  /-- `a` is sequenced before `b`. -/
  | sequenced {a b : Moment} : E.sequencedBefore a b → HappensBefore E a b
  /-- `a` synchronizes with `b`. -/
  | synchronizes {a b : Moment} : E.synchronizesWith a b → HappensBefore E a b
  /-- `a` happens before `x` and `x` happens before `b`. -/
  | trans {a x b : Moment} : HappensBefore E a x → HappensBefore E x b → HappensBefore E a b

theorem HappensBefore.of_sequenced (E : Execution) {a b : Moment} (h : E.sequencedBefore a b) :
    HappensBefore E a b := .sequenced h

theorem HappensBefore.of_synchronizes (E : Execution) {a b : Moment} (h : E.synchronizesWith a b) :
    HappensBefore E a b := .synchronizes h

/-- Every "happens before" judgment is a chain of sequenced-before and
synchronizes-with steps. -/
theorem HappensBefore.transGen (E : Execution) {a b : Moment} (h : HappensBefore E a b) :
    Relation.TransGen (fun a b => E.sequencedBefore a b ∨ E.synchronizesWith a b) a b := by
  induction h with
  | sequenced hs => exact Relation.TransGen.single (Or.inl hs)
  | synchronizes hs => exact Relation.TransGen.single (Or.inr hs)
  | trans _ _ ih₁ ih₂ => exact Relation.TransGen.trans ih₁ ih₂

/-- Accessibility along a relation forbids a cycle through its transitive
 closure. -/
theorem Acc.not_transGen_self {r : Moment → Moment → Prop} {a : Moment} (hacc : Acc r a)
    (h : Relation.TransGen r a a) : False := by
  revert h
  refine Acc.recOn hacc (motive := fun x _ => Relation.TransGen r x x → False) ?_
  intro x _ ih h
  cases h with
  | single h =>
    exact ih x h (Relation.TransGen.single h)
  | tail h₁ h₂ =>
    exact ih _ h₂ (Relation.TransGen.trans (Relation.TransGen.single h₂) h₁)

/-- "An evaluation does not happen before itself" ([intro.races]/9 note). -/
theorem not_happensBefore_self (E : Execution) (a : Moment) : ¬ HappensBefore E a a := fun h =>
  Acc.not_transGen_self (E.wf a) h.transGen

/-- `happensBefore` is asymmetric. -/
theorem happensBefore_asymm (E : Execution) {a b : Moment} (h : HappensBefore E a b) :
    ¬ HappensBefore E b a := fun h' => not_happensBefore_self E a (HappensBefore.trans h h')

/-- "Happens before" is irreflexive and transitive. -/
theorem happensBefore_irrefl (E : Execution) (a : Moment) : ¬ HappensBefore E a a :=
  not_happensBefore_self E a

/-! ## "Before" and "after" in the subclause [basic.life]/1 -/

/-- "Before" in the subclause [basic.life]/1: a moment `a` is *before* a
moment `b` if `a` happens before `b`. -/
def Before (E : Execution) (a b : Moment) : Prop := HappensBefore E a b

/-- "After" in the subclause [basic.life]/1: a moment `b` is *after* a moment
`a` if `a` happens before `b` (equivalently, `b` happens after `a`,
[intro.races]/9). -/
def After (E : Execution) (a b : Moment) : Prop := HappensBefore E b a

theorem after_iff (E : Execution) (a b : Moment) : After E a b ↔ HappensBefore E b a := Iff.rfl

theorem before_iff (E : Execution) (a b : Moment) : Before E a b ↔ HappensBefore E a b := Iff.rfl

/-- `b` is after `a` iff `a` is before `b`. -/
theorem after_iff_before (E : Execution) (a b : Moment) : After E a b ↔ Before E b a := Iff.rfl

/-- "After" is the converse of "before". -/
theorem before_of_after (E : Execution) {a b : Moment} (h : After E a b) : Before E b a := h

theorem after_of_before (E : Execution) {a b : Moment} (h : Before E a b) : After E b a := h

/-- No moment is before itself. -/
theorem not_before_self (E : Execution) (a : Moment) : ¬ Before E a a := not_happensBefore_self E a

/-- No moment is after itself. -/
theorem not_after_self (E : Execution) (a : Moment) : ¬ After E a a := not_happensBefore_self E a

/-- "Before" is transitive. -/
theorem before_trans (E : Execution) {a x b : Moment} (h₁ : Before E a x) (h₂ : Before E x b) :
    Before E a b := .trans h₁ h₂

/-- "After" is transitive. -/
theorem after_trans (E : Execution) {a x b : Moment} (h₁ : After E a x) (h₂ : After E x b) :
    After E a b := .trans h₂ h₁

/-- "Before" is asymmetric: if `a` is before `b`, then `b` is not before `a`. -/
theorem before_asymm (E : Execution) {a b : Moment} (h : Before E a b) : ¬ Before E b a :=
  happensBefore_asymm E h

/-- "After" is asymmetric. -/
theorem after_asymm (E : Execution) {a b : Moment} (h : After E a b) : ¬ After E b a :=
  happensBefore_asymm E h

/-- If `a` is before `b`, then `b` is after `a` and `a` is not after `b`. -/
theorem not_after_of_before (E : Execution) {a b : Moment} (h : Before E a b) : ¬ After E a b :=
  happensBefore_asymm E h

/-- Sequenced evaluations are ordered: `a` sequenced before `b` means `a` is
before `b` and `b` is after `a`. -/
theorem before_of_sequenced (E : Execution) {a b : Moment} (h : E.sequencedBefore a b) :
    Before E a b ∧ After E b a := ⟨.sequenced h, .sequenced h⟩

/-- Synchronizing evaluations are ordered: if `a` synchronizes with `b`, then
`a` is before `b`. -/
theorem before_of_synchronizes (E : Execution) {a b : Moment} (h : E.synchronizesWith a b) :
    Before E a b := .synchronizes h

/-! ### An execution with two threads -/

/-- An execution with two threads: moments `0`, `1`, `2` belong to the first
thread (identifier `0 = a / 5`), moments `5`, `6`, `7` to the second
(identifier `1`); evaluations of one thread are sequenced before later ones,
and the release at moment `2` synchronizes with the acquire at moment `5`. -/
def ExampleExecution : Execution where
  sequencedBefore := fun a b => a / 5 = b / 5 ∧ a < b
  sequenced_irrefl := fun a h => Nat.lt_irrefl a h.2
  sequenced_trans := fun a b c h₁ h₂ => ⟨h₁.1.trans h₂.1, Nat.lt_trans h₁.2 h₂.2⟩
  synchronizesWith := fun a b => a = 2 ∧ b = 5
  wf := fun a => Subrelation.accessible (by
    intro a b h
    rcases h with ⟨_, hlt⟩ | ⟨rfl, rfl⟩
    · exact hlt
    · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)))
    (Nat.lt_wfRel.wf.apply a)

/-- In the example, every "happens before" judgment goes from an earlier to a
later moment. -/
theorem ExampleExecution.happensBefore_lt {a b : Moment} (h : HappensBefore ExampleExecution a b) :
    a < b := by
  induction h with
  | sequenced hs => exact hs.2
  | @synchronizes a b hs =>
    have h₁ : a = 2 := hs.1
    have h₂ : b = 5 := hs.2
    rw [h₁, h₂]
    decide
  | trans _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂

/-- Moment `0` (first thread) happens before moment `7` (second thread)
through the synchronization: sequencing, synchronization, sequencing. -/
theorem ExampleExecution.happensBefore_zero_seven :
    HappensBefore ExampleExecution 0 7 :=
  HappensBefore.trans (E := ExampleExecution)
    (HappensBefore.trans (E := ExampleExecution)
      (HappensBefore.sequenced (show (0 / 5 = 2 / 5) ∧ 0 < 2 by decide))
      (HappensBefore.synchronizes (show (2 : Moment) = 2 ∧ (5 : Moment) = 5 from ⟨rfl, rfl⟩)))
    (HappensBefore.sequenced (show (5 / 5 = 7 / 5) ∧ 5 < 7 by decide))

/-- No evaluation of the second thread happens before an evaluation of the
first thread in the example: there is no synchronization in that direction. -/
theorem ExampleExecution.not_happensBefore_seven_zero :
    ¬ HappensBefore ExampleExecution 7 0 := fun h =>
  absurd (ExampleExecution.happensBefore_lt h) (by decide : ¬ (7 : Nat) < 0)

/-- Moment `0` (first thread) is before moment `7` (second thread) in the
sense of [basic.life]/1. -/
theorem example_before_zero_seven : Before ExampleExecution 0 7 :=
  ExampleExecution.happensBefore_zero_seven

/-- Moment `7` (second thread) is after moment `0` (first thread). -/
theorem example_after_seven_zero : After ExampleExecution 7 0 :=
  ExampleExecution.happensBefore_zero_seven

/-- No moment of the example is before or after itself, and "before" is
asymmetric, in any execution. -/
theorem example_not_before_self (a : Moment) : ¬ Before ExampleExecution a a :=
  not_before_self ExampleExecution a

theorem example_before_asymm {a b : Moment} (h : Before ExampleExecution a b) :
    ¬ After ExampleExecution a b :=
  not_after_of_before ExampleExecution h

/-! ## The total-order execution of the object model -/

/-- The union of "sequenced before" and "synchronizes with" in the total-order
execution is contained in `<`. -/
theorem lt_subrelation : Subrelation (fun a b : Moment => a < b ∨ False) (fun a b => a < b) := by
  intro a b h
  cases h with
  | inl hlt => exact hlt
  | inr hf => exact hf.elim

/-- Every moment is accessible along `<` (or a contradiction). -/
theorem momentOrder_wf (a : Moment) : Acc (fun a b => a < b ∨ False) a :=
  Subrelation.accessible lt_subrelation (Nat.lt_wfRel.wf.apply a)

/-- The execution in which every moment is sequenced before every later
moment (all evaluations form one sequence) and no evaluation synchronizes
with another: time is the total order of `Moment`. -/
def Execution.momentOrder : Execution where
  sequencedBefore := fun a b => a < b
  sequenced_irrefl := fun a => Nat.lt_irrefl a
  sequenced_trans := fun _ _ _ h₁ h₂ => Nat.lt_trans h₁ h₂
  synchronizesWith := fun _ _ => False
  wf := momentOrder_wf

/-- In the total-order execution, `a` is before `b` iff `a < b`. -/
theorem happensBefore_momentOrder_iff (a b : Moment) :
    HappensBefore Execution.momentOrder a b ↔ a < b := by
  constructor
  · intro h
    induction h with
    | sequenced hs => exact hs
    | synchronizes hs => exact hs.elim
    | trans _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂
  · intro h
    exact .sequenced h

/-- In the total-order execution, "before" is `<`. -/
theorem before_momentOrder_iff (a b : Moment) :
    Before Execution.momentOrder a b ↔ a < b := happensBefore_momentOrder_iff a b

/-- In the total-order execution, "after" is `>`. -/
theorem after_momentOrder_iff (a b : Moment) :
    After Execution.momentOrder a b ↔ b < a := happensBefore_momentOrder_iff b a

/-- Not before: in the total-order execution, `a` is not before `b` iff
`b ≤ a`. -/
theorem not_before_momentOrder_iff (a b : Moment) :
    ¬ Before Execution.momentOrder a b ↔ b ≤ a := by
  rw [before_momentOrder_iff]
  exact Nat.not_lt

/-- Not after: in the total-order execution, `b` is not after `a` iff `b ≤ a`. -/
theorem not_after_momentOrder_iff (a b : Moment) :
    ¬ After Execution.momentOrder b a ↔ b ≤ a := by
  rw [after_momentOrder_iff]
  exact Nat.not_lt

/-! ## Lifetime in terms of "before" and "after" ([basic.life]/2) -/

/-- The lifetime of `o` has begun by `t`: the moment its initialization is
complete is not after `t` ([basic.life]/2). -/
def LifetimeBegunBy (E : Execution) (o : Object) (t : Moment) : Prop := ¬ Before E t o.birth

/-- The lifetime of `o` has ended by `t`: there is a moment at which it ended
and that moment is before `t` ([basic.life]/2). -/
def LifetimeEndedBefore (E : Execution) (o : Object) (t : Moment) : Prop :=
  match o.death with
  | none => False
  | some d => Before E d t

/-- Whether `o` is within its lifetime at `t`, read with "before" and "after"
as in [basic.life]/1: the moment its lifetime begins is not after `t`, and
`t` is before the moment its lifetime ends (if it ever ends). -/
def Object.withinLifetimeHB (E : Execution) (o : Object) (t : Moment) : Prop :=
  LifetimeBegunBy E o t ∧ (match o.death with | none => True | some d => Before E t d)

/-- In the total-order execution, the "happens before" reading of "within the
lifetime" is the `≤` reading of the object model. -/
theorem withinLifetimeHB_momentOrder_iff (o : Object) (t : Moment) :
    Object.withinLifetimeHB Execution.momentOrder o t ↔ o.withinLifetime t := by
  unfold Object.withinLifetimeHB LifetimeBegunBy Object.withinLifetime
  rcases hd : o.death with _ | d
  · simp [not_before_momentOrder_iff]
  · simp [before_momentOrder_iff]

/-- Once the moment at which the lifetime of `o` begins is before `t`, its
lifetime has begun by `t`: "before" is asymmetric. -/
theorem LifetimeBegunBy.of_birthBefore (E : Execution) (o : Object) {t : Moment}
    (h : Before E o.birth t) : LifetimeBegunBy E o t := fun hb => happensBefore_asymm E h hb

/-- If the lifetime of `o` begins before `t` and `o` never dies, then `o` is
within its lifetime at `t`. -/
theorem withinLifetimeHB_of_birthBefore (E : Execution) (o : Object) {t : Moment}
    (h : Before E o.birth t) (hdeath : o.death = none) :
    Object.withinLifetimeHB E o t := by
  refine ⟨LifetimeBegunBy.of_birthBefore E o h, ?_⟩
  rw [hdeath]
  exact True.intro

/-- If the lifetime of `o` ends before `t`, then `o` is not within its
lifetime at `t`, whatever its initialization: "before" is transitive and
irreflexive. -/
theorem not_withinLifetimeHB_of_deathBefore (E : Execution) (o : Object) {t : Moment}
    {d : Moment} (hdeath : o.death = some d) (h : Before E d t) :
    ¬ Object.withinLifetimeHB E o t := by
  rintro ⟨_, hnot⟩
  rw [hdeath] at hnot
  exact not_before_self E t (hnot.trans h)

/-- The lifetime of `o` has not begun by any moment before its birth. -/
theorem not_withinLifetimeHB_of_beforeBirth (E : Execution) (o : Object) {t : Moment}
    (h : Before E t o.birth) : ¬ Object.withinLifetimeHB E o t :=
  fun hw => hw.1 h

/-! ## The window of [basic.life]/6 in terms of "before" and "after" -/

/-- The storage which the object occupied is reused or released at a given
moment, or never (if `none`); the moment `t` lies before it. -/
def StorageReusedOrReleasedAfter (E : Execution) (t : Moment) (reuseAt : Option Moment) : Prop :=
  match reuseAt with
  | none => True
  | some r => Before E t r

/-- A pointer that represents the address of the storage location where `o`
will be or was located may be used in limited ways ([basic.life]/6): here,
after the lifetime of `o` has ended and before the storage which the object
occupied is reused or released. -/
def PointerOutsideLifetimeHB (E : Execution) (o : Object) (t : Moment)
    (reusedOrReleasedAt : Option Moment) : Prop :=
  LifetimeEndedBefore E o t ∧ StorageReusedOrReleasedAfter E t reusedOrReleasedAt

/-- In the total-order execution, the window is `death < t` and, if the
storage is reused or released, `t < that moment`. -/
theorem pointerOutsideLifetimeHB_momentOrder_iff (o : Object) (t : Moment)
    (r : Option Moment) :
    PointerOutsideLifetimeHB Execution.momentOrder o t r ↔
      LifetimeEndedBefore Execution.momentOrder o t ∧
        (match r with | none => True | some r => t < r) := by
  unfold PointerOutsideLifetimeHB StorageReusedOrReleasedAfter
  cases r with
  | none => simp
  | some r => simp only [before_momentOrder_iff]

/-- The object model's window for using such a pointer follows from the
"happens before" one in the total-order execution. -/
theorem PointerOutsideLifetime_of_HB {o : Object} {t d r : Moment}
    (hdeath : o.death = some d) (hend : o.destructionEnd = some r)
    (hcd : o.constructionStart ≤ d)
    (h : PointerOutsideLifetimeHB Execution.momentOrder o t (some r)) :
    PointerOutsideLifetime o t := by
  obtain ⟨h1, h2⟩ := (pointerOutsideLifetimeHB_momentOrder_iff o t (some r)).1 h
  have hdt : d < t := by
    rw [LifetimeEndedBefore, hdeath] at h1
    exact (before_momentOrder_iff d t).1 h1
  have hnot : ¬ (t < d) := fun h => Nat.not_lt_of_gt hdt h
  refine ⟨?_, Nat.le_trans hcd (Nat.le_of_lt hdt), ?_⟩
  · simp [Object.aliveAt, hdeath, hnot]
  · simp only [hend]
    exact Nat.le_of_lt h2

/-- Using such a pointer in one of the prohibited ways of [basic.life]/6 has
undefined behavior, whichever execution orders the events. -/
theorem pointerOutsideLifetimeHB_ub (E : Execution) (o : Object) (t : Moment)
    (r : Option Moment) (u : OutsidePointerUse)
    (h : PointerOutsideLifetimeHB E o t r) (hu : outsidePointerUseUB u = true) :
    ubIf (PointerOutsideLifetimeHB E o t r ∧ outsidePointerUseUB u = true) = .undefined :=
  behaviorIf_of_cond _ ⟨h, hu⟩

/-! ## The new-expression rule of [basic.life]/2 in terms of "before" -/

/-- When evaluating a new-expression, storage is considered reused after the
storage is returned from the allocation function, but before the evaluation of
the new-initializer ([basic.life]/2): the reuse is after the return of the
allocation function and before the evaluation of the new-initializer. -/
def storageReusedByNewHB (E : Execution) (allocReturn reuse newInit : Moment) : Prop :=
  Before E allocReturn reuse ∧ Before E reuse newInit

/-- In the total-order execution, the rule reads `return < reuse < init`. -/
theorem storageReusedByNewHB_momentOrder_iff (allocReturn reuse newInit : Moment) :
    storageReusedByNewHB Execution.momentOrder allocReturn reuse newInit ↔
      allocReturn < reuse ∧ reuse < newInit := by
  unfold storageReusedByNewHB
  rw [before_momentOrder_iff, before_momentOrder_iff]

/-- The example of [basic.life]/2 in "happens before" terms: when the storage
of `x` is reused before the evaluation of the new-initializer `x.m`, the
lifetime of `x` has ended before that evaluation, so `x.m` refers to an object
outside its lifetime. -/
theorem newExprExampleHB (E : Execution) (x : Object) {allocReturn reuse newInit : Moment}
    (h : storageReusedByNewHB E allocReturn reuse newInit)
    (hdeath : x.death = some reuse) : ¬ Object.withinLifetimeHB E x newInit :=
  not_withinLifetimeHB_of_deathBefore E x hdeath h.2

/-- A glvalue used to access an object outside its lifetime has undefined
behavior ([basic.life]/7); applied to the example above. -/
theorem newExprExampleHB_ub (E : Execution) (x : Object) {allocReturn reuse newInit : Moment}
    (h : storageReusedByNewHB E allocReturn reuse newInit)
    (_hdeath : x.death = some reuse)
    (hacc : outsideGlvalueUseUB .access = true) :
    ubIf (storageReusedByNewHB E allocReturn reuse newInit ∧ outsideGlvalueUseUB .access = true) =
      .undefined :=
  behaviorIf_of_cond _ ⟨h, hacc⟩

/-! ## The note of [basic.life]/7 in terms of "before" -/

/-- A reference at `t` to an object `o` that is under construction
(construction has started, its lifetime has not begun) is *unsynchronized*
with the construction: the start of the construction is before `t`, but the
moment the lifetime begins is not. -/
def UnsynchronizedConstructionReferenceHB (E : Execution) (o : Object) (t : Moment) : Prop :=
  Before E o.constructionStart t ∧ Before E t o.birth

/-- In the total-order execution, this is the object model's
`UnsynchronizedConstructionReference`. -/
theorem unsynchronizedConstructionReferenceHB_momentOrder_iff (w : World) (o : Object) (t : Moment) :
    UnsynchronizedConstructionReferenceHB Execution.momentOrder o t ↔
      UnsynchronizedConstructionReference w o t := by
  unfold UnsynchronizedConstructionReferenceHB UnsynchronizedConstructionReference
  rw [before_momentOrder_iff, before_momentOrder_iff]

/-- If the lifetime of `o` begins before `t`, then a reference at `t` is not
an unsynchronized reference to `o` under construction ([basic.life]/7). -/
theorem not_unsynchronized_of_birthBefore (E : Execution) (o : Object) {t : Moment}
    (h : Before E o.birth t) : ¬ UnsynchronizedConstructionReferenceHB E o t := by
  rintro ⟨_, h2⟩
  exact not_before_self E t (h2.trans h)

end CppStd.Basic.Part03
