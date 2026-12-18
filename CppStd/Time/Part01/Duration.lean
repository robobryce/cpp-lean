import CppStd.Core
import CppStd.Time.Part01.Traits

/-!
# [time.duration.general] — class template `duration`
-/

namespace CppStd.Time.Part01

/-! ### Synopsis -/

/-- [time.duration.general]/1, synopsis: `duration<Rep, Period>` measures time
between two points as a count of ticks; `rep` is the exposition-only member
`rep_` and holds the count. -/
structure Duration (R : Type) (P : Ratio) where
  /-- `rep_`: the count of ticks of `Period` ([time.duration.general]/1). -/
  rep : R

/-- The tick period of a `duration` type ([time.duration.general]/1). -/
def Duration.period (P : Ratio) : Ratio := P

/-! ### Validity of a specialization [time.duration.general]/2–3 -/

/-- [time.duration.general]/2: `Rep` shall be an arithmetic type or a class
emulating an arithmetic type; in this model such a class is exactly an
`Arith` instance. -/
def repRequirement (R : Type) : Requirement := ⟨Nonempty (Arith R), .illFormed⟩

/-- Entity of the `duration` class template in the program. -/
structure DurationTemplate where
  /-- The class entity of `chrono::duration`. -/
  id : EntityId
  deriving Repr, DecidableEq, Inhabited

/-- Whether a type names a specialization of `chrono::duration`. -/
def isDurationSpecialization (dur : DurationTemplate) : CppType → Bool
  | .class_ id => id == dur.id
  | _ => false

/-- [time.duration.general]/2: instantiating `duration` with a cv-qualified
type or a specialization of `duration` as `Rep` makes the program ill-formed. -/
def repConformance (dur : DurationTemplate) (t : QualType) : Conformance :=
  match t.cv == CV.none, isDurationSpecialization dur t.ty with
  | false, _ => .illFormed
  | true, true => .illFormed
  | true, false => .wellFormed

theorem repConformance_wellFormed_iff (dur : DurationTemplate) (t : QualType) :
    repConformance dur t = .wellFormed ↔
      t.cv = CV.none ∧ isDurationSpecialization dur t.ty = false := by
  cases hb : t.cv == CV.none with
  | false =>
    have hc : repConformance dur t = Conformance.illFormed := by rw [repConformance, hb]
    exact ⟨fun h => Conformance.noConfusion (hc ▸ h),
      fun h => absurd h.1 (fun e => by simp [e] at hb)⟩
  | true =>
    cases hd : isDurationSpecialization dur t.ty with
    | true =>
      have hc : repConformance dur t = Conformance.illFormed := by rw [repConformance, hb, hd]
      exact ⟨fun h => Conformance.noConfusion (hc ▸ h), fun h => absurd h.2 (by decide)⟩
    | false =>
      have hc : repConformance dur t = Conformance.wellFormed := by rw [repConformance, hb, hd]
      exact ⟨fun _ => ⟨of_decide_eq_true hb, rfl⟩, fun _ => hc⟩

/-- `duration<int, milli>` is a valid specialization; `duration<const int, milli>`
and `duration<duration<int, milli>, milli>` are ill-formed. -/
example (dur : DurationTemplate) :
    repConformance dur (.unqual (.fundamental .int)) = .wellFormed := by
  simp [repConformance, isDurationSpecialization, QualType.unqual, CV.none, QualType.ty, QualType.cv]

example (dur : DurationTemplate) :
    repConformance dur (.addCV (.unqual (.fundamental .int)) CV.c) = .illFormed := by
  simp only [repConformance, QualType.addCV, QualType.cv, QualType.unqual, CV.union, CV.c, CV.none]
  rfl

example (dur : DurationTemplate) :
    repConformance dur (.unqual (.class_ dur.id)) = .illFormed := by
  simp [repConformance, isDurationSpecialization, QualType.unqual, CV.none, QualType.ty, QualType.cv]

/-- [time.duration.general]/3: if `Period` is not a specialization of `ratio`,
the program is ill-formed. -/
def periodIsRatioRequirement (P : Ratio) : Requirement := ⟨P.IsReduced, .illFormed⟩

/-- [time.duration.general]/3: if `Period::num` is not positive, the program is
ill-formed. -/
def periodNumPositiveRequirement (P : Ratio) : Requirement := ⟨0 < P.num, .illFormed⟩

/-- A `duration` specialization is well-formed exactly when both `Period`
requirements hold, i.e. when `Period` is a tick period. -/
theorem periodRequirements_wellFormed (P : Ratio) :
    (periodIsRatioRequirement P).holds ∧ (periodNumPositiveRequirement P).holds ↔ P.IsPeriod := Iff.rfl

/-- [time.duration.general]/5 example: `duration<long, ratio<60>>`,
`duration<long long, milli>` and `duration<double, ratio<1, 30>>` are valid. -/
example : (⟨60, 1⟩ : Ratio).IsPeriod := ⟨⟨by decide, by decide⟩, by decide⟩

example : Ratio.milli.IsPeriod := Ratio.milli_IsPeriod

example : (Ratio.norm 1 30).IsPeriod := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> decide

/-! [time.duration.general]/4: members of `duration` do not throw exceptions
other than those thrown by the indicated operations on their representations.
In this model representation operations are total, so every member below is a
total function. -/

/-- [time.duration.general]/5: the defaulted copy constructor is `constexpr`
iff copying `rep_` is constexpr-suitable. `constexprSuitable f` says that
every full-expression in the body of `f` is a constant expression
([dcl.constexpr]). -/
def copyConstructorIsConstexpr {R : Type} (constexprSuitable : (R → R) → Prop) : Prop :=
  constexprSuitable (fun x => x)

/-! ### [time.duration.cons] Constructors -/

/-- [time.duration.cons]/1 `Constraints`: `is_convertible_v<const Rep2&, rep>`
and either `rep` is treated as floating-point or `Rep2` is not. -/
def repCtorConstraints (tr : TypeTraits T) (rep rep2 : T) : Prop :=
  tr.isConvertible rep2 rep = true ∧
    (tr.treatAsFloatingPoint rep = true ∨ tr.treatAsFloatingPoint rep2 = false)

/-- [time.duration.cons]/2 `Effects`: initializes `rep_` with `r`, i.e. with
`r` converted to `rep`. -/
def Duration.ofRep (conv : R2 → R) (r : R2) : Duration R P := ⟨conv r⟩

/-- The example of [time.duration.cons]/1: `duration<int, milli> d(3)` is OK. -/
example (I : Implementation) : repCtorConstraints (fundamentalTraits I) .int .int := by
  simp only [repCtorConstraints, fundamentalTraits]; decide

/-- `duration<int, milli> d2(3.5)` is an error. -/
example (I : Implementation) : ¬repCtorConstraints (fundamentalTraits I) .int .double := by
  simp only [repCtorConstraints, fundamentalTraits]; decide

/-- [time.duration.cons]/3 `Constraints`: `is_convertible_v<const Rep2&, rep>`,
`ratio_divide<Period2, period>` is a valid ratio specialization, and either
`rep` is treated as floating-point or `ratio_divide<Period2, period>::den` is
`1` and `Rep2` is not. -/
def convertingCtorConstraints (tr : TypeTraits T) (rep rep2 : T) (P P2 : Ratio) : Prop :=
  tr.isConvertible rep2 rep = true ∧ (P2.div P).IsReduced ∧
    (tr.treatAsFloatingPoint rep = true ∨ ((P2.div P).den = 1 ∧ tr.treatAsFloatingPoint rep2 = false))

/-- [time.duration.cons]/4 `Effects`: initializes `rep_` with
`duration_cast<duration>(d).count()`. -/
def Duration.ofDuration (cast : R2 → R) (d : Duration R2 P2) : Duration R P :=
  Duration.ofRep cast d.rep

/-- The example of [time.duration.cons]/3: `duration<int, micro> us = ms` is OK
(`milli / micro` has denominator 1) while `duration<int, milli> ms2 = us` is
an error (`micro / milli = 1 / 1000`): the requirement prevents implicit
truncation. -/
example (I : Implementation) :
    convertingCtorConstraints (fundamentalTraits I) .int .int Ratio.micro Ratio.milli := by
  simp only [convertingCtorConstraints, fundamentalTraits]
  refine ⟨by decide, ⟨by decide, by decide⟩, Or.inr ⟨by decide, by decide⟩⟩

example (I : Implementation) :
    ¬convertingCtorConstraints (fundamentalTraits I) .int .int Ratio.milli Ratio.micro := by
  simp only [convertingCtorConstraints, fundamentalTraits]
  intro h
  rcases h with ⟨-, h2, h | ⟨h, -⟩⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- [time.duration.cons]/3 note: for a floating-point representation the
conversion is allowed regardless of the periods. -/
theorem convertingCtorConstraints_of_floating (tr : TypeTraits T) {rep rep2 : T} {P P2 : Ratio}
    (h : tr.treatAsFloatingPoint rep = true) (hc : tr.isConvertible rep2 rep = true)
    (hr : (P2.div P).IsReduced) : convertingCtorConstraints tr rep rep2 P P2 :=
  ⟨hc, hr, Or.inl h⟩

/-! ### [time.duration.observer] -/

/-- [time.duration.observer]/1 `Returns`: `rep_`. -/
def Duration.count (d : Duration R P) : R := d.rep

theorem Duration.count_mk (r : R) : Duration.count (⟨r⟩ : Duration R P) = r := rfl

/-! ### [time.duration.arithmetic] -/

/-- The value returned by a member together with the state of the object after
the call (`*this`). -/
structure Eval (α β : Type) where
  /-- The value returned. -/
  returned : β
  /-- The object after the call. -/
  after : α

/-- A call of a `duration` member that may throw: the exceptions thrown by the
member, and the exceptions thrown by the representation operations it
performs. -/
structure EvalEx (α β : Type) where
  /-- The value returned and the object after the call. -/
  eval : Eval α β
  /-- Exceptions thrown by the member. -/
  throws : List String
  /-- Exceptions thrown by the representation operations performed. -/
  repThrows : List String

/-- [time.duration.general]/4: members of `duration` do not throw exceptions
other than those thrown by the indicated operations on their representations:
the exceptions of a member are exactly those of the representation operations
it performs. -/
def ThrowsOnlyRepOps {α β : Type} (m : α → EvalEx α β) : Prop :=
  ∀ a, (m a).throws = (m a).repThrows

/-- A member built from the representation evaluations `ev` whose
representation operations throw exactly `ops a` throws nothing beyond the
representation operations ([time.duration.general]/4). -/
def EvalEx.ofRepOps {α β : Type} (ev : α → Eval α β) (ops : α → List String) :
    α → EvalEx α β := fun a => ⟨ev a, ops a, ops a⟩

theorem throwsOnlyRepOps_ofRepOps {α β : Type} (ev : α → Eval α β) (ops : α → List String) :
    ThrowsOnlyRepOps (EvalEx.ofRepOps ev ops) := fun _ => rfl

variable {R : Type} [Arith R] {P : Ratio}

/-- [time.duration.arithmetic]/1 `operator+`, `Returns`: `common_type_t<duration>(*this)`;
the common type of a `duration` with itself has period `P.gcd P = P`. -/
def Duration.unaryPlus (d : Duration R P) : Duration R (P.gcd P) := ⟨d.rep⟩

/-- The common type of a `duration` with itself has the same period. -/
theorem Duration.period_gcd_self (hP : P.IsPeriod) : P.gcd P = P := by
  refine Ratio.gcd_self P |>.trans ?_
  rw [Int.natAbs_of_nonneg (Int.le_of_lt hP.1.1), Int.natAbs_of_nonneg (Int.le_of_lt hP.2)]

omit [Arith R] in
/-- With [time.duration.arithmetic]/1's period being `P`, `operator+` returns
`*this`. -/
theorem Duration.unaryPlus_count (d : Duration R P) : (Duration.unaryPlus d).rep = d.rep := rfl

/-- [time.duration.arithmetic]/2 `operator-`, `Returns`:
`common_type_t<duration>(-rep_)`. -/
def Duration.unaryNeg (d : Duration R P) : Duration R (P.gcd P) := ⟨Arith.neg d.rep⟩

/-- [time.duration.arithmetic]/3 `operator++`, `Effects`: equivalent to
`++rep_`; `Returns`: `*this`. -/
def Duration.incr (d : Duration R P) : Duration R P := ⟨Arith.add d.rep (Arith.ofInt 1)⟩

/-- [time.duration.arithmetic]/5 `operator--`, `Effects`: equivalent to `--rep_`. -/
def Duration.decr (d : Duration R P) : Duration R P := ⟨Arith.sub d.rep (Arith.ofInt 1)⟩

/-- Prefix `++`: returns `*this` after `++rep_`. -/
def Duration.preIncr (d : Duration R P) : Eval (Duration R P) (Duration R P) :=
  ⟨Duration.incr d, Duration.incr d⟩

/-- [time.duration.arithmetic]/4 `operator++(int)`, `Effects`: equivalent to
`return duration(rep_++)`: returns the old value and increments `*this`. -/
def Duration.postIncr (d : Duration R P) : Eval (Duration R P) (Duration R P) :=
  ⟨d, Duration.incr d⟩

/-- Prefix `--`: returns `*this` after `--rep_`. -/
def Duration.preDecr (d : Duration R P) : Eval (Duration R P) (Duration R P) :=
  ⟨Duration.decr d, Duration.decr d⟩

/-- [time.duration.arithmetic]/6 `operator--(int)`, `Effects`: equivalent to
`return duration(rep_--)`. -/
def Duration.postDecr (d : Duration R P) : Eval (Duration R P) (Duration R P) :=
  ⟨d, Duration.decr d⟩

/-- [time.duration.arithmetic]/7 `operator+=`, `Effects`: equivalent to
`rep_ += d.count()`; `Returns`: `*this`. -/
def Duration.plusEq (d rhs : Duration R P) : Eval (Duration R P) (Duration R P) :=
  ⟨⟨Arith.add d.rep rhs.rep⟩, ⟨Arith.add d.rep rhs.rep⟩⟩

/-- [time.duration.arithmetic]/8 `operator-=`. -/
def Duration.minusEq (d rhs : Duration R P) : Eval (Duration R P) (Duration R P) :=
  ⟨⟨Arith.sub d.rep rhs.rep⟩, ⟨Arith.sub d.rep rhs.rep⟩⟩

/-- [time.duration.arithmetic]/9 `operator*=(const rep&)`, `Effects`:
`rep_ *= rhs`; `Returns`: `*this`. -/
def Duration.mulEq (d : Duration R P) (rhs : R) : Eval (Duration R P) (Duration R P) :=
  ⟨⟨Arith.mul d.rep rhs⟩, ⟨Arith.mul d.rep rhs⟩⟩

/-- [time.duration.arithmetic]/10 `operator/=(const rep&)`. -/
def Duration.divEq (d : Duration R P) (rhs : R) : Eval (Duration R P) (Duration R P) :=
  ⟨⟨Arith.div d.rep rhs⟩, ⟨Arith.div d.rep rhs⟩⟩

/-- [time.duration.arithmetic]/11 `operator%=(const rep&)`, `Effects`:
`rep_ %= rhs`. -/
def Duration.modEqRep (d : Duration R P) (rhs : R) : Eval (Duration R P) (Duration R P) :=
  ⟨⟨Arith.mod d.rep rhs⟩, ⟨Arith.mod d.rep rhs⟩⟩

/-- [time.duration.arithmetic]/12 `operator%=(const duration&)`, `Effects`:
`rep_ %= rhs.count()`. -/
def Duration.modEq (d rhs : Duration R P) : Eval (Duration R P) (Duration R P) :=
  Duration.modEqRep d rhs.rep

/-- [time.duration.arithmetic]/8, /10, /12, /14, /16, /18, /20 `Returns`: every
compound-assignment member returns `*this`, i.e. the object after
the effect ([time.duration.arithmetic]/7–12 `Returns`). -/
theorem Duration.compound_returns_this (d rhs : Duration R P) :
    (Duration.plusEq d rhs).returned = (Duration.plusEq d rhs).after ∧
    (Duration.minusEq d rhs).returned = (Duration.minusEq d rhs).after ∧
    (Duration.modEq d rhs).returned = (Duration.modEq d rhs).after := ⟨rfl, rfl, rfl⟩

/-- [time.duration.arithmetic]/4, /6 `Returns`: prefix increment and decrement
return `*this`; postfix return the old
value and leave `*this` incremented/decremented. -/
theorem Duration.prePost (d : Duration R P) :
    (Duration.preIncr d).returned = (Duration.preIncr d).after ∧
    (Duration.preDecr d).returned = (Duration.preDecr d).after ∧
    (Duration.postIncr d).returned = d ∧ (Duration.postIncr d).after = Duration.incr d ∧
    (Duration.postDecr d).returned = d ∧ (Duration.postDecr d).after = Duration.decr d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### [time.duration.special] Special values -/

/-- [time.duration.special]/1–3: `zero()`, `min()` and `max()` are
`duration(duration_values<rep>::zero())`, `::min()` and `::max()` respectively. -/
def Duration.zero (DV : DurationValues R) : Duration R P := ⟨DV.zero⟩

/-- `duration::min()`. -/
def Duration.min (DV : DurationValues R) : Duration R P := ⟨DV.min⟩

/-- `duration::max()`. -/
def Duration.max (DV : DurationValues R) : Duration R P := ⟨DV.max⟩

/-- The `Remarks` on `duration_values` give `min() <= zero() < max()` for the
`duration` special values as well. -/
theorem Duration.min_le_zero_lt_max (DV : DurationValues R) :
    Arith.le R (Duration.min (P := P) DV).rep (Duration.zero (P := P) DV).rep ∧
    Arith.lt (Duration.zero (P := P) DV).rep (Duration.max (P := P) DV).rep :=
  ⟨DV.min_le_zero, DV.zero_lt_max⟩

/-- [time.traits.duration.values]/3: `zero()` is the additive identity, so
`d += d.zero()` leaves `d` unchanged:
`d += d.zero()` leaves `d` unchanged. -/
theorem Duration.add_zero (DV : DurationValues R) (d : Duration R P) :
    (Duration.plusEq d (Duration.zero (P := P) DV)).after = d := by
  cases d
  simp [Duration.plusEq, Duration.zero, (DV.zero_additive_identity _).1]

end CppStd.Time.Part01
