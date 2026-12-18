import CppStd.Meta.Part02.Rqmts

/-!
# Logical operator traits ([meta.logical])
-/

namespace CppStd.Meta.Part02

/-! ## [meta.logical]/1-6: `conjunction` -/

/-- A template type argument `B` of `conjunction`/`disjunction`: `B::value`
is a member convertible to `bool` that is instantiated on demand ([meta.logical]/3). -/
structure LogicalArg where
  /-- `bool(B::value)`, evaluated lazily. -/
  value : Thunk Bool
  /-- `B` is a class type usable as a base class ([meta.logical]/4). -/
  isClass : Bool := true
  /-- `value` is a member convertible to `bool` that is not hidden and is
  unambiguously available in `B` ([meta.logical]/4). -/
  valueVisible : Bool := true

instance : Repr (Thunk Bool) where
  reprPrec t _ := repr t.get

deriving instance Repr for LogicalArg

instance : Repr (Thunk Bool) where
  reprPrec t _ := repr t.get

deriving instance Repr for LogicalArg

@[simp] theorem Thunk.pure_get (a : Bool) : (Thunk.pure a).get = a := rfl
@[simp] theorem Thunk.mk_get (f : Unit → Bool) : (Thunk.mk f).get = f () := rfl

/-- An argument with a given (strict) value. -/
def LogicalArg.of (b : Bool) : LogicalArg := { value := Thunk.pure b }

/-- [meta.logical]/4 requirement on an argument whose `::value` is
instantiated: `B` is usable as a base class and `value` is not hidden and
unambiguously available. -/
def LogicalArg.wellFormed (B : LogicalArg) : Prop :=
  B.isClass = true ∧ B.valueVisible = true

/-- The member names of the base class, other than `conjunction`/`operator=`,
are not hidden and unambiguously available in the trait ([meta.logical]/6). -/
def LogicalArg.membersVisible (B : LogicalArg) : Prop := B.valueVisible = true

/-- [meta.logical]/5: the base of `conjunction<B1, ..., BN>` is the first
`Bi` with `bool(Bi::value)` false in the list `true_type, B1, ..., BN`, or the
last type in the list if there is none. -/
def conjunctionBase : List LogicalArg → LogicalArg
  | [] => LogicalArg.of true
  | B :: Bs => if B.value.get then conjunctionBase Bs else B
  termination_by Bs => Bs.length
  decreasing_by all_goals simp

/-- [meta.logical]/2: `conjunction<B1, ..., BN>` forms the logical conjunction
of its arguments; instantiating `::value` does not require `B_j::value` for
`j > i` when `B_i::value` is false (short-circuiting). -/
def conjunction : List LogicalArg → LogicalArg
  | [] => LogicalArg.of true
  | B :: Bs =>
    if B.value.get then { value := Thunk.mk fun _ => (conjunction Bs).value.get } else LogicalArg.of false

/-- [meta.logical]/5: the base characteristic of `conjunction` has the same
`value` as `conjunction` itself. -/
theorem conjunction_base_value (Bs : List LogicalArg) :
    (conjunctionBase Bs).value.get = (conjunction Bs).value.get := by
  induction Bs with
  | nil => simp [conjunction, conjunctionBase, LogicalArg.of]
  | cons B Bs ih =>
    simp only [conjunctionBase, conjunction, LogicalArg.of]
    split
    · simpa using ih
    · simp_all

/-- `conjunction<Bs>::value` is true iff every `Bi::value` is true. -/
theorem conjunction_true_iff (Bs : List LogicalArg) :
    (conjunction Bs).value.get = true ↔ ∀ B ∈ Bs, B.value.get = true := by
  induction Bs with
  | nil => simp [conjunction, LogicalArg.of]
  | cons B Bs ih =>
    simp only [conjunction, List.mem_cons, LogicalArg.of]
    split
    · simp only [Thunk.mk_get]
      rw [ih]
      simp_all
    · simp_all

/-- [meta.logical]/2 short-circuiting: if `B::value` is false, the tail's
values are never forced. -/
theorem conjunction_shortCircuit (B : LogicalArg) (Bs : List LogicalArg) (h : B.value.get = false) :
    conjunction (B :: Bs) = LogicalArg.of false := by
  simp only [conjunction]; rw [h]; rfl

/-- [meta.logical]/6: the member names of the base class, other than
`conjunction` and `operator=`, are not hidden and unambiguously available. -/
def ConjunctionMembersVisible (Bs : List LogicalArg) : Prop :=
  ∀ B ∈ conjunctionBase Bs :: Bs, B.membersVisible

/-- Every argument satisfies the [meta.logical]/4 requirement. -/
def ArgumentsWellFormed (Bs : List LogicalArg) : Prop := ∀ B ∈ Bs, B.wellFormed

/-! ## [meta.logical]/7-12: `disjunction` -/

/-- [meta.logical]/11: the base of `disjunction<B1, ..., BN>` is the first `Bi`
with `bool(Bi::value)` true in the list `false_type, B1, ..., BN`, or the last
type in the list. -/
def disjunctionBase : List LogicalArg → LogicalArg
  | [] => LogicalArg.of false
  | B :: Bs => if B.value.get then B else disjunctionBase Bs
  termination_by Bs => Bs.length
  decreasing_by all_goals simp

/-- [meta.logical]/8: `disjunction<B1, ..., BN>` forms the logical disjunction
of its arguments, short-circuiting on the first true argument. -/
def disjunction : List LogicalArg → LogicalArg
  | [] => LogicalArg.of false
  | B :: Bs =>
    if B.value.get then LogicalArg.of true else { value := Thunk.mk fun _ => (disjunction Bs).value.get }

theorem disjunction_base_value (Bs : List LogicalArg) :
    (disjunctionBase Bs).value.get = (disjunction Bs).value.get := by
  induction Bs with
  | nil => simp [disjunction, disjunctionBase, LogicalArg.of]
  | cons B Bs ih =>
    simp only [disjunctionBase, disjunction, LogicalArg.of]
    split
    · simp_all
    · simpa using ih

/-- `disjunction<Bs>::value` is true iff some `Bi::value` is true. -/
theorem disjunction_true_iff (Bs : List LogicalArg) :
    (disjunction Bs).value.get = true ↔ ∃ B ∈ Bs, B.value.get = true := by
  induction Bs with
  | nil => simp [disjunction, LogicalArg.of]
  | cons B Bs ih =>
    simp only [disjunction, List.mem_cons, LogicalArg.of]
    split
    · simp_all
    · simp only [Thunk.mk_get]
      rw [ih]
      simp_all

theorem disjunction_shortCircuit (B : LogicalArg) (Bs : List LogicalArg) (h : B.value.get = true) :
    disjunction (B :: Bs) = LogicalArg.of true := by
  simp only [disjunction]; rw [h]; rfl

/-- [meta.logical]/12: the member names of the base class, other than
`disjunction` and `operator=`, are not hidden and unambiguously available. -/
def DisjunctionMembersVisible (Bs : List LogicalArg) : Prop :=
  ∀ B ∈ disjunctionBase Bs :: Bs, B.membersVisible

/-- [meta.logical] `negation<B>` is a `UnaryTypeTrait` with base
characteristic `bool_constant<!bool(B::value)>`. -/
def negationBase (B : LogicalArg) : IntegralConstant' Bool :=
  IntegralConstant.mk' Bool (!B.value.get)

theorem negationBase_value (B : LogicalArg) : (negationBase B).value = !B.value.get := rfl

/-- [meta.logical]/5: when every argument satisfies the [meta.logical]/4
requirement, the base of `conjunction<Bs>` (the first false argument, or the
last type in `true_type, B1, ..., BN`) has a visible `value` member. -/
theorem conjunctionBase_visible (Bs : List LogicalArg) (h : ArgumentsWellFormed Bs) :
    (conjunctionBase Bs).membersVisible := by
  induction Bs with
  | nil => simp [conjunctionBase, LogicalArg.of, LogicalArg.membersVisible]
  | cons C Cs ih =>
    simp only [conjunctionBase]
    split
    · exact ih (fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))
    · exact (h C (List.mem_cons_self ..)).2

/-- [meta.logical]/11: the same for the base of `disjunction<Bs>`. -/
theorem disjunctionBase_visible (Bs : List LogicalArg) (h : ArgumentsWellFormed Bs) :
    (disjunctionBase Bs).membersVisible := by
  induction Bs with
  | nil => simp [disjunctionBase, LogicalArg.of, LogicalArg.membersVisible]
  | cons C Cs ih =>
    simp only [disjunctionBase]
    split
    · exact (h C (List.mem_cons_self ..)).2
    · exact ih (fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))

/-- [meta.logical]/6: the member names of the base class are not hidden and
unambiguously available in `conjunction`. -/
theorem conjunction_membersVisible (Bs : List LogicalArg) (h : ArgumentsWellFormed Bs) :
    ConjunctionMembersVisible Bs := by
  intro B hB
  rcases List.mem_cons.mp hB with hm | hm
  · subst hm; exact conjunctionBase_visible Bs h
  · exact (h B hm).2

/-- [meta.logical]/12: the member names of the base class are not hidden and
unambiguously available in `disjunction`. -/
theorem disjunction_membersVisible (Bs : List LogicalArg) (h : ArgumentsWellFormed Bs) :
    DisjunctionMembersVisible Bs := by
  intro B hB
  rcases List.mem_cons.mp hB with hm | hm
  · subst hm; exact disjunctionBase_visible Bs h
  · exact (h B hm).2

/-- `conjunction` and `disjunction` of well-formed arguments are themselves
usable as base classes with a visible `value`. -/
theorem conjunction_wellFormed (Bs : List LogicalArg) : (conjunction Bs).wellFormed := by
  cases Bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons B Bs => simp only [conjunction, LogicalArg.wellFormed]; split <;> exact ⟨rfl, rfl⟩

theorem disjunction_wellFormed (Bs : List LogicalArg) : (disjunction Bs).wellFormed := by
  cases Bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons B Bs => simp only [disjunction, LogicalArg.wellFormed]; split <;> exact ⟨rfl, rfl⟩

/-- An argument that is not a class type violates [meta.logical]/4. -/
theorem LogicalArg.notWellFormed_of_notClass (B : LogicalArg) (h : B.isClass = false) :
    ¬ B.wellFormed := fun hw => by simp [LogicalArg.wellFormed, h] at hw

/-- Negate every argument. -/
def LogicalArg.negate (B : LogicalArg) : LogicalArg := { B with value := Thunk.pure (!B.value.get) }

/-- De Morgan: `conjunction` of the negated arguments is the negation of the
`disjunction`. -/
theorem negation_conjunction (Bs : List LogicalArg) :
    (conjunction (Bs.map LogicalArg.negate)).value.get = !(disjunction Bs).value.get := by
  induction Bs with
  | nil => simp [conjunction, disjunction, LogicalArg.of]
  | cons B Bs ih =>
    simp only [conjunction, disjunction, List.map_cons, LogicalArg.negate, LogicalArg.of, Thunk.pure_get] at *
    cases h : B.value.get <;> simp_all [Thunk.mk_get]

end CppStd.Meta.Part02
