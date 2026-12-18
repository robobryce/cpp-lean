import CppStd.Concepts.Part01.Compare

/-!
# [concepts.object] and [concepts.callable]
-/

namespace CppStd.Concepts.Part01
open CppStd

/-! ## [concepts.object] -/

/-- [concepts.object]/1: `movable<T> = is_object_v<T> && move_constructible<T> &&
assignable_from<T&, T> && swappable<T>`. -/
def movable (L : Lang) (T : QualType) : Bool :=
  isObject T && moveConstructible L T &&
  (match lrefTo T with
   | some r => assignableFrom L r T
   | none => false) &&
  swappable L T

/-- [concepts.object]/1: `copyable<T> = copy_constructible<T> && movable<T> &&
assignable_from<T&, T&> && assignable_from<T&, const T&> &&
assignable_from<T&, const T>`. -/
def copyable (L : Lang) (T : QualType) : Bool :=
  copyConstructible L T && movable L T &&
  (match lrefTo T, lrefTo (addConst T) with
   | some r, some cr =>
     assignableFrom L r r && assignableFrom L r cr && assignableFrom L r (addConst T)
   | _, _ => false)

/-- [concepts.object]/1: `semiregular<T> = copyable<T> && default_initializable<T>`. -/
def semiregular (L : Lang) (T : QualType) : Bool := copyable L T && defaultInitializable L T

/-- [concepts.object]/1: `regular<T> = semiregular<T> && equality_comparable<T>`. -/
def regular (L : Lang) (T : QualType) : Bool := semiregular L T && equalityComparable L T

/-- [concepts.object]/1: the object concepts form a chain of refinements
(`regular` ⇒ `semiregular` ⇒ `copyable` ⇒ `movable`), and every movable type
is an object type. -/
theorem object_concepts_chain {L : Lang} {T : QualType} :
    (regular L T = true → semiregular L T = true) ∧
    (semiregular L T = true → copyable L T = true) ∧
    (copyable L T = true → movable L T = true) ∧
    (movable L T = true → isObject T = true) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold regular at h; rw [Bool.and_eq_true] at h; exact h.1
  · unfold semiregular at h; rw [Bool.and_eq_true] at h; exact h.1
  · unfold copyable at h; simp only [Bool.and_eq_true] at h; exact h.1.2
  · unfold movable at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1

/-- [concepts.object]/2–3 (notes): `semiregular` and `regular` are modeled by
types that behave like `int`; in the toy program `int` and `double` are
regular, the class `S` (which has no `==`) is semiregular but not regular,
and references, `void`, arrays and `const` objects are not even movable. -/
example : regular toyLang Toy.int = true ∧ regular toyLang Toy.double = true ∧
    semiregular toyLang Toy.S = true ∧ regular toyLang Toy.S = false ∧
    movable toyLang (Toy.lref Toy.int) = false ∧ movable toyLang Toy.void = false ∧
    movable toyLang (Toy.arr Toy.int 3) = false ∧
    movable toyLang (Toy.const Toy.int) = false := by decide

/-! ## [concept.invocable], [concept.regularinvocable] -/

/-- [concept.invocable]/1: `invocable<F, Args...> = requires(F&& f, Args&&... args)
{ invoke(std::forward<F>(f), std::forward<Args>(args)...); }`: a relationship
between a callable type `F` ([func.def]) and argument types `Args...` which
can be evaluated by `invoke` ([func.invoke]). -/
def invocable (L : Lang) (F : QualType) (Args : List QualType) : Bool :=
  (rrefTo F).isSome && Args.all (fun a => (rrefTo a).isSome) && (L.invokeResult F Args).isSome

/-- [concept.regularinvocable]: `regular_invocable<F, Args...> =
invocable<F, Args...>`. -/
def regularInvocable (L : Lang) (F : QualType) (Args : List QualType) : Bool := invocable L F Args

/-- [concept.regularinvocable]/3 (note): the distinction between `invocable`
and `regular_invocable` is purely semantic. -/
theorem regularInvocable_eq_invocable : regularInvocable = invocable := rfl

/-- [concept.invocable], [concept.regularinvocable]: the meaning of the
`invoke` function call expression: its inputs are the function object (state
`Fn`) and the arguments (`As`), its result has type `Res`. -/
abbrev InvokeSem (Fn As Res : Type) := Evaluation (Fn × As) Res

/-- [concept.regularinvocable]/1: the `invoke` function call expression shall
be equality-preserving ([concepts.equality]) and shall not modify the
function object or the arguments. (For `invocable` alone no semantic
requirement is imposed: "not required to be equality-preserving".) -/
def RegularInvocableModels {Fn As Res : Type} [Setoid Fn] [Setoid As] [Setoid Res]
    (inv : InvokeSem Fn As Res) : Prop :=
  @Evaluation.EqualityPreserving (Fn × As) Res
      ⟨fun a b => a.1 ≈ b.1 ∧ a.2 ≈ b.2,
       ⟨fun _ => ⟨Setoid.refl _, Setoid.refl _⟩,
        fun h => ⟨Setoid.symm h.1, Setoid.symm h.2⟩,
        fun h₁ h₂ => ⟨Setoid.trans h₁.1 h₂.1, Setoid.trans h₁.2 h₂.2⟩⟩⟩ _ inv ∧
  inv.NonModifying Prod.fst ∧ inv.NonModifying Prod.snd

/-- [concept.invocable]/2, [concept.regularinvocable]/2 (examples): a random
number generator as a function object whose state is the seed: each call
returns the current seed and advances it. -/
def rng : InvokeSem Nat Unit Nat where
  domain _ := True
  post i o := o = (i.1, (i.1 * 1103515245 + 12345, ()))

/-- [concept.invocable]/2 (example): a function that generates random numbers
can satisfy `invocable` (here: any function pointer `int(*)()` in the toy
program; the concept imposes no semantic requirement). -/
example : invocable toyLang (Toy.fnPtr Toy.int []) [] = true := by decide

/-- [concept.regularinvocable]/2 (example): a random number generator does
not model `regular_invocable`: the call modifies the function object. -/
theorem rng_not_regularInvocable :
    ¬ @RegularInvocableModels Nat Unit Nat (eqSetoid _) (eqSetoid _) (eqSetoid _) rng := by
  intro ⟨_, h, _⟩
  have h' : (0 * 1103515245 + 12345 : Nat) = 0 :=
    h (0, ()) (0, (0 * 1103515245 + 12345, ())) trivial rfl
  exact absurd h' (by decide)

/-- [concept.regularinvocable]/1: a pure function applied to its arguments
models `regular_invocable`. -/
theorem pure_regularInvocable {As Res : Type} (f : As → Res) :
    @RegularInvocableModels Unit As Res (eqSetoid _) (eqSetoid _) (eqSetoid _)
      ⟨fun _ => True, fun i o => o = (f i.2, i)⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ _ _ hi o₁ o₂ h₁ h₂
    have h₁ : o₁ = _ := h₁
    have h₂ : o₂ = _ := h₂
    have e : i₁.2 = i₂.2 := hi.2
    rw [h₁, h₂]
    refine ⟨congrArg f e, rfl, e⟩
  · intro i o _ h; have h : o = _ := h; rw [h]; rfl
  · intro i o _ h; have h : o = _ := h; rw [h]; rfl

/-! ## [concept.predicate], [concept.relation] -/

/-- [concept.predicate]: `predicate<F, Args...> = regular_invocable<F, Args...> &&
boolean-testable<invoke_result_t<F, Args...>>`. -/
def predicate (L : Lang) (F : QualType) (Args : List QualType) : Bool :=
  regularInvocable L F Args && compoundReq (L.invokeResult F Args) (booleanTestable L)

/-- [concept.relation]: `relation<R, T, U> = predicate<R, T, T> &&
predicate<R, U, U> && predicate<R, T, U> && predicate<R, U, T>`. -/
def relation (L : Lang) (R T U : QualType) : Bool :=
  predicate L R [T, T] && predicate L R [U, U] && predicate L R [T, U] && predicate L R [U, T]

/-- [concept.relation]: `relation` is symmetric in its two argument types. -/
theorem relation_comm (L : Lang) (R T U : QualType) : relation L R T U = relation L R U T := by
  unfold relation
  cases predicate L R [T, T] <;> cases predicate L R [U, U] <;>
    cases predicate L R [T, U] <;> cases predicate L R [U, T] <;> rfl

/-- [concept.predicate], [concept.relation]: `predicate` subsumes
`regular_invocable` (hence `invocable`); a relation is a predicate on each
pairing of its argument types. -/
theorem predicate_invocable {L : Lang} {F : QualType} {Args : List QualType}
    (h : predicate L F Args = true) : invocable L F Args = true := by
  unfold predicate at h; rw [Bool.and_eq_true] at h; exact h.1

section Checks
open Toy

/-- [concept.predicate] test data: `bool(*)(int, int)`. -/
private def cmpInt : QualType := fnPtr bool [int, int]

#guard invocable toyLang cmpInt [int, int]
#guard invocable toyLang cmpInt [lref int, long]
#guard !invocable toyLang cmpInt [int]
#guard !invocable toyLang cmpInt [S, int]
#guard !invocable toyLang int [int]
#guard !invocable toyLang cmpInt [void, int]
#guard predicate toyLang cmpInt [int, int]
#guard !predicate toyLang (fnPtr S [int, int]) [int, int]
#guard !predicate toyLang (fnPtr void [int, int]) [int, int]
#guard relation toyLang cmpInt int long
#guard !relation toyLang cmpInt int S

end Checks

/-! ## [concept.equiv], [concept.strictweakorder] -/

/-- [concept.equiv], [concept.strictweakorder]: `equivalence_relation<R, T, U> =
relation<R, T, U>`. -/
def equivalenceRelation (L : Lang) (R T U : QualType) : Bool := relation L R T U

/-- [concept.strictweakorder]: `strict_weak_order<R, T, U> = relation<R, T, U>`. -/
def strictWeakOrder (L : Lang) (R T U : QualType) : Bool := relation L R T U

/-- [concept.relation]: the meaning of a `relation<R, T, U>`: the `bool`
value of the invocation for each of the four pairings of argument types
(the invocation is a `regular_invocable`, hence a function of its
arguments). -/
structure RelationSem (VT VU : Type) where
  tt : VT → VT → Bool
  uu : VU → VU → Bool
  tu : VT → VU → Bool
  ut : VU → VT → Bool

/-- [concept.equiv]/1, [concept.strictweakorder]/1: the relation imposed "on
its arguments", i.e. on all values of either argument type. -/
def RelationSem.onArgs {VT VU : Type} (r : RelationSem VT VU) : VT ⊕ VU → VT ⊕ VU → Bool
  | .inl a, .inl b => r.tt a b
  | .inr a, .inr b => r.uu a b
  | .inl a, .inr b => r.tu a b
  | .inr a, .inl b => r.ut a b

/-- [concept.equiv]/1: an equivalence relation (reflexive, symmetric and
transitive) given as a `bool`-valued function. -/
structure IsEquivalence {V : Type} (r : V → V → Bool) : Prop where
  refl : ∀ a, r a a = true
  symm : ∀ a b, r a b = true → r b a = true
  trans : ∀ a b c, r a b = true → r b c = true → r a c = true

/-- [concept.equiv]/1: a `relation` models `equivalence_relation` only if it
imposes an equivalence relation on its arguments. -/
def EquivalenceRelationModels {VT VU : Type} (r : RelationSem VT VU) : Prop :=
  IsEquivalence r.onArgs

/-- [concept.strictweakorder]/2: `equiv(a, b)` defined as
`!comp(a, b) && !comp(b, a)`. -/
def equivOf {V : Type} (comp : V → V → Bool) (a b : V) : Bool := !comp a b && !comp b a

/-- [concept.strictweakorder]/2: a *strict weak ordering*: *strict* refers to
the requirement of an irreflexive relation (`!comp(x, x)` for all `x`), and
*weak* to the requirements that `comp` and `equiv` both be transitive:
`comp(a, b) && comp(b, c)` implies `comp(a, c)`, and
`equiv(a, b) && equiv(b, c)` implies `equiv(a, c)`. -/
structure IsStrictWeakOrdering {V : Type} (comp : V → V → Bool) : Prop where
  irrefl : ∀ x, comp x x = false
  comp_trans : ∀ a b c, comp a b = true → comp b c = true → comp a c = true
  equiv_trans : ∀ a b c, equivOf comp a b = true → equivOf comp b c = true →
    equivOf comp a c = true

/-- [concept.strictweakorder]/1: a `relation` models `strict_weak_order` only
if it imposes a strict weak ordering on its arguments. -/
def StrictWeakOrderModels {VT VU : Type} (r : RelationSem VT VU) : Prop :=
  IsStrictWeakOrdering r.onArgs

/-- [concept.strictweakorder]/2: unfolding of `equiv`. -/
theorem equivOf_iff {V : Type} (comp : V → V → Bool) (a b : V) :
    equivOf comp a b = true ↔ comp a b = false ∧ comp b a = false := by
  unfold equivOf; cases comp a b <;> cases comp b a <;> simp

namespace IsStrictWeakOrdering
variable {V : Type} {comp : V → V → Bool}

/-- [concept.strictweakorder]/3 (note), first bullet: `equiv` is an
equivalence relation. -/
theorem equiv_isEquivalence (h : IsStrictWeakOrdering comp) : IsEquivalence (equivOf comp) where
  refl a := (equivOf_iff comp a a).2 ⟨h.irrefl a, h.irrefl a⟩
  symm a b hab := (equivOf_iff comp b a).2 ((equivOf_iff comp a b).1 hab).symm
  trans := h.equiv_trans

/-- [concept.strictweakorder]/3 (note): `comp` is asymmetric. -/
theorem asymm (h : IsStrictWeakOrdering comp) (a b : V) (hab : comp a b = true) :
    comp b a = false := by
  cases hba : comp b a
  · rfl
  · have := h.comp_trans a b a hab hba
    rw [h.irrefl] at this; cases this

/-- [concept.strictweakorder]/3 (note), second bullet (left argument):
replacing the left argument by an equivalent one preserves `comp`. -/
theorem comp_left (h : IsStrictWeakOrdering comp) {a a' b : V} (hab : comp a b = true)
    (he : equivOf comp a a' = true) : comp a' b = true := by
  cases h₁ : comp a' b
  · cases h₂ : comp b a'
    · have e₁ : equivOf comp a' b = true := (equivOf_iff _ _ _).2 ⟨h₁, h₂⟩
      have := ((equivOf_iff _ _ _).1 (h.equiv_trans a a' b he e₁)).1
      rw [hab] at this; cases this
    · have := h.comp_trans a b a' hab h₂
      rw [((equivOf_iff _ _ _).1 he).1] at this; cases this
  · rfl

/-- [concept.strictweakorder]/3 (note), second bullet (right argument). -/
theorem comp_right (h : IsStrictWeakOrdering comp) {a b b' : V} (hab : comp a b = true)
    (he : equivOf comp b b' = true) : comp a b' = true := by
  cases h₁ : comp a b'
  · cases h₂ : comp b' a
    · have e₁ : equivOf comp a b' = true := (equivOf_iff _ _ _).2 ⟨h₁, h₂⟩
      have e₂ := h.equiv_isEquivalence.symm _ _ he
      have := ((equivOf_iff _ _ _).1 (h.equiv_trans a b' b e₁ e₂)).1
      rw [hab] at this; cases this
    · have := h.comp_trans b' a b h₂ hab
      rw [((equivOf_iff _ _ _).1 he).2] at this; cases this
  · rfl

/-- [concept.strictweakorder]/3 (note), second bullet: `comp` induces a
well-defined relation on the equivalence classes determined by `equiv`. -/
theorem comp_congr (h : IsStrictWeakOrdering comp) {a a' b b' : V}
    (ha : equivOf comp a a' = true) (hb : equivOf comp b b' = true) :
    comp a b = comp a' b' := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro hab; exact h.comp_right (h.comp_left hab ha) hb
  · intro hab
    exact h.comp_right (h.comp_left hab (h.equiv_isEquivalence.symm _ _ ha))
      (h.equiv_isEquivalence.symm _ _ hb)

/-- [concept.strictweakorder]/3 (note): the setoid of `equiv`. -/
def setoid (h : IsStrictWeakOrdering comp) : Setoid V where
  r a b := equivOf comp a b = true
  iseqv := ⟨h.equiv_isEquivalence.refl, fun hab => h.equiv_isEquivalence.symm _ _ hab,
    fun h₁ h₂ => h.equiv_trans _ _ _ h₁ h₂⟩

/-- [concept.strictweakorder]/3 (note): the equivalence classes determined by
`equiv`. -/
def Classes (h : IsStrictWeakOrdering comp) : Type := Quotient h.setoid

/-- [concept.strictweakorder]/3 (note): the relation induced by `comp` on the
equivalence classes. -/
def induced (h : IsStrictWeakOrdering comp) (x y : h.Classes) : Bool :=
  Quotient.liftOn₂ x y comp (fun _ _ _ _ ha hb => h.comp_congr ha hb)

/-- [concept.strictweakorder]/3 (note), third bullet: the induced relation is
a strict total ordering: irreflexive, transitive, and any two distinct
classes are comparable (trichotomy). -/
theorem induced_strict_total (h : IsStrictWeakOrdering comp) :
    (∀ x : h.Classes, h.induced x x = false) ∧
    (∀ x y z : h.Classes, h.induced x y = true → h.induced y z = true → h.induced x z = true) ∧
    (∀ x y : h.Classes, h.induced x y = true ∨ x = y ∨ h.induced y x = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    induction x using Quotient.ind with | _ a => exact h.irrefl a
  · intro x y z
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    exact h.comp_trans a b c
  · intro x y
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    cases h₁ : comp a b
    · cases h₂ : comp b a
      · exact Or.inr (Or.inl (Quotient.sound ((equivOf_iff _ _ _).2 ⟨h₁, h₂⟩)))
      · exact Or.inr (Or.inr h₂)
    · exact Or.inl h₁

/-- [concept.strictweakorder]/3 (note): in the induced strict total order at
most one of `x < y`, `x = y`, `y < x` holds. -/
theorem induced_asymm (h : IsStrictWeakOrdering comp) (x y : h.Classes)
    (hxy : h.induced x y = true) : h.induced y x = false ∧ x ≠ y := by
  obtain ⟨irr, tr, _⟩ := h.induced_strict_total
  refine ⟨?_, ?_⟩
  · cases hyx : h.induced y x
    · rfl
    · have := tr x y x hxy hyx
      rw [irr] at this; cases this
  · intro e
    subst e
    rw [irr] at hxy; cases hxy

end IsStrictWeakOrdering

/-- [concept.strictweakorder]/2: `<` on integers is a strict weak ordering
(whose `equiv` is equality). -/
theorem int_lt_strictWeakOrdering : IsStrictWeakOrdering (fun a b : Int => decide (a < b)) := by
  refine ⟨fun x => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · simp
  · simp only [decide_eq_true_eq]; omega
  · simp only [equivOf_iff, decide_eq_false_iff_not]; omega

/-- [concept.strictweakorder]/2: comparing pairs by first component is a
strict weak ordering that is not a total order: `(0, 1)` and `(0, 2)` are
distinct but equivalent. -/
theorem fst_lt_strictWeakOrdering :
    IsStrictWeakOrdering (fun a b : Nat × Nat => decide (a.1 < b.1)) ∧
    equivOf (fun a b : Nat × Nat => decide (a.1 < b.1)) (0, 1) (0, 2) = true := by
  refine ⟨⟨fun x => ?_, fun a b c => ?_, fun a b c => ?_⟩, by decide⟩
  · simp
  · simp only [decide_eq_true_eq]; omega
  · simp only [equivOf_iff, decide_eq_false_iff_not]; omega

/-- [concept.strictweakorder]/2: `<=` is not strict, and a partial order with
incomparable elements whose incomparability is not transitive (divisibility
on `{2, 3, 4}`-like data: `2` and `3` incomparable, `3` and `4` incomparable,
but `2 | 4`) is not weak. -/
example : ¬ IsStrictWeakOrdering (fun a b : Nat => decide (a ≤ b)) := by
  intro h; exact absurd (h.irrefl 0) (by decide)

example : ¬ IsStrictWeakOrdering (fun a b : Nat => a != b && b % a == 0) := by
  intro h
  exact absurd (h.equiv_trans 2 3 4 (by decide) (by decide)) (by decide)

/-- [concept.equiv]/1: equality of integers, and "same parity", are
equivalence relations; `<=` is not (not symmetric). -/
example : IsEquivalence (fun a b : Int => a == b) :=
  ⟨fun a => by simp, fun a b => by simp only [beq_iff_eq]; omega,
   fun a b c => by simp only [beq_iff_eq]; omega⟩

example : IsEquivalence (fun a b : Nat => a % 2 == b % 2) :=
  ⟨fun a => by simp, fun a b => by simp only [beq_iff_eq]; omega,
   fun a b c => by simp only [beq_iff_eq]; omega⟩

example : ¬ IsEquivalence (fun a b : Nat => decide (a ≤ b)) := by
  intro h; exact absurd (h.symm 0 1 (by decide)) (by decide)

/-- [concept.equiv]/1: a heterogeneous relation (naturals vs integers,
comparing mathematical values) imposes an equivalence relation on all of its
arguments. -/
example : EquivalenceRelationModels
    (⟨fun a b => a == b, fun a b => a == b, fun a b => (a : Int) == b,
      fun a b => a == (b : Int)⟩ : RelationSem Nat Int) := by
  refine ⟨fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · cases a <;> simp [RelationSem.onArgs]
  · cases a <;> cases b <;> simp only [RelationSem.onArgs, beq_iff_eq] <;> omega
  · cases a <;> cases b <;> cases c <;> simp only [RelationSem.onArgs, beq_iff_eq] <;> omega

end CppStd.Concepts.Part01
